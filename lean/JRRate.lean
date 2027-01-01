module
public import ExactQuestion

/-! From the dyadic grid recurrence for pairs to independent gate bits.

The recurrence is a hypothesis here. Its cost coefficient is fixed before
choosing the grid dimensions. For pairs only, the dyadic split at a fifth
of the exponent works already from exponent twenty onwards.
-/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open C0 Finset Equiv
open scoped Classical

/-- The order-two case of the grid recurrence at the sizes used below. -/
def GridStep (C : ℕ) : Prop :=
  ∀ (a b : ℕ), 4 ≤ a → 4*a ≤ b →
    U 2 (2^(a+b)) ≤ 2^a * U 2 (2^b) + C*(a+b)*2^(a+b)

variable {C : ℕ}

/-- A fixed range of small exponents is handled by the order-two cubic
logarithm bound. At larger exponents the grid pays for one logarithm. -/
theorem pair_dyadic_of_grid (h : GridStep C) :
    C4.Dyadic (U 2) (max 1083 (6*C)) 1 := by
  let D := max 1083 (6*C)
  intro e
  change U 2 (2^e) ≤ D*e^1*2^e
  rw [pow_one]
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases he : e < 20
    · have hp := polylog_bound 2 (2^e) (by decide) (Nat.two_pow_pos e)
      have hl : (2^e).log2 = e := by
        apply (Nat.log2_eq_iff (by positivity : 2^e ≠ 0)).mpr
        rw [Nat.pow_add_one']
        have := Nat.two_pow_pos e
        omega
      rw [hl, show 2*(2:ℕ).log2+1 = 3 by decide] at hp
      have hd : 3*e^2 ≤ D := by
        exact (Nat.mul_le_mul_left 3
          (Nat.pow_le_pow_left (show e ≤ 19 by omega) 2)).trans (le_max_left _ _)
      rw [show 3*e^3 = 3*e^2*e by ring] at hp
      exact hp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))
    let a := e / 5
    let b := e - a
    have ha : 4 ≤ a := by omega
    have hb : 4*a ≤ b := by omega
    have heq : a+b = e := by omega
    have ht : C*e ≤ D*a := by
      calc
        _ ≤ C*(6*a) := Nat.mul_le_mul_left _ (by omega)
        _ = 6*C*a := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
    have hg := h a b ha hb
    rw [heq] at hg
    calc
      _ ≤ 2^a * U 2 (2^b) + C*e*2^e := hg
      _ ≤ 2^a * (D*b*2^b) + D*a*2^e :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih b (by omega))) (Nat.mul_le_mul_right _ ht)
      _ = _ := by rw [← heq, pow_add]; ring

/-- All sizes, with floor base-two logarithm and a constant independent of n. -/
theorem pair_cost_of_grid (h : GridStep C) (n : ℕ) (hn : 1 ≤ n) :
    U 2 n ≤ 6*max 1083 (6*C)*n*n.log2 := by
  have hb := C4.dyadic_to_all (pair_dyadic_of_grid h) (by omega) (by decide)
    (U_splice 2) n hn
  rwa [pow_one, mul_right_comm] at hb

/-- The cost formulation for pair shuffles, uniformly over all n ≥ 2. -/
theorem pair_upper_of_grid (h : GridStep C) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 2 ≤ n → U 2 n ≤ D*n*n.log2 :=
  ⟨6*max 1083 (6*C),by omega,fun n hn => pair_cost_of_grid h n (by omega)⟩

/-- A single order-k witness implements all ordered tuple tests by
independent, possibly biased, gate bits. No auxiliary random input remains. -/
theorem ordered_bits {k n L : ℕ} (h : ordered k (Fin n) L) :
    ∃ (G : Type) (_ : Fintype G) (order : List G) (a b : G → Fin n) (p : G → ℝ),
      order.Nodup ∧ (∀ i, i ∈ order) ∧ order.length ≤ L ∧
      (∀ i, a i ≠ b i) ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∀ (j : ℕ), j ≤ k → ∀ x y : Fin j ↪ Fin n,
        (∑ z : G → Bool, (∏ g, C6.coin (p g) (z g)) *
          (if (fun i => order.foldl (fun s g => C6.gate (a g) (b g) (z g) s) (x i)) = y
            then (1:ℝ) else 0)) = ((n.descFactorial j : ℕ) : ℝ)⁻¹ := by
  obtain ⟨Ω,inst,P,N,hc,hp⟩ := h
  let _ := N.enum
  refine ⟨N.gates,N.enum,N.order,N.a,N.b,N.rate,N.once,N.covers,hc,N.distinct,N.valid,?_⟩
  intro j hj x y
  rw [← Equiv.sum_comp N.bits]
  have hf := event_exact x y
  rw [Fintype.card_fin,Fintype.card_fin] at hf
  refine Eq.trans ?_ ((hp.ordered (show Fintype.card (Fin j) ≤ k by simpa using hj)
    (x : Fin j → Fin n) (y : Fin j → Fin n)).trans hf)
  refine sum_congr rfl (fun t _ => ?_)
  simp only [N.run, ← N.law]
  rfl

/-- Uniform witnesses for every size, using the explicit cost coefficient. -/
theorem pair_bits_of_grid (h : GridStep C) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : Type) (_ : Fintype G) (order : List G) (a b : G → Fin n) (p : G → ℝ),
      order.Nodup ∧ (∀ i, i ∈ order) ∧ order.length ≤ 6*max 1083 (6*C)*n*n.log2 ∧
      (∀ i, a i ≠ b i) ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∀ (j : ℕ), j ≤ 2 → ∀ x y : Fin j ↪ Fin n,
        (∑ z : G → Bool, (∏ g, C6.coin (p g) (z g)) *
          (if (fun i => order.foldl (fun s g => C6.gate (a g) (b g) (z g) s) (x i)) = y
            then (1:ℝ) else 0)) = ((n.descFactorial j : ℕ) : ℝ)⁻¹ := by
  apply ordered_bits
  obtain ⟨Ω,inst,P,N,hc,hp⟩ := U_spec 2 n hn
  exact ⟨Ω,inst,P,N,hc.trans (pair_cost_of_grid h n hn),hp⟩

/-- Conditional answer to Question 4.3. The length coefficient is chosen
before the size, and the schedule before both ordered pairs. -/
theorem question_four_three_of_grid (h : GridStep C) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (G : Type) (_ : Fintype G) (order : List G) (a b : G → Fin n) (p : G → ℝ),
        order.Nodup ∧ (∀ i, i ∈ order) ∧ order.length ≤ D*n*n.log2 ∧
        (∀ i, a i ≠ b i) ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
        ∀ x y : Fin 2 ↪ Fin n,
          (∑ z : G → Bool, (∏ g, C6.coin (p g) (z g)) *
            (if (fun i => order.foldl (fun s g => C6.gate (a g) (b g) (z g) s) (x i)) = y
              then (1:ℝ) else 0)) = ((n.descFactorial 2 : ℕ) : ℝ)⁻¹ := by
  refine ⟨6*max 1083 (6*C),by omega,fun n hn => ?_⟩
  obtain ⟨G,inst,order,a,b,p,ho,hcover,hc,hab,hp,hl⟩ := pair_bits_of_grid h n (by omega)
  exact ⟨G,inst,order,a,b,p,ho,hcover,hc,hab,hp,hl 2 (by decide)⟩

end JJLk.Pair
