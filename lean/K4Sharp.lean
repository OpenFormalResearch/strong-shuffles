module
public import K4Main

/-! Twice the cost retains the factor 1/2 of the first-order matching. -/
@[expose] public section
namespace JJLk.C4
variable {S T U V : ℕ → ℕ} {c C d : ℕ}

theorem power_gap (hd : 1 ≤ d) (a : ℕ) :
    a^(d+1)+2*a^d+1 ≤ (a+1)^(d+1) := by
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [he,Nat.succ_eq_add_one]
  have h := Nat.pow_le_pow_left (Nat.le_succ a) e
  have h1 := Nat.one_le_pow e (a+1) (by omega)
  calc
    _ = a^e*(a*a+2*a)+1 := by ring
    _ ≤ (a+1)^e*(a*a+2*a)+(a+1)^e :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h) h1
    _ = _ := by ring

theorem joint_gap (hd : 1 ≤ d) (a : ℕ) :
    (a+1)^(d+1)+a^d+(a+1)^d+2 ≤ (a+2)^(d+1) := by
  have hs : a^d < (a+1)^d := Nat.pow_lt_pow_left (Nat.lt_succ_self a) (by omega : d ≠ 0)
  have hg : (a+1)^(d+1)+2*(a+1)^d+1 ≤ (a+2)^(d+1) := power_gap hd (a+1)
  omega

theorem FirstCost.twice (h : FirstCost V) :
    Dyadic (fun n => 2*V n) 1 1 := by
  apply sum_steps (d := 0)
  · simp [h.one]
  · intro a
    have ht := h.matchings a
    simp only [Nat.pow_zero,Nat.one_mul,Nat.pow_add_one']
    rw [Nat.pow_add_one'] at ht
    omega

theorem StepCost.stable_first (h : StepCost S T U c)
    (hpair : S 2 ≤ C) (hc : c ≤ C) (hd : 1 ≤ d)
    (ht : Dyadic (fun n => 2*T n) C d) :
    Dyadic (fun n => 2*S n) C (d+1) := by
  intro m
  induction m with
  | zero => simp [h.single]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add,Nat.one_pow,Nat.pow_one,Nat.mul_one]
      omega
    | succ a =>
      have h₀ := ht a
      have h₁ := ht (a+1)
      have he := Nat.mul_le_mul_left 2 (h.split a)
      have hfee := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2^(a+2)) hc)
      calc
        _ ≤ 2*(2*S (2^(a+1)) + 4*T (2^a) + 2*T (2^(a+1)) + c*2^(a+2)) := he
        _ = 2*(2*S (2^(a+1))) + 4*(2*T (2^a)) + 2*(2*T (2^(a+1))) +
            2*(c*2^(a+2)) := by ring
        _ ≤ 2*(C*(a+1)^(d+1)*2^(a+1)) + 4*(C*a^d*2^a) +
            2*(C*(a+1)^d*2^(a+1)) + 2*(C*2^(a+2)) :=
          Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ h₀))
            (Nat.mul_le_mul_left _ h₁)) hfee
        _ = C*((a+1)^(d+1)+a^d+(a+1)^d+2)*2^(a+2) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (joint_gap hd a))

theorem StepCost.stable (h : StepCost S T U c)
    (hpair : S 2 ≤ C) (hc : c ≤ C) (hd : 1 ≤ d)
    (ht : Dyadic (fun n => 2*T n) C d) :
    Dyadic (fun n => 2*U n) C (d+2) := by
  have hs := h.stable_first hpair hc hd ht
  apply sum_steps (d := d+1)
  · simp [h.initial]
  · intro a
    have hf := h.finish a
    have hh : 2*S (2^(a+1)) ≤ C*(a+1)^(d+1)*2^(a+1) := hs (a+1)
    omega

structure UniformCost (F W : ℕ → ℕ → ℕ) (parent : ℕ → ℕ) (b C c : ℕ) : Prop where
  fee : c ≤ C
  start : ∀ k : ℕ, 1 ≤ k → k ≤ b → Dyadic (fun n => 2*W k n) C 1
  pair : ∀ k : ℕ, b < k → F k 2 ≤ C
  step : ∀ k : ℕ, b < k → StepCost (F k) (W (parent k)) (W k) c

variable {F W : ℕ → ℕ → ℕ} {parent r : ℕ → ℕ} {b : ℕ}

theorem uniform_by_depth (hc : UniformCost F W parent b C c) (hr : Depth parent r b)
    (k : ℕ) (hk : 1 ≤ k) : Dyadic (fun n => 2*W k n) C (2*r k+1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hlo : k ≤ b
    · rw [hr.small k hk hlo]
      exact hc.start k hk hlo
    have hb : b < k := by omega
    obtain ⟨hpos,hlt,hdepth⟩ := hr.reduce k hb
    rw [show 2*r k+1 = (2*r (parent k)+1)+2 by omega]
    exact (hc.step k hb).stable (hc.pair k hb) hc.fee (by omega) (ih (parent k) hlt hpos)

theorem uniform_all (hc : UniformCost F W parent b C c) (hr : Depth parent r b)
    (hC : 1 ≤ C) (k : ℕ) (hk : 1 ≤ k) (hs : Splice (W k))
    (n : ℕ) (hn : 1 ≤ n) :
    W k n ≤ 3*C*n.log2^(2*r k+1)*n :=
  doubled_to_all (uniform_by_depth hc hr k hk) hC (by omega) hs n hn

theorem from_first (h1 : FirstCost (W 1)) (h2 : ∀ j, 1 < j → F j 2 ≤ 1)
    (hstep : ∀ j : ℕ, 1 < j → StepCost (F j) (W (parent j)) (W j) 1) :
    UniformCost F W parent 1 1 1 := by
  refine ⟨Nat.le_refl _,?_,h2,hstep⟩
  intro j hj hj'
  rw [show j = 1 by omega]
  exact h1.twice

theorem sharp_halving (h1 : FirstCost (W 1)) (h2 : ∀ j, 1 < j → F j 2 ≤ 1)
    (hstep : ∀ j : ℕ, 1 < j → StepCost (F j) (W (j/2)) (W j) 1)
    (k : ℕ) (hk : 1 ≤ k) (hs : Splice (W k)) (n : ℕ) (hn : 1 ≤ n) :
    W k n ≤ 3*n.log2^(2*k.log2+1)*n := by
  have hcost := from_first (parent := fun j => j/2) h1 h2 hstep
  have hd := halving_depth 1 (Nat.le_refl _)
  simpa only [Nat.add_sub_cancel,Nat.mul_one] using
    uniform_all hcost hd (Nat.le_refl _) k hk hs n hn

theorem sharp_predecessor (h1 : FirstCost (W 1)) (h2 : ∀ j, 1 < j → F j 2 ≤ 1)
    (hstep : ∀ j : ℕ, 1 < j → StepCost (F j) (W (j-1)) (W j) 1)
    (k : ℕ) (hk : 1 ≤ k) (hs : Splice (W k)) (n : ℕ) (hn : 1 ≤ n) :
    W k n ≤ 3*n.log2^(2*k-1)*n := by
  have hcost := from_first (parent := fun j => j-1) h1 h2 hstep
  rw [show 2*k-1 = 2*(k-1)+1 by omega]
  exact uniform_all hcost predecessor_depth (Nat.le_refl _) k hk hs n hn

end JJLk.C4
