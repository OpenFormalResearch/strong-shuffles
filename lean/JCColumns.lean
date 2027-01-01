module
public import JCDet
public import JFSharp

/-! Column programs for the two-point grid. A complete batch averages a
common base schedule followed by each fixed permutation exactly once.
Only the one-point law is asserted for every individual column. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset
variable {M N G : Type} [Fintype M] [Fintype N] [Fintype G] [DecidableEq M]

omit [Fintype M] in
/-- The inverse action sends a prescribed distinct pair to the output of
each fixed base sample for exactly one member of a full batch. -/
theorem Sharp.sum_batch {π : G → Perm M} (hπ : Sharp π) (P : Prog M) (Q : G → Prog M)
    (hQ : ∀ g, (Q g).Realizes (π g)) {x y a b : M} (hxy : x ≠ y) (hab : a ≠ b) :
    (∑ g, (P.next (Q g)).two x y a b) = 1 := by
  simp only [(hQ _).next_two]
  simp only [Prog.two, C6.expect]
  rw [sum_comm]
  refine Eq.trans ?_ P.net.norm
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨g, hg, hu⟩ := hπ.symm a b (P.σ t x) (P.σ t y) hab ((P.σ t).injective.ne hxy)
  rw [sum_eq_single g]
  · rw [ite_eq_left ⟨hg.1.symm, hg.2.symm⟩, mul_one]
  · intro k _ hk
    rw [ite_eq_right (fun h => hk (hu k ⟨h.1.symm, h.2.symm⟩)), mul_zero]
  · simp

omit [Fintype M] in
private theorem sum_batches {q r : ℕ} (e : N ≃ (Fin q × G) ⊕ Fin r)
    (A : G → Prog M) (R : Prog M) {B : Type} [AddCommMonoid B] (f : Prog M → B) :
    (∑ i : N, f (Sum.elim (fun z => A z.2) (fun _ => R) (e i))) =
      q • (∑ g, f (A g)) + r • f R := by
  rw [Equiv.sum_comp e (fun s => f (Sum.elim (fun z => A z.2) (fun _ => R) s)),
      Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp

/-- Column stage of the pair construction. Complete batches need only a
one-point base program. The remaining columns use a two-point program.
No divisibility or nonemptiness is required of the column set. -/
theorem exists_columns
    (hm : 2 ≤ Fintype.card M)
    (hG : Fintype.card G = Fintype.card M * (Fintype.card M - 1))
    (π : G → Perm M) (hπ : Sharp π) (P R : Prog M) (hP : P.One) (hR : R.Two ∧ R.One) :
    ∃ col : N → Prog M,
      (∑ i, (col i).cost) ≤ Fintype.card N * (P.cost + Fintype.card M) +
        (Fintype.card M)^2 * R.cost ∧
      (∀ i, (col i).One) ∧
      ∀ x y a b, x ≠ y → a ≠ b →
        (∑ i, (col i).two x y a b) =
          (Fintype.card N : ℝ) * ((Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 1))⁻¹ := by
  let q := Fintype.card N / Fintype.card G
  let r := Fintype.card N % Fintype.card G
  have hpos : 0 < Fintype.card G := by
    rw [hG]
    exact Nat.mul_pos (by omega) (by omega)
  have heq : q * Fintype.card G + r = Fintype.card N := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  let e : N ≃ (Fin q × G) ⊕ Fin r := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, heq])
  choose Q hcost hQ using fun g => Prog.exists_realizes (π g)
  let A := fun g => P.next (Q g)
  refine ⟨fun i => Sum.elim (fun z => A z.2) (fun _ => R) (e i), ?_, ?_, ?_⟩
  · have hA : (∑ g, (A g).cost) ≤ Fintype.card G * (P.cost + Fintype.card M) := by
      simpa only [card_univ, smul_eq_mul] using
        sum_le_card_nsmul univ (fun g => (A g).cost) (P.cost + Fintype.card M)
          (fun g _ => by rw [show A g = P.next (Q g) from rfl, Prog.next_cost]
                         exact Nat.add_le_add_left (hcost g) _)
    have hr : r ≤ (Fintype.card M)^2 := by
      refine (Nat.mod_lt _ hpos).le.trans ?_
      rw [hG, pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [sum_batches e A R Prog.cost, smul_eq_mul, smul_eq_mul]
    refine Nat.add_le_add ((Nat.mul_le_mul_left q hA).trans ?_) (Nat.mul_le_mul_right _ hr)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  · intro i x a
    dsimp only
    cases e i with
    | inl z =>
      change (P.next (Q z.2)).one x a = _
      rw [(hQ z.2).next_one, hP]
    | inr _ => exact hR.2 x a
  · intro x y a b hxy hab
    have hreal : (Fintype.card G : ℝ) =
        (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 1) := by
      rw [hG, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hn : (Fintype.card N : ℝ) = (q : ℝ) * Fintype.card G + r := by
      exact_mod_cast heq.symm
    have hne : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hbatch : (∑ g, (A g).two x y a b) = 1 := hπ.sum_batch P Q hQ hxy hab
    rw [sum_batches e A R (fun S => S.two x y a b)]
    simp only [hbatch, hR.1 x y a b hxy hab, nsmul_eq_mul, mul_one, ← hreal]
    rw [hn, add_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one]

end JJLk.Pair
