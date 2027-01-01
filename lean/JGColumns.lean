module
public import JGLocal

/-! The middle column schedules need only have the correct averaged
    two-site law. No conditional uniformity for a given column is used. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Prepare
open Equiv Finset
variable {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

omit [Fintype N] in
theorem collision_zero (P : Prog N) (x y a : N) (h : x ≠ y) : P.two x y a a = 0 := by
  unfold Prog.two C6.expect
  refine sum_eq_zero fun t _ => ?_
  have hh : ¬ (P.σ t x = a ∧ P.σ t y = a) :=
    fun he => h ((P.σ t).injective (he.1.trans he.2.symm))
  simp only [ite_eq_right hh, mul_zero]

theorem columns (row2 : Prog N) (col : N → Prog M)
    (h2 : row2.Two) (h21 : row2.One) (hc : ∀ i, (col i).One)
    (havg : ∀ x y a b, x ≠ y → a ≠ b →
      ∑ i, (col i).two x y a b =
        (Fintype.card N : ℝ) * ((Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 1))⁻¹)
    (x y : N × M) (hxy : x ≠ y) :
    let F := (turn (fun _ : M => row2) col).two x y
    ∃ A B : ℝ, (∀ (s t : N) (a b : M), s ≠ t → F (s,a) (t,b) = A) ∧
      ∀ (a b : M), a ≠ b → ∑ s, F (s,a) (s,b) = B := by
  obtain ⟨u,i⟩ := x
  obtain ⟨v,j⟩ := y
  dsimp only
  by_cases hij : i = j
  · subst j
    have huv : u ≠ v := fun h => hxy (Prod.ext h rfl)
    refine ⟨((Fintype.card N : ℝ) * ((Fintype.card N : ℝ) - 1))⁻¹ *
      ((Fintype.card M : ℝ)⁻¹ * (Fintype.card M : ℝ)⁻¹), 0, ?_, ?_⟩
    · intro s t a b hst
      rw [turn_two, rows_two_same, rows_two_diff _ _ _ _ _ _ _ hst, hc s, hc t]
      rw [h2 u v s t huv hst]
    · intro a b _
      refine sum_eq_zero fun s _ => ?_
      rw [turn_two, rows_two_same, collision_zero _ _ _ _ huv, zero_mul]
  · let q : ℝ := (Fintype.card N : ℝ)⁻¹ * (Fintype.card N : ℝ)⁻¹
    refine ⟨q * ((Fintype.card M : ℝ)⁻¹ * (Fintype.card M : ℝ)⁻¹),
      q * ((Fintype.card N : ℝ) * ((Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 1))⁻¹),
      ?_, ?_⟩
    · intro s t a b hst
      rw [turn_two, rows_two_diff _ _ _ _ _ _ _ hij, rows_two_diff _ _ _ _ _ _ _ hst,
        hc s, hc t, h21 u s, h21 v t]
    · intro a b hab
      rw [← havg i j a b hij hab, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [turn_two, rows_two_diff _ _ _ _ _ _ _ hij, rows_two_same, h21 u s, h21 v s]

end JJLk.Pair.Prepare
