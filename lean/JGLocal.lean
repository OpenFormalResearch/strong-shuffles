module
public import JPAlgebra
public import JPBlockLaw

/-! Two-site transport restricted to the two observed rows of a grid. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Prepare
open Equiv Finset
variable {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

theorem local_push (f : M → Prog N) (F : M × N → M × N → ℝ)
    (i j : M) (a b : N) :
    (rows f).push F (i,a) (j,b) =
      ∑ s, ∑ t, F (i,s) (j,t) * (rows f).two (i,s) (j,t) (i,a) (j,b) := by
  rw [Prog.push_eq_sum, Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ i)]
  · refine sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_single_of_mem j (mem_univ j)]
    intro k _ h
    exact sum_eq_zero fun t _ => by rw [rows_two_ne _ _ _ _ _ _ _ _ _ (Or.inr h), mul_zero]
  · intro k _ h
    refine sum_eq_zero fun s _ => sum_eq_zero fun ⟨l,t⟩ _ => ?_
    rw [rows_two_ne _ _ _ _ _ _ _ _ _ (Or.inl h), mul_zero]

theorem independent_push (f : M → Prog N) (hf : ∀ i, (f i).One)
    (F : M × N → M × N → ℝ) {i j : M} (h : i ≠ j) (a b : N) :
    (rows f).push F (i,a) (j,b) =
      (∑ s, ∑ t, F (i,s) (j,t)) * ((Fintype.card N : ℝ)⁻¹ * (Fintype.card N : ℝ)⁻¹) := by
  rw [local_push, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun t _ => by
    rw [rows_two_diff _ _ _ _ _ _ _ h, hf i, hf j]

omit [Fintype N] in
theorem common_push (f : M → Prog N) (F : M × N → M × N → ℝ)
    {i : M} {c : ℝ} (hc : ∀ s t, s ≠ t → F (i,s) (i,t) = c)
    {a b : N} (h : a ≠ b) :
    (rows f).push F (i,a) (i,b) = c := by
  rw [rows_push_same, Prog.push]
  refine (C6.expect_congr _ (G := fun _ => c) ?_).trans (C6.expect_const (f i).net.norm c)
  intro t
  exact hc _ _ (((f i).σ t).symm.injective.ne h)

/-- Transpose the board after the first horizontal layer, then apply the columns. -/
def turn (f : M → Prog N) (g : N → Prog M) : Prog (N × M) :=
  ((rows f).cast (prodComm M N)).next (rows g)

/-- The unique intermediate sites are fixed by the input rows and output columns. -/
theorem turn_two (f : M → Prog N) (g : N → Prog M) (i j : M) (x y s t : N) (a b : M) :
    (turn f g).two (x,i) (y,j) (s,a) (t,b) =
      (rows f).two (i,x) (j,y) (i,s) (j,t) * (rows g).two (s,i) (t,j) (s,a) (t,b) := by
  rw [turn, Prog.next_two_push, local_push]
  simp only [Prog.cast_two, prodComm_symm, prodComm_apply, Prod.swap_prod_mk]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [sum_eq_single_of_mem j (mem_univ j)]
    intro l _ h
    rw [rows_two_ne _ _ _ _ _ _ _ _ _ (Or.inr h.symm), zero_mul]
  · intro k _ h
    exact sum_eq_zero fun l _ => by rw [rows_two_ne _ _ _ _ _ _ _ _ _ (Or.inl h.symm), zero_mul]

end JJLk.Pair.Prepare
