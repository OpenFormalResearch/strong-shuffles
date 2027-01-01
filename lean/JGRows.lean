module
public import JGLocal

/-! After the last horizontal layer the law on distinct sites depends
    only on equality of their second coordinates. The last vertical
    layer exchanges that statistic for equality of first coordinates. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Prepare
open Equiv Finset
variable {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

omit [Fintype M] [DecidableEq M] in
theorem column_sum (F : N × M → N × M → ℝ) (A B : ℝ)
    (hA : ∀ (s t : N) (a b : M), s ≠ t → F (s,a) (t,b) = A)
    (hB : ∀ a b : M, a ≠ b → ∑ s, F (s,a) (s,b) = B)
    (a b : M) (hab : a ≠ b) :
    ∑ s, ∑ t, F (s,a) (t,b) = (∑ s : N, ∑ t : N, if s = t then 0 else A) + B := by
  rw [← hB a b hab, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ t : N, ((if s = t then 0 else A) + (if s = t then F (s,a) (s,b) else 0)) := by
      refine sum_congr rfl fun t _ => ?_
      by_cases hst : s = t
      · subst t
        simp
      · simp [hst, hA _ _ _ _ hst]
    _ = _ := by simp [sum_add_distrib]

theorem horizontal (row1 : Prog N) (hr : row1.One) (F : N × M → N × M → ℝ) (A B : ℝ)
    (hA : ∀ (s t : N) (a b : M), s ≠ t → F (s,a) (t,b) = A)
    (hB : ∀ a b : M, a ≠ b → ∑ s, F (s,a) (s,b) = B) :
    let G := ((rows (fun _ : M => row1)).cast (prodComm M N)).push F
    ∃ D : ℝ, ∀ x y : N × M, x ≠ y → G x y = if x.2 = y.2 then A else D := by
  refine ⟨((∑ s : N, ∑ t : N, if s = t then 0 else A) + B) *
    ((Fintype.card N : ℝ)⁻¹ * (Fintype.card N : ℝ)⁻¹), ?_⟩
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  simp only [Prog.cast_push, prodComm_symm, prodComm_apply, Prod.swap_prod_mk]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left (by simp)]
    have hst : s ≠ t := fun he => h (Prod.ext he rfl)
    exact common_push _ _ (fun i j hij => hA i j a a hij) hst
  · rw [ite_eq_right hab, independent_push _ (fun _ => hr) _ hab]
    exact congrArg (fun z => z * ((Fintype.card N : ℝ)⁻¹ * (Fintype.card N : ℝ)⁻¹))
      (column_sum F A B hA hB a b hab)

theorem vertical (col1 : Prog M) (hk : col1.One) (G : N × M → N × M → ℝ) (A D : ℝ)
    (hG : ∀ x y : N × M, x ≠ y → G x y = if x.2 = y.2 then A else D) :
    ∃ c d : ℝ, ∀ u v : N × M, u ≠ v →
      (rows (fun _ : N => col1)).push G u v = c + d * (if u.1 = v.1 then 1 else 0) := by
  let c : ℝ := (∑ a : M, ∑ b : M, if a = b then A else D) *
    ((Fintype.card M : ℝ)⁻¹ * (Fintype.card M : ℝ)⁻¹)
  refine ⟨c, D - c, ?_⟩
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  dsimp only
  by_cases hst : s = t
  · subst t
    have hab : a ≠ b := fun he => h (Prod.ext rfl he)
    rw [ite_eq_left (by simp), mul_one, add_sub_cancel]
    refine common_push _ _ ?_ hab
    intro i j hij
    rw [hG (s,i) (s,j) (fun he => hij (congrArg Prod.snd he))]
    exact ite_eq_right hij
  · rw [ite_eq_right hst, mul_zero, add_zero, independent_push _ (fun _ => hk) _ hst]
    unfold c
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      hG (s,i) (t,j) (fun he => hst (congrArg Prod.fst he))

end JJLk.Pair.Prepare
