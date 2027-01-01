module
public import JPBlockLaw

/-! Joint tests on two different rows. No finiteness of the site type is needed. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Finset
variable {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E] (f : I → Prog E)

theorem rows_expect_joint (i j : I) (F : (f i).Ω → (f j).Ω → ℝ) (h : i ≠ j) :
    C6.expect (rows f).w (fun t => F (t i) (t j)) =
      C6.expect (f i).w (fun s => C6.expect (f j).w (F s)) := by
  classical
  let d (s u : (f i).Ω) : ℝ := if u = s then 1 else 0
  have hd (s : (f i).Ω) : C6.expect (f i).w (d s) = (f i).w s := by
    simp [C6.expect,d]
  calc
    _ = ∑ s, C6.expect (rows f).w (fun t => d s (t i) * F s (t j)) := by
      unfold C6.expect
      rw [sum_comm]
      exact sum_congr rfl (fun t _ => by simp [d])
    _ = _ := by
      refine sum_congr rfl (fun s _ => ?_)
      rw [rows_expect_mul f i j (d s) (F s) h,hd]

theorem rows_push_joint (i j : I) (F : I × E → I × E → ℝ) (a b : E) (h : i ≠ j) :
    (rows f).push F (i,a) (j,b) =
      C6.expect (f i).w (fun s => C6.expect (f j).w (fun t =>
        F (i, ((f i).σ s).symm a) (j, ((f j).σ t).symm b))) :=
  rows_expect_joint f i j (fun s t =>
    F (i, ((f i).σ s).symm a) (j, ((f j).σ t).symm b)) h

end JJLk.Pair
