module
public import JPBlock

/-! The one- and two-site laws of the independent row construction.
The factorization holds for arbitrary tests on distinct row samples. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset C6

variable {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E] (f : I → Prog E)

theorem rows_expect_prod (F : ∀ i, (f i).Ω → ℝ) :
    expect (rows f).w (fun t => ∏ i, F i (t i)) = ∏ i, expect (f i).w (F i) := by
  unfold C6.expect
  rw [Fintype.prod_sum (κ := fun i => (f i).Ω) (fun i t => (f i).w t * F i t)]
  exact sum_congr rfl (fun _ _ => (prod_mul_distrib).symm)

namespace RowBlock

def slot (i : I) (F : (f i).Ω → ℝ) (k : I) : (f k).Ω → ℝ :=
  if h : k = i then fun t => F (h ▸ t) else fun _ => 1

theorem prod_slot (i : I) (F : (f i).Ω → ℝ) (t : (rows f).Ω) :
    ∏ k, slot f i F k (t k) = F (t i) := by
  rw [prod_eq_single_of_mem i (mem_univ i)]
  · simp [slot]
  · intro k _ h
    simp [slot,h]

omit [Fintype I] in
theorem expect_slot_other (i : I) (F : (f i).Ω → ℝ) (k : I) (h : k ≠ i) :
    expect (f k).w (slot f i F k) = 1 := by
  rw [slot,dite_eq_right h]
  exact expect_const (f k).net.norm 1

theorem prod_expect_slot (i : I) (F : (f i).Ω → ℝ) :
    ∏ k, expect (f k).w (slot f i F k) = expect (f i).w F := by
  rw [prod_eq_single_of_mem i (mem_univ i) (fun k _ h => expect_slot_other f i F k h)]
  simp [slot]

end RowBlock

open RowBlock in
theorem rows_expect (i : I) (F : (f i).Ω → ℝ) :
    expect (rows f).w (fun t => F (t i)) = expect (f i).w F := by
  rw [← prod_expect_slot f i F,← rows_expect_prod]
  exact expect_congr _ (fun t => (prod_slot f i F t).symm)

open RowBlock in
theorem rows_expect_mul (i j : I) (F : (f i).Ω → ℝ) (G : (f j).Ω → ℝ) (h : i ≠ j) :
    expect (rows f).w (fun t => F (t i) * G (t j)) =
      expect (f i).w F * expect (f j).w G := by
  let H := fun k t => slot f i F k t * slot f j G k t
  have h₁ (t : (rows f).Ω) : F (t i) * G (t j) = ∏ k, H k (t k) := by
    unfold H
    rw [prod_mul_distrib,prod_slot,prod_slot]
  have h₂ (k : I) : expect (f k).w (H k) =
      expect (f k).w (slot f i F k) * expect (f k).w (slot f j G k) := by
    by_cases hi : k = i
    · subst k
      rw [expect_slot_other f j G i h,mul_one]
      exact expect_congr _ (by intro t; simp [H,slot,h])
    · rw [expect_slot_other f i F k hi,one_mul]
      exact expect_congr _ (by intro t; simp [H,slot,hi])
  rw [expect_congr (rows f).w h₁,rows_expect_prod,prod_congr rfl (fun k _ => h₂ k),
    prod_mul_distrib,prod_expect_slot,prod_expect_slot]

theorem rows_one (i : I) (x a : E) :
    (rows f).one (i,x) (i,a) = (f i).one x a := by
  unfold Prog.one
  rw [← rows_expect f i]
  exact expect_congr _ (by intro t; simp [rows_apply])

theorem rows_one_ne (i j : I) (x a : E) (h : i ≠ j) :
    (rows f).one (i,x) (j,a) = 0 := by
  unfold Prog.one
  simp [C6.expect,rows_apply,h]

theorem rows_two_same (i : I) (x y a b : E) :
    (rows f).two (i,x) (i,y) (i,a) (i,b) = (f i).two x y a b := by
  unfold Prog.two
  rw [← rows_expect f i]
  exact expect_congr _ (by intro t; simp [rows_apply])

theorem rows_two_diff (i j : I) (x y a b : E) (h : i ≠ j) :
    (rows f).two (i,x) (j,y) (i,a) (j,b) = (f i).one x a * (f j).one y b := by
  unfold Prog.two Prog.one
  rw [← rows_expect_mul f i j _ _ h]
  apply C6.expect_congr
  intro t
  by_cases h₁ : (f i).σ (t i) x = a <;> simp [rows_apply,h₁]

theorem rows_two_ne (i j k l : I) (x y a b : E) (h : i ≠ k ∨ j ≠ l) :
    (rows f).two (i,x) (j,y) (k,a) (l,b) = 0 := by
  unfold Prog.two
  rcases h with h|h <;> simp [C6.expect,rows_apply,h]

theorem rows_push_same (i : I) (F : I × E → I × E → ℝ) (a b : E) :
    (rows f).push F (i,a) (i,b) = (f i).push (fun x y => F (i,x) (i,y)) a b := by
  unfold Prog.push
  rw [← rows_expect f i]
  rfl

end JJLk.Pair
