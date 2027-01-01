module
public import JPBase

/-! Transfer operators of serial programs. No independence of two
    observations in a single program is assumed. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Prog
open Equiv Finset
variable {E D : Type} [DecidableEq E] [DecidableEq D]

theorem next_cost (P Q : Prog E) : (P.next Q).cost = P.cost + Q.cost :=
  P.net.cost_serial Q.net _ (by intros; rfl)

theorem cast_cost (P : Prog E) (e : E ≃ D) : (P.cast e).cost = P.cost := rfl

theorem cast_one (P : Prog E) (e : E ≃ D) (x a : D) :
    (P.cast e).one x a = P.one (e.symm x) (e.symm a) := by
  unfold one
  apply C6.expect_congr
  intro i
  simp [cast, e.eq_symm_apply]
  congr

theorem cast_two (P : Prog E) (e : E ≃ D) (x y a b : D) :
    (P.cast e).two x y a b = P.two (e.symm x) (e.symm y) (e.symm a) (e.symm b) := by
  unfold two
  apply C6.expect_congr
  intro i
  simp [cast, e.eq_symm_apply]
  congr

theorem cast_push (P : Prog E) (e : E ≃ D) (f : D → D → ℝ) (a b : D) :
    (P.cast e).push f a b = P.push (fun u v => f (e u) (e v)) (e.symm a) (e.symm b) := by
  rfl

theorem next_push (P Q : Prog E) (f : E → E → ℝ) (a b : E) :
    (P.next Q).push f a b = Q.push (P.push f) a b := by
  simp only [push, next, C6.expect, Finset.mul_sum]
  erw [Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    exact mul_assoc _ _ _ |>.trans (mul_left_comm _ _ _)

theorem next_two_push (P Q : Prog E) (x y a b : E) :
    (P.next Q).two x y a b = Q.push (P.two x y) a b := by
  simp only [two, next, C6.expect, push, Finset.mul_sum]
  erw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [trans_apply, (Q.σ j).eq_symm_apply]
  rw [mul_assoc, mul_left_comm]
  congr

theorem push_eq_sum [Fintype E] (P : Prog E) (f : E → E → ℝ) (a b : E) :
    P.push f a b = ∑ s, ∑ t, f s t * P.two s t a b := by
  simp only [push, two, C6.expect, Finset.mul_sum]
  conv_rhs =>
    enter [2,s]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_and, ← (P.σ i).eq_symm_apply, mul_ite, mul_comm]

theorem next_two [Fintype E] (P Q : Prog E) (x y a b : E) :
    (P.next Q).two x y a b = ∑ s, ∑ t, P.two x y s t * Q.two s t a b := by
  rw [next_two_push, push_eq_sum]

theorem next_one [Fintype E] (P Q : Prog E) (x a : E) :
    (P.next Q).one x a = ∑ s, P.one x s * Q.one s a := by
  simp only [one, next, C6.expect, Finset.sum_mul]
  erw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [trans_apply, ite_mul, mul_ite, ← (Q.σ j).eq_symm_apply]

end JJLk.Pair.Prog
