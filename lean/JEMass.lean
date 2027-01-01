module
public import JESpec

/-! Normalization and conservation laws for any program on two rows. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Finset

variable {M : Type} [DecidableEq M]

omit [DecidableEq M] in
theorem stripe_symm (a b : Bool × M) : stripe a b = stripe b a := by
  simp [stripe, eq_comm]

theorem push_stripe_symm (P : Prog (Bool × M)) (a b : Bool × M) :
    P.push stripe a b = P.push stripe b a := by
  apply C6.expect_congr
  intro t
  exact stripe_symm _ _

theorem push_stripe_diag (P : Prog (Bool × M)) (a : Bool × M) :
    P.push stripe a a = 1 := by
  simp [Prog.push, C6.expect, stripe, P.net.norm]

theorem blockMass_diag (P : Prog (Bool × M)) (u : M) :
    blockMass P u u = 2 + 2 * P.push stripe (false,u) (true,u) := by
  simp only [blockMass, Fintype.sum_bool, push_stripe_diag,
    push_stripe_symm P (true,u) (false,u)]
  ring

variable [Fintype M]

omit [DecidableEq M] in
theorem sum_stripe (a : Bool × M) : (∑ b, stripe a b) = (Fintype.card M : ℝ) := by
  rcases a with ⟨s,u⟩
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases s <;> simp [stripe]

theorem sum_push_stripe (P : Prog (Bool × M)) (a : Bool × M) :
    (∑ b, P.push stripe a b) = (Fintype.card M : ℝ) := by
  unfold Prog.push C6.expect
  rw [sum_comm]
  calc
    _ = ∑ t, P.w t * (Fintype.card M : ℝ) := by
      refine sum_congr rfl ?_
      intro t _
      rw [← mul_sum, Equiv.sum_comp (P.σ t).symm (stripe ((P.σ t).symm a)), sum_stripe]
    _ = _ := by rw [← sum_mul, P.net.norm, one_mul]

theorem sum_blockMass (P : Prog (Bool × M)) (u : M) :
    (∑ v, blockMass P u v) = 2 * (Fintype.card M : ℝ) := by
  unfold blockMass
  rw [sum_comm]
  calc
    _ = ∑ s : Bool, ∑ b, P.push stripe (s,u) b := by
      refine sum_congr rfl ?_
      intro s _
      rw [sum_comm, Fintype.sum_prod_type]
    _ = _ := by simp [sum_push_stripe, two_mul]

end JJLk.Pair
