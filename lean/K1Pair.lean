module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! Independent complementary indicators followed by an independent fair swap. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset

abbrev Trial := Bool × Bool × Bool

def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def mass (p : ℝ) (z : Trial) := bern p z.1 * bern (1-p) z.2.1 * (1/2)
def red (d : Bool) (z : Trial) : Bool := if d = z.2.2 then z.1 else z.2.1

theorem bern_nonneg {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (b : Bool) :
    0 ≤ bern p b := by cases b <;> simp [bern,hp,hu]

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (z : Trial) :
    0 ≤ mass p z :=
  mul_nonneg (mul_nonneg (bern_nonneg hp hu _)
    (bern_nonneg (by linarith) (by linarith) _)) (by norm_num)

theorem mass_sum (p : ℝ) : (∑ z : Trial, mass p z) = 1 := by
  simp [Fintype.sum_prod_type,mass,bern]
  ring

theorem red_marginal (p : ℝ) (d b : Bool) :
    (∑ z : Trial, if red d z = b then mass p z else 0) = 1/2 := by
  cases d <;> cases b <;> simp [Fintype.sum_prod_type,mass,bern,red] <;> ring

theorem red_count (z : Trial) :
    (red false z).toNat + (red true z).toNat = z.1.toNat + z.2.1.toNat := by
  rcases z with ⟨x,y,t⟩
  cases t <;> simp [red,add_comm]

theorem both_red (p : ℝ) :
    (∑ z : Trial, if red false z = true ∧ red true z = true then mass p z else 0) =
      p*(1-p) := by
  simp [Fintype.sum_prod_type,mass,bern,red]
  ring

end JJLk.C1
