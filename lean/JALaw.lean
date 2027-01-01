module
public import JASpec

/-! Expectations of arbitrary one- and two-coordinate tests on a Bernoulli cube.
No division by a coin probability occurs, including at the endpoints. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.DisjointLayer
open Finset
variable {I : Type} [Fintype I]

def weight (p : ℝ) (z : I → Bool) : ℝ := ∏ i, C6.coin p (z i)

variable [DecidableEq I]

theorem factor (p : ℝ) (h : I → Bool → ℝ) :
    C6.expect (weight p) (fun z => ∏ i, h i (z i)) =
      ∏ i, ∑ b : Bool, C6.coin p b * h i b := by
  rw [Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => C6.coin p b * h i b)]
  simp only [C6.expect, weight, prod_mul_distrib]

theorem test_one (p : ℝ) (i : I) (f : Bool → ℝ) :
    C6.expect (weight p) (fun z => f (z i)) = (1-p)*f false + p*f true := by
  let h (k : I) (b : Bool) := if k = i then f b else 1
  have hh (k : I) : (∑ b : Bool, C6.coin p b * h k b) =
      if k = i then (1-p)*f false + p*f true else 1 := by
    by_cases hk : k = i <;> simp [h, hk, C6.coin, add_comm]
  have eq := factor p h
  simp only [hh] at eq
  simpa only [h, Fintype.prod_ite_eq'] using eq

theorem test_mul (p : ℝ) {i j : I} (hij : i ≠ j) (f g : Bool → ℝ) :
    C6.expect (weight p) (fun z => f (z i) * g (z j)) =
      ((1-p)*f false + p*f true) * ((1-p)*g false + p*g true) := by
  let h (k : I) (b : Bool) := (if k = i then f b else 1) * (if k = j then g b else 1)
  have hh (k : I) : (∑ b : Bool, C6.coin p b * h k b) =
      (if k = i then (1-p)*f false + p*f true else 1) *
      (if k = j then (1-p)*g false + p*g true else 1) := by
    by_cases hi : k = i
    · subst k
      simp [h, hij, C6.coin, add_comm]
    by_cases hj : k = j <;> simp [h, hi, hj, hij.symm, C6.coin, add_comm]
  have eq := factor p h
  simp only [hh] at eq
  simpa only [h, prod_mul_distrib, Fintype.prod_ite_eq'] using eq

theorem test_two (p : ℝ) {i j : I} (hij : i ≠ j) (f : Bool → Bool → ℝ) :
    C6.expect (weight p) (fun z => f (z i) (z j)) =
      (1-p)*(1-p)*f false false + (1-p)*p*f false true +
      p*(1-p)*f true false + p*p*f true true := by
  let b₀ (x : Bool) : ℝ := if x then 0 else 1
  let b₁ (x : Bool) : ℝ := if x then 1 else 0
  have h (x y : Bool) : f x y = b₀ x * f false y + b₁ x * f true y := by
    cases x <;> simp [b₀, b₁]
  calc
    _ = C6.expect (weight p) (fun z => b₀ (z i) * f false (z j)) +
        C6.expect (weight p) (fun z => b₁ (z i) * f true (z j)) := by
      unfold C6.expect
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro z _
      rw [← mul_add, ← h]
    _ = _ := by
      rw [test_mul p hij, test_mul p hij]
      simp only [b₀, b₁, Bool.false_eq_true, ite_false, ite_true]
      ring

end JJLk.Pair.DisjointLayer
