module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Product law of independent, not necessarily identically distributed, coins. -/
@[expose] public section
noncomputable section
namespace JJLk.C7
open Finset Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
def mass (p : ι → ℝ) (w : ι → Bool) : ℝ := ∏ i, coin (p i) (w i)
def hits (w : ι → Bool) : ℕ := ∑ i, (w i).toNat
def law (p : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ w : ι → Bool, if j = hits w then mass p w else 0

def weight (A B j : ℕ) : ℝ := (A.choose j : ℝ) * B.choose j
def total (A B : ℕ) : ℝ := (A+B).choose B
def hyper (A B j : ℕ) : ℝ := weight A B j / total A B

def pgf (p : ι → ℝ) : ℝ[X] := ∏ i, (C (1-p i) + C (p i) * X)
def hyperPoly (A B : ℕ) : ℝ[X] :=
  ∑ j ∈ range (B+1), C (weight A B j) * X^j

omit [DecidableEq ι] in
theorem mass_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (w : ι → Bool) :
    0 ≤ mass p w := by
  apply prod_nonneg
  intro i _
  unfold coin
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

theorem mass_sum (p : ι → ℝ) : (∑ w : ι → Bool, mass p w) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => coin (p i) b)]
  simp [coin]

theorem pgf_expand (p : ι → ℝ) :
    pgf p = ∑ w : ι → Bool, C (mass p w) * X ^ hits w := by
  let f : ι → Bool → ℝ[X] := fun i b => C (coin (p i) b) * X ^ b.toNat
  have hf (i : ι) : (∑ b : Bool, f i b) = C (1-p i) + C (p i) * X := by
    simp [f, coin, add_comm]
  unfold pgf
  simp_rw [← hf]
  rw [Fintype.prod_sum (κ := fun _ : ι => Bool) f]
  apply Finset.sum_congr rfl
  intro w _
  unfold f mass hits
  rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]

theorem pgf_coeff (p : ι → ℝ) (j : ℕ) : (pgf p).coeff j = law p j := by
  rw [pgf_expand, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, law]

theorem hyper_coeff (A B j : ℕ) : (hyperPoly A B).coeff j = weight A B j := by
  unfold hyperPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · rename_i hj
    simp [weight, Nat.choose_eq_zero_of_lt (show B < j by omega)]

theorem total_pos (A B : ℕ) : 0 < total A B := by
  unfold total
  exact_mod_cast Nat.choose_pos (show B ≤ A+B by omega)

theorem sum_weights (A B : ℕ) : (∑ j ∈ range (B+1), weight A B j) = total A B := by
  have h : (∑ j ∈ range (B+1), A.choose j * B.choose j) = (A+B).choose B := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro j hj
    rw [Nat.choose_symm (mem_range_succ_iff.mp hj)]
  unfold weight total
  exact_mod_cast h

theorem hyper_eval_one (A B : ℕ) : (hyperPoly A B).eval 1 = total A B := by
  simp [hyperPoly, eval_finsetSum, sum_weights]

omit [DecidableEq ι] in
theorem pgf_eval_one (p : ι → ℝ) : (pgf p).eval 1 = 1 := by
  simp [pgf, eval_prod]

theorem law_of_factor {A B : ℕ} {p : ι → ℝ} {c : ℝ}
    (h : hyperPoly A B = C c * pgf p) (j : ℕ) : law p j = hyper A B j := by
  have hc : total A B = c := by
    rw [← hyper_eval_one, h, eval_mul, eval_C, pgf_eval_one, mul_one]
  rw [← pgf_coeff, hyper, eq_div_iff (total_pos A B).ne', hc,
      ← hyper_coeff, h, coeff_C_mul, mul_comm]

theorem law_of_negative_roots {A B : ℕ} {r : ι → ℝ} {c : ℝ}
    (hr : ∀ i, r i < 0)
    (h : hyperPoly A B = C c * ∏ i, (X - C (r i))) :
    ∃ p : ι → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧ ∀ j, law p j = hyper A B j := by
  let p : ι → ℝ := fun i => (1-r i)⁻¹
  have he (i : ι) :
      X - C (r i) = C (1-r i) * (C (1-p i) + C (p i) * X) := by
    have hn : (1-r i) ≠ 0 := by linarith [hr i]
    have hc : (1-r i)*p i = 1 := mul_inv_cancel₀ hn
    have hd : (1-r i)*(1-p i) = -(r i) := by linarith
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, hc, hd]
    simp [sub_eq_add_neg, add_comm]
  refine ⟨p, ?_, ?_⟩
  · intro i
    have hu : 1 < 1-r i := by linarith [hr i]
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hu⟩
  · apply law_of_factor (c := c * ∏ i, (1-r i))
    rw [h]
    simp_rw [he]
    rw [prod_mul_distrib, map_mul, map_prod, mul_assoc]
    rfl

end JJLk.C7
