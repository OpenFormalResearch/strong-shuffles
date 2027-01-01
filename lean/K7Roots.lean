module
public import K7Law
public import K7Rolle

/-! Rolle's theorem turns an iterated derivative into a polynomial whose roots
are the desired probabilities themselves. -/
@[expose] public section
noncomputable section
namespace JJLk.C7
open Finset Polynomial

def seed (A B : ℕ) : ℝ[X] := (X - C (1 : ℝ)) ^ B * X ^ A

def kernel (A B : ℕ) : ℝ[X] :=
  ∑ j ∈ range (B+1), C (weight A B j) * X^(B-j) * (X-C (1:ℝ))^j

theorem deriv_splits {f : ℝ[X]} (h : f.Splits) : f.derivative.Splits := by
  apply splits_iff_card_roots.mpr
  refine le_antisymm (card_roots' _) ?_
  have hd := card_roots_le_derivative f
  rw [← h.natDegree_eq_card_roots] at hd
  rw [natDegree_derivative]
  omega

theorem iter_splits {f : ℝ[X]} (h : f.Splits) (n : ℕ) :
    (derivative^[n] f).Splits := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact deriv_splits ih

theorem iter_deg (f : ℝ[X]) (n : ℕ) : (derivative^[n] f).natDegree = f.natDegree - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', natDegree_derivative, ih]
    omega

theorem factor_coeff (A B k : ℕ) (hk : k ≤ B) :
    B.descFactorial (B-k) * A.descFactorial k = B.factorial * A.choose k := by
  have hb := Nat.factorial_mul_descFactorial (show B-k ≤ B by omega)
  rw [show B-(B-k) = k by omega] at hb
  rw [Nat.descFactorial_eq_factorial_mul_choose A k, ← hb]
  ring

theorem rodrigues {A B : ℕ} (h : B ≤ A) :
    derivative^[B] (seed A B) = (B.factorial : ℝ[X]) * X^(A-B) * kernel A B := by
  unfold seed kernel
  rw [iterate_derivative_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ B := mem_range_succ_iff.mp hj
  rw [iterate_derivative_X_sub_pow, iterate_derivative_X_pow_eq_natCast_mul,
    show B-(B-j) = j by omega, show A-j = A-B+(B-j) by omega, pow_add]
  have hc : (B.descFactorial (B-j) : ℝ[X]) * A.descFactorial j =
      (B.factorial : ℝ[X]) * A.choose j := by
    exact_mod_cast factor_coeff A B j hj'
  unfold weight
  rw [map_mul, map_natCast, map_natCast, nsmul_eq_mul, nsmul_eq_mul]
  calc
    _ = (B.descFactorial (B-j) : ℝ[X]) * (A.descFactorial j : ℝ[X]) *
      ((B.choose j : ℝ[X]) * X^(A-B) * X^(B-j) * (X-C (1 : ℝ))^j) := by ring
    _ = _ := by rw [hc]; ring

theorem kernel_zero {A B : ℕ} (h : B ≤ A) : (kernel A B).eval 0 ≠ 0 := by
  unfold kernel
  rw [eval_finsetSum, sum_eq_single_of_mem B (mem_range.mpr (Nat.lt_succ_self B))]
  · have ha : (A.choose B : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    simp [eval_mul, eval_pow, weight, ha]
  · intro j hj hne
    have hlt : j < B := lt_of_le_of_ne (mem_range_succ_iff.mp hj) hne
    simp [eval_mul, eval_pow, zero_pow (Nat.sub_ne_zero_of_lt hlt)]

theorem kernel_ne_zero {A B : ℕ} (h : B ≤ A) : kernel A B ≠ 0 := by
  intro he
  apply kernel_zero h
  rw [he, eval_zero]

theorem kernel_split {A B : ℕ} (h : B ≤ A) : (kernel A B).Splits := by
  have hs : (seed A B).Splits := ((Splits.X_sub_C (1:ℝ)).pow B).mul (Splits.X_pow A)
  have hh := iter_splits hs B
  have hf : (B.factorial : ℝ[X]) ≠ 0 := by exact_mod_cast B.factorial_ne_zero
  rw [rodrigues h] at hh
  exact ((splits_mul (mul_ne_zero hf (pow_ne_zero _ X_ne_zero)) (kernel_ne_zero h)).mp hh).2

theorem kernel_degree {A B : ℕ} (h : B ≤ A) : (kernel A B).natDegree = B := by
  have hf : (B.factorial : ℝ[X]) ≠ 0 := by exact_mod_cast B.factorial_ne_zero
  have hd := iter_deg (seed A B) B
  rw [rodrigues h, natDegree_mul (mul_ne_zero hf (pow_ne_zero _ X_ne_zero))
    (kernel_ne_zero h), natDegree_mul hf (pow_ne_zero _ X_ne_zero),
    natDegree_natCast, natDegree_X_pow, seed, natDegree_mul
    (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ X_ne_zero),
    natDegree_pow, natDegree_X_sub_C, natDegree_X_pow] at hd
  omega

theorem kernel_card {A B : ℕ} (h : B ≤ A) : (kernel A B).roots.card = B :=
  (kernel_split h).natDegree_eq_card_roots.symm.trans (kernel_degree h)

theorem hyper_eval_pos (A B : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < (hyperPoly A B).eval t := by
  unfold hyperPoly
  rw [eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  apply sum_pos'
  · intro j _
    unfold weight
    positivity
  · exact ⟨0, by simp, by simp [weight]⟩

theorem kernel_eval (A B : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (kernel A B).eval x = x^B * (hyperPoly A B).eval ((x-1)/x) := by
  unfold kernel hyperPoly
  rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ B := mem_range_succ_iff.mp hj
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, div_pow]
  rw [show x^B = x^(B-j)*x^j by rw [← pow_add, Nat.sub_add_cancel hj']]
  field_simp

theorem kernel_root {A B : ℕ} (h : B ≤ A) {x : ℝ} (hx : x ∈ (kernel A B).roots) :
    0 < x ∧ x < 1 := by
  have hz : (kernel A B).eval x = 0 := (mem_roots (kernel_ne_zero h)).mp hx
  have hn : x ≠ 0 := by
    intro he
    rw [he] at hz
    exact kernel_zero h hz
  rw [kernel_eval _ _ hn] at hz
  have ht : (x-1)/x < 0 := by
    by_contra! he
    exact (mul_ne_zero (pow_ne_zero _ hn) (hyper_eval_pos A B he).ne') hz
  have hp : 0 < x := by
    by_contra! he
    exact (not_lt_of_ge (div_nonneg_of_nonpos (by linarith) he)) ht
  exact ⟨hp, by
    have := div_neg_iff.mp ht
    rcases this with hneg | hneg <;> rcases hneg with ⟨h1,h2⟩ <;> linarith⟩

end JJLk.C7
