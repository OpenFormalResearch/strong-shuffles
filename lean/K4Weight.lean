module
public import K4Tail
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
A finite real-valued estimate equivalent to the binary entropy bound
at the optimizing parameter. No asymptotic limit is assumed.
-/

@[expose] public section
noncomputable section
namespace JJLk.C4
open Finset

theorem weight_mono {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1-p)
    {i m a : ℕ} (hi : i ≤ m) (hm : m ≤ a) :
    p^m*(1-p)^(a-m) ≤ p^i*(1-p)^(a-i) := by
  have hq0 : 0 ≤ 1-p := hp.trans hq
  have hpow := pow_le_pow_left₀ hp hq (m-i)
  calc
    _ = p^i*p^(m-i)*(1-p)^(a-m) := by
      rw [← pow_add,show i+(m-i) = m by omega]
    _ ≤ p^i*(1-p)^(m-i)*(1-p)^(a-m) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (pow_nonneg hp _)) (pow_nonneg hq0 _)
    _ = _ := by rw [mul_assoc,← pow_add,show m-i+(a-m) = a-i by omega]

theorem weighted_tail {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1-p)
    {m a : ℕ} (hm : m ≤ a) :
    ((∑ i ∈ range (m+1), a.choose i : ℕ) : ℝ) * (p^m*(1-p)^(a-m)) ≤ 1 := by
  have hq0 : 0 ≤ 1-p := hp.trans hq
  rw [Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ i ∈ range (m+1), p^i*(1-p)^(a-i)*(a.choose i:ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (weight_mono hp hq (mem_range_succ_iff.mp hi) hm)
        (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ range (a+1), p^i*(1-p)^(a-i)*(a.choose i:ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm))
      intro i _ _
      positivity
    _ = 1 := by rw [← add_pow,show p+(1-p) = 1 by ring,one_pow]

variable {F W : ℕ → ℕ → ℕ}

theorem entropy_cost (h1 : FirstCost (W 1))
    (hstep : ∀ j : ℕ, 1 < j → ShortStep (F j) (W (j/2)) (W j))
    (k : ℕ) (hk : 1 ≤ k) (hs : Splice (W k)) (n : ℕ) (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1-p) (hm : 2*k.log2+1 ≤ n.log2) :
    (W k n : ℝ) * (p^(2*k.log2+1)*(1-p)^(n.log2-(2*k.log2+1))) ≤ 6*(n:ℝ) := by
  let m := 2*k.log2+1
  let a := n.log2
  let v := p^m*(1-p)^(a-m)
  let T := ∑ i ∈ range (m+1), a.choose i
  have hq0 : 0 ≤ 1-p := hp.trans hq
  have hv : 0 ≤ v := mul_nonneg (pow_nonneg hp _) (pow_nonneg hq0 _)
  have hnat : W k n ≤ 6*n*T := bin_tail h1 hstep k hk hs n hn
  have hr : (W k n:ℝ) ≤ 6*(n:ℝ)*(T:ℝ) := by exact_mod_cast hnat
  have hw : (T:ℝ)*v ≤ 1 := weighted_tail hp hq hm
  calc
    _ ≤ 6*(n:ℝ)*(T:ℝ)*v := mul_le_mul_of_nonneg_right hr hv
    _ = 6*(n:ℝ)*((T:ℝ)*v) := mul_assoc _ _ _
    _ ≤ 6*(n:ℝ)*1 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := mul_one _

/-- Taking p=m/a gives 6n times the reciprocal binomial weight.
The assumptions force 0 < p ≤ 1/2 and a positive denominator. -/
theorem entropy_optimal (h1 : FirstCost (W 1))
    (hstep : ∀ j : ℕ, 1 < j → ShortStep (F j) (W (j/2)) (W j))
    (k : ℕ) (hk : 1 ≤ k) (hs : Splice (W k)) (n : ℕ) (hn : 1 ≤ n)
    (hm : 2*(2*k.log2+1) ≤ n.log2) :
    let m := 2*k.log2+1
    let a := n.log2
    let p := (m:ℝ)/(a:ℝ)
    (W k n:ℝ) ≤ 6*(n:ℝ)/(p^m*(1-p)^(a-m)) := by
  let m := 2*k.log2+1
  let a := n.log2
  let p := (m:ℝ)/(a:ℝ)
  have hma : 2*m ≤ a := hm
  have hm0 : 0 < m := Nat.zero_lt_succ _
  have ha0 : 0 < a := by omega
  have hp : 0 < p := by unfold p; positivity
  have hq : p ≤ 1-p := by
    have hr : 2*(m:ℝ) ≤ (a:ℝ) := by exact_mod_cast hma
    have hv : 2*p ≤ 1 := by
      unfold p
      rw [← mul_div_assoc]
      exact (div_le_one (by positivity : 0 < (a:ℝ))).mpr hr
    linarith
  have hq0 : 0 < 1-p := hp.trans_le hq
  have hpos : 0 < p^m*(1-p)^(a-m) := mul_pos (pow_pos hp _) (pow_pos hq0 _)
  exact (le_div_iff₀ hpos).mpr (entropy_cost h1 hstep k hk hs n hn hp.le hq (by omega))

end JJLk.C4
