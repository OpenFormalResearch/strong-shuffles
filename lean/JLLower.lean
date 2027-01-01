module
public import JLPath
public import JDProg

/-! The lower bound of Janzer, Johnson and Leader, Theorem 1.4, and its
consequence for pairs. We compare the actual one-point laws with a fair
reference kernel on the same schedule. The lower bound is not new.
-/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset Real

variable {E : Type} [DecidableEq E] [Fintype E]

namespace Path

theorem uniform_test (P : Prog E) (hP : P.One) (x : E) (f : E → ℝ) :
    (∑ t, P.w t * f (P.σ t x)) = (∑ y, f y) * (Fintype.card E : ℝ)⁻¹ := by
  let δ := fun (t : P.Ω) (y : E) => if P.σ t x = y then (1 : ℝ) else 0
  have h (t : P.Ω) : f (P.σ t x) = C6.expect f (δ t) := by
    simp [C6.expect,δ]
  change C6.expect P.w (fun t => f (P.σ t x)) = _
  simp_rw [h]
  rw [C6.expect_comm P.w f δ]
  change ∑ y, f y * P.one x y = _
  simp only [hP x,← sum_mul]

theorem uniform_trace (P : Prog E) (hP : P.One) (hn : 0 < (Fintype.card E : ℝ))
    (K : E → E → ℝ) (hK : ∀ x, ∑ y, K x y = 1) :
    (∑ t, P.w t * (∑ x, K x (P.σ t x))) = 1 := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [uniform_test P hP,hK,one_mul,sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ hn.ne'

theorem tangent {n q : ℝ} (hn : 0 < n) (hq : 0 < q) :
    log n + 1 - n*q ≤ -log q := by
  have h := log_le_sub_one_of_pos (mul_pos hn hq)
  rw [log_mul hn.ne' hq.ne'] at h
  linarith

/-- Each actual permutation obeys the log-loss bound, so taking the
expectation only requires the one-point marginal of each label. -/
theorem lower (P : Prog E) (hP : P.One) (hn : 0 < (Fintype.card E : ℝ)) :
    (Fintype.card E : ℝ) * log (Fintype.card E) ≤ 2 * (P.cost : ℝ) * log 2 := by
  let n := (Fintype.card E : ℝ)
  let K := kernel P.net.a P.net.b P.net.order
  let tr := fun t => ∑ x, K x (P.σ t x)
  have htr : ∑ t, P.w t * tr t = 1 :=
    uniform_trace P hP hn K (kernel_mass P.net.a P.net.b P.net.order)
  have h (t : P.Ω) : n*(log n + 1) - n*tr t ≤ 2 * (P.cost : ℝ) * log 2 := by
    have hq := path_bound P.net.a P.net.b (P.net.bits t) P.net.order
    simp only [output,P.net.run] at hq
    calc
      _ = ∑ x, (log n + 1 - n*K x (P.σ t x)) := by
        rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
      _ ≤ ∑ x, -log (K x (P.σ t x)) :=
        sum_le_sum (fun x _ => tangent hn (hq.1 x))
      _ ≤ _ := hq.2
  have hs := sum_le_sum (s := univ)
    (fun t _ => mul_le_mul_of_nonneg_left (h t) (P.net.nonneg t))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,P.net.norm,one_mul] at hs
  have he : (∑ t, P.w t * (n*tr t)) = n := by
    simp_rw [mul_left_comm (P.w _) n]
    rw [← mul_sum,htr,mul_one]
  rw [he] at hs
  change n * log n ≤ _
  linarith

end Path

/-- The one-point lower bound applies to every positive order. -/
theorem order_lower (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n : ℝ) * log n ≤ 2 * (C0.U k n : ℝ) * log 2 := by
  obtain ⟨P,hc,hku⟩ := prog_at_cost (Fin n) k (by simpa using hn)
  have hl := Path.lower P (prog_one_of_ku P hk hku) (by simp; omega)
  rw [Fintype.card_fin] at hl hc
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (log_nonneg (by norm_num)))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)

/-- Lower half of Question 4.3, already noted after Theorem 1.5 of JJL. -/
theorem pair_lower (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * log n ≤ 2 * (C0.U 2 n : ℝ) * log 2 :=
  order_lower 2 n (by decide) (by omega)

end JJLk.Pair
