module
public import JLLower
public import JRRate

/-! Combining the unconditional lower bound of Janzer, Johnson and Leader
with a uniform upper bound. Any proof of the grid recurrence suffices for
the final two-sided asymptotic statement.
-/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Real Filter Asymptotics

/-- Real-valued bounds for positive n ≥ 2, with the constants displayed. -/
theorem pair_sandwich {D n : ℕ} (hn : 2 ≤ n) (hu : C0.U 2 n ≤ D*n*n.log2) :
    (n : ℝ) * log n / (2 * log 2) ≤ (C0.U 2 n : ℝ) ∧
    (C0.U 2 n : ℝ) ≤ (D : ℝ) / log 2 * (n * log (n : ℝ)) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  constructor
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 2 * log 2)).mpr
    exact (pair_lower n hn).trans_eq (by ring)
  · have hp : (2 : ℝ)^n.log2 ≤ n := by
      exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0)
    have he := log_le_log (by positivity) hp
    rw [log_pow] at he
    have hlog := (le_div_iff₀ hl).mpr he
    calc
      _ ≤ (D:ℝ)*n*n.log2 := by exact_mod_cast hu
      _ ≤ (D:ℝ)*n*(log n / log 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring

/-- The original asymptotic formulation, for any uniform upper coefficient. -/
theorem pair_theta_of_upper {D : ℕ}
    (h : ∀ n : ℕ, 2 ≤ n → C0.U 2 n ≤ D*n*n.log2) :
    (fun n : ℕ => (C0.U 2 n : ℝ)) =Θ[atTop] (fun n => (n : ℝ) * log n) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hnlog (n : ℕ) (hn : 2 ≤ n) : 0 ≤ (n : ℝ) * log n := by
    have ho : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact mul_nonneg (by positivity) (log_nonneg ho)
  constructor
  · apply IsBigO.of_bound ((D : ℝ) / log 2)
    refine (eventually_ge_atTop 2).mono (fun n hn => ?_)
    rw [norm_of_nonneg (hnlog n hn),norm_of_nonneg (Nat.cast_nonneg _)]
    exact (pair_sandwich hn (h n hn)).2
  · apply IsBigO.of_bound (2 * log 2)
    refine (eventually_ge_atTop 2).mono (fun n hn => ?_)
    rw [norm_of_nonneg (hnlog n hn),norm_of_nonneg (Nat.cast_nonneg _),mul_comm (2 * log 2)]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 2 * log 2)).mp (pair_sandwich hn (h n hn)).1

/-- Question 4.3, conditional only on the two-point grid construction. -/
theorem pair_theta_of_grid {C : ℕ} (h : GridStep C) :
    (fun n : ℕ => (C0.U 2 n : ℝ)) =Θ[atTop] (fun n => (n : ℝ) * log n) := by
  obtain ⟨_,_,hu⟩ := pair_upper_of_grid h
  exact pair_theta_of_upper hu

end JJLk.Pair
