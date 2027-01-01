module
public import JPBase

/-! A common bias for all full batches of matched row pairs. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair

/-- Discarding the incomplete batch loses at most a fraction 1/m. -/
private theorem batch_capacity (m k g n : ℕ) (hm : 4 ≤ m) (hg : g = m*(m-1))
    (hn : n = 2*k) (hbig : m^4 ≤ n) :
    k*(m-1) ≤ (k/g*g)*m := by
  have hgpos : 0 < g := by
    rw [hg]
    exact Nat.mul_pos (by omega) (by omega)
  have hkg : m*g ≤ k := by
    have h : 2*(m*g) ≤ m^4 := by
      rw [hg]
      calc
        _ = (2*m)*(m*(m-1)) := by ring
        _ ≤ (m*m)*(m*m) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
          (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring
    omega
  have hr : (k%g)*m ≤ k :=
    (Nat.mul_le_mul_right m (Nat.mod_lt k hgpos).le).trans ((Nat.mul_comm g m).trans_le hkg)
  have hs := congrArg (fun z => z*m) (Nat.mod_add_div k g)
  rw [Nat.add_mul,Nat.mul_comm g] at hs
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem choose_bias (m k g n : ℕ) (hm : 4 ≤ m) (hg : g = m*(m-1))
    (hn : n = 2*k) (hbig : m^4 ≤ n) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (let A := ((k/g:ℕ):ℝ)*(g:ℝ)*p
       A*(2 / ((n:ℝ)*((n:ℝ)-1))) =
        ((n:ℝ) - 2*A/((m:ℝ)-1))*(n:ℝ)⁻¹*(n:ℝ)⁻¹) := by
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hn1 : 1 < (n:ℝ) := by
    exact_mod_cast (show 1 < n from lt_of_lt_of_le (by decide : 1 < 4^4)
      ((Nat.pow_le_pow_left hm 4).trans hbig))
  have hm0 : 0 < (m:ℝ) := zero_lt_one.trans hm1
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans hn1
  have hm' := sub_pos.mpr hm1
  have hn' := sub_pos.mpr hn1
  have hmn : 0 < (m:ℝ)*n - 1 :=
    sub_pos.mpr (hm1.trans (lt_mul_of_one_lt_right hm0 hn1))
  have hnk : (n:ℝ) = 2*(k:ℝ) := by exact_mod_cast hn
  let B := ((k/g:ℕ):ℝ)*(g:ℝ)
  let A := (n:ℝ)*(m-1)*(n-1)/(2*((m:ℝ)*n-1))
  have hA : 0 < A := by unfold A; positivity
  have hcap : (k:ℝ)*(m-1) ≤ B*m := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (batch_capacity m k g n hm hg hn hbig)
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,
      Nat.cast_mul,Nat.cast_mul] at h
    exact h
  have hAB : A ≤ B := by
    refine le_trans (b := (k:ℝ)*(m-1)/m) ?_ ((div_le_iff₀ hm0).mpr hcap)
    unfold A
    rw [div_le_div_iff₀ (by positivity) hm0]
    calc
      _ = (k:ℝ)*(m-1)*2*(m*(n-1)) := by rw [hnk]; ring
      _ ≤ (k:ℝ)*(m-1)*2*(m*n-1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_sub,mul_one]
        exact sub_le_sub_left hm1.le _
      _ = _ := by ring
  have hB : 0 < B := hA.trans_le hAB
  refine ⟨A/B,div_nonneg hA.le hB.le,(div_le_one hB).mpr hAB,?_⟩
  change B*(A/B)*(2 / ((n:ℝ)*((n:ℝ)-1))) =
      ((n:ℝ) - 2*(B*(A/B))/((m:ℝ)-1))*(n:ℝ)⁻¹*(n:ℝ)⁻¹
  rw [mul_div_cancel₀ A hB.ne']
  unfold A
  field_simp [hmn.ne']
  rw [mul_comm (n:ℝ) (m:ℝ),eq_sub_iff_add_eq,← add_div,div_eq_iff hmn.ne']
  ring

end JJLk.Pair
