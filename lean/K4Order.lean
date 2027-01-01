module
public import K4Dyadic

/-!
Order reduction by either predecessor or halving. The coefficient
calculation tracks C+c so that a step exactly doubles it.
-/

@[expose] public section
namespace JJLk.C4

variable {S U : ℕ → ℕ → ℕ} {r parent : ℕ → ℕ} {b c C : ℕ}

/-- Inputs of order up to b have a linear logarithmic estimate.
Above b the same construction is used with the specified lower order. -/
structure OrderCost (S U : ℕ → ℕ → ℕ) (parent : ℕ → ℕ) (b C c : ℕ) : Prop where
  small : ∀ k : ℕ, 1 ≤ k → k ≤ b → Dyadic (U k) C 1
  reduce : ∀ k : ℕ, b < k → StepCost (S k) (U (parent k)) (U k) c

structure Depth (parent r : ℕ → ℕ) (b : ℕ) : Prop where
  small : ∀ k : ℕ, 1 ≤ k → k ≤ b → r k = 0
  reduce : ∀ k : ℕ, b < k → 1 ≤ parent k ∧ parent k < k ∧ r k = r (parent k)+1

theorem cost_by_depth (hc : OrderCost S U parent b C c) (hr : Depth parent r b)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : ℕ, D+c = (C+c)*2^(r k) ∧ Dyadic (U k) D (2*r k+1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hlo : k ≤ b
    · rw [hr.small k hk hlo]
      exact ⟨C,by simp,hc.small k hk hlo⟩
    have hb : b < k := by omega
    obtain ⟨hpos,hlt,hdepth⟩ := hr.reduce k hb
    obtain ⟨D,hd,hdy⟩ := ih (parent k) hlt hpos
    refine ⟨2*D+c,?_,?_⟩
    · rw [hdepth,Nat.pow_add_one,← Nat.mul_assoc,← hd]
      omega
    · rw [show 2*r k+1 = (2*r (parent k)+1)+2 by omega]
      exact (hc.reduce k hb).raise hdy

theorem dyadic_by_depth (hc : OrderCost S U parent b C c) (hr : Depth parent r b)
    (k : ℕ) (hk : 1 ≤ k) :
    Dyadic (U k) ((C+c)*2^(r k)) (2*r k+1) := by
  obtain ⟨D,hd,hdy⟩ := cost_by_depth hc hr k hk
  exact hdy.enlarge (by omega)

/-- Baseline order drop k ↦ k-1. -/
theorem predecessor_depth : Depth (fun k => k-1) (fun k => k-1) 1 := by
  constructor
  · intro k hk hlo
    omega
  · intro k hk
    omega

theorem predecessor_dyadic (hc : OrderCost S U (fun k => k-1) 1 C c)
    (k : ℕ) (hk : 1 ≤ k) :
    Dyadic (U k) ((C+c)*2^(k-1)) (2*k-1) := by
  rw [show 2*k-1 = 2*(k-1)+1 by omega]
  exact dyadic_by_depth hc predecessor_depth k hk

/-- Halving stops below a dyadic threshold. Taking e=1 uses order one,
and taking e=2 uses orders one through three as base cases. -/
theorem halving_depth (e : ℕ) (he : 1 ≤ e) :
    Depth (fun k => k/2) (fun k => k.log2+1-e) (2^e-1) := by
  constructor
  · intro k hk hlo
    have he0 := Nat.two_pow_pos e
    have hlog : k.log2 < e := (Nat.log2_lt (by omega : k ≠ 0)).mpr (by omega)
    change k.log2+1-e = 0
    omega
  · intro k hk
    have hpow : 2 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    have hk2 : 2 ≤ k := by omega
    have hlog : e ≤ k.log2 := (Nat.le_log2 (by omega : k ≠ 0)).mpr (by omega)
    have heq : k.log2 = (k/2).log2 + 1 := by
      rw [Nat.log2_def k, ite_eq_left hk2]
    change 1 ≤ k/2 ∧ k/2 < k ∧ k.log2+1-e = (k/2).log2+1-e+1
    omega

theorem halving_dyadic (hc : OrderCost S U (fun k => k/2) 1 C c)
    (k : ℕ) (hk : 1 ≤ k) :
    Dyadic (U k) ((C+c)*2^k.log2) (2*k.log2+1) := by
  simpa only [Nat.add_sub_cancel] using
    dyadic_by_depth hc (halving_depth 1 (Nat.le_refl _)) k hk

theorem halving_from_three (hc : OrderCost S U (fun k => k/2) 3 C c)
    (k : ℕ) (hk : 1 ≤ k) :
    Dyadic (U k) ((C+c)*2^(k.log2-1)) (2*(k.log2-1)+1) := by
  have h := dyadic_by_depth hc (halving_depth 2 (by decide)) k hk
  change Dyadic (U k) ((C+c)*2^(k.log2+1-2)) (2*(k.log2+1-2)+1) at h
  rwa [show k.log2+1-2 = k.log2-1 by omega] at h

/-- The order-dependent coefficient grows at most linearly in k. -/
theorem halving_linear (hc : OrderCost S U (fun k => k/2) 1 C c)
    (k : ℕ) (hk : 1 ≤ k) :
    Dyadic (U k) ((C+c)*k) (2*k.log2+1) :=
  (halving_dyadic hc k hk).enlarge (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega)))

end JJLk.C4
