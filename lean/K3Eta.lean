module
public import K3Forward
public import K6Blocks

/-! A normalized independent pre-permutation disappears under a uniform
final shuffle. The child permutations need not themselves be uniform here. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset Equiv C1
variable {E Ω Ξ Γ I : Type} [Fintype E] [DecidableEq E] [Fintype Ω]
  [Fintype Ξ] [Fintype Γ] [Fintype I] [DecidableEq I]

theorem uniform_after (w : Γ → ℝ) (ρ : Γ → Perm E) (hw : ∑ x, w x = 1)
    (m : Finset E → ℝ) (T : Finset E) :
    uniformLaw (applyLaw w ρ m) T = uniformLaw m T := by
  let F : Perm E → Γ → ℝ := fun π z => m ((T.image π.symm).image (ρ z).symm)
  change C6.expect (C6.mass E) (fun π => C6.expect w (F π)) = _
  rw [C6.expect_comm]
  have hi (z : Γ) : C6.expect (C6.mass E) (fun π => F π z) = uniformLaw m T := by
    change C6.avg (fun π => F π z) = C6.avg (fun π => m (T.image π.symm))
    rw [← C6.avg_change (C6.before (ρ z)) (fun π => m (T.image π.symm))]
    apply congrArg C6.avg
    funext π
    unfold F
    rw [image_image]
    rfl
  simp_rw [hi]
  exact C6.expect_const hw _

def pairMass (q : Ω → ℝ) (u : Ξ → ℝ) (z : Ω × Ξ) : ℝ := q z.1 * u z.2

def pairPerm (τ : Ω → Perm I) (υ : Ξ → Perm I) (z : Ω × Ξ) : Perm (Bool × I) :=
  childPerm (τ z.1) (υ z.2)

theorem pair_norm {q : Ω → ℝ} {u : Ξ → ℝ} (hq : ∑ x, q x = 1) (hu : ∑ y, u y = 1) :
    ∑ z, pairMass q u z = 1 := by
  simp only [Fintype.sum_prod_type, pairMass, ← mul_sum, hu, mul_one, hq]

theorem row_apply (b : I → ℝ) (r : Bool) (q : Ω → ℝ) (τ : Ω → Perm I)
    (u : Ξ → ℝ) (υ : Ξ → Perm I) :
    applyLaw (pairMass q u) (pairPerm τ υ) (moment (joint b) (rowSet r)) =
      moment (jointWeight q u (joint b)) (rowLaw τ υ r) := by
  funext T
  rw [applyLaw_eq]
  simp only [moment, Fintype.sum_prod_type, pairMass, pairPerm, jointWeight, rowLaw, rowAfter,
    mul_assoc]
  rfl

omit [Fintype I] in
theorem compose_child (p : Γ → ℝ) (σ : Γ → Perm (Bool × I)) (q : Ω → ℝ)
    (τ : Ω → Perm I) (u : Ξ → ℝ) (υ : Ξ → Perm I)
    (m : Finset (Bool × I) → ℝ) (T : Finset (Bool × I)) :
    applyLaw (C6.productMass p q u)
      (fun z => (childPerm (τ z.2.1) (υ z.2.2)).trans (σ z.1)) m T =
    applyLaw p σ (applyLaw (pairMass q u) (pairPerm τ υ) m) T := by
  simp only [applyLaw, Fintype.sum_prod_type, pairMass, pairPerm, C6.productMass,
    mul_sum, mul_assoc, image_image]
  rfl

variable {k : ℕ} {q : Ω → ℝ} {τ : Ω → Perm I} {u : Ξ → ℝ} {υ : Ξ → Perm I}
  {p : Γ → ℝ} {σ : Γ → Perm (Bool × I)}

theorem eta_forward_two (b : I → ℝ) (r : Bool) (hq : C6.KU (k/2) q τ)
    (hu : C6.KU (k/2) u υ) (hs : C6.SK k (H I) p σ)
    (T : Finset (Bool × I)) (ht : T.card ≤ k) :
    applyLaw (C6.productMass p q u)
      (fun z => (childPerm (τ z.2.1) (υ z.2.2)).trans (σ z.1))
      (moment (joint b) (rowSet r)) T =
    uniformLaw (moment (joint b) (rowSet r)) T := by
  obtain ⟨_,hm⟩ := row_profile (k := k) b r hq hu
  rw [compose_child, row_apply, smooth_forward hm (show Smooth k (H I) p σ from hs) T ht,
    ← row_apply]
  exact uniform_after _ _ (pair_norm hq.norm hu.norm) _ _

theorem eta_forward (b : I → ℝ) (r : Bool) (hq : C6.KU (k/2) q τ)
    (hs : C6.SK k (H I) p σ) (T : Finset (Bool × I)) (ht : T.card ≤ k) :
    applyLaw (C6.productMass p q q)
      (fun z => (childPerm (τ z.2.1) (τ z.2.2)).trans (σ z.1))
      (moment (joint b) (rowSet r)) T =
    uniformLaw (moment (joint b) (rowSet r)) T :=
  eta_forward_two b r hq hq hs T ht

end JJLk.C3
