module
public import K3Moments
public import K5Restrict

/-! Forward smoothing requires only inclusion moments of the image of H. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset
universe u v w t
variable {E : Type u} [DecidableEq E] {Ω : Type v} {Ξ : Type w} {Λ : Type t}
  [Fintype Ω] [Fintype Ξ] [Fintype Λ]
  {k : ℕ} {H : Finset E} {m : Finset E → ℝ} {G : ℕ → ℕ → ℝ}
  {p : Ξ → ℝ} {σ : Ξ → Equiv.Perm E} {q : Λ → ℝ} {τ : Λ → Equiv.Perm E}

theorem compare (hm : profile k H m G) (hs : imageMom k H p σ q τ)
    (T : Finset E) (ht : T.card ≤ k) :
    applyLaw p σ m T = applyLaw q τ m T := by
  rw [applyLaw_profile hm p σ T ht, applyLaw_profile hm q τ T ht]
  exact C5.restrict_eq p q (fun y => H.image (σ y)) (fun z => H.image (τ z))
    hs T ht (fun X => G T.card X.card)

variable [Fintype E]

theorem smooth_forward (hm : profile k H m G) (hs : Smooth k H p σ)
    (T : Finset E) (ht : T.card ≤ k) :
    applyLaw p σ m T = uniformLaw m T :=
  compare hm hs T ht

/-- The input law need not be exchangeable within either side beyond
the stated low-order moment profile. The samples are independent. -/
theorem smooth_red {w : Ω → ℝ} {R : Ω → Finset E}
    (hm : profile k H (moment w R) G) (hs : Smooth k H p σ)
    (T : Finset E) (ht : T.card ≤ k) :
    moment (fun z : Ξ × Ω => p z.1 * w z.2)
      (fun z => (R z.2).image (σ z.1)) T =
    moment (fun z : Equiv.Perm E × Ω => uniformWeight z.1 * w z.2)
      (fun z => (R z.2).image z.1) T := by
  rw [← applyLaw_eq w R p σ, ← applyLaw_eq w R uniformWeight (fun x => x)]
  exact smooth_forward hm hs T ht

end JJLk.C3
