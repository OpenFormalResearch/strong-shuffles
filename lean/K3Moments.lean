module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A forward shuffle tests the inverse image of the specified positions. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset
universe u v w t
variable {E : Type u} [DecidableEq E] {Ω : Type v} {Ξ : Type w} {Λ : Type t}
  [Fintype Ω] [Fintype Ξ] [Fintype Λ]

def moment (w : Ω → ℝ) (R : Ω → Finset E) (T : Finset E) : ℝ :=
  ∑ x, w x * (if T ⊆ R x then (1 : ℝ) else 0)

def profile (k : ℕ) (H : Finset E) (m : Finset E → ℝ) (G : ℕ → ℕ → ℝ) : Prop :=
  ∀ T : Finset E, T.card ≤ k → m T = G T.card (T ∩ H).card

def applyLaw (p : Ξ → ℝ) (σ : Ξ → Equiv.Perm E) (m : Finset E → ℝ)
    (T : Finset E) : ℝ :=
  ∑ y, p y * m (T.image (σ y).symm)

def imageMom (k : ℕ) (H : Finset E) (p : Ξ → ℝ) (σ : Ξ → Equiv.Perm E)
    (q : Λ → ℝ) (τ : Λ → Equiv.Perm E) : Prop :=
  ∀ T : Finset E, T.card ≤ k →
    moment p (fun y => H.image (σ y)) T = moment q (fun z => H.image (τ z)) T

theorem pull_subset (π : Equiv.Perm E) (T R : Finset E) :
    T.image π.symm ⊆ R ↔ T ⊆ R.image π := by
  constructor
  · intro h x hx
    exact mem_image.mpr ⟨π.symm x, h (mem_image_of_mem _ hx), π.apply_symm_apply _⟩
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (h hy)
    simpa using hz

theorem pull_cap (π : Equiv.Perm E) (T H : Finset E) :
    ((T.image π.symm) ∩ H).card = (T ∩ H.image π).card := by
  rw [← card_image_of_injective ((T.image π.symm) ∩ H) π.injective,
    image_inter _ _ π.injective, image_image]
  simp

theorem applyLaw_eq (w : Ω → ℝ) (R : Ω → Finset E) (p : Ξ → ℝ)
    (σ : Ξ → Equiv.Perm E) (T : Finset E) :
    applyLaw p σ (moment w R) T =
      moment (fun z : Ξ × Ω => p z.1 * w z.2)
        (fun z => (R z.2).image (σ z.1)) T := by
  simp only [applyLaw, moment, Fintype.sum_prod_type, mul_sum, pull_subset, mul_assoc]

theorem applyLaw_profile {k : ℕ} {H : Finset E} {m : Finset E → ℝ}
    {G : ℕ → ℕ → ℝ} (hm : profile k H m G) (p : Ξ → ℝ) (σ : Ξ → Equiv.Perm E)
    (T : Finset E) (ht : T.card ≤ k) :
    applyLaw p σ m T = ∑ y, p y * G T.card (T ∩ H.image (σ y)).card := by
  unfold applyLaw
  refine sum_congr rfl (fun y _ => ?_)
  have hc := card_image_of_injective T (σ y).symm.injective
  rw [hm _ (hc.le.trans ht), hc, pull_cap]

variable [Fintype E]

def uniformWeight (_π : Equiv.Perm E) : ℝ :=
  (Fintype.card (Equiv.Perm E) : ℝ)⁻¹

def uniformLaw (m : Finset E → ℝ) : Finset E → ℝ :=
  applyLaw uniformWeight (fun π => π) m

def Smooth (k : ℕ) (H : Finset E) (p : Ξ → ℝ) (σ : Ξ → Equiv.Perm E) : Prop :=
  imageMom k H p σ uniformWeight (fun π => π)

end JJLk.C3
