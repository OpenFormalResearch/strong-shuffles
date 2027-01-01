module
public import K3Rows
public import K6Bridge

@[expose] public section
noncomputable section
namespace JJLk.C7
open Finset Equiv
variable {E D Ω : Type} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
  [Fintype Ω] {k : ℕ} {p : Ω → ℝ}

theorem avg_transport (e : E ≃ D) (F : Perm D → ℝ) :
    C6.avg (fun π => F (e.permCongr π)) = C6.avg F := by
  unfold C6.avg C6.expect C6.mass
  rw [Fintype.card_congr e.permCongr]
  exact Equiv.sum_comp e.permCongr (fun π => (Fintype.card (Perm D) : ℝ)⁻¹ * F π)

theorem ku_transport (e : E ≃ D) {σ : Ω → Perm E} (hu : C6.KU k p σ) :
    C6.KU k p (fun z => e.permCongr (σ z)) := by
  intro J _ hj x F
  have ht := hu J hj (e.symm ∘ x) (fun y => F (e ∘ y))
  exact ht.trans (avg_transport e (fun π => F (π ∘ x)))

omit [Fintype E] [Fintype D] in
theorem subset_transport (e : E ≃ D) (H : Finset E) (T : Finset D) (π : Perm E) :
    T ⊆ (H.image e).image (e.permCongr π) ↔ T.image e.symm ⊆ H.image π := by
  have him : (H.image e).image (e.permCongr π) = (H.image π).image e := by
    rw [image_image, image_image]
    congr 1
    funext a
    simp
  have ht : (T.image e.symm).image e = T := by
    rw [image_image]
    simp
  rw [him]
  exact (show T ⊆ (H.image π).image e ↔
    (T.image e.symm).image e ⊆ (H.image π).image e by rw [ht]).trans
    (image_subset_image_iff e.injective)

theorem sk_transport (e : E ≃ D) {H : Finset E} {σ : Ω → Perm E}
    (hs : C6.SK k H p σ) :
    C6.SK k (H.image e) p (fun z => e.permCongr (σ z)) := by
  intro T ht
  let F : Perm D → ℝ := fun π => if T ⊆ (H.image e).image π then 1 else 0
  change C6.expect p (fun z => F (e.permCongr (σ z))) = C6.avg F
  rw [← avg_transport e]
  simp only [C6.avg, C6.expect, F, subset_transport]
  exact hs _ (card_image_le.trans ht)

def rowEquiv (I : Type) : (Bool × I) ≃ I ⊕ I where
  toFun x := if x.1 then Sum.inr x.2 else Sum.inl x.2
  invFun := Sum.elim (fun x => (false,x)) (fun x => (true,x))
  left_inv := by rintro ⟨b,x⟩; cases b <;> rfl
  right_inv := by rintro (x|x) <;> rfl

variable {I Ξ : Type} [Fintype I] [DecidableEq I] [Fintype Ξ]

theorem rowEquiv_H : (C1.H I).image (rowEquiv I) = C6.leftSet I I := by
  ext y
  cases y with
  | inl i =>
    constructor
    · intro _
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · intro _
      exact mem_image.mpr ⟨(false,i),by simp [C1.H],rfl⟩
  | inr i =>
    constructor
    · intro h
      obtain ⟨⟨b,j⟩,hb,hj⟩ := mem_image.mp h
      have hb' : b = false := (mem_filter.mp hb).2
      subst b
      cases hj
    · simp [C6.leftSet]

theorem eta_KU [Nonempty I] {σ : Ω → Perm (Bool × I)}
    {q : Ξ → ℝ} {τ : Ξ → Perm I}
    (hS : C6.SK k (C1.H I) p σ) (hq : C6.KU (k/2) q τ) :
    C6.KU (k/2) (C6.productMass p q q)
      (fun z => (C3.childPerm (τ z.2.1) (τ z.2.2)).trans (σ z.1)) := by
  let e := rowEquiv I
  have hs : C6.SK (k/2) (C6.leftSet I I) p (fun z => e.permCongr (σ z)) := by
    rw [← rowEquiv_H]
    exact sk_transport e (fun T ht => hS T (ht.trans (Nat.div_le_self _ _)))
  have hc := ku_transport e.symm (C6.combine hs hq.inverse hq.inverse).inverse
  have hh : (fun z : Ω × Ξ × Ξ => e.symm.permCongr
      (C6.combined (fun z => e.permCongr (σ z))
        (fun t => (τ t).symm) (fun t => (τ t).symm) z).symm) =
      (fun z => (C3.childPerm (τ z.2.1) (τ z.2.2)).trans (σ z.1)) := by
    funext z
    apply Equiv.ext
    rintro ⟨b,i⟩
    cases b
    · exact e.symm_apply_apply (σ z.1 (false, τ z.2.1 i))
    · exact e.symm_apply_apply (σ z.1 (true, τ z.2.2 i))
  rw [← hh]
  exact hc

end JJLk.C7
