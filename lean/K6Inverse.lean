module
public import K6Core
/-! Inverse observations follow by transposing each ordered transition. -/
@[expose] public section
noncomputable section
namespace JJLk.C6
open Equiv Finset
variable {E Ω I : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [Fintype I]
  {k : ℕ} {w : Ω → ℝ} {σ : Ω → Perm E}

theorem KU.inverse_list (h : KU k w σ)
    (hk : Fintype.card I ≤ k) (x : I → E) (F : (I → E) → ℝ) :
    expect w (fun t => F ((σ t).symm ∘ x)) =
    avg (fun p => F (p.symm ∘ x)) := by
  classical
  let δ := fun (p : Perm E) (y : I → E) => if p ∘ y = x then (1 : ℝ) else 0
  have expan (p : Perm E) : F (p.symm ∘ x) = expect F (δ p) := by
    have hi (y : I → E) : p ∘ y = x ↔ y = p.symm ∘ x := by
      constructor
      · intro he
        funext i
        exact (p.eq_symm_apply).mpr (congrFun he i)
      · rintro rfl
        funext i
        exact p.apply_symm_apply _
    simp [expect,δ,hi]
  unfold avg
  simp_rw [expan]
  rw [expect_comm w F (fun t => δ (σ t)), expect_comm (mass E) F δ]
  exact expect_congr F (fun y => h.ordered hk y x)

theorem KU.inverse (h : KU k w σ) : KU k w (fun t => (σ t).symm) := by
  intro J _ hk x F
  apply (h.inverse_list hk x F).trans
  exact avg_change (inverseThen (Equiv.refl E)) (fun p => F (p ∘ x))

theorem KU.inverse_image (h : KU k w σ)
    (T : Finset E) (hT : T.card ≤ k) (f : Finset E → ℝ) :
    (∑ t, w t * f (T.image (σ t).symm)) =
    ∑ p : Perm E, (Fintype.card (Perm E) : ℝ)⁻¹ * f (T.image p.symm) := by
  have hx : Fintype.card T ≤ k := by simpa using hT
  have him (p : Perm E) :
      (univ : Finset T).image (p.symm ∘ (Subtype.val : T → E)) = T.image p.symm := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨y.val,y.property,rfl⟩
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨⟨y,hy⟩,mem_univ _,rfl⟩
  have ht := h.inverse_list hx (Subtype.val : T → E)
    (fun y => f (univ.image y))
  simp only [expect,avg,mass,him] at ht
  exact ht

end JJLk.C6
