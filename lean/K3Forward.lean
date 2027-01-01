module
public import K3Rows
public import K3Smooth
public import K3Uniform

/-! Positive-direction smoothing after the two independent child samplers. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset C1
universe u
variable {E : Type u} [DecidableEq E]

theorem has_profile {k : ℕ} {h : Finset E} {m : Finset E → ℝ}
    (hm : ∀ A B : Finset E, A.card ≤ k → A.card = B.card →
      (A ∩ h).card = (B ∩ h).card → m A = m B) :
    ∃ G, profile k h m G := by
  classical
  let P : ℕ → ℕ → Prop := fun n t =>
    ∃ A : Finset E, A.card = n ∧ (A ∩ h).card = t
  let G : ℕ → ℕ → ℝ := fun n t => if hP : P n t then m hP.choose else 0
  refine ⟨G, ?_⟩
  intro A hA
  have hp : P A.card (A ∩ h).card := ⟨A,rfl,rfl⟩
  unfold G
  rw [dite_eq_left hp]
  exact hm _ _ hA hp.choose_spec.1.symm hp.choose_spec.2.symm

variable {I Ω Ξ Δ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Ξ] [Fintype Δ]
  {k : ℕ} {p : Ω → ℝ} {σ : Ω → Equiv.Perm I} {q : Ξ → ℝ} {τ : Ξ → Equiv.Perm I}

theorem row_profile (b : I → ℝ) (r : Bool) (hp : C6.KU (k/2) p σ)
    (hq : C6.KU (k/2) q τ) :
    ∃ G, profile k (H I) (moment (jointWeight p q (joint b)) (rowLaw σ τ r)) G := by
  apply has_profile
  intro A B hk hab hi
  rw [row_moment, row_moment]
  rw [inter_card, inter_card] at hi
  have ha := slice_card A
  have hb := slice_card B
  have hr : (slice true A).card = (slice true B).card := by omega
  exact row_counts (k := k) b r (pull_of_KU hp) (pull_of_KU hq) _ _ _ _ hi hr
    (ha.ge.trans hk)

theorem row_forward (b : I → ℝ) (r : Bool) (hp : C6.KU (k/2) p σ)
    (hq : C6.KU (k/2) q τ) {w : Δ → ℝ} {π : Δ → Equiv.Perm (Bool × I)}
    (hs : Smooth k (H I) w π) (T : Finset (Bool × I)) (ht : T.card ≤ k) :
    moment (fun z : Δ × Ω × Ξ × Arena I => w z.1 * jointWeight p q (joint b) z.2)
      (fun z => (rowLaw σ τ r z.2).image (π z.1)) T =
      uniformLaw (moment (jointWeight p q (joint b)) (rowLaw σ τ r)) T := by
  obtain ⟨_,hm⟩ := row_profile (k := k) b r hp hq
  rw [← applyLaw_eq (jointWeight p q (joint b)) (rowLaw σ τ r) w π]
  exact smooth_forward hm hs T ht

end JJLk.C3
