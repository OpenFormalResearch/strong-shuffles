module
public import K6Red
public import K6Inverse

/-! Interfaces between set shuffling and ordered observations. -/
@[expose] public section
noncomputable section
namespace JJLk.C6
open Finset Equiv
variable {E Γ Ω Ξ : Type} {k : ℕ}

theorem pull_preimage [DecidableEq E] (p q : Perm E) (T : Finset E) :
    C0.pull (p.trans q) T = C0.pull p (C0.pull q T) := by
  ext x
  simp only [C0.mem_pull, Equiv.trans_apply]

theorem pull_eq_image [DecidableEq E] (p : Perm E) (S T : Finset E) :
    C0.pull p S = T ↔ S = T.image p := by
  constructor
  · intro h
    rw [← h]
    ext x
    rw [image_mem,C0.mem_pull,p.apply_symm_apply]
  · intro h
    rw [h]
    ext x
    rw [C0.mem_pull,image_mem,p.symm_apply_apply]

theorem KU.uniformSets [Fintype E] [DecidableEq E] [Fintype Ω]
    {L : C0.Shuffle E Ω} (h : KU k L.w L.perm) : L.uniformSets k := by
  intro T ht
  let F := fun S : Finset E => if S = T then (1 : ℝ) else 0
  refine ⟨avg (fun p => F (C0.pull p T)), ?_⟩
  intro S hs
  obtain ⟨α,hα⟩ := Equiv.Perm.exists_map_finset_eq T S hs.symm
  rw [map_eq_image] at hα
  change T.image α = S at hα
  let G := fun U : Finset E => if U = S then (1 : ℝ) else 0
  apply (h.inverse_image T ht G).trans
  apply Eq.trans _ (avg_change (before α) (fun p => F (C0.pull p T)))
  change avg (fun p => G (C0.pull p T)) = _
  apply expect_congr
  intro p
  change G (C0.pull p T) = F (C0.pull (α.trans p) T)
  have he : C0.pull (α.trans p) T = T ↔ C0.pull p T = S := by
    rw [pull_preimage,pull_eq_image α,hα]
  simp only [G,F,he]

theorem KU.smooth [Fintype E] [DecidableEq E] [Fintype Ω]
    {L : C0.Shuffle E Ω} (h : KU k L.w L.perm) : L.smooth k :=
  L.uniform_smooth (KU.uniformSets (L := L) h)

theorem sides_test [DecidableEq E] (S H : Finset (E ⊕ E)) :
    C0.test S H = C0.test S.toLeft H.toLeft * C0.test S.toRight H.toRight := by
  have hrel : S ⊆ H ↔ S.toLeft ⊆ H.toLeft ∧ S.toRight ⊆ H.toRight := by
    simpa only [toLeft_disjSum_toRight] using
      (disjSum_subset (s := S.toLeft) (t := S.toRight) (u := H))
  by_cases hL : S.toLeft ⊆ H.toLeft <;> by_cases hR : S.toRight ⊆ H.toRight <;>
    simp [C0.test,hrel,hL,hR]

variable [Fintype E] [DecidableEq E] [Fintype Γ]

theorem redSplit_test (w : Γ → ℝ) (σ : Γ → Perm (E ⊕ E)) (S : Finset (E ⊕ E)) :
    (∑ t, w t * C0.test S ((leftSet E E).image (σ t))) =
    (redSplit w σ).moment S.toLeft S.toRight := by
  simp only [C0.Split.moment,redSplit,sides_test]

theorem SK_of_moments {w : Γ → ℝ} {σ : Γ → Perm (E ⊕ E)}
    (h : ∀ S T : Finset E, S.card + T.card ≤ k →
      (redSplit w σ).moment S T =
      (redSplit (mass (E ⊕ E)) id).moment S T) :
    SK k (leftSet E E) w σ := by
  intro S hS
  exact (redSplit_test w σ S).trans
    ((h S.toLeft S.toRight (card_toLeft_add_card_toRight.trans_le hS)).trans
      (redSplit_test (mass (E ⊕ E)) id S).symm)

theorem combine_of_moments [Nonempty E] [Fintype Ω] [Fintype Ξ]
    {w : Γ → ℝ} {σ : Γ → Perm (E ⊕ E)}
    {v : Ω → ℝ} {P : Ω → Perm E} {u : Ξ → ℝ} {Q : Ξ → Perm E}
    (h : ∀ S T : Finset E, S.card + T.card ≤ k →
      (redSplit w σ).moment S T =
      (redSplit (mass (E ⊕ E)) id).moment S T)
    (hl : KU k v P) (hr : KU k u Q) :
    KU k (productMass w v u) (combined σ P Q) :=
  combine (SK_of_moments h) hl hr

end JJLk.C6
