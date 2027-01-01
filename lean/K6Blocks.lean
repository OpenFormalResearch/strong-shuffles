module
public import K6Core
public import K5Restrict

/-! An inverse subset sampler followed by two independent lower-size shuffles. -/
@[expose] public section
noncomputable section
namespace JJLk.C6
open Equiv Finset
variable {L R I Ω Ξ Γ : Type} {k : ℕ}

theorem left_block [Fintype L] [DecidableEq L] [Nonempty L]
    [Fintype Ω] [Fintype I] {w : Ω → ℝ} {P : Ω → Perm L}
    (h : KU k w P) (hk : Fintype.card I ≤ k)
    (x : I → L ⊕ R) (F : (I → L ⊕ R) → ℝ) (q : Perm R) :
    expect w (fun t => F (Equiv.sumCongr (P t) q ∘ x)) =
    avg (fun p => F (Equiv.sumCongr p q ∘ x)) := by
  let l₀ : L := Classical.choice inferInstance
  let u : I → L := fun i => Sum.elim id (fun _ => l₀) (x i)
  let G : (I → L) → ℝ := fun y => F (fun i => Sum.elim
    (fun _ => Sum.inl (y i)) (fun b => Sum.inr (q b)) (x i))
  have hd (p : Perm L) : G (p ∘ u) = F (Equiv.sumCongr p q ∘ x) := by
    apply congrArg F
    funext i
    simp only [Function.comp_apply, u]
    cases x i <;> rfl
  simpa only [hd] using h I hk u G

theorem right_block [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype Ξ] [Fintype I] {v : Ξ → ℝ} {Q : Ξ → Perm R}
    (h : KU k v Q) (hk : Fintype.card I ≤ k)
    (x : I → L ⊕ R) (F : (I → L ⊕ R) → ℝ) (p : Perm L) :
    expect v (fun t => F (Equiv.sumCongr p (Q t) ∘ x)) =
    avg (fun q => F (Equiv.sumCongr p q ∘ x)) := by
  let r₀ : R := Classical.choice inferInstance
  let u : I → R := fun i => Sum.elim (fun _ => r₀) id (x i)
  let G : (I → R) → ℝ := fun y => F (fun i => Sum.elim
    (fun a => Sum.inl (p a)) (fun _ => Sum.inr (y i)) (x i))
  have hd (q : Perm R) : G (q ∘ u) = F (Equiv.sumCongr p q ∘ x) := by
    apply congrArg F
    funext i
    simp only [Function.comp_apply, u]
    cases x i <;> rfl
  simpa only [hd] using h I hk u G

variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

def blockAvg (x : I → L ⊕ R) (F : (I → L ⊕ R) → ℝ) : ℝ :=
  avg (fun p : Perm L => avg (fun q : Perm R => F (Equiv.sumCongr p q ∘ x)))

theorem blocks [Nonempty L] [Nonempty R] [Fintype Ω] [Fintype Ξ] [Fintype I]
    {w : Ω → ℝ} {P : Ω → Perm L} {v : Ξ → ℝ} {Q : Ξ → Perm R}
    (hl : KU k w P) (hr : KU k v Q) (hk : Fintype.card I ≤ k)
    (x : I → L ⊕ R) (F : (I → L ⊕ R) → ℝ) :
    expect w (fun t => expect v (fun s => F (Equiv.sumCongr (P t) (Q s) ∘ x))) =
    blockAvg x F := by
  apply (expect_congr w (fun t => right_block hr hk x F (P t))).trans
  unfold blockAvg avg
  rw [expect_comm w (mass R) (fun t q => F (Equiv.sumCongr (P t) q ∘ x)),
      expect_comm (mass L) (mass R) (fun p q => F (Equiv.sumCongr p q ∘ x))]
  exact expect_congr (mass R) (fun q => left_block hl hk x F q)

theorem block_invariant (x : I → L ⊕ R) (F : (I → L ⊕ R) → ℝ)
    (p : Perm L) (q : Perm R) :
    blockAvg (Equiv.sumCongr p q ∘ x) F = blockAvg x F := by
  unfold blockAvg
  apply Eq.trans _ (avg_change (before p)
    (fun a => avg (fun b : Perm R => F (Equiv.sumCongr a b ∘ x))))
  apply expect_congr (mass L)
  intro a
  apply Eq.trans _ (avg_change (before q)
    (fun b => F (Equiv.sumCongr (p.trans a) b ∘ x)))
  apply expect_congr (mass R)
  intro b
  apply congrArg F
  funext i
  simp only [Function.comp_apply]
  cases x i <;> rfl

/-- Inclusion moments against the true uniform permutation of the same ground set. -/
def SK {E : Type} [Fintype E] [DecidableEq E] [Fintype Γ] (k : ℕ)
    (H : Finset E) (w : Γ → ℝ) (σ : Γ → Perm E) : Prop :=
  ∀ T : Finset E, T.card ≤ k →
    (∑ t, w t * (if T ⊆ H.image (σ t) then (1 : ℝ) else 0)) =
    ∑ p : Perm E, mass E p * (if T ⊆ H.image p then (1 : ℝ) else 0)

theorem inverse_restrict [Fintype Γ] [Fintype I]
    {w : Γ → ℝ} {σ : Γ → Perm (L ⊕ R)} (h : SK k (leftSet L R) w σ)
    (hk : Fintype.card I ≤ k) (x : I → L ⊕ R) (F : (I → L ⊕ R) → ℝ) :
    expect w (fun t => blockAvg ((σ t).symm ∘ x) F) =
    avg (fun p => blockAvg (p.symm ∘ x) F) := by
  let S := univ.image x
  let H := leftSet L R
  let mask := fun p : Perm (L ⊕ R) => S ∩ H.image p
  let ker := fun p : Perm (L ⊕ R) => blockAvg (p.symm ∘ x) F
  have hS : S.card ≤ k := card_image_le.trans (card_univ.trans_le hk)
  have hfac : Function.FactorsThrough ker mask := by
    intro π τ he
    have hs (i : I) : x i ∈ S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have ht (i : I) : π.symm (x i) ∈ H ↔ τ.symm (x i) ∈ H := by
      have he' : x i ∈ mask π ↔ x i ∈ mask τ := by rw [he]
      simpa only [mask, mem_inter, hs i, true_and, image_mem] using he'
    obtain ⟨p,q,hpq⟩ := align π τ x ht
    have heq : Equiv.sumCongr p q ∘ (π.symm ∘ x) = τ.symm ∘ x := funext hpq
    unfold ker
    rw [← heq, block_invariant]
  let G := Function.extend mask ker (fun _ => 0)
  have hg (p : Perm (L ⊕ R)) : G (mask p) = ker p := hfac.extend_apply _ p
  have hc := JJLk.C5.restrict_eq w (mass (L ⊕ R))
    (fun t => H.image (σ t)) (fun p => H.image p) h S hS G
  change expect w (fun t => G (mask (σ t))) = avg (fun p => G (mask p)) at hc
  simp_rw [hg] at hc
  exact hc

theorem inverse_avg (x : I → L ⊕ R) (F : (I → L ⊕ R) → ℝ) :
    avg (fun p => blockAvg (p.symm ∘ x) F) = avg (fun p => F (p ∘ x)) := by
  let J := fun (u : Perm (L ⊕ R)) (p : Perm L) (q : Perm R) =>
    F (Equiv.sumCongr p q ∘ (u.symm ∘ x))
  have hu (p : Perm L) (q : Perm R) :
      expect (mass (L ⊕ R)) (fun u => J u p q) = avg (fun u => F (u ∘ x)) :=
    avg_change (inverseThen (Equiv.sumCongr p q)) (fun u => F (u ∘ x))
  change expect (mass (L ⊕ R))
    (fun u => expect (mass L) (fun p => expect (mass R) (J u p))) = _
  rw [expect_comm (mass (L ⊕ R)) (mass L) (fun u p => expect (mass R) (J u p))]
  apply Eq.trans _ (expect_const (mass_sum L) _)
  apply expect_congr
  intro p
  rw [expect_comm (mass (L ⊕ R)) (mass R) (fun u => J u p)]
  simp_rw [hu]
  exact expect_const (mass_sum R) _

def productMass (u : Γ → ℝ) (w : Ω → ℝ) (v : Ξ → ℝ) (t : Γ × Ω × Ξ) : ℝ :=
  u t.1 * (w t.2.1 * v t.2.2)

def combined (σ : Γ → Perm (L ⊕ R)) (P : Ω → Perm L) (Q : Ξ → Perm R)
    (t : Γ × Ω × Ξ) : Perm (L ⊕ R) :=
  (σ t.1).symm.trans (Equiv.sumCongr (P t.2.1) (Q t.2.2))

/-- An inverse red-set sampler and two independent ordered samplers implement KU. -/
theorem combine [Nonempty L] [Nonempty R] [Fintype Γ] [Fintype Ω] [Fintype Ξ]
    {u : Γ → ℝ} {σ : Γ → Perm (L ⊕ R)}
    {w : Ω → ℝ} {P : Ω → Perm L} {v : Ξ → ℝ} {Q : Ξ → Perm R}
    (hs : SK k (leftSet L R) u σ) (hl : KU k w P) (hr : KU k v Q) :
    KU k (productMass u w v) (combined σ P Q) := by
  intro J _ hk x F
  apply Eq.trans _ ((inverse_restrict hs hk x F).trans (inverse_avg x F))
  let G := fun t => expect w (fun a => expect v (fun b =>
    F (Equiv.sumCongr (P a) (Q b) ∘ ((σ t).symm ∘ x))))
  apply Eq.trans (b := expect u G)
  · simp only [expect, Fintype.sum_prod_type, productMass, G, mul_sum, mul_assoc]
    rfl
  · exact expect_congr u (fun t => blocks hl hr hk ((σ t).symm ∘ x) F)

end JJLk.C6
