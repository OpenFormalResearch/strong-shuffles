module
public import K3Moments

/-! Two independent subhalves. A high-degree exceptional pair of query
sets may be handled either by iid marginals on pure sides or by the
vanishing of unequal centered degrees. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset
universe u v w
variable {E : Type u} [DecidableEq E] {Ω : Type v} {Ξ : Type w}
  [Fintype Ω] [Fintype Ξ]

def equalPull (r : ℕ) (p : Ω → ℝ) (σ : Ω → Equiv.Perm E) : Prop :=
  ∀ A B : Finset E, A.card = B.card → A.card ≤ r → ∀ f : Finset E → ℝ,
    applyLaw p σ f A = applyLaw p σ f B

def mix (p : Ω → ℝ) (σ : Ω → Equiv.Perm E) (q : Ξ → ℝ)
    (τ : Ξ → Equiv.Perm E) (m : Finset E → Finset E → ℝ) (A B : Finset E) : ℝ :=
  ∑ x, p x * ∑ y, q y * m (A.image (σ x).symm) (B.image (τ y).symm)

def countOnly (k : ℕ) (m : Finset E → Finset E → ℝ) : Prop :=
  ∀ A B C D : Finset E, A.card = C.card → B.card = D.card →
    A.card + B.card ≤ k → m A B = m C D

def excess (k r : ℕ) (m : Finset E → Finset E → ℝ) : Prop :=
  ∀ A B C D : Finset E, A.card = C.card → B.card = D.card →
    A.card + B.card ≤ k → (r < A.card ∨ r < B.card) → m A B = m C D

variable {k r : ℕ} {m : Finset E → Finset E → ℝ}
  {p : Ω → ℝ} {σ : Ω → Equiv.Perm E} {q : Ξ → ℝ} {τ : Ξ → Equiv.Perm E}

theorem mix_counts (hp : equalPull r p σ) (hq : equalPull r q τ)
    (hm : excess k r m) : countOnly k (mix p σ q τ m) := by
  intro A B C D hac hbd hk
  by_cases hy : r < A.card ∨ r < B.card
  · unfold mix
    refine sum_congr rfl (fun x _ => congrArg (p x * ·) ?_)
    refine sum_congr rfl (fun y _ => congrArg (q y * ·) ?_)
    apply hm <;> simp only [card_image_of_injective _ (σ x).symm.injective,
      card_image_of_injective _ (τ y).symm.injective] <;> assumption
  · have ha : A.card ≤ r := Nat.le_of_not_gt (fun h => hy (.inl h))
    have hb : B.card ≤ r := Nat.le_of_not_gt (fun h => hy (.inr h))
    calc
      _ = mix p σ q τ m C B :=
        hp A C hac ha (fun U => applyLaw q τ (m U) B)
      _ = _ := by
        unfold mix
        exact sum_congr rfl (fun x _ => congrArg (p x * ·)
          (hq B D hbd hb (m (C.image (σ x).symm))))

omit [DecidableEq E] in
theorem excess_pure (hleft : ∀ A C : Finset E, A.card = C.card → m A ∅ = m C ∅)
    (hright : ∀ B D : Finset E, B.card = D.card → m ∅ B = m ∅ D) :
    excess k (k-1) m := by
  intro A B C D hac hbd hk hy
  rcases hy with h | h
  · have hb : B = ∅ := card_eq_zero.mp (by omega)
    have hd : D = ∅ := card_eq_zero.mp (by omega)
    rw [hb, hd, hleft _ _ hac]
  · have ha : A = ∅ := card_eq_zero.mp (by omega)
    have hc : C = ∅ := card_eq_zero.mp (by omega)
    rw [ha, hc, hright _ _ hbd]

omit [DecidableEq E] in
theorem excess_centered (hz : ∀ A B : Finset E, A.card ≠ B.card → m A B = 0) :
    excess k (k/2) m := by
  intro A B C D hac hbd hk hy
  have h : A.card ≠ B.card := by omega
  rw [hz _ _ h, hz C D (by omega)]

theorem mix_pure (hp : equalPull (k-1) p σ) (hq : equalPull (k-1) q τ)
    (hleft : ∀ A C : Finset E, A.card = C.card → m A ∅ = m C ∅)
    (hright : ∀ B D : Finset E, B.card = D.card → m ∅ B = m ∅ D) :
    countOnly k (mix p σ q τ m) :=
  mix_counts hp hq (excess_pure hleft hright)

theorem mix_centered (hp : equalPull (k/2) p σ) (hq : equalPull (k/2) q τ)
    (hz : ∀ A B : Finset E, A.card ≠ B.card → m A B = 0) :
    countOnly k (mix p σ q τ m) :=
  mix_counts hp hq (excess_centered hz)

end JJLk.C3
