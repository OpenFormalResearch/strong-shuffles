module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.Card

/-! Inclusion moments determine all local observables for signed weights. -/
@[expose] public section
noncomputable section
namespace JJLk.C5

universe u o x
variable {E : Type u} {Ω : Type o} {Ξ : Type x}
variable [DecidableEq E] [Fintype Ω] [Fintype Ξ]

theorem tilted_moment (w : Ω → ℝ) (A : Ω → Finset E) (a : E) (T : Finset E) :
    (∑ ω, (w ω * (if a ∈ A ω then (1 : ℝ) else 0)) *
      (if T ⊆ A ω then (1 : ℝ) else 0)) =
    ∑ ω, w ω * (if insert a T ⊆ A ω then (1 : ℝ) else 0) := by
  refine Finset.sum_congr rfl ?_
  intro ω _
  by_cases ha : a ∈ A ω <;> simp [Finset.insert_subset_iff, ha]

theorem split_observable (w : Ω → ℝ) (A : Ω → Finset E) (a : E)
    (S : Finset E) (G : Finset E → ℝ) :
    (∑ ω, w ω * G (insert a S ∩ A ω)) =
    (∑ ω, (w ω * (if a ∈ A ω then (1 : ℝ) else 0)) *
      (G (insert a (S ∩ A ω)) - G (S ∩ A ω))) +
      ∑ ω, w ω * G (S ∩ A ω) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ω _
  by_cases ha : a ∈ A ω
  · rw [Finset.insert_inter_of_mem ha, ite_eq_left ha, mul_one, ← mul_add, sub_add_cancel]
  · rw [Finset.insert_inter_of_notMem ha, ite_eq_right ha, mul_zero, zero_mul, zero_add]

/-- Only moments of subsets of the test set are needed. -/
theorem restrict_eq_of_subset (A : Ω → Finset E) (B : Ξ → Finset E) (S : Finset E) :
    ∀ (w : Ω → ℝ) (v : Ξ → ℝ),
      (∀ T : Finset E, T ⊆ S →
        (∑ ω, w ω * (if T ⊆ A ω then (1 : ℝ) else 0)) =
        ∑ ξ, v ξ * (if T ⊆ B ξ then (1 : ℝ) else 0)) →
      ∀ G : Finset E → ℝ, (∑ ω, w ω * G (S ∩ A ω)) = ∑ ξ, v ξ * G (S ∩ B ξ) := by
  induction S using Finset.induction_on with
  | empty =>
    intro w v h G
    have hw : (∑ ω, w ω) = ∑ ξ, v ξ := by
      simpa using h ∅ (Finset.empty_subset _)
    simp only [Finset.empty_inter, ← Finset.sum_mul, hw]
  | insert a S _ ih =>
    intro w v h G
    rw [split_observable w A a S G, split_observable v B a S G]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine ih (fun ω => w ω * (if a ∈ A ω then 1 else 0))
        (fun ξ => v ξ * (if a ∈ B ξ then 1 else 0)) ?_
        (fun U => G (insert a U) - G U)
      intro T hT
      rw [tilted_moment w A a T, tilted_moment v B a T]
      exact h (insert a T) (Finset.insert_subset_insert a hT)
    · exact ih w v (fun T hT => h T (hT.trans (Finset.subset_insert a S))) G

/-- Matching inclusion moments through order k determine the restricted law. -/
theorem restrict_eq {k : ℕ}
    (w : Ω → ℝ) (v : Ξ → ℝ) (A : Ω → Finset E) (B : Ξ → Finset E)
    (h : ∀ T : Finset E, T.card ≤ k →
      (∑ ω, w ω * (if T ⊆ A ω then (1 : ℝ) else 0)) =
      ∑ ξ, v ξ * (if T ⊆ B ξ then (1 : ℝ) else 0))
    (S : Finset E) (hS : S.card ≤ k) (G : Finset E → ℝ) :
    (∑ ω, w ω * G (S ∩ A ω)) = ∑ ξ, v ξ * G (S ∩ B ξ) :=
  restrict_eq_of_subset A B S w v
    (fun T hT => h T ((Finset.card_le_card hT).trans hS)) G

end JJLk.C5
