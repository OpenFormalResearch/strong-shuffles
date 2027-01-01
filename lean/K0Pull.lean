module
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Ring

/-!
# Pulling back a small set under a shuffle

Only equality of the unordered transition probabilities is used here.
The size-dependent constant is eliminated without dividing by it.
-/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Finset
universe u v
variable {E : Type u} [DecidableEq E] {I : Type v} [Fintype I]

def test (S A : Finset E) : ℝ := if S ⊆ A then 1 else 0

def pull (π : Equiv.Perm E) (T : Finset E) := T.image π.symm

theorem mem_pull (π : Equiv.Perm E) (T : Finset E) (x : E) :
    x ∈ pull π T ↔ π x ∈ T := by
  simp only [pull,mem_image,Equiv.symm_apply_eq]
  simp

theorem pull_card (π : Equiv.Perm E) (T : Finset E) :
    (pull π T).card = T.card :=
  card_image_of_injective _ π.symm.injective

structure Shuffle (E : Type u) (I : Type v) [Fintype I] where
  w : I → ℝ
  perm : I → Equiv.Perm E
  nonneg : ∀ i, 0 ≤ w i
  norm : (∑ i, w i) = 1

namespace Shuffle
variable (L : Shuffle E I)

def chance (T A : Finset E) : ℝ := ∑ i, L.w i * test (pull (L.perm i) T) A

def uniformSets (r : ℕ) : Prop :=
  ∀ T : Finset E, T.card ≤ r → ∃ p : ℝ, ∀ S : Finset E, S.card = T.card →
    (∑ i, L.w i * (if pull (L.perm i) T = S then (1:ℝ) else 0)) = p

def smooth (r : ℕ) : Prop :=
  ∀ T : Finset E, T.card ≤ r → ∀ A B : Finset E, A.card = B.card →
    L.chance T A = L.chance T B

theorem chance_eq_sum (T A : Finset E) :
    L.chance T A = ∑ S ∈ A.powersetCard T.card,
      ∑ i, L.w i * (if pull (L.perm i) T = S then (1:ℝ) else 0) := by
  rw [chance,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  simp [sum_ite_eq,test,mem_powersetCard,pull_card]

theorem uniform_smooth {r : ℕ} (h : L.uniformSets r) : L.smooth r := by
  intro T ht A B hab
  obtain ⟨p,hp⟩ := h T ht
  have H (U : Finset E) : L.chance T U = (U.card.choose T.card:ℝ) * p := by
    rw [L.chance_eq_sum]
    rw [sum_congr rfl (fun u hu => hp u (mem_powersetCard.mp hu).2)]
    rw [sum_const,nsmul_eq_mul,card_powersetCard]
  rw [H,H,hab]

end Shuffle
