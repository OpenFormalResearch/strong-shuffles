module
public import K3Sides
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! Restoring the uncentered moments by expansion over both powersets. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset
universe u v w t
variable {E : Type u} [DecidableEq E] {Ω : Type v} [Fintype Ω]

theorem map_finsets {A C : Finset E} (h : A.card = C.card) :
    ∃ π : Equiv.Perm E, A.image π = C := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq A C h
  exact ⟨π, by simpa [map_eq_image] using hπ⟩

theorem powerset_congr {A C : Finset E} (h : A.card = C.card)
    (f g : Finset E → ℝ)
    (hfg : ∀ S ∈ A.powerset, ∀ T ∈ C.powerset, S.card = T.card → f S = g T) :
    (∑ S ∈ A.powerset, f S) = ∑ T ∈ C.powerset, g T := by
  obtain ⟨π,hπ⟩ := map_finsets h
  subst C
  have hinj : Function.Injective (fun S : Finset E => S.image π) := by
    intro S T he
    have he' := congrArg (fun U : Finset E => U.image π.symm) he
    simpa [image_image] using he'
  rw [powerset_image, sum_image hinj.injOn]
  refine sum_congr rfl (fun S hs => hfg S hs (S.image π) ?_ ?_)
  · rw [powerset_image]
    exact mem_image_of_mem _ hs
  · exact (card_image_of_injective S π.injective).symm

def expand (m : Finset E → Finset E → ℝ) (A B : Finset E) : ℝ :=
  ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
    m S T * (1/2)^(A.card-S.card) * (1/2)^(B.card-T.card)

theorem expand_counts {k : ℕ} {m : Finset E → Finset E → ℝ}
    (hm : countOnly k m) : countOnly k (expand m) := by
  intro A B C D hac hbd hk
  unfold expand
  refine powerset_congr hac _ _ (fun S hs U _ hsu =>
    powerset_congr hbd _ _ (fun T ht V _ htv => ?_))
  have hst := Nat.add_le_add (card_le_card (mem_powerset.mp hs))
    (card_le_card (mem_powerset.mp ht))
  rw [hm S T U V hsu htv (hst.trans hk), hac, hbd, hsu, htv]

def prodPair (w : Ω → ℝ) (X Y : Ω → E → ℝ) (A B : Finset E) : ℝ :=
  ∑ z, w z * (∏ i ∈ A, X z i) * (∏ j ∈ B, Y z j)

def centered (X : Ω → E → ℝ) (z : Ω) (i : E) : ℝ := X z i - 1/2

omit [Fintype Ω] in
theorem prod_expand (X : Ω → E → ℝ) (z : Ω) (A : Finset E) :
    (∏ i ∈ A, X z i) =
      ∑ S ∈ A.powerset, (∏ i ∈ S, centered X z i) * (1/2)^(A.card-S.card) := by
  calc
    _ = ∏ i ∈ A, (centered X z i + 1/2) := by simp [centered]
    _ = _ := by
      rw [prod_add (centered X z) (fun _ => 1/2)]
      refine sum_congr rfl (fun S hs => ?_)
      rw [prod_const, card_sdiff_of_subset (mem_powerset.mp hs)]

theorem expand_eq (w : Ω → ℝ) (X Y : Ω → E → ℝ) :
    prodPair w X Y = expand (prodPair w (centered X) (centered Y)) := by
  funext A B
  unfold prodPair expand
  simp only [prod_expand X _ A, prod_expand Y _ B, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl (fun S _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun T _ => sum_congr rfl (fun z _ => ?_))
  ring

theorem uncenter {w : Ω → ℝ} {X Y : Ω → E → ℝ} {k : ℕ}
    (h : countOnly k (prodPair w (centered X) (centered Y))) :
    countOnly k (prodPair w X Y) := by
  rw [expand_eq]
  exact expand_counts h

end JJLk.C3
