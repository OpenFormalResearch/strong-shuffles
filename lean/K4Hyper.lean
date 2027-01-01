module
public import K6Red
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

/-!
Distribution of the right-hand red count under a uniform permutation.
The proof first averages over all subsets of the prescribed cardinality.
No positivity assumption on either block size is needed.
-/

@[expose] public section
noncomputable section
namespace JJLk.C4
open Finset Equiv
variable {E : Type} [Fintype E] [DecidableEq E]

theorem image_sum (m : ℕ) (π : Perm E) (f : Finset E → ℝ) :
    (∑ T ∈ powersetCard m univ, f (T.image π)) =
      ∑ T ∈ powersetCard m univ, f T := by
  refine sum_bij (fun T _ => T.image π) ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_powersetCard.mpr ⟨subset_univ _,
      (card_image_of_injective T π.injective).trans (mem_powersetCard.mp hT).2⟩
  · intro T _ U _ he
    have h := congrArg (fun X : Finset E => X.image π.symm) he
    simpa [image_image] using h
  · intro T hT
    refine ⟨T.image π.symm,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · exact (card_image_of_injective T π.symm.injective).trans (mem_powersetCard.mp hT).2
    · simp [image_image]
  · intro T _
    rfl

theorem image_avg_eq {A T : Finset E} (h : T.card = A.card) (f : Finset E → ℝ) :
    C6.avg (fun π => f (T.image π)) = C6.avg (fun π => f (A.image π)) := by
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_map_finset_eq A T h.symm
  have he : A.image ρ = T := by simpa [map_eq_image] using hρ
  clear hρ
  subst T
  rw [← C6.avg_change (C6.before ρ) (fun π => f (A.image π))]
  apply congrArg C6.avg
  funext π
  rw [image_image]
  rfl

/-- The image of any fixed subset is uniform within its cardinality class. -/
theorem uniform_image (A : Finset E) (f : Finset E → ℝ) :
    C6.avg (fun π => f (A.image π)) =
      (∑ T ∈ powersetCard A.card univ, f T) / ((Fintype.card E).choose A.card : ℝ) := by
  let Q := powersetCard A.card (univ : Finset E)
  have hc : Q.card = (Fintype.card E).choose A.card := by
    unfold Q
    rw [card_powersetCard,card_univ]
  have hpos : 0 < (Fintype.card E).choose A.card := Nat.choose_pos (card_le_univ A)
  apply (eq_div_iff (by positivity : ((Fintype.card E).choose A.card : ℝ) ≠ 0)).mpr
  calc
    _ = ∑ _T ∈ Q, C6.avg (fun π => f (A.image π)) := by
      rw [sum_const,nsmul_eq_mul,hc,mul_comm]
    _ = ∑ T ∈ Q, C6.avg (fun π => f (T.image π)) :=
      sum_congr rfl fun T hT => (image_avg_eq (mem_powersetCard.mp hT).2 f).symm
    _ = ∑ π : Perm E, C6.mass E π * (∑ T ∈ Q, f (T.image π)) := by
      unfold C6.avg C6.expect
      simp only [mul_sum]
      rw [sum_comm]
    _ = ∑ π : Perm E, C6.mass E π * (∑ T ∈ Q, f T) :=
      sum_congr rfl fun π _ => congrArg (C6.mass E π * ·) (image_sum A.card π f)
    _ = _ := by rw [← sum_mul,C6.mass_sum,one_mul]

/-- A subset is determined by its two projections. Count their choices
separately, including the empty fibers above the possible range. -/
theorem rectangular_count (L R : Type) [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (j : ℕ) :
    ((powersetCard (Fintype.card L) (univ : Finset (L ⊕ R))).filter
      (fun T => j = T.toRight.card)).card =
      (Fintype.card L).choose j * (Fintype.card R).choose j := by
  let m := Fintype.card L
  by_cases hj : j ≤ m
  · let B := powersetCard (m-j) (univ : Finset L) ×ˢ powersetCard j (univ : Finset R)
    have hB : B.card = (Fintype.card L).choose j * (Fintype.card R).choose j := by
      unfold B m
      rw [card_product,card_powersetCard,card_powersetCard,card_univ,card_univ,
        Nat.choose_symm hj]
    rw [← hB]
    refine card_bij (fun T _ => (T.toLeft,T.toRight)) ?_ ?_ ?_
    · intro T hT
      obtain ⟨h,hj'⟩ := mem_filter.mp hT
      have ht : T.card = m := (mem_powersetCard.mp h).2
      have hsum := card_toLeft_add_card_toRight (u := T)
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,show T.toLeft.card = m-j by omega⟩,
        mem_powersetCard.mpr ⟨subset_univ _,hj'.symm⟩⟩
    · intro T _ W _ h
      obtain ⟨hl,hr⟩ := Prod.mk.inj h
      exact (toLeft_disjSum_toRight (u := T)).symm.trans
        ((congrArg₂ Finset.disjSum hl hr).trans (toLeft_disjSum_toRight (u := W)))
    · rintro ⟨A,D⟩ h
      obtain ⟨hA,hD⟩ := mem_product.mp h
      have ca : A.card = m-j := (mem_powersetCard.mp hA).2
      have cd : D.card = j := (mem_powersetCard.mp hD).2
      refine ⟨A.disjSum D,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,?_⟩
      · rw [card_disjSum,ca,cd]
        omega
      · rw [toRight_disjSum,cd]
      · rw [toLeft_disjSum,toRight_disjSum]
  · have hempty :
        ((powersetCard (Fintype.card L) (univ : Finset (L ⊕ R))).filter
          (fun T => j = T.toRight.card)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T hT
      obtain ⟨h,hj'⟩ := mem_filter.mp hT
      exact hj (hj'.le.trans ((card_toRight_le (u := T)).trans (mem_powersetCard.mp h).2.le))
    rw [hempty,card_empty,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj),zero_mul]

theorem rectangular_law (L R : Type) [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (j : ℕ) :
    (∑ π : Perm (L ⊕ R),
      if j = ((C6.leftSet L R).image π).toRight.card then C6.mass (L ⊕ R) π else 0) =
    (((Fintype.card L).choose j : ℝ) * (Fintype.card R).choose j) /
      (((Fintype.card L + Fintype.card R).choose (Fintype.card L)) : ℝ) := by
  have hc : (C6.leftSet L R).card = Fintype.card L := by
    rw [C6.leftSet,card_image_of_injective _ Sum.inl_injective,card_univ]
  have h := uniform_image (C6.leftSet L R)
    (fun T => if j = T.toRight.card then (1:ℝ) else 0)
  simp only [C6.avg,C6.expect,mul_ite,mul_one,mul_zero,hc,Fintype.card_sum,
    Finset.sum_boole,rectangular_count,Nat.cast_mul] at h
  exact h

theorem red_right_law (E : Type) [Fintype E] [DecidableEq E] (j : ℕ) :
    (∑ π : Perm (E ⊕ E),
      if j = ((C6.redSplit (C6.mass (E ⊕ E)) id).right π).card
        then C6.mass (E ⊕ E) π else 0) =
    (((Fintype.card E).choose j : ℝ) * (Fintype.card E).choose j) /
      (((Fintype.card E + Fintype.card E).choose (Fintype.card E)) : ℝ) :=
  rectangular_law E E j

end JJLk.C4
