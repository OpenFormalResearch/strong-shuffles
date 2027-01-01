module
public import K3Lift
public import K1Finsets

/-! Actual red-set coordinates on Bool × I after the paired fair switches. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset C1
universe u v w
variable {I : Type u} [Fintype I] [DecidableEq I]

def childPerm (σ τ : Equiv.Perm I) : Equiv.Perm (Bool × I) where
  toFun x := (x.1, if x.1 then τ x.2 else σ x.2)
  invFun x := (x.1, if x.1 then τ.symm x.2 else σ.symm x.2)
  left_inv := by rintro ⟨b,x⟩; cases b <;> simp
  right_inv := by rintro ⟨b,x⟩; cases b <;> simp

def val (r d : Bool) (z : Arena I) (i : I) : ℝ :=
  if reds r d z i then 1 else 0

def rowAfter (σ τ : Equiv.Perm I) (r : Bool) (z : Arena I) : Finset (Bool × I) :=
  (rowSet r z).image (childPerm σ τ)

theorem rowAfter_card (σ τ : Equiv.Perm I) (r : Bool) (z : Arena I) :
    (rowAfter σ τ r z).card = (rowSet r z).card :=
  card_image_of_injective _ (childPerm σ τ).injective

theorem row_test (σ τ : Equiv.Perm I) (r : Bool) (z : Arena I) (T : Finset (Bool × I)) :
    T ⊆ rowAfter σ τ r z ↔
      (∀ i ∈ slice false T, reds r false z (σ.symm i) = true) ∧
      (∀ i ∈ slice true T, reds r true z (τ.symm i) = true) := by
  rw [rowAfter, ← pull_subset]
  constructor
  · intro h
    constructor
    · intro i hi
      exact (mem_rowSet _ _ _ _).mp
        (h (mem_image_of_mem _ ((mem_slice _ _ _).mp hi)))
    · intro i hi
      exact (mem_rowSet _ _ _ _).mp
        (h (mem_image_of_mem _ ((mem_slice _ _ _).mp hi)))
  · rintro ⟨hl,hr⟩ y hy
    obtain ⟨⟨b,i⟩,hi,rfl⟩ := mem_image.mp hy
    cases b
    · exact (mem_rowSet _ _ _ _).mpr (hl i ((mem_slice _ _ _).mpr hi))
    · exact (mem_rowSet _ _ _ _).mpr (hr i ((mem_slice _ _ _).mpr hi))

theorem prod_bits (T : Finset I) (X : I → Bool) :
    (∏ i ∈ T, if X i then (1:ℝ) else 0) = if ∀ i ∈ T, X i = true then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ T, X i = true
  · rw [ite_eq_left h]
    exact prod_eq_one (fun i hi => ite_eq_left (h i hi))
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hm : i ∈ T := by
      by_contra hh
      exact hi (fun h' => False.elim (hh h'))
    exact prod_eq_zero hm (ite_eq_right (fun hh => hi (fun _ => hh)))

theorem row_prod (σ τ : Equiv.Perm I) (r : Bool) (z : Arena I) (T : Finset (Bool × I)) :
    (if T ⊆ rowAfter σ τ r z then (1:ℝ) else 0) =
      (∏ i ∈ slice false T, val r false z (σ.symm i)) *
      (∏ i ∈ slice true T, val r true z (τ.symm i)) := by
  simp only [val, prod_bits _ (fun i => reds r false z (σ.symm i)),
    prod_bits _ (fun i => reds r true z (τ.symm i)), row_test]
  split_ifs <;> simp_all

variable {Ω : Type v} {Ξ : Type w} [Fintype Ω] [Fintype Ξ]

def rowLaw (σ : Ω → Equiv.Perm I) (τ : Ξ → Equiv.Perm I)
    (r : Bool) (z : Ω × Ξ × Arena I) : Finset (Bool × I) :=
  rowAfter (σ z.1) (τ z.2.1) r z.2.2

theorem row_moment (p : Ω → ℝ) (σ : Ω → Equiv.Perm I)
    (q : Ξ → ℝ) (τ : Ξ → Equiv.Perm I) (b : I → ℝ) (r : Bool)
    (T : Finset (Bool × I)) :
    moment (jointWeight p q (joint b)) (rowLaw σ τ r) T =
    prodPair (jointWeight p q (joint b)) (leftVal σ (val r false)) (rightVal τ (val r true))
      (slice false T) (slice true T) := by
  unfold moment rowLaw prodPair leftVal rightVal
  refine sum_congr rfl (fun z _ => ?_)
  rw [row_prod, mul_assoc]

theorem row_counts {k : ℕ} {p : Ω → ℝ} {σ : Ω → Equiv.Perm I}
    {q : Ξ → ℝ} {τ : Ξ → Equiv.Perm I} (b : I → ℝ) (r : Bool)
    (hp : equalPull (k/2) p σ) (hq : equalPull (k/2) q τ) :
    countOnly k (prodPair (jointWeight p q (joint b)) (leftVal σ (val r false))
      (rightVal τ (val r true))) :=
  from_center _ _ _ hp hq (central_ne_card b r)

end JJLk.C3
