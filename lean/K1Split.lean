module
public import K1Pair

/-! Each child has the product fair law. Both children use the same parent sample. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset
universe u
variable {I : Type u} [Fintype I]

def W (p : I → ℝ) (s : I → Trial) : ℝ := ∏ i, mass (p i) (s i)
def child (d : Bool) (s : I → Trial) : I → Bool := fun i => red d (s i)
def count (x : I → Bool) := ∑ i, (x i).toNat

theorem count_both (s : I → Trial) :
    count (child false s) + count (child true s) =
      count (fun i => (s i).1) + count (fun i => (s i).2.1) := by
  unfold count child
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => red_count (s i))

theorem W_nonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : I → Trial) :
    0 ≤ W p s := prod_nonneg fun i _ => mass_nonneg (hp i).1 (hp i).2 _

variable [DecidableEq I]

theorem W_sum (p : I → ℝ) : (∑ s, W p s) = 1 := by
  unfold W
  rw [← Fintype.prod_sum (κ := fun _ : I => Trial) (fun i => mass (p i))]
  simp [mass_sum]

theorem child_point (p : I → ℝ) (d : Bool) (x : I → Bool) :
    (∑ s, if child d s = x then W p s else 0) = (1/2:ℝ)^Fintype.card I := by
  let g (i : I) (z : Trial) := if red d z = x i then mass (p i) z else 0
  calc
    _ = ∑ s : I → Trial, ∏ i, g i (s i) := by
      refine sum_congr rfl ?_
      intro s _
      by_cases h : child d s = x
      · rw [ite_eq_left h]
        exact prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
      · rw [ite_eq_right h]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp h
        exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    _ = ∏ i, ∑ z, g i z := (Fintype.prod_sum (κ := fun _ : I => Trial) g).symm
    _ = _ := by simp [g, red_marginal]

theorem child_expect (p : I → ℝ) (d : Bool) (f : (I → Bool) → ℝ) :
    (∑ s, W p s * f (child d s)) =
      ∑ x : I → Bool, (1/2:ℝ)^Fintype.card I * f x := by
  calc
    _ = ∑ x : I → Bool, (∑ s, if child d s = x then W p s else 0) * f x := by
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      simp
    _ = _ := by simp only [child_point]

theorem child_moment (p : I → ℝ) (d : Bool) (S : Finset I) :
    (∑ s, if ∀ i ∈ S, child d s i = true then W p s else 0) = (1/2:ℝ)^S.card := by
  let g (i : I) (z : Trial) :=
    if i ∈ S → red d z = true then mass (p i) z else 0
  have hg (i : I) : (∑ z, g i z) = if i ∈ S then 1/2 else 1 := by
    by_cases hi : i ∈ S
    · simp [g,hi,red_marginal]
    · simp [g,hi,mass_sum]
  calc
    _ = ∑ s : I → Trial, ∏ i, g i (s i) := by
      refine sum_congr rfl ?_
      intro s _
      by_cases h : ∀ i ∈ S, child d s i = true
      · rw [ite_eq_left h]
        exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
      · rw [ite_eq_right h]
        obtain ⟨i,hi⟩ := not_forall.mp h
        exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    _ = ∏ i, ∑ z, g i z := (Fintype.prod_sum (κ := fun _ : I => Trial) g).symm
    _ = _ := by simp [hg]

end JJLk.C1
