module
public import K0Post

/-! Conditioning a block shuffle on the number of red points in the second
block. The two finite types have no relation between their cardinalities. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset Equiv
variable {L R Γ Ω Ξ : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  [Fintype Γ] [Fintype Ω] [Fintype Ξ] {k : ℕ}

omit [Fintype L] [Fintype R] in
theorem rect_split (S H : Finset (L ⊕ R)) :
    C0.test S H = C0.test S.toLeft H.toLeft * C0.test S.toRight H.toRight := by
  have hrel : S ⊆ H ↔ S.toLeft ⊆ H.toLeft ∧ S.toRight ⊆ H.toRight := by
    simpa only [toLeft_disjSum_toRight] using
      (disjSum_subset (s := S.toLeft) (t := S.toRight) (u := H))
  by_cases hL : S.toLeft ⊆ H.toLeft <;> by_cases hR : S.toRight ⊆ H.toRight <;>
    simp [C0.test,hrel,hL,hR]

omit [Fintype L] [Fintype R] in
theorem rect_test (S H : Finset (L ⊕ R)) (π : Perm (L ⊕ R)) (p : Perm L) (q : Perm R) :
    C0.test S (H.image (π.trans (sumCongr p q))) =
      C0.test (C0.pull p S.toLeft) (H.image π).toLeft *
      C0.test (C0.pull q S.toRight) (H.image π).toRight := by
  have hl : (H.image (π.trans (sumCongr p q))).toLeft = (H.image π).toLeft.image p := by
    ext x
    simp only [mem_toLeft,C6.image_mem]
    rfl
  have hr : (H.image (π.trans (sumCongr p q))).toRight = (H.image π).toRight.image q := by
    ext x
    simp only [mem_toRight,C6.image_mem]
    rfl
  rw [rect_split,hl,hr]
  simp only [C0.test,C0.pull,pull_subset]

variable (Q : C0.Shuffle L Ω) (U : C0.Shuffle R Ξ)
  (S H : Finset (L ⊕ R))

def rectEval (π : Perm (L ⊕ R)) (i : Ω) (j : Ξ) : ℝ :=
  C0.test S (H.image (π.trans (sumCongr (Q.perm i) (U.perm j))))

def rectKernel (π : Perm (L ⊕ R)) : ℝ :=
  C6.expect Q.w (fun i => C6.expect U.w (rectEval Q U S H π i))

omit [Fintype L] [Fintype R] in
theorem rect_product (π : Perm (L ⊕ R)) :
    rectKernel Q U S H π =
      Q.chance S.toLeft (H.image π).toLeft * U.chance S.toRight (H.image π).toRight := by
  unfold rectKernel C6.expect C0.Shuffle.chance
  rw [sum_mul_sum]
  simp only [mul_sum,rectEval,rect_test]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  ring

def rightCount (π : Perm (L ⊕ R)) : ℕ := (H.image π).toRight.card

omit [Fintype L] [Fintype R] in
theorem rect_factor (hq : Q.smooth k) (hu : U.smooth k) (hs : S.card ≤ k) :
    Function.FactorsThrough (rectKernel Q U S H) (rightCount H) := by
  intro π ρ hh
  have hc : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  have hp : (H.image π).toLeft.card + (H.image π).toRight.card = H.card :=
    card_toLeft_add_card_toRight.trans (card_image_of_injective _ π.injective)
  have hr : (H.image ρ).toLeft.card + (H.image ρ).toRight.card = H.card :=
    card_toLeft_add_card_toRight.trans (card_image_of_injective _ ρ.injective)
  unfold rightCount at hh
  rw [rect_product,rect_product,
    hq S.toLeft (by omega) (H.image π).toLeft (H.image ρ).toLeft (by omega),
    hu S.toRight (by omega) _ _ hh]

theorem rect_stationary :
    C6.avg (rectKernel Q U S H) =
      C6.avg (fun π : Perm (L ⊕ R) => C0.test S (H.image π)) := by
  let F := fun π : Perm (L ⊕ R) => C0.test S (H.image π)
  have hf (i : Ω) (j : Ξ) :
      C6.expect (C6.mass (L ⊕ R)) (fun π => rectEval Q U S H π i j) = C6.avg F :=
    C6.avg_change (C0.Shuffle.after (sumCongr (Q.perm i) (U.perm j))) F
  unfold C6.avg rectKernel
  rw [C6.expect_comm (C6.mass (L ⊕ R)) Q.w
    (fun π i => C6.expect U.w (rectEval Q U S H π i))]
  have he (i : Ω) : C6.expect (C6.mass (L ⊕ R))
      (fun π => C6.expect U.w (rectEval Q U S H π i)) = C6.avg F := by
    rw [C6.expect_comm (C6.mass (L ⊕ R)) U.w (fun π j => rectEval Q U S H π i j)]
    simp_rw [hf]
    exact C6.expect_const U.norm _
  simp_rw [he]
  exact C6.expect_const Q.norm _

end JJLk.C3
