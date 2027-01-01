module
public import K0Post

/-! The last independent block can be removed. Pure inclusion moments need
only be correct after the corresponding side permutation has been applied. -/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Finset Equiv
variable {E Ω Ξ I J : Type} [Fintype E] [DecidableEq E]
  [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J] {k r : ℕ}

def Pure (k : ℕ) (w : Ω → ℝ) (A : Ω → Finset E) (L : Shuffle E I)
    (v : Ξ → ℝ) (B : Ξ → Finset E) : Prop :=
  ∀ S : Finset E, S.card ≤ k →
    C3.applyLaw L.w L.perm (C3.moment w A) S = C3.moment v B S

namespace Split
variable (P : Split E Ω) (Q : Split E Ξ) (L : Shuffle E I) (R : Shuffle E J)

def first : Split E (I × Ω) where
  w t := L.w t.1 * P.w t.2
  left t := (P.left t.2).image (L.perm t.1)
  right t := P.right t.2
  balance t := by
    rw [card_image_of_injective _ (L.perm t.1).injective]
    exact P.balance _

theorem first_finish (S T : Finset E) :
    P.finish L R S T = (P.first L).avgRight R S T := by
  simp only [finish,avgRight_eq,first,Fintype.sum_prod_type,test,pull,C3.pull_subset,
    mul_sum,mul_assoc]

theorem weaker (h : Pure k P.w P.left L Q.w Q.left) (hr : R.smooth r)
    (S T : Finset E) (hst : S.card + T.card ≤ k) (ht : T.card ≤ r) :
    P.finish L R S T = Q.avgRight R S T := by
  have hm : Same k (P.first L).w Q.w (P.first L).left Q.left := by
    intro A hA
    have he := h A hA
    rw [C3.applyLaw_eq] at he
    exact he
  rw [first_finish,(P.first L).replace_eq R hr S T ht,Q.replace_eq R hr S T ht]
  refine sum_congr rfl (fun j _ => ?_)
  rw [replaced_compare _ Q hm S _ (by rw [pull_card]; exact hst)]

end Split

namespace Shuffle
variable (P : Shuffle (E ⊕ E) Ω) (L : Shuffle E I) (R : Shuffle E J)

abbrev ref (E : Type) [Fintype E] [DecidableEq E] := (flat (E ⊕ E)).halves

theorem stable_right (S T : Finset E) :
    (ref E).avgRight R S T = (ref E).moment S T := by
  have he (j : J) : (ref E).moment S (pull (R.perm j) T) = (ref E).moment S T := by
    simpa only [pull,Equiv.refl_symm,Equiv.coe_refl,image_id,ref] using
      fixed S T (Equiv.refl E) (R.perm j)
  simp only [Split.avgRight,he,← sum_mul,R.norm,one_mul]

theorem stable_left (S T : Finset E) :
    (ref E).reflect.avgRight L T S = (ref E).moment S T := by
  have he (i : I) : (ref E).reflect.moment T (pull (L.perm i) S) = (ref E).moment S T := by
    have he' : (ref E).moment (pull (L.perm i) S) T = (ref E).moment S T := by
      simpa only [pull,Equiv.refl_symm,Equiv.coe_refl,image_id,ref] using
        fixed S T (L.perm i) (Equiv.refl E)
    rw [← he']
    refine sum_congr rfl (fun z _ => congrArg ((ref E).w z * ·) (mul_comm _ _))
  simp only [Split.avgRight,he,← sum_mul,L.norm,one_mul]

theorem short (hl : C6.KU r L.w L.perm) (hr : C6.KU r R.w R.perm)
    (hk : k / 2 ≤ r)
    (hL : Pure k P.w P.halves.left L (ref E).w (ref E).left)
    (hR : Pure k P.w P.halves.right R (ref E).w (ref E).right) :
    C6.SK k (C6.leftSet E E) (P.post L R).w (P.post L R).perm := by
  apply C6.SK_of_moments
  intro S T hst
  change (P.post L R).halves.moment S T = (ref E).moment S T
  rw [post_moment]
  by_cases ht : T.card ≤ r
  · exact (P.halves.weaker (ref E) L R hL (hr.smooth (L := R)) S T hst ht).trans
      (stable_right R S T)
  · rw [Split.mirror]
    exact (P.halves.reflect.weaker (ref E).reflect R L hR (hl.smooth (L := L)) T S
      (by omega) (by omega)).trans (stable_left L S T)

end Shuffle
end JJLk.C0
