module
public import K6Bridge
public import K3Moments

/-! Independent postcomposition of a red-set sample by two side permutations. -/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Finset Equiv
variable {E Ω I J : Type} [Fintype E] [DecidableEq E]
  [Fintype Ω] [Fintype I] [Fintype J] {k : ℕ}

namespace Shuffle

def flat (E : Type) [Fintype E] [DecidableEq E] : Shuffle E (Perm E) where
  w := C6.mass E
  perm := id
  nonneg _ := by unfold C6.mass; positivity
  norm := C6.mass_sum _

variable (P : Shuffle (E ⊕ E) Ω) (L : Shuffle E I) (R : Shuffle E J)

def halves : Split E Ω := C6.redSplit P.w P.perm

def post : Shuffle (E ⊕ E) (I × J × Ω) where
  w z := L.w z.1 * (R.w z.2.1 * P.w z.2.2)
  perm z := (P.perm z.2.2).trans (sumCongr (L.perm z.1) (R.perm z.2.1))
  nonneg _ := mul_nonneg (L.nonneg _) (mul_nonneg (R.nonneg _) (P.nonneg _))
  norm := by
    simp only [Fintype.sum_prod_type, ← mul_sum,P.norm,R.norm,L.norm,mul_one]

theorem post_left (i : I) (j : J) (z : Ω) :
    (P.post L R).halves.left (i,j,z) = (P.halves.left z).image (L.perm i) := by
  ext x
  change x ∈ ((C6.leftSet E E).image ((P.perm z).trans
    (sumCongr (L.perm i) (R.perm j)))).toLeft ↔
      x ∈ ((C6.leftSet E E).image (P.perm z)).toLeft.image (L.perm i)
  simp only [mem_toLeft, C6.image_mem]
  rfl

theorem post_right (i : I) (j : J) (z : Ω) :
    (P.post L R).halves.right (i,j,z) = (P.halves.right z).image (R.perm j) := by
  ext x
  change x ∈ ((C6.leftSet E E).image ((P.perm z).trans
    (sumCongr (L.perm i) (R.perm j)))).toRight ↔
      x ∈ ((C6.leftSet E E).image (P.perm z)).toRight.image (R.perm j)
  simp only [mem_toRight, C6.image_mem]
  rfl

theorem post_moment (S T : Finset E) :
    (P.post L R).halves.moment S T = P.halves.finish L R S T := by
  simp only [Split.moment,Split.finish,Split.avgRight,Fintype.sum_prod_type,
    post_left,post_right,test,pull,C3.pull_subset,mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl (fun z _ => ?_)))
  simp only [halves,C6.redSplit,post,mul_assoc]

def after {A : Type} (p : Perm A) : Perm (Perm A) where
  toFun q := q.trans p
  invFun q := q.trans p.symm
  left_inv q := by ext x; simp
  right_inv q := by ext x; simp

theorem fixed (S T : Finset E) (p q : Perm E) :
    (flat (E ⊕ E)).halves.moment (pull p S) (pull q T) =
      (flat (E ⊕ E)).halves.moment S T := by
  let H := C6.leftSet E E
  let F := fun a : Perm (E ⊕ E) => test S (H.image a).toLeft * test T (H.image a).toRight
  refine Eq.trans ?_ (C6.avg_change (after (sumCongr p q)) F)
  apply sum_congr rfl
  intro a _
  have hl : (H.image (a.trans (sumCongr p q))).toLeft = (H.image a).toLeft.image p :=
    post_left (flat (E ⊕ E)) (flat E) (flat E) p q a
  have hr : (H.image (a.trans (sumCongr p q))).toRight = (H.image a).toRight.image q :=
    post_right (flat (E ⊕ E)) (flat E) (flat E) p q a
  change C6.mass _ a * (test (pull p S) (H.image a).toLeft * test (pull q T) (H.image a).toRight) =
    C6.mass _ a * F (a.trans (sumCongr p q))
  simp only [F,hl,hr,test,pull,C3.pull_subset]

theorem stationary (S T : Finset E) :
    (flat (E ⊕ E)).halves.finish L R S T = (flat (E ⊕ E)).halves.moment S T := by
  simp only [Split.finish,Split.avgRight,fixed,← sum_mul,R.norm,L.norm,one_mul]

end Shuffle
end JJLk.C0
