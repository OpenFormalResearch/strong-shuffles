module
public import K0Post
public import K6Serial
public import K0Pull

/-! Rectangular subblocks: the first and last pair of block shuffles are distinct. -/
@[expose] public section
noncomputable section
namespace JJLk.C6
open Finset Equiv
variable {L R Γ Ω Ξ I J : Type}
  [Fintype Γ] [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J]

def rectPost (P : C0.Shuffle (L ⊕ R) Γ) (X : C0.Shuffle L Ω) (Y : C0.Shuffle R Ξ) :
    C0.Shuffle (L ⊕ R) (Ω × Ξ × Γ) where
  w z := X.w z.1 * (Y.w z.2.1 * P.w z.2.2)
  perm z := (P.perm z.2.2).trans (sumCongr (X.perm z.1) (Y.perm z.2.1))
  nonneg _ := mul_nonneg (X.nonneg _) (mul_nonneg (Y.nonneg _) (P.nonneg _))
  norm := by
    simp only [Fintype.sum_prod_type, ← mul_sum,P.norm,Y.norm,X.norm,mul_one]

variable [DecidableEq L] [DecidableEq R]
  {P : C0.Shuffle (L ⊕ R) Γ} {X : C0.Shuffle L Ω} {Y : C0.Shuffle R Ξ}
  {A : C0.Shuffle L I} {B : C0.Shuffle R J}

namespace Net

def rectPost (p : Net P.w P.perm) (x : Net X.w X.perm) (y : Net Y.w Y.perm) :
    Net (C6.rectPost P X Y).w (C6.rectPost P X Y).perm :=
  (p.serial (x.parallel y) (fun z =>
    (P.perm z.1).trans (Equiv.sumCongr (X.perm z.2.1) (Y.perm z.2.2)))
    (fun _ _ _ => rfl)).reindex
      ⟨fun z => (z.2.2,z.1,z.2.1),fun z => (z.2.1,z.2.2,z.1),fun _ => rfl,fun _ => rfl⟩
      _ _ (by
        intro z
        change P.w z.2.2 * (X.w z.1 * Y.w z.2.1) = X.w z.1 * (Y.w z.2.1 * P.w z.2.2)
        ring) (fun _ => rfl)

theorem cost_rectPost (p : Net P.w P.perm) (x : Net X.w X.perm) (y : Net Y.w Y.perm) :
    (rectPost p x y).cost = p.cost + x.cost + y.cost := by
  apply (cost_serial p (x.parallel y) (fun z =>
    (P.perm z.1).trans (Equiv.sumCongr (X.perm z.2.1) (Y.perm z.2.2)))
    (fun _ _ _ => rfl)).trans
  rw [cost_parallel,Nat.add_assoc]

end Net

def rectKU (P : C0.Shuffle (L ⊕ R) Γ) (X : C0.Shuffle L Ω) (Y : C0.Shuffle R Ξ)
    (A : C0.Shuffle L I) (B : C0.Shuffle R J) :
    C0.Shuffle (L ⊕ R) ((Ω × Ξ × Γ) × I × J) where
  w := productMass (rectPost P X Y).w A.w B.w
  perm := combined (rectPost P X Y).perm A.perm B.perm
  nonneg z := mul_nonneg ((rectPost P X Y).nonneg z.1)
    (mul_nonneg (A.nonneg z.2.1) (B.nonneg z.2.2))
  norm := by
    simp only [productMass, Fintype.sum_prod_type, ← mul_sum, B.norm,A.norm,mul_one,
      rectPost,P.norm,Y.norm,X.norm]

theorem rectKU_spec [Fintype L] [Fintype R] [Nonempty L] [Nonempty R] {k : ℕ}
    (hs : SK k (leftSet L R) (rectPost P X Y).w (rectPost P X Y).perm)
    (ha : KU k A.w A.perm) (hb : KU k B.w B.perm) :
    KU k (rectKU P X Y A B).w (rectKU P X Y A B).perm :=
  combine hs ha hb

namespace Net

def rectKU (p : Net P.w P.perm) (x : Net X.w X.perm) (y : Net Y.w Y.perm)
    (a : Net A.w A.perm) (b : Net B.w B.perm) :
    Net (C6.rectKU P X Y A B).w (C6.rectKU P X Y A B).perm :=
  (Net.rectPost (P:=P) (X:=X) (Y:=Y) p x y).combine a b

theorem cost_rectKU (p : Net P.w P.perm) (x : Net X.w X.perm) (y : Net Y.w Y.perm)
    (a : Net A.w A.perm) (b : Net B.w B.perm) :
    (rectKU p x y a b).cost = p.cost + x.cost + y.cost + a.cost + b.cost := by
  apply (cost_combine (Net.rectPost (P:=P) (X:=X) (Y:=Y) p x y) a b).trans
  rw [cost_rectPost]

end Net
end JJLk.C6

namespace JJLk.C6
open Equiv
variable {L R Γ Ω Ξ : Type}
  [Fintype Γ] [Fintype Ω] [Fintype Ξ]
  [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] [Nonempty L] [Nonempty R]

theorem rect_step {k : ℕ} (P : C0.Shuffle (L ⊕ R) Γ)
    (X : C0.Shuffle L Ω) (Y : C0.Shuffle R Ξ)
    (p : Net P.w P.perm) (x : Net X.w X.perm) (y : Net Y.w Y.perm)
    (hs : SK k (leftSet L R) (rectPost P X Y).w (rectPost P X Y).perm)
    (hx : KU k X.w X.perm) (hy : KU k Y.w Y.perm) :
    ∃ (W : C0.Shuffle (L ⊕ R) ((Ω × Ξ × Γ) × Ω × Ξ)) (N : Net W.w W.perm),
      N.cost = p.cost + 2*x.cost + 2*y.cost ∧ KU k W.w W.perm := by
  refine ⟨rectKU P X Y X Y,
    Net.rectKU (P:=P) (X:=X) (Y:=Y) (A:=X) (B:=Y) p x y x y, ?_,
    rectKU_spec (P:=P) (X:=X) (Y:=Y) (A:=X) (B:=Y) hs hx hy⟩
  rw [Net.cost_rectKU]
  omega

end JJLk.C6
