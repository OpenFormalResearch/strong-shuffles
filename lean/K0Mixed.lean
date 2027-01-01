module
public import K0Pull
public import K5Restrict

/-! Recovering joint moments from pure moments, without independence of the two color sets. -/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Finset
universe u v w t f
variable {E : Type u} [Fintype E] [DecidableEq E]
    {Ω : Type v} {Ξ : Type w} {I : Type t} {J : Type f}
    [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J] {k r : ℕ}

structure Split (E : Type u) (Ω : Type v) [Fintype E] where
  w : Ω → ℝ
  left : Ω → Finset E
  right : Ω → Finset E
  balance : ∀ z, (left z).card + (right z).card = Fintype.card E

def Same (k : ℕ) (w : Ω → ℝ) (v : Ξ → ℝ) (A : Ω → Finset E) (B : Ξ → Finset E) : Prop :=
  ∀ S : Finset E, S.card ≤ k →
    (∑ i, w i * test S (A i)) = ∑ j, v j * test S (B j)

namespace Split
variable (P : Split E Ω) (Q : Split E Ξ) (L : Shuffle E I) (R : Shuffle E J)

def moment (S T : Finset E) : ℝ := ∑ z, P.w z * (test S (P.left z) * test T (P.right z))

def avgRight (R : Shuffle E J) (S T : Finset E) : ℝ :=
  ∑ j, R.w j * P.moment S (pull (R.perm j) T)

def finish (L : Shuffle E I) (R : Shuffle E J) (S T : Finset E) : ℝ :=
  ∑ i, L.w i * P.avgRight R (pull (L.perm i) S) T

def reflect : Split E Ω where
  w := P.w
  left := P.right
  right := P.left
  balance z := (Nat.add_comm _ _).trans (P.balance z)

def replace : Split E Ω where
  w := P.w
  left := P.left
  right z := (P.left z)ᶜ
  balance z := by
    rw [card_compl]
    exact Nat.add_sub_of_le (card_le_univ _)

theorem avgRight_eq (S T : Finset E) :
    P.avgRight R S T =
      ∑ z, P.w z * (test S (P.left z) * R.chance T (P.right z)) := by
  simp only [avgRight,moment,Shuffle.chance,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
  ring

theorem replace_eq (h : R.smooth r) (S T : Finset E) (ht : T.card ≤ r) :
    P.avgRight R S T = P.replace.avgRight R S T := by
  rw [avgRight_eq,avgRight_eq]
  refine sum_congr rfl (fun z _ => ?_)
  have hc : (P.right z).card = (P.left z)ᶜ.card := by
    rw [card_compl]
    have hsum := P.balance z
    omega
  rw [h T ht _ _ hc]
  rfl

theorem cut (S T A : Finset E) :
    test S ((S ∪ T) ∩ A) * test T ((S ∪ T) ∩ A)ᶜ =
      test S A * test T Aᶜ := by
  have hs : S ⊆ (S ∪ T) ∩ A ↔ S ⊆ A :=
    ⟨fun h x hx => (mem_inter.mp (h hx)).2,
     fun h x hx => mem_inter.mpr ⟨mem_union_left _ hx,h hx⟩⟩
  have ht : T ⊆ ((S ∪ T) ∩ A)ᶜ ↔ T ⊆ Aᶜ := by
    constructor
    · intro h x hx
      exact mem_compl.mpr (fun ha => (mem_compl.mp (h hx)) (mem_inter.mpr ⟨mem_union_right _ hx,ha⟩))
    · intro h x hx
      exact mem_compl.mpr (fun ha => (mem_compl.mp (h hx)) (mem_inter.mp ha).2)
  simp only [test,hs,ht]

theorem replaced_compare (h : Same k P.w Q.w P.left Q.left)
    (S T : Finset E) (hst : S.card + T.card ≤ k) :
    P.replace.moment S T = Q.replace.moment S T := by
  let G := fun U : Finset E => test S U * test T Uᶜ
  have hs : (S ∪ T).card ≤ k := (card_union_le _ _).trans hst
  have hg := C5.restrict_eq P.w Q.w P.left Q.left h (S ∪ T) hs G
  simp only [G,cut] at hg
  exact hg

theorem small_right (h : Same k P.w Q.w P.left Q.left)
    (hr : R.smooth r) (S T : Finset E) (hst : S.card + T.card ≤ k) (ht : T.card ≤ r) :
    P.finish L R S T = Q.finish L R S T := by
  unfold finish
  refine sum_congr rfl (fun i _ => ?_)
  rw [P.replace_eq R hr _ _ ht,Q.replace_eq R hr _ _ ht]
  apply congrArg (L.w i * ·)
  refine sum_congr rfl (fun j _ => ?_)
  rw [replaced_compare P Q h _ _ (by rw [pull_card,pull_card]; exact hst)]

theorem mirror (S T : Finset E) :
    P.finish L R S T = P.reflect.finish R L T S := by
  simp only [finish,avgRight,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
  have hflip (U V : Finset E) : P.moment U V = P.reflect.moment V U := by
    refine sum_congr rfl (fun z _ => ?_)
    exact congrArg (P.w z * ·) (mul_comm _ _)
  rw [hflip]
  ring

theorem compare (hleft : Same k P.w Q.w P.left Q.left)
    (hright : Same k P.w Q.w P.right Q.right)
    (hl : L.smooth r) (hr : R.smooth r) (hk : k / 2 ≤ r)
    (S T : Finset E) (hst : S.card + T.card ≤ k) :
    P.finish L R S T = Q.finish L R S T := by
  by_cases ht : T.card ≤ r
  · exact small_right P Q L R hleft hr S T hst ht
  · rw [P.mirror,Q.mirror]
    exact small_right P.reflect Q.reflect R L hright hl T S (by omega) (by omega)
