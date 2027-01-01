module
public import JALaw

/-! Extend the two-sided matching to a larger site set, fixing every site
outside the matching. The old matching run lemma is independent of the bias. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.DisjointLayer
open Finset Equiv
variable {I E : Type}

def act (a : I ⊕ I → E) (t : I → Bool) : E → E :=
  Function.extend a (a ∘ C1.partner t) id

theorem act_on (a : I ⊕ I → E) (ha : Function.Injective a) (t : I → Bool) (x : I ⊕ I) :
    act a t (a x) = a (C1.partner t x) :=
  ha.extend_apply _ _ _

theorem act_off (a : I ⊕ I → E) (t : I → Bool) (x : E) (hx : ∀ i, x ≠ a i) :
    act a t x = x :=
  Function.extend_apply' _ _ _ (fun ⟨i,hi⟩ => hx i hi.symm)

theorem act_twice (a : I ⊕ I → E) (ha : Function.Injective a) (t : I → Bool) (x : E) :
    act a t (act a t x) = x := by
  by_cases h : ∃ i, x = a i
  · obtain ⟨i,rfl⟩ := h
    rw [act_on a ha, act_on a ha, C1.partner_twice]
  · have hx : ∀ i, x ≠ a i := fun i hi => h ⟨i,hi⟩
    rw [act_off a t x hx, act_off a t x hx]

def perm (a : I ⊕ I → E) (ha : Function.Injective a) (t : I → Bool) : Perm E :=
  ⟨act a t, act a t, act_twice a ha t, act_twice a ha t⟩

variable [Fintype I] [DecidableEq I]

def circuit (I : Type) [Fintype I] [DecidableEq I]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    C6.Net (weight p) (C1.onePerm (I := I)) where
  gates := I
  enum := inferInstance
  bits := Equiv.refl _
  rate _ := p
  valid _ := ⟨hp,hp'⟩
  a := Sum.inl
  b := Sum.inr
  distinct _ := by simp
  order := (univ : Finset I).toList
  once := nodup_toList _
  covers _ := by simp
  law _ := rfl
  run t x := by
    change (univ : Finset I).toList.foldl (C1.jump t) x = C1.partner t x
    rw [C1.run_matching _ _ (nodup_toList _)]
    simp

variable [DecidableEq E]

def program (a : I ⊕ I → E) (ha : Function.Injective a)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Prog E where
  Ω := I → Bool
  w := weight p
  σ := perm a ha
  net := (circuit I p hp hp').lift a ha (perm a ha) (act_on a ha) (act_off a)

end JJLk.Pair.DisjointLayer
