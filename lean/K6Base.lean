module
public import K0Construct
public import K6Program
public import K0Post
public import Mathlib.Tactic.NormNum

/-! Base cases with exact lazy-transposition programs. -/
@[expose] public section
noncomputable section
namespace JJLk.C6
open Finset Equiv

def unitNet : Net (mass Unit) (id : Perm Unit → Perm Unit) where
  gates := Empty
  enum := inferInstance
  bits := ⟨fun _ _ => false, fun _ => Equiv.refl Unit,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  rate g := g.elim
  valid g := g.elim
  a g := g.elim
  b g := g.elim
  distinct g := g.elim
  order := []
  once := List.nodup_nil
  covers g := g.elim
  law t := by simp [mass]
  run _ _ := Subsingleton.elim _ _

def boolBits : Perm Bool ≃ (Unit → Bool) where
  toFun p _ := p false
  invFun z := if z () then Equiv.swap false true else Equiv.refl Bool
  left_inv p := by
    have hn := p.injective.ne (show false ≠ true by decide)
    ext x
    cases x <;> cases h₀ : p false <;> cases h₁ : p true <;> simp_all
  right_inv z := by
    funext i
    cases i
    cases h : z () <;> simp [h]

def boolNet : Net (mass Bool) (id : Perm Bool → Perm Bool) where
  gates := Unit
  enum := inferInstance
  bits := boolBits
  rate _ := 1/2
  valid _ := by norm_num
  a _ := false
  b _ := true
  distinct _ := by decide
  order := [()]
  once := by simp
  covers g := by simp
  law p := by
    simp only [mass,Fintype.card_perm,Fintype.card_bool,Fintype.prod_unique]
    unfold coin
    split <;> norm_num [Nat.factorial]
  run p x := by
    have he := congrArg (fun q : Perm Bool => q x) (boolBits.symm_apply_apply p)
    change gate false true (boolBits p ()) x = p x
    change (if boolBits p () then Equiv.swap false true else Equiv.refl Bool) x = p x at he
    cases h : boolBits p () <;> simp [h,gate] at he ⊢ <;> exact he

theorem empty_base (k : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : C0.Shuffle Unit Ω) (N : Net P.w P.perm),
      N.cost = 0 ∧ KU k P.w P.perm := by
  refine ⟨Perm Unit, inferInstance, C0.Shuffle.flat Unit, unitNet, rfl, ?_⟩
  intro I _ h x F
  rfl

theorem pair_base (k : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : C0.Shuffle Bool Ω) (N : Net P.w P.perm),
      N.cost = 1 ∧ KU k P.w P.perm := by
  refine ⟨Perm Bool, inferInstance, C0.Shuffle.flat Bool, boolNet, rfl, ?_⟩
  intro I _ h x F
  rfl

end JJLk.C6
