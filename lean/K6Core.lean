module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Ordered observations of finite permutation samplers. -/
@[expose] public section
noncomputable section
namespace JJLk.C6
open Finset Equiv
variable {E I Ω Ξ : Type}

def expect [Fintype Ω] (w : Ω → ℝ) (F : Ω → ℝ) : ℝ := ∑ t, w t * F t

theorem expect_congr [Fintype Ω] (w : Ω → ℝ) {F G : Ω → ℝ}
    (h : ∀ t, F t = G t) : expect w F = expect w G :=
  congrArg (expect w) (funext h)

theorem expect_comm [Fintype Ω] [Fintype Ξ] (w : Ω → ℝ) (v : Ξ → ℝ)
    (F : Ω → Ξ → ℝ) :
    expect w (fun t => expect v (F t)) =
    expect v (fun s => expect w (fun t => F t s)) := by
  unfold expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun s _ => sum_congr rfl (fun t _ => mul_left_comm _ _ _))

theorem expect_const [Fintype Ω] {w : Ω → ℝ} (hw : ∑ t, w t = 1) (c : ℝ) :
    expect w (fun _ => c) = c := by
  rw [expect, ← sum_mul, hw, one_mul]

def mass (E : Type) [Fintype E] [DecidableEq E] (_ : Perm E) : ℝ :=
  (Fintype.card (Perm E) : ℝ)⁻¹

def avg [Fintype E] [DecidableEq E] (F : Perm E → ℝ) : ℝ :=
  expect (mass E) F

theorem mass_sum (E : Type) [Fintype E] [DecidableEq E] :
    ∑ p, mass E p = 1 := by
  have h : (Fintype.card (Perm E) : ℝ) ≠ 0 := by positivity
  simp [mass, h]

theorem avg_change [Fintype E] [DecidableEq E] (e : Perm (Perm E)) (F : Perm E → ℝ) :
    avg (fun p => F (e p)) = avg F :=
  Equiv.sum_comp e (fun p => mass E p * F p)

def before (p : Perm E) : Perm (Perm E) where
  toFun q := p.trans q
  invFun q := p.symm.trans q
  left_inv q := by ext x; simp
  right_inv q := by ext x; simp

def inverseThen (p : Perm E) : Perm (Perm E) where
  toFun q := q.symm.trans p
  invFun q := p.trans q.symm
  left_inv q := by ext x; simp
  right_inv q := by ext x; simp

/-- Matching the uniform distribution on every ordered list of length at most k. -/
def KU [Fintype E] [DecidableEq E] [Fintype Ω] (k : ℕ)
    (w : Ω → ℝ) (σ : Ω → Perm E) : Prop :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ k →
    ∀ (x : I → E) (F : (I → E) → ℝ),
      expect w (fun t => F (σ t ∘ x)) = avg (fun p => F (p ∘ x))

theorem KU.norm [Fintype E] [DecidableEq E] [Fintype Ω] {k : ℕ}
    {w : Ω → ℝ} {σ : Ω → Perm E} (h : KU k w σ) :
    ∑ t, w t = 1 := by
  have he := h Empty (by simp) (fun x => Empty.elim x) (fun _ => 1)
  simpa [expect, avg, mass_sum] using he

theorem KU.ordered [Fintype E] [DecidableEq E] [Fintype Ω] [Fintype I] {k : ℕ}
    {w : Ω → ℝ} {σ : Ω → Perm E} (h : KU k w σ)
    (hk : Fintype.card I ≤ k) (x y : I → E) :
    (∑ t, w t * (if σ t ∘ x = y then (1 : ℝ) else 0)) =
    ∑ p : Perm E, mass E p * (if p ∘ x = y then (1 : ℝ) else 0) :=
  h I hk x (fun z => if z = y then 1 else 0)

/-- A global permutation, restricted to arrows staying within a fixed side,
extends on that side. No transitivity hypothesis is required. -/
theorem side_extension {L : Type} [Fintype L] (ρ : Perm E)
    (u : L → E) (hu : Function.Injective u) :
    ∃ p : Perm L, ∀ a b : L, ρ (u a) = u b → p a = b := by
  classical
  let D := {v : L × L // ρ (u v.1) = u v.2}
  have hf : Function.Injective (fun i : D => i.val.1) := by
    intro i j h
    exact Subtype.ext (Prod.ext h (hu (i.property.symm.trans
      ((congrArg (fun a => ρ (u a)) h).trans j.property))))
  have hg : Function.Injective (fun i : D => i.val.2) := by
    intro i j h
    exact Subtype.ext (Prod.ext (hu (ρ.injective
      (i.property.trans ((congrArg u h).trans j.property.symm)))) h)
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  exact ⟨p, fun a b h => hp ⟨(a,b), h⟩⟩

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

def leftSet (L R : Type) [Fintype L] [DecidableEq L] [DecidableEq R] :
    Finset (L ⊕ R) := univ.image Sum.inl

theorem image_mem [DecidableEq E] (H : Finset E) (π : Perm E) (x : E) :
    x ∈ H.image π ↔ π.symm x ∈ H := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨π.symm x, h, π.apply_symm_apply x⟩

theorem align (π τ : Perm (L ⊕ R)) (x : I → L ⊕ R)
    (h : ∀ i, π.symm (x i) ∈ leftSet L R ↔ τ.symm (x i) ∈ leftSet L R) :
    ∃ (p : Perm L) (q : Perm R),
      ∀ i, Equiv.sumCongr p q (π.symm (x i)) = τ.symm (x i) := by
  obtain ⟨p,hp⟩ := side_extension (π.trans τ.symm) (Sum.inl : L → L ⊕ R) Sum.inl_injective
  obtain ⟨q,hq⟩ := side_extension (π.trans τ.symm) (Sum.inr : R → L ⊕ R) Sum.inr_injective
  refine ⟨p,q,fun i => ?_⟩
  have hi := h i
  have he : (π.trans τ.symm) (π.symm (x i)) = τ.symm (x i) := by simp
  cases ha : π.symm (x i) with
  | inl a =>
    cases hb : τ.symm (x i) with
    | inl b =>
      rw [ha,hb] at he
      exact congrArg Sum.inl (hp a b he)
    | inr b => simp [ha,hb,leftSet] at hi
  | inr a =>
    cases hb : τ.symm (x i) with
    | inl b => simp [ha,hb,leftSet] at hi
    | inr b =>
      rw [ha,hb] at he
      exact congrArg Sum.inr (hq a b he)

end JJLk.C6
