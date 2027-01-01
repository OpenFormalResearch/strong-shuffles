module
public import K6Blocks
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.List.Nodup

/-! Physical witnesses for finite laws. Every gate is a transposition of distinct
sites. The sample is bijective with the bit cube and has the independent product law. -/
@[expose] public section
noncomputable section
namespace JJLk.C6
open Finset Equiv
variable {E D Ω Γ Ξ G : Type}

def gate [DecidableEq E] (a b : E) (bit : Bool) (x : E) : E :=
  if bit then Equiv.swap a b x else x

def coin (p : ℝ) (bit : Bool) : ℝ := if bit then p else 1-p

structure Net [DecidableEq E] (w : Ω → ℝ) (σ : Ω → Perm E) where
  gates : Type
  enum : Fintype gates
  bits : Ω ≃ (gates → Bool)
  rate : gates → ℝ
  valid : ∀ i, 0 ≤ rate i ∧ rate i ≤ 1
  a : gates → E
  b : gates → E
  distinct : ∀ i, a i ≠ b i
  order : List gates
  once : order.Nodup
  covers : ∀ i, i ∈ order
  law : ∀ t, w t = ∏ g ∈ @Finset.univ gates enum, coin (rate g) (bits t g)
  run : ∀ t x, order.foldl (fun y g => gate (a g) (b g) (bits t g) y) x = σ t x

theorem reverse_fold (f : E → G → E) (h : ∀ x i, f (f x i) i = x)
    (s : List G) (x : E) : s.reverse.foldl f (s.foldl f x) = x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,h]

namespace Net
variable [DecidableEq E] {w : Ω → ℝ} {σ : Ω → Perm E}

def cost (P : Net w σ) : ℕ := P.order.length

def inverse (P : Net w σ) : Net w (fun t => (σ t).symm) where
  gates := P.gates
  enum := P.enum
  bits := P.bits
  rate := P.rate
  valid := P.valid
  a := P.a
  b := P.b
  distinct := P.distinct
  order := P.order.reverse
  once := List.nodup_reverse.mpr P.once
  covers g := List.mem_reverse.mpr (P.covers g)
  law := P.law
  run t x := by
    have hr := reverse_fold (fun y g => gate (P.a g) (P.b g) (P.bits t g) y)
      (by intro y g; cases P.bits t g <;> simp [gate]) P.order ((σ t).symm x)
    rw [P.run,Equiv.apply_symm_apply] at hr
    exact hr

theorem cost_inverse (P : Net w σ) : P.inverse.cost = P.cost :=
  List.length_reverse

def reindex (P : Net w σ) (e : Ξ ≃ Ω) (v : Ξ → ℝ) (τ : Ξ → Perm E)
    (hw : ∀ t, w (e t) = v t) (hp : ∀ t, σ (e t) = τ t) : Net v τ where
  gates := P.gates
  enum := P.enum
  bits := e.trans P.bits
  rate := P.rate
  valid := P.valid
  a := P.a
  b := P.b
  distinct := P.distinct
  order := P.order
  once := P.once
  covers := P.covers
  law t := (hw t).symm.trans (P.law (e t))
  run t x := (P.run (e t) x).trans (congrArg (fun p : Perm E => p x) (hp t))

def lift [DecidableEq D] (P : Net w σ) (u : E → D) (hu : Function.Injective u)
    (τ : Ω → Perm D) (ht : ∀ t x, τ t (u x) = u (σ t x))
    (hf : ∀ t y, (∀ x, y ≠ u x) → τ t y = y) : Net w τ where
  gates := P.gates
  enum := P.enum
  bits := P.bits
  rate := P.rate
  valid := P.valid
  a := u ∘ P.a
  b := u ∘ P.b
  distinct g := hu.ne (P.distinct g)
  order := P.order
  once := P.once
  covers := P.covers
  law := P.law
  run t y := by
    let f := fun (x : D) g => gate (u (P.a g)) (u (P.b g)) (P.bits t g) x
    let f₀ := fun x g => gate (P.a g) (P.b g) (P.bits t g) x
    change P.order.foldl f y = _
    by_cases hy : ∃ x, y = u x
    · obtain ⟨x,rfl⟩ := hy
      have hr (s : List P.gates) (z : E) : s.foldl f (u z) = u (s.foldl f₀ z) := by
        induction s generalizing z with
        | nil => rfl
        | cons g s ih =>
          have he : f (u z) g = u (f₀ z g) := by
            cases hb : P.bits t g <;> simp [f,f₀,gate,hb,hu.swap_apply]
          rw [List.foldl_cons,List.foldl_cons,he,ih]
      rw [ht,hr]
      exact congrArg u (P.run t x)
    · have hny : ∀ x, y ≠ u x := fun x hx => hy ⟨x,hx⟩
      have hr (s : List P.gates) : s.foldl f y = y := by
        induction s with
        | nil => rfl
        | cons g s ih =>
          have he : f y g = y := by
            simp [f,gate, Equiv.swap_apply_of_ne_of_ne (hny (P.a g)) (hny (P.b g))]
          rw [List.foldl_cons,he,ih]
      exact (hr _).trans (hf t y hny).symm

def relabel [DecidableEq D] (P : Net w σ) (e : E ≃ D) (τ : Ω → Perm D)
    (ht : ∀ t x, τ t (e x) = e (σ t x)) : Net w τ :=
  P.lift e e.injective τ ht (fun _ y h => (h (e.symm y) (e.apply_symm_apply y).symm).elim)

end Net
end JJLk.C6
