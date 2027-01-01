/-
Adapted from Mathlib/Analysis/Calculus/LocalExtr/Polynomial.lean
Copyright (c) 2021 Benjamin Davidson. All rights reserved.
Authors: Benjamin Davidson, Yury Kudryashov
and Mathlib/Analysis/Calculus/Deriv/Polynomial.lean
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Authors: Sébastien Gouëzel, Eric Wieser
Released under Apache 2.0 license as described in the mathlib LICENSE.
The local proof uses the cached basic calculus imports only.
-/
module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

@[expose] public section
noncomputable section
namespace JJLk.C7
open Polynomial

theorem poly_hasDerivAt (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => p.eval t) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using! hp.add hq
  | monomial n a =>
    simpa [mul_assoc, derivative_monomial] using! (hasDerivAt_pow n x).const_mul a

theorem interleaved (p : ℝ[X]) :
    p.roots.toFinset.card ≤ (p.derivative.roots.toFinset \ p.roots.toFinset).card + 1 := by
  rcases eq_or_ne (derivative p) 0 with hp' | hp'
  · rw [eq_C_of_derivative_eq_zero hp']
    simp
  have hp : p ≠ 0 := ne_of_apply_ne derivative (by rwa [derivative_zero])
  refine Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy _ => ?_
  rw [Multiset.mem_toFinset, mem_roots hp] at hx hy
  have hc : Continuous (fun t => p.eval t) :=
    continuous_iff_continuousAt.mpr fun t => (poly_hasDerivAt p t).continuousAt
  obtain ⟨z, hz1, hz2⟩ := exists_hasDerivAt_eq_zero
    (f' := fun t => p.derivative.eval t) hxy hc.continuousOn (hx.trans hy.symm)
    (fun t _ => poly_hasDerivAt p t)
  exact ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hp').mpr hz2), hz1⟩

theorem card_roots_le_derivative (p : ℝ[X]) :
    Multiset.card p.roots ≤ Multiset.card (derivative p).roots + 1 :=
  calc
    Multiset.card p.roots = ∑ x ∈ p.roots.toFinset, p.roots.count x :=
      (Multiset.toFinset_sum_count_eq _).symm
    _ = ∑ x ∈ p.roots.toFinset, (p.roots.count x - 1 + 1) :=
      (Eq.symm <| Finset.sum_congr rfl fun _ hx => tsub_add_cancel_of_le <|
        Nat.succ_le_iff.2 <| Multiset.count_pos.2 <| Multiset.mem_toFinset.1 hx)
    _ = (∑ x ∈ p.roots.toFinset, (p.rootMultiplicity x - 1)) + p.roots.toFinset.card := by
      simp only [Finset.sum_add_distrib, Finset.card_eq_sum_ones, count_roots]
    _ ≤ (∑ x ∈ p.roots.toFinset, p.derivative.rootMultiplicity x) +
          ((p.derivative.roots.toFinset \ p.roots.toFinset).card + 1) :=
      (add_le_add
        (Finset.sum_le_sum fun _ _ => rootMultiplicity_sub_one_le_derivative_rootMultiplicity _ _)
        (interleaved p))
    _ ≤ (∑ x ∈ p.roots.toFinset, p.derivative.roots.count x) +
          ((∑ x ∈ p.derivative.roots.toFinset \ p.roots.toFinset,
            p.derivative.roots.count x) + 1) := by
      simp only [← count_roots, Finset.card_eq_sum_ones]
      gcongr with x hx
      rw [Nat.succ_le_iff, Multiset.count_pos, ← Multiset.mem_toFinset]
      exact (Finset.mem_sdiff.1 hx).1
    _ = Multiset.card (derivative p).roots + 1 := by
      rw [← add_assoc, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union, ←
        Multiset.toFinset_sum_count_eq, ← Finset.sum_subset Finset.subset_union_right]
      intro x _ hx₂
      simpa only [Multiset.mem_toFinset, Multiset.count_eq_zero] using hx₂

end JJLk.C7
