module
public import JPBase

/-! Sharp two-point actions and their finite averages.
No closure under composition is required of the family. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset

def Sharp {M G : Type} (π : G → Perm M) : Prop :=
  ∀ x y u v : M, x ≠ y → u ≠ v → ∃! g : G, π g x = u ∧ π g y = v

namespace Sharp
variable {M G : Type} {π : G → Perm M}

theorem symm (h : Sharp π) : Sharp (fun g => (π g).symm) := by
  intro x y u v hxy huv
  simp only [Equiv.symm_apply_eq]
  simpa only [eq_comm] using h u v x y huv hxy

variable [Fintype G] [Fintype M] [DecidableEq M]

/-- A batch samples each ordered pair of distinct points once. -/
theorem sum_pair {A : Type} [AddCommMonoid A] (h : Sharp π) {x y : M} (hxy : x ≠ y)
    (f : M → M → A) :
    (∑ g, f (π g x) (π g y)) = ∑ u, ∑ v, if u ≠ v then f u v else 0 := by
  rw [← Fintype.sum_prod_type' (fun u v : M => if u ≠ v then f u v else 0)]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun g _ => (π g x, π g y)) ?_ ?_ ?_ (by intros; rfl)
  · exact fun g _ => mem_filter.mpr ⟨mem_univ _, (π g).injective.ne hxy⟩
  · intro g _ k _ hgk
    exact (h x y (π k x) (π k y) hxy ((π k).injective.ne hxy)).unique
      (Prod.mk.inj hgk) ⟨rfl, rfl⟩
  · rintro ⟨u, v⟩ huv
    obtain ⟨g, ⟨hgu, hgv⟩, _⟩ := h x y u v hxy (mem_filter.mp huv).2
    exact ⟨g, mem_univ _, Prod.ext hgu hgv⟩

/-- Single-coordinate marginal. The nontriviality hypothesis is necessary
since the sharp two-point condition on a singleton is vacuous. -/
theorem sum_one [Nontrivial M] (h : Sharp π) (x : M) (f : M → ℝ) :
    (∑ g, f (π g x)) = ((Fintype.card M : ℝ) - 1) * ∑ u, f u := by
  obtain ⟨y, hy⟩ := exists_ne x
  rw [h.sum_pair hy.symm (fun u _ => f u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu : 1 ≤ Fintype.card M := Fintype.card_pos
  simp only [← Finset.sum_filter, ne_comm (a := u), Finset.filter_ne', Finset.sum_const,
    Finset.card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul, Nat.cast_sub hu, Nat.cast_one]

end Sharp
end JJLk.Pair
