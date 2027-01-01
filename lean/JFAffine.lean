module
public import JFSharp
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Explicit affine permutations for the two-point grid. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv

/-- Simultaneous changes of the point set and the enumerating type. -/
theorem Sharp.relabel {M D G H : Type} {π : G → Perm M} (h : Sharp π)
    (e : M ≃ D) (r : H ≃ G) : Sharp (fun i => e.permCongr (π (r i))) := by
  intro x y u v hxy huv
  obtain ⟨g, hg, huniq⟩ := h _ _ _ _ (e.symm.injective.ne hxy) (e.symm.injective.ne huv)
  simp only [Equiv.permCongr_apply, ← e.eq_symm_apply]
  refine ⟨r.symm g, by simpa only [Equiv.apply_symm_apply] using hg, ?_⟩
  intro i hi
  exact r.eq_symm_apply.mpr (huniq (r i) hi)

variable {K : Type} [Field K]

/-- Parameter order is translation, then nonzero slope. -/
def affineRow (g : K × Kˣ) : Perm K :=
  g.2.mulLeft.trans (Equiv.addRight g.1)

theorem sharp_affineRow (K : Type) [Field K] : Sharp (affineRow (K := K)) := by
  intro x y u v hxy huv
  have hdx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hdu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  let a : Kˣ := Units.mk0 ((v - u) / (y - x)) (div_ne_zero hdu hdx)
  have ha : (a : K) * (y - x) = v - u := div_mul_cancel₀ _ hdx
  refine ⟨(u - a * x, a), ?_, ?_⟩
  · change (a : K) * x + (u - a * x) = u ∧ (a : K) * y + (u - a * x) = v
    constructor
    · rw [add_comm, sub_add_cancel]
    · calc
        _ = (a : K) * y - a * x + u := by ring
        _ = v := by rw [← mul_sub, ha, sub_add_cancel]
  · rintro ⟨b, c⟩ ⟨hc, hd⟩
    change (c : K) * x + b = u at hc
    change (c : K) * y + b = v at hd
    have hca : c = a := by
      apply Units.ext
      apply mul_right_cancel₀ hdx
      rw [ha, mul_sub, ← hd, ← hc, add_sub_add_right_eq_sub]
    subst c
    exact Prod.ext (eq_sub_iff_add_eq.mpr ((add_comm b _).trans hc)) rfl

/-- Any positive prime-power exponent supplies the required family. -/
theorem exists_sharp_prime_pow {p a m : ℕ} [Fact p.Prime] (ha : 1 ≤ a) (hm : m = p ^ a) :
    ∃ π : Fin (m * (m - 1)) → Perm (Fin m), Sharp π := by
  classical
  let F := GaloisField p a
  let : Fintype F := Fintype.ofFinite _
  have hF : Fintype.card F = m := by
    rw [← Nat.card_eq_fintype_card, hm]
    exact GaloisField.card p a (Nat.ne_of_gt ha)
  have hG : Fintype.card (F × Fˣ) = m * (m - 1) := by
    rw [Fintype.card_prod, Fintype.card_units, hF]
  exact ⟨_, (sharp_affineRow F).relabel (Fintype.equivFinOfCardEq hF)
      (Fintype.equivFinOfCardEq hG).symm⟩

theorem exists_sharp {a m : ℕ} (ha : 1 ≤ a) (hm : m = 2 ^ a) :
    ∃ π : Fin (m * (m - 1)) → Perm (Fin m), Sharp π :=
  exists_sharp_prime_pow ha hm

end JJLk.Pair
