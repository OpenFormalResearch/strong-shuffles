module
public import K7Roots

/-! Enumerate real roots with multiplicities and recover the exact count law. -/
@[expose] public section
noncomputable section
namespace JJLk.C7
open Finset Polynomial

def values {ι : Type*} [Fintype ι] (p : ι → ℝ) : Multiset ℝ :=
  (univ : Finset ι).val.map p

theorem enum_values (s : Multiset ℝ) {n : ℕ} (h : s.card = n) :
    ∃ p : Fin n → ℝ, values p = s := by
  have hl : s.toList.length = n := by simpa using h
  rw [← hl]
  refine ⟨s.toList.get, ?_⟩
  rw [values, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

variable {ι : Type*} [Fintype ι]

theorem elem_value (p : ι → ℝ) (i : ι) : p i ∈ values p := by
  exact Multiset.mem_map_of_mem p (Finset.mem_val.mpr (mem_univ i))

theorem values_prod (p : ι → ℝ) (x : ℝ) :
    ((values p).map (fun a => x - a)).prod = ∏ i, (x-p i) := by
  rw [values, Multiset.map_map, Finset.prod_map_val]
  rfl

theorem kernel_factor {A B : ℕ} (h : B ≤ A) {p : ι → ℝ}
    (hp : values p = (kernel A B).roots) :
    hyperPoly A B = C (kernel A B).leadingCoeff * pgf p := by
  have hcard : Fintype.card ι = B := by
    have hc := congrArg Multiset.card hp
    simpa [values, kernel_card h] using hc
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (1 : ℝ))).mono
  intro t ht
  have ht' : t ≠ 1 := ht.2
  let x : ℝ := (1-t)⁻¹
  have hx : x ≠ 0 := inv_ne_zero (sub_ne_zero.mpr ht'.symm)
  have hxt : (x-1)/x=t := by
    rw [div_eq_iff hx]
    have hx1 : (1-t)*x = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr ht'.symm)
    linarith
  have hcalc (i : ι) : x-p i = x*(1-p i+p i*t) := by
    have hx1 := (div_eq_iff hx).mp hxt
    calc
      _ = x + p i * ((x-1)-x) := by ring
      _ = _ := by rw [hx1]; ring
  have he := (kernel_split h).eval_eq_prod_roots x
  rw [kernel_eval _ _ hx, hxt, ← hp, values_prod] at he
  simp_rw [hcalc] at he
  rw [prod_mul_distrib, prod_const, card_univ, hcard] at he
  change (hyperPoly A B).eval t = _
  simp only [pgf, eval_mul, eval_C, eval_prod, eval_add, eval_X]
  apply mul_left_cancel₀ (pow_ne_zero B hx)
  rw [he]
  ring

theorem exact_of_values [DecidableEq ι] {A B : ℕ} (h : B ≤ A) {p : ι → ℝ}
    (hp : values p = (kernel A B).roots) :
    (∀ i, 0 < p i ∧ p i < 1) ∧ ∀ j, law p j = hyper A B j := by
  refine ⟨fun i => kernel_root h ?_, law_of_factor (kernel_factor h hp)⟩
  rw [← hp]
  exact elem_value p i

theorem exact_hyper {A B : ℕ} (h : B ≤ A) :
    ∃ p : Fin B → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧ ∀ j, law p j = hyper A B j := by
  obtain ⟨p,hp⟩ := enum_values _ (kernel_card h)
  exact ⟨p, exact_of_values h hp⟩

end JJLk.C7
