module
public import K7Exist
public import K1Cross

/-! Equal blocks give complementary probabilities, including all multiplicities. -/
@[expose] public section
noncomputable section
namespace JJLk.C7
open Polynomial Finset

def flipP (x : ℝ) : ℝ := 1-x

theorem seed_symmetric (n : ℕ) : (seed n n).comp (1-X) = seed n n := by
  unfold seed
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, X_pow_comp,
    ← mul_pow, ← mul_pow]
  congr 1
  rw [map_one]
  ring

theorem symmetric_roots (n : ℕ) :
    (kernel n n).roots.map flipP = (kernel n n).roots := by
  let D := derivative^[n] (seed n n)
  have hd : D = C ((-1 : ℝ)^n) * D.comp (1-X) := by
    have hh := iterate_derivative_comp_one_sub_X (seed n n) n
    rw [seed_symmetric] at hh
    simpa [D] using hh
  have hr : D.roots = (D.comp (1-X)).roots := by
    have e := congrArg Polynomial.roots hd
    rw [roots_C_mul _ (pow_ne_zero _ (by norm_num))] at e
    exact e
  have hs : (D.comp (1-X)).roots.map flipP = D.roots := by
    have h := map_roots_comp_C_mul_X_add_C D (-1) 1 isUnit_neg_one
    have hf : flipP = fun x : ℝ => -x + 1 := by funext x; unfold flipP; ring
    rw [hf]
    simpa [sub_eq_add_neg, add_comm] using h
  rw [← hr] at hs
  have hk : D.roots = (kernel n n).roots := by
    unfold D
    rw [rodrigues (le_refl n), Nat.sub_self, pow_zero, mul_one,
      ← C_eq_natCast, roots_C_mul _ (by exact_mod_cast n.factorial_ne_zero)]
  rwa [hk] at hs

theorem pair_step (s : Multiset ℝ) (hc : 2 ≤ s.card) (hs : s.map flipP = s) :
    ∃ x : ℝ, ∃ t : Multiset ℝ, s = x ::ₘ flipP x ::ₘ t := by
  classical
  by_cases hn : ∃ x ∈ s, x ≠ flipP x
  · obtain ⟨x,hx,hnx⟩ := hn
    have hy : flipP x ∈ s := by
      rw [← hs]
      exact Multiset.mem_map_of_mem _ hx
    have hy' : flipP x ∈ s.erase x := by
      have hh := hy
      rw [← Multiset.cons_erase hx, Multiset.mem_cons] at hh
      exact hh.resolve_left (Ne.symm hnx)
    exact ⟨x,_,(Multiset.cons_erase hx).symm.trans
      (congrArg (Multiset.cons x) (Multiset.cons_erase hy').symm)⟩
  · have hfix (z : ℝ) (hz : z ∈ s) : z = flipP z := by
      by_contra he
      exact hn ⟨z,hz,he⟩
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
    have hcard := Multiset.card_erase_add_one hx
    obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < (s.erase x).card by omega)
    have hxy : y = flipP x := by
      have ex := hfix x hx
      have ey := hfix y (Multiset.mem_of_mem_erase hy)
      unfold flipP at *
      linarith
    rw [hxy] at hy
    exact ⟨x,_,(Multiset.cons_erase hx).symm.trans
      (congrArg (Multiset.cons x) (Multiset.cons_erase hy).symm)⟩

theorem split_pairs (s : Multiset ℝ) (n : ℕ) (hc : s.card = 2*n) (hs : s.map flipP = s) :
    ∃ t : Multiset ℝ, t.card = n ∧ s = t + t.map flipP := by
  induction n generalizing s with
  | zero =>
    have : s = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨0, rfl, by simp [this]⟩
  | succ n ih =>
    obtain ⟨x,t,rfl⟩ := pair_step s (by omega) hs
    have hf : flipP (flipP x) = x := by simp [flipP]
    rw [Multiset.map_cons, Multiset.map_cons, hf, Multiset.cons_swap (flipP x) x,
      Multiset.cons_inj_right, Multiset.cons_inj_right] at hs
    rw [Multiset.card_cons, Multiset.card_cons] at hc
    obtain ⟨u,hu,ht⟩ := ih t (by omega) hs
    exact ⟨x ::ₘ u, by simp [hu], by rw [ht, Multiset.map_cons,
      Multiset.cons_add, Multiset.add_cons]⟩

theorem values_sum {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    values p = ∑ i, ({p i} : Multiset ℝ) := by
  rw [← Multiset.sum_map_singleton (values p), values, Multiset.map_map,
    Finset.sum_map_val]
  rfl

theorem paired_values {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    values (C1.paired p) = values p + (values p).map flipP := by
  have hm : (values p).map flipP = values (fun i => flipP (p i)) := by
    rw [values, Multiset.map_map]
    rfl
  rw [hm, values_sum, values_sum, values_sum, Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool, add_comm]
  rfl

theorem paired_hyper (n : ℕ) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
      ∀ j, law (C1.paired p) j = hyper (2*n) (2*n) j := by
  obtain ⟨t,ht,hs⟩ := split_pairs _ n (kernel_card (le_refl (2*n))) (symmetric_roots _)
  obtain ⟨p,hp⟩ := enum_values _ ht
  have hv : values (C1.paired p) = (kernel (2*n) (2*n)).roots := by
    rw [paired_values, hp, hs]
  obtain ⟨hb,hl⟩ := exact_of_values (le_refl (2*n)) hv
  exact ⟨p,fun i => hb (i,false),hl⟩

theorem crossing_hyper (n : ℕ) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
      ∀ j, (∑ z, if j = C1.swapCount z then C1.joint p z else 0) =
        hyper (2*n) (2*n) j := by
  obtain ⟨p,hp,hl⟩ := paired_hyper n
  refine ⟨p,hp,fun j => ?_⟩
  rw [C1.crossing_law]
  exact hl j

end JJLk.C7
