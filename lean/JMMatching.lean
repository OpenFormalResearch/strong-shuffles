module
public import JMWitness
public import JPAlgebra

/-! A physical schedule for simultaneous mixing of the edges of a prescribed matching. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset

namespace Match
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem reindex {P : Prog (Bool × I)} (hP : Good P) (e : I ≃ J) :
    Good (P.cast (Equiv.prodCongr (Equiv.refl Bool) e)) := by
  let g := Equiv.prodCongr (Equiv.refl Bool) e
  constructor
  · intro x a
    rw [Prog.cast_one, hP.1, Fintype.card_congr g]
  · intro j a b hab
    rw [adj, Prog.cast_two, Prog.cast_two, ← Fintype.card_congr e]
    exact hP.2 (e.symm j) (g.symm a) (g.symm b) (g.symm.injective.ne hab)

theorem exact (k : ℕ) :
    ∃ P : Prog (Bool × Fin (2^k)), 2 * P.cost = (3*k+2) * 2^k ∧ Good P := by
  induction k with
  | zero =>
      obtain ⟨V,hV⟩ := vertical_exists (Fin 1)
      refine ⟨V, ?_, base hV⟩
      rw [hV.cost]
      norm_num
  | succ k ih =>
      obtain ⟨P,hcost,hP⟩ := ih
      have hn : 1 < (Fintype.card (Bool × Fin (2^k)) : ℝ) := by
        have h : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        linarith
      obtain ⟨Q,hq,hQ⟩ := witness _ P hP hn
      let e : (Bool × Fin (2^k)) ≃ Fin (2^(k+1)) :=
        Fintype.equivOfCardEq (by simp [pow_succ, mul_comm])
      refine ⟨Q.cast (Equiv.prodCongr (Equiv.refl Bool) e), ?_, reindex hQ e⟩
      rw [Prog.cast_cost, hq, Fintype.card_fin, pow_succ, hcost]
      ring

end Match

/-- At most `2*b*2^b` physical gates. The same schedule works for every
edge index and every ordered pair of distinct target sites. -/
theorem matching (b : ℕ) (hb : 1 ≤ b) :
    ∃ P : Prog (Bool × Fin (2^(b-1))), P.cost ≤ 2*b*2^b ∧ P.One ∧
      ∀ i a c, a ≠ c → P.two (false,i) (true,i) a c + P.two (true,i) (false,i) a c =
        2 / ((2^b:ℝ)*(2^b-1)) := by
  cases b
  · omega
  · next k =>
      obtain ⟨P,hcost,hP⟩ := Match.exact k
      refine ⟨P, ?_, hP.1, ?_⟩
      · rw [pow_succ]
        nlinarith [Nat.zero_le (2^k)]
      · intro i a c hne
        have h := hP.2 i a c hne
        rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
        rw [pow_succ']
        exact h

end JJLk.Pair
