module
public import JTBatch
public import JHBias
public import JMMatching
public import JXFinish

/-! Equalize the last statistic with the same matching law in each column. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset

theorem finish_bound (M I G : Type) [Fintype M] [Fintype I] [Fintype G]
    [DecidableEq M] [DecidableEq I] (hm : 4 ≤ Fintype.card M)
    (he : Even (Fintype.card M))
    (hbig : Fintype.card M ^ 4 ≤ Fintype.card (Bool × I))
    (hg : Fintype.card G = Fintype.card M * (Fintype.card M - 1))
    (π : G → Perm M) (hπ : Sharp π)
    (Q : Prog (Bool × I)) (hQ : Q.One)
    (hmatch : ∀ i a b, a ≠ b → Q.two (false,i) (true,i) a b + Q.two (true,i) (false,i) a b =
      2 / ((Fintype.card (Bool × I) : ℝ)*((Fintype.card (Bool × I) : ℝ)-1))) :
    ∃ R : Prog ((Bool × I) × M),
      R.cost ≤ Fintype.card (Bool × I) * Fintype.card M + Fintype.card M * Q.cost ∧
      ∃ z : ℝ, ∀ u v : (Bool × I) × M, u ≠ v →
        R.push (fun x y => if x.1 = y.1 then 1 else 0) u v = z := by
  have hn : Fintype.card (Bool × I) = 2 * Fintype.card I := by
    rw [Fintype.card_prod, Fintype.card_bool]
  obtain ⟨p, h0, h1, hp⟩ := choose_bias _ _ _ _ hm hg hn hbig
  obtain ⟨B, w, hc, hw, h01, h10, hmass⟩ :=
    exists_batches M I G he (by omega) hg π hπ p h0 h1
  obtain ⟨R, hr, h⟩ := pairFinish B w _ Q hw h01 h10 hmass hQ hmatch
  refine ⟨R, hr.trans (Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ (by omega))) le_rfl), ?_⟩
  let A := ((Fintype.card I / Fintype.card G : ℕ) : ℝ) * (Fintype.card G : ℝ) * p
  refine ⟨A * (2 / ((Fintype.card (Bool × I) : ℝ) * ((Fintype.card (Bool × I) : ℝ)-1))), ?_⟩
  intro u v huv
  rw [h u v huv]
  split
  · rfl
  · exact hp.symm

end JJLk.Pair
