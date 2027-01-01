module
public import JDKU

/-! The least-cost ordered shuffles and their program interface. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair

theorem prog_at_cost (E : Type) [Fintype E] [DecidableEq E] (k : ℕ)
    (hE : 1 ≤ Fintype.card E) :
    ∃ P : Prog E, P.cost ≤ C0.U k (Fintype.card E) ∧ C6.KU k P.w P.σ := by
  have h : C0.ordered k E (C0.U k (Fintype.card E)) :=
    (C0.U_spec k _ hE).of_card (Fintype.card_fin _)
  obtain ⟨Ω,inst,S,N,hc,hk⟩ := h
  exact ⟨⟨Ω,S.w,S.perm,N⟩,hc,hk⟩

theorem prog_one (E : Type) [Fintype E] [DecidableEq E] (hE : 1 ≤ Fintype.card E) :
    ∃ P : Prog E, P.cost ≤ C0.U 1 (Fintype.card E) ∧ P.One := by
  obtain ⟨P,hc,hk⟩ := prog_at_cost E 1 hE
  exact ⟨P,hc,prog_one_of_ku P le_rfl hk⟩

theorem prog_two (E : Type) [Fintype E] [DecidableEq E] (hE : 2 ≤ Fintype.card E) :
    ∃ P : Prog E, P.cost ≤ C0.U 2 (Fintype.card E) ∧ P.Two ∧ P.One := by
  obtain ⟨P,hc,hk⟩ := prog_at_cost E 2 (by omega)
  exact ⟨P,hc,prog_two_of_ku P hk,prog_one_of_ku P (by decide : 1 ≤ 2) hk⟩

theorem prog_bound {E : Type} [Fintype E] [DecidableEq E] (P : Prog E) {k : ℕ}
    (h : C6.KU k P.w P.σ) : C0.U k (Fintype.card E) ≤ P.cost := by
  have he : C0.ordered k E P.cost := ⟨P.Ω,P.fin,P.net.toShuffle,P.net,le_rfl,h⟩
  exact C0.least_le (he.of_card (Fintype.card_fin _).symm)

theorem two_bound {E : Type} [Fintype E] [DecidableEq E] (P : Prog E)
    (hE : 2 ≤ Fintype.card E) (h : P.Two) : C0.U 2 (Fintype.card E) ≤ P.cost :=
  prog_bound P (prog_ku_of_two P hE h)

theorem one_dyadic (b : ℕ) : C0.U 1 (2^b) ≤ b*2^b := by
  simpa using C0.U_first.dyadic b

theorem two_dyadic_twice (a : ℕ) : 2*C0.U 2 (2^a) ≤ a^3*2^a := by
  have h := (C0.long_step 2).stable (C0.S_pair 2) (by decide) (by decide : 1 ≤ 1)
    C0.U_first.twice a
  simpa using h

theorem two_dyadic (a : ℕ) (_ha : 4 ≤ a) : C0.U 2 (2^a) ≤ 10*a^3*2^a := by
  have h := two_dyadic_twice a
  rw [Nat.mul_assoc 10]
  omega

end JJLk.Pair
