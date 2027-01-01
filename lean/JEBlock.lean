module
public import JEMass
public import JASwaps

/-! Half of the sites in a two-row block participate in a common-bias
matching. Each column has exactly one such site and one fixed site. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair

/-- The construction works even when the set of columns is empty. -/
theorem exists_block_even (M : Type) [Fintype M] [DecidableEq M]
    (he : Even (Fintype.card M)) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ P : Prog (Bool × M), P.cost = Fintype.card M / 2 ∧
      (∀ u, P.push stripe (false,u) (true,u) = p) ∧
      (∀ u, P.push stripe (true,u) (false,u) = p) ∧
      (∀ u, blockMass P u u = 2 + 2*p) ∧
      (∀ u, (∑ v, blockMass P u v) = 2 * (Fintype.card M : ℝ)) := by
  obtain ⟨m, hm⟩ := he
  let e : Bool × Fin m ≃ M := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm, two_mul])
  let u (i : Fin m) := (false, e (false,i))
  let v (i : Fin m) := (true, e (true,i))
  have hu : Function.Injective u := by
    intro i j h
    simpa [u, e.injective.eq_iff] using h
  have hv : Function.Injective v := by
    intro i j h
    simpa [v, e.injective.eq_iff] using h
  have hd (i j : Fin m) : u i ≠ v j := by simp [u,v]
  obtain ⟨P,H⟩ := exists_swaps u v hu hv hd p h0 h1
  have hcross (a : M) : P.push stripe (false,a) (true,a) = p := by
    obtain ⟨⟨s,i⟩,rfl⟩ := e.surjective a
    cases s
    · have hfix (t : P.Ω) : P.σ t (true,e (false,i)) = (true,e (false,i)) :=
        H.fixed t _ (by intro j; simp [u]) (by intro j; simp [v,e.injective.eq_iff])
      simp only [Prog.push, H.symm, hfix]
      simpa [stripe,u,v] using H.uOne (fun x => stripe x (true,e (false,i))) i
    · have hfix (t : P.Ω) : P.σ t (false,e (true,i)) = (false,e (true,i)) :=
        H.fixed t _ (by intro j; simp [u,e.injective.eq_iff]) (by intro j; simp [v])
      simp only [Prog.push, H.symm, hfix]
      simpa [stripe,u,v] using H.vOne (fun x => stripe (false,e (true,i)) x) i
  refine ⟨P, ?_, hcross, ?_, ?_, sum_blockMass P⟩
  · rw [H.cost, Fintype.card_fin, hm]
    omega
  · intro a
    rw [push_stripe_symm, hcross]
  · intro a
    rw [blockMass_diag, hcross]

/-- A nonempty even block satisfies the looser linear budget. -/
theorem exists_block (M : Type) [Fintype M] [DecidableEq M]
    (he : Even (Fintype.card M)) (_hm : 2 ≤ Fintype.card M)
    (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ P : Prog (Bool × M), P.cost ≤ Fintype.card M ∧
      (∀ u, P.push stripe (false,u) (true,u) = p) ∧
      (∀ u, P.push stripe (true,u) (false,u) = p) ∧
      (∀ u, blockMass P u u = 2 + 2*p) ∧
      (∀ u, (∑ v, blockMass P u v) = 2 * (Fintype.card M : ℝ)) := by
  obtain ⟨P,hc,hs⟩ := exists_block_even M he p h0 h1
  exact ⟨P, hc.trans_le (Nat.div_le_self _ _), hs⟩

end JJLk.Pair
