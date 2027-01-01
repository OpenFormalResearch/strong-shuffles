module
public import JTCore
public import JEBlock

/-! Assign a single common schedule to all full batches and leave the
remainder untouched. All identities hold for the very same programs. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset Batch

theorem exists_batches (M I G : Type) [Fintype M] [Fintype I] [Fintype G] [DecidableEq M]
    (he : Even (Fintype.card M)) (hm : 2 ≤ Fintype.card M)
    (hG : Fintype.card G = Fintype.card M * (Fintype.card M - 1))
    (π : G → Perm M) (hs : Sharp π) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ B : I → Prog (Bool × M), ∃ w : I → ℝ,
      (∑ i, (B i).cost) ≤ Fintype.card I * Fintype.card M ∧
      (∑ i, w i) = ((Fintype.card I / Fintype.card G : ℕ) : ℝ) * (Fintype.card G : ℝ) * p ∧
      (∀ i u, (B i).push stripe (false,u) (true,u) = w i) ∧
      (∀ i u, (B i).push stripe (true,u) (false,u) = w i) ∧
      (∀ c d : M, c ≠ d → (∑ i, blockMass (B i) c d) =
        2 * (Fintype.card I : ℝ) -
        2 * (((Fintype.card I / Fintype.card G : ℕ) : ℝ) * (Fintype.card G : ℝ) * p) /
          ((Fintype.card M : ℝ) - 1)) := by
  obtain ⟨P, hc, hf, ht, hd, hr⟩ := exists_block M he hm p h0 h1
  let q := Fintype.card I / Fintype.card G
  let r := Fintype.card I % Fintype.card G
  have hsize : Fintype.card I = q * Fintype.card G + r := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  let e : I ≃ (Fin q × G) ⊕ Fin r := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hsize)
  let B : (Fin q × G) ⊕ Fin r → Prog (Bool × M) :=
    Sum.elim (fun z => turn P (π z.2)) (fun _ => idle _)
  let w : (Fin q × G) ⊕ Fin r → ℝ := Sum.elim (fun _ => p) (fun _ => 0)
  refine ⟨fun i => B (e i), fun i => w (e i), ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ _ : I, Fintype.card M := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases hz : e i <;> simp [hz, B, turn_cost, idle_cost, hc]
      _ = _ := by simp
  · rw [e.sum_comp w, Fintype.sum_sum_type]
    simp [w, q, nsmul_eq_mul]
  · intro i u
    cases hz : e i <;> simp [hz, B, w, turn_push, hf, idle_push, stripe]
  · intro i u
    cases hz : e i <;> simp [hz, B, w, turn_push, ht, idle_push, stripe]
  · intro c d hcd
    have hsum := full_mass hm hG π hs P p hd hr hcd
    rw [e.sum_comp (fun j => blockMass (B j) c d), Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [B, Sum.elim_inl, Sum.elim_inr, idle_mass, hsum,
      Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hreal : (Fintype.card I : ℝ) = (q : ℝ) * Fintype.card G + r := by
      exact_mod_cast hsize
    rw [hreal]
    unfold q
    ring

end JJLk.Pair
