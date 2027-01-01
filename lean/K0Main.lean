module
public import K0Min
public import K4Weight

/-! Explicit unconditional finite bounds for ordered observations.
The witnesses are actual lists of independent lazy transpositions. -/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Finset Equiv

theorem polylog_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    U k n ≤ 3*n.log2^(2*k.log2+1)*n :=
  C4.sharp_halving (F := S) (W := U) U_first (fun j _ => S_pair j)
    (fun j _ => long_step j) k hk (U_splice k) n hn

theorem binomial_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    U k n ≤ 3*C4.score n.log2 k.log2*n :=
  C4.bin_all (F := S) (W := U) U_first (fun j _ => short_step j) k hk (U_splice k) n hn

theorem dyadic_bound (k a : ℕ) (hk : 1 ≤ k) :
    2*U k (2^a) ≤ C4.score a k.log2*2^a :=
  C4.bin_dyadic (F := S) (W := U) U_first (fun j _ => short_step j) k hk a

theorem entropy_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hm : 2*(2*k.log2+1) ≤ n.log2) :
    let m := 2*k.log2+1
    let a := n.log2
    let p := (m:ℝ)/(a:ℝ)
    (U k n:ℝ) ≤ 6*(n:ℝ)/(p^m*(1-p)^(a-m)) :=
  C4.entropy_optimal (F := S) (W := U) U_first (fun j _ => short_step j)
    k hk (U_splice k) n hn hm

/-- All ordered lists of length at most k are tested against one and the same network. -/
theorem all_orders (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Shuffle (Fin n) Ω) (N : C6.Net P.w P.perm),
      N.cost ≤ 3*n.log2^(2*k.log2+1)*n ∧
      N.cost ≤ 3*C4.score n.log2 k.log2*n ∧
      C6.KU k P.w P.perm := by
  obtain ⟨Ω,inst,P,N,hc,hp⟩ := U_spec k n hn
  exact ⟨Ω,inst,P,N,hc.trans (polylog_bound k n hk hn),
    hc.trans (binomial_bound k n hk hn),hp⟩

open scoped Classical in
/-- An equivalent form with no latent sampling type, summing directly over
independent gate bits. The site labels and target assignment may repeat. -/
theorem direct_bits (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ (G : Type) (_ : Fintype G) (order : List G) (a b : G → Fin n) (p : G → ℝ),
      order.Nodup ∧ (∀ i, i ∈ order) ∧
      order.length ≤ 3*n.log2^(2*k.log2+1)*n ∧
      order.length ≤ 3*C4.score n.log2 k.log2*n ∧
      (∀ i, a i ≠ b i) ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∀ (J : Type) [Fintype J], Fintype.card J ≤ k → ∀ (x y : J → Fin n),
        (∑ z : G → Bool, (∏ g, C6.coin (p g) (z g)) *
          (if (fun j => order.foldl (fun s g => C6.gate (a g) (b g) (z g) s) (x j)) = y
            then (1:ℝ) else 0)) =
          ∑ π : Perm (Fin n), (Fintype.card (Perm (Fin n)) : ℝ)⁻¹ *
            (if π ∘ x = y then (1:ℝ) else 0) := by
  classical
  obtain ⟨Ω,inst,P,N,hc,hd,hp⟩ := all_orders k n hk hn
  let _ := N.enum
  refine ⟨N.gates,N.enum,N.order,N.a,N.b,N.rate,N.once,N.covers,hc,hd,N.distinct,N.valid,?_⟩
  intro J _ hj x y
  rw [← Equiv.sum_comp N.bits]
  apply Eq.trans _ (hp.ordered hj x y)
  refine sum_congr rfl (fun t _ => ?_)
  simp only [N.run, ← N.law]
  rfl

end JJLk.C0
