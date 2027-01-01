module
public import K0Main
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Additional statements in the original asymptotic and ordered-tuple notation. -/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Finset Equiv Filter
open scoped Classical

variable {J E : Type} [Fintype J] [Fintype E] [DecidableEq E]

def event (x y : J ↪ E) (π : Perm E) : ℝ :=
  if π ∘ x = (y : J → E) then 1 else 0

theorem event_same (x y z : J ↪ E) :
    C6.avg (event x y) = C6.avg (event x z) := by
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair y z y.injective z.injective
  refine Eq.trans ?_ (C6.avg_change (Shuffle.after q) (event x z))
  apply C6.expect_congr
  intro π
  have he : (π.trans q) ∘ x = (z : J → E) ↔ π ∘ x = (y : J → E) := by
    constructor
    · intro h
      funext j
      exact q.injective ((congrFun h j).trans (hq j).symm)
    · intro h
      funext j
      exact (congrArg q (congrFun h j)).trans (hq j)
  change event x y π = event x z (π.trans q)
  simp only [event,he]

theorem event_sum (x : J ↪ E) (π : Perm E) :
    (∑ y : J ↪ E, event x y π) = 1 := by
  let z := x.trans π.toEmbedding
  have he (y : J ↪ E) : π ∘ x = (y : J → E) ↔ z = y :=
    ⟨fun h => Function.Embedding.ext (congrFun h),by rintro rfl; rfl⟩
  simp [event,he]

theorem event_exact (x y : J ↪ E) :
    C6.avg (event x y) =
      (((Fintype.card E).descFactorial (Fintype.card J) : ℕ) : ℝ)⁻¹ := by
  have hs : (∑ z : J ↪ E, C6.avg (event x z)) = 1 := by
    unfold C6.avg C6.expect
    rw [sum_comm]
    simp only [← mul_sum,event_sum,mul_one,C6.mass_sum]
  have ht := sum_congr (s₂ := univ) rfl (fun z _ => event_same x z y)
  rw [ht,sum_const,card_univ,Fintype.card_embedding_eq,nsmul_eq_mul] at hs
  exact eq_inv_of_mul_eq_one_right hs

theorem polylog_little (d : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 ≤ n ∧ ((3*n.log2^d*n:ℕ):ℝ) ≤ δ * (n:ℝ)^(1+ε) := by
  have hr : 1 < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d hr
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < δ/3 by positivity)))
  refine ⟨2^a,fun n hn => ?_⟩
  have hn' : 1 ≤ n := (Nat.two_pow_pos a).trans_le hn
  refine ⟨hn',?_⟩
  have hx : 0 < (n:ℝ) := by positivity
  have hl : (2:ℝ)^n.log2 ≤ (n:ℝ) := by exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0)
  have hc := Real.rpow_le_rpow (by positivity) hl hε.le
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hc
  have hb : (n.log2:ℝ)^d / ((2:ℝ)^ε)^n.log2 < δ/3 :=
    ha n.log2 ((Nat.le_log2 (by omega)).mpr hn)
  have hd := (div_lt_iff₀ (by positivity : 0 < ((2:ℝ)^ε)^n.log2)).mp hb
  have hu := hd.le.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  push_cast
  rw [Real.rpow_add hx,Real.rpow_one]
  calc
    _ ≤ 3*(δ/3*(n:ℝ)^ε)*n := by gcongr
    _ = _ := by ring

theorem question_four_two (k : ℕ) (hk : 1 ≤ k) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (G : Type) (_ : Fintype G) (order : List G) (a b : G → Fin n) (p : G → ℝ),
        order.Nodup ∧ (∀ i, i ∈ order) ∧
        (order.length : ℝ) ≤ δ*(n:ℝ)^(1+ε) ∧
        (∀ i, a i ≠ b i) ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
        ∀ (x y : Fin k ↪ Fin n),
          (∑ z : G → Bool, (∏ g, C6.coin (p g) (z g)) *
            (if (fun j => order.foldl (fun s g => C6.gate (a g) (b g) (z g) s) (x j)) = y
              then (1:ℝ) else 0)) = ((n.descFactorial k:ℕ):ℝ)⁻¹ := by
  obtain ⟨N,hN⟩ := polylog_little (2*k.log2+1) hε hδ
  refine ⟨max N k, fun n hn => ?_⟩
  obtain ⟨hn',hc⟩ := hN n (by omega)
  obtain ⟨G,inst,order,a,b,p,hnd,hcover,hd,_,hab,hp,hl⟩ := direct_bits k n hk hn'
  refine ⟨G,inst,order,a,b,p,hnd,hcover,le_trans ?_ hc,hab,hp,fun x y => ?_⟩
  · exact_mod_cast hd
  · apply (hl (Fin k) (by simp) x y).trans
    have hf := event_exact x y
    rw [Fintype.card_fin,Fintype.card_fin] at hf
    exact hf

end JJLk.C0
