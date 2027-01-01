module
public import K6Program
public import K0Pull
/-! Probability law and cost consequences of physical witnesses. -/
@[expose] public section
noncomputable section
namespace JJLk.C6.Net
open Finset Equiv
variable {E D Ω Ξ : Type} [DecidableEq E] {w : Ω → ℝ} {σ : Ω → Perm E}

theorem nonneg (P : Net w σ) (t : Ω) : 0 ≤ w t := by
  rw [P.law]
  refine Finset.prod_nonneg (fun g _ => ?_)
  have hv := P.valid g
  unfold coin
  split
  · exact hv.1
  · exact sub_nonneg.mpr hv.2

theorem norm [Fintype Ω] (P : Net w σ) : ∑ t, w t = 1 := by
  classical
  let _ := P.enum
  have h (g : P.gates) : (∑ b : Bool, coin (P.rate g) b) = 1 := by
    simp [coin]
  calc
    _ = ∑ t, ∏ g, coin (P.rate g) (P.bits t g) :=
      sum_congr rfl (fun t _ => P.law t)
    _ = ∑ z : P.gates → Bool, ∏ g, coin (P.rate g) (z g) :=
      Equiv.sum_comp P.bits (fun z => ∏ g, coin (P.rate g) (z g))
    _ = ∏ g, ∑ b, coin (P.rate g) b :=
      (Fintype.prod_sum (κ := fun _ : P.gates => Bool) (fun g b => coin (P.rate g) b)).symm
    _ = 1 := by simp only [h,prod_const_one]

def toShuffle [Fintype Ω] (P : Net w σ) : C0.Shuffle E Ω where
  w := w
  perm := σ
  nonneg := P.nonneg
  norm := P.norm

theorem cost_card (P : Net w σ) : P.cost = @Fintype.card P.gates P.enum := by
  classical
  let _ := P.enum
  have he : P.order.toFinset = univ := by
    ext g
    simp [P.covers g]
  rw [cost, ← List.toFinset_card_of_nodup P.once, he, card_univ]

theorem cost_relabel [DecidableEq D] (P : Net w σ) (e : E ≃ D) (τ : Ω → Perm D)
    (ht : ∀ t x, τ t (e x) = e (σ t x)) : (P.relabel e τ ht).cost = P.cost := rfl

theorem cost_reindex (P : Net w σ) (e : Ξ ≃ Ω) (v : Ξ → ℝ) (τ : Ξ → Perm E)
    (hw : ∀ t, w (e t) = v t) (hp : ∀ t, σ (e t) = τ t) :
    (P.reindex e v τ hw hp).cost = P.cost := rfl

end JJLk.C6.Net
