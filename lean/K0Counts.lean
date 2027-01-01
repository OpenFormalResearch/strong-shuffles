module
public import K0Short

/-! A single count observable suffices to synchronize the two pure marginals. -/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Finset Equiv
variable {E Ω Ξ I J : Type} [Fintype E] [DecidableEq E]
  [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J] {k r : ℕ}

def Counts (w : Ω → ℝ) (A : Ω → Finset E) (v : Ξ → ℝ) (B : Ξ → Finset E) : Prop :=
  ∀ f : ℕ → ℝ, (∑ z, w z * f (A z).card) = ∑ z, v z * f (B z).card

omit [DecidableEq E] [Fintype E] in
theorem Counts.transfer {w : Ω → ℝ} {A : Ω → Finset E} {v : Ξ → ℝ} {B : Ξ → Finset E}
    (h : Counts w A v B) (g : Finset E → ℝ) (hg : Function.FactorsThrough g Finset.card) :
    (∑ z, w z * g (A z)) = ∑ z, v z * g (B z) := by
  let f := Function.extend Finset.card g (fun _ => 0)
  have he (X : Finset E) : f X.card = g X := hg.extend_apply _ _
  simpa only [he] using h f

omit [DecidableEq E] in
theorem Counts.mirror (P : Split E Ω) (Q : Split E Ξ)
    (h : Counts P.w P.right Q.w Q.right) :
    Counts P.w P.left Q.w Q.left := by
  intro f
  have hp (z : Ω) : Fintype.card E - (P.right z).card = (P.left z).card := by
    have hsum := P.balance z
    omega
  have hq (z : Ξ) : Fintype.card E - (Q.right z).card = (Q.left z).card := by
    have hsum := Q.balance z
    omega
  simpa only [hp,hq] using h (fun n => f (Fintype.card E - n))

open Shuffle

theorem avg_positions (w : Ω → ℝ) (A : Ω → Finset E) (T : Finset E) :
    C3.uniformLaw (C3.moment w A) T = ∑ z, w z * (flat E).chance T (A z) := by
  simp only [C3.uniformLaw,C3.applyLaw,C3.moment,chance,test,pull,flat,id_eq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

theorem Counts.uniform {w : Ω → ℝ} {A : Ω → Finset E} {v : Ξ → ℝ} {B : Ξ → Finset E}
    (h : Counts w A v B) (T : Finset E) :
    C3.uniformLaw (C3.moment w A) T = C3.uniformLaw (C3.moment v B) T := by
  rw [avg_positions,avg_positions]
  have hu : C6.KU T.card (flat E).w (flat E).perm := fun _ _ _ _ _ => rfl
  exact h.transfer _ (fun _ _ he => hu.smooth (L := flat E) T le_rfl _ _ he)

theorem flat_invariant {A : Ω → Finset E} {w : Ω → ℝ} (T : Finset E)
    (h : ∀ p : Perm E, C3.moment w A (pull p T) = C3.moment w A T) :
    C3.uniformLaw (C3.moment w A) T = C3.moment w A T := by
  change (∑ p : Perm E, C6.mass E p * C3.moment w A (pull p T)) = _
  simp only [h, ← sum_mul,C6.mass_sum,one_mul]

theorem ref_left (T : Finset E) :
    C3.uniformLaw (C3.moment (ref E).w (ref E).left) T =
      C3.moment (ref E).w (ref E).left T := by
  have hm (S : Finset E) : C3.moment (ref E).w (ref E).left S = (ref E).moment S ∅ := by
    simp only [C3.moment,Split.moment,test,empty_subset,ite_true,mul_one]
  apply flat_invariant
  intro p
  rw [hm,hm]
  simpa only [pull,image_empty,ref] using fixed T ∅ p (Equiv.refl E)

theorem ref_right (T : Finset E) :
    C3.uniformLaw (C3.moment (ref E).w (ref E).right) T =
      C3.moment (ref E).w (ref E).right T := by
  have hm (S : Finset E) : C3.moment (ref E).w (ref E).right S = (ref E).moment ∅ S := by
    simp only [C3.moment,Split.moment,test,empty_subset,ite_true,one_mul]
  apply flat_invariant
  intro p
  rw [hm,hm]
  simpa only [pull,image_empty,ref] using fixed ∅ T (Equiv.refl E) p
