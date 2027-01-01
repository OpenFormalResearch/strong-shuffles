module
public import JPBase

/-! A fair reference kernel for a fixed schedule.

This supplies the pathwise part of a proof of the known lower bound of
Janzer, Johnson and Leader, Theorem 1.4. Actual gate bits can be arbitrary.
The fair kernel is used only for estimating their trajectories.
-/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Path
open Equiv Finset Real

variable {E G : Type} [DecidableEq E]

/-- The contribution attributed to the two sites of a gate. -/
def fee (a b x : E) : ℝ :=
  (if x = a then log 2 else 0) + (if x = b then log 2 else 0)

theorem fee_sum [Fintype E] (a b : E) : ∑ x, fee a b x = 2 * log 2 := by
  simp [fee,sum_add_distrib,two_mul]

/-- The average of the two possibilities retains at least half of the
chosen mass. Away from both sites it retains all of it. -/
theorem split_log (a b x : E) (z : Bool) (f : E → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hp : 0 < f (C6.gate a b z x)) :
    0 < (f x + f (swap a b x))/2 ∧
    -log ((f x + f (swap a b x))/2) ≤ -log (f (C6.gate a b z x)) + fee a b x := by
  have hh : f (C6.gate a b z x) ≤ f x + f (swap a b x) := by
    cases z
    · exact le_add_of_nonneg_right (hf _)
    · exact le_add_of_nonneg_left (hf _)
  have hm : 0 < (f x + f (swap a b x))/2 := half_pos (hp.trans_le hh)
  refine ⟨hm,?_⟩
  by_cases hi : x = a ∨ x = b
  · have hl := log_le_log hp
      (show f (C6.gate a b z x) ≤ (f x + f (swap a b x))/2 * 2 by
        rw [div_mul_cancel₀ _ (by norm_num)]
        exact hh)
    rw [log_mul hm.ne' (by norm_num)] at hl
    have hf' : log 2 ≤ fee a b x := by
      have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
      unfold fee
      rcases hi with hi|hi
      · rw [ite_eq_left hi]
        exact le_add_of_nonneg_right (by split <;> simp [h2])
      · rw [ite_eq_left hi]
        exact le_add_of_nonneg_left (by split <;> simp [h2])
    linarith
  · obtain ⟨ha,hb⟩ := not_or.mp hi
    have hg : C6.gate a b z x = x := by
      simp [C6.gate,swap_apply_of_ne_of_ne ha hb]
    rw [hg, swap_apply_of_ne_of_ne ha hb, add_self_div_two]
    simp [fee,ha,hb]

variable (a b : G → E)

/-- A row-stochastic matrix formed by running the same list with fair bits. -/
noncomputable def kernel : List G → E → E → ℝ
  | [], x, y => if x = y then 1 else 0
  | g :: l, x, y => (kernel l x y + kernel l (swap (a g) (b g) x) y)/2

theorem kernel_nonneg (l : List G) (x y : E) : 0 ≤ kernel a b l x y := by
  induction l generalizing x with
  | nil => simp only [kernel]; split <;> norm_num
  | cons g l ih =>
    rw [kernel]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem kernel_mass [Fintype E] (l : List G) (x : E) : ∑ y, kernel a b l x y = 1 := by
  induction l generalizing x with
  | nil => simp [kernel]
  | cons g l ih =>
    simp only [kernel,div_eq_mul_inv,← sum_mul,sum_add_distrib,ih]
    norm_num

def output (z : G → Bool) (l : List G) (x : E) : E :=
  l.foldl (fun y g => C6.gate (a g) (b g) (z g) y) x

theorem gate_sum [Fintype E] (u v : E) (z : Bool) (f : E → ℝ) :
    ∑ x, f (C6.gate u v z x) = ∑ x, f x := by
  cases z
  · rfl
  · exact Equiv.sum_comp (swap u v) f

/-- Every realized permutation has total log loss at most two bits per gate.
No assumption on the law of the realized bits is used. -/
theorem path_bound [Fintype E] (z : G → Bool) (l : List G) :
    (∀ x, 0 < kernel a b l x (output a b z l x)) ∧
    (∑ x, -log (kernel a b l x (output a b z l x))) ≤ 2 * (l.length : ℝ) * log 2 := by
  induction l with
  | nil => simp [kernel,output]
  | cons g l ih =>
    let T := C6.gate (a g) (b g) (z g)
    let q := fun x => -log (kernel a b l x (output a b z l x))
    have hs (x : E) : 0 < kernel a b (g::l) x (output a b z (g::l) x) ∧
        -log (kernel a b (g::l) x (output a b z (g::l) x)) ≤
          q (T x) + fee (a g) (b g) x :=
      split_log (a g) (b g) x (z g)
        (fun y => kernel a b l y (output a b z l (T x)))
        (fun y => kernel_nonneg a b l y _) (ih.1 (T x))
    refine ⟨fun x => (hs x).1,?_⟩
    calc
      _ ≤ ∑ x, (q (T x) + fee (a g) (b g) x) :=
        sum_le_sum (fun x _ => (hs x).2)
      _ = (∑ x, q x) + 2 * log 2 := by
        rw [sum_add_distrib,fee_sum,gate_sum (a g) (b g) (z g) q]
      _ ≤ 2 * (l.length : ℝ) * log 2 + 2 * log 2 := add_le_add_left ih.2 _
      _ = _ := by rw [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

end JJLk.Pair.Path
