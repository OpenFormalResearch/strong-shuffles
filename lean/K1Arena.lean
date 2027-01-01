module
public import K1Split

/-! One sample of all crossing switches and both independent rows of fair coins.
The false parent starts red. True crossing bits move red to the true parent. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset
universe u
variable {I : Type u}

abbrev Arena (I : Type u) := (I → Trial) × (I → Bool)

def reflect (z : Arena I) : Arena I :=
  (fun i => (!(z.1 i).1, !(z.1 i).2.1, z.2 i), fun i => (z.1 i).2.2)

theorem reflect_twice (z : Arena I) : reflect (reflect z) = z := by
  simp [reflect]

def reflectPerm (I : Type u) : Equiv.Perm (Arena I) :=
  ⟨reflect,reflect,reflect_twice,reflect_twice⟩

def view (r : Bool) (z : Arena I) := if r then z.1 else (reflect z).1
def reds (r d : Bool) (z : Arena I) := child d (view r z)

variable [Fintype I]

def joint (p : I → ℝ) (z : Arena I) := W p z.1 * (1/2:ℝ)^Fintype.card I
def swapCount (z : Arena I) := count (fun i => (z.1 i).1) + count (fun i => (z.1 i).2.1)
def parentCount (r : Bool) (z : Arena I) := count (reds r false z) + count (reds r true z)

theorem true_count (z : Arena I) : parentCount true z = swapCount z :=
  count_both z.1

theorem count_complement (x : I → Bool) :
    count x + count (fun i => !(x i)) = Fintype.card I := by
  unfold count
  rw [← sum_add_distrib]
  have h (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
  simp [h]

theorem total_count (z : Arena I) :
    parentCount true z + parentCount false z = 2 * Fintype.card I := by
  rw [true_count,parentCount,reds,reds,count_both]
  simp only [swapCount,view,Bool.false_eq_true,ite_false,reflect]
  have hf := count_complement (fun i => (z.1 i).1)
  have hs := count_complement (fun i => (z.1 i).2.1)
  omega

theorem false_count (z : Arena I) :
    parentCount false z = 2 * Fintype.card I - swapCount z := by
  have h := total_count z
  rw [true_count] at h
  omega

theorem joint_nonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (z : Arena I) :
    0 ≤ joint p z := mul_nonneg (W_nonneg hp _) (pow_nonneg (by norm_num) _)

theorem mass_reflect (p : ℝ) (a b c d : Bool) :
    mass p (!a,!b,c) = mass (1-p) (a,b,d) := by
  cases a <;> cases b <;> simp [mass,bern]

theorem joint_reflect (p : I → ℝ) (z : Arena I) :
    joint p (reflect z) = joint (fun i => 1-p i) z := by
  unfold joint W
  congr 1
  exact prod_congr rfl (fun i _ => mass_reflect (p i) _ _ _ _)

variable [DecidableEq I]

theorem fair_sum (I : Type u) [Fintype I] [DecidableEq I] :
    (∑ _ : I → Bool, (1/2:ℝ)^Fintype.card I) = 1 := by
  calc
    _ = ∑ _ : I → Bool, ∏ _ : I, (1/2:ℝ) := by simp
    _ = ∏ _ : I, ∑ _ : Bool, (1/2:ℝ) :=
      (Fintype.prod_sum (κ := fun _ : I => Bool) (fun _ _ => (1/2:ℝ))).symm
    _ = _ := by simp

theorem joint_first (p : I → ℝ) (f : (I → Trial) → ℝ) :
    (∑ z : Arena I, joint p z * f z.1) = ∑ s, W p s * f s := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun s _ => ?_)
  dsimp only [joint]
  rw [← sum_mul, ← mul_sum, fair_sum, mul_one]

theorem joint_sum (p : I → ℝ) : (∑ z : Arena I, joint p z) = 1 := by
  simpa only [mul_one, W_sum] using joint_first p (fun _ => 1)

theorem joint_view (p : I → ℝ) (r : Bool) (f : (I → Trial) → ℝ) :
    (∑ z, joint p z * f (view r z)) =
      ∑ s, W (fun i => if r then p i else 1-p i) s * f s := by
  cases r
  · rw [← Equiv.sum_comp (reflectPerm I)]
    simp only [reflectPerm,Equiv.coe_fn_mk,joint_reflect,view,reflect_twice,
      Bool.false_eq_true,ite_false]
    exact joint_first _ _
  · exact joint_first _ _

theorem joint_child (p : I → ℝ) (r d : Bool) (f : (I → Bool) → ℝ) :
    (∑ z, joint p z * f (reds r d z)) =
      ∑ x : I → Bool, (1/2:ℝ)^Fintype.card I * f x := by
  rw [← child_expect (fun i => if r then p i else 1-p i) d f]
  exact joint_view p r (fun s => f (child d s))

theorem joint_moment (p : I → ℝ) (r d : Bool) (S : Finset I) :
    (∑ z, if ∀ i ∈ S, reds r d z i = true then joint p z else 0) = (1/2:ℝ)^S.card := by
  rw [← child_moment (fun i => if r then p i else 1-p i) d S]
  simpa only [reds,mul_ite,mul_one,mul_zero] using!
    joint_view p r (fun s => if ∀ i ∈ S, child d s i = true then 1 else 0)

end JJLk.C1
