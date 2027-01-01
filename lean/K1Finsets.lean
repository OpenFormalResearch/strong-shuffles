module
public import K1Cross
public import K1Center

/-! Finset interfaces for actual row colours and the cardinality split. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset
universe u

def H (I : Type u) [Fintype I] : Finset (Bool × I) :=
  univ.filter (fun x => x.1 = false)

variable {I : Type u} [Fintype I]

def rowSet (r : Bool) (z : Arena I) : Finset (Bool × I) :=
  univ.filter (fun x => reds r x.1 z x.2 = true)

theorem mem_rowSet (r d : Bool) (z : Arena I) (i : I) :
    (d,i) ∈ rowSet r z ↔ reds r d z i = true := by simp [rowSet]

theorem card_rowSet (r : Bool) (z : Arena I) : (rowSet r z).card = parentCount r z := by
  have h (b : Bool) : (if b then 1 else 0 : ℕ) = b.toNat := by cases b <;> rfl
  rw [rowSet, card_filter,Fintype.sum_prod_type]
  simp [parentCount,count,h,add_comm]

theorem row_balance (z : Arena I) :
    (rowSet false z).card + (rowSet true z).card = Fintype.card (Bool × I) := by
  rw [card_rowSet,card_rowSet,add_comm,total_count,Fintype.card_prod,Fintype.card_bool]

variable [DecidableEq I]

def slice (d : Bool) (T : Finset (Bool × I)) := univ.filter fun i => (d,i) ∈ T

theorem mem_slice (d : Bool) (T : Finset (Bool × I)) (i : I) :
    i ∈ slice d T ↔ (d,i) ∈ T := by simp [slice]

theorem slice_card (T : Finset (Bool × I)) :
    T.card = (slice false T).card + (slice true T).card := by
  have h : (univ.filter (fun x : Bool × I => x ∈ T)) = T := by ext x; simp
  calc
    _ = (univ.filter (fun x : Bool × I => x ∈ T)).card := by rw [h]
    _ = _ := by
      rw [card_filter,Fintype.sum_prod_type]
      simp [slice,add_comm]

theorem inter_card (T : Finset (Bool × I)) :
    (T ∩ H I).card = (slice false T).card := by
  have hl : slice false (T ∩ H I) = slice false T := by
    ext i
    simp [slice,H]
  have hr : slice true (T ∩ H I) = ∅ := by
    ext i
    simp [slice,H]
  rw [slice_card,hl,hr,card_empty,add_zero]

theorem rowSet_law (p : I → ℝ) (j : ℕ) :
    (∑ z, if j = (rowSet true z).card then joint p z else 0) =
      ∑ s : I × Bool → Bool, if j = count s then ∏ i, bern (paired p i) (s i) else 0 := by
  simp only [card_rowSet,true_count,crossing_law]

end JJLk.C1
