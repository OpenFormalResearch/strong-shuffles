module
public import K7Pair

/-! Test-function forms for arbitrary block sizes and the paired physical experiment. -/
@[expose] public section
noncomputable section
namespace JJLk.C7
open Finset

theorem expect_fibre {ι : Type*} [Fintype ι] (w : ι → ℝ) (h : ι → ℕ) {m : ℕ}
    (hb : ∀ x, h x ≤ m) (f : ℕ → ℝ) :
    (∑ x, w x * f (h x)) =
      ∑ j ∈ range (m+1), (∑ x, if j = h x then w x else 0) * f j := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_eq_single_of_mem (h x) (mem_range_succ_iff.mpr (hb x))]
  · simp
  · intro j _ hj
    simp [hj]

theorem hits_bound {ι : Type*} [Fintype ι] (s : ι → Bool) :
    hits s ≤ Fintype.card ι := by
  calc
    _ ≤ ∑ _i : ι, (1:ℕ) := by
      apply sum_le_sum
      intro i _
      cases s i <;> decide
    _ = _ := by simp

theorem exact_expect {A B : ℕ} (h : B ≤ A) :
    ∃ p : Fin B → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
      ∀ f : ℕ → ℝ, (∑ s, mass p s * f (hits s)) =
        ∑ j ∈ range (B+1), hyper A B j * f j := by
  obtain ⟨p,hp,hl⟩ := exact_hyper h
  refine ⟨p,hp,fun f => ?_⟩
  have hb (s : Fin B → Bool) : hits s ≤ B := by simpa using hits_bound s
  rw [expect_fibre (mass p) hits hb]
  exact sum_congr rfl (fun j _ => congrArg (· * f j) (hl j))

theorem crossing_expect (n : ℕ) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
      ∀ f : ℕ → ℝ, (∑ z, C1.joint p z * f (C1.swapCount z)) =
        ∑ j ∈ range (2*n+1), hyper (2*n) (2*n) j * f j := by
  obtain ⟨p,hp,hl⟩ := paired_hyper n
  refine ⟨p,hp,fun f => ?_⟩
  have hb (s : Fin n × Bool → Bool) : hits s ≤ 2*n := by
    simpa [Fintype.card_prod, mul_comm] using hits_bound s
  rw [C1.crossing_test]
  change (∑ s, mass (C1.paired p) s * f (hits s)) = _
  rw [expect_fibre (mass (C1.paired p)) hits hb]
  exact sum_congr rfl (fun j _ => congrArg (· * f j) (hl j))

end JJLk.C7
