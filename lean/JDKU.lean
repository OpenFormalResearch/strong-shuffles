module
public import JDEvent

/-! Recover every ordered observation on at most two sites from the
distinct-pair kernel, including empty observations and repeated sites. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset
variable {E : Type} [Fintype E] [DecidableEq E]

theorem prog_two_test (P : Prog E) (h : P.Two) (x y : E) (hxy : x ≠ y)
    (F : E × E → ℝ) :
    C6.expect P.w (fun t => F (P.σ t x,P.σ t y)) =
      C6.avg (fun p : Perm E => F (p x,p y)) := by
  let δ := fun (p : Perm E) (z : E × E) => if p x = z.1 ∧ p y = z.2 then (1 : ℝ) else 0
  have expansion (p : Perm E) : F (p x,p y) = C6.expect F (δ p) := by
    have he (z : E × E) : p x = z.1 ∧ p y = z.2 ↔ (p x,p y) = z :=
      ⟨fun h => Prod.ext h.1 h.2,by rintro rfl; exact ⟨rfl,rfl⟩⟩
    simp [C6.expect,δ,he]
  unfold C6.avg
  simp_rw [expansion]
  rw [C6.expect_comm P.w F (fun t => δ (P.σ t)), C6.expect_comm (C6.mass E) F δ]
  apply C6.expect_congr
  rintro ⟨a,b⟩
  by_cases hab : a = b
  · subst b
    have hz (p : Perm E) : δ p (a,a) = 0 := by
      have hne : ¬ (p x = a ∧ p y = a) :=
        fun e => hxy (p.injective (e.1.trans e.2.symm))
      simp [δ,hne]
    simp [C6.expect,hz]
  · exact (h x y a b hxy hab).trans (Event.two x y a b hxy hab).symm

theorem prog_ku_of_two (P : Prog E) (hE : 2 ≤ Fintype.card E) (h : P.Two) :
    C6.KU 2 P.w P.σ := by
  intro J _ hJ x F
  have hc : (univ.image x).card ≤ 2 := card_image_le.trans (by simpa using hJ)
  obtain ⟨s,hs,_,hs'⟩ := exists_subsuperset_card_eq (subset_univ _) hc
    (by simpa using hE)
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hs'
  let G := fun z : E × E => F (fun j => if x j = u then z.1 else z.2)
  have he (p : Perm E) : F (p ∘ x) = G (p u,p v) := by
    unfold G
    apply congrArg F
    funext j
    have hj : x j ∈ ({u,v} : Finset E) := hs (mem_image_of_mem x (mem_univ j))
    rcases mem_insert.mp hj with hj|hj
    · simp [hj]
    · have hj' := mem_singleton.mp hj
      simp [hj',huv.symm]
  simp_rw [he]
  exact prog_two_test P h u v huv G

theorem prog_one_of_two (P : Prog E) (hE : 2 ≤ Fintype.card E) (h : P.Two) : P.One :=
  prog_one_of_ku P (by decide : 1 ≤ 2) (prog_ku_of_two P hE h)

end JJLk.Pair
