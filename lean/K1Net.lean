module
public import K1Red
public import K6Program

/-! Witnesses for the two matching stages in the common recursive network type. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Equiv
variable {I : Type} [Fintype I] [DecidableEq I]

def siteNet (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    C6.Net (joint p) shuffle where
  gates := Site I
  enum := inferInstance
  bits := allBits I
  rate := rates p
  valid := rates_valid hp
  a g := port g.1 g.2 false
  b g := port g.1 g.2 true
  distinct g := port_distinct g.1 g.2
  order := program I
  once := program_nodup I
  covers := program_mem
  law := all_product p
  run := program_spec

theorem siteNet_cost (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (siteNet p hp).cost = 4 * Fintype.card I :=
  (program_length I).trans (gate_count I)

omit [Fintype I] [DecidableEq I] in
theorem sigma_push (z : Arena I) (x : Site I) :
    sigma z ((tag I).symm x) = (tag I).symm (shuffle z x) := by simp [sigma]

def sigmaNet (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    C6.Net (joint p) sigma :=
  (siteNet p hp).relabel (tag I).symm sigma sigma_push

theorem sigmaNet_cost (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (sigmaNet p hp).cost = 4 * Fintype.card I := siteNet_cost p hp

theorem sigmaNet_size (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (sigmaNet p hp).cost = Fintype.card ((Bool × I) ⊕ (Bool × I)) := by
  rw [Fintype.card_congr (tag I),gate_count,sigmaNet_cost]

end JJLk.C1
