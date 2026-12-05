import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Two-step local Ising optimization with a guide Hamiltonian

Source: https://mathoverflow.net/questions/235650

The score is J x₁ x₂ + h(x₁+x₂), with independently uniform update sites
and initial state (-1,-1). The optimal last action copies the other
spin. After a first update with plus probabilities p₁ and p₂, the
optimal final expectation is J-2h+h(p₁+p₂). Original heat-bath first
actions have pᵢ ≤ 1/2 for nonnegative inverse temperatures.

A guide field with unit bias and zero coupling at beta = log(7)/2
sets the chosen spin to plus with probability 7/8. At J=1, h=3/4,
using this fixed guide for both updates gives 3/8, while any original
heat-bath first update and any second action give at most 1/4.
-/

namespace FiniteIsingUpdates

noncomputable section

abbrev State := Bool × Bool
abbrev Policy := State → Bool → ℝ

def spin (b : Bool) : ℝ := if b then 1 else -1

def score (J h : ℝ) (s : State) : ℝ :=
  J * spin s.1 * spin s.2 + h * (spin s.1+spin s.2)

def update (s : State) (index next : Bool) : State :=
  if index then (s.1,next) else (next,s.2)

def blend (p low high : ℝ) : ℝ := (1-p)*low+p*high

def actionValue (q : Policy) (f : State → ℝ) (s : State) (i : Bool) : ℝ :=
  blend (q s i) (f (update s i false)) (f (update s i true))

def step (q : Policy) (f : State → ℝ) (s : State) : ℝ :=
  (actionValue q f s false + actionValue q f s true)/2

def admissible (q : Policy) : Prop := ∀ s i, 0 ≤ q s i ∧ q s i ≤ 1

def greedy : Policy := fun s i => if (if i then s.1 else s.2) then 1 else 0

def constantPolicy (p : ℝ) : Policy := fun _ _ => p

def plus : Policy := fun _ _ => 1

def firstHeatBath (J h : ℝ) (β : Policy) : Policy :=
  fun s i =>
    Real.exp (β s i * score J h (update s i true)) /
      (Real.exp (β s i * score J h (update s i true)) +
       Real.exp (β s i * score J h (update s i false)))

def initial : State := (false,false)

def finalValue (J h : ℝ) (q₁ q₂ : Policy) : ℝ :=
  step q₁ (step q₂ (score J h)) initial

end

end FiniteIsingUpdates

namespace OMA.S_mo_235650

open FiniteIsingUpdates

theorem main :
    (∀ J h : ℝ, 0 ≤ h → h ≤ J →
      (∀ q₁ q₂, admissible q₁ → admissible q₂ → finalValue J h q₁ q₂ ≤ J) ∧
        finalValue J h plus greedy = J) ∧
    (∀ J h : ℝ, 0 ≤ h → h ≤ J → ∀ β : Policy, (∀ s i, 0 ≤ β s i) →
      ∀ q₂ : Policy, admissible q₂ → finalValue J h (firstHeatBath J h β) q₂ ≤ J-h) ∧
    (∀ J h : ℝ, J < 2*h → h ≤ J → ∀ β : Policy, (∀ s i, 0 ≤ β s i) →
      ∀ q₂ : Policy, admissible q₂ →
        finalValue J h (firstHeatBath J h β) q₂ < finalValue J h plus plus) ∧
    (let guide := firstHeatBath 0 1 (constantPolicy (Real.log 7/2));
      finalValue 1 (3/4) guide guide = 3/8 ∧
        ∀ β : Policy, (∀ s i, 0 ≤ β s i) → ∀ q₂ : Policy, admissible q₂ →
          finalValue 1 (3/4) (firstHeatBath 1 (3/4) β) q₂ ≤ 1/4) := by
  sorry

end OMA.S_mo_235650
