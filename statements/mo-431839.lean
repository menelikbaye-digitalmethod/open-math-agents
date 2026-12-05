import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# An optimal policy for a random-direction runner in a square

Source: https://mathoverflow.net/questions/431839/a-simple-stochastic-game

The open square has side length r ≥ 2. Starting at its center, the runner sees each
independent uniform direction before choosing which of the two opposite unit steps
to take. An admissible policy is a sequence of measurable sign decisions based on all
directions seen up to and including the present one. The reward is the time to the
first exit, so visiting the boundary ends the game.

The proposed strategy compares values after the two candidate moves. Those values
are specified by iteration from zero, with a uniform error estimate, rather than by
taking a supremum over unknown policies. The strategy takes the positive direction
when the two values are equal. The source's answer suggests an integral equation.
The operator here takes a maximum and integrates against the normalized angle law.
-/

namespace OMA.S_mo_431839

open MeasureTheory
open scoped ENNReal

abbrev Point := ℝ × ℝ

def square (r : ℝ) : Set Point :=
  {p | |p.1| < r / 2 ∧ |p.2| < r / 2}

noncomputable def angleLaw : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Set.Ico 0 (2 * Real.pi))

noncomputable def move (p : Point) (θ : ℝ) (positive : Bool) : Point :=
  let s : ℝ := if positive then 1 else -1
  (p.1 + s * Real.cos θ, p.2 + s * Real.sin θ)

abbrev Policy := (t : ℕ) → (Fin (t + 1) → ℝ) → Bool

def Admissible (policy : Policy) : Prop :=
  ∀ t, Measurable (policy t)

noncomputable def position (p : Point) (policy : Policy) :
    (t : ℕ) → (Fin t → ℝ) → Point
  | 0, _ => p
  | t + 1, angles =>
      move (position p policy t (fun i => angles i.castSucc))
        (angles (Fin.last t)) (policy t angles)

/-- Survival after t steps requires that every visited position, including the
initial one, lies in the open square. -/
noncomputable def survives (r : ℝ) (p : Point) (policy : Policy) (t : ℕ) :
    Set (Fin t → ℝ) :=
  {angles | ∀ j : Fin (t + 1),
    position p policy j.val
      (fun i => angles ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩)
      ∈ square r}

/-- Tail sum for the first exit time, using the independent angle law for each
finite history. ENNReal allows an infinite expectation before finiteness is proved. -/
noncomputable def expectedExit (r : ℝ) (p : Point) (policy : Policy) : ℝ≥0∞ :=
  ∑' t : ℕ, (Measure.pi (fun _ : Fin t => angleLaw)) (survives r p policy t)

noncomputable def bellman (r : ℝ) (v : Point → ℝ) (p : Point) : ℝ := by
  classical
  exact if p ∈ square r then
    1 + ∫ θ, max (v (move p θ true)) (v (move p θ false)) ∂angleLaw
  else 0

noncomputable def iterate (r : ℝ) : ℕ → Point → ℝ
  | 0 => fun _ => 0
  | n + 1 => bellman r (iterate r n)

noncomputable def value (r : ℝ) (p : Point) : ℝ :=
  sSup (Set.range fun n : ℕ => iterate r n p)

noncomputable def chooseSign (r : ℝ) (p : Point) (θ : ℝ) : Bool :=
  if value r (move p θ false) ≤ value r (move p θ true) then true else false

/-- Starting at the center, recover the current point from the angle history
and the earlier decisions before applying the same state-based rule. -/
noncomputable def optimal (r : ℝ) : Policy :=
  let follow : (t : ℕ) → (Fin t → ℝ) → Point :=
    fun t => Nat.rec (motive := fun k => (Fin k → ℝ) → Point)
      (fun _ => (0, 0))
      (fun k past angles =>
        let p := past (fun i => angles i.castSucc)
        let θ := angles (Fin.last k)
        move p θ (chooseSign r p θ)) t
  fun t angles => chooseSign r (follow t (fun i => angles i.castSucc)) (angles (Fin.last t))

/-- A block this long of directions sufficiently close to perpendicular to the
current position forces an exit regardless of sign. -/
noncomputable def blockLength (r : ℝ) : ℕ := ⌈r * r⌉₊ + 1

noncomputable def blockChance (r : ℝ) : ℝ :=
  (1 / (16 * (r + 1))) ^ blockLength r

theorem main : ∀ r : ℝ, 2 ≤ r →
    Measurable (value r) ∧ (∀ p, value r p = bellman r (value r) p) ∧
    (∀ (p : Point) (n : ℕ),
      0 ≤ value r p - iterate r n p ∧
      value r p - iterate r n p ≤
        (blockLength r : ℝ) / blockChance r *
          (1 - blockChance r) ^ (n / blockLength r)) ∧
    Admissible (optimal r) ∧
    expectedExit r (0, 0) (optimal r) = ENNReal.ofReal (value r (0, 0)) ∧
    ∀ policy : Policy, Admissible policy →
      expectedExit r (0, 0) policy ≤ expectedExit r (0, 0) (optimal r) := by
  sorry

end OMA.S_mo_431839
