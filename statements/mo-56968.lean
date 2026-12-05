import Mathlib

/-!
# Sets supporting a coupling of two standard normal marginals

Source: https://mathoverflow.net/questions/56968/support-of-the-coupling-between-two-probability-measures
Credit: @romechenko

The finite tests discretize the closed-support coupling criterion in Strassen,
"The Existence of Probability Measures with Given Marginals" (1965).
Bin masses are differences of the normal distribution function.
-/

namespace OMA.S_mo_56968

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def standardNormal : Measure ℝ :=
  gaussianReal 0 1

def SupportsCoupling (E : Set (ℝ × ℝ)) : Prop :=
  ∃ π : Measure (ℝ × ℝ), π.map Prod.fst = standardNormal ∧
    π.map Prod.snd = standardNormal ∧ π E = 1

abbrev BinIndex (m : ℕ) := Fin (2 * m * (m + 1) + 2)

noncomputable def gridEdge (m i : ℕ) : ℝ :=
  (i : ℝ) / ((m : ℝ) + 1) - m

def bin (m : ℕ) (i : BinIndex m) : Set ℝ :=
  if i.val = 0 then Set.Iio (-(m : ℝ))
  else if i.val = 2 * m * (m + 1) + 1 then Set.Ici (m : ℝ)
  else Set.Ico (gridEdge m (i.val - 1)) (gridEdge m i.val)

def CellMeets (E : Set (ℝ × ℝ)) (m : ℕ) (i j : BinIndex m) : Prop :=
  ((closure (bin m i) ×ˢ closure (bin m j)) ∩ E).Nonempty

def HasNormalBinMasses (m : ℕ) (w : BinIndex m → BinIndex m → ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧
    (∀ i, ∑ j, w i j = standardNormal.real (bin m i)) ∧
    (∀ j, ∑ i, w i j = standardNormal.real (bin m j))

noncomputable def possibleMass (E : Set (ℝ × ℝ)) (m : ℕ)
    (w : BinIndex m → BinIndex m → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j, if CellMeets E m i j then w i j else 0

def finiteStrip (a b : ℝ) : Set (ℝ × ℝ) :=
  {z | a ≤ |z.1 - z.2| ∧ |z.1 - z.2| ≤ b}

def openEndedStrip (a : ℝ) : Set (ℝ × ℝ) :=
  {z | a ≤ |z.1 - z.2|}

noncomputable def centerMass (a : ℝ) : ℝ :=
  standardNormal.real (Set.Ioo (-a / 2) (a / 2))

noncomputable def rightTail (x : ℝ) : ℝ :=
  standardNormal.real (Set.Ioi x)

theorem main :
    (∀ E : Set (ℝ × ℝ), IsClosed E →
      (SupportsCoupling E ↔ ∀ m : ℕ, ∃ w : BinIndex m → BinIndex m → ℝ,
        HasNormalBinMasses m w ∧ possibleMass E m w = 1)) ∧
    (∀ E : Set (ℝ × ℝ), MeasurableSet E →
      (SupportsCoupling E ↔ ∃ K : ℕ → Set (ℝ × ℝ),
        Monotone K ∧ (∀ k, IsCompact (K k) ∧ K k ⊆ E) ∧
        ∀ m : ℕ, ∃ w : BinIndex m → BinIndex m → ℝ, HasNormalBinMasses m w ∧
          ∀ k ≤ m, 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ possibleMass (K k) m w)) ∧
    (∃! a : ℝ, 0 < a ∧ centerMass a = 1 / 2) ∧
    (∀ a : ℝ, 0 ≤ a → (SupportsCoupling (openEndedStrip a) ↔ centerMass a ≤ 1 / 2)) ∧
    (∀ a : ℝ, 0 ≤ a →
      ((∃ b : ℝ, a < b ∧ SupportsCoupling (finiteStrip a b)) ↔ centerMass a < 1 / 2)) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → SupportsCoupling (finiteStrip a b) →
      2 * centerMass a + 2 * rightTail (b + a / 2) ≤ 1) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → 2 * a ≤ b →
      2 * centerMass a + 4 * rightTail (b / 2) ≤ 1 → SupportsCoupling (finiteStrip a b)) := by
  sorry

end OMA.S_mo_56968
