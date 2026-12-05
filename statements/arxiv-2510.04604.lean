import Mathlib

/-!
# Extremal values of absolute value linear programs with interval data

Source: https://arxiv.org/html/2510.04604 (Propositions 1–3)
-/

open scoped BigOperators

namespace OMA.S_arxiv_2510_04604

structure IntervalData (m n : ℕ) where
  Ac : Matrix (Fin m) (Fin n) ℝ
  Ar : Matrix (Fin m) (Fin n) ℝ
  cC : Fin n → ℝ
  cR : Fin n → ℝ
  bLo : Fin m → ℝ
  bHi : Fin m → ℝ
  dLo : Matrix (Fin m) (Fin n) ℝ
  dHi : Matrix (Fin m) (Fin n) ℝ
  hAr : ∀ i j, 0 ≤ Ar i j
  hcR : ∀ j, 0 ≤ cR j
  hb : ∀ i, bLo i ≤ bHi i
  hdLo : ∀ i j, 0 ≤ dLo i j
  hd : ∀ i j, dLo i j ≤ dHi i j

structure Scenario {m n : ℕ} (p : IntervalData m n) where
  A : Matrix (Fin m) (Fin n) ℝ
  b : Fin m → ℝ
  c : Fin n → ℝ
  D : Matrix (Fin m) (Fin n) ℝ
  hA : ∀ i j, |A i j - p.Ac i j| ≤ p.Ar i j
  hb : ∀ i, b i ∈ Set.Icc (p.bLo i) (p.bHi i)
  hc : ∀ j, |c j - p.cC j| ≤ p.cR j
  hD : ∀ i j, D i j ∈ Set.Icc (p.dLo i j) (p.dHi i j)

noncomputable def optimalValue {n : ℕ} (feasible : (Fin n → ℝ) → Prop)
    (score : (Fin n → ℝ) → ℝ) : EReal :=
  ⨆ x : {x // feasible x}, (score x.val : EReal)

noncomputable def scenarioFeasible {m n : ℕ} {p : IntervalData m n} (a : Scenario p)
    (x : Fin n → ℝ) : Prop :=
  ∀ i, ∑ j, (a.A i j * x j - a.D i j * |x j|) ≤ a.b i

noncomputable def score {n : ℕ} (c x : Fin n → ℝ) : ℝ := ∑ j, c j * x j

noncomputable def scenarioValue {m n : ℕ} {p : IntervalData m n} (a : Scenario p) : EReal :=
  optimalValue (scenarioFeasible a) (score a.c)

noncomputable def best {m n : ℕ} (p : IntervalData m n) : EReal :=
  ⨆ a : Scenario p, scenarioValue a

noncomputable def worst {m n : ℕ} (p : IntervalData m n) : EReal :=
  ⨅ a : Scenario p, scenarioValue a

noncomputable def optimistic {m n : ℕ} (p : IntervalData m n) (x : Fin n → ℝ) : Prop :=
  ∀ i, ∑ j, (p.Ac i j * x j - (p.Ar i j + p.dHi i j) * |x j|) ≤ p.bHi i

noncomputable def optimisticScore {m n : ℕ} (p : IntervalData m n) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (p.cC j * x j + p.cR j * |x j|)

noncomputable def robust {m n : ℕ} (p : IntervalData m n) (x : Fin n → ℝ) : Prop :=
  ∀ i, ∑ j, (p.Ac i j * x j + (p.Ar i j - p.dLo i j) * |x j|) ≤ p.bLo i

noncomputable def robustScore {m n : ℕ} (p : IntervalData m n) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (p.cC j * x j - p.cR j * |x j|)

def sign (s : Bool) : ℝ := if s then 1 else -1

def inOrthant {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) : Prop :=
  ∀ j, 0 ≤ sign (s j) * x j

noncomputable def optimisticLP {m n : ℕ} (p : IntervalData m n)
    (s : Fin n → Bool) (x : Fin n → ℝ) : Prop :=
  inOrthant s x ∧
    ∀ i, ∑ j, ((p.Ac i j - (p.Ar i j + p.dHi i j) * sign (s j)) * x j) ≤ p.bHi i

noncomputable def optimisticLPScore {m n : ℕ} (p : IntervalData m n)
    (s : Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (p.cC j + p.cR j * sign (s j)) * x j

/-- Best-case reduction to one AVLP, its orthant decomposition into LPs, and
the worst-case lower bound. The lower bound is exact when the adverse
endpoint realization has an optimum in the orthant of a robust optimum. -/
theorem main :
    ∀ (m n : ℕ) (p : IntervalData m n),
      best p = optimalValue (optimistic p) (optimisticScore p) ∧
      best p = ⨆ s : Fin n → Bool, optimalValue (optimisticLP p s) (optimisticLPScore p s) ∧
      optimalValue (robust p) (robustScore p) ≤ worst p ∧
      (∀ s : Fin n → Bool, ∀ a : Scenario p, a.b = p.bLo → a.D = p.dLo →
        (∀ i j, a.A i j = p.Ac i j + p.Ar i j * sign (s j)) →
        (∀ j, a.c j = p.cC j - p.cR j * sign (s j)) →
        (∃ x, inOrthant s x ∧ robust p x ∧
          optimalValue (robust p) (robustScore p) = (robustScore p x : EReal)) →
        (∃ y, inOrthant s y ∧ scenarioFeasible a y ∧
          scenarioValue a = (score a.c y : EReal)) →
        worst p = optimalValue (robust p) (robustScore p)) := by
  sorry

end OMA.S_arxiv_2510_04604
