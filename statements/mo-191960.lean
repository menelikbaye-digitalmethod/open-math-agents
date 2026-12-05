import Mathlib.Analysis.SpecificLimits.Normed

open Filter
open scoped Topology

namespace OMA.S_mo_191960

def IsStochastic {S : Type*} [Fintype S] (P : S → S → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def step {S : Type*} [Fintype S] (P : S → S → ℝ) (v : S → ℝ) (i : S) : ℝ :=
  ∑ j, P i j * v j

def timeCost {S : Type*} [Fintype S] (P : S → S → ℝ) (w : S → ℝ)
    (n : ℕ) : S → ℝ :=
  (step P)^[n] w

def redirect {S : Type*} [DecidableEq S] (q s i : S) : S :=
  if i = q then s else i

/-- The old index set is retained. The deleted state has no incoming mass and its
initial law is that of the retained state. -/
def merge {S : Type*} [Fintype S] [DecidableEq S] (P : S → S → ℝ) (q s : S)
    (i j : S) : ℝ :=
  ∑ k : S, if redirect q s k = j then P (redirect q s i) k else 0

def expected {S : Type*} [Fintype S] (μ v : S → ℝ) : ℝ :=
  ∑ i, μ i * v i

/-- One of the two ways to merge the states cannot increase the limiting expected
cost. The initial law is pushed forward by the same redirection as the transitions.
Convergence of expected costs suffices, in particular whenever the three state
distributions converge from the chosen initial law. -/
theorem main :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (P : S → S → ℝ),
      IsStochastic P →
      ∀ (w : S → ℕ) (μ : S → ℝ), (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
      ∀ (q s : S), q ≠ s → ∀ (c cqs csq : ℝ),
      Tendsto (fun n => expected μ (timeCost P (fun i => (w i : ℝ)) n))
        atTop (𝓝 c) →
      Tendsto (fun n => expected μ
        (timeCost (merge P q s) (fun i => (w (redirect q s i) : ℝ)) n))
        atTop (𝓝 cqs) →
      Tendsto (fun n => expected μ
        (timeCost (merge P s q) (fun i => (w (redirect s q i) : ℝ)) n))
        atTop (𝓝 csq) →
      cqs ≤ c ∨ csq ≤ c := by
  sorry

end OMA.S_mo_191960
