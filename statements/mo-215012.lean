import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Selection of a hidden heavy subset from realized coordinates

Source: https://mathoverflow.net/questions/215012

For a heavy subset of size two the four assumed moment bounds still permit arbitrarily
poor recovery of its total mean. The finite probability models use a single Bernoulli
draw with all coordinates except one deterministic, so the coordinates are mutually independent.
The fixed-sample extension addresses the questioner's follow-up about different selection rules.
The counterexample with failure probability one-half is due to usul in the original discussion.
-/

open Finset
namespace OMA.S_mo_215012
noncomputable section
open scoped Classical

def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def avg (p : ℝ) (x : Bool → ℝ) : ℝ := (1-p)*x false + p*x true

def variance (p : ℝ) (x : Bool → ℝ) : ℝ :=
  (1-p)*(x false-avg p x)^2+p*(x true-avg p x)^2

def valid {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) (X : I → Bool → ℝ) (S : Finset I) : Prop :=
  (∀ i b, 0 ≤ X i b) ∧ 100 ≤ ∑ i ∈ S, avg p (X i) ∧
  (∑ i ∈ Sᶜ, avg p (X i)) ≤ 1 ∧
  (∑ i ∈ S, variance p (X i)) ≤ (∑ i ∈ S, avg p (X i))^2/100 ∧
  (∑ i ∈ Sᶜ, variance p (X i)) ≤ 1/100

/-- A possibly randomized rule maps its observation array to a distribution on retained sets. -/
abbrev Rule (r K : ℕ) := (Fin r → Option (Fin K) → ℝ) → Finset (Option (Fin K)) → ℝ

def validRule {r K : ℕ} (d : Rule r K) : Prop :=
  (∀ x T, 0 ≤ d x T) ∧ (∀ x, ∑ T, d x T = 1) ∧ (∀ x T, 4 < T.card → d x T = 0)

def residual {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) (X : I → Bool → ℝ) (T : Finset I) :=
  ∑ i ∈ Tᶜ, avg p (X i)

def success {r K : ℕ} (d : Rule r K) (p : ℝ) (X : Option (Fin K) → Bool → ℝ) : ℝ :=
  ∑ bits : Fin r → Bool, (∏ t, bern p (bits t)) *
    ∑ T : Finset (Option (Fin K)), if residual p X T < 2 then
      d (fun t i => X i (bits t)) T else 0

/-- The anchor is deterministic and one hidden vertex has the only stochastic coordinate. -/
def family {K : ℕ} (p : ℝ) (j : Fin K) : Option (Fin K) → Bool → ℝ
  | none, _ => 100/p
  | some i, b => if i=j ∧ b=true then 2/p else 0

end
end OMA.S_mo_215012

namespace OMA.S_mo_215012

/-- The anchor, a Bernoulli spike, and three small constant coordinates. -/
noncomputable def fixedFive (p : ℝ) (i : Fin 5) (b : Bool) : ℝ :=
  if i=0 then 100/p else if i=1 then (if b then 2/p else 0) else 1/4

/-- Allows any tie-breaking of the four largest realized values. -/
def IsTopFour (x : Fin 5 → ℝ) (T : Finset (Fin 5)) : Prop :=
  T.card=4 ∧ ∀ i ∈ T, ∀ j ∉ T, x j ≤ x i

end OMA.S_mo_215012

open Finset
namespace OMA.S_mo_215012
noncomputable section
open scoped Classical

/-- Finite joint-event factorization for the two-atom sample law. -/
def independent {I : Type*} [Fintype I] (p : ℝ) (X : I → Bool → ℝ) : Prop :=
  ∀ E : I → Set ℝ, avg p (fun b => if ∀ i, X i b ∈ E i then 1 else 0) =
    ∏ i, avg p (fun b => if X i b ∈ E i then 1 else 0)

/-- The ordinary top-four rule can have any prescribed success probability p>0. Even if
one may use r independent observations of every coordinate and an arbitrary randomized rule
that retains at most four indices, there is no positive worst-case success probability. -/
theorem main :
    (∀ p : ℝ, 0<p → p≤1 →
      independent p (fixedFive p) ∧ valid p (fixedFive p) {0,1} ∧
      ∀ select : Bool → Finset (Fin 5),
        (∀ b, IsTopFour (fun i => fixedFive p i b) (select b)) →
        (∑ b : Bool, if residual p (fixedFive p) (select b) < 2 then bern p b else 0) = p) ∧
    (∀ (K r : ℕ) (p : ℝ), 0<K → 0<p → p≤1 → ∀ d : Rule r K, validRule d →
      ∃ j : Fin K, independent p (family p j) ∧ valid p (family p j) {none,some j} ∧
        success d p (family p j) ≤ (r:ℝ)*p+4/(K:ℝ)) ∧
    ∀ (r : ℕ) (ε : ℝ), 0<ε → ∃ (K : ℕ) (p : ℝ), 0<K ∧ 0<p ∧ p≤1 ∧
      ∀ d : Rule r K, validRule d →
        ∃ j : Fin K, independent p (family p j) ∧ valid p (family p j) {none,some j} ∧ success d p (family p j) < ε := by
  sorry

end
end OMA.S_mo_215012
