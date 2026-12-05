import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perfect privacy and a leakage bound for a finite Markov release

Source: https://mathoverflow.net/questions/153595

Let p be the strictly positive prior on the input alphabet X and let C be
the conditional law of the private variable V given X. A release is given
by its output probabilities w and input posteriors q, with
`∑ z, w z * q z x = p x`. The public channel can be recovered by Bayes as
`P(z | x) = w z * q z x / p x`. The two mutual informations are the
posterior divergences averaged over w, before and after applying C.

Positive utility with zero leakage is possible exactly when C has a
nonzero kernel, in which case two equiprobable outputs suffice. This is
the perfect-privacy criterion of Rassouli and Gündüz
(https://arxiv.org/abs/1712.08500).

A quantitative certificate applies to a positive leakage budget. If the
prior is bounded below by η and `‖C h‖² ≥ κ ‖h‖²` on the zero-sum subspace,
then `κ * η * I(X;Z) ≤ 4 * I(V;Z)`. The constant κ can be taken from
the restricted singular values of C. All divergences use natural logs.
-/

namespace OMA.S_mo_153595

open scoped BigOperators

def Distribution {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def Kernel {X V : Type*} [Fintype V] (C : V → X → ℝ) : Prop :=
  (∀ v x, 0 ≤ C v x) ∧ ∀ x, ∑ v, C v x = 1

def push {X V : Type*} [Fintype X] (C : V → X → ℝ) (p : X → ℝ) : V → ℝ :=
  fun v => ∑ x, C v x * p x

def Release {X Z : Type*} [Fintype X] [Fintype Z] (p : X → ℝ)
    (w : Z → ℝ) (q : Z → X → ℝ) : Prop :=
  Distribution w ∧ (∀ z, Distribution (q z)) ∧ ∀ x, ∑ z, w z * q z x = p x

noncomputable def kl {X : Type*} [Fintype X] (q p : X → ℝ) : ℝ :=
  ∑ x, q x * Real.log (q x / p x)

noncomputable def information {X Z : Type*} [Fintype X] [Fintype Z]
    (p : X → ℝ) (w : Z → ℝ) (q : Z → X → ℝ) : ℝ :=
  ∑ z, w z * kl (q z) p

def squaredNorm {X : Type*} [Fintype X] (h : X → ℝ) : ℝ :=
  ∑ x, (h x) ^ 2

theorem main :
    ∀ {X V : Type*} [Fintype X] [Fintype V] (p : X → ℝ) (C : V → X → ℝ),
      Distribution p → (∀ x, 0 < p x) → Kernel C →
      (∀ {Z : Type*} [Fintype Z] (w : Z → ℝ) (q : Z → X → ℝ),
        information p w q =
          ∑ x, ∑ z, (w z * q z x) * Real.log ((w z * q z x) / (p x * w z))) ∧
      (∀ {Z : Type*} [Fintype Z] (K : X → Z → ℝ),
        (∀ x, Distribution (K x)) ↔
          ∃ (w : Z → ℝ) (q : Z → X → ℝ), Release p w q ∧
            ∀ x z, p x * K x z = w z * q z x) ∧
      (∀ {Z : Type*} [Fintype Z] (w : Z → ℝ) (q : Z → X → ℝ),
        Release p w q → information (push C p) w (fun z => push C (q z)) = 0 →
        0 < information p w q → ∃ h : X → ℝ, h ≠ 0 ∧ push C h = 0) ∧
      ((∃ h : X → ℝ, h ≠ 0 ∧ push C h = 0) →
        ∃ q : Bool → X → ℝ,
          Release p (fun _ => 1 / 2) q ∧
          information (push C p) (fun _ : Bool => 1 / 2) (fun z => push C (q z)) = 0 ∧
          0 < information p (fun _ : Bool => 1 / 2) q) ∧
      (∀ {Z : Type*} [Fintype Z] (w : Z → ℝ) (q : Z → X → ℝ) (η κ : ℝ),
        Release p w q → 0 < η → (∀ x, η ≤ p x) → 0 < κ →
        (∀ h : X → ℝ, (∑ x, h x) = 0 →
          κ * squaredNorm h ≤ squaredNorm (push C h)) →
        κ * η * information p w q ≤
          4 * information (push C p) w (fun z => push C (q z))) := by
  sorry

end OMA.S_mo_153595
