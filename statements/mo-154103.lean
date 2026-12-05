import Mathlib

/-!
Source: https://mathoverflow.net/questions/154103
Credit: @joaonevess

Question:
I encounter with two definitions for expansive continuous flows and their
equivalence is unclear for me. Could anyone can explain for me please?

A flow is a jointly continuous action of the additive real numbers on a
compact metric space. Times and thresholds are real, $epsilon$ and $delta$
are positive, and the time change $s$ is any continuous map with $s(0)=0$.
The first property asks that if $d(arphi^t x,arphi^{s(t)}y)ledelta$
for every $t$, then $y=arphi^{t_0}x$ with $|t_0|leepsilon$. It requires
such a $delta$ for every $epsilon$. The second property as written uses
one $delta$, with both $d(arphi^t x,arphi^{s(t)}x)ledelta$ and
$d(arphi^t x,arphi^{s(t)}y)ledelta$ for every $t$, and asks for an
orbit time $t_0$ of unrestricted size. The reply with score one discusses
a version with only the second distance bound.

The reply with score two gives the implication from the first property to
the second and says the converse is false. We formalize the two properties
displayed in the question. The converse for those properties is settled by
the rotation flow on $[1,2]	imes S^1$ with the first coordinate as angular
speed. The self-tracking bound forces the time change to be surjective,
which lets the second property separate distinct speeds. The first
property fails because nearby distinct speeds can match their angles
through a linear time change.
-/

namespace OMA.S_mo_154103

def BowenWalters {X : Type} [MetricSpace X] (φ : Flow ℝ X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (x y : X) (s : ℝ → ℝ), Continuous s → s 0 = 0 →
      (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) →
        ∃ t₀ : ℝ, |t₀| ≤ ε ∧ y = φ t₀ x

def KatokHasselblattAsQuoted {X : Type} [MetricSpace X] (φ : Flow ℝ X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : X) (s : ℝ → ℝ), Continuous s → s 0 = 0 →
    (∀ t : ℝ, dist (φ t x) (φ (s t) x) ≤ δ) →
    (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) →
      ∃ t₀ : ℝ, y = φ t₀ x

def claim : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (φ : Flow ℝ X),
    BowenWalters φ ↔ KatokHasselblattAsQuoted φ

theorem main : claim := by
  sorry

end OMA.S_mo_154103
