import Mathlib

/-!
# MathOverflow 322545
Source: https://mathoverflow.net/questions/322545
The question asks for two complete computable metric spaces without isolated points that are
topologically different, even though their computable points are computably homeomorphic.

A presentation uses a dense sequence indexed by the natural numbers and a uniform algorithm
for rational approximations to distances between sequence elements. Rationals in this
algorithm are represented by a natural numerator and a denominator one greater than a natural
number. Nonnegative approximations suffice because distances are nonnegative.

A name starts at precision index one, encoded as index zero. The bounds on distance to the
limit are equivalent to the question's pairwise bounds plus convergence: let one index
tend to infinity for one direction, and use the triangle inequality for the other.
A finite-prefix procedure describes one oracle algorithm acting on all names. To compute an
output entry it searches increasing prefix lengths for the first answer. An oracle machine can
perform this search, and conversely a finite-prefix procedure can simulate an oracle machine
for as many steps as the prefix length, stopping without an answer if a query is unavailable.
The equivalence on computable points is realized by such procedures on all names in both
directions, as in the question's definition of computable homeomorphism.

Answered on MathOverflow by James E Hanson.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_322545

def HasComputableDistances {X : Type} [MetricSpace X] (q : ℕ → X) : Prop :=
  ∃ a : ℕ × ℕ × ℕ → ℕ × ℕ, Computable a ∧
    ∀ i j k : ℕ, |(a (i,j,k)).1 / ((a (i,j,k)).2 + 1 : ℝ) - dist (q i) (q j)| ≤
      1 / (k + 1 : ℝ)

def IsName {X : Type} [MetricSpace X] (q : ℕ → X) (f : ℕ → ℕ) (x : X) : Prop :=
  ∀ n : ℕ, dist (q (f n)) x ≤ 1 / (n + 1 : ℝ)

def ComputablePoint {X : Type} [MetricSpace X] (q : ℕ → X) (x : X) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ IsName q f x

def Realizes {X Y : Type} [MetricSpace X] [MetricSpace Y] (q : ℕ → X) (r : ℕ → Y)
    (e : {x // ComputablePoint q x} → {y // ComputablePoint r y}) : Prop :=
  ∃ a : ℕ × List ℕ → Option ℕ, Computable a ∧
    ∀ x f, IsName q f x.1 → ∃ g : ℕ → ℕ, IsName r g (e x).1 ∧
      ∀ n, g n ∈ Nat.rfindOpt (fun l => a (n, (List.range l).map f))

theorem main :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : MetricSpace Y) (q : ℕ → X) (r : ℕ → Y),
      CompleteSpace X ∧ CompleteSpace Y ∧
      (∀ x : X, ∀ ε > 0, ∃ x' : X, x' ≠ x ∧ dist x' x < ε) ∧
      (∀ y : Y, ∀ ε > 0, ∃ y' : Y, y' ≠ y ∧ dist y' y < ε) ∧
      DenseRange q ∧ DenseRange r ∧ HasComputableDistances q ∧ HasComputableDistances r ∧
      IsEmpty (X ≃ₜ Y) ∧
      ∃ e : {x // ComputablePoint q x} ≃ {y // ComputablePoint r y},
        Realizes q r e ∧ Realizes r q e.symm := by
  sorry

end OMA.S_mo_322545
