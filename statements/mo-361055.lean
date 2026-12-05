import Mathlib

/-!
# Connected minimal factors of linear-complexity subshifts are equicontinuous

Source: https://mathoverflow.net/questions/361055
Credit: Sudharsan Rajendiran

The asker considers a factor map π : (X, T) → (Y, S) where (X, T) is a minimal subshift of linear
word complexity and Y is connected (with (Y, S) minimal), and asks whether (Y, S) must be
equicontinuous; the asker states the belief that low complexity of X together with connectedness
of Y forces this. We state the positive answer (the direction the asker suggests). The question
has no answers.

Formalisation conventions:
* Subshifts are two-sided: X is a nonempty closed subset of ℤ → Fin k (product topology) invariant
  under the left shift and its inverse; minimality means every orbit (under all integer powers of
  the shift) is dense in X.
* Linear word complexity: there is C with p_X(n) ≤ C n for all n ≥ 1, where p_X(n) is the number of
  words of length n occurring in points of X.
* (Y, S): a compact metric space Y, connected, with a homeomorphism S such that every S-orbit is
  dense. The factor map is a continuous surjection π : X → Y with π ∘ T = S ∘ π.
* Equicontinuity of (Y, S): the family of all iterates S^n, n ∈ ℤ, is equicontinuous.
-/

namespace OMA.S_mo_361055

/-- The left shift on two-sided sequences. -/
def shift (k : ℕ) : Equiv.Perm (ℤ → Fin k) where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- X is a minimal subshift: nonempty, closed, shift-invariant, with every orbit dense. -/
def IsMinimalSubshift (k : ℕ) (X : Set (ℤ → Fin k)) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ (∀ x ∈ X, shift k x ∈ X ∧ (shift k).symm x ∈ X) ∧
    ∀ x ∈ X, closure (Set.range fun n : ℤ => (shift k ^ n) x) = X

/-- The words of length n occurring in points of X. -/
def words (k : ℕ) (X : Set (ℤ → Fin k)) (n : ℕ) : Set (Fin n → Fin k) :=
  {w | ∃ x ∈ X, ∃ i : ℤ, ∀ j : Fin n, x (i + (j : ℤ)) = w j}

/-- Linear word complexity. -/
def LinearComplexity (k : ℕ) (X : Set (ℤ → Fin k)) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → (words k X n).ncard ≤ C * n

theorem main :
    ∀ (k : ℕ) (X : Set (ℤ → Fin k)) (Y : Type) [MetricSpace Y] [CompactSpace Y]
      [ConnectedSpace Y] (S : Y ≃ₜ Y) (π : X → Y),
      IsMinimalSubshift k X → LinearComplexity k X →
      (∀ y : Y, Dense (Set.range fun n : ℤ => ((S.toEquiv : Equiv.Perm Y) ^ n) y)) →
      Continuous π → Function.Surjective π →
      (∀ x : X, ∀ hx : shift k x.1 ∈ X, π ⟨shift k x.1, hx⟩ = S (π x)) →
      Equicontinuous (fun n : ℤ => (((S.toEquiv : Equiv.Perm Y) ^ n : Equiv.Perm Y) : Y → Y)) := by
  sorry

end OMA.S_mo_361055
