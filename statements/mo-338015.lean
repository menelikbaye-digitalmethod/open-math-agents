import Mathlib

/-!
# Are finite groups of exponent `d` rare for `d ≠ 4`?

Source: https://mathoverflow.net/questions/338015
Credit: @jarrettbranch

*Is there a way to prove, that
`lim_{n → ∞} (number of groups of exponent d and order < n)/(number of groups of order < n) = 0`
for `d ≠ 4`?* (This would follow from the conjecture that almost all finite groups are of
nilpotency class `2` and exponent `4`.)

Conventions:
* "Number of groups" counts isomorphism classes. A group of order `m` is a group law on `Fin m`
  (an associative operation with a two-sided identity and two-sided inverses); two laws are
  isomorphic when a permutation of `Fin m` carries one to the other. `classes m P` counts the
  isomorphism classes of group laws on `Fin m` with the (isomorphism-invariant) property `P`.
* The exponent of a group law is the least `d > 0` with `a^d = 1` for all `a`; powers are
  iterated multiplications starting from the identity.
* `d` ranges over the positive integers `≠ 4`; `main` states that the ratio tends to `0`.
-/

namespace OMA.S_mo_338015

open Filter Topology

/-- `m` is a group law on `Fin k` with identity `e`. -/
def IsGroupLaw {k : ℕ} (m : Fin k → Fin k → Fin k) (e : Fin k) : Prop :=
  (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a, m e a = a ∧ m a e = a) ∧
    ∀ a, ∃ b, m a b = e ∧ m b a = e

/-- `m` is a group law with identity `e` and exponent `d`. -/
def HasExponent {k : ℕ} (m : Fin k → Fin k → Fin k) (e : Fin k) (d : ℕ) : Prop :=
  0 < d ∧ (∀ a, (fun x => m x a)^[d] e = e) ∧
    ∀ d', 0 < d' → d' < d → ∃ a, (fun x => m x a)^[d'] e ≠ e

/-- The number of isomorphism classes of group laws on `Fin k` with property `P`. -/
noncomputable def classes (k : ℕ) (P : (Fin k → Fin k → Fin k) → Prop) : ℕ :=
  Nat.card (Quot fun m₁ m₂ : {m // (∃ e, IsGroupLaw m e) ∧ P m} =>
    ∃ σ : Equiv.Perm (Fin k), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b))

/-- The question of mo-338015, in the affirmative. -/
theorem main : ∀ d : ℕ, 0 < d → d ≠ 4 →
    Tendsto (fun n : ℕ => ((∑ k ∈ Finset.range n,
        classes k (fun m => ∃ e, HasExponent m e d) : ℕ) : ℝ) /
      (∑ k ∈ Finset.range n, classes k (fun _ => True) : ℕ)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_338015
