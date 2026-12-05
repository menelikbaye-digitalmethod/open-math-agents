import Mathlib

/-!
# A289997: trajectories of `k ↦ (σ(k) + φ(k))/2` never reaching a
fixed point

Source: https://oeis.org/A289997
Credit: @gaudinfrederic

Definition (OEIS): numbers `n` whose trajectory under iteration of the
map `k ↦ (σ(k) + φ(k))/2` never reaches a fixed point.

Conjecture (verbatim in the comments of A289997, Hugo Pfoertner):
conjecturally, all terms of A291790 are in the sequence — A291790
enumerates the starting values whose trajectory consists only of
integers (`σ(k) + φ(k)` is always even along the orbit) and is
unbounded.

## Encoding

* `g k = (σ(k) + φ(k))/2` is the map; `σ` is `k.divisors.sum id` and
  `φ` is `Nat.totient`.
* "Trajectory consists only of integers" is `∀ j, Even (σ(g^j k) +
  φ(g^j k))` (when false, `g` hits a non-integer; the stated condition
  is verbatim "consists only of integers").
* "Unbounded" is `∀ B, ∃ j, B < g^j k`.
* "Never reaches a fixed point" is `∀ j, g^{j+1} k ≠ g^j k`.
-/

namespace OMA.S_oeis_a289997

/-- The map `k ↦ (σ(k) + φ(k))/2`. -/
def g (k : ℕ) : ℕ := (k.divisors.sum id + Nat.totient k) / 2

/-- The conjecture of A289997: every `k` whose `g`-trajectory consists
only of integers and is unbounded (i.e. every term of A291790) never
reaches a fixed point of `g`. -/
theorem main :
    ∀ k : ℕ,
      (∀ j : ℕ, Even ((Nat.iterate g j k).divisors.sum id +
        Nat.totient (Nat.iterate g j k))) →
      (∀ B : ℕ, ∃ j : ℕ, B < Nat.iterate g j k) →
      ∀ j : ℕ, Nat.iterate g (j + 1) k ≠ Nat.iterate g j k := by
  sorry

end OMA.S_oeis_a289997
