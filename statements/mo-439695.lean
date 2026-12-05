import Mathlib

/-!
# Real elements of orders pq, qr, rp and an element of order pqr

Source: https://mathoverflow.net/questions/439695
Credit: @MBMMurad

The question, as rephrased by the asker: "if a finite group G whose order is divisible by p,q,r
to the first power only has real elements of order pq, qr and rp where p, q, r are distinct odd
primes, then must G have an element of order pqr?" No answer has been posted. (The comments show
that the condition on the order of G matters: without it, S₈ with the primes 2, 3, 5 is a
counterexample, and the asker then added the condition back.)

Formalization notes:
* An element `g` is real when it is conjugate to its inverse: `u * g * u⁻¹ = g⁻¹` for some `u`.
* "`|G|` is divisible by `p` to the first power only" is `p ∣ |G|` and `¬ p ^ 2 ∣ |G|`.
* `main` is the affirmative answer, for all finite groups (in `Type`) and all triples of distinct
  odd primes; a disproof exhibits a counterexample.
-/

namespace OMA.S_mo_439695

/-- `g` is a real element: it is conjugate to its inverse. -/
def IsReal {G : Type} [Group G] (g : G) : Prop :=
  ∃ u : G, u * g * u⁻¹ = g⁻¹

/-- `p` divides `|G|` exactly once. -/
def DividesOnce (G : Type) [Group G] [Fintype G] (p : ℕ) : Prop :=
  p ∣ Fintype.card G ∧ ¬ p ^ 2 ∣ Fintype.card G

/-- A finite group whose order is divisible exactly once by the distinct odd primes `p, q, r`,
with real elements of orders `pq`, `qr` and `rp`, has an element of order `pqr`. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ),
      p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
      DividesOnce G p → DividesOnce G q → DividesOnce G r →
      (∃ a : G, orderOf a = p * q ∧ IsReal a) →
      (∃ b : G, orderOf b = q * r ∧ IsReal b) →
      (∃ c : G, orderOf c = r * p ∧ IsReal c) →
      ∃ g : G, orderOf g = p * q * r := by
  sorry

end OMA.S_mo_439695
