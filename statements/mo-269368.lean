import Mathlib

/-!
# Fixed points x = g^x modulo a prime

For an odd prime `p` and a generator `g` of `(Z/pZ)^*`, question 1 asks for the number of
`x` in `{2, ..., p-2}` with `x = g^x (mod p)`, and question 2 how this count depends on `g`.
This statement formalizes only explicit small cases for `p` in {5, 7, 11, 13, 17}: for each
generator `g` listed, `g` really generates the unit group modulo `p` and the count `fixCount p g`
equals the listed value. It gives no general formula and no dependence on `g` beyond these data.

Source: https://mathoverflow.net/questions/269368

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: `IsGen p g` says every nonzero residue mod `p` is a power `g^k` with
`k < p - 1` (computed in the naturals); the listed triples are (p, g, count), covering ALL generators `g` with `2 <= g < p`
of each of the five primes.
-/

namespace OMA.S_mo_269368

/-- `g` generates the multiplicative group modulo `p`: every residue `1 <= y < p` is `g^k mod p`
for some `k < p - 1`. -/
def IsGen (p g : ℕ) : Prop :=
  ∀ y ∈ Finset.Ico 1 p, ∃ k ∈ Finset.range (p - 1), g ^ k % p = y

instance (p g : ℕ) : Decidable (IsGen p g) := by unfold IsGen; infer_instance

/-- Number of `x` in `{2, ..., p-2}` with `x = g^x` modulo `p`. -/
def fixCount (p g : ℕ) : ℕ :=
  ((Finset.Icc 2 (p - 2)).filter (fun x => x % p = g ^ x % p)).card

theorem main : ∀ t ∈ ([(5, 2, 1), (5, 3, 0), (7, 3, 3), (7, 5, 0), (11, 2, 1), (11, 6, 0),
      (11, 7, 0), (11, 8, 1), (13, 2, 1), (13, 6, 2), (13, 7, 0), (13, 11, 1), (17, 3, 1),
      (17, 5, 1), (17, 6, 2), (17, 7, 2), (17, 10, 1), (17, 11, 2), (17, 12, 1), (17, 14, 0)] :
      List (ℕ × ℕ × ℕ)), IsGen t.1 t.2.1 ∧ fixCount t.1 t.2.1 = t.2.2 := by
  sorry

end OMA.S_mo_269368
