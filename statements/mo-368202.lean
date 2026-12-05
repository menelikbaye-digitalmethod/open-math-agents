import Mathlib

/-!
# RSA as a hidden subgroup problem
Source: https://mathoverflow.net/questions/368202

For the RSA problem on units (inverting the public power map), use the publicly
specified group ℤ × (ℤ/Nℤ)ˣ. The integer coordinate is written multiplicatively
in Lean. Neither this group law nor the oracle uses a group order. The HSP
output is a list of generators, from which the inverse image is computed by
extended gcd on the integer coordinates and group arithmetic. This is an HSP
formulation, not a claim about the complexity of solving this HSP.
-/
namespace OMA.S_mo_368202

open scoped Pointwise

abbrev Ambient (N : ℕ) := Multiplicative ℤ × (ZMod N)ˣ

def oracle {N : ℕ} (e : ℕ) (c : (ZMod N)ˣ) (a : Ambient N) : (ZMod N)ˣ :=
  c ^ a.1.toAdd * a.2 ^ e

def combine {N : ℕ} (a b : Ambient N) : Ambient N :=
  a ^ (Int.gcdA a.1.toAdd b.1.toAdd) * b ^ (Int.gcdB a.1.toAdd b.1.toAdd)

def recover {N : ℕ} (L : List (Ambient N)) : (ZMod N)ˣ :=
  ((L.foldr combine 1).2)⁻¹

theorem main : ∀ (p q e : ℕ), p.Prime → q.Prime → p ≠ q →
    (p * q).totient.Coprime e → e > 1 → ∀ c : (ZMod (p * q))ˣ,
    ∃ H : Subgroup (Ambient (p * q)),
      (∀ a b : Ambient (p * q), oracle e c a = oracle e c b ↔
        a • (H : Set (Ambient (p * q))) = b • (H : Set (Ambient (p * q)))) ∧
      (∃ L : List (Ambient (p * q)), Subgroup.closure {a | a ∈ L} = H) ∧
      (∀ L : List (Ambient (p * q)), Subgroup.closure {a | a ∈ L} = H →
        recover L ^ e = c) := by
  sorry

end OMA.S_mo_368202
