import OMAStatements.S_oeis_a163511

/-!
The binary pattern for an index whose image is a perfect power can be built
from the most significant end. The leading run is a 1 followed by p - 1
zeros. Append either one 1 or a block of p zeros. The first hypothesis
extracts this pattern from the prime multiplicities of the sequence.

It suffices to consider prime exponents. Modulo 2 ^ p - 1, appending a block
of p zeros leaves the residue fixed, so the possible residues lie in the
orbit of 2 ^ (p - 1) under u ↦ 2 * u + 1. This gives congruence obstructions
for the exponents in H2. The fifth-power case and the other prime exponents
give two separate arithmetic questions about the binary pattern.
-/

namespace OMA.R_oeis_a163511_R1

open OMA.S_oeis_a163511 Relation

def H1 : Prop :=
  ∀ m p x : ℕ, 0 < m → p.Prime → 0 < x → a m = x ^ p →
    ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 2 ^ p * u) (2 ^ (p - 1)) m

def H2 : Prop :=
  ∀ n p : ℕ, p ∈ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43] →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 2 ^ p * u) (2 ^ (p - 1)) (n ^ p)

def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5)

def H4 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime → 7 ≤ p → p ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43] →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 2 ^ p * u) (2 ^ (p - 1)) (n ^ p)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a163511.main := by
  intro encode finiteCases fifth larger n k x hn hk hx heq
  obtain ⟨p, hp, t, rfl⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have power_eq : a ((n ^ t) ^ p) = (x ^ t) ^ p := by
    simpa only [← pow_mul, Nat.mul_comm t p] using heq
  have pattern := encode ((n ^ t) ^ p) p (x ^ t) (pow_pos (pow_pos hn _) _) hp
    (pow_pos hx _) power_eq
  by_cases covered : p ∈ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43]
  · exact finiteCases _ _ covered pattern
  by_cases h5 : p = 5
  · subst p
    exact fifth _ (pow_pos hn _) pattern
  have low := hp.two_le
  have not_two : p ≠ 2 := fun he => covered (by simp [he])
  have not_three : p ≠ 3 := fun he => covered (by simp [he])
  have not_four : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  have not_six : p ≠ 6 := fun he => (by decide : ¬ Nat.Prime 6) (he ▸ hp)
  exact larger _ _ (pow_pos hn _) hp (by omega) covered pattern

end OMA.R_oeis_a163511_R1
