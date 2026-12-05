import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2

-- Reduction BealConjecture.beal_conjecture.R1.H2.R2.H4.R1 of step BealConjecture.beal_conjecture.R1.H2.R2.H4
-- Credit: @Oceanswave

/-!
# Local Arithmetic Invariants for the Weighted Fermat Equation `(u^2)^p + (2^(p-3))^2 (v^2)^p = w^p`

Reduces `OMA.R_BealConjecture_beal_conjecture_R1_H2_R2.H4` (the weighted odd-quartic Fermat branch
`(u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p ≠ w ^ p` for prime `p ≥ 5` and coprime positive
integers `u, v`) by extracting its unconditional local arithmetic obstructions:

* `H1`: **Local 2-adic, Mod-8, Coprimality, Size, Mod-`p`, and Mod-3 Invariants** — any positive
  solution with `u.Coprime v` and prime `p ≥ 5` must satisfy:
  1. `Odd u` (via 2-adic valuation: if `2 ∣ u` then `Odd v`, forcing `v_2(LHS) = 2(p - 3)`, which
     cannot be a multiple of prime `p ≥ 5`),
  2. `w % 8 = 1` (from `u ^ 2 ≡ 1 (mod 8)`, `8 ∣ (2 ^ (p - 3)) ^ 2`, and `w ^ p ≡ w (mod 8)`),
  3. `u.Coprime w` and `v.Coprime w`,
  4. `u ^ 2 < w`,
  5. `(16 * w) % p = (16 * u ^ 2 + v ^ 2) % p` (via Fermat's Little Theorem in `ZMod p`), and
  6. `3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2`.
* `H2`: **Constrained Weighted Fermat Core** — rules out solutions carrying all seven arithmetic
  invariants simultaneously.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1

/-- Every positive coprime solution to `(u^2)^p + (2^(p-3))^2 * (v^2)^p = w^p` (`p ≥ 5` prime)
satisfies `Odd u`, `w % 8 = 1`, pairwise coprimality with `w`, `u ^ 2 < w`, the Fermat congruence
`(16 * w) % p = (16 * u ^ 2 + v ^ 2) % p`, and the ternary condition `3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2`. -/
def H1 : Prop :=
  ∀ {p u v w : ℕ}, p.Prime → 5 ≤ p → 0 < u → 0 < v → 0 < w → u.Coprime v →
    (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p →
    Odd u ∧ w % 8 = 1 ∧ u.Coprime w ∧ v.Coprime w ∧ u ^ 2 < w ∧
      (16 * w) % p = (16 * u ^ 2 + v ^ 2) % p ∧ (3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2)

/-- Weighted Fermat equation `(u^2)^p + (2^(p-3))^2 * (v^2)^p ≠ w^p` equipped with its full
collection of local 2-adic, mod-8, coprimality, size, mod-`p`, and mod-3 constraints. -/
def H2 : Prop :=
  ∀ {p u v w : ℕ}, p.Prime → 5 ≤ p → 0 < u → 0 < v → 0 < w →
    u.Coprime v → u.Coprime w → v.Coprime w →
    Odd u → w % 8 = 1 → u ^ 2 < w →
    (16 * w) % p = (16 * u ^ 2 + v ^ 2) % p →
    (3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2) →
    (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p ≠ w ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2.H4 := by
  intro h1 h2 p u v w hp hp5 hu hv hw hcop heq
  obtain ⟨huOdd, hw8, hcuw, hcvw, hlt, hmodp, hmod3⟩ := h1 hp hp5 hu hv hw hcop heq
  exact h2 hp hp5 hu hv hw hcop hcuw hcvw huOdd hw8 hlt hmodp hmod3 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1
