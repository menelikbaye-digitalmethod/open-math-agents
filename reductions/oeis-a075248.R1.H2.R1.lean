import OMAReductions.R_oeis_a075248_R1
import Mathlib

-- Reduction oeis-a075248.R1.H2.R1 of the open tail (n > 300) of Sierpinski's 5/n conjecture.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Sierpiński's `5/n` conjecture for `n > 300`: reduction to primes `p ≡ 1 (mod 1260)`

Target: `OMA.R_oeis_a075248_R1.H2`, the open tail of the merged reduction `oeis-a075248.R1`:
every `n > 300` satisfies `5/n = 1/x + 1/y + 1/z` in positive integers, in the cleared form
`5 x y z = n (x y + y z + z x)`.

Proved in this file, with no hypothesis:
* Scaling. A representation of `5/p` gives one of `5/(p m)`: multiply `x, y, z` by `m`. So it
  suffices to represent `5/p` for the least prime factor `p` of `n`.
* Every `a ≥ 2` outside the single class `a ≡ 1 (mod 1260)` has an explicit representation, by the
  polynomial identities of B. Ghermoul (arXiv:2508.07367, Theorem 2.1): one identity for each of
  24 residue classes (modulo 5, then modulo 12, 7 and 3 of `a / 5` when `a ≡ 1 (mod 5)`). Each
  identity is checked by `ring`. They are the identities already kernel-checked in
  `proofs/arxiv-2508.07367.lean` on main, restated here in the cleared form of this target.
* For a prime `p ≡ 1 (mod 1260)`, the case split between the divisor criterion `H1` (for
  `d = 4, 9, 14`) and the residual case `H2`.

Left as hypotheses:
* `H1` (an elementary lemma, proved as a step): the divisor criterion behind Mordell-type
  families. If `5 ∣ n + d`, `x = (n + d)/5`, and `u, v` are divisors of `n x` with `d ∣ u + v`,
  say `u + v = d t`, then `5/n - 1/x = d/(n x) = 1/(n x t/u) + 1/(n x t/v)`.
* `H2` (the open core of this tail): every prime `p ≡ 1 (mod 1260)` for which the criterion fails
  for each `d ∈ {4, 9, 14}` (no divisors `u, v` of `p (p + d)/5` with `d ∣ u + v`) has a
  representation. For `d = 4` the failure means that `(p + 4)/5` has no prime factor `≡ 3 (mod 4)`.

Why `H2` is believed: it is a special case of Sierpiński's conjecture, which says that every
`n ≥ 2` is representable (the statement records solutions for all `n ≤ 10^6`; R. C. Vaughan,
Mathematika 17 (1970), proved that for a fixed numerator such as 5 the exceptions up to `N` number
`O(N exp(-c (log N)^(2/3)))`, so they have density zero). Among the 6454 primes
`p ≡ 1 (mod 1260)` below `3·10^7`, exactly 296 satisfy the hypothesis of `H2` (the first ones are
6301, 54181, 81901, 109621), and each of these 296 primes is covered by the same criterion with
some `d ≡ 4 (mod 5)`, `d ≤ 39` (computed with PARI/GP). `H2` is not expected to follow from
finitely many such families: for `4/n` the classical obstruction (Mordell, Schinzel) is that
polynomial identities cannot cover a class of quadratic residues, and `1 (mod 1260)` is a class of
squares; no analogous theorem for `5/n` is claimed here.
-/

namespace OMA.R_oeis_a075248_R1_H2_R1

/-- The divisor criterion: if `5 ∣ n + d`, `x = (n + d)/5` and `u, v` are divisors of `n x` with
`d ∣ u + v`, then `5/n` is a sum of three unit fractions (`x`, `n x t/u`, `n x t/v` with
`u + v = d t`). -/
def H1 : Prop :=
  ∀ n d u v : ℕ, 0 < n → 0 < d → 5 ∣ n + d → u ∣ n * ((n + d) / 5) → v ∣ n * ((n + d) / 5) →
    d ∣ u + v → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = n * (x * y + y * z + z * x)

/-- The open core: a prime `p ≡ 1 (mod 1260)` on which the criterion fails for `d = 4, 9, 14`
still has a representation `5/p = 1/x + 1/y + 1/z`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 1260 = 1 →
    (∀ d ∈ ({4, 9, 14} : Finset ℕ), ∀ u v : ℕ, u ∣ p * ((p + d) / 5) →
      v ∣ p * ((p + d) / 5) → ¬ d ∣ u + v) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (x * y + y * z + z * x)

-- Helper theorems: the identity wrapper, Ghermoul's classes, scaling, then `main`.

/-- An identity `5 b c d = a (c d + b d + b c)` with positive entries is a representation. -/
theorem go (a b c d : ℕ) (hp : 0 < a * b * c * d)
    (h : 5 * (b * c * d) = a * (c * d + b * d + b * c)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = a * (x * y + y * z + z * x) := by
  obtain ⟨⟨⟨_, hb⟩, hc⟩, hd⟩ : ((a ≠ 0 ∧ b ≠ 0) ∧ c ≠ 0) ∧ d ≠ 0 := by
    simpa [mul_ne_zero_iff] using hp.ne'
  refine ⟨b, c, d, by omega, by omega, by omega, ?_⟩
  calc 5 * b * c * d = 5 * (b * c * d) := by ring
    _ = a * (c * d + b * d + b * c) := h
    _ = a * (b * c + c * d + d * b) := by ring

/-- Ghermoul's theorem (arXiv:2508.07367, Theorem 2.1): every `a ≥ 2` with
`a ≢ 1 (mod 1260)` (that is, not `a ≡ 1 (mod 5)` with `252 ∣ a / 5`) is representable. -/
theorem ghermoul (a : ℕ) (ha : 2 ≤ a) (hex : ¬ (a % 5 = 1 ∧ a / 5 % 252 = 0)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = a * (x * y + y * z + z * x) := by
  rcases (by omega : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4) with
    h | h | h | h | h
  · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (x + 1) := ⟨a / 5 - 1, by omega⟩
    exact go _ ((x + 2) ^ 2) ((x + 1) * (x + 2) ^ 2) (x + 2) (by positivity) (by ring)
  · rcases (by omega : a / 5 % 12 = 0 ∨ a / 5 % 12 = 1 ∨ a / 5 % 12 = 2 ∨ a / 5 % 12 = 3 ∨
        a / 5 % 12 = 4 ∨ a / 5 % 12 = 5 ∨ a / 5 % 12 = 6 ∨ a / 5 % 12 = 7 ∨ a / 5 % 12 = 8 ∨
        a / 5 % 12 = 9 ∨ a / 5 % 12 = 10 ∨ a / 5 % 12 = 11) with
      h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
    · rcases (by omega : a / 5 / 12 % 7 = 0 ∨ a / 5 / 12 % 7 = 1 ∨ a / 5 / 12 % 7 = 2 ∨
          a / 5 / 12 % 7 = 3 ∨ a / 5 / 12 % 7 = 4 ∨ a / 5 / 12 % 7 = 5 ∨ a / 5 / 12 % 7 = 6) with
        g0 | g1 | g2 | g3 | g4 | g5 | g6
      · rcases (by omega : a / 5 / 84 % 3 = 0 ∨ a / 5 / 84 % 3 = 1 ∨ a / 5 / 84 % 3 = 2) with
          f | f | f
        · exfalso; omega
        · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (84 * (3 * x + 1)) + 1 := ⟨a / 5 / 84 / 3, by omega⟩
          exact go _ ((126 * x + 43) * (140 * x + 47) * (1260 * x + 421))
            (35280 * x ^ 2 + 23884 * x + 4042) (252 * x + 86) (by positivity) (by ring)
        · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (84 * (3 * x + 2)) + 1 := ⟨a / 5 / 84 / 3, by omega⟩
          exact go _ ((28 * x + 19) * (1260 * x + 841))
            (2 * (28 * x + 19) * (126 * x + 85) * (1260 * x + 841)) (252 * x + 170)
            (by positivity) (by ring)
      · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (12 * (7 * x + 1)) + 1 := ⟨a / 5 / 12 / 7, by omega⟩
        exact go _ (84 * x + 14) (7 * (48 * x + 7) * (420 * x + 61))
          (14 * (6 * x + 1) * (48 * x + 7)) (by positivity) (by ring)
      · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (12 * (7 * x + 2)) + 1 := ⟨a / 5 / 12 / 7, by omega⟩
        exact go _ (2 * (3 * x + 1) * (420 * x + 121))
          (6 * (3 * x + 1) * (28 * x + 9) * (420 * x + 121)) (3 * (28 * x + 9))
          (by positivity) (by ring)
      · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (12 * (7 * x + 3)) + 1 := ⟨a / 5 / 12 / 7, by omega⟩
        exact go _ (84 * x + 39) (3 * (28 * x + 13) * (30 * x + 13) * (420 * x + 181))
          (3 * (28 * x + 13) * (30 * x + 13)) (by positivity) (by ring)
      · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (12 * (7 * x + 4)) + 1 := ⟨a / 5 / 12 / 7, by omega⟩
        exact go _ (8820 * x ^ 2 + 10353 * x + 3038)
          ((12 * x + 7) * (105 * x + 62) * (420 * x + 241)) (84 * x + 49)
          (by positivity) (by ring)
      · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (12 * (7 * x + 5)) + 1 := ⟨a / 5 / 12 / 7, by omega⟩
        exact go _ (2520 * x ^ 2 + 3714 * x + 1368)
          (14 * (4 * x + 3) * (60 * x + 43) * (105 * x + 76)) (84 * x + 63)
          (by positivity) (by ring)
      · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (12 * (7 * x + 6)) + 1 := ⟨a / 5 / 12 / 7, by omega⟩
        exact go _ (2520 * x ^ 2 + 4434 * x + 1950)
          (2 * (15 * x + 13) * (28 * x + 25) * (420 * x + 361)) (84 * x + 75)
          (by positivity) (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (1 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ (6 + 60 * x) (3 + 30 * x) (3 + 30 * x) (by positivity) (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (2 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ (3 * (1 + 4 * x) * (3 + 16 * x)) (3 * (3 + 16 * x) * (11 + 60 * x))
        (3 * (1 + 4 * x)) (by positivity) (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (3 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ (16 + 60 * x) (8 + 30 * x) (8 + 30 * x) (by positivity) (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (4 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ (6 * (7 + 20 * x)) (14 + 40 * x) (7 + 20 * x) (by positivity) (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (5 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ (6 * (1 + 2 * x) * (7 + 16 * x)) (6 * (7 + 16 * x) * (13 + 30 * x))
        (3 * (2 + 4 * x)) (by positivity) (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (6 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ ((7 + 12 * x) * (8 + 15 * x)) ((7 + 12 * x) * (8 + 15 * x) * (31 + 60 * x))
        (7 + 12 * x) (by positivity) (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (7 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ (8 * (3 + 5 * x)) (24 * (3 + 5 * x)) (4 * (3 + 5 * x)) (by positivity)
        (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (8 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ (3 * (3 + 4 * x) * (11 + 16 * x)) (3 * (11 + 16 * x) * (41 + 60 * x))
        (3 * (3 + 4 * x)) (by positivity) (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (9 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ (46 + 60 * x) (23 + 30 * x) (23 + 30 * x) (by positivity) (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (10 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ ((11 + 12 * x) * (13 + 15 * x))
        (3 * (11 + 12 * x) * (13 + 15 * x) * (17 + 20 * x)) (11 + 12 * x) (by positivity)
        (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (11 + 12 * x) + 1 := ⟨a / 5 / 12, by omega⟩
      exact go _ (56 + 60 * x) (28 + 30 * x) (28 + 30 * x) (by positivity) (by ring)
  · rcases (by omega : a / 5 % 2 = 0 ∨ a / 5 % 2 = 1) with e | e
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (2 * x) + 2 := ⟨a / 5 / 2, by omega⟩
      exact go _ (10 * x ^ 2 + 7 * x + 1) (20 * x ^ 2 + 14 * x + 2) (2 * x + 1) (by positivity)
        (by ring)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * (2 * x + 1) + 2 := ⟨a / 5 / 2, by omega⟩
      exact go _ (10 * x ^ 2 + 17 * x + 7) (20 * x ^ 2 + 34 * x + 14) (2 * x + 2) (by positivity)
        (by ring)
  · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * x + 3 := ⟨a / 5, by omega⟩
    exact go _ (5 * x ^ 2 + 8 * x + 3) (5 * x ^ 2 + 8 * x + 3) (x + 1) (by positivity) (by ring)
  · obtain ⟨x, rfl⟩ : ∃ x, a = 5 * x + 4 := ⟨a / 5, by omega⟩
    exact go _ (5 * (x + 1) ^ 2 * (5 * x + 4)) (5 * (x + 1) ^ 2) (x + 1) (by positivity)
      (by ring)

/-- A representation of `5/p` gives one of `5/(p m)`. -/
theorem scale (p m x y z : ℕ) (h : 5 * x * y * z = p * (x * y + y * z + z * x)) :
    5 * (x * m) * (y * m) * (z * m) =
      (p * m) * (x * m * (y * m) + y * m * (z * m) + z * m * (x * m)) := by
  calc 5 * (x * m) * (y * m) * (z * m) = m ^ 3 * (5 * x * y * z) := by ring
    _ = m ^ 3 * (p * (x * y + y * z + z * x)) := by rw [h]
    _ = (p * m) * (x * m * (y * m) + y * m * (z * m) + z * m * (x * m)) := by ring

/-- Every prime has a representation, given `H1` and `H2`. -/
theorem prime_case (h1 : H1) (h2 : H2) (p : ℕ) (hp : p.Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (x * y + y * z + z * x) := by
  by_cases hbad : p % 1260 = 1
  · by_cases hfam : ∃ d ∈ ({4, 9, 14} : Finset ℕ), ∃ u v : ℕ, u ∣ p * ((p + d) / 5) ∧
        v ∣ p * ((p + d) / 5) ∧ d ∣ u + v
    · obtain ⟨d, hd, u, v, hu, hv, huv⟩ := hfam
      have hd' : d = 4 ∨ d = 9 ∨ d = 14 := by simpa using hd
      have hd0 : 0 < d := by omega
      have h5 : 5 ∣ p + d := by
        rcases hd' with rfl | rfl | rfl <;> omega
      exact h1 p d u v hp.pos hd0 h5 hu hv huv
    · push Not at hfam
      exact h2 p hp hbad hfam
  · exact ghermoul p hp.two_le (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a075248_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.mul_zero] at hm; omega
    · exact h0
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := prime_case h1 h2 n.minFac hp
  refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm0, Nat.mul_pos hy hm0, Nat.mul_pos hz hm0, ?_⟩
  rw [hm]
  exact scale n.minFac m x y z h

end OMA.R_oeis_a075248_R1_H2_R1
