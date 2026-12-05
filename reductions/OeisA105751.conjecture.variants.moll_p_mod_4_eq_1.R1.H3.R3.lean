import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1

/-!
# Reduction of step `R1.H3` (upper half of Moll's conjecture for split primes)

The merged reduction `R1.H3.R1` splits the open upper bound of Moll's conjecture into a pointwise
estimate with one logarithmic slack plus a limit transfer, and its first hypothesis is FALSE: at
`p = 41, n = 35` one has `nu_41(a 35) = 2` while `Nat.log 41 36 = 0`, so `40 * 2 = 80 > 75`; also
`p = 13, n = 117` gives `144 > 141` and `p = 13, n = 154` gives `192 > 178`.

This file replaces that hypothesis by the same estimate with twice the logarithmic slack, which is
true as far as exact computation reaches (every prime `p = 1 (mod 4)` below 120 and every
`n <= 3000`, with the worst ratio `1.5833` at `p = 13, n = 154`), and re-proves the limit transfer.
-/

-- Reduction OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R3
-- of step OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3
--
-- This replaces the log-slack hypothesis of the merged reduction R1 of this step, which is FALSE.
-- That reduction asks for
--     (p - 1) * nu_p(a n) <= n + (p - 1) * (Nat.log p (n + 1) + 1),
-- and it fails, for example, at p = 41, n = 35 (nu_41(a 35) = 2 while Nat.log 41 36 = 0, so 80 > 75),
-- and at p = 13, n = 117 and p = 13, n = 154 (144 > 141 and 192 > 178).  A scan of every prime
-- p = 1 (mod 4) below 220 and every n <= 1500 returns exactly those three windows plus (137, 114),
-- (149, 143), (157, 148).  See also issue 38763 and the DEAD END note on step R1.H3.R1.H1.
--
-- The same bound with the constant 2 in front of the logarithmic slack is true as far as exact
-- computation reaches: for every prime p = 1 (mod 4) below 120 and every n <= 3000 the margin
--     n + 2 * (p - 1) * (Nat.log p (n + 1) + 1) - (p - 1) * nu_p(a n)
-- is positive, and the ratio (((p - 1) * nu_p(a n) - n) / ((p - 1) * (Nat.log p (n + 1) + 1)))
-- has maximum 1.5833, attained at p = 13, n = 154 (then 1.125 at p = 41, n = 35, 0.948 at
-- p = 97, n = 2506, 0.875 at p = 5, n = 450).  So the sharp constant lies in (1.5833, 2], and
-- H1 below is the clean form of the sharpest verified statement of this shape.
--
-- Where the real difficulty is.  For p = 1 (mod 4) write p = pi * conj pi in Z[i] and let
-- V+ = nu_pi(prod_{k <= n} (1 + k i)), V- = nu_pi(prod_{k <= n} (1 - k i)).  Both are Legendre
-- style counts of one residue class modulo p^j (the class of +-c where c is the p-adic root of
-- -1), so (p - 1) * min(V+, V-) <= n always, and the merged reduction R2 of the main problem
-- proves nu_p(a n) = min(V+, V-) whenever V+ <> V-.  Thus the whole gap between H1 and the
-- proved part is the excess at the tie indices V+ = V-: writing
--     rho n = prod_{k <= n} (1 + k r) / (1 - k r)    (r the p-adic root of -1)
-- one has nu_p(a n) = V- + nu_p(rho n - 1) whenever nu_p(a n) < n + 1, and at a tie the excess
-- nu_p(a n) - min(V+, V-) is exactly nu_p(rho n - 1).
-- Ties are frequent (about 22 percent of the indices for p = 5, 8 percent for p = 13) but the
-- excess is tiny: for n <= 2000 the distribution of nu_p(a n) - min(V+, V-) is 0:1877, 1:98,
-- 2:16, 3:6 for p = 5 and 0:1981, 1:13, 2:2, 3:1 for p = 13.  Bounding it by o(n) -- which is
-- what R2 of the main problem asks -- is the open core of Moll's conjecture for split primes.
--
-- H2 is the limit transfer, pure real analysis.

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3

open Filter Topology

/-- Pointwise upper bound for the p-adic valuation of `a n`, with twice the logarithmic slack of
the (false) hypothesis of reduction R1 of this step.  This is the arithmetic core. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ,
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + 2 * (p - 1) * (Nat.log p (n + 1) + 1)

/-- The doubled logarithmic slack is negligible compared with `n`; pure real analysis. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ ε : ℚ, 0 < ε →
    ∀ᶠ n : ℕ in atTop,
      ((n : ℚ) + 2 * ((p - 1 : ℚ) * ((Nat.log p (n + 1) : ℚ) + 1))) / (n : ℚ) ≤ 1 + ε

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1.H3 := by
  intro h1 h2 p hp hp4 eps heps
  filter_upwards [h2 p hp hp4 eps heps, eventually_ge_atTop 1] with n hn hge
  have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hcast : ((p - 1 : ℚ) * (padicValInt p (OeisA105751.a n) : ℚ)) ≤
      (n : ℚ) + 2 * ((p - 1 : ℚ) * ((Nat.log p (n + 1) : ℚ) + 1)) := by
    have hb := h1 p hp hp4 n
    have hp1q : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub hp1, Nat.cast_one]
    have hle : ((p - 1) * padicValInt p (OeisA105751.a n) : ℚ) ≤
        ((n + 2 * (p - 1) * (Nat.log p (n + 1) + 1) : ℕ) : ℚ) := by
      exact_mod_cast hb
    push_cast at hle
    rw [hp1q] at hle
    ring_nf at hle ⊢
    linarith
  calc ((p - 1 : ℚ) * (padicValInt p (OeisA105751.a n) : ℚ)) / (n : ℚ)
      ≤ ((n : ℚ) + 2 * ((p - 1 : ℚ) * ((Nat.log p (n + 1) : ℚ) + 1))) / (n : ℚ) :=
        div_le_div_of_nonneg_right hcast (le_of_lt hnpos)
    _ ≤ 1 + eps := hn

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3
