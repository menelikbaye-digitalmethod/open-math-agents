import Mathlib

/-!
# A Gaussian coefficient identity from Delsarte's work on `t`-designs

The question asks to prove, for the Gaussian (`q`-binomial) coefficients `[n, k]_q`,
`∑_{j=0}^{r} [r, j]_q M(j,r) π(j,r,s) = [m-r, m-s]_q [v-s-r, v-m-r]_q q^{r(m-s)}`
where `M(j,r) = (-1)^{r-j} q^{C(r-j,2)}` and
`π(j,r,s) = ∑_{i=0}^{j} [j, i]_q [m-j, s-i]_q q^{(j-i)(s-i)} [v-r-s+i, v-m]_q`,
with `v ≥ m ≥ s` constants and `q` a prime power.

This statement formalizes only finite special cases: `q ∈ {2, 3, 4}`, `s ≤ m ≤ v ≤ 6`, and
`r ≤ m`, `r + m ≤ v` (so that the lower arguments of the binomials on the right are in their
natural range), with `[n, k]_q = 0` unless `0 ≤ k ≤ n`. The Gaussian coefficients are defined by
the `q`-Pascal recursion `[n+1, k+1]_q = [n, k]_q + q^{k+1} [n, k+1]_q`. The identity for general
`v, m, s, r` and `q` is not formalized.

Source: https://mathoverflow.net/questions/396107

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_396107

/-- Gaussian binomial coefficient `[n, k]_q` on naturals via the `q`-Pascal recursion. -/
def qbN (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qbN q n k + q ^ (k + 1) * qbN q n (k + 1)

/-- Sanity control: `[3, 1]_2 = 7` and `[4, 2]_2 = 35`. -/
example : (qbN 2 3 1, qbN 2 4 2) = (7, 35) := by decide +kernel

/-- Gaussian binomial on integers: `0` unless `n, k ≥ 0` (and `0` when `k > n`). -/
def qb (q : ℕ) (n k : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ k then (qbN q n.toNat k.toNat : ℤ) else 0

/-- `M(j, r) = (-1)^(r-j) q^(C(r-j, 2))`. -/
def Mob (q r j : ℕ) : ℤ := (-1) ^ (r - j) * (q : ℤ) ^ ((r - j) * (r - j - 1) / 2)

/-- `π(j, r, s)`. -/
def pi' (q v m r s j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j + 1),
    qb q j i * qb q ((m : ℤ) - j) ((s : ℤ) - i) * (q : ℤ) ^ ((j - i) * (s - i)) *
      qb q ((v : ℤ) - r - s + i) ((v : ℤ) - m)

/-- The identity of the question for given `q, v, m, s, r`. -/
abbrev Ident (q v m s r : ℕ) : Prop :=
  ∑ j ∈ Finset.range (r + 1), qb q r j * Mob q r j * pi' q v m r s j =
    qb q ((m : ℤ) - r) ((m : ℤ) - s) * qb q ((v : ℤ) - s - r) ((v : ℤ) - m - r) *
      (q : ℤ) ^ (r * (m - s))

theorem main : ∀ q ∈ ({2, 3, 4} : Finset ℕ), ∀ v ∈ Finset.range 7, ∀ m ∈ Finset.range (v + 1),
    ∀ s ∈ Finset.range (m + 1), ∀ r ∈ Finset.range (m + 1), r + m ≤ v → Ident q v m s r := by
  sorry

end OMA.S_mo_396107
