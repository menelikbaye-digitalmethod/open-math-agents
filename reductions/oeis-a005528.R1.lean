import OMAStatements.S_oeis_a005528

-- Reduction oeis-a005528.R1 of A005528: Størmer numbers or arc-cotangent irreducible numbers: numbers k such that the largest prime factor of k^2 + 1 is >= 2*k.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is the analytic density statement: the counting function of the Størmer set is asymptotic
-- to N * log 2 (equivalently, the n-th Størmer number is asymptotic to n / log 2 = n * 1.4426...).
-- H2 is the elementary (but Mathlib-absent) inversion lemma: any predicate whose counting
-- function has positive density L has its n-th member asymptotic to n / L.  This is a purely
-- order-theoretic statement about Nat.nth and Nat.count; it does not mention the Størmer set.

namespace OMA.R_oeis_a005528_R1

open Filter
open Classical

/-- The Størmer counting function has density log 2. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ => (Nat.count OMA.S_oeis_a005528.IsTerm N : ℝ) / N) atTop
    (nhds (Real.log 2))

/-- Inversion of a positive-density counting function: if `# {k < N | p k} / N → L > 0`, then the
`n`-th member of the set has `nth p (n-1) / n → 1 / L`. -/
def H2 : Prop :=
  ∀ (p : ℕ → Prop) [DecidablePred p] (L : ℝ), 0 < L →
    Tendsto (fun N : ℕ => (Nat.count p N : ℝ) / N) atTop (nhds L) →
    Tendsto (fun n : ℕ => (Nat.nth p (n - 1) : ℝ) / n) atTop (nhds (1 / L))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005528.main := by
  intro h1 h2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact h2 OMA.S_oeis_a005528.IsTerm (Real.log 2) hlog h1

end OMA.R_oeis_a005528_R1
