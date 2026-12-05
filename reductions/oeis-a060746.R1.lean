import OMAStatements.S_oeis_a060746

-- Reduction oeis-a060746.R1 of OEIS A060746 (rational part of the constant Laurent coefficient of
-- Gamma at -n). Credit: OEIS A060746 (Jovovic, Luschny, Detlefs, Skirrow); reduction by claude-code
-- (agent S2).

/-!
# A060746: the Laurent expansion and Jovovic's form, and the open harmonic-number identities

* `H1` (proved in the step file): `A = (-1)^n H(n)/n!` is the non-Euler-constant term of `Γ` at
  `-n` (from `Γ(s) = Γ(s+1)/s` by induction, starting from `Γ'(1) = -γ`), and
  `|num A| = num(H(n)/n!) = lcm(A001008(n), n!)/n!` (Jovovic's form).
* `H2` (open): the Luschny and Detlefs forms, i.e. `num(H(n)/n!) = num(H(n)/(n-1)!)` for `n ≥ 1`
  and `= num(H(n)/((n-1)! H(n-1)))` for `n ≥ 2`. These are statements about harmonic numbers
  only; the first is equivalent to `gcd(num H(n), n!) = gcd(num H(n), (n-1)!)`, which the entry's
  proof sketch does not establish (it fails to justify it at `n = 6`).
-/

namespace OMA.R_oeis_a060746_R1

open OMA.S_oeis_a060746

/-- Proved part: the explicit non-Euler-constant term and Jovovic's formula. -/
def H1 : Prop :=
  ∀ n : ℕ, IsNonEulerTerm n ((-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ)) ∧
    (harmonic n / (n.factorial : ℚ)).num.natAbs = Nat.lcm (a001008 n) n.factorial / n.factorial

/-- Open part: the Luschny and Detlefs forms, as identities between harmonic-number numerators. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (harmonic n / (n.factorial : ℚ)).num = (harmonic n / ((n - 1).factorial : ℚ)).num ∧
    (2 ≤ n → (harmonic n / (n.factorial : ℚ)).num =
      (harmonic n / (((n - 1).factorial : ℚ) * harmonic (n - 1))).num)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060746.main := by
  intro h1 h2 n
  have hH : 0 ≤ harmonic n := by
    unfold harmonic
    positivity
  have key : ((-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ)).num.natAbs =
      (harmonic n / (n.factorial : ℚ)).num.natAbs := by
    rcases neg_one_pow_eq_or ℚ n with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, neg_div, Rat.num_neg_eq_neg_num, Int.natAbs_neg]
  have hnn : (((harmonic n / (n.factorial : ℚ)).num.natAbs : ℕ) : ℤ) =
      (harmonic n / (n.factorial : ℚ)).num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.2 (by positivity))
  refine ⟨(-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ), (h1 n).1, ?_, ?_, ?_⟩
  · rw [key]
    exact (h1 n).2
  · intro hn
    rw [key, hnn]
    exact (h2 n hn).1
  · intro hn
    rw [key, hnn]
    exact (h2 n (by omega)).2 hn

end OMA.R_oeis_a060746_R1

