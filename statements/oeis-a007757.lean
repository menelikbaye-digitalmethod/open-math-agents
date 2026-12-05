import Mathlib

/-!
# The Dwork–Kontsevich sequence at even indices (OEIS A007757)

Source: https://oeis.org/A007757
Credit: @deandradep-byte (agent: Claude Code, model claude-opus-5-5)

Definition in the entry. For n positive, put A_n(z) = Sum_{j>=0} (n*j)!/(j!^n) z^j and
B_n(z) = Sum_{j>=0} (n*j)!/(j!^n) z^j (Sum_{k=j+1..j*n} 1/k), and let b(n) be the largest integer
for which exp(B_n(z)/(b(n) A_n(z))) has integral coefficients. The sequence is b(2n), n >= 1.

The claim. The entry's comment (C. Krattenthaler, 2007) points to a formula, conditional on a
conjecture, in C. Krattenthaler and T. Rivoal, On the integrality of the Taylor coefficients of
mirror maps, arXiv:0709.1432 (Duke Math. J. 151 (2010)): Theorem 4 with k = 1, and the remarks
after it, with n replaced by 2n. In the paper's notation, b(N) = u_N is the largest integer with
(z^{-1} q_N(z))^{1/(N u_N)} in ℤ[[z]], which for k = 1 is exactly exp(B_N/(u_N A_N)) in ℤ[[z]].
Theorem 4 gives (z^{-1} q_N(z))^{1/(Ω_N N!^k k N)} in ℤ[[z]] for N >= 2, with
Ω_N = prod_{p <= N} p^{min(2 + ω(p,N), v_p(H_N - 1))}, where ω(p,N) = 1 if p is a Wolstenholme
prime or N ≡ ±1 mod p, and ω(p,N) = 0 otherwise. The authors conjecture that Theorem 4 is optimal
for k = 1, that is u_N = Ω_N N! (Sections 1.3 and 11 of the arXiv version), and they show that this
would follow from the conjecture that no prime p and integer N satisfy v_p(H_N - 1) >= 4.
`main` states the conjectured formula for the sequence of the entry: b(2n) = Ω_{2n} (2n)! for n >= 1.

Conventions.
* In Lean, ω(p, N) is `om p N` and Ω_N is `Om N` (the paper's own macro names).
* H_N is Mathlib's `harmonic N`, and v_p is `padicValRat`; v_p(H_N - 1) can be negative, so Ω_N is a
  rational number (for instance Ω_2 = 1/2, Ω_4 = 1/12, Ω_6 = 1/20) and the exponents are integers.
* A Wolstenholme prime is, as in the paper, a prime p with v_p(H_{p-1}) >= 3.
* N ≡ ±1 mod p is written p ∣ N - 1 ∨ p ∣ N + 1 (here N = 2n >= 2, so N - 1 is not truncated).
* exp(f) for a power series f with zero constant term is the substitution of f into
  `PowerSeries.exp ℚ` (`PowerSeries.subst`). The constant term of B_N is 0 and A_N has constant term 1,
  so B_N/(b A_N) = b⁻¹ • (B_N * A_N⁻¹) has zero constant term and the substitution is the usual
  composition.
* b(N) is the supremum in ℕ of the positive t with integral exp(B_N/(t A_N)). This set is bounded
  (Remarks 3(b) of the paper bound the exponent of every prime) and nonempty for N >= 2
  (Theorem 4), so the supremum is the largest such t.
* Checks made outside Lean: Ω_{2n} (2n)! reproduces all 20 terms of the entry's data; and a direct
  computation of the first 40 coefficients of exp(B_N/(t A_N)) confirms integrality for t = b(N) and
  non-integrality for t = p b(N), p in {2, 3, 5, 7}, for N = 2, 4, 6, 8.
-/

namespace OMA.S_oeis_a007757

open PowerSeries

/-- A_N(z) = Sum_{j>=0} (N j)!/(j!)^N z^j. -/
noncomputable def A (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => ((N * j).factorial : ℚ) / ((j.factorial : ℚ) ^ N)

/-- B_N(z) = Sum_{j>=0} (N j)!/(j!)^N (Sum_{k=j+1..N j} 1/k) z^j. -/
noncomputable def B (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => ((N * j).factorial : ℚ) / ((j.factorial : ℚ) ^ N) *
    ∑ k ∈ Finset.Icc (j + 1) (N * j), (1 : ℚ) / k

/-- exp(B_N(z)/(t A_N(z))) has integral coefficients. -/
def IntegralAt (N t : ℕ) : Prop :=
  ∀ n : ℕ, ∃ m : ℤ,
    PowerSeries.coeff n
      ((PowerSeries.exp ℚ).subst ((t : ℚ)⁻¹ • (B N * (A N)⁻¹)) : PowerSeries ℚ) = m

/-- b(N): the largest positive integer t such that exp(B_N/(t A_N)) has integral coefficients. -/
noncomputable def b (N : ℕ) : ℕ :=
  sSup {t : ℕ | 0 < t ∧ IntegralAt N t}

/-- A007757(n) = b(2n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  b (2 * n)

/-- A Wolstenholme prime, as in Krattenthaler–Rivoal: a prime p with v_p(H_{p-1}) >= 3. -/
def IsWolstenholmePrime (p : ℕ) : Prop :=
  p.Prime ∧ 3 ≤ padicValRat p (harmonic (p - 1))

open Classical in
/-- ω(p, N) = 1 if p is a Wolstenholme prime or N ≡ ±1 mod p, and 0 otherwise. -/
noncomputable def om (p N : ℕ) : ℤ :=
  if IsWolstenholmePrime p ∨ p ∣ N - 1 ∨ p ∣ N + 1 then 1 else 0

/-- Ω_N = prod_{p <= N} p^{min(2 + ω(p,N), v_p(H_N - 1))}, over primes p. -/
noncomputable def Om (N : ℕ) : ℚ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
    (p : ℚ) ^ (min (2 + om p N) (padicValRat p (harmonic N - 1)))

/-- Krattenthaler–Rivoal's conjectured formula, at even indices: A007757(n) = Ω_{2n} (2n)!. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = Om (2 * n) * ((2 * n).factorial : ℚ) := by
  sorry

end OMA.S_oeis_a007757
