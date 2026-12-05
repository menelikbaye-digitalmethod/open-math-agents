import Mathlib

/-!
# Zero distribution of v-adic multiple zeta values over F_q(t)

Source: https://arxiv.org/abs/1912.10365
Credit: @marcusbuffett

Conjecture 2.14, with the two types of trivial zeros from Definition 2.6.
-/

namespace OMA.S_arxiv_1912_10365

open Polynomial
open scoped BigOperators

/-- The moduli in the inverse limit defining the space of exponents at a
place of degree `h` over the field with `q` elements. -/
def modulus (p q h n : ℕ) : ℕ := (q ^ h - 1) * p ^ n

/-- Record the least nonnegative representatives of the residues of `-s`.
These yield the nonpositive integer approximations to the exponent `s`. -/
structure AdicExponent (p q h : ℕ) where
  rep : ℕ → ℕ
  reduced : ∀ n, rep n < modulus p q h n
  compatible : ∀ n, rep (n + 1) % modulus p q h n = rep n

def isNegativeInteger {p q h : ℕ} (s : AdicExponent p q h) (m : ℕ) : Prop :=
  0 < m ∧ ∀ n, s.rep n = m % modulus p q h n

/-- The sum of the `m`th powers of the monic polynomials of degree `d`,
namely the ordinary power sum at the argument `-m`. -/
noncomputable def ordinaryPowerSum (F : Type) [Field F] [Fintype F] (m d : ℕ) :
    Polynomial F :=
  ∑ c : Fin d → F, (X ^ d + ∑ j : Fin d, monomial j.val (c j)) ^ m

/-- Remove the monics divisible by the monic irreducible polynomial `v`,
by writing each such monic uniquely as `v` times a monic. -/
noncomputable def powerSum {F : Type} [Field F] [Fintype F]
    (v : Polynomial F) (m d : ℕ) : Polynomial F :=
  ordinaryPowerSum F m d -
    if v.natDegree ≤ d then v ^ m * ordinaryPowerSum F m (d - v.natDegree) else 0

/-- The sum with strictly decreasing degrees, starting below `bound`. -/
noncomputable def nestedSum {F : Type} [Field F] [Fintype F]
    (v : Polynomial F) : List ℕ → ℕ → Polynomial F
  | [], _ => 1
  | m :: ms, bound => ∑ d ∈ Finset.range bound, powerSum v m d * nestedSum v ms d

/-- A bound for the finite sum at nonpositive integer arguments.
The ordinary sum vanishes for `d > m`: after multinomial expansion each
of the `d` free coefficients must have positive exponent for its
sum over the field to survive. Removing multiples of `v` increases
the bound by at most the degree of `v`. -/
noncomputable def integerValue {F : Type} [Field F] [Fintype F]
    (v : Polynomial F) (ms : List ℕ) : Polynomial F :=
  nestedSum v ms (ms.headD 0 + v.natDegree + 1)

/-- Vanishing of the continuous extension at `s`, expressed as convergence
of its integer approximants to zero in the `v`-adic topology. -/
def vanishes {F : Type} [Field F] [Fintype F] {p q r : ℕ}
    (v : Polynomial F) (s : Fin r → AdicExponent p q v.natDegree) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    v ^ k ∣ integerValue v (List.ofFn fun i => (s i).rep n)

/-- Compare the bound with `L_m + offset` from Definition 1.4, clearing
the positive denominator `p^f - 1`. -/
def aboveDigitBound (p f m bound offset : ℕ) : Prop :=
  ∃ j < f,
    ((Nat.digits (p ^ f) (m * p ^ j)).sum + (p ^ f - 1) * offset) <
      (p ^ f - 1) * bound

def trivialZero {p f h r : ℕ} (s : Fin r → AdicExponent p (p ^ f) h) : Prop :=
  (∃ (i : Fin r) (m : ℕ), isNegativeInteger (s i) m ∧
      aboveDigitBound p f m (r - (i.val + 1)) h) ∨
  (∃ (i j : Fin r) (m_i m_j : ℕ),
    j < i ∧ isNegativeInteger (s i) m_i ∧ isNegativeInteger (s j) m_j ∧
      r - (i.val + 1) < h ∧ aboveDigitBound p f m_i (r - (i.val + 1)) 0 ∧
      aboveDigitBound p f m_j (i.val - j.val) 0)

theorem main :
    ∀ (F : Type) [Field F] [Fintype F] (p f : ℕ) [CharP F p],
      Nat.Prime p → 0 < f → Fintype.card F = p ^ f →
      ∀ (v : Polynomial F), v.Monic → Irreducible v →
      ∀ (r : ℕ), 0 < r →
      ∀ s : Fin r → AdicExponent p (p ^ f) v.natDegree,
        vanishes v s ↔
          (1 < r ∧ trivialZero s) ∨
          (r = 1 ∧ ∃ i : Fin r, (p ^ f - 1) ∣ (s i).rep 0) := by sorry

end OMA.S_arxiv_1912_10365
