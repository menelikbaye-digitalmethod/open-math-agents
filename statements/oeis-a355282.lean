import Mathlib

/-!
# A355282: Triangle read by rows: T(n, k) = Sum_{i=1..n-k} qStirling1(n-k, i) * qStirling2(n-1+i, n-1) for 0 < k < n with initial values T(n,

Source: https://oeis.org/A355282
Credit: @timlantin

The entry (Werner Schulte, Jun 26 2022) gives the general construction in its comments:

  "Let q <> 1 be a fixed integer and f_q(k) = (q^k - 1)/(q - 1) for k >= 0. Define triangle
  M(q; n, k) for 0 <= k <= n by M(q; n, 0) = 0^n for n >= 0, and M(q; n, k) = 0 for k > n, and
  M(q; n, k) = M(q; n-1, k-1) + M(q; n-1, k) * f_q(k) for 0 < k <= n. Then M(q; n, n) = 1 for
  n >= 0 and the matrix inverse I_q = M_q^(-1) exists. Next define the triangle T(q; n, k) for
  0 <= k <= n by T(q; n, 0) = 0^n for n >= 0 and
  T(q; n, k) = Sum_{i=0..n-k} I(q; n-k, i) * M(q; n-1+i, n-1) for 0 < k <= n."

(M_q is the triangle of q-Stirling numbers of the second kind and I_q that of the first kind, which
is the form used in the name.) It then states, for general q:

  "Conjecture: T(q; n+1, 1) = Sum_{i=0..n} I(q; n, i) * M(q; n+i, n) = (f_q(n))^n
   = ((q^n - 1)/(q - 1))^n for n >= 0."
  "Conjecture: T(q; n, k) = (Sum_{i=0..n-k} (-1)^i * q-binomial(n-1-i, k-1) * binomial(n-1, i)
   * q^((n-k)*(n-k-i))) / (q - 1)^(n-k) for 0 < k <= n."

`main` is the conjunction of these two conjectures, for every integer q <> 1. The triangle A355282
itself is q = 2, where they read (formula section) T(n+1, 1) = (2^n - 1)^n and
T(n, k) = Sum_{i=0..n-k} (-1)^i * binomial(n-1, i) * [n-1-i, k-1]_2 * 2^((n-k)*(n-k-i)).

Conventions.
* `f q k` is (q^k - 1)/(q - 1), written with integer division exactly as in the source; the
  division is exact since q - 1 divides q^k - 1.
* The division by (q - 1)^(n-k) in the second conjecture is likewise integer division, a literal
  transcription of the source. (It is in fact exact: the sum equals (q - 1)^(n-k) * T(q; n, k).)
* M_q is infinite, lower triangular with unit diagonal, so row n of its inverse is row n of the
  inverse of any finite leading truncation of size > n. `I q n i` is read off the truncation of
  size n + 1, using Mathlib's matrix inverse (`Matrix.inv`), which is a genuine two-sided inverse
  here because the truncation is lower triangular with unit diagonal, hence has determinant 1.
* `qbinom q n k` is the Gaussian binomial coefficient [n, k]_q (A022166 for q = 2), defined by
  the q-Pascal rule [n+1, k+1]_q = [n, k]_q + q^(k+1) * [n, k+1]_q.
-/

namespace OMA.S_oeis_a355282

/-- f_q(k) = (q^k - 1)/(q - 1). -/
def f (q : ℤ) (k : ℕ) : ℤ := (q ^ k - 1) / (q - 1)

/-- M(q; n, k): M(q; n, 0) = 0^n, M(q; n, k) = 0 for k > n, and
M(q; n, k) = M(q; n-1, k-1) + M(q; n-1, k) * f_q(k) for 0 < k <= n. -/
def M (q : ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => M q n k + M q n (k + 1) * f q (k + 1)

/-- The leading N × N truncation of M_q. -/
def Mtrunc (q : ℤ) (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => M q i j

/-- I(q; n, i), the (n, i) entry of the matrix inverse of M_q (0 above the diagonal). -/
noncomputable def I (q : ℤ) (n i : ℕ) : ℤ :=
  if h : i ≤ n then (Mtrunc q (n + 1))⁻¹ (Fin.last n) ⟨i, Nat.lt_succ_of_le h⟩ else 0

/-- T(q; n, k) = Sum_{i=0..n-k} I(q; n-k, i) * M(q; n-1+i, n-1) for 0 < k <= n,
and T(q; n, 0) = 0^n. -/
noncomputable def T (q : ℤ) (n k : ℕ) : ℤ :=
  if k = 0 then 0 ^ n
  else ∑ i ∈ Finset.range (n - k + 1), I q (n - k) i * M q (n - 1 + i) (n - 1)

/-- The Gaussian binomial coefficient [n, k]_q. -/
def qbinom (q : ℤ) : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qbinom q n k + q ^ (k + 1) * qbinom q n (k + 1)

theorem main : ∀ q : ℤ, q ≠ 1 →
    (∀ n : ℕ, T q (n + 1) 1 = (f q n) ^ n) ∧
    (∀ n k : ℕ, 0 < k → k ≤ n →
      T q n k =
        (∑ i ∈ Finset.range (n - k + 1),
          (-1 : ℤ) ^ i * qbinom q (n - 1 - i) (k - 1) * (Nat.choose (n - 1) i : ℤ) *
            q ^ ((n - k) * (n - k - i))) / (q - 1) ^ (n - k)) := by
  sorry

end OMA.S_oeis_a355282
