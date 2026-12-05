import Mathlib

/-!
# Weights built from Sylvester's sequence: the numerical part of a small-volume log canonical pair

Source: https://arxiv.org/abs/2308.08034, Theorem 2.1 (numerical part) and Lemma 3.1
(Louis Esser and Burt Totaro, "Log canonical pairs with conjecturally minimal volume")

Let s_0 = 2, s_{j+1} = s_j (s_j - 1) + 1 be Sylvester's sequence. For n ≥ 2 put d = s_{n+1} - 1,
a_i = d / s_i for 0 ≤ i ≤ n, and a_{n+1} = (s_n^2 - s_n + 2)/4 for n even,
a_{n+1} = (s_n^2 - 3 s_n + 4)/4 for n odd. Theorem 2.1 considers a hypersurface X of degree d in
the weighted projective space P(a_0, ..., a_{n+1}) with the divisor B = X ∩ {x_{n+1} = 0}. The
arithmetic facts established in its proof, which are what is stated here, are:

* the divisions are exact and a_{n+1} is an odd natural number;
* the weights are well-formed: for every j the gcd of all the weights except a_j is 1;
* d - (a_0 + ... + a_{n+1}) = 1 - a_{n+1} (the degree of K_X), so that K_X + B has degree 1;
* d / (a_0 ... a_{n+1}) = 1 / (d^{n-1} a_{n+1}) (the volume of K_X + B), which is less than
  1 / 2^{2^n}.

The second conjunct is Lemma 3.1. For integers b_1, ..., b_k let
B(b_1, ..., b_k) = b_1...b_k - b_1...b_{k-1} + ... + (-1)^{k-1} b_1 + (-1)^k (so B of the empty
list is 1). Then B(b_1..b_k) - B(b_2..b_k) + ... + (-1)^{k-1} B(b_k) is unchanged when the list
b_1, ..., b_k is reversed.

Modelling notes. Only the numerical statements are formalized. The geometric conclusions of
Theorem 2.1 (existence of the hypersurface X, that X is well-formed and klt, that (X, B) is purely
log terminal, that K_X + B is ample with the stated volume) are NOT formalized, and neither is the
asymptotic 4 / s_n^{2n}. Conjecture 2.2 of the paper (minimality of this volume among such pairs)
is open and is not what is stated. The weights are natural numbers defined with truncating
division and subtraction; the first two clauses of the statement say that nothing is truncated.
`weight n i` is a_i for i ≤ n and a_{n+1} for i > n, and is used only for i ≤ n + 1.
-/

namespace OMA.S_arxiv_2308_08034

/-- Sylvester's sequence: s_0 = 2 and s_{j+1} = s_j (s_j - 1) + 1, so 2, 3, 7, 43, 1807, ... -/
def sylvester : ℕ → ℕ
  | 0 => 2
  | j + 1 => sylvester j * (sylvester j - 1) + 1

/-- The degree d = s_{n+1} - 1. -/
def degree (n : ℕ) : ℕ := sylvester (n + 1) - 1

/-- The last weight a_{n+1}: (s_n^2 - s_n + 2)/4 for n even and (s_n^2 - 3 s_n + 4)/4 for n odd. -/
def lastWeight (n : ℕ) : ℕ :=
  if Even n then (sylvester n ^ 2 - sylvester n + 2) / 4
  else (sylvester n ^ 2 - 3 * sylvester n + 4) / 4

/-- The weights: a_i = d / s_i for i ≤ n, and a_{n+1} for the remaining index. -/
def weight (n i : ℕ) : ℕ := if i ≤ n then degree n / sylvester i else lastWeight n

/-- The alternating sum B(b_1, ..., b_k) = b_1...b_k - b_1...b_{k-1} + ... + (-1)^k: the sum over
0 ≤ m ≤ k of (-1)^(k-m) times the product of the first m entries. -/
def altB (l : List ℤ) : ℤ :=
  ∑ m ∈ Finset.range (l.length + 1), (-1) ^ (l.length - m) * (l.take m).prod

/-- The alternating sum B(b_1..b_k) - B(b_2..b_k) + ... + (-1)^(k-1) B(b_k) of Lemma 3.1. -/
def altSum (l : List ℤ) : ℤ :=
  ∑ j ∈ Finset.range l.length, (-1) ^ j * altB (l.drop j)

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (∀ i ≤ n, sylvester i ∣ degree n) ∧
      ((4 * lastWeight n : ℤ) =
        if Even n then (sylvester n : ℤ) ^ 2 - sylvester n + 2
        else (sylvester n : ℤ) ^ 2 - 3 * sylvester n + 4) ∧
      Odd (lastWeight n) ∧
      (∀ j ≤ n + 1, ((Finset.range (n + 2)).erase j).gcd (weight n) = 1) ∧
      ((degree n : ℤ) - ∑ i ∈ Finset.range (n + 2), (weight n i : ℤ) = 1 - lastWeight n) ∧
      ((degree n : ℚ) / ∏ i ∈ Finset.range (n + 2), (weight n i : ℚ) =
        1 / ((degree n : ℚ) ^ (n - 1) * lastWeight n)) ∧
      (1 / ((degree n : ℚ) ^ (n - 1) * lastWeight n) < 1 / 2 ^ 2 ^ n)) ∧
    (∀ l : List ℤ, altSum l = altSum l.reverse) := by
  sorry

end OMA.S_arxiv_2308_08034
