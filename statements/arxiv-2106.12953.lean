import Mathlib

namespace OMA.S_arxiv_2106_12953

private noncomputable def poch (a q : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (1 - a * q ^ j)

/-- The values in Theorems 1–5, in the order of formulas (3)–(6).
At an odd primitive n-th root the numerator forces each series to terminate.
For the two sixth-order functions evaluated at -q the last possible
nonzero term is at k = n - 1. For the others it is at k = (n - 1) / 2. -/
private noncomputable def originalValues (n : ℕ) (q : ℂ) : List ℂ :=
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  [
    ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * poch q (q ^ 2) k / poch (-q) q (2*k),
    ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ ((k + 1) ^ 2) * poch q (q ^ 2) k /
      poch (-q) q (2*k + 1),
    ∑ k ∈ short, (-q) ^ k * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ long, (-q) ^ ((k + 1).choose 2) * poch q (-q) k /
      poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ long, (-q) ^ ((k + 2).choose 2) * poch q (-q) k /
      poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, (-q) ^ (k ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ (k * (k + 2)) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ (k ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 4)) (q ^ 4) k,
    ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 4) k,
    ∑ k ∈ short, (-q) ^ (k ^ 2) * poch q (q ^ 2) k,
    ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * poch q (q ^ 2) k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * q ^ (k ^ 2) * poch q (q ^ 2) k /
      (poch (-(q ^ 2)) (q ^ 2) k) ^ 2
  ]

/-- The primed functions in Corollaries 1–3, with their indicated signs
in the arguments. The k = 0 term of μ' is written separately in the paper. -/
private noncomputable def primedValues (n : ℕ) (q : ℂ) : List ℂ :=
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  [
    ∑ k ∈ short, q ^ k * poch q (q ^ 2) k / poch (-q) q (2*k),
    ∑ k ∈ short, q ^ (-((k - 1).choose 2 : ℤ)) * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ long, (-1 : ℂ) ^ k * poch q q k / poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, q ^ k * poch q (q ^ 2) k / poch (-q) q (2*k + 1),
    ∑ k ∈ short, q ^ (-(k.choose 2 : ℤ)) * poch q (q ^ 2) k / poch (-q) q k,
    ∑ k ∈ long, (-1 : ℂ) ^ k * q ^ (k + 1) * poch q q k / poch (-q) (q ^ 2) (k + 1),
    ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k + 1)) * poch q (q ^ 2) k /
      poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k - 1)) * poch q (q ^ 2) k /
      poch (-(q ^ 2)) (q ^ 2) k,
    ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (2*k*(k + 1)) * poch q (q ^ 2) k /
      poch (-(q ^ 4)) (q ^ 4) k,
    ∑ k ∈ short, (-1 : ℂ) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1) * poch q (q ^ 2) k /
      poch (-(q ^ 2)) (q ^ 4) k
  ]

/-- Conjecture 1 of https://arxiv.org/abs/2106.12953.
Every function occurring in Theorems 1–5 and Corollaries 1–3
is nonzero at every primitive root of odd positive order. -/
theorem main :
    ∀ n : ℕ, Odd n → ∀ q : ℂ, IsPrimitiveRoot q n →
      ∀ z ∈ originalValues n q ++ primedValues n q, z ≠ 0 := by
  sorry

end OMA.S_arxiv_2106_12953
