import Mathlib

/-!
# A132393: Kurkov's nested-sum formula for unsigned Stirling numbers of the first kind

Source: https://oeis.org/A132393
Credit: @marcusbuffett

`T(n, k)` is the triangle of unsigned Stirling numbers of the first kind (`Nat.stirlingFirst`).

Conjecture (Mikhail Kurkov): `T(n+m+1, m+1) = (n+m)! * (Π_{i=1..m} (n+i)^i) *
Σ_{j1=0..n} Σ_{j2=0..j1} ... Σ_{jm=0..j(m-1)} (-1)^(n m + j1 + ... + jm) *
(Π_{1 ≤ q < p ≤ m} (jq - jp + p - q)^2) *
Π_{t=1..m} (n+t-1)_{jt} / ((n - jt + t)^(m+1) * (jt + m - t)!)`,
where `(x)_k = x (x-1) ... (x-k+1)` is the falling factorial.

Conventions: the nested indices `n ≥ j1 ≥ j2 ≥ ... ≥ jm ≥ 0` are a nonincreasing function
`j : Fin m → Fin (n+1)`, with `j t` standing for `j_(t+1)` (zero-based positions); the formula is
read for `m ≥ 1` and all `n ≥ 0`, and the sum is taken in the rationals.
-/

namespace OMA.S_oeis_a132393

open Finset

/-- The summand for the index chain `j` (zero-based positions `t`, source position `t + 1`). -/
def term {n m : ℕ} (j : Fin m → Fin (n + 1)) : ℚ :=
  (-1 : ℚ) ^ (n * m + ∑ i, (j i).val) *
    (∏ q : Fin m, ∏ p ∈ Ioi q, (((j q).val : ℚ) - (j p).val + p.val - q.val) ^ 2) *
    ∏ t : Fin m,
      ((n + t.val).descFactorial (j t).val : ℚ) /
        (((n - (j t).val + (t.val + 1) : ℕ) : ℚ) ^ (m + 1) *
          ((j t).val + m - (t.val + 1)).factorial)

open Classical in
theorem main : ∀ n m : ℕ, 1 ≤ m →
    (Nat.stirlingFirst (n + m + 1) (m + 1) : ℚ) =
      ((n + m).factorial : ℚ) * (∏ i : Fin m, ((n + (i.val + 1) : ℕ) : ℚ) ^ (i.val + 1)) *
        ∑ j ∈ univ.filter (fun j : Fin m → Fin (n + 1) => Antitone j), term j := by
  sorry

end OMA.S_oeis_a132393
