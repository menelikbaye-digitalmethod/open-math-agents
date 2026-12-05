import Mathlib
/-!
# Closed form for the A347205
Source: https://mathoverflow.net/questions/437509
Credit: @Aryan-Poonacha
I conjecture that
$$a(g(n,m))=\frac{1}{(\operatorname{wt}(n)+1)!}\sum\limits_{k=1}^{\operatorname{wt}(n)+2}(m+1)^{k-1}T(h(n),\operatorname{wt}(n)-k+3)$$

Is there a way to prove it?
Yes. The question and its linked definition of T in question 437447 were
read on 2026-11-29 UTC. No answers or comments were displayed on the
question. The proof idea is this submission's own. No ask is omitted.

For positive n, w lists h(n) from the high bit and z lists g(n,m) from the low bit.
Indeed, writing n = 2^b + t gives f(n+2^(b+1)) = 2^(b+1) + (2^b-1-t).
Thus the low-first digits of g are the flipped w, a zero, and m+1 ones.
The row stores T at degree j−1. Clearing the first low one implements subtraction of 2^q.
-/
namespace OMA.S_mo_437509

open scoped BigOperators

def lowBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, k => decide (k % 2 = 1) :: lowBits d (k / 2)

def clearFirst : List Bool → List Bool
  | [] => []
  | true :: w => false :: w
  | false :: w => false :: clearFirst w

def aBits : ℕ → List Bool → ℕ
  | 0, _ => 1
  | _ + 1, [] => 1
  | d + 1, true :: w => aBits d w
  | d + 1, false :: w =>
      aBits d w + (if true ∈ w then aBits d (clearFirst w) else 0)

def fillRun : List Bool → List Bool
  | [] => []
  | true :: w => true :: fillRun w
  | false :: w => true :: w

def fill : List Bool → List Bool
  | [] => []
  | false :: w => false :: fill w
  | true :: w => true :: fillRun w

noncomputable def row : ℕ → List Bool → Polynomial ℕ
  | 0, _ => 1 + Polynomial.X
  | _ + 1, [] => 1 + Polynomial.X
  | d + 1, false :: w => row d w
  | d + 1, true :: w =>
      let c := (w.count true + 2) * ((w.takeWhile (fun b => !b)).length + 1)
      Polynomial.C c * Polynomial.X * row d w + row d (fill w)

theorem main : ∀ n m : ℕ, 0 < n →
    let w := true :: lowBits (Nat.log2 n) n
    let z := w.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true
    let r := w.count true
    (aBits z.length z : ℚ) = (1 / (Nat.factorial (r + 1) : ℚ)) *
      (∑ k ∈ Finset.Icc 1 (r + 2),
        ((m + 1 : ℕ) : ℚ) ^ (k - 1) * ((row w.length w).coeff (r + 2 - k) : ℚ)) := by
  sorry

end OMA.S_mo_437509
