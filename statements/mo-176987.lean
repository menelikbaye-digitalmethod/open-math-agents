import Mathlib

/-!
# Entropy of a random partial circulant matrix-vector product

Source: https://mathoverflow.net/questions/176987 (A conjecture about the entropy of matrix
vector products), asked 17 November 2014.

A random `m` by `n` partial circulant matrix `M` with entries `0/1`, times a random `0/1` vector
`v`, gives `N = M v`. The question computes the Shannon entropy (base 2) of the discrete random
variables involved, notes `H(M) = H(v) = n` because a circulant matrix is determined by its first
row, and conjectures:

  For all sufficiently large `n`, if `m = ⌊10 n / ln n⌋` then `H(N) ≥ n / 10`.

(The constant `10` is described in the question as arbitrary, but large; no answer on the page
settles the conjecture.)

Modelling choices:

* A partial circulant matrix is determined by its first row `r`, row `i` being `r` shifted
  cyclically by `i` places. As in the question, the entries are `0/1`, i.e. the bits of `r` and of
  `v` are read as integers, so both are modelled as functions `Fin n → Bool`, uniformly
  distributed and independent, which is the sample space of size `2 ^ (2 * n)` used there.
* Multiplication is over the reals; with `0/1` entries every entry of `N` is an integer, so `N` is
  modelled as taking values in `Fin m → ℤ`. This does not change the distribution or its entropy.
* `H` is the base 2 Shannon entropy of the pushforward distribution, i.e.
  `-∑ p log₂ p` over the values taken, with the term of a value of probability `0` omitted; every
  value in the image has positive probability, so summing over the image is faithful.
* `⌊10 n / ln n⌋` is natural logarithm, as in the question; `⌊ ⌋₊` is the floor as a natural
  number. For `n ≥ 2` the hypothesis `m < n` of the question, and the nonvanishing of the
  logarithm, are automatic at the sizes covered by the existential quantifier over `N`.
-/

namespace OMA.S_mo_176987

open Finset
open scoped BigOperators

/-- The integer value `0` or `1` of a bit. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- Column `j` of row `k` of the circulant matrix with first row `r`: the entry of `r` at the
position `k` places before `j`, cyclically. -/
def shiftIdx (n : ℕ) (hn : 0 < n) (k : ℕ) (j : Fin n) : Fin n :=
  ⟨(j.val + n - k % n) % n, Nat.mod_lt _ hn⟩

/-- `circ n m r v` is the `m` by `n` partial circulant matrix with first row `r`, applied to the
vector `v`; the sums are the real ones, written over the integers because all entries are `0` or
`1`. -/
def circ (n m : ℕ) (hn : 0 < n) (r v : Fin n → ℤ) : Fin m → ℤ :=
  fun i => univ.sum fun j : Fin n => r (shiftIdx n hn i.val j) * v j

/-- The number of outcomes on which the finite random variable `X` takes the value `a`. -/
def fibre {Ω α : Type*} [Fintype Ω] [DecidableEq α] (X : Ω → α) (a : α) : ℕ :=
  (univ.filter fun ω => X ω = a).card

/-- The base 2 Shannon entropy of the finite random variable `X` on a finite sample space with
the uniform distribution: `-∑ p log₂ p` over the values `X` takes. -/
noncomputable def entropy {Ω α : Type*} [Fintype Ω] [DecidableEq α] (X : Ω → α) : ℝ :=
  -(univ.image X).sum fun a =>
      ((fibre X a : ℝ) / (Fintype.card Ω : ℝ)) *
        (Real.log ((fibre X a : ℝ) / (Fintype.card Ω : ℝ)) / Real.log 2)

/-- The conjecture of the question: for all sufficiently large `n`, the entropy of `N = M v` is at
least `n / 10` when `m = ⌊10 n / ln n⌋`. -/
theorem main :
    ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n),
      (n : ℝ) / 10 ≤
        entropy (fun p : (Fin n → Bool) × (Fin n → Bool) =>
          circ n ⌊(10 : ℝ) * n / Real.log n⌋₊ (by omega)
            (fun j => bit (p.1 j)) (fun j => bit (p.2 j))) := by
  sorry

end OMA.S_mo_176987
