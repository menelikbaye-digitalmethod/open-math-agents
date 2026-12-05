import Mathlib

/-!
# mo-512655: the support of a cyclic trace of 2×2 sign matrices spans a hyperplane

Source: https://mathoverflow.net/questions/512655
Credit: @marcusbuffett

Fix an odd integer `n` and a nonzero `b ∈ Z_2^n`; all indices are mod `n`. For
`a ∈ Z_2^n` and each `k`, the bits `g_k = a_(k-1)` and `h_k = a_k + a_(k-2) + b_k` determine the
`2 × 2` matrix `A_k(a)` with entries `A_k[s,t] = (-1)^(h_k s + g_k s t)` for `s, t ∈ {0,1}`.
Let `W_b(a) = Tr(A_0(a) A_1(a) ⋯ A_(n-1)(a)) ∈ Z` and `Supp(b) = {a : W_b(a) ≠ 0}`.

Question: for every odd `n` and every nonzero `b`, does the affine hull of `Supp(b)` have
dimension at least `n - 1`?

Here `n = 2m + 1`, words are functions `ZMod n → ZMod 2`, the matrices are indexed by
`ZMod 2`, and the product is taken in the order `k = 0, 1, ..., n - 1`. The affine hull is
`affineSpan (ZMod 2) (Supp b)`, whose dimension is the rank of its direction. The statement
asserts the answer "yes".
-/

namespace OMA.S_mo_512655

/-- Binary words of length `n`, indexed cyclically. -/
abbrev Word (n : ℕ) := ZMod n → ZMod 2

/-- Integer signs of binary exponents. -/
def sign (z : ZMod 2) : ℤ := (-1) ^ z.val

/-- The matrix `A_k(a)`: entry `(s, t)` is `(-1)^(h_k s + g_k s t)`. -/
def sourceMatrix {n : ℕ} (b a : Word n) (k : ZMod n) :
    Matrix (ZMod 2) (ZMod 2) ℤ :=
  fun s t => sign ((a k + a (k - 2) + b k) * s + a (k - 1) * s * t)

/-- `W_b(a)`: the trace of the ordered product `A_0(a) A_1(a) ⋯ A_(n-1)(a)`. -/
def sourceTrace {n : ℕ} (b a : Word n) : ℤ :=
  Matrix.trace (List.ofFn (fun k : Fin n => sourceMatrix b a (k.val : ZMod n))).prod

/-- `Supp(b)`. -/
def traceSupport {n : ℕ} (b : Word n) : Set (Word n) :=
  {a | sourceTrace b a ≠ 0}

theorem main :
    ∀ m : ℕ, ∀ b : Word (2 * m + 1), b ≠ 0 →
      2 * m ≤ Module.finrank (ZMod 2)
        (affineSpan (ZMod 2) (traceSupport b)).direction := by
  sorry

end OMA.S_mo_512655
