import Mathlib

/-!
# A177316: Permutations of four symbols with adjacent differences at most 1.

Source: https://oeis.org/A177316
Name: Number of permutations of `n` copies of `1..4` with all adjacent
differences `<= 1` in absolute value.

Conjecture (Peter Bala, Jan 14 2020):

    a(n) = (1/3) * (A005259(n) + A005259(n-1))
         = Sum_{k = 0..n} binomial(n,k)^2 * binomial(n+k-1,k)^2,

where `A005259` are the Apéry numbers; the displayed sum is the form used as
the target here.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

An arrangement of `n` copies of each of the four symbols is a function
`Fin (4*n) → Fin 4` in which every symbol occurs exactly `n` times, and the
adjacent condition is checked on the corresponding list.  The definition was
simulated independently for `0 <= n <= 3` and reproduces the listed terms
`1, 2, 26, 506`, and the closed form was checked against every listed term
with `0 <= n <= 656`.  The body stays `sorry`; a person reviews the
translation before merging.
-/

noncomputable section

open scoped Classical

namespace OMA.S_oeis_a177316

/-- Whether every symbol occurs exactly `n` times in the list of bits of an
arrangement of `n` copies of `1..4`. -/
def countsOk (n : ℕ) (l : List (Fin 4)) : Prop :=
  l.length = 4 * n ∧ ∀ v : Fin 4, ((Finset.univ : Finset (Fin (4 * n))).filter
    fun i => l.getD i 0 = v).card = n

/-- Consecutive entries differ by at most `1`. -/
def adjOk : List (Fin 4) → Prop
  | a :: b :: rest => Nat.dist a.val b.val ≤ 1 ∧ adjOk (b :: rest)
  | _ => True

/-- `a177316 n`: the number of permutations of `n` copies of `1..4` whose
adjacent differences are at most `1` in absolute value. -/
def a177316 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (4 * n) → Fin 4)).filter
    fun s => countsOk n ((List.finRange (4 * n)).map s) ∧
      adjOk ((List.finRange (4 * n)).map s)).card

theorem main :
    ∀ n : ℕ,
      a177316 n = ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k) ^ 2 * (Nat.choose (n + k - 1) k) ^ 2 := by
  sorry

end OMA.S_oeis_a177316
