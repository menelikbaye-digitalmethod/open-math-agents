import Mathlib

/-!
# Is every n-ary semigroup a subalgebra of an algebra derived from a binary semigroup?

Source: https://mathoverflow.net/questions/218964
Credit: @joaonevess

The question (quoted): "Let $(A,f)$ be an $n$-ary semigroup ($n \ge 2$). Then there exists a
($2$-ary) semigroup $(\overline A,*)$ with an inclusion homomorphism $A \hookrightarrow \overline A$
such that the restriction of its $n$-ary derivation to $A$ coincides with $f$, i.e.
$(*_n)|_A = f$. Is this true?" The terms "$n$-ary semigroup" and "derived" are used in the sense
of the paper the question links (W. A. Dudek, Quasigroups and Related Systems 14 (2006)).

The only answer (score 1, by the asker) settles it: yes, the free covering semigroup of
G. Čupona gives such an embedding ("My question at hand [...] is satisfied by the evident
injection").

How the notions are read:
* An `n`-ary operation on `A` is a map `f : (Fin n → A) → A`. It is associative (makes `(A, f)` an
  `n`-ary semigroup) when for every `(2n-1)`-tuple `x_0, …, x_{2n-2}` the value
  `f(x_0, …, x_{i-1}, f(x_i, …, x_{i+n-1}), x_{i+n}, …, x_{2n-2})` does not depend on the position
  `i ∈ {0, …, n-1}` of the inner block (all are equal to the value for `i = 0`); this is the
  `(i,j)`-associativity for all `i, j` of the paper.
* The `n`-ary operation derived from a semigroup `(S, *)` is `(s_1, …, s_n) ↦ s_1 * ⋯ * s_n`.
  An inclusion homomorphism `A ↪ S` is an injective map `ι` with
  `ι (f (x_1, …, x_n)) = ι x_1 * ⋯ * ι x_n` for all `x`; then the derived operation restricted to
  (the image of) `A` is `f`. The product is written as a left fold `((ι x_1 * ι x_2) * ⋯) * ι x_n`
  (the bracketing does not matter in a semigroup).
* `S` lives in the same universe as `A`; `A` may be any type (the empty case is trivially true).

Left out: the asker's suggested proof strategy (via free `n`-ary semigroups), which is a hint and
not a separate claim.
-/

universe u

namespace OMA.S_mo_218964

/-- The `n`-tuple `(x_0, …, x_{i-1}, a, x_{i+n}, …, x_{2n-2})`: `a` put in place of the block
`x_i, …, x_{i+n-1}` of the `(2n-1)`-tuple `x`. -/
def replaceBlock {A : Type u} (n i : ℕ) (x : Fin (2 * n - 1) → A) (a : A) : Fin n → A :=
  fun k => if h1 : (k : ℕ) < i then x ⟨k, by have := k.isLt; omega⟩
    else if (k : ℕ) = i then a
    else x ⟨k + n - 1, by have := k.isLt; omega⟩

/-- The block `(x_i, …, x_{i+n-1})` of the `(2n-1)`-tuple `x`. -/
def block {A : Type u} (n i : ℕ) (x : Fin (2 * n - 1) → A) (hi : i < n) : Fin n → A :=
  fun l => x ⟨i + l, by have := l.isLt; omega⟩

/-- `(A, f)` is an `n`-ary semigroup: the `n`-ary operation `f` is associative, i.e. inserting
the inner block at any position `i < n` gives the same value as at position `0`. -/
def IsNarySemigroup (n : ℕ) {A : Type u} (f : (Fin n → A) → A) : Prop :=
  ∀ (x : Fin (2 * n - 1) → A) (i : ℕ) (hi : i < n),
    f (replaceBlock n i x (f (block n i x hi))) =
      f (replaceBlock n 0 x (f (block n 0 x (Nat.zero_lt_of_lt hi))))

/-- Every `n`-ary semigroup (`n ≥ 2`) embeds, by an injective homomorphism, into the `n`-ary
semigroup derived from a (binary) semigroup. -/
theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (A : Type u) (f : (Fin n → A) → A), IsNarySemigroup n f →
      ∃ (S : Type u) (_ : Semigroup S) (ι : A → S), Function.Injective ι ∧
        ∀ x : Fin n → A,
          ι (f x) = ((List.ofFn x).tail.map ι).foldl (· * ·) (ι (x ⟨0, by omega⟩)) := by
  sorry

end OMA.S_mo_218964
