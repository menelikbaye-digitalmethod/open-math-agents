import Mathlib

/-!
# An input set containing a diagonal admits outputs with several minsets

Source: https://arxiv.org/abs/2208.02726, the Theorem labelled `diagonal` (Elena S. Dimitrova,
Cameron H. Fredrickson, Nicholas A. Rondoni, Brandilyn Stigler and Alan Veliz-Cuba, "Algebraic
Experimental Design: Theory and Computation").

The paper's setting: an input set `V ⊆ F_pⁿ` and an output assignment `T` on `V`. A set of
variables `α` is disposable when some `f : F_pⁿ → F_p` fitting the data (`f v = T v` for
`v ∈ V`) depends only on the variables not in `α`; a minset is the complement of a maximal
disposable set, i.e. an inclusion-minimal set `S` of variables such that some fitting `f`
depends only on the variables in `S`. Two points form a diagonal if they differ in at least
two coordinates, and `V` contains a diagonal if some `p ∈ V` forms a diagonal with every
other point of `V`. The theorem: if `V` contains a diagonal, then there is an output
assignment with more than one minset.

Conventions: `F_p` is `ZMod p` for a prime `p`; variables are `Fin n`; outputs are a function
`T : (Fin n → ZMod p) → ZMod p` (only its values on `V` matter); "`f` depends only on `S`" is
that `f x = f y` whenever `x` and `y` agree on `S` (over a finite field every function is a
polynomial, so this matches the paper's polynomial models). We add the hypothesis that `V` has
at least two points: for a one-point `V` the hypothesis "contains a diagonal" holds vacuously,
but the only minset is the empty set, and the paper's proof starts from a second point.

Credit: @yhay81

Not stated: the paper's other conditions for a unique minset (via the ideal of non-disposable
sets and unique Gröbner bases) and its computational experiments.
-/

namespace OMA.S_arxiv_2208_02726

/-- Some function agreeing with `T` on `V` depends only on the variables in `S`. -/
def Fits {p n : ℕ} (V : Finset (Fin n → ZMod p)) (T : (Fin n → ZMod p) → ZMod p)
    (S : Finset (Fin n)) : Prop :=
  ∃ f : (Fin n → ZMod p) → ZMod p,
    (∀ x y : Fin n → ZMod p, (∀ i ∈ S, x i = y i) → f x = f y) ∧ ∀ v ∈ V, f v = T v

/-- `S` is a minset of the data `(V, T)`. -/
def IsMinset {p n : ℕ} (V : Finset (Fin n → ZMod p)) (T : (Fin n → ZMod p) → ZMod p)
    (S : Finset (Fin n)) : Prop :=
  Fits V T S ∧ ∀ S' : Finset (Fin n), S' ⊂ S → ¬ Fits V T S'

/-- Some point of `V` differs from every other point of `V` in at least two coordinates. -/
def ContainsDiagonal {p n : ℕ} (V : Finset (Fin n → ZMod p)) : Prop :=
  ∃ a ∈ V, ∀ b ∈ V, b ≠ a → 2 ≤ (Finset.univ.filter (fun i => a i ≠ b i)).card

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (V : Finset (Fin n → ZMod p)),
    2 ≤ V.card → ContainsDiagonal V →
      ∃ T : (Fin n → ZMod p) → ZMod p, ∃ S₁ S₂ : Finset (Fin n),
        S₁ ≠ S₂ ∧ IsMinset V T S₁ ∧ IsMinset V T S₂ := by
  sorry

end OMA.S_arxiv_2208_02726
