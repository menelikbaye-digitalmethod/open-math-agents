import Mathlib

/-!
# Certain type of regular languages

Source: https://mathoverflow.net/questions/91066
Credit: @yhay81

The question defines a class of languages over the alphabet `{a, b}`: choose `n ≥ 0` new letters
`x₁, ..., xₙ` and words `wᵢ` over `{a, b}`, let `φ` be the monoid homomorphism that fixes `a` and
`b` and sends `xᵢ` to `wᵢ`, choose a finite set `F` of words over `{a, b, x₁, ..., xₙ}`, let
`K` be the set of words over `{a, b, x₁, ..., xₙ}` that contain no element of `F` as a factor
(the complement of `Σ* F Σ*`), and let `L = φ(K)`. It asks for a characterisation of these
languages, and states that `b a⁺ b` cannot be obtained this way.

Stated here: that last claim. Words are lists, the new letters are indexed by `Fin n`, a factor
of a word is a contiguous infix (`<:+:`), and `b a⁺ b` is the set of words `b aᵐ b` with `m ≥ 1`.

Not stated here: the request for a characterisation or a name of this class of languages, and the
property of these languages that the asker describes in a later comment.
-/

namespace OMA.S_mo_91066

/-- The two letters `a` and `b`. -/
inductive AB
  | a
  | b
  deriving DecidableEq

/-- The homomorphism `φ` that fixes `a` and `b` and sends the new letter `xᵢ` to the word `w i`. -/
def phi {n : ℕ} (w : Fin n → List AB) (u : List (AB ⊕ Fin n)) : List AB :=
  u.flatMap (Sum.elim (fun c => [c]) w)

/-- The language `b a⁺ b`. -/
def baPlusB : Set (List AB) :=
  {u | ∃ m : ℕ, 1 ≤ m ∧ u = AB.b :: (List.replicate m AB.a ++ [AB.b])}

/-- No choice of `n`, of the words `wᵢ` and of the finite set `F` of forbidden factors gives
`φ(K) = b a⁺ b`. -/
theorem main :
    ∀ (n : ℕ) (w : Fin n → List AB) (F : Finset (List (AB ⊕ Fin n))),
      phi w '' {u | ∀ f ∈ F, ¬ f <:+: u} ≠ baPlusB := by
  sorry

end OMA.S_mo_91066
