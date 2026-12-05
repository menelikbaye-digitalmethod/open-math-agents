import Mathlib

/-!
# Extending homomorphisms between ordered abelian groups

Source: https://mathoverflow.net/questions/244982
Credit: @lucataco

The question: let `Ω` be a linearly ordered set and let `Λ_Ω` be the ordered abelian group of
those `(λ_ω) ∈ ℝ^Ω` with well-ordered support, ordered by the first entry where two elements
differ (a Hahn group). For `λ, λ' ∈ Λ_Ω` with `λ' > 0`, write `λ ≪ λ'` if `λ = 0` or the first
non-zero entry of `λ'` precedes that of `λ`. Let `Λ₀` be a subgroup of `Λ_Ω` and
`ζ : Λ₀ → Λ_Ω` a (not necessarily order-preserving) homomorphism for which `ζ(λ) ≪ λ` for all
positive `λ ∈ Λ₀`. Can `ζ` be extended to a homomorphism `Λ_Ω → Λ_Ω` that also satisfies
`ζ(λ) ≪ λ` for all positive `λ ∈ Λ_Ω`?

Status on the page: there is one answer (answer 247446, by user97187). It says that the answerer
does not see why such an extension should exist in this generality and gives a heuristic
discussion of a related question; it neither proves nor refutes the claim, and it is not
accepted. So the question is not settled on the page. The argument submitted with this statement
is ours, and it gives the answer yes.

What `main` states: the affirmative answer, in full generality (every linearly ordered `Ω`, every
subgroup `Λ₀`, every homomorphism `ζ` as above).

Conventions and encoding.
* `Λ_Ω` is Mathlib's `HahnSeries Ω ℝ`: the functions `Ω → ℝ` (`coeff`) whose support is
  partially well-ordered, which for a linear order `Ω` is the same as well-ordered. Its addition
  is entrywise.
* `IsFirst l ω`: `ω` is the position of the first non-zero entry of `l`.
* `Pos l`: `l > 0` in the order of the question, that is, the first non-zero entry of `l` is
  positive (compare `l` with `0` at the first entry where they differ).
* `Ll l l'` is `l ≪ l'`, word for word as in the question. It is only used with `l'` positive.
* A subgroup is an `AddSubgroup`, a homomorphism is an additive homomorphism `→+`, and `ζ'`
  extends `ζ` when the two agree on `Λ₀`.
* `Ω` ranges over `Type` (universe 0).

Nothing of the question is left out; the other question mentioned in its last line is not
part of it.
-/

namespace OMA.S_mo_244982

/-- `ω` is the position of the first non-zero entry of `l`. -/
def IsFirst {Ω : Type} [LinearOrder Ω] (l : HahnSeries Ω ℝ) (ω : Ω) : Prop :=
  l.coeff ω ≠ 0 ∧ ∀ ω' < ω, l.coeff ω' = 0

/-- `l > 0` in the Hahn group: the first non-zero entry of `l` is positive. -/
def Pos {Ω : Type} [LinearOrder Ω] (l : HahnSeries Ω ℝ) : Prop :=
  ∃ ω, IsFirst l ω ∧ 0 < l.coeff ω

/-- `l ≪ l'`: `l = 0`, or the first non-zero entry of `l'` precedes that of `l`. -/
def Ll {Ω : Type} [LinearOrder Ω] (l l' : HahnSeries Ω ℝ) : Prop :=
  l = 0 ∨ ∃ ω ω', IsFirst l ω ∧ IsFirst l' ω' ∧ ω' < ω

theorem main :
    ∀ (Ω : Type) [LinearOrder Ω] (Λ₀ : AddSubgroup (HahnSeries Ω ℝ))
      (ζ : Λ₀ →+ HahnSeries Ω ℝ),
      (∀ l : Λ₀, Pos (l : HahnSeries Ω ℝ) → Ll (ζ l) (l : HahnSeries Ω ℝ)) →
        ∃ ζ' : HahnSeries Ω ℝ →+ HahnSeries Ω ℝ,
          (∀ l : Λ₀, ζ' (l : HahnSeries Ω ℝ) = ζ l) ∧
            ∀ l : HahnSeries Ω ℝ, Pos l → Ll (ζ' l) l := by
  sorry

end OMA.S_mo_244982
