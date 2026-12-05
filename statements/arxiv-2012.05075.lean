import Mathlib

/-!
# arXiv 2012.05075: Quasi-ordinarization transform of a numerical semigroup

Source: https://arxiv.org/abs/2012.05075 (Maria Bras-Amoros, Julio Fernandez-Gonzalez)
Credit: @marcusbuffett

The paper introduces the quasi-ordinarization transform of a numerical semigroup, as an
alternative approach to the (open) conjecture that the number of numerical semigroups of genus
`g` increases with `g`. This file states the paper's results on the transform itself:

* Lemma 1: for a numerical semigroup `Λ` that is neither ordinary nor quasi-ordinary, with
  multiplicity `m` and sub-Frobenius number `f`, the set `Λ ∪ {f} \ {m}` is again a numerical
  semigroup of the same genus.
* Lemma 4: the quasi-ordinarization number of a non-ordinary numerical semigroup of genus `g`
  (the number of transforms needed to reach a quasi-ordinary semigroup) equals the number of
  non-zero non-gaps that are at most `g - 1`.
* Lemma 5: the maximum quasi-ordinarization number of a non-ordinary numerical semigroup of
  genus `g` is `⌊(g - 1) / 2⌋`.

Reading choices:
* A numerical semigroup is a subset of `ℕ` containing `0`, closed under addition, with finite
  complement. Its genus is the number of gaps, its multiplicity the least non-zero element and
  its Frobenius number the largest gap.
* As in the paper, the semigroup is ordinary when `m = g + 1` (that is `{0, g + 1, g + 2, ...}`)
  and quasi-ordinary when `m = g`. The sub-Frobenius number is the Frobenius number of
  `Λ ∪ {F}`, i.e. the second largest gap.
* The transform of an ordinary or quasi-ordinary semigroup is the semigroup itself, as in the
  paper's definition, and the quasi-ordinarization number is the least number of iterations of
  the transform that gives a quasi-ordinary semigroup.
* Lemma 5 is stated as an upper bound for every non-ordinary semigroup of genus `g`, together
  with attainment for every `g ≥ 2` (for `g ≤ 1` every numerical semigroup is ordinary).
-/

namespace OMA.S_arxiv_2012_05075

/-- A numerical semigroup: contains `0`, closed under addition, finite complement. -/
def IsNumericalSemigroup (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ Sᶜ.Finite

/-- The genus: the number of gaps. -/
noncomputable def genus (S : Set ℕ) : ℕ := Sᶜ.ncard

/-- The multiplicity: the least non-zero element. -/
noncomputable def multiplicity (S : Set ℕ) : ℕ := sInf {s | s ∈ S ∧ 0 < s}

/-- The Frobenius number: the largest gap. -/
noncomputable def frobenius (S : Set ℕ) : ℕ := sSup Sᶜ

/-- The sub-Frobenius number: the Frobenius number of `S ∪ {F}`. -/
noncomputable def subFrobenius (S : Set ℕ) : ℕ := frobenius (insert (frobenius S) S)

/-- Ordinary: multiplicity equal to genus plus one. -/
def IsOrdinary (S : Set ℕ) : Prop := multiplicity S = genus S + 1

/-- Quasi-ordinary: multiplicity equal to the genus. -/
def IsQuasiOrdinary (S : Set ℕ) : Prop := multiplicity S = genus S

open Classical in
/-- The quasi-ordinarization transform `S ∪ {f} \ {m}`, and the identity on ordinary and
quasi-ordinary semigroups. -/
noncomputable def quasiOrdinarization (S : Set ℕ) : Set ℕ :=
  if ¬ IsOrdinary S ∧ ¬ IsQuasiOrdinary S then
    insert (subFrobenius S) (S \ {multiplicity S})
  else S

/-- The quasi-ordinarization number: the number of transforms needed to reach a
quasi-ordinary semigroup. -/
noncomputable def quasiOrdinarizationNumber (S : Set ℕ) : ℕ :=
  sInf {k | IsQuasiOrdinary (quasiOrdinarization^[k] S)}

/-- Lemmas 1, 4 and 5 of arXiv 2012.05075. -/
theorem main :
    (∀ S : Set ℕ, IsNumericalSemigroup S → ¬ IsOrdinary S → ¬ IsQuasiOrdinary S →
      IsNumericalSemigroup (insert (subFrobenius S) (S \ {multiplicity S})) ∧
        genus (insert (subFrobenius S) (S \ {multiplicity S})) = genus S) ∧
    (∀ S : Set ℕ, IsNumericalSemigroup S → ¬ IsOrdinary S →
      quasiOrdinarizationNumber S = {s | s ∈ S ∧ 0 < s ∧ s ≤ genus S - 1}.ncard) ∧
    (∀ S : Set ℕ, IsNumericalSemigroup S → ¬ IsOrdinary S →
      quasiOrdinarizationNumber S ≤ (genus S - 1) / 2) ∧
    (∀ g : ℕ, 2 ≤ g → ∃ S : Set ℕ, IsNumericalSemigroup S ∧ ¬ IsOrdinary S ∧ genus S = g ∧
      quasiOrdinarizationNumber S = (g - 1) / 2) := by
  sorry

end OMA.S_arxiv_2012_05075
