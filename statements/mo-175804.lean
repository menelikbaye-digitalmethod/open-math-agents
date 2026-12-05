import Mathlib

/-!
# Symmetric extensions of a quartic under projection

Source: https://mathoverflow.net/questions/175804
Credit: @edjez

The nine real indeterminates are the four differences, the four sums, and R.
The desired projection is a nonzero multiple of the displayed quartic.
The final conjunct describes all minimizers. Its free term K can contain
only monomials involving at least three distinct difference variables.
-/

namespace OMA.S_mo_175804

open MvPolynomial

abbrev Var := Fin 4 ⊕ Option (Fin 4)
abbrev Poly := MvPolynomial Var ℝ

noncomputable def D (i : Fin 4) : Poly := X (.inl i)
noncomputable def S (i : Fin 4) : Poly := X (.inr (some i))
noncomputable def R : Poly := X (.inr none)
noncomputable def cTerm : Poly := R - ∑ i, S i
noncomputable def bTerm (i : Fin 4) : Poly := R + (∑ j, S j) - 2 * S i
noncomputable def aTerm (i j : Fin 4) : Poly := cTerm + 2 * S i + 2 * S j

/-- Relabeling the source quartic to the ordered active pair (i,j). -/
noncomputable def pairQuartic (i j : Fin 4) : Poly :=
  (D i ^ 2 - aTerm i j * bTerm j) * (D i ^ 2 - cTerm * bTerm i) +
  (D j ^ 2 - cTerm * bTerm j) * (D j ^ 2 - aTerm i j * bTerm i) +
  2 * D i ^ 2 * D j ^ 2 - aTerm i j * bTerm j * cTerm * bTerm i

def permVar (σ : Equiv.Perm (Fin 4)) : Var → Var :=
  Sum.map σ (Option.map σ)

def Invariant (p : Poly) : Prop := ∀ σ, rename (permVar σ) p = p

/-- Set the last two difference variables to zero. The image is the
seven-variable polynomial, viewed in the same ambient ring. -/
noncomputable def project : Poly →ₐ[ℝ] Poly :=
  aeval (fun v => match v with
    | .inl i => if i.val < 2 then X (.inl i) else 0
    | .inr j => X (.inr j))

def Admissible (n : ℕ) (p : Poly) : Prop :=
  p.IsHomogeneous n ∧ Invariant p ∧ project p ≠ 0 ∧ pairQuartic 0 1 ∣ project p

/-- Sum over ordered distinct pairs. Each unordered pair occurs twice. -/
noncomputable def particular : Poly :=
  C (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
    if i = j then 0 else D i * D j * pairQuartic i j

def ThreeIndexTerms (k : Poly) : Prop :=
  ∀ m ∈ k.support, 3 ≤ (Finset.univ.filter fun i : Fin 4 => 0 < m (.inl i)).card

theorem main :
    IsLeast {n : ℕ | ∃ p, Admissible n p} 6 ∧
    ∀ p : Poly, Admissible 6 p ↔
      ∃ (a : ℝ) (k : Poly), a ≠ 0 ∧ k.IsHomogeneous 6 ∧ Invariant k ∧
        ThreeIndexTerms k ∧ p = C a * particular + k := by
  sorry

end OMA.S_mo_175804
