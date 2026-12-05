import Mathlib

/-!
# Even dihedral Artin groups as generalised Baumslag–Solitar groups

Source: https://arxiv.org/abs/2410.17129 (Oli Jones, Type VF for outer automorphism groups of
large-type Artin groups, the isomorphism used in the proof of Lemma label
finiteIndexDihedralOut, Section 2)

> We apply the isomorphism, $$\langle a, b \mid (ab)^n = (ba)^n \rangle \cong
> \langle x, t \mid x^n = tx^nt^{-1} \rangle,$$ given by $b \mapsto t$ and $a \mapsto xt^{-1}$.

What is stated: for every `n ≥ 1` the assignment `a ↦ x t⁻¹`, `b ↦ t` extends to a group
isomorphism from `⟨a, b | (ab)ⁿ = (ba)ⁿ⟩` (the even dihedral Artin group `DA_{2n}`) onto
`⟨x, t | xⁿ = t xⁿ t⁻¹⟩`. The paper applies it to the even dihedral Artin groups `DA_{2n}` with
`2n ≥ 4`, i.e. `n ≥ 2`; the statement covers all `n ≥ 1`.

Conventions: both groups are `PresentedGroup`s on the generator type `Fin 2`. In the first one
`a = of 0`, `b = of 1` and the single relator is `(ab)ⁿ ((ba)ⁿ)⁻¹`; in the second one `x = of 0`,
`t = of 1` and the single relator is `xⁿ (t xⁿ t⁻¹)⁻¹`. A relation `u = v` is encoded, as usual, by
the relator `u v⁻¹`.
-/

namespace OMA.S_arxiv_2410_17129

/-- The relator of `⟨a, b | (ab)ⁿ = (ba)ⁿ⟩`, with `a = of 0` and `b = of 1`. -/
def relDA (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {(FreeGroup.of 0 * FreeGroup.of 1) ^ n * ((FreeGroup.of 1 * FreeGroup.of 0) ^ n)⁻¹}

/-- The relator of `⟨x, t | xⁿ = t xⁿ t⁻¹⟩`, with `x = of 0` and `t = of 1`. -/
def relBS (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ n * (FreeGroup.of 1 * FreeGroup.of 0 ^ n * (FreeGroup.of 1)⁻¹)⁻¹}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ e : PresentedGroup (relDA n) ≃* PresentedGroup (relBS n),
        e (PresentedGroup.of 0) = PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹ ∧
        e (PresentedGroup.of 1) = PresentedGroup.of 1 := by
  sorry

end OMA.S_arxiv_2410_17129
