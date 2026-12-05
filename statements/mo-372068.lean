import Mathlib

/-!
# Finite simple groups and negative Frobenius-Schur indicator: the case `PSL(2, q)`

Source: https://mathoverflow.net/questions/372068
Credit: @lightsmite

MathOverflow question (September 2020): for a finite group `G` and an irreducible complex
representation `π`, the Frobenius-Schur indicator is `ν₂(π) = (1/|G|) ∑_{g ∈ G} χ_π(g²)`, and
`ν₂(π) ∈ {-1, 0, 1}`. "I am specifically interested in the groups `PSL(2, q)` for which I checked by
GAP that for `q < 500`, there is no irreducible complex representation `π` with `ν₂(π) = -1` [...]
So I expect that it is true for all `q`. Is there a proof using the character table [...] of
`PSL(2, q)`?"

`main` states the expected answer: for every prime power `q = pⁿ` (`n ≥ 1`), no irreducible
finite-dimensional complex representation of `PSL(2, q)` has Frobenius-Schur indicator `-1`.
(The general questions of the post, which finite simple groups have such a representation, are not
formalized.)

Formalization notes:
* `q = pⁿ` with `p` prime and `n ≥ 1` (the post's GAP loop runs over `q ∈ [2..500]`, i.e. over the
  prime powers there; `PSL(2, q)` is only defined for prime powers), and `𝔽_q = GaloisField p n`.
* `PSL(2, q)` is `SL(2, 𝔽_q)` modulo its center (the scalar matrices `±1`), as in GAP.
  For `q = 2, 3` this group is not simple (it is `S₃`, resp. `A₄`); the source's claim and GAP check
  include all `q`, so these are kept.
* An irreducible complex representation is a `Representation ℂ G V` on a finite-dimensional complex
  vector space `V` with `Representation.IsIrreducible` (nonzero, no proper nonzero
  subrepresentation); `χ_π = ρ.character` is the trace. The sum over the finite group is a `finsum`
  and `|G| = Nat.card G`.
* Small cases, by the known character tables: `PSL(2,2) ≅ S₃` and `PSL(2,5) ≅ A₅` have only real
  characters of indicator `1`; `PSL(2,3) ≅ A₄` has two non-real linear characters (indicator `0`)
  and real characters of degree 1 and 3 (indicator `1`). So no counterexample there, matching the
  source's computation.
-/

namespace OMA.S_mo_372068

/-- `PSL(2, q)` for `q = pⁿ`: the special linear group `SL(2, 𝔽_q)` modulo its center. -/
abbrev PSL2 (p : ℕ) [Fact p.Prime] (n : ℕ) : Type :=
  Matrix.SpecialLinearGroup (Fin 2) (GaloisField p n) ⧸
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p n))

/-- The Frobenius-Schur indicator `ν₂(ρ) = (1/|G|) ∑_{g ∈ G} χ_ρ(g²)`. -/
noncomputable def fsIndicator {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, ρ.character (g ^ 2)

/-- For every prime power `q = pⁿ`, no irreducible finite-dimensional complex representation of
`PSL(2, q)` has Frobenius-Schur indicator `-1`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (PSL2 p n) V), ρ.IsIrreducible → fsIndicator ρ ≠ -1 := by
  sorry

end OMA.S_mo_372068
