import Mathlib

/-!
# MathOverflow 312427

Source: https://mathoverflow.net/questions/312427

Let `X_{n,t}` be the class of finite-dimensional algebras of global
dimension `n` with `t` simple modules, and let `r_{n,t}` be the
maximum of `∑ pd(Sᵢ)` over that class. The post proves
`r_{n,t} ≤ nt - 1`, identifies `r_{1,t}` and `r_{2,t}`, and asks
whether `r_{n,t} = nt - 1` in general. There are no answers or
comments. Only this existence form of the open equality is
formalized (the minimum `s_{n,t}` is not).
-/

open CategoryTheory

namespace OMA.S_mo_312427

universe u

/-- The left global dimension of a ring, as the supremum of the
projective dimensions of its left modules. -/
noncomputable def globalDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} A), projectiveDimension M

/-- Does there exist a finite-dimensional algebra of global dimension
`n` with exactly `t` simple modules (up to isomorphism) whose
projective dimensions sum to `nt - 1`? -/
theorem main :
    ∀ (n t : ℕ), 1 ≤ n → 2 ≤ t →
      ∃ (k A : Type u) (_ : Field k) (_ : Ring A) (_ : Algebra k A)
        (_ : Module.Finite k A),
        globalDimension A = n ∧
          ∃ (S : Fin t → ModuleCat.{u} A),
            (∀ i, Simple (S i)) ∧
              (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
                (∀ (M : ModuleCat.{u} A), Simple M → ∃ i, Nonempty (M ≅ S i)) ∧
                  ∃ (p : Fin t → ℕ),
                    (∀ i, projectiveDimension (S i) = p i) ∧
                      ∑ i, p i = n * t - 1 := by
  sorry

end OMA.S_mo_312427
