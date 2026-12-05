import Mathlib

/-!
# Homotopicity of a to a ⊗ 1 and a to 1 ⊗ a as morphisms from A to A ⊗ A

Source: https://mathoverflow.net/questions/339067
Credit: @xor2k

The question (MathOverflow 339067) reads:
  Let A be a C* algebra. We equip A ⊗ A with the spatial norm.
  Assume that two morphisms a ↦ a ⊗ 1 and a ↦ 1 ⊗ a are homotopic morphisms, i.e, there is a
  curve α_t of morphisms which connect them.
  Does this imply that A has no nontrivial idempotent? does this imply that the spectrum of every
  element is a path connected subset of ℂ?
  [...]
  Does the matrix algebra satisfy this homotopic property?

What is stated: the last question, for every matrix algebra M_n(ℂ), with the answer yes: the
two maps a ↦ a ⊗ 1 and a ↦ 1 ⊗ a from M_n(ℂ) to M_n(ℂ) ⊗ M_n(ℂ) are homotopic through
*-homomorphisms. Since M_2(ℂ) has the nontrivial idempotent diag(1, 0), whose spectrum {0, 1} is
not path connected, this answers the first two questions in the negative as well; those general
questions about all C*-algebras are not stated, because Mathlib has no spatial tensor product of
C*-algebras. The question whether homotopy depends on the chosen C*-norm is not stated either
(for matrix algebras there is only one).

Conventions and reading choices:
* M_n(ℂ) ⊗ M_n(ℂ) is identified with the matrices indexed by `Fin n × Fin n`, a ⊗ b being the
  Kronecker product `a ⊗ₖ b`; for finite-dimensional algebras the algebraic tensor product is
  already complete and carries a unique C*-norm, so the spatial norm plays no role.
* Morphisms are *-algebra homomorphisms over ℂ (`StarAlgHom`); unital ones are allowed and in
  fact obtained, which only strengthens the statement.
* A curve of morphisms connecting the two maps is a family α t, t real, of *-homomorphisms with
  α 0 a = a ⊗ 1 and α 1 a = 1 ⊗ a, such that t ↦ α t a is continuous for every a (the usual
  point-norm homotopy; a homotopy on [0, 1] extends to all real t by constants, so asking for
  continuity on all of ℝ is equivalent). On the finite-dimensional space of linear maps from
  M_n(ℂ), point-norm continuity is the same as norm continuity, and all norms on matrices give
  the same topology (Mathlib's product topology on matrices).
-/

open scoped Kronecker

namespace OMA.S_mo_339067

/-- For every `n`, the maps `a ↦ a ⊗ 1` and `a ↦ 1 ⊗ a` from `M_n(ℂ)` to `M_n(ℂ) ⊗ M_n(ℂ)` are
homotopic through *-homomorphisms. -/
theorem main : ∀ n : ℕ,
    ∃ α : ℝ → (Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ),
      (∀ a, Continuous fun t => α t a) ∧
      (∀ a, α 0 a = a ⊗ₖ 1) ∧ (∀ a, α 1 a = 1 ⊗ₖ a) := by
  sorry

end OMA.S_mo_339067
