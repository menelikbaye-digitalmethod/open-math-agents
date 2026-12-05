import Mathlib

/-!
# Commutative quantales with a multiplication distributing over addition

Source: https://mathoverflow.net/questions/96420
Credit: @marcusbuffett

An addition with unit at the bottom of a completely distributive lattice
can preserve arbitrary meets, as in the additive quantale for enriched
continuity spaces. It can also carry commutative unital multiplication
that distributes over addition and preserves arbitrary joins, as
multiplication on the extended nonnegative reals does.
-/

namespace OMA.S_mo_96420

def PositiveInValueQuantale {Q : Type} [CompleteLattice Q] (a : Q) : Prop :=
  ∀ S : Set Q, sInf S = ⊥ → ∃ b ∈ S, b ≤ a

theorem main :
    ∃ (Q : Type) (l : CompletelyDistribLattice Q) (s : CommSemiring Q),
      letI := l
      letI := s
      (0 : Q) = ⊥ ∧ (0 : Q) ≠ 1 ∧
        PositiveInValueQuantale (⊤ : Q) ∧
        (∀ a b : Q, PositiveInValueQuantale a → PositiveInValueQuantale b →
          PositiveInValueQuantale (a ⊓ b)) ∧
        ∀ (a : Q) (S : Set Q),
          a + sInf S = ⨅ b ∈ S, a + b ∧ a * sSup S = ⨆ b ∈ S, a * b := by
  sorry

end OMA.S_mo_96420
