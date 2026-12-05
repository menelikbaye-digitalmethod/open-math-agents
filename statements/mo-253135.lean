import Mathlib

/-! # Partitioning an irreducible orbit into bases

Gjergji Zaimi asks whether the group-indexed orbit of a sufficiently generic
vector in a finite complex irreducible representation can be partitioned into
bases. The author explicitly confirms the multiset interpretation in the
comments. Each group element supplies one index, including when different
elements give the same vector. Every nonzero vector satisfies the conclusion.

Source: https://mathoverflow.net/questions/253135
Formalization: Venkateshwar Reddy Jambula (@Venkat-RJ) with Codex assistance.
-/

namespace OMA.S_mo_253135

/-- The fibers partition all group elements. Each fiber is linearly independent
and spans the representation space, so its indexed vectors form a basis. -/
theorem main :
    ∀ {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (v : V), v ≠ 0 →
    ∃ c : G → Fin (Fintype.card G / Module.finrank ℂ V), ∀ j,
      LinearIndepOn ℂ (fun g => ρ g v) {g | c g = j} ∧
      Submodule.span ℂ ((fun g => ρ g v) '' {g | c g = j}) = ⊤ := by
  sorry

end OMA.S_mo_253135
