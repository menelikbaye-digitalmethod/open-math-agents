import Mathlib
/-! # Normal Subgroups of $UT_n(q)$
Source: https://mathoverflow.net/questions/216370 -/
namespace OMA.S_mo_216370
/-- A normal-subgroup interval of the unitriangular group is the subspace lattice of its first superdiagonal over the prime field. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [CharP F p] [Algebra (ZMod p) F] (n : ℕ), 0 < n →
    ∃ U : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) F),
      (∀ A : Matrix.GeneralLinearGroup (Fin (n + 1)) F, A ∈ U ↔
        (∀ i j : Fin (n + 1), j < i → A.val i j = 0) ∧
        (∀ i : Fin (n + 1), A.val i i = 1)) ∧
      ∃ f : U →* Multiplicative (Fin n → F),
        (∀ (A : U) (i : Fin n), (f A).toAdd i = A.val.val i.castSucc i.succ) ∧
        Function.Surjective f ∧
        ∃ e : Set.Ici f.ker ≃o Submodule (ZMod p) (Fin n → F),
          (∀ H : Set.Ici f.ker, H.val.Normal) ∧
          (∀ (H : Set.Ici f.ker) (A : U), A ∈ H.val ↔ (f A).toAdd ∈ e H) := by
  sorry
end OMA.S_mo_216370
