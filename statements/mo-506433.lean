import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Absolute profinite rigidity among countable residually finite groups

Sources: https://mathoverflow.net/questions/506433 and
https://www.math.lviv.ua/szkocka/viewpage.php?vol=3&page=180
(Lviv Scottish Book, Volume 3, p. 180, H. Souza and J. Wykowski).
Credit: @OriRune
-/

namespace OMA.S_mo_506433

open CategoryTheory ProfiniteGrp.ProfiniteCompletion

/-- The positive answer to the existence question. Completion isomorphisms are in the
category of profinite groups, while the conclusion uses abstract group isomorphisms. -/
theorem main :
    ∃ (Γ : Type) (_ : Group Γ), Countable Γ ∧ Infinite Γ ∧
      (∀ (g : Γ) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) ∧
      Group.ResiduallyFinite Γ ∧
      ∀ (Δ : Type) (_ : Group Δ), Countable Δ → Group.ResiduallyFinite Δ →
        Nonempty (completion (GrpCat.of Γ) ≅ completion (GrpCat.of Δ)) →
        Nonempty (Γ ≃* Δ) := by
  sorry

end OMA.S_mo_506433
