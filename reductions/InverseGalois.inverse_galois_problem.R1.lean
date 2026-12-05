import FormalConjectures.Wikipedia.InverseGalois

-- Reduction InverseGalois.inverse_galois_problem.R1 of step InverseGalois.inverse_galois_problem
-- Credit: @Oceanswave

/-!
# Cayley Subgroup and Separable-Polynomial Reduction of the Inverse Galois Problem

Lowers arbitrary universe-polymorphic finite groups to `Type 0` in `main`, discharges the trivial
group via `ℚ` itself, embeds every nontrivial finite group via Cayley's theorem as a nontrivial
subgroup `H : Subgroup (Equiv.Perm (Fin n))` (`2 ≤ n`), and reduces abstract `GaloisRealization ℚ G`
to exhibiting a separable polynomial `f : Polynomial ℚ` whose splitting-field Galois group `f.Gal`
is isomorphic to `H`.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R1

open InverseGalois

def H1 : Prop :=
  (∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), 2 ≤ n → Nontrivial H →
    ∃ f : Polynomial ℚ, f.Separable ∧ Nonempty (H ≃* f.Gal)) →
  (∀ (G : Type) [Fintype G] [Group G], IsRealizable ℚ G)

def H2 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), 2 ≤ n → Nontrivial H →
    ∃ f : Polynomial ℚ, f.Separable ∧ Nonempty (H ≃* f.Gal)

theorem main : H1 → H2 → type_of% @InverseGalois.inverse_galois_problem := by
  intro h1 h2 G _ _
  obtain ⟨G', _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  obtain ⟨r⟩ := (h1 h2 G').exists_realization
  exact ⟨⟨{ L := r.L
            to_field := r.to_field
            to_algebra := r.to_algebra
            to_isGalois := r.to_isGalois
            iso := e.trans r.iso }⟩⟩

end OMA.R_InverseGalois_inverse_galois_problem_R1
