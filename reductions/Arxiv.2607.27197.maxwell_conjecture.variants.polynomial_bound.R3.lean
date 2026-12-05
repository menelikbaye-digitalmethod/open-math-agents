import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-!
# Reduction to integer charges on the integer lattice

A finite lower bound witnessed by nondegenerate equilibria survives a small
perturbation of charges and positions. Approximate both by rational data,
then dilate space and rescale charge strengths to clear all denominators.
The number of charges stays the same. A bound on lattice configurations
must be independent of the heights of their integer coordinates and charges.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3
open Arxiv.«2607.27197»

/-- An integer configuration with the same number of charges realizes at
least as many nondegenerate equilibria as any specified finite sample. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S.Finite → S ⊆ nondegenerateEquilibria q a →
      ∃ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
        Function.Injective b ∧ (∀ j, p j ≠ 0) ∧
        S.encard ≤ (nondegenerateEquilibria (fun j => (p j : ℝ))
          (fun j => WithLp.toLp 2 (fun k => (b j k : ℝ)))).encard

/-- Bound the nondegenerate equilibria of integer configurations uniformly
in the bit lengths of their parameters. Other equilibria may be degenerate. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    Function.Injective b → (∀ j, p j ≠ 0) →
    (nondegenerateEquilibria (fun j => (p j : ℝ))
      (fun j => WithLp.toLp 2 (fun k => (b j k : ℝ)))).encard ≤ (C * n ^ d : ℕ)

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  intro htransfer hbound
  obtain ⟨C, d, hbound⟩ := hbound
  refine ⟨C, d, ?_⟩
  intro n hn q a ha hq hnd
  by_contra! hlarge
  have hs : ((C * n ^ d + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_encard_eq hs
  have hfin := Set.finite_of_encard_le_coe hcard.le
  obtain ⟨p, b, hb, hp, hpb⟩ := htransfer n hn q a ha hq S hfin
    (fun x hx => ⟨hS hx, hnd x (hS hx)⟩)
  have h := hpb.trans (hbound n hn p b hb hp)
  rw [hcard] at h
  exact (Nat.not_succ_le_self _) (by exact_mod_cast h)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3
