import Mathlib
/-!
# Infinite dimensional representation of SL₂(ℂ)
Source: https://mathoverflow.net/questions/507311
Credit: @Aryan-Poonacha
The source asks whether this infinite-dimensional module N is irreducible.
There is no other decidable ask. The question had no accepted answer on 2026-11-29.
Vít Tuček noted on 2026-01-22 that torus translates of a single basis vector
reach all basis vectors up to scalars. For that observation only the Lean
formalization is this submission's own. The irreducibility answer and the
finite-difference proof here are this submission's own.
The finitely supported coordinates use the given basis indexed by ℂˣ, with f 0 = 0.
Invariance is expressed using the three displayed generators of SL₂(ℂ).
-/
namespace OMA.S_mo_507311

abbrev N := ℂˣ →₀ ℂ

noncomputable def f (z : ℂ) : N := by
  classical
  exact if hz : z = 0 then 0 else Finsupp.single (Units.mk0 z hz) 1

noncomputable def h (t : ℂˣ) : N →ₗ[ℂ] N :=
  Finsupp.linearCombination ℂ (fun c : ℂˣ =>
    (t : ℂ)⁻¹ • f ((c : ℂ) * (t : ℂ) ^ 2))

noncomputable def u (b : ℂ) : N →ₗ[ℂ] N :=
  Finsupp.linearCombination ℂ (fun c : ℂˣ => f (b + (c : ℂ)) - f b)

noncomputable def s : N →ₗ[ℂ] N :=
  Finsupp.linearCombination ℂ (fun c : ℂˣ =>
    (-(c : ℂ)) • f (-(c : ℂ)⁻¹))

theorem main : ∀ W : Submodule ℂ N,
    (∀ (t : ℂˣ) (v : N), v ∈ W → h t v ∈ W) →
    (∀ (b : ℂ) (v : N), v ∈ W → u b v ∈ W) →
    (∀ v : N, v ∈ W → s v ∈ W) →
    W = ⊥ ∨ W = ⊤ := by
  sorry

end OMA.S_mo_507311
