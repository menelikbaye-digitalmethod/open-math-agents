import Mathlib

/-!
# A basis of truncated invariants from averaged monomials

Source: https://mathoverflow.net/questions/390602
Credit: @marcusbuffett
-/

namespace OMA.S_mo_390602

open MvPolynomial

noncomputable section

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Exponents (d n : ℕ) := {e : Fin d →₀ ℕ // (e.sum fun _ k => k) ≤ n}

def substitute {d : ℕ} (M : Mat d) : Poly d →ₐ[ℂ] Poly d :=
  aeval fun i => ∑ j, C (M i j) * X j

def reynolds {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d) :
    Poly d →ₗ[ℂ] Poly d :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (substitute (ρ g)).toLinearMap

def averagedMonomial {G : Type} [Group G] [Fintype G] {d n : ℕ}
    (ρ : G →* Mat d) (e : Exponents d n) : Poly d :=
  reynolds ρ (monomial e.val 1)

/-- Keep a maximal independent subset of the averaged monomials.
This constructs the basis by linear dependence tests, so no eigensolver
or product of generator-specific projections is needed. The statement
applies to the finite simple unitary case as well as other finite groups. -/
theorem main :
    ∀ {G : Type} [Group G] [Fintype G] (d n : ℕ) (ρ : G →* Mat d),
      ∃ (B : Type) (_ : Finite B) (e : B → Exponents d n),
        Function.Injective e ∧ LinearIndependent ℂ (fun b => averagedMonomial ρ (e b)) ∧
        ∀ p : Poly d,
          p ∈ Submodule.span ℂ (Set.range (fun b => averagedMonomial ρ (e b))) ↔
            p.totalDegree ≤ n ∧ ∀ (g : G) (v : Fin d → ℂ),
              eval ((ρ g).mulVec v) p = eval v p := by
  sorry

end
end OMA.S_mo_390602
