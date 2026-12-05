import Mathlib

open scoped BigOperators

namespace OMA.S_mo_196390

open Complex Matrix

/-- The Siegel upper half space of genus 2: complex symmetric `2 × 2` matrices `Z = X + i Y`
whose imaginary part `Y` is positive definite (Sylvester's criterion for `2 × 2`). -/
def SiegelH2 : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {Z | Z 0 1 = Z 1 0 ∧ 0 < (Z 0 0).im ∧ 0 < (Z 0 0).im * (Z 1 1).im - (Z 0 1).im ^ 2}

/-- The symmetric matrix `[[τ, z], [z, w]]`, with independent complex coordinates `(τ, z, w)`;
holomorphy on the Siegel upper half space is holomorphy in these three variables. -/
def symm (x : ℂ × ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![x.1, x.2.1; x.2.1, x.2.2]

/-- The standard symplectic form `J = (0 1; -1 0)` on `ℤ⁴ = ℤ² ⊕ ℤ²`. -/
def Jmat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := fromBlocks 0 1 (-1) 0

/-- An element `γ = (A B; C D)` of `Sp₄(ℤ)`, given by its `2 × 2` blocks, with `γᵀ J γ = J`. -/
structure Sp4Z where
  A : Matrix (Fin 2) (Fin 2) ℤ
  B : Matrix (Fin 2) (Fin 2) ℤ
  C : Matrix (Fin 2) (Fin 2) ℤ
  D : Matrix (Fin 2) (Fin 2) ℤ
  sympl : (fromBlocks A B C D)ᵀ * Jmat * fromBlocks A B C D = Jmat

/-- `γ` lies in the principal congruence subgroup `Γ(M)`, i.e. `γ ≡ 1 (mod M)`. -/
def InPrincipal (M : ℕ) (γ : Sp4Z) : Prop :=
  ∀ i j, (M : ℤ) ∣ (γ.A - 1) i j ∧ (M : ℤ) ∣ γ.B i j ∧ (M : ℤ) ∣ γ.C i j ∧
    (M : ℤ) ∣ (γ.D - 1) i j

/-- The action `γ · Z = (A Z + B) (C Z + D)⁻¹` of `Sp₄(ℤ)` on the Siegel upper half space. -/
noncomputable def act (γ : Sp4Z) (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (γ.A.map (Int.cast : ℤ → ℂ) * Z + γ.B.map (Int.cast : ℤ → ℂ)) *
    (γ.C.map (Int.cast : ℤ → ℂ) * Z + γ.D.map (Int.cast : ℤ → ℂ))⁻¹

/-- The automorphy factor `det (C Z + D)`. -/
noncomputable def jfac (γ : Sp4Z) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (γ.C.map (Int.cast : ℤ → ℂ) * Z + γ.D.map (Int.cast : ℤ → ℂ)).det

/-- The half-integral matrix `T = [[a, b/2], [b/2, c]]` attached to `(a, b, c) ∈ ℤ³`. -/
noncomputable def halfIntMat (t : ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t.1 : ℂ), (t.2.1 : ℂ) / 2; (t.2.1 : ℂ) / 2, (t.2.2 : ℂ)]

/-- The index set of the Fourier expansion: half-integral `T` with `det T > 0`,
i.e. `4 det T = 4ac - b² > 0`. -/
abbrev Idx : Type := {t : ℤ × ℤ × ℤ // 0 < 4 * t.1 * t.2.2 - t.2.1 ^ 2}

/-- The Fourier term `exp (2 π i tr (T Z))`. -/
noncomputable def fourierTerm (t : ℤ × ℤ × ℤ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  cexp (2 * Real.pi * I * (halfIntMat t * Z).trace)

/-- The `p`-depletion `F^{[p]}(Z) = ∑_{p ∤ det T} a_T exp (2 π i tr (T Z))` of the Fourier series
with coefficients `a`; for an odd prime `p`, `p ∤ det T` means `p ∤ 4 det T = 4ac - b²`. -/
noncomputable def depletion (p : ℕ) (a : Idx → ℂ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑' t : Idx, if ¬ ((p : ℤ) ∣ 4 * t.1.1 * t.1.2.2 - t.1.2.1 ^ 2) then a t * fourierTerm t.1 Z
    else 0

/-- Answer to the question: yes. Let `F` be a holomorphic Siegel cusp form of genus 2 and weight
`k` for a congruence subgroup `Γ ⊇ Γ(N)`, with Fourier expansion
`F(Z) = ∑_{det T > 0} a_T exp (2 π i tr (T Z))` over half-integral `T`, and let `p ∤ N` be an odd
prime. Then the `p`-depletion `F^{[p]}` is again a Siegel modular form of weight `k`, of level
`N p²`: it is holomorphic and transforms correctly under the principal congruence subgroup
`Γ(N p²)`. -/
theorem main :
    ∀ (N : ℕ) (hN : 0 < N) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpN : ¬ p ∣ N) (k : ℤ) (Γ : Set Sp4Z) (hΓ : ∀ γ : Sp4Z, InPrincipal N γ → γ ∈ Γ) (F : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (hF_hol : DifferentiableOn ℂ (fun x => F (symm x)) {x | symm x ∈ SiegelH2}) (hF_mod : ∀ γ ∈ Γ, ∀ Z ∈ SiegelH2, F (act γ Z) = jfac γ Z ^ k * F Z) (a : Idx → ℂ) (hF_exp : ∀ Z ∈ SiegelH2, HasSum (fun t : Idx => a t * fourierTerm t.1 Z) (F Z)),
     
    DifferentiableOn ℂ (fun x => depletion p a (symm x)) {x | symm x ∈ SiegelH2} ∧
    ∀ γ : Sp4Z, InPrincipal (N * p ^ 2) γ → ∀ Z ∈ SiegelH2,
      depletion p a (act γ Z) = jfac γ Z ^ k * depletion p a Z := by
  sorry

end OMA.S_mo_196390
