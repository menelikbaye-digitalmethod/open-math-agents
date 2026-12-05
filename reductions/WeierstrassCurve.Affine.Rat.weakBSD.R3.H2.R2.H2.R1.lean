import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2
-- Credit: @minimumnz

/-!
The level-32 cusp integral has a quarter-translation by i and a Fricke reflection.
Centering the residue of a rational cusp and applying these two identities gives
the Euclidean recursion below. The odd part of a squarefree twist acts by successive
quadratic character sums. For an even twist the initial cusp is 1/8. The three
negative root-number classes have zero central value.

The analytic step identifies central nonvanishing with a finite Gaussian integer
calculation. The second step is entirely about integers and primitive triangles.
The two propositions spell out the same algorithm so their statements are standalone.
Project provenance: @minimumnz, root board #632103 (algorithm), #630190 (two-prime
case); the theta/continuation and Fourier inputs are due to @rorcores and the team.
-/

open WeierstrassCurve
open scoped BigOperators

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1

/-- Analytic order zero forces the computed symbol to be nonzero. -/
def H1 : Prop :=
  let i : GaussianInt := ⟨0, 1⟩
  let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
      else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))
  let cusp := fun (r : ℚ) ↦
    (Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt) (fun _ _ ↦ 0)
      (fun _ previous ↦ cuspStep previous) r.den) (4*r.num) r.den
  let twist := fun (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) ↦
    ∑ a : Fin p, ((if (a.val : ZMod p) = 0 then 0
      else if (a.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ) : GaussianInt) *
      f (r + (a.val : ℚ)/p)
  let symbol := fun (n : ℕ) ↦
    if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then (0 : GaussianInt)
    else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
    else n.primeFactorsList.foldr twist cusp 0
  ∀ (n : ℕ) (v : VariableChange ℚ) (L : ℂ → ℂ), Squarefree n →
    HasseWeil.HasMeromorphicContinuation
      (v • (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : WeierstrassCurve ℚ)) L →
    meromorphicOrderAt L 1 = 0 → symbol n ≠ 0

/-- A primitive triangle of squarefree area outside the ordered family annihilates the symbol. -/
def H2 : Prop :=
  let i : GaussianInt := ⟨0, 1⟩
  let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
      else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))
  let cusp := fun (r : ℚ) ↦
    (Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt) (fun _ _ ↦ 0)
      (fun _ previous ↦ cuspStep previous) r.den) (4*r.num) r.den
  let twist := fun (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) ↦
    ∑ a : Fin p, ((if (a.val : ZMod p) = 0 then 0
      else if (a.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ) : GaussianInt) *
      f (r + (a.val : ℚ)/p)
  let symbol := fun (n : ℕ) ↦
    if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then (0 : GaussianInt)
    else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
    else n.primeFactorsList.foldr twist cusp 0
  ∀ n : ℕ, Squarefree n →
    (¬ ((∀ p ∈ n.primeFactors, p % 8 = 3) ∧
      ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p < q → IsSquare (p : ZMod q))) →
    ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r-s) →
      r*s*(r-s)*(r+s) = (n : ℤ)*w^2 → symbol n = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H2 := by
  intro analytic arithmetic n v L hn outside E hL hzero r s w hs hsr hc ho he
  exact analytic n v L hn hL hzero (arithmetic n hn outside r s w hs hsr hc ho he)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1
