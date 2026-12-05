import Mathlib
/-! # Positivity of Schur elements in Iwahori-Hecke algebras
https://mathoverflow.net/questions/386182

Test the proposed positivity on the equal-parameter Coxeter presentation I₂(5),
using the normalized generators (v = q^(1/2)). The ten reduced words index
the standard basis; for the canonical trace the dual word is its reversal.
-/
namespace OMA.S_mo_386182
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def words : List (List Bool) := [[],[true],[false],[true,false],[false,true],[true,false,true],[false,true,false],[true,false,true,false],[false,true,false,true],[true,false,true,false,true]]
noncomputable def word (A B : M) (w : List Bool) : M := (w.map (fun b => if b then A else B)).prod
noncomputable def central (A B : M) : M := (words.map (fun w => (word A B w).trace • word A B w.reverse)).sum
-- A non-singular commutator rules out even a common complex eigenline.
theorem main : ∀ (A B : ℝ → M) (a b c : ℝ),
  (∀ v > 0, (A v - v • 1) * (A v + v⁻¹ • 1) = 0 ∧
    (B v - v • 1) * (B v + v⁻¹ • 1) = 0 ∧
    A v * B v * A v * B v * A v = B v * A v * B v * A v * B v ∧
    (A v * B v - B v * A v).det ≠ 0 ∧
    central (A v) (B v) = (a*v^2 + b + c*v⁻¹^2) • 1) → 0 ≤ b := by sorry
end OMA.S_mo_386182
