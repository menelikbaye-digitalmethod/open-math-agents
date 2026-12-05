import Mathlib
/-!
# Inclusion-exclusion for the Hessenberg formula for monomial QSym
Source: https://mathoverflow.net/questions/304316
Credit: @RGerhardt-Pressmind.

A word of length r+1 on an ordered finite alphabet contributes exactly when
its adjacent letters strictly increase. For a selected descent set the sum
of surviving words separates into weakly decreasing consecutive blocks.
The signed sum over these segmentations expands an upper Hessenberg
determinant with unit subdiagonal. We formalize the cancellation for all
lengths, with arbitrary integer alphabet weights, and the 3-row determinant
expansion (h_ij denotes the weakly decreasing enumerator for positions i..j).
-/
namespace OMA.S_mo_304316
open Finset
def bad {r n : ℕ} (u : Fin (r+1) → Fin n) : Finset (Fin r) :=
  univ.filter fun i => u i.succ ≤ u i.castSucc
def weight {r n : ℕ} (a : Fin r → ℕ) (x : Fin n → ℤ) (u : Fin r → Fin n) :=
  ∏ i, (x (u i))^(a i)
theorem main : (∀ (r n : ℕ) (a : Fin (r+1) → ℕ) (x : Fin n → ℤ),
    (∑ u : Fin (r+1) → Fin n, if ∀ i : Fin r, u i.castSucc < u i.succ then weight a x u else 0)
     = ∑ u : Fin (r+1) → Fin n, ∑ D ∈ (bad u).powerset, (-1 : ℤ)^D.card * weight a x u) ∧
    ∀ {R : Type} [CommRing R] (a b c d e f : R),
      Matrix.det !![a,b,c; 1,d,e; 0,1,f] = a*d*f - b*f - a*e + c := by
  sorry
end OMA.S_mo_304316
