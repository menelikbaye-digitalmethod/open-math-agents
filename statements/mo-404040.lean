import Mathlib

/-! # Mayer-Vietoris sequence from a bicartesian square of commutative rings
https://mathoverflow.net/questions/404040

Obstruction to the proposed local-cohomology identification, even for two copies
of the Dedekind domain ℤ mapping onto ℤ/n. Degree-zero sections with support
are global units whose germs are one outside the indicated closed component.
-/
namespace OMA.S_mo_404040

def squareRing (n : ℕ) : Subring (ℤ × ℤ) :=
  (((Int.castRingHom (ZMod n)).comp (RingHom.fst ℤ ℤ))).eqLocus
    ((Int.castRingHom (ZMod n)).comp (RingHom.snd ℤ ℤ))

def first (n : ℕ) : squareRing n →+* ℤ := (RingHom.fst ℤ ℤ).comp (squareRing n).subtype

def germ (n : ℕ) (P : PrimeSpectrum (squareRing n)) :=
  Units.map (algebraMap (squareRing n) (Localization.AtPrime P.asIdeal)).toMonoidHom

def supported (n : ℕ) : Subgroup (squareRing n)ˣ where
  carrier := {u | ∀ P : PrimeSpectrum (squareRing n), ¬ RingHom.ker (first n) ≤ P.asIdeal → germ n P u = 1}
  one_mem' := by intro P _; exact map_one _
  mul_mem' := by intro a b ha hb P h; rw [map_mul, ha P h, hb P h, one_mul]
  inv_mem' := by intro a ha P h; rw [map_inv, ha P h, inv_one]

theorem main : ∀ n : ℕ, 3 ≤ n → ¬ Nonempty (supported n ≃* ℤˣ) := by sorry

end OMA.S_mo_404040
