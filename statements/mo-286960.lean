import Mathlib

/-!
# Bounds for the number of CNOT gates for finite-field scalar multiplication

Source: https://mathoverflow.net/questions/286960
Credit: @marcusbuffett

Use coordinates in any basis of a finite extension of F₂, including
the polynomial basis from an irreducible modulus. Nonidentity
multiplication needs each input coordinate to occur as a gate source.
The finite matrix space gives a uniform upper bound on shortest paths.
-/

namespace OMA.S_mo_286960

open Matrix

abbrev Gate (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≠ ij.2}

def gateMatrix {n : ℕ} (g : Gate n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  transvection g.val.1 g.val.2 1

noncomputable def scalarMatrix {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 2) r)

theorem main : ∀ (n : ℕ) (F : Type*) [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F), r ≠ 0 →
    ∃ l : List (Gate n), (l.map gateMatrix).prod = scalarMatrix b r ∧
      l.length < 2 ^ (n * n) ∧
      (∀ m : List (Gate n), (m.map gateMatrix).prod = scalarMatrix b r → l.length ≤ m.length) ∧
      (r ≠ 1 → n ≤ l.length) := by
  sorry

end OMA.S_mo_286960
