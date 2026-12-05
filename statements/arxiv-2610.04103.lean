import Mathlib

/-!
# Affine face coordinates for lifted gluing solutions

Sai Kambampati, *Integral face-edge duality for knot triangulations*,
Proposition 9.1.
https://arxiv.org/abs/2610.04103

The linear face-coordinate equivalence Φ of Section 9 identifies F with
the kernel of (A | −B). Translate by the affine origin (23) to describe
the lifts at fixed κ and u. The three logarithms are recovered by the
map of Proposition 9.1, including when the solution sets are empty.
-/

namespace OMA.S_arxiv_2610_04103

abbrev Vec (n : ℕ) := Fin (n + 1) → ℂ

noncomputable def ipi : ℂ := Real.pi * Complex.I
def homogeneous {n : ℕ} (G H J : Vec n →ₗ[ℂ] Vec n) :
    Submodule ℂ (Vec n × Vec n) :=
  LinearMap.ker ((G - H).coprod (-(J - H)))

noncomputable def liftTriple {n : ℕ} (Z S : Vec n) : Vec n × Vec n × Vec n :=
  (Z, (fun _ => ipi) - Z + S, -S)

def lifts {n : ℕ} (G H J : Vec n →ₗ[ℂ] Vec n) (k : Vec n) :
    Set (Vec n × Vec n × Vec n) :=
  {v | v.1 + v.2.1 + v.2.2 = (fun _ => ipi) ∧
    G v.1 + H v.2.1 + J v.2.2 = k ∧
    ∀ i, Complex.exp (v.1 i) ≠ 0 ∧ Complex.exp (v.1 i) ≠ 1 ∧
      Complex.exp (v.2.1 i) = 1 / (1 - Complex.exp (v.1 i)) ∧
      Complex.exp (v.2.2 i) = 1 - 1 / Complex.exp (v.1 i)}

theorem main :
    ∀ {n : ℕ} {F : Type} [AddCommGroup F] [Module ℂ F] (G H J : Vec n →ₗ[ℂ] Vec n)
      (Φ : F ≃ₗ[ℂ] homogeneous G H J) (κ : Fin (n + 1) → ℤ) (u : ℂ)
      (p₀ r₀ q r : Fin (n + 1) → ℚ),
      let A := G - H
      let B := J - H
      let e : Vec n := Pi.single (Fin.last n) 1
      let η : Vec n := (fun i => (κ i : ℂ)) - H (fun _ => 1)
      let a : Vec n := ipi • (fun i => (p₀ i : ℂ)) + u • (fun i => (q i : ℂ))
      let b : Vec n := ipi • (fun i => (r₀ i : ℂ)) + u • (fun i => (r i : ℂ))
      A (fun i => (p₀ i : ℂ)) - B (fun i => (r₀ i : ℂ)) = η →
      A (fun i => (q i : ℂ)) - B (fun i => (r i : ℂ)) = e →
      Set.BijOn
        (fun x => liftTriple (a + (Φ x).val.1) (b + (Φ x).val.2))
        {x | ∀ i, Complex.exp ((a + (Φ x).val.1) i) *
            (1 - Complex.exp (-((b + (Φ x).val.2) i))) = 1}
        (lifts G H J (ipi • (fun i => (κ i : ℂ)) + u • e)) := by
  sorry

end OMA.S_arxiv_2610_04103
