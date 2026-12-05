import Mathlib

open Finset MeasureTheory ProbabilityTheory

namespace OMA.S_mo_116700

abbrev Edges (n : ℕ) := Sym2 (Fin n)

def sign (x : Bool) : ℝ := if x then -1 else 1

def cut {n : ℕ} (v : Fin n) : Finset (Edges n) :=
  Finset.univ.filter (fun e ↦ v ∈ e ∧ ¬ e.IsDiag)

def signsMatrix {n : ℕ} (x : Edges n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ sign (x s(i,j))

def realMatrix {n : ℕ} (x : Edges n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ x s(i,j)

noncomputable def walsh {I : Type*} (S : Finset I) (x : I → Bool) : ℝ :=
  ∏ i ∈ S, sign (x i)

noncomputable def walshCoefficient {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℝ V]
    (F : (I → Bool) → V) (S : Finset I) : V :=
  (Fintype.card (I → Bool) : ℝ)⁻¹ • ∑ x, walsh S x • F x

def occurrence {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edges n) : ℕ :=
  (Finset.univ.filter (fun i ↦ s(p i,i) = e)).card

def oddEdges {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Edges n) :=
  Finset.univ.filter (fun e ↦ occurrence p e % 2 = 1)

/-- The signed enumeration of permutations with the specified odd edge support. -/
noncomputable def determinantCoefficient {n : ℕ} (S : Finset (Edges n)) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p ↦ oddEdges p = S), ((Equiv.Perm.sign p : ℤ) : ℝ)

noncomputable def hermiteValue (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.hermite n).eval₂ (Int.castRingHom ℝ) x

noncomputable def gaussianCoefficient {n : ℕ} (F : (Edges n → ℝ) → ℝ) (a : Edges n → ℕ) : ℝ :=
  ∫ x, F x * (∏ e, hermiteValue (a e) (x e)) ∂Measure.pi (fun _ ↦ gaussianReal 0 1)

theorem main : ∀ n : ℕ,
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (F : (Edges n → Bool) → V),
      (∀ x y, (signsMatrix x).charpoly = (signsMatrix y).charpoly → F x = F y) →
      (∀ (S : Finset (Edges n)) (v : Fin n), Odd (S ∩ cut v).card →
        walshCoefficient F S = 0) ∧
      (∀ (S : Finset (Edges n)) (p : Equiv.Perm (Fin n)),
        walshCoefficient F (S.image (Sym2.map p)) = walshCoefficient F S)) ∧
    (∀ S : Finset (Edges n), walshCoefficient (fun x ↦ (signsMatrix x).det) S =
      determinantCoefficient S) ∧
    (∀ x : Edges n → ℝ, (realMatrix x).det =
      ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤ) : ℝ) *
        ∏ e, (hermiteValue (occurrence p e) (x e) + if occurrence p e = 2 then 1 else 0)) ∧
    (∀ (F : (Edges n → ℝ) → ℝ), Measurable F →
      (∀ x y, (realMatrix x).charpoly = (realMatrix y).charpoly → F x = F y) →
      ∀ (a : Edges n → ℕ) (v : Fin n), Odd (∑ e ∈ cut v, a e) →
        gaussianCoefficient F a = 0) := by
  sorry

end OMA.S_mo_116700

