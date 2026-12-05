import Mathlib

open scoped BigOperators
open Matrix

namespace OMA.S_mo_108700

def strictRoundingCell (m : ℕ) (s x : ℝ) : Prop :=
  ((m:ℝ)-1/2)*s < x ∧ x < ((m:ℝ)+1/2)*s

noncomputable def lowerRoot : ℝ := 6369051672525773 / 2^52
noncomputable def lowerRatio : ℝ := 6369051672525772 / 2^53
noncomputable def roundedSquare : ℝ := 9007199254740990 / 2^54
noncomputable def corner : ℝ := 9007199254740991 / 2^54
noncomputable def exampleMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,corner]

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def factorGram {n : ℕ} (L : Mat n) : Mat n :=
  fun i j ↦ ∑ k, L i k * L j k

noncomputable def absGram {n : ℕ} (L : Mat n) : Mat n :=
  fun i j ↦ ∑ k, |L i k| * |L j k|

noncomputable def energy {n : ℕ} (A : Mat n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

noncomputable def scaled {n : ℕ} (A : Mat n) : Mat n :=
  fun i j ↦ A i j /(Real.sqrt (A i i)*Real.sqrt (A j j))

def roundRelative (u x y : ℝ) : Prop :=
  ∃ d : ℝ, |d| ≤ u ∧ y=x*(1+d)

def terminalRelative (u x q : ℝ) : Prop :=
  ∃ d : ℝ, |d| ≤ u ∧ (q=x*(1+d) ∨ q=x*(1+d)^2)

def roundedUpdate (u : ℝ) : List ℝ → ℝ → ℝ → Prop
  | [], x, q => terminalRelative u x q
  | p :: ps, x, q => ∃ t y, roundRelative u p t ∧ roundRelative u (x-t) y ∧
      roundedUpdate u ps y q

noncomputable def gamma (u : ℝ) (n : ℕ) : ℝ := ((1-u)⁻¹)^n-1

noncomputable def precedingTerms {n : ℕ} (L : Mat n) (i j : Fin n) : List ℝ :=
  (Finset.univ.filter (fun k : Fin n ↦ k < j)).toList.map (fun k ↦ L i k * L j k)

def completed {n : ℕ} (u : ℝ) (A L : Mat n) : Prop :=
  A.IsSymm ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ i, 0 < L i i) ∧
  (∀ i j, j ≤ i → ∃ ps : List ℝ, ps.Perm (precedingTerms L i j) ∧
    roundedUpdate u ps (A i j) (L i j * L j j))

theorem main :
    (∀ m : ℕ, ∀ s x : ℝ, 0<s → strictRoundingCell m s x →
      ∀ j : ℤ, j ≠ (m:ℤ) → |x-(m:ℝ)*s| < |x-(j:ℝ)*s|) ∧
    (strictRoundingCell 6369051672525773 (1/2^52) (Real.sqrt 2) ∧
      strictRoundingCell 6369051672525772 (1/2^53) (1/lowerRoot) ∧
      strictRoundingCell 9007199254740990 (1/2^54) (lowerRatio^2) ∧
      corner-roundedSquare = 1/2^54 ∧ Real.sqrt (corner-roundedSquare) = 1/2^27 ∧
      exampleMatrix.det = -(1/2^53) ∧
      energy exampleMatrix ![-1/2,1] < 0 ∧ 0 < energy exampleMatrix ![1,0]) ∧
    (∀ u : ℝ, 0 ≤ u → u < 1 → ∀ (ps : List ℝ) (a q : ℝ), roundedUpdate u ps a q →
      |a-(q+ps.sum)| ≤ gamma u (ps.length+2)*(|q|+(ps.map abs).sum)) ∧
    (∀ (n : ℕ) (A L : Mat n) (g : ℝ), 0≤g → g<1 →
      (∀ i, 0 < L i i) → (∀ i j, |A i j-factorGram L i j| ≤ g*absGram L i j) →
      (∀ i, 0 < A i i) ∧
      (∀ x : Fin n → ℝ, -(g/(1-g))*(∑ i, A i i)*(∑ i, (x i)^2) ≤ energy A x) ∧
      (∀ x : Fin n → ℝ, -(g/(1-g))*(n:ℝ)*(∑ i, (x i)^2) ≤ energy (scaled A) x)) ∧
    (∀ (n : ℕ) (u : ℝ) (A L : Mat n), 0 ≤ u → u < 1 → gamma u (n+2) < 1 →
      completed u A L →
      (∀ i j, |A i j-factorGram L i j| ≤ gamma u (n+2)*absGram L i j) ∧
      (∀ i, 0 < A i i) ∧
      (∀ x : Fin n → ℝ, -(gamma u (n+2)/(1-gamma u (n+2)))*(n:ℝ)*(∑ i, (x i)^2) ≤
        energy (scaled A) x)) := by
  sorry

end OMA.S_mo_108700

