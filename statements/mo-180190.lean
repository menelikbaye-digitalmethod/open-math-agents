import Mathlib

/-!
# Covering a Fourier-masked rank-two real subspace in spectral norm

MathOverflow question by S.B., CC BY-SA 3.0. The author's linked question uses the
unnormalized Fourier matrix, whose entries have modulus one.
Source: https://mathoverflow.net/questions/180190
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

The coordinates of a,b,x,y are real. The spectral metric on the resulting complex
matrices below is induced by the Euclidean operator norm. An internal finite cover
chooses its centers inside the set being covered.
-/

namespace OMA.S_mo_180190
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def fourier (m n : ℕ) [NeZero n] : Mat m n := fun i j =>
  ZMod.stdAddChar (-((i.val : ZMod n)*(j.val : ZMod n)))

def transform {m n : ℕ} [NeZero n] (a : Fin m → ℝ) (b : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] Mat m n where
  toFun p i j := fourier m n i j * ((a i*p.1 j+p.2 i*b j : ℝ):ℂ)
  map_add' x y := by
    ext i j
    change fourier m n i j * ((a i*(x.1 j+y.1 j)+(x.2 i+y.2 i)*b j : ℝ):ℂ) =
      fourier m n i j * ((a i*x.1 j+x.2 i*b j : ℝ):ℂ) + fourier m n i j * ((a i*y.1 j+y.2 i*b j : ℝ):ℂ)
    push_cast
    ring
  map_smul' r x := by
    ext i j
    change fourier m n i j * ((a i*(r*x.1 j)+(r*x.2 i)*b j : ℝ):ℂ) =
      (r:ℂ)*(fourier m n i j * ((a i*x.1 j+x.2 i*b j : ℝ):ℂ))
    push_cast
    ring

def frobSq {m n : ℕ} (X : Mat m n) : ℝ := ∑ i, ∑ j, ‖X i j‖^2

abbrev ImageSpace {m n : ℕ} [NeZero n] (a : Fin m → ℝ) (b : Fin n → ℝ) :=
  LinearMap.range (transform a b)

def body {m n : ℕ} [NeZero n] (a : Fin m → ℝ) (b : Fin n → ℝ) : Set (ImageSpace a b) :=
  {X | frobSq X.val ≤ 1}

def Covers {E : Type*} [MetricSpace E] (ε : ℝ) (S : Set E) (C : Finset E) : Prop :=
  (↑C : Set E) ⊆ S ∧ ∀ x ∈ S, ∃ z ∈ C, dist x z ≤ ε

theorem main : ∀ {m n : ℕ} [NeZero n] (hm : 0 < m) (hmn : m ≤ n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∑ i, (a i)^2 = 1) (hb : ∑ j, (b j)^2 = 1),
    Module.finrank ℝ (ImageSpace a b) = m+n-1 ∧
    (∀ x y, frobSq (transform a b (x,y)) = ∑ i, ∑ j, (a i*x j+y i*b j)^2) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ C, Covers ε (body a b) C → (1/(Real.sqrt m*ε))^(m+n-1) ≤ (C.card:ℝ)) ∧
      ∃ C, Covers ε (body a b) C ∧ (C.card:ℝ) ≤ (1+2/ε)^(m+n-1)) ∧
    (∀ i j, a=Pi.single i 1 → b=Pi.single j 1 → ∀ ε : ℝ, 0 < ε →
      ∀ C, Covers ε (body a b) C → (1/(Real.sqrt 2*ε))^(m+n-1) ≤ (C.card:ℝ)) := by
  sorry

end
end OMA.S_mo_180190
