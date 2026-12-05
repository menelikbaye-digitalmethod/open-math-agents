import Mathlib

/-!
# Maximum purity of absolutely PPT qutrit-qudit states

Source: https://arxiv.org/abs/2510.19508 (v1, 22 Oct 2025)
Authors: Hoang Phi Dung, Vu The Khoi, "On the maximum purity of absolutely separable
bipartite states".

Conjecture 3.2 (page 6): "The maximum purity of absolutely PPT states ρ ∈ M3 ⊗ Mn, n ≥ 2,
is given by
  4/(9n)              if n ≡ 0 mod 4,
  (36n+8)/(9n+1)^2    if n ≡ 1 mod 4,
  (36n+16)/(9n+2)^2   if n ≡ 2 mod 4,
  (36n-8)/(9n-1)^2    if n ≡ 3 mod 4.
Moreover, the maximum value is attained when
  λ1 = ... = λ_{3n/4} = 2/(3n),      λ_{3n/4+1} = ... = λ_{3n} = 2/(9n)       if n ≡ 0 mod 4,
  λ1 = ... = λ_{(3n+1)/4} = 6/(9n+1), λ_{(3n+5)/4} = ... = λ_{3n} = 2/(9n+1)   if n ≡ 1 mod 4,
  λ1 = ... = λ_{(3n+2)/4} = 6/(9n+2), λ_{(3n+6)/4} = ... = λ_{3n} = 2/(9n+2)   if n ≡ 2 mod 4,
  λ1 = ... = λ_{(3n-1)/4} = 6/(9n-1), λ_{(3n+3)/4} = ... = λ_{3n} = 2/(9n-1)   if n ≡ 3 mod 4."

Formalization notes.
* As in the paper (Section 2, criterion (3), quoting Hildebrand, Corollary V.3), a state on
  C^3 ⊗ C^n is absolutely PPT iff its eigenvalues λ1 ≥ λ2 ≥ ... ≥ λ3n satisfy that the two
  real symmetric 3 × 3 matrices of (3) are positive semidefinite. The paper maximizes the
  purity tr(ρ^2) = Σ λi^2 over exactly these spectra, so the conjecture is stated about
  them. A spectrum is a function `l : ℕ → ℝ` of which only the values `l 1, ..., l (3n)`
  are used (1-indexed, as in the paper): it is non-increasing, its last entry is
  nonnegative (so all are) and it sums to 1.
* `Matrix.PosSemidef` is Mathlib's positive semidefiniteness.
* The two parts of the conjecture are stated as a conjunction: the value is the greatest
  purity of such spectra, and the displayed spectrum is such a spectrum with that purity.
  For n ≡ 0 mod 4 the displayed upper value 2/(3n) equals 6/(9n); in all four cases the
  spectrum has its first t entries equal to 6/(9n+e) and the others equal to 2/(9n+e),
  with (t, e) = (3n/4, 0), ((3n+1)/4, 1), ((3n+2)/4, 2), ((3n-1)/4, -1).
-/

namespace OMA.S_arxiv_2510_19508

/-- First matrix of criterion (3). -/
def hild1 (n : ℕ) (l : ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * l (3 * n), l (3 * n - 1) - l 1, l (3 * n - 3) - l 2;
     l (3 * n - 1) - l 1, 2 * l (3 * n - 2), l (3 * n - 4) - l 3;
     l (3 * n - 3) - l 2, l (3 * n - 4) - l 3, 2 * l (3 * n - 5)]

/-- Second matrix of criterion (3). -/
def hild2 (n : ℕ) (l : ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * l (3 * n), l (3 * n - 1) - l 1, l (3 * n - 2) - l 2;
     l (3 * n - 1) - l 1, 2 * l (3 * n - 3), l (3 * n - 4) - l 3;
     l (3 * n - 2) - l 2, l (3 * n - 4) - l 3, 2 * l (3 * n - 5)]

/-- `l 1 ≥ ... ≥ l (3n) ≥ 0` is the spectrum of an absolutely PPT state on C^3 ⊗ C^n. -/
def IsAPPTSpectrum (n : ℕ) (l : ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i < 3 * n → l (i + 1) ≤ l i) ∧ 0 ≤ l (3 * n) ∧
    (∑ i ∈ Finset.Icc 1 (3 * n), l i) = 1 ∧ (hild1 n l).PosSemidef ∧ (hild2 n l).PosSemidef

/-- Purity Σ λi^2 of the spectrum. -/
def purity (n : ℕ) (l : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.Icc 1 (3 * n), l i ^ 2

/-- The conjectured maximum purity. -/
noncomputable def conjValue (n : ℕ) : ℝ :=
  if n % 4 = 0 then 4 / (9 * n)
  else if n % 4 = 1 then (36 * n + 8) / (9 * n + 1) ^ 2
  else if n % 4 = 2 then (36 * n + 16) / (9 * n + 2) ^ 2
  else (36 * n - 8) / (9 * n - 1) ^ 2

/-- Number t of entries equal to the larger eigenvalue in the conjectured maximizer. -/
def topCount (n : ℕ) : ℕ :=
  if n % 4 = 0 then 3 * n / 4
  else if n % 4 = 1 then (3 * n + 1) / 4
  else if n % 4 = 2 then (3 * n + 2) / 4
  else (3 * n - 1) / 4

/-- The shift e, so that the eigenvalues are 6/(9n+e) and 2/(9n+e). -/
def shift (n : ℕ) : ℝ :=
  if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else if n % 4 = 2 then 2 else -1

/-- The conjectured maximizing spectrum. -/
noncomputable def conjSpectrum (n : ℕ) (i : ℕ) : ℝ :=
  if i ≤ topCount n then 6 / (9 * n + shift n) else 2 / (9 * n + shift n)

theorem main : ∀ n : ℕ, 2 ≤ n →
    IsGreatest {p : ℝ | ∃ l, IsAPPTSpectrum n l ∧ p = purity n l} (conjValue n) ∧
      IsAPPTSpectrum n (conjSpectrum n) ∧ purity n (conjSpectrum n) = conjValue n := by
  sorry

end OMA.S_arxiv_2510_19508
