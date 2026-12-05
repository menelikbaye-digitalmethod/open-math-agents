import Mathlib

/-!
# Distribution of a transformed multinomial variable

Source: https://mathoverflow.net/questions/38360
Credit: @harryxo

The question asks for the distribution of the count vector after a Kronecker-power matrix
transform. For the three matrices listed in the question, the source gives a formula that
recovers the count vector by the Kronecker power of the inverse base matrix.

Formalization notes:
* Words of length d in two symbols label the 2^d outcomes. The entry of the Kronecker
  power is the product of the base entries at the corresponding positions.
* The law of a histogram of n uniform draws is the multinomial coefficient divided by
  (2^d)^n. Supported histograms have nonnegative integer counts adding to n.
* The transformed law sums those probabilities across a fiber of the matrix. The
  inverse formula evaluates the original law at the recovered histogram, with value zero
  when the recovered vector is outside the support. Integer matrices and counts embed
  into ℚ so the given inverse matrices and probabilities can both be expressed exactly.
* A disproof would refute this inverse formula for one of the three specified transforms.
-/

namespace OMA.S_mo_38360

open Matrix

abbrev Word (d : ℕ) := Fin d → Fin 2

def base (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℚ :=
  if k = 0 then !![1, 1; 1, -1] else
    if k = 1 then !![1, 1; 0, 1] else !![1, 0; -1, 1]

def inverse (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℚ :=
  if k = 0 then !![1 / 2, 1 / 2; 1 / 2, -1 / 2] else
    if k = 1 then !![1, -1; 0, 1] else !![1, 0; 1, 1]

def tensorPower (d : ℕ) (A : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Word d) (Word d) ℚ :=
  fun x y => ∏ i : Fin d, A (x i) (y i)

def histograms (d n : ℕ) : Finset (Word d → ℕ) :=
  Finset.piAntidiag Finset.univ n

def weight {d : ℕ} (n : ℕ) (v : Word d → ℕ) : ℚ :=
  (Nat.multinomial Finset.univ v : ℚ) / ((2 : ℚ) ^ d) ^ n

def rationalCounts {d : ℕ} (v : Word d → ℕ) : Word d → ℚ :=
  fun x => v x

noncomputable def transformedMass (d n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℚ)
    (y : Word d → ℚ) : ℚ := by
  classical
  exact ∑ v ∈ histograms d n,
    if tensorPower d A *ᵥ rationalCounts v = y then weight n v else 0

noncomputable def originalMass (d n : ℕ) (z : Word d → ℚ) : ℚ := by
  classical
  exact if h : ∃ v ∈ histograms d n, rationalCounts v = z then weight n h.choose else 0

theorem main :
    ∀ (d n : ℕ) (k : Fin 3) (y : Word d → ℚ),
      transformedMass d n (base k) y =
        originalMass d n (tensorPower d (inverse k) *ᵥ y) := by
  sorry

end OMA.S_mo_38360
