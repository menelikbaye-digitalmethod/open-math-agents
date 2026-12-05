import Mathlib

/-!
# A fixed-size symmetric factor for sequential rank-one QR updates

Question by kaisong, https://mathoverflow.net/questions/439620 (CC BY-SA 4.0).
Formalization: @thomasharvey94. The underlying rank-one QR kernel is the
standard one of Daniel, Gragg, Kaufman and Stewart (1976),
https://doi.org/10.1090/S0025-5718-1976-0431641-8.

The source needs to maintain an order-100 dense symmetric factor through
thousands of rank-one updates without accumulating dense changes of basis.
This construction permits a rectangular outer factor of size 2n by n and a
fixed symmetric block exchange. Store Q and R directly. Updating both by the
standard square QR update costs O(n²); the new representation is ready without
multiplying any dense matrix factors. The exact product is symmetric even when
Q and R are rounded. Applying it to a vector takes four matrix-vector products.

The result transfers the one-step normwise backward error supplied by an
underlying QR algorithm and bounds accumulated drift. The final two conjuncts
certify a computed solution against the represented symmetric matrix using its
residual, with an exact least-Frobenius-norm symmetric correction. The retained
QR factors permit a triangular candidate solve in O(n²), exact for exact QR
of a nonsingular symmetric matrix. Rounded triangular solves require the
residual check. Fixed-size square LDL factors or an iteration-independent
relative error under cancellation would require extra hypotheses.
-/
open Matrix Finset
open scoped Matrix.Norms.Frobenius Matrix
noncomputable section
namespace OMA.S_mo_439620

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def symmetricPart {n} (A : Mat n) : Mat n := (1/2:ℝ) • (A+Aᵀ)
def stack {n} (Q R : Mat n) : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := fromRows Qᵀ R
def exchange (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (0 : Mat n) 1 1 0
def lifted {n} (Q R : Mat n) : Mat n := (1/2:ℝ) • ((stack Q R)ᵀ * (exchange n * stack Q R))
def rankStep {n} (c : ℝ) (v : Fin n → ℝ) : Mat n := c • vecMulVec v v

def innerF {n} (A B : Matrix (Fin n) (Fin n) ℝ) := ∑ i, ∑ j, A i j*B i j

def repair {n} (x r : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let s := x ⬝ᵥ x
  (1/s) • (vecMulVec r x + vecMulVec x r) - ((x ⬝ᵥ r)/s^2) • vecMulVec x x

theorem main :
    (∀ (n : ℕ) (Q R : Mat n), lifted Q R = symmetricPart (Q*R) ∧ (lifted Q R)ᵀ = lifted Q R ∧
      ((Q*R)ᵀ = Q*R → lifted Q R = Q*R)) ∧
    (∀ (n : ℕ) (A B : Mat n) (c : ℝ) (v : Fin n → ℝ),
      ‖symmetricPart B-(symmetricPart A+rankStep c v)‖ ≤ ‖B-(A+rankStep c v)‖) ∧
    (∀ (n : ℕ) (E : Mat n) (κ : ℝ),
      (∀ x y : Fin n → ℝ, |x ⬝ᵥ (E *ᵥ y)| ≤ κ*Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y)) →
      ∀ x y : Fin n → ℝ, |x ⬝ᵥ (symmetricPart E *ᵥ y)| ≤ κ*Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y)) ∧
    (∀ (n : ℕ) (A Q R : ℕ → Mat n) (v : ℕ → Fin n → ℝ) (c δ : ℕ → ℝ),
      (∀ i, A (i+1) = A i + rankStep (c i) (v i)) →
      (∀ i, ‖Q (i+1)*R (i+1) - (Q i*R i+rankStep (c i) (v i))‖ ≤ δ i) → ∀ t : ℕ,
      ‖lifted (Q t) (R t)-A t‖ ≤ ‖lifted (Q 0) (R 0)-A 0‖ + ∑ i ∈ range t, δ i) ∧
    (∀ (n : ℕ) (Q R : Mat n) (x y : Fin n → ℝ), x ⬝ᵥ x ≠ 0 →
      let S := lifted Q R
      let r := y-S *ᵥ x
      let H := repair x r
      (S+H)ᵀ = S+H ∧ (S+H) *ᵥ x = y ∧
        innerF H H = 2*(r ⬝ᵥ r)/(x ⬝ᵥ x)-((x ⬝ᵥ r)/(x ⬝ᵥ x))^2) ∧
    (∀ (n : ℕ) (x r : Fin n → ℝ), x ⬝ᵥ x ≠ 0 → ∀ A : Mat n, Aᵀ=A → A *ᵥ x=r →
      innerF (repair x r) (repair x r) ≤ innerF A A) := by
  sorry

end OMA.S_mo_439620
