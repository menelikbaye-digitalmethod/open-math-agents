import Mathlib

/-!
# Total nonnegativity and generating functions of Hankel and Toeplitz sums

Source: https://mathoverflow.net/questions/396914
Credit: @strickvl

The two signed kernels have different characterizations when both matrix indices
range over the integers. The forward generating functions are ordinary power
series. The bilateral absolute-convergence condition tests positive real radii.
The final two conclusions use natural matrix indices but still take the original
sequence on all integers, so its negative terms contribute to the Toeplitz part.
-/

namespace OMA.S_mo_396914

namespace HankelMinors


def TN {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] (M : ι → κ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ (rows : Fin k → ι) (cols : Fin k → κ),
    StrictMono rows → StrictMono cols → 0 ≤ Matrix.det (fun i j => M (rows i) (cols j))

def plus (a : ℤ → ℝ) (i j : ℤ) : ℝ := a (i+j)+a (i-j)

def minus (a : ℤ → ℝ) (i j : ℤ) : ℝ := a (i+j)-a (i-j)

end HankelMinors

namespace HankelPlain


def hankel (a : ℤ → ℝ) (i j : ℤ) : ℝ := a (i+j)

end HankelPlain

namespace HankelOneSided
open HankelMinors

def posKernel (a : ℤ → ℝ) (i j : ℕ) := plus a i j

def negKernel (a : ℤ → ℝ) (i j : ℕ) := minus a i j

noncomputable def exampleSeq (i : ℤ) : ℝ := 1+2^i

end HankelOneSided

open HankelMinors HankelOneSided
theorem main :
    (∀ a : ℤ → ℝ, TN (plus a) ↔ ∃ r A B : ℝ, 1≤r ∧ 0≤A ∧ 0≤B ∧
      (∀ i : ℤ, a i=A*r^i+B*r^(-i)) ∧
      ∀ z : ℝ, |r*z|<1 → |r⁻¹*z|<1 →
        HasSum (fun n : ℕ => a (n:ℤ)*z^n) (A/(1-r*z)+B/(1-r⁻¹*z))) ∧
    (∀ a : ℤ → ℝ, TN (minus a) ↔ (∀ i : ℤ, a (i+2)=a i) ∧
      ∀ z : ℝ, |z|<1 → HasSum (fun n : ℕ => a (n:ℤ)*z^n) ((a 0+a 1*z)/(1-z^2))) ∧
    (∀ a : ℤ → ℝ, (∃ i, a i≠0) →
      (TN (HankelPlain.hankel a) ∨ TN (plus a) ∨ TN (minus a)) →
      ∀ z : ℝ, 0<z → ¬Summable (fun i : ℤ => |a i| * z^i)) ∧
    (∀ (c A B r : ℝ) (a : ℤ → ℝ), 0≤c → 0≤B → 1<r →
      (∀ i : ℤ, a i=c+A*r^i+B*r^(-i)) →
      ((TN (posKernel a) ∧ TN (negKernel a)) ↔ B≤A)) ∧
    (TN (posKernel exampleSeq) ∧ TN (negKernel exampleSeq) ∧
      ¬TN (plus exampleSeq) ∧ ¬TN (minus exampleSeq)) := by
  sorry

end OMA.S_mo_396914
