import Mathlib

/-!
# FFT reduction of the truncated convolution nuclear-norm proximal problem

Source: https://mathoverflow.net/questions/433524

For each real orthogonal kernel basis Q and positive vector a, the transformed
subproblem has one explicit scalar multiplier per frequency. Its inverse DFT
gives a real signal and the reduced cost gives an upper bound. Conversely
every original objective value is approached from above by such reduced costs.
Thus minimizing the reduced function has exactly the original infimum, and a
near-optimal parameter pair recovers a near-optimal signal by inverse FFT.
-/

namespace OMA.S_mo_433524

open Matrix

abbrev Sig (n:ℕ) := ZMod n → ℝ
abbrev Ker (t:ℕ) := Matrix (Fin t) (Fin t) ℝ

noncomputable def trunc {n:ℕ} (t:ℕ) (x:Sig n) : Matrix (ZMod n) (Fin t) ℝ :=
  fun i j => x (i-(j.val:ZMod n))

noncomputable def nuclear {n:ℕ} [NeZero n] (t:ℕ) (x:Sig n) : ℝ :=
  let M := trunc t x
  let P := Matrix.posSemidef_conjTranspose_mul_self M
  ∑ j, Real.sqrt (P.1.eigenvalues j)

noncomputable def objective {n:ℕ} [NeZero n] (t:ℕ) (l:ℝ) (z x:Sig n) : ℝ :=
  nuclear t x + l/2 * ∑ i,(x i-z i)^2

noncomputable def freq {n:ℕ} [NeZero n] (x:Sig n) : ZMod n → ℂ :=
  ZMod.dft (fun i => (x i:ℂ))

noncomputable def response {n t:ℕ} [NeZero n] (Q:Ker t) (j:Fin t) (k:ZMod n) : ℂ :=
  ∑ i:Fin t,(Q i j:ℂ)*ZMod.stdAddChar (-((i.val:ZMod n)*k))

noncomputable def weight {n t:ℕ} [NeZero n] (Q:Ker t) (a:Fin t→ℝ) (k:ZMod n) : ℝ :=
  ∑ j, ‖response Q j k‖^2 / a j

noncomputable def recover {n t:ℕ} [NeZero n] (l:ℝ) (z:Sig n) (Q:Ker t) (a:Fin t→ℝ) : Sig n :=
  fun i => (ZMod.dft.symm (fun k => ((l/(l+weight Q a k):ℝ):ℂ)*freq z k) i).re

noncomputable def reduced {n t:ℕ} [NeZero n] (l:ℝ) (z:Sig n) (Q:Ker t) (a:Fin t→ℝ) : ℝ :=
  (∑ j,a j)/2 + (∑ k:ZMod n, (l*weight Q a k/(l+weight Q a k))*‖freq z k‖^2)/(2*n)

theorem main : ∀ (n t:ℕ) [NeZero n], 1 < t → t < n → ∀ (l:ℝ), 0 < l → ∀ z:Sig n,
    (∀ (Q:Ker t) (a:Fin t→ℝ), Qᵀ*Q=1 → (∀ j,0 < a j) →
      objective t l z (recover l z Q a) ≤ reduced l z Q a) ∧
    ∀ x:Sig n, ∀ e:ℝ, 0 < e → ∃ (Q:Ker t) (a:Fin t→ℝ),
      Qᵀ*Q=1 ∧ (∀ j,0 < a j) ∧ reduced l z Q a ≤ objective t l z x+e := by
  sorry

end OMA.S_mo_433524
