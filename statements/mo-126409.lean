import Mathlib

namespace OMA.S_mo_126409

noncomputable def hat {n : ℕ} [NeZero n] (h : ZMod n → Circle) : ZMod n → ℂ :=
  ZMod.dft.symm (fun j => (h j : ℂ))

noncomputable def maxSum {n : ℕ} [NeZero n] (h : ZMod n → Circle) (r : ℕ) (hr : r ≤ n) : ℝ :=
  (Finset.univ.powersetCard r).sup'
    (Finset.powersetCard_nonempty.mpr (by simpa using hr))
    (fun A : Finset (ZMod n) => ‖∑ a ∈ A, hat h a‖)

noncomputable def b (n : ℕ) [NeZero n] (r : ℕ) (hr : r ≤ n) : ℝ :=
  ⨅ h : ZMod n → Circle, maxSum h r hr

theorem main : ∀ (n : ℕ) [NeZero n] (r : ℕ) (hr : r ≤ n),
    Real.sqrt ((r : ℝ) / n) ≤ b n r hr ∧
      (n ≤ 4*r → b n r hr = Real.sqrt ((r : ℝ) / n)) := by sorry

end OMA.S_mo_126409
