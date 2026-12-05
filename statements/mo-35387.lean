import Mathlib

/-! Source: https://mathoverflow.net/questions/35387 -/

namespace OMA.S_mo_35387

open ZMod

/-- The cross-spectrum between any two channels of a vector signal is the discrete Fourier transform of their cyclic cross-correlation. -/
theorem main : ∀ (N : ℕ) [NeZero N] {ι : Type*} (signal : ZMod N → ι → ℂ) (a b : ι) (k : ZMod N),
  ZMod.dft (fun lag : ZMod N => ∑ t : ZMod N, signal (t + lag) a * star (signal t b)) k =
    ZMod.dft signal k a * star (ZMod.dft signal k b) := by sorry

end OMA.S_mo_35387
