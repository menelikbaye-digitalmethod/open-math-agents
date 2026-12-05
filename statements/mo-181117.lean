import Mathlib

/-! The convolution on a semisimple finite quantum groupoid
https://mathoverflow.net/questions/181117 -/

namespace OMA.S_mo_181117

noncomputable def matrixUnit {G : Type*} [DecidableEq G] (a : G) : G → ℂ :=
  fun x => if x = a then 1 else 0

noncomputable def delta (G : Type*) [Fintype G] : ℂ :=
  (Real.sqrt (Fintype.card G : ℝ) : ℂ)

/-- The Haar-pairing Fourier transform, normalized by the planar factor δ.
The Haar state on the function Hopf algebra is the uniform average, and
dual coordinates are evaluations on the point masses. -/
noncomputable def fourier {G : Type*} [Fintype G] (f : G → ℂ) : G → ℂ :=
  fun x => delta G / (Fintype.card G : ℂ) * f x

noncomputable def inverseFourier {G : Type*} [Fintype G] (u : G → ℂ) : G → ℂ :=
  fun x => ((Fintype.card G : ℂ) / delta G) * u x

noncomputable def dualMul {G : Type*} [Fintype G] [Group G] (u v : G → ℂ) : G → ℂ :=
  fun z => ∑ x : G, u x * v (x⁻¹ * z)

noncomputable def comul {G : Type*} [Group G] (f : G → ℂ) : G → G → ℂ :=
  fun x y => f (x * y)

/-- The proposed identity already fails in ordinary finite Hopf C*-algebras:
in the point-mass matrix basis of ℂ^G it holds for all indices precisely for
trivial G. Evaluation at an index reads its matrix-unit coefficient. -/
theorem main : ∀ (G : Type) [Fintype G] [Group G] [DecidableEq G],
    (∀ a b c : G,
      inverseFourier (dualMul (fourier (matrixUnit a)) (fourier (matrixUnit b))) c =
        delta G * star (comul (matrixUnit c) a b)) ↔ Fintype.card G = 1 := by
  sorry

end OMA.S_mo_181117
