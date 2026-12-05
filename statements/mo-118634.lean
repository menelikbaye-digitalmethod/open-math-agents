import Mathlib

/-! # Symmetry analysis of an impossible symmetry
Source: https://mathoverflow.net/questions/118634

Character formulation over the reals (all the character values here are integers).
Use D₃h = S₃ × {±1}, C₃h = A₃ × {±1}, with the second factor the horizontal mirror.
The planar E representation is the three-point permutation representation minus its
constant line; its two parities occur with the fixed multiplicities 16 and 12.
-/
namespace OMA.S_mo_118634

abbrev S3 := Equiv.Perm (Fin 3)
abbrev D3h := S3 × ℤˣ
abbrev C3h := alternatingGroup (Fin 3) × ℤˣ

def inclusion (h : C3h) : D3h := (h.1.val, h.2)

/-- Trace on the plane of coordinate sum zero. -/
def plane (s : S3) : ℤ := ((Finset.univ.filter fun i => s i = i).card : ℤ) - 1

structure Split where
  a1p : ℕ
  a2p : ℕ
  a1d : ℕ
  a2d : ℕ

/-- Direct-sum character with the indicated A multiplicities and fixed E part. -/
def lifted (m : Split) (g : D3h) : ℤ :=
  let s : ℤ := ↑(Equiv.Perm.sign g.1)
  let p : ℤ := ↑g.2
  m.a1p + m.a2p * s + (m.a1d + m.a2d * s) * p + (16 + 12 * p) * plane g.1

/-- 16 A' + 14 A'' + 16 E' + 12 E'' on C₃h. -/
def observed (h : C3h) : ℤ :=
  16 + 14 * (h.2 : ℤ) + (16 + 12 * (h.2 : ℤ)) * plane h.1.val

/-- Is the split determined by the observed character? -/
theorem main : ∃! m : Split, ∀ h : C3h, lifted m (inclusion h) = observed h := by sorry
end OMA.S_mo_118634
