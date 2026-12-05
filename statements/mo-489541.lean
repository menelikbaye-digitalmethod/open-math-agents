import Mathlib
/-! # Vector bundle with a Lie algebra structure
https://mathoverflow.net/questions/489541

Use the clutching presentation of a plane bundle on the circle: glue the
ends of the trivial bundle on the unit interval by (a,u) ↦ (a,-u).
A local section in this presentation is a continuous pair on the preimage
of the local domain whose endpoint values match under the gluing.
-/
namespace OMA.S_mo_489541
abbrev P := ℝ × ℝ
def twist (x : P) : P := (x.1,-x.2)
def Sec (U : Set ℝ) (s : ℝ → P) : Prop := ContinuousOn s U ∧ (0 ∈ U → 1 ∈ U → s 1 = twist (s 0))
def det (x y : P) := x.1*y.2-x.2*y.1
abbrev I := Set.Icc (0:ℝ) 1
/-- Existence of a pointwise nonabelian Lie bracket descending to local sections,
with no global frame of the underlying bundle. Pointwise real homogeneity
also applies with the scalar equal to the value of any local function. -/
theorem main : (∃ B : P → P → P,
 (∀ x y z, B (x+y) z = B x z + B y z) ∧
 (∀ (a : ℝ) x y, B (a • x) y = a • B x y) ∧
 (∀ x, B x x = 0) ∧ (∀ x y, B x y = -B y x) ∧
 (∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
 (∀ U s t, Sec U s → Sec U t → Sec U (fun r => B (s r) (t r))) ∧
 (∃ s t, Sec I s ∧ Sec I t ∧ B (s 0) (t 0) ≠ 0)) ∧
 ¬ ∃ s t, Sec I s ∧ Sec I t ∧ ∀ r ∈ I, det (s r) (t r) ≠ 0 := by sorry
end OMA.S_mo_489541
