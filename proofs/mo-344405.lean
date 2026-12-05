import OMAStatements.S_mo_344405
import Mathlib

open OMA.S_mo_344405
variable {G : Type} [Fintype G] [AddCommGroup G]

private lemma shiftDF (χ u : G → ℂ) (H : ∀ x y, χ (x+y) = χ x * χ y) (a : G) :
    (∑ x, χ x * u (x+a)) = χ (-a) * dft χ u := by
  rw [dft, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro x
  change χ x * u (x+a) = χ (-a) * (χ (x+a) * u (x+a))
  rw [← mul_assoc, ← H, show -a + (x+a) = x by abel]

private lemma stenDF (χ c u : G → ℂ) (H : ∀ x y, χ (x+y) = χ x * χ y) :
    dft χ (stencil c u) = symbol c χ * dft χ u := by
  change (∑ x, χ x * ∑ a, c a * u (x+a)) = (∑ a, c a * χ (-a)) * dft χ u
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp_rw [mul_left_comm (χ _) (c a)]
  rw [← Finset.mul_sum, shiftDF χ u H a, mul_assoc]

private lemma gridDF (χ : G → ℂ) (K : G → G → ℂ) (u : G → ℂ) :
    dft χ (gridStencil K u) = ∑ a, ∑ y, χ (y-a) * K (y-a) a * u y := by
  change (∑ x, χ x * ∑ a, K x a * u (x+a)) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro x
  change χ x * (K x a * u (x+a)) =
    χ (x+a-a) * K (x+a-a) a * u (x+a)
  rw [show x + a - a = x by abel]
  ring

private lemma dfAdd (χ u v : G → ℂ) : dft χ (u+v) = dft χ u + dft χ v := by
  simp [dft, mul_add, Finset.sum_add_distrib]
private lemma dfSub (χ u v : G → ℂ) : dft χ (u-v) = dft χ u - dft χ v := by
  simp [dft, mul_sub, Finset.sum_sub_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_344405.main := by
  intro G _ _ χ h0 H
  refine ⟨fun c u => stenDF χ c u H, ?_, ?_, ?_⟩
  · intro c d u
    rw [stenDF χ c (stencil d u) H, stenDF χ d u H]
    ring
  · intro K u
    exact gridDF χ K u
  · intro A f u v
    rw [dfSub, dfSub, dfAdd, dfAdd]
    ring
