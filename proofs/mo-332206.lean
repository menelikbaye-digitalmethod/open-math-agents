import OMAStatements.S_mo_332206
import Mathlib

open MeasureTheory

theorem exists_mem_of_ae {P : ℝ → Prop} (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) {Z : Set ℝ}
    (hZ : volume Z ≠ 0) : ∃ x ∈ Z, P x := by
  by_contra hcon
  push Not at hcon
  exact hZ (measure_mono_null (fun x hx => hcon x hx) (ae_iff.1 hP))

theorem triple {A : ℝ → ℝ → Prop}
    (hA : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ), A x y)
    {Z : Set ℝ} (hZ : volume Z ≠ 0) :
    ∃ p ∈ Z, ∃ q ∈ Z, ∃ r ∈ Z, A p q ∧ A p r ∧ A q r := by
  obtain ⟨p, hpZ, hp⟩ := exists_mem_of_ae hA hZ
  obtain ⟨q, hqZ, hpq, hq⟩ := exists_mem_of_ae (hp.and hA) hZ
  obtain ⟨r, hrZ, hpr, hqr⟩ := exists_mem_of_ae (hp.and hq) hZ
  exact ⟨p, hpZ, q, hqZ, r, hrZ, hpq, hpr, hqr⟩

theorem null_level (u w : ℝ → ℝ)
    (hA : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      u x + u y = 0 ∨ u x + w y = 0 ∨ w x + u y = 0 ∨ w x + w y = 0) (a : ℝ) :
    volume {y | (u y ≠ 0 ∧ w y ≠ 0 ∧ u y + w y ≠ 0) ∧ u y = a} = 0 := by
  by_contra hZ
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := triple hA hZ
  obtain ⟨⟨hp1, hp2, hp3⟩, hp4⟩ := hp
  obtain ⟨⟨hq1, hq2, hq3⟩, hq4⟩ := hq
  obtain ⟨⟨hr1, hr2, hr3⟩, hr4⟩ := hr
  have e1 : w p + w q = 0 := by
    rcases hpq with h | h | h | h
    · exact absurd (by linarith) hp1
    · exact absurd (by linarith) hq3
    · exact absurd (by linarith) hp3
    · exact h
  have e2 : w p + w r = 0 := by
    rcases hpr with h | h | h | h
    · exact absurd (by linarith) hp1
    · exact absurd (by linarith) hr3
    · exact absurd (by linarith) hp3
    · exact h
  have e3 : w q + w r = 0 := by
    rcases hqr with h | h | h | h
    · exact absurd (by linarith) hq1
    · exact absurd (by linarith) hr3
    · exact absurd (by linarith) hq3
    · exact h
  exact hq2 (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_332206.main := by
  intro f g _ _ _ h
  rw [Measure.volume_eq_prod] at h
  have hA := Measure.ae_ae_of_ae_prod h
  have hA1 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      (f x + g x) + (f y + g y) = 0 ∨ (f x + g x) + (f y - g y) = 0 ∨
      (f x - g x) + (f y + g y) = 0 ∨ (f x - g x) + (f y - g y) = 0 := by
    filter_upwards [hA] with x hx
    filter_upwards [hx] with y hy
    rcases hy with k | k | k | k
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  have hA2 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      (f x - g x) + (f y - g y) = 0 ∨ (f x - g x) + (f y + g y) = 0 ∨
      (f x + g x) + (f y - g y) = 0 ∨ (f x + g x) + (f y + g y) = 0 := by
    filter_upwards [hA1] with x hx
    filter_upwards [hx] with y hy
    tauto
  obtain ⟨x0, hx0⟩ := hA1.exists
  have k1 := measure_eq_zero_iff_ae_notMem.1
    (null_level (fun x => f x + g x) (fun x => f x - g x) hA1 (-(f x0 + g x0)))
  have k2 := measure_eq_zero_iff_ae_notMem.1
    (null_level (fun x => f x + g x) (fun x => f x - g x) hA1 (-(f x0 - g x0)))
  have k3 := measure_eq_zero_iff_ae_notMem.1
    (null_level (fun x => f x - g x) (fun x => f x + g x) hA2 (-(f x0 + g x0)))
  have k4 := measure_eq_zero_iff_ae_notMem.1
    (null_level (fun x => f x - g x) (fun x => f x + g x) hA2 (-(f x0 - g x0)))
  filter_upwards [hx0, k1, k2, k3, k4] with y hy m1 m2 m3 m4
  by_contra hbad
  push Not at hbad
  obtain ⟨b1, b2, b3⟩ := hbad
  simp only [not_and] at m1 m2 m3 m4
  have c1 : f y + g y + (f y - g y) ≠ 0 := fun hc => b2 (by linarith)
  have c2 : f y - g y + (f y + g y) ≠ 0 := fun hc => b2 (by linarith)
  rcases hy with k | k | k | k
  · exact m1 ⟨b3, b1, c1⟩ (by linarith)
  · exact m3 ⟨b1, b3, c2⟩ (by linarith)
  · exact m2 ⟨b3, b1, c1⟩ (by linarith)
  · exact m4 ⟨b1, b3, c2⟩ (by linarith)
