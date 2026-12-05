import OMAStatements.S_mo_326532
import Mathlib

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326532.main) := by
  classical
  rintro ⟨A, hA, hacc⟩
  let z : ℝ → ℝ := fun _ => 0
  have hz : Function.Periodic z (2 * Real.pi) := fun _ => rfl
  have hzi : IntervalIntegrable z volume (-Real.pi) Real.pi := intervalIntegrable_const
  obtain ⟨s, hs⟩ := hA z hz hzi
  let E : Set ℝ := ⋃ a ∈ (↑s : Set ℝ), Set.range (fun n : ℤ => a + (n : ℝ) * (2 * Real.pi))
  have hEc : E.Countable := s.countable_toSet.biUnion (fun a _ => countable_range _)
  have hmem (x : ℝ) : x ∈ E ↔ ∃ a ∈ s, ∃ n : ℤ, a + (n : ℝ) * (2 * Real.pi) = x := by
    simp [E]
  have hshift (x : ℝ) : x + 2 * Real.pi ∈ E ↔ x ∈ E := by
    rw [hmem, hmem]
    constructor
    · rintro ⟨a, ha, n, hn⟩
      refine ⟨a, ha, n - 1, ?_⟩
      push_cast
      linarith
    · rintro ⟨a, ha, n, hn⟩
      refine ⟨a, ha, n + 1, ?_⟩
      push_cast
      linarith
  let g : ℝ → ℝ := fun x => if x ∈ E then 0 else 1
  have hg : Function.Periodic g (2 * Real.pi) := fun x => by simp [g, hshift]
  have hae : g =ᵐ[volume] (fun _ => (1 : ℝ)) := by
    have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ E := by
      simpa [ae_iff] using hEc.measure_zero (volume : Measure ℝ)
    filter_upwards [hnull] with x hx using if_neg hx
  have hgi : IntervalIntegrable g volume (-Real.pi) Real.pi := by
    exact (intervalIntegrable_const (c := (1 : ℝ))).congr_ae (ae_restrict_of_ae hae.symm)
  have heq : A g = A z := hs g hg hgi (fun x hx => by
    have hxe : x ∈ E := (hmem x).2 ⟨x, hx, 0, by simp⟩
    simp [g, z, hxe])
  have hint : (∫ t in (-Real.pi)..Real.pi, g t) = 2 * Real.pi := by
    calc
      _ = ∫ t in (-Real.pi)..Real.pi, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (hae.mono fun _ hx _ => hx)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have h0 := hacc z hz hzi 0
  have h1 := hacc g hg hgi 0
  simp [z] at h0
  simp [heq, hint] at h1
  linarith [(abs_le.mp h0).2, (abs_le.mp h1).1, Real.pi_gt_three]
