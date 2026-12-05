import OMAStatements.S_mo_212391
import Mathlib

open Set MeasureTheory Filter Topology

/-- A representative equal to one almost everywhere can vanish on a dense set. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212391.main) := by
  classical
  intro h
  let s := Ioo (0 : ℝ) 1
  let f : ℝ → ℝ := fun x => if Irrational x then 1 else 0
  have hnull : volume (range ((↑) : ℚ → ℝ)) = 0 :=
    (countable_range ((↑) : ℚ → ℝ)).measure_zero volume
  have hirr : ∀ᵐ x : ℝ ∂volume, Irrational x := by
    rw [ae_iff]
    simpa only [Irrational, not_not, setOf_mem_eq] using hnull
  have heq : (fun _ : ℝ => (1 : ℝ)) =ᵐ[volume.restrict s] f := by
    filter_upwards [ae_restrict_of_ae hirr (s := s)] with x hx
    simp [f, hx]
  have hfin : volume s ≠ ⊤ := by simp [s, Real.volume_Ioo]
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) s volume :=
    MeasureTheory.integrableOn_const hfin
  have hf : IntegrableOn f s volume := hone.congr_fun_ae heq
  obtain ⟨g, hg, hle, hlim⟩ := h f hf (by intro x hx; dsimp [f]; split <;> norm_num)
  have hnonpos (n : ℕ) (x : ℝ) (hx : x ∈ s) : g n x ≤ 0 := by
    by_contra! hxg
    have hopen : IsOpen (s ∩ {y | 0 < g n y}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const (hg n).1.continuous)
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hopen ⟨x, hx, hxg⟩
    have hqrat : ¬ Irrational (q : ℝ) := by
      intro hi
      exact hi ⟨q, rfl⟩
    have hh := hle n (q : ℝ) hq.1
    rw [show f (q : ℝ) = 0 by simp [f, hqrat]] at hh
    exact (not_lt_of_ge hh) hq.2
  have hlower (n : ℕ) : (1 : ℝ) ≤ ∫ x in s, |g n x - f x| := by
    have hgi : IntegrableOn (g n) s volume :=
      ((hg n).1.continuous.continuousOn.integrableOn_Icc (μ := volume)
        (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
    have herr : IntegrableOn (fun x => |g n x - f x|) s volume := (hgi.sub hf).abs
    have hcomp : (fun _ : ℝ => (1 : ℝ)) ≤ᵐ[volume.restrict s] (fun x => |g n x - f x|) := by
      filter_upwards [heq, ae_restrict_mem (μ := volume) (s := s) measurableSet_Ioo] with x hx hxs
      change (1 : ℝ) = f x at hx
      change (1 : ℝ) ≤ |g n x - f x|
      rw [← hx]
      have hn := hnonpos n x hxs
      rw [abs_of_nonpos (by linarith : g n x - 1 ≤ 0)]
      linarith
    have hh := integral_mono_ae (μ := volume.restrict s) hone herr hcomp
    simpa [s, MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioo] using hh
  have hz : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hlower)
  norm_num at hz
