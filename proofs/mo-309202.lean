import OMAStatements.S_mo_309202
import Mathlib

open Set

private structure P where n : ℕ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309202.main) := by
  classical
  intro h
  let B := {f : P → ℝ // ∃ C, ∀ x, |f x| ≤ C}
  let ev : P → B → ℝ := fun x f => f.1 x
  let _ : UniformSpace P := UniformSpace.comap ev inferInstance
  have hi : IsUniformInducing ev := ⟨rfl⟩
  have ht (f : P → ℝ) (hb : ∃ C, ∀ x, |f x| ≤ C) : UniformContinuous f :=
    uniformContinuous_pi.1 hi.uniformContinuous ⟨f, hb⟩
  have : DiscreteTopology P := discreteTopology_iff_isOpen_singleton.2 fun x => by
    let d (y : P) : ℝ := if y = x then 0 else 1
    have hd : d ⁻¹' Iio (2⁻¹ : ℝ) = {x} := Set.ext fun y => by by_cases hy : y = x <;> norm_num [d, hy]
    exact hd ▸ isOpen_Iio.preimage (ht d ⟨1, fun y => by by_cases hy : y = x <;> simp [d, hy]⟩).continuous
  have hK : IsCompact (univ.pi fun f : B => Icc (-f.2.choose) f.2.choose) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hSub : range ev ⊆ univ.pi fun f : B => Icc (-f.2.choose) f.2.choose := by
    rintro _ ⟨x, rfl⟩ f _; exact abs_le.1 (f.2.choose_spec x)
  have hTB : TotallyBounded (univ : Set P) := (totallyBounded_image_iff hi).1 <| by
    rw [image_univ]; exact hK.totallyBounded.subset hSub
  let num (x : P) : ℝ := x.n
  have hI : TotallyBounded (range num) := image_univ (f := num) ▸ hTB.image (h P (fun f _ => ht f) num continuous_of_discreteTopology)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hI.isBounded
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have := hR (mem_range_self ⟨k⟩)
  simp [num, Metric.mem_closedBall] at this
  linarith
