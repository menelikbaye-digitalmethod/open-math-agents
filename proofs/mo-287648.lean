-- Credit: @zhibuzhibu
import OMAStatements.S_mo_287648

open MeasureTheory Topology
open OMA.S_mo_287648
open scoped CompactlySupported

namespace OMA.Work

theorem compact_interior_empty (K : Set (ℕ → ℕ)) (hK : IsCompact K) :
    interior K = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp isOpen_interior x hx
  obtain ⟨n, hn⟩ := I.exists_notMem
  have hfinite : ((fun y : ℕ → ℕ => y n) '' K).Finite :=
    (hK.image (continuous_apply n)).finite_of_discrete
  obtain ⟨m, hm⟩ := hfinite.exists_notMem
  let y : ℕ → ℕ := Function.update x n m
  have hy : y ∈ (I : Set ℕ).pi u := by
    intro i hi
    have hin : i ≠ n := by
      intro heq
      subst i
      exact hn hi
    simpa [y, Function.update_of_ne hin] using (hu i hi).2
  have hyK : y ∈ K := interior_subset (hsub hy)
  apply hm
  exact ⟨y, hyK, by simp [y]⟩

theorem compactlySupported_eq_zero (f : C_c(ℕ → ℕ, ℝ)) : f = 0 := by
  ext x
  change f x = 0
  by_contra hx
  have hi : x ∈ interior (tsupport f) :=
    interior_maximal (subset_tsupport f) f.continuous.isOpen_support hx
  rw [compact_interior_empty _ f.hasCompactSupport] at hi
  exact hi

theorem vague_eq_top : vagueTopology (ℕ → ℕ) = ⊤ := by
  unfold vagueTopology
  apply iInf_eq_top.mpr
  intro f
  rw [compactlySupported_eq_zero f]
  simp only [CompactlySupportedContinuousMap.zero_apply, integral_zero,
    induced_const]

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287648.main) := by
  intro h
  letI : TopologicalSpace (LocallyFiniteMeasure (ℕ → ℕ)) := vagueTopology (ℕ → ℕ)
  letI : PolishSpace (LocallyFiniteMeasure (ℕ → ℕ)) := h (ℕ → ℕ)
  let μ₀ : LocallyFiniteMeasure (ℕ → ℕ) := ⟨0, inferInstance⟩
  let μ₁ : LocallyFiniteMeasure (ℕ → ℕ) := ⟨Measure.dirac (fun _ => 0), inferInstance⟩
  have heq : μ₀ = μ₁ := by
    apply nhds_injective
    change @nhds _ (vagueTopology (ℕ → ℕ)) μ₀ =
      @nhds _ (vagueTopology (ℕ → ℕ)) μ₁
    rw [OMA.Work.vague_eq_top]
    exact nhds_top.trans nhds_top.symm
  have hm : (0 : Measure (ℕ → ℕ)) = Measure.dirac (fun _ => 0) :=
    congrArg Subtype.val heq
  exact Measure.dirac_ne_zero hm.symm
