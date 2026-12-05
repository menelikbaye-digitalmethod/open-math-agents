import OMAStatements.S_mo_330703
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_330703.main := by
  intro m n Y z
  set C : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, 0 ≤ Y i x} with hC
  have hconv : Convex ℝ C := by
    intro x hx y hy a b ha hb _ i
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hclosed : IsClosed C := by
    rw [hC, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (Y i).continuous
  have hne : C.Nonempty := ⟨0, fun i => by simp⟩
  obtain ⟨p, hpC, hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv z
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hconv hpC).1 hp
  let s : Finset (Fin m) := Finset.univ.filter (fun i => Y i p = 0)
  refine ⟨s, ?_⟩
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨅ i : s, (Y i).ker with hK
  have hpK : p ∈ K := by
    rw [hK, Submodule.mem_iInf]
    intro i
    exact (Finset.mem_filter.1 i.2).2
  have hle : ∀ v ∈ K, inner ℝ (z - p) v ≤ 0 := by
    intro v hv
    rw [hK, Submodule.mem_iInf] at hv
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin m, i ∉ s → 0 < Y i p + t * Y i v := by
      rw [eventually_all]
      intro i
      by_cases hi : i ∈ s
      · exact Eventually.of_forall fun _ h => absurd hi h
      · have hpos : 0 < Y i p := by
          rcases (hpC i).lt_or_eq with h | h
          · exact h
          · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, h.symm⟩ : i ∈ s) hi
        have hcont : Tendsto (fun t : ℝ => Y i p + t * Y i v) (𝓝 0) (𝓝 (Y i p)) := by
          have hc : Continuous (fun t : ℝ => Y i p + t * Y i v) := by fun_prop
          have := hc.tendsto (0 : ℝ)
          simpa using this
        filter_upwards [hcont.eventually_const_lt hpos] with t ht _ using ht
    obtain ⟨t, ht, htpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hmem : p + t • v ∈ C := by
      intro i
      simp only [map_add, map_smul, smul_eq_mul]
      by_cases hi : i ∈ s
      · have h1 : Y i p = 0 := (Finset.mem_filter.1 hi).2
        have h2 : Y i v = 0 := hv ⟨i, hi⟩
        rw [h1, h2]; simp
      · exact (ht i hi).le
    have := hvar _ hmem
    rw [add_sub_cancel_left, inner_smul_right] at this
    exact nonpos_of_mul_nonpos_right this htpos
  have horth : ∀ v ∈ K, inner ℝ (z - p) v = 0 := by
    intro v hv
    have h1 := hle v hv
    have h2 := hle (-v) (K.neg_mem hv)
    rw [inner_neg_right] at h2
    linarith
  have hcand : OMA.S_mo_330703.candidate Y z s = p :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hpK horth
  rw [hcand]
  refine ⟨hpC, fun x hx => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, hp]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨x, hx⟩ : C)
