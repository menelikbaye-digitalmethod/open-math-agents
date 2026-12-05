import OMAStatements.S_mo_460433

open OMA.S_mo_460433

namespace OMA.S_mo_460433

/-- A nonnegative vector is reduced if every nonzero nonnegative kernel vector
has a positive entry at a coordinate where the given vector vanishes. -/
private def reduced {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {y | y ∈ nonnegativeOrthant n ∧
    ∀ u ∈ nonnegativeOrthant n, A.mulVec u = 0 → u ≠ 0 → ∃ i, 0 < u i ∧ y i = 0}

/-- A witness with the fewest positive coordinates is reduced. -/
private lemma exists_reduced {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : x ∈ nonnegativeOrthant n) :
    ∃ y ∈ reduced A, A.mulVec y = A.mulVec x := by
  classical
  let support (v : Fin n → ℝ) := Finset.univ.filter fun i => 0 < v i
  have mem_support (v : Fin n → ℝ) (i : Fin n) : i ∈ support v ↔ 0 < v i := by
    simp [support]
  let attainable (d : ℕ) := ∃ y ∈ nonnegativeOrthant n,
    A.mulVec y = A.mulVec x ∧ (support y).card = d
  have hAttainable : ∃ d, attainable d := ⟨_, x, hx, rfl, rfl⟩
  obtain ⟨y, hy, hyA, hyCard⟩ := Nat.find_spec hAttainable
  refine ⟨y, ⟨hy, ?_⟩, hyA⟩
  intro u hu huA huNe
  by_contra! h
  have hs : (support u).Nonempty := by
    by_contra hEmpty
    apply huNe
    ext i
    have hi : i ∉ support u := fun hi => hEmpty ⟨i, hi⟩
    exact le_antisymm (le_of_not_gt (fun hiPos => hi ((mem_support u i).2 hiPos))) (hu i)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (support u) (fun i => y i / u i) hs
  have hju := (mem_support u j).1 hj
  have hjy : 0 < y j := lt_of_le_of_ne (hy j) (h j hju).symm
  let t := y j / u j
  let z := y - t • u
  have ht : 0 < t := div_pos hjy hju
  have hz : z ∈ nonnegativeOrthant n := by
    intro i
    change 0 ≤ y i - t * u i
    by_cases hi : 0 < u i
    · exact sub_nonneg.mpr ((le_div_iff₀ hi).mp (hmin i ((mem_support u i).2 hi)))
    · have hui : u i = 0 := le_antisymm (le_of_not_gt hi) (hu i)
      simpa [hui] using hy i
  have hzA : A.mulVec z = A.mulVec x := by
    simp [z, Matrix.mulVec_sub, Matrix.mulVec_smul, huA, hyA]
  have hzj : z j = 0 := by
    change y j - y j / u j * u j = 0
    rw [div_mul_cancel₀ _ hju.ne', sub_self]
  have hss : support z ⊂ support y := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i hi
      have hiz := (mem_support z i).1 hi
      change 0 < y i - t * u i at hiz
      exact (mem_support y i).2 (lt_of_le_of_lt (mul_nonneg ht.le (hu i))
        ((sub_pos.mp hiz) : t * u i < y i))
    · intro heq
      have hjz : j ∈ support z := heq.symm ▸ (mem_support y j).2 hjy
      exact (lt_irrefl (0 : ℝ)) (hzj ▸ (mem_support z j).1 hjz)
  have hleast := Nat.find_min' hAttainable
    (show attainable (support z).card from ⟨z, hz, hzA, rfl⟩)
  exact (not_lt_of_ge hleast) (hyCard ▸ Finset.card_lt_card hss)

/-- Reduced vectors form a closed set. For each kernel vector, the vanishing
condition is a finite union of coordinate hyperplanes. -/
private lemma isClosed_reduced {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed (reduced A) := by
  let K := {u ∈ nonnegativeOrthant n | A.mulVec u = 0 ∧ u ≠ 0}
  have horthant : IsClosed (nonnegativeOrthant n) := by
    have heq : nonnegativeOrthant n = ⋂ i : Fin n, {y : Fin n → ℝ | 0 ≤ y i} := by
      ext y
      simp [nonnegativeOrthant]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have heq : reduced A = nonnegativeOrthant n ∩
      ⋂ u : K, ⋃ i : {i : Fin n // 0 < u.val i}, {y : Fin n → ℝ | y i.val = 0} := by
    ext y
    simp only [reduced, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨hy, fun u => ?_⟩
      obtain ⟨i, hi, hyi⟩ := h u.val u.property.1 u.property.2.1 u.property.2.2
      exact ⟨⟨i, hi⟩, hyi⟩
    · rintro ⟨hy, h⟩
      refine ⟨hy, fun u hu huA huNe => ?_⟩
      obtain ⟨i, hi⟩ := h ⟨u, hu, huA, huNe⟩
      exact ⟨i.val, i.property, hi⟩
  rw [heq]
  exact horthant.inter (isClosed_iInter fun _ => isClosed_iUnion_of_finite fun i =>
    isClosed_eq (continuous_apply i.val) continuous_const)

private lemma reduced_smul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin n → ℝ} (hy : y ∈ reduced A) {c : ℝ} (hc : 0 ≤ c) :
    c • y ∈ reduced A := by
  refine ⟨fun i => mul_nonneg hc (hy.1 i), ?_⟩
  intro u hu huA huNe
  obtain ⟨i, hi, hyi⟩ := hy.2 u hu huA huNe
  exact ⟨i, hi, by change c * y i = 0; rw [hyi, mul_zero]⟩

/-- On the compact set of reduced unit vectors, the image norm is bounded
away from zero. Rescaling yields a bound for every reduced vector. -/
private lemma reduced_norm_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ reduced A, δ * ‖y‖ ≤ ‖A.mulVec y‖ := by
  let S := Metric.sphere (0 : Fin n → ℝ) 1 ∩ reduced A
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right (isClosed_reduced A)
  have hA : Continuous (fun y : Fin n → ℝ => A.mulVec y) := by
    refine continuous_pi fun i => ?_
    change Continuous (fun y : Fin n → ℝ => ∑ j, A i j * y j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, δ ≤ ‖A.mulVec z‖ := by
    by_cases hNonempty : S.Nonempty
    · obtain ⟨z, hz, hzmin⟩ :=
        hS.exists_isMinOn hNonempty hA.norm.continuousOn
      have hzNe : z ≠ 0 := by
        intro hz0
        have hsphere : z ∈ Metric.sphere (0 : Fin n → ℝ) 1 := hz.1
        simp [hz0] at hsphere
      have hzA : A.mulVec z ≠ 0 := by
        intro hzero
        have hzReduced : z ∈ reduced A := hz.2
        obtain ⟨i, hi, hi0⟩ := hzReduced.2 z hzReduced.1 hzero hzNe
        exact hi.ne' hi0
      exact ⟨‖A.mulVec z‖, norm_pos_iff.mpr hzA, fun w hw => hzmin hw⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hNonempty ⟨z, hz⟩).elim⟩
  obtain ⟨δ, hδpos, hδmin⟩ := hδ
  refine ⟨δ, hδpos, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · simp [hy0]
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let z := ‖y‖⁻¹ • y
  have hz : z ∈ S := by
    refine ⟨?_, reduced_smul hy (inv_nonneg.mpr hynorm.le)⟩
    rw [mem_sphere_zero_iff_norm]
    change ‖‖y‖⁻¹ • y‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hynorm.le),
      inv_mul_cancel₀ hynorm.ne']
  have h := hδmin z hz
  dsimp [z] at h
  rw [Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hynorm.le), ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hynorm).mp h

end OMA.S_mo_460433

theorem OMA.solution : type_of% @OMA.S_mo_460433.main := by
  intro k m n f B A hf hB _
  obtain ⟨δ, hδ, hbound⟩ := reduced_norm_bound A
  obtain ⟨R, hR⟩ := (hB.image hf).isBounded.exists_norm_le
  let Y := reduced A ∩ A.mulVec ⁻¹' (f '' B)
  refine ⟨Y, isBounded_iff_forall_norm_le.mpr ⟨R / δ, ?_⟩, fun _ hy => hy.1.1, ?_⟩
  · intro y hy
    exact (le_div_iff₀ hδ).mpr ((mul_comm ‖y‖ δ).trans_le
      ((hbound y hy.1).trans (hR _ hy.2)))
  · rintro b ⟨hb, x, hx, hxA⟩
    obtain ⟨y, hy, hyA⟩ := exists_reduced A hx
    have hyb := hyA.trans hxA
    exact ⟨y, ⟨hy, ⟨b, hb, hyb.symm⟩⟩, hy.1, hyb⟩
