import OMAStatements.S_mo_182389

open Set Filter
open scoped Topology UniformConvergence

namespace DyadicTopologies

private abbrev Circle := AddCircle (1 : ℝ)

private noncomputable def χ (j : ℕ) (n : ℤ) : Circle :=
  ((n : ℝ) / 2^(j+1) : ℝ)

private theorem early {n : ℤ} {j L : ℕ} (hj : j < L) (h : (2 : ℤ)^L ∣ n) :
    χ j n = 0 := by
  obtain ⟨m,hm⟩ := (pow_dvd_pow (2 : ℤ) (Nat.succ_le_of_lt hj)).trans h
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨m,?_⟩
  rw [hm]
  push_cast
  simp [zsmul_eq_mul]

private theorem smallTail (n : ℤ) (j : ℕ) :
    ‖χ j n‖ ≤ |(n : ℝ)| / (2:ℝ)^(j+1) := by
  have h : ‖χ j n‖ ≤ ‖(n : ℝ) / 2^(j+1)‖ := QuotientAddGroup.norm_mk_le_norm
  simpa [Real.norm_eq_abs, abs_div] using h

-- At a suitable dyadic scale, the rescaled magnitude lies between 1/4 and 1/2.
private theorem detects {n : ℤ} (hn : n ≠ 0) : ∃ j, 1/4 ≤ ‖χ j n‖ := by
  have hp : (1 : ℝ) ≤ |(n : ℝ)| := by
    exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near hp (by norm_num : (1 : ℝ) < 2)
  refine ⟨k+1,?_⟩
  have hpos : 0 < (2 : ℝ)^(k+1+1) := by positivity
  have heq := AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ))
    (x := (n : ℝ)/2^(k+1+1)) one_ne_zero
  change _ ≤ ‖(↑((n : ℝ)/2^(k+1+1)) : Circle)‖
  rw [heq.mpr (by
    rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by norm_num)]
    norm_num [pow_succ] at hhi ⊢
    linarith), abs_div, abs_of_pos hpos, le_div_iff₀ hpos]
  norm_num [pow_succ] at *
  linarith

private noncomputable def err (s : ℕ) : ℝ := 1/((s : ℝ)+1)

-- A multiple of the current denominator can approximate the given rotation.
-- Move the next endpoint far enough out that all later characters are small.
private theorem blocks {α : ℝ} (hα : Irrational α) :
    ∃ (L : ℕ → ℕ) (b : ℕ → ℤ), StrictMono L ∧
      (∀ s, (2:ℤ)^L s ∣ b s) ∧
      (∀ s, dist (b s • (α : Circle)) (α : Circle) < err s) ∧
      ∀ s j, L (s+1) ≤ j → ‖χ j (b s)‖ < err s := by
  have pick (s l : ℕ) : ∃ b : ℤ, (2:ℤ)^l ∣ b ∧
      dist (b • (α : Circle)) (α : Circle) < err s := by
    have hI := hα.natCast_mul (m := (2:ℕ)^l) (by positivity)
    have hD : DenseRange (fun m : ℤ => m • (↑((2:ℝ)^l * α) : Circle)) :=
      AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hI)
    obtain ⟨m,hm⟩ := hD.exists_dist_lt (α : Circle) (show 0 < err s by dsimp [err]; positivity)
    refine ⟨(2:ℤ)^l*m, dvd_mul_right _ _, ?_⟩
    rw [dist_comm] at hm
    have he : ((2:ℤ)^l*m) • (α : Circle) = m • (↑((2:ℝ)^l*α) : Circle) := by
      rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul]
      apply congrArg (fun x : ℝ => (x : Circle))
      simp [zsmul_eq_mul]
      ring
    rwa [he]
  choose b hb hd using pick
  have next (s l : ℕ) : ∃ m : ℕ, l < m ∧
      ∀ j, m ≤ j → ‖χ j (b s l)‖ < err s := by
    have he : 0 < err s := by dsimp [err]; positivity
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (|(b s l : ℝ)| / err s) (by norm_num : (1:ℝ)<2)
    refine ⟨max (l+1) k, by omega, ?_⟩
    intro j hj
    apply (smallTail _ _).trans_lt
    apply (div_lt_iff₀ (by positivity)).mpr
    have hk' := (div_lt_iff₀ he).mp hk
    have hh : (2:ℝ)^k ≤ 2^(j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [mul_le_mul_of_nonneg_right hh he.le]
  choose step hstep htail using next
  let L : ℕ → ℕ := Nat.rec 0 (fun s l => step s l)
  exact ⟨L, fun s => b s (L s), strictMono_nat_of_lt_succ (fun s => hstep s (L s)),
    fun s => hb s (L s), fun s => hd s (L s), fun s => htail s (L s)⟩

private noncomputable def characters (S : Set ℕ) : ℤ →+ (S →ᵤ Circle) where
  toFun n := UniformFun.ofFun (fun j : S => χ j n)
  map_zero' := by
    apply UniformFun.toFun.injective
    funext j
    change χ j 0 = 0
    simp [χ]
  map_add' n m := by
    apply UniformFun.toFun.injective
    funext j
    change χ j (n+m) = χ j n + χ j m
    simp [χ, add_div]

private noncomputable def groupTop (S : Set ℕ) : AddGroupTopology ℤ where
  toTopologicalSpace := TopologicalSpace.induced (characters S) inferInstance
  toIsTopologicalAddGroup := topologicalAddGroup_induced (characters S)

private theorem basis (S : Set ℕ) :
    (@nhds ℤ (groupTop S).toTopologicalSpace 0).HasBasis (fun ε : ℝ => 0 < ε)
      (fun ε => {n | ∀ j ∈ S, ‖χ j n‖ < ε}) := by
  change (@nhds ℤ (TopologicalSpace.induced (characters S) _) 0).HasBasis _ _
  rw [nhds_induced, map_zero]
  have H := (UniformFun.hasBasis_nhds_zero_of_basis (α := S)
    (Metric.nhds_basis_ball (x := (0 : Circle)))).comap (characters S)
  simpa only [Set.preimage_ofPred_eq, Metric.mem_ball, dist_zero_right, Subtype.forall, characters, AddMonoidHom.coe_mk, ZeroHom.coe_mk, UniformFun.toFun_ofFun] using H

private theorem separatingOpen (S : Set ℕ) : ∃ U : Set ℤ,
    (groupTop S).toTopologicalSpace.IsOpen U ∧ 0 ∈ U ∧
      ∀ n ∈ U, ∀ j ∈ S, ‖χ j n‖ < 1/4 := by
  let : TopologicalSpace ℤ := (groupTop S).toTopologicalSpace
  let V : Set ℤ := {n | ∀ j ∈ S, ‖χ j n‖ < 1/4}
  exact ⟨interior V, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr ((basis S).mem_of_mem (i := 1/4) (by norm_num)),
    fun _ h => interior_subset h⟩

-- If b tends to zero in the induced topology but rotates toward α, then an
-- open set around a contains points rotating arbitrarily near every k • α.
private theorem denseOpens {α : ℝ} (hα : Irrational α) (S : Set ℕ)
    (b : ℕ → ℤ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hχ : ∀ i j, j ∈ S → ‖χ j (b i)‖ < err (φ i))
    (hd : ∀ i, dist (b i • (α : Circle)) (α : Circle) < err (φ i)) :
    ∀ U : Set ℤ, (groupTop S).toTopologicalSpace.IsOpen U → U.Nonempty →
      Dense ((fun n : ℤ => n • (α : Circle)) '' U) := by
  let : TopologicalSpace ℤ := (groupTop S).toTopologicalSpace
  have : IsTopologicalAddGroup ℤ := (groupTop S).toIsTopologicalAddGroup
  have hε : Tendsto (fun i => err (φ i)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hb : Tendsto b atTop (𝓝 0) := by
    apply (basis S).tendsto_right_iff.mpr
    intro ε hε'
    filter_upwards [hε.eventually_lt_const hε'] with i hi j hj
    exact (hχ i j hj).trans hi
  have hrot : Tendsto (fun i => b i • (α : Circle)) atTop (𝓝 (α : Circle)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε'
    filter_upwards [hε.eventually_lt_const hε'] with i hi
    exact (hd i).trans hi
  intro U hU hne
  change IsOpen U at hU
  obtain ⟨a, ha⟩ := hne
  have hD : DenseRange (fun n : ℤ => n • (α : Circle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hα)
  apply (dense_iff_closure_eq.mpr ?_)
  apply Set.eq_univ_of_univ_subset
  rw [← hD.closure_range]
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨k,rfl⟩
  let m := k-a
  have hsrc : Tendsto (fun i => a + m • b i) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (hb.const_smul m)
  have htgt : Tendsto (fun i => a • (α : Circle) + m • (b i • (α : Circle))) atTop
      (𝓝 (k • (α : Circle))) := by
    have h := (tendsto_const_nhds (x := a • (α : Circle))).add (hrot.const_smul m)
    simpa [← add_zsmul, m, add_sub_cancel] using h
  apply mem_closure_of_tendsto htgt
  filter_upwards [hsrc.eventually (hU.mem_nhds ha)] with i hi
  exact ⟨a+m • b i, hi, by simp [add_zsmul, mul_smul]⟩

end DyadicTopologies

open DyadicTopologies in
theorem OMA.solution : type_of% @OMA.S_mo_182389.main := by
  intro α hα
  obtain ⟨L,b,hL,hdiv,hrot,htail⟩ := blocks hα
  let S : Set ℕ := {j | ∃ i : ℕ, L (2*i) ≤ j ∧ j < L (2*i+1)}
  have hout (s j : ℕ) (h : ¬ (L s ≤ j ∧ j < L (s+1))) :
      ‖χ j (b s)‖ < err s := by
    by_cases hlow : j < L s
    · rw [early hlow (hdiv s), norm_zero]
      dsimp [err]
      positivity
    · exact htail s j (by omega)
  have hodd (i j : ℕ) (hj : j ∈ S) : ‖χ j (b (2*i+1))‖ < err (2*i+1) := by
    apply hout
    obtain ⟨k,h1,h2⟩ := hj
    rintro ⟨h3,h4⟩
    by_cases hk : k ≤ i
    · have := hL.monotone (show 2*k+1 ≤ 2*i+1 by omega)
      omega
    · have := hL.monotone (show 2*i+1+1 ≤ 2*k by omega)
      omega
  have heven (i j : ℕ) (hj : j ∈ Sᶜ) : ‖χ j (b (2*i))‖ < err (2*i) := by
    exact hout _ _ (fun h => hj ⟨i,h⟩)
  refine ⟨groupTop S, groupTop Sᶜ,
    denseOpens hα S (fun i => b (2*i+1)) (fun i => 2*i+1) (by intro i j hij; dsimp; omega)
      hodd (fun i => hrot _),
    denseOpens hα Sᶜ (fun i => b (2*i)) (fun i => 2*i) (by intro i j hij; dsimp; omega)
      heven (fun i => hrot _), ?_⟩
  obtain ⟨U,hU,h0U,hχU⟩ := separatingOpen S
  obtain ⟨V,hV,h0V,hχV⟩ := separatingOpen Sᶜ
  refine ⟨U,V,hU,hV,Set.Subset.antisymm ?_ ?_⟩
  · rintro n ⟨hnU,hnV⟩
    by_contra h
    obtain ⟨j,hj⟩ := detects (show n ≠ 0 from h)
    by_cases hS : j ∈ S
    · exact (hχU n hnU j hS).not_ge hj
    · exact (hχV n hnV j hS).not_ge hj
  · exact Set.singleton_subset_iff.mpr ⟨h0U,h0V⟩
