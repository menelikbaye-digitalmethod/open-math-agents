import OMAStatements.S_mo_384608

namespace OMA.P_mo_384608

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_384608
open scoped Topology ENNReal

def oscillates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℤ → H) (s : ℤ → Bool) (N M : ℕ) (D : Finset ℚ) (e : ℝ) : Prop :=
  ∃ i ∈ Finset.Icc N M, ∃ j ∈ Finset.Icc N M, ∃ q ∈ D,
    e < dist (sums a s i (probe q)) (sums a s j (probe q))

noncomputable def badWords {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℤ → H) (N M : ℕ) (D : Finset ℚ) (e : ℝ) : Finset (Word M) := by
  classical
  exact Finset.univ.filter (fun w => oscillates a (extendWord w) N M D e)

noncomputable def fraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℤ → H) (N M : ℕ) (D : Finset ℚ) (e : ℝ) : ℝ≥0∞ :=
  ((badWords a N M D e).card : ℝ≥0∞) * (1/2 : ℝ≥0∞)^(window M).card


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
   {Ω : Type*} [MeasurableSpace Ω] (a : ℤ → H) (X : ℤ → Ω → Bool)

private def restriction (M : ℕ) (s : ℤ → Bool) : Word M := fun i => s i.val

private lemma sums_extend (s : ℤ → Bool) {i M : ℕ} (hi : i ≤ M) :
    sums a (extendWord (restriction M s)) i = sums a s i := by
  unfold sums
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ∈ window M := by
    simp only [window, Finset.mem_Icc] at hj ⊢
    omega
  simp [wave, extendWord, hj', restriction]

private def E (N M : ℕ) (D : Finset ℚ) (e : ℝ) : Set Ω :=
  {ω | oscillates a (fun i => X i ω) N M D e}

private lemma as_words (N M : ℕ) (D : Finset ℚ) (e : ℝ) : E a X N M D e =
    (fun ω => restriction M (fun i => X i ω)) ⁻¹' (badWords a N M D e : Set (Word M)) := by
  ext ω
  classical
  change oscillates a (fun i => X i ω) N M D e ↔ restriction M (fun i => X i ω) ∈ Finset.univ.filter _
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor <;> rintro ⟨i,hi,j,hj,q,hq,h⟩ <;> refine ⟨i,hi,j,hj,q,hq,?_⟩
  · simpa only [sums_extend a _ (Finset.mem_Icc.mp hi).2, sums_extend a _ (Finset.mem_Icc.mp hj).2] using h
  · simpa only [sums_extend a _ (Finset.mem_Icc.mp hi).2, sums_extend a _ (Finset.mem_Icc.mp hj).2] using h

private lemma E_meas (hX : ∀ i, Measurable (X i)) (N M : ℕ) (D : Finset ℚ) (e : ℝ) :
    MeasurableSet (E a X N M D e) := by
  rw [as_words]
  apply (badWords a N M D e).measurableSet.preimage
  exact measurable_pi_lambda _ (fun j => hX j.val)

private lemma count_eq (μ : Measure Ω) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ (i : ℤ) (b : Bool), μ ((X i) ⁻¹' {b}) = 1/2)
    (N M : ℕ) (D : Finset ℚ) (e : ℝ) : μ (E a X N M D e) = fraction a N M D e := by
  classical
  let r (ω : Ω) := restriction M (fun i => X i ω)
  have hr : Measurable r := measurable_pi_lambda _ (fun j => hX j.val)
  have mass (w : Word M) : μ (r ⁻¹' {w}) = (1/2 : ℝ≥0∞)^(window M).card := by
    have eq : r ⁻¹' {w} = ⋂ j ∈ window M, (X j) ⁻¹' {extendWord w j} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, funext_iff, r, restriction]
      constructor
      · intro h j hj
        simpa [extendWord,hj] using h ⟨j,hj⟩
      · intro h j
        simpa [extendWord,j.property] using h j.val j.property
    rw [eq, hi.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_singleton _)]
    simp [hb]
  rw [as_words]
  change μ (r ⁻¹' (badWords a N M D e : Set (Word M))) = _
  rw [← sum_measure_preimage_singleton _ (fun w _ => (measurableSet_singleton w).preimage hr)]
  simp [fraction, mass, nsmul_eq_mul]

private def tailEvent (N : ℕ) (e : ℝ) : Set Ω :=
  ⋃ M : ℕ, ⋃ D : Finset ℚ, E a X N M D e

private theorem measure_tail (μ : Measure Ω) (N : ℕ) (e : ℝ) :
    μ (tailEvent a X N e) = ⨆ M : ℕ, ⨆ D : Finset ℚ, μ (E a X N M D e) := by
  have hm : Monotone (fun M : ℕ => ⋃ D : Finset ℚ, E a X N M D e) := by
    intro M M' h ω hω
    obtain ⟨D, i, hi, j, hj, q, hq, ht⟩ := mem_iUnion.mp hω
    exact mem_iUnion.mpr ⟨D,i,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans h⟩,
      j,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2.trans h⟩,q,hq,ht⟩
  have hD (M : ℕ) : Monotone (fun D : Finset ℚ => E a X N M D e) := by
    rintro D D' h ω ⟨i,hi,j,hj,q,hq,ht⟩
    exact ⟨i,hi,j,hj,q,h hq,ht⟩
  rw [tailEvent, hm.measure_iUnion]
  simp_rw [(hD _).measure_iUnion]

private lemma tail_anti (e : ℝ) : Antitone (fun N => tailEvent a X N e) := by
  intro N N' h ω hω
  obtain ⟨M,hM⟩ := mem_iUnion.mp hω
  obtain ⟨D,i,hi,j,hj,q,hq,ht⟩ := mem_iUnion.mp hM
  exact mem_iUnion.mpr ⟨M,mem_iUnion.mpr ⟨D,i,Finset.mem_Icc.mpr ⟨h.trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2⟩,
    j,Finset.mem_Icc.mpr ⟨h.trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩,q,hq,ht⟩⟩

private theorem cauchy_test (ω : Ω) :
    CauchySeq (sums a (fun i => X i ω)) ↔
      ∀ k : ℕ, ω ∉ ⋂ N : ℕ, tailEvent a X N (1/(k+1:ℝ)) := by
  let S := sums a (fun i => X i ω)
  have dense : DenseRange probe :=
    (Set.projIcc_surjective (show 0 ≤ 2*Real.pi by positivity)).denseRange.comp Rat.denseRange_cast continuous_projIcc
  rw [Metric.cauchySeq_iff]
  constructor
  · intro hc k hk
    obtain ⟨N,hN⟩ := hc (1/(k+1:ℝ)) (by positivity)
    obtain ⟨M,hM⟩ := mem_iUnion.mp (mem_iInter.mp hk N)
    obtain ⟨D,i,hi,j,hj,q,hq,ht⟩ := mem_iUnion.mp hM
    exact (not_lt_of_ge ((ContinuousMap.dist_le (by positivity)).mp
      (hN i (Finset.mem_Icc.mp hi).1 j (Finset.mem_Icc.mp hj).1).le (probe q))) ht
  · intro h e he
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    obtain ⟨N,hN⟩ : ∃ N, ω ∉ tailEvent a X N (1/(k+1:ℝ)) := by simpa using h k
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).mpr ?_) hk⟩
    intro t
    apply dense.induction_on (p := fun t => dist (S i t) (S j t) ≤ 1/(k+1:ℝ)) t (isClosed_le ((S i).continuous.dist (S j).continuous) continuous_const)
    intro q
    by_contra! hh
    apply hN
    exact mem_iUnion.mpr ⟨max i j, mem_iUnion.mpr ⟨{q}, i, Finset.mem_Icc.mpr ⟨hi,le_max_left _ _⟩,
      j,Finset.mem_Icc.mpr ⟨hj,le_max_right _ _⟩,q,by simp,hh⟩⟩


private lemma win_mono {i j : ℕ} (h : i ≤ j) : window i ⊆ window j := by
  intro l hl
  simp only [window, Finset.mem_Icc] at hl ⊢
  omega

private noncomputable def flip {M : ℕ} (k : ℕ) (w : Word M) : Word M := fun i =>
  if i.val ∈ window k then w i else !(w i)

private lemma flip_flip {M : ℕ} (k : ℕ) (w : Word M) : flip k (flip k w) = w := by
  funext i
  by_cases hi : i.val ∈ window k <;> simp [flip,hi]

private lemma fixed_prefix {M k r : ℕ} (hr : r ≤ k) (hk : k ≤ M) (w : Word M) :
    sums a (extendWord (flip k w)) r = sums a (extendWord w) r := by
  unfold sums
  apply Finset.sum_congr rfl
  intro j hj
  simp [wave, extendWord, win_mono (hr.trans hk) hj, flip, win_mono hr hj]

private lemma reflected_sum {M k : ℕ} (hk : k ≤ M) (w : Word M) :
    sums a (extendWord w) M + sums a (extendWord (flip k w)) M =
      sums a (extendWord w) k + sums a (extendWord w) k := by
  classical
  have hpre := fixed_prefix a (le_refl k) hk w
  nth_rw 2 [← hpre]
  unfold sums
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply (Finset.sum_subset (win_mono hk) ?_).symm
  intro j hj hnot
  ext t
  cases b : w ⟨j,hj⟩ <;> simp [wave, extendWord, flip, hj, hnot, b]

private def cross (N M : ℕ) (D : Finset ℚ) (e : ℝ) (w : Word M) (k : ℕ) : Prop :=
  N ≤ k ∧ k ≤ M ∧ ∃ q ∈ D,
    e < dist (sums a (extendWord w) k (probe q)) (sums a (extendWord w) N (probe q))

private noncomputable def first (N M : ℕ) (D : Finset ℚ) (e : ℝ) (w : Word M) : ℕ := by
  classical
  exact if h : ∃ k, cross a N M D e w k then Nat.find h else M

private lemma first_spec {N M : ℕ} {D : Finset ℚ} {e : ℝ} {w : Word M}
    (h : ∃ k, cross a N M D e w k) :
    cross a N M D e w (first a N M D e w) ∧ ∀ j, cross a N M D e w j → first a N M D e w ≤ j := by
  classical
  simp only [first, dif_pos h]
  exact ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩

private lemma crosses {N M : ℕ} {D : Finset ℚ} {e : ℝ} {w : Word M}
    (h : oscillates a (extendWord w) N M D (2*e)) : ∃ k, cross a N M D e w k := by
  obtain ⟨i,hi,j,hj,q,hq,ht⟩ := h
  let S := fun k => sums a (extendWord w) k (probe q)
  have htri := dist_triangle_right (S i) (S j) (S N)
  by_cases hiq : e < dist (S i) (S N)
  · exact ⟨i,(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,q,hq,hiq⟩
  · refine ⟨j,(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2,q,hq,?_⟩
    change 2*e < dist (S i) (S j) at ht
    change e < dist (S j) (S N)
    linarith

private lemma flip_first {N M : ℕ} {D : Finset ℚ} {e : ℝ} {w : Word M}
    (h : ∃ k, cross a N M D e w k) :
    first a N M D e (flip (first a N M D e w) w) = first a N M D e w := by
  let k := first a N M D e w
  have hs := (first_spec a h).1
  have hk : k ≤ M := hs.2.1
  have hn : N ≤ k := hs.1
  have eq (j : ℕ) (hj : j ≤ k) : cross a N M D e (flip k w) j ↔ cross a N M D e w j := by
    unfold cross
    rw [fixed_prefix a hj hk, fixed_prefix a hn hk]
  have hcross := (eq k le_rfl).mpr hs
  have hspec := first_spec a (Exists.intro k hcross)
  have hle := hspec.2 k hcross
  exact le_antisymm hle ((first_spec a h).2 _ ((eq _ hle).mp hspec.1))

private lemma reflected_terminal {N M : ℕ} {D : Finset ℚ} {e : ℝ} {w : Word M}
    (h : ∃ k, cross a N M D e w k) (hn : ¬terminal a N M D e w) :
    terminal a N M D e (flip (first a N M D e w) w) := by
  let k := first a N M D e w
  obtain ⟨hnk,hkm,q,hq,ht⟩ := (first_spec a h).1
  have hnM := hnk.trans hkm
  refine ⟨hnM,q,hq,?_⟩
  let S (j : ℕ) := sums a (extendWord w) j (probe q)
  let R (j : ℕ) := sums a (extendWord (flip k w)) j (probe q)
  have hsum : S M + R M = S k + S k := congrArg (fun g : C(Time,H) => g (probe q)) (reflected_sum a hkm w)
  have hN : R N = S N := congrArg (fun g : C(Time,H) => g (probe q)) (fixed_prefix a hnk hkm w)
  rw [dist_eq_norm] at ht ⊢
  have ht' : e < ‖S k - S N‖ := ht
  have hsmall : ‖S M - S N‖ ≤ e := not_lt.mp (fun hh => hn ⟨hnM,q,hq,by simpa only [dist_eq_norm] using hh⟩)
  change e < ‖R M - R N‖
  rw [hN]
  by_contra! hsmall'
  have eq : (2:ℂ) • (S k - S N) = (S M - S N) + (R M - S N) := by
    rw [two_smul]
    calc
      (S k - S N) + (S k - S N) = (S k + S k) - (S N + S N) := by abel
      _ = (S M + R M) - (S N + S N) := by rw [hsum]
      _ = _ := by abel
  have hbound := norm_add_le (S M - S N) (R M - S N)
  rw [← eq, norm_smul] at hbound
  norm_num at hbound
  linarith

private lemma card_bound (N M : ℕ) (D : Finset ℚ) (e : ℝ) :
    (badWords a N M D (2*e)).card ≤ 2*(terminalWords a N M D e).card := by
  classical
  let B := badWords a N M D (2*e)
  let T := terminalWords a N M D e
  let pred := terminal a N M D e
  let F (w : Word M) := flip (first a N M D e w) w
  have bmem {w : Word M} (hw : w ∈ B) : ∃ k, cross a N M D e w k :=
    crosses a (by simpa [B,badWords] using hw)
  have h₁ : (B.filter pred).card ≤ T.card := Finset.card_le_card (by
    intro w hw
    simpa [T,terminalWords] using (Finset.mem_filter.mp hw).2)
  have h₂ : (B.filter (fun w => ¬ pred w)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn F
    · intro w hw
      obtain ⟨hB,hn⟩ := Finset.mem_filter.mp hw
      simpa [T,terminalWords,F] using reflected_terminal a (bmem hB) hn
    · intro w hw w' hw' heq
      have inv (v : Word M) (hv : v ∈ B) : F (F v) = v := by
        unfold F
        rw [flip_first a (bmem hv), flip_flip]
      exact (inv w (Finset.mem_filter.mp hw).1).symm.trans ((congrArg F heq).trans (inv w' (Finset.mem_filter.mp hw').1))
  have sum := Finset.card_filter_add_card_filter_not (s := B) pred
  change B.card ≤ 2*T.card
  omega

private lemma fractions (N M : ℕ) (D : Finset ℚ) (e : ℝ) :
    terminalFraction a N M D e ≤ fraction a N M D e ∧ fraction a N M D (2*e) ≤ 2*terminalFraction a N M D e := by
  classical
  constructor
  · unfold fraction terminalFraction
    gcongr
    intro w hw
    obtain ⟨hNM,q,hq,ht⟩ : terminal a N M D e w := by simpa [terminalWords] using hw
    simp only [badWords,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨M,Finset.mem_Icc.mpr ⟨hNM,le_rfl⟩,N,Finset.mem_Icc.mpr ⟨le_rfl,hNM⟩,q,hq,ht⟩
  · unfold fraction terminalFraction
    rw [← mul_assoc]
    gcongr
    exact_mod_cast card_bound a N M D e

private lemma criteria :
    (∀ k : ℕ, (⨅ N : ℕ, ⨆ M : ℕ, ⨆ D : Finset ℚ, fraction a N M D (1/(k+1:ℝ))) = 0) ↔
    (∀ k : ℕ, (⨅ N : ℕ, ⨆ M : ℕ, ⨆ D : Finset ℚ, terminalFraction a N M D (1/(k+1:ℝ))) = 0) := by
  constructor
  · intro h k
    apply le_zero_iff.mp
    rw [← h k]
    exact iInf_mono fun N => iSup_mono fun M => iSup_mono fun D => (fractions a N M D _).1
  · intro h k
    let l := 2*k+1
    have hl : 1/(k+1:ℝ) = 2*(1/(l+1:ℝ)) := by dsimp [l]; push_cast; field_simp; ring
    rw [hl]
    apply le_zero_iff.mp
    calc
      _ ≤ ⨅ N : ℕ, ⨆ M : ℕ, ⨆ D : Finset ℚ, 2*terminalFraction a N M D (1/(l+1:ℝ)) :=
        iInf_mono fun N => iSup_mono fun M => iSup_mono fun D => (fractions a N M D _).2
      _ = 2*(⨅ N : ℕ, ⨆ M : ℕ, ⨆ D : Finset ℚ, terminalFraction a N M D (1/(l+1:ℝ))) := by
        simp_rw [← ENNReal.mul_iSup, ← ENNReal.mul_iInf_of_ne (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)]
      _ = 0 := by rw [h, mul_zero]

end OMA.P_mo_384608

open OMA.S_mo_384608 OMA.P_mo_384608 MeasureTheory ProbabilityTheory Set Filter in
open scoped Topology ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_384608.main := by
  intro H _ _ _ a Ω _ μ _ X hX hind hb
  have calcMeasure (k : ℕ) : μ (⋂ N, tailEvent a X N (1/(k+1:ℝ))) =
      ⨅ N : ℕ, ⨆ M : ℕ, ⨆ D : Finset ℚ, fraction a N M D (1/(k+1:ℝ)) := by
    rw [(tail_anti a X _).measure_iInter (fun N => (MeasurableSet.iUnion (fun M =>
      MeasurableSet.iUnion (fun D => E_meas a X hX N M D _))).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    simp_rw [measure_tail a X μ, count_eq a X μ hX hind hb]
  have conv (ω : Ω) : (∃ F : C(Time,H), Tendsto (sums a (fun i => X i ω)) atTop (𝓝 F)) ↔ CauchySeq (sums a (fun i => X i ω)) := ⟨fun ⟨_,h⟩ => h.cauchySeq, cauchySeq_tendsto_of_complete⟩
  rw [← criteria a]
  simp_rw [conv, cauchy_test a X, ae_all_iff, ← calcMeasure, ae_iff]
  simp [Set.ofPred_forall]

