import OMAStatements.S_mo_29563
import Mathlib

namespace OMA.P29563

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_29563

/-- The random vector `(X i)_{i in F}`. -/
def vec {Ω : Type} (X : ℕ → Ω → ℂ) (F : Finset ℕ) : Ω → (F → ℂ) := fun ω i => X i ω

lemma comap_X_le_vec {Ω : Type} (X : ℕ → Ω → ℂ) {G : Finset ℕ} {i : ℕ} (hi : i ∈ G) :
    MeasurableSpace.comap (X i) inferInstance ≤
      MeasurableSpace.comap (vec X G) inferInstance := by
  have h : X i = (fun g : G → ℂ => g ⟨i, hi⟩) ∘ vec X G := rfl
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

lemma comap_vec_le_vec {Ω : Type} (X : ℕ → Ω → ℂ) {F G : Finset ℕ} (hFG : F ⊆ G) :
    MeasurableSpace.comap (vec X F) inferInstance ≤
      MeasurableSpace.comap (vec X G) inferInstance := by
  have h : vec X F = (fun (g : G → ℂ) (i : F) => g ⟨i, hFG i.2⟩) ∘ vec X G := rfl
  rw [h, ← MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_mono (Measurable.comap_le ?_)
  exact measurable_pi_lambda _ fun i => measurable_pi_apply _

lemma key {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℂ)
    (hind : ∀ j, 1 ≤ j → ∀ F : Finset ℕ, (∀ i ∈ F, 1 ≤ i) → 2 * j - 1 ∉ F →
        IndepFun (X (2 * j - 1)) (fun ω (i : F) => X i ω) P)
    (f : ℕ → Set Ω) (s : Finset ℕ) :
    (∀ i ∈ s, Odd i) → (∀ i ∈ s, MeasurableSet[MeasurableSpace.comap (X i) inferInstance] (f i)) →
    ∀ (F : Finset ℕ) (T : Set Ω), (∀ i ∈ F, 1 ≤ i) → Disjoint s F →
      MeasurableSet[MeasurableSpace.comap (vec X F) inferInstance] T →
      P ((⋂ i ∈ s, f i) ∩ T) = (∏ i ∈ s, P (f i)) * P T := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ F T _ _ _; simp
  | @insert o s ho ih =>
    intro hodd hf F T hF hdisj hT
    have hoddo : Odd o := hodd o (Finset.mem_insert_self o s)
    obtain ⟨k, hk⟩ := hoddo
    have hs_odd : ∀ i ∈ s, Odd i := fun i hi => hodd i (Finset.mem_insert_of_mem hi)
    have hs_f : ∀ i ∈ s, MeasurableSet[MeasurableSpace.comap (X i) inferInstance] (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hdisj' : Disjoint s F := Finset.disjoint_of_subset_left (Finset.subset_insert o s) hdisj
    have hoF : o ∉ F := Finset.disjoint_left.1 hdisj (Finset.mem_insert_self o s)
    set G := s ∪ F with hG
    have hGpos : ∀ i ∈ G, 1 ≤ i := by
      intro i hi
      rcases Finset.mem_union.1 hi with h | h
      · obtain ⟨m, hm⟩ := hs_odd i h; omega
      · exact hF i h
    have hoG : o ∉ G := by
      intro h
      rcases Finset.mem_union.1 h with h | h
      · exact ho h
      · exact hoF h
    have hR : MeasurableSet[MeasurableSpace.comap (vec X G) inferInstance]
        ((⋂ i ∈ s, f i) ∩ T) := by
      refine MeasurableSet.inter ?_ ?_
      · refine Finset.measurableSet_biInter _ fun i hi => ?_
        exact comap_X_le_vec X (Finset.mem_union_left F hi) _ (hs_f i hi)
      · exact comap_vec_le_vec X Finset.subset_union_right _ hT
    have h2 : 2 * (k + 1) - 1 = o := by omega
    have hI := hind (k + 1) (by omega) G hGpos (by rw [h2]; exact hoG)
    rw [h2] at hI
    have hfo := hf o (Finset.mem_insert_self o s)
    have hmul := (IndepFun_iff _ _ _).1 hI (f o) ((⋂ i ∈ s, f i) ∩ T) hfo hR
    have hset : (⋂ i ∈ insert o s, f i) ∩ T = f o ∩ ((⋂ i ∈ s, f i) ∩ T) := by
      rw [Finset.set_biInter_insert, Set.inter_assoc]
    rw [hset, hmul, ih hs_odd hs_f F T hF hdisj' hT, Finset.prod_insert ho, mul_assoc]

lemma meas_sum {Ω : Type} [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (c : ℕ → ℝ) (g : ℕ → ℕ)
    (hX : ∀ j, 1 ≤ j → Measurable (X (g j))) (N : ℕ) :
    Measurable (fun ω => ∑ j ∈ Finset.Icc 1 N, (c (g j) : ℂ) * X (g j) ω) := by
  refine Finset.measurable_sum _ fun j hj => ?_
  exact (hX j (Finset.mem_Icc.1 hj).1).const_mul _

lemma meas_lim {Ω : Type} [MeasurableSpace Ω] (f : ℕ → Ω → ℂ) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω => limUnder atTop (fun n => f n ω)) :=
  (StronglyMeasurable.limUnder (fun n => (hf n).stronglyMeasurable)).measurable

lemma split {Ω : Type} (X : ℕ → Ω → ℂ) (c : ℕ → ℝ) (N : ℕ) (ω : Ω) :
    sA X c (2 * N) ω = sB1 X c N ω + sB2 X c N ω := by
  induction N with
  | zero => simp [sA, sB1, sB2]
  | succ N ih =>
    have e1 : sA X c (2 * (N + 1)) ω =
        sA X c (2 * N) ω + (c (2 * N + 1) : ℂ) * X (2 * N + 1) ω
          + (c (2 * N + 2) : ℂ) * X (2 * N + 2) ω := by
      simp only [sA]
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
    have e2 : sB1 X c (N + 1) ω = sB1 X c N ω + (c (2 * N + 1) : ℂ) * X (2 * N + 1) ω := by
      simp only [sB1]
      rw [Finset.sum_Icc_succ_top (by omega)]
      congr 3
    have e3 : sB2 X c (N + 1) ω = sB2 X c N ω + (c (2 * N + 2) : ℂ) * X (2 * N + 2) ω := by
      simp only [sB2]
      rw [Finset.sum_Icc_succ_top (by omega), show 2 * (N + 1) = 2 * N + 2 by ring]
    rw [e1, e2, e3, ih]
    ring

/-- The sigma-algebra of `X i`. -/
noncomputable def mX {Ω : Type} (X : ℕ → Ω → ℂ) (i : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (X i) inferInstance

/-- The sigma-algebra of the odd-index variables. -/
noncomputable def M1 {Ω : Type} (X : ℕ → Ω → ℂ) : MeasurableSpace Ω := ⨆ i ∈ {i : ℕ | Odd i}, mX X i

/-- The sigma-algebra of the even-index variables (indices at least 1). -/
noncomputable def M2 {Ω : Type} (X : ℕ → Ω → ℂ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i : ℕ | Even i ∧ 1 ≤ i}, mX X i

end OMA.P29563

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_29563 OMA.P29563 in
theorem OMA.solution : type_of% @OMA.S_mo_29563.main := by
  intro Ω mΩ P _ X c hXm _ _ _ _ hind hA hB1
  classical
  refine ⟨?_, ?_⟩
  · filter_upwards [hA, hB1] with ω ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    have h2 : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
      tendsto_atTop_atTop.2 fun m => ⟨m, fun n hn => by omega⟩
    have := (ha.comp h2).sub hb
    refine this.congr fun N => ?_
    simp only [Function.comp, split]
    ring
  · -- the sigma-algebras of the odd and of the even variables
    let S1 : Set ℕ := {i | Odd i}
    let S2 : Set ℕ := {i | Even i ∧ 1 ≤ i}
    have hM1 : M1 X ≤ mΩ := by
      refine iSup₂_le fun i hi => ?_
      obtain ⟨m, hm⟩ := (hi : Odd i)
      exact (hXm i (by omega)).comap_le
    have hM2 : M2 X ≤ mΩ :=
      iSup₂_le fun i hi => (hXm i (hi : Even i ∧ 1 ≤ i).2).comap_le
    have hpi : ∀ n, IsPiSystem {s | MeasurableSet[mX X n] s} :=
      fun n => @MeasurableSpace.isPiSystem_measurableSet Ω (mX X n)
    have hInd : Indep (M1 X) (M2 X) P := by
      refine IndepSets.indep hM1 hM2 (isPiSystem_piiUnionInter _ hpi S1)
        (isPiSystem_piiUnionInter _ hpi S2)
        (generateFrom_piiUnionInter_measurableSet (mX X) S1).symm
        (generateFrom_piiUnionInter_measurableSet (mX X) S2).symm ?_
      rw [IndepSets_iff]
      rintro t1 t2 ⟨s1, hs1, f1, hf1, rfl⟩ ⟨s2, hs2, f2, hf2, rfl⟩
      have hodd : ∀ i ∈ s1, Odd i := fun i hi => hs1 hi
      have hpos : ∀ i ∈ s2, 1 ≤ i := fun i hi => (hs2 hi).2
      have hdisj : Disjoint s1 s2 := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact (Nat.not_even_iff_odd.2 (hodd i h1)) (hs2 h2).1
      have hT : MeasurableSet[MeasurableSpace.comap (vec X s2) inferInstance]
          (⋂ i ∈ s2, f2 i) :=
        Finset.measurableSet_biInter _ fun i hi => comap_X_le_vec X hi _ (hf2 i hi)
      have k1 := key P X hind f1 s1 hodd hf1 s2 _ hpos hdisj hT
      have k2 := key P X hind f1 s1 hodd hf1 s2 Set.univ hpos hdisj MeasurableSet.univ
      rw [Set.inter_univ, measure_univ, mul_one] at k2
      rw [k1, k2]
    -- B1 is M1-measurable and B2 is M2-measurable
    have hB1m : Measurable[M1 X] (B1 X c) := by
      refine @meas_lim Ω (M1 X) _ (fun N => @meas_sum Ω (M1 X) X c (fun j => 2 * j - 1) ?_ N)
      intro j hj
      have hmem : 2 * j - 1 ∈ S1 := ⟨j - 1, by omega⟩
      exact measurable_iff_comap_le.2
        (le_iSup₂ (f := fun i (_ : i ∈ S1) => mX X i) (2 * j - 1) hmem)
    have hB2m : Measurable[M2 X] (B2 X c) := by
      refine @meas_lim Ω (M2 X) _ (fun N => @meas_sum Ω (M2 X) X c (fun j => 2 * j) ?_ N)
      intro j hj
      have hmem : 2 * j ∈ S2 := ⟨⟨j, by omega⟩, by omega⟩
      exact measurable_iff_comap_le.2
        (le_iSup₂ (f := fun i (_ : i ∈ S2) => mX X i) (2 * j) hmem)
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le hInd (measurable_iff_comap_le.1 hB1m)
      (measurable_iff_comap_le.1 hB2m)
