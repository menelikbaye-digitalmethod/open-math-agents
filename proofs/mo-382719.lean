import OMAStatements.S_mo_382719

/-! Partition score vectors by the index of the last selected observation. Finite product measures reduce each piece to a one-dimensional integral. -/

section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal symmDiff
noncomputable section
namespace OMA.S_mo_382719

def pivot {n : ℕ} (q : Finset (I n) × I n) : Set (I n → ℝ) :=
  {s | ∀ j, j∈q.1 ↔ key s j ≤ key s q.2}

lemma key_inj {n : ℕ} (s : I n → ℝ) : Function.Injective (key s) := by
  intro i j h
  exact congrArg (fun v : ℝ ×ₗ I n => (ofLex v).2) h

lemma in_seg {n : ℕ} (s : I n → ℝ) (j h : I n) :
    s j ∈ segment j h (s h) ↔ key s j ≤ key s h := by
  simp only [segment,key,Prod.Lex.toLex_le_toLex]
  split_ifs with he <;> simp [he,le_iff_lt_or_eq]

lemma measurable_pivot {n : ℕ} (q : Finset (I n) × I n) : MeasurableSet (pivot q) := by
  rw [show pivot q = ⋂ j, {s : I n → ℝ | j ∈ q.1 ↔ key s j ≤ key s q.2} by ext; simp [pivot]]
  apply MeasurableSet.iInter (f:=fun j => {s : I n → ℝ | j ∈ q.1 ↔ key s j ≤ key s q.2})
  intro j
  have h : MeasurableSet {s : I n → ℝ | key s j ≤ key s q.2} := by
    simp only [key,Prod.Lex.toLex_le_toLex]
    by_cases hj : j≤q.2
    · simp only [hj,and_true,←le_iff_lt_or_eq]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · simp only [hj,and_false,or_false]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  by_cases h' : j∈q.1
  · simpa [h'] using h
  · simp only [h', false_iff]; exact h.compl

lemma pivot_nearest {n : ℕ} {s : I n → ℝ} {B : Finset (I n)} {h : I n}
    (e : s∈pivot (B,h)) : Nearest s B.card B := by
  refine ⟨rfl,fun i hi j hj => ?_⟩
  exact lt_of_le_of_lt ((e i).mp hi) (lt_of_not_ge (fun hh => hj ((e j).mpr hh)))

lemma nearest_pivot {n m : ℕ} {s : I n → ℝ} {B : Finset (I n)}
    (hn : Nearest s m B) (hb : B.Nonempty) : ∃ h∈B, s∈pivot (B,h) := by
  obtain ⟨h,hh,hmax⟩ := B.exists_max_image (key s) hb
  refine ⟨h,hh,fun j => ⟨fun hj => hmax j hj,fun hj => ?_⟩⟩
  by_contra he
  exact (hn.2 h hh j he).not_ge hj

lemma nearest_unique {n m : ℕ} {s : I n → ℝ} {B C : Finset (I n)}
    (hB : Nearest s m B) (hC : Nearest s m C) : B=C := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [hB.1,hC.1])
  intro i hi
  by_contra hi'
  obtain ⟨j,hj,hj'⟩ : ∃ j∈C,j∉B := by
    by_contra! h
    have he : C=B := Finset.eq_of_subset_of_card_le (fun j hj => h j hj) (by rw [hB.1,hC.1])
    exact hi' (he ▸ hi)
  exact (hB.2 i hi j hj').not_ge (hC.2 j hj i hi').le

lemma bad_decomp {n m t : ℕ} (A : Finset (I n)) (hA : A.card=m) (ht : 0<t) :
    bad A m t = ⋃ q ∈ cuts A m t, pivot q := by
  classical
  ext s
  simp only [Set.mem_iUnion, cuts,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨B,hn,hD⟩
    have hb : B.Nonempty := by
      by_contra! h; have hm := hn.1; rw [h,Finset.card_empty] at hm
      have ha : A=∅ := card_eq_zero.mp (by omega)
      simp [h,ha] at hD; omega
    obtain ⟨h,hh,hp⟩ := nearest_pivot hn hb
    exact ⟨(B,h),⟨hn.1,hD,hh⟩,hp⟩
  · rintro ⟨⟨B,h⟩,⟨hc,hd,_⟩,hp⟩
    exact ⟨B,hc ▸ pivot_nearest hp,hd⟩

lemma pivot_disjoint {n m t : ℕ} (A : Finset (I n)) :
    Set.PairwiseDisjoint (cuts A m t : Set (Finset (I n) × I n)) (@pivot n) := by
  classical
  rintro ⟨B,i⟩ hb ⟨C,j⟩ hc hne
  simp [cuts] at hb hc
  apply Set.disjoint_left.mpr
  intro s hs hs'
  have he := nearest_unique (m:=m) (hb.1 ▸ pivot_nearest hs) (hc.1 ▸ pivot_nearest hs')
  subst C
  have eij := (hs' i).mp hb.2.2
  have eji := (hs j).mp hc.2.2
  exact hne (Prod.ext rfl (key_inj s (le_antisymm eij eji)))

lemma bad_measurable {n m t : ℕ} (A : Finset (I n)) (hA : A.card=m) (ht : 0<t) :
    MeasurableSet (bad A m t) := by
  rw [bad_decomp A hA ht]
  exact (cuts A m t).measurableSet_biUnion (fun q _ => measurable_pivot q)

end OMA.S_mo_382719
end

section
open Finset
noncomputable section
namespace OMA.S_mo_382719
lemma nearest_exists {n m : ℕ} (s : I n → ℝ) (hm : m ≤ n+1) : ∃! B, Nearest s m B := by
  classical
  suffices hh : ∃ B, Nearest s m B by
    obtain ⟨B,hB⟩ := hh
    exact ⟨B,hB,fun C hC => nearest_unique hC hB⟩
  induction m with
  | zero => exact ⟨∅,by simp [Nearest]⟩
  | succ m ih =>
    obtain ⟨B,hB⟩ := ih (by omega)
    have hbc : Bᶜ.Nonempty := by
      rw [←Finset.card_pos, Finset.card_compl,hB.1]
      simpa [I] using Nat.sub_pos_of_lt (show m<n+1 by omega)
    obtain ⟨j,hj,hmin⟩ := Bᶜ.exists_min_image (key s) hbc
    have hjb := Finset.mem_compl.mp hj
    refine ⟨insert j B,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hjb,hB.1]
    · intro i hi k hk
      simp only [Finset.mem_insert,not_or] at hk
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact lt_of_le_of_ne (hmin k (Finset.mem_compl.mpr hk.2))
          (fun he => hk.1 ((key_inj s he).symm))
      · exact hB.2 i hi k hk.2
end OMA.S_mo_382719
end

section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal symmDiff
noncomputable section
namespace OMA.S_mo_382719

lemma pivot_mass {n : ℕ} (law : I n → Measure ℝ) [∀ i, IsProbabilityMeasure (law i)]
    (B : Finset (I n)) (h : I n) (hh : h∈B) :
    (Measure.pi law) (pivot (B,h)) = mass law B h := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : I n => ℝ) h).symm
  have mp := (measurePreserving_piFinSuccAbove law h).symm
  rw [←mp.map_eq, e.map_apply, Measure.prod_apply ((measurable_pivot _).preimage e.measurable)]
  apply lintegral_congr
  intro r
  have he : Prod.mk r ⁻¹' (e ⁻¹' pivot (B,h)) =
      Set.univ.pi (fun j : Fin n => side B (h.succAbove j) h r) := by
    ext xs
    change (∀ k, k∈B ↔ key (h.insertNth r xs) k ≤ key (h.insertNth r xs) h) ↔ _
    rw [h.forall_iff_succAbove]
    simp only [hh, le_refl, iff_self, true_and, Set.mem_univ_pi, ←in_seg,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    apply forall_congr'
    intro j
    by_cases hj : h.succAbove j ∈ B <;> simp [side,hj]
  rw [he,Measure.pi_pi]

lemma exactRisk {n m t : ℕ} (law : I n → Measure ℝ) [∀ i, IsProbabilityMeasure (law i)]
    (A : Finset (I n)) (hA : A.card=m) (ht : 0<t) :
    (Measure.pi law) (bad A m t) = ∑ q ∈ cuts A m t, mass law q.1 q.2 := by
  rw [bad_decomp A hA ht, measure_biUnion_finset (pivot_disjoint A) (fun q _ => measurable_pivot q)]
  apply Finset.sum_congr rfl
  rintro ⟨B,h⟩ hp
  exact pivot_mass law B h (by simp [cuts] at hp; exact hp.2.2)

instance radiusProb {d : ℕ} (μ : V d) : IsProbabilityMeasure (radiusLaw μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma gaussian_eq {n d m t : ℕ} (μ : I n → V d) (A : Finset (I n)) (hA : A.card=m) (ht : 0<t) :
    gaussianRisk μ A m t = (Measure.pi (fun i => radiusLaw (μ i))) (bad A m t) := by
  let p := fun i (z : V d) => ‖μ i+z‖
  have hf (i : I n) : Measurable (p i) := by dsimp [p]; fun_prop
  have hg : Measurable (fun z : I n → V d => fun i => p i (z i)) :=
    measurable_pi_lambda _ (fun i => (hf i).comp (measurable_pi_apply i))
  let ν := fun _ : I n => stdGaussian (V d)
  let _ : ∀ i, SigmaFinite ((ν i).map (p i)) := fun i => (inferInstance : SigmaFinite (radiusLaw (μ i)))
  change (Measure.pi ν) ((fun z : I n → V d => fun i => p i (z i)) ⁻¹' bad A m t) = _
  rw [←Measure.map_apply hg (bad_measurable _ hA ht),
    Measure.pi_map_pi (μ:=ν) (f:=p) (fun i => (hf i).aemeasurable)]
  rfl

end OMA.S_mo_382719
end

section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal symmDiff
noncomputable section
namespace OMA.S_mo_382719

def covers {n : ℕ} (G : Finset (I n)) (k : ℕ) (X : Set ℝ) : Set (I n → ℝ) :=
  ⋃ T ∈ G.powersetCard k, (T : Set (I n)).pi (fun _ => X)

lemma covers_bound {n : ℕ} (law : I n → Measure ℝ) [∀ i, IsProbabilityMeasure (law i)]
    (G : Finset (I n)) (k : ℕ) (X : Set ℝ) :
    (Measure.pi law) (covers G k X) ≤ subsetBound law G k X := by
  unfold covers subsetBound
  exact (measure_biUnion_finset_le _ _).trans_eq (Finset.sum_congr rfl (fun _ _ =>
    Measure.pi_pi_finset _ _ _))

lemma mem_covers {n k : ℕ} {G S : Finset (I n)} {X : Set ℝ} {s : I n → ℝ}
    (h : S ⊆ G) (hc : k ≤ S.card) (hs : ∀ j∈S, s j ∈ X) : s∈covers G k X := by
  obtain ⟨T,hT,hk⟩ := Finset.exists_subset_card_eq hc
  simp only [covers, Set.mem_iUnion, Finset.mem_powersetCard]
  exact ⟨T, ⟨hT.trans h,hk⟩,fun i hi => hs i (hT hi)⟩

lemma bad_subset {n m t : ℕ} (A : Finset (I n)) (hA : A.card=m) (r : ℝ) :
    bad A m t ⊆ covers A ((t+1)/2) (Ioi r) ∪ covers Aᶜ ((t+1)/2) (Iic r) := by
  rintro s ⟨B,hB,hd⟩
  have he := Finset.card_sdiff_comm (hA.trans hB.1.symm)
  rw [Finset.symmDiff_def] at hd
  have hu := Finset.card_union_le (A \ B) (B \ A)
  have h1 : (t+1)/2 ≤ (A \ B).card := by omega
  have h2 : (t+1)/2 ≤ (B \ A).card := by omega
  by_cases h : ∀ i∈B, s i ≤ r
  · right
    exact mem_covers (fun j hj => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2) h2
      (fun j hj => h j (Finset.mem_sdiff.mp hj).1)
  · push Not at h
    obtain ⟨i,hi,hr⟩ := h
    left
    apply mem_covers Finset.sdiff_subset h1
    intro j hj
    have hlt := hB.2 i hi j (Finset.mem_sdiff.mp hj).2
    simp only [key, Prod.Lex.toLex_lt_toLex] at hlt
    rcases hlt with hij | ⟨hij,_⟩ <;> exact lt_of_lt_of_le hr (by grind)

lemma tail_bound {n m t : ℕ} (law : I n → Measure ℝ) [∀ i, IsProbabilityMeasure (law i)]
    (A : Finset (I n)) (hA : A.card=m) (r : ℝ) :
    (Measure.pi law) (bad A m t) ≤ subsetBound law A ((t+1)/2) (Ioi r) +
      subsetBound law Aᶜ ((t+1)/2) (Iic r) :=
  (measure_mono (bad_subset A hA r)).trans ((measure_union_le _ _).trans
    (add_le_add (covers_bound ..) (covers_bound ..)))

end OMA.S_mo_382719
end

section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal symmDiff
noncomputable section
namespace OMA.S_mo_382719

lemma cover_lower {n m t : ℕ} (A G H : Finset (I n)) (hA : A.card=m)
    (hG : G ⊆ A) (hH : H ⊆ Aᶜ) (cg : (t+1)/2 ≤ G.card) (ch : (t+1)/2 ≤ H.card) (r : ℝ) :
    ((G : Set (I n)).pi (fun _ => Ioi r)) ∩ ((H : Set (I n)).pi (fun _ => Iic r)) ⊆ bad A m t := by
  rintro s ⟨sg,sh⟩
  have hm : m≤n+1 := by simpa [←hA,I] using Finset.card_le_univ A
  obtain ⟨B,hB,_⟩ := nearest_exists s hm
  have he := Finset.card_sdiff_comm (hA.trans hB.1.symm)
  refine ⟨B,hB,?_⟩
  rw [Finset.symmDiff_def,Finset.card_union_of_disjoint (show Disjoint (A \ B) (B \ A) by
    exact Finset.disjoint_left.mpr fun i hi hi' => (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hi').1)]
  by_cases hb : H ⊆ B
  · have ha : H ⊆ B \ A := fun i hi => Finset.mem_sdiff.mpr ⟨hb hi,Finset.mem_compl.mp (hH hi)⟩
    have hc := Finset.card_le_card ha
    omega
  · obtain ⟨i,hi,hib⟩ := Finset.not_subset.mp hb
    have ha : G ⊆ A \ B := by
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨hG hj,fun hjb => ?_⟩
      have hlt := hB.2 j hjb i hib
      have hh : s i ≤ r := sh i hi
      have hg : r < s j := sg j hj
      simp only [key,Prod.Lex.toLex_lt_toLex] at hlt
      grind
    have hc := Finset.card_le_card ha
    omega

lemma tail_lower {n m t : ℕ} (law : I n → Measure ℝ) [∀ i, IsProbabilityMeasure (law i)]
    (A G H : Finset (I n)) (hA : A.card=m) (hG : G ⊆ A) (hH : H ⊆ Aᶜ)
    (cg : (t+1)/2 ≤ G.card) (ch : (t+1)/2 ≤ H.card) (r : ℝ) :
    (∏ i ∈ G, law i (Ioi r)) * (∏ i ∈ H, law i (Iic r)) ≤ (Measure.pi law) (bad A m t) := by
  classical
  have hd : Disjoint G H := Finset.disjoint_left.mpr fun i hi hj => Finset.mem_compl.mp (hH hj) (hG hi)
  let X := fun i : I n => if i ∈ G then Ioi r else Iic r
  have hs : ((↑(G∪H) : Set (I n)).pi X) ⊆ bad A m t := by
    apply Set.Subset.trans _ (cover_lower A G H hA hG hH cg ch r)
    intro s hs
    constructor
    · intro j hj
      have hjg : j∈G := hj
      simpa [X,hjg] using hs j (Finset.mem_union_left H hj)
    · intro j hj
      have hjg : j∉G := fun hg => Finset.disjoint_left.mp hd hg hj
      simpa [X,hjg] using hs j (Finset.mem_union_right G hj)
  have h := (measure_mono hs : (Measure.pi law) _ ≤ _)
  rw [Measure.pi_pi_finset, Finset.prod_union hd] at h
  refine le_trans (le_of_eq (congrArg₂ (·*·) ?_ ?_)) h
  · exact Finset.prod_congr rfl (fun j hj => by simp [X,hj])
  · apply Finset.prod_congr rfl
    intro j hj
    simp [X, show j∉G from fun hg => Finset.disjoint_left.mp hd hg hj]

end OMA.S_mo_382719
end

open OMA.S_mo_382719
theorem OMA.solution : type_of% @OMA.S_mo_382719.main := by
  intro n d m t μ hm ht
  refine ⟨nearest_exists _ hm,fun A ha => ?_⟩
  rw [gaussian_eq μ A ha.1 ht]
  exact ⟨exactRisk _ A ha.1 ht,tail_bound _ A ha.1,
    fun r G H hG hH cg ch => tail_lower _ A G H ha.1 hG hH cg ch r⟩
