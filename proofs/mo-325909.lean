import OMAStatements.S_mo_325909
import Mathlib

open MeasureTheory
open scoped BigOperators ENNReal

namespace H325909

open Classical

/-- clamped position: the interval Icc (c - a) c contains 0. -/
noncomputable def clamp (a x : ℝ) : ℝ := min (max x 0) a

lemma clamp_mem {a x : ℝ} (ha : 0 ≤ a) : clamp a x ∈ Set.Icc 0 a := by
  unfold clamp
  constructor
  · exact le_min (le_max_right _ _) ha
  · exact min_le_right _ _

/-- one dimensional clamp lemma: on the right half line the clamped union is no larger. -/
lemma right_le {ι : Type*} (S : Finset ι) (a x : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (i : ι) (hi : i ∈ S) :
    volume (Set.Icc (0:ℝ) (clamp (a i) (x i))) ≤
      volume ((⋃ j ∈ S, Set.Icc (x j - a j) (x j)) ∩ Set.Ici 0) := by
  unfold clamp
  rcases le_or_gt (x i) (a i) with h | h
  · rcases le_or_gt 0 (x i) with h0 | h0
    · apply measure_mono
      intro t ht
      refine ⟨Set.mem_biUnion hi ⟨by linarith [ht.1, ha i], ?_⟩, ht.1⟩
      have := ht.2; simp only [max_eq_left h0, min_eq_left h] at this; exact this
    · simp [max_eq_right h0.le, min_eq_left (ha i)]
  · rw [max_eq_left (by linarith [ha i]), min_eq_right h.le, Real.volume_Icc]
    calc ENNReal.ofReal (a i - 0) = volume (Set.Icc (x i - a i) (x i)) := by
          rw [Real.volume_Icc]; congr 1; ring
      _ ≤ _ := by
          apply measure_mono
          intro t ht
          exact ⟨Set.mem_biUnion hi ht, by simp only [Set.mem_Ici]; linarith [ht.1]⟩

lemma left_le {ι : Type*} (S : Finset ι) (a x : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (i : ι) (hi : i ∈ S) :
    volume (Set.Icc (clamp (a i) (x i) - a i) 0) ≤
      volume ((⋃ j ∈ S, Set.Icc (x j - a j) (x j)) ∩ Set.Iio 0) := by
  unfold clamp
  rcases le_or_gt (x i) (a i) with h | h
  · rcases le_or_gt 0 (x i) with h0 | h0
    · simp only [max_eq_left h0, min_eq_left h]
      rw [Real.volume_Icc, ← Real.volume_Ico]
      apply measure_mono
      intro t ht
      exact ⟨Set.mem_biUnion hi ⟨ht.1, by linarith [ht.2]⟩, ht.2⟩
    · rw [max_eq_right h0.le, min_eq_left (ha i), Real.volume_Icc]
      calc ENNReal.ofReal (0 - (0 - a i)) = volume (Set.Icc (x i - a i) (x i)) := by
            rw [Real.volume_Icc]; congr 1; ring
        _ ≤ _ := by
            apply measure_mono
            intro t ht
            exact ⟨Set.mem_biUnion hi ht, by simp only [Set.mem_Iio]; linarith [ht.2]⟩
  · rw [max_eq_left (by linarith [ha i]), min_eq_right h.le]
    simp

lemma clamp_union_le {ι : Type*} (S : Finset ι) (a x : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    volume (⋃ j ∈ S, Set.Icc (clamp (a j) (x j) - a j) (clamp (a j) (x j))) ≤
      volume (⋃ j ∈ S, Set.Icc (x j - a j) (x j)) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun j => clamp (a j) (x j)) hS
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image (fun j => clamp (a j) (x j) - a j) hS
  set U := ⋃ j ∈ S, Set.Icc (x j - a j) (x j)
  have hsub : (⋃ j ∈ S, Set.Icc (clamp (a j) (x j) - a j) (clamp (a j) (x j))) ⊆
      Set.Icc 0 (clamp (a i) (x i)) ∪ Set.Icc (clamp (a k) (x k) - a k) 0 := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨j, hj, ht1, ht2⟩ := ht
    rcases le_or_gt 0 t with h0 | h0
    · exact Or.inl ⟨h0, le_trans ht2 (hmax j hj)⟩
    · exact Or.inr ⟨le_trans (hmin j hj) ht1, h0.le⟩
  calc _ ≤ volume (Set.Icc 0 (clamp (a i) (x i)) ∪ Set.Icc (clamp (a k) (x k) - a k) 0) :=
        measure_mono hsub
    _ ≤ volume (Set.Icc 0 (clamp (a i) (x i))) + volume (Set.Icc (clamp (a k) (x k) - a k) 0) :=
        measure_union_le _ _
    _ ≤ volume (U ∩ Set.Ici 0) + volume (U \ Set.Ici 0) := by
        refine add_le_add (right_le S a x ha i hi) ?_
        · have : U \ Set.Ici 0 = U ∩ Set.Iio 0 := by
            ext t; simp [not_le]
          rw [this]; exact left_le S a x ha k hk
    _ = volume U := measure_inter_add_sdiff U measurableSet_Ici

lemma slice_eq {ι : Type*} [Fintype ι] (A B : ι → Set ℝ) (t : ℝ) :
    Prod.mk t ⁻¹' (⋃ i, A i ×ˢ B i) = ⋃ i ∈ Finset.univ.filter (fun i => t ∈ A i), B i := by
  ext u; simp

lemma slice_eq' {ι : Type*} [Fintype ι] (A B : ι → Set ℝ) (u : ℝ) :
    (fun t => (t, u)) ⁻¹' (⋃ i, A i ×ˢ B i) = ⋃ i ∈ Finset.univ.filter (fun i => u ∈ B i), A i := by
  ext t; simp [and_comm]

lemma meas_union {ι : Type*} [Fintype ι] (a b x y : ι → ℝ) :
    MeasurableSet (⋃ i, Set.Icc (x i - a i) (x i) ×ˢ Set.Icc (y i - b i) (y i)) :=
  MeasurableSet.iUnion fun i => measurableSet_Icc.prod measurableSet_Icc

lemma clamp_y_le {ι : Type*} [Fintype ι] (a b x y : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    volume (⋃ i, Set.Icc (x i - a i) (x i) ×ˢ
        Set.Icc (clamp (b i) (y i) - b i) (clamp (b i) (y i))) ≤
      volume (⋃ i, Set.Icc (x i - a i) (x i) ×ˢ Set.Icc (y i - b i) (y i)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (meas_union _ _ _ _),
    Measure.prod_apply (meas_union _ _ _ _)]
  apply lintegral_mono
  intro t
  dsimp only
  rw [slice_eq, slice_eq]
  exact clamp_union_le _ b y hb

lemma clamp_x_le {ι : Type*} [Fintype ι] (a b x y : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    volume (⋃ i, Set.Icc (clamp (a i) (x i) - a i) (clamp (a i) (x i)) ×ˢ
        Set.Icc (y i - b i) (y i)) ≤
      volume (⋃ i, Set.Icc (x i - a i) (x i) ×ˢ Set.Icc (y i - b i) (y i)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (meas_union _ _ _ _),
    Measure.prod_apply_symm (meas_union _ _ _ _)]
  apply lintegral_mono
  intro u
  dsimp only
  rw [slice_eq', slice_eq']
  exact clamp_union_le _ a x ha


open OMA.S_mo_325909

lemma clamp_self {a : ℝ} (ha : 0 ≤ a) : clamp a a = a := by
  unfold clamp; rw [max_eq_left ha, min_self]

lemma clamp_zero {a : ℝ} (ha : 0 ≤ a) : clamp a 0 = 0 := by
  unfold clamp; rw [max_self, min_eq_left ha]

lemma zero_mem_grid {k : ℕ} (a : Fin k → ℝ) : (0 : ℝ) ∈ grid a :=
  ⟨fun _ => 1, by simp⟩

lemma a0_mem_grid {n : ℕ} (a : Fin (n + 2) → ℝ) : a 0 ∈ grid a := by
  refine ⟨fun i => if i = 0 then 2 else 1, ?_⟩
  simp only
  rw [Finset.sum_eq_single 0]
  · simp; norm_num
  · intro j _ hj; simp [hj]
  · simp

lemma area_swap {k : ℕ} (a b x y : Fin k → ℝ) : area a b x y = area b a y x := by
  unfold area
  have hs : (⋃ i : Fin k, (Set.Icc (y i - b i) (y i)) ×ˢ (Set.Icc (x i - a i) (x i))) =
      Prod.swap ⁻¹' (⋃ i : Fin k, (Set.Icc (x i - a i) (x i)) ×ˢ (Set.Icc (y i - b i) (y i))) := by
    ext p; simp [and_comm]
  rw [hs, Measure.volume_eq_prod, (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).measure_preimage
    (meas_union a b x y).nullMeasurableSet]

/-- shifting the class C by s does not change which side of a tie anything is on, so the
maximum over S is affine in s on the interval. -/
lemma sup_affine {ι : Type*} (C : Set ι) (x : ι → ℝ) (lo hi : ℝ)
    (hne : ∀ i ∈ C, ∀ j ∉ C, x i ≠ x j)
    (hhi : ∀ i ∈ C, ∀ j ∉ C, x i < x j → hi ≤ x j - x i)
    (hlo : ∀ i ∈ C, ∀ j ∉ C, x j < x i → x j - x i ≤ lo)
    (S : Finset ι) (hS : S.Nonempty) :
    ∃ δ : ℝ, ∀ s, lo ≤ s → s ≤ hi →
      S.sup' hS (fun i => x i + if i ∈ C then s else 0) = S.sup' hS x + s * δ := by
  obtain ⟨i0, hi0, hmax⟩ := S.exists_max_image x hS
  have hM : S.sup' hS x = x i0 :=
    le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' _ hi0)
  by_cases hc : i0 ∈ C
  · refine ⟨1, fun s hs1 hs2 => le_antisymm ?_ ?_⟩
    · apply Finset.sup'_le
      intro j hj
      rw [hM]
      by_cases hjc : j ∈ C
      · simp only [hjc, if_true]; linarith [hmax j hj]
      · simp only [hjc, if_false]
        have hlt : x j < x i0 := lt_of_le_of_ne (hmax j hj) (fun h => hne i0 hc j hjc h.symm)
        linarith [hlo i0 hc j hjc hlt]
    · rw [hM]
      calc x i0 + s * 1 = x i0 + (if i0 ∈ C then s else 0) := by simp [hc]
        _ ≤ _ := Finset.le_sup' (fun i => x i + if i ∈ C then s else 0) hi0
  · refine ⟨0, fun s hs1 hs2 => le_antisymm ?_ ?_⟩
    · apply Finset.sup'_le
      intro j hj
      rw [hM]
      by_cases hjc : j ∈ C
      · simp only [hjc, if_true]
        have hlt : x j < x i0 := lt_of_le_of_ne (hmax j hj) (hne j hjc i0 hc)
        linarith [hhi j hjc i0 hc hlt]
      · simp only [hjc, if_false]; linarith [hmax j hj]
    · rw [hM]
      calc x i0 + s * 0 = x i0 + (if i0 ∈ C then s else 0) := by simp [hc]
        _ ≤ _ := Finset.le_sup' (fun i => x i + if i ∈ C then s else 0) hi0

lemma union_eq_Icc {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (a x : ι → ℝ)
    (hx : ∀ i ∈ S, x i ∈ Set.Icc 0 (a i)) :
    (⋃ i ∈ S, Set.Icc (x i - a i) (x i)) =
      Set.Icc (-(S.sup' hS (fun i => a i - x i))) (S.sup' hS x) := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have := Finset.le_sup' (fun i => a i - x i) hi
    have := Finset.le_sup' x hi
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rcases le_or_gt 0 t with h0 | h0
    · obtain ⟨i, hi, hmax⟩ := S.exists_max_image x hS
      have hM : S.sup' hS x = x i :=
        le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' _ hi)
      exact ⟨i, hi, by linarith [(hx i hi).2], by linarith⟩
    · obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun i => a i - x i) hS
      have hM : S.sup' hS (fun i => a i - x i) = a i - x i :=
        le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' (fun i => a i - x i) hi)
      exact ⟨i, hi, by linarith, by linarith [(hx i hi).1]⟩

noncomputable def sh {k : ℕ} (C : Set (Fin k)) (x : Fin k → ℝ) (s : ℝ) : Fin k → ℝ :=
  fun i => x i + if i ∈ C then s else 0

lemma sh_zero {k : ℕ} (C : Set (Fin k)) (x : Fin k → ℝ) : sh C x 0 = x := by
  funext i; simp [sh]

lemma shift_le {k : ℕ} (a b x y : Fin k → ℝ) (C : Set (Fin k)) (lo hi : ℝ)
    (hlo : lo < 0) (hhi : 0 < hi)
    (hbox : ∀ s, lo ≤ s → s ≤ hi → ∀ i, sh C x s i ∈ Set.Icc 0 (a i))
    (hne1 : ∀ i ∈ C, ∀ j ∉ C, x i ≠ x j)
    (hhi1 : ∀ i ∈ C, ∀ j ∉ C, x i < x j → hi ≤ x j - x i)
    (hlo1 : ∀ i ∈ C, ∀ j ∉ C, x j < x i → x j - x i ≤ lo)
    (hne2 : ∀ i ∈ C, ∀ j ∉ C, a i - x i ≠ a j - x j)
    (hhi2 : ∀ i ∈ C, ∀ j ∉ C, a i - x i < a j - x j → -lo ≤ (a j - x j) - (a i - x i))
    (hlo2 : ∀ i ∈ C, ∀ j ∉ C, a j - x j < a i - x i → (a j - x j) - (a i - x i) ≤ -hi) :
    area a b (sh C x lo) y ≤ area a b x y ∨ area a b (sh C x hi) y ≤ area a b x y := by
  set lam : ℝ := hi / (hi - lo)
  set mu : ℝ := -lo / (hi - lo)
  have hd : 0 < hi - lo := by linarith
  have hlam : 0 ≤ lam := div_nonneg hhi.le hd.le
  have hmu : 0 ≤ mu := div_nonneg (by linarith) hd.le
  have hsum : lam + mu = 1 := by simp only [lam, mu]; field_simp; ring
  let ℓ : ℝ → ℝ → ℝ≥0∞ := fun s u => volume ((fun t => (t, u)) ⁻¹'
    ⋃ i, Set.Icc (sh C x s i - a i) (sh C x s i) ×ˢ Set.Icc (y i - b i) (y i))
  have key_aux : ∀ T : Finset (Fin k),
      volume (⋃ i ∈ T, Set.Icc (sh C x 0 i - a i) (sh C x 0 i)) =
        ENNReal.ofReal lam * volume (⋃ i ∈ T, Set.Icc (sh C x lo i - a i) (sh C x lo i)) +
        ENNReal.ofReal mu * volume (⋃ i ∈ T, Set.Icc (sh C x hi i - a i) (sh C x hi i)) := by
    intro T
    rcases T.eq_empty_or_nonempty with hT | hT
    · rw [hT]; simp
    have hb0 := hbox 0 hlo.le hhi.le
    have hbl := hbox lo le_rfl (by linarith)
    have hbh := hbox hi (by linarith) le_rfl
    rw [union_eq_Icc T hT a _ (fun i _ => hb0 i), union_eq_Icc T hT a _ (fun i _ => hbl i),
      union_eq_Icc T hT a _ (fun i _ => hbh i), Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
    obtain ⟨d1, hd1⟩ := sup_affine C x lo hi hne1 hhi1 hlo1 T hT
    obtain ⟨d2, hd2⟩ := sup_affine C (fun i => a i - x i) (-hi) (-lo) hne2 hhi2 hlo2 T hT
    have hw : ∀ s, (fun i => a i - sh C x s i) =
        (fun i => (a i - x i) + if i ∈ C then -s else 0) := by
      intro s; funext i; simp only [sh]; split_ifs <;> ring
    have e1 : ∀ s, lo ≤ s → s ≤ hi → T.sup' hT (sh C x s) = T.sup' hT x + s * d1 :=
      fun s h1 h2 => hd1 s h1 h2
    have e2 : ∀ s, lo ≤ s → s ≤ hi →
        T.sup' hT (fun i => a i - sh C x s i) = T.sup' hT (fun i => a i - x i) + (-s) * d2 := by
      intro s h1 h2; rw [hw s]; exact hd2 (-s) (by linarith) (by linarith)
    obtain ⟨i0, hi0⟩ := hT
    have pos : ∀ s, lo ≤ s → s ≤ hi →
        0 ≤ T.sup' ⟨i0, hi0⟩ (sh C x s) - -T.sup' ⟨i0, hi0⟩ (fun i => a i - sh C x s i) := by
      intro s h1 h2
      have := Finset.le_sup' (sh C x s) hi0
      have := Finset.le_sup' (fun i => a i - sh C x s i) hi0
      have := hbox s h1 h2 i0
      simp only [Set.mem_Icc] at *
      linarith
    rw [← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_mul hmu,
      ← ENNReal.ofReal_add (mul_nonneg hlam (pos lo le_rfl (by linarith)))
        (mul_nonneg hmu (pos hi (by linarith) le_rfl))]
    congr 1
    rw [e1 0 hlo.le hhi.le, e1 lo le_rfl (by linarith), e1 hi (by linarith) le_rfl,
      e2 0 hlo.le hhi.le, e2 lo le_rfl (by linarith), e2 hi (by linarith) le_rfl]
    simp only [lam, mu]
    field_simp
    ring
  have key : ∀ u, ℓ 0 u = ENNReal.ofReal lam * ℓ lo u + ENNReal.ofReal mu * ℓ hi u := by
    intro u
    simp only [ℓ]
    rw [slice_eq', slice_eq', slice_eq']
    exact key_aux _
  have hmeas : ∀ s, Measurable (ℓ s) := fun s =>
    measurable_measure_prodMk_right (meas_union a b (sh C x s) y)
  have harea : ∀ s, area a b (sh C x s) y = ∫⁻ u, ℓ s u := by
    intro s
    unfold area
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (meas_union _ _ _ _)]
  have htot : area a b x y =
      ENNReal.ofReal lam * area a b (sh C x lo) y + ENNReal.ofReal mu * area a b (sh C x hi) y := by
    conv_lhs => rw [← sh_zero C x]
    rw [harea 0, harea lo, harea hi]
    rw [← lintegral_const_mul _ (hmeas lo), ← lintegral_const_mul _ (hmeas hi),
      ← lintegral_add_left ((hmeas lo).const_mul _)]
    exact lintegral_congr fun u => key u
  have h1 : ENNReal.ofReal lam + ENNReal.ofReal mu = 1 := by
    rw [← ENNReal.ofReal_add hlam hmu, hsum, ENNReal.ofReal_one]
  rcases le_total (area a b (sh C x lo) y) (area a b (sh C x hi) y) with h | h
  · left
    calc area a b (sh C x lo) y
        = (ENNReal.ofReal lam + ENNReal.ofReal mu) * area a b (sh C x lo) y := by rw [h1, one_mul]
      _ ≤ _ := by rw [htot, add_mul]; gcongr
  · right
    calc area a b (sh C x hi) y
        = (ENNReal.ofReal lam + ENNReal.ofReal mu) * area a b (sh C x hi) y := by rw [h1, one_mul]
      _ ≤ _ := by rw [htot, add_mul]; gcongr

def Cert {k : ℕ} (a x : Fin k → ℝ) (A : Finset (Fin k)) (i : Fin k) : Prop :=
  ∃ c : Fin k → ℤ, (∀ j, -1 ≤ c j ∧ c j ≤ 1) ∧ (∀ j ∉ A, c j = 0) ∧ 0 ≤ c i ∧
    x i = ∑ j, (c j : ℝ) * a j

lemma cert_mono {k : ℕ} {a x : Fin k → ℝ} {A A' : Finset (Fin k)} {i : Fin k} (h : A ⊆ A')
    (hc : Cert a x A i) : Cert a x A' i := by
  obtain ⟨c, h1, h2, h3, h4⟩ := hc
  exact ⟨c, h1, fun j hj => h2 j (fun hj' => hj (h hj')), h3, h4⟩

lemma cert_congr {k : ℕ} {a x x' : Fin k → ℝ} {A : Finset (Fin k)} {i : Fin k}
    (h : x' i = x i) (hc : Cert a x A i) : Cert a x' A i := by
  obtain ⟨c, h1, h2, h3, h4⟩ := hc
  exact ⟨c, h1, h2, h3, h.trans h4⟩

lemma cert_new {k : ℕ} {a x : Fin k → ℝ} {A : Finset (Fin k)} {i : Fin k} (hi : i ∉ A)
    (h : x i = 0 ∨ x i = a i ∨ ∃ j ∈ A, Cert a x A j ∧ (x i = x j ∨ a i - x i = a j - x j)) :
    Cert a x (insert i A) i := by
  rcases h with h | h | ⟨j, hj, ⟨c, h1, h2, h3, h4⟩, h | h⟩
  · exact ⟨0, fun j => by simp, fun j _ => rfl, le_rfl, by simp [h]⟩
  · refine ⟨Pi.single i 1, fun j => ?_, fun j hj => ?_, by simp, ?_⟩
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    · have : j ≠ i := fun e => hj (e ▸ Finset.mem_insert_self _ _)
      simp [this]
    · rw [h]; simp [Pi.single_apply]
  · refine ⟨c, h1, fun j' hj' => h2 j' (fun e => hj' (Finset.mem_insert_of_mem e)), ?_, ?_⟩
    · rw [h2 i hi]
    · rw [h, h4]
  · have hij : i ≠ j := fun e => hi (e ▸ hj)
    refine ⟨fun l => c l + (if l = i then 1 else 0) - (if l = j then 1 else 0), fun l => ?_,
      fun l hl => ?_, ?_, ?_⟩
    · have := h1 l
      by_cases hli : l = i
      · subst hli; simp [hij, h2 l hi]
      · by_cases hlj : l = j
        · subst hlj; simp [hli]; constructor <;> linarith [h3, (h1 l).2]
        · simp [hli, hlj]; exact this
    · have hli : l ≠ i := fun e => hl (e ▸ Finset.mem_insert_self _ _)
      have hlA : l ∉ A := fun e => hl (Finset.mem_insert_of_mem e)
      have hlj : l ≠ j := fun e => hlA (e ▸ hj)
      simp [hli, hlj, h2 l hlA]
    · simp [hij, h2 i hi]
    · have : x i = x j + a i - a j := by linarith
      rw [this, h4]
      simp only [Int.cast_sub, Int.cast_add, sub_mul, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      push_cast
      simp [ite_mul]

lemma grid_of_cert {k : ℕ} {a x : Fin k → ℝ} {A : Finset (Fin k)} {i : Fin k}
    (hc : Cert a x A i) : x i ∈ grid a := by
  obtain ⟨c, h1, -, -, h4⟩ := hc
  refine ⟨fun j => ⟨(c j + 1).toNat, by have := h1 j; omega⟩, ?_⟩
  rw [h4]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have := h1 j
  have h5 : ((c j + 1).toNat : ℤ) = c j + 1 := Int.toNat_of_nonneg (by omega)
  have h6 : (((c j + 1).toNat : ℕ) : ℝ) = (c j : ℝ) + 1 := by exact_mod_cast h5
  simp only [h6]; ring

lemma grid_aux {k : ℕ} (a b y : Fin k → ℝ) (hpos : ∀ i, 0 < a i) (m : ℕ) :
    ∀ (x : Fin k → ℝ) (A : Finset (Fin k)), Aᶜ.card ≤ m → (∀ i, x i ∈ Set.Icc 0 (a i)) →
      (∀ i ∈ A, Cert a x A i) →
      ∃ x'' : Fin k → ℝ, (∀ i, x'' i ∈ grid a ∧ x'' i ∈ Set.Icc 0 (a i)) ∧
        (∀ i ∈ A, x'' i = x i) ∧ area a b x'' y ≤ area a b x y := by
  induction m with
  | zero =>
    intro x A hc hbox hcert
    have hA : ∀ i, i ∈ A := by
      intro i; by_contra h
      have : i ∈ Aᶜ := Finset.mem_compl.mpr h
      have := Finset.card_pos.mpr ⟨i, this⟩; omega
    exact ⟨x, fun i => ⟨grid_of_cert (hcert i (hA i)), hbox i⟩, fun _ _ => rfl, le_rfl⟩
  | succ m ih =>
    intro x A hc hbox hcert
    have step : ∀ x' : Fin k → ℝ, (∀ i, x' i ∈ Set.Icc 0 (a i)) → (∀ i ∈ A, x' i = x i) →
        area a b x' y ≤ area a b x y → ∀ i ∉ A,
        (x' i = 0 ∨ x' i = a i ∨ ∃ j ∈ A, (x' i = x' j ∨ a i - x' i = a j - x' j)) →
        ∃ x'' : Fin k → ℝ, (∀ i, x'' i ∈ grid a ∧ x'' i ∈ Set.Icc 0 (a i)) ∧
          (∀ i ∈ A, x'' i = x i) ∧ area a b x'' y ≤ area a b x y := by
      intro x' hbox' hfix harea i hi hcond
      have hcert' : ∀ j ∈ insert i A, Cert a x' (insert i A) j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · apply cert_new hi
          rcases hcond with h | h | ⟨l, hl, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨l, hl, cert_congr (hfix l hl) (hcert l hl), h⟩)
        · exact cert_mono (Finset.subset_insert _ _) (cert_congr (hfix j hj) (hcert j hj))
      have hcard : (insert i A)ᶜ.card ≤ m := by
        rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.mpr hi)]; omega
      obtain ⟨x'', h1, h2, h3⟩ := ih x' (insert i A) hcard hbox' hcert'
      exact ⟨x'', h1, fun j hj => (h2 j (Finset.mem_insert_of_mem hj)).trans (hfix j hj),
        h3.trans harea⟩
    by_cases hex : ∃ i ∉ A, (x i = 0 ∨ x i = a i ∨ ∃ j ∈ A, (x i = x j ∨ a i - x i = a j - x j))
    · obtain ⟨i, hi, hcond⟩ := hex
      exact step x hbox (fun _ _ => rfl) le_rfl i hi hcond
    push Not at hex
    by_cases hall : ∀ i, i ∈ A
    · exact ⟨x, fun i => ⟨grid_of_cert (hcert i (hall i)), hbox i⟩, fun _ _ => rfl, le_rfl⟩
    push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    set D : Finset ℝ := (Aᶜ ×ˢ A).image (fun p => x p.2 - x p.1) ∪
      (Aᶜ ×ˢ A).image (fun p => (a p.1 - x p.1) - (a p.2 - x p.2)) ∪
      Aᶜ.image (fun i => a i - x i) ∪ Aᶜ.image (fun i => - x i) with hD
    have hi0c : i0 ∈ Aᶜ := Finset.mem_compl.mpr hi0
    have memD1 : ∀ i ∉ A, ∀ j ∈ A, x j - x i ∈ D := fun i hi j hj => by
      simp only [hD, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hi, hj⟩, rfl⟩))
    have memD2 : ∀ i ∉ A, ∀ j ∈ A, (a i - x i) - (a j - x j) ∈ D := fun i hi j hj => by
      simp only [hD, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hi, hj⟩, rfl⟩))
    have memD3 : ∀ i ∉ A, a i - x i ∈ D := fun i hi => by
      simp only [hD, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨i, Finset.mem_compl.mpr hi, rfl⟩)
    have memD4 : ∀ i ∉ A, - x i ∈ D := fun i hi => by
      simp only [hD, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨i, Finset.mem_compl.mpr hi, rfl⟩
    have hint : ∀ i ∉ A, 0 < x i ∧ x i < a i := fun i hi =>
      ⟨lt_of_le_of_ne (hbox i).1 (fun e => (hex i hi).1 e.symm),
        lt_of_le_of_ne (hbox i).2 (hex i hi).2.1⟩
    have hPne : (D.filter (fun d => 0 < d)).Nonempty :=
      ⟨a i0 - x i0, Finset.mem_filter.mpr ⟨memD3 i0 hi0, by linarith [(hint i0 hi0).2]⟩⟩
    have hNne : (D.filter (fun d => d < 0)).Nonempty :=
      ⟨- x i0, Finset.mem_filter.mpr ⟨memD4 i0 hi0, by linarith [(hint i0 hi0).1]⟩⟩
    set hi := (D.filter (fun d => 0 < d)).min' hPne
    set lo := (D.filter (fun d => d < 0)).max' hNne
    have hhiD := Finset.mem_filter.mp (Finset.min'_mem _ hPne)
    have hloD := Finset.mem_filter.mp (Finset.max'_mem _ hNne)
    have hile : ∀ d ∈ D, 0 < d → hi ≤ d := fun d hd hp =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hd, hp⟩)
    have hlog : ∀ d ∈ D, d < 0 → d ≤ lo := fun d hd hp =>
      Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hd, hp⟩)
    set C : Set (Fin k) := {i | i ∉ A} with hC
    have shA : ∀ s, ∀ i ∈ A, sh C x s i = x i := by
      intro s i hi; simp [sh, hC, hi]
    have shC : ∀ s, ∀ i ∉ A, sh C x s i = x i + s := by
      intro s i hi; simp [sh, hC, hi]
    have hbox' : ∀ s, lo ≤ s → s ≤ hi → ∀ i, sh C x s i ∈ Set.Icc 0 (a i) := by
      intro s h1 h2 i
      by_cases hi' : i ∈ A
      · rw [shA s i hi']; exact hbox i
      · rw [shC s i hi']
        have := hlog _ (memD4 i hi') (by linarith [(hint i hi').1])
        have := hile _ (memD3 i hi') (by linarith [(hint i hi').2])
        constructor <;> linarith
    have endpoint : ∀ s ∈ D, lo ≤ s → s ≤ hi → area a b (sh C x s) y ≤ area a b x y →
        ∃ x'' : Fin k → ℝ, (∀ i, x'' i ∈ grid a ∧ x'' i ∈ Set.Icc 0 (a i)) ∧
          (∀ i ∈ A, x'' i = x i) ∧ area a b x'' y ≤ area a b x y := by
      intro s hs h1 h2 harea
      simp only [hD, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_compl] at hs
      rcases hs with ((⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ | ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩) | ⟨i, hi, rfl⟩) |
          ⟨i, hi, rfl⟩
      · refine step _ (hbox' _ h1 h2) (shA _) harea i hi (Or.inr (Or.inr ⟨j, hj, Or.inl ?_⟩))
        rw [shC _ i hi, shA _ j hj]; ring
      · refine step _ (hbox' _ h1 h2) (shA _) harea i hi (Or.inr (Or.inr ⟨j, hj, Or.inr ?_⟩))
        rw [shC _ i hi, shA _ j hj]; ring
      · refine step _ (hbox' _ h1 h2) (shA _) harea i hi (Or.inr (Or.inl ?_))
        rw [shC _ i hi]; ring
      · refine step _ (hbox' _ h1 h2) (shA _) harea i hi (Or.inl ?_)
        rw [shC _ i hi]; ring
    have hmemC : ∀ i, i ∈ C ↔ i ∉ A := fun i => Iff.rfl
    have hsh := shift_le a b x y C lo hi hloD.2 hhiD.2 hbox'
      (fun i hi j hj => ((hex i hi).2.2 j (by simpa [hC] using hj)).1)
      (fun i hi j hj h => hile _ (memD1 i hi j (by simpa [hC] using hj)) (by linarith))
      (fun i hi j hj h => hlog _ (memD1 i hi j (by simpa [hC] using hj)) (by linarith))
      (fun i hi j hj => ((hex i hi).2.2 j (by simpa [hC] using hj)).2)
      (fun i hi j hj h => by
        have := hlog _ (memD2 i hi j (by simpa [hC] using hj)) (by linarith); linarith)
      (fun i hi j hj h => by
        have := hile _ (memD2 i hi j (by simpa [hC] using hj)) (by linarith); linarith)
    rcases hsh with h | h
    · exact endpoint lo hloD.1 le_rfl (by linarith [hloD.2, hhiD.2]) h
    · exact endpoint hi hhiD.1 (by linarith [hloD.2, hhiD.2]) le_rfl h

/-- the missing step: shift free tie classes in the x direction (see PLAN.md). -/
lemma grid_x (n : ℕ) (a b : Fin (n + 2) → ℝ) (hpos : ∀ i, 0 < a i ∧ 0 < b i)
    (x y : Fin (n + 2) → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 (a i)) (h0 : x 0 = a 0) (h1 : x 1 = 0) :
    ∃ x' : Fin (n + 2) → ℝ, (∀ i, x' i ∈ grid a ∧ x' i ∈ Set.Icc 0 (a i)) ∧
      x' 0 = a 0 ∧ x' 1 = 0 ∧ area a b x' y ≤ area a b x y := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have hcert : ∀ i ∈ ({0, 1} : Finset (Fin (n + 2))), Cert a x {0, 1} i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨Pi.single 0 1, fun j => ?_, fun j hj => ?_, by simp, ?_⟩
      · by_cases hj : j = 0
        · subst hj; simp
        · simp [hj]
      · have : j ≠ 0 := fun e => hj (e ▸ Finset.mem_insert_self _ _)
        simp [this]
      · rw [h0]; simp [Pi.single_apply]
    · rw [Finset.mem_singleton.mp hi]
      exact ⟨0, fun j => by simp, fun j _ => rfl, le_rfl, by simp [h1]⟩
  obtain ⟨x'', hg, hfix, harea⟩ :=
    grid_aux a b y (fun i => (hpos i).1) _ x {0, 1} le_rfl hx hcert
  exact ⟨x'', hg, by rw [hfix 0 (by simp), h0], by rw [hfix 1 (by simp), h1], harea⟩

lemma grid_y (n : ℕ) (a b : Fin (n + 2) → ℝ) (hpos : ∀ i, 0 < a i ∧ 0 < b i)
    (x y : Fin (n + 2) → ℝ) (hy : ∀ i, y i ∈ Set.Icc 0 (b i)) (h0 : y 0 = b 0) (h1 : y 1 = 0) :
    ∃ y' : Fin (n + 2) → ℝ, (∀ i, y' i ∈ grid b ∧ y' i ∈ Set.Icc 0 (b i)) ∧
      y' 0 = b 0 ∧ y' 1 = 0 ∧ area a b x y' ≤ area a b x y := by
  obtain ⟨y', h1', h2', h3', h4'⟩ := grid_x n b a (fun i => ⟨(hpos i).2, (hpos i).1⟩) y x hy h0 h1
  exact ⟨y', h1', h2', h3', by rwa [area_swap a b x y', area_swap a b x y]⟩

theorem sol : type_of% @OMA.S_mo_325909.main := by
  intro n a b hpos _hnot
  set P : Set ((Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ)) := {p | anchored a b p.1 p.2 ∧
      ∀ i, p.1 i ∈ grid a ∧ p.1 i ∈ Set.Icc 0 (a i) ∧ p.2 i ∈ grid b ∧ p.2 i ∈ Set.Icc 0 (b i)}
  have hfin : P.Finite := by
    apply Set.Finite.subset ((Set.Finite.pi (t := fun _ => grid a)
      (fun _ => Set.finite_range _)).prod (Set.Finite.pi (t := fun _ => grid b)
      (fun _ => Set.finite_range _)))
    intro p hp
    exact ⟨fun i _ => (hp.2 i).1, fun i _ => (hp.2 i).2.2.1⟩
  have hne : P.Nonempty := by
    refine ⟨(fun i => if i = 0 then a 0 else 0, fun i => if i = 0 then b 0 else 0), ?_, ?_⟩
    · refine ⟨by simp, by simp, by simp, by simp⟩
    · intro i
      by_cases hi : i = 0
      · subst hi
        simp only [if_true]
        exact ⟨a0_mem_grid a, ⟨(hpos 0).1.le, le_rfl⟩, a0_mem_grid b, ⟨(hpos 0).2.le, le_rfl⟩⟩
      · simp only [hi, if_false]
        exact ⟨zero_mem_grid a, ⟨le_rfl, (hpos i).1.le⟩, zero_mem_grid b, ⟨le_rfl, (hpos i).2.le⟩⟩
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image P (fun p => area a b p.1 p.2) hfin hne
  refine ⟨p.1, p.2, hp.1, hp.2, ?_⟩
  intro x' y' hanc
  obtain ⟨hx0, hy0, hx1, hy1⟩ := hanc
  set xc := fun i => clamp (a i) (x' i)
  set yc := fun i => clamp (b i) (y' i)
  have hA : area a b xc yc ≤ area a b x' y' :=
    le_trans (clamp_y_le a b xc y' (fun i => (hpos i).2.le)) (clamp_x_le a b x' y' (fun i => (hpos i).1.le))
  obtain ⟨x'', hx'', hx''0, hx''1, hx''A⟩ := grid_x n a b hpos xc yc
    (fun i => clamp_mem (hpos i).1.le) (by simp [xc, hx0, clamp_self (hpos 0).1.le])
    (by simp [xc, hx1, clamp_zero (hpos 1).1.le])
  obtain ⟨y'', hy'', hy''0, hy''1, hy''A⟩ := grid_y n a b hpos x'' yc
    (fun i => clamp_mem (hpos i).2.le) (by simp [yc, hy0, clamp_self (hpos 0).2.le])
    (by simp [yc, hy1, clamp_zero (hpos 1).2.le])
  have hmem : (x'', y'') ∈ P :=
    ⟨⟨hx''0, hy''0, hx''1, hy''1⟩, fun i => ⟨(hx'' i).1, (hx'' i).2, (hy'' i).1, (hy'' i).2⟩⟩
  calc area a b p.1 p.2 ≤ area a b x'' y'' := hmin _ hmem
    _ ≤ area a b x'' yc := hy''A
    _ ≤ area a b xc yc := hx''A
    _ ≤ area a b x' y' := hA

end H325909

theorem OMA.solution : type_of% @OMA.S_mo_325909.main := H325909.sol
