import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R2
import Mathlib
namespace OMAProof77360H1
open EuclideanGeometry
open scoped Classical
lemma hr_le {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {t t' : ℝ} (h : t' ≤ t) : hr t' ≤ hr t := by
  rw [hhr, hhr]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

lemma hr_lt {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {t t' : ℝ} (h : t < t') (ht : t ∈ H) : hr t < hr t' := by
  rw [hhr, hhr]
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · intro hsub
    have := hsub (Finset.mem_filter.mpr ⟨ht, h⟩)
    simp at this

lemma hr_bound {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {t : ℝ} (ht : t ∈ H) : hr t < H.card := by
  rw [hhr]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  have := hsub ht
  simp at this

lemma band_sep {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    (m : ℕ) {t t' : ℝ} (h : hr t / m < hr t' / m) : t < t' := by
  by_contra h'
  push Not at h'
  have := Nat.div_le_div_right (c := m) (hr_le hhr h')
  omega

lemma band_card {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {m : ℕ} (hm : 0 < m) (k : ℕ) : (H.filter (fun t => hr t / m = k)).card ≤ m := by
  have h1 : (H.filter (fun t => hr t / m = k)).card ≤ (Finset.Ico (k * m) (k * m + m)).card := by
    apply Finset.card_le_card_of_injOn hr
    · intro t ht
      have hk := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
      have a1 : k * m ≤ hr t := (Nat.le_div_iff_mul_le hm).mp hk.ge
      have a2 : hr t < (k + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
      rw [Finset.mem_coe, Finset.mem_Ico]
      constructor
      · exact a1
      · rw [add_mul, one_mul] at a2; exact a2
    · intro t ht t' ht' he
      have ht1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
      have ht1' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).1
      rcases lt_trichotomy t t' with h | h | h
      · exact absurd he (hr_lt hhr h ht1).ne
      · exact h
      · exact absurd he (hr_lt hhr h ht1').ne'
  rw [Nat.card_Ico] at h1
  omega

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R2.H1 := by
  intro η hη
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η ^ 2 / 4 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈4 / ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨Pc, hPcdef⟩ : ∃ Pc : ℕ, Pc = 2 ^ (K + 1) * (K + 1) := ⟨_, rfl⟩
  have hPc : (0 : ℝ) < (Pc : ℝ) := by rw [hPcdef]; positivity
  refine ⟨ε / (2 * (Pc : ℝ)), div_pos hε (mul_pos two_pos hPc), ⌈8 / ε⌉₊ + 1, ?_⟩
  intro T U hM hUT hU B hBT hBuniq hdeg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = T.card := ⟨_, rfl⟩
  rw [← hn] at hM hU hdeg ⊢
  have hnR : 8 / ε + 1 ≤ (n : ℝ) := by
    have h1 : ((⌈8 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hM
    push_cast at h1
    linarith [Nat.le_ceil (8 / ε)]
  have hεn : 8 < ε * n := by
    have h1 : ε * (8 / ε + 1) ≤ ε * n := mul_le_mul_of_nonneg_left hnR hε.le
    have e : ε * (8 / ε + 1) = 8 + ε := by field_simp
    linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h; push Not at h
    have : ε * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le h
    linarith
  -- the incidences through dense points
  choose! E hE using hdeg
  set Lall := U.biUnion E with hLall
  have hLmem : ∀ e ∈ Lall, (B e).card = 4 ∧ ∃ p, p ∈ U ∧ p ∈ B e := by
    intro e he
    obtain ⟨p, hp, hpe⟩ := Finset.mem_biUnion.mp he
    exact ⟨((hE p hp).2 e hpe).2, p, hp, ((hE p hp).2 e hpe).1⟩
  have hLbig : ε * (n : ℝ) ^ 2 ≤ Lall.card := by
    have hsum1 : ∑ p ∈ U, (E p).card ≤ ∑ p ∈ U, (Lall.filter (fun e => p ∈ B e)).card := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.card_le_card
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, he⟩, ((hE p hp).2 e he).1⟩
    have hsum2 : ∑ p ∈ U, (Lall.filter (fun e => p ∈ B e)).card =
        ∑ e ∈ Lall, (U.filter (fun p => p ∈ B e)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p e => p ∈ B e)
    have hsum3 : ∑ e ∈ Lall, (U.filter (fun p => p ∈ B e)).card ≤ Lall.card * 4 := by
      calc ∑ e ∈ Lall, (U.filter (fun p => p ∈ B e)).card ≤ ∑ _e ∈ Lall, 4 := by
            apply Finset.sum_le_sum
            intro e he
            refine le_trans (Finset.card_le_card ?_) (hLmem e he).1.le
            intro p hp
            exact (Finset.mem_filter.mp hp).2
        _ = Lall.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
    have hnat : ∑ p ∈ U, (E p).card ≤ Lall.card * 4 := hsum1.trans ((le_of_eq hsum2).trans hsum3)
    have hR : ((∑ p ∈ U, (E p).card : ℕ) : ℝ) ≤ (Lall.card : ℝ) * 4 := by exact_mod_cast hnat
    rw [Nat.cast_sum] at hR
    have h0 : ∑ _p ∈ U, η * (n : ℝ) ≤ ∑ p ∈ U, ((E p).card : ℝ) :=
      Finset.sum_le_sum (fun p hp => (hE p hp).1)
    rw [Finset.sum_const, nsmul_eq_mul] at h0
    have h1 : (η * n) * (η * n) ≤ (U.card : ℝ) * (η * n) :=
      mul_le_mul_of_nonneg_right hU (by positivity)
    have e : ε * (n : ℝ) ^ 2 = (η * n) * (η * n) / 4 := by rw [hεdef]; ring
    rw [e]
    linarith
  -- an injective reciprocal functional
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ∉ ((T ×ˢ T).filter (fun pq => (pq.1 1)⁻¹ ≠ (pq.2 1)⁻¹)).image
      (fun pq => ((pq.2 0)⁻¹ - (pq.1 0)⁻¹) / ((pq.1 1)⁻¹ - (pq.2 1)⁻¹)) :=
    Infinite.exists_notMem_finset _
  obtain ⟨g, hg⟩ : ∃ g : ℝ² → ℝ, ∀ p, g p = (p 0)⁻¹ + s * (p 1)⁻¹ := ⟨_, fun _ => rfl⟩
  have hfinj : ∀ p ∈ T, ∀ q ∈ T, g p = g q → p = q := by
    intro p hp q hq h
    rw [hg, hg] at h
    by_cases h1 : (p 1)⁻¹ = (q 1)⁻¹
    · have h0 : (p 0)⁻¹ = (q 0)⁻¹ := by rw [h1] at h; linarith
      ext i; fin_cases i
      · exact inv_inj.mp h0
      · exact inv_inj.mp h1
    · exfalso
      apply hs
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      simp only
      have hd : (p 1)⁻¹ - (q 1)⁻¹ ≠ 0 := sub_ne_zero.mpr h1
      rw [div_eq_iff hd]
      linear_combination -h
  -- buckets
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊ε * n / 2⌋₊ := ⟨_, rfl⟩
  have hεn0 : 0 ≤ ε * (n : ℝ) / 2 := div_nonneg (mul_nonneg hε.le hn0.le) (by norm_num)
  have hm1 : (m : ℝ) ≤ ε * n / 2 := by rw [hm]; exact Nat.floor_le hεn0
  have hm2 : ε * n / 2 - 1 < (m : ℝ) := by rw [hm]; exact Nat.sub_one_lt_floor _
  have hm2' : ε * n / 4 < (m : ℝ) := by linarith
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hKm : n ≤ K * m := by
    have h1 : 4 / ε ≤ (K : ℝ) := by rw [hK]; exact Nat.le_ceil _
    have h2 : (4 / ε) * (ε * n / 4) ≤ (K : ℝ) * m :=
      mul_le_mul h1 hm2'.le (div_nonneg (mul_nonneg hε.le hn0.le) (by norm_num)) (Nat.cast_nonneg _)
    have e : (4 / ε) * (ε * n / 4) = n := by field_simp
    have : (n : ℝ) ≤ K * m := by linarith
    exact_mod_cast this
  obtain ⟨Ht, hHt⟩ : ∃ Ht : Finset ℝ, Ht = T.image g := ⟨_, rfl⟩
  obtain ⟨hr, hhr⟩ : ∃ hr : ℝ → ℕ, ∀ t, hr t = (Ht.filter (· < t)).card := ⟨_, fun _ => rfl⟩
  obtain ⟨bk, hbk⟩ : ∃ bk : ℝ² → ℕ, ∀ p, bk p = hr (g p) / m := ⟨_, fun _ => rfl⟩
  have hbkK : ∀ p ∈ T, bk p ≤ K := by
    intro p hp
    have h1 : g p ∈ Ht := by rw [hHt]; exact Finset.mem_image_of_mem _ hp
    have h2 := hr_bound hhr h1
    have h3 : Ht.card ≤ n := by rw [hHt, hn]; exact Finset.card_image_le
    rw [hbk]
    calc hr (g p) / m ≤ n / m := Nat.div_le_div_right (by omega)
      _ ≤ K := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hKm)
  have hsep : ∀ p q, bk p < bk q → g p < g q := by
    intro p q h
    rw [hbk, hbk] at h
    exact band_sep hhr m h
  have hbkcard : ∀ k, (T.filter (fun p => bk p = k)).card ≤ m := by
    intro k
    refine le_trans ?_ (band_card hhr hmpos k)
    apply Finset.card_le_card_of_injOn g
    · intro p hp
      obtain ⟨hpW, hpk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe, Finset.mem_filter, hHt]
      exact ⟨Finset.mem_image_of_mem _ hpW, by rw [← hbk]; exact hpk⟩
    · intro p hp q hq h
      exact hfinj p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1 q
        (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1 h
  -- same-bucket pairs
  set P2 := (T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2 ∧ bk pq.1 = bk pq.2) with hP2
  have hP2card : P2.card ≤ n * m := by
    have hmaps : ∀ pq ∈ P2, pq.1 ∈ T := fun pq h =>
      (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ p ∈ T, (P2.filter (fun pq => pq.1 = p)).card ≤ ∑ _p ∈ T, m := by
          apply Finset.sum_le_sum
          intro p hp
          refine le_trans ?_ (hbkcard (bk p))
          apply Finset.card_le_card_of_injOn Prod.snd
          · intro pq h
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h)
            obtain ⟨h3, -, h4⟩ := Finset.mem_filter.mp h1
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨(Finset.mem_product.mp h3).2, by rw [← h4, h2]⟩
          · intro x hx y hy hxy
            have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
            have hy2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
            exact Prod.ext (hx2.trans hy2.symm) hxy
      _ = n * m := by rw [Finset.sum_const, smul_eq_mul, hn]
  -- blocks with two points in a bucket are charged to such a pair
  set Lb := Lall.filter (fun e => ∃ p ∈ B e, ∃ q ∈ B e, p ≠ q ∧ bk p = bk q) with hLb
  set Lg := Lall.filter (fun e => ¬ ∃ p ∈ B e, ∃ q ∈ B e, p ≠ q ∧ bk p = bk q) with hLg
  have hLbg : Lb.card + Lg.card = Lall.card := Finset.card_filter_add_card_filter_not _
  have hLb_le : Lb.card ≤ P2.card := by
    have hex : ∀ e ∈ Lb, ∃ pq, pq ∈ P2 ∧ pq.1 ∈ B e ∧ pq.2 ∈ B e := by
      intro e he
      obtain ⟨-, p, hp, q, hq, hpq, hb⟩ := Finset.mem_filter.mp he
      exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBT e hp, hBT e hq⟩, hpq, hb⟩, hp, hq⟩
    choose! w hw1 hw2 hw3 using hex
    apply Finset.card_le_card_of_injOn w
    · intro e he
      exact Finset.mem_coe.mpr (hw1 e (Finset.mem_coe.mp he))
    · intro e he f hf hef
      have he' := Finset.mem_coe.mp he
      have hf' := Finset.mem_coe.mp hf
      have a1 : (w e).1 ∈ B f := by rw [hef]; exact hw2 f hf'
      have a2 : (w e).2 ∈ B f := by rw [hef]; exact hw3 f hf'
      rcases hBuniq e f (w e).1 (w e).2 (hw2 e he') (hw3 e he') a1 a2 with h | h
      · exact absurd h (Finset.mem_filter.mp (hw1 e he')).2.1
      · exact h
  have hLgR : ε * (n : ℝ) ^ 2 / 2 ≤ Lg.card := by
    have h1 : (P2.card : ℝ) ≤ n * m := by exact_mod_cast hP2card
    have h2 : (n : ℝ) * m ≤ n * (ε * n / 2) := mul_le_mul_of_nonneg_left hm1 hn0.le
    have h3 : (Lb.card : ℝ) ≤ P2.card := by exact_mod_cast hLb_le
    have h4 : (Lb.card : ℝ) + Lg.card = Lall.card := by exact_mod_cast hLbg
    have e : (n : ℝ) * (ε * n / 2) = ε * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  -- pigeonhole on the buckets met and the bucket of a dense point
  have hUex : ∀ e ∈ Lall, ∃ p, p ∈ U ∧ p ∈ B e := fun e he => (hLmem e he).2
  choose! u hu1 hu2 using hUex
  obtain ⟨BL, hBL⟩ : ∃ BL : ℝ × ℝ → Finset ℕ, ∀ e, BL e = (B e).image bk := ⟨_, fun _ => rfl⟩
  have hmaps : ∀ e ∈ Lg, (BL e, bk (u e)) ∈ (Finset.range (K + 1)).powerset ×ˢ Finset.range (K + 1) := by
    intro e he
    have heL := (Finset.mem_filter.mp he).1
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (Nat.lt_succ_of_le (hbkK _ (hUT (hu1 e heL))))⟩
    rw [Finset.mem_powerset, hBL]
    intro b hb
    obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hb
    rw [← hpb]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbkK p (hBT e hp)))
  have htne : ((Finset.range (K + 1)).powerset ×ˢ Finset.range (K + 1)).Nonempty :=
    ⟨(∅, 0), Finset.mem_product.mpr ⟨Finset.empty_mem_powerset _, Finset.mem_range.mpr (Nat.succ_pos K)⟩⟩
  have hpcard : ((Finset.range (K + 1)).powerset ×ˢ Finset.range (K + 1)).card = Pc := by
    rw [Finset.card_product, Finset.card_powerset, Finset.card_range, hPcdef]
  obtain ⟨⟨B0, β⟩, -, hB0⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps htne
    (b := (Lg.card : ℝ) / Pc) (by rw [nsmul_eq_mul, hpcard, mul_div_cancel₀ _ hPc.ne'])
  set V := Lg.filter (fun e => (BL e, bk (u e)) = (B0, β)) with hV
  have hVbig : ε / (2 * (Pc : ℝ)) * (n : ℝ) ^ 2 ≤ V.card := by
    have e : ε / (2 * (Pc : ℝ)) * (n : ℝ) ^ 2 = (ε * (n : ℝ) ^ 2 / 2) / Pc := by ring
    rw [e]
    exact ((div_le_div_iff_of_pos_right hPc).mpr hLgR).trans hB0
  have hVpos : 0 < V.card := by
    have h1 : (0 : ℝ) < ε / (2 * (Pc : ℝ)) * (n : ℝ) ^ 2 :=
      mul_pos (div_pos hε (mul_pos two_pos hPc)) (by positivity)
    have : (0 : ℝ) < V.card := lt_of_lt_of_le h1 hVbig
    exact_mod_cast this
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hVpos
  have hVmem : ∀ e ∈ V, e ∈ Lall ∧ (¬ ∃ p ∈ B e, ∃ q ∈ B e, p ≠ q ∧ bk p = bk q) ∧
      BL e = B0 ∧ bk (u e) = β := by
    intro e he
    obtain ⟨heg, hpat⟩ := Finset.mem_filter.mp he
    obtain ⟨heL, hgood⟩ := Finset.mem_filter.mp heg
    exact ⟨heL, hgood, (Prod.mk.inj hpat).1, (Prod.mk.inj hpat).2⟩
  obtain ⟨he0L, he0g, he0B, he0u⟩ := hVmem e0 he0
  have hB04 : B0.card = 4 := by
    rw [← he0B, hBL, Finset.card_image_of_injOn, (hLmem e0 he0L).1]
    intro p hp q hq hpq
    by_contra hne
    exact he0g ⟨p, Finset.mem_coe.mp hp, q, Finset.mem_coe.mp hq, hne, hpq⟩
  have hβ : β ∈ B0 := by
    rw [← he0B, ← he0u, hBL]
    exact Finset.mem_image_of_mem bk (hu2 e0 he0L)
  obtain ⟨es, hes⟩ : ∃ es : Fin 4 → ℕ, ∀ i, es i = ((B0.orderIsoOfFin hB04) i : ℕ) :=
    ⟨_, fun _ => rfl⟩
  have hes_mem : ∀ i, es i ∈ B0 := fun i => by rw [hes]; exact ((B0.orderIsoOfFin hB04) i).2
  have hes_lt : ∀ i j, i < j → es i < es j := by
    intro i j hij
    rw [hes, hes]
    exact (B0.orderIsoOfFin hB04).strictMono hij
  obtain ⟨mi, hmi⟩ : ∃ mi : Fin 4, mi = (B0.orderIsoOfFin hB04).symm ⟨β, hβ⟩ := ⟨_, rfl⟩
  have hesm : es mi = β := by
    rw [hes, hmi, OrderIso.apply_symm_apply]
  refine ⟨s, fun i => (if i = mi then U else T).filter (fun p => bk p = es i), mi, V, ?_, ?_, ?_, hVbig, ?_⟩
  · intro i p hp
    have hp' := (Finset.mem_filter.mp hp).1
    split_ifs at hp' with h
    · exact hUT hp'
    · exact hp'
  · intro p hp
    have hp' : p ∈ (if mi = mi then U else T).filter (fun p => bk p = es mi) := hp
    rw [if_pos rfl] at hp'
    exact (Finset.mem_filter.mp hp').1
  · intro i j hij p hp q hq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have := hsep p q (by rw [hp', hq']; exact hes_lt i j hij)
    rw [hg, hg] at this
    exact this
  · intro e he i
    obtain ⟨heL, -, heB, heu⟩ := hVmem e he
    by_cases him : i = mi
    · rw [him]
      refine ⟨u e, Finset.mem_filter.mpr ⟨?_, by rw [heu, hesm]⟩, hu2 e heL⟩
      rw [if_pos rfl]
      exact hu1 e heL
    · have hi : es i ∈ BL e := by rw [heB]; exact hes_mem i
      rw [hBL] at hi
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hi
      refine ⟨p, Finset.mem_filter.mpr ⟨?_, hpe⟩, hp⟩
      rw [if_neg him]
      exact hBT e hp

end OMAProof77360H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R2.H1 := OMAProof77360H1.main
