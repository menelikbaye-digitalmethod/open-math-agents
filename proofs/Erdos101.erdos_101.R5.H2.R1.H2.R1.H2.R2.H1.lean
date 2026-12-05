import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R2
import Mathlib
namespace OMAProof77308H1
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

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq

lemma cut_lemma {U : Finset ℝ²} {f : ℝ² → ℝ} {bk : ℝ² → ℕ}
    (hsep : ∀ p q, bk p < bk q → f p < f q) (j : ℕ) :
    ∃ a : ℝ, ∀ p ∈ U, ∀ q ∈ U, bk p < j → j ≤ bk q → f p < a ∧ a < f q := by
  by_cases h : ∃ p ∈ U, ∃ q ∈ U, bk p < j ∧ j ≤ bk q
  · obtain ⟨p0, hp0, q0, hq0, hp0j, hq0j⟩ := h
    have hA : ((U.filter (fun p => bk p < j)).image f).Nonempty :=
      ⟨f p0, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hp0, hp0j⟩)⟩
    have hB : ((U.filter (fun q => j ≤ bk q)).image f).Nonempty :=
      ⟨f q0, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hq0, hq0j⟩)⟩
    have hAB : ((U.filter (fun p => bk p < j)).image f).max' hA <
        ((U.filter (fun q => j ≤ bk q)).image f).min' hB := by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.max'_mem _ hA)
      obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp (Finset.min'_mem _ hB)
      rw [← hxe, ← hye]
      exact hsep x y (lt_of_lt_of_le (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    refine ⟨(((U.filter (fun p => bk p < j)).image f).max' hA +
      ((U.filter (fun q => j ≤ bk q)).image f).min' hB) / 2, ?_⟩
    intro p hp q hq hpj hqj
    have h1 : f p ≤ ((U.filter (fun p => bk p < j)).image f).max' hA :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hp, hpj⟩))
    have h2 : ((U.filter (fun q => j ≤ bk q)).image f).min' hB ≤ f q :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hq, hqj⟩))
    constructor <;> linarith
  · refine ⟨0, ?_⟩
    intro p hp q hq hpj hqj
    exact (h ⟨p, hp, q, hq, hpj, hqj⟩).elim

theorem main : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R2.H1 := by
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈4 / ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨Pc, hPcdef⟩ : ∃ Pc : ℕ, Pc = 2 ^ (K + 1) := ⟨_, rfl⟩
  have hPc : (0 : ℝ) < (Pc : ℝ) := by rw [hPcdef]; positivity
  refine ⟨ε / (2 * (Pc : ℝ)), div_pos hε (mul_pos two_pos hPc), ⌈8 / ε⌉₊ + 1, ?_⟩
  intro U F hM hF hFL
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = U.card := ⟨_, rfl⟩
  rw [← hn] at hM hF ⊢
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
  -- injective linear functional
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam ∉ ((U ×ˢ U).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)) := Infinite.exists_notMem_finset _
  set f : ℝ² →ₗ[ℝ] ℝ := ((EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ) +
    lam • (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)).toLinearMap with hf
  have hfapp : ∀ p : ℝ², f p = p 0 + lam * p 1 := by
    intro p; rw [hf]; simp
  have hfinj : ∀ p ∈ U, ∀ q ∈ U, f p = f q → p = q := by
    intro p hp q hq h
    rw [hfapp, hfapp] at h
    by_cases h1 : p 1 = q 1
    · have h0 : p 0 = q 0 := by rw [h1] at h; linarith
      ext i; fin_cases i
      · exact h0
      · exact h1
    · exfalso
      apply hlam
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      simp only
      have hd : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp
      linarith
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
  obtain ⟨Ht, hHt⟩ : ∃ Ht : Finset ℝ, Ht = U.image f := ⟨_, rfl⟩
  obtain ⟨hr, hhr⟩ : ∃ hr : ℝ → ℕ, ∀ t, hr t = (Ht.filter (· < t)).card := ⟨_, fun _ => rfl⟩
  obtain ⟨bk, hbk⟩ : ∃ bk : ℝ² → ℕ, ∀ p, bk p = hr (f p) / m := ⟨_, fun _ => rfl⟩
  have hHcard : Ht.card ≤ n := by rw [hHt, hn]; exact Finset.card_image_le
  have hbkK : ∀ p ∈ U, bk p ≤ K := by
    intro p hp
    have h1 : f p ∈ Ht := by rw [hHt]; exact Finset.mem_image_of_mem _ hp
    have h2 := hr_bound hhr h1
    rw [hbk]
    calc hr (f p) / m ≤ n / m := Nat.div_le_div_right (by omega)
      _ ≤ K := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hKm)
  have hsep : ∀ p q, bk p < bk q → f p < f q := by
    intro p q h
    rw [hbk, hbk] at h
    exact band_sep hhr m h
  have hbkcard : ∀ k, (U.filter (fun p => bk p = k)).card ≤ m := by
    intro k
    refine le_trans ?_ (band_card hhr hmpos k)
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hpW, hpk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe, Finset.mem_filter, hHt]
      exact ⟨Finset.mem_image_of_mem _ hpW, by rw [← hbk]; exact hpk⟩
    · intro p hp q hq h
      exact hfinj p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1 q
        (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1 h
  -- same-bucket pairs
  set P2 := (U ×ˢ U).filter (fun pq => pq.1 ≠ pq.2 ∧ bk pq.1 = bk pq.2) with hP2
  have hP2card : P2.card ≤ n * m := by
    have hmaps : ∀ pq ∈ P2, pq.1 ∈ U := fun pq h =>
      (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ p ∈ U, (P2.filter (fun pq => pq.1 = p)).card ≤ ∑ _p ∈ U, m := by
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
  -- lines split by whether two of their points share a bucket
  have hFU : ∀ L ∈ F, (U.filter (fun p => p ∈ L)).card = 4 := fun L hL => l4_four (hFL L hL)
  set Fb := F.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ bk p = bk q ∧ p ∈ L ∧ q ∈ L) with hFb
  set Fg := F.filter (fun L => ¬ ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ bk p = bk q ∧ p ∈ L ∧ q ∈ L) with hFg
  have hFbg : Fb.card + Fg.card = F.card := Finset.card_filter_add_card_filter_not _
  have hFb_le : Fb.card ≤ P2.card := by
    apply Finset.card_le_card_of_surjOn (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])
    intro L hL
    obtain ⟨hLF, p, hp, q, hq, hpq, hb, hpL, hqL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
    exact ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq, hb⟩),
      line_eq_of_two (hFL L hLF) hpL hqL hpq⟩
  have hFgR : ε * (n : ℝ) ^ 2 / 2 ≤ Fg.card := by
    have h1 : (P2.card : ℝ) ≤ n * m := by exact_mod_cast hP2card
    have h2 : (n : ℝ) * m ≤ n * (ε * n / 2) := mul_le_mul_of_nonneg_left hm1 hn0.le
    have h3 : (Fb.card : ℝ) ≤ P2.card := by exact_mod_cast hFb_le
    have h4 : (Fb.card : ℝ) + Fg.card = F.card := by exact_mod_cast hFbg
    have e : (n : ℝ) * (ε * n / 2) = ε * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  -- pigeonhole on the set of buckets met by a line
  obtain ⟨BL, hBL⟩ : ∃ BL : AffineSubspace ℝ ℝ² → Finset ℕ,
      ∀ L, BL L = (U.filter (fun p => p ∈ L)).image bk := ⟨_, fun _ => rfl⟩
  have hmaps : ∀ L ∈ Fg, BL L ∈ (Finset.range (K + 1)).powerset := by
    intro L hL
    rw [Finset.mem_powerset, hBL]
    intro b hb
    obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hb
    rw [← hpb]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbkK p (Finset.mem_filter.mp hp).1))
  have htne : ((Finset.range (K + 1)).powerset).Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hpcard : ((Finset.range (K + 1)).powerset).card = Pc := by
    rw [Finset.card_powerset, Finset.card_range, hPcdef]
  obtain ⟨B0, -, hB0⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps htne
    (b := (Fg.card : ℝ) / Pc) (by rw [nsmul_eq_mul, hpcard, mul_div_cancel₀ _ hPc.ne'])
  set V := Fg.filter (fun L => BL L = B0) with hV
  have hVbig : ε / (2 * (Pc : ℝ)) * (n : ℝ) ^ 2 ≤ V.card := by
    have e : ε / (2 * (Pc : ℝ)) * (n : ℝ) ^ 2 = (ε * (n : ℝ) ^ 2 / 2) / Pc := by ring
    rw [e]
    exact ((div_le_div_iff_of_pos_right hPc).mpr hFgR).trans hB0
  have hVpos : 0 < V.card := by
    have h1 : (0 : ℝ) < ε / (2 * (Pc : ℝ)) * (n : ℝ) ^ 2 :=
      mul_pos (div_pos hε (mul_pos two_pos hPc)) (by positivity)
    have : (0 : ℝ) < V.card := lt_of_lt_of_le h1 hVbig
    exact_mod_cast this
  obtain ⟨L0, hL0⟩ := Finset.card_pos.mp hVpos
  have hgoodinj : ∀ L ∈ Fg, Set.InjOn bk (U.filter (fun p => p ∈ L) : Set ℝ²) := by
    intro L hL p hp q hq hpq
    by_contra hne
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    exact (Finset.mem_filter.mp hL).2 ⟨p, hp'.1, q, hq'.1, hne, hpq, hp'.2, hq'.2⟩
  have hB04 : B0.card = 4 := by
    obtain ⟨hL0g, hL0B⟩ := Finset.mem_filter.mp hL0
    rw [← hL0B, hBL, Finset.card_image_of_injOn (hgoodinj L0 hL0g),
      hFU L0 (Finset.mem_filter.mp hL0g).1]
  set e := B0.orderEmbOfFin hB04 with he
  have e01 : e 0 < e 1 := e.strictMono (by decide)
  have e12 : e 1 < e 2 := e.strictMono (by decide)
  have e23 : e 2 < e 3 := e.strictMono (by decide)
  obtain ⟨a, ha⟩ := cut_lemma (U := U) hsep (e 1)
  obtain ⟨b, hb⟩ := cut_lemma (U := U) hsep (e 2)
  obtain ⟨c, hc⟩ := cut_lemma (U := U) hsep (e 3)
  refine ⟨f, a, b, c, (U ×ˢ U).filter (fun pq => line[ℝ, pq.1, pq.2] ∈ V ∧ f pq.1 < a ∧ c < f pq.2 ∧
    ∃ v ∈ U, ∃ w ∈ U, a < f v ∧ f v < b ∧ b < f w ∧ f w < c ∧
      v ∈ line[ℝ, pq.1, pq.2] ∧ w ∈ line[ℝ, pq.1, pq.2]), ?_, ?_⟩
  · refine hVbig.trans ?_
    have : V.card ≤ ((U ×ˢ U).filter (fun pq => line[ℝ, pq.1, pq.2] ∈ V ∧ f pq.1 < a ∧ c < f pq.2 ∧
        ∃ v ∈ U, ∃ w ∈ U, a < f v ∧ f v < b ∧ b < f w ∧ f w < c ∧
          v ∈ line[ℝ, pq.1, pq.2] ∧ w ∈ line[ℝ, pq.1, pq.2])).card := by
      apply Finset.card_le_card_of_surjOn (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])
      intro L hL
      have hLV := Finset.mem_coe.mp hL
      obtain ⟨hLg, hLB⟩ := Finset.mem_filter.mp hLV
      have hLF := (Finset.mem_filter.mp hLg).1
      have hpt : ∀ i : Fin 4, ∃ x ∈ U, x ∈ L ∧ bk x = e i := by
        intro i
        have hi : e i ∈ BL L := by rw [hLB]; exact Finset.orderEmbOfFin_mem B0 hB04 i
        rw [hBL] at hi
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hi
        exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, hxe⟩
      obtain ⟨x0, hx0, hx0L, hx0e⟩ := hpt 0
      obtain ⟨x1, hx1, hx1L, hx1e⟩ := hpt 1
      obtain ⟨x2, hx2, hx2L, hx2e⟩ := hpt 2
      obtain ⟨x3, hx3, hx3L, hx3e⟩ := hpt 3
      have hne : x0 ≠ x3 := by
        intro h
        rw [h, hx3e] at hx0e
        have := e01.trans (e12.trans e23)
        omega
      have hline : line[ℝ, x0, x3] = L := line_eq_of_two (hFL L hLF) hx0L hx3L hne
      have c01 := ha x0 hx0 x1 hx1 (by rw [hx0e]; exact e01) (by rw [hx1e])
      have c12 := hb x1 hx1 x2 hx2 (by rw [hx1e]; exact e12) (by rw [hx2e])
      have c23 := hc x2 hx2 x3 hx3 (by rw [hx2e]; exact e23) (by rw [hx3e])
      refine ⟨(x0, x3), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx0, hx3⟩, ?_⟩), hline⟩
      simp only
      rw [hline]
      exact ⟨hLV, c01.1, c23.2, x1, hx1, x2, hx2, c01.2, c12.1, c12.2, c23.1, hx1L, hx2L⟩
    exact_mod_cast this
  · intro pq hpq
    obtain ⟨hprod, -, h1, h2, v, hv, w, hw, h3⟩ := Finset.mem_filter.mp hpq
    exact ⟨(Finset.mem_product.mp hprod).1, (Finset.mem_product.mp hprod).2, h1, h2, v, hv, w, hw, h3⟩

end OMAProof77308H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R2.H1 := OMAProof77308H1.main
