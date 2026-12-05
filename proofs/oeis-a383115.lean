import OMAStatements.S_oeis_a383115

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Filter Finset

namespace OMA.S_oeis_a383115.Proof

private lemma lo_mem {m : ℕ} (hm : 0 < m) :
    lo m ∈ (Nat.divisors m).filter (fun d => d * d ≤ m) := by
  have h1 : 1 ∈ (Nat.divisors m).filter (fun d => d * d ≤ m) := by
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd m, hm.ne'⟩, by nlinarith⟩
  obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨1, h1⟩ id
  unfold lo
  rw [hsup]
  exact hd

private lemma lo_dvd {m : ℕ} (hm : 0 < m) : lo m ∣ m :=
  (Nat.mem_divisors.mp (mem_filter.mp (lo_mem hm)).1).1

private lemma lo_sq_le {m : ℕ} (hm : 0 < m) : lo m * lo m ≤ m :=
  (mem_filter.mp (lo_mem hm)).2

private lemma lo_pos {m : ℕ} (hm : 0 < m) : 0 < lo m :=
  Nat.pos_of_dvd_of_pos (lo_dvd hm) hm

private lemma le_lo {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) (hsq : d * d ≤ m) :
    d ≤ lo m := by
  have hmem : d ∈ (Nat.divisors m).filter (fun x => x * x ≤ m) := by
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hd, hm.ne'⟩, hsq⟩
  exact Finset.le_sup (f := id) hmem

private lemma lo_mul_hi {m : ℕ} (hm : 0 < m) : lo m * hi m = m :=
  Nat.mul_div_cancel' (lo_dvd hm)

private lemma sum_a_eq_card (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n =
      ((Finset.Icc 1 (N ^ 2 + 2 * N)).filter (fun m => C m = 1)).card := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ih]
    unfold a
    have hunion : Finset.Icc 1 ((N + 1) ^ 2 + 2 * (N + 1)) =
        Finset.Icc 1 (N ^ 2 + 2 * N) ∪
          Finset.Icc ((N + 1) ^ 2) ((N + 1) ^ 2 + 2 * (N + 1)) := by
      ext m
      simp only [mem_Icc, mem_union]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hm : m ≤ N ^ 2 + 2 * N
        · exact Or.inl ⟨h1, hm⟩
        · exact Or.inr ⟨by nlinarith, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by nlinarith⟩
        · exact ⟨by nlinarith, h2⟩
    have hdisj : Disjoint
        ((Finset.Icc 1 (N ^ 2 + 2 * N)).filter (fun m => C m = 1))
        ((Finset.Icc ((N + 1) ^ 2) ((N + 1) ^ 2 + 2 * (N + 1))).filter (fun m => C m = 1)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [mem_filter, mem_Icc] at hm1 hm2
      nlinarith
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private def Box (k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (k ^ 2) ((k + 1) ^ 2) ×ˢ Finset.Ico ((k + 1) ^ 2) ((k + 2) ^ 2)

private lemma card_Box (k : ℕ) : (Box k).card = (2 * k + 1) * (2 * k + 3) := by
  unfold Box
  rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico]
  have h1 : (k + 1) ^ 2 - k ^ 2 = 2 * k + 1 := by
    have : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
    omega
  have h2 : (k + 2) ^ 2 - (k + 1) ^ 2 = 2 * k + 3 := by
    have : (k + 2) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
    omega
  rw [h1, h2]

private lemma sum_card_Box (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ((Box k).card : ℝ) =
      4 / 3 * (M : ℝ) ^ 3 + 6 * (M : ℝ) ^ 2 + 23 / 3 * (M : ℝ) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), ih, card_Box]
    push_cast
    ring

private lemma sqrt_eq_of_Ico {k x : ℕ} (h1 : k ^ 2 ≤ x) (h2 : x < (k + 1) ^ 2) :
    Nat.sqrt x = k := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by simpa [pow_two] using h2))
  · exact Nat.le_sqrt.mpr (by simpa [pow_two] using h1)

private lemma card_upper_bound (N : ℕ) :
    ((Finset.Icc 1 (N ^ 2 + 2 * N)).filter (fun m => C m = 1)).card ≤
      ∑ k ∈ Finset.Icc 1 (Nat.sqrt N), (Box k).card := by
  set S := (Finset.Icc 1 (N ^ 2 + 2 * N)).filter (fun m => C m = 1)
  set U := (Finset.Icc 1 (Nat.sqrt N)).biUnion Box
  have hcard : S.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun m => (lo m, hi m))
    · intro m hm
      simp only [S, Finset.mem_coe, mem_filter, mem_Icc] at hm
      obtain ⟨⟨hm1, hm2⟩, hC⟩ := hm
      have hmpos : 0 < m := by omega
      have hlo_pos : 0 < lo m := lo_pos hmpos
      set k := Nat.sqrt (lo m)
      have hk1 : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
      have hhi_sqrt : Nat.sqrt (hi m) = k + 1 := by
        unfold C at hC
        omega
      have hd1 : k ^ 2 ≤ lo m := by simpa [pow_two] using Nat.sqrt_le (lo m)
      have hd2 : lo m < (k + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt (lo m)
      have he1 : (k + 1) ^ 2 ≤ hi m := by
        simpa [pow_two, hhi_sqrt] using Nat.sqrt_le (hi m)
      have he2 : hi m < (k + 2) ^ 2 := by
        simpa [pow_two, hhi_sqrt] using Nat.lt_succ_sqrt (hi m)
      have hk_le : k ≤ Nat.sqrt N := by
        apply Nat.le_sqrt.mpr
        have hmul : k ^ 2 * (k + 1) ^ 2 ≤ m := by
          calc k ^ 2 * (k + 1) ^ 2 ≤ lo m * hi m := Nat.mul_le_mul hd1 he1
            _ = m := lo_mul_hi hmpos
        have hk4 : k ^ 2 * k ^ 2 < (N + 1) ^ 2 := by nlinarith
        nlinarith
      simp only [U, Finset.mem_coe, Finset.mem_biUnion, mem_Icc]
      exact ⟨k, ⟨hk1, hk_le⟩, Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hd1, hd2⟩,
        Finset.mem_Ico.mpr ⟨he1, he2⟩⟩⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [S, Finset.mem_coe, mem_filter, mem_Icc] at hm₁ hm₂
      have h1 : lo m₁ = lo m₂ := congrArg Prod.fst heq
      have h2 : hi m₁ = hi m₂ := congrArg Prod.snd heq
      calc m₁ = lo m₁ * hi m₁ := (lo_mul_hi (by omega)).symm
        _ = lo m₂ * hi m₂ := by rw [h1, h2]
        _ = m₂ := lo_mul_hi (by omega)
  exact hcard.trans Finset.card_biUnion_le

private def Good (k : ℕ) : Finset (ℕ × ℕ) :=
  (Box k).filter (fun p => lo (p.1 * p.2) = p.1)

private def Bad (k : ℕ) : Finset (ℕ × ℕ) :=
  (Box k).filter (fun p => lo (p.1 * p.2) ≠ p.1)

private lemma card_Good_add_Bad (k : ℕ) :
    (Good k).card + (Bad k).card = (Box k).card := by
  have hdisj : Disjoint (Good k) (Bad k) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Good, Bad, mem_filter] at h1 h2
    exact h2.2 h1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext p
  simp only [Good, Bad, mem_union, mem_filter]
  tauto

private lemma card_Bad_le {k : ℕ} (hk : 10 ≤ k) :
    (Bad k).card ≤ 78000 * k := by
  let dom : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
    ((Finset.range (10 * k) ×ˢ Finset.range 50) ×ˢ Finset.range 12) ×ˢ Finset.range 13
  let f : (((ℕ × ℕ) × ℕ) × ℕ) → ℕ × ℕ := fun x =>
    let g := x.1.1.1
    let δw := x.1.1.2
    let δu := x.1.2
    let δv := x.2
    (g * (k ^ 2 / g + δu), (g + δw) * ((k + 1) ^ 2 / (g + δw) + δv))
  have hsub : Bad k ⊆ dom.image f := by
    intro ⟨d, e⟩ hp
    simp only [Bad, mem_filter, Box, mem_product, mem_Ico] at hp
    obtain ⟨⟨⟨hd1, hd2⟩, ⟨he1, he2⟩⟩, hne⟩ := hp
    have hd_pos : 0 < d := by nlinarith
    have he_pos : 0 < e := by nlinarith
    have hde_pos : 0 < d * e := Nat.mul_pos hd_pos he_pos
    have hd_le_lo : d ≤ lo (d * e) :=
      le_lo hde_pos (dvd_mul_right d e) (by nlinarith)
    have hd_lt_lo : d < lo (d * e) := lt_of_le_of_ne hd_le_lo (Ne.symm hne)
    set d' := lo (d * e)
    have hd'_dvd : d' ∣ d * e := lo_dvd hde_pos
    have hd'_sq : d' * d' ≤ d * e := lo_sq_le hde_pos
    set g := Nat.gcd d d'
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d' hd_pos
    set u := d / g
    set v := d' / g
    have hgu : g * u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d d')
    have hgv : g * v = d' := Nat.mul_div_cancel' (Nat.gcd_dvd_right d d')
    have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
    have hu_pos : 0 < u := by nlinarith only [hd_pos, hgu]
    have huv : u < v := by nlinarith only [hgu, hgv, hd_lt_lo]
    have hv_pos : 0 < v := by omega
    have hv_dvd_ue : v ∣ u * e := by
      have : g * v ∣ g * (u * e) := by
        rw [hgv, ← mul_assoc, hgu]
        exact hd'_dvd
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
    have hv_dvd_e : v ∣ e := hcop.symm.dvd_of_dvd_mul_left hv_dvd_ue
    set w := e / v
    have hvw : v * w = e := Nat.mul_div_cancel' hv_dvd_e
    have hw_pos : 0 < w := by nlinarith only [he_pos, hvw]
    have hgv_le_uw : g * v ≤ u * w := by
      have : (g * v) * (g * v) ≤ (g * v) * (u * w) := by
        calc (g * v) * (g * v) = d' * d' := by rw [hgv]
          _ ≤ d * e := hd'_sq
          _ = (g * u) * (v * w) := by rw [hgu, hvw]
          _ = (g * v) * (u * w) := by ring
      exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos hg_pos hv_pos)
    have hgw : g < w := by nlinarith only [hgv_le_uw, huv, hu_pos, hg_pos]
    have h5u : k < 5 * u := by
      have hgv_lt : g * v < (k + 2) ^ 2 := by nlinarith only [hgw, hvw, he2, hv_pos]
      have h1 : k ^ 2 * v < u * (k + 2) ^ 2 := by nlinarith only [hd1, hgu, hgv_lt, hu_pos, hv_pos]
      have h2 : k * k < 5 * k * u := by nlinarith only [h1, huv, hk, hu_pos]
      nlinarith only [h2, hk]
    have hk2w : k ^ 2 * w < g * (k + 2) ^ 2 := by
      have hwu_lt : w * u < (k + 2) ^ 2 := by nlinarith only [huv, hvw, he2, hw_pos]
      nlinarith only [hd1, hgu, hwu_lt, hg_pos, hw_pos]
    have h5g : k < 5 * g := by
      have h2 : k * k < 5 * k * g := by nlinarith only [hk2w, hgw, hk, hg_pos]
      nlinarith only [h2, hk]
    have hg_lt : g < 10 * k := by
      have h1 : g * k < 10 * k * k := by nlinarith only [h5u, hgu, hd2, hk, hg_pos]
      nlinarith only [h1, hk]
    have hdw_lt : w - g < 50 := by
      have h1 : k ^ 2 * w < k ^ 2 * (g + 50) := by nlinarith only [hk2w, hg_lt, hk]
      have h2 : w < g + 50 := by nlinarith only [h1, hk]
      omega
    have hq_u_le : k ^ 2 / g ≤ u := by
      calc k ^ 2 / g ≤ (g * u) / g := Nat.div_le_div_right (by omega)
        _ = u := Nat.mul_div_right u hg_pos
    have hdu_lt : u - k ^ 2 / g < 12 := by
      have hrem : k ^ 2 < g * (k ^ 2 / g + 1) := by
        have := Nat.lt_div_mul_add (a := k ^ 2) hg_pos
        linarith
      have hlt : 5 * g * u < 5 * g * (k ^ 2 / g + 12) := by
        nlinarith only [hrem, hgu, hd2, h5g, hk]
      have hlt2 : u < k ^ 2 / g + 12 := by nlinarith only [hlt, hg_pos]
      omega
    have hq_v_le : (k + 1) ^ 2 / w ≤ v := by
      calc (k + 1) ^ 2 / w ≤ (w * v) / w := Nat.div_le_div_right (by nlinarith only [he1, hvw])
        _ = v := Nat.mul_div_right v hw_pos
    have hdv_lt : v - (k + 1) ^ 2 / w < 13 := by
      have hrem : (k + 1) ^ 2 < w * ((k + 1) ^ 2 / w + 1) := by
        have := Nat.lt_div_mul_add (a := (k + 1) ^ 2) hw_pos
        linarith
      have h5w : k < 5 * w := by omega
      have hlt : 5 * w * v < 5 * w * ((k + 1) ^ 2 / w + 13) := by
        nlinarith only [hrem, hvw, he2, h5w, hk]
      have hlt2 : v < (k + 1) ^ 2 / w + 13 := by nlinarith only [hlt, hw_pos]
      omega
    rw [Finset.mem_image]
    refine ⟨(((g, w - g), u - k ^ 2 / g), v - (k + 1) ^ 2 / w), ?_, ?_⟩
    · simp only [dom, mem_product, mem_range]
      exact ⟨⟨⟨hg_lt, hdw_lt⟩, hdu_lt⟩, hdv_lt⟩
    · simp only [f]
      have hgw_eq : g + (w - g) = w := by omega
      have hu_eq : k ^ 2 / g + (u - k ^ 2 / g) = u := by omega
      have hv_eq : (k + 1) ^ 2 / w + (v - (k + 1) ^ 2 / w) = v := by omega
      rw [hgw_eq, hu_eq, hv_eq, hgu]
      exact Prod.ext rfl (by rw [mul_comm, hvw])
  calc (Bad k).card ≤ (dom.image f).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = 78000 * k := by
      simp only [dom, Finset.card_product, Finset.card_range]
      ring

private lemma card_lower_bound (N : ℕ) :
    ∑ k ∈ Finset.Icc 10 (Nat.sqrt N - 2), (Good k).card ≤
      ((Finset.Icc 1 (N ^ 2 + 2 * N)).filter (fun m => C m = 1)).card := by
  set S := (Finset.Icc 1 (N ^ 2 + 2 * N)).filter (fun m => C m = 1)
  set G := (Finset.Icc 10 (Nat.sqrt N - 2)).biUnion Good
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 10 (Nat.sqrt N - 2) : Set ℕ) Good := by
    intro k₁ _ k₂ _ hne
    change Disjoint (Good k₁) (Good k₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Good, Box, mem_filter, mem_product, mem_Ico] at hp1 hp2
    have h1 := sqrt_eq_of_Ico hp1.1.1.1 hp1.1.1.2
    have h2 := sqrt_eq_of_Ico hp2.1.1.1 hp2.1.1.2
    exact hne (h1.symm.trans h2)
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card_of_injOn (fun p => p.1 * p.2)
  · intro ⟨d, e⟩ hp
    simp only [Finset.mem_coe, mem_biUnion, mem_Icc, Good, Box, mem_filter, mem_product, mem_Ico] at hp
    obtain ⟨k, ⟨hk10, hkle⟩, ⟨⟨hd1, hd2⟩, ⟨he1, he2⟩⟩, hlo⟩ := hp
    have hd_pos : 0 < d := by nlinarith only [hk10, hd1]
    have he_pos : 0 < e := by nlinarith only [hk10, he1]
    have hks : k + 2 ≤ Nat.sqrt N := by omega
    have hsqN : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hprod_le : (k + 1) * (k + 2) ≤ N := by nlinarith only [hks, hsqN]
    have hde_le : d * e ≤ N ^ 2 + 2 * N := by
      have h1 : d * e < (k + 1) ^ 2 * (k + 2) ^ 2 := Nat.mul_lt_mul'' hd2 he2
      have h2 : (k + 1) ^ 2 * (k + 2) ^ 2 = ((k + 1) * (k + 2)) ^ 2 := by ring
      nlinarith only [h1, h2, hprod_le]
    have hhi : hi (d * e) = e := by
      unfold hi
      rw [hlo, Nat.mul_div_right e hd_pos]
    have hC : C (d * e) = 1 := by
      unfold C
      rw [hlo, hhi, sqrt_eq_of_Ico hd1 hd2, sqrt_eq_of_Ico he1 he2]
      push_cast
      ring
    simp only [S, Finset.mem_coe, mem_filter, mem_Icc]
    exact ⟨⟨by nlinarith only [hd_pos, he_pos], hde_le⟩, hC⟩
  · intro ⟨d₁, e₁⟩ hp1 ⟨d₂, e₂⟩ hp2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, mem_biUnion, mem_Icc, Good, Box, mem_filter, mem_product, mem_Ico] at hp1 hp2
    obtain ⟨k₁, ⟨hk1, _⟩, ⟨⟨hd1, _⟩, _⟩, hlo1⟩ := hp1
    obtain ⟨k₂, ⟨hk2, _⟩, ⟨⟨hd2, _⟩, _⟩, hlo2⟩ := hp2
    have hd1_eq : d₁ = d₂ := by
      rw [← hlo1, heq, hlo2]
    have hd1_pos : 0 < d₁ := by nlinarith only [hk1, hd1]
    have he1_eq : e₁ = e₂ := Nat.eq_of_mul_eq_mul_left hd1_pos (by simpa [hd1_eq] using heq)
    exact Prod.ext hd1_eq he1_eq

private lemma rpow_three_halves_eq_sqrt_cube (N : ℕ) :
    (N : ℝ) ^ ((3 : ℝ) / 2) = (Real.sqrt (N : ℝ)) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

private lemma ratio_upper {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / (4 / 3 * (N : ℝ) ^ ((3 : ℝ) / 2)) ≤
      1 + 11 / Real.sqrt (N : ℝ) := by
  set r := Real.sqrt (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hNpos
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact Real.one_le_sqrt.mpr this
  have hr_sq : r ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hs_le_r : (Nat.sqrt N : ℝ) ≤ r := by
    have h1 : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) := by
      exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le N : Nat.sqrt N ^ 2 ≤ N)
    nlinarith
  have hsum_le : (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) ≤
      4 / 3 * (Nat.sqrt N : ℝ) ^ 3 + 6 * (Nat.sqrt N : ℝ) ^ 2 + 23 / 3 * (Nat.sqrt N : ℝ) := by
    rw [← sum_card_Box]
    exact_mod_cast (sum_a_eq_card N ▸ card_upper_bound N)
  have hnum_le : (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) ≤ 4 / 3 * r ^ 3 + 14 * r ^ 2 := by
    have hs0 : (0 : ℝ) ≤ (Nat.sqrt N : ℝ) := Nat.cast_nonneg _
    have hs3 : (Nat.sqrt N : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hs0 hs_le_r 3
    have hs2 : (Nat.sqrt N : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hs0 hs_le_r 2
    nlinarith only [hsum_le, hs3, hs2, hs_le_r, hr1]
  rw [rpow_three_halves_eq_sqrt_cube, div_le_iff₀ (by positivity)]
  have hgoal : (1 + 11 / r) * (4 / 3 * r ^ 3) = 4 / 3 * r ^ 3 + 44 / 3 * r ^ 2 := by
    field_simp
    ring
  rw [hgoal]
  nlinarith

private lemma ratio_lower {N : ℕ} (hN : 144 ≤ N) :
    1 - 60000 / Real.sqrt (N : ℝ) ≤
      (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / (4 / 3 * (N : ℝ) ^ ((3 : ℝ) / 2)) := by
  set r := Real.sqrt (N : ℝ)
  set s := Nat.sqrt N
  have hs12 : 12 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hNpos
  have hr12 : 12 ≤ r := by
    have : (144 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hr_sq : r ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    nlinarith
  have hr_sq : r ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hr_lt_s1 : r < (s : ℝ) + 1 := by
    have h1 : (N : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (by simpa [pow_two] using Nat.lt_succ_sqrt N : N < (s + 1) ^ 2)
    push_cast at h1
    nlinarith
  have hs_le_r : (s : ℝ) ≤ r := by
    have h1 : (s : ℝ) ^ 2 ≤ (N : ℝ) := by
      exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le N : s ^ 2 ≤ N)
    nlinarith
  set m := s - 2
  have hm10 : 10 ≤ m := by omega
  have hm_real : (m : ℝ) = (s : ℝ) - 2 := by
    have : (m : ℝ) + 2 = (s : ℝ) := by exact_mod_cast (by omega : m + 2 = s)
    linarith
  have hlow_nat : ∑ k ∈ Finset.Icc 10 m, (Good k).card ≤ ∑ n ∈ Finset.Icc 1 N, a n := by
    rw [sum_a_eq_card]
    exact card_lower_bound N
  have hlow_real : ∑ k ∈ Finset.Icc 10 m, (((Box k).card : ℝ) - ((Bad k).card : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 N, (a n : ℝ) := by
    have h1 : ∑ k ∈ Finset.Icc 10 m, ((Good k).card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (a n : ℝ) := by
      exact_mod_cast hlow_nat
    refine le_trans (le_of_eq ?_) h1
    apply Finset.sum_congr rfl
    intro k _
    have := card_Good_add_Bad k
    have : ((Good k).card : ℝ) + ((Bad k).card : ℝ) = ((Box k).card : ℝ) := by exact_mod_cast this
    linarith
  rw [Finset.sum_sub_distrib] at hlow_real
  have hbox_split : ∑ k ∈ Finset.Icc 10 m, ((Box k).card : ℝ) =
      ∑ k ∈ Finset.Icc 1 m, ((Box k).card : ℝ) - ∑ k ∈ Finset.Icc 1 9, ((Box k).card : ℝ) := by
    have hu : Finset.Icc 1 m = Finset.Icc 1 9 ∪ Finset.Icc 10 m := by
      ext k
      simp only [mem_Icc, mem_union]
      omega
    have hd : Disjoint (Finset.Icc 1 9) (Finset.Icc 10 m) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [mem_Icc] at h1 h2
      omega
    rw [hu, Finset.sum_union hd]
    ring
  have hbox_val : ∑ k ∈ Finset.Icc 10 m, ((Box k).card : ℝ) =
      4 / 3 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 + 23 / 3 * (m : ℝ) - 1527 := by
    rw [hbox_split, sum_card_Box m, sum_card_Box 9]
    norm_num
  have hbad_le : ∑ k ∈ Finset.Icc 10 m, ((Bad k).card : ℝ) ≤ 78000 * (m : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 10 m, ((Bad k).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 10 m, (78000 * (m : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [mem_Icc] at hk
          have hbk : ((Bad k).card : ℝ) ≤ 78000 * (k : ℝ) := by
            exact_mod_cast card_Bad_le hk.1
          have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.2
          linarith
      _ = ((Finset.Icc 10 m).card : ℝ) * (78000 * (m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (78000 * (m : ℝ)) := by
          have hcard : ((Finset.Icc 10 m).card : ℝ) ≤ (m : ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : m + 1 - 10 ≤ m)
          nlinarith
      _ = 78000 * (m : ℝ) ^ 2 := by ring
  have hm_ge : r - 3 ≤ (m : ℝ) := by linarith
  have hm_le : (m : ℝ) ≤ r := by linarith
  have hnum_ge : 4 / 3 * r ^ 3 - 80000 * r ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, (a n : ℝ) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hm3 : (r - 3) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hm_ge 3
    have hm2 : (m : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hm0 hm_le 2
    have hr3 : (r - 3) ^ 3 = r ^ 3 - 9 * r ^ 2 + 27 * r - 27 := by ring
    nlinarith only [hr3, hm3, hm2, hm0, hr12, hlow_real, hbox_val, hbad_le]
  rw [rpow_three_halves_eq_sqrt_cube, le_div_iff₀ (by positivity)]
  have hgoal : (1 - 60000 / r) * (4 / 3 * r ^ 3) = 4 / 3 * r ^ 3 - 80000 * r ^ 2 := by
    field_simp
    ring
  rw [hgoal]
  exact hnum_ge

end OMA.S_oeis_a383115.Proof

open Filter OMA.S_oeis_a383115.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a383115.main := by
  have hsqrt_top : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun N : ℕ => 1 - 60000 / Real.sqrt (N : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqrt_top)
  have hhigh : Tendsto (fun N : ℕ => 1 + 11 / Real.sqrt (N : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 144] with N hN
    exact ratio_lower hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact ratio_upper hN
