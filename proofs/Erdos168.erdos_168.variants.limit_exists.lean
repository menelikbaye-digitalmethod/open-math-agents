import FormalConjectures.ErdosProblems.«168»

open Finset Filter Erdos168
open scoped Classical Topology

theorem OMA.solution : type_of% @Erdos168.erdos_168.variants.limit_exists := by
  let opt (U : Finset ℕ) := (U.powerset.filter NonTernary).sup card
  have le_opt {U S : Finset ℕ} (hS : S ⊆ U) (h : NonTernary S) : S.card ≤ opt U :=
    le_sup (mem_filter.mpr ⟨mem_powerset.mpr hS, h⟩)
  have opt_att (U : Finset ℕ) : ∃ S ⊆ U, NonTernary S ∧ S.card = opt U := by
    obtain ⟨S, hS, he⟩ := exists_mem_eq_sup (U.powerset.filter NonTernary) ⟨∅, by simp [NonTernary]⟩ card
    obtain ⟨hSU, h⟩ := mem_filter.mp hS
    exact ⟨S, mem_powerset.mp hSU, h, he.symm⟩
  have hF (N : ℕ) : F N = opt (Icc 1 N) := by
    have : IntervalNonTernarySets N = (Icc 1 N).powerset.filter NonTernary := by ext; simp [mem_IntervalNonTernarySets_iff, and_comm]
    simp only [F, opt, this]
  let cores (N : ℕ) := (Icc 1 N).filter (·.Coprime 6)
  let fac (Q m : ℕ) := Q.divisors.filter (· ≤ m)
  let prof (Q m : ℕ) := opt (fac Q m)
  let app (k N : ℕ) := ∑ c ∈ cores N, prof (6 ^ k) (N / c)
  have cuniq {c c' d d' t : ℕ} (hc : c.Coprime 6) (hc' : c'.Coprime 6) (hd : d ∣ 6 ^ t) (hd' : d' ∣ 6 ^ t)
      (h : c * d = c' * d') : c = c' :=
    Nat.dvd_antisymm (((hc.pow_right t).of_dvd_right hd').dvd_of_dvd_mul_right (h ▸ dvd_mul_right c d))
      (((hc'.pow_right t).of_dvd_right hd).dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right c' d'))
  have hcore (n : ℕ) (hn : 0 < n) : ∃ c a b : ℕ, c.Coprime 6 ∧ n = c * (2 ^ a * 3 ^ b) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h2 : 2 ∣ n
      · obtain ⟨m, hm⟩ := h2; obtain ⟨c, a, b, hc, h⟩ := ih m (by omega) (by omega)
        exact ⟨c, a + 1, b, hc, by rw [hm, h, pow_succ]; ring⟩
      by_cases h3 : 3 ∣ n
      · obtain ⟨m, hm⟩ := h3; obtain ⟨c, a, b, hc, h⟩ := ih m (by omega) (by omega)
        exact ⟨c, a, b + 1, hc, by rw [hm, h, pow_succ]; ring⟩
      exact ⟨n, 0, 0, Nat.coprime_mul_iff_right.mpr ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm,
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm⟩, by simp⟩
  have hle (k N : ℕ) : app k N ≤ F N := by
    choose ch hsub hnt hcard using fun c => opt_att (fac (6 ^ k) (N / c))
    let S := (cores N).biUnion fun c => (ch c).image (c * ·)
    have hmem {n : ℕ} : n ∈ S ↔ ∃ c ∈ cores N, ∃ d ∈ ch c, c * d = n := by simp [S]
    have hdvd {c d : ℕ} (hd : d ∈ ch c) : d ∣ 6 ^ k := (Nat.mem_divisors.mp (mem_filter.mp (hsub c hd)).1).1
    have hcpos {c : ℕ} (hc : c ∈ cores N) : 0 < c := (mem_Icc.mp (mem_filter.mp hc).1).1
    have hcop {c : ℕ} (hc : c ∈ cores N) : c.Coprime 6 := (mem_filter.mp hc).2
    have hSI : S ⊆ Icc 1 N := fun n hn => by
      obtain ⟨c, hc, d, hd, rfl⟩ := hmem.mp hn
      exact mem_Icc.mpr ⟨Nat.mul_pos (hcpos hc) (Nat.pos_of_dvd_of_pos (hdvd hd) (by positivity)),
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (hcpos hc)).mp (mem_filter.mp (hsub c hd)).2⟩
    have hSN : NonTernary S := fun n => by
      by_contra! hbad
      obtain ⟨c, hc, d, hd, hdn⟩ := hmem.mp hbad.1
      obtain ⟨c2, hc2, d2, hd2, hdn2⟩ := hmem.mp hbad.2.1
      obtain ⟨c3, hc3, d3, hd3, hdn3⟩ := hmem.mp hbad.2.2
      have h2 : c * (2 * d) = c2 * d2 := by rw [hdn2, ← hdn]; ring
      have h3 : c * (3 * d) = c3 * d3 := by rw [hdn3, ← hdn]; ring
      have hst {a : ℕ} (ha : a ∣ 6) : a * d ∣ 6 ^ (k + 1) := by rw [pow_succ']; exact Nat.mul_dvd_mul ha (hdvd hd)
      have hin : 6 ^ k ∣ 6 ^ (k + 1) := pow_dvd_pow 6 (by omega)
      obtain rfl := cuniq (hcop hc) (hcop hc2) (hst (by decide)) ((hdvd hd2).trans hin) h2
      obtain rfl := cuniq (hcop hc) (hcop hc3) (hst (by decide)) ((hdvd hd3).trans hin) h3
      have e2 := Nat.eq_of_mul_eq_mul_left (hcpos hc) h2
      have e3 := Nat.eq_of_mul_eq_mul_left (hcpos hc) h3
      rcases hnt c d with h | h | h
      · exact h hd
      · exact h (e2 ▸ hd2)
      · exact h (e3 ▸ hd3)
    have hdis : (cores N : Set ℕ).PairwiseDisjoint fun c => (ch c).image (c * ·) :=
      fun c hc c' hc' hne => disjoint_left.mpr fun n hn hn' => by
        obtain ⟨d, hd, h⟩ := mem_image.mp hn; obtain ⟨d', hd', h'⟩ := mem_image.mp hn'
        exact hne (cuniq (hcop hc) (hcop hc') (hdvd hd) (hdvd hd') (h.trans h'.symm))
    have hSC : S.card = app k N := by
      rw [card_biUnion hdis]; refine sum_congr rfl fun c hc => ?_
      rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (hcpos hc) h), hcard c]
    rw [← hSC, hF]; exact le_opt hSI hSN
  have hge (k N : ℕ) : F N ≤ app k N + (N / 2 ^ (k + 1) + N / 3 ^ (k + 1)) := by
    obtain ⟨S, hS, hSN, hSC⟩ := opt_att (Icc 1 N); rw [← hF] at hSC
    let ch (c : ℕ) := (fac (6 ^ k) (N / c)).filter fun d => c * d ∈ S
    let cov := (cores N).biUnion fun c => (ch c).image (c * ·)
    let mult (D : ℕ) := (range (N / D)).image fun i => D * (i + 1)
    have hmm {D n : ℕ} (hD : 0 < D) (hn : 0 < n) (hN : n ≤ N) (h : D ∣ n) : n ∈ mult D := by
      obtain ⟨i, rfl⟩ := h
      have hi : 0 < i := by by_contra! h; simp [show i = 0 by omega] at hn
      have hb : i ≤ N / D := (Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_comm] using hN)
      exact mem_image.mpr ⟨i - 1, mem_range.mpr (by omega), by congr 1; omega⟩
    have hCS : cov.card ≤ app k N := card_biUnion_le.trans <| sum_le_sum fun c _ =>
      card_image_le.trans <| le_opt (filter_subset _ _) fun u => by
        by_contra! hbad
        have h1 := (mem_filter.mp hbad.1).2
        have h2 := (mem_filter.mp hbad.2.1).2; rw [show c * (2 * u) = 2 * (c * u) by ring] at h2
        have h3 := (mem_filter.mp hbad.2.2).2; rw [show c * (3 * u) = 3 * (c * u) by ring] at h3
        rcases hSN (c * u) with h | h | h <;> exact h (by assumption)
    have hs : S ⊆ cov ∪ (mult (2 ^ (k + 1)) ∪ mult (3 ^ (k + 1))) := fun n hn => by
      obtain ⟨hnpos, hN⟩ := mem_Icc.mp (hS hn)
      by_cases h2 : 2 ^ (k + 1) ∣ n; · exact mem_union_right _ (mem_union_left _ (hmm (by positivity) hnpos hN h2))
      by_cases h3 : 3 ^ (k + 1) ∣ n; · exact mem_union_right _ (mem_union_right _ (hmm (by positivity) hnpos hN h3))
      obtain ⟨c, a, b, hc, hnEq⟩ := hcore n hnpos
      have ha : a ≤ k := by by_contra! ha; exact h2 (hnEq ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _) _)
      have hb : b ≤ k := by by_contra! hb; exact h3 (hnEq ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow 3 hb) _) _)
      let d := 2 ^ a * 3 ^ b
      have hd : d ∣ 6 ^ k := by rw [show (6 : ℕ) ^ k = 2 ^ k * 3 ^ k by rw [← mul_pow]; rfl]; exact Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hb)
      have hcpos : 0 < c := by by_contra! h; simp [show c = 0 by omega] at hnEq; omega
      have hcN : c ≤ N := (Nat.le_mul_of_pos_right _ (Nat.pos_of_dvd_of_pos hd (by positivity))).trans (hnEq ▸ hN)
      have hdc : d ≤ N / c := (Nat.le_div_iff_mul_le hcpos).mpr (by rw [Nat.mul_comm, ← hnEq]; exact hN)
      exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_Icc.mpr ⟨hcpos, hcN⟩, hc⟩,
        mem_image.mpr ⟨d, mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by positivity⟩, hdc⟩, hnEq ▸ hn⟩, hnEq.symm⟩⟩)
    rw [← hSC]
    exact (card_le_card hs).trans <| (card_union_le _ _).trans <| Nat.add_le_add hCS <|
      (card_union_le _ _).trans <| Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
  have hcc (M : ℕ) : (cores M).card = (M + 5) / 6 + (M + 1) / 6 := by
    let res (r : ℕ) := (Icc 1 M).filter (· % 6 = r)
    have hrc (r : ℕ) (h0 : 0 < r) (h6 : r < 6) : (res r).card = (M + (6 - r)) / 6 := by
      have he : res r = (range ((M + (6 - r)) / 6)).image (fun i => 6 * i + r) := by
        ext c; simp only [res, mem_filter, mem_Icc, mem_image, mem_range]
        exact ⟨fun ⟨⟨_, _⟩, _⟩ => ⟨c / 6, by omega, by omega⟩, fun ⟨_, _, h⟩ => by subst h; exact ⟨⟨by omega, by omega⟩, by omega⟩⟩
      rw [he, card_image_of_injective _ (fun _ _ h => by omega), card_range]
    have hc6 (c : ℕ) : c.Coprime 6 ↔ c % 6 = 1 ∨ c % 6 = 5 := by
      change c.Coprime (2 * 3) ↔ _
      rw [Nat.coprime_mul_iff_right, Nat.coprime_comm.trans Nat.prime_two.coprime_iff_not_dvd,
        Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd]
      simp only [Nat.dvd_iff_mod_eq_zero]
      rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 6), ← Nat.mod_mod_of_dvd c (by decide : 3 ∣ 6)]; omega
    have he : cores M = res 1 ∪ res 5 := by ext c; simp only [cores, res, mem_union, mem_filter, hc6]; tauto
    have hd : Disjoint (res 1) (res 5) := disjoint_left.mpr fun c h1 h5 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h5).2; omega
    rw [he, card_union_of_disjoint hd, hrc 1 (by decide) (by decide), hrc 5 (by decide) (by decide)]
  have hcr (t : ℕ) (ht : 0 < t) : Tendsto (fun N : ℕ => ((cores (N / t)).card : ℝ) / N) atTop (𝓝 (1 / (3 * (t : ℝ)))) := by
    have hq : 0 < 6 * t := by omega
    have herr (N : ℕ) (hN : 0 < N) : dist (((cores (N / t)).card : ℝ) / N) (1 / (3 * (t : ℝ))) ≤ 2 / (N : ℝ) := by
      have hf : N / (6 * t) = (N / t) / 6 := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm 6]
      have hlo : (2 : ℝ) * ((N / (6 * t) : ℕ) : ℝ) ≤ (cores (N / t)).card := by exact_mod_cast (by rw [hf, hcc]; omega : 2 * (N / (6 * t)) ≤ _)
      have hhi : ((cores (N / t)).card : ℝ) ≤ 2 * ((N / (6 * t) : ℕ) : ℝ) + 2 := by exact_mod_cast (by rw [hf, hcc]; omega : _ ≤ 2 * (N / (6 * t)) + 2)
      have hrem : ((N % (6 * t) : ℕ) : ℝ) < 6 * (t : ℝ) := by exact_mod_cast Nat.mod_lt N hq
      have heq : ((N % (6 * t) : ℕ) : ℝ) + 6 * (t : ℝ) * ((N / (6 * t) : ℕ) : ℝ) = N := by exact_mod_cast Nat.mod_add_div N (6 * t)
      have ht3 : (0 : ℝ) < 3 * (t : ℝ) := by positivity
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : (N : ℝ) / (3 * (t : ℝ)) - 2 ≤ (cores (N / t)).card := by
        rw [sub_le_iff_le_add, div_le_iff₀ ht3]; nlinarith [mul_le_mul_of_nonneg_right hlo ht3.le, (by positivity : (0 : ℝ) ≤ ((N % (6 * t) : ℕ) : ℝ))]
      have h2 : ((cores (N / t)).card : ℝ) - 2 ≤ (N : ℝ) / (3 * (t : ℝ)) := by
        rw [le_div_iff₀ ht3]; nlinarith [mul_le_mul_of_nonneg_right hhi ht3.le, (by positivity : (0 : ℝ) ≤ ((N % (6 * t) : ℕ) : ℝ))]
      rw [Real.dist_eq, show ((cores (N / t)).card : ℝ) / N - 1 / (3 * (t : ℝ)) = (((cores (N / t)).card : ℝ) - (N : ℝ) / (3 * (t : ℝ))) / N by field_simp,
        abs_div, abs_of_pos hN']
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hN'.le
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop) ε hε
    refine ⟨max M 1, fun N hN => (herr N (by omega)).trans_lt ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) / N)] using hM N ((le_max_left _ _).trans hN)
  have happt (k : ℕ) : ∃ x : ℝ, Tendsto (fun N : ℕ => (app k N : ℝ) / N) atTop (𝓝 x) := by
    have hp0 : prof (6 ^ k) 0 = 0 := by
      have hz : fac (6 ^ k) 0 = ∅ := by ext d; simp only [fac, mem_filter, Nat.mem_divisors, Nat.le_zero, notMem_empty, iff_false]; rintro ⟨⟨hd, hQ⟩, rfl⟩; exact hQ (Nat.zero_dvd.mp hd)
      obtain ⟨S, hS, _, hc⟩ := opt_att (fac (6 ^ k) 0); rw [hz, subset_empty] at hS; simpa [prof, hS] using hc.symm
    have hpm : Monotone (prof (6 ^ k)) := fun a b hab => by
      obtain ⟨S, hS, hnt, hc⟩ := opt_att (fac (6 ^ k) a)
      dsimp only [prof]; rw [← hc]; exact le_opt (hS.trans fun d hd => let ⟨h1, h2⟩ := mem_filter.mp hd; mem_filter.mpr ⟨h1, h2.trans hab⟩) hnt
    have hmin (m : ℕ) : prof (6 ^ k) (min m (6 ^ k)) = prof (6 ^ k) m := by
      have he : fac (6 ^ k) (min m (6 ^ k)) = fac (6 ^ k) m := by
        ext d; simp only [fac, mem_filter, le_min_iff]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Nat.le_of_dvd (by positivity) (Nat.mem_divisors.mp h.1).1⟩⟩
      simp only [prof, he]
    have hstep (n q : ℕ) : prof (6 ^ k) (min n q) = ∑ i ∈ range q, if i + 1 ≤ n then prof (6 ^ k) (i + 1) - prof (6 ^ k) i else 0 := by
      induction q with
      | zero => simpa using hp0
      | succ q ih =>
        rw [sum_range_succ, ← ih]; by_cases h : q + 1 ≤ n
        · rw [if_pos h, min_eq_right h, min_eq_right (by omega : q ≤ n)]; have := hpm (by omega : q ≤ q + 1); omega
        · rw [if_neg h, min_eq_left (by omega : n ≤ q + 1), min_eq_left (by omega : n ≤ q), add_zero]
    have hct (N i : ℕ) : (cores N).filter (fun c => i + 1 ≤ N / c) = cores (N / (i + 1)) := by
      ext c; simp only [cores, mem_filter, mem_Icc]; refine ⟨fun ⟨⟨⟨hc, _⟩, hco⟩, hb⟩ => ?_, fun ⟨⟨hc, hb⟩, hco⟩ => ?_⟩
      · exact ⟨⟨hc, (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < c)).mp hb)⟩, hco⟩
      · exact ⟨⟨⟨hc, hb.trans (Nat.div_le_self _ _)⟩, hco⟩, (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega)).mp hb)⟩
    let g (i : ℕ) := prof (6 ^ k) (i + 1) - prof (6 ^ k) i
    refine ⟨∑ i ∈ range (6 ^ k), 1 / (3 * ((i + 1 : ℕ) : ℝ)) * (g i : ℝ), ?_⟩
    have h := tendsto_finsetSum (range (6 ^ k)) fun i _ => (hcr (i + 1) (by omega)).mul (tendsto_const_nhds (x := (g i : ℝ)))
    convert h using 1; ext N
    have hsum : app k N = ∑ i ∈ range (6 ^ k), (cores (N / (i + 1))).card * g i := by
      calc app k N = ∑ c ∈ cores N, ∑ i ∈ range (6 ^ k), if i + 1 ≤ N / c then g i else 0 :=
            sum_congr rfl fun c _ => by rw [← hmin (N / c)]; exact hstep _ _
        _ = _ := by rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [← sum_filter, hct]; simp
    rw [hsum]; push_cast; rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hz : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k + (1 / 3 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num))
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
  have hcl (N : ℕ) : dist ((F N : ℝ) / N) ((app k N : ℝ) / N) < ε / 3 := by
    refine lt_of_le_of_lt ?_ (hk (k + 1) (by omega))
    by_cases hN : N = 0; · subst N; simp; positivity
    have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hmin : (app k N : ℝ) ≤ F N := by exact_mod_cast hle k N
    have hmax : (F N : ℝ) ≤ (app k N : ℝ) + ((N / 2 ^ (k + 1) : ℕ) : ℝ) + ((N / 3 ^ (k + 1) : ℕ) : ℝ) := by
      rw [add_assoc]; exact_mod_cast hge k N
    have hdiv (d : ℕ) (hd : 0 < d) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      rw [le_div_iff₀ (by exact_mod_cast hd)]; exact_mod_cast Nat.div_mul_le_self N d
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right hmin hN'.le)), ← sub_div]
    simp only [div_pow, one_pow]; rw [div_le_iff₀ hN']
    have h2 := hdiv (2 ^ (k + 1)) (by positivity); have h3 := hdiv (3 ^ (k + 1)) (by positivity)
    push_cast at h2 h3; rw [add_mul, one_div_mul_eq_div, one_div_mul_eq_div]; linarith
  obtain ⟨_, hx⟩ := happt k
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (ε / 3) (by positivity)
  refine ⟨M, fun m hm n hn => ?_⟩
  have := dist_triangle ((F m : ℝ) / m) ((app k m : ℝ) / m) ((F n : ℝ) / n)
  have := dist_triangle ((app k m : ℝ) / m) ((app k n : ℝ) / n) ((F n : ℝ) / n)
  have hcn := hcl n; rw [dist_comm] at hcn
  linarith [hcl m, hM m hm n hn]
