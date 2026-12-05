import OMAReductions.R_Erdos929_erdos_929_parts_ii_R1

-- Credit: @Oceanswave
/-! Periodicity proof of `{n | AllHaveSmallPrimeFactor (k + 1) k n}.HasPosDensity` (establishing
nonemptiness of the `sInf` defining `Erdos929.S k`) and pure-`ℕ` power-threshold bridge
(`Erdos929.erdos_929.parts.ii.R1.H1`). -/

open Filter
open scoped Topology Classical

private lemma periodic_set_hasPosDensity {S : Set ℕ} {L : ℕ} (hL : 0 < L)
    (hper : ∀ n : ℕ, n + L ∈ S ↔ n ∈ S) (hmem : ∃ r < L, r ∈ S) :
    S.HasPosDensity := by
  let c : ℕ := ((Finset.range L).filter fun r => r ∈ S).card
  have hc_pos : 0 < c := by
    obtain ⟨r, hrL, hrS⟩ := hmem
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrL, hrS⟩⟩
  have hper_mul : ∀ q r : ℕ, q * L + r ∈ S ↔ r ∈ S := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : (q + 1) * L + r = (q * L + r) + L := by ring
      rw [heq, hper, ih]
  have hblock : ∀ q : ℕ,
      ((Finset.range (q * L)).filter fun n => n ∈ S).card = q * c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.range ((q + 1) * L) =
          Finset.range (q * L) ∪ (Finset.range L).image (fun r => q * L + r) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hn
          by_cases hq : n < q * L
          · exact Or.inl hq
          · right
            refine ⟨n - q * L, ?_, by omega⟩
            have : (q + 1) * L = q * L + L := by ring
            omega
        · rintro (h1 | ⟨r, hr, rfl⟩)
          · have : (q + 1) * L = q * L + L := by ring
            omega
          · have : (q + 1) * L = q * L + L := by ring
            omega
      have hdisj : Disjoint (Finset.range (q * L)) ((Finset.range L).image (fun r => q * L + r)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Finset.mem_range] at hn1
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hn2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih]
      have hshift :
          (((Finset.range L).image (fun r => q * L + r)).filter fun n => n ∈ S) =
          ((Finset.range L).filter fun r => r ∈ S).image (fun r => q * L + r) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨r, hr, rfl⟩, hnS⟩
          exact ⟨r, ⟨hr, (hper_mul q r).mp hnS⟩, rfl⟩
        · rintro ⟨r, ⟨hr, hrS⟩, rfl⟩
          exact ⟨⟨r, hr, rfl⟩, (hper_mul q r).mpr hrS⟩
      rw [hshift, Finset.card_image_of_injective _ (fun a b h => by omega)]
      dsimp only [c]
      ring
  refine ⟨(c : ℝ) / (L : ℝ), by positivity, ?_⟩
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (L : ℝ)) / ε)
  refine ⟨max N₀ L, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hL ((le_max_right N₀ L).trans hN)
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpd : S.partialDensity Set.univ N = (((Finset.range N).filter fun n => n ∈ S).card : ℝ) / (N : ℝ) := by
    unfold Set.partialDensity
    rw [Set.inter_univ, Set.univ_inter]
    have h1 : S ∩ Set.Iio N = (((Finset.range N).filter fun n => n ∈ S : Finset ℕ) : Set ℕ) := by
      ext x; simp [Set.mem_Iio, and_comm]
    have h2 : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by ext x; simp
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
  rw [hpd, Real.dist_eq]
  let q := N / L
  have hqL_le : q * L ≤ N := Nat.div_mul_le_self N L
  have hN_lt : N < (q + 1) * L := by
    have h1 := Nat.div_add_mod N L
    have h2 := Nat.mod_lt N hL
    have h3 : (q + 1) * L = L * q + L := by ring
    dsimp only [q] at h3 ⊢
    omega
  have hcard_ge : q * c ≤ ((Finset.range N).filter fun n => n ∈ S).card := by
    rw [← hblock q]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hqL_le))
  have hcard_le : ((Finset.range N).filter fun n => n ∈ S).card ≤ (q + 1) * c := by
    rw [← hblock (q + 1)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt hN_lt)))
  have hc_le_L : c ≤ L := by
    dsimp only [c]
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  have hq_r_le : (q : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqL_le
  have hN_r_le : (N : ℝ) ≤ ((q : ℝ) + 1) * (L : ℝ) := by exact_mod_cast (le_of_lt hN_lt)
  have hcg : (q : ℝ) * (c : ℝ) ≤ (((Finset.range N).filter fun n => n ∈ S).card : ℝ) := by
    exact_mod_cast hcard_ge
  have hcl : (((Finset.range N).filter fun n => n ∈ S).card : ℝ) ≤ ((q : ℝ) + 1) * (c : ℝ) := by
    exact_mod_cast hcard_le
  have hcL : (c : ℝ) ≤ (L : ℝ) := by exact_mod_cast hc_le_L
  have habs_le : |(((Finset.range N).filter fun n => n ∈ S).card : ℝ) / (N : ℝ) - (c : ℝ) / (L : ℝ)| ≤
      (L : ℝ) / (N : ℝ) := by
    rw [abs_le]
    have hdiff : (((Finset.range N).filter fun n => n ∈ S).card : ℝ) / (N : ℝ) - (c : ℝ) / (L : ℝ) =
        ((((Finset.range N).filter fun n => n ∈ S).card : ℝ) * (L : ℝ) - (c : ℝ) * (N : ℝ)) /
          ((N : ℝ) * (L : ℝ)) := by field_simp
    rw [hdiff]
    have hNL : (0 : ℝ) < (N : ℝ) * (L : ℝ) := mul_pos hN_r hL_r
    have hup : (((Finset.range N).filter fun n => n ∈ S).card : ℝ) * (L : ℝ) - (c : ℝ) * (N : ℝ) ≤
        (L : ℝ) * (L : ℝ) := by nlinarith
    have hlo : -((L : ℝ) * (L : ℝ)) ≤
        (((Finset.range N).filter fun n => n ∈ S).card : ℝ) * (L : ℝ) - (c : ℝ) * (N : ℝ) := by
      nlinarith
    constructor
    · rw [le_div_iff₀ hNL]
      have : -((L : ℝ) / (N : ℝ)) * ((N : ℝ) * (L : ℝ)) = -((L : ℝ) * (L : ℝ)) := by field_simp
      linarith
    · rw [div_le_iff₀ hNL]
      have : (L : ℝ) / (N : ℝ) * ((N : ℝ) * (L : ℝ)) = (L : ℝ) * (L : ℝ) := by field_simp
      linarith
  have hLN_lt : (L : ℝ) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_r]
    have hN0_le : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((le_max_left N₀ L).trans hN)
    have h1 := (div_lt_iff₀ hε).mp hN₀
    nlinarith
  exact lt_of_le_of_lt habs_le hLN_lt

private lemma S_set_nonempty (k : ℕ) :
    {x : ℕ | {n : ℕ | Erdos929.AllHaveSmallPrimeFactor x k n}.HasPosDensity}.Nonempty := by
  refine ⟨k + 1, ?_⟩
  let L := (k + 1).factorial
  have hL : 0 < L := Nat.factorial_pos (k + 1)
  refine periodic_set_hasPosDensity hL ?_ ?_
  · intro n
    constructor <;> intro h i hi
    · obtain ⟨p, hp, hpx, hpdvd⟩ := h i hi
      have hpL : p ∣ L := Nat.dvd_factorial hp.pos hpx
      have h1 : p ∣ n + i := by
        have hadd : n + L + i = (n + i) + L := by ring
        rw [hadd] at hpdvd
        exact (Nat.dvd_add_left hpL).mp hpdvd
      exact ⟨p, hp, hpx, h1⟩
    · obtain ⟨p, hp, hpx, hpdvd⟩ := h i hi
      have hpL : p ∣ L := Nat.dvd_factorial hp.pos hpx
      have hadd : n + L + i = (n + i) + L := by ring
      rw [hadd]
      exact ⟨p, hp, hpx, dvd_add hpdvd hpL⟩
  · refine ⟨1 % L, Nat.mod_lt 1 hL, fun i hi => ?_⟩
    rw [Finset.mem_Icc] at hi
    by_cases hL1 : L = 1
    · have hk0 : k = 0 := by
        by_contra hne
        have h2 : 2 ≤ (k + 1).factorial := by
          have : 2 ≤ k + 1 := by omega
          exact this.trans (Nat.self_le_factorial (k + 1))
        dsimp [L] at hL1
        omega
      omega
    · have hmod1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod1]
      let p := (1 + i).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ 1 + i := Nat.minFac_dvd (1 + i)
      have hple : p ≤ k + 1 := (Nat.le_of_dvd (by omega) hpdvd).trans (by omega)
      exact ⟨p, hp, hple, hpdvd⟩

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R1.H1 := by
  intro h2 ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 ≤ m := by
    have h1 : (0 : ℝ) < 1 / ε := by positivity
    have h2' : (0 : ℝ) < (m : ℝ) := h1.trans hm
    have : 0 < m := by exact_mod_cast h2'
    omega
  obtain ⟨K, hK⟩ := h2 m hm1
  rw [eventually_atTop]
  refine ⟨max K 1, fun k hk => ?_⟩
  have hkK : K ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hS_pow : k ^ (m - 1) ≤ (Erdos929.S k) ^ m := by
    by_contra hlt
    have hlt' : (Erdos929.S k) ^ m < k ^ (m - 1) := by omega
    have hmem := Nat.sInf_mem (S_set_nonempty k)
    obtain ⟨α, hα_pos, hdens⟩ := hmem
    have hemp : {n : ℕ | Erdos929.AllHaveSmallPrimeFactor (Erdos929.S k) k n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨i, hi1, hik, hnop⟩ := hK k hkK (Erdos929.S k) hlt' n
      obtain ⟨p, hp, hpx, hpdvd⟩ := hall i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)
      exact hnop p hp hpx hpdvd
    change {n : ℕ | Erdos929.AllHaveSmallPrimeFactor (Erdos929.S k) k n}.HasDensity α at hdens
    rw [hemp] at hdens
    have hzero : (∅ : Set ℕ).HasDensity 0 := by
      unfold Set.HasDensity Set.partialDensity
      simp only [Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    have hα0 : α = 0 := tendsto_nhds_unique hdens hzero
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hinv : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_r]
    have := (div_lt_iff₀ hε).mp hm
    linarith
  have hrpow_le : (k : ℝ) ^ (1 - ε) ≤ (k : ℝ) ^ (1 - 1 / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith)
  have hS_ge : (k : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ (Erdos929.S k : ℝ) := by
    have hpow_r : (k : ℝ) ^ (m - 1) ≤ (Erdos929.S k : ℝ) ^ m := by exact_mod_cast hS_pow
    have hlhs : ((k : ℝ) ^ (1 - 1 / (m : ℝ))) ^ m = (k : ℝ) ^ (m - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
      have hexp : (1 - 1 / (m : ℝ)) * (m : ℝ) = ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
        field_simp
      rw [hexp, Real.rpow_natCast]
    by_contra hgt
    push Not at hgt
    have hlt_pow := pow_lt_pow_left₀ hgt (Nat.cast_nonneg _) (by omega : m ≠ 0)
    rw [hlhs] at hlt_pow
    linarith
  exact hrpow_le.trans hS_ge
