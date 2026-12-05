import OMAReductions.R_Erdos627_erdos_627_R1

-- Credit: @Oceanswave
/-! Pure-`ℕ` coloring/clique pinching, Cauchy convergence, and `logb 2 / Nat.log 2 → 1`
transfer for `Erdos627.erdos_627.R1.H1`. -/

open Filter SimpleGraph
open scoped Topology Classical

private lemma chromaticNumber_ne_top_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.chromaticNumber ≠ ⊤ := by
  have hcol : G.Colorable n :=
    ⟨SimpleGraph.Coloring.mk id (fun {u v} huv => G.ne_of_adj huv)⟩
  have hle : G.chromaticNumber ≤ (n : ℕ∞) := hcol.chromaticNumber_le
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle

private lemma tendsto_logb_div_natLog_sq :
    Tendsto (fun n : ℕ => (Real.logb 2 (n : ℝ) / (Nat.log 2 n : ℝ)) ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / (Nat.log 2 n : ℝ)) atTop (𝓝 1) := by
    have hlog_inf : Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨k, hk⟩ := exists_nat_gt b
      refine ⟨2 ^ k, fun n hn => ?_⟩
      have hle : k ≤ Nat.log 2 n := by
        rw [← Nat.log_pow (by omega : 1 < 2) k]
        exact Nat.log_mono_right hn
      have hkr : (k : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hle
      linarith
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (Nat.log 2 n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (Nat.log 2 n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_inf
      simpa using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv0 ?_ ?_
    · rw [eventually_atTop]
      refine ⟨4, fun n hn => ?_⟩
      have hlog_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by
        have : 1 ≤ Nat.log 2 n := by
          have : 2 ^ 1 ≤ n := by omega
          exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
        exact_mod_cast (by omega : 0 < Nat.log 2 n)
      rw [le_div_iff₀ hlog_pos, one_mul]
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlb
    · rw [eventually_atTop]
      refine ⟨4, fun n hn => ?_⟩
      have hlog_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by
        have : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
        exact_mod_cast (by omega : 0 < Nat.log 2 n)
      rw [div_le_iff₀ hlog_pos]
      have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).le
      have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast (by omega : 0 < n)) hpow
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlb
      have hsplit : (1 + 1 / (Nat.log 2 n : ℝ)) * (Nat.log 2 n : ℝ) = (Nat.log 2 n : ℝ) + 1 := by
        field_simp
      rw [hsplit]
      push_cast at hlb
      exact hlb
  have hsq := h1.pow 2
  simpa using hsq

theorem OMA.solution : OMA.R_Erdos627_erdos_627_R1.H1 := by
  intro h2
  let v : ℕ → ℝ := fun n =>
    Erdos627.maxChromaticCliqueRatio n / ((n : ℝ) / (Nat.log 2 n : ℝ) ^ 2)
  have hv_trap : ∀ k : ℕ, 1 ≤ k → ∃ p q N : ℕ, 1 ≤ q ∧ 4 ≤ N ∧ ∀ n ≥ N,
      (p : ℝ) / (q : ℝ) ≤ v n ∧ v n ≤ (p : ℝ) / (q : ℝ) + 1 / (k : ℝ) := by
    intro k hk
    obtain ⟨p, q, N, hq, hN4, hstep⟩ := h2 k hk
    refine ⟨p, q, N, hq, hN4, fun n hn => ?_⟩
    have hn4 : 4 ≤ n := hN4.trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge2 : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    have hlog_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hscale_pos : (0 : ℝ) < (n : ℝ) / (Nat.log 2 n : ℝ) ^ 2 := by positivity
    obtain ⟨hupper, hlower⟩ := hstep n hn
    constructor
    · obtain ⟨G, c, w, hc1, hw1, hno_col, hno_clq, hineq⟩ := hlower
      have hchi_ge : c ≤ G.chromaticNumber.toNat := by
        by_contra hlt
        have hle : G.chromaticNumber ≤ ((c - 1 : ℕ) : ℕ∞) := by
          rw [← ENat.natCast_toNat (chromaticNumber_ne_top_fin G)]
          exact_mod_cast (by omega : G.chromaticNumber.toNat ≤ c - 1)
        obtain ⟨col⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
        obtain ⟨u, v, huv, heq⟩ := hno_col (fun x => col x)
        exact col.valid huv heq
      have hclq_le : G.cliqueNum ≤ w := by
        by_contra hgt
        obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
        obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (by rw [hs.2]; omega : w + 1 ≤ s.card)
        obtain ⟨u, hu, v, hv, hne, hnadj⟩ := hno_clq t htcard
        exact hnadj (hs.1 (hts hu) (hts hv) hne)
      have hclq_pos : 1 ≤ G.cliqueNum := by
        have hs1 : G.IsClique ({⟨0, by omega⟩} : Finset (Fin n)) := by simp
        have h1 := SimpleGraph.IsClique.card_le_cliqueNum (tc := hs1)
        simpa using h1
      have hratio_ge : (p : ℝ) / (q : ℝ) * ((n : ℝ) / (Nat.log 2 n : ℝ) ^ 2) ≤
          (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) := by
        have hnat : p * G.cliqueNum * n ≤ q * G.chromaticNumber.toNat * (Nat.log 2 n) ^ 2 := by
          calc p * G.cliqueNum * n ≤ p * w * n := by
                exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left p hclq_le)
            _ ≤ q * c * (Nat.log 2 n) ^ 2 := hineq
            _ ≤ q * G.chromaticNumber.toNat * (Nat.log 2 n) ^ 2 := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q hchi_ge)
        have hreal : (p : ℝ) * (G.cliqueNum : ℝ) * (n : ℝ) ≤
            (q : ℝ) * (G.chromaticNumber.toNat : ℝ) * (Nat.log 2 n : ℝ) ^ 2 := by
          exact_mod_cast hnat
        have hclq_r : (0 : ℝ) < (G.cliqueNum : ℝ) := by exact_mod_cast (by omega : 0 < G.cliqueNum)
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hclq_r]
        linarith
      have hle_sup : (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤
          Erdos627.maxChromaticCliqueRatio n := by
        unfold Erdos627.maxChromaticCliqueRatio
        exact le_ciSup (f := fun H : SimpleGraph (Fin n) =>
          (H.chromaticNumber.toNat : ℝ) / (H.cliqueNum : ℝ))
          (Set.Finite.bddAbove (Set.finite_range _)) G
      dsimp only [v]
      rw [le_div_iff₀ hscale_pos]
      exact hratio_ge.trans hle_sup
    · dsimp only [v]
      rw [div_le_iff₀ hscale_pos]
      unfold Erdos627.maxChromaticCliqueRatio
      refine ciSup_le (α := ℝ) (ι := SimpleGraph (Fin n)) fun G => ?_
      obtain ⟨c, w, hw1, ⟨f, hf⟩, ⟨s, hscard, hsclq⟩, hineq⟩ := hupper G
      have hchi_le : G.chromaticNumber.toNat ≤ c := by
        have hcol : G.Colorable c := ⟨SimpleGraph.Coloring.mk f (fun {u v} huv => hf u v huv)⟩
        have hle : G.chromaticNumber ≤ (c : ℕ∞) := hcol.chromaticNumber_le
        rw [← ENat.natCast_toNat (chromaticNumber_ne_top_fin G)] at hle
        exact_mod_cast hle
      have hclq_ge : w ≤ G.cliqueNum := by
        have h1 : G.IsClique (s : Set (Fin n)) := fun u hu v hv hne => hsclq u hu v hv hne
        have h2 := SimpleGraph.IsClique.card_le_cliqueNum (tc := h1)
        omega
      have hclq_r : (0 : ℝ) < (G.cliqueNum : ℝ) := by exact_mod_cast (by omega : 0 < G.cliqueNum)
      have hnat : k * q * G.chromaticNumber.toNat * (Nat.log 2 n) ^ 2 ≤
          (k * p + q) * G.cliqueNum * n := by
        calc k * q * G.chromaticNumber.toNat * (Nat.log 2 n) ^ 2
            ≤ k * q * c * (Nat.log 2 n) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (k * q) hchi_le)
          _ ≤ (k * p + q) * w * n := hineq
          _ ≤ (k * p + q) * G.cliqueNum * n :=
              Nat.mul_le_mul_right n (Nat.mul_le_mul_left (k * p + q) hclq_ge)
      have hreal : (k : ℝ) * (q : ℝ) * (G.chromaticNumber.toNat : ℝ) * (Nat.log 2 n : ℝ) ^ 2 ≤
          ((k : ℝ) * (p : ℝ) + (q : ℝ)) * (G.cliqueNum : ℝ) * (n : ℝ) := by
        exact_mod_cast hnat
      rw [div_le_iff₀ hclq_r]
      have hcomb : ((p : ℝ) / (q : ℝ) + 1 / (k : ℝ)) * ((n : ℝ) / (Nat.log 2 n : ℝ) ^ 2) *
          (G.cliqueNum : ℝ) =
          (((k : ℝ) * (p : ℝ) + (q : ℝ)) * (G.cliqueNum : ℝ) * (n : ℝ)) /
            ((k : ℝ) * (q : ℝ) * (Nat.log 2 n : ℝ) ^ 2) := by
        field_simp
      rw [hcomb, le_div_iff₀ (by positivity)]
      linarith
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
      have : 0 < k := by exact_mod_cast this
      omega
    obtain ⟨p, q, N, _, _, htrap⟩ := hv_trap k hk1
    refine ⟨N, fun n hn m hm => ?_⟩
    obtain ⟨hn1, hn2⟩ := htrap n hn
    obtain ⟨hm1, hm2⟩ := htrap m hm
    have h1k : 1 / (k : ℝ) < ε := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [div_lt_iff₀ hk_pos]
      have := (div_lt_iff₀ hε).mp hk
      linarith
    rw [Real.dist_eq]
    have habs : |v n - v m| ≤ 1 / (k : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    exact lt_of_le_of_lt habs h1k
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  refine ⟨L, ?_⟩
  have hprod : Tendsto (fun n : ℕ => v n * (Real.logb 2 (n : ℝ) / (Nat.log 2 n : ℝ)) ^ 2)
      atTop (𝓝 (L * 1)) := hL.mul tendsto_logb_div_natLog_sq
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨4, fun n hn => ?_⟩
  have hlog_ne : (Nat.log 2 n : ℝ) ≠ 0 := by
    have : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    exact_mod_cast (by omega : Nat.log 2 n ≠ 0)
  dsimp only [v]
  field_simp [hlog_ne]
