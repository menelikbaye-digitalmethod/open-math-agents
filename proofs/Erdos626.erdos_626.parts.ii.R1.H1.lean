import OMAReductions.R_Erdos626_erdos_626_parts_ii_R1

-- Credit: @Oceanswave
/-! Unconditional `m ≤ 2` resolution (`L = 1`), explicit coloring `sSup` bounds on `Erdos626.h m n`,
and log-ratio `Tendsto` bridge (`Erdos626.erdos_626.parts.ii.R1.H1`). -/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_ii_R1.H1 := by
  intro h2 m
  by_cases hm : m ≤ 2
  · refine ⟨1, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨2, fun n hn => ?_⟩
    rw [Erdos626.h_of_le_two m n hm]
    have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [div_self hlog_pos.ne', dist_self]
    exact hε
  · obtain ⟨L, hL⟩ := h2 m (by omega)
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hL (ε / 2) (by positivity)
    refine ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := (le_max_left N 2).trans hn
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    obtain ⟨hup, ⟨G₀, hG₀_girth, hG₀_notcol⟩⟩ := hN n hnN
    have hbdd : BddAbove {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} := by
      refine ⟨n, ?_⟩
      rintro c ⟨G, -, hG⟩
      have hle := G.chromaticNumber_le_card
      rw [hG, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hG₀_fin : G₀.chromaticNumber ≠ ⊤ := by
      have hle : G₀.chromaticNumber ≤ (n : ℕ∞) := by
        simpa [Fintype.card_fin] using G₀.chromaticNumber_le_card
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
    let c₀ := G₀.chromaticNumber.toNat
    have hc₀_eq : G₀.chromaticNumber = c₀ := (ENat.natCast_toNat hG₀_fin).symm
    have hc₀_mem : c₀ ∈ {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} :=
      ⟨G₀, hG₀_girth, hc₀_eq⟩
    have hc₀_ge : (n : ℝ) ^ (L - ε / 2) ≤ (c₀ : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hcol : G₀.Colorable c₀ :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hc₀_eq])
      obtain ⟨col⟩ := hcol
      exact hG₀_notcol c₀ hlt ⟨col, fun u v h => col.valid h⟩
    have hh_ge_c₀ : c₀ ≤ Erdos626.h m n := le_csSup hbdd hc₀_mem
    have hh_ge : (n : ℝ) ^ (L - ε / 2) ≤ (Erdos626.h m n : ℝ) :=
      hc₀_ge.trans (by exact_mod_cast hh_ge_c₀)
    have hh_le_nat : Erdos626.h m n ≤ ⌊(n : ℝ) ^ (L + ε / 2)⌋₊ := by
      unfold Erdos626.h
      refine csSup_le ⟨c₀, hc₀_mem⟩ ?_
      rintro c ⟨G, hGgirth, hGchi⟩
      obtain ⟨f, hf⟩ := hup G hGgirth
      have hcol : G.Colorable ⌊(n : ℝ) ^ (L + ε / 2)⌋₊ :=
        ⟨SimpleGraph.Coloring.mk f (fun h => hf _ _ h)⟩
      have hle := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
      rw [hGchi] at hle
      exact_mod_cast hle
    have hh_le : (Erdos626.h m n : ℝ) ≤ (n : ℝ) ^ (L + ε / 2) := by
      have h1 : (Erdos626.h m n : ℝ) ≤ (⌊(n : ℝ) ^ (L + ε / 2)⌋₊ : ℝ) := by exact_mod_cast hh_le_nat
      exact h1.trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (L - ε / 2) := Real.rpow_pos_of_pos hn_pos _
    have hh_pos : (0 : ℝ) < (Erdos626.h m n : ℝ) := lt_of_lt_of_le hpow_pos hh_ge
    have hlog_ge : (L - ε / 2) * Real.log (n : ℝ) ≤ Real.log (Erdos626.h m n : ℝ) := by
      have := Real.log_le_log hpow_pos hh_ge
      rwa [Real.log_rpow hn_pos] at this
    have hlog_le : Real.log (Erdos626.h m n : ℝ) ≤ (L + ε / 2) * Real.log (n : ℝ) := by
      have := Real.log_le_log hh_pos hh_le
      rwa [Real.log_rpow hn_pos] at this
    have hdiv_ge : L - ε / 2 ≤ Real.log (Erdos626.h m n : ℝ) / Real.log (n : ℝ) :=
      (le_div_iff₀ hlog_pos).mpr hlog_ge
    have hdiv_le : Real.log (Erdos626.h m n : ℝ) / Real.log (n : ℝ) ≤ L + ε / 2 :=
      (div_le_iff₀ hlog_pos).mpr hlog_le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
