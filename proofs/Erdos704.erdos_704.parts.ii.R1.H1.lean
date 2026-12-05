import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1

-- Credit: @Oceanswave
/-! Explicit cube-coloring finiteness, `χ(G_n) ≥ 2`, and exponential-continuity bridge
(`Erdos704.erdos_704.parts.ii.R1.H1`). -/

open Filter
open scoped Topology Classical

private lemma unitDistanceGraph_colorable (n : ℕ) :
    (Erdos704.unitDistanceGraph n).Colorable ((2 * n + 3) ^ n) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  let col : (Erdos704.unitDistanceGraph n).Coloring (Fin n → ZMod (2 * n + 3)) :=
    SimpleGraph.Coloring.mk
      (fun x i => (⌊((n : ℝ) + 1) * x i⌋ : ZMod (2 * n + 3)))
      (by
        intro x y hadj heq
        have hdist : dist x y = 1 := hadj
        have hcoord : ∀ i : Fin n, |x i - y i| < 1 / ((n : ℝ) + 1) := by
          intro i
          have hle1 : |x i - y i| ≤ 1 := by
            have h1 : ‖(x - y) i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
            rw [← dist_eq_norm] at h1
            simpa [Real.norm_eq_abs, hdist] using h1
          have hscale : |((n : ℝ) + 1) * x i - ((n : ℝ) + 1) * y i| ≤ (n : ℝ) + 1 := by
            have hfac : ((n : ℝ) + 1) * x i - ((n : ℝ) + 1) * y i =
                ((n : ℝ) + 1) * (x i - y i) := by ring
            rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            nlinarith
          set a : ℤ := ⌊((n : ℝ) + 1) * x i⌋
          set b : ℤ := ⌊((n : ℝ) + 1) * y i⌋
          have ha_le : (a : ℝ) ≤ ((n : ℝ) + 1) * x i := Int.floor_le _
          have ha_lt : ((n : ℝ) + 1) * x i < (a : ℝ) + 1 := Int.lt_floor_add_one _
          have hb_le : (b : ℝ) ≤ ((n : ℝ) + 1) * y i := Int.floor_le _
          have hb_lt : ((n : ℝ) + 1) * y i < (b : ℝ) + 1 := Int.lt_floor_add_one _
          have hab_r : |(a : ℝ) - (b : ℝ)| < (n : ℝ) + 2 := by
            rw [abs_lt]
            rw [abs_le] at hscale
            constructor <;> linarith
          have hab_z : |a - b| < (n : ℤ) + 2 := by
            have : ((|a - b| : ℤ) : ℝ) < (((n : ℤ) + 2 : ℤ) : ℝ) := by
              push_cast
              exact hab_r
            exact_mod_cast this
          have hmod : ((a - b : ℤ) : ZMod (2 * n + 3)) = 0 := by
            have hi := congr_fun heq i
            push_cast
            exact sub_eq_zero.mpr hi
          have hdvd : ((2 * n + 3 : ℕ) : ℤ) ∣ (a - b) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) (2 * n + 3)).mp hmod
          obtain ⟨q, hq⟩ := hdvd
          have hab_eq : a = b := by
            rcases eq_or_ne q 0 with rfl | hq0
            · omega
            · have hqabs : 1 ≤ |q| := Int.one_le_abs hq0
              have h1 : ((2 * n + 3 : ℕ) : ℤ) ≤ |a - b| := by
                rw [hq, abs_mul, abs_of_nonneg (by positivity)]
                nlinarith
              have h2 : |a - b| < (n : ℤ) + 2 := hab_z
              omega
          have hdiff_lt : |((n : ℝ) + 1) * x i - ((n : ℝ) + 1) * y i| < 1 := by
            rw [hab_eq] at ha_le ha_lt
            rw [abs_lt]
            constructor <;> linarith
          have hfac : ((n : ℝ) + 1) * x i - ((n : ℝ) + 1) * y i =
              ((n : ℝ) + 1) * (x i - y i) := by ring
          rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hdiff_lt
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          exact (lt_div_iff₀' hpos).mpr (by linarith)
        have hsq : dist x y ^ 2 = ∑ i : Fin n, |x i - y i| ^ 2 := by
          rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Real.norm_eq_abs]
        rw [hdist] at hsq
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp at hsq
        · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
          have hsum_lt : ∑ i : Fin n, |x i - y i| ^ 2 <
              ∑ _i : Fin n, (1 / ((n : ℝ) + 1)) ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
            exact sq_lt_sq' (by linarith [abs_nonneg (x i - y i), hcoord i]) (hcoord i)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
          have hbound : (n : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2 < 1 := by
            have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
            rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one hpos]
            nlinarith
          linarith)
  have hcard : Fintype.card (Fin n → ZMod (2 * n + 3)) = (2 * n + 3) ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨SimpleGraph.Coloring.mk (fun x => e (col x))
    (fun hadj heq => col.valid hadj (e.injective heq))⟩

private lemma two_le_chromaticNumber_toNat {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ (Erdos704.unitDistanceGraph n).chromaticNumber.toNat := by
  have hcol := unitDistanceGraph_colorable n
  have hle : (Erdos704.unitDistanceGraph n).chromaticNumber ≤ ((2 * n + 3) ^ n : ℕ) :=
    hcol.chromaticNumber_le
  have hne_top : (Erdos704.unitDistanceGraph n).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  let i0 : Fin n := ⟨0, hn⟩
  let u : EuclideanSpace ℝ (Fin n) := 0
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
  have hadj : (Erdos704.unitDistanceGraph n).Adj u v := by
    show dist u v = 1
    simp [u, v, dist_zero_left]
  have h2 : 2 ≤ (Erdos704.unitDistanceGraph n).chromaticNumber :=
    SimpleGraph.two_le_chromaticNumber_of_adj hadj
  rw [← ENat.coe_toNat hne_top] at h2
  exact_mod_cast h2

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1.H1 := by
  rintro ⟨α, hα⟩
  refine ⟨Real.exp α, ?_⟩
  have hexp : Tendsto
      (fun n : ℕ => Real.exp (Real.log ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) / (n : ℝ)))
      atTop (𝓝 (Real.exp α)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hα
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hge2 : 2 ≤ (Erdos704.unitDistanceGraph n).chromaticNumber.toNat :=
    two_le_chromaticNumber_toNat hn
  have hpos : (0 : ℝ) < ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) := by
    exact_mod_cast (by omega : 0 < (Erdos704.unitDistanceGraph n).chromaticNumber.toNat)
  rw [Real.rpow_def_of_pos hpos, mul_one_div]
