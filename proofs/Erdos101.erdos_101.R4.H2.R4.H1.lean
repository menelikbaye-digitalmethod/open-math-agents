import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4

/-!
# Dyadic degree bucketing for four-partite dense four-point line families (`Erdos101.R4.H2.R4.H1`)

Every point `p ∈ V0` lies on `deg(p)` lines of `A`, each meeting `V1`, `V2`, `V3` in a unique
point. Since `V0` is disjoint from `Vj` (`j ∈ {1, 2, 3}`), the map sending a line `L ∈ A`
through `p` to its unique intersection point with `Vj` is injective (two distinct lines meet in
at most one point), giving `deg(p) ≤ |Vj| ≤ |V|`. Combining this with the lower bound
`η |V| ≤ deg(p)` and partitioning `[⌈η |V|⌉, |V|]` into `K = ⌊log₂(⌈1/η⌉ + 2)⌋ + 2` dyadic
shells yields a bucket `B0 ⊆ V0` of size at least `(η / K) |V|` and scale `D = 2^j ⌈η |V|⌉`
satisfying `η |V| ≤ D ≤ min(|V1|, |V2|, |V3|)`, `c |V|² ≤ |B0| * D`, and `D ≤ deg(p) < 2 D`
for all `p ∈ B0`.
-/

namespace OMA.E101_R4_H2_R4_H1

open EuclideanGeometry Finset
open scoped Classical

private lemma deg_le_part {V V0 Vj : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {p : ℝ²} (hp0 : p ∈ V0) (hdisj : Disjoint V0 Vj)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (Vj.filter (fun q => q ∈ L)).card = 1) :
    (A.filter (fun L => p ∈ L)).card ≤ Vj.card := by
  let f : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : (Vj.filter (fun q => q ∈ L)).Nonempty then h.choose else 0
  have hf_mem : ∀ L ∈ A.filter (fun L => p ∈ L), f L ∈ Vj ∧ f L ∈ L := by
    intro L hL
    have hLA := (Finset.mem_filter.mp hL).1
    have hne : (Vj.filter (fun q => q ∈ L)).Nonempty :=
      Finset.card_pos.mp (by rw [(hA L hLA).2]; omega)
    have hspec := Finset.mem_filter.mp hne.choose_spec
    simpa [f, hne] using hspec
  apply Finset.card_le_card_of_injOn f
  · intro L hL
    exact Finset.mem_coe.mpr (hf_mem L hL).1
  · intro L1 hL1 L2 hL2 heq
    have hL1' := Finset.mem_coe.mp hL1
    have hL2' := Finset.mem_coe.mp hL2
    have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hL1').2
    have hpL2 : p ∈ L2 := (Finset.mem_filter.mp hL2').2
    set q := f L1
    have hqVj : q ∈ Vj := (hf_mem L1 hL1').1
    have hqL1 : q ∈ L1 := (hf_mem L1 hL1').2
    have hqL2 : q ∈ L2 := by
      have h := (hf_mem L2 hL2').2
      rw [← heq] at h
      exact h
    have hne : q ≠ p := fun h =>
      (Finset.disjoint_left.mp hdisj) hp0 (h ▸ hqVj)
    obtain ⟨⟨a1, _, b1, _, _, hspan1⟩, _⟩ := (hA L1 (Finset.mem_filter.mp hL1').1).1
    obtain ⟨⟨a2, _, b2, _, _, hspan2⟩, _⟩ := (hA L2 (Finset.mem_filter.mp hL2').1).1
    have h1 : line[ℝ, q, p] = L1 := by
      rw [← hspan1] at hqL1 hpL1 ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hqL1 hpL1 hne
    have h2 : line[ℝ, q, p] = L2 := by
      rw [← hspan2] at hqL2 hpL2 ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hqL2 hpL2 hne
    exact h1.symm.trans h2

theorem dyadic_four_partite_bucketing : OMA.R_Erdos101_erdos_101_R4_H2_R4.H1 := by
  intro η hη
  let K : ℕ := Nat.log 2 (Nat.ceil (1 / η) + 2) + 2
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  let c : ℝ := min (η / K) (η ^ 2 / K)
  have hc_pos : 0 < c := lt_min (div_pos hη hKpos) (div_pos (sq_pos_of_pos hη) hKpos)
  refine ⟨c, hc_pos, 1, ?_⟩
  intro V V0 V1 V2 V3 hN _ hV0V hV1V _ _ h01 h02 h03 _ _ _ hV0card _ _ _ A hA hdeg _
  let deg : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  let D0 : ℕ := Nat.ceil (η * (V.card : ℝ))
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : 0 < V.card)
  have hD0_ge : η * (V.card : ℝ) ≤ (D0 : ℝ) := Nat.le_ceil _
  have hD0_pos : 0 < D0 := by
    have : (0 : ℝ) < (D0 : ℝ) := lt_of_lt_of_le (by positivity) hD0_ge
    exact_mod_cast this
  have hdeg_ge : ∀ p ∈ V0, D0 ≤ deg p := by
    intro p hp0
    have hpU : p ∈ V0 ∪ V1 ∪ V2 ∪ V3 := by simp [hp0]
    exact Nat.ceil_le.mpr (hdeg p hpU)
  have hdeg_le1 : ∀ p ∈ V0, deg p ≤ V1.card := fun p hp0 =>
    deg_le_part hp0 h01 (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.1⟩)
  have hdeg_le2 : ∀ p ∈ V0, deg p ≤ V2.card := fun p hp0 =>
    deg_le_part hp0 h02 (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.1⟩)
  have hdeg_le3 : ∀ p ∈ V0, deg p ≤ V3.card := fun p hp0 =>
    deg_le_part hp0 h03 (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.2⟩)
  have h2K_gt : V.card < 2 ^ K * D0 := by
    have hpow : Nat.ceil (1 / η) + 2 < 2 ^ K := by
      have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.ceil (1 / η) + 2)
      have h2 : 2 ^ (Nat.log 2 (Nat.ceil (1 / η) + 2) + 1) ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp only [K]; omega)
      omega
    have h1R : 1 / η < (2 ^ K : ℝ) := by
      have hc : (1 / η : ℝ) ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
      have hpR : ((Nat.ceil (1 / η) + 2 : ℕ) : ℝ) < ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hpow
      push_cast at hpR
      linarith
    have hmul : (V.card : ℝ) < (2 ^ K : ℝ) * (η * (V.card : ℝ)) := by
      have h1 : 1 < (2 ^ K : ℝ) * η := by
        have := (div_lt_iff₀ hη).mp h1R
        linarith
      nlinarith
    have h2 : (2 ^ K : ℝ) * (η * (V.card : ℝ)) ≤ ((2 ^ K * D0 : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hD0_ge (by positivity)
    exact_mod_cast lt_of_lt_of_le hmul h2
  let bucket : ℕ → Finset ℝ² := fun j =>
    V0.filter (fun p => 2 ^ j * D0 ≤ deg p ∧ deg p < 2 * (2 ^ j * D0))
  have hcover : V0 ⊆ (Finset.range K).biUnion bucket := by
    intro p hp
    have hge := hdeg_ge p hp
    have hleV : deg p ≤ V.card := (hdeg_le1 p hp).trans (Finset.card_le_card hV1V)
    have hq_pos : 0 < deg p / D0 := Nat.div_pos hge hD0_pos
    let j := Nat.log 2 (deg p / D0)
    have hj_lt : j < K := by
      have hq_lt : deg p / D0 < 2 ^ K := by
        rw [Nat.div_lt_iff_lt_mul hD0_pos]
        linarith [mul_comm (2 ^ K) D0]
      exact (Nat.log_lt_iff_lt_pow (by norm_num) hq_pos.ne').mpr hq_lt
    have hj_lo : 2 ^ j ≤ deg p / D0 := Nat.pow_log_le_self 2 hq_pos.ne'
    have hj_hi : deg p / D0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hd_lo : 2 ^ j * D0 ≤ deg p := (Nat.le_div_iff_mul_le hD0_pos).mp hj_lo
    have hd_hi : deg p < 2 * (2 ^ j * D0) := by
      have h1 : deg p < 2 ^ (j + 1) * D0 := (Nat.div_lt_iff_lt_mul hD0_pos).mp hj_hi
      have h2 : 2 ^ (j + 1) * D0 = 2 * (2 ^ j * D0) := by rw [Nat.pow_succ]; ring
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hp, hd_lo, hd_hi⟩⟩
  have hr_ne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (by dsimp only [K]; omega)⟩
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image (Finset.range K) (fun j => (bucket j).card) hr_ne
  have hV0_le : V0.card ≤ K * (bucket j).card := by
    calc
      V0.card ≤ ((Finset.range K).biUnion bucket).card := Finset.card_le_card hcover
      _ ≤ ∑ i ∈ Finset.range K, (bucket i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range K, (bucket j).card := Finset.sum_le_sum fun i hi => hmax i hi
      _ = K * (bucket j).card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hbj_eta : (η / K) * (V.card : ℝ) ≤ ((bucket j).card : ℝ) := by
    have hV0_leR : (V0.card : ℝ) ≤ (K : ℝ) * ((bucket j).card : ℝ) := by exact_mod_cast hV0_le
    rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
    linarith
  have hbj_c : c * (V.card : ℝ) ≤ ((bucket j).card : ℝ) := by
    have hc1 : c ≤ η / K := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right hc1 (by positivity)).trans hbj_eta
  have hbj_ne : (bucket j).Nonempty := by
    have hpos : (0 : ℝ) < ((bucket j).card : ℝ) := lt_of_lt_of_le (by positivity) hbj_eta
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨p0, hp0⟩ := hbj_ne
  have hp0V0 : p0 ∈ V0 := (Finset.mem_filter.mp hp0).1
  have hD_le_deg0 : 2 ^ j * D0 ≤ deg p0 := (Finset.mem_filter.mp hp0).2.1
  have hD_ge : η * (V.card : ℝ) ≤ ((2 ^ j * D0 : ℕ) : ℝ) := by
    have h1 : D0 ≤ 2 ^ j * D0 := Nat.le_mul_of_pos_left D0 (by positivity)
    have h1R : (D0 : ℝ) ≤ ((2 ^ j * D0 : ℕ) : ℝ) := by exact_mod_cast h1
    exact hD0_ge.trans h1R
  have hprod : c * (V.card : ℝ) ^ 2 ≤ ((bucket j).card : ℝ) * ((2 ^ j * D0 : ℕ) : ℝ) := by
    have hc2 : c ≤ η ^ 2 / K := min_le_right _ _
    have hstep1 : c * (V.card : ℝ) ^ 2 ≤ (η ^ 2 / K) * (V.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    have hstep2 : (η ^ 2 / K) * (V.card : ℝ) ^ 2 =
        ((η / K) * (V.card : ℝ)) * (η * (V.card : ℝ)) := by ring
    have hstep3 : ((η / K) * (V.card : ℝ)) * (η * (V.card : ℝ)) ≤
        ((bucket j).card : ℝ) * ((2 ^ j * D0 : ℕ) : ℝ) :=
      mul_le_mul hbj_eta hD_ge (by positivity) (by positivity)
    linarith
  exact ⟨bucket j, 2 ^ j * D0, Finset.filter_subset _ _, hbj_c, hD_ge,
    hD_le_deg0.trans (hdeg_le1 p0 hp0V0),
    hD_le_deg0.trans (hdeg_le2 p0 hp0V0),
    hD_le_deg0.trans (hdeg_le3 p0 hp0V0),
    hprod,
    fun p hp => (Finset.mem_filter.mp hp).2⟩

end OMA.E101_R4_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4.H1 :=
  OMA.E101_R4_H2_R4_H1.dyadic_four_partite_bucketing
