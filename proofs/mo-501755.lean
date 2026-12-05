import OMAStatements.S_mo_501755
import Mathlib

open Filter Set MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_501755

open OMA.S_mo_501755

private def prefixes (q w : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 =>
    ((prefixes q w m).product ((Finset.range q).erase w)).image (fun p => q * p.1 + p.2)

private theorem card_prefixes {q w : ℕ} (hw : w < q) (m : ℕ) :
    (prefixes q w m).card ≤ (q - 1) ^ m := by
  induction m with
  | zero => simp [prefixes]
  | succ m ih =>
    rw [prefixes, pow_succ]
    refine Finset.card_image_le.trans ?_
    have hproduct := Finset.card_product (prefixes q w m) ((Finset.range q).erase w)
    change ((prefixes q w m).product ((Finset.range q).erase w)).card = _ at hproduct
    rw [hproduct, Finset.card_erase_of_mem (Finset.mem_range.mpr hw),
      Finset.card_range]
    exact Nat.mul_le_mul_right _ ih

private theorem floor_prefix_mem {q w : ℕ} (hq : 0 < q) {x : ℝ} (hx : x ∈ Ico 0 1)
    (m : ℕ) (h : ∀ r < m, ⌊(q : ℝ) ^ (r + 1) * x⌋₊ % q ≠ w) :
    ⌊(q : ℝ) ^ m * x⌋₊ ∈ prefixes q w m := by
  induction m with
  | zero =>
    simpa [prefixes] using Nat.floor_eq_zero.mpr hx.2
  | succ m ih =>
    let k := ⌊(q : ℝ) ^ (m + 1) * x⌋₊
    have hdiv : k / q = ⌊(q : ℝ) ^ m * x⌋₊ := by
      rw [← Nat.floor_div_natCast]
      congr 1
      rw [pow_succ]
      have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
    rw [prefixes]
    refine Finset.mem_image.mpr ⟨(k / q, k % q), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hdiv]
      exact ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    · exact Finset.mem_erase.mpr ⟨h m (Nat.lt_succ_self _),
        Finset.mem_range.mpr (Nat.mod_lt _ hq)⟩
    · exact Nat.div_add_mod k q

private def misses (q m w : ℕ) : Set ℝ :=
  {x ∈ Ico 0 1 | ∀ r < m, ⌊(q : ℝ) ^ (r + 1) * x⌋₊ % q ≠ w}

private theorem volume_misses {q w : ℕ} (hq : 1 ≤ q) (hw : w < q) (m : ℕ) :
    volume (misses q m w) ≤ ENNReal.ofReal ((1 - (q : ℝ)⁻¹) ^ m) := by
  have hqp : 0 < (q : ℝ) ^ m := by positivity
  let cell (k : ℕ) := Ico ((k : ℝ) / (q : ℝ) ^ m) ((k + 1 : ℝ) / (q : ℝ) ^ m)
  have hsub : misses q m w ⊆ ⋃ k ∈ prefixes q w m, cell k := by
    rintro x ⟨hx, hm⟩
    let k := ⌊(q : ℝ) ^ m * x⌋₊
    refine mem_iUnion₂.mpr ⟨k, floor_prefix_mem (by omega) hx m hm, ?_⟩
    have hnonneg : 0 ≤ (q : ℝ) ^ m * x := mul_nonneg hqp.le hx.1
    exact ⟨(div_le_iff₀ hqp).mpr (by simpa [k, mul_comm] using Nat.floor_le hnonneg),
      (lt_div_iff₀ hqp).mpr (by simpa [k, mul_comm] using Nat.lt_floor_add_one ((q : ℝ) ^ m * x))⟩
  have hcell (k : ℕ) : volume (cell k) = ENNReal.ofReal ((q : ℝ) ^ m)⁻¹ := by
    dsimp only [cell]
    rw [Real.volume_Ico, ← sub_div]
    rw [show (k : ℝ) + 1 - k = 1 by ring, one_div]
  calc
    volume (misses q m w) ≤ ∑ k ∈ prefixes q w m, volume (cell k) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = (↑(prefixes q w m).card : ℝ≥0∞) * ENNReal.ofReal ((q : ℝ) ^ m)⁻¹ := by
      simp [hcell, nsmul_eq_mul]
    _ ≤ (↑((q - 1) ^ m) : ℝ≥0∞) * ENNReal.ofReal ((q : ℝ) ^ m)⁻¹ := by
      have hc : (↑(prefixes q w m).card : ℝ≥0∞) ≤ ↑((q - 1) ^ m) := by
        exact_mod_cast card_prefixes hw m
      gcongr
    _ = ENNReal.ofReal ((1 - (q : ℝ)⁻¹) ^ m) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast [Nat.cast_sub hq]
      rw [← inv_pow, ← mul_pow]
      congr 1
      have hn : (q : ℝ) ≠ 0 := by positivity
      field_simp

private def badPair (b n : ℕ) : Set ℝ :=
  ⋃ w : Fin (b ^ n), misses (b ^ n) ((b ^ n) ^ 3) w

private theorem bad_bound_real {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) :
    let q := b ^ n
    (q : ℝ) * (1 - (q : ℝ)⁻¹) ^ (q ^ 3) ≤ (1 / 2 : ℝ) ^ (b + n) := by
  let q := b ^ n
  change (q : ℝ) * (1 - (q : ℝ)⁻¹) ^ (q ^ 3) ≤ (1 / 2 : ℝ) ^ (b + n)
  have hab : b + n ≤ q := by
    calc
      b + n ≤ b + b * (n - 1) := by
        have h := Nat.mul_le_mul_right (n - 1) hb
        omega
      _ = b * n := by
        rw [Nat.add_comm b, ← Nat.mul_succ]
        congr 1
        omega
      _ ≤ q := Nat.mul_le_pow (by omega) n
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hnonneg : 0 ≤ 1 - (q : ℝ)⁻¹ := by
    have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ q by linarith)
    linarith
  have hexp_one : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  calc
    _ ≤ (q : ℝ) * (Real.exp (-(q : ℝ)⁻¹)) ^ (q ^ 3) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg
        (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(q : ℝ)⁻¹)) _) (by positivity)
    _ = (q : ℝ) * Real.exp (-(q : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 2
      push_cast
      field_simp
    _ ≤ Real.exp (q : ℝ) * Real.exp (-(q : ℝ) ^ 2) := by
      gcongr
      linarith [Real.add_one_le_exp (q : ℝ)]
    _ = Real.exp ((q : ℝ) - (q : ℝ) ^ 2) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (-((b + n : ℕ) : ℝ)) := by
      have hcast : ((b + n : ℕ) : ℝ) ≤ q := by exact_mod_cast hab
      rw [Real.exp_le_exp]
      nlinarith
    _ = Real.exp (-1) ^ (b + n) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hexp_one _

private theorem volume_badPair {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) :
    volume (badPair b n) ≤ (1 / 2 : ℝ≥0∞) ^ (b + n) := by
  let q := b ^ n
  have hq : 1 ≤ q := one_le_pow₀ (by omega : 1 ≤ b)
  calc
    volume (badPair b n) ≤ ∑' w : Fin q, volume (misses q (q ^ 3) w) :=
      measure_iUnion_le _
    _ ≤ ∑' _ : Fin q, ENNReal.ofReal ((1 - (q : ℝ)⁻¹) ^ (q ^ 3)) :=
      ENNReal.tsum_le_tsum fun w => volume_misses hq w.isLt _
    _ = ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)⁻¹) ^ (q ^ 3)) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (b + n)) :=
      ENNReal.ofReal_le_ofReal (bad_bound_real hb hn)
    _ = _ := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp

private theorem exists_covers_four : ∃ x : ℝ, covers x 4 := by
  let bad := ⋃ p : ℕ × ℕ, badPair (p.1 + 2) (p.2 + 2)
  have hs : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) = 2 := by
    simpa only [one_div] using ENNReal.tsum_geometric_two
  have hhalf : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  have hbad : volume bad ≤ ENNReal.ofReal (1 / 4) := by
    calc
      volume bad ≤ ∑' p : ℕ × ℕ, volume (badPair (p.1 + 2) (p.2 + 2)) :=
        measure_iUnion_le _
      _ ≤ ∑' p : ℕ × ℕ, (1 / 2 : ℝ≥0∞) ^ (p.1 + 2 + (p.2 + 2)) :=
        ENNReal.tsum_le_tsum fun _ => volume_badPair (by omega) (by omega)
      _ = ∑' p : ℕ × ℕ, (1 / 2 : ℝ≥0∞) ^ p.1 * ((1 / 2) ^ p.2 * ((1 / 2) ^ 4)) := by
        apply tsum_congr
        intro p
        rw [show p.1 + 2 + (p.2 + 2) = p.1 + (p.2 + 4) by omega, pow_add, pow_add]
      _ = _ := by
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hs]
        calc
          _ = ENNReal.ofReal (2 * (2 * (1 / 2) ^ 4)) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), hhalf]
            simp
          _ = _ := by congr 1; norm_num
  have hnot : ¬ Ico (0 : ℝ) 1 ⊆ bad := by
    intro hincl
    have h := (measure_mono hincl).trans hbad
    rw [Real.volume_Ico] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp h
    norm_num at h'
  obtain ⟨x, hx, hxb⟩ := not_subset.mp hnot
  refine ⟨x, fun b hb n hn w hw => ?_⟩
  let q := b ^ n
  have hpair : x ∉ badPair b n := by
    intro hm
    apply hxb
    refine mem_iUnion.mpr ⟨(b - 2, n - 2), ?_⟩
    simpa [Nat.sub_add_cancel hb, Nat.sub_add_cancel hn] using hm
  have hmiss : x ∉ misses q (q ^ 3) w := fun hm => hpair (mem_iUnion.mpr ⟨⟨w, hw⟩, hm⟩)
  have hex : ∃ r < q ^ 3, ⌊(q : ℝ) ^ (r + 1) * x⌋₊ % q = w := by
    by_contra! h
    exact hmiss ⟨hx, h⟩
  obtain ⟨r, hr, hword⟩ := hex
  have hfrac : Int.fract x = x := by
    rw [Int.fract, Int.floor_eq_zero_iff.mpr hx, Int.cast_zero, sub_zero]
  have hqcast : (q : ℝ) = (b : ℝ) ^ n := by simp [q]
  have hnq : n ≤ q := by
    calc
      n = 1 * n := by simp
      _ ≤ b * n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ q := Nat.mul_le_pow (by omega) n
  refine ⟨n * r, ?_, ?_⟩
  · have hfloor : ⌊(b : ℝ) ^ ((4 : ℝ) * n)⌋₊ = q ^ 4 := by
      rw [show (4 : ℝ) * n = ((n * 4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul, ← hqcast, ← Nat.cast_pow, Nat.floor_natCast]
    rw [hfloor, show n * r + n = n * (r + 1) by ring, pow_succ]
    simpa only [Nat.mul_comm (q ^ 3) q] using Nat.mul_le_mul hnq (Nat.succ_le_of_lt hr)
  · rw [block, hfrac, ← show n * (r + 1) = n * r + n by ring, pow_mul, ← hqcast]
    exact hword

private theorem covers_mono {x a c : ℝ} (ha : a ≤ c) (h : covers x a) : covers x c := by
  intro b hb n hn w hw
  obtain ⟨j, hj, hjw⟩ := h b hb n hn w hw
  refine ⟨j, hj.trans (Nat.floor_mono ?_), hjw⟩
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (show 1 ≤ b by omega)
  · gcongr

private theorem one_le_of_covers {x a : ℝ} (h : covers x a) : 1 ≤ a := by
  by_contra! ha
  let L := ⌊(2 : ℝ) ^ (a * 2)⌋₊
  have hL : L < 2 ^ 2 := by
    apply (Nat.floor_lt (by positivity)).mpr
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
  have himage : Finset.range (2 ^ 2) ⊆ (Finset.range L).image (fun j => block 2 2 j x) := by
    intro w hw
    obtain ⟨j, hj, hjw⟩ := h 2 le_rfl 2 le_rfl w (Finset.mem_range.mp hw)
    have hjL : j + 2 ≤ L := hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hjw⟩
  have hcard := (Finset.card_le_card himage).trans Finset.card_image_le
  exact hL.not_ge (by simpa only [Finset.card_range] using hcard)

private theorem min_spec (x : ℝ) (hx : covers x 4) {d : ℕ} (hd : 0 < d) :
    0 < minimumIndex d ∧ ∃ y : ℝ, covers y ((minimumIndex d : ℝ) / d) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hk : ((4 * d : ℕ) : ℝ) / d = 4 := by push_cast; field_simp
  have hs : {k : ℕ | 0 < k ∧ ∃ y : ℝ, covers y ((k : ℝ) / d)}.Nonempty := by
    refine ⟨4 * d, by omega, x, ?_⟩
    rwa [hk]
  exact Nat.sInf_mem hs

private theorem limit_of_minima (x : ℝ) (hx : covers x 4) :
    ∃ Y : ℝ, 1 ≤ Y ∧ Y ≤ 4 ∧
      Tendsto (fun d : ℕ => (minimumIndex d : ℝ) / d) atTop (nhds Y) := by
  let A : Set ℝ := {a | ∃ y : ℝ, covers y a}
  have h4 : (4 : ℝ) ∈ A := ⟨x, hx⟩
  have hA : A.Nonempty := ⟨4, h4⟩
  have hl : (1 : ℝ) ∈ lowerBounds A := fun _ ⟨_, h⟩ => one_le_of_covers h
  have hB : BddBelow A := ⟨1, hl⟩
  refine ⟨sInf A, le_csInf hA hl, csInf_le hB h4, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    exact ha.trans_le (csInf_le hB (min_spec x hx hd).2)
  · intro a ha
    obtain ⟨c, ⟨y, hy⟩, hca⟩ := exists_lt_of_csInf_lt hA ha
    have hc := one_le_of_covers hy
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (a - c))
    filter_upwards [eventually_gt_atTop N] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have ht : 1 < (d : ℝ) * (a - c) := by
      apply (div_lt_iff₀ (sub_pos.mpr hca)).mp
      exact hN.trans (by exact_mod_cast hd)
    let k := ⌈c * d⌉₊
    have hk₁ : c ≤ (k : ℝ) / d := (le_div_iff₀ hd0).mpr (Nat.le_ceil _)
    have hk₂ : (k : ℝ) / d < a := by
      apply (div_lt_iff₀ hd0).mpr
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ c * (d : ℝ) by positivity)
      change (k : ℝ) < c * d + 1 at hceil
      nlinarith
    have hk0 : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) := by nlinarith [Nat.le_ceil (c * (d : ℝ))]
      exact_mod_cast this
    have hmin : minimumIndex d ≤ k := Nat.sInf_le ⟨hk0, y, covers_mono hk₁ hy⟩
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hmin) hd0.le).trans_lt hk₂

end OMA.P_mo_501755

open OMA.P_mo_501755

theorem OMA.solution : type_of% @OMA.S_mo_501755.main := by
  obtain ⟨x, hx⟩ := exists_covers_four
  exact ⟨fun _ hd => (min_spec x hx hd).1, limit_of_minima x hx⟩
