import OMAStatements.S_arxiv_2311_14667

namespace Proof_S_arxiv_2311_14667

open MeasureTheory Set
open scoped BigOperators

-- Binary expansions parametrize all slopes in the unit interval.
abbrev Bits := ℕ → Fin 2

noncomputable def rationalCenter (n : ℕ) : ℝ :=
  ((Encodable.decode (α := ℚ) (Nat.unpair n).1).getD 0 : ℚ)

-- Each rational occurs on arbitrarily late blocks from 4^n to 4^(n+1).
noncomputable def center (i : ℕ) : ℝ :=
  let q := rationalCenter (Nat.log 4 i)
  if |q| ≤ (i : ℝ) then q else 0

lemma center_bound (i : ℕ) : |center i| ≤ (i : ℝ) := by
  dsimp [center]
  split <;> simp_all

lemma exists_block (q : ℚ) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∀ i : ℕ, 4 ^ n ≤ i → i < 4 * 4 ^ n → center i = (q : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt |(q : ℝ)|
  let n := Nat.pair (Encodable.encode q) (max m k)
  have hnk : max m k ≤ n := Nat.right_le_pair _ _
  refine ⟨n, (le_max_left m k).trans hnk, ?_⟩
  intro i hi hj
  have hlog : Nat.log 4 i = n :=
    Nat.log_eq_of_pow_le_of_lt_pow hi (by simpa [pow_succ'] using hj)
  have hq : rationalCenter n = q := by
    simp [rationalCenter, n, Encodable.encodek]
  have hni : n ≤ i := (Nat.lt_pow_self (by decide : 1 < 4)).le.trans hi
  have hki : (k : ℝ) ≤ (i : ℝ) := by
    exact_mod_cast ((le_max_right m k).trans hnk).trans hni
  simp [center, hlog, hq, hk.le.trans hki]

noncomputable def term (b : Bits) (s : ℝ) (i : ℕ) : ℝ :=
  Real.ofDigitsTerm b i * (s - center i)

noncomputable def line (b : Bits) (s : ℝ) : ℝ := ∑' i, term b s i

lemma digit_bound (b : Bits) (i : ℕ) :
    Real.ofDigitsTerm b i ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  have h := Real.ofDigitsTerm_le (digits := b) (n := i)
  norm_num [← inv_pow, one_div] at h ⊢
  exact h

lemma term_bound (b : Bits) (s : ℝ) (i : ℕ) :
    |term b s i| ≤ (|s| + 2) * (3 / 4 : ℝ) ^ i := by
  have hi : (i : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ i := by
    have h := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) i
    norm_num at h
    linarith
  have hp : (1 / 2 : ℝ) ^ i ≤ (3 / 4 : ℝ) ^ i :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hsub : |s - center i| ≤ |s| + |center i| := by
    simpa using abs_sub_le s 0 (center i)
  have hsc : |s - center i| ≤ |s| + (i : ℝ) :=
    hsub.trans (add_le_add le_rfl (center_bound i))
  calc
    |term b s i| = Real.ofDigitsTerm b i * |s - center i| := by
      rw [term, abs_mul, abs_of_nonneg Real.ofDigitsTerm_nonneg]
    _ ≤ (1 / 2 : ℝ) ^ i * (|s| + i) := by
      apply mul_le_mul _ hsc (abs_nonneg _) (by positivity)
      exact (digit_bound b i).trans (by rw [pow_succ]; linarith [show 0 ≤ (1 / 2 : ℝ) ^ i by positivity])
    _ ≤ (3 / 4 : ℝ) ^ i * |s| + 2 * (3 / 4 : ℝ) ^ i := by
      rw [mul_add]
      apply add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
      calc
        _ ≤ (1 / 2 : ℝ) ^ i * (2 * (3 / 2 : ℝ) ^ i) := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = _ := by rw [← mul_left_comm, ← mul_pow]; norm_num
    _ = _ := by ring

lemma summable_majorant (s : ℝ) :
    Summable (fun i : ℕ => (|s| + 2) * (3 / 4 : ℝ) ^ i) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left _

lemma summable_term (b : Bits) (s : ℝ) : Summable (term b s) :=
  Summable.of_norm_bounded (summable_majorant s) (by simpa [Real.norm_eq_abs] using term_bound b s)

lemma line_eq (b : Bits) (s : ℝ) : line b s = Real.ofDigits b * s + line b 0 := by
  have h : term b s = fun i => Real.ofDigitsTerm b i * s + term b 0 i := by
    funext i
    simp only [term, zero_sub]
    ring
  unfold line
  rw [h, ((Real.summable_ofDigitsTerm (digits := b)).mul_right s).tsum_add (summable_term b 0),
    tsum_mul_right, Real.ofDigits]

lemma continuous_intercept : Continuous (fun b : Bits => line b 0) := by
  unfold line
  apply continuous_tsum (u := fun i : ℕ => (2 : ℝ) * (3 / 4 : ℝ) ^ i)
  · intro i
    unfold term Real.ofDigitsTerm
    fun_prop
  · simpa using summable_majorant 0
  · intro i b
    simpa [Real.norm_eq_abs] using term_bound b 0 i

lemma sum_shifted_geometric (c r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (N : ℕ) :
    (∑' i : ℕ, c * r ^ (i + N)) = c * r ^ N * (1 - r)⁻¹ := by
  calc
    _ = ∑' i : ℕ, (c * r ^ N) * r ^ i := tsum_congr fun i => by rw [pow_add]; ring
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr']

lemma tail_bound (b : Bits) (s : ℝ) (N : ℕ) :
    |∑' i : ℕ, term b s (i + N)| ≤ 4 * (|s| + 2) * (3 / 4 : ℝ) ^ N := by
  have hs : Summable (fun i : ℕ => (|s| + 2) * (3 / 4 : ℝ) ^ (i + N)) :=
    (summable_nat_add_iff N).2 (summable_majorant s)
  have hb (i : ℕ) : ‖term b s (i + N)‖ ≤ (|s| + 2) * (3 / 4 : ℝ) ^ (i + N) := by
    simpa only [Real.norm_eq_abs] using term_bound b s (i + N)
  have hn : Summable (fun i : ℕ => ‖term b s (i + N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  calc
    _ ≤ ∑' i : ℕ, (|s| + 2) * (3 / 4 : ℝ) ^ (i + N) := by
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_mono hs hb)
    _ = _ := by
      rw [sum_shifted_geometric _ _ (by norm_num) (by norm_num)]
      norm_num
      ring

lemma intercept_bound (b : Bits) : |line b 0| ≤ 8 := by
  simpa [line, show (4 : ℝ) * 2 = 8 by norm_num] using tail_bound b 0 0

noncomputable def radiusFactor (s q : ℝ) (N : ℕ) : ℝ :=
  |s - q| + 4 * (|s| + 2) * (81 / 128 : ℝ) ^ N

lemma prefix_bound (b : Bits) (s q : ℝ) (N : ℕ)
    (h : ∀ i : ℕ, N ≤ i → i < 4 * N → center i = q) :
    |line b s - ∑ i ∈ Finset.range N, term b s i| ≤
      (1 / 2 : ℝ) ^ N * radiusFactor s q N := by
  have hs := (summable_nat_add_iff N).2 (summable_term b s)
  unfold line
  rw [← (summable_term b s).sum_add_tsum_nat_add N, add_sub_cancel_left]
  rw [← hs.sum_add_tsum_nat_add (3 * N)]
  have he : ∀ i : ℕ, (i + 3 * N) + N = i + 4 * N := by intro i; omega
  simp_rw [he]
  have hb : |∑ i ∈ Finset.range (3 * N), term b s (i + N)| ≤
      |s - q| * (1 / 2 : ℝ) ^ N := by
    let w := |s - q| * (1 / 2 : ℝ) ^ N * (1 / 2)
    have g : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hg : Summable (fun i : ℕ => w * (1 / 2 : ℝ) ^ i) := g.mul_left w
    calc
      _ ≤ ∑ i ∈ Finset.range (3 * N), |term b s (i + N)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (3 * N), w * (1 / 2 : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        rw [term, h (i + N) (by omega) (by omega), abs_mul,
          abs_of_nonneg Real.ofDigitsTerm_nonneg, mul_comm (Real.ofDigitsTerm b (i + N))]
        calc
          _ ≤ |s - q| * (1 / 2 : ℝ) ^ (i + N + 1) :=
            mul_le_mul_of_nonneg_left (digit_bound b _) (abs_nonneg _)
          _ = _ := by
            dsimp [w]
            rw [pow_succ, pow_add]
            ring
      _ ≤ ∑' i : ℕ, w * (1 / 2 : ℝ) ^ i :=
        hg.sum_le_tsum _ fun _ _ => by dsimp [w]; positivity
      _ = _ := by
        rw [tsum_mul_left, tsum_geometric_two]
        dsimp [w]
        ring
  calc
    _ ≤ |∑ i ∈ Finset.range (3 * N), term b s (i + N)| +
        |∑' i : ℕ, term b s (i + 4 * N)| := abs_add_le _ _
    _ ≤ |s - q| * (1 / 2 : ℝ) ^ N + 4 * (|s| + 2) * (3 / 4 : ℝ) ^ (4 * N) :=
      add_le_add hb (tail_bound b s _)
    _ = _ := by
      rw [radiusFactor, pow_mul, show (3 / 4 : ℝ) ^ 4 = (1 / 2) * (81 / 128) by norm_num, mul_pow]
      ring

lemma exists_small_block (s ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℚ) (N : ℕ), radiusFactor s q N < ε ∧
      ∀ i : ℕ, N ≤ i → i < 4 * N → center i = q := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show s - ε / 2 < s + ε / 2 by linarith)
  have hc : 0 < 4 * (|s| + 2) := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
    (div_pos (half_pos hε) hc) (show (81 / 128 : ℝ) < 1 by norm_num)
  obtain ⟨n, hn, hb⟩ := exists_block q m
  have hmn : m ≤ 4 ^ n := hn.trans (Nat.lt_pow_self (by decide : 1 < 4)).le
  refine ⟨q, 4 ^ n, ?_, hb⟩
  have hq : |s - (q : ℝ)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hp : (81 / 128 : ℝ) ^ (4 ^ n : ℕ) ≤ (81 / 128 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  have ht : 4 * (|s| + 2) * (81 / 128 : ℝ) ^ (4 ^ n : ℕ) < ε / 2 := by
    exact (mul_le_mul_of_nonneg_left hp hc.le).trans_lt (by
      simpa [mul_comm] using (lt_div_iff₀ hc).mp hm)
  unfold radiusFactor
  linarith

noncomputable def prefixValue (p : Fin N → Fin 2) (s : ℝ) : ℝ :=
  ∑ i : Fin N, ((p i : ℕ) : ℝ) * ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹ * (s - center i)

lemma prefix_eq (b : Bits) (s : ℝ) (N : ℕ) :
    prefixValue (fun i : Fin N => b i) s = ∑ i ∈ Finset.range N, term b s i := by
  rw [prefixValue, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma section_null (s c : ℝ) : volume (Set.range (fun b : Bits => line b s + c)) = 0 := by
  classical
  apply le_antisymm _ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨q, N, hR, hblock⟩ := exists_small_block s (ε / 2) (by positivity)
  let R := radiusFactor s q N
  let r := (1 / 2 : ℝ) ^ N * R
  -- Each binary prefix contributes one interval of the same length.
  let I (p : Fin N → Fin 2) := Icc (prefixValue p s + c - r) (prefixValue p s + c + r)
  have hcover : Set.range (fun b : Bits => line b s + c) ⊆ ⋃ p : Fin N → Fin 2, I p := by
    rintro _ ⟨b, rfl⟩
    refine mem_iUnion.mpr ⟨fun i => b i, ?_⟩
    have hb := abs_le.mp (prefix_bound b s q N hblock)
    change -r ≤ _ ∧ _ ≤ r at hb
    change prefixValue (fun i : Fin N => b i) s + c - r ≤ line b s + c ∧
      line b s + c ≤ prefixValue (fun i : Fin N => b i) s + c + r
    rw [prefix_eq]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hsum : (∑ p : Fin N → Fin 2, volume (I p)) = ENNReal.ofReal (2 * R) := by
    have hI : ∀ p, volume (I p) = ENNReal.ofReal (2 * r) := by
      intro p
      change volume (Icc _ _) = _
      rw [Real.volume_Icc]
      congr 1
      ring
    simp only [hI, Finset.sum_const, Fintype.card_fun, Fintype.card_fin, Finset.card_univ]
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    dsimp [r]
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow]
    field
  calc
    _ ≤ volume (⋃ p, I p) := measure_mono hcover
    _ ≤ ∑ p, volume (I p) := measure_iUnion_fintype_le _ _
    _ = ENNReal.ofReal (2 * R) := hsum
    _ ≤ _ := by simpa using ENNReal.ofReal_le_ofReal (show 2 * R ≤ ε by dsimp [R]; linarith)

/-- Each integer gives a bounded interval of slopes. The quadratic offset makes
the families locally finite in the plane. -/
def strip (j : ℤ) : Set (ℝ × ℝ) :=
  {p | ∃ b : Bits, p.2 = line b p.1 + ((j : ℝ) * p.1 + (j : ℝ) ^ 2)}

def planar : Set (ℝ × ℝ) := ⋃ j : ℤ, strip j

lemma strip_closed (j : ℤ) : IsClosed (strip j) := by
  let S : Set (Bits × (ℝ × ℝ)) :=
    {p | p.2.2 = Real.ofDigits p.1 * p.2.1 + line p.1 0 +
      ((j : ℝ) * p.2.1 + (j : ℝ) ^ 2)}
  have hc : Continuous (fun p : Bits × (ℝ × ℝ) =>
      Real.ofDigits p.1 * p.2.1 + line p.1 0 + ((j : ℝ) * p.2.1 + (j : ℝ) ^ 2)) := by
    exact (((Real.continuous_ofDigits.comp continuous_fst).mul continuous_snd.fst).add
      (continuous_intercept.comp continuous_fst)).add
      ((continuous_const.mul continuous_snd.fst).add continuous_const)
  have hs : IsClosed S := isClosed_eq continuous_snd.snd hc
  have he : Prod.snd '' S = strip j := by
    ext p
    constructor
    · rintro ⟨⟨b, v⟩, hv, rfl⟩
      exact ⟨b, (show v.2 = _ from hv).trans (by rw [line_eq b v.1])⟩
    · rintro ⟨b, hb⟩
      refine ⟨(b, p), ?_, rfl⟩
      change p.2 = _
      rwa [line_eq b p.1] at hb
  rw [← he]
  exact isClosedMap_snd_of_compactSpace S hs

lemma strip_null (j : ℤ) : volume (strip j) = 0 := by
  apply Measure.measure_prod_null_of_ae_null (strip_closed j).measurableSet
  filter_upwards [] with s
  have he : Prod.mk s ⁻¹' strip j =
      Set.range (fun b : Bits => line b s + ((j : ℝ) * s + (j : ℝ) ^ 2)) := by
    ext z
    exact exists_congr (fun _ => eq_comm)
  rw [he]
  exact section_null _ _

lemma strips_locallyFinite : LocallyFinite strip := by
  intro p
  let A := |p.1| + 1
  let B := |p.2| + 1
  let M : ℤ := ⌈A + B + 10⌉
  refine ⟨Metric.ball p 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  refine (Set.finite_Icc (-M) M).subset ?_
  rintro j ⟨v, hv, hball⟩
  rcases hv with ⟨b, hb⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hball
  have hy : |v.1| ≤ A := by
    dsimp [A]
    have htri : |v.1| ≤ |v.1 - p.1| + |p.1| := by simpa using abs_sub_le v.1 p.1 0
    linarith [hball.1]
  have hz : |v.2| ≤ B := by
    dsimp [B]
    have htri : |v.2| ≤ |v.2 - p.2| + |p.2| := by simpa using abs_sub_le v.2 p.2 0
    linarith [hball.2]
  have hbnd : |line b v.1| ≤ A + 8 := by
    rw [line_eq b v.1]
    refine (abs_add_le _ _).trans (add_le_add ?_ (intercept_bound b))
    rw [abs_mul, abs_of_nonneg (Real.ofDigits_nonneg b)]
    exact (mul_le_mul_of_nonneg_right (Real.ofDigits_le_one b) (abs_nonneg _)).trans (by simpa using hy)
  let J := |(j : ℝ)|
  have hJ0 : 0 ≤ J := abs_nonneg _
  have hsq : J ^ 2 ≤ B + (A + 8) + J * A := by
    rw [show J ^ 2 = (j : ℝ) ^ 2 by simp [J, sq_abs]]
    have hjy : -((j : ℝ) * v.1) ≤ J * A := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hy hJ0
    have hv₂ := (le_abs_self v.2).trans hz
    have hl := (neg_le_abs (line b v.1)).trans hbnd
    change v.2 = _ at hb
    linarith
  have hJ : J ≤ A + B + 10 := by
    by_contra! h
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hmul := mul_nonneg hJ0 (show 0 ≤ J - A - 1 by linarith)
    nlinarith
  have hM : |(j : ℝ)| ≤ (M : ℝ) := hJ.trans (Int.le_ceil _)
  obtain ⟨hl, hu⟩ := abs_le.mp hM
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

lemma planar_closed : IsClosed planar :=
  strips_locallyFinite.isClosed_iUnion strip_closed

lemma planar_null : volume planar = 0 :=
  measure_iUnion_null_iff.mpr strip_null

lemma planar_line (v : ℝ) :
    ∃ c : ℝ, |c| ≤ 8 + (|v| + 1) ^ 2 ∧ ∀ s : ℝ, (s, v * s + c) ∈ planar := by
  let j : ℤ := ⌊v⌋
  have hj₁ : (j : ℝ) ≤ v := Int.floor_le _
  have hj₂ : v < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hmem : v - (j : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨b, _, hb⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2) hmem
  refine ⟨line b 0 + (j : ℝ) ^ 2, ?_, fun s => mem_iUnion.mpr ⟨j, b, ?_⟩⟩
  · have hja : |(j : ℝ)| ≤ |v| + 1 := abs_le.mpr
      ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩
    refine (abs_add_le _ _).trans (add_le_add (intercept_bound b) ?_)
    rw [abs_of_nonneg (sq_nonneg (j : ℝ)), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hja 2
  · change v * s + _ = _
    rw [line_eq b s, hb]
    ring


open OMA.S_arxiv_2311_14667 (Space vertical HorizontalAt ContainsUnitSegment ContainsLine)

def coordPair (i : Fin 3) (x : Space) : ℝ × ℝ :=
  (x (i.succAbove 0), x (i.succAbove 1))

def cylinder (i : Fin 3) : Set Space := coordPair i ⁻¹' planar

def horizontalSet : Set Space := cylinder 0 ∪ cylinder 1

lemma continuous_coord (i : Fin 3) : Continuous (fun x : Space => x i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).continuous

lemma cylinder_closed (i : Fin 3) : IsClosed (cylinder i) :=
  planar_closed.preimage ((continuous_coord _).prodMk (continuous_coord _))

lemma cylinder_null (i : Fin 3) : volume (cylinder i) = 0 := by
  have h₁ := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  have h₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h : MeasurePreserving (fun x : Space => (x i, coordPair i x)) volume volume :=
    h₂.comp h₁
  have hn : volume ((univ : Set ℝ) ×ˢ planar) = 0 := by
    change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) _ = _
    rw [Measure.prod_prod, planar_null, mul_zero]
  have he : cylinder i =
      (fun x : Space => (x i, coordPair i x)) ⁻¹' ((univ : Set ℝ) ×ˢ planar) := by
    ext x
    simp [cylinder]
  rw [he]
  exact h.preimage_null hn

lemma horizontalSet_closed : IsClosed horizontalSet :=
  (cylinder_closed 0).union (cylinder_closed 1)

lemma horizontalSet_null : volume horizontalSet = 0 := by
  rw [horizontalSet, measure_union_null_iff]
  exact ⟨cylinder_null 0, cylinder_null 1⟩

noncomputable def point (a b c : ℝ) : Space :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1

lemma point_zero (a b c : ℝ) : point a b c 0 = a := by
  simp [point]

lemma point_one (a b c : ℝ) : point a b c 1 = b := by
  simp [point]

lemma point_two (a b c : ℝ) : point a b c 2 = c := by
  simp [point]

lemma point_norm (a b c : ℝ) : ‖point a b c‖ ≤ |a| + |b| + |c| := by
  unfold point
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp [norm_smul, Real.norm_eq_abs]

-- The horizontal equation determines the omitted coordinate of the base point.
lemma chart_y (d : Space) (hd : d 1 ≠ 0) {c : ℝ}
    (hc : ∀ s : ℝ, (s, d 2 / d 1 * s + c) ∈ planar) :
    HorizontalAt (point (2 * (d 2 / d 1)) 0 c) d ∧
      ∀ t : ℝ, point (2 * (d 2 / d 1)) 0 c + t • d ∈ horizontalSet := by
  constructor
  · unfold HorizontalAt
    rw [point_zero, point_one]
    field_simp
    ring
  · intro t
    apply Or.inl
    change coordPair 0 _ ∈ planar
    have h₀ : (0 : Fin 3).succAbove 0 = 1 := by decide
    have h₁ : (0 : Fin 3).succAbove 1 = 2 := by decide
    have he : d 2 / d 1 * (t * d 1) = t * d 2 := by
      field_simp
    simpa [coordPair, h₀, h₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      point_one, point_two, he, add_comm] using hc (t * d 1)

lemma chart_x (d : Space) (hd : d 0 ≠ 0) {c : ℝ}
    (hc : ∀ s : ℝ, (s, d 2 / d 0 * s + c) ∈ planar) :
    HorizontalAt (point 0 (-2 * (d 2 / d 0)) c) d ∧
      ∀ t : ℝ, point 0 (-2 * (d 2 / d 0)) c + t • d ∈ horizontalSet := by
  constructor
  · unfold HorizontalAt
    rw [point_zero, point_one]
    field_simp
    ring
  · intro t
    apply Or.inr
    change coordPair 1 _ ∈ planar
    have h₀ : (1 : Fin 3).succAbove 0 = 0 := by decide
    have h₁ : (1 : Fin 3).succAbove 1 = 2 := by decide
    have he : d 2 / d 0 * (t * d 0) = t * d 2 := by
      field_simp
    simpa [coordPair, h₀, h₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      point_zero, point_two, he, add_comm] using hc (t * d 0)

noncomputable def horizontalSize (d : Space) : ℝ := max |d 0| |d 1|

lemma horizontalSize_continuous : Continuous horizontalSize :=
  (continuous_coord 0).abs.max (continuous_coord 1).abs

lemma horizontalSize_pos (d : Space) (hd : ‖d‖ = 1)
    (h₁ : d ≠ vertical) (h₂ : d ≠ -vertical) : 0 < horizontalSize d := by
  by_contra! h
  have h₀ : d 0 = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans h)
  have h₁' : d 1 = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans h)
  have hsingle : EuclideanSpace.single (2 : Fin 3) (d 2) = d := by
    ext i
    fin_cases i <;> simp [h₀, h₁']
  have hz : |d 2| = 1 := by
    have hn : ‖(EuclideanSpace.single (2 : Fin 3) (d 2) : Space)‖ = |d 2| := by
      simp [Real.norm_eq_abs]
    rw [hsingle, hd] at hn
    exact hn.symm
  rcases abs_choice (d 2) with he | he
  · apply h₁
    rw [← hsingle, ← he, hz]
    rfl
  · apply h₂
    have hneg : d 2 = -1 := by linarith
    rw [← hsingle, hneg]
    ext i
    fin_cases i <;> simp [vertical]

noncomputable def baseBound (δ : ℝ) : ℝ := 2 * δ⁻¹ + 8 + (δ⁻¹ + 1) ^ 2

lemma bounded_horizontal_line (d : Space) (hd : ‖d‖ = 1) (δ : ℝ) (hδ : 0 < δ)
    (hsize : δ ≤ horizontalSize d) :
    ∃ x : Space, HorizontalAt x d ∧ ‖x‖ ≤ baseBound δ ∧
      ∀ t : ℝ, x + t • d ∈ horizontalSet := by
  have hz : |d 2| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← hd]
    exact PiLp.norm_apply_le _ _
  have hratio (i : Fin 3) (hi : δ ≤ |d i|) : |d 2 / d i| ≤ δ⁻¹ := by
    rw [abs_div, ← one_div]
    exact (div_le_div_of_nonneg_right hz (abs_nonneg _)).trans (one_div_le_one_div_of_le hδ hi)
  have hbase (v c : ℝ) (hv : |v| ≤ δ⁻¹) (hc : |c| ≤ 8 + (|v| + 1) ^ 2) :
      2 * |v| + |c| ≤ baseBound δ := by
    have hp : (|v| + 1) ^ 2 ≤ (δ⁻¹ + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    unfold baseBound
    linarith
  rcases le_max_iff.mp hsize with h₀ | h₁
  · have hne : d 0 ≠ 0 := by
      intro he
      simp [he] at h₀
      linarith
    obtain ⟨c, hc, hl⟩ := planar_line (d 2 / d 0)
    obtain ⟨hh, hm⟩ := chart_x d hne hl
    refine ⟨_, hh, (point_norm _ _ _).trans ?_, hm⟩
    simpa [abs_mul] using hbase _ c (hratio 0 h₀) hc
  · have hne : d 1 ≠ 0 := by
      intro he
      simp [he] at h₁
      linarith
    obtain ⟨c, hc, hl⟩ := planar_line (d 2 / d 1)
    obtain ⟨hh, hm⟩ := chart_y d hne hl
    refine ⟨_, hh, (point_norm _ _ _).trans ?_, hm⟩
    simpa [abs_mul] using hbase _ c (hratio 1 h₁) hc

lemma full_lines (d : Space) (hd : ‖d‖ = 1) (h₁ : d ≠ vertical) (h₂ : d ≠ -vertical) :
    ContainsLine horizontalSet d := by
  obtain ⟨x, hx, _, hl⟩ := bounded_horizontal_line d hd _ (horizontalSize_pos d hd h₁ h₂) le_rfl
  exact ⟨x, hx, hl⟩

lemma compact_segments (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set Space, IsCompact K ∧ volume K = 0 ∧
      ∀ d : Space, ‖d‖ = 1 → ε ≤ dist d vertical → ε ≤ dist d (-vertical) →
        ContainsUnitSegment K d := by
  let D : Set Space := Metric.sphere 0 1 ∩
    {d | ε ≤ dist d vertical ∧ ε ≤ dist d (-vertical)}
  have hD : IsCompact D := by
    apply (isCompact_sphere (0 : Space) 1).inter_right
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have memD (d : Space) (hd : ‖d‖ = 1) (ha : ε ≤ dist d vertical)
      (hb : ε ≤ dist d (-vertical)) : d ∈ D :=
    ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hd, ha, hb⟩
  by_cases hne : D.Nonempty
  · obtain ⟨a, ha, hm⟩ := hD.exists_isMinOn hne horizontalSize_continuous.continuousOn
    have ha' : ‖a‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using ha.1
    have hav : a ≠ vertical := by
      intro h
      have hle := ha.2.1
      rw [h, dist_self] at hle
      linarith
    have han : a ≠ -vertical := by
      intro h
      have hle := ha.2.2
      rw [h, dist_self] at hle
      linarith
    let δ := horizontalSize a
    have hδ : 0 < δ := horizontalSize_pos _ ha' hav han
    let K := Metric.closedBall (0 : Space) (baseBound δ + 1) ∩ horizontalSet
    refine ⟨K, (isCompact_closedBall _ _).inter_right horizontalSet_closed,
      measure_mono_null inter_subset_right horizontalSet_null, ?_⟩
    intro d hd hlo hhi
    obtain ⟨x, hx, hnorm, hl⟩ := bounded_horizontal_line d hd δ hδ (hm (memD d hd hlo hhi))
    refine ⟨x, hx, fun t ht => ⟨?_, hl t⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_add_le _ _).trans (add_le_add hnorm ?_)
    rw [norm_smul, hd, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  · refine ⟨∅, isCompact_empty, measure_empty, ?_⟩
    intro d hd ha hb
    exact (hne ⟨d, memD d hd ha hb⟩).elim

end Proof_S_arxiv_2311_14667

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_14667.main := by
  open Proof_S_arxiv_2311_14667 in
  exact ⟨compact_segments,
    ⟨horizontalSet, horizontalSet_closed, horizontalSet_null, fun d hd h₁ h₂ => by
      obtain ⟨x, hx, hl⟩ := full_lines d hd h₁ h₂
      exact ⟨x, hx, fun t _ => hl t⟩⟩,
    ⟨horizontalSet, horizontalSet_closed, horizontalSet_null, full_lines⟩⟩
