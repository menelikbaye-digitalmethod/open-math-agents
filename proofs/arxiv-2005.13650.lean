import OMAStatements.S_arxiv_2005_13650

/-!
At high prevalence every additional split is nonbeneficial. At lower
prevalence, local replacements reduce optimal schedules to the four families
in Armendáriz et al. The comparison with binary-start schedules uses exact
rational interval certificates and a rescaling identity that propagates the
positive cost margin to arbitrarily small prevalence. Two polynomial roots
then give the transition points between the remaining schedule families.
-/

namespace OMA.S_arxiv_2005_13650

def tripleProbability (p : ℝ) : ℝ := 1 - (1 - p) ^ 3

theorem cost_scale_three (p : ℝ) (size : ℕ) (strategy : List ℕ) :
    costFrom p (3 * size) strategy =
      costFrom (tripleProbability p) size strategy / 3 := by
  induction strategy generalizing size with
  | nil =>
      simp only [costFrom, Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_comm (3 : ℝ), div_mul_eq_div_div]
  | cons r rest ih =>
      rw [costFrom, costFrom, mul_assoc, ih]
      have hpow : (1 - tripleProbability p) ^ (size * r) =
          (1 - p) ^ (3 * (size * r)) := by
        simp [tripleProbability, pow_mul]
      rw [hpow, ← mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
      ring

theorem cost_insert_three_gap (p : ℝ) (binaryTail ternaryTail : List ℕ) :
    costFrom p 1 (2 :: 3 :: binaryTail) - costFrom p 1 (3 :: 3 :: ternaryTail) =
      (costFrom (tripleProbability p) 1 (2 :: binaryTail) -
        costFrom (tripleProbability p) 1 (3 :: ternaryTail)) / 3 +
      ((1 - p) ^ 3 - (1 - p) ^ 2 + (1 - (1 - p) ^ 6) / 6) := by
  have h₂ := cost_scale_three p 2 binaryTail
  have h₃ := cost_scale_three p 3 ternaryTail
  norm_num at h₂ h₃
  simp only [costFrom, Nat.one_mul, Nat.reduceMul, Nat.cast_ofNat,
    h₂, h₃, tripleProbability, sub_sub_cancel]
  ring

theorem cost_insert_three_penalty (q : ℝ) (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    -(1 - q) ^ 2 / 2 ≤ q ^ 3 - q ^ 2 + (1 - q ^ 6) / 6 := by
  have h₂ : q ^ 2 ≤ q := by nlinarith [mul_nonneg hq (sub_nonneg.mpr hq₁)]
  have h₃ : q ^ 3 ≤ q := by
    calc
      q ^ 3 ≤ q ^ 2 := by nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq₁)]
      _ ≤ q := h₂
  have h₄ : q ^ 4 ≤ q := by
    calc
      q ^ 4 ≤ q ^ 3 := by
        nlinarith [mul_nonneg (pow_nonneg hq 3) (sub_nonneg.mpr hq₁)]
      _ ≤ q := h₃
  have hfactor : 0 ≤ 4 + 2 * q - 3 * q ^ 2 - 2 * q ^ 3 - q ^ 4 := by
    linarith
  have hmul := mul_nonneg (sq_nonneg (1 - q)) hfactor
  nlinarith only [hmul]

/-- A cost advantage of at least the squared probability persists when
an intermediate ternary layer is inserted into both designs. -/
theorem cost_gap_of_triple_probability (p : ℝ) (hp : 0 ≤ p) (hp₄ : p ≤ 1 / 4)
    (binaryTail ternaryTail : List ℕ)
    (hgap : (tripleProbability p) ^ 2 ≤
      costFrom (tripleProbability p) 1 (2 :: binaryTail) -
      costFrom (tripleProbability p) 1 (3 :: ternaryTail)) :
    p ^ 2 ≤
      costFrom p 1 (2 :: 3 :: binaryTail) - costFrom p 1 (3 :: 3 :: ternaryTail) := by
  rw [cost_insert_three_gap]
  have hpenalty := cost_insert_three_penalty (1 - p) (by linarith) (by linarith)
  have hscale : 9 * p / 4 ≤ tripleProbability p := by
    unfold tripleProbability
    nlinarith [mul_nonneg hp (show 0 ≤ 1 / 4 - p by linarith),
      pow_nonneg hp 3]
  have hsquare : (9 * p / 4) ^ 2 ≤ (tripleProbability p) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hscale 2
  nlinarith

inductive CandidateTail : List ℕ → Prop
  | single : CandidateTail []
  | four : CandidateTail [4]
  | layer {tail : List ℕ} : CandidateTail tail → CandidateTail (3 :: tail)

/-- To rule out the binary-start families with a positive margin at every
small prevalence, it suffices to certify one fixed interval and the two
short terminal strategies. -/
theorem cost_binary_start_reduction (δ : ℝ) (hδ' : δ ≤ 1 / 12)
    (hband : ∀ p : ℝ, δ ≤ p → p ≤ 3 * δ → ∀ b : List ℕ, CandidateTail b →
      ∃ t : List ℕ, CandidateTail t ∧
        p ^ 2 ≤ costFrom p 1 (2 :: b) - costFrom p 1 (3 :: t))
    (hsingle : ∀ p : ℝ, 0 ≤ p → p < δ →
      ∃ t : List ℕ, CandidateTail t ∧
        p ^ 2 ≤ costFrom p 1 [2] - costFrom p 1 (3 :: t))
    (hfour : ∀ p : ℝ, 0 ≤ p → p < δ →
      ∃ t : List ℕ, CandidateTail t ∧
        p ^ 2 ≤ costFrom p 1 [2, 4] - costFrom p 1 (3 :: t))
    (b : List ℕ) (hb : CandidateTail b) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 3 * δ) :
    ∃ t : List ℕ, CandidateTail t ∧
      p ^ 2 ≤ costFrom p 1 (2 :: b) - costFrom p 1 (3 :: t) := by
  induction hb generalizing p with
  | single =>
      by_cases h : δ ≤ p
      · exact hband p h hp' [] .single
      · exact hsingle p hp (lt_of_not_ge h)
  | four =>
      by_cases h : δ ≤ p
      · exact hband p h hp' [4] .four
      · exact hfour p hp (lt_of_not_ge h)
  | @layer b hb ih =>
      by_cases h : δ ≤ p
      · exact hband p h hp' (3 :: b) (.layer hb)
      · have hscale : 0 ≤ tripleProbability p := by
          unfold tripleProbability
          have hq : 0 ≤ 1 - p := by linarith
          have hq' : 1 - p ≤ 1 := by linarith
          exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hq hq' 3)
        have hscale' : tripleProbability p ≤ 3 * δ := by
          have hn := mul_nonneg (sq_nonneg p) (show 0 ≤ 3 - p by linarith)
          unfold tripleProbability
          nlinarith
        obtain ⟨t, ht, hgap⟩ := ih (tripleProbability p) hscale hscale'
        exact ⟨3 :: t, .layer ht,
          cost_gap_of_triple_probability p hp (by linarith) b t hgap⟩

private theorem small_probability_three_layers (p : ℝ) (hp : 0 ≤ p)
    (hp' : p < 1 / 1000) :
    p ^ 2 + costFrom p 1 [3, 3, 3] ≤ 1 / 8 := by
  have hq : -1 ≤ 1 - p := by linarith
  have hbound (n : ℕ) : 1 - (1 - p) ^ n ≤ n * p := by
    have h := one_add_mul_sub_le_pow hq n
    linarith
  have h₃ := hbound 3
  have h₉ := hbound 9
  have h₂₇ := hbound 27
  have hsquare : p ^ 2 ≤ p := by
    nlinarith [mul_nonneg hp (show 0 ≤ 1 - p by linarith)]
  norm_num [costFrom] at h₃ h₉ h₂₇ ⊢
  linarith

theorem cost_binary_start_small
    (hband : ∀ p : ℝ, 1 / 1000 ≤ p → p ≤ 3 * (1 / 1000) →
      ∀ b : List ℕ, CandidateTail b →
        ∃ t : List ℕ, CandidateTail t ∧
          p ^ 2 ≤ costFrom p 1 (2 :: b) - costFrom p 1 (3 :: t))
    (b : List ℕ) (hb : CandidateTail b) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 3 / 1000) :
    ∃ t : List ℕ, CandidateTail t ∧
      p ^ 2 ≤ costFrom p 1 (2 :: b) - costFrom p 1 (3 :: t) := by
  refine cost_binary_start_reduction (1 / 1000) (by norm_num) hband ?_ ?_ b hb p hp
    (by linarith)
  · intro p hp hp'
    have h := small_probability_three_layers p hp hp'
    have h₂ : (1 - p) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (show 0 ≤ 1 - p by linarith)
        (show 1 - p ≤ 1 by linarith) 2
    refine ⟨[3, 3], .layer (.layer .single), ?_⟩
    have hlower : (1 : ℝ) / 8 ≤ costFrom p 1 [2] := by
      norm_num [costFrom]
      linarith
    linarith only [h, hlower]
  · intro p hp hp'
    have h := small_probability_three_layers p hp hp'
    have hpow (n : ℕ) : (1 - p) ^ n ≤ 1 := by
      simpa using pow_le_pow_left₀ (show 0 ≤ 1 - p by linarith)
        (show 1 - p ≤ 1 by linarith) n
    refine ⟨[3, 3], .layer (.layer .single), ?_⟩
    have hlower : (1 : ℝ) / 8 ≤ costFrom p 1 [2, 4] := by
      norm_num [costFrom]
      linarith [hpow 2, hpow 8]
    linarith only [h, hlower]

private def costCalc {R : Type*} [Field R] (p : R) (size : ℕ) : List ℕ → R
  | [] => 1 / (size : R)
  | r :: rest => (1 - (1 - p) ^ (size * r)) / (size : R) +
      costCalc p (size * r) rest

private def slopeCalc {R : Type*} [Field R] (p : R) (size : ℕ) : List ℕ → R
  | [] => 0
  | r :: rest => (r : R) * (1 - p) ^ (size * r - 1) +
      slopeCalc p (size * r) rest

private theorem costCalc_real (p : ℝ) (size : ℕ) (s : List ℕ) :
    costCalc p size s = costFrom p size s := by
  induction s generalizing size with
  | nil => rfl
  | cons r rest ih => rw [costCalc, costFrom, ih]

private theorem costCalc_cast (p : ℚ) (size : ℕ) (s : List ℕ) :
    ((costCalc p size s : ℚ) : ℝ) = costCalc (p : ℝ) size s := by
  induction s generalizing size with
  | nil => simp [costCalc]
  | cons r rest ih => simp [costCalc, ← ih]

private theorem slopeCalc_cast (p : ℚ) (size : ℕ) (s : List ℕ) :
    ((slopeCalc p size s : ℚ) : ℝ) = slopeCalc (p : ℝ) size s := by
  induction s generalizing size with
  | nil => simp [slopeCalc]
  | cons r rest ih => simp [slopeCalc, ← ih]

private theorem hasDeriv_costCalc (p : ℝ) (size : ℕ) (s : List ℕ) (hsize : 0 < size)
    (hs : ∀ r ∈ s, 0 < r) :
    HasDerivAt (fun x : ℝ => costCalc x size s) (slopeCalc p size s) p := by
  induction s generalizing size with
  | nil => simpa only [costCalc, slopeCalc] using hasDerivAt_const p (1 / (size : ℝ))
  | cons r rest ih =>
      have hr : 0 < r := hs r (by simp)
      have hrest : ∀ x ∈ rest, 0 < x := fun x hx => hs x (List.mem_cons_of_mem _ hx)
      have hc : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
        exact HasDerivAt.const_sub 1 (hasDerivAt_id p)
      have hd := (HasDerivAt.const_sub 1 (hc.pow (size * r))).div_const
        (size : ℝ)
      have hd' := hd.add (ih (size * r) (Nat.mul_pos hsize hr) hrest)
      have hsize' : (size : ℝ) ≠ 0 := by exact_mod_cast hsize.ne'
      have hder : ((size : ℝ) * r * (1 - p) ^ (size * r - 1)) / size =
          (r : ℝ) * (1 - p) ^ (size * r - 1) := by
        field_simp
      simpa only [costCalc, slopeCalc, Pi.add_def, Pi.sub_def, Pi.pow_apply,
        zero_sub, mul_neg, mul_one, neg_neg, Nat.cast_mul, hder] using hd'

private theorem slopeCalc_antitone (l u : ℝ) (hlu : l ≤ u) (hu : u ≤ 1)
    (size : ℕ) (s : List ℕ) :
    slopeCalc u size s ≤ slopeCalc l size s := by
  induction s generalizing size with
  | nil => simp [slopeCalc]
  | cons r rest ih =>
      rw [slopeCalc, slopeCalc]
      apply add_le_add _ (ih (size * r))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) _) (Nat.cast_nonneg r)

private def cellPass (z l u : ℚ) (b t : List ℕ) : Bool :=
  decide (0 ≤ costCalc l 1 b - costCalc l 1 t - z * l ^ 2 +
    min 0 (slopeCalc u 1 b - slopeCalc l 1 t - (2 * z) * u) * (u - l))

private theorem cost_gap_cell (z l u : ℚ) (hz : 0 ≤ z) (b t : List ℕ)
    (hb : ∀ r ∈ b, 0 < r) (ht : ∀ r ∈ t, 0 < r)
    (hpass : cellPass z l u b t = true)
    (p : ℝ) (hl : (l : ℝ) ≤ p) (hu : p ≤ (u : ℝ)) (hu₁ : (u : ℝ) ≤ 1) :
    (z : ℝ) * p ^ 2 ≤ costFrom p 1 b - costFrom p 1 t := by
  let m : ℝ :=
    min 0 (slopeCalc (u : ℝ) 1 b - slopeCalc (l : ℝ) 1 t - (2 * (z : ℝ)) * (u : ℝ))
  let f := fun x : ℝ => costCalc x 1 b - costCalc x 1 t - (z : ℝ) * x ^ 2
  have hf (x : ℝ) :
      HasDerivAt f (slopeCalc x 1 b - slopeCalc x 1 t - (2 * (z : ℝ)) * x) x := by
    have hpoly : HasDerivAt (fun y : ℝ => (z : ℝ) * y ^ 2) ((2 * (z : ℝ)) * x) x := by
      simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one,
        mul_one, ← mul_assoc, mul_comm (z : ℝ) 2] using
        ((hasDerivAt_id x).pow 2).const_mul (z : ℝ)
    have h := ((hasDeriv_costCalc x 1 b Nat.one_pos hb).sub
      (hasDeriv_costCalc x 1 t Nat.one_pos ht)).sub hpoly
    have hf' : f = (((fun y => costCalc y 1 b) - (fun y => costCalc y 1 t)) -
        (fun y : ℝ => (z : ℝ) * y ^ 2)) := by
      funext y
      simp [f, Pi.sub_def]
    rw [hf']
    exact h
  have hderiv (x : ℝ) (hx : x ∈ interior (Set.Icc (l : ℝ) (u : ℝ))) :
      m ≤ deriv f x := by
    have hr := interior_subset hx
    rw [(hf x).deriv]
    apply (min_le_right _ _).trans
    have hb' := slopeCalc_antitone x u hr.2 hu₁ 1 b
    have ht' := slopeCalc_antitone l x hr.1 (hr.2.trans hu₁) 1 t
    have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast hz
    linarith [mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ 2 * (z : ℝ) by positivity)]
  have hdiff : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hstep := (convex_Icc (l : ℝ) (u : ℝ)).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuous.continuousOn hdiff.differentiableOn hderiv
    l ⟨le_rfl, hl.trans hu⟩ p ⟨hl, hu⟩ hl
  have hmul : m * ((u : ℝ) - l) ≤ m * (p - l) :=
    mul_le_mul_of_nonpos_left (by linarith) (min_le_left _ _)
  have hpass' := of_decide_eq_true hpass
  have hbase : 0 ≤ f l + m * ((u : ℝ) - l) := by
    dsimp [f, m]
    rw [← costCalc_cast, ← costCalc_cast, ← slopeCalc_cast, ← slopeCalc_cast]
    exact_mod_cast hpass'
  rw [← costCalc_real, ← costCalc_real]
  dsimp [f] at hstep hbase
  linarith only [hstep, hbase, hmul]

private def binaryCases : List (List ℕ) :=
  (List.range 6).map (fun k => 2 :: List.replicate k 3) ++
  (List.range 5).map (fun k => 2 :: (List.replicate k 3 ++ [4]))

private def ternaryCases : List (List ℕ) :=
  [[3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 4]]

private theorem binaryCases_pos (b : List ℕ) (hb : b ∈ binaryCases) :
    ∀ r ∈ b, 0 < r := by
  intro r hr
  simp only [binaryCases, List.mem_append, List.mem_map, List.mem_range] at hb
  rcases hb with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · decide
    · simp [List.eq_of_mem_replicate hr]
  · rcases List.mem_cons.mp hr with rfl | hr
    · decide
    · rcases List.mem_append.mp hr with hr | hr
      · simp [List.eq_of_mem_replicate hr]
      · simp [List.mem_singleton.mp hr]

private def cellPoint (i : ℕ) : ℚ := ((32 + i : ℕ) : ℚ) / 32000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem bandPass :
    (List.range 65).all (fun i => binaryCases.all (fun b =>
      ternaryCases.any (fun t => cellPass 1 (cellPoint i) (cellPoint (i + 1)) b t))) = true := by
  decide +kernel

private theorem cost_binary_cases_band (p : ℝ) (hp : 1 / 1000 ≤ p)
    (hp' : p ≤ 3 / 1000) (b : List ℕ) (hb : b ∈ binaryCases) :
    ∃ t : List ℕ, t ∈ ternaryCases ∧
      p ^ 2 ≤ costFrom p 1 b - costFrom p 1 t := by
  let u := 32000 * p - 32
  have hu₀ : 0 ≤ u := by dsimp [u]; linarith
  have hu₁ : u ≤ 64 := by dsimp [u]; linarith
  let i := ⌊u⌋₊
  have hi₀ : (i : ℝ) ≤ u := Nat.floor_le hu₀
  have hi₁ : u < (i : ℝ) + 1 := Nat.lt_floor_add_one u
  have hi₂ : i < 65 := by exact_mod_cast (show (i : ℝ) < 65 by linarith)
  have himem : i ∈ List.range 65 := List.mem_range.mpr hi₂
  have hi := List.all_eq_true.mp bandPass i himem
  obtain ⟨t, ht, hpass⟩ := List.any_eq_true.mp (List.all_eq_true.mp hi b hb)
  have htpos : ∀ r ∈ t, 0 < r := by
    have ht' : t = [3, 3, 3, 3, 3] ∨ t = [3, 3, 3, 3, 3, 3] ∨
        t = [3, 3, 3, 3, 4] := by simpa [ternaryCases] using ht
    rcases ht' with rfl | rfl | rfl <;> decide
  have hl : (cellPoint i : ℝ) ≤ p := by simp [cellPoint]; dsimp [u] at hi₀; linarith
  have hu : p ≤ (cellPoint (i + 1) : ℝ) := by simp [cellPoint]; dsimp [u] at hi₁; linarith
  have hu' : (cellPoint (i + 1) : ℝ) ≤ 1 := by simp [cellPoint]; linarith
  refine ⟨t, ht, ?_⟩
  simpa only [Rat.cast_one, one_mul] using
    cost_gap_cell 1 _ _ (by norm_num) b t (binaryCases_pos b hb) htpos hpass p hl hu hu'

private theorem cost_append (p : ℝ) (size : ℕ) (a b : List ℕ) :
    costFrom p size (a ++ b) =
      costFrom p size a + (costFrom p (size * a.prod) b - 1 / ((size * a.prod : ℕ) : ℝ)) := by
  induction a generalizing size with
  | nil => simp only [List.nil_append, List.prod_nil, Nat.mul_one, costFrom]; ring
  | cons r rest ih =>
      simp only [List.cons_append, costFrom, List.prod_cons, ih, Nat.mul_assoc]
      ring

private theorem cost_long_suffix (p : ℝ) (hp : 1 / 1000 ≤ p) (hp' : p ≤ 1)
    (size : ℕ) (hsize : 486 ≤ size) (ls : List ℕ) (hls : ∀ r ∈ ls, r = 3 ∨ r = 4) :
    1 / (size : ℝ) ≤ costFrom p size ls := by
  induction ls generalizing size with
  | nil => rfl
  | cons r rest ih =>
      have hr := hls r (by simp)
      have hpos : 0 < r := by rcases hr with rfl | rfl <;> decide
      have hl : 486 ≤ size * r := by nlinarith
      have hrest : ∀ s ∈ rest, s = 3 ∨ s = 4 :=
        fun s hs => hls s (List.mem_cons_of_mem _ hs)
      have hq₀ : 0 ≤ 1 - p := by linarith
      have hq₁ : 1 - p ≤ 1 := by linarith
      have hd : (1 - p) ^ (size * r) ≤ 1 / (r : ℝ) := by
        calc
          (1 - p) ^ (size * r) ≤ (1 - p) ^ (486 * r) :=
            pow_le_pow_of_le_one hq₀ hq₁ (Nat.mul_le_mul_right _ hsize)
          _ ≤ (999 / 1000 : ℝ) ^ (486 * r) := pow_le_pow_left₀ hq₀ (by linarith) _
          _ ≤ 1 / (r : ℝ) := by
            rcases hr with rfl | rfl
            · change (999 / 1000 : ℝ) ^ 1458 ≤ 1 / 3
              simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
                (Rat.cast_le (K := ℝ)).2
                  (show (999 / 1000 : ℚ) ^ 1458 ≤ 1 / 3 by decide +kernel)
            · change (999 / 1000 : ℝ) ^ 1944 ≤ 1 / 4
              simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
                (Rat.cast_le (K := ℝ)).2
                  (show (999 / 1000 : ℚ) ^ 1944 ≤ 1 / 4 by decide +kernel)
      have hsum : 1 ≤ (1 - (1 - p) ^ (size * r)) + 1 / (r : ℝ) := by linarith
      have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) size)
      rw [add_div, ← div_mul_eq_div_div_swap, ← Nat.cast_mul] at hdiv
      rw [costFrom]
      exact hdiv.trans (add_le_add_right (ih (size * r) hl hrest) _)

private theorem binaryStart_shape (b : List ℕ) (hb : CandidateTail b) :
    ∃ k : ℕ, b = List.replicate k 3 ∨ b = List.replicate k 3 ++ [4] := by
  induction hb with
  | single => exact ⟨0, Or.inl rfl⟩
  | four => exact ⟨0, Or.inr rfl⟩
  | layer _ ih =>
      obtain ⟨k, hk | hk⟩ := ih
      · exact ⟨k + 1, Or.inl (by rw [hk, List.replicate_succ])⟩
      · exact ⟨k + 1, Or.inr (by rw [hk, List.replicate_succ, List.cons_append])⟩

private theorem cost_binary_truncate (p : ℝ) (hp : 1 / 1000 ≤ p) (hp' : p ≤ 1)
    (b : List ℕ) (hb : CandidateTail b) :
    ∃ a : List ℕ, a ∈ binaryCases ∧ costFrom p 1 a ≤ costFrom p 1 (2 :: b) := by
  let a := 2 :: List.replicate 5 3
  have ha : a ∈ binaryCases := by decide
  have hprod : a.prod = 486 := by decide
  have hlong (suffix : List ℕ) (hs : ∀ r ∈ suffix, r = 3 ∨ r = 4) :
      costFrom p 1 a ≤ costFrom p 1 (a ++ suffix) := by
    rw [cost_append, Nat.one_mul, hprod]
    linarith only [cost_long_suffix p hp hp' 486 le_rfl suffix hs]
  obtain ⟨k, hk | hk⟩ := binaryStart_shape b hb
  · by_cases h : k < 6
    · exact ⟨2 :: b, by
        rw [hk]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩),
        le_rfl⟩
    · have hk' : k = 5 + (k - 5) := by omega
      have hshape : 2 :: b = a ++ List.replicate (k - 5) 3 := by
        change 2 :: b = (2 :: List.replicate 5 3) ++ List.replicate (k - 5) 3
        rw [hk, List.cons_append, ← List.replicate_add, ← hk']
      rw [hshape]
      exact ⟨a, ha, hlong _ (fun _ hr => Or.inl (List.eq_of_mem_replicate hr))⟩
  · by_cases h : k < 5
    · exact ⟨2 :: b, by
        rw [hk]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩),
        le_rfl⟩
    · have hk' : k = 5 + (k - 5) := by omega
      have hshape : 2 :: b = a ++ (List.replicate (k - 5) 3 ++ [4]) := by
        change 2 :: b = (2 :: List.replicate 5 3) ++ (List.replicate (k - 5) 3 ++ [4])
        rw [hk, List.cons_append, ← List.append_assoc, ← List.replicate_add, ← hk']
      rw [hshape]
      refine ⟨a, ha, hlong _ ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl (List.eq_of_mem_replicate hr)
      · exact Or.inr (List.mem_singleton.mp hr)

theorem cost_binary_start_dominated_small
    (b : List ℕ) (hb : CandidateTail b) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 3 / 1000) :
    ∃ t : List ℕ, CandidateTail t ∧
      p ^ 2 ≤ costFrom p 1 (2 :: b) - costFrom p 1 (3 :: t) := by
  refine cost_binary_start_small ?_ b hb p hp hp'
  intro q hq hq' s hs
  obtain ⟨a, ha, hcost⟩ := cost_binary_truncate q hq (by linarith) s hs
  obtain ⟨t, ht, hgap⟩ := cost_binary_cases_band q hq (by linarith) a ha
  have hdom (x : List ℕ) (he : t = 3 :: x) (hx : CandidateTail x) :
      ∃ t : List ℕ, CandidateTail t ∧
        q ^ 2 ≤ costFrom q 1 (2 :: s) - costFrom q 1 (3 :: t) := by
    refine ⟨x, hx, ?_⟩
    rw [he] at hgap
    linarith only [hgap, hcost]
  have ht' : t = [3, 3, 3, 3, 3] ∨ t = [3, 3, 3, 3, 3, 3] ∨
      t = [3, 3, 3, 3, 4] := by simpa [ternaryCases] using ht
  rcases ht' with ht | ht | ht
  · exact hdom _ ht (by repeat first | apply CandidateTail.single | apply CandidateTail.four | apply CandidateTail.layer)
  · exact hdom _ ht (by repeat first | apply CandidateTail.single | apply CandidateTail.four | apply CandidateTail.layer)
  · exact hdom _ ht (by repeat first | apply CandidateTail.single | apply CandidateTail.four | apply CandidateTail.layer)

def Preferred (s : List ℕ) : Prop :=
  s = [4] ∨ ∃ t, CandidateTail t ∧ s = 3 :: t

private theorem candidateTail_bounds (t : List ℕ) (ht : CandidateTail t) :
    ∀ r ∈ t, 2 ≤ r := by
  induction ht with
  | single => simp
  | four => simp
  | layer _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · decide
    · exact ih r hr

private theorem preferred_bounds (t : List ℕ) (ht : Preferred t) : ∀ r ∈ t, 2 ≤ r := by
  intro r hr
  rcases ht with rfl | ⟨tail, htail, rfl⟩
  · simp [List.mem_singleton.mp hr]
  · rcases List.mem_cons.mp hr with rfl | hr
    · decide
    · exact candidateTail_bounds tail htail r hr

private theorem candidateTail_replicate (k : ℕ) :
    CandidateTail (List.replicate k 3) ∧ CandidateTail (List.replicate k 3 ++ [4]) := by
  induction k with
  | zero => exact ⟨.single, .four⟩
  | succ k ih =>
    simpa only [List.replicate_succ, List.cons_append] using
      And.intro (CandidateTail.layer ih.1) (CandidateTail.layer ih.2)

private def highTernaryCases : List (List ℕ) :=
  (List.range 6).map (fun k => 3 :: List.replicate k 3) ++
  (List.range 5).map (fun k => List.replicate k 3 ++ [4])

private theorem highTernaryCases_preferred (t : List ℕ) (ht : t ∈ highTernaryCases) :
    Preferred t := by
  simp only [highTernaryCases, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
  · exact Or.inr ⟨_, (candidateTail_replicate k).1, rfl⟩
  · cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨_, (candidateTail_replicate k).2, by
        rw [List.replicate_succ, List.cons_append]⟩

private def highPoint (i : ℕ) : ℚ := (i : ℚ) / 100000

private def highEndpoints : List ℕ :=
  [353, 392, 419, 436, 575, 812, 996, 1135, 1236, 1304, 1754,
   2483, 3049, 3482, 3806, 5341, 7692, 9541, 11044, 17848, 26148, 31000]

private def highChecks (start : ℕ) : List ℕ → Bool
  | [] => true
  | stop :: rest =>
      decide (stop ≤ 100000) &&
      binaryCases.all (fun b => highTernaryCases.any (fun t =>
        cellPass (1 / 100) (highPoint start) (highPoint stop) b t)) &&
      highChecks stop rest

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem highChecks_pass : highChecks 300 highEndpoints = true := by
  decide +kernel

private theorem highChecks_cover (start : ℕ) (endpoints : List ℕ)
    (hcert : highChecks start endpoints = true)
    (p : ℝ) (hp : (highPoint start : ℝ) ≤ p)
    (hp' : p < (highPoint (endpoints.foldl (fun _ next => next) start) : ℝ))
    (b : List ℕ) (hb : b ∈ binaryCases) :
    ∃ t : List ℕ, Preferred t ∧ (1 / 100 : ℝ) * p ^ 2 ≤
      costFrom p 1 b - costFrom p 1 t := by
  induction endpoints generalizing start with
  | nil =>
    exact False.elim (not_lt_of_ge hp hp')
  | cons stop rest ih =>
    simp only [highChecks, Bool.and_eq_true] at hcert
    by_cases h : p ≤ (highPoint stop : ℝ)
    · have hstop := of_decide_eq_true hcert.1.1
      have hstop' : (stop : ℝ) ≤ 100000 := by exact_mod_cast hstop
      have hstop'' : (highPoint stop : ℝ) ≤ 1 := by simp [highPoint]; linarith
      obtain ⟨t, ht, hpass⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcert.1.2 b hb)
      have ht' := highTernaryCases_preferred t ht
      refine ⟨t, ht', ?_⟩
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        cost_gap_cell (1 / 100) _ _ (by norm_num) b t (binaryCases_pos b hb)
          (fun r hr => by have := preferred_bounds t ht' r hr; omega)
          hpass p hp h hstop''
    · exact ih stop hcert.2 (le_of_lt (lt_of_not_ge h)) hp'

/-- Throughout the range where pooling can be optimal, every binary-start
candidate from the four-family classification is beaten by a preferred schedule. -/
theorem cost_binary_start_dominated (b : List ℕ) (hb : CandidateTail b)
    (p : ℝ) (hp : 0 < p) (hp' : p < 31 / 100) :
    ∃ t : List ℕ, Preferred t ∧ costFrom p 1 t < costFrom p 1 (2 :: b) := by
  by_cases h : p ≤ 3 / 1000
  · obtain ⟨t, ht, hgap⟩ := cost_binary_start_dominated_small b hb p hp.le h
    exact ⟨3 :: t, Or.inr ⟨t, ht, rfl⟩, by nlinarith only [hgap, pow_pos hp 2]⟩
  · have hp₀ : (highPoint 300 : ℝ) ≤ p := by
      simpa [highPoint] using (show (300 : ℝ) / 100000 ≤ p by linarith)
    have hp₁ : p < (highPoint (highEndpoints.foldl (fun _ next => next) 300) : ℝ) := by
      norm_num [highEndpoints, highPoint]
      linarith
    obtain ⟨a, ha, hcost⟩ := cost_binary_truncate p (by linarith) (by linarith) b hb
    obtain ⟨t, ht, hgap⟩ := highChecks_cover 300 highEndpoints highChecks_pass p hp₀ hp₁ a ha
    exact ⟨t, ht, by nlinarith only [hgap, hcost, pow_pos hp 2]⟩

private theorem threshold_complement_cube :
    ((3 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = 1 / 3 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num [Real.rpow_neg_one, one_div]

theorem threshold_lt_31_percent : threshold < 31 / 100 := by
  have hr : 0 ≤ (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have hq : (69 / 100 : ℝ) < (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    apply lt_of_pow_lt_pow_left₀ 3 hr
    rw [threshold_complement_cube]
    norm_num
  unfold threshold
  linarith

private theorem pow_le_reciprocal_of_cube (q : ℝ) (hq : 0 ≤ q) (hq₃ : q ^ 3 ≤ 1 / 3)
    (n : ℕ) (hn : 2 ≤ n) : q ^ n ≤ 1 / (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 4
    · interval_cases n
      · change q ^ 2 ≤ 1 / 2
        apply (pow_le_pow_iff_left₀ (pow_nonneg hq 2) (by norm_num) (by decide : 3 ≠ 0)).mp
        rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul]
        exact (pow_le_pow_left₀ (pow_nonneg hq 3) hq₃ 2).trans (by norm_num)
      · simpa using hq₃
      · change q ^ 4 ≤ 1 / 4
        apply (pow_le_pow_iff_left₀ (pow_nonneg hq 4) (by norm_num) (by decide : 3 ≠ 0)).mp
        rw [← pow_mul, show 4 * 3 = 3 * 4 by decide, pow_mul]
        exact (pow_le_pow_left₀ (pow_nonneg hq 3) hq₃ 4).trans (by norm_num)
    · let m := n - 3
      have hm : 2 ≤ m := by dsimp [m]; omega
      have hm' : (m : ℝ) + 3 = n := by
        exact_mod_cast (show m + 3 = n by dsimp [m]; omega)
      have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hind := ih m (by dsimp [m]; omega) hm
      calc
        q ^ n = q ^ m * q ^ 3 := by
          rw [← pow_add, show m + 3 = n by dsimp [m]; omega]
        _ ≤ (1 / (m : ℝ)) * (1 / 3) :=
          mul_le_mul hind hq₃ (pow_nonneg hq 3) (by positivity)
        _ = 1 / ((m : ℝ) * 3) := by ring
        _ ≤ 1 / (n : ℝ) := by
          have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          exact one_div_le_one_div_of_le hn₀ (by linarith)

private theorem no_pool_cost_le (p : ℝ) (hp : 0 ≤ 1 - p) (hp' : 1 - p ≤ 1)
    (h_cube : (1 - p) ^ 3 ≤ 1 / 3)
    (size : ℕ) (hsize : 1 ≤ size) (s : List ℕ) (hs : ∀ r ∈ s, 2 ≤ r) :
    1 / (size : ℝ) ≤ costFrom p size s := by
  induction s generalizing size with
  | nil => rfl
  | cons r rest ih =>
    have hr := hs r (by simp)
    have hrest : ∀ j ∈ rest, 2 ≤ j := fun j hj => hs j (List.mem_cons_of_mem _ hj)
    have hpow : (1 - p) ^ (size * r) ≤ 1 / (r : ℝ) := calc
      _ ≤ (1 - p) ^ r := pow_le_pow_of_le_one hp hp' (by
        simpa using Nat.mul_le_mul_right r hsize)
      _ ≤ _ := pow_le_reciprocal_of_cube _ hp h_cube r hr
    have hsum : 1 ≤ (1 - (1 - p) ^ (size * r)) + 1 / (r : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) size)
    rw [add_div, ← div_mul_eq_div_div_swap, ← Nat.cast_mul] at hdiv
    rw [costFrom]
    have hsize' : 1 ≤ size * r := by nlinarith
    exact hdiv.trans (add_le_add_right (ih (size * r) hsize' hrest) _)

theorem no_pool_optimal : ∀ p : ℝ, threshold ≤ p → p ≤ 1 → Optimal p [] := by
  intro p hl hu
  have hq : 1 - p ≤ (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    dsimp [threshold] at hl
    linarith
  have hq₀ : 0 ≤ 1 - p := by linarith
  have hcube := pow_le_pow_left₀ hq₀ hq 3
  rw [threshold_complement_cube] at hcube
  have hq₁ : 1 - p ≤ 1 :=
    (pow_le_pow_iff_left₀ hq₀ zero_le_one (by decide : 3 ≠ 0)).mp (by
      rw [one_pow]; linarith)
  refine ⟨by simp, ?_⟩
  exact fun s hs => no_pool_cost_le p hq₀ hq₁ hcube 1 le_rfl s hs

private theorem eventual_power_bound (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → (m : ℝ) * (1 - p) ^ m ≤ 1 := by
  have hlimit : Filter.Tendsto (fun m : ℕ => (m : ℝ) * Real.exp (-p * m))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.rpow_one, neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 p hp).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1
    (hlimit.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  refine ⟨n, fun m hm => ?_⟩
  have hbase : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hp') hbase m
  rw [← Real.exp_nat_mul, mul_comm (m : ℝ)] at hpow
  exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg m)).trans (hn m hm).le

private theorem oversized_step_bound (p : ℝ) (size r : ℕ)
    (hsize : 1 ≤ size) (hr : 2 ≤ r)
    (hpower : ((size * r : ℕ) : ℝ) * (1 - p) ^ (size * r) ≤ 1) :
    1 / (size : ℝ) ≤ (1 - (1 - p) ^ (size * r)) / (size : ℝ) +
      1 / ((size * r : ℕ) : ℝ) := by
  have hsize' : (1 : ℝ) ≤ size := by exact_mod_cast hsize
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hprod : (0 : ℝ) < ((size * r : ℕ) : ℝ) := by push_cast; positivity
  have hbound : (1 - p) ^ (size * r) ≤ 1 / (r : ℝ) := calc
    _ ≤ 1 / ((size * r : ℕ) : ℝ) := by
      apply (le_div_iff₀ hprod).2
      simpa only [mul_comm] using hpower
    _ ≤ _ := one_div_le_one_div_of_le hr' (by
      push_cast
      exact le_mul_of_one_le_left hr'.le hsize')
  have hsum : 1 ≤ (1 - (1 - p) ^ (size * r)) + 1 / (r : ℝ) := by linarith
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) size)
  rwa [add_div, ← div_mul_eq_div_div_swap, ← Nat.cast_mul] at hdiv

private theorem oversized_suffix (p : ℝ) (n : ℕ)
    (hpower : ∀ m : ℕ, n ≤ m → (m : ℝ) * (1 - p) ^ m ≤ 1)
    (size : ℕ) (hsize : 1 ≤ size) (s : List ℕ) (hs : ∀ r ∈ s, 2 ≤ r)
    (hfirst : ∀ r, s.head? = some r → n ≤ size * r) :
    1 / (size : ℝ) ≤ costFrom p size s := by
  induction s generalizing size with
  | nil => rfl
  | cons r rest ih =>
    have hr := hs r (by simp)
    have hn := hfirst r rfl
    have hrest : ∀ t ∈ rest, 2 ≤ t := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    have hsize' : 1 ≤ size * r := by nlinarith
    have hfirst' (t : ℕ) (ht : rest.head? = some t) : n ≤ size * r * t := by
      have hmem : t ∈ rest := by
        cases rest with
        | nil => simp at ht
        | cons x xs =>
          change some x = some t at ht
          simp [← Option.some.inj ht]
      have := hrest t hmem
      exact hn.trans (by simpa using Nat.mul_le_mul_left (size * r) (show 1 ≤ t by omega))
    rw [costFrom]
    exact (oversized_step_bound p size r hsize hr (hpower (size * r) hn)).trans
      (add_le_add_right (ih (size * r) hsize' hrest hfirst') _)

private theorem truncate_admissible (p : ℝ) (n : ℕ)
    (hpower : ∀ m : ℕ, n ≤ m → (m : ℝ) * (1 - p) ^ m ≤ 1)
    (size : ℕ) (hsize : 1 ≤ size) (hcap : size ≤ n) (s : List ℕ)
    (hs : ∀ r ∈ s, 2 ≤ r) :
    ∃ t : List ℕ, (∀ r ∈ t, 2 ≤ r) ∧ size * t.prod ≤ n ∧
      costFrom p size t ≤ costFrom p size s := by
  induction s generalizing size with
  | nil => exact ⟨[], by simp, by simpa, le_rfl⟩
  | cons r rest ih =>
    by_cases hc : size * r ≤ n
    · have hr := hs r (by simp)
      have hsize' : 1 ≤ size * r := by nlinarith
      have hrest : ∀ t ∈ rest, 2 ≤ t := fun t ht => hs t (List.mem_cons_of_mem _ ht)
      obtain ⟨t, ht, htcap, hle⟩ := ih (size * r) hsize' hc hrest
      refine ⟨r :: t, ?_, by simpa [Nat.mul_assoc] using htcap, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hr
        · exact ht x hx
      · simpa only [costFrom] using add_le_add_right hle
          ((1 - (1 - p) ^ (size * r)) / (size : ℝ))
    · refine ⟨[], by simp, by simpa, oversized_suffix p n hpower size hsize _ hs ?_⟩
      intro t ht
      have he : r = t := Option.some.inj ht
      subst t
      omega

private theorem length_le_prod_of_valid (s : List ℕ) (hs : ∀ r ∈ s, 2 ≤ r) :
    s.length + 1 ≤ s.prod := by
  induction s with
  | nil => decide
  | cons r rest ih =>
    have hr := hs r (by simp)
    have hrest : ∀ t ∈ rest, 2 ≤ t := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    have hprod := ih hrest
    simp only [List.length_cons, List.prod_cons]
    nlinarith

private theorem finite_capped_strategies (n : ℕ) :
    {s : List ℕ | (∀ r ∈ s, 2 ≤ r) ∧ s.prod ≤ n}.Finite := by
  refine ((List.finite_length_le (Fin (n + 1)) n).image (List.map Fin.val)).subset ?_
  intro s hs
  have hlen : s.length ≤ n := (Nat.le_succ _).trans
    ((length_le_prod_of_valid s hs.1).trans hs.2)
  have hfactor (xs : List ℕ) (hx : ∀ r ∈ xs, 2 ≤ r) {a : ℕ} (ha : a ∈ xs) :
      a ≤ xs.prod := by
    induction xs with
    | nil => simp at ha
    | cons b rest ih =>
      have hb := hx b (by simp)
      have hrest : ∀ r ∈ rest, 2 ≤ r := fun r hr => hx r (List.mem_cons_of_mem _ hr)
      rw [List.prod_cons]
      rcases List.mem_cons.mp ha with rfl | h
      · have hl := length_le_prod_of_valid rest hrest
        nlinarith
      · have hl := ih hrest h
        nlinarith
  let u := s.attach.map fun r => (⟨r.val,
    Nat.lt_succ_of_le ((hfactor s hs.1 r.property).trans hs.2)⟩ : Fin (n + 1))
  refine ⟨u, by simpa [u] using hlen, ?_⟩
  simp [u, List.map_map]

/-- A finite search contains a global minimizer at every positive prevalence. -/
theorem exists_optimal_strategy (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ s : List ℕ, Optimal p s := by
  obtain ⟨n, hn⟩ := eventual_power_bound p hp hp'
  let cap := max n 1
  have hcap : 1 ≤ cap := le_max_right _ _
  let S := {s : List ℕ | (∀ r ∈ s, 2 ≤ r) ∧ s.prod ≤ cap}
  obtain ⟨s, hs, hm⟩ := Set.exists_min_image S (costFrom p 1)
    (finite_capped_strategies cap) ⟨[], by simpa [S]⟩
  refine ⟨s, hs.1, ?_⟩
  intro t ht
  have hc (m : ℕ) (hm : cap ≤ m) := hn m ((le_max_left n 1).trans hm)
  obtain ⟨u, hu, hu', huv⟩ := truncate_admissible p cap hc 1 le_rfl hcap t ht
  exact (hm u ⟨hu, by simpa using hu'⟩).trans huv

private theorem cost_append_single (p : ℝ) (size : ℕ) (s : List ℕ) (r : ℕ) :
    costFrom p size (s ++ [r]) = costFrom p size s +
      (1 / (r : ℝ) - ((1 - p) ^ (size * s.prod)) ^ r) / ((size * s.prod : ℕ) : ℝ) := by
  rw [cost_append]
  simp only [costFrom, Nat.cast_mul, div_mul_eq_div_div_swap, pow_mul]
  ring

private theorem cubic_cost_gap (x : ℝ) (hx : 0 ≤ x) :
    1 / (3 : ℝ) - x ^ 3 < 1 / 2 - x ^ 2 := by
  have h := mul_nonneg (sq_nonneg (x - 2 / 3)) (show 0 ≤ x + 1 / 3 by linarith)
  nlinarith only [h]

theorem last_two_not_optimal (p : ℝ) (hp : p ≤ 1) (s : List ℕ) :
    ¬ Optimal p (s ++ [2]) := by
  intro h
  have hs : ∀ r ∈ s, 2 ≤ r := fun r hr => h.1 r (List.mem_append_left _ hr)
  have hvalid : ∀ r ∈ s ++ [3], 2 ≤ r := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hs r hr
    · simp [List.mem_singleton.mp hr]
  have hm : (0 : ℝ) < s.prod := by
    exact_mod_cast (show 0 < s.prod by have := length_le_prod_of_valid s hs; omega)
  have hlt := div_lt_div_of_pos_right
    (cubic_cost_gap ((1 - p) ^ s.prod) (pow_nonneg (sub_nonneg.mpr hp) _)) hm
  have hle := h.2 (s ++ [3]) hvalid
  rw [cost_append_single, cost_append_single] at hle
  simp only [Nat.one_mul, Nat.cast_ofNat] at hle
  linarith only [hle, hlt]

private theorem fourth_power_lt (r : ℕ) (hr : 5 ≤ r) : (r : ℝ) ^ 4 < (4 : ℝ) ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h₀ : (5 : ℝ) ≤ ((5 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 5 + k)
    have hs : (((5 + k + 1 : ℕ) : ℝ)) ≤ 6 / 5 * ((5 + k : ℕ) : ℝ) := by
      push_cast at h₀ ⊢
      linarith
    rw [← Nat.add_assoc, pow_succ]
    calc
      _ ≤ (6 / 5 * ((5 + k : ℕ) : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hs 4
      _ < 4 * (((5 + k : ℕ) : ℝ)) ^ 4 := by
        rw [mul_pow]
        exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ < (4 : ℝ) ^ (5 + k) * 4 := by
        rw [mul_comm 4]
        exact mul_lt_mul_of_pos_right (ih (by omega)) (by norm_num)

private theorem large_last_gap (x : ℝ) (hx : 0 ≤ x) (r : ℕ) (hr : 5 ≤ r)
    (hl : 1 / (r : ℝ) ≤ x ^ r) (hu : (x ^ r) ^ 3 ≤ 1 / 3) :
    1 / (4 : ℝ) - x ^ 4 < 1 / (r : ℝ) - x ^ r := by
  let a : ℝ := 4 / (r : ℝ)
  let c : ℝ := 694 / 1000
  let z := x ^ r
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr₅ : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have ha : 0 < a := by dsimp [a]; positivity
  have hac : a ≤ 4 / 5 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr₅
  have hc : 0 < c := by norm_num [c]
  have ha₁ : a < 1 := by linarith
  have hz : z ≤ c := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg hx _) hc.le (by decide : 3 ≠ 0)).mp
    exact hu.trans (by norm_num [c])
  have hx' : z ^ a = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast_mul hx]
    have he : (r : ℝ) * a = 4 := by dsimp [a]; field_simp
    rw [he, Real.rpow_ofNat]
  have hl₀ : 0 < 1 / (r : ℝ) := by positivity
  have hlow : 1 / (4 : ℝ) < (1 / (r : ℝ)) ^ a := by
    apply lt_of_pow_lt_pow_left₀ r (Real.rpow_nonneg hl₀.le a)
    rw [← Real.rpow_mul_natCast hl₀.le]
    have he : a * (r : ℝ) = 4 := by dsimp [a]; field_simp
    rw [he, Real.rpow_ofNat, one_div_pow, one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity) (fourth_power_lt r hr)
  have hupper : c + 1 / 20 < c ^ (4 / 5 : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg hc.le _)
    rw [← Real.rpow_mul_natCast hc.le]
    norm_num [c, Real.rpow_ofNat]
  have hslope := (convexOn_rpow_left hc).secant_mono
    (Set.mem_univ (1 : ℝ)) (Set.mem_univ a) (Set.mem_univ (4 / 5 : ℝ))
    ha₁.ne (by norm_num) hac
  simp only [Real.rpow_one] at hslope
  rw [← neg_sub 1 a, ← neg_sub 1 (4 / 5 : ℝ), div_neg, div_neg, neg_le_neg_iff] at hslope
  have hsmall : (1 : ℝ) / 4 < (c ^ (4 / 5 : ℝ) - c) / (1 - 4 / 5) :=
    (lt_div_iff₀ (by norm_num)).mpr (by linarith)
  have hcgap := (lt_div_iff₀ (sub_pos.mpr ha₁)).mp (hsmall.trans_le hslope)
  have hline : (1 : ℝ) / 4 * (1 - a) = 1 / 4 - 1 / (r : ℝ) := by
    dsimp [a]
    ring
  rw [hline] at hcgap
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ a - t) := by
    simpa only [Pi.sub_def, id_eq] using
      (Real.concaveOn_rpow ha.le ha₁.le).sub (convexOn_id (convex_Ici (0 : ℝ)))
  have hsegment := hconc.min_le_of_mem_Icc (Set.mem_Ici.mpr hl₀.le)
    (Set.mem_Ici.mpr hc.le) ⟨hl, hz⟩
  have hmin : (1 : ℝ) / 4 - 1 / (r : ℝ) <
      min ((1 / (r : ℝ)) ^ a - 1 / (r : ℝ)) (c ^ a - c) :=
    lt_min (by linarith) hcgap
  have hfinal := hmin.trans_le hsegment
  change 1 / (4 : ℝ) - 1 / (r : ℝ) < z ^ a - z at hfinal
  rw [hx'] at hfinal
  dsimp [z] at hfinal
  linarith

private theorem valid_append (s t : List ℕ) (hs : ∀ r ∈ s, 2 ≤ r)
    (ht : ∀ r ∈ t, 2 ≤ r) : ∀ r ∈ s ++ t, 2 ≤ r := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hs r) (ht r)

/-- Appending a last multiplier other than 3 or 4 cannot be optimal.
For large multipliers a four-way split wins, provided that neither deleting
the last split nor appending a three-way split is already an improvement. -/
theorem optimal_last_multiplier (p : ℝ) (hp : p ≤ 1) (s : List ℕ) (r : ℕ)
    (h : Optimal p (s ++ [r])) : r = 3 ∨ r = 4 := by
  have hs : ∀ v ∈ s, 2 ≤ v := fun v hv => h.1 v (List.mem_append_left _ hv)
  have hr := h.1 r (List.mem_append_right _ (by simp))
  by_contra he
  have hr₅ : 5 ≤ r := by
    by_contra hn
    have hr₂ : r = 2 := by omega
    subst r
    exact last_two_not_optimal p hp s h
  have hsize : (0 : ℝ) < s.prod := by
    exact_mod_cast (show 0 < s.prod by have := length_le_prod_of_valid s hs; omega)
  let x := (1 - p) ^ s.prod
  have hdel := h.2 s hs
  rw [cost_append_single, Nat.one_mul] at hdel
  have hdel' : (1 / (r : ℝ) - x ^ r) / (s.prod : ℝ) ≤ 0 := by
    dsimp [x]
    linarith only [hdel]
  have hl : 1 / (r : ℝ) ≤ x ^ r := sub_nonpos.mp (by
    simpa only [zero_mul] using (div_le_iff₀ hsize).mp hdel')
  have happ := h.2 ((s ++ [r]) ++ [3]) (valid_append _ _ h.1 (by decide))
  rw [cost_append_single p 1 (s ++ [r]) 3, Nat.one_mul] at happ
  have hsize' : (0 : ℝ) < (s ++ [r]).prod := by
    exact_mod_cast (show 0 < (s ++ [r]).prod by
      have := length_le_prod_of_valid (s ++ [r]) h.1
      omega)
  have happ' : 0 ≤ (1 / (3 : ℝ) - ((1 - p) ^ (s ++ [r]).prod) ^ (3 : ℕ)) /
      ((s ++ [r]).prod : ℝ) := by linarith only [happ]
  have hnum := (le_div_iff₀ hsize').mp happ'
  rw [zero_mul] at hnum
  have hu := sub_nonneg.mp hnum
  simp only [List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one, pow_mul] at hu
  have hnew := h.2 (s ++ [4]) (valid_append _ _ hs (by decide))
  rw [cost_append_single, cost_append_single, Nat.one_mul] at hnew
  have hlt := div_lt_div_of_pos_right
    (large_last_gap x (pow_nonneg (sub_nonneg.mpr hp) _) r hr₅ hl hu) hsize
  dsimp [x] at hlt
  linarith only [hnew, hlt]

private theorem adjacent_root_gap (a : ℕ) (ha : a = 2 ∨ a = 3 ∨ a = 4)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (hz : 1 / 4 ≤ x ^ (a * (a + 1))) :
    1 - x ^ (a * (a + 1)) <
      ((a * (a + 1) : ℕ) : ℝ) * (x ^ a - x ^ (a + 1)) := by
  have hsquare : 0 < (1 - x) ^ 2 := pow_pos (sub_pos.mpr hx') 2
  rcases ha with rfl | rfl | rfl
  · have hl : (79 : ℝ) / 100 ≤ x := by
      apply (pow_le_pow_iff_left₀ (by positivity) hx (by decide : 6 ≠ 0)).mp
      exact (by norm_num : (79 / 100 : ℝ) ^ (6 : ℕ) ≤ 1 / 4).trans hz
    have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 79 / 100) hl 2
    have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 79 / 100) hl 3
    have h₄ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 79 / 100) hl 4
    norm_num at h₂ h₃ h₄
    have hf : 0 < -1 - 2 * x + 3 * x ^ 2 + 2 * x ^ 3 + x ^ 4 := by
      linarith
    have hp := mul_pos hsquare hf
    change 1 - x ^ 6 < 6 * (x ^ 2 - x ^ 3)
    linarith only [show (1 - x) ^ 2 *
        (-1 - 2 * x + 3 * x ^ 2 + 2 * x ^ 3 + x ^ 4) =
        6 * (x ^ 2 - x ^ 3) - (1 - x ^ 6) by ring, hp]
  · have hl : (89 : ℝ) / 100 ≤ x := by
      apply (pow_le_pow_iff_left₀ (by positivity) hx (by decide : 12 ≠ 0)).mp
      exact (by norm_num : (89 / 100 : ℝ) ^ (12 : ℕ) ≤ 1 / 4).trans hz
    have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 89 / 100) hl 3
    have h₄ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 89 / 100) hl 4
    norm_num at h₃ h₄
    let base : ℝ := -1 - 2 * x - 3 * x ^ 2 + 8 * x ^ 3 + 7 * x ^ 4
    let rest : ℝ := 6 * x ^ 5 + 5 * x ^ 6 + 4 * x ^ 7 + 3 * x ^ 8 + 2 * x ^ 9 + x ^ 10
    have hb : 0 < base := by
      dsimp [base]
      have := pow_le_one₀ hx hx'.le (n := 2)
      linarith
    have hr : 0 ≤ rest := by dsimp [rest]; positivity
    have hp := mul_pos hsquare (add_pos_of_pos_of_nonneg hb hr)
    change 1 - x ^ 12 < 12 * (x ^ 3 - x ^ 4)
    linarith only [show (1 - x) ^ 2 * (base + rest) =
        12 * (x ^ 3 - x ^ 4) - (1 - x ^ 12) by dsimp [base, rest]; ring, hp]
  · have hl : (93 : ℝ) / 100 ≤ x := by
      apply (pow_le_pow_iff_left₀ (by positivity) hx (by decide : 20 ≠ 0)).mp
      exact (by norm_num : (93 / 100 : ℝ) ^ (20 : ℕ) ≤ 1 / 4).trans hz
    have h₄ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 93 / 100) hl 4
    norm_num at h₄
    let base : ℝ := -1 - 2 * x - 3 * x ^ 2 - 4 * x ^ 3 + 15 * x ^ 4
    let rest : ℝ := 14 * x ^ 5 + 13 * x ^ 6 + 12 * x ^ 7 + 11 * x ^ 8 +
      10 * x ^ 9 + 9 * x ^ 10 + 8 * x ^ 11 + 7 * x ^ 12 + 6 * x ^ 13 +
      5 * x ^ 14 + 4 * x ^ 15 + 3 * x ^ 16 + 2 * x ^ 17 + x ^ 18
    have hb : 0 < base := by
      dsimp [base]
      have h₂ := pow_le_one₀ hx hx'.le (n := 2)
      have h₃ := pow_le_one₀ hx hx'.le (n := 3)
      linarith
    have hr : 0 ≤ rest := by dsimp [rest]; positivity
    have hp := mul_pos hsquare (add_pos_of_pos_of_nonneg hb hr)
    change 1 - x ^ 20 < 20 * (x ^ 4 - x ^ 5)
    linarith only [show (1 - x) ^ 2 * (base + rest) =
        20 * (x ^ 4 - x ^ 5) - (1 - x ^ 20) by dsimp [base, rest]; ring, hp]

private theorem adjacent_exponent_gap (z : ℝ) (hz : 1 / 4 ≤ z) (hz' : z < 1)
    (a : ℕ) (ha : a = 2 ∨ a = 3 ∨ a = 4) :
    (1 - z) * (1 / (a : ℝ) - 1 / ((a : ℝ) + 1)) <
      z ^ (1 / ((a : ℝ) + 1)) - z ^ (1 / (a : ℝ)) := by
  let n := a * (a + 1)
  let x := z ^ (1 / (n : ℝ))
  have ha₀ : (0 : ℝ) < a := by
    exact_mod_cast (show 0 < a by rcases ha with rfl | rfl | rfl <;> decide)
  have hn : (n : ℝ) = (a : ℝ) * ((a : ℝ) + 1) := by simp [n]
  have hn₀ : (0 : ℝ) < n := by rw [hn]; positivity
  have hz₀ : 0 < z := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg hz₀.le _
  have hx' : x < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hz₀.le hz' (show 0 < 1 / (n : ℝ) by positivity)
  have hpow (k : ℕ) : x ^ k = z ^ ((k : ℝ) / n) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast hz₀.le, one_div_mul_eq_div]
  have hxn : x ^ n = z := by rw [hpow, div_self hn₀.ne', Real.rpow_one]
  have hxa := hpow a
  have hxb := hpow (a + 1)
  rw [hn, div_mul_eq_div_div, div_self ha₀.ne'] at hxa
  rw [Nat.cast_add, Nat.cast_one, hn, div_mul_eq_div_div_swap,
    div_self (show (a : ℝ) + 1 ≠ 0 by positivity)] at hxb
  have hroot := adjacent_root_gap a ha x hx hx' (by change 1 / 4 ≤ x ^ n; rwa [hxn])
  change 1 - x ^ n < (n : ℝ) * (x ^ a - x ^ (a + 1)) at hroot
  rw [hxn, hxa, hxb] at hroot
  have hid : 1 / (a : ℝ) - 1 / ((a : ℝ) + 1) = 1 / (n : ℝ) := by
    rw [hn]
    field_simp
    ring
  rw [hid, mul_one_div]
  exact (div_lt_iff₀ hn₀).2 (by simpa only [mul_comm] using hroot)

private theorem exponent_swap_gap (z : ℝ) (hz : 1 / 4 ≤ z) (hz' : z < 1)
    (a b : ℕ) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hab : a < b) :
    (1 - z) * (1 / (a : ℝ) - 1 / (b : ℝ)) <
      z ^ (1 / (b : ℝ)) - z ^ (1 / (a : ℝ)) := by
  have ha₀ : (0 : ℝ) < a := by
    exact_mod_cast (show 0 < a by rcases ha with rfl | rfl | rfl <;> decide)
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (by omega : a + 1 ≤ b)
  have hz₀ : 0 < z := by linarith
  let u := 1 / (a : ℝ)
  let v := 1 / ((a : ℝ) + 1)
  let w := 1 / (b : ℝ)
  have hwu : w ≤ v := one_div_le_one_div_of_le (by positivity) hab'
  have hvu : v < u := one_div_lt_one_div_of_lt ha₀ (by linarith)
  have hwu' : w < u := hwu.trans_lt hvu
  have hsec := (convexOn_rpow_left hz₀).secant_mono
    (Set.mem_univ u) (Set.mem_univ w) (Set.mem_univ v) hwu'.ne hvu.ne hwu
  change (z ^ w - z ^ u) / (w - u) ≤ (z ^ v - z ^ u) / (v - u) at hsec
  rw [← neg_sub u w, ← neg_sub u v, div_neg, div_neg, neg_le_neg_iff] at hsec
  have hadj : 1 - z < (z ^ v - z ^ u) / (u - v) :=
    (lt_div_iff₀ (sub_pos.mpr hvu)).2 (adjacent_exponent_gap z hz hz' a ha)
  exact (lt_div_iff₀ (sub_pos.mpr hwu')).mp (hadj.trans_le hsec)

private theorem cost_swap (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (size a b : ℕ)
    (hsize : 0 < size) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hab : a < b)
    (tail : List ℕ) (hz : 1 / 4 ≤ (1 - p) ^ (size * a * b)) :
    costFrom p size (a :: b :: tail) < costFrom p size (b :: a :: tail) := by
  let x := (1 - p) ^ size
  let z := x ^ (a * b)
  have hx : 0 ≤ x := pow_nonneg (sub_nonneg.mpr hp') _
  have hq : 1 - p < 1 := by linarith
  have hzEq : (1 - p) ^ (size * a * b) = z := by
    dsimp [z, x]
    rw [Nat.mul_assoc, pow_mul]
  rw [hzEq] at hz
  have hsz₀ : (0 : ℝ) < size := by exact_mod_cast hsize
  have ha₀ : 0 < a := by rcases ha with rfl | rfl | rfl <;> decide
  have hb₀ : 0 < b := by omega
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha₀
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb₀
  have hz' : z < 1 := by
    rw [← hzEq]
    simpa only [one_pow] using pow_lt_pow_left₀ hq (sub_nonneg.mpr hp')
      (Nat.mul_pos (Nat.mul_pos hsize ha₀) hb₀).ne'
  have hbpow : z ^ (1 / (b : ℝ)) = x ^ a := by
    dsimp [z]
    rw [← Real.rpow_natCast_mul hx, Nat.cast_mul]
    rw [show (a : ℝ) * (b : ℝ) * (1 / (b : ℝ)) = a by field_simp]
    rw [Real.rpow_natCast]
  have hapow : z ^ (1 / (a : ℝ)) = x ^ b := by
    dsimp [z]
    rw [← Real.rpow_natCast_mul hx, Nat.cast_mul]
    rw [show (a : ℝ) * (b : ℝ) * (1 / (a : ℝ)) = b by field_simp]
    rw [Real.rpow_natCast]
  have hgap := exponent_swap_gap z hz hz' a b ha hab
  rw [hbpow, hapow] at hgap
  have hcomm : size * b * a = size * a * b := Nat.mul_right_comm size b a
  have hcost : (size : ℝ) *
      (costFrom p size (b :: a :: tail) - costFrom p size (a :: b :: tail)) =
      x ^ a - x ^ b - (1 - z) * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
    simp only [costFrom, hcomm, hzEq, Nat.cast_mul, pow_mul]
    change (size : ℝ) *
      ((1 - x ^ b) / size + ((1 - z) / ((size : ℝ) * b) + costFrom p (size * a * b) tail) -
        ((1 - x ^ a) / size + ((1 - z) / ((size : ℝ) * a) + costFrom p (size * a * b) tail))) = _
    field_simp
    ring
  have hpos : 0 < (size : ℝ) *
      (costFrom p size (b :: a :: tail) - costFrom p size (a :: b :: tail)) := by
    rw [hcost]
    linarith only [hgap]
  have := (mul_pos_iff_of_pos_left hsz₀).mp hpos
  linarith

private theorem optimal_total_survival (p : ℝ) (s : List ℕ) (he : s ≠ [])
    (hp : p ≤ 1) (h : Optimal p s) :
    1 / 4 ≤ (1 - p) ^ s.prod := by
  let t := s.dropLast
  let r := s.getLast he
  have hs : s = t ++ [r] := (List.dropLast_concat_getLast he).symm
  revert h
  rw [hs]
  intro h
  have ht : ∀ v ∈ t, 2 ≤ v := fun v hv => h.1 v (List.mem_append_left _ hv)
  have hr := optimal_last_multiplier p hp t r h
  have hm : (0 : ℝ) < t.prod := by
    exact_mod_cast (show 0 < t.prod by have := length_le_prod_of_valid t ht; omega)
  have hraw := h.2 t ht
  rw [cost_append_single, Nat.one_mul] at hraw
  have hdiv : (1 / (r : ℝ) - ((1 - p) ^ t.prod) ^ r) / (t.prod : ℝ) ≤ 0 := by linarith
  have hn := (div_le_iff₀ hm).1 hdiv
  rw [zero_mul] at hn
  have hpow := sub_nonpos.mp hn
  have hb : (1 : ℝ) / 4 ≤ 1 / (r : ℝ) := by rcases hr with hr | hr <;> norm_num [hr]
  simpa only [List.prod_append, List.prod_singleton, pow_mul] using hb.trans hpow

theorem optimal_adjacent_order (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (pre tail : List ℕ) (b a : ℕ) (ha : a ≤ 4) (h : Optimal p (pre ++ b :: a :: tail)) :
    b ≤ a := by
  by_contra! hn
  have hamin := h.1 a (by simp)
  have hcases : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hpref : ∀ v ∈ pre, 2 ≤ v := fun v hv => h.1 v (List.mem_append_left _ hv)
  have htail : ∀ v ∈ tail, 2 ≤ v := fun v hv => h.1 v (by simp [hv])
  have hpre : 0 < pre.prod := by
    have := length_le_prod_of_valid pre hpref
    omega
  have ht : 1 ≤ tail.prod := by
    have := length_le_prod_of_valid tail htail
    omega
  have hpow := optimal_total_survival p (pre ++ b :: a :: tail) (by simp) hp' h
  have hbound : 1 / 4 ≤ (1 - p) ^ (pre.prod * a * b) := by
    refine hpow.trans (pow_le_pow_of_le_one (sub_nonneg.mpr hp') (by linarith) ?_)
    simp only [List.prod_append, List.prod_cons]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm pre.prod b a]
    simpa using Nat.mul_le_mul_left (pre.prod * a * b) ht
  have hg := cost_swap p hp hp' pre.prod a b hpre hcases hn tail hbound
  have hnew : ∀ v ∈ pre ++ a :: b :: tail, 2 ≤ v := by
    intro v hv
    apply h.1 v
    simp only [List.mem_append, List.mem_cons] at hv ⊢
    rcases hv with hp | ha | hb | ht
    · exact Or.inl hp
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inr ht))
  have hc := h.2 (pre ++ a :: b :: tail) hnew
  rw [cost_append, cost_append] at hc
  simp only [Nat.one_mul] at hc
  linarith only [hc, hg]

private theorem sorted_bounded_of_last (s : List ℕ)
    (hrel : ∀ pre tail a b, s = pre ++ a :: b :: tail → b ≤ 4 → a ≤ b)
    (hlast : ∀ pre r, s = pre ++ [r] → r ≤ 4) :
    s.Pairwise (· ≤ ·) ∧ ∀ r ∈ s, r ≤ 4 := by
  induction s with
  | nil => simp
  | cons a rest ih =>
    have hrel' : ∀ pre tail b c, rest = pre ++ b :: c :: tail → c ≤ 4 → b ≤ c :=
      fun pre tail b c he hb => hrel (a :: pre) tail b c (by simp [he]) hb
    have hlast' : ∀ pre r, rest = pre ++ [r] → r ≤ 4 :=
      fun pre r he => hlast (a :: pre) r (by simp [he])
    obtain ⟨hpair, hbounded⟩ := ih hrel' hlast'
    cases rest with
    | nil => simpa using hlast [] a rfl
    | cons b tail =>
      have hab : a ≤ b := hrel [] tail a b rfl (hbounded b (by simp))
      refine ⟨List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hab
        · exact hab.trans ((List.pairwise_cons.mp hpair).1 r hr)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hab.trans (hbounded b (by simp))
        · exact hbounded r hr

theorem optimal_sorted (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (s : List ℕ) (h : Optimal p s) : s.Pairwise (· ≤ ·) ∧ ∀ r ∈ s, r ≤ 4 := by
  apply sorted_bounded_of_last
  · intro pre tail a b he hb
    exact optimal_adjacent_order p hp hp' pre tail a b hb (he ▸ h)
  · intro pre r he
    rcases optimal_last_multiplier p hp' pre r (he ▸ h) with rfl | rfl <;> decide

theorem optimal_no_adjacent_twos (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (pre tail : List ℕ) :
    ¬ Optimal p (pre ++ 2 :: 2 :: tail) := by
  intro h
  have hvalid (r : ℕ) (hr : r ∈ pre ++ 4 :: tail) : 2 ≤ r := by
    simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact h.1 r (List.mem_append_left _ hr)
    · decide
    · exact h.1 r (by simp [hr])
  have hsize : 0 < pre.prod := by
    have := length_le_prod_of_valid pre (fun r hr => h.1 r (List.mem_append_left _ hr))
    omega
  let x := (1 - p) ^ pre.prod
  have hx : 0 ≤ x := pow_nonneg (sub_nonneg.mpr hp') _
  have hx' : x < 1 := by
    have hq : 1 - p < 1 := by linarith
    simpa only [x, one_pow] using pow_lt_pow_left₀ hq (sub_nonneg.mpr hp') hsize.ne'
  have hsq : 0 < (1 - x ^ 2) ^ 2 :=
    pow_pos (sub_pos.mpr (by simpa using pow_lt_pow_left₀ hx' hx (by decide : 2 ≠ 0))) 2
  have hc := h.2 (pre ++ 4 :: tail) hvalid
  rw [cost_append, cost_append] at hc
  simp only [Nat.one_mul] at hc
  have hle : costFrom p pre.prod (2 :: 2 :: tail) ≤ costFrom p pre.prod (4 :: tail) := by
    linarith only [hc]
  have hid : (pre.prod : ℝ) *
      (costFrom p pre.prod (2 :: 2 :: tail) - costFrom p pre.prod (4 :: tail)) =
      (1 - x ^ 2) ^ 2 / 2 := by
    have hm : (0 : ℝ) < pre.prod := by exact_mod_cast hsize
    have hprod : pre.prod * 2 * 2 = pre.prod * 4 := by omega
    simp only [costFrom, hprod, Nat.cast_mul, Nat.cast_ofNat, pow_mul]
    change (pre.prod : ℝ) *
      ((1 - x ^ 2) / (pre.prod : ℝ) +
        ((1 - x ^ 4) / ((pre.prod : ℝ) * 2) + costFrom p (pre.prod * 4) tail) -
        ((1 - x ^ 4) / (pre.prod : ℝ) + costFrom p (pre.prod * 4) tail)) = _
    field_simp
    ring
  have hm : (0 : ℝ) ≤ pre.prod := Nat.cast_nonneg _
  have hn := mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hle)
  rw [hid] at hn
  linarith

private theorem cube_complement_bound (u : ℝ) (hl : 7 / 10 ≤ u) (hu : u ≤ 17 / 20) :
    (1 : ℝ) / 12 < u ^ 3 * (1 - u) := by
  have hs (l r : ℝ) (hl₀ : 0 ≤ l) (hr₁ : r ≤ 1)
      (hl : l ≤ u) (hr : u ≤ r) (h : 1 / 12 < l ^ 3 * (1 - r)) :
      1 / 12 < u ^ 3 * (1 - u) :=
    h.trans_le (mul_le_mul (pow_le_pow_left₀ hl₀ hl 3) (by linarith)
      (by linarith) (pow_nonneg (hl₀.trans hl) _))
  by_cases h₁ : u ≤ 3 / 4
  · exact hs (7 / 10) (3 / 4) (by norm_num) (by norm_num) hl h₁ (by norm_num)
  by_cases h₂ : u ≤ 4 / 5
  · exact hs (3 / 4) (4 / 5) (by norm_num) (by norm_num) (by linarith) h₂ (by norm_num)
  by_cases h₃ : u ≤ 83 / 100
  · exact hs (4 / 5) (83 / 100) (by norm_num) (by norm_num) (by linarith) h₃ (by norm_num)
  exact hs (83 / 100) (17 / 20) (by norm_num) (by norm_num) (by linarith) hu (by norm_num)

private def shortPoint (k : ℕ) : ℚ := (k : ℚ) / 200

private theorem shortPass : (List.range 8).all (fun k =>
    cellPass 1 (shortPoint k) (shortPoint (k + 1)) [4, 4] [3, 3, 3]) = true := by
  decide +kernel

private theorem four_four_cost_gap (p : ℝ) (hp : 0 < p) (hp' : p < 1 / 25) :
    costFrom p 1 [3, 3, 3] < costFrom p 1 [4, 4] := by
  let k := ⌊200 * p⌋₊
  have hl : (k : ℝ) ≤ 200 * p := Nat.floor_le (by positivity)
  have hu : 200 * p < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : k < 8 := by exact_mod_cast (show (k : ℝ) < 8 by linarith)
  have hpass := List.all_eq_true.mp shortPass k (List.mem_range.mpr hk)
  have hleft : (shortPoint k : ℝ) ≤ p := by simp [shortPoint]; linarith
  have hright : p ≤ (shortPoint (k + 1) : ℝ) := by simp [shortPoint]; linarith
  have hu' : (shortPoint (k + 1) : ℝ) ≤ 1 := by simp [shortPoint]; linarith
  have hgap := cost_gap_cell 1 _ _ (by norm_num) [4, 4] [3, 3, 3]
    (by decide) (by decide) hpass p hleft hright hu'
  simp only [Rat.cast_one, one_mul] at hgap
  linarith only [hgap, pow_pos hp 2]

private theorem cost_scale (p : ℝ) (m size : ℕ) (s : List ℕ) :
    costFrom p (m * size) s =
      costFrom (1 - (1 - p) ^ m) size s / (m : ℝ) := by
  induction s generalizing size with
  | nil => simp only [costFrom, Nat.cast_mul, div_mul_eq_div_div_swap]
  | cons r rest ih =>
    rw [costFrom, costFrom, mul_assoc, ih]
    simp only [sub_sub_cancel, ← pow_mul, ← Nat.mul_assoc, Nat.cast_mul,
      add_div, div_mul_eq_div_div_swap]

theorem optimal_no_final_fours (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (pre : List ℕ) :
    ¬ Optimal p (pre ++ [4, 4]) := by
  intro h
  let m := pre.prod
  let x := (1 - p) ^ m
  let u := x ^ 4
  have hpre : ∀ v ∈ pre, 2 ≤ v := fun v hv => h.1 v (List.mem_append_left _ hv)
  have hm : 0 < m := by have := length_le_prod_of_valid pre hpre; dsimp [m]; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : 0 ≤ x := pow_nonneg (sub_nonneg.mpr hp') _
  have hx' : x < 1 := by
    have hq : 1 - p < 1 := by linarith
    simpa only [x, one_pow] using pow_lt_pow_left₀ hq (sub_nonneg.mpr hp') hm.ne'
  have hu₀ : 0 ≤ u := pow_nonneg hx _
  have htotal := optimal_total_survival p (pre ++ [4, 4]) (by simp) hp' h
  have h₄ : 1 / 4 ≤ u ^ 4 := by
    simpa only [List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one,
      pow_mul, m, u, x] using htotal
  have hu₁ : 7 / 10 ≤ u :=
    (pow_le_pow_iff_left₀ (by norm_num) hu₀ (by decide : 4 ≠ 0)).mp
      ((by norm_num : (7 / 10 : ℝ) ^ (4 : ℕ) ≤ 1 / 4).trans h₄)
  have hb := h.2 ((pre ++ [4]) ++ [3])
    (valid_append _ _ (valid_append _ _ hpre (by decide)) (by decide))
  rw [show pre ++ [4, 4] = (pre ++ [4]) ++ [4] by simp] at hb
  rw [cost_append_single p 1 (pre ++ [4]) 4, cost_append_single p 1 (pre ++ [4]) 3] at hb
  simp only [Nat.one_mul, Nat.cast_ofNat] at hb
  let n := (pre ++ [4]).prod
  have hn : n = m * 4 := by simp [n, m]
  have hn₀ : (0 : ℝ) < n := by rw [hn, Nat.cast_mul]; positivity
  have hsurv : (1 - p) ^ n = u := by rw [hn, pow_mul]
  have hdiv : (1 / (4 : ℝ) - u ^ 4) / (n : ℝ) ≤
      (1 / (3 : ℝ) - u ^ 3) / (n : ℝ) := by
    dsimp [n] at hsurv ⊢
    rw [hsurv] at hb
    linarith only [hb]
  have hcost := (div_le_div_iff_of_pos_right hn₀).mp hdiv
  have hu₂ : 17 / 20 < u := by
    by_contra! hl
    have hbad := cube_complement_bound u hu₁ hl
    nlinarith only [hcost, hbad]
  have hx₀ : 24 / 25 < x :=
    (pow_lt_pow_iff_left₀ (by norm_num) hx (by decide : 4 ≠ 0)).mp
      ((by norm_num : (24 / 25 : ℝ) ^ (4 : ℕ) ≤ 17 / 20).trans_lt hu₂)
  have hgap := four_four_cost_gap (1 - x) (by linarith) (by linarith)
  have hc := h.2 (pre ++ [3, 3, 3]) (valid_append _ _ hpre (by decide))
  rw [cost_append, cost_append] at hc
  simp only [Nat.one_mul] at hc
  have hle : costFrom p m [4, 4] ≤ costFrom p m [3, 3, 3] := by dsimp [m]; linarith only [hc]
  have hloc (s : List ℕ) : costFrom p m s = costFrom (1 - x) 1 s / (m : ℝ) := by
    simpa only [Nat.mul_one, x] using cost_scale p m 1 s
  rw [hloc, hloc] at hle
  exact not_lt_of_ge ((div_le_div_iff_of_pos_right hm').mp hle) hgap

private theorem candidate_tail_of_sorted (s : List ℕ)
    (hs : s.Pairwise (· ≤ ·)) (hb : ∀ r ∈ s, 3 ≤ r ∧ r ≤ 4)
    (hfour : ∀ pre : List ℕ, s ≠ pre ++ [4, 4]) : CandidateTail s := by
  induction s with
  | nil => exact .single
  | cons r rest ih =>
    have hr := hb r (by simp)
    rcases (show r = 3 ∨ r = 4 by omega) with rfl | rfl
    · apply CandidateTail.layer
      refine ih (List.pairwise_cons.mp hs).2
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) ?_
      intro pre he
      exact hfour (3 :: pre) (by simp [he])
    · cases rest with
      | nil => exact .four
      | cons a tail =>
        have hconst : ∀ x ∈ (4 :: a :: tail), x = 4 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · have h₁ := (List.pairwise_cons.mp hs).1 x hx
            have h₂ := (hb x (List.mem_cons_of_mem _ hx)).2
            omega
        have he := List.eq_replicate_of_mem hconst
        have he' : 4 :: a :: tail = List.replicate tail.length 4 ++ [4, 4] := by
          rw [he, List.length_cons, List.length_cons, Nat.add_assoc, List.replicate_add]
          rfl
        exact False.elim (hfour (List.replicate tail.length 4) he')

theorem optimal_strategy_shape (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (s : List ℕ) (h : Optimal p s) :
    s = [] ∨ Preferred s ∨ ∃ b, CandidateTail b ∧ s = 2 :: b := by
  have ⟨hs, hcap⟩ := optimal_sorted p hp hp' s h
  have hfour (pre : List ℕ) : s ≠ pre ++ [4, 4] :=
    fun he => optimal_no_final_fours p hp hp' pre (he ▸ h)
  cases s with
  | nil => exact Or.inl rfl
  | cons r rest =>
    have hr := h.1 r (by simp)
    by_cases he : r = 2
    · subst r
      have hrest (x : ℕ) (hx : x ∈ rest) : 3 ≤ x := by
        cases rest with
        | nil => simp at hx
        | cons a tail =>
          have ha := h.1 a (by simp)
          have ha' : 3 ≤ a := by
            by_contra! hd
            have he : a = 2 := by omega
            subst a
            exact optimal_no_adjacent_twos p hp hp' [] tail h
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ha'
          · exact ha'.trans ((List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 x hx)
      have ht := candidate_tail_of_sorted rest (List.pairwise_cons.mp hs).2
        (fun x hx => ⟨hrest x hx, hcap x (List.mem_cons_of_mem _ hx)⟩)
        (fun pre he => hfour (2 :: pre) (by simp [he]))
      exact Or.inr (Or.inr ⟨rest, ht, rfl⟩)
    · have hr₃ : 3 ≤ r := by omega
      have ht := candidate_tail_of_sorted (r :: rest) hs (fun x hx => by
        have hu := hcap x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hr₃, hu⟩
        · exact ⟨hr₃.trans ((List.pairwise_cons.mp hs).1 x hx), hu⟩) hfour
      apply Or.inr ∘ Or.inl
      cases ht with
      | four => exact Or.inl rfl
      | layer ht => exact Or.inr ⟨_, ht, rfl⟩

theorem preferred_iff (s : List ℕ) :
    Preferred s ↔ ∃ k : ℕ, s = allThree (k + 1) ∨ s = outerFour (k + 1) := by
  constructor
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, Or.inr rfl⟩
    · obtain ⟨k, hk | hk⟩ := binaryStart_shape t ht
      · exact ⟨k, Or.inl (by rw [hk, allThree, List.replicate_succ])⟩
      · refine ⟨k + 1, Or.inr ?_⟩
        simp only [outerFour, Nat.add_sub_cancel, hk, List.replicate_succ, List.cons_append]
  · rintro ⟨k, rfl | rfl⟩
    · exact Or.inr ⟨_, (candidateTail_replicate k).1, by rw [allThree, List.replicate_succ]⟩
    · cases k with
      | zero => exact Or.inl rfl
      | succ k =>
        exact Or.inr ⟨_, (candidateTail_replicate k).2, by
          simp only [outerFour, Nat.add_sub_cancel, List.replicate_succ, List.cons_append]⟩

/-- The four-family theorem for minimizers, together with the certified binary
comparison, implies that the two preferred families attain the global minimum. -/
theorem exists_optimal_preferred_of_shape (p : ℝ) (hp : 0 < p) (hp' : p < threshold)
    (classify : ∀ s : List ℕ, Optimal p s →
      s = [] ∨ Preferred s ∨ ∃ b, CandidateTail b ∧ s = 2 :: b) :
    ∃ s : List ℕ, Preferred s ∧ Optimal p s := by
  have hp31 : p < 31 / 100 := hp'.trans threshold_lt_31_percent
  obtain ⟨s, hs⟩ := exists_optimal_strategy p hp (by linarith)
  rcases classify s hs with rfl | hs' | ⟨b, hb, rfl⟩
  · have hq : (3 : ℝ) ^ (-(1 / 3 : ℝ)) < 1 - p := by
      unfold threshold at hp'
      linarith
    have hcube := pow_lt_pow_left₀ hq (by positivity) (by decide : 3 ≠ 0)
    rw [threshold_complement_cube] at hcube
    have hle := hs.2 [3] (by decide)
    norm_num [costFrom] at hle
    exfalso
    linarith
  · exact ⟨s, hs', hs⟩
  · obtain ⟨t, ht, hlt⟩ := cost_binary_start_dominated b hb p hp hp31
    exact False.elim (not_lt_of_ge (hs.2 t (preferred_bounds t ht)) hlt)

/-- This is the optimum-family assertion of the original conjecture.
The statement on the desk also asks for the transition equations and intervals. -/
theorem exists_optimal_preferred (p : ℝ) (hp : 0 < p) (hp' : p ≤ threshold) :
    ∃ s : List ℕ, Preferred s ∧ Optimal p s := by
  rcases lt_or_eq_of_le hp' with h | rfl
  · apply exists_optimal_preferred_of_shape p hp h
    exact optimal_strategy_shape p hp (by linarith [threshold_lt_31_percent])
  · have hnil := no_pool_optimal threshold le_rfl (by linarith [threshold_lt_31_percent])
    have hcost : costFrom threshold 1 [3] = costFrom threshold 1 [] := by
      norm_num [costFrom, threshold, threshold_complement_cube]
    refine ⟨[3], Or.inr ⟨[], .single, rfl⟩, by decide, ?_⟩
    rw [hcost]
    exact hnil.2

private noncomputable def lambdaGap (x : ℝ) : ℝ := 1 / 12 + x ^ 4 - x ^ 3

private noncomputable def rhoGap (x : ℝ) : ℝ := 7 / 36 + x ^ 4 - x ^ 3 - x ^ 9 / 3

private theorem lambda_gap_mono : StrictMonoOn lambdaGap (Set.Icc (3 / 4) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (show Continuous lambdaGap by unfold lambdaGap; fun_prop).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hf : HasDerivAt lambdaGap (4 * x ^ 3 - 3 * x ^ 2) x := by
    have h := (((hasDerivAt_id x).pow 4).const_add ((1 : ℝ) / 12)).sub
      ((hasDerivAt_id x).pow 3)
    have hfun : lambdaGap = ((fun y : ℝ => 1 / 12 + (id ^ (4 : ℕ)) y) - id ^ (3 : ℕ)) := by
      funext y
      simp [lambdaGap]
    rw [hfun]
    simpa only [Nat.cast_ofNat, Nat.reduceSub, mul_one, id_eq] using h
  rw [hf.deriv, show (4 * x ^ 3 - 3 * x ^ 2) = x ^ 2 * (4 * x - 3) by ring]
  have h₀ : 0 < x := by linarith [hx.1]
  exact mul_pos (pow_pos h₀ 2) (by linarith [hx.1])

private theorem rho_gap_antitone : StrictAntiOn rhoGap (Set.Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (show Continuous rhoGap by unfold rhoGap; fun_prop).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hf : HasDerivAt rhoGap (4 * x ^ 3 - 3 * x ^ 2 - 3 * x ^ 8) x := by
    have h := ((((hasDerivAt_id x).pow 4).const_add ((7 : ℝ) / 36)).sub
      ((hasDerivAt_id x).pow 3)).sub (((hasDerivAt_id x).pow 9).div_const 3)
    have hfun : rhoGap = (((fun y : ℝ => 7 / 36 + (id ^ (4 : ℕ)) y) - id ^ (3 : ℕ)) -
        (fun y : ℝ => (id ^ (9 : ℕ)) y / 3)) := by
      funext y
      simp [rhoGap, Pi.sub_def]
    rw [hfun]
    have he : 9 * x ^ 8 / 3 = 3 * x ^ 8 := by ring
    simpa only [Nat.cast_ofNat, Nat.reduceSub, mul_one, id_eq, he] using h
  rw [hf.deriv, show 4 * x ^ 3 - 3 * x ^ 2 - 3 * x ^ 8 =
    x ^ 2 * (4 * x - 3 - 3 * x ^ 6) by ring]
  have hc : 4 * x - 3 - 3 * x ^ 6 < 0 := by
    by_cases h₁ : x ≤ 3 / 4
    · linarith only [h₁, pow_pos hx.1 6]
    by_cases h₂ : x ≤ 7 / 8
    · have h₆ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith : 3 / 4 ≤ x) 6
      norm_num at h₆
      linarith only [h₂, h₆]
    · have h₆ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 8) (by linarith : 7 / 8 ≤ x) 6
      norm_num at h₆
      linarith only [hx.2, h₆]
  exact mul_neg_of_pos_of_neg (pow_pos hx.1 _) hc

private theorem lambda_root : ∃ x : ℝ, x ∈ Set.Icc (87 / 100) (88 / 100) ∧ lambdaGap x = 0 := by
  exact intermediate_value_Icc (by norm_num : (87 / 100 : ℝ) ≤ 88 / 100)
    (show Continuous lambdaGap by unfold lambdaGap; fun_prop).continuousOn
    (show 0 ∈ Set.Icc (lambdaGap (87 / 100)) (lambdaGap (88 / 100)) by
      norm_num [lambdaGap])

private theorem rho_root : ∃ x : ℝ, x ∈ Set.Icc (89 / 100) (9 / 10) ∧ rhoGap x = 0 := by
  exact intermediate_value_Icc' (by norm_num : (89 / 100 : ℝ) ≤ 9 / 10)
    (show Continuous rhoGap by unfold rhoGap; fun_prop).continuousOn
    (show 0 ∈ Set.Icc (rhoGap (9 / 10)) (rhoGap (89 / 100)) by
      norm_num [rhoGap])

private noncomputable def survival (p : ℝ) (k : ℕ) : ℝ := (1 - p) ^ (3 ^ k : ℕ)

private noncomputable abbrev atThree (p : ℝ) (k : ℕ) := costFrom p 1 (allThree k)

private noncomputable abbrev atFour (p : ℝ) (k : ℕ) := costFrom p 1 (outerFour (k + 1))

private theorem survival_succ (p : ℝ) (k : ℕ) : survival p (k + 1) = survival p k ^ 3 := by
  unfold survival
  rw [pow_succ (3 : ℕ) k, pow_mul]

private theorem survival_antitone (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Antitone (survival p) :=
  fun i j hij => pow_le_pow_of_le_one (by linarith) (by linarith)
    (Nat.pow_le_pow_right (by decide) hij)

private theorem allThree_prod (k : ℕ) : (allThree k).prod = 3 ^ k := by
  simp [allThree]

private theorem atThree_step (p : ℝ) (k : ℕ) :
    atThree p (k + 1) = atThree p k +
      (1 / 3 - survival p k ^ 3) / (3 : ℝ) ^ k := by
  change costFrom p 1 (allThree (k + 1)) = _
  rw [show allThree (k + 1) = allThree k ++ [3] by simp [allThree, List.replicate_add]]
  rw [cost_append_single, Nat.one_mul, allThree_prod]
  simp [survival]

private theorem atFour_step (p : ℝ) (k : ℕ) :
    atFour p k = atThree p k +
      (1 / 4 - survival p k ^ 4) / (3 : ℝ) ^ k := by
  change costFrom p 1 (outerFour (k + 1)) = _
  rw [show outerFour (k + 1) = allThree k ++ [4] by simp [outerFour, allThree]]
  rw [cost_append_single, Nat.one_mul, allThree_prod]
  simp [survival]

private theorem atThree_atFour_gap (p : ℝ) (k : ℕ) :
    atThree p (k + 1) - atFour p k = lambdaGap (survival p k) / (3 : ℝ) ^ k := by
  rw [atThree_step, atFour_step]
  dsimp [lambdaGap]
  ring

private theorem atTwoThree_atFour_gap (p : ℝ) (k : ℕ) :
    atThree p (k + 2) - atFour p k = rhoGap (survival p k) / (3 : ℝ) ^ k := by
  rw [show k + 2 = (k + 1) + 1 by omega, atThree_step p (k + 1),
    atThree_step p k, atFour_step, survival_succ, pow_succ (3 : ℝ) k]
  dsimp [rhoGap]
  field_simp
  ring

private noncomputable def criticalSurvival : ℝ := (3 : ℝ) ^ (-(1 / 3 : ℝ))

private theorem criticalSurvival_bounds :
    (69 : ℝ) / 100 < criticalSurvival ∧ criticalSurvival < 7 / 10 := by
  have hc : 0 ≤ criticalSurvival := by unfold criticalSurvival; positivity
  have hcube : criticalSurvival ^ 3 = 1 / 3 := threshold_complement_cube
  constructor
  · apply (pow_lt_pow_iff_left₀ (by norm_num) hc (by decide : 3 ≠ 0)).mp
    rw [hcube]
    norm_num
  · apply (pow_lt_pow_iff_left₀ hc (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [hcube]
    norm_num

private theorem criticalSurvival_four : criticalSurvival ^ 4 ≤ 1 / 4 := by
  have h := criticalSurvival_bounds.2
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, show criticalSurvival ^ 3 = 1 / 3
    from threshold_complement_cube]
  linarith

private theorem lambdaGap_from_below (L x : ℝ) (hL : L ∈ Set.Icc (87 / 100) (88 / 100))
    (hzero : lambdaGap L = 0) (hx : criticalSurvival ≤ x) (hx' : x ≤ L) :
    lambdaGap x ≤ 0 := by
  by_cases hi : 3 / 4 ≤ x
  · have hx1 : x ≤ 1 := hx'.trans (hL.2.trans (by norm_num))
    have hL1 : L ≤ 1 := hL.2.trans (by norm_num)
    exact (lambda_gap_mono.monotoneOn ⟨hi, hx1⟩
      ⟨hi.trans hx', hL1⟩ hx').trans (le_of_eq hzero)
  · have hx₀ := criticalSurvival_bounds.1.le.trans hx
    have ht : 1 / 12 ≤ x ^ 3 * (1 - x) := by
      by_cases hb : x ≤ 74 / 100
      · have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 69 / 100) hx₀ 3
        have h₂ : (1 : ℝ) - 74 / 100 ≤ 1 - x := by linarith
        exact (by norm_num : (1 : ℝ) / 12 ≤ (69 / 100) ^ 3 * (1 - 74 / 100)).trans
          (mul_le_mul h₁ h₂ (by norm_num) (pow_nonneg (by linarith) _))
      · have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 74 / 100) (by linarith : 74 / 100 ≤ x) 3
        have h₂ : (1 : ℝ) - 3 / 4 ≤ 1 - x := by linarith
        exact (by norm_num : (1 : ℝ) / 12 ≤ (74 / 100) ^ 3 * (1 - 3 / 4)).trans
          (mul_le_mul h₁ h₂ (by norm_num) (pow_nonneg (by linarith) _))
    unfold lambdaGap
    nlinarith only [ht]

private theorem lambdaGap_from_above (L x : ℝ) (hL : L ∈ Set.Icc (87 / 100) (88 / 100))
    (hzero : lambdaGap L = 0) (hx : L ≤ x) (hx' : x ≤ 1) : 0 ≤ lambdaGap x := by
  have h : (3 : ℝ) / 4 ≤ L := (by norm_num : (3 : ℝ) / 4 ≤ 87 / 100).trans hL.1
  rw [← hzero]
  exact lambda_gap_mono.monotoneOn ⟨h, hx.trans hx'⟩ ⟨h.trans hx, hx'⟩ hx

private noncomputable def cut (x : ℝ) (k : ℕ) : ℝ := 1 - x ^ (1 / ((3 ^ k : ℕ) : ℝ))

private theorem cut_range (x : ℝ) (hx : 0 < x) (hx' : x < 1) (k : ℕ) :
    0 < cut x k ∧ cut x k < 1 := by
  have hd : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := by positivity
  let a := 1 / ((3 ^ k : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have h₁ := Real.rpow_lt_rpow hx.le hx' ha
  rw [Real.one_rpow] at h₁
  have h₂ := Real.rpow_pos_of_pos hx a
  change 0 < 1 - x ^ a ∧ 1 - x ^ a < 1
  exact ⟨by linarith, by linarith⟩

private theorem survival_cut (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : survival (cut x k) k = x := by
  have hpow : (((3 ^ k : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [survival, cut, sub_sub_cancel, ← Real.rpow_mul_natCast hx, one_div_mul_cancel hpow,
    Real.rpow_one]

private theorem survival_le_iff (p q : ℝ) (hp : p ≤ 1) (hq : q ≤ 1) (k : ℕ) :
    survival p k ≤ survival q k ↔ q ≤ p := by
  rw [survival, survival, pow_le_pow_iff_left₀ (by linarith : 0 ≤ 1 - p)
    (by linarith : 0 ≤ 1 - q) (by positivity : (3 ^ k : ℕ) ≠ 0)]
  constructor <;> intro h <;> linarith

private theorem cut_order (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (k : ℕ) : cut y k < cut x k := by
  have hd : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := by positivity
  exact sub_lt_sub_left (Real.rpow_lt_rpow hx hxy (by positivity)) _

private theorem survival_mem (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    survival p k ∈ Set.Icc 0 1 := by
  unfold survival
  exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩

private theorem atThree_before (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ)
    (h : criticalSurvival ≤ survival p k) (i : ℕ) (hi : i ≤ k + 1) :
    atThree p (k + 1) ≤ atThree p i := by
  have hm : AntitoneOn (atThree p) (Set.Iic (k + 1)) := by
    apply antitoneOn_of_add_one_le Set.ordConnected_Iic
    intro j _ _ hj
    have hj' : j ≤ k := by have : j + 1 ≤ k + 1 := hj; omega
    have hs := h.trans (survival_antitone p hp hp' hj')
    have hc : 1 / 3 ≤ survival p j ^ 3 := by
      simpa only [threshold_complement_cube, criticalSurvival] using
        pow_le_pow_left₀ (show 0 ≤ criticalSurvival by linarith [criticalSurvival_bounds.1]) hs 3
    rw [atThree_step]
    have hz := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (by positivity : 0 ≤ (3 : ℝ)^j)
    linarith
  exact hm (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr le_rfl) hi

private theorem atThree_after (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ)
    (h : survival p k ≤ criticalSurvival) (i : ℕ) (hi : k ≤ i) :
    atThree p k ≤ atThree p i := by
  have hm : MonotoneOn (atThree p) (Set.Ici k) := by
    apply monotoneOn_of_le_add_one Set.ordConnected_Ici
    intro j _ hj _
    have hs := (survival_antitone p hp hp' (show k ≤ j from hj)).trans h
    have hc : survival p j ^ 3 ≤ 1 / 3 := by
      simpa only [threshold_complement_cube, criticalSurvival] using
        pow_le_pow_left₀ (survival_mem p hp hp' j).1 hs 3
    rw [atThree_step]
    have hz := div_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ (3 : ℝ)^j)
    linarith
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hi) hi

private theorem atFour_ge_min (L p : ℝ) (hL : L ∈ Set.Icc (87 / 100) (88 / 100))
    (hzero : lambdaGap L = 0) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (i : ℕ) (hi : survival p i ≤ L) :
    min (atThree p i) (atThree p (i + 1)) ≤ atFour p i := by
  by_cases h : criticalSurvival ≤ survival p i
  · have hg := lambdaGap_from_below L _ hL hzero h hi
    have hdiff := atThree_atFour_gap p i
    have hsign := div_nonpos_of_nonpos_of_nonneg hg (by positivity : 0 ≤ (3 : ℝ)^i)
    rw [← hdiff] at hsign
    exact (min_le_right _ _).trans (sub_nonpos.mp hsign)
  · have hfour := (pow_le_pow_left₀ (survival_mem p hp hp' i).1
      (lt_of_not_ge h).le 4).trans criticalSurvival_four
    have hsign := div_nonneg (sub_nonneg.mpr hfour) (by positivity : 0 ≤ (3 : ℝ)^i)
    rw [atFour_step]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hsign)

private theorem atFour_earlier (R p : ℝ) (hR : R ∈ Set.Icc (89 / 100) (9 / 10))
    (hzero : rhoGap R = 0) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (i k : ℕ) (hik : i < k) (hk : R ^ 3 ≤ survival p k) :
    atThree p (i + 2) ≤ atFour p i := by
  have hpow : R ^ 3 ≤ survival p i ^ 3 := by
    rw [← survival_succ]
    exact hk.trans (survival_antitone p hp hp' (by omega : i + 1 ≤ k))
  have hR₀ : 0 ≤ R := by linarith [hR.1]
  have hs := survival_mem p hp hp' i
  have he := (pow_le_pow_iff_left₀ hR₀ hs.1 (by decide : 3 ≠ 0)).mp hpow
  have hg := rho_gap_antitone.antitoneOn ⟨hR₀, hR.2.trans (by norm_num)⟩ hs he
  rw [hzero] at hg
  have hsign := div_nonpos_of_nonpos_of_nonneg hg (by positivity : 0 ≤ (3 : ℝ)^i)
  rw [← atTwoThree_atFour_gap] at hsign
  exact sub_nonpos.mp hsign

private theorem minimum_atThree (L R p : ℝ) (k : ℕ)
    (hL : L ∈ Set.Icc (87 / 100) (88 / 100)) (hlambda : lambdaGap L = 0)
    (hR : R ∈ Set.Icc (89 / 100) (9 / 10)) (hρ : rhoGap R = 0)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : criticalSurvival ≤ survival p k) (hk' : survival p k ≤ L)
    (hprev : k = 0 ∨ R ^ 3 ≤ survival p k) :
    (∀ i, atThree p (k + 1) ≤ atThree p i) ∧
      ∀ i, atThree p (k + 1) ≤ atFour p i := by
  have hafter : survival p (k + 1) ≤ criticalSurvival := by
    rw [survival_succ]
    have h := pow_le_pow_left₀ (survival_mem p hp hp' k).1
      (hk'.trans hL.2) 3
    norm_num at h
    linarith [criticalSurvival_bounds.1]
  have ht (i : ℕ) : atThree p (k + 1) ≤ atThree p i := by
    by_cases hi : i ≤ k + 1
    · exact atThree_before p hp hp' k hk i hi
    · exact atThree_after p hp hp' (k + 1) hafter i (by omega)
  refine ⟨ht, fun i => ?_⟩
  by_cases hi : i < k
  · have hpv : R ^ 3 ≤ survival p k := hprev.resolve_left (by omega)
    exact (ht (i + 2)).trans (atFour_earlier R p hR hρ hp hp' i k hi hpv)
  · have hi' : survival p i ≤ L := (survival_antitone p hp hp' (by omega : k ≤ i)).trans hk'
    exact (le_min (ht i) (ht (i + 1))).trans (atFour_ge_min L p hL hlambda hp hp' i hi')

private theorem minimum_atFour (L R p : ℝ) (k : ℕ)
    (hL : L ∈ Set.Icc (87 / 100) (88 / 100)) (hlambda : lambdaGap L = 0)
    (hR : R ∈ Set.Icc (89 / 100) (9 / 10)) (hρ : rhoGap R = 0)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : L ≤ survival p k) (hk' : survival p k ≤ R) :
    (∀ i, atFour p k ≤ atThree p i) ∧ ∀ i, atFour p k ≤ atFour p i := by
  have hR₀ : 0 ≤ R := by linarith [hR.1]
  have hRpow : R ^ 3 ≤ L := by
    have h := pow_le_pow_left₀ hR₀ hR.2 3
    norm_num at h
    linarith [hL.1]
  have hs := survival_mem p hp hp' k
  have hg := lambdaGap_from_above L _ hL hlambda hk hs.2
  have hsg := div_nonneg hg (by positivity : 0 ≤ (3 : ℝ)^k)
  rw [← atThree_atFour_gap] at hsg
  have hfirst : atFour p k ≤ atThree p (k + 1) := sub_nonneg.mp hsg
  have hsecond : atFour p k ≤ atThree p (k + 2) := by
    have h := rho_gap_antitone.antitoneOn hs ⟨hR₀, hR.2.trans (by norm_num)⟩ hk'
    rw [hρ] at h
    have hsign := div_nonneg h (by positivity : 0 ≤ (3 : ℝ)^k)
    rw [← atTwoThree_atFour_gap] at hsign
    exact sub_nonneg.mp hsign
  have hc : criticalSurvival ≤ survival p k := by linarith [criticalSurvival_bounds.2, hL.1]
  have hafter : survival p (k + 2) ≤ criticalSurvival := by
    rw [show k + 2 = (k + 1) + 1 by omega, survival_succ, survival_succ, ← pow_mul]
    change survival p k ^ (9 : ℕ) ≤ criticalSurvival
    have h := pow_le_pow_left₀ hs.1 (hk'.trans hR.2) (3 * 3)
    norm_num at h
    linarith [criticalSurvival_bounds.1]
  have ht (i : ℕ) : atFour p k ≤ atThree p i := by
    by_cases hi : i ≤ k + 1
    · exact hfirst.trans (atThree_before p hp hp' k hc i hi)
    · exact hsecond.trans (atThree_after p hp hp' (k + 2) hafter i (by omega))
  refine ⟨ht, fun i => ?_⟩
  rcases lt_trichotomy i k with hi | rfl | hi
  · exact (ht (i + 2)).trans (atFour_earlier R p hR hρ hp hp' i k hi (hRpow.trans hk))
  · exact le_rfl
  · have hi' : survival p i ≤ L := by
      have h := survival_antitone p hp hp' (by omega : k + 1 ≤ i)
      rw [survival_succ] at h
      exact h.trans ((pow_le_pow_left₀ hs.1 hk' 3).trans hRpow)
    exact (le_min (ht i) (ht (i + 1))).trans (atFour_ge_min L p hL hlambda hp hp' i hi')

open Filter
open scoped Topology

private theorem cut_tendsto (x : ℝ) (hx : 0 < x) : Tendsto (cut x) atTop (𝓝 0) := by
  have hd : Tendsto (fun k : ℕ => (1 : ℝ) / ((3 ^ k : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, one_div_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 : ℝ) / 3 < 1))
  have hcont : ContinuousAt (fun a : ℝ => x ^ a) 0 :=
    (Real.continuous_const_rpow hx.ne').continuousAt
  have ht := hcont.tendsto.comp hd
  have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).sub ht
  change Tendsto (fun k : ℕ => 1 - x ^ (1 / ((3 ^ k : ℕ) : ℝ))) atTop (𝓝 0)
  simpa [Function.comp_def, Real.rpow_zero] using h

private theorem optimal_of_preferred_minimum (p : ℝ) (hp : 0 < p) (hp' : p ≤ threshold)
    (s : List ℕ) (hs : Preferred s)
    (ha : ∀ i, costFrom p 1 s ≤ atThree p i)
    (hb : ∀ i, costFrom p 1 s ≤ atFour p i) : Optimal p s := by
  obtain ⟨u, hu, huopt⟩ := exists_optimal_preferred p hp hp'
  have hsu : costFrom p 1 s ≤ costFrom p 1 u := by
    obtain ⟨k, rfl | rfl⟩ := (preferred_iff u).1 hu
    · exact ha (k + 1)
    · exact hb k
  exact ⟨preferred_bounds s hs, fun t ht => hsu.trans (huopt.2 t ht)⟩

theorem prove_main : type_of% @main := by
  refine ⟨no_pool_optimal, ?_⟩
  obtain ⟨L, hL, hlambda⟩ := lambda_root
  obtain ⟨R, hR, hρ⟩ := rho_root
  have hLp : 0 < L := by linarith [hL.1]
  have hL1 : L < 1 := by linarith [hL.2]
  have hRp : 0 < R := by linarith [hR.1]
  have hR1 : R < 1 := by linarith [hR.2]
  have hLR : L < R := by linarith [hL.2, hR.1]
  have hR3 : criticalSurvival ≤ R ^ 3 ∧ R ^ 3 < L := by
    have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 89 / 100) hR.1 3
    have hu := pow_le_pow_left₀ hRp.le hR.2 3
    norm_num at hl hu
    exact ⟨by linarith [criticalSurvival_bounds.2], by linarith [hL.1]⟩
  let rho : ℕ → ℝ := fun
    | 0 => threshold
    | k + 1 => cut R k
  let lam : ℕ → ℝ := fun k => cut L (k - 1)
  have hanchor (k : ℕ) : survival (rho k) k =
      if k = 0 then criticalSurvival else R ^ 3 := by
    cases k with
    | zero => simp [rho, survival, threshold, criticalSurvival]
    | succ k =>
      have h : survival (cut R k) (k + 1) = R ^ 3 := by
        rw [survival_succ, survival_cut R hRp.le]
      simpa [rho] using h
  have hρc (k : ℕ) : rho k ≤ threshold := by
    cases k with
    | zero => rfl
    | succ k =>
      change cut R k ≤ threshold
      have h1 := (cut_range R hRp hR1 k).2
      have h2 : threshold ≤ 1 := by linarith [threshold_lt_31_percent]
      apply (survival_le_iff threshold (cut R k) h2 h1.le k).1
      rw [survival_cut R hRp.le]
      have hbase : survival threshold 0 = criticalSurvival := by
        simp [survival, threshold, criticalSurvival]
      have hcrit : (0 : ℝ) ≤ threshold := by
        change 0 ≤ 1 - criticalSurvival
        linarith [criticalSurvival_bounds.2]
      exact (survival_antitone threshold hcrit h2 (Nat.zero_le k)).trans
        (by rw [hbase]; linarith [criticalSurvival_bounds.2, hR.1])
  have ht : Tendsto rho atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat (f := rho) 1).1
    exact cut_tendsto R hRp
  refine ⟨rho, lam, rfl, ht, fun k => ?_⟩
  have hlp : 0 < lam (k + 1) := (cut_range L hLp hL1 k).1
  have hlambda1 : lam (k + 1) < 1 := (cut_range L hLp hL1 k).2
  have hρp : 0 < rho (k + 1) := (cut_range R hRp hR1 k).1
  have hρ1 (j : ℕ) : rho j ≤ 1 := (hρc j).trans threshold_lt_31_percent.le |>.trans (by norm_num)
  have hsmall : rho (k + 1) < lam (k + 1) := cut_order L R hLp.le hLR k
  have hsurvL : survival (lam (k + 1)) k = L := survival_cut L hLp.le k
  have hsurvR : survival (rho (k + 1)) k = R := survival_cut R hRp.le k
  have hbig : lam (k + 1) < rho k := by
    by_contra! hn
    have h := (survival_le_iff (lam (k + 1)) (rho k) hlambda1.le (hρ1 k) k).2 hn
    rw [hsurvL, hanchor] at h
    split at h
    · linarith [criticalSurvival_bounds.2, hL.1]
    · exact not_le_of_gt hR3.2 h
  refine ⟨hρp, hsmall, hbig, ?_, ?_, ?_, ?_⟩
  · have h := atThree_atFour_gap (lam (k + 1)) k
    rw [hsurvL, hlambda, zero_div] at h
    exact sub_eq_zero.mp h
  · have h := atTwoThree_atFour_gap (rho (k + 1)) k
    rw [hsurvR, hρ, zero_div] at h
    exact sub_eq_zero.mp h
  · intro p hp₀ hp₁
    have hp : 0 < p := hlp.trans_le hp₀
    have htop : p ≤ threshold := hp₁.trans (hρc k)
    have hp' : p ≤ 1 := hp₁.trans (hρ1 k)
    have hlo := (survival_le_iff (rho k) p (hρ1 k) hp' k).2 hp₁
    have hhi := (survival_le_iff p (lam (k + 1)) hp' hlambda1.le k).2 hp₀
    rw [hsurvL] at hhi
    rw [hanchor] at hlo
    have hcrit : criticalSurvival ≤ survival p k := by
      split at hlo
      · exact hlo
      · exact hR3.1.trans hlo
    have hprev : k = 0 ∨ R ^ 3 ≤ survival p k := by
      split at hlo
      · exact Or.inl ‹k = 0›
      · exact Or.inr hlo
    obtain ⟨ha, hb⟩ := minimum_atThree L R p k hL hlambda hR hρ hp.le hp' hcrit hhi hprev
    exact optimal_of_preferred_minimum p hp htop _ ((preferred_iff _).2 ⟨k, Or.inl rfl⟩) ha hb
  · intro p hp₀ hp₁
    have hp : 0 < p := hρp.trans_le hp₀
    have htop : p ≤ threshold := hp₁.trans (hbig.le.trans (hρc k))
    have hp' : p ≤ 1 := hp₁.trans hlambda1.le
    have hlo := (survival_le_iff (lam (k + 1)) p hlambda1.le hp' k).2 hp₁
    have hhi := (survival_le_iff p (rho (k + 1)) hp' (hρ1 (k + 1)) k).2 hp₀
    rw [hsurvL] at hlo
    rw [hsurvR] at hhi
    obtain ⟨ha, hb⟩ := minimum_atFour L R p k hL hlambda hR hρ hp.le hp' hlo hhi
    exact optimal_of_preferred_minimum p hp htop _ ((preferred_iff _).2 ⟨k, Or.inr rfl⟩) ha hb

end OMA.S_arxiv_2005_13650

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_13650.main := by
  exact OMA.S_arxiv_2005_13650.prove_main
