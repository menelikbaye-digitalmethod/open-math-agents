import OMAStatements.S_oeis_a339054

namespace OMA.Aux_oeis_a339054

open Real

noncomputable def fibWord (n : ℕ) : ℤ :=
  ⌊((n : ℝ) + 1) * goldenRatio⌋ - ⌊(n : ℝ) * goldenRatio⌋ - 1

noncomputable def A339051 (n : ℕ) : ℤ := fibWord (2 * n)

noncomputable def A339052 (n : ℕ) : ℤ := fibWord (2 * n + 1)

lemma u_eq (n : ℕ) : OMA.S_oeis_a339054.u n = A339051 n := by
  unfold OMA.S_oeis_a339054.u A339051 fibWord
  push_cast; ring_nf

lemma v_eq (n : ℕ) : OMA.S_oeis_a339054.v n = A339052 n := by
  unfold OMA.S_oeis_a339054.v A339052 fibWord
  push_cast; ring_nf

lemma a_eq (n : ℕ) : OMA.S_oeis_a339054.a n =
    sInf {k : ℕ | 1 ≤ k ∧ ∀ i < n, A339051 (k - 1 + i) = A339052 i} := by
  unfold OMA.S_oeis_a339054.a
  congr 1
  ext k
  simp only [Set.mem_setOf_eq, u_eq, v_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => (h2 i hi).symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => (h2 i hi).symm⟩

lemma key (x : ℝ) : ⌊x + goldenRatio⌋ - ⌊x⌋ - 1 =
    if 2 - goldenRatio ≤ Int.fract x then 1 else 0 := by
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  have hx : x + goldenRatio = (Int.fract x + goldenRatio) + (⌊x⌋ : ℤ) := by
    rw [Int.fract]; ring
  rw [hx, Int.floor_add_intCast]
  split_ifs with h
  · have : ⌊Int.fract x + goldenRatio⌋ = 2 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega
  · have : ⌊Int.fract x + goldenRatio⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega

lemma fibapprox (m : ℕ) : (Nat.fib m : ℝ) * goldenRatio = Nat.fib (m + 1) - goldenConj ^ m := by
  have := fib_succ_sub_goldenRatio_mul_fib m
  linarith

lemma abs_conj_lt : |goldenConj| < 1 := by
  rw [abs_lt]; constructor
  · exact neg_one_lt_goldenConj
  · linarith [goldenConj_neg]

lemma fract_odd (m : ℕ) (hm : Odd m) :
    Int.fract ((Nat.fib m : ℝ) * goldenRatio) = - goldenConj ^ m := by
  rw [fibapprox, Int.fract_eq_iff]
  have hneg : goldenConj ^ m < 0 := hm.pow_neg goldenConj_neg
  have habs : |goldenConj ^ m| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) abs_conj_lt (by rintro rfl; simp at hm)
  rw [abs_lt] at habs
  refine ⟨by linarith, by linarith, Nat.fib (m+1), by push_cast; ring⟩

lemma fract_even (m : ℕ) (hm : Even m) (hm0 : m ≠ 0) :
    Int.fract ((Nat.fib m : ℝ) * goldenRatio) = 1 - goldenConj ^ m := by
  rw [fibapprox, Int.fract_eq_iff]
  have hpos : 0 < goldenConj ^ m := hm.pow_pos goldenConj_ne_zero
  have habs : |goldenConj ^ m| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) abs_conj_lt hm0
  rw [abs_lt] at habs
  refine ⟨by linarith, by linarith, (Nat.fib (m+1) : ℤ) - 1, by push_cast; ring⟩

lemma fib_even_iff (n : ℕ) : Even (Nat.fib n) ↔ 3 ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp [Nat.fib_two]
    | k + 3, ih =>
      have h : Nat.fib (k + 3) = 2 * Nat.fib (k + 1) + Nat.fib k := by
        rw [show k + 3 = (k + 1) + 2 by ring, Nat.fib_add_two, Nat.fib_add_two]; ring
      rw [h, show 3 ∣ k + 3 ↔ 3 ∣ k by omega, ← ih k (by omega)]
      simp [Nat.even_add]

lemma fibWord_eq (n : ℕ) : fibWord n =
    if 2 - goldenRatio ≤ Int.fract ((n : ℝ) * goldenRatio) then 1 else 0 := by
  unfold fibWord
  rw [show ((n : ℝ) + 1) * goldenRatio = (n : ℝ) * goldenRatio + goldenRatio by ring]
  exact key _

lemma fibWord_congr (a b : ℕ)
    (h : (2 - goldenRatio ≤ Int.fract ((a : ℝ) * goldenRatio)) ↔
      (2 - goldenRatio ≤ Int.fract ((b : ℝ) * goldenRatio))) :
    fibWord a = fibWord b := by
  rw [fibWord_eq, fibWord_eq]
  by_cases ha : 2 - goldenRatio ≤ Int.fract ((a : ℝ) * goldenRatio)
  · rw [if_pos ha, if_pos (h.mp ha)]
  · rw [if_neg ha, if_neg (fun hb => ha (h.mpr hb))]

lemma fract_shift (x e : ℝ) (h0 : 0 ≤ Int.fract x + e) (h1 : Int.fract x + e < 1) :
    Int.fract (x + e) = Int.fract x + e := by
  rw [Int.fract_eq_iff]
  refine ⟨h0, h1, ⌊x⌋, ?_⟩
  rw [← Int.self_sub_floor]; ring

lemma fract_fib_add (m s : ℕ) :
    Int.fract (((Nat.fib m + s : ℕ) : ℝ) * goldenRatio) =
      Int.fract ((s : ℝ) * goldenRatio + (- goldenConj ^ m)) := by
  have h := fibapprox m
  have e : ((Nat.fib m + s : ℕ) : ℝ) * goldenRatio =
      ((s : ℝ) * goldenRatio + (- goldenConj ^ m)) + ((Nat.fib (m + 1) : ℤ) : ℝ) := by
    push_cast; linarith
  rw [e, Int.fract_add_intCast]

lemma exists_small (δ : ℝ) (hδ : 0 < δ) (j : ℕ) : ∃ t : ℕ, |goldenConj| ^ (6 * t + j) < δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ abs_conj_lt
  refine ⟨N, lt_of_le_of_lt ?_ hN⟩
  exact pow_le_pow_of_le_one (abs_nonneg _) abs_conj_lt.le (by omega)

/-- Stability of the threshold test under small nonnegative perturbations. -/
lemma stable_one (y : ℝ) : ∃ δ > 0, ∀ e : ℝ, 0 ≤ e → e < δ →
    ((2 - goldenRatio ≤ Int.fract (y + e)) ↔ (2 - goldenRatio ≤ Int.fract y)) := by
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  have hf0 := Int.fract_nonneg y
  have hf1 := Int.fract_lt_one y
  by_cases h : 2 - goldenRatio ≤ Int.fract y
  · refine ⟨1 - Int.fract y, by linarith, fun e he0 he1 => ?_⟩
    rw [fract_shift y e (by linarith) (by linarith)]
    constructor <;> intro _ <;> linarith
  · rw [not_le] at h
    refine ⟨2 - goldenRatio - Int.fract y, by linarith, fun e he0 he1 => ?_⟩
    rw [fract_shift y e (by linarith) (by linarith)]
    constructor <;> intro hh <;> linarith

lemma stable (n : ℕ) : ∃ δ > 0, ∀ e : ℝ, 0 ≤ e → e < δ → ∀ i < n,
    ((2 - goldenRatio ≤ Int.fract (((2 * i + 1 : ℕ) : ℝ) * goldenRatio + e)) ↔
      (2 - goldenRatio ≤ Int.fract (((2 * i + 1 : ℕ) : ℝ) * goldenRatio))) := by
  induction n with
  | zero => exact ⟨1, one_pos, fun e _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨δ1, hδ1, h1⟩ := ih
    obtain ⟨δ2, hδ2, h2⟩ := stable_one (((2 * n + 1 : ℕ) : ℝ) * goldenRatio)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun e he0 he1 i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact h1 e he0 (lt_of_lt_of_le he1 (min_le_left _ _)) i hi
    · subst hi; exact h2 e he0 (lt_of_lt_of_le he1 (min_le_right _ _))

/-- (A) every prefix of A339052 occurs in A339051. -/
lemma prefix_occurs (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ ∀ i < n,
    A339051 (k - 1 + i) = A339052 i := by
  obtain ⟨δ, hδ, hst⟩ := stable n
  obtain ⟨t, ht⟩ := exists_small δ hδ 1
  set m := 6 * t + 1 with hm
  have hmodd : Odd m := ⟨3 * t, by omega⟩
  have hfodd : ¬ Even (Nat.fib m) := by
    rw [fib_even_iff]; omega
  obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hfodd
  have hneg : goldenConj ^ m < 0 := hmodd.pow_neg goldenConj_neg
  have habs : |goldenConj| ^ m = - goldenConj ^ m := by
    rw [← abs_pow, abs_of_neg hneg]
  refine ⟨q + 2, by omega, fun i hi => ?_⟩
  unfold A339052 A339051
  rw [show 2 * (q + 2 - 1 + i) = Nat.fib m + (2 * i + 1) by omega]
  apply fibWord_congr
  rw [fract_fib_add]
  exact hst (- goldenConj ^ m) (by linarith) (by rw [← habs]; exact ht) i hi

lemma irr_ne (s : ℕ) (hs : s ≠ 0) :
    Int.fract ((s : ℝ) * goldenRatio) ≠ 0 ∧
      Int.fract ((s : ℝ) * goldenRatio) ≠ 2 - goldenRatio := by
  constructor
  · intro h
    have hirr : Irrational ((s : ℝ) * goldenRatio) := goldenRatio_irrational.natCast_mul hs
    apply hirr.ne_int ⌊(s : ℝ) * goldenRatio⌋
    rw [← Int.self_sub_floor] at h; linarith
  · intro h
    have hirr : Irrational (((s + 1 : ℕ) : ℝ) * goldenRatio) :=
      goldenRatio_irrational.natCast_mul (by omega)
    apply hirr.ne_int (⌊(s : ℝ) * goldenRatio⌋ + 2)
    rw [← Int.self_sub_floor] at h; push_cast; linarith

/-- (B) a shift by s >= 1 produces a mismatch at some odd position. -/
lemma mismatch (s : ℕ) (hs : s ≠ 0) : ∃ i : ℕ,
    fibWord (2 * i + 1) ≠ fibWord (2 * i + 1 + s) := by
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  obtain ⟨hy0, hyc⟩ := irr_ne s hs
  set y := Int.fract ((s : ℝ) * goldenRatio) with hy
  have hf0 : 0 ≤ y := Int.fract_nonneg _
  have hf1 : y < 1 := Int.fract_lt_one _
  rcases lt_or_gt_of_ne hyc with hlt | hgt
  · -- y < 2 - phi : use m = 6t+2 (even, with fib m odd)
    have hy0' : 0 < y := lt_of_le_of_ne hf0 (Ne.symm hy0)
    obtain ⟨t, ht⟩ := exists_small (min y (goldenRatio - 1)) (lt_min hy0' (by linarith)) 2
    set m := 6 * t + 2 with hm
    have hmeven : Even m := ⟨3 * t + 1, by omega⟩
    have hfodd : ¬ Even (Nat.fib m) := by rw [fib_even_iff]; omega
    obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.mp hfodd
    have hpos : 0 < goldenConj ^ m := hmeven.pow_pos goldenConj_ne_zero
    have habs : |goldenConj| ^ m = goldenConj ^ m := by
      rw [← abs_pow, abs_of_pos hpos]
    rw [habs] at ht
    have ht1 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 := lt_of_lt_of_le ht (min_le_right _ _)
    refine ⟨i, ?_⟩
    rw [show 2 * i + 1 = Nat.fib m by omega, fibWord_eq, fibWord_eq, fract_even m hmeven (by omega),
      fract_fib_add, fract_shift _ _ (by linarith) (by linarith)]
    rw [if_pos (by linarith), if_neg (by linarith)]
    norm_num
  · -- y > 2 - phi : use m = 6t+1 (odd, with fib m odd)
    obtain ⟨t, ht⟩ := exists_small (min (2 - goldenRatio) (1 - y)) (lt_min (by linarith)
      (by linarith)) 1
    set m := 6 * t + 1 with hm
    have hmodd : Odd m := ⟨3 * t, by omega⟩
    have hfodd : ¬ Even (Nat.fib m) := by rw [fib_even_iff]; omega
    obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.mp hfodd
    have hneg : goldenConj ^ m < 0 := hmodd.pow_neg goldenConj_neg
    have habs : |goldenConj| ^ m = - goldenConj ^ m := by
      rw [← abs_pow, abs_of_neg hneg]
    rw [habs] at ht
    have ht1 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 := lt_of_lt_of_le ht (min_le_right _ _)
    refine ⟨i, ?_⟩
    rw [show 2 * i + 1 = Nat.fib m by omega, fibWord_eq, fibWord_eq, fract_odd m hmodd,
      fract_fib_add, fract_shift _ _ (by linarith) (by linarith)]
    rw [if_neg (by linarith), if_pos (by linarith)]
    norm_num

lemma three_halves_le : (3 : ℝ) / 2 ≤ goldenRatio := by
  rw [goldenRatio]
  have h5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- every start k >= 1 fails at some position. -/
lemma mismatch_start (k : ℕ) (hk : 1 ≤ k) : ∃ i : ℕ,
    A339051 (k - 1 + i) ≠ A339052 i := by
  unfold A339052 A339051
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨0, ?_⟩
    have h1 := one_lt_goldenRatio
    have h2 := goldenRatio_lt_two
    have h3 := three_halves_le
    have hfr : Int.fract (goldenRatio) = goldenRatio - 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, 1, by push_cast; ring⟩
    rw [fibWord_eq, fibWord_eq]
    simp only [mul_zero, add_zero, Nat.cast_zero, zero_mul, Int.fract_zero,
      Nat.cast_one, one_mul, hfr, Nat.sub_self, zero_add]
    rw [if_neg (by linarith), if_pos (by linarith)]
    norm_num
  · obtain ⟨i, hi⟩ := mismatch (2 * k - 3) (by omega)
    refine ⟨i, ?_⟩
    rw [show 2 * (k - 1 + i) = 2 * i + 1 + (2 * k - 3) by omega]
    exact fun h => hi h.symm

/-- (B') for every K there is n such that no k in [1, K] is a start of the first n-block. -/
lemma all_fail (K : ℕ) : ∃ n : ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ K → ∃ i < n,
    A339051 (k - 1 + i) ≠ A339052 i := by
  induction K with
  | zero => exact ⟨0, fun k hk1 hk2 => absurd hk2 (by omega)⟩
  | succ K ih =>
    obtain ⟨n1, h1⟩ := ih
    obtain ⟨i0, hi0⟩ := mismatch_start (K + 1) (by omega)
    refine ⟨n1 + i0 + 1, fun k hk1 hk2 => ?_⟩
    rcases Nat.lt_or_ge k (K + 1) with hk | hk
    · obtain ⟨i, hi, hne⟩ := h1 k hk1 (by omega)
      exact ⟨i, by omega, hne⟩
    · have hkK : k = K + 1 := by omega
      subst hkK
      exact ⟨i0, by omega, hi0⟩

lemma mem (n : ℕ) : 1 ≤ OMA.S_oeis_a339054.a n ∧ ∀ i < n,
    A339051 (OMA.S_oeis_a339054.a n - 1 + i) =
      A339052 i := by
  obtain ⟨k, hk⟩ := prefix_occurs n
  rw [a_eq]
  exact Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ ∀ i < n,
    A339051 (k - 1 + i) = A339052 i}) ⟨k, hk⟩

lemma big (K N : ℕ) : ∃ n, N ≤ n ∧ 1 ≤ n ∧ K < OMA.S_oeis_a339054.a n := by
  obtain ⟨n0, h0⟩ := all_fail K
  refine ⟨n0 + N + 1, by omega, by omega, ?_⟩
  obtain ⟨hm1, hm2⟩ := mem (n0 + N + 1)
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨i, hi, hne⟩ := h0 _ hm1 hcon
  exact hne (hm2 i (by omega))

end OMA.Aux_oeis_a339054

open OMA.S_oeis_a339054 in
theorem OMA.solution : type_of% @OMA.S_oeis_a339054.main := by
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨n, -, hn1, hK⟩ := OMA.Aux_oeis_a339054.big K 0
  exact ⟨a n, ⟨n, Set.mem_Ici.mpr hn1, rfl⟩, hK⟩

-- The statement statements/oeis-a339054.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
