import OMAStatements.S_oeis_a109134

-- Problem: A109134: Decimal expansion of Phi, the real root of the equation 1/x = (x-1)^2.
-- Upstream: formal-conjectures statements/oeis-a109134.lean:0 (declaration OMA.S_oeis_a109134.main)
-- Credit: @Adventure-Works-LLC (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Topology
open Filter PowerSeries Finset

namespace OMA.A109134Proof

open OMA.S_oeis_a109134

/-! ## Section 1: Floor-difference sequence `delta r` and indicator `eps r` -/

noncomputable def aSeq (r : ℝ) (k : ℕ) : ℤ := ⌊((k : ℝ) + 1) * r⌋

noncomputable def delta (r : ℝ) (k : ℕ) : ℤ :=
  if k = 0 then 1 else aSeq r k - aSeq r (k - 1)

noncomputable def eps (r : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ delta r k = 1 then 1 else 0

lemma aSeq_zero {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) : aSeq r 0 = 1 := by
  unfold aSeq
  rw [Int.floor_eq_iff]
  rcases hr with ⟨hr1, hr2⟩
  push_cast
  constructor <;> linarith

lemma delta_eq_one_or_two {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) {k : ℕ} (hk : 1 ≤ k) :
    delta r k = 1 ∨ delta r k = 2 := by
  rcases hr with ⟨hr1, hr2⟩
  unfold delta aSeq
  rw [if_neg (by omega)]
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1 : ℕ) + 1 = k := by omega
    exact_mod_cast this
  rw [hcast]
  set f1 : ℤ := ⌊(k : ℝ) * r⌋
  set f2 : ℤ := ⌊((k : ℝ) + 1) * r⌋
  have hf1_le : (f1 : ℝ) ≤ (k : ℝ) * r := Int.floor_le _
  have hf1_lt : (k : ℝ) * r < (f1 : ℝ) + 1 := Int.lt_floor_add_one _
  have hge : f1 + 1 ≤ f2 := by
    rw [Int.le_floor]; push_cast; linarith
  have hle : f2 ≤ f1 + 2 := by
    have hlt : ((k : ℝ) + 1) * r < ((f1 + 3 : ℤ) : ℝ) := by push_cast; linarith
    have : f2 < f1 + 3 := Int.floor_lt.mpr hlt
    omega
  omega

lemma delta_cast_eq {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) {k : ℕ} (hk : 1 ≤ k) :
    (delta r k : ℝ) = 2 - eps r k := by
  unfold eps
  rcases delta_eq_one_or_two hr hk with h1 | h2
  · simp [hk, h1]; norm_num
  · simp [hk, h2]

lemma eps_zero_or_one (r : ℝ) (k : ℕ) : eps r k = 0 ∨ eps r k = 1 := by
  unfold eps; split_ifs <;> simp

lemma eps_nonneg (r : ℝ) (k : ℕ) : 0 ≤ eps r k := by
  rcases eps_zero_or_one r k with h | h <;> linarith

lemma eps_le_one (r : ℝ) (k : ℕ) : eps r k ≤ 1 := by
  rcases eps_zero_or_one r k with h | h <;> linarith

lemma eps_not_both_one {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (eps r k = 1 ∧ eps r (k + 1) = 1) := by
  rcases hr with ⟨hr1, _⟩
  rintro ⟨h1, h2⟩
  have hd1 : delta r k = 1 := by
    unfold eps at h1; split_ifs at h1 with hc; exact hc.2; norm_num at h1
  have hd2 : delta r (k + 1) = 1 := by
    unfold eps at h2; split_ifs at h2 with hc; exact hc.2; norm_num at h2
  unfold delta aSeq at hd1 hd2
  rw [if_neg (by omega)] at hd1
  rw [if_neg (by omega)] at hd2
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1 : ℕ) + 1 = k := by omega
    exact_mod_cast this
  rw [hcast] at hd1
  simp only [Nat.add_sub_cancel] at hd2
  have hsum : ⌊((k + 1 : ℕ) : ℝ) * r + r⌋ - ⌊(k : ℝ) * r⌋ = 2 := by
    have h1' : (((k + 1 : ℕ) : ℝ) + 1) * r = ((k + 1 : ℕ) : ℝ) * r + r := by ring
    rw [h1'] at hd2
    have h2' : ((k + 1 : ℕ) : ℝ) * r = ((k : ℝ) + 1) * r := by push_cast; ring
    rw [h2'] at hd2 ⊢
    omega
  have hf_le : (⌊(k : ℝ) * r⌋ : ℝ) ≤ (k : ℝ) * r := Int.floor_le _
  have hge : ⌊(k : ℝ) * r⌋ + 3 ≤ ⌊((k + 1 : ℕ) : ℝ) * r + r⌋ := by
    rw [Int.le_floor]; push_cast; linarith
  omega

lemma eps_exists_triple {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) {k : ℕ} (hk : 1 ≤ k) :
    eps r k = 1 ∨ eps r (k + 1) = 1 ∨ eps r (k + 2) = 1 := by
  have hr2 : r < 5 / 3 := hr.2
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2⟩
  have get2 : ∀ m, 1 ≤ m → eps r m ≠ 1 → delta r m = 2 := by
    intro m hm hne
    rcases delta_eq_one_or_two hr hm with hd | hd
    · exfalso; apply hne; unfold eps; simp [hm, hd]
    · exact hd
  have d0 := get2 k hk h0
  have d1 := get2 (k + 1) (by omega) h1
  have d2 := get2 (k + 2) (by omega) h2
  unfold delta aSeq at d0 d1 d2
  rw [if_neg (by omega)] at d0
  rw [if_neg (by omega)] at d1
  rw [if_neg (by omega)] at d2
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1 : ℕ) + 1 = k := by omega
    exact_mod_cast this
  rw [hcast] at d0
  simp only [Nat.add_sub_cancel] at d1
  have hsub2 : k + 2 - 1 = k + 1 := by omega
  rw [hsub2] at d2
  have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  rw [hcast1] at d1 d2
  rw [hcast2] at d2
  have hsum : ⌊((k : ℝ) + 2 + 1) * r⌋ - ⌊(k : ℝ) * r⌋ = 6 := by omega
  have hf_lt : (k : ℝ) * r < (⌊(k : ℝ) * r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlt : ((k : ℝ) + 2 + 1) * r < ((⌊(k : ℝ) * r⌋ + 6 : ℤ) : ℝ) := by push_cast; linarith
  have hfl : ⌊((k : ℝ) + 2 + 1) * r⌋ < ⌊(k : ℝ) * r⌋ + 6 := Int.floor_lt.mpr hlt
  omega

lemma aSeq_small {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) :
    aSeq r 0 = 1 ∧ aSeq r 1 = 3 ∧ aSeq r 2 = 4 ∧ aSeq r 3 = 6 := by
  rcases hr with ⟨hr1, hr2⟩
  refine ⟨aSeq_zero ⟨hr1, hr2⟩, ?_, ?_, ?_⟩ <;>
  · unfold aSeq; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

lemma eps_initial {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) :
    eps r 1 = 0 ∧ eps r 2 = 1 ∧ eps r 3 = 0 := by
  have hs := aSeq_small hr
  refine ⟨?_, ?_, ?_⟩ <;> (unfold eps delta; simp [hs])

lemma eps_four_of_lt {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) (h85 : r < 8 / 5) :
    eps r 4 = 1 ∧ eps r 5 = 0 := by
  have hs := aSeq_small hr
  have ha4 : aSeq r 4 = 7 := by
    unfold aSeq; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hr.1]
  have h4 : eps r 4 = 1 := by unfold eps delta; simp [hs, ha4]
  have h5 : eps r 5 = 0 := by
    rcases eps_zero_or_one r 5 with h | h
    · exact h
    · exfalso; exact eps_not_both_one hr (k := 4) (by omega) ⟨h4, h⟩
  exact ⟨h4, h5⟩

lemma eps_ge_8_5 {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) (h85 : 8 / 5 ≤ r) :
    eps r 4 = 0 ∧ eps r 5 = 1 ∧ eps r 9 = 0 ∧ (eps r 8 = 1 ∨ eps r 10 = 1) := by
  have hs := aSeq_small hr
  have ha4 : aSeq r 4 = 8 := by
    unfold aSeq; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hr.2]
  have h4 : eps r 4 = 0 := by unfold eps delta; simp [hs, ha4]
  have h5 : eps r 5 = 1 := by
    rcases eps_exists_triple hr (k := 3) (by omega) with h3 | h4' | h5'
    · linarith [(eps_initial hr).2.2]
    · linarith
    · exact h5'
  have h9 : eps r 9 = 0 := by
    have ha8 : aSeq r 8 ≤ 14 := by
      unfold aSeq
      have hlt : ((8 : ℕ) : ℝ) * r + r < (15 : ℤ) := by push_cast; linarith [hr.2]
      have heq : (((8 : ℕ) : ℝ) + 1) * r = ((8 : ℕ) : ℝ) * r + r := by ring
      rw [heq]
      have : ⌊((8 : ℕ) : ℝ) * r + r⌋ < 15 := Int.floor_lt.mpr hlt
      omega
    have ha9 : 16 ≤ aSeq r 9 := by
      unfold aSeq; rw [Int.le_floor]; push_cast; linarith
    have hd9 : delta r 9 ≠ 1 := by
      unfold delta
      rw [if_neg (by omega), show (9 : ℕ) - 1 = 8 by rfl]
      omega
    unfold eps; simp [hd9]
  have h810 : eps r 8 = 1 ∨ eps r 10 = 1 := by
    rcases eps_exists_triple hr (k := 8) (by omega) with h8 | h9' | h10
    · exact Or.inl h8
    · linarith
    · exact Or.inr h10
  exact ⟨h4, h5, h9, h810⟩

/-! ## Section 2: Formal power series `M_ps r = (1 - X^2) * (1 + X) * S r` -/

noncomputable def F_ps (r : ℝ) : PowerSeries ℝ := (1 + X) * S r

noncomputable def M_ps (r : ℝ) : PowerSeries ℝ := (1 - X ^ 2) * F_ps r

noncomputable def hSeq (r : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => -2
  | 2 => 0
  | 3 => 0
  | k => (-1 : ℝ) ^ k * (eps r (k - 2) - eps r k)

lemma coeff_S_eq (r : ℝ) (k : ℕ) : coeff k (S r) = (-1 : ℝ) ^ k * (aSeq r k : ℝ) := by
  unfold S aSeq; simp

lemma coeff_F_ps_zero {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) :
    coeff 0 (F_ps r) = 1 := by
  unfold F_ps
  rw [add_mul, one_mul, map_add, coeff_S_eq, aSeq_zero hr, coeff_zero_eq_constantCoeff]
  simp

lemma coeff_F_ps_succ (r : ℝ) (k : ℕ) :
    coeff (k + 1) (F_ps r) = (-1 : ℝ) ^ (k + 1) * (delta r (k + 1) : ℝ) := by
  unfold F_ps
  rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_S_eq, coeff_S_eq]
  unfold delta
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Int.cast_sub, pow_succ]
  ring

lemma coeff_M_ps_eq {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) (k : ℕ) :
    coeff k (M_ps r) = hSeq r k := by
  have hsub : ∀ n : ℕ, coeff n (M_ps r) =
      coeff n (F_ps r) - (if 2 ≤ n then coeff (n - 2) (F_ps r) else 0) := by
    intro n
    unfold M_ps
    rw [sub_mul, one_mul, map_sub]
    congr 1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_X_pow]
    split_ifs with h2
    · rw [Finset.sum_eq_single 2]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; simp only [Finset.mem_range] at hmem; omega
    · apply Finset.sum_eq_zero; intro b hb
      simp only [Finset.mem_range] at hb
      have : b ≠ 2 := by omega
      simp [this]
  rw [hsub]
  have hini := eps_initial hr
  match k with
  | 0 => simp [hSeq, coeff_F_ps_zero hr]
  | 1 =>
    simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, sub_zero, hSeq]
    rw [coeff_F_ps_succ r 0, delta_cast_eq hr (by omega), hini.1]; norm_num
  | 2 =>
    simp only [show 2 ≤ 2 by omega, ↓reduceIte, Nat.sub_self, hSeq]
    rw [coeff_F_ps_succ r 1, delta_cast_eq hr (by omega), hini.2.1, coeff_F_ps_zero hr]; norm_num
  | 3 =>
    simp only [show 2 ≤ 3 by omega, ↓reduceIte, show 3 - 2 = 1 by rfl, hSeq]
    rw [coeff_F_ps_succ r 2, coeff_F_ps_succ r 0, delta_cast_eq hr (by omega),
      delta_cast_eq hr (by omega), hini.2.2, hini.1]; norm_num
  | k + 4 =>
    simp only [show 2 ≤ k + 4 by omega, ↓reduceIte, show k + 4 - 2 = k + 2 by omega, hSeq]
    rw [coeff_F_ps_succ r (k + 3), coeff_F_ps_succ r (k + 1),
      delta_cast_eq hr (by omega), delta_cast_eq hr (by omega)]
    rw [show k + 4 = (k + 2) + 2 by omega, pow_add]
    ring

lemma abs_hSeq_le_one (r : ℝ) (k : ℕ) (hk : 4 ≤ k) : |hSeq r k| ≤ 1 := by
  match k with
  | 0 | 1 | 2 | 3 => omega
  | k + 4 =>
    simp only [hSeq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [show k + 4 - 2 = k + 2 by omega, abs_le]
    have h1 := eps_nonneg r (k + 2); have h2 := eps_le_one r (k + 2)
    have h3 := eps_nonneg r (k + 4); have h4 := eps_le_one r (k + 4)
    constructor <;> linarith

lemma abs_hSeq_le_two (r : ℝ) (k : ℕ) : |hSeq r k| ≤ 2 := by
  match k with
  | 0 => simp [hSeq]
  | 1 => simp [hSeq]
  | 2 => simp [hSeq]
  | 3 => simp [hSeq]
  | k + 4 => linarith [abs_hSeq_le_one r (k + 4) (by omega)]

/-! ## Section 3: Real function `Mfun r x` and root `x0 ∈ [1/2, 3/5]` -/

noncomputable def Mfun (r x : ℝ) : ℝ := ∑' k : ℕ, hSeq r k * x ^ k

lemma summable_hSeq_mul_pow (r : ℝ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ => ‖hSeq r k * x ^ k‖) := by
  have hgeom : Summable (fun k : ℕ => 2 * |x| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (abs_hSeq_le_two r k) (by positivity)

lemma continuousOn_Mfun (r : ℝ) : ContinuousOn (Mfun r) (Set.Icc (0 : ℝ) (3 / 5)) := by
  have hbound : Summable (fun k : ℕ => 2 * (3 / 5 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hu : TendstoUniformlyOn (fun N x => ∑ k ∈ Finset.range N, hSeq r k * x ^ k)
      (Mfun r) atTop (Set.Icc (0 : ℝ) (3 / 5)) := by
    refine tendstoUniformlyOn_tsum_nat hbound (fun k x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
    exact mul_le_mul (abs_hSeq_le_two r k) (pow_le_pow_left₀ hx.1 hx.2 k) (pow_nonneg hx.1 k) (by norm_num)
  exact hu.continuousOn (Eventually.of_forall fun N =>
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (continuousOn_pow k)).frequently

lemma Mfun_eq_eps_tail {r x : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) (hx : |x| < 1) :
    Mfun r x = 1 - 2 * x + x ^ 4 -
      (1 - x ^ 2) * ∑' j : ℕ, (-1 : ℝ) ^ (j + 4) * eps r (j + 4) * x ^ (j + 4) := by
  have hs_h := (summable_hSeq_mul_pow r hx).of_norm
  have hsplit := hs_h.sum_add_tsum_nat_add 4
  rw [Mfun, ← hsplit]
  have hfirst : ∑ i ∈ Finset.range 4, hSeq r i * x ^ i = 1 - 2 * x := by
    simp [Finset.sum_range_succ, hSeq]; ring
  rw [hfirst]
  have hs_eps : ∀ m : ℕ, Summable (fun j : ℕ => (-1 : ℝ) ^ (j + m) * eps r (j + m) * x ^ (j + m)) := by
    intro m
    refine Summable.of_norm ?_
    have hgeom : Summable (fun j : ℕ => |x| ^ m * |x| ^ j) :=
      (summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left (|x| ^ m)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (eps_nonneg r _), abs_pow, pow_add, mul_comm (|x| ^ j)]
    have hle := mul_le_mul_of_nonneg_right (eps_le_one r (j + m)) (by positivity : 0 ≤ |x| ^ m * |x| ^ j)
    linarith
  have hterm : (fun j : ℕ => hSeq r (j + 4) * x ^ (j + 4)) =
      (fun j : ℕ => x ^ 2 * ((-1 : ℝ) ^ (j + 2) * eps r (j + 2) * x ^ (j + 2)) -
        (-1 : ℝ) ^ (j + 4) * eps r (j + 4) * x ^ (j + 4)) := by
    ext j
    have hpow : (-1 : ℝ) ^ (j + 4) = (-1 : ℝ) ^ (j + 2) := by
      rw [show j + 4 = (j + 2) + 2 by omega, pow_add]; ring
    have hxpow : x ^ (j + 4) = x ^ 2 * x ^ (j + 2) := by
      rw [show j + 4 = (j + 2) + 2 by omega, pow_add]; ring
    simp only [hSeq, Nat.add_sub_cancel_right]
    rw [show j + 4 - 2 = j + 2 by omega, hpow, hxpow]; ring
  rw [hterm, Summable.tsum_sub ((hs_eps 2).mul_left (x ^ 2)) (hs_eps 4), tsum_mul_left]
  have hshift := (hs_eps 2).sum_add_tsum_nat_add 2
  have hsum2 : ∑ i ∈ Finset.range 2, (-1 : ℝ) ^ (i + 2) * eps r (i + 2) * x ^ (i + 2) = x ^ 2 := by
    have hini := eps_initial hr
    simp [Finset.sum_range_succ, hini.2.1, hini.2.2]
  rw [← hshift, hsum2]
  have h4eq : (∑' i : ℕ, (-1 : ℝ) ^ (i + 2 + 2) * eps r (i + 2 + 2) * x ^ (i + 2 + 2)) =
      (∑' j : ℕ, (-1 : ℝ) ^ (j + 4) * eps r (j + 4) * x ^ (j + 4)) := rfl
  rw [h4eq]; ring

lemma tsum_even_geom {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑' t : ℕ, x ^ (2 * (t + m)) = x ^ (2 * m) / (1 - x ^ 2) := by
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hrew : (fun t : ℕ => x ^ (2 * (t + m))) = fun t : ℕ => x ^ (2 * m) * (x ^ 2) ^ t := by
    ext t; rw [mul_add, pow_add, pow_mul, mul_comm]
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg x) hx2, ← div_eq_mul_inv]

lemma tsum_odd_geom {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑' t : ℕ, x ^ (2 * (t + m) + 1) = x ^ (2 * m + 1) / (1 - x ^ 2) := by
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hrew : (fun t : ℕ => x ^ (2 * (t + m) + 1)) = fun t : ℕ => x ^ (2 * m + 1) * (x ^ 2) ^ t := by
    ext t; rw [show 2 * (t + m) + 1 = (2 * m + 1) + 2 * t by omega, pow_add, pow_mul]
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg x) hx2, ← div_eq_mul_inv]

lemma tsum_if_even (f : ℕ → ℝ) :
    (∑' j : ℕ, if Even j then f j else 0) = ∑' t : ℕ, f (2 * t) := by
  symm
  have h := Function.Injective.tsum_eq (f := fun j => if Even j then f j else 0)
    (g := fun t : ℕ => 2 * t) (fun a b h => by dsimp only at h; omega) (fun j hj => by
      simp only [Function.mem_support, ne_eq] at hj
      have hev : Even j := by by_contra hne; simp [hne] at hj
      rcases hev with ⟨t, rfl⟩
      exact ⟨t, by dsimp only; omega⟩)
  simpa using h

lemma tsum_if_odd (f : ℕ → ℝ) :
    (∑' j : ℕ, if Odd j then f j else 0) = ∑' t : ℕ, f (2 * t + 1) := by
  symm
  have h := Function.Injective.tsum_eq (f := fun j => if Odd j then f j else 0)
    (g := fun t : ℕ => 2 * t + 1) (fun a b h => by dsimp only at h; omega) (fun j hj => by
      simp only [Function.mem_support, ne_eq] at hj
      have hodd : Odd j := by by_contra hne; simp [hne] at hj
      rcases hodd with ⟨t, rfl⟩
      exact ⟨t, rfl⟩)
  simpa using h

lemma eps_tail_upper (r : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' j : ℕ, (-1 : ℝ) ^ (j + 4) * eps r (j + 4) * x ^ (j + 4) ≤ x ^ 4 / (1 - x ^ 2) := by
  have hdom : Summable (fun j : ℕ => if Even j then x ^ (j + 4) else 0) := by
    have hgeom : Summable (fun j : ℕ => x ^ 4 * x ^ j) :=
      (summable_geometric_of_lt_one hx0 hx1).mul_left (x ^ 4)
    refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) (fun j => ?_) hgeom
    split_ifs
    · rw [pow_add, mul_comm]
    · positivity
  have hs : Summable (fun j : ℕ => (-1 : ℝ) ^ (j + 4) * eps r (j + 4) * x ^ (j + 4)) := by
    refine Summable.of_norm ?_
    have hgeom : Summable (fun j : ℕ => x ^ 4 * x ^ j) :=
      (summable_geometric_of_lt_one hx0 hx1).mul_left (x ^ 4)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (eps_nonneg r _), abs_pow, abs_of_nonneg hx0, pow_add, mul_comm (x ^ j)]
    exact mul_le_of_le_one_left (by positivity) (eps_le_one r _)
  have hle : ∑' j : ℕ, (-1 : ℝ) ^ (j + 4) * eps r (j + 4) * x ^ (j + 4) ≤
      ∑' j : ℕ, (if Even j then x ^ (j + 4) else 0) := by
    refine Summable.tsum_le_tsum (fun j => ?_) hs hdom
    split_ifs with hev
    · rcases hev with ⟨t, rfl⟩
      have h1 : (-1 : ℝ) ^ (t + t + 4) = 1 := by
        rw [show t + t + 4 = 2 * (t + 2) by omega, pow_mul]; norm_num
      rw [h1, one_mul]
      exact mul_le_of_le_one_left (by positivity) (eps_le_one r _)
    · rw [Nat.not_even_iff_odd] at hev
      rcases hev with ⟨t, rfl⟩
      have h1 : (-1 : ℝ) ^ (2 * t + 1 + 4) = -1 := by
        rw [show 2 * t + 1 + 4 = 2 * (t + 2) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [h1, neg_one_mul]
      have : 0 ≤ eps r (2 * t + 1 + 4) * x ^ (2 * t + 1 + 4) :=
        mul_nonneg (eps_nonneg r _) (by positivity)
      linarith
  have heven_sum : ∑' j : ℕ, (if Even j then x ^ (j + 4) else 0) = x ^ 4 / (1 - x ^ 2) := by
    rw [tsum_if_even]
    have hsum_t := tsum_even_geom hx0 hx1 2
    rw [show 2 * 2 = 4 by rfl] at hsum_t
    exact hsum_t
  linarith

lemma eps_tail_lower_from {r x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    -(x ^ (2 * m + 1) / (1 - x ^ 2)) ≤
      ∑' j : ℕ, (-1 : ℝ) ^ (j + (2 * m + 1)) * eps r (j + (2 * m + 1)) * x ^ (j + (2 * m + 1)) := by
  have hdom : Summable (fun j : ℕ => if Even j then -(x ^ (j + (2 * m + 1))) else 0) := by
    have hgeom : Summable (fun j : ℕ => x ^ (2 * m + 1) * x ^ j) :=
      (summable_geometric_of_lt_one hx0 hx1).mul_left (x ^ (2 * m + 1))
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom
    split_ifs
    · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), pow_add, mul_comm]
    · simp; positivity
  have hs : Summable (fun j : ℕ =>
      (-1 : ℝ) ^ (j + (2 * m + 1)) * eps r (j + (2 * m + 1)) * x ^ (j + (2 * m + 1))) := by
    refine Summable.of_norm ?_
    have hgeom : Summable (fun j : ℕ => x ^ (2 * m + 1) * x ^ j) :=
      (summable_geometric_of_lt_one hx0 hx1).mul_left (x ^ (2 * m + 1))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (eps_nonneg r _), abs_pow, abs_of_nonneg hx0, pow_add, mul_comm (x ^ j)]
    exact mul_le_of_le_one_left (by positivity) (eps_le_one r _)
  have hle : ∑' j : ℕ, (if Even j then -(x ^ (j + (2 * m + 1))) else 0) ≤
      ∑' j : ℕ, (-1 : ℝ) ^ (j + (2 * m + 1)) * eps r (j + (2 * m + 1)) * x ^ (j + (2 * m + 1)) := by
    refine Summable.tsum_le_tsum (fun j => ?_) hdom hs
    split_ifs with hev
    · rcases hev with ⟨t, rfl⟩
      have h1 : (-1 : ℝ) ^ (t + t + (2 * m + 1)) = -1 := by
        rw [show t + t + (2 * m + 1) = 2 * (t + m) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [h1, neg_one_mul]
      have := mul_le_of_le_one_left (by positivity : 0 ≤ x ^ (t + t + (2 * m + 1)))
        (eps_le_one r (t + t + (2 * m + 1)))
      linarith
    · rw [Nat.not_even_iff_odd] at hev
      rcases hev with ⟨t, rfl⟩
      have h1 : (-1 : ℝ) ^ (2 * t + 1 + (2 * m + 1)) = 1 := by
        rw [show 2 * t + 1 + (2 * m + 1) = 2 * (t + m + 1) by omega, pow_mul]; norm_num
      rw [h1, one_mul]
      exact mul_nonneg (eps_nonneg r _) (by positivity)
  have hodd_sum : ∑' j : ℕ, (if Even j then -(x ^ (j + (2 * m + 1))) else 0) =
      -(x ^ (2 * m + 1) / (1 - x ^ 2)) := by
    rw [tsum_if_even, tsum_neg, ← tsum_odd_geom hx0 hx1 m]
    congr 1; congr 1; ext t; congr 1; omega
  linarith

lemma Mfun_half_nonneg {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) :
    0 ≤ Mfun r (1 / 2) := by
  rw [Mfun_eq_eps_tail hr (by norm_num)]
  have hup := eps_tail_upper r (x := 1 / 2) (by norm_num) (by norm_num)
  linarith

lemma Mfun_three_fifths_neg {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) :
    Mfun r (3 / 5) < 0 := by
  rw [Mfun_eq_eps_tail hr (by norm_num)]
  have hs : Summable (fun j : ℕ => (-1 : ℝ) ^ (j + 4) * eps r (j + 4) * (3 / 5 : ℝ) ^ (j + 4)) := by
    refine Summable.of_norm ?_
    have hgeom : Summable (fun j : ℕ => (3 / 5 : ℝ) ^ 4 * (3 / 5 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (eps_nonneg r _), abs_pow, abs_of_nonneg (by norm_num), pow_add, mul_comm ((3 / 5 : ℝ) ^ j)]
    exact mul_le_of_le_one_left (by positivity) (eps_le_one r _)
  suffices htail : (-11 / 100 : ℝ) <
      ∑' j : ℕ, (-1 : ℝ) ^ (j + 4) * eps r (j + 4) * (3 / 5 : ℝ) ^ (j + 4) by
    linarith
  by_cases h85 : r < 8 / 5
  · have ⟨h4, h5⟩ := eps_four_of_lt hr h85
    have hsplit := hs.sum_add_tsum_nat_add 3
    rw [← hsplit]
    have hhead : ∑ i ∈ Finset.range 3, (-1 : ℝ) ^ (i + 4) * eps r (i + 4) * (3 / 5 : ℝ) ^ (i + 4) ≥
        (3 / 5 : ℝ) ^ 4 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h4, h5]
      have h6 := eps_nonneg r 6
      have hpow6 : (-1 : ℝ) ^ (2 + 4) = 1 := by norm_num
      have hpow4 : (-1 : ℝ) ^ (0 + 4) = 1 := by norm_num
      nlinarith
    have hlo := eps_tail_lower_from (r := r) (x := 3 / 5) (by norm_num) (by norm_num) 3
    have hshift_eq : (∑' i : ℕ, (-1 : ℝ) ^ (i + 3 + 4) * eps r (i + 3 + 4) * (3 / 5 : ℝ) ^ (i + 3 + 4)) =
        ∑' j : ℕ, (-1 : ℝ) ^ (j + (2 * 3 + 1)) * eps r (j + (2 * 3 + 1)) * (3 / 5 : ℝ) ^ (j + (2 * 3 + 1)) := rfl
    rw [hshift_eq]
    norm_num at hlo hhead
    linarith
  · push Not at h85
    have ⟨h4, h5, h9, h810⟩ := eps_ge_8_5 hr h85
    have hsplit := hs.sum_add_tsum_nat_add 7
    rw [← hsplit]
    have h6 := eps_nonneg r 6
    have h7 := eps_le_one r 7
    have h8 := eps_nonneg r 8
    have h10 := eps_nonneg r 10
    have hhead : ∑ i ∈ Finset.range 7, (-1 : ℝ) ^ (i + 4) * eps r (i + 4) * (3 / 5 : ℝ) ^ (i + 4) ≥
        -((3 / 5 : ℝ) ^ 5) - (3 / 5 : ℝ) ^ 7 + (3 / 5 : ℝ) ^ 10 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h4, h5, h9]
      rcases h810 with h8eq | h10eq
      · rw [h8eq]; norm_num at *; linarith
      · rw [h10eq]; norm_num at *; linarith
    have hlo := eps_tail_lower_from (r := r) (x := 3 / 5) (by norm_num) (by norm_num) 5
    have hshift_eq : (∑' i : ℕ, (-1 : ℝ) ^ (i + 7 + 4) * eps r (i + 7 + 4) * (3 / 5 : ℝ) ^ (i + 7 + 4)) =
        ∑' j : ℕ, (-1 : ℝ) ^ (j + (2 * 5 + 1)) * eps r (j + (2 * 5 + 1)) * (3 / 5 : ℝ) ^ (j + (2 * 5 + 1)) := rfl
    rw [hshift_eq]
    norm_num at hlo hhead
    linarith

lemma exists_root_Mfun {r : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3)) :
    ∃ x0 ∈ Set.Icc (1 / 2 : ℝ) (3 / 5), Mfun r x0 = 0 := by
  have hcont : ContinuousOn (Mfun r) (Set.Icc (1 / 2 : ℝ) (3 / 5)) :=
    (continuousOn_Mfun r).mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  have hmem : (0 : ℝ) ∈ Set.Icc (Mfun r (3 / 5)) (Mfun r (1 / 2)) :=
    ⟨(Mfun_three_fifths_neg hr).le, Mfun_half_nonneg hr⟩
  exact intermediate_value_Icc' (by norm_num) hcont hmem

/-! ## Section 4: Exact factorization `M_ps r = (1 - C (x0⁻¹) * X) * H_ps r x0` and `ℓ¹_ρ` bound -/

noncomputable def uSeq (r x0 : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else -(∑' m : ℕ, hSeq r (n + m + 1) * x0 ^ (m + 1))

noncomputable def H_ps (r x0 : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (uSeq r x0)

lemma summable_hSeq_shift (r : ℝ) (n : ℕ) {x0 : ℝ} (hx0 : |x0| < 1) :
    Summable (fun m : ℕ => hSeq r (n + m + 1) * x0 ^ (m + 1)) := by
  refine Summable.of_norm ?_
  have hgeom : Summable (fun m : ℕ => 2 * |x0| * |x0| ^ m) :=
    (summable_geometric_of_lt_one (abs_nonneg x0) hx0).mul_left (2 * |x0|)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ']
  have := mul_le_mul_of_nonneg_right (abs_hSeq_le_two r (n + m + 1)) (by positivity : 0 ≤ |x0| * |x0| ^ m)
  linarith

lemma uSeq_recurrence {r x0 : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3))
    (hx0_pos : 0 < x0) (hx0_lt : x0 < 1) (hroot : Mfun r x0 = 0) (k : ℕ) :
    uSeq r x0 (k + 1) - x0⁻¹ * uSeq r x0 k = hSeq r (k + 1) := by
  have hxabs : |x0| < 1 := by rwa [abs_of_pos hx0_pos]
  cases k with
  | zero =>
    simp only [uSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add, mul_one]
    have hs := (summable_hSeq_mul_pow r hxabs).of_norm
    have hsplit := hs.sum_add_tsum_nat_add 2
    rw [Mfun, ← hsplit] at hroot
    have hhead : ∑ i ∈ Finset.range 2, hSeq r i * x0 ^ i = 1 + hSeq r 1 * x0 := by
      simp [Finset.sum_range_succ, hSeq]
    rw [hhead] at hroot
    have htail_eq : ∑' m : ℕ, hSeq r (1 + m + 1) * x0 ^ (m + 1) =
        x0⁻¹ * ∑' m : ℕ, hSeq r (m + 2) * x0 ^ (m + 2) := by
      rw [← tsum_mul_left]
      congr 1; ext m
      rw [show 1 + m + 1 = m + 2 by omega, show x0 ^ (m + 2) = x0 * x0 ^ (m + 1) by rw [pow_succ']]
      field_simp [hx0_pos.ne']
    rw [htail_eq]
    have : ∑' m : ℕ, hSeq r (m + 2) * x0 ^ (m + 2) = -(1 + hSeq r 1 * x0) := by linarith
    rw [this]; field_simp [hx0_pos.ne']; ring
  | succ k =>
    simp only [uSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hs := summable_hSeq_shift r (k + 1) hxabs
    have hsplit := hs.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, zero_add, pow_one] at hsplit
    have hmul : x0⁻¹ * ∑' m : ℕ, hSeq r (k + 1 + m + 1) * x0 ^ (m + 1) =
        hSeq r (k + 2) + ∑' m : ℕ, hSeq r (k + 2 + m + 1) * x0 ^ (m + 1) := by
      rw [← hsplit, mul_add, ← tsum_mul_left]
      congr 1
      · field_simp [hx0_pos.ne']
      · congr 1; ext m
        rw [show k + 1 + (m + 1) + 1 = k + 2 + m + 1 by omega, pow_succ']
        field_simp [hx0_pos.ne']
    linarith

lemma M_ps_eq_factor {r x0 : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3))
    (hx0_pos : 0 < x0) (hx0_lt : x0 < 1) (hroot : Mfun r x0 = 0) :
    (1 - C x0⁻¹ * X) * H_ps r x0 = M_ps r := by
  ext k
  rw [coeff_M_ps_eq hr k, sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  cases k with
  | zero =>
    rw [coeff_zero_eq_constantCoeff]
    simp [H_ps, uSeq, hSeq]
  | succ k =>
    rw [coeff_succ_X_mul]
    simp only [H_ps, coeff_mk]
    exact uSeq_recurrence hr hx0_pos hx0_lt hroot k

/-! ## Section 5: Explicit bound on `|uSeq r x0 n|` and `ℓ¹_ρ` norm `< 95/100` -/

lemma uSeq_small {r x0 : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3))
    (hx0_pos : 0 < x0) (hx0_lt : x0 < 1) (hroot : Mfun r x0 = 0) :
    uSeq r x0 1 = x0⁻¹ - 2 ∧
    uSeq r x0 2 = x0⁻¹ * (x0⁻¹ - 2) ∧
    uSeq r x0 3 = x0⁻¹ ^ 2 * (x0⁻¹ - 2) := by
  have r0 := uSeq_recurrence hr hx0_pos hx0_lt hroot 0
  have r1 := uSeq_recurrence hr hx0_pos hx0_lt hroot 1
  have r2 := uSeq_recurrence hr hx0_pos hx0_lt hroot 2
  have hu0 : uSeq r x0 0 = 1 := by simp [uSeq]
  simp only [hSeq, hu0, mul_one, Nat.zero_add, show (1 : ℕ) + 1 = 2 by rfl, show (2 : ℕ) + 1 = 3 by rfl] at r0 r1 r2
  have hu1 : uSeq r x0 1 = x0⁻¹ - 2 := by linarith
  have hu2 : uSeq r x0 2 = x0⁻¹ * (x0⁻¹ - 2) := by rw [← hu1]; linarith
  have hu3 : uSeq r x0 3 = x0⁻¹ ^ 2 * (x0⁻¹ - 2) := by rw [sq, mul_assoc, ← hu2]; linarith
  exact ⟨hu1, hu2, hu3⟩

lemma abs_uSeq_ge_four {r x0 : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3))
    (hx0_lo : 1 / 2 ≤ x0) (hx0_hi : x0 ≤ 3 / 5) {n : ℕ} (hn : 4 ≤ n) :
    |uSeq r x0 n| ≤ x0 + x0 ^ 2 := by
  have hx0_pos : 0 < x0 := by linarith
  have hx0_lt : x0 < 1 := by linarith
  have h1mx2 : 0 < 1 - x0 ^ 2 := by nlinarith
  have hs_eps : ∀ d : ℕ, Summable (fun m : ℕ => (-1 : ℝ) ^ (m + 1) * eps r (d + m) * x0 ^ (m + 1)) := by
    intro d
    refine Summable.of_norm ?_
    have hgeom : Summable (fun m : ℕ => x0 * x0 ^ m) :=
      (summable_geometric_of_lt_one hx0_pos.le hx0_lt).mul_left x0
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (eps_nonneg r _), abs_pow, abs_of_nonneg hx0_pos.le, pow_succ']
    exact mul_le_of_le_one_left (by positivity) (eps_le_one r _)
  set T : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * eps r (n + 1 + m) * x0 ^ (m + 1)
  have hu_eq : uSeq r x0 n = (-1 : ℝ) ^ n * ((1 - x0 ^ 2) * T + eps r (n - 1) * x0 - eps r n * x0 ^ 2) := by
    unfold uSeq
    rw [if_neg (by omega)]
    have hterm : (fun m : ℕ => hSeq r (n + m + 1) * x0 ^ (m + 1)) =
        fun m : ℕ => (-1 : ℝ) ^ n * (((-1 : ℝ) ^ (m + 1) * eps r (n - 1 + m) * x0 ^ (m + 1)) -
          ((-1 : ℝ) ^ (m + 1) * eps r (n + 1 + m) * x0 ^ (m + 1))) := by
      ext m
      have hge4 : 4 ≤ n + m + 1 := by omega
      have hmatch : hSeq r (n + m + 1) =
          (-1 : ℝ) ^ (n + m + 1) * (eps r (n - 1 + m) - eps r (n + 1 + m)) := by
        obtain ⟨t, ht⟩ : ∃ t, n + m + 1 = t + 4 := ⟨n + m + 1 - 4, by omega⟩
        rw [ht]
        simp only [hSeq]
        rw [show t + 4 - 2 = n - 1 + m by omega, show t + 4 = n + 1 + m by omega]
      rw [hmatch, show n + m + 1 = n + (m + 1) by omega, pow_add]; ring
    rw [hterm, tsum_mul_left, Summable.tsum_sub (hs_eps (n - 1)) (hs_eps (n + 1))]
    have hsplit := (hs_eps (n - 1)).sum_add_tsum_nat_add 2
    rw [← hsplit]
    have hhead : ∑ i ∈ Finset.range 2, (-1 : ℝ) ^ (i + 1) * eps r (n - 1 + i) * x0 ^ (i + 1) =
        -(eps r (n - 1) * x0) + eps r n * x0 ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        show n - 1 + 1 = n by omega]
      ring
    have htail_eq : ∑' i : ℕ, (-1 : ℝ) ^ (i + 2 + 1) * eps r (n - 1 + (i + 2)) * x0 ^ (i + 2 + 1) =
        x0 ^ 2 * T := by
      rw [← tsum_mul_left]
      congr 1; ext i
      rw [show n - 1 + (i + 2) = n + 1 + i by omega,
          show i + 2 + 1 = (i + 1) + 2 by omega, pow_add (-1 : ℝ), pow_add x0]
      ring
    rw [hhead, htail_eq]; ring
  -- Bound -x0 ≤ (1 - x0^2) * T ≤ x0^2
  have hT_ub : T ≤ x0 ^ 2 / (1 - x0 ^ 2) := by
    have hdom : Summable (fun m : ℕ => if Odd m then x0 ^ (m + 1) else 0) := by
      have hgeom : Summable (fun m : ℕ => x0 * x0 ^ m) :=
        (summable_geometric_of_lt_one hx0_pos.le hx0_lt).mul_left x0
      refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_) hgeom
      split_ifs
      · rw [pow_succ']
      · positivity
    have hle : T ≤ ∑' m : ℕ, (if Odd m then x0 ^ (m + 1) else 0) := by
      refine Summable.tsum_le_tsum (fun m => ?_) (hs_eps (n + 1)) hdom
      split_ifs with hodd
      · rcases hodd with ⟨t, rfl⟩
        have h1 : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
          rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
        rw [h1, one_mul]
        exact mul_le_of_le_one_left (by positivity) (eps_le_one r _)
      · rw [Nat.not_odd_iff_even] at hodd
        rcases hodd with ⟨t, rfl⟩
        have h1 : (-1 : ℝ) ^ (t + t + 1) = -1 := by
          rw [show t + t + 1 = 2 * t + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [h1, neg_one_mul]
        have : 0 ≤ eps r (n + 1 + (t + t)) * x0 ^ (t + t + 1) :=
          mul_nonneg (eps_nonneg r _) (by positivity)
        linarith
    have heq : ∑' m : ℕ, (if Odd m then x0 ^ (m + 1) else 0) = x0 ^ 2 / (1 - x0 ^ 2) := by
      rw [tsum_if_odd]
      have hsum_t := tsum_even_geom hx0_pos.le hx0_lt 1
      rw [mul_one] at hsum_t
      exact hsum_t
    linarith
  have hT_lb : -(x0 / (1 - x0 ^ 2)) ≤ T := by
    have hdom : Summable (fun m : ℕ => if Even m then -(x0 ^ (m + 1)) else 0) := by
      have hgeom : Summable (fun m : ℕ => x0 * x0 ^ m) :=
        (summable_geometric_of_lt_one hx0_pos.le hx0_lt).mul_left x0
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
      split_ifs
      · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), pow_succ']
      · simp; positivity
    have hle : ∑' m : ℕ, (if Even m then -(x0 ^ (m + 1)) else 0) ≤ T := by
      refine Summable.tsum_le_tsum (fun m => ?_) hdom (hs_eps (n + 1))
      split_ifs with hev
      · rcases hev with ⟨t, rfl⟩
        have h1 : (-1 : ℝ) ^ (t + t + 1) = -1 := by
          rw [show t + t + 1 = 2 * t + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [h1, neg_one_mul]
        have := mul_le_of_le_one_left (by positivity : 0 ≤ x0 ^ (t + t + 1)) (eps_le_one r (n + 1 + (t + t)))
        linarith
      · rw [Nat.not_even_iff_odd] at hev
        rcases hev with ⟨t, rfl⟩
        have h1 : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
          rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
        rw [h1, one_mul]
        exact mul_nonneg (eps_nonneg r _) (by positivity)
    have heq : ∑' m : ℕ, (if Even m then -(x0 ^ (m + 1)) else 0) = -(x0 / (1 - x0 ^ 2)) := by
      rw [tsum_if_even, tsum_neg]
      have hsum_t := tsum_odd_geom hx0_pos.le hx0_lt 0
      simp only [add_zero, mul_zero, zero_add, pow_one] at hsum_t
      rw [hsum_t]
    linarith
  have hMT_ub : (1 - x0 ^ 2) * T ≤ x0 ^ 2 := by
    have := mul_le_mul_of_nonneg_left hT_ub h1mx2.le
    rwa [mul_div_cancel₀ _ h1mx2.ne'] at this
  have hMT_lb : -x0 ≤ (1 - x0 ^ 2) * T := by
    have := mul_le_mul_of_nonneg_left hT_lb h1mx2.le
    rw [mul_neg, mul_div_cancel₀ _ h1mx2.ne'] at this
    exact this
  rw [hu_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
  rcases eps_zero_or_one r (n - 1) with h1 | h1 <;> rcases eps_zero_or_one r n with h2 | h2
  · rw [h1, h2]; constructor <;> nlinarith
  · rw [h1, h2]; constructor <;> nlinarith
  · rw [h1, h2]; constructor <;> nlinarith
  · exfalso
    have hnb := eps_not_both_one hr (k := n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hnb
    exact hnb ⟨h1, h2⟩

lemma uSeq_l1_norm_lt_one {r x0 : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3))
    (hx0_lo : 1 / 2 ≤ x0) (hx0_hi : x0 ≤ 3 / 5) (hroot : Mfun r x0 = 0) :
    let ρ := x0 + 1 / 500
    Summable (fun n : ℕ => |uSeq r x0 n| * ρ ^ n) ∧
    ∑' n : ℕ, |uSeq r x0 (n + 1)| * ρ ^ (n + 1) ≤ 95 / 100 := by
  intro ρ
  have hx0_pos : 0 < x0 := by linarith
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_hi : ρ ≤ 301 / 500 := by dsimp only [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by linarith
  have hsum_tail : Summable (fun n : ℕ => |uSeq r x0 (n + 4)| * ρ ^ (n + 4)) := by
    have hgeom : Summable (fun n : ℕ => (x0 + x0 ^ 2) * ρ ^ 4 * ρ ^ n) :=
      (summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hgeom
    rw [pow_add, mul_comm (ρ ^ n), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_uSeq_ge_four hr hx0_lo hx0_hi (by omega)) (by positivity))
      (by positivity)
  have hsum_all : Summable (fun n : ℕ => |uSeq r x0 n| * ρ ^ n) :=
    (summable_nat_add_iff 4).mp hsum_tail
  refine ⟨hsum_all, ?_⟩
  have hsum1 : Summable (fun n : ℕ => |uSeq r x0 (n + 1)| * ρ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_all
  have hsplit := hsum1.sum_add_tsum_nat_add 3
  rw [← hsplit]
  -- Bound the first 3 terms (n = 1, 2, 3)
  have ⟨hu1, hu2, hu3⟩ := uSeq_small hr hx0_pos (by linarith) hroot
  have hinv_le : x0⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hx0_pos]; linarith
  have hinv_ge : 5 / 3 ≤ x0⁻¹ := by
    rw [show (5 / 3 : ℝ) = (3 / 5 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hx0_pos hx0_hi
  have hdiff_nn : 0 ≤ 2 - x0⁻¹ := by linarith
  have hdiff_le : 2 - x0⁻¹ ≤ 1 / 3 := by linarith
  have hratio_le : x0⁻¹ * ρ ≤ 251 / 250 := by
    have h1 : x0⁻¹ * ρ = 1 + x0⁻¹ / 500 := by dsimp only [ρ]; field_simp [hx0_pos.ne']
    linarith
  have ha1 : |uSeq r x0 1| = 2 - x0⁻¹ := by rw [hu1, abs_of_nonpos (by linarith)]; ring
  have ha2 : |uSeq r x0 2| = x0⁻¹ * (2 - x0⁻¹) := by
    rw [hu2, abs_mul, abs_of_pos (inv_pos.mpr hx0_pos), abs_of_nonpos (by linarith)]; ring
  have ha3 : |uSeq r x0 3| = x0⁻¹ ^ 2 * (2 - x0⁻¹) := by
    rw [hu3, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hx0_pos) 2), abs_of_nonpos (by linarith)]; ring
  have hhead : ∑ i ∈ Finset.range 3, |uSeq r x0 (i + 1)| * ρ ^ (i + 1) ≤ 61 / 100 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha1, ha2, ha3]
    have hfac : (2 - x0⁻¹) * ρ ^ 1 + x0⁻¹ * (2 - x0⁻¹) * ρ ^ 2 + x0⁻¹ ^ 2 * (2 - x0⁻¹) * ρ ^ 3 =
        (2 - x0⁻¹) * ρ * (1 + (x0⁻¹ * ρ) + (x0⁻¹ * ρ) ^ 2) := by ring
    rw [hfac]
    have h1 : (2 - x0⁻¹) * ρ ≤ (1 / 3) * (301 / 500) :=
      mul_le_mul hdiff_le hρ_hi hρ_pos.le (by norm_num)
    have h2 : 1 + x0⁻¹ * ρ + (x0⁻¹ * ρ) ^ 2 ≤ 1 + 251 / 250 + (251 / 250 : ℝ) ^ 2 := by
      have hsq : (x0⁻¹ * ρ) ^ 2 ≤ (251 / 250 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hratio_le 2
      linarith
    have hprod := mul_le_mul h1 h2 (by positivity) (by norm_num)
    linarith [show (1 / 3 : ℝ) * (301 / 500) * (1 + 251 / 250 + (251 / 250) ^ 2) ≤ 61 / 100 by norm_num]
  -- Bound the tail (n ≥ 4)
  have htail_le : ∑' n : ℕ, |uSeq r x0 (n + 3 + 1)| * ρ ^ (n + 3 + 1) ≤ 34 / 100 := by
    have hgeom : Summable (fun n : ℕ => (x0 + x0 ^ 2) * ρ ^ 4 * ρ ^ n) :=
      (summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left _
    have hle : ∑' n : ℕ, |uSeq r x0 (n + 3 + 1)| * ρ ^ (n + 3 + 1) ≤
        ∑' n : ℕ, (x0 + x0 ^ 2) * ρ ^ 4 * ρ ^ n := by
      refine Summable.tsum_le_tsum (fun n => ?_) hsum_tail hgeom
      rw [show n + 3 + 1 = n + 4 by omega, pow_add, mul_comm (ρ ^ n), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_uSeq_ge_four hr hx0_lo hx0_hi (by omega)) (by positivity))
        (by positivity)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_pos.le hρ_lt1] at hle
    have h1 : x0 + x0 ^ 2 ≤ 3 / 5 + (3 / 5 : ℝ) ^ 2 := by nlinarith
    have h2 : ρ ^ 4 ≤ (301 / 500 : ℝ) ^ 4 := pow_le_pow_left₀ hρ_pos.le hρ_hi 4
    have h3 : (1 - ρ)⁻¹ ≤ (1 - 301 / 500 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    have h4 : (x0 + x0 ^ 2) * ρ ^ 4 * (1 - ρ)⁻¹ ≤
        (3 / 5 + (3 / 5 : ℝ) ^ 2) * (301 / 500 : ℝ) ^ 4 * (1 - 301 / 500 : ℝ)⁻¹ :=
      mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) h3 (by positivity) (by positivity)
    linarith [show (3 / 5 + (3 / 5 : ℝ) ^ 2) * (301 / 500 : ℝ) ^ 4 * (1 - 301 / 500 : ℝ)⁻¹ ≤ 34 / 100 by norm_num]
  linarith

/-! ## Section 6: Elementary `ℓ¹_ρ` inversion lemma & Part 1 (`c r (k+1) / c r k → 1/x0`) -/

lemma inv_l1_partial_sum_le (H : PowerSeries ℝ) (ρ θ : ℝ)
    (hρ : 0 < ρ) (hθ : θ < 1)
    (hH0 : coeff 0 H = 1)
    (hHsum : Summable (fun n : ℕ => |coeff (n + 1) H| * ρ ^ (n + 1)))
    (hHle : ∑' n : ℕ, |coeff (n + 1) H| * ρ ^ (n + 1) ≤ θ) :
    ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), |coeff k H⁻¹| * ρ ^ k ≤ 1 / (1 - θ) := by
  have hHB : H * H⁻¹ = 1 := PowerSeries.mul_inv_cancel H (by rw [← coeff_zero_eq_constantCoeff, hH0]; norm_num)
  have hB0 : coeff 0 H⁻¹ = 1 := by
    have := congrArg (coeff 0) hHB
    rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff, hH0, one_mul,
      coeff_one, if_pos rfl] at this
    exact this
  intro N
  set S : ℝ := ∑ k ∈ Finset.range (N + 1), |coeff k H⁻¹| * ρ ^ k
  have hstep : ∀ k : ℕ, 1 ≤ k →
      |coeff k H⁻¹| * ρ ^ k ≤
        ∑ j ∈ Finset.Icc 1 k, (|coeff j H| * ρ ^ j) * (|coeff (k - j) H⁻¹| * ρ ^ (k - j)) := by
    intro k hk
    have hcoeff := congrArg (coeff k) hHB
    rw [coeff_one, if_neg (by omega), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), hH0, one_mul, Nat.sub_zero] at hcoeff
    have hBk : coeff k H⁻¹ = -(∑ j ∈ Finset.Icc 1 k, coeff j H * coeff (k - j) H⁻¹) := by linarith
    rw [hBk, abs_neg]
    calc |∑ j ∈ Finset.Icc 1 k, coeff j H * coeff (k - j) H⁻¹| * ρ ^ k
        ≤ (∑ j ∈ Finset.Icc 1 k, |coeff j H * coeff (k - j) H⁻¹|) * ρ ^ k :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ j ∈ Finset.Icc 1 k, (|coeff j H| * ρ ^ j) * (|coeff (k - j) H⁻¹| * ρ ^ (k - j)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j hj
          have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
          rw [abs_mul, show ρ ^ k = ρ ^ j * ρ ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk]]
          ring
  have hsum_ge1 : ∑ k ∈ Finset.Icc 1 N, |coeff k H⁻¹| * ρ ^ k ≤ θ * S := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, |coeff k H⁻¹| * ρ ^ k ≤
        ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 k,
          (|coeff j H| * ρ ^ j) * (|coeff (k - j) H⁻¹| * ρ ^ (k - j)) :=
      Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Icc.mp hk).1
    have h2 : ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 k,
          (|coeff j H| * ρ ^ j) * (|coeff (k - j) H⁻¹| * ρ ^ (k - j)) ≤
        (∑ j ∈ Finset.Icc 1 N, |coeff j H| * ρ ^ j) * S := by
      rw [Finset.sum_mul]
      have hcomm : ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 k,
            (|coeff j H| * ρ ^ j) * (|coeff (k - j) H⁻¹| * ρ ^ (k - j)) =
          ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc j N,
            (|coeff j H| * ρ ^ j) * (|coeff (k - j) H⁻¹| * ρ ^ (k - j)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
        · intro ⟨k, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
        · intro ⟨j, k⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
        · intro ⟨_, _⟩ _; rfl
        · intro ⟨_, _⟩ _; rfl
        · intro ⟨_, _⟩ _; rfl
      rw [hcomm]
      apply Finset.sum_le_sum; intro j hj
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
      have hre : ∑ k ∈ Finset.Icc j N, |coeff (k - j) H⁻¹| * ρ ^ (k - j) =
          ∑ m ∈ Finset.range (N - j + 1), |coeff m H⁻¹| * ρ ^ m := by
        refine Finset.sum_nbij' (fun k => k - j) (fun m => m + j) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk; omega
        · intro m _; omega
        · intro k _; rfl
      rw [hre]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ _ _ => by positivity)
    have h3 : ∑ j ∈ Finset.Icc 1 N, |coeff j H| * ρ ^ j ≤ θ := by
      have hre : ∑ j ∈ Finset.Icc 1 N, |coeff j H| * ρ ^ j =
          ∑ m ∈ Finset.range N, |coeff (m + 1) H| * ρ ^ (m + 1) := by
        refine Finset.sum_nbij' (fun j => j - 1) (fun m => m + 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro m _; omega
        · intro j hj; have : j - 1 + 1 = j := by have := (Finset.mem_Icc.mp hj).1; omega
          rw [this]
      rw [hre]
      exact le_trans (hHsum.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)) hHle
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_right h3 hS_nn)
  have hS_split : S = 1 + ∑ k ∈ Finset.Icc 1 N, |coeff k H⁻¹| * ρ ^ k := by
    dsimp only [S]
    have hsp : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp), hB0]; norm_num
  have h1mθ : 0 < 1 - θ := by linarith
  rw [le_div_iff₀ h1mθ]
  linarith

lemma geom_inv_ps (x0 : ℝ) :
    (1 - C x0⁻¹ * X)⁻¹ = PowerSeries.mk (fun k => x0⁻¹ ^ k) := by
  set G : PowerSeries ℝ := PowerSeries.mk (fun k => x0⁻¹ ^ k)
  have hmul : (1 - C x0⁻¹ * X) * G = 1 := by
    ext k
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
    cases k with
    | zero => rw [coeff_zero_eq_constantCoeff]; simp [G]
    | succ k =>
      rw [coeff_succ_X_mul, coeff_one, if_neg (by omega)]
      simp only [G, coeff_mk, pow_succ']; ring
  have hunit : constantCoeff (1 - C x0⁻¹ * X) ≠ 0 := by simp
  have h1 := PowerSeries.inv_mul_cancel (1 - C x0⁻¹ * X) hunit
  calc (1 - C x0⁻¹ * X)⁻¹ = (1 - C x0⁻¹ * X)⁻¹ * 1 := (mul_one _).symm
    _ = (1 - C x0⁻¹ * X)⁻¹ * ((1 - C x0⁻¹ * X) * G) := by rw [hmul]
    _ = ((1 - C x0⁻¹ * X)⁻¹ * (1 - C x0⁻¹ * X)) * G := by rw [mul_assoc]
    _ = G := by rw [h1, one_mul]

lemma tendsto_ratio_eq_inv_root {r x0 : ℝ} (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3))
    (hx0_lo : 1 / 2 ≤ x0) (hx0_hi : x0 ≤ 3 / 5) (hroot : Mfun r x0 = 0) :
    Tendsto (fun k : ℕ => c r (k + 1) / c r k) atTop (𝓝 x0⁻¹) := by
  have hx0_pos : 0 < x0 := by linarith
  have hx0_lt : x0 < 1 := by linarith
  set ρ := x0 + 1 / 500
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hx0_le_ρ : x0 ≤ ρ := by dsimp only [ρ]; linarith
  have hH_l1 := uSeq_l1_norm_lt_one hr hx0_lo hx0_hi hroot
  set H := H_ps r x0
  have hH0 : coeff 0 H = 1 := by simp [H, H_ps, uSeq]
  have hHsum1 : Summable (fun n : ℕ => |coeff (n + 1) H| * ρ ^ (n + 1)) := by
    have := (summable_nat_add_iff 1).mpr hH_l1.1
    simpa [H, H_ps, ρ] using this
  have hHle : ∑' n : ℕ, |coeff (n + 1) H| * ρ ^ (n + 1) ≤ 95 / 100 := by
    simpa [H, H_ps, ρ] using hH_l1.2
  have hB_partial := inv_l1_partial_sum_le H ρ (95 / 100) hρ_pos (by norm_num) hH0 hHsum1 hHle
  -- Summability of |coeff k H⁻¹| * ρ^k and hence |coeff k H⁻¹| * x0^k
  have hB_sum_ρ : Summable (fun k : ℕ => |coeff k H⁻¹| * ρ ^ k) := by
    refine summable_of_sum_range_le (c := 1 / (1 - 95 / 100)) (fun _ => by positivity) (fun N => ?_)
    cases N with
    | zero => simp; norm_num
    | succ N => exact hB_partial N
  have hB_sum_x0 : Summable (fun k : ℕ => ‖coeff k H⁻¹ * x0 ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hB_sum_ρ
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0_pos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0_pos.le hx0_le_ρ k) (abs_nonneg _)
  have hH_sum_x0 : Summable (fun k : ℕ => ‖coeff k H * x0 ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hH_l1.1
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0_pos]
    simp only [H, H_ps, coeff_mk]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0_pos.le hx0_le_ρ k) (abs_nonneg _)
  -- Prove B(x0) ≠ 0 via H(x0) * B(x0) = 1
  have hHB_ps : H * H⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel H (by rw [← coeff_zero_eq_constantCoeff, hH0]; norm_num)
  have hHB_eval : (∑' k : ℕ, coeff k H * x0 ^ k) * (∑' k : ℕ, coeff k H⁻¹ * x0 ^ k) = 1 := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hH_sum_x0 hB_sum_x0]
    have hterm : ∀ n : ℕ,
        (∑ kl ∈ antidiagonal n, (coeff kl.1 H * x0 ^ kl.1) * (coeff kl.2 H⁻¹ * x0 ^ kl.2)) =
        coeff n (H * H⁻¹) * x0 ^ n := by
      intro n
      rw [coeff_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro kl hkl
      have hadd : kl.1 + kl.2 = n := mem_antidiagonal.mp hkl
      rw [← hadd, pow_add]; ring
    simp_rw [hterm, hHB_ps]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [coeff_one, hn]
  have hB_ne : (∑' k : ℕ, coeff k H⁻¹ * x0 ^ k) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hHB_eval; norm_num at hHB_eval
  -- Define W = (1 - X^2) * (1 + X) * H⁻¹ and relate S⁻¹ = (1 - C x0⁻¹ * X)⁻¹ * W
  set P : PowerSeries ℝ := (1 - X ^ 2) * (1 + X)
  set W : PowerSeries ℝ := P * H⁻¹
  have hS_inv_eq : (S r)⁻¹ = (1 - C x0⁻¹ * X)⁻¹ * W := by
    have hfac := M_ps_eq_factor hr hx0_pos hx0_lt hroot
    have hPS : P * S r = (1 - C x0⁻¹ * X) * H := by
      rw [hfac]; unfold M_ps F_ps; ring
    have hS0 : constantCoeff (S r) ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_S_eq, aSeq_zero hr]; norm_num
    have hL0 : constantCoeff (1 - C x0⁻¹ * X) ≠ 0 := by simp
    have hS_mul : (S r) * (S r)⁻¹ = 1 := PowerSeries.mul_inv_cancel (S r) hS0
    have hL_mul : (1 - C x0⁻¹ * X)⁻¹ * (1 - C x0⁻¹ * X) = 1 :=
      PowerSeries.inv_mul_cancel (1 - C x0⁻¹ * X) hL0
    have h1 : (1 - C x0⁻¹ * X)⁻¹ * (P * H⁻¹) * S r = 1 := by
      calc (1 - C x0⁻¹ * X)⁻¹ * (P * H⁻¹) * S r
          = (1 - C x0⁻¹ * X)⁻¹ * (H⁻¹ * (P * S r)) := by ring
        _ = (1 - C x0⁻¹ * X)⁻¹ * (H⁻¹ * ((1 - C x0⁻¹ * X) * H)) := by rw [hPS]
        _ = ((1 - C x0⁻¹ * X)⁻¹ * (1 - C x0⁻¹ * X)) * (H * H⁻¹) := by ring
        _ = 1 := by rw [hL_mul, hHB_ps, mul_one]
    calc (S r)⁻¹ = 1 * (S r)⁻¹ := (one_mul _).symm
      _ = ((1 - C x0⁻¹ * X)⁻¹ * W * S r) * (S r)⁻¹ := by rw [h1]
      _ = (1 - C x0⁻¹ * X)⁻¹ * W * (S r * (S r)⁻¹) := by ring
      _ = (1 - C x0⁻¹ * X)⁻¹ * W := by rw [hS_mul, mul_one]
  -- Summability of W * x0^k and W(x0) = (1 - x0^2)*(1 + x0)*B(x0) ≠ 0
  have hP_coeff : ∀ k : ℕ, coeff k P =
      if k = 0 then 1 else if k = 1 then 1 else if k = 2 then -1 else if k = 3 then -1 else 0 := by
    intro k
    have hP_exp : P = 1 + X - X ^ 2 - X ^ 3 := by dsimp only [P]; ring
    rw [hP_exp]
    simp only [map_sub, map_add, coeff_one, coeff_X, coeff_X_pow]
    match k with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | 3 => norm_num
    | k + 4 =>
      simp [show k + 4 ≠ 0 by omega, show k + 4 ≠ 1 by omega,
            show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega]
  have hP_sum_x0 : Summable (fun k : ℕ => ‖coeff k P * x0 ^ k‖) := by
    refine summable_of_ne_finset_zero (s := Finset.range 4) fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [hP_coeff k]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
  have hW_sum_x0 : Summable (fun k : ℕ => coeff k W * x0 ^ k) := by
    have := summable_norm_sum_mul_antidiagonal_of_summable_norm hP_sum_x0 hB_sum_x0
    refine Summable.of_norm ?_
    convert this using 1; ext n
    congr 1; rw [show W = P * H⁻¹ from rfl, coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro kl hkl
    rw [← (mem_antidiagonal.mp hkl : kl.1 + kl.2 = n), pow_add]; ring
  have hW_eval : ∑' k : ℕ, coeff k W * x0 ^ k =
      ((1 - x0 ^ 2) * (1 + x0)) * ∑' k : ℕ, coeff k H⁻¹ * x0 ^ k := by
    have hP_eval : ∑' k : ℕ, coeff k P * x0 ^ k = (1 - x0 ^ 2) * (1 + x0) := by
      rw [tsum_eq_sum (s := Finset.range 4)]
      · simp [Finset.sum_range_succ, hP_coeff]; ring
      · intro k hk; simp only [Finset.mem_range, not_lt] at hk
        rw [hP_coeff k]
        simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
    rw [← hP_eval, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP_sum_x0 hB_sum_x0]
    congr 1; ext n
    rw [show W = P * H⁻¹ from rfl, coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro kl hkl
    rw [← (mem_antidiagonal.mp hkl : kl.1 + kl.2 = n), pow_add]; ring
  set Wval := ∑' k : ℕ, coeff k W * x0 ^ k
  have hWval_ne : Wval ≠ 0 := by
    rw [show Wval = _ from rfl, hW_eval]
    exact mul_ne_zero (by nlinarith) hB_ne
  -- Express c r k = x0⁻¹ ^ k * ∑ j ∈ range (k+1), coeff j W * x0^j
  set partialW : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), coeff j W * x0 ^ j
  have hc_eq : ∀ k : ℕ, c r k = x0⁻¹ ^ k * partialW k := by
    intro k
    unfold c
    rw [hS_inv_eq, geom_inv_ps, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only [partialW]
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun j => k - j) (fun j => k - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro j hj
      have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
      simp only [coeff_mk]
      rw [show x0⁻¹ ^ k = x0⁻¹ ^ j * x0⁻¹ ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk]]
      have hcancel : x0⁻¹ ^ (k - j) * x0 ^ (k - j) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx0_pos.ne', one_pow]
      calc x0⁻¹ ^ j * coeff (k - j) W
          = x0⁻¹ ^ j * (x0⁻¹ ^ (k - j) * x0 ^ (k - j)) * coeff (k - j) W := by rw [hcancel, mul_one]
        _ = x0⁻¹ ^ j * x0⁻¹ ^ (k - j) * (coeff (k - j) W * x0 ^ (k - j)) := by ring
  have hP_tendsto : Tendsto partialW atTop (𝓝 Wval) := by
    have h1 := hW_sum_x0.hasSum.tendsto_sum_nat
    exact h1.comp (tendsto_add_atTop_nat 1)
  have hratio_P : Tendsto (fun k : ℕ => partialW (k + 1) / partialW k) atTop (𝓝 1) := by
    have h1 := (hP_tendsto.comp (tendsto_add_atTop_nat 1)).div hP_tendsto hWval_ne
    rwa [div_self hWval_ne] at h1
  have hfinal : Tendsto (fun k : ℕ => x0⁻¹ * (partialW (k + 1) / partialW k)) atTop (𝓝 x0⁻¹) := by
    simpa [mul_one] using hratio_P.const_mul x0⁻¹
  refine hfinal.congr' ?_
  filter_upwards with k
  rw [hc_eq (k + 1), hc_eq k, pow_succ']
  have hne : x0⁻¹ ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hx0_pos.ne')
  field_simp [hne]

/-! ## Section 7: Limiting series `Mstar` and Part 2 (`L(r) → φ` as `r → (5/3)⁻`) -/

def epsStar (k : ℕ) : ℝ := if 1 ≤ k ∧ k % 3 = 2 then 1 else 0

def hStar (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => -2
  | 2 => 0
  | 3 => 0
  | k => (-1 : ℝ) ^ k * (epsStar (k - 2) - epsStar k)

lemma abs_hStar_le_two (k : ℕ) : |hStar k| ≤ 2 := by
  match k with
  | 0 => simp [hStar]
  | 1 => simp [hStar]
  | 2 => simp [hStar]
  | 3 => simp [hStar]
  | k + 4 =>
    simp only [hStar, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    unfold epsStar; split_ifs <;> norm_num

lemma hStar_period (k : ℕ) (hk : 3 ≤ k) : hStar (k + 3) = -hStar k := by
  match k with
  | 0 | 1 | 2 => omega
  | 3 => simp [hStar, epsStar]
  | k + 4 =>
    simp only [hStar, show k + 4 + 3 = (k + 3) + 4 by omega]
    have he1 : epsStar (k + 3 + 4 - 2) = epsStar (k + 4 - 2) := by
      unfold epsStar
      have h1 : (k + 5) % 3 = (k + 2) % 3 := by omega
      simp [show k + 3 + 4 - 2 = k + 5 by omega, show k + 4 - 2 = k + 2 by omega, h1]
    have he2 : epsStar (k + 3 + 4) = epsStar (k + 4) := by
      unfold epsStar
      have h1 : (k + 7) % 3 = (k + 4) % 3 := by omega
      simp [show k + 3 + 4 = k + 7 by omega, h1]
    rw [he1, he2, show k + 3 + 4 = (k + 4) + 3 by omega, pow_add]
    ring

lemma summable_hStar_mul_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ => ‖hStar k * x ^ k‖) := by
  have hgeom : Summable (fun k : ℕ => 2 * |x| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (abs_hStar_le_two k) (by positivity)

lemma Mstar_closed_form {x : ℝ} (hx : |x| < 1) :
    (1 + x ^ 3) * (∑' k : ℕ, hStar k * x ^ k) = (1 - x ^ 2) * (1 - 2 * x + x ^ 2 - x ^ 3) := by
  have hs := (summable_hStar_mul_pow hx).of_norm
  have hsplit := hs.sum_add_tsum_nat_add 3
  have hmul : (1 + x ^ 3) * (∑' k : ℕ, hStar k * x ^ k) =
      (∑' k : ℕ, hStar k * x ^ k) + (∑' k : ℕ, hStar k * x ^ (k + 3)) := by
    rw [add_mul, one_mul, ← tsum_mul_left]
    congr 1; congr 1; ext k; rw [pow_add]; ring
  rw [hmul, ← hsplit, add_assoc]
  have hs3 : Summable (fun k : ℕ => hStar (k + 3) * x ^ (k + 3)) :=
    (summable_nat_add_iff 3).mpr hs
  have hs_shift : Summable (fun k : ℕ => hStar k * x ^ (k + 3)) := by
    have : (fun k : ℕ => hStar k * x ^ (k + 3)) = fun k : ℕ => x ^ 3 * (hStar k * x ^ k) := by
      ext k; rw [pow_add]; ring
    rw [this]; exact hs.mul_left (x ^ 3)
  rw [← Summable.tsum_add hs3 hs_shift]
  have hcomb : ∑' k : ℕ, (hStar (k + 3) * x ^ (k + 3) + hStar k * x ^ (k + 3)) =
      ∑ k ∈ Finset.range 3, (hStar (k + 3) + hStar k) * x ^ (k + 3) := by
    rw [tsum_eq_sum (s := Finset.range 3)]
    · apply Finset.sum_congr rfl; intro k _; ring
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [hStar_period k hk]; ring
  rw [hcomb]
  simp [Finset.sum_range_succ, hStar, epsStar]; ring

lemma floor_near_five_thirds {r : ℝ} {N : ℕ}
    (hr_lo : 5 / 3 - 1 / (3 * ((N : ℝ) + 2)) < r) (hr_hi : r < 5 / 3)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    eps r k = epsStar k := by
  have hfl : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 →
      ⌊(m : ℝ) * r⌋ = (((5 * m - 1) / 3 : ℕ) : ℤ) := by
    intro m hm1 hmN
    rw [Int.floor_eq_iff]
    set q : ℕ := (5 * m - 1) / 3
    set rem : ℕ := (5 * m - 1) % 3
    have hdiv : 3 * q + rem = 5 * m - 1 := Nat.div_add_mod (5 * m - 1) 3
    have hrem_lt : rem < 3 := Nat.mod_lt _ (by omega)
    have h5m : (3 : ℝ) * (q : ℝ) + (rem : ℝ) = 5 * (m : ℝ) - 1 := by
      have h1 : 3 * q + rem + 1 = 5 * m := by omega
      have h2 : (3 : ℝ) * (q : ℝ) + (rem : ℝ) + 1 = 5 * (m : ℝ) := by exact_mod_cast h1
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hgap : (m : ℝ) * (1 / (3 * ((N : ℝ) + 2))) < 1 / 3 := by
      have hm_lt : (m : ℝ) < (N : ℝ) + 2 := by
        have : m < N + 2 := by omega
        exact_mod_cast this
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hmr_gt : (5 * (m : ℝ) - 1) / 3 < (m : ℝ) * r := by
      have := mul_lt_mul_of_pos_left hr_lo hm_pos
      linarith
    have hmr_lt : (m : ℝ) * r < 5 * (m : ℝ) / 3 := by
      have := mul_lt_mul_of_pos_left hr_hi hm_pos
      linarith
    have hrem_ge0 : (0 : ℝ) ≤ (rem : ℝ) := by positivity
    have hrem_le2 : (rem : ℝ) ≤ 2 := by exact_mod_cast (show rem ≤ 2 by omega)
    push_cast
    constructor <;> linarith
  have ha_k : aSeq r k = (((5 * (k + 1) - 1) / 3 : ℕ) : ℤ) := by
    unfold aSeq
    have := hfl (k + 1) (by omega) (by omega)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have ha_km1 : aSeq r (k - 1) = (((5 * k - 1) / 3 : ℕ) : ℤ) := by
    unfold aSeq
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : k - 1 + 1 = k := by omega
      exact_mod_cast this
    rw [hcast]
    exact hfl k (by omega) (by omega)
  have hd_iff : delta r k = 1 ↔ k % 3 = 2 := by
    unfold delta
    rw [if_neg (by omega), ha_k, ha_km1]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    set q := k / 3
    have hk_eq : k = 3 * q + k % 3 := (Nat.div_add_mod k 3).symm
    rcases hmod with h | h | h
    · rw [hk_eq, h] at hk1 ⊢; omega
    · rw [hk_eq, h]; omega
    · rw [hk_eq, h]; omega
  unfold eps epsStar
  simp [hk1, hd_iff]

lemma hSeq_eq_hStar_near_five_thirds {r : ℝ} {N : ℕ}
    (hr_lo : 5 / 3 - 1 / (3 * ((N : ℝ) + 2)) < r) (hr_hi : r < 5 / 3)
    {k : ℕ} (hkN : k ≤ N) :
    hSeq r k = hStar k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 =>
    simp only [hSeq, hStar]
    rw [floor_near_five_thirds hr_lo hr_hi (k := k + 4 - 2) (by omega) (by omega),
        floor_near_five_thirds hr_lo hr_hi (k := k + 4) (by omega) (by omega)]

lemma root_dist_near_five_thirds {r x0 xstar : ℝ} {N : ℕ}
    (hr : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3))
    (hr_lo : 5 / 3 - 1 / (3 * ((N : ℝ) + 2)) < r)
    (hx0_lo : 1 / 2 ≤ x0) (hx0_hi : x0 ≤ 3 / 5) (hroot : Mfun r x0 = 0)
    (hxs_lo : 1 / 2 ≤ xstar) (hxs_hi : xstar ≤ 3 / 5)
    (hxs_eq : 1 - 2 * xstar + xstar ^ 2 - xstar ^ 3 = 0) :
    |x0 - xstar| ≤ 20 * (3 / 5 : ℝ) ^ (N + 1) := by
  have hx0_pos : 0 < x0 := by linarith
  have hx0_abs : |x0| < 1 := by rw [abs_of_pos hx0_pos]; linarith
  have hMstar := Mstar_closed_form hx0_abs
  set Mstar_val : ℝ := ∑' k : ℕ, hStar k * x0 ^ k
  -- Lower bound |Mstar_val| ≥ (1/2) * |x0 - xstar|
  have hlb : (1 / 2 : ℝ) * |x0 - xstar| ≤ |Mstar_val| := by
    have hpoly : 1 - 2 * x0 + x0 ^ 2 - x0 ^ 3 =
        -(x0 - xstar) * (x0 ^ 2 + x0 * xstar + xstar ^ 2 - x0 - xstar + 2) := by
      linarith [show (1 - 2 * x0 + x0 ^ 2 - x0 ^ 3) - (1 - 2 * xstar + xstar ^ 2 - xstar ^ 3) =
        -(x0 - xstar) * (x0 ^ 2 + x0 * xstar + xstar ^ 2 - x0 - xstar + 2) by ring]
    have hfac_ge : 1 ≤ x0 ^ 2 + x0 * xstar + xstar ^ 2 - x0 - xstar + 2 := by nlinarith
    have h1x3_pos : 0 < 1 + x0 ^ 3 := by positivity
    have h1x3_le : 1 + x0 ^ 3 ≤ 152 / 125 := by
      have : x0 ^ 3 ≤ (3 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hx0_pos.le hx0_hi 3
      linarith [show (3 / 5 : ℝ) ^ 3 = 27 / 125 by norm_num]
    have h1mx2_ge : 16 / 25 ≤ 1 - x0 ^ 2 := by nlinarith
    have hnum_ge : (16 / 25 : ℝ) * |x0 - xstar| ≤
        |(1 - x0 ^ 2) * (1 - 2 * x0 + x0 ^ 2 - x0 ^ 3)| := by
      rw [hpoly, abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 1 - x0 ^ 2),
          abs_of_pos (by linarith : 0 < x0 ^ 2 + x0 * xstar + xstar ^ 2 - x0 - xstar + 2)]
      have htmp : |x0 - xstar| ≤ |x0 - xstar| * (x0 ^ 2 + x0 * xstar + xstar ^ 2 - x0 - xstar + 2) := by
        nlinarith [abs_nonneg (x0 - xstar)]
      exact mul_le_mul h1mx2_ge htmp (abs_nonneg _) (by linarith)
    have h1 : |Mstar_val| * (1 + x0 ^ 3) = |(1 - x0 ^ 2) * (1 - 2 * x0 + x0 ^ 2 - x0 ^ 3)| := by
      rw [← hMstar, abs_mul, abs_of_pos h1x3_pos, mul_comm]
    nlinarith [abs_nonneg Mstar_val, abs_nonneg (x0 - xstar)]
  -- Upper bound |Mstar_val| = |Mstar_val - Mfun r x0| ≤ 10 * (3/5)^(N+1)
  have hub : |Mstar_val| ≤ 10 * (3 / 5 : ℝ) ^ (N + 1) := by
    have hdiff : Mstar_val = Mstar_val - Mfun r x0 := by rw [hroot, sub_zero]
    rw [hdiff]
    have hs1 := (summable_hStar_mul_pow hx0_abs).of_norm
    have hs2 := (summable_hSeq_mul_pow r hx0_abs).of_norm
    have hsub : Mstar_val - Mfun r x0 = ∑' k : ℕ, (hStar k - hSeq r k) * x0 ^ k := by
      dsimp only [Mstar_val, Mfun]
      rw [← Summable.tsum_sub hs1 hs2]
      congr 1; ext k; ring
    rw [hsub]
    have hsd : Summable (fun k : ℕ => (hStar k - hSeq r k) * x0 ^ k) := by
      simpa [sub_mul] using hs1.sub hs2
    have hsplit := hsd.sum_add_tsum_nat_add (N + 1)
    rw [← hsplit]
    have hhead0 : ∑ k ∈ Finset.range (N + 1), (hStar k - hSeq r k) * x0 ^ k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
      rw [hSeq_eq_hStar_near_five_thirds hr_lo hr.2 hkN, sub_self, zero_mul]
    rw [hhead0, zero_add]
    have hgeom : Summable (fun j : ℕ => 4 * (3 / 5 : ℝ) ^ (N + 1) * (3 / 5 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hpt : ∀ j : ℕ,
        ‖(hStar (j + (N + 1)) - hSeq r (j + (N + 1))) * x0 ^ (j + (N + 1))‖ ≤
        4 * (3 / 5 : ℝ) ^ (N + 1) * (3 / 5 : ℝ) ^ j := by
      intro j
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0_pos]
      have hd : |hStar (j + (N + 1)) - hSeq r (j + (N + 1))| ≤ 4 := by
        have := abs_sub (hStar (j + (N + 1))) (hSeq r (j + (N + 1)))
        linarith [abs_hStar_le_two (j + (N + 1)), abs_hSeq_le_two r (j + (N + 1))]
      have hp : x0 ^ (j + (N + 1)) ≤ (3 / 5 : ℝ) ^ (N + 1) * (3 / 5 : ℝ) ^ j := by
        rw [pow_add, mul_comm (x0 ^ j)]
        exact mul_le_mul (pow_le_pow_left₀ hx0_pos.le hx0_hi _)
          (pow_le_pow_left₀ hx0_pos.le hx0_hi _) (by positivity) (by positivity)
      calc |hStar (j + (N + 1)) - hSeq r (j + (N + 1))| * x0 ^ (j + (N + 1))
          ≤ 4 * ((3 / 5 : ℝ) ^ (N + 1) * (3 / 5 : ℝ) ^ j) :=
            mul_le_mul hd hp (by positivity) (by norm_num)
        _ = 4 * (3 / 5 : ℝ) ^ (N + 1) * (3 / 5 : ℝ) ^ j := by ring
    have htail_norm : Summable (fun j : ℕ => ‖(hStar (j + (N + 1)) - hSeq r (j + (N + 1))) * x0 ^ (j + (N + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hgeom
    have habs_le : |∑' j : ℕ, (hStar (j + (N + 1)) - hSeq r (j + (N + 1))) * x0 ^ (j + (N + 1))| ≤
        ∑' j : ℕ, ‖(hStar (j + (N + 1)) - hSeq r (j + (N + 1))) * x0 ^ (j + (N + 1))‖ :=
      norm_tsum_le_tsum_norm htail_norm
    have htsum_le : ∑' j : ℕ, ‖(hStar (j + (N + 1)) - hSeq r (j + (N + 1))) * x0 ^ (j + (N + 1))‖ ≤
        ∑' j : ℕ, 4 * (3 / 5 : ℝ) ^ (N + 1) * (3 / 5 : ℝ) ^ j :=
      Summable.tsum_le_tsum hpt htail_norm hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_le
    linarith [show (4 : ℝ) * (3 / 5 : ℝ) ^ (N + 1) * (1 - 3 / 5 : ℝ)⁻¹ =
      10 * (3 / 5 : ℝ) ^ (N + 1) by ring]
  linarith

/-! ## Section 8: Main theorem -/

theorem main_proof :
    (∀ r : ℝ, r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3) →
      ∃ L : ℝ, Filter.Tendsto (fun k : ℕ => c r (k + 1) / c r k) Filter.atTop (nhds L)) ∧
    ∀ φ : ℝ, 0 < φ → 1 / φ = (φ - 1) ^ 2 →
      ∀ L : ℝ → ℝ, (∀ r : ℝ, r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3) →
        Filter.Tendsto (fun k : ℕ => c r (k + 1) / c r k) Filter.atTop (nhds (L r))) →
      Filter.Tendsto L (nhdsWithin (5 / 3) (Set.Iio (5 / 3))) (nhds φ) := by
  constructor
  · intro r hr
    rcases exists_root_Mfun hr with ⟨x0, ⟨hx0_lo, hx0_hi⟩, hroot⟩
    exact ⟨x0⁻¹, tendsto_ratio_eq_inv_root hr hx0_lo hx0_hi hroot⟩
  · intro φ hφ_pos hφ_eq L hL
    set xstar : ℝ := φ⁻¹
    have hxs_pos : 0 < xstar := inv_pos.mpr hφ_pos
    have hxs_poly : 1 - 2 * xstar + xstar ^ 2 - xstar ^ 3 = 0 := by
      have h1 : xstar = (φ - 1) ^ 2 := by dsimp only [xstar]; rw [one_div] at hφ_eq; exact hφ_eq
      have h2 : φ * xstar = 1 := mul_inv_cancel₀ hφ_pos.ne'
      have h3 : (φ - 1) ^ 2 * xstar ^ 2 = (1 - xstar) ^ 2 := by
        calc (φ - 1) ^ 2 * xstar ^ 2 = ((φ - 1) * xstar) ^ 2 := by ring
          _ = (φ * xstar - xstar) ^ 2 := by ring
          _ = (1 - xstar) ^ 2 := by rw [h2]
      have h4 : xstar ^ 3 = (1 - xstar) ^ 2 := by
        calc xstar ^ 3 = xstar * xstar ^ 2 := by ring
          _ = (φ - 1) ^ 2 * xstar ^ 2 := by rw [h1]
          _ = (1 - xstar) ^ 2 := h3
      linarith [show (1 - xstar) ^ 2 = 1 - 2 * xstar + xstar ^ 2 by ring]
    have hxs_lo : 1 / 2 ≤ xstar := by
      by_contra hlt; push_neg at hlt
      have h1 : 1 - 2 * xstar + xstar ^ 2 - xstar ^ 3 > 0 := by
        have hpos : 0 < 1 - 2 * xstar := by linarith
        have hsq : xstar ^ 2 * (1 - xstar) ≥ 0 := by nlinarith
        nlinarith
      linarith
    have hxs_hi : xstar ≤ 3 / 5 := by
      by_contra hgt; push_neg at hgt
      have h1 : 1 - 2 * xstar + xstar ^ 2 - xstar ^ 3 < 0 := by
        have hfact : 1 - 2 * xstar + xstar ^ 2 - xstar ^ 3 =
            (1 - 2 * (3 / 5) + (3 / 5) ^ 2 - (3 / 5) ^ 3) -
            (xstar - 3 / 5) * (xstar ^ 2 + (3 / 5) * xstar + (3 / 5) ^ 2 - (xstar + 3 / 5) + 2) := by ring
        have hfac_pos : 0 < xstar ^ 2 + (3 / 5) * xstar + (3 / 5) ^ 2 - (xstar + 3 / 5) + 2 := by
          nlinarith [sq_nonneg (xstar - 1 / 5)]
        nlinarith
      linarith
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hpow0 : Tendsto (fun N : ℕ => 80 * (3 / 5 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 5 : ℝ)) (by norm_num) (by norm_num)
      simpa using (h0.comp (tendsto_add_atTop_nat 1)).const_mul 80
    rcases (Metric.tendsto_atTop.mp hpow0 ε hε) with ⟨N, hN⟩
    have hNbound : 80 * (3 / 5 : ℝ) ^ (N + 1) < ε := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      exact this
    refine ⟨min (1 / 6) (1 / (3 * ((N : ℝ) + 2))), by positivity, ?_⟩
    intro r hr_iio hr_dist
    have hr_lt : r < 5 / 3 := hr_iio
    have hr_abs : 5 / 3 - r < min (1 / 6) (1 / (3 * ((N : ℝ) + 2))) := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)] at hr_dist
      exact hr_dist
    have hr_lo1 : 3 / 2 ≤ r := by linarith [min_le_left (1 / 6 : ℝ) (1 / (3 * ((N : ℝ) + 2)))]
    have hr_lo2 : 5 / 3 - 1 / (3 * ((N : ℝ) + 2)) < r := by
      linarith [min_le_right (1 / 6 : ℝ) (1 / (3 * ((N : ℝ) + 2)))]
    have hr_mem : r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3) := ⟨hr_lo1, hr_lt⟩
    rcases exists_root_Mfun hr_mem with ⟨x0, ⟨hx0_lo, hx0_hi⟩, hroot⟩
    have hLr_eq : L r = x0⁻¹ :=
      tendsto_nhds_unique (hL r hr_mem) (tendsto_ratio_eq_inv_root hr_mem hx0_lo hx0_hi hroot)
    have hdist_x := root_dist_near_five_thirds hr_mem hr_lo2 hx0_lo hx0_hi hroot hxs_lo hxs_hi hxs_poly
    rw [Real.dist_eq, hLr_eq, show φ = xstar⁻¹ by simp [xstar]]
    have hdiff : x0⁻¹ - xstar⁻¹ = (xstar - x0) / (x0 * xstar) := by
      field_simp [(by linarith : x0 ≠ 0), hxs_pos.ne']
    rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos (by linarith) hxs_pos)]
    have hprod_ge : 1 / 4 ≤ x0 * xstar := by nlinarith
    have hdiv_le : |x0 - xstar| / (x0 * xstar) ≤ 4 * |x0 - xstar| := by
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith [abs_nonneg (x0 - xstar)]
    linarith

end OMA.A109134Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a109134.main :=
  OMA.A109134Proof.main_proof
