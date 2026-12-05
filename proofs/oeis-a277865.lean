import OMAStatements.S_oeis_a277865

namespace OMA.S_oeis_a277865

/-! ## A finite certificate: stages `0..2` on the window `[-2, 2]²` -/

lemma countP_const (p : ℤ × ℤ) (f : ℤ × ℤ → Bool) (b : Bool) (h : ∀ q ∈ nbrs p, f q = b) :
    (nbrs p).countP f = cond b 4 0 := by
  have h1 := h (p.1 + 1, p.2) (by simp [nbrs])
  have h2 := h (p.1 - 1, p.2) (by simp [nbrs])
  have h3 := h (p.1, p.2 + 1) (by simp [nbrs])
  have h4 := h (p.1, p.2 - 1) (by simp [nbrs])
  cases b <;> simp [nbrs, h1, h2, h3, h4]

def W : ℕ := 2

/-- A stage: the background bit and the rows `y = -W..W` as bitsets (bit `x + W` of row
`y + W` is the cell `(x, y)`). -/
def decode (s : Bool × List ℕ) (p : ℤ × ℤ) : Bool :=
  if -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W then
    (s.2.getD (p.2 + W).toNat 0).testBit (p.1 + W).toNat
  else s.1

def cell (i j : ℕ) : ℤ × ℤ := ((i : ℤ) - W, (j : ℤ) - W)

/-- One step, checked on every window cell, and the background update. -/
def stepOK (s s' : Bool × List ℕ) : Bool :=
  (s'.1 == rule s.1 (cond s.1 4 0)) &&
  (List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode s' (cell i j) == rule (decode s (cell i j)) ((nbrs (cell i j)).countP (decode s))

def initOK (s : Bool × List ℕ) : Bool :=
  (s.1 == false) && (List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode s (cell i j) == decide (cell i j = (0, 0))

lemma in_window (p : ℤ × ℤ) (h : -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W) :
    ∃ i < 2 * W + 1, ∃ j < 2 * W + 1, p = cell i j := by
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(x + W).toNat, by omega, (y + W).toNat, by omega, ?_⟩
  simp only [cell, Prod.mk.injEq]
  constructor <;> omega

lemma init_ok (s : Bool × List ℕ) (h : initOK s = true) : ∀ p, state 0 p = decode s p := by
  simp only [initOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hbg, hcells⟩ := h
  intro p
  by_cases hw : -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W
  · obtain ⟨i, hi, j, hj, rfl⟩ := in_window p hw
    rw [hcells i hi j hj]
    rfl
  · unfold decode
    rw [if_neg hw, hbg]
    show decide (p = (0, 0)) = false
    simp only [decide_eq_false_iff_not]
    rintro rfl
    exact hw ⟨by simp, by simp, by simp, by simp⟩

/-- The stages `0..2`, computed outside Lean and checked cell by cell below. -/
def stages : List (Bool × List ℕ) :=
  [(false, [0, 0, 4, 0, 0]),
    (true, [31, 27, 21, 27, 31]),
    (false, [0, 0, 4, 0, 0])]

/-! ## Every step: the window border shows the background -/

def borderOK (s : Bool × List ℕ) : Bool :=
  (List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    !(i == 0 || i == 2 * W || j == 0 || j == 2 * W) || (decode s (cell i j) == s.1)

lemma border_nbr (p q : ℤ × ℤ) (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W))
    (hq : q ∈ nbrs p) (hw : -(W : ℤ) ≤ q.1 ∧ q.1 ≤ W ∧ -(W : ℤ) ≤ q.2 ∧ q.2 ≤ W) :
    ∃ i < 2 * W + 1, ∃ j < 2 * W + 1, q = cell i j ∧ (i = 0 ∨ i = 2 * W ∨ j = 0 ∨ j = 2 * W) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := in_window q hw
  refine ⟨i, hi, j, hj, rfl, ?_⟩
  obtain ⟨x, y⟩ := p
  simp only [nbrs, cell, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hq hp
  omega

lemma step_border (t : ℕ) (s s' : Bool × List ℕ) (hs : ∀ p, state t p = decode s p)
    (hbd : borderOK s = true) (hok : stepOK s s' = true) : ∀ p, state (t + 1) p = decode s' p := by
  simp only [stepOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨hbg, hcells⟩ := hok
  intro p
  by_cases hw : -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W
  · obtain ⟨i, hi, j, hj, rfl⟩ := in_window p hw
    rw [hcells i hi j hj]
    show rule (state t (cell i j)) ((nbrs (cell i j)).countP (fun q => state t q)) = _
    rw [hs, show (fun q => state t q) = decode s from funext hs]
  · have hp : decode s p = s.1 := by unfold decode; rw [if_neg hw]
    have hn : ∀ q ∈ nbrs p, decode s q = s.1 := by
      intro q hq
      by_cases hqw : -(W : ℤ) ≤ q.1 ∧ q.1 ≤ W ∧ -(W : ℤ) ≤ q.2 ∧ q.2 ≤ W
      · obtain ⟨i, hi, j, hj, rfl, hb⟩ := border_nbr p q hw hq hqw
        have := (List.all_eq_true.mp ((List.all_eq_true.mp hbd) i (List.mem_range.mpr hi)))
          j (List.mem_range.mpr hj)
        rcases hb with rfl | rfl | rfl | rfl <;> simpa using this
      · unfold decode; rw [if_neg hqw]
    show rule (state t p) ((nbrs p).countP (fun q => state t q)) = decode s' p
    rw [hs, show (fun q => state t q) = decode s from funext hs, hp, countP_const p _ s.1 hn]
    unfold decode
    rw [if_neg hw, hbg]

lemma stages_ok : initOK (stages.getD 0 default) = true ∧
    (∀ t < 2, stepOK (stages.getD t default) (stages.getD (t + 1) default) = true ∧
      borderOK (stages.getD t default) = true) ∧
    stages.getD 2 default = stages.getD 0 default := by
  decide +kernel

/-- The index of the stage shown at time `t`. -/
def idx (t : ℕ) : ℕ := if t < 0 then t else 0 + (t - 0) % 2

/-- The stage shown at time `t`. -/
def stageOf (t : ℕ) : Bool × List ℕ := stages.getD (idx t) default

def sim (t : ℕ) : ℤ × ℤ → Bool := decode (stageOf t)

lemma state_eq (t : ℕ) : state t = sim t := by
  induction t with
  | zero => exact funext (init_ok _ stages_ok.1)
  | succ t ih =>
    obtain ⟨h1, h2⟩ := stages_ok.2.1 (idx t) (by unfold idx; split_ifs <;> omega)
    have h : stages.getD (idx t + 1) default = stageOf (t + 1) := by
      rcases (by unfold idx; split_ifs <;> omega :
        idx t + 1 = idx (t + 1) ∨ idx t + 1 = 2 ∧ idx (t + 1) = 0) with h | ⟨h, h'⟩
      · rw [h, stageOf]
      · rw [h, stages_ok.2.2, stageOf, h']
    funext p
    rw [sim, ← h]
    exact step_border t (stageOf t) _ (congrFun ih) h2 h1 p

lemma period (t : ℕ) (ht : 0 ≤ t) : state (t + 2) = state t := by
  rw [state_eq, state_eq, sim, sim, stageOf, stageOf,
    show idx (t + 2) = idx t by unfold idx; split_ifs <;> omega]

/-- The background bit shown at time `t ≥ 0`. -/
def bgOf (t : ℕ) : Bool := (stages.getD (0 + (t - 0) % 2) default).1

lemma outside (t : ℕ) (ht : 0 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [state_eq]
  unfold sim stageOf decode bgOf idx
  rw [if_neg hp, if_neg (show ¬ (t < 0) by omega)]

def aSim (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if sim n ((k : ℤ), 0) then 10 ^ (n - k) else 0

lemma a_eq (n : ℕ) : a n = aSim n := by
  unfold a aSim
  rw [state_eq n]

/-- The values a(0..15); the listed terms are among them (control). -/
lemma vals : ∀ n ≤ 15, a n = ([1, 10, 100, 1011, 10000, 101111, 1000000, 10111111, 100000000, 1011111111, 10000000000, 101111111111, 1000000000000, 10111111111111, 100000000000000, 1011111111111111] : List ℕ).getD n 0 := by
  intro n hn
  rw [a_eq n]
  revert n
  decide +kernel

lemma v0 : a 0 = 1 := vals 0 (by norm_num)
lemma v1 : a 1 = 10 := vals 1 (by norm_num)
lemma v2 : a 2 = 100 := vals 2 (by norm_num)
lemma v3 : a 3 = 1011 := vals 3 (by norm_num)
lemma v4 : a 4 = 10000 := vals 4 (by norm_num)
lemma v5 : a 5 = 101111 := vals 5 (by norm_num)
lemma v6 : a 6 = 1000000 := vals 6 (by norm_num)
lemma rel (n : ℕ) (hn : 2 ≤ n) :
    a (n + 2) = 10 ^ 2 * a n + (if bgOf n then ∑ j ∈ Finset.range 2, 10 ^ (2 - 1 - j) else 0) := by
  unfold a
  rw [show n + 2 + 1 = (n + 1) + 2 by ring, Finset.sum_range_add, period n (by omega),
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < n + 1 := Finset.mem_range.mp hd
    split_ifs
    · rw [← pow_add]; congr 1; omega
    · simp
  · have h : ∀ j ∈ Finset.range 2,
        (if state n (((n + 1 + j : ℕ) : ℤ), 0) then 10 ^ (n + 2 - (n + 1 + j)) else 0) =
        if bgOf n then 10 ^ (2 - 1 - j) else 0 := by
      intro j _
      rw [outside n (by omega) _ (by unfold W; push_cast; omega),
        show n + 2 - (n + 1 + j) = 2 - 1 - j by omega]
    rw [Finset.sum_congr rfl h]
    cases bgOf n <;> simp

lemma cf0 (m : ℕ) : ((10 : ℚ) - 1) * (a (2 + 2 * m) : ℚ) + 0 = (900 : ℚ) * (10 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (2 + 2 * m) = false := by
    intro m
    unfold bgOf
    rw [show (2 + 2 * m - 0) % 2 = 0 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 2 + 2 * 0 = 2 by ring, v2]
    norm_num
  | succ m ih =>
    rw [show 2 + 2 * (m + 1) = (2 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_neg (by decide)]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (10 : ℚ) ^ 2 * ih

lemma cfn0 (n : ℕ) (h1 : 2 ≤ n) (h2 : n % 2 = 0) : (10 : ℚ) ^ 2 * (((10 : ℚ) - 1) * (a n : ℚ) + 0) = (900 : ℚ) * (10 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + 2 * m := ⟨(n - 2) / 2, by omega⟩
  have h := cf0 m
  rw [pow_add]
  linear_combination (10 : ℚ) ^ 2 * h

lemma cf1 (m : ℕ) : ((10 : ℚ) - 1) * (a (3 + 2 * m) : ℚ) + 1 = (9100 : ℚ) * (10 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (3 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (3 + 2 * m - 0) % 2 = 1 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 3 + 2 * 0 = 3 by ring, v3]
    norm_num
  | succ m ih =>
    rw [show 3 + 2 * (m + 1) = (3 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (10 : ℚ) ^ 2 * ih

lemma cfn1 (n : ℕ) (h1 : 2 ≤ n) (h2 : n % 2 = 1) : (10 : ℚ) ^ 3 * (((10 : ℚ) - 1) * (a n : ℚ) + 1) = (9100 : ℚ) * (10 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 2 * m := ⟨(n - 3) / 2, by omega⟩
  have h := cf1 m
  rw [pow_add]
  linear_combination (10 : ℚ) ^ 3 * h

lemma gfrec0 (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) = ((101 : ℚ)) * (a (n - 2) : ℚ) + ((-100 : ℚ)) * (a (n - 4) : ℚ) := by
  rcases Nat.lt_or_ge n 6 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6] at *
  · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · obtain ⟨q, rfl⟩ : ∃ q, n = 6 + 2 * q := ⟨(n - 6) / 2, by omega⟩
      have c0 := cfn0 (6 + 2 * q) (by omega) (by omega)
      rw [show 6 + 2 * q - 2 = 4 + 2 * q by omega]
      have c2 := cfn0 (4 + 2 * q) (by omega) (by omega)
      rw [show 6 + 2 * q - 4 = 2 + 2 * q by omega]
      have c4 := cfn0 (2 + 2 * q) (by omega) (by omega)
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c2 c4 ⊢
      push_cast at c0 c2 c4 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 2 * ((10 : ℚ) - 1))) * c0 + (-((101 : ℚ)) / ((10 : ℚ) ^ 2 * ((10 : ℚ) - 1))) * c2 + (-((-100 : ℚ)) / ((10 : ℚ) ^ 2 * ((10 : ℚ) - 1))) * c4
    · obtain ⟨q, rfl⟩ : ∃ q, n = 7 + 2 * q := ⟨(n - 7) / 2, by omega⟩
      have c0 := cfn1 (7 + 2 * q) (by omega) (by omega)
      rw [show 7 + 2 * q - 2 = 5 + 2 * q by omega]
      have c2 := cfn1 (5 + 2 * q) (by omega) (by omega)
      rw [show 7 + 2 * q - 4 = 3 + 2 * q by omega]
      have c4 := cfn1 (3 + 2 * q) (by omega) (by omega)
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c2 c4 ⊢
      push_cast at c0 c2 c4 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 3 * ((10 : ℚ) - 1))) * c0 + (-((101 : ℚ)) / ((10 : ℚ) ^ 3 * ((10 : ℚ) - 1))) * c2 + (-((-100 : ℚ)) / ((10 : ℚ) ^ 3 * ((10 : ℚ) - 1))) * c4

open PowerSeries in
/-- G.f.: (1+10*x-x^2+x^3) / ((1-x)*(1+x)*(1-10*x)*(1+10*x)) -/
theorem gf0 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1+10*X-X ^ 2+X ^ 3)) * (((1-X)*(1+X)*(1-10*X)*(1+10*X)))⁻¹ := by
  set G : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ))
  have hden : constantCoeff ((((1-X)*(1+X)*(1-10*X)*(1+10*X))) : ℚ⟦X⟧) ≠ 0 := by simp
  have eQ : G * (((1-X)*(1+X)*(1-10*X)*(1+10*X))) = C ((1 : ℚ)) * G + C ((-101 : ℚ)) * (G * X ^ 2) + C ((100 : ℚ)) * (G * X ^ 4) := by
    simp only [map_neg, map_ofNat, map_one, map_div₀, map_natCast]; ring
  have eP : (((1+10*X-X ^ 2+X ^ 3)) : ℚ⟦X⟧) = C ((1 : ℚ)) + C ((10 : ℚ)) * X ^ 1 + C ((-1 : ℚ)) * X ^ 2 + C ((1 : ℚ)) * X ^ 3 := by
    simp only [map_neg, map_ofNat, map_one, map_div₀, map_natCast]; ring
  have key : G * (((1-X)*(1+X)*(1-10*X)*(1+10*X))) = (1+10*X-X ^ 2+X ^ 3) := by
    rw [eQ, eP]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, G, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6]
    · simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, if_true, if_false, ↓reduceIte, ne_eq, not_false_eq_true]
      have hr := gfrec0 n hn
      linear_combination ((1 : ℚ)) * hr
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ hden, mul_one]

/-- a(n) = (-10-(-10)^n+10*(-1)^n+181*10^n)/180 -/
theorem closed1 (n : ℕ)  : (a n : ℚ) = (((((-(10 : ℚ)) - ((-(10 : ℚ)) ^ n)) + ((10 : ℚ) * ((-(1 : ℚ)) ^ n))) + ((181 : ℚ) * ((10 : ℚ) ^ n))) / (180 : ℚ)) := by
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2] at *
  · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 + 2 * q := ⟨(n - 2) / 2, by omega⟩
      have c0 := cfn0 (2 + 2 * q) (by omega) (by omega)
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul, neg_pow (10 : ℚ)] at c0 ⊢
      push_cast at c0 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 2 * ((10 : ℚ) - 1))) * c0
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 + 2 * q := ⟨(n - 3) / 2, by omega⟩
      have c0 := cfn1 (3 + 2 * q) (by omega) (by omega)
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul, neg_pow (10 : ℚ)] at c0 ⊢
      push_cast at c0 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 3 * ((10 : ℚ) - 1))) * c0

open PowerSeries in
/-! ## The statement's definitions and the bridge -/

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj :
    A = (1 + 10 * X - X ^ 2 + X ^ 3) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X))⁻¹ ∧
    (∀ n : ℕ, (a n : ℚ) = (-10 - (-10) ^ n + 10 * (-1) ^ n + 181 * 10 ^ n) / 180) := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  exact ⟨gf0,
    fun n => (closed1 n).trans (by ring)⟩

end OMA.S_oeis_a277865

theorem OMA.solution : type_of% @OMA.S_oeis_a277865.main :=
  OMA.S_oeis_a277865.conj
