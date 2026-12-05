import OMAStatements.S_oeis_a273387

namespace OMA.S_oeis_a273387

/-! ## A finite certificate: stages `0..4` on the window `[-4, 4]²` -/

lemma countP_const (p : ℤ × ℤ) (f : ℤ × ℤ → Bool) (b : Bool) (h : ∀ q ∈ nbrs p, f q = b) :
    (nbrs p).countP f = cond b 4 0 := by
  have h1 := h (p.1 + 1, p.2) (by simp [nbrs])
  have h2 := h (p.1 - 1, p.2) (by simp [nbrs])
  have h3 := h (p.1, p.2 + 1) (by simp [nbrs])
  have h4 := h (p.1, p.2 - 1) (by simp [nbrs])
  cases b <;> simp [nbrs, h1, h2, h3, h4]

def W : ℕ := 4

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

/-- The stages `0..4`, computed outside Lean and checked cell by cell below. -/
def stages : List (Bool × List ℕ) :=
  [(false, [0, 0, 0, 0, 16, 0, 0, 0, 0]),
    (true, [511, 511, 511, 495, 471, 495, 511, 511, 511]),
    (true, [511, 511, 511, 455, 471, 455, 511, 511, 511]),
    (true, [511, 511, 511, 511, 511, 511, 511, 511, 511]),
    (true, [511, 511, 511, 511, 511, 511, 511, 511, 511])]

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
    (∀ t < 4, stepOK (stages.getD t default) (stages.getD (t + 1) default) = true ∧
      borderOK (stages.getD t default) = true) ∧
    stages.getD 4 default = stages.getD 3 default := by
  decide +kernel

/-- The index of the stage shown at time `t`. -/
def idx (t : ℕ) : ℕ := if t < 3 then t else 3 + (t - 3) % 1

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
        idx t + 1 = idx (t + 1) ∨ idx t + 1 = 4 ∧ idx (t + 1) = 3) with h | ⟨h, h'⟩
      · rw [h, stageOf]
      · rw [h, stages_ok.2.2, stageOf, h']
    funext p
    rw [sim, ← h]
    exact step_border t (stageOf t) _ (congrFun ih) h2 h1 p

/-- The background bit shown at time `t ≥ 3`. -/
def bgOf (t : ℕ) : Bool := (stages.getD (3 + (t - 3) % 1) default).1

lemma outside (t : ℕ) (ht : 3 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [state_eq]
  unfold sim stageOf decode bgOf idx
  rw [if_neg hp, if_neg (show ¬ (t < 3) by omega)]

def aSim (n : ℕ) : ℤ :=
  ((∑ x ∈ Finset.range (2 * (n + 1) + 1), ∑ y ∈ Finset.range (2 * (n + 1) + 1), if sim (n + 1) ((x : ℤ) - (n + 1 : ℕ), (y : ℤ) - (n + 1 : ℕ)) then 1 else 0 : ℕ) : ℤ) - ((∑ x ∈ Finset.range (2 * n + 1), ∑ y ∈ Finset.range (2 * n + 1), if sim n ((x : ℤ) - n, (y : ℤ) - n) then 1 else 0 : ℕ) : ℤ)

lemma a_eq (n : ℕ) : a n = aSim n := by
  unfold a aSim
  simp only [state_eq]

/-- The values a(0..16); the listed terms are among them (control). -/
lemma vals : ∀ n ≤ 16, a n = ([4, 12, 32, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136] : List ℤ).getD n 0 := by
  intro n hn
  rw [a_eq n]
  revert n
  decide +kernel

lemma v0 : a 0 = 4 := vals 0 (by norm_num)
lemma v1 : a 1 = 12 := vals 1 (by norm_num)
lemma v2 : a 2 = 32 := vals 2 (by norm_num)
lemma v3 : a 3 = 32 := vals 3 (by norm_num)
lemma v4 : a 4 = 40 := vals 4 (by norm_num)
lemma v5 : a 5 = 48 := vals 5 (by norm_num)
lemma v6 : a 6 = 56 := vals 6 (by norm_num)
/-! ## Counting ON cells: outside the window every cell shows the background -/

/-- The number of ON cells of stage `n` in the square `[-n, n]²`. -/
def cnt (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2 * n + 1), ∑ y ∈ Finset.range (2 * n + 1),
    if state n ((x : ℤ) - n, (y : ℤ) - n) then 1 else 0

lemma sum_window (g : ℤ → ℤ) (hg : ∀ z : ℤ, (W : ℤ) < z ∨ z < -(W : ℤ) → g z = 0) (n : ℕ)
    (hn : W ≤ n) :
    ∑ x ∈ Finset.range (2 * n + 1), g ((x : ℤ) - n) =
      ∑ i ∈ Finset.range (2 * W + 1), g ((i : ℤ) - W) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', hg _ (by push_cast; omega), hg _ (by push_cast; omega), add_zero,
      add_zero, ← ih]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    push_cast
    ring

lemma sum_window2 (g : ℤ → ℤ → ℤ)
    (hg : ∀ x y : ℤ, (W : ℤ) < x ∨ x < -(W : ℤ) ∨ (W : ℤ) < y ∨ y < -(W : ℤ) → g x y = 0) (n : ℕ)
    (hn : W ≤ n) :
    ∑ x ∈ Finset.range (2 * n + 1), ∑ y ∈ Finset.range (2 * n + 1), g ((x : ℤ) - n) ((y : ℤ) - n) =
      ∑ i ∈ Finset.range (2 * W + 1), ∑ j ∈ Finset.range (2 * W + 1), g ((i : ℤ) - W) ((j : ℤ) - W) := by
  have h1 : ∀ x ∈ Finset.range (2 * n + 1),
      ∑ y ∈ Finset.range (2 * n + 1), g ((x : ℤ) - n) ((y : ℤ) - n) =
        ∑ j ∈ Finset.range (2 * W + 1), g ((x : ℤ) - n) ((j : ℤ) - W) :=
    fun x _ => sum_window (g ((x : ℤ) - n)) (fun z hz => hg _ _ (by omega)) n hn
  rw [Finset.sum_congr rfl h1]
  exact sum_window (fun z => ∑ j ∈ Finset.range (2 * W + 1), g z ((j : ℤ) - W))
    (fun z hz => Finset.sum_eq_zero fun j _ => hg _ _ (by omega)) n hn

/-- A cell minus the background, as an integer. -/
def dl (n : ℕ) (x y : ℤ) : ℤ := (if state n (x, y) then 1 else 0) - (if bgOf n then 1 else 0)

lemma dl_out (n : ℕ) (hn : 3 ≤ n) (x y : ℤ)
    (h : (W : ℤ) < x ∨ x < -(W : ℤ) ∨ (W : ℤ) < y ∨ y < -(W : ℤ)) : dl n x y = 0 := by
  unfold dl
  rw [outside n hn (x, y) (by simp only; omega)]
  simp

lemma cnt_eq (n : ℕ) (hn : 4 ≤ n) :
    (cnt n : ℤ) = (if bgOf n then 1 else 0) * (2 * (n : ℤ) + 1) ^ 2 +
      ∑ i ∈ Finset.range (2 * W + 1), ∑ j ∈ Finset.range (2 * W + 1),
        dl n ((i : ℤ) - W) ((j : ℤ) - W) := by
  have e : ∀ x y : ℤ, (if state n (x, y) then (1 : ℤ) else 0) = (if bgOf n then 1 else 0) + dl n x y := by
    intro x y; unfold dl; ring
  have hW : W ≤ n := by unfold W; omega
  unfold cnt
  push_cast
  simp only [e]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_add_distrib), Finset.sum_add_distrib,
    sum_window2 (dl n) (fun x y h => dl_out n (by omega) x y h) n hW]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

lemma cntn0 (n : ℕ) (h1 : 4 ≤ n) (h2 : n % 1 = 0) :
    (cnt n : ℚ) = 1 * (2 * (n : ℚ) + 1) ^ 2 + (0 : ℚ) := by
  have hk : 3 + (n - 3) % 1 = 3 := by omega
  have hb : bgOf n = true := by unfold bgOf; rw [hk]; rfl
  have hd : ∑ i ∈ Finset.range (2 * W + 1), ∑ j ∈ Finset.range (2 * W + 1),
      dl n ((i : ℤ) - W) ((j : ℤ) - W) = 0 := by
    unfold dl
    rw [state_eq n, hb]
    unfold sim stageOf idx
    rw [if_neg (by omega), hk]
    decide +kernel
  have h := cnt_eq n h1
  rw [hb, hd, if_pos rfl] at h
  have hc : (cnt n : ℚ) = ((cnt n : ℤ) : ℚ) := by norm_cast
  rw [hc, h]
  push_cast
  ring

lemma cfn0 (n : ℕ) (h1 : 4 ≤ n) (h2 : n % 1 = 0) :
    (a n : ℚ) = (1 * (2 * (n : ℚ) + 3) ^ 2 + (0 : ℚ)) - (1 * (2 * (n : ℚ) + 1) ^ 2 + (0 : ℚ)) := by
  have e1 := cntn0 (n + 1) (by omega) (by omega)
  have e0 := cntn0 n h1 h2
  have ha : (a n : ℚ) = (cnt (n + 1) : ℚ) - (cnt n : ℚ) := by
    show (((cnt (n + 1) : ℤ) - (cnt n : ℤ) : ℤ) : ℚ) = _
    push_cast
    ring
  rw [ha, e1, e0]
  push_cast
  ring

/-- a(n) = 8*(1+n) for n>2 -/
theorem closed0 (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = ((8 : ℚ) * ((1 : ℚ) + (n : ℚ))) := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4] at *
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 + q := ⟨n - 4, by omega⟩
    have c0 := cfn0 (4 + q) (by omega) (by omega)
    try simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 ⊢
    push_cast at c0 ⊢
    linear_combination (1 / (1 : ℚ)) * c0

/-- a(n) = 2*a(n-1)-a(n-2) for n>4 -/
theorem recurrence1 (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = (((2 : ℤ) * (a (n - 1) : ℤ)) - (a (n - 2) : ℤ)) := by
  rcases Nat.lt_or_ge n 6 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6] at *
  · suffices hq : (a n : ℚ) = (((2 : ℚ) * (a (n - 1) : ℚ)) - (a (n - 2) : ℚ)) by exact_mod_cast hq
    obtain ⟨q, rfl⟩ : ∃ q, n = 6 + q := ⟨n - 6, by omega⟩
    have c0 := cfn0 (6 + q) (by omega) (by omega)
    rw [show 6 + q - 1 = 5 + q by omega]
    have c1 := cfn0 (5 + q) (by omega) (by omega)
    rw [show 6 + q - 2 = 4 + q by omega]
    have c2 := cfn0 (4 + q) (by omega) (by omega)
    try simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c1 c2 ⊢
    push_cast at c0 c1 c2 ⊢
    linear_combination (1 / (1 : ℚ)) * c0 + (-((2 : ℚ)) / (1 : ℚ)) * c1 + (-((-1 : ℚ)) / (1 : ℚ)) * c2

lemma gfrec2 (n : ℕ) (hn : 5 ≤ n) : (a n : ℚ) = ((2 : ℚ)) * (a (n - 1) : ℚ) + ((-1 : ℚ)) * (a (n - 2) : ℚ) := by
  rcases Nat.lt_or_ge n 6 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6] at *
  · obtain ⟨q, rfl⟩ : ∃ q, n = 6 + q := ⟨n - 6, by omega⟩
    have c0 := cfn0 (6 + q) (by omega) (by omega)
    rw [show 6 + q - 1 = 5 + q by omega]
    have c1 := cfn0 (5 + q) (by omega) (by omega)
    rw [show 6 + q - 2 = 4 + q by omega]
    have c2 := cfn0 (4 + q) (by omega) (by omega)
    try simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c1 c2 ⊢
    push_cast at c0 c1 c2 ⊢
    linear_combination (1 / (1 : ℚ)) * c0 + (-((2 : ℚ)) / (1 : ℚ)) * c1 + (-((-1 : ℚ)) / (1 : ℚ)) * c2

open PowerSeries in
/-- G.f.: 4*(1+x+3*x^2-5*x^3+2*x^4) / (1-x)^2 -/
theorem gf2 : PowerSeries.mk (fun n => (a n : ℚ)) = (4*(1+X+3*X ^ 2-5*X ^ 3+2*X ^ 4)) * ((1-X) ^ 2)⁻¹ := by
  set G : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ))
  have hden : constantCoeff (((1-X) ^ 2) : ℚ⟦X⟧) ≠ 0 := by simp
  have eQ : G * ((1-X) ^ 2) = C ((1 : ℚ)) * G + C ((-2 : ℚ)) * (G * X ^ 1) + C ((1 : ℚ)) * (G * X ^ 2) := by
    simp only [map_neg, map_ofNat, map_one, map_div₀, map_natCast]; ring
  have eP : ((4*(1+X+3*X ^ 2-5*X ^ 3+2*X ^ 4)) : ℚ⟦X⟧) = C ((4 : ℚ)) + C ((4 : ℚ)) * X ^ 1 + C ((12 : ℚ)) * X ^ 2 + C ((-20 : ℚ)) * X ^ 3 + C ((8 : ℚ)) * X ^ 4 := by
    simp only [map_neg, map_ofNat, map_one, map_div₀, map_natCast]; ring
  have key : G * ((1-X) ^ 2) = 4*(1+X+3*X ^ 2-5*X ^ 3+2*X ^ 4) := by
    rw [eQ, eP]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, G, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6]
    · simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, if_true, if_false, ↓reduceIte, ne_eq, not_false_eq_true]
      have hr := gfrec2 n hn
      linear_combination ((1 : ℚ)) * hr
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ hden, mul_one]

/-! ## The statement's definitions and the bridge -/

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj :
    (∀ n : ℕ, 2 < n → (a n : ℚ) = 8 * (1 + n)) ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2)) ∧
    A = (4 * (1 + X + 3 * X ^ 2 - 5 * X ^ 3 + 2 * X ^ 4)) * ((1 - X) ^ 2)⁻¹ := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  exact ⟨fun n hn => (closed0 n (by omega)).trans (by ring),
    fun n hn => (recurrence1 n (by omega)).trans (by ring),
    gf2⟩

end OMA.S_oeis_a273387

theorem OMA.solution : type_of% @OMA.S_oeis_a273387.main :=
  OMA.S_oeis_a273387.conj
