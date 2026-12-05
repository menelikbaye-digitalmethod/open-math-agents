import OMAStatements.S_mo_226489

namespace Mo226489Proof

open OMA.S_mo_226489

lemma inTable_one (n : ℕ) : InTable n 1 := ⟨le_rfl, Nat.one_le_two_pow⟩

lemma inTable_top (n : ℕ) : InTable n (2 ^ n) := ⟨Nat.one_le_two_pow, le_rfl⟩

def red (m a : ℕ) : ℕ := if a % 2 ^ m = 0 then 2 ^ m else a % 2 ^ m

lemma red_inTable (m a : ℕ) : InTable m (red m a) := by
  unfold red
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  split_ifs with h
  · exact ⟨by omega, le_rfl⟩
  · exact ⟨by omega, le_of_lt (Nat.mod_lt a hpos)⟩

lemma red_modEq (m a : ℕ) : red m a ≡ a [MOD 2 ^ m] := by
  unfold red
  split_ifs with h
  · change 2 ^ m % 2 ^ m = a % 2 ^ m
    rw [Nat.mod_self, h]
  · exact Nat.mod_modEq a (2 ^ m)

lemma red_eq_of_inTable {m a : ℕ} (ha : InTable m a) : red m a = a := by
  unfold red
  rcases ha with ⟨h1, h2⟩
  by_cases h : a = 2 ^ m
  · subst h; simp
  · have hlt : a < 2 ^ m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega

lemma red_eq_of_modEq {m a b : ℕ} (h : a ≡ b [MOD 2 ^ m]) : red m a = red m b := by
  unfold red
  change a % 2 ^ m = b % 2 ^ m at h
  rw [h]

lemma lt_two_pow_succ_max (a b : ℕ) : a < 2 ^ (max a b + 1) ∧ b < 2 ^ (max a b + 1) := by
  have h1 : max a b < 2 ^ (max a b + 1) :=
    lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  omega

lemma sub_mod_of_dvd {M N x : ℕ} (hM : 0 < M) (hdvd : M ∣ N) (hx : x ≤ N) :
    (N - x) % M = (M - x % M) % M := by
  rcases hdvd with ⟨q, rfl⟩
  have hxm : x % M < M := Nat.mod_lt x hM
  have hdiv : M * (x / M) + x % M = x := Nat.div_add_mod x M
  by_cases h0 : x % M = 0
  · have hq : x / M ≤ q := by
      by_contra hlt
      have hlt' : q < x / M := Nat.lt_of_not_ge hlt
      have : M * q < M * (x / M) := Nat.mul_lt_mul_of_pos_left hlt' hM
      omega
    have hrew : M * q - x = M * (q - x / M) := by
      have : M * (q - x / M) + M * (x / M) = M * q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      omega
    rw [hrew, h0, Nat.sub_zero, Nat.mul_mod_right, Nat.mod_self]
  · have hq : x / M + 1 ≤ q := by
      by_contra hlt
      have hle : q ≤ x / M := by omega
      have : M * q ≤ M * (x / M) := Nat.mul_le_mul_left M hle
      omega
    have hrew : M * q - x = (M - x % M) + M * (q - (x / M + 1)) := by
      have : M * (q - (x / M + 1)) + M * (x / M + 1) = M * q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      have hmul : M * (x / M + 1) = M * (x / M) + M := Nat.mul_succ M (x / M)
      omega
    rw [hrew, Nat.add_mul_mod_self_left]

lemma eq_add_of_mod_eq {M U V : ℕ} (hU1 : M < U) (hU2 : U ≤ M + M)
    (hV1 : 1 ≤ V) (hV2 : V ≤ M) (hmod : U % M = V % M) : U = V + M := by
  have hU_sub : U = (U - M) + M := by omega
  have hU_mod : U % M = (U - M) % M := by
    conv_lhs => rw [hU_sub]
    rw [Nat.add_mod_right]
  have h1 : (U - M) % M = V % M := by omega
  by_cases hVtop : V = M
  · rw [hVtop, Nat.mod_self] at h1
    have hUM_le : U - M ≤ M := by omega
    have hUM_pos : 0 < U - M := by omega
    by_cases hlt : U - M < M
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · omega
  · have hVlt : V < M := by omega
    rw [Nat.mod_eq_of_lt hVlt] at h1
    by_cases hUMtop : U - M = M
    · rw [hUMtop, Nat.mod_self] at h1; omega
    · have hUMlt : U - M < M := by omega
      rw [Nat.mod_eq_of_lt hUMlt] at h1; omega

/-- Binary popcount (number of 1-bits). -/
def popcount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + popcount (n / 2)

lemma popcount_zero : popcount 0 = 0 := by unfold popcount; simp

lemma popcount_eq_of_pos {n : ℕ} (hn : n ≠ 0) :
    popcount n = n % 2 + popcount (n / 2) := by
  conv_lhs => unfold popcount
  simp [hn]

lemma popcount_two_mul (n : ℕ) : popcount (2 * n) = popcount n := by
  by_cases hn : n = 0
  · subst hn; simp [popcount_zero]
  · rw [popcount_eq_of_pos (by omega)]
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n) / 2 = n := by omega
    rw [h1, h2, Nat.zero_add]

lemma popcount_two_mul_add_one (n : ℕ) : popcount (2 * n + 1) = popcount n + 1 := by
  rw [popcount_eq_of_pos (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2]; omega

lemma popcount_add_two_pow {M r : ℕ} (hr : r < 2 ^ M) :
    popcount (2 ^ M + r) = popcount r + 1 := by
  induction M generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp [popcount_zero, popcount_eq_of_pos]
  | succ M ih =>
    have h2 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ]; ring
    have hr2 : r / 2 < 2 ^ M := by omega
    by_cases hpar : r % 2 = 0
    · have hrew : 2 ^ (M + 1) + r = 2 * (2 ^ M + r / 2) := by omega
      have hrew2 : r = 2 * (r / 2) := by omega
      rw [hrew, popcount_two_mul, ih hr2]
      conv_rhs => rw [hrew2, popcount_two_mul]
    · have hrew : 2 ^ (M + 1) + r = 2 * (2 ^ M + r / 2) + 1 := by omega
      have hrew2 : r = 2 * (r / 2) + 1 := by omega
      rw [hrew, popcount_two_mul_add_one, ih hr2]
      conv_rhs => rw [hrew2, popcount_two_mul_add_one]

lemma popcount_mul_two_pow (k n : ℕ) : popcount (2 ^ k * n) = popcount n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by rw [Nat.pow_succ]; ring
    rw [h, popcount_two_mul, ih]

lemma popcount_le_of_lt_two_pow : ∀ k n, n < 2 ^ k → popcount n ≤ k := by
  intro k
  induction k with
  | zero =>
    intro n hn; have : n = 0 := by omega
    subst this; simp [popcount_zero]
  | succ k ih =>
    intro n hn
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    by_cases hn0 : n = 0
    · subst hn0; simp [popcount_zero]
    · rw [popcount_eq_of_pos hn0]
      have hdiv : n / 2 < 2 ^ k := by omega
      have := ih (n / 2) hdiv
      omega

lemma popcount_lt_of_lt_two_pow_sub_one : ∀ k n, 0 < k → n < 2 ^ k - 1 → popcount n < k := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro n _ hn
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    by_cases hn0 : n = 0
    · subst hn0; simp [popcount_zero]
    · rw [popcount_eq_of_pos hn0]
      by_cases hpar : n % 2 = 0
      · have hle : popcount (n / 2) ≤ k := popcount_le_of_lt_two_pow k (n / 2) (by omega)
        omega
      · by_cases hk : k = 0
        · subst hk; omega
        · have hdiv : n / 2 < 2 ^ k - 1 := by
            have hkpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
          have hlt := ih (n / 2) (by omega) hdiv
          omega

lemma two_pow_popcount_le_succ (n : ℕ) : 2 ^ popcount n ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [popcount_zero]
    · rw [popcount_eq_of_pos hn]
      have hih := ih (n / 2) (Nat.div_lt_self (by omega) (by omega))
      by_cases hpar : n % 2 = 0
      · rw [hpar, Nat.zero_add]; omega
      · have h1 : n % 2 = 1 := by omega
        rw [h1, Nat.add_comm, Nat.pow_succ]; omega

/-- Power-of-two predicate `∃ r, n = 2 ^ r`. -/
def IsPow2 (n : ℕ) : Prop := ∃ r : ℕ, n = 2 ^ r

lemma dvd_two_pow_isPow2 {p n : ℕ} (hp : p ∣ 2 ^ n) : IsPow2 p := by
  induction n generalizing p with
  | zero =>
    simp only [pow_zero, Nat.dvd_one] at hp
    exact ⟨0, by simp [hp]⟩
  | succ n ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
    rw [h2] at hp
    by_cases hpar : p % 2 = 0
    · have hp2 : p = 2 * (p / 2) := by omega
      rw [hp2] at hp
      have hd : p / 2 ∣ 2 ^ n := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).1 hp
      rcases ih hd with ⟨r, hr⟩
      exact ⟨r + 1, by rw [hp2, hr, Nat.pow_succ]; ring⟩
    · rcases hp with ⟨k, hk⟩
      have hmod := congrArg (· % 2) hk
      rw [Nat.mul_mod_right, Nat.mul_mod] at hmod
      have hp1 : p % 2 = 1 := by omega
      have hk_even : k % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · exact hk0
        · rw [hp1, hk1] at hmod; simp at hmod
      have h2k : k = 2 * (k / 2) := by omega
      have hdiv : p * (k / 2) = 2 ^ n := by
        have : 2 * (p * (k / 2)) = 2 * 2 ^ n := by
          calc 2 * (p * (k / 2)) = p * (2 * (k / 2)) := by ring
            _ = p * k := by rw [← h2k]
            _ = 2 * 2 ^ n := hk.symm
        omega
      exact ih ⟨k / 2, hdiv.symm⟩

lemma pow2_dvd_or_dvd {a b : ℕ} (ha : IsPow2 a) (hb : IsPow2 b) : a ∣ b ∨ b ∣ a := by
  rcases ha with ⟨r, rfl⟩
  rcases hb with ⟨s, rfl⟩
  by_cases h : r ≤ s
  · left; exact Nat.pow_dvd_pow 2 h
  · right; exact Nat.pow_dvd_pow 2 (by omega)

lemma pow2_dvd_iff_le {a b : ℕ} (ha : IsPow2 a) (hb : IsPow2 b) : a ∣ b ↔ a ≤ b := by
  rcases ha with ⟨r, rfl⟩
  rcases hb with ⟨s, rfl⟩
  constructor
  · intro h; exact Nat.le_of_dvd (Nat.two_pow_pos s) h
  · intro h
    have hrs : r ≤ s := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 h
    exact Nat.pow_dvd_pow 2 hrs

section LaverBasics

variable (op : ℕ → ℕ → ℕ → ℕ) (hop : IsLaverFamily op)
include hop

lemma inTable_mem {n x y : ℕ} (hx : InTable n x) (hy : InTable n y) :
    InTable n (op n x y) := (hop n).1 x y hx hy

lemma op_one_eq {n x : ℕ} (hx : InTable n x) :
    op n x 1 = if x = 2 ^ n then 1 else x + 1 := (hop n).2.1 x hx

lemma op_ld {n x y z : ℕ} (hx : InTable n x) (hy : InTable n y) (hz : InTable n z) :
    op n x (op n y z) = op n (op n x y) (op n x z) := (hop n).2.2 x y z hx hy hz

lemma op_top_left (n : ℕ) : ∀ y, InTable n y → op n (2 ^ n) y = y := by
  intro y hy
  rcases hy with ⟨hy1, hy2⟩
  induction y with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simpa using op_one_eq op hop (inTable_top n)
    · have hk_in : InTable n k := ⟨by omega, by omega⟩
      have hk1 : op n k 1 = k + 1 := by
        rw [op_one_eq op hop hk_in]; split_ifs <;> omega
      have htop1 : op n (2 ^ n) 1 = 1 := by
        simpa using op_one_eq op hop (inTable_top n)
      rw [← hk1, op_ld op hop (inTable_top n) hk_in (inTable_one n),
          ih (by omega) (by omega), htop1, hk1]

lemma op_succ_right {n x y : ℕ} (hx : InTable n x) (hxl : x < 2 ^ n)
    (hy : InTable n y) (hyl : y < 2 ^ n) :
    op n x (y + 1) = op n (op n x y) (x + 1) := by
  have hy1 : op n y 1 = y + 1 := by
    rw [op_one_eq op hop hy, if_neg (by omega)]
  have hx1 : op n x 1 = x + 1 := by
    rw [op_one_eq op hop hx, if_neg (by omega)]
  rw [← hy1, op_ld op hop hx hy (inTable_one n), hx1]

lemma op_gt_left (n : ℕ) : ∀ d x, x + d = 2 ^ n → 0 < d → InTable n x →
    ∀ y, InTable n y → x < op n x y := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x hxd hd hx y hy
    rcases hy with ⟨hy1, hy2⟩
    induction y with
    | zero => omega
    | succ k ihy =>
      by_cases hk : k = 0
      · subst hk
        rw [op_one_eq op hop hx, if_neg (by omega)]; omega
      · have hk_in : InTable n k := ⟨by omega, by omega⟩
        have hlt : x < op n x k := ihy (by omega) (by omega)
        have hux : InTable n (op n x k) := inTable_mem op hop hx hk_in
        have hux2 : op n x k ≤ 2 ^ n := hux.2
        rw [op_succ_right op hop hx (by omega) hk_in (by omega)]
        by_cases htop : op n x k = 2 ^ n
        · rw [htop, op_top_left op hop n (x + 1) ⟨by omega, by omega⟩]; omega
        · have hd' : 2 ^ n - op n x k < d := by omega
          have hgt := ih (2 ^ n - op n x k) hd' (op n x k) (by omega) (by omega) hux
            (x + 1) ⟨by omega, by omega⟩
          omega

lemma op_top_right {n x : ℕ} (hx : InTable n x) : op n x (2 ^ n) = 2 ^ n := by
  by_cases htop : x = 2 ^ n
  · subst htop; exact op_top_left op hop n (2 ^ n) (inTable_top n)
  · have h1 : op n x 1 = x + 1 := by
      simp [op_one_eq op hop hx, htop]
    have htop1 : op n (2 ^ n) 1 = 1 := by
      simpa using op_one_eq op hop (inTable_top n)
    have hEq : op n (op n x (2 ^ n)) (x + 1) = x + 1 := by
      have h := op_ld op hop hx (inTable_top n) (inTable_one n)
      rw [htop1, h1] at h
      exact h.symm
    have hu_in : InTable n (op n x (2 ^ n)) := inTable_mem op hop hx (inTable_top n)
    have hu2 : op n x (2 ^ n) ≤ 2 ^ n := hu_in.2
    have hx2 : x ≤ 2 ^ n := hx.2
    have hu_gt : x < op n x (2 ^ n) :=
      op_gt_left op hop n (2 ^ n - x) x (by omega) (by omega) hx (2 ^ n) (inTable_top n)
    by_contra hne
    have hgt := op_gt_left op hop n (2 ^ n - op n x (2 ^ n)) (op n x (2 ^ n))
      (by omega) (by omega) hu_in (x + 1) ⟨by omega, by omega⟩
    omega

lemma red_succ (m a : ℕ) : red m (a + 1) = op m (red m a) 1 := by
  rw [op_one_eq op hop (red_inTable m a)]
  unfold red
  by_cases hm : m = 0
  · subst hm; simp [Nat.mod_one]
  · have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have h2 : 1 < 2 ^ m := Nat.one_lt_two_pow hm
    have hadd : (a + 1) % 2 ^ m = (a % 2 ^ m + 1) % 2 ^ m := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt h2]
    by_cases h0 : a % 2 ^ m = 0
    · simp only [h0, ↓reduceIte]
      rw [h0, Nat.zero_add, Nat.mod_eq_of_lt h2] at hadd
      rw [hadd]; simp
    · simp only [h0, ↓reduceIte]
      have hlt : a % 2 ^ m < 2 ^ m := Nat.mod_lt a hpos
      have hne : a % 2 ^ m ≠ 2 ^ m := by omega
      simp only [hne, ↓reduceIte]
      by_cases hlast : a % 2 ^ m + 1 = 2 ^ m
      · rw [hadd, hlast, Nat.mod_self]; simp
      · have hlt2 : a % 2 ^ m + 1 < 2 ^ m := by omega
        rw [hadd, Nat.mod_eq_of_lt hlt2]
        have hne0 : a % 2 ^ m + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]

lemma op_red {m n : ℕ} (hmn : m ≤ n) :
    ∀ d x, x + d = 2 ^ n → InTable n x → ∀ y, InTable n y →
      red m (op n x y) = op m (red m x) (red m y) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x hxd hx y hy
    by_cases hd : d = 0
    · have hxtop : x = 2 ^ n := by omega
      subst hxtop
      rw [op_top_left op hop n y hy]
      have hdvd : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 hmn
      have hrm : red m (2 ^ n) = 2 ^ m := by
        unfold red; simp [Nat.mod_eq_zero_of_dvd hdvd]
      rw [hrm, op_top_left op hop m (red m y) (red_inTable m y)]
    · rcases hy with ⟨hy1, hy2⟩
      induction y with
      | zero => omega
      | succ k ihy =>
        by_cases hk : k = 0
        · subst hk
          have h1 : op n x 1 = x + 1 := by
            rw [op_one_eq op hop hx, if_neg (by omega)]
          rw [h1, red_succ op hop m x]
          have hr1 : red m 1 = 1 := red_eq_of_inTable (inTable_one m)
          rw [hr1]
        · have hk_in : InTable n k := ⟨by omega, by omega⟩
          rw [op_succ_right op hop hx (by omega) hk_in (by omega)]
          have hu_in : InTable n (op n x k) := inTable_mem op hop hx hk_in
          have hu2 : op n x k ≤ 2 ^ n := hu_in.2
          have hu_gt : x < op n x k :=
            op_gt_left op hop n d x hxd (by omega) hx k hk_in
          have hStep := ih (2 ^ n - op n x k) (by omega) (op n x k) (by omega) hu_in
            (x + 1) ⟨by omega, by omega⟩
          rw [hStep, ihy (by omega) (by omega), red_succ op hop m x,
              ← op_ld op hop (red_inTable m x) (red_inTable m k) (inTable_one m),
              ← red_succ op hop m k]

lemma op_shift (n x y : ℕ) (hx : InTable n x) (hy : InTable n y) :
    op (n + 1) (x + 2 ^ n) (y + 2 ^ n) = op n x y + 2 ^ n := by
  have h2pow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; ring
  have hx' : InTable (n + 1) (x + 2 ^ n) := by rcases hx with ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  have hy' : InTable (n + 1) (y + 2 ^ n) := by rcases hy with ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  by_cases htop : x = 2 ^ n
  · subst htop
    have h2 : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := h2pow.symm
    rw [h2, op_top_left op hop (n + 1) (y + 2 ^ n) hy', op_top_left op hop n y hy]
  · have hx1 : 1 ≤ x := hx.1
    have hx2 : x ≤ 2 ^ n := hx.2
    have hgt : x + 2 ^ n < op (n + 1) (x + 2 ^ n) (y + 2 ^ n) :=
      op_gt_left op hop (n + 1) (2 ^ (n + 1) - (x + 2 ^ n)) (x + 2 ^ n)
        (by omega) (by omega) hx' (y + 2 ^ n) hy'
    have hle : op (n + 1) (x + 2 ^ n) (y + 2 ^ n) ≤ 2 ^ (n + 1) :=
      (inTable_mem op hop hx' hy').2
    have hmod : red n (op (n + 1) (x + 2 ^ n) (y + 2 ^ n)) = op n x y := by
      rw [op_red op hop (Nat.le_succ n) (2 ^ (n + 1) - (x + 2 ^ n)) (x + 2 ^ n)
            (by omega) hx' (y + 2 ^ n) hy']
      have hrx : red n (x + 2 ^ n) = x := by
        rw [red_eq_of_modEq (show x + 2 ^ n ≡ x [MOD 2 ^ n] from by simp [Nat.ModEq]),
            red_eq_of_inTable hx]
      have hry : red n (y + 2 ^ n) = y := by
        rw [red_eq_of_modEq (show y + 2 ^ n ≡ y [MOD 2 ^ n] from by simp [Nat.ModEq]),
            red_eq_of_inTable hy]
      rw [hrx, hry]
    have hmeq : op (n + 1) (x + 2 ^ n) (y + 2 ^ n) % 2 ^ n = op n x y % 2 ^ n :=
      (red_modEq n _).symm.trans (by rw [hmod])
    have hres_in : InTable n (op n x y) := inTable_mem op hop hx hy
    exact eq_add_of_mod_eq (by omega) (by omega) hres_in.1 hres_in.2 hmeq

omit hop in
def bs (a b : ℕ) : ℕ :=
  let n := max a b + 1
  2 ^ n - op n (2 ^ n - a) (2 ^ n - b)

lemma bs_eq_of_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    bs op a b = 2 ^ n - op n (2 ^ n - a) (2 ^ n - b) := by
  have hstep : ∀ k m, a < 2 ^ m → b < 2 ^ m →
      2 ^ (m + k) - op (m + k) (2 ^ (m + k) - a) (2 ^ (m + k) - b) =
      2 ^ m - op m (2 ^ m - a) (2 ^ m - b) := by
    intro k
    induction k with
    | zero => intros; simp
    | succ k ih =>
      intro m ham hbm
      have hm_le : 2 ^ m ≤ 2 ^ (m + k) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right m k)
      have ha' : a < 2 ^ (m + k) := lt_of_lt_of_le ham hm_le
      have hb' : b < 2 ^ (m + k) := lt_of_lt_of_le hbm hm_le
      have h2 : 2 ^ (m + (k + 1)) = 2 ^ (m + k) + 2 ^ (m + k) := by
        rw [← Nat.add_assoc, Nat.pow_succ]; ring
      have hax : InTable (m + k) (2 ^ (m + k) - a) := ⟨by omega, by omega⟩
      have hby : InTable (m + k) (2 ^ (m + k) - b) := ⟨by omega, by omega⟩
      have hsub_a : 2 ^ (m + (k + 1)) - a = (2 ^ (m + k) - a) + 2 ^ (m + k) := by omega
      have hsub_b : 2 ^ (m + (k + 1)) - b = (2 ^ (m + k) - b) + 2 ^ (m + k) := by omega
      rw [hsub_a, hsub_b, ← Nat.add_assoc,
          op_shift op hop (m + k) (2 ^ (m + k) - a) (2 ^ (m + k) - b) hax hby]
      have h2' : 2 ^ (m + k + 1) = 2 ^ (m + k) + 2 ^ (m + k) := by rw [Nat.pow_succ]; ring
      have hle' : op (m + k) (2 ^ (m + k) - a) (2 ^ (m + k) - b) ≤ 2 ^ (m + k) :=
        (inTable_mem op hop hax hby).2
      rw [← ih m ham hbm]; omega
  unfold bs
  set m := max a b + 1
  have hm := lt_two_pow_succ_max a b
  by_cases h : n ≤ m
  · have := hstep (m - n) n ha hb
    rwa [Nat.add_sub_of_le h] at this
  · have h' : m ≤ n := by omega
    have := hstep (n - m) m hm.1 hm.2
    rw [Nat.add_sub_of_le h'] at this
    exact this.symm

lemma bs_zero_left (b : ℕ) : bs op 0 b = b := by
  set n := b + 1
  have hb : b < 2 ^ n := lt_trans (Nat.lt_succ_self b) Nat.lt_two_pow_self
  rw [bs_eq_of_lt op hop (Nat.two_pow_pos n) hb, Nat.sub_zero,
      op_top_left op hop n (2 ^ n - b) ⟨by omega, by omega⟩]
  omega

lemma bs_zero_right (a : ℕ) : bs op a 0 = 0 := by
  set n := a + 1
  have ha : a < 2 ^ n := lt_trans (Nat.lt_succ_self a) Nat.lt_two_pow_self
  rw [bs_eq_of_lt op hop ha (Nat.two_pow_pos n), Nat.sub_zero,
      op_top_right op hop ⟨by omega, by omega⟩, Nat.sub_self]

lemma bs_lt {a : ℕ} (ha : 0 < a) (b : ℕ) : bs op a b < a := by
  have ha' : a < 2 ^ (max a b + 1) := (lt_two_pow_succ_max a b).1
  have hb' : b < 2 ^ (max a b + 1) := (lt_two_pow_succ_max a b).2
  rw [bs_eq_of_lt op hop ha' hb']
  have hgt := op_gt_left op hop (max a b + 1) a (2 ^ (max a b + 1) - a)
    (by omega) ha ⟨by omega, by omega⟩ (2 ^ (max a b + 1) - b) ⟨by omega, by omega⟩
  omega

lemma bs_lt_two_pow {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : bs op a b < 2 ^ n := by
  by_cases ha0 : a = 0
  · subst ha0; rwa [bs_zero_left op hop]
  · exact lt_trans (bs_lt op hop (by omega) b) ha

lemma bs_ld (a b c : ℕ) : bs op a (bs op b c) = bs op (bs op a b) (bs op a c) := by
  set n := max a (max b c) + 1
  have h1 : max a (max b c) < 2 ^ n := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  have ha : a < 2 ^ n := by omega
  have hb : b < 2 ^ n := by omega
  have hc : c < 2 ^ n := by omega
  have hbc : bs op b c < 2 ^ n := bs_lt_two_pow op hop hb hc
  have hab : bs op a b < 2 ^ n := bs_lt_two_pow op hop ha hb
  have hac : bs op a c < 2 ^ n := bs_lt_two_pow op hop ha hc
  rw [bs_eq_of_lt op hop ha hbc, bs_eq_of_lt op hop hab hac,
      bs_eq_of_lt op hop hb hc, bs_eq_of_lt op hop ha hb, bs_eq_of_lt op hop ha hc]
  have ha_in : InTable n (2 ^ n - a) := ⟨by omega, by omega⟩
  have hb_in : InTable n (2 ^ n - b) := ⟨by omega, by omega⟩
  have hc_in : InTable n (2 ^ n - c) := ⟨by omega, by omega⟩
  have h1' : 2 ^ n - (2 ^ n - op n (2 ^ n - b) (2 ^ n - c)) = op n (2 ^ n - b) (2 ^ n - c) := by
    have := (inTable_mem op hop hb_in hc_in).2; omega
  have h2' : 2 ^ n - (2 ^ n - op n (2 ^ n - a) (2 ^ n - b)) = op n (2 ^ n - a) (2 ^ n - b) := by
    have := (inTable_mem op hop ha_in hb_in).2; omega
  have h3' : 2 ^ n - (2 ^ n - op n (2 ^ n - a) (2 ^ n - c)) = op n (2 ^ n - a) (2 ^ n - c) := by
    have := (inTable_mem op hop ha_in hc_in).2; omega
  rw [h1', h2', h3', op_ld op hop ha_in hb_in hc_in]

lemma bs_step_pred {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    bs op a (b - 1) = bs op (bs op a b) (a - 1) := by
  have ha' : a < 2 ^ (max a b + 1) := (lt_two_pow_succ_max a b).1
  have hb' : b < 2 ^ (max a b + 1) := (lt_two_pow_succ_max a b).2
  have hab : bs op a b < 2 ^ (max a b + 1) := bs_lt_two_pow op hop ha' hb'
  rw [bs_eq_of_lt op hop ha' (by omega), bs_eq_of_lt op hop hab (by omega),
      bs_eq_of_lt op hop ha' hb']
  have ha_in : InTable (max a b + 1) (2 ^ (max a b + 1) - a) := ⟨by omega, by omega⟩
  have hb_in : InTable (max a b + 1) (2 ^ (max a b + 1) - b) := ⟨by omega, by omega⟩
  have hsub1 : 2 ^ (max a b + 1) - (b - 1) = (2 ^ (max a b + 1) - b) + 1 := by omega
  have hsub2 : 2 ^ (max a b + 1) - (a - 1) = (2 ^ (max a b + 1) - a) + 1 := by omega
  have hsub3 : 2 ^ (max a b + 1) - (2 ^ (max a b + 1) -
      op (max a b + 1) (2 ^ (max a b + 1) - a) (2 ^ (max a b + 1) - b)) =
      op (max a b + 1) (2 ^ (max a b + 1) - a) (2 ^ (max a b + 1) - b) := by
    have := (inTable_mem op hop ha_in hb_in).2; omega
  rw [hsub1, hsub2, hsub3, op_succ_right op hop ha_in (by omega) hb_in (by omega)]

lemma bs_mod (m a b : ℕ) : bs op a b % 2 ^ m = bs op (a % 2 ^ m) (b % 2 ^ m) := by
  set n := max m (max a b + 1)
  have hmn : m ≤ n := le_max_left _ _
  have hm_lt : max a b + 1 ≤ n := le_max_right _ _
  have hle : 2 ^ (max a b + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hm_lt
  have h := lt_two_pow_succ_max a b
  have ha : a < 2 ^ n := lt_of_lt_of_le h.1 hle
  have hb : b < 2 ^ n := lt_of_lt_of_le h.2 hle
  have ham : a % 2 ^ m < 2 ^ m := Nat.mod_lt a (Nat.two_pow_pos m)
  have hbm : b % 2 ^ m < 2 ^ m := Nat.mod_lt b (Nat.two_pow_pos m)
  rw [bs_eq_of_lt op hop ha hb, bs_eq_of_lt op hop ham hbm]
  have ha_in : InTable n (2 ^ n - a) := ⟨by omega, by omega⟩
  have hb_in : InTable n (2 ^ n - b) := ⟨by omega, by omega⟩
  have hred := op_red op hop hmn a (2 ^ n - a) (by omega) ha_in (2 ^ n - b) hb_in
  have hdvd : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 hmn
  have hred_sub : ∀ x < 2 ^ n, red m (2 ^ n - x) = 2 ^ m - x % 2 ^ m := by
    intro x hx
    have hmeq : 2 ^ n - x ≡ 2 ^ m - x % 2 ^ m [MOD 2 ^ m] :=
      sub_mod_of_dvd (Nat.two_pow_pos m) hdvd (le_of_lt hx)
    have hxm : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (Nat.two_pow_pos m)
    rw [red_eq_of_modEq hmeq, red_eq_of_inTable ⟨by omega, by omega⟩]
  rw [hred_sub a ha, hred_sub b hb] at hred
  set U := op n (2 ^ n - a) (2 ^ n - b)
  set V := op m (2 ^ m - a % 2 ^ m) (2 ^ m - b % 2 ^ m)
  have hU : InTable n U := inTable_mem op hop ha_in hb_in
  have hV : InTable m V := inTable_mem op hop ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hUV : U % 2 ^ m = V % 2 ^ m := (red_modEq m U).symm.trans (by rw [hred])
  rw [sub_mod_of_dvd (Nat.two_pow_pos m) hdvd hU.2, hUV]
  rcases hV with ⟨hV1, hV2⟩
  by_cases hVtop : V = 2 ^ m
  · rw [hVtop, Nat.mod_self, Nat.sub_zero, Nat.sub_self, Nat.mod_self]
  · have hVlt : V < 2 ^ m := by omega
    rw [Nat.mod_eq_of_lt hVlt, Nat.mod_eq_of_lt (by omega)]

/-! ### Stage 1b: Periods, left powers, bit bounds, and subalgebra homomorphisms -/

lemma bs_two_pow_left (k j : ℕ) : bs op (2 ^ k) j = j % 2 ^ k := by
  have hlt : bs op (2 ^ k) j < 2 ^ k := bs_lt op hop (Nat.two_pow_pos k) j
  rw [← Nat.mod_eq_of_lt hlt, bs_mod op hop k (2 ^ k) j, Nat.mod_self, bs_zero_left op hop]

lemma bs_two_pow_right_eq_zero {n a : ℕ} (ha : 0 < a) (hal : a < 2 ^ n) :
    bs op a (2 ^ n) = 0 := by
  have hlt : bs op a (2 ^ n) < 2 ^ n := lt_trans (bs_lt op hop ha (2 ^ n)) hal
  rw [← Nat.mod_eq_of_lt hlt, bs_mod op hop n a (2 ^ n), Nat.mod_self, bs_zero_right op hop]

lemma exists_bs_eq_zero {a : ℕ} (ha : 0 < a) : ∃ p : ℕ, 0 < p ∧ bs op a p = 0 :=
  ⟨2 ^ a, Nat.two_pow_pos a, bs_two_pow_right_eq_zero op hop ha Nat.lt_two_pow_self⟩

/-- Period length of `a` (`a ≥ 1`) in `B_∞`, defined as 1 for `a = 0`. -/
noncomputable def per (a : ℕ) : ℕ :=
  by classical
  exact if h : 0 < a then Nat.find (exists_bs_eq_zero op hop h) else 1

lemma per_pos {a : ℕ} (ha : 0 < a) : 0 < per op hop a := by
  unfold per; simp only [ha, ↓reduceDIte]
  exact (Nat.find_spec (exists_bs_eq_zero op hop ha)).1

lemma bs_per {a : ℕ} (ha : 0 < a) : bs op a (per op hop a) = 0 := by
  unfold per; simp only [ha, ↓reduceDIte]
  exact (Nat.find_spec (exists_bs_eq_zero op hop ha)).2

lemma bs_ne_zero_of_lt_per {a i : ℕ} (ha : 0 < a) (hi : 0 < i) (hlt : i < per op hop a) :
    bs op a i ≠ 0 := by
  unfold per at hlt; simp only [ha, ↓reduceDIte] at hlt
  intro h0
  exact Nat.find_min (exists_bs_eq_zero op hop ha) hlt ⟨hi, h0⟩

lemma per_le_of_bs_eq_zero {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (h0 : bs op a p = 0) :
    per op hop a ≤ p := by
  unfold per; simp only [ha, ↓reduceDIte]
  exact Nat.find_min' (exists_bs_eq_zero op hop ha) ⟨hp, h0⟩

lemma bs_sub_eq_of_eq {a q1 q2 : ℕ} (ha : 0 < a) (heq : bs op a q1 = bs op a q2) :
    ∀ t, t ≤ q1 → t ≤ q2 → bs op a (q1 - t) = bs op a (q2 - t) := by
  intro t
  induction t with
  | zero => intros; simpa using heq
  | succ t ih =>
    intro h1 h2
    have hq1 : q1 - (t + 1) = (q1 - t) - 1 := by omega
    have hq2 : q2 - (t + 1) = (q2 - t) - 1 := by omega
    rw [hq1, hq2, bs_step_pred op hop ha (by omega), bs_step_pred op hop ha (by omega),
        ih (by omega) (by omega)]

lemma per_dvd_of_bs_eq_zero {a q : ℕ} (ha : 0 < a) (hq : bs op a q = 0) :
    per op hop a ∣ q := by
  set p := per op hop a
  have hp : 0 < p := per_pos op hop ha
  have hbp : bs op a p = 0 := bs_per op hop ha
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq0 : q = 0
    · subst hq0; exact dvd_zero p
    · have hle : p ≤ q := per_le_of_bs_eq_zero op hop ha (by omega) hq
      have hsub : bs op a (q - p) = 0 := by
        have h := bs_sub_eq_of_eq op hop ha (hq.trans hbp.symm) p hle le_rfl
        rwa [Nat.sub_self, bs_zero_right op hop] at h
      have hdvd : p ∣ q - p := ih (q - p) (by omega) hsub
      rcases hdvd with ⟨k, hk⟩
      exact ⟨k + 1, by rw [Nat.mul_succ]; omega⟩

lemma per_dvd_two_pow {n a : ℕ} (ha : 0 < a) (hal : a < 2 ^ n) : per op hop a ∣ 2 ^ n :=
  per_dvd_of_bs_eq_zero op hop ha (bs_two_pow_right_eq_zero op hop ha hal)

lemma per_isPow2 {a : ℕ} (ha : 0 < a) : IsPow2 (per op hop a) :=
  dvd_two_pow_isPow2 (per_dvd_two_pow op hop ha Nat.lt_two_pow_self)

lemma bs_add_per {a i : ℕ} (ha : 0 < a) : bs op a (i + per op hop a) = bs op a i := by
  set p := per op hop a
  have hp : 0 < p := per_pos op hop ha
  have hlt1 : a < 2 ^ (max a (i + p) + 1) := (lt_two_pow_succ_max a (i + p)).1
  have hlt2 : i + p < 2 ^ (max a (i + p) + 1) := (lt_two_pow_succ_max a (i + p)).2
  set N := 2 ^ (max a (i + p) + 1)
  have h2n : bs op a N = 0 := bs_two_pow_right_eq_zero op hop ha hlt1
  have hbp : bs op a p = 0 := bs_per op hop ha
  have h2np : bs op a (N - p) = 0 := by
    have h := bs_sub_eq_of_eq op hop ha (h2n.trans hbp.symm) p (by omega) le_rfl
    rwa [Nat.sub_self, bs_zero_right op hop] at h
  have h := bs_sub_eq_of_eq op hop ha (h2n.trans h2np.symm) (N - p - i) (by omega) (by omega)
  have h1 : N - (N - p - i) = i + p := by omega
  have h2 : N - p - (N - p - i) = i := by omega
  rwa [h1, h2] at h

lemma bs_add_mul_per {a i k : ℕ} (ha : 0 < a) : bs op a (i + k * per op hop a) = bs op a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : i + (k + 1) * per op hop a = (i + k * per op hop a) + per op hop a := by ring
    rw [h, bs_add_per op hop ha, ih]

lemma bs_mod_per {a i : ℕ} (ha : 0 < a) : bs op a (i % per op hop a) = bs op a i := by
  have hdiv := Nat.mod_add_div i (per op hop a)
  conv_rhs => rw [← hdiv, Nat.mul_comm]
  exact (bs_add_mul_per op hop ha).symm

lemma bs_eq_zero_iff {a i : ℕ} (ha : 0 < a) : bs op a i = 0 ↔ per op hop a ∣ i := by
  constructor
  · exact per_dvd_of_bs_eq_zero op hop ha
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_comm, ← Nat.zero_add (k * per op hop a), bs_add_mul_per op hop ha, bs_zero_right op hop]

lemma bs_eq_of_modEq_per {a i j : ℕ} (ha : 0 < a) (h : i ≡ j [MOD per op hop a]) :
    bs op a i = bs op a j := by
  rw [← bs_mod_per op hop ha (i := i), ← bs_mod_per op hop ha (i := j), h]

lemma bs_eq_of_modEq_of_dvd {a M i j : ℕ} (ha : 0 < a) (hdvd : per op hop a ∣ M)
    (h : i ≡ j [MOD M]) : bs op a i = bs op a j :=
  bs_eq_of_modEq_per op hop ha (h.of_dvd hdvd)

lemma bs_per_sub_one {a : ℕ} (ha : 0 < a) : bs op a (per op hop a - 1) = a - 1 := by
  have hp := per_pos op hop ha
  rw [bs_step_pred op hop ha hp, bs_per op hop ha, bs_zero_left op hop]

lemma bs_strictMono_lt_per {a : ℕ} (ha : 0 < a) :
    ∀ {i j}, i < j → j < per op hop a → bs op a i < bs op a j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ k ih =>
    have hk_ne : bs op a (k + 1) ≠ 0 := bs_ne_zero_of_lt_per op hop ha (by omega) hj
    have hstep : bs op a k < bs op a (k + 1) := by
      have hs := bs_step_pred op hop ha (show 0 < k + 1 by omega)
      simp only [Nat.add_sub_cancel] at hs
      rw [hs]
      exact bs_lt op hop (by omega) (a - 1)
    by_cases heq : i = k
    · subst heq; exact hstep
    · exact lt_trans (ih (by omega) (by omega)) hstep

lemma bs_inj_lt_per {a i j : ℕ} (ha : 0 < a) (hi : i < per op hop a) (hj : j < per op hop a)
    (heq : bs op a i = bs op a j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd heq (ne_of_lt (bs_strictMono_lt_per op hop ha h hj))
  · exact absurd heq (ne_of_gt (bs_strictMono_lt_per op hop ha h hi))

lemma per_one : per op hop 1 = 1 := by
  have hpos := per_pos op hop (by omega : 0 < 1)
  have hle := per_le_of_bs_eq_zero op hop (by omega : 0 < 1) (by omega : 0 < 1)
    (by have := bs_lt op hop (by omega : 0 < 1) 1; omega)
  omega

lemma two_le_per_of_two_le {a : ℕ} (ha : 2 ≤ a) : 2 ≤ per op hop a := by
  have hpos := per_pos op hop (by omega : 0 < a)
  by_contra hlt
  have h1 : per op hop a = 1 := by omega
  have h := bs_per_sub_one op hop (by omega : 0 < a)
  rw [h1, Nat.sub_self, bs_zero_right op hop] at h
  omega

omit hop in
/-- Iterated left power `lpow op x t`: `lpow x 0 = x`, `lpow x (t+1) = bs (lpow x t) x`. -/
def lpow (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t + 1 => bs op (lpow x t) x

lemma bs_lpow (a x t : ℕ) : bs op a (lpow op x t) = lpow op (bs op a x) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [lpow, lpow, bs_ld op hop, ih]

lemma lpow_mod (m x t : ℕ) : lpow op x t % 2 ^ m = lpow op (x % 2 ^ m) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [lpow, lpow, bs_mod op hop, ih]

lemma bs_sub_eq_lpow {x K r : ℕ} (hdvd : per op hop (x + 1) ∣ K) (hr1 : 1 ≤ r) (hr2 : r ≤ K) :
    bs op (x + 1) (K - r) = lpow op x (r - 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.sub_self, lpow]
      have hK0 : bs op (x + 1) K = 0 := (bs_eq_zero_iff op hop (by omega)).2 hdvd
      rw [bs_step_pred op hop (by omega) (by omega), hK0, bs_zero_left op hop]
      simp
    · have h1 : K - (r + 1) = (K - r) - 1 := by omega
      have h2 : r + 1 - 1 = (r - 1) + 1 := by omega
      rw [h1, h2, lpow, bs_step_pred op hop (by omega) (by omega), ih (by omega) (by omega)]
      simp

lemma bs_per_sub_eq_lpow {x r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ per op hop (x + 1)) :
    bs op (x + 1) (per op hop (x + 1) - r) = lpow op x (r - 1) :=
  bs_sub_eq_lpow op hop dvd_rfl hr1 hr2

lemma lpow_per_sub_one (x : ℕ) : lpow op x (per op hop (x + 1) - 1) = 0 := by
  have hp := per_pos op hop (by omega : 0 < x + 1)
  have h := bs_per_sub_eq_lpow op hop (x := x) (r := per op hop (x + 1)) hp le_rfl
  rw [Nat.sub_self, bs_zero_right op hop] at h
  exact h.symm

lemma lpow_ne_zero_of_lt {x t : ℕ} (ht : t + 1 < per op hop (x + 1)) :
    lpow op x t ≠ 0 := by
  have h := bs_per_sub_eq_lpow op hop (x := x) (r := t + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h
  rw [← h]
  exact bs_ne_zero_of_lt_per op hop (by omega) (by omega) (by omega)

lemma per_two_pow (k : ℕ) : per op hop (2 ^ k) = 2 ^ k := by
  have hpos := Nat.two_pow_pos k
  have hle := per_le_of_bs_eq_zero op hop hpos hpos
    (by rw [bs_two_pow_left op hop, Nat.mod_self])
  by_contra hne
  have hlt : per op hop (2 ^ k) < 2 ^ k := by omega
  have h0 := bs_per op hop hpos
  rw [bs_two_pow_left op hop, Nat.mod_eq_of_lt hlt] at h0
  have := per_pos op hop hpos
  omega

/-- Subalgebra homomorphism: for `w < per (x+1)`, `per (bs (x+1) w + 1) = per (w + 1)`
and `bs (bs (x+1) w + 1) v = bs (x+1) (bs (w+1) v)`. -/
lemma per_bs_succ_eq {x w : ℕ} (hw : w < per op hop (x + 1)) :
    per op hop (bs op (x + 1) w + 1) = per op hop (w + 1) := by
  have hpx := per_pos op hop (by omega : 0 < x + 1)
  have hpw := per_pos op hop (by omega : 0 < w + 1)
  have hpw_le : per op hop (w + 1) ≤ per op hop (x + 1) := by
    rcases per_isPow2 op hop (by omega : 0 < x + 1) with ⟨l, hl⟩
    have hlt : w + 1 ≤ 2 ^ l := by omega
    by_cases htop : w + 1 = 2 ^ l
    · rw [htop, hl, per_two_pow op hop]
    · have h1 := per_dvd_two_pow op hop (by omega : 0 < w + 1) (by omega : w + 1 < 2 ^ l)
      rw [hl]
      exact Nat.le_of_dvd (Nat.two_pow_pos l) h1
  set y := bs op (x + 1) w
  have h0 : lpow op y (per op hop (w + 1) - 1) = 0 := by
    rw [show y = bs op (x + 1) w from rfl, ← bs_lpow op hop, lpow_per_sub_one op hop w,
        bs_zero_right op hop]
  have hle1 : per op hop (y + 1) ≤ per op hop (w + 1) := by
    by_contra hgt
    have hlt' : per op hop (w + 1) < per op hop (y + 1) := by omega
    have hne := lpow_ne_zero_of_lt op hop (x := y) (t := per op hop (w + 1) - 1) (by omega)
    exact hne h0
  have hle2 : per op hop (w + 1) ≤ per op hop (y + 1) := by
    by_contra hgt
    have hlt' : per op hop (y + 1) < per op hop (w + 1) := by omega
    have hpy := per_pos op hop (by omega : 0 < y + 1)
    have h0y : lpow op y (per op hop (y + 1) - 1) = 0 := lpow_per_sub_one op hop y
    rw [show y = bs op (x + 1) w from rfl, ← bs_lpow op hop] at h0y
    have hne_w : lpow op w (per op hop (y + 1) - 1) ≠ 0 :=
      lpow_ne_zero_of_lt op hop (x := w) (t := per op hop (y + 1) - 1) (by omega)
    have hlt_w : lpow op w (per op hop (y + 1) - 1) < per op hop (x + 1) := by
      have hbw := bs_per_sub_eq_lpow op hop (x := w) (r := per op hop (y + 1)) hpy (by omega)
      rw [← hbw]
      have : bs op (w + 1) (per op hop (w + 1) - per op hop (y + 1)) < w + 1 :=
        bs_lt op hop (by omega) _
      omega
    exact bs_ne_zero_of_lt_per op hop (by omega) (by omega) hlt_w h0y
  omega

lemma bs_bs_succ_eq {x w v : ℕ} (hw : w < per op hop (x + 1)) :
    bs op (bs op (x + 1) w + 1) v = bs op (x + 1) (bs op (w + 1) v) := by
  have hper := per_bs_succ_eq op hop hw
  set p := per op hop (w + 1)
  have hp : 0 < p := per_pos op hop (by omega)
  rw [← bs_mod_per op hop (by omega : 0 < bs op (x + 1) w + 1), hper,
      ← bs_mod_per op hop (by omega : 0 < w + 1)]
  set r := v % p
  have hr : r < p := Nat.mod_lt v hp
  by_cases hr0 : r = 0
  · rw [hr0, bs_zero_right op hop, bs_zero_right op hop, bs_zero_right op hop]
  · have h1 := bs_per_sub_eq_lpow op hop (x := bs op (x + 1) w) (r := p - r) (by omega) (by omega)
    rw [hper, show p - (p - r) = r by omega] at h1
    have h2 := bs_per_sub_eq_lpow op hop (x := w) (r := p - r) (by omega) (by omega)
    rw [show p - (p - r) = r by omega] at h2
    rw [h1, h2, bs_lpow op hop]

/-- Divisibility of `x` by `2^s` propagates to every `bs (x + 1) i`. -/
lemma dvd_bs_of_dvd {s x : ℕ} (hdvd : 2 ^ s ∣ x) (i : ℕ) :
    2 ^ s ∣ bs op (x + 1) i := by
  by_cases hs : s = 0
  · subst hs; simp
  · have h1 : 1 < 2 ^ s := Nat.one_lt_two_pow hs
    have hmod : (x + 1) % 2 ^ s = 1 := by
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have h : bs op (x + 1) i % 2 ^ s = 0 := by
      rw [bs_mod op hop s (x + 1) i, hmod]
      have := bs_lt op hop (by omega : 0 < 1) (i % 2 ^ s)
      omega
    exact Nat.dvd_of_mod_eq_zero h

/-- Period doubling bound: `per (x + 1) ≤ 2 * per (x % 2^M + 1)` when `x < 2^(M+1)`. -/
lemma per_le_two_mul_mod {M x : ℕ} (hx : x < 2 ^ (M + 1)) :
    per op hop (x + 1) ≤ 2 * per op hop (x % 2 ^ M + 1) := by
  have h2M : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [Nat.pow_succ]; ring
  set r := x % 2 ^ M
  have hr : r < 2 ^ M := Nat.mod_lt x (Nat.two_pow_pos M)
  by_cases hrtop : r = 2 ^ M - 1
  · have hr1 : r + 1 = 2 ^ M := by omega
    rw [hr1, per_two_pow op hop M]
    have hle : per op hop (x + 1) ≤ 2 ^ (M + 1) := by
      by_cases hxtop : x + 1 = 2 ^ (M + 1)
      · rw [hxtop, per_two_pow op hop]
      · exact Nat.le_of_dvd (Nat.two_pow_pos _) (per_dvd_two_pow op hop (by omega) (by omega))
    omega
  · have hrm : (x + 1) % 2 ^ M = r + 1 := by
      have hdiv := Nat.div_add_mod x (2 ^ M)
      have hrew : x + 1 = 2 ^ M * (x / 2 ^ M) + (r + 1) := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    set p := per op hop (r + 1)
    have hp : 0 < p := per_pos op hop (by omega)
    have hbp : bs op (x + 1) p % 2 ^ M = 0 := by
      rw [bs_mod op hop M (x + 1) p, hrm, ← bs_mod_per op hop (by omega : 0 < r + 1)]
      have hpd : p ∣ 2 ^ M := per_dvd_two_pow op hop (by omega) (by omega)
      rw [Nat.mod_mod_of_dvd p hpd, bs_mod_per op hop (by omega : 0 < r + 1),
          bs_per op hop (by omega : 0 < r + 1)]
    have hb2p : bs op (x + 1) (2 * p) % 2 ^ M = 0 := by
      rw [bs_mod op hop M (x + 1) (2 * p), hrm]
      have hpd : p ∣ 2 ^ M := per_dvd_two_pow op hop (by omega) (by omega)
      have hdiv2 : p ∣ (2 * p) % 2 ^ M := by
        have h1 : p ∣ 2 * p := dvd_mul_left p 2
        exact (Nat.dvd_mod_iff hpd).2 h1
      exact (bs_eq_zero_iff op hop (by omega : 0 < r + 1)).2 hdiv2
    by_contra hgt
    have hlt1 : p < per op hop (x + 1) := by omega
    have hlt2 : 2 * p < per op hop (x + 1) := by omega
    have h0lt : 0 < bs op (x + 1) p := by
      have hne := bs_ne_zero_of_lt_per op hop (by omega : 0 < x + 1) hp hlt1
      omega
    have h1lt : bs op (x + 1) p < bs op (x + 1) (2 * p) :=
      bs_strictMono_lt_per op hop (by omega) (by omega) hlt2
    have h2lt : bs op (x + 1) (2 * p) < 2 ^ (M + 1) := by
      have := bs_lt op hop (by omega : 0 < x + 1) (2 * p); omega
    have hge1 : 2 ^ M ≤ bs op (x + 1) p := by
      rcases Nat.dvd_of_mod_eq_zero hbp with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        rw [hk', mul_zero] at hk; omega
      nlinarith [Nat.two_pow_pos M]
    have hge2 : 2 * 2 ^ M ≤ bs op (x + 1) (2 * p) := by
      rcases Nat.dvd_of_mod_eq_zero hb2p with ⟨k, hk⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt'
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl
        · rw [mul_zero] at hk; omega
        · rw [mul_one] at hk; omega
      nlinarith [Nat.two_pow_pos M]
    omega

/-- Period bound by popcount: `per (x + 1) ≤ 2 ^ popcount x`. -/
lemma per_le_two_pow_popcount (x : ℕ) : per op hop (x + 1) ≤ 2 ^ popcount x := by
  suffices h : ∀ M x, x < 2 ^ M → per op hop (x + 1) ≤ 2 ^ popcount x by
    exact h x x Nat.lt_two_pow_self
  intro M
  induction M with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; simp [popcount_zero, per_one op hop]
  | succ M ih =>
    intro x hx
    by_cases hlt : x < 2 ^ M
    · exact ih x hlt
    · have h2M : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [Nat.pow_succ]; ring
      have hrm : x % 2 ^ M < 2 ^ M := Nat.mod_lt x (Nat.two_pow_pos M)
      have hx_eq : x = 2 ^ M + x % 2 ^ M := by
        have hdiv := Nat.div_add_mod x (2 ^ M)
        have hq : x / 2 ^ M = 1 := by
          have hq1 : 1 ≤ x / 2 ^ M := Nat.div_pos (by omega) (Nat.two_pow_pos M)
          have hq2 : x / 2 ^ M < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos M)]; omega
          omega
        rw [hq, mul_one] at hdiv
        omega
      have hpop : popcount x = popcount (x % 2 ^ M) + 1 := by
        conv_lhs => rw [hx_eq]
        exact popcount_add_two_pow hrm
      have h1 := per_le_two_mul_mod op hop hx
      have h2 := ih (x % 2 ^ M) hrm
      rw [hpop, Nat.pow_succ]; omega

/-- Period is monotonic under reduction modulo `2^M`: `per (x % 2^M + 1) ≤ per (x + 1)`. -/
lemma per_mod_le (M x : ℕ) : per op hop (x % 2 ^ M + 1) ≤ per op hop (x + 1) := by
  set r := x % 2 ^ M
  have hr : r < 2 ^ M := Nat.mod_lt x (Nat.two_pow_pos M)
  by_cases hrtop : r = 2 ^ M - 1
  · have hr1 : r + 1 = 2 ^ M := by omega
    rw [hr1, per_two_pow op hop M]
    -- Since `(x + 1) % 2^M = 0`, `bs (x+1) i % 2^M = i % 2^M`, so `bs (x+1) i = 0 → 2^M ∣ i`
    have hx0 : (x + 1) % 2 ^ M = 0 := by
      have hdiv := Nat.div_add_mod x (2 ^ M)
      have hrew : x + 1 = 2 ^ M * (x / 2 ^ M + 1) := by rw [Nat.mul_succ]; omega
      rw [hrew, Nat.mul_mod_right]
    have h0 : bs op (x + 1) (per op hop (x + 1)) % 2 ^ M = 0 := by
      rw [bs_per op hop (by omega), Nat.zero_mod]
    rw [bs_mod op hop M (x + 1), hx0, bs_zero_left op hop] at h0
    have hdvd : 2 ^ M ∣ per op hop (x + 1) := Nat.dvd_of_mod_eq_zero h0
    exact Nat.le_of_dvd (per_pos op hop (by omega)) hdvd
  · have hrm : (x + 1) % 2 ^ M = r + 1 := by
      have hdiv := Nat.div_add_mod x (2 ^ M)
      have hrew : x + 1 = 2 ^ M * (x / 2 ^ M) + (r + 1) := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h0 : bs op (r + 1) (per op hop (x + 1) % 2 ^ M) = 0 := by
      have := congrArg (· % 2 ^ M) (bs_per op hop (by omega : 0 < x + 1))
      rw [bs_mod op hop M, hrm, Nat.zero_mod] at this
      exact this
    have hdvd : per op hop (r + 1) ∣ per op hop (x + 1) % 2 ^ M :=
      (bs_eq_zero_iff op hop (by omega)).1 h0
    have hpd : per op hop (r + 1) ∣ 2 ^ M := per_dvd_two_pow op hop (by omega) (by omega)
    have hdvd' : per op hop (r + 1) ∣ per op hop (x + 1) := (Nat.dvd_mod_iff hpd).1 hdvd
    exact Nat.le_of_dvd (per_pos op hop (by omega)) hdvd'

lemma per_bs_lt_of_lt {x y : ℕ} (hy : y < x) (hmem : ∃ i, y = bs op (x + 1) i) :
    per op hop (y + 1) < per op hop (x + 1) := by
  rcases hmem with ⟨i, rfl⟩
  rw [← bs_mod_per op hop (by omega : 0 < x + 1)] at hy ⊢
  set w := i % per op hop (x + 1)
  have hw : w < per op hop (x + 1) := Nat.mod_lt i (per_pos op hop (by omega))
  rw [per_bs_succ_eq op hop hw]
  rcases per_isPow2 op hop (by omega : 0 < x + 1) with ⟨l, hl⟩
  have hne : w ≠ per op hop (x + 1) - 1 := by
    intro heq
    rw [heq, bs_per_sub_one op hop (by omega : 0 < x + 1)] at hy
    omega
  have hwlt : w < 2 ^ l - 1 := by omega
  have hlpos : 0 < l := by
    by_contra hl0
    have : l = 0 := by omega
    subst this; omega
  have hpop := popcount_lt_of_lt_two_pow_sub_one l w hlpos hwlt
  have hbound := per_le_two_pow_popcount op hop w
  have hlt2 : 2 ^ popcount w < 2 ^ l := Nat.pow_lt_pow_right (by omega) hpop
  omega

end LaverBasics

end Mo226489Proof

/-! ### Stage 2: Arithmetic helpers and Dougherty's Section 4 (Theorem 4.1 & Corollary 4.2) -/

namespace Mo226489Proof
open OMA.S_mo_226489

lemma exists_largest_pow2_le {d : ℕ} (hd : 0 < d) :
    ∃ k, IsPow2 k ∧ k ≤ d ∧ d < 2 * k := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · subst h1; exact ⟨1, ⟨0, rfl⟩, le_rfl, by omega⟩
    · have hd2 : 0 < d / 2 := by omega
      rcases ih (d / 2) (Nat.div_lt_self hd (by omega)) hd2 with ⟨k, ⟨r, rfl⟩, hle, hlt⟩
      refine ⟨2 ^ (r + 1), ⟨r + 1, rfl⟩, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

lemma exists_largest_pow2_lt {d : ℕ} (hd : 1 < d) :
    ∃ n, IsPow2 n ∧ n < d ∧ d ≤ 2 * n := by
  rcases exists_largest_pow2_le (show 0 < d - 1 by omega) with ⟨n, hn, hle, hlt⟩
  exact ⟨n, hn, by omega, by omega⟩

lemma exists_largest_pow2_dvd {s : ℕ} (hs : 0 < s) :
    ∃ n, IsPow2 n ∧ n ∣ s ∧ (∀ m, IsPow2 m → m ∣ s → m ≤ n) ∧ 2 * n ∣ s - n := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hpar : s % 2 = 0
    · have hs_eq : s = 2 * (s / 2) := by omega
      have hs2 : 0 < s / 2 := by omega
      rcases ih (s / 2) (Nat.div_lt_self hs (by omega)) hs2 with ⟨n, ⟨r, rfl⟩, hdvd, hmax, h2n⟩
      refine ⟨2 ^ (r + 1), ⟨r + 1, rfl⟩, ?_, ?_, ?_⟩
      · rcases hdvd with ⟨q, hq⟩
        exact ⟨q, by rw [hs_eq, hq, Nat.pow_succ]; ring⟩
      · intro m ⟨e, hm⟩ hmd
        subst hm
        by_cases he : e = 0
        · subst he; simp [Nat.one_le_two_pow]
        · have he1 : 2 ^ e = 2 * 2 ^ (e - 1) := by
            have : e = (e - 1) + 1 := by omega
            conv_lhs => rw [this, Nat.pow_succ]
            ring
          have hd' : 2 ^ (e - 1) ∣ s / 2 := by
            rcases hmd with ⟨q, hq⟩
            rw [he1] at hq
            have : 2 * (s / 2) = 2 * (2 ^ (e - 1) * q) := by rw [← hs_eq, hq]; ring
            exact ⟨q, by omega⟩
          have hle := hmax (2 ^ (e - 1)) ⟨e - 1, rfl⟩ hd'
          rw [he1, Nat.pow_succ]; omega
      · rcases h2n with ⟨q, hq⟩
        have hle : 2 ^ r ≤ s / 2 := Nat.le_of_dvd hs2 hdvd
        refine ⟨q, ?_⟩
        have hsub : s - 2 ^ (r + 1) = 2 * (s / 2 - 2 ^ r) := by
          rw [hs_eq, Nat.pow_succ]; omega
        rw [hsub, hq, Nat.pow_succ]; ring
    · refine ⟨1, ⟨0, rfl⟩, one_dvd s, ?_, ?_⟩
      · intro m ⟨e, hm⟩ hmd
        subst hm
        by_cases he : e = 0
        · subst he; simp
        · exfalso
          have h2d : 2 ∣ 2 ^ e := by
            have : e = (e - 1) + 1 := by omega
            rw [this, Nat.pow_succ]; exact dvd_mul_left 2 _
          have : 2 ∣ s := dvd_trans h2d hmd
          omega
      · exact ⟨(s - 1) / 2, by omega⟩

lemma strictMono_lt_eq_id {N : ℕ} {g : ℕ → ℕ}
    (hmono : ∀ i j, i < j → j < N → g i < g j)
    (hbound : ∀ i, i < N → g i < N) : ∀ i, i < N → g i = i := by
  have hge : ∀ i, i < N → i ≤ g i := by
    intro i
    induction i with
    | zero => intros; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hmono k (k + 1) (by omega) hk
      omega
  have hle : ∀ d i, i + d = N → 0 < d → g i ≤ i := by
    intro d
    induction d with
    | zero => intros; omega
    | succ d ih =>
      intro i hid _
      by_cases hd : d = 0
      · have hlt := hbound i (by omega); omega
      · have h1 := ih (i + 1) (by omega) (by omega)
        have h2 := hmono i (i + 1) (by omega) (by omega)
        omega
  intro i hi
  have h1 := hge i hi
  have h2 := hle (N - i) i (by omega) (by omega)
  omega

section DoughertySection4

variable (op : ℕ → ℕ → ℕ → ℕ) (hop : IsLaverFamily op)
include hop

lemma two_pow_sub_two_pow_le_of_dvd {n x l : ℕ}
    (hdvd : 2 ^ n ∣ x) (hper : per op hop (x + 1) = 2 ^ l) :
    2 ^ (l + n) - 2 ^ n ≤ x := by
  rcases hdvd with ⟨u, rfl⟩
  have hpop : popcount (2 ^ n * u) = popcount u := popcount_mul_two_pow n u
  have h1 : 2 ^ l ≤ 2 ^ popcount u := by
    rw [← hper, ← hpop]; exact per_le_two_pow_popcount op hop (2 ^ n * u)
  have h2 : 2 ^ popcount u ≤ u + 1 := two_pow_popcount_le_succ u
  have h3 : 2 ^ l - 1 ≤ u := by omega
  have hmul : (2 ^ l - 1) * 2 ^ n ≤ u * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) h3
  have hsub : (2 ^ l - 1) * 2 ^ n = 2 ^ (l + n) - 2 ^ n := by
    rw [Nat.sub_mul, one_mul, Nat.pow_add]
  rw [hsub, Nat.mul_comm] at hmul
  exact hmul

lemma bs_two_pow_sub_two_pow {l n : ℕ}
    (hper : per op hop (2 ^ (l + n) - 2 ^ n + 1) = 2 ^ l) (i : ℕ) :
    bs op (2 ^ (l + n) - 2 ^ n + 1) i = 2 ^ n * (i % 2 ^ l) := by
  have hpos_n : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpos_l : 0 < 2 ^ l := Nat.two_pow_pos l
  have hle_pow : 2 ^ n ≤ 2 ^ (l + n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left n l)
  have hdvd_x : 2 ^ n ∣ 2 ^ (l + n) - 2 ^ n := by
    refine ⟨2 ^ l - 1, ?_⟩
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.pow_add, Nat.mul_comm]
  set x := 2 ^ (l + n) - 2 ^ n
  let g : ℕ → ℕ := fun j => bs op (x + 1) j / 2 ^ n
  have hg_mul : ∀ j, bs op (x + 1) j = 2 ^ n * g j := fun j =>
    (Nat.mul_div_cancel' (dvd_bs_of_dvd op hop hdvd_x j)).symm
  have hg_mono : ∀ j1 j2, j1 < j2 → j2 < 2 ^ l → g j1 < g j2 := by
    intro j1 j2 h12 h2
    have hlt := bs_strictMono_lt_per op hop (by omega : 0 < x + 1) h12 (by rw [hper]; exact h2)
    rw [hg_mul j1, hg_mul j2] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hg_bound : ∀ j, j < 2 ^ l → g j < 2 ^ l := by
    intro j _
    have hlt : bs op (x + 1) j < x + 1 := bs_lt op hop (by omega) j
    have hx_le : x + 1 ≤ 2 ^ (l + n) := by omega
    rw [hg_mul j] at hlt
    rw [Nat.pow_add, Nat.mul_comm (2 ^ l) (2 ^ n)] at hx_le
    have : 2 ^ n * g j < 2 ^ n * 2 ^ l := lt_of_lt_of_le hlt hx_le
    exact Nat.lt_of_mul_lt_mul_left this
  have hg_id := strictMono_lt_eq_id hg_mono hg_bound
  rw [← bs_mod_per op hop (by omega : 0 < x + 1), hper, hg_mul,
      hg_id (i % 2 ^ l) (Nat.mod_lt i hpos_l)]

/-- The statement of Dougherty's Theorem 4.1 at a single `a`. -/
def Thm41At (a : ℕ) : Prop :=
  ∀ x y m n l : ℕ,
    a = x + 2 ^ (m * n) * y →
    IsPow2 n →
    y < 2 ^ n →
    2 ^ ((m + 1) * n) ∣ x →
    per op hop (x + 1) = 2 ^ l →
    l ≤ n →
    ∀ i w y', y' < 2 ^ n →
      bs op (2 ^ (l + n) - 2 ^ n + y + 1) i = 2 ^ n * w + y' →
      bs op (a + 1) i = bs op (x + 1) w + 2 ^ (m * n) * y'

/-- The nonzero-`y` restriction of Theorem 4.1 at `a` (used in Lemma 4.3). -/
def Thm41PosAt (a : ℕ) : Prop :=
  ∀ x y m n l : ℕ,
    a = x + 2 ^ (m * n) * y →
    0 < y →
    IsPow2 n →
    y < 2 ^ n →
    2 ^ ((m + 1) * n) ∣ x →
    per op hop (x + 1) = 2 ^ l →
    l ≤ n →
    ∀ i w y', y' < 2 ^ n →
      bs op (2 ^ (l + n) - 2 ^ n + y + 1) i = 2 ^ n * w + y' →
      bs op (a + 1) i = bs op (x + 1) w + 2 ^ (m * n) * y'

/-- Period equality deduced from `Thm41At a`. -/
lemma per_eq_of_thm41 {a x y m n l : ℕ}
    (h41 : ∀ i w y', y' < 2 ^ n →
      bs op (2 ^ (l + n) - 2 ^ n + y + 1) i = 2 ^ n * w + y' →
      bs op (a + 1) i = bs op (x + 1) w + 2 ^ (m * n) * y')
    (hy : y < 2 ^ n) (hperx : per op hop (x + 1) = 2 ^ l) :
    per op hop (a + 1) = per op hop (2 ^ (l + n) - 2 ^ n + y + 1) := by
  have hpos_n : 0 < 2 ^ n := Nat.two_pow_pos n
  have hle_pow : 2 ^ n ≤ 2 ^ (l + n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left n l)
  set c := 2 ^ (l + n) - 2 ^ n + y
  have hiff : ∀ i, bs op (a + 1) i = 0 ↔ bs op (c + 1) i = 0 := by
    intro i
    set u := bs op (c + 1) i
    set w := u / 2 ^ n
    set y' := u % 2 ^ n
    have hy' : y' < 2 ^ n := Nat.mod_lt u hpos_n
    have hu_eq : u = 2 ^ n * w + y' := (Nat.div_add_mod u (2 ^ n)).symm
    have ha_eq := h41 i w y' hy' hu_eq
    have hu_lt : u < 2 ^ (l + n) := by
      have : u < c + 1 := bs_lt op hop (by omega) i
      omega
    have hw_lt : w < 2 ^ l := by
      rw [Nat.div_lt_iff_lt_mul hpos_n]
      rw [Nat.pow_add] at hu_lt
      exact hu_lt
    have hmn_pos : 0 < 2 ^ (m * n) := Nat.two_pow_pos _
    constructor
    · intro h0
      rw [ha_eq] at h0
      have h1 : bs op (x + 1) w = 0 := by omega
      have h2 : y' = 0 := by
        have : 2 ^ (m * n) * y' = 0 := by omega
        exact (Nat.mul_eq_zero.1 this).resolve_left (by omega)
      have hw0 : w = 0 := by
        by_contra hne
        exact bs_ne_zero_of_lt_per op hop (by omega) (Nat.pos_of_ne_zero hne)
          (by rw [hperx]; exact hw_lt) h1
      rw [hu_eq, hw0, h2]; simp
    · intro h0
      have hw0 : w = 0 := by rw [show w = u / 2 ^ n from rfl, h0]; simp
      have hy'0 : y' = 0 := by rw [show y' = u % 2 ^ n from rfl, h0]; simp
      rw [ha_eq, hw0, hy'0, bs_zero_right op hop]; simp
  have h1 : per op hop (a + 1) ≤ per op hop (c + 1) :=
    per_le_of_bs_eq_zero op hop (by omega) (per_pos op hop (by omega))
      ((hiff _).2 (bs_per op hop (by omega)))
  have h2 : per op hop (c + 1) ≤ per op hop (a + 1) :=
    per_le_of_bs_eq_zero op hop (by omega) (per_pos op hop (by omega))
      ((hiff _).1 (bs_per op hop (by omega)))
  omega

/-- Corollary 4.2 derived from `Thm41PosAt` (so it applies whenever `y = 2^n - 1 > 0`, i.e. `n ≥ 1`). -/
lemma cor42_of_thm41Pos {a x m n l : ℕ}
    (hpos : Thm41PosAt op hop a)
    (ha : a = x + 2 ^ (m * n) * (2 ^ n - 1))
    (hn : IsPow2 n) (hxd : 2 ^ ((m + 1) * n) ∣ x)
    (hperx : per op hop (x + 1) = 2 ^ l) (hln : l ≤ n) :
    per op hop (a + 1) = 2 ^ (l + n) ∧
    ∀ i i', i' < 2 ^ n →
      bs op (a + 1) (2 ^ n * i + i') = bs op (x + 1) i + 2 ^ (m * n) * i' := by
  have hn_pos : 0 < n := by rcases hn with ⟨r, rfl⟩; exact Nat.two_pow_pos r
  have h2n_ge : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn_pos
    simpa using this
  have hy_pos : 0 < 2 ^ n - 1 := by omega
  have hy_lt : 2 ^ n - 1 < 2 ^ n := by omega
  have h41 := hpos x (2 ^ n - 1) m n l ha hy_pos hn hy_lt hxd hperx hln
  have hle_pow : 2 ^ n ≤ 2 ^ (l + n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left n l)
  have hsimp : 2 ^ (l + n) - 2 ^ n + (2 ^ n - 1) + 1 = 2 ^ (l + n) := by omega
  constructor
  · have hp := per_eq_of_thm41 op hop h41 hy_lt hperx
    rw [hsimp, per_two_pow op hop] at hp
    exact hp
  · intro i i' hi'
    have hbmod : bs op (2 ^ (l + n)) (2 ^ n * i + i') = 2 ^ n * (i % 2 ^ l) + i' := by
      rw [bs_two_pow_left op hop]
      have hdiv := Nat.div_add_mod i (2 ^ l)
      have hrew : 2 ^ n * i + i' = (2 ^ n * (i % 2 ^ l) + i') + 2 ^ (l + n) * (i / 2 ^ l) := by
        rw [Nat.pow_add]; nlinarith
      have hlt : 2 ^ n * (i % 2 ^ l) + i' < 2 ^ (l + n) := by
        have h1 : i % 2 ^ l < 2 ^ l := Nat.mod_lt i (Nat.two_pow_pos l)
        rw [Nat.pow_add]; nlinarith
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hres := h41 (2 ^ n * i + i') (i % 2 ^ l) i' hi' (by rw [hsimp]; exact hbmod)
    rw [hres, ← hperx, bs_mod_per op hop (by omega)]

/-- Lemma 4.3: Assuming `Thm41PosAt` for all `a < L`, `per (2^s' - 2^s + 1) = 2^(s' - s)`. -/
lemma lemma43 {L : ℕ} (hIH : ∀ a < L, Thm41PosAt op hop a) :
    ∀ d s s', s' - s = d → s ≤ s' → 2 ^ s' - 2 ^ s < L →
      (∃ k, IsPow2 k ∧ k ∣ 2 * s ∧ d ≤ k) →
      per op hop (2 ^ s' - 2 ^ s + 1) = 2 ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro s s' hd hss' hlt ⟨k, hk, hkd, hdk⟩
    by_cases hd0 : d = 0
    · have heq : s' = s := by omega
      subst heq; simp [hd0, per_one op hop]
    · by_cases hd1 : d = 1
      · have hs' : s' = s + 1 := by omega
        have hsub : 2 ^ s' - 2 ^ s = 2 ^ s := by rw [hs', Nat.pow_succ]; omega
        rw [hsub, hd1]
        have hpop : popcount (2 ^ s) = 1 := by
          have := popcount_mul_two_pow s 1
          rw [mul_one] at this
          rw [this, popcount_eq_of_pos (by omega), show (1 : ℕ) / 2 = 0 by omega, popcount_zero]
        have hle := per_le_two_pow_popcount op hop (2 ^ s)
        rw [hpop] at hle
        have hge := two_le_per_of_two_le op hop (show 2 ≤ 2 ^ s + 1 by have := Nat.one_le_two_pow (n := s); omega)
        omega
      · rcases exists_largest_pow2_lt (show 1 < d by omega) with ⟨n, hn, hnd, hdn⟩
        have h2n_le_k : 2 * n ≤ k := by
          rcases hn with ⟨r, rfl⟩
          rcases hk with ⟨e, rfl⟩
          have hlt2 : 2 ^ r < 2 ^ e := lt_of_lt_of_le hnd hdk
          have hre : r < e := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hlt2
          have hle2 : 2 ^ (r + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) hre
          rw [Nat.pow_succ] at hle2; omega
        have h2n_dvd_k : 2 * n ∣ k := by
          have h2np : IsPow2 (2 * n) := by rcases hn with ⟨r, rfl⟩; exact ⟨r + 1, by rw [Nat.pow_succ]; ring⟩
          exact (pow2_dvd_iff_le h2np hk).2 h2n_le_k
        have hn_dvd_s : n ∣ s := by
          have h2nd : 2 * n ∣ 2 * s := dvd_trans h2n_dvd_k hkd
          exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).1 h2nd
        have hsn_le : s + n ≤ s' := by omega
        have h2sn_lt : 2 ^ s' - 2 ^ (s + n) < L := by
          have : 2 ^ s ≤ 2 ^ (s + n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right s n)
          omega
        have hih := ih (s' - (s + n)) (by omega) (s + n) s' rfl hsn_le h2sn_lt
          ⟨2 * n, by rcases hn with ⟨r, rfl⟩; exact ⟨r + 1, by rw [Nat.pow_succ]; ring⟩,
           by rcases hn_dvd_s with ⟨q, rfl⟩; exact ⟨q + 1, by ring⟩, by omega⟩
        -- Apply Corollary 4.2 with x = 2^s' - 2^(s+n), m = s / n, n = n, l = s' - (s + n)
        set m := s / n
        have hmn : m * n = s := by
          rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hn_dvd_s
        have hm1n : (m + 1) * n = s + n := by rw [Nat.add_mul, one_mul, hmn]
        have hx_dvd : 2 ^ ((m + 1) * n) ∣ 2 ^ s' - 2 ^ (s + n) := by
          rw [hm1n]
          refine ⟨2 ^ (s' - (s + n)) - 1, ?_⟩
          rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_add, Nat.add_sub_of_le hsn_le]
        have ha_eq : 2 ^ s' - 2 ^ s = (2 ^ s' - 2 ^ (s + n)) + 2 ^ (m * n) * (2 ^ n - 1) := by
          rw [hmn, Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_add]
          have h1 : 2 ^ s ≤ 2 ^ (s + n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right s n)
          have h2 : 2 ^ (s + n) ≤ 2 ^ s' := Nat.pow_le_pow_right (by omega) hsn_le
          omega
        have hcor := (cor42_of_thm41Pos op hop (hIH _ hlt) ha_eq hn hx_dvd hih (by omega)).1
        rw [hcor, show s' - (s + n) + n = d by omega]

/-- Lemma 4.4: Assuming `Thm41PosAt` for all `a < L`, block-shift formula for `x + 2^s`. -/
lemma lemma44 {L : ℕ} (hIH : ∀ a < L, Thm41PosAt op hop a) :
    ∀ s x l, x + 2 ^ s - 1 < L → 2 ^ s ∣ x → per op hop (x + 1) = 2 ^ l →
      (∃ n, IsPow2 n ∧ n ∣ s ∧ l ≤ n) →
      per op hop (x + 2 ^ s) = 2 ^ (l + s) ∧
      ∀ i i', i' < 2 ^ s → bs op (x + 2 ^ s) (2 ^ s * i + i') = bs op (x + 1) i + i' := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x l hlt hxd hperx ⟨n0, hn0, hn0d, hln0⟩
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨by simpa using hperx, ?_⟩
      intro i i' hi'
      have hi'0 : i' = 0 := by omega
      subst hi'0; simp
    · rcases exists_largest_pow2_dvd (show 0 < s by omega) with ⟨n, hn, hnd, hmax, h2nd⟩
      have hln : l ≤ n := le_trans hln0 (hmax n0 hn0 hn0d)
      have hn_pos : 0 < n := by rcases hn with ⟨r, rfl⟩; exact Nat.two_pow_pos r
      have hn_le_s : n ≤ s := Nat.le_of_dvd (by omega) hnd
      set m := s / n - 1
      have hsn_div : 1 ≤ s / n := Nat.div_pos hn_le_s hn_pos
      have hm1n : (m + 1) * n = s := by
        have h1 : m + 1 = s / n := by omega
        rw [h1, Nat.mul_comm]; exact Nat.mul_div_cancel' hnd
      have hmn : m * n = s - n := by
        have : (m + 1) * n = m * n + n := by ring
        omega
      set a' := x + 2 ^ (s - n) * (2 ^ n - 1)
      have ha'_lt : a' < L := by
        have hmul : 2 ^ (s - n) * (2 ^ n - 1) = 2 ^ s - 2 ^ (s - n) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_add, Nat.sub_add_cancel hn_le_s]
        have hpos2 : 1 ≤ 2 ^ (s - n) := Nat.one_le_two_pow
        have hpos3 : 2 ^ (s - n) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (Nat.sub_le s n)
        omega
      have ha'_eq : a' = x + 2 ^ (m * n) * (2 ^ n - 1) := by rw [hmn]
      have hxd' : 2 ^ ((m + 1) * n) ∣ x := by rwa [hm1n]
      have hcor := cor42_of_thm41Pos op hop (hIH a' ha'_lt) ha'_eq hn hxd' hperx hln
      have ha'_add : a' + 2 ^ (s - n) = x + 2 ^ s := by
        have hmul : 2 ^ (s - n) * (2 ^ n - 1) = 2 ^ s - 2 ^ (s - n) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_add, Nat.sub_add_cancel hn_le_s]
        have hpos3 : 2 ^ (s - n) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (Nat.sub_le s n)
        omega
      have ha'_dvd : 2 ^ (s - n) ∣ a' := by
        have h1 : 2 ^ (s - n) ∣ x := dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le s n)) hxd
        exact Nat.dvd_add h1 (dvd_mul_right _ _)
      have h2np : IsPow2 (2 * n) := by rcases hn with ⟨r, rfl⟩; exact ⟨r + 1, by rw [Nat.pow_succ]; ring⟩
      have hih := ih (s - n) (by omega) a' (l + n) (by omega) ha'_dvd hcor.1 ⟨2 * n, h2np, h2nd, by omega⟩
      rw [ha'_add] at hih
      constructor
      · rw [hih.1, show l + n + (s - n) = l + s by omega]
      · intro i i' hi'
        have hpos_sn : 0 < 2 ^ (s - n) := Nat.two_pow_pos _
        set j := i' / 2 ^ (s - n)
        set k := i' % 2 ^ (s - n)
        have hk : k < 2 ^ (s - n) := Nat.mod_lt i' hpos_sn
        have hj : j < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul hpos_sn, ← Nat.pow_add, Nat.add_comm, Nat.sub_add_cancel hn_le_s]
          exact hi'
        have hdiv : 2 ^ (s - n) * j + k = i' := Nat.div_add_mod i' (2 ^ (s - n))
        have hrew : 2 ^ s * i + i' = 2 ^ (s - n) * (2 ^ n * i + j) + k := by
          have hs_eq : 2 ^ s = 2 ^ (s - n) * 2 ^ n := by
            rw [← Nat.pow_add, Nat.sub_add_cancel hn_le_s]
          nlinarith
        rw [hrew, hih.2 (2 ^ n * i + j) k hk, hcor.2 i j hj, hmn]
        omega

/-- Lemma 4.5 (Dougherty's commented-out self-contained proof): assuming `Thm41PosAt` for `< L`,
if `a = 2^n * x + y < L` with `n` a power of 2, `x < 2^n`, `y < 2^n - 1`, then `per (a + 1) ≤ 2^n`. -/
lemma lemma45 {L : ℕ} (hIH : ∀ a < L, Thm41PosAt op hop a) :
    ∀ a, a < L → ∀ n x y, IsPow2 n → a = 2 ^ n * x + y → x < 2 ^ n → y < 2 ^ n - 1 →
      per op hop (a + 1) ≤ 2 ^ n := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro haL n x y hn ha hx hy
    have hn_pos : 0 < n := by rcases hn with ⟨e, rfl⟩; exact Nat.two_pow_pos e
    have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
    by_cases hy0 : y = 0
    · subst hy0
      have hpop : popcount a ≤ n := by
        rw [ha, Nat.add_zero, popcount_mul_two_pow]
        exact popcount_le_of_lt_two_pow n x hx
      exact le_trans (per_le_two_pow_popcount op hop a) (Nat.pow_le_pow_right (by omega) hpop)
    · by_cases hx1 : x ≤ 1
      · by_cases hx0 : x = 0
        · subst hx0
          have hpop : popcount a < n := by
            rw [ha, mul_zero, zero_add]
            exact popcount_lt_of_lt_two_pow_sub_one n y hn_pos hy
          exact le_trans (per_le_two_pow_popcount op hop a) (Nat.pow_le_pow_right (by omega) (by omega))
        · have hx_eq : x = 1 := by omega
          subst hx_eq
          have hpop_y : popcount y < n := popcount_lt_of_lt_two_pow_sub_one n y hn_pos hy
          have hpop_a : popcount a ≤ n := by
            rw [ha, mul_one, popcount_add_two_pow (by omega : y < 2 ^ n)]; omega
          exact le_trans (per_le_two_pow_popcount op hop a) (Nat.pow_le_pow_right (by omega) hpop_a)
      · -- Main case: x ≥ 2 and y ≥ 1
        have h2n1_le : 2 ^ (n + 1) ≤ a := by rw [ha, Nat.pow_succ]; nlinarith
        rcases per_isPow2 op hop (by omega : 0 < y + 1) with ⟨r, hr⟩
        have hr_pos : 0 < r := by
          have h2le := two_le_per_of_two_le op hop (by omega : 2 ≤ y + 1)
          by_contra hr0
          have hr' : r = 0 := by omega
          rw [hr', pow_zero] at hr; omega
        have hr_lt : r < n := by
          have hpy : popcount y < n := popcount_lt_of_lt_two_pow_sub_one n y hn_pos hy
          have hle := per_le_two_pow_popcount op hop y
          rw [hr] at hle
          have hre := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hle
          omega
        rcases exists_largest_pow2_le (show 0 < n - r by omega) with ⟨k, hk, hknr, hnr2k⟩
        have hk_pos : 0 < k := by rcases hk with ⟨e, rfl⟩; exact Nat.two_pow_pos e
        have h2k_le_n : 2 * k ≤ n := by
          rcases hk with ⟨ek, rfl⟩
          rcases hn with ⟨en, rfl⟩
          have hlt2 : 2 ^ ek < 2 ^ en := by omega
          have he : ek < en := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hlt2
          have hle2 : 2 ^ (ek + 1) ≤ 2 ^ en := Nat.pow_le_pow_right (by omega) he
          rw [Nat.pow_succ] at hle2; omega
        have h2kp : IsPow2 (2 * k) := by rcases hk with ⟨e, rfl⟩; exact ⟨e + 1, by rw [Nat.pow_succ]; ring⟩
        have h2k_dvd_n : 2 * k ∣ n := (pow2_dvd_iff_le h2kp hn).2 h2k_le_n
        -- Construct w = 2^(n+1) - 2^(n-k) + 2^(n-2k) - 1
        set w0 := 2 ^ (n + 1) - 2 ^ (n - k)
        have hw0_def : w0 = 2 ^ (n + 1) - 2 ^ (n - k) := rfl
        have h2nk_le : 2 ^ (n - k) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2k_dvd_2nk : 2 * k ∣ 2 * (n - k) := by
          rcases h2k_dvd_n with ⟨q, hq⟩
          refine ⟨2 * q - 1, ?_⟩
          have hq1 : 1 ≤ q := by
            by_contra hq0
            have hq' : q = 0 := by omega
            rw [hq', mul_zero] at hq; omega
          have h2n : 2 * n = 2 * k * (2 * q) := by rw [hq]; ring
          have h1 : 2 * (n - k) = 2 * n - 2 * k := by omega
          rw [h1, h2n, Nat.mul_sub_left_distrib, mul_one]
        have hw0_lt : w0 < L := by
          have : 0 < 2 ^ (n - k) := Nat.two_pow_pos _
          omega
        have hper_w0 : per op hop (w0 + 1) = 2 ^ (k + 1) :=
          lemma43 op hop hIH (k + 1) (n - k) (n + 1) (by omega) (by omega) hw0_lt
            ⟨2 * k, h2kp, h2k_dvd_2nk, by omega⟩
        set w := w0 + 2 ^ (n - 2 * k) - 1
        have hw_pos : 1 ≤ 2 ^ (n - 2 * k) := Nat.one_le_two_pow
        have hw1_eq : w + 1 = w0 + 2 ^ (n - 2 * k) := by omega
        have hper_w1 : per op hop (w + 1) = 2 ^ (n - k + 1) := by
          by_cases h2kn : 2 * k = n
          · have hsub0 : n - 2 * k = 0 := by omega
            have hnk : n - k + 1 = k + 1 := by omega
            rw [hw1_eq, hsub0, pow_zero, hper_w0, hnk]
          · have h4k_le : 4 * k ≤ n := by
              rcases hk with ⟨ek, rfl⟩
              rcases hn with ⟨en, rfl⟩
              have hlt : 2 ^ (ek + 1) < 2 ^ en := by rw [Nat.pow_succ]; omega
              have he : ek + 1 < en := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hlt
              have hle2 : 2 ^ (ek + 2) ≤ 2 ^ en := Nat.pow_le_pow_right (by omega) he
              have : 2 ^ (ek + 2) = 4 * 2 ^ ek := by rw [Nat.pow_succ, Nat.pow_succ]; ring
              omega
            have h2k_dvd_n2k : 2 * k ∣ n - 2 * k := by
              rcases h2k_dvd_n with ⟨q, hq⟩
              exact ⟨q - 1, by rw [Nat.mul_sub_left_distrib, mul_one]; omega⟩
            have hw0_dvd : 2 ^ (n - 2 * k) ∣ w0 := by
              have h1 : 2 ^ (n - 2 * k) ∣ 2 ^ (n + 1) := Nat.pow_dvd_pow 2 (by omega)
              have h2 : 2 ^ (n - 2 * k) ∣ 2 ^ (n - k) := Nat.pow_dvd_pow 2 (by omega)
              exact Nat.dvd_sub h1 h2
            have hw_ltL : w0 + 2 ^ (n - 2 * k) - 1 < L := by
              have hlt1 : 2 ^ (n - 2 * k) < 2 ^ (n - k) := Nat.pow_lt_pow_right (by omega) (by omega)
              omega
            have h44 := (lemma44 op hop hIH (n - 2 * k) w0 (k + 1) hw_ltL hw0_dvd hper_w0
              ⟨2 * k, h2kp, h2k_dvd_n2k, by omega⟩).1
            rw [hw1_eq, h44, show k + 1 + (n - 2 * k) = n - k + 1 by omega]
        -- Show 2^r does not divide w + 1
        have hnot_dvd : ¬ (2 ^ r ∣ w + 1) := by
          intro hdvd
          have hnr_lt : n - 2 * k < r := by omega
          have h1 : 2 ^ (n - 2 * k + 1) ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
          have h2 : 2 ^ (n - 2 * k + 1) ∣ w + 1 := dvd_trans h1 hdvd
          have h3 : 2 ^ (n - 2 * k + 1) ∣ w0 := by
            have hd1 : 2 ^ (n - 2 * k + 1) ∣ 2 ^ (n + 1) := Nat.pow_dvd_pow 2 (by omega)
            have hd2 : 2 ^ (n - 2 * k + 1) ∣ 2 ^ (n - k) := Nat.pow_dvd_pow 2 (by omega)
            exact Nat.dvd_sub hd1 hd2
          rw [hw1_eq] at h2
          have h4 : 2 ^ (n - 2 * k + 1) ∣ 2 ^ (n - 2 * k) := (Nat.dvd_add_right h3).1 h2
          have hle := Nat.le_of_dvd (Nat.two_pow_pos _) h4
          rw [Nat.pow_succ] at hle; have := Nat.two_pow_pos (n - 2 * k); omega
        have hby_ne : bs op (y + 1) (w + 1) ≠ 0 := by
          intro h0
          have := (bs_eq_zero_iff op hop (by omega : 0 < y + 1)).1 h0
          rw [hr] at this; exact hnot_dvd this
        have hamod : (a + 1) % 2 ^ n = y + 1 := by
          have hrew : a + 1 = 2 ^ n * x + (y + 1) := by omega
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        set u := bs op (a + 1) (w + 1)
        have hu_mod : u % 2 ^ n = bs op (y + 1) (w + 1) := by
          rw [show u = bs op (a + 1) (w + 1) from rfl, bs_mod op hop n, hamod]
          have hpd : per op hop (y + 1) ∣ 2 ^ n := by rw [hr]; exact Nat.pow_dvd_pow 2 (by omega)
          exact bs_eq_of_modEq_of_dvd op hop (by omega) hpd (Nat.mod_modEq (w + 1) (2 ^ n))
        have hu_pos : 0 < u := by
          by_contra hu0; have : u = 0 := by omega
          rw [this, Nat.zero_mod] at hu_mod; exact hby_ne hu_mod.symm
        set a' := u - 1
        have ha'_lt : a' < a := by have := bs_lt op hop (by omega : 0 < a + 1) (w + 1); omega
        have ha'_eq : a' = 2 ^ n * (a' / 2 ^ n) + a' % 2 ^ n := (Nat.div_add_mod a' (2 ^ n)).symm
        have hx'_lt : a' / 2 ^ n < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul h2n_pos]
          have ha_lt2 : a < 2 ^ n * 2 ^ n := by
            have h1 : 2 ^ n * (x + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_add_one] at h1
            omega
          omega
        have hy'_lt : a' % 2 ^ n < 2 ^ n - 1 := by
          have hby_lt : bs op (y + 1) (w + 1) < y + 1 := bs_lt op hop (by omega) (w + 1)
          have hu_mpos : 0 < u % 2 ^ n := by omega
          have hdiv := Nat.div_add_mod u (2 ^ n)
          have ha'_rew : a' = 2 ^ n * (u / 2 ^ n) + (u % 2 ^ n - 1) := by omega
          have hmod_a' : a' % 2 ^ n = u % 2 ^ n - 1 := by
            rw [ha'_rew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        have hper_a' : per op hop (a' + 1) ≤ 2 ^ n :=
          ih a' ha'_lt (lt_trans ha'_lt haL) n (a' / 2 ^ n) (a' % 2 ^ n) hn ha'_eq hx'_lt hy'_lt
        have hper_a'_dvd : per op hop (a' + 1) ∣ 2 ^ n :=
          (pow2_dvd_iff_le (per_isPow2 op hop (by omega)) ⟨n, rfl⟩).2 hper_a'
        -- Show 2^n ∣ bs (a + 1) (2^r)
        have h2n_dvd_bar : 2 ^ n ∣ bs op (a + 1) (2 ^ r) := by
          apply Nat.dvd_of_mod_eq_zero
          rw [bs_mod op hop n, hamod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hr_lt),
              ← hr, bs_per op hop (by omega)]
        -- Therefore bs (a + 1) (bs (w + 1) (2^r)) = 0
        have hzero : bs op (a + 1) (bs op (w + 1) (2 ^ r)) = 0 := by
          rw [bs_ld op hop]
          have ha'1 : bs op (a + 1) (w + 1) = a' + 1 := by omega
          rw [ha'1]
          exact (bs_eq_zero_iff op hop (by omega)).2 (dvd_trans hper_a'_dvd h2n_dvd_bar)
        have hwr_pos : 0 < bs op (w + 1) (2 ^ r) := by
          have hlt_per : 2 ^ r < per op hop (w + 1) := by
            rw [hper_w1]; exact Nat.pow_lt_pow_right (by omega) (by omega)
          have hne := bs_ne_zero_of_lt_per op hop (by omega : 0 < w + 1) (Nat.two_pow_pos r) hlt_per
          omega
        have hwr_lt : bs op (w + 1) (2 ^ r) < 2 ^ (n + 1) := by
          have h1 : bs op (w + 1) (2 ^ r) < w + 1 := bs_lt op hop (by omega) _
          have h2 : 2 ^ (n - 2 * k) < 2 ^ (n - k) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have hpd_wr : per op hop (a + 1) ∣ bs op (w + 1) (2 ^ r) :=
          (bs_eq_zero_iff op hop (by omega)).1 hzero
        rcases per_isPow2 op hop (by omega : 0 < a + 1) with ⟨e, he⟩
        rw [he] at hpd_wr ⊢
        by_contra hgt
        have hen : n + 1 ≤ e := by
          have : n < e := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 (by omega)
          omega
        have hle1 : 2 ^ (n + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) hen
        have hle2 : 2 ^ e ≤ bs op (w + 1) (2 ^ r) := Nat.le_of_dvd hwr_pos hpd_wr
        omega

/-- Lemma 4.6: Assuming `Thm41At` for `< L`, if `y < 2^n - 1` then `per (a + 1) ≤ 2^n`. -/
lemma lemma46 {L a x y m n l : ℕ}
    (hIH : ∀ b < L, Thm41At op hop b)
    (haL : a < L) (ha : a = x + 2 ^ (m * n) * y) (hn : IsPow2 n)
    (hy : y < 2 ^ n - 1) (hxd : 2 ^ ((m + 1) * n) ∣ x)
    (hperx : per op hop (x + 1) = 2 ^ l) (hln : l ≤ n) :
    per op hop (a + 1) ≤ 2 ^ n := by
  have hIHpos : ∀ b < L, Thm41PosAt op hop b := fun b hb x y m n l ha _ => hIH b hb x y m n l ha
  have h41 := hIH a haL x y m n l ha hn (by omega) hxd hperx hln
  have hpeq := per_eq_of_thm41 op hop h41 (by omega) hperx
  rw [hpeq]
  have hn_pos : 0 < n := by rcases hn with ⟨r, rfl⟩; exact Nat.two_pow_pos r
  have h2n_dvd_x : 2 ^ n ∣ x := dvd_trans (Nat.pow_dvd_pow 2 (by nlinarith)) hxd
  have hle_x : 2 ^ (l + n) - 2 ^ n ≤ x := two_pow_sub_two_pow_le_of_dvd op hop h2n_dvd_x hperx
  have h2mn_ge : 1 ≤ 2 ^ (m * n) := Nat.one_le_two_pow
  have hc_ltL : 2 ^ (l + n) - 2 ^ n + y < L := by
    have : y ≤ 2 ^ (m * n) * y := Nat.le_mul_of_pos_left y h2mn_ge
    omega
  have hc_eq : 2 ^ (l + n) - 2 ^ n + y = 2 ^ n * (2 ^ l - 1) + y := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.pow_add, Nat.mul_comm]
  have hxl : 2 ^ l - 1 < 2 ^ n := by
    have : 2 ^ l ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hln
    have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    omega
  exact lemma45 op hop hIHpos (2 ^ (l + n) - 2 ^ n + y) hc_ltL n (2 ^ l - 1) y hn hc_eq hxl hy

/-- Lemma 4.7: `y' > 0` step in Theorem 4.1. -/
lemma lemma47 {L x x' y' m n : ℕ}
    (hIH : ∀ b < L, Thm41At op hop b)
    (hn : IsPow2 n) (hy'1 : 0 < y') (hy'2 : y' < 2 ^ n)
    (hx'd : 2 ^ ((m + 1) * n) ∣ x') (hxd : 2 ^ ((m + 1) * n) ∣ x)
    (hperx' : per op hop (x' + 1) ≤ 2 ^ n)
    (hleL : x' + 2 ^ (m * n) * y' ≤ L) :
    bs op (x' + 2 ^ (m * n) * y') (x + 2 ^ (m * n) * (2 ^ n - 1)) =
      x' + 2 ^ (m * n) * (y' - 1) := by
  have hIHpos : ∀ b < L, Thm41PosAt op hop b := fun b hb x y m n l ha _ => hIH b hb x y m n l ha
  set b0 := x' + 2 ^ (m * n) * (y' - 1)
  have h2mn_pos : 0 < 2 ^ (m * n) := Nat.two_pow_pos _
  have hb0_ltL : b0 < L := by
    have : 2 ^ (m * n) * (y' - 1) + 2 ^ (m * n) = 2 ^ (m * n) * y' := by
      have : y' - 1 + 1 = y' := by omega
      calc 2 ^ (m * n) * (y' - 1) + 2 ^ (m * n) = 2 ^ (m * n) * (y' - 1 + 1) := by ring
        _ = 2 ^ (m * n) * y' := by rw [this]
    omega
  rcases per_isPow2 op hop (by omega : 0 < x' + 1) with ⟨l', hl'⟩
  have hl'n : l' ≤ n := by
    rw [hl'] at hperx'
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hperx'
  have hper_b0 : per op hop (b0 + 1) ≤ 2 ^ n :=
    lemma46 op hop hIH hb0_ltL rfl hn (by omega) hx'd hl' hl'n
  rcases per_isPow2 op hop (by omega : 0 < b0 + 1) with ⟨l0, hl0⟩
  have hl0n : l0 ≤ n := by
    rw [hl0] at hper_b0
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hper_b0
  have hb0_add : b0 + 2 ^ (m * n) = x' + 2 ^ (m * n) * y' := by
    have : y' - 1 + 1 = y' := by omega
    calc b0 + 2 ^ (m * n) = x' + 2 ^ (m * n) * (y' - 1 + 1) := by ring
      _ = x' + 2 ^ (m * n) * y' := by rw [this]
  have hb0_dvd : 2 ^ (m * n) ∣ b0 := by
    have h1 : 2 ^ (m * n) ∣ x' := dvd_trans (Nat.pow_dvd_pow 2 (by nlinarith)) hx'd
    exact Nat.dvd_add h1 (dvd_mul_right _ _)
  have h44 := (lemma44 op hop hIHpos (m * n) b0 l0 (by omega) hb0_dvd hl0
    ⟨n, hn, dvd_mul_left n m, hl0n⟩).2
  rcases hxd with ⟨q, hq⟩
  have hq_rew : x + 2 ^ (m * n) * (2 ^ n - 1) = 2 ^ (m * n) * (2 ^ n * q + (2 ^ n - 1)) + 0 := by
    rw [hq, Nat.add_zero, show (m + 1) * n = m * n + n by ring, Nat.pow_add]; ring
  rw [← hb0_add, hq_rew, h44 (2 ^ n * q + (2 ^ n - 1)) 0 h2mn_pos, Nat.add_zero]
  have hpd : per op hop (b0 + 1) ∣ 2 ^ n := by rw [hl0]; exact Nat.pow_dvd_pow 2 hl0n
  have hmeq : 2 ^ n * q + (2 ^ n - 1) ≡ per op hop (b0 + 1) - 1 [MOD per op hop (b0 + 1)] := by
    rcases hpd with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by
      by_contra ht0
      have ht' : t = 0 := by omega
      rw [ht', mul_zero] at ht; have := Nat.two_pow_pos n; omega
    have hrew : 2 ^ n * q + (2 ^ n - 1) = (per op hop (b0 + 1) - 1) + per op hop (b0 + 1) * (t * q + t - 1) := by
      have hp0 := per_pos op hop (by omega : 0 < b0 + 1)
      have htq_pos : 1 ≤ t * q + t := by omega
      have h1 : per op hop (b0 + 1) * (t * q + t - 1) + per op hop (b0 + 1) =
          per op hop (b0 + 1) * (t * q + t) := by
        rw [← Nat.mul_add_one, show t * q + t - 1 + 1 = t * q + t by omega]
      have h2 : 2 ^ n * q + 2 ^ n = per op hop (b0 + 1) * (t * q + t) := by
        rw [ht]; ring
      have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    change (2 ^ n * q + (2 ^ n - 1)) % per op hop (b0 + 1) = (per op hop (b0 + 1) - 1) % per op hop (b0 + 1)
    rw [hrew, Nat.add_mul_mod_self_left]
  rw [bs_eq_of_modEq_per op hop (by omega) hmeq, bs_per_sub_one op hop (by omega)]
  simp

/-- Lemma 4.8: `y' = 0` step in Theorem 4.1. -/
lemma lemma48 {L m n : ℕ}
    (hIH : ∀ b < L, Thm41At op hop b) (hn : IsPow2 n) :
    ∀ x x', 2 ^ ((m + 1) * n) ∣ x → (∃ j, x' = bs op (x + 1) j) →
      x' < L → x ≤ L → per op hop (x + 1) ≤ 2 ^ n →
      bs op x' (x + 2 ^ (m * n) * (2 ^ n - 1)) = bs op x' x + 2 ^ (m * n) * (2 ^ n - 1) := by
  have hIHpos : ∀ b < L, Thm41PosAt op hop b := fun b hb x y m n l ha _ => hIH b hb x y m n l ha
  have hn_pos : 0 < n := by rcases hn with ⟨r, rfl⟩; exact Nat.two_pow_pos r
  set C := 2 ^ (m * n) * (2 ^ n - 1)
  have hC_lt : C < 2 ^ ((m + 1) * n) := by
    have hmul : C = 2 ^ ((m + 1) * n) - 2 ^ (m * n) := by
      rw [show C = 2 ^ (m * n) * (2 ^ n - 1) from rfl, Nat.mul_sub_left_distrib, mul_one,
          ← Nat.pow_add, show m * n + n = (m + 1) * n by ring]
    have : 0 < 2 ^ (m * n) := Nat.two_pow_pos _
    have : 2 ^ (m * n) ≤ 2 ^ ((m + 1) * n) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro x' hxd ⟨j, hj⟩ hx'L hxL hperx
    by_cases hx'0 : x' = 0
    · subst hx'0; simp [bs_zero_left op hop]
    · have hx_pos : 0 < x := by
        by_contra hx0
        have hx' : x = 0 := by omega
        rw [hx'] at hj
        have hlt1 : bs op (0 + 1) j < 1 := bs_lt op hop (by omega) j
        omega
      have hx'd : 2 ^ ((m + 1) * n) ∣ x' := by rw [hj]; exact dvd_bs_of_dvd op hop hxd j
      have hmod_res : bs op x' (x + C) % 2 ^ ((m + 1) * n) = C := by
        rw [bs_mod op hop ((m + 1) * n), Nat.mod_eq_zero_of_dvd hx'd, bs_zero_left op hop]
        rcases hxd with ⟨q, hq⟩
        rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hC_lt]
      have hres_lt : bs op x' (x + C) < x' := bs_lt op hop (by omega) _
      have hC_le_res : C ≤ bs op x' (x + C) := by
        have hdiv := Nat.div_add_mod (bs op x' (x + C)) (2 ^ ((m + 1) * n))
        omega
      set xhat := bs op x' (x + C) - C
      have hxhat_eq : bs op x' (x + C) = xhat + C := by omega
      have hxhat_dvd : 2 ^ ((m + 1) * n) ∣ xhat := by
        apply Nat.dvd_of_mod_eq_zero
        have hdiv := Nat.div_add_mod (bs op x' (x + C)) (2 ^ ((m + 1) * n))
        have hxhat_rew : xhat = 2 ^ ((m + 1) * n) * (bs op x' (x + C) / 2 ^ ((m + 1) * n)) := by omega
        rw [hxhat_rew, Nat.mul_mod_right]
      have hxhat_lt : xhat < x' := by omega
      -- Choose M with 2^M ≤ x < 2^(M+1)
      rcases exists_largest_pow2_le hx_pos with ⟨pM, ⟨M, rfl⟩, hM_le, hM_lt⟩
      have hM_lt' : x < 2 ^ (M + 1) := by rw [Nat.pow_succ]; omega
      have hm1n_le_M : (m + 1) * n ≤ M := by
        have hle1 : 2 ^ ((m + 1) * n) ≤ x := Nat.le_of_dvd hx_pos hxd
        have hlt1 : 2 ^ ((m + 1) * n) < 2 ^ (M + 1) := lt_of_le_of_lt hle1 hM_lt'
        have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hlt1
        omega
      have h2m1n_dvd_2M : 2 ^ ((m + 1) * n) ∣ 2 ^ M := Nat.pow_dvd_pow 2 hm1n_le_M
      have hC_lt_2M : C < 2 ^ M := lt_of_lt_of_le hC_lt (Nat.pow_le_pow_right (by omega) hm1n_le_M)
      -- Reduce x and x' mod 2^M
      have hxm_lt : x % 2 ^ M < x := lt_of_lt_of_le (Nat.mod_lt x (Nat.two_pow_pos M)) hM_le
      have hxm_dvd : 2 ^ ((m + 1) * n) ∣ x % 2 ^ M := (Nat.dvd_mod_iff h2m1n_dvd_2M).2 hxd
      have hxm_addC_lt : x % 2 ^ M + C < 2 ^ M := by
        rcases hxm_dvd with ⟨q, hq⟩
        rcases h2m1n_dvd_2M with ⟨t, ht⟩
        have hqlt : q < t := by
          have : x % 2 ^ M < 2 ^ M := Nat.mod_lt x (Nat.two_pow_pos M)
          rw [hq, ht] at this
          exact Nat.lt_of_mul_lt_mul_left this
        have h1 : 2 ^ ((m + 1) * n) * (q + 1) ≤ 2 ^ ((m + 1) * n) * t :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at h1; omega
      have hx'm_mem : ∃ j', x' % 2 ^ M = bs op (x % 2 ^ M + 1) j' := by
        refine ⟨j % 2 ^ M, ?_⟩
        rw [hj, bs_mod op hop M]
        have hx1_mod : (x + 1) % 2 ^ M = x % 2 ^ M + 1 := by
          have hxm_ne : x % 2 ^ M < 2 ^ M - 1 := by
            have h2d : 2 ∣ 2 ^ ((m + 1) * n) := by
              have : 1 ≤ (m + 1) * n := by nlinarith
              exact dvd_trans (show 2 ∣ 2 ^ 1 by simp) (Nat.pow_dvd_pow 2 this)
            have h2x : 2 ∣ x % 2 ^ M := dvd_trans h2d hxm_dvd
            have h2M : 2 ∣ 2 ^ M := dvd_trans h2d h2m1n_dvd_2M
            have hlt : x % 2 ^ M < 2 ^ M := Nat.mod_lt x (Nat.two_pow_pos M)
            omega
          have hdiv := Nat.div_add_mod x (2 ^ M)
          have hrew : x + 1 = 2 ^ M * (x / 2 ^ M) + (x % 2 ^ M + 1) := by omega
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hx1_mod]
      have hih_res := ih (x % 2 ^ M) hxm_lt (x' % 2 ^ M) hxm_dvd hx'm_mem
        (lt_of_le_of_lt (Nat.mod_le x' (2 ^ M)) hx'L) (le_trans (le_of_lt hxm_lt) hxL)
        (le_trans (per_mod_le op hop M x) hperx)
      -- Compare mod 2^M to get xhat % 2^M = bs x' x % 2^M
      have hxhat_addC_lt : xhat % 2 ^ M + C < 2 ^ M := by
        have hdvd_hm : 2 ^ ((m + 1) * n) ∣ xhat % 2 ^ M := (Nat.dvd_mod_iff h2m1n_dvd_2M).2 hxhat_dvd
        rcases hdvd_hm with ⟨q, hq⟩
        rcases h2m1n_dvd_2M with ⟨t, ht⟩
        have hqlt : q < t := by
          have : xhat % 2 ^ M < 2 ^ M := Nat.mod_lt xhat (Nat.two_pow_pos M)
          rw [hq, ht] at this
          exact Nat.lt_of_mul_lt_mul_left this
        have h1 : 2 ^ ((m + 1) * n) * (q + 1) ≤ 2 ^ ((m + 1) * n) * t :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at h1; omega
      have hmod_eq : xhat % 2 ^ M = bs op x' x % 2 ^ M := by
        have h1 : bs op x' (x + C) % 2 ^ M = (xhat + C) % 2 ^ M := by rw [hxhat_eq]
        have h2 : (xhat + C) % 2 ^ M = xhat % 2 ^ M + C := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hC_lt_2M, Nat.mod_eq_of_lt hxhat_addC_lt]
        have h3 : (x + C) % 2 ^ M = x % 2 ^ M + C := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hC_lt_2M, Nat.mod_eq_of_lt hxm_addC_lt]
        rw [bs_mod op hop M, h3, hih_res, ← bs_mod op hop M, h2] at h1
        omega
      -- Bound per (xhat + 1) ≤ 2^n
      have hbx'x_mem : ∃ i, bs op x' x = bs op (x + 1) i := by
        refine ⟨bs op j (per op hop (x + 1) - 1), ?_⟩
        rw [bs_ld op hop, ← hj, bs_per_sub_one op hop (by omega)]
        simp
      have hx'_le_x : x' ≤ x := by
        rw [hj]; have := bs_lt op hop (by omega : 0 < x + 1) j; omega
      have hbx'x_lt_x : bs op x' x < x := lt_of_lt_of_le (bs_lt op hop (by omega) x) hx'_le_x
      have hper_bx'x_lt : per op hop (bs op x' x + 1) < per op hop (x + 1) :=
        per_bs_lt_of_lt op hop hbx'x_lt_x hbx'x_mem
      have h2per_bx'x : 2 * per op hop (bs op x' x + 1) ≤ 2 ^ n := by
        rcases per_isPow2 op hop (by omega : 0 < bs op x' x + 1) with ⟨e1, he1⟩
        rcases per_isPow2 op hop (by omega : 0 < x + 1) with ⟨e2, he2⟩
        rw [he1, he2] at hper_bx'x_lt
        rw [he2] at hperx
        have he12 : e1 < e2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hper_bx'x_lt
        have he2n : e2 ≤ n := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hperx
        rw [he1, show 2 * 2 ^ e1 = 2 ^ (e1 + 1) by rw [Nat.pow_succ]; ring]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hper_xhat : per op hop (xhat + 1) ≤ 2 ^ n := by
        have h1 := per_le_two_mul_mod op hop (M := M) (x := xhat) (by omega)
        rw [hmod_eq] at h1
        have h2 := per_mod_le op hop M (bs op x' x)
        omega
      -- Apply Cor 4.2 to xhat + C < x' < L to get lpow (xhat + C) (2^n - 1) = xhat
      have hxhat_C_ltL : xhat + C < L := by omega
      rcases per_isPow2 op hop (by omega : 0 < xhat + 1) with ⟨lhat, hlhat⟩
      have hlhat_le : lhat ≤ n := by
        rw [hlhat] at hper_xhat
        exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hper_xhat
      have hcor1 := cor42_of_thm41Pos op hop (hIHpos (xhat + C) hxhat_C_ltL) rfl hn hxhat_dvd hlhat hlhat_le
      have hlpow_xhat : lpow op (xhat + C) (2 ^ n - 1) = xhat := by
        have h1 := bs_per_sub_eq_lpow op hop (x := xhat + C) (r := 2 ^ n)
          (Nat.two_pow_pos n) (by rw [hcor1.1]; exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left n lhat))
        rw [hcor1.1] at h1
        have hrew : 2 ^ (lhat + n) - 2 ^ n = 2 ^ n * (2 ^ lhat - 1) + 0 := by
          rw [Nat.add_zero, Nat.mul_sub_left_distrib, mul_one, Nat.pow_add, Nat.mul_comm]
        rw [hrew, hcor1.2 (2 ^ lhat - 1) 0 (Nat.two_pow_pos n), mul_zero, Nat.add_zero,
            ← hlhat, bs_per_sub_one op hop (by omega)] at h1
        simpa using h1.symm
      -- Apply Cor 4.2 to x % 2^M + C < 2^M ≤ x ≤ L to get lpow (x + C) (2^n - 1) % 2^M = x % 2^M
      have hxm_C_ltL : x % 2 ^ M + C < L := by omega
      rcases per_isPow2 op hop (by omega : 0 < x % 2 ^ M + 1) with ⟨lm, hlm⟩
      have hlm_le : lm ≤ n := by
        have h1 := le_trans (per_mod_le op hop M x) hperx
        rw [hlm] at h1
        exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 h1
      have hcor2 := cor42_of_thm41Pos op hop (hIHpos (x % 2 ^ M + C) hxm_C_ltL) rfl hn hxm_dvd hlm hlm_le
      have hlpow_xm : lpow op (x % 2 ^ M + C) (2 ^ n - 1) = x % 2 ^ M := by
        have h1 := bs_per_sub_eq_lpow op hop (x := x % 2 ^ M + C) (r := 2 ^ n)
          (Nat.two_pow_pos n) (by rw [hcor2.1]; exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left n lm))
        rw [hcor2.1] at h1
        have hrew : 2 ^ (lm + n) - 2 ^ n = 2 ^ n * (2 ^ lm - 1) + 0 := by
          rw [Nat.add_zero, Nat.mul_sub_left_distrib, mul_one, Nat.pow_add, Nat.mul_comm]
        rw [hrew, hcor2.2 (2 ^ lm - 1) 0 (Nat.two_pow_pos n), mul_zero, Nat.add_zero,
            ← hlm, bs_per_sub_one op hop (by omega)] at h1
        simpa using h1.symm
      have hlpow_x_mod : lpow op (x + C) (2 ^ n - 1) % 2 ^ M = x % 2 ^ M := by
        rw [lpow_mod op hop M,
            show (x + C) % 2 ^ M = x % 2 ^ M + C by
              rw [Nat.add_mod, Nat.mod_eq_of_lt hC_lt_2M, Nat.mod_eq_of_lt hxm_addC_lt],
            hlpow_xm]
      -- Show per x' ∣ 2^M since x' - 1 < 2^(M+1) - 1
      have hper_x'_dvd : per op hop x' ∣ 2 ^ M := by
        have hx'lt : x' - 1 < 2 ^ (M + 1) - 1 := by
          have h2d : 2 ∣ x' := dvd_trans (dvd_trans (show 2 ∣ 2 ^ 1 by simp)
            (Nat.pow_dvd_pow 2 (by nlinarith))) hx'd
          have h2M1 : 2 ∣ 2 ^ (M + 1) := by rw [Nat.pow_succ]; exact dvd_mul_left 2 _
          omega
        have hpop := popcount_lt_of_lt_two_pow_sub_one (M + 1) (x' - 1) (by omega) hx'lt
        have hle := le_trans (per_le_two_pow_popcount op hop (x' - 1))
          (Nat.pow_le_pow_right (by omega) (show popcount (x' - 1) ≤ M by omega))
        rw [show x' - 1 + 1 = x' by omega] at hle
        exact (pow2_dvd_iff_le (per_isPow2 op hop (by omega)) ⟨M, rfl⟩).2 hle
      have hxhat_is : xhat = bs op x' x := by
        calc xhat = lpow op (xhat + C) (2 ^ n - 1) := hlpow_xhat.symm
          _ = lpow op (bs op x' (x + C)) (2 ^ n - 1) := by rw [hxhat_eq]
          _ = bs op x' (lpow op (x + C) (2 ^ n - 1)) := (bs_lpow op hop x' (x + C) (2 ^ n - 1)).symm
          _ = bs op x' x := bs_eq_of_modEq_of_dvd op hop (by omega) hper_x'_dvd hlpow_x_mod
      rw [hxhat_eq, hxhat_is]

/-- Helper Step D for `thm41`: modular congruence of `lpow (x + C) (2^n - y - 1)` with `a`. -/
lemma thm41_stepD {L a x y m n l x' y' : ℕ}
    (hIHpos : ∀ b < L, Thm41PosAt op hop b)
    (ha : a = x + 2 ^ (m * n) * y) (hx_pos : 0 < x) (hx_ltL : x < L)
    (hy_pos : 0 < y) (hy_lt : y < 2 ^ n) (hn : IsPow2 n)
    (hxd : 2 ^ ((m + 1) * n) ∣ x) (hperx : per op hop (x + 1) = 2 ^ l) (hln : l ≤ n)
    (hx'_dvd : 2 ^ ((m + 1) * n) ∣ x') (hx'_le_x : x' ≤ x)
    (hy' : y' < 2 ^ n) (ha1_pos : 0 < x' + 2 ^ (m * n) * y') :
    bs op (x' + 2 ^ (m * n) * y') a =
      lpow op (bs op (x' + 2 ^ (m * n) * y') (x + 2 ^ (m * n) * (2 ^ n - 1))) (2 ^ n - y - 1) := by
  have hn_pos : 0 < n := by rcases hn with ⟨r, rfl⟩; exact Nat.two_pow_pos r
  rcases exists_largest_pow2_le hx_pos with ⟨pM, ⟨M, rfl⟩, hM_le, hM_lt⟩
  have hM_lt' : x < 2 ^ (M + 1) := by rw [Nat.pow_succ]; omega
  have hm1n_le_M : (m + 1) * n ≤ M := by
    have hle1 : 2 ^ ((m + 1) * n) ≤ x := Nat.le_of_dvd hx_pos hxd
    have hlt1 : 2 ^ ((m + 1) * n) < 2 ^ (M + 1) := lt_of_le_of_lt hle1 hM_lt'
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hlt1
    omega
  have h2m1n_dvd_2M : 2 ^ ((m + 1) * n) ∣ 2 ^ M := Nat.pow_dvd_pow 2 hm1n_le_M
  have hxm_dvd : 2 ^ ((m + 1) * n) ∣ x % 2 ^ M := (Nat.dvd_mod_iff h2m1n_dvd_2M).2 hxd
  set C := 2 ^ (m * n) * (2 ^ n - 1)
  have hC_lt : C < 2 ^ ((m + 1) * n) := by
    have hmul : C = 2 ^ ((m + 1) * n) - 2 ^ (m * n) := by
      rw [show C = 2 ^ (m * n) * (2 ^ n - 1) from rfl, Nat.mul_sub_left_distrib,
          mul_one, ← Nat.pow_add, show m * n + n = (m + 1) * n by ring]
    have : 0 < 2 ^ (m * n) := Nat.two_pow_pos _
    have : 2 ^ (m * n) ≤ 2 ^ ((m + 1) * n) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega
  have hC_lt_2M : C < 2 ^ M := lt_of_lt_of_le hC_lt (Nat.pow_le_pow_right (by omega) hm1n_le_M)
  have hxm_C_lt_2M : x % 2 ^ M + C < 2 ^ M := by
    rcases hxm_dvd with ⟨q, hq⟩
    rcases h2m1n_dvd_2M with ⟨t, ht⟩
    have hqlt : q < t := by
      have : x % 2 ^ M < 2 ^ M := Nat.mod_lt x (Nat.two_pow_pos M)
      rw [hq, ht] at this
      exact Nat.lt_of_mul_lt_mul_left this
    have h2 := Nat.mul_le_mul_left (2 ^ ((m + 1) * n)) (show q + 1 ≤ t by omega)
    rw [Nat.mul_add_one] at h2; omega
  have hxm_C_ltL : x % 2 ^ M + C < L := by omega
  rcases per_isPow2 op hop (by omega : 0 < x % 2 ^ M + 1) with ⟨lm, hlm⟩
  have hlm_le : lm ≤ n := by
    have h2 := per_mod_le op hop M x
    rw [hlm, hperx] at h2
    exact le_trans ((Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 h2) hln
  have hcor := cor42_of_thm41Pos op hop (hIHpos _ hxm_C_ltL) rfl hn hxm_dvd hlm hlm_le
  have hlpow_xm : lpow op (x % 2 ^ M + C) (2 ^ n - y - 1) = x % 2 ^ M + 2 ^ (m * n) * y := by
    have h2 := bs_per_sub_eq_lpow op hop (x := x % 2 ^ M + C) (r := 2 ^ n - y)
      (by omega) (by rw [hcor.1]; exact le_trans (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left n lm)))
    rw [hcor.1] at h2
    have hrew : 2 ^ (lm + n) - (2 ^ n - y) = 2 ^ n * (2 ^ lm - 1) + y := by
      have : 2 ^ n ≤ 2 ^ (lm + n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left n lm)
      have hmul : 2 ^ n * 2 ^ lm = 2 ^ (lm + n) := by rw [Nat.pow_add, Nat.mul_comm]
      rw [Nat.mul_sub_left_distrib, mul_one, hmul]
      omega
    rw [hrew, hcor.2 (2 ^ lm - 1) y hy_lt, ← hlm, bs_per_sub_one op hop (by omega)] at h2
    simpa using h2.symm
  have ha_mod : a % 2 ^ M = x % 2 ^ M + 2 ^ (m * n) * y := by
    have hmy_le : 2 ^ (m * n) * y ≤ C := Nat.mul_le_mul_left _ (by omega)
    rw [ha, Nat.add_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt hmy_le hC_lt_2M),
        Nat.mod_eq_of_lt (by omega)]
  have hlpow_mod_eq : lpow op (x + C) (2 ^ n - y - 1) % 2 ^ M = a % 2 ^ M := by
    rw [lpow_mod op hop M,
        show (x + C) % 2 ^ M = x % 2 ^ M + C by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hC_lt_2M, Nat.mod_eq_of_lt hxm_C_lt_2M],
        hlpow_xm, ha_mod]
  have ha1_lt2M1 : x' + 2 ^ (m * n) * y' < 2 ^ (M + 1) := by
    have h2m1n_dvd_2M1 : 2 ^ ((m + 1) * n) ∣ 2 ^ (M + 1) := Nat.pow_dvd_pow 2 (by omega)
    rcases hx'_dvd with ⟨q, hq⟩
    rcases h2m1n_dvd_2M1 with ⟨t, ht⟩
    have hqlt : q < t := by
      have : x' < 2 ^ (M + 1) := lt_of_le_of_lt hx'_le_x hM_lt'
      rw [hq, ht] at this
      exact Nat.lt_of_mul_lt_mul_left this
    have h2 := Nat.mul_le_mul_left (2 ^ ((m + 1) * n)) (show q + 1 ≤ t by omega)
    rw [Nat.mul_add_one] at h2
    have hmy'_le : 2 ^ (m * n) * y' ≤ C := Nat.mul_le_mul_left _ (by omega)
    omega
  have hper_a1_dvd : per op hop (x' + 2 ^ (m * n) * y') ∣ 2 ^ M := by
    have hpop := popcount_lt_of_lt_two_pow_sub_one (M + 1)
      (x' + 2 ^ (m * n) * y' - 1) (by omega) (by omega)
    have hle := le_trans (per_le_two_pow_popcount op hop (x' + 2 ^ (m * n) * y' - 1))
      (Nat.pow_le_pow_right (by omega) (show popcount (x' + 2 ^ (m * n) * y' - 1) ≤ M by omega))
    rw [show x' + 2 ^ (m * n) * y' - 1 + 1 = x' + 2 ^ (m * n) * y' by omega] at hle
    exact (pow2_dvd_iff_le (per_isPow2 op hop ha1_pos) ⟨M, rfl⟩).2 hle
  have hrew2 := bs_eq_of_modEq_of_dvd op hop ha1_pos hper_a1_dvd hlpow_mod_eq.symm
  rw [hrew2, bs_lpow op hop]

/-- Helper for `thm41` when `x = 0` and `y > 0`. -/
lemma thm41_case_x0 {L a y m n l : ℕ}
    (hIHpos : ∀ b < L, Thm41PosAt op hop b)
    (ha_eq_L : a = L) (ha : a = 0 + 2 ^ (m * n) * y) (hy_pos : 0 < y)
    (hn : IsPow2 n) (hy_lt : y < 2 ^ n) (hperx : per op hop (0 + 1) = 2 ^ l) :
    ∀ i w y', y' < 2 ^ n →
      bs op (2 ^ (l + n) - 2 ^ n + y + 1) i = 2 ^ n * w + y' →
      bs op (a + 1) i = bs op (0 + 1) w + 2 ^ (m * n) * y' := by
  have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hl0 : l = 0 := by
    rw [Nat.zero_add, per_one op hop] at hperx
    by_contra hne
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  subst hl0
  have hsimp : 2 ^ (0 + n) - 2 ^ n + y + 1 = y + 1 := by simp
  have ha_eq : a = 2 ^ (m * n) * y := by omega
  have hscale : ∀ z, z ≤ y → ∀ z', z' ≤ y →
      bs op (2 ^ (m * n) * z) (2 ^ (m * n) * z') = 2 ^ (m * n) * bs op z z' := by
    intro z
    induction z using Nat.strong_induction_on with
    | h z ihz =>
      intro hzy z' hz'y
      by_cases hz0 : z = 0
      · subst hz0; simp [bs_zero_left op hop]
      · have h1_lt : 2 ^ (m * n) * (z - 1) + 2 ^ (m * n) - 1 < L := by
          have hrew : 2 ^ (m * n) * (z - 1) + 2 ^ (m * n) = 2 ^ (m * n) * z := by
            rw [← Nat.mul_add_one, show z - 1 + 1 = z by omega]
          have : 2 ^ (m * n) * z ≤ 2 ^ (m * n) * y := Nat.mul_le_mul_left _ hzy
          have : 0 < 2 ^ (m * n) := Nat.two_pow_pos _
          omega
        have hpop : popcount (2 ^ (m * n) * (z - 1)) ≤ n := by
          rw [popcount_mul_two_pow]
          exact popcount_le_of_lt_two_pow n (z - 1) (by omega)
        have hper_le : per op hop (2 ^ (m * n) * (z - 1) + 1) ≤ 2 ^ n :=
          le_trans (per_le_two_pow_popcount op hop _) (Nat.pow_le_pow_right (by omega) hpop)
        rcases per_isPow2 op hop (by omega : 0 < 2 ^ (m * n) * (z - 1) + 1) with ⟨lz, hlz⟩
        have hlzn : lz ≤ n := by
          rw [hlz] at hper_le
          exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hper_le
        have h44 := (lemma44 op hop hIHpos (m * n) (2 ^ (m * n) * (z - 1)) lz h1_lt
          (dvd_mul_right _ _) hlz ⟨n, hn, dvd_mul_left n m, hlzn⟩).2
        have hadd : 2 ^ (m * n) * (z - 1) + 2 ^ (m * n) = 2 ^ (m * n) * z := by
          rw [← Nat.mul_add_one, show z - 1 + 1 = z by omega]
        rw [← hadd, show 2 ^ (m * n) * z' = 2 ^ (m * n) * z' + 0 by omega,
            h44 z' 0 (Nat.two_pow_pos _), Nat.add_zero]
        by_cases hz'0 : z' = 0
        · subst hz'0; simp [bs_zero_right op hop]
        · have hpd1 : per op hop (2 ^ (m * n) * (z - 1) + 1) ∣ 2 ^ n := by
            rw [hlz]; exact Nat.pow_dvd_pow 2 hlzn
          have hpd2 : per op hop z ∣ 2 ^ n := per_dvd_two_pow op hop (by omega) (by omega)
          have hstep1 := bs_sub_eq_lpow op hop (x := 2 ^ (m * n) * (z - 1))
            (K := 2 ^ n) (r := 2 ^ n - z') hpd1 (by omega) (by omega)
          rw [show 2 ^ n - (2 ^ n - z') = z' by omega] at hstep1
          have hstep2 := bs_sub_eq_lpow op hop (x := z - 1)
            (K := 2 ^ n) (r := 2 ^ n - z') (by rwa [show z - 1 + 1 = z by omega])
            (by omega) (by omega)
          rw [show z - 1 + 1 = z by omega, show 2 ^ n - (2 ^ n - z') = z' by omega] at hstep2
          rw [hstep1, hstep2]
          have hlpow_scale : ∀ t, lpow op (2 ^ (m * n) * (z - 1)) t =
              2 ^ (m * n) * lpow op (z - 1) t := by
            intro t
            induction t with
            | zero => rfl
            | succ t iht =>
              rw [lpow, lpow, iht]
              have hlt_z : lpow op (z - 1) t < z := by
                clear iht
                induction t with
                | zero => rw [lpow]; omega
                | succ t' ih' =>
                  rw [lpow]
                  by_cases h0 : lpow op (z - 1) t' = 0
                  · rw [h0, bs_zero_left op hop]; omega
                  · exact lt_trans (bs_lt op hop (by omega) _) ih'
              exact ihz (lpow op (z - 1) t) hlt_z (by omega) (z - 1) (by omega)
          exact hlpow_scale (2 ^ n - z' - 1)
  have hy_scale : ∀ i, bs op (a + 1) i = 2 ^ (m * n) * bs op (y + 1) i := by
    intro i
    have hpopa : popcount a ≤ n := by
      rw [ha_eq, popcount_mul_two_pow]; exact popcount_le_of_lt_two_pow n y hy_lt
    have hpda : per op hop (a + 1) ∣ 2 ^ n :=
      (pow2_dvd_iff_le (per_isPow2 op hop (by omega)) ⟨n, rfl⟩).2
        (le_trans (per_le_two_pow_popcount op hop a) (Nat.pow_le_pow_right (by omega) hpopa))
    have hpdy : per op hop (y + 1) ∣ 2 ^ n := by
      by_cases htop : y + 1 = 2 ^ n
      · rw [htop, per_two_pow op hop]
      · exact per_dvd_two_pow op hop (by omega) (by omega)
    rw [bs_eq_of_modEq_of_dvd op hop (by omega) hpda (Nat.mod_modEq i (2 ^ n)).symm,
        bs_eq_of_modEq_of_dvd op hop (by omega) hpdy (Nat.mod_modEq i (2 ^ n)).symm]
    set r := i % 2 ^ n
    have hr : r < 2 ^ n := Nat.mod_lt i h2n_pos
    by_cases hr0 : r = 0
    · rw [hr0, bs_zero_right op hop, bs_zero_right op hop, mul_zero]
    · have h1 := bs_sub_eq_lpow op hop (x := a) (K := 2 ^ n) (r := 2 ^ n - r)
        hpda (by omega) (by omega)
      rw [show 2 ^ n - (2 ^ n - r) = r by omega] at h1
      have h2 := bs_sub_eq_lpow op hop (x := y) (K := 2 ^ n) (r := 2 ^ n - r)
        hpdy (by omega) (by omega)
      rw [show 2 ^ n - (2 ^ n - r) = r by omega] at h2
      rw [h1, h2, ha_eq]
      have hlpow_y : ∀ t, lpow op (2 ^ (m * n) * y) t = 2 ^ (m * n) * lpow op y t := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [lpow, lpow, iht]
          have hle_y : lpow op y t ≤ y := by
            clear iht
            induction t with
            | zero => exact le_rfl
            | succ t' ih' =>
              rw [lpow]
              by_cases h0 : lpow op y t' = 0
              · rw [h0, bs_zero_left op hop]
              · exact le_of_lt (lt_of_lt_of_le (bs_lt op hop (by omega) _) ih')
          exact hscale (lpow op y t) hle_y y le_rfl
      exact hlpow_y (2 ^ n - r - 1)
  intro i w y' hy' heq
  rw [hsimp] at heq
  have hlt_y : bs op (y + 1) i < 2 ^ n :=
    lt_of_lt_of_le (bs_lt op hop (Nat.succ_pos y) i) (Nat.succ_le_of_lt hy_lt)
  have hw0 : w = 0 := by
    by_contra hne
    have : 2 ^ n * 1 ≤ 2 ^ n * w := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hne)
    omega
  have hy'_eq : y' = bs op (y + 1) i := by rw [hw0, mul_zero, zero_add] at heq; exact heq.symm
  rw [hw0, bs_zero_right op hop, Nat.zero_add, hy'_eq, hy_scale i]

/-- Helper for `thm41` when `x > 0` and `y > 0`. -/
lemma thm41_case_pos {L a x y m n l : ℕ}
    (ihL : ∀ b < L, Thm41At op hop b)
    (ha_eq_L : a = L) (ha : a = x + 2 ^ (m * n) * y) (hx_pos : 0 < x) (hy_pos : 0 < y)
    (hn : IsPow2 n) (hy_lt : y < 2 ^ n)
    (hxd : 2 ^ ((m + 1) * n) ∣ x) (hperx : per op hop (x + 1) = 2 ^ l) (hln : l ≤ n) :
    ∀ i w y', y' < 2 ^ n →
      bs op (2 ^ (l + n) - 2 ^ n + y + 1) i = 2 ^ n * w + y' →
      bs op (a + 1) i = bs op (x + 1) w + 2 ^ (m * n) * y' := by
  have hn_pos : 0 < n := by rcases hn with ⟨r, rfl⟩; exact Nat.two_pow_pos r
  have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hIHpos : ∀ b < L, Thm41PosAt op hop b := fun b hb x y m n l ha _ => ihL b hb x y m n l ha
  have h2n_dvd_x : 2 ^ n ∣ x := dvd_trans (Nat.pow_dvd_pow 2 (by nlinarith)) hxd
  have hx_ltL : x < L := by
    have : 0 < 2 ^ (m * n) * y := Nat.mul_pos (Nat.two_pow_pos _) hy_pos
    omega
  have hln_le_x : 2 ^ (l + n) - 2 ^ n ≤ x := two_pow_sub_two_pow_le_of_dvd op hop h2n_dvd_x hperx
  have hln_ltL : 2 ^ (l + n) - 2 ^ n < L := lt_of_le_of_lt hln_le_x hx_ltL
  have hle_pow : 2 ^ n ≤ 2 ^ (l + n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left n l)
  have hper_std : per op hop (2 ^ (l + n) - 2 ^ n + 1) = 2 ^ l :=
    lemma43 op hop hIHpos l n (l + n) (by omega) (Nat.le_add_left n l) hln_ltL
      ⟨n, hn, dvd_mul_left n 2, hln⟩
  have hbs_std : ∀ u, bs op (2 ^ (l + n) - 2 ^ n + 1) u = 2 ^ n * (u % 2 ^ l) :=
    bs_two_pow_sub_two_pow op hop hper_std
  have hper_2nu : ∀ u < 2 ^ l, per op hop (2 ^ n * u + 1) = per op hop (u + 1) := by
    intro u hu
    have h1 := per_bs_succ_eq op hop (x := 2 ^ (l + n) - 2 ^ n) (w := u) (by rw [hper_std]; exact hu)
    rwa [hbs_std u, Nat.mod_eq_of_lt hu] at h1
  have hbs_2nu : ∀ u < 2 ^ l, ∀ v, bs op (2 ^ n * u + 1) v = 2 ^ n * bs op (u + 1) v := by
    intro u hu v
    have h1 := bs_bs_succ_eq op hop (x := 2 ^ (l + n) - 2 ^ n) (w := u) (v := v) (by rw [hper_std]; exact hu)
    rw [hbs_std u, Nat.mod_eq_of_lt hu] at h1
    rw [h1, hbs_std]
    have hlt_bu : bs op (u + 1) v < 2 ^ l := lt_of_lt_of_le (bs_lt op hop (by omega) v) (by omega)
    rw [Nat.mod_eq_of_lt hlt_bu]
  set c := 2 ^ (l + n) - 2 ^ n + y
  set pa := per op hop (a + 1)
  set pc := per op hop (c + 1)
  set K := max pa pc
  have hpa_dvd_K : pa ∣ K := by
    rcases pow2_dvd_or_dvd (per_isPow2 op hop (by omega : 0 < a + 1))
      (per_isPow2 op hop (by omega : 0 < c + 1)) with h | h
    · have hle : pa ≤ pc := Nat.le_of_dvd (per_pos op hop (by omega)) h
      rw [show K = pc from max_eq_right hle]; exact h
    · have hle : pc ≤ pa := Nat.le_of_dvd (per_pos op hop (by omega)) h
      rw [show K = pa from max_eq_left hle]
  have hpc_dvd_K : pc ∣ K := by
    rcases pow2_dvd_or_dvd (per_isPow2 op hop (by omega : 0 < a + 1))
      (per_isPow2 op hop (by omega : 0 < c + 1)) with h | h
    · have hle : pa ≤ pc := Nat.le_of_dvd (per_pos op hop (by omega)) h
      rw [show K = pc from max_eq_right hle]
    · have hle : pc ≤ pa := Nat.le_of_dvd (per_pos op hop (by omega)) h
      rw [show K = pa from max_eq_left hle]; exact h
  have hback : ∀ d i, i + d = K →
      ∀ w y', y' < 2 ^ n → bs op (c + 1) i = 2 ^ n * w + y' →
      bs op (a + 1) i = bs op (x + 1) w + 2 ^ (m * n) * y' := by
    intro d
    induction d with
    | zero =>
      intro i hi w y' hy' heq
      have hiK : i = K := by omega
      subst hiK
      have hc0 : bs op (c + 1) K = 0 := (bs_eq_zero_iff op hop (by omega)).2 hpc_dvd_K
      have ha0 : bs op (a + 1) K = 0 := (bs_eq_zero_iff op hop (by omega)).2 hpa_dvd_K
      rw [hc0] at heq
      have hw0 : w = 0 := by nlinarith
      have hy'0 : y' = 0 := by rw [hw0, mul_zero, zero_add] at heq; exact heq.symm
      rw [ha0, hw0, hy'0, bs_zero_right op hop]; simp
    | succ d ihd =>
      intro i hid w0 y0 hy0 heq0
      set u1 := bs op (c + 1) (i + 1)
      set w := u1 / 2 ^ n
      set y' := u1 % 2 ^ n
      have hy' : y' < 2 ^ n := Nat.mod_lt u1 h2n_pos
      have hu1_eq : u1 = 2 ^ n * w + y' := (Nat.div_add_mod u1 (2 ^ n)).symm
      have ha1_eq := ihd (i + 1) (by omega) w y' hy' hu1_eq
      by_cases hu10 : u1 = 0
      · have hwz : w = 0 := by rw [show w = u1 / 2 ^ n from rfl, hu10]; simp
        have hy'z : y' = 0 := by rw [show y' = u1 % 2 ^ n from rfl, hu10]; simp
        have ha10 : bs op (a + 1) (i + 1) = 0 := by
          rw [ha1_eq, hwz, hy'z, bs_zero_right op hop]; simp
        have hci : bs op (c + 1) i = c := by
          have hs := bs_step_pred op hop (by omega : 0 < c + 1) (by omega : 0 < i + 1)
          simp only [Nat.add_sub_cancel] at hs
          rw [hs, show bs op (c + 1) (i + 1) = 0 from hu10, bs_zero_left op hop]
        have hai : bs op (a + 1) i = a := by
          have hs := bs_step_pred op hop (by omega : 0 < a + 1) (by omega : 0 < i + 1)
          simp only [Nat.add_sub_cancel] at hs
          rw [hs, ha10, bs_zero_left op hop]
        have hc_decomp : c = 2 ^ n * (2 ^ l - 1) + y := by
          rw [show c = 2 ^ (l + n) - 2 ^ n + y from rfl, Nat.mul_sub_left_distrib,
              mul_one, Nat.pow_add, Nat.mul_comm]
        rw [hci, hc_decomp] at heq0
        have hw0_eq : w0 = 2 ^ l - 1 := by
          have h1 : (2 ^ n * (2 ^ l - 1) + y) / 2 ^ n = 2 ^ l - 1 := by
            rw [Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt hy_lt, Nat.add_zero]
          have h2 : (2 ^ n * w0 + y0) / 2 ^ n = w0 := by
            rw [Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt hy0, Nat.add_zero]
          rw [← h2, ← heq0, h1]
        have hy0_eq : y0 = y := by rw [hw0_eq] at heq0; omega
        rw [hai, ha, hw0_eq, hy0_eq, ← hperx, bs_per_sub_one op hop (by omega)]
        simp
      · have hu1_pos : 0 < u1 := by omega
        have hu1_le_c : u1 ≤ c := by
          have : u1 < c + 1 := bs_lt op hop (by omega) (i + 1); omega
        have hw_lt : w < 2 ^ l := by
          have hu1_lt2 : u1 < 2 ^ (l + n) := by omega
          rw [show w = u1 / 2 ^ n from rfl, Nat.div_lt_iff_lt_mul h2n_pos, ← Nat.pow_add]
          exact hu1_lt2
        set x' := bs op (x + 1) w
        have hx'_dvd : 2 ^ ((m + 1) * n) ∣ x' := dvd_bs_of_dvd op hop hxd w
        have hx'_le_x : x' ≤ x := by
          have : x' < x + 1 := bs_lt op hop (by omega) w; omega
        have hper_x' : per op hop (x' + 1) ≤ 2 ^ n := by
          rw [per_bs_succ_eq op hop (by rw [hperx]; exact hw_lt)]
          have hle_l : per op hop (w + 1) ≤ 2 ^ l := by
            by_cases htop : w + 1 = 2 ^ l
            · rw [htop, per_two_pow op hop]
            · exact Nat.le_of_dvd (Nat.two_pow_pos l)
                (per_dvd_two_pow op hop (Nat.succ_pos w) (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hw_lt) htop))
          exact le_trans hle_l (Nat.pow_le_pow_right (by omega) hln)
        have ha1_le : x' + 2 ^ (m * n) * y' ≤ L := by
          rw [← ha1_eq]
          have : bs op (a + 1) (i + 1) < a + 1 := bs_lt op hop (by omega) _
          omega
        have ha1_pos : 0 < x' + 2 ^ (m * n) * y' := by
          by_contra h0
          have hx'z : x' = 0 := by omega
          have hy'z : y' = 0 := by
            have : 2 ^ (m * n) * y' = 0 := by omega
            exact (Nat.mul_eq_zero.1 this).resolve_left (by have := Nat.two_pow_pos (m * n); omega)
          have hwz : w = 0 := by
            by_contra hne
            exact bs_ne_zero_of_lt_per op hop (by omega) (Nat.pos_of_ne_zero hne)
              (by rw [hperx]; exact hw_lt) hx'z
          rw [hwz, hy'z] at hu1_eq; simp at hu1_eq; omega
        set what := (u1 - 1) / 2 ^ n
        set yhat := (u1 - 1) % 2 ^ n
        have hyhat : yhat < 2 ^ n := Nat.mod_lt (u1 - 1) h2n_pos
        have hu1_sub_eq : u1 - 1 = 2 ^ n * what + yhat := (Nat.div_add_mod (u1 - 1) (2 ^ n)).symm
        have hwhat_lt : what < 2 ^ l := by
          have h1 : u1 - 1 < 2 ^ (l + n) := by omega
          rw [show what = (u1 - 1) / 2 ^ n from rfl, Nat.div_lt_iff_lt_mul h2n_pos, ← Nat.pow_add]
          exact h1
        set xhat := bs op (x + 1) what
        have hxhat_dvd : 2 ^ ((m + 1) * n) ∣ xhat := dvd_bs_of_dvd op hop hxd what
        have hstepA : bs op (x' + 2 ^ (m * n) * y') (x + 2 ^ (m * n) * (2 ^ n - 1)) =
            xhat + 2 ^ (m * n) * yhat := by
          by_cases hy'0 : y' = 0
          · have hw_pos : 0 < w := by
              by_contra h0
              have hwz : w = 0 := Nat.eq_zero_of_not_pos h0
              rw [hwz, hy'0] at hu1_eq; simp at hu1_eq; omega
            have hrew : u1 - 1 = 2 ^ n * (w - 1) + (2 ^ n - 1) := by
              rw [hu1_eq, hy'0, Nat.add_zero, Nat.mul_sub_left_distrib, mul_one]
              have : 2 ^ n ≤ 2 ^ n * w := Nat.le_mul_of_pos_right _ hw_pos
              omega
            have hwhat_eq : what = w - 1 := by
              rw [show what = (u1 - 1) / 2 ^ n from rfl, hrew,
                  Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt (by omega : 2 ^ n - 1 < 2 ^ n), Nat.add_zero]
            have hyhat_eq : yhat = 2 ^ n - 1 := by
              rw [show yhat = (u1 - 1) % 2 ^ n from rfl, hrew,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hy'0, mul_zero, Nat.add_zero, hyhat_eq]
            have h48 := lemma48 op hop ihL hn x x' hxd ⟨w, rfl⟩
              (lt_of_le_of_lt hx'_le_x hx_ltL) (le_of_lt hx_ltL)
              (by rw [hperx]; exact Nat.pow_le_pow_right (by omega) hln)
            rw [h48]
            have hxx : bs op x' x = xhat := by
              rw [show x' = bs op (x + 1) w from rfl, show xhat = bs op (x + 1) what from rfl,
                  hwhat_eq, bs_step_pred op hop (by omega) hw_pos]
              simp
            rw [hxx]
          · have hrew : u1 - 1 = 2 ^ n * w + (y' - 1) := by omega
            have hwhat_eq : what = w := by
              rw [show what = (u1 - 1) / 2 ^ n from rfl, hrew,
                  Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt (by omega : y' - 1 < 2 ^ n), Nat.add_zero]
            have hyhat_eq : yhat = y' - 1 := by
              rw [show yhat = (u1 - 1) % 2 ^ n from rfl, hrew,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [show xhat = bs op (x + 1) what from rfl, hwhat_eq, hyhat_eq]
            exact lemma47 op hop ihL hn (by omega) hy' hx'_dvd hxd hper_x' ha1_le
        have hxhat_ltL : xhat + 2 ^ (m * n) * yhat < L := by
          have hlt_a1 := bs_lt op hop ha1_pos (x + 2 ^ (m * n) * (2 ^ n - 1))
          omega
        have h2nwhat_ltL : 2 ^ n * what + yhat < L := by
          have hc_le_a : c ≤ a := by
            have : y ≤ 2 ^ (m * n) * y := Nat.le_mul_of_pos_left y (Nat.one_le_two_pow)
            omega
          omega
        have hstepB : bs op u1 (2 ^ (l + n) - 1) = 2 ^ n * what + yhat := by
          rw [← hu1_sub_eq]
          have hpu1 : per op hop u1 ∣ 2 ^ (l + n) := per_dvd_two_pow op hop hu1_pos (by omega)
          have hmeq : 2 ^ (l + n) - 1 ≡ per op hop u1 - 1 [MOD per op hop u1] := by
            rcases hpu1 with ⟨t, ht⟩
            have hp0 := per_pos op hop hu1_pos
            have ht1 : 1 ≤ t := by
              by_contra ht0
              have ht' : t = 0 := by omega
              rw [ht', mul_zero] at ht; have := Nat.two_pow_pos (l + n); omega
            have hrew : 2 ^ (l + n) - 1 = (per op hop u1 - 1) + per op hop u1 * (t - 1) := by
              have h1 : per op hop u1 * (t - 1) + per op hop u1 = per op hop u1 * t := by
                rw [← Nat.mul_add_one, show t - 1 + 1 = t by omega]
              omega
            change (2 ^ (l + n) - 1) % per op hop u1 = (per op hop u1 - 1) % per op hop u1
            rw [hrew, Nat.add_mul_mod_self_left]
          rw [bs_eq_of_modEq_per op hop hu1_pos hmeq, bs_per_sub_one op hop hu1_pos]
        have hci_lpow : bs op (c + 1) i = lpow op (2 ^ n * what + yhat) (2 ^ n - y - 1) := by
          have h1 := bs_step_pred op hop (by omega : 0 < c + 1) (by omega : 0 < i + 1)
          simp only [Nat.add_sub_cancel] at h1
          have hc_lpow : c = lpow op (2 ^ (l + n) - 1) (2 ^ n - y - 1) := by
            have h2 := bs_per_sub_eq_lpow op hop (x := 2 ^ (l + n) - 1) (r := 2 ^ n - y)
              (by omega) (by rw [show 2 ^ (l + n) - 1 + 1 = 2 ^ (l + n) by omega, per_two_pow op hop]; omega)
            rw [show 2 ^ (l + n) - 1 + 1 = 2 ^ (l + n) by omega, per_two_pow op hop,
                bs_two_pow_left op hop,
                Nat.mod_eq_of_lt (by omega : 2 ^ (l + n) - (2 ^ n - y) < 2 ^ (l + n))] at h2
            rw [← h2]; omega
          calc bs op (c + 1) i = bs op u1 c := h1
            _ = bs op u1 (lpow op (2 ^ (l + n) - 1) (2 ^ n - y - 1)) := by rw [hc_lpow]
            _ = lpow op (bs op u1 (2 ^ (l + n) - 1)) (2 ^ n - y - 1) := bs_lpow op hop _ _ _
            _ = lpow op (2 ^ n * what + yhat) (2 ^ n - y - 1) := by rw [hstepB]
        have hai_lpow : bs op (a + 1) i = lpow op (xhat + 2 ^ (m * n) * yhat) (2 ^ n - y - 1) := by
          have h1 := bs_step_pred op hop (by omega : 0 < a + 1) (by omega : 0 < i + 1)
          simp only [Nat.add_sub_cancel] at h1
          rw [h1, ha1_eq,
              thm41_stepD op hop hIHpos ha hx_pos hx_ltL hy_pos hy_lt hn hxd hperx hln
                hx'_dvd hx'_le_x hy' ha1_pos,
              hstepA]
        rcases per_isPow2 op hop (Nat.succ_pos what) with ⟨lhat, hlhat⟩
        have hlhat_le : lhat ≤ l := by
          have hle : per op hop (what + 1) ≤ 2 ^ l := by
            by_cases htop : what + 1 = 2 ^ l
            · rw [htop, per_two_pow op hop]
            · exact Nat.le_of_dvd (Nat.two_pow_pos l)
                (per_dvd_two_pow op hop (Nat.succ_pos what) (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hwhat_lt) htop))
          rw [hlhat] at hle
          exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hle
        have hper_xhat : per op hop (xhat + 1) = 2 ^ lhat := by
          rw [show xhat = bs op (x + 1) what from rfl,
              per_bs_succ_eq op hop (by rw [hperx]; exact hwhat_lt), hlhat]
        have hper_2nwhat : per op hop (2 ^ n * what + 1) = 2 ^ lhat := by
          rw [hper_2nu what hwhat_lt, hlhat]
        have hIH1 := ihL (xhat + 2 ^ (m * n) * yhat) hxhat_ltL
          xhat yhat m n lhat rfl hn hyhat hxhat_dvd hper_xhat (le_trans hlhat_le hln)
        have hIH2 := ihL (2 ^ n * what + yhat) h2nwhat_ltL
          (2 ^ n * what) yhat 0 n lhat (by simp) hn hyhat
          (by simp only [Nat.zero_add, one_mul]; exact dvd_mul_right _ _)
          hper_2nwhat (le_trans hlhat_le hln)
        set c_hat := 2 ^ (lhat + n) - 2 ^ n + yhat
        have hper_eq1 := per_eq_of_thm41 op hop hIH1 hyhat hper_xhat
        have hper_eq2 := per_eq_of_thm41 op hop hIH2 hyhat hper_2nwhat
        set p0 := per op hop (c_hat + 1)
        set K0 := p0 * 2 ^ n
        have hp0_pos : 0 < p0 := per_pos op hop (by omega)
        have hK0_ge : 2 ^ n - y ≤ K0 := by
          have : 2 ^ n ≤ K0 := Nat.le_mul_of_pos_left (2 ^ n) hp0_pos
          omega
        set k0 := K0 - (2 ^ n - y)
        have hk0_1 : lpow op (xhat + 2 ^ (m * n) * yhat) (2 ^ n - y - 1) =
            bs op (xhat + 2 ^ (m * n) * yhat + 1) k0 :=
          (bs_sub_eq_lpow op hop (x := xhat + 2 ^ (m * n) * yhat) (K := K0) (r := 2 ^ n - y)
            (by rw [hper_eq1]; exact dvd_mul_right p0 _) (by omega) hK0_ge).symm
        have hk0_2 : lpow op (2 ^ n * what + yhat) (2 ^ n - y - 1) =
            bs op (2 ^ n * what + yhat + 1) k0 :=
          (bs_sub_eq_lpow op hop (x := 2 ^ n * what + yhat) (K := K0) (r := 2 ^ n - y)
            (by rw [hper_eq2]; exact dvd_mul_right p0 _) (by omega) hK0_ge).symm
        set u0 := bs op (c_hat + 1) k0
        set v0 := u0 / 2 ^ n
        set z0 := u0 % 2 ^ n
        have hz0 : z0 < 2 ^ n := Nat.mod_lt u0 h2n_pos
        have hu0_eq : u0 = 2 ^ n * v0 + z0 := (Nat.div_add_mod u0 (2 ^ n)).symm
        have hres1 := hIH1 k0 v0 z0 hz0 hu0_eq
        have hres2 := hIH2 k0 v0 z0 hz0 hu0_eq
        simp only [Nat.zero_mul, pow_zero, one_mul] at hres2
        rw [bs_bs_succ_eq op hop (by rw [hperx]; exact hwhat_lt)] at hres1
        rw [hbs_2nu what hwhat_lt v0] at hres2
        rw [hci_lpow, hk0_2, hres2] at heq0
        have hw0_eq : w0 = bs op (what + 1) v0 := by
          have h1 : (2 ^ n * bs op (what + 1) v0 + z0) / 2 ^ n = bs op (what + 1) v0 := by
            rw [Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt hz0, Nat.add_zero]
          have h2 : (2 ^ n * w0 + y0) / 2 ^ n = w0 := by
            rw [Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt hy0, Nat.add_zero]
          rw [← h2, ← heq0, h1]
        have hy0_eq : y0 = z0 := by rw [hw0_eq] at heq0; omega
        rw [hai_lpow, hk0_1, hres1, hw0_eq, hy0_eq]
  intro i w y' hy' heq
  have hi_mod_lt : i % K < K := by
    have hK_pos : 0 < K := lt_of_lt_of_le (per_pos op hop (by omega)) (le_max_left _ _)
    exact Nat.mod_lt i hK_pos
  have heq_mod : bs op (c + 1) (i % K) = 2 ^ n * w + y' := by
    rw [bs_eq_of_modEq_of_dvd op hop (by omega) hpc_dvd_K (Nat.mod_modEq i K)]
    exact heq
  have hres := hback (K - i % K) (i % K) (by omega) w y' hy' heq_mod
  rw [bs_eq_of_modEq_of_dvd op hop (by omega) hpa_dvd_K (Nat.mod_modEq i K)] at hres
  exact hres

/-- Theorem 4.1 (Dougherty): full strong induction on `L`. -/
theorem thm41 (a : ℕ) : Thm41At op hop a := by
  suffices h : ∀ L, ∀ a < L, Thm41At op hop a from h (a + 1) a (Nat.lt_succ_self a)
  intro L
  induction L with
  | zero => intro a ha; omega
  | succ L ihL =>
    have hIHpos : ∀ b < L, Thm41PosAt op hop b := fun b hb x y m n l ha _ => ihL b hb x y m n l ha
    have hPos : ∀ a < L + 1, Thm41PosAt op hop a := by
      intro a haL x y m n l ha hy_pos hn hy_lt hxd hperx hln
      by_cases ha_lt : a < L
      · exact ihL a ha_lt x y m n l ha hn hy_lt hxd hperx hln
      · have ha_eq_L : a = L := by omega
        by_cases hx0 : x = 0
        · subst hx0
          exact thm41_case_x0 op hop hIHpos ha_eq_L ha hy_pos hn hy_lt hperx
        · exact thm41_case_pos op hop ihL ha_eq_L ha (by omega) hy_pos hn hy_lt hxd hperx hln
    intro a haL x y m n l ha hn hy_lt hxd hperx hln
    by_cases hy0 : y = 0
    · subst hy0
      have hax : a = x := by omega
      subst hax
      have h2n_dvd_a : 2 ^ n ∣ a := dvd_trans (Nat.pow_dvd_pow 2 (by nlinarith)) hxd
      have hln_le_a : 2 ^ (l + n) - 2 ^ n ≤ a := two_pow_sub_two_pow_le_of_dvd op hop h2n_dvd_a hperx
      have hln_ltL1 : 2 ^ (l + n) - 2 ^ n < L + 1 := lt_of_le_of_lt hln_le_a haL
      have hper_std : per op hop (2 ^ (l + n) - 2 ^ n + 1) = 2 ^ l :=
        lemma43 op hop hPos l n (l + n) (by omega) (Nat.le_add_left n l) hln_ltL1
          ⟨n, hn, dvd_mul_left n 2, hln⟩
      have hbs_std := bs_two_pow_sub_two_pow op hop hper_std
      intro i w y' hy' heq
      rw [Nat.add_zero, hbs_std i] at heq
      have hpos_n : 0 < 2 ^ n := Nat.two_pow_pos n
      have hw_eq : w = i % 2 ^ l := by
        have h1 : (2 ^ n * w + y') / 2 ^ n = w := by
          rw [Nat.mul_add_div hpos_n, Nat.div_eq_of_lt hy', Nat.add_zero]
        have h2 : (2 ^ n * (i % 2 ^ l)) / 2 ^ n = i % 2 ^ l := Nat.mul_div_right _ hpos_n
        rw [← h1, ← heq, h2]
      have hy'0 : y' = 0 := by rw [hw_eq] at heq; omega
      rw [hw_eq, hy'0, mul_zero, Nat.add_zero, ← hperx, bs_mod_per op hop (by omega)]
      simp only [Nat.add_zero]
    · exact hPos a haL x y m n l ha (by omega) hn hy_lt hxd hperx hln

end DoughertySection4

end Mo226489Proof

/-! ### Stage 3: Drapal's Scaling Homomorphism and Main Periodicity Theorem for mo-226489 -/

namespace Mo226489Proof
open OMA.S_mo_226489

section DrapalAndMain

variable (op : ℕ → ℕ → ℕ → ℕ) (hop : IsLaverFamily op)
include hop

lemma lemma44_global {s x l : ℕ} (hxd : 2 ^ s ∣ x) (hperx : per op hop (x + 1) = 2 ^ l)
    (hn : ∃ n, IsPow2 n ∧ n ∣ s ∧ l ≤ n) :
    per op hop (x + 2 ^ s) = 2 ^ (l + s) ∧
    ∀ i i', i' < 2 ^ s → bs op (x + 2 ^ s) (2 ^ s * i + i') = bs op (x + 1) i + i' :=
  lemma44 op hop (L := x + 2 ^ s) (fun b _ x y m n l ha _ => thm41 op hop b x y m n l ha)
    s x l (by have := Nat.one_le_two_pow (n := s); omega) hxd hperx hn

lemma lemma45_global {a n x y : ℕ} (hn : IsPow2 n) (ha : a = 2 ^ n * x + y)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n - 1) :
    per op hop (a + 1) ≤ 2 ^ n :=
  lemma45 op hop (fun b _ x y m n l ha _ => thm41 op hop b x y m n l ha)
    a (Nat.lt_succ_self a) n x y hn ha hx hy

lemma lemma46_global {a x y m n l : ℕ} (ha : a = x + 2 ^ (m * n) * y) (hn : IsPow2 n)
    (hy : y < 2 ^ n - 1) (hxd : 2 ^ ((m + 1) * n) ∣ x)
    (hperx : per op hop (x + 1) = 2 ^ l) (hln : l ≤ n) :
    per op hop (a + 1) ≤ 2 ^ n :=
  lemma46 op hop (fun b _ => thm41 op hop b) (Nat.lt_succ_self a) ha hn hy hxd hperx hln

/-- Drapal's scaling homomorphism in `B_∞`: for any power of 2 `n`, any `m`,
and any `z, z' < 2^(2*n)`, `(2^(m*n) * z) ∗ (2^(m*n) * z') = 2^(m*n) * (z ∗ z')`. -/
theorem drapal_bs_scale {m n : ℕ} (hn : IsPow2 n) :
    ∀ z, z < 2 ^ (2 * n) → ∀ z', z' < 2 ^ (2 * n) →
      bs op (2 ^ (m * n) * z) (2 ^ (m * n) * z') = 2 ^ (m * n) * bs op z z' := by
  have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have h2_2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, Nat.pow_add]
  intro z
  induction z using Nat.strong_induction_on with
  | h z ihz =>
    intro hz z' hz'
    -- Helper: if `w < z` and both `per (2^(mn)*w + 1) ∣ 2^n` and `per (w + 1) ∣ 2^n`,
    -- then `bs (2^(mn)*w + 1) q = 2^(mn) * bs (w + 1) q` for all `q`.
    have hsucc_scale : ∀ w < z, per op hop (2 ^ (m * n) * w + 1) ≤ 2 ^ n →
        per op hop (w + 1) ≤ 2 ^ n → ∀ q,
        bs op (2 ^ (m * n) * w + 1) q = 2 ^ (m * n) * bs op (w + 1) q := by
      intro w hw hpw1 hpw2 q
      have hpd1 : per op hop (2 ^ (m * n) * w + 1) ∣ 2 ^ n :=
        (pow2_dvd_iff_le (per_isPow2 op hop (by omega)) ⟨n, rfl⟩).2 hpw1
      have hpd2 : per op hop (w + 1) ∣ 2 ^ n :=
        (pow2_dvd_iff_le (per_isPow2 op hop (by omega)) ⟨n, rfl⟩).2 hpw2
      rw [bs_eq_of_modEq_of_dvd op hop (by omega) hpd1 (Nat.mod_modEq q (2 ^ n)).symm,
          bs_eq_of_modEq_of_dvd op hop (by omega) hpd2 (Nat.mod_modEq q (2 ^ n)).symm]
      set r := q % 2 ^ n
      have hr : r < 2 ^ n := Nat.mod_lt q h2n_pos
      by_cases hr0 : r = 0
      · rw [hr0, bs_zero_right op hop, bs_zero_right op hop, mul_zero]
      · have h1 := bs_sub_eq_lpow op hop (x := 2 ^ (m * n) * w) (K := 2 ^ n) (r := 2 ^ n - r)
          hpd1 (by omega) (by omega)
        rw [show 2 ^ n - (2 ^ n - r) = r by omega] at h1
        have h2 := bs_sub_eq_lpow op hop (x := w) (K := 2 ^ n) (r := 2 ^ n - r)
          hpd2 (by omega) (by omega)
        rw [show 2 ^ n - (2 ^ n - r) = r by omega] at h2
        rw [h1, h2]
        have hlpow_w : ∀ t, lpow op (2 ^ (m * n) * w) t = 2 ^ (m * n) * lpow op w t := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht =>
            rw [lpow, lpow, iht]
            have hle_w : lpow op w t ≤ w := by
              clear iht
              induction t with
              | zero => exact le_rfl
              | succ t' ih' =>
                rw [lpow]
                by_cases h0 : lpow op w t' = 0
                · rw [h0, bs_zero_left op hop]
                · exact le_of_lt (lt_of_lt_of_le (bs_lt op hop (by omega) _) ih')
            exact ihz (lpow op w t) (lt_of_le_of_lt hle_w hw) (lt_trans (lt_of_le_of_lt hle_w hw) hz)
              w (lt_trans hw hz)
        exact hlpow_w (2 ^ n - r - 1)
    by_cases hz0 : z = 0
    · subst hz0; simp [bs_zero_left op hop]
    · set u := (z - 1) / 2 ^ n
      set v := (z - 1) % 2 ^ n
      have hv : v < 2 ^ n := Nat.mod_lt (z - 1) h2n_pos
      have hu : u < 2 ^ n := by
        rw [show u = (z - 1) / 2 ^ n from rfl, Nat.div_lt_iff_lt_mul h2n_pos, ← h2_2n]; omega
      have hzm1_eq : z - 1 = 2 ^ n * u + v := (Nat.div_add_mod (z - 1) (2 ^ n)).symm
      by_cases hv_top : v = 2 ^ n - 1
      · -- Case B: v = 2^n - 1, so z = 2^n * u + 2^n = 2^n * (u + 1)
        have hz_eq : z = 2 ^ n * u + 2 ^ n := by omega
        set X := 2 ^ ((m + 1) * n) * u
        have hX_eq : X = 2 ^ (m * n) * (2 ^ n * u) := by
          rw [show X = 2 ^ ((m + 1) * n) * u from rfl, show (m + 1) * n = m * n + n by ring,
              Nat.pow_add, mul_assoc]
        have hmz_eq : 2 ^ (m * n) * z = X + 2 ^ ((m + 1) * n) := by
          rw [hz_eq, Nat.mul_add, ← hX_eq, ← Nat.pow_add, show m * n + n = (m + 1) * n by ring]
        have hperX : per op hop (X + 1) ≤ 2 ^ n := by
          have hpop : popcount X ≤ n := by
            rw [show X = 2 ^ ((m + 1) * n) * u from rfl, popcount_mul_two_pow]
            exact popcount_le_of_lt_two_pow n u hu
          exact le_trans (per_le_two_pow_popcount op hop X) (Nat.pow_le_pow_right (by omega) hpop)
        have hper2nu : per op hop (2 ^ n * u + 1) ≤ 2 ^ n := by
          have hpop : popcount (2 ^ n * u) ≤ n := by
            rw [popcount_mul_two_pow]; exact popcount_le_of_lt_two_pow n u hu
          exact le_trans (per_le_two_pow_popcount op hop _) (Nat.pow_le_pow_right (by omega) hpop)
        rcases per_isPow2 op hop (by omega : 0 < X + 1) with ⟨lX, hlX⟩
        have hlXn : lX ≤ n := by
          rw [hlX] at hperX; exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hperX
        rcases per_isPow2 op hop (by omega : 0 < 2 ^ n * u + 1) with ⟨lu, hlu⟩
        have hlun : lu ≤ n := by
          rw [hlu] at hper2nu; exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hper2nu
        set q' := z' / 2 ^ n
        set r' := z' % 2 ^ n
        have hr' : r' < 2 ^ n := Nat.mod_lt z' h2n_pos
        have hz'_eq : z' = 2 ^ n * q' + r' := (Nat.div_add_mod z' (2 ^ n)).symm
        have hmz'_eq : 2 ^ (m * n) * z' = 2 ^ ((m + 1) * n) * q' + 2 ^ (m * n) * r' := by
          rw [hz'_eq, Nat.mul_add, ← mul_assoc, ← Nat.pow_add, show m * n + n = (m + 1) * n by ring]
        have hmr'_lt : 2 ^ (m * n) * r' < 2 ^ ((m + 1) * n) := by
          rw [show (m + 1) * n = m * n + n by ring, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_left hr' (Nat.two_pow_pos _)
        have h44_1 := (lemma44_global op hop (s := (m + 1) * n) (x := X) (l := lX)
          (dvd_mul_right _ _) hlX ⟨n, hn, dvd_mul_left n (m + 1), hlXn⟩).2 q' (2 ^ (m * n) * r') hmr'_lt
        have h44_2 := (lemma44_global op hop (s := n) (x := 2 ^ n * u) (l := lu)
          (dvd_mul_right _ _) hlu ⟨n, hn, dvd_rfl, hlun⟩).2 q' r' hr'
        rw [hmz_eq, hmz'_eq, h44_1]
        conv_rhs => rw [hz_eq, hz'_eq, h44_2, Nat.mul_add]
        have h2nu_lt_z : 2 ^ n * u < z := by omega
        rw [hX_eq, hsucc_scale (2 ^ n * u) h2nu_lt_z (by rwa [← hX_eq]) hper2nu q']
      · -- Case A: v < 2^n - 1
        have hv_lt : v < 2 ^ n - 1 := by omega
        set X := 2 ^ (m * n) * (z - 1)
        have hX_decomp : X = 2 ^ ((m + 1) * n) * u + 2 ^ (m * n) * v := by
          rw [show X = 2 ^ (m * n) * (z - 1) from rfl, hzm1_eq, Nat.mul_add, ← mul_assoc,
              ← Nat.pow_add, show m * n + n = (m + 1) * n by ring]
        have hper_top : per op hop (2 ^ ((m + 1) * n) * u + 1) ≤ 2 ^ n := by
          have hpop : popcount (2 ^ ((m + 1) * n) * u) ≤ n := by
            rw [popcount_mul_two_pow]; exact popcount_le_of_lt_two_pow n u hu
          exact le_trans (per_le_two_pow_popcount op hop _) (Nat.pow_le_pow_right (by omega) hpop)
        rcases per_isPow2 op hop (by omega : 0 < 2 ^ ((m + 1) * n) * u + 1) with ⟨lu, hlu⟩
        have hlun : lu ≤ n := by
          rw [hlu] at hper_top; exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hper_top
        have hperX : per op hop (X + 1) ≤ 2 ^ n :=
          lemma46_global op hop hX_decomp hn hv_lt (dvd_mul_right _ _) hlu hlun
        have hperz : per op hop ((z - 1) + 1) ≤ 2 ^ n :=
          lemma45_global op hop hn hzm1_eq hu hv_lt
        rcases per_isPow2 op hop (by omega : 0 < X + 1) with ⟨lX, hlX⟩
        have hlXn : lX ≤ n := by
          rw [hlX] at hperX; exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hperX
        have hmz_eq : 2 ^ (m * n) * z = X + 2 ^ (m * n) := by
          rw [show X = 2 ^ (m * n) * (z - 1) from rfl, ← Nat.mul_add_one, show z - 1 + 1 = z by omega]
        have h44 := (lemma44_global op hop (s := m * n) (x := X) (l := lX)
          (dvd_mul_right _ _) hlX ⟨n, hn, dvd_mul_left n m, hlXn⟩).2 z' 0 (Nat.two_pow_pos _)
        rw [hmz_eq, show 2 ^ (m * n) * z' = 2 ^ (m * n) * z' + 0 by omega, h44, Nat.add_zero]
        have hres := hsucc_scale (z - 1) (by omega) hperX hperz z'
        rwa [show z - 1 + 1 = z by omega] at hres

/-- Drapal's scaling homomorphism in the forward Laver table `op`:
if `P` is a power of 2 dividing `d` and `k ≤ 2 * P`, then `x ↦ x * 2^d` is a homomorphism `A_k → A_(k+d)`. -/
theorem drapal_op_scale {P d k x y : ℕ} (hP : IsPow2 P) (hPd : P ∣ d) (hk : k ≤ 2 * P)
    (hx : InTable k x) (hy : InTable k y) :
    op (k + d) (x * 2 ^ d) (y * 2 ^ d) = op k x y * 2 ^ d := by
  rcases hPd with ⟨m, rfl⟩
  have hmul : P * m = m * P := Nat.mul_comm P m
  rw [hmul]
  set a := 2 ^ k - x
  set b := 2 ^ k - y
  have ha_lt_k : a < 2 ^ k := by rcases hx with ⟨h1, h2⟩; omega
  have hb_lt_k : b < 2 ^ k := by rcases hy with ⟨h1, h2⟩; omega
  have h2k_le : 2 ^ k ≤ 2 ^ (2 * P) := Nat.pow_le_pow_right (by omega) hk
  have ha_lt : a < 2 ^ (2 * P) := lt_of_lt_of_le ha_lt_k h2k_le
  have hb_lt : b < 2 ^ (2 * P) := lt_of_lt_of_le hb_lt_k h2k_le
  have hma_lt : 2 ^ (m * P) * a < 2 ^ (k + m * P) := by
    rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_right ha_lt_k (Nat.two_pow_pos _)
  have hmb_lt : 2 ^ (m * P) * b < 2 ^ (k + m * P) := by
    rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_right hb_lt_k (Nat.two_pow_pos _)
  have hbs_scale := drapal_bs_scale op hop (m := m) hP a ha_lt b hb_lt
  rw [bs_eq_of_lt op hop hma_lt hmb_lt, bs_eq_of_lt op hop ha_lt_k hb_lt_k] at hbs_scale
  have hsub_a : 2 ^ (k + m * P) - 2 ^ (m * P) * a = x * 2 ^ (m * P) := by
    rcases hx with ⟨h1, h2⟩
    rw [Nat.pow_add, show a = 2 ^ k - x from rfl, Nat.mul_comm (2 ^ (m * P)), Nat.sub_mul]
    have : x * 2 ^ (m * P) ≤ 2 ^ k * 2 ^ (m * P) := Nat.mul_le_mul_right _ h2
    omega
  have hsub_b : 2 ^ (k + m * P) - 2 ^ (m * P) * b = y * 2 ^ (m * P) := by
    rcases hy with ⟨h1, h2⟩
    rw [Nat.pow_add, show b = 2 ^ k - y from rfl, Nat.mul_comm (2 ^ (m * P)), Nat.sub_mul]
    have : y * 2 ^ (m * P) ≤ 2 ^ k * 2 ^ (m * P) := Nat.mul_le_mul_right _ h2
    omega
  have hsub_ak : 2 ^ k - a = x := by rcases hx with ⟨h1, h2⟩; omega
  have hsub_bk : 2 ^ k - b = y := by rcases hy with ⟨h1, h2⟩; omega
  rw [hsub_a, hsub_b, hsub_ak, hsub_bk] at hbs_scale
  have hres_k : op k x y ≤ 2 ^ k := (inTable_mem op hop hx hy).2
  have hx_kd : InTable (k + m * P) (x * 2 ^ (m * P)) := by
    rcases hx with ⟨h1, h2⟩
    exact ⟨Nat.mul_pos h1 (Nat.two_pow_pos _), by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h2⟩
  have hy_kd : InTable (k + m * P) (y * 2 ^ (m * P)) := by
    rcases hy with ⟨h1, h2⟩
    exact ⟨Nat.mul_pos h1 (Nat.two_pow_pos _), by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h2⟩
  have hres_kd : op (k + m * P) (x * 2 ^ (m * P)) (y * 2 ^ (m * P)) ≤ 2 ^ (k + m * P) :=
    (inTable_mem op hop hx_kd hy_kd).2
  have hmul_sub : 2 ^ (m * P) * (2 ^ k - op k x y) = 2 ^ (k + m * P) - op k x y * 2 ^ (m * P) := by
    rw [Nat.mul_comm, Nat.sub_mul, Nat.pow_add]
  rw [hmul_sub] at hbs_scale
  have hle2 : op k x y * 2 ^ (m * P) ≤ 2 ^ (k + m * P) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hres_k
  omega

/-- Main theorem for `mo-226489`: the sequence of width-`m` jump Laver tables is periodic
with period `p = 2 ^ m`. -/
theorem mo_226489_main (m : ℕ) :
    ∃ p : ℕ, 0 < p ∧
      ∀ n : ℕ, m ≤ n → ∀ x y, InTable m x → InTable m y →
        jump op m (n + p) x y = jump op m n x y := by
  refine ⟨2 ^ m, Nat.two_pow_pos m, ?_⟩
  set P := 2 ^ m
  have hP : IsPow2 P := ⟨m, rfl⟩
  have hP_pos : 0 < P := Nat.two_pow_pos m
  have hm_lt_P : m < P := Nat.lt_two_pow_self
  intro n hmn x y hx hy
  set rem := (n - m) % P
  set q := (n - m) / P
  have hrem_lt : rem < P := Nat.mod_lt (n - m) hP_pos
  set k := m + rem
  have hk_le : k ≤ 2 * P := by omega
  set d := P * q
  have hkd : k + d = n := by
    have hdiv : P * q + rem = n - m := Nat.div_add_mod (n - m) P
    omega
  have hkdP : k + (d + P) = n + P := by omega
  have hPd1 : P ∣ d := dvd_mul_right P q
  have hPd2 : P ∣ d + P := ⟨q + 1, by rw [Nat.mul_add_one]⟩
  set x' := x * 2 ^ rem
  set y' := y * 2 ^ rem
  have hx' : InTable k x' := by
    rcases hx with ⟨h1, h2⟩
    exact ⟨Nat.mul_pos h1 (Nat.two_pow_pos _), by rw [show k = m + rem from rfl, Nat.pow_add]; exact Nat.mul_le_mul_right _ h2⟩
  have hy' : InTable k y' := by
    rcases hy with ⟨h1, h2⟩
    exact ⟨Nat.mul_pos h1 (Nat.two_pow_pos _), by rw [show k = m + rem from rfl, Nat.pow_add]; exact Nat.mul_le_mul_right _ h2⟩
  have hscale1 := drapal_op_scale op hop hP hPd1 hk_le hx' hy'
  have hscale2 := drapal_op_scale op hop hP hPd2 hk_le hx' hy'
  unfold jump
  have hnm1 : n - m = rem + d := by omega
  have hnm2 : n + P - m = rem + (d + P) := by omega
  have h1 : op n (x * 2 ^ (n - m)) (y * 2 ^ (n - m)) / 2 ^ (n - m) = op k x' y' / 2 ^ rem := by
    rw [hnm1, Nat.pow_add, ← mul_assoc, ← mul_assoc, ← hkd, hscale1,
        Nat.mul_div_mul_right _ _ (Nat.two_pow_pos d)]
  have h2 : op (n + P) (x * 2 ^ (n + P - m)) (y * 2 ^ (n + P - m)) / 2 ^ (n + P - m) =
      op k x' y' / 2 ^ rem := by
    rw [hnm2, Nat.pow_add, ← mul_assoc, ← mul_assoc, ← hkdP, hscale2,
        Nat.mul_div_mul_right _ _ (Nat.two_pow_pos (d + P))]
  rw [h1, h2]

end DrapalAndMain

end Mo226489Proof

theorem OMA.solution : type_of% @OMA.S_mo_226489.main :=
  fun op hop m => Mo226489Proof.mo_226489_main op hop m
