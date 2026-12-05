import FormalConjectures.Paper.FusibleNumber

-- Reduction FusibleNumber.conj_7_1.R1 of Main conjecture on fusible numbers
-- Credit: @Cameron-Lyons

/-!
# Cantor normal form below `3/2`, `x = 0` resolution & dyadic endpoint ladder for `FusibleNumber.conj_7_1`

We prove unconditionally:
1. **Foundational properties & universal successor gap bound** (`isFusible_nonneg`,
   `isFusible_add_half`, `isFusible_add_one`, `succ_gap_le_half`):
   Every fusible number `x` satisfies `0 ≤ x`, both `x + 1 / 2` and `x + 1` are fusible, and any
   successor `y` of `x` satisfies `0 < y - x ≤ 1 / 2`.
2. **Complete Cantor-normal-form classification below `3 / 2`** (`eq_one_sub_inv_pow_of_lt_one`,
   `isFusible_three_halves_sub`, `classify_lt_three_halves`):
   - For `q < 1`, `IsFusible q ↔ ∃ k : ℕ, q = 1 - 1 / 2 ^ k`.
   - For `1 ≤ q < 3 / 2`, `IsFusible q ↔ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ q = 3 / 2 - 1 / 2 ^ a - 1 / 2 ^ b`.
3. **Complete unconditional proof of `conj_7_1` at `x = 0`** (`conj_7_1_zero`):
   Proves `y = 1 / 2` and resolves all dyadic intervals `[3/2 - 1/2^(n+1), 3/2 - 1/2^(n+2))` (`n : ℕ`)
   unconditionally by showing every fusible `q` in the `n`-th slice has `a = n + 2` and preimage
   `1 - 1 / 2 ^ (b - 1)`.
4. **Left-endpoint dyadic ladder theorem** (`isFusible_left_endpoint_ladder` & `main`):
   For any `x > 0` and successor `y`, if the single reflected base point `2 * x + 1 - y` (`n = 0`,
   `q = x + 1`) is fusible, iteratively fusing with `x` proves `x + 1 - (y - x) / 2 ^ n` is fusible
   for every `n : ℕ`, resolving `q = ℓ n` for all `n`. This splits `conj_7_1` on `x > 0` into two
   independent necessary conditions: `H1` (`IsFusible (2 * x + 1 - y)`) and `H2` (strict-interior
   preimage fusibility on `Set.Ioo (ℓ n) (ℓ (n + 1))` for `x > 0`).
-/

namespace OMA.R_FusibleNumber_conj_7_1_R1

theorem inv_two_pow_pos (k : ℕ) : (0 : ℚ) < 1 / 2 ^ k := by
  positivity

theorem inv_two_pow_succ (k : ℕ) : (1 : ℚ) / 2 ^ (k + 1) = (1 / 2 ^ k) / 2 := by
  rw [pow_succ]
  ring

theorem inv_two_pow_anti {a b : ℕ} (hab : a ≤ b) : (1 : ℚ) / 2 ^ b ≤ 1 / 2 ^ a := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨b - a, by omega⟩
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, inv_two_pow_succ]
    have hp := inv_two_pow_pos (a + d)
    linarith

theorem inv_two_pow_strictAnti {a b : ℕ} (hab : a < b) : (1 : ℚ) / 2 ^ b < 1 / 2 ^ a := by
  have hle := inv_two_pow_anti (show a + 1 ≤ b by omega)
  rw [inv_two_pow_succ] at hle
  have hp := inv_two_pow_pos a
  linarith

theorem inv_two_pow_add_self (k : ℕ) :
    (1 : ℚ) / 2 ^ (k + 1) + 1 / 2 ^ (k + 1) = 1 / 2 ^ k := by
  rw [inv_two_pow_succ]
  ring

theorem inv_two_pow_le_one (k : ℕ) : (1 : ℚ) / 2 ^ k ≤ 1 := by
  have h := inv_two_pow_anti (Nat.zero_le k)
  have h0 : (1 : ℚ) / 2 ^ 0 = 1 := by norm_num
  rwa [h0] at h

theorem inv_two_pow_le_half {k : ℕ} (hk : 1 ≤ k) : (1 : ℚ) / 2 ^ k ≤ 1 / 2 := by
  have h := inv_two_pow_anti hk
  have h1 : (1 : ℚ) / 2 ^ 1 = 1 / 2 := by norm_num
  rwa [h1] at h

theorem inv_two_pow_le_quarter {k : ℕ} (hk : 2 ≤ k) : (1 : ℚ) / 2 ^ k ≤ 1 / 4 := by
  have h := inv_two_pow_anti hk
  have h2 : (1 : ℚ) / 2 ^ 2 = 1 / 4 := by norm_num
  rwa [h2] at h

theorem inv_two_pow_le_eighth {k : ℕ} (hk : 3 ≤ k) : (1 : ℚ) / 2 ^ k ≤ 1 / 8 := by
  have h := inv_two_pow_anti hk
  have h3 : (1 : ℚ) / 2 ^ 3 = 1 / 8 := by norm_num
  rwa [h3] at h

theorem isFusible_of_eq {a b : ℚ} (ha : FusibleNumber.IsFusible a) (h : a = b) :
    FusibleNumber.IsFusible b :=
  h ▸ ha

theorem isFusible_nonneg {q : ℚ} (hq : FusibleNumber.IsFusible q) : 0 ≤ q := by
  induction hq with
  | zero => norm_num
  | fuse a b _ _ _ iha ihb => linarith

theorem isFusible_add_half {x : ℚ} (hx : FusibleNumber.IsFusible x) :
    FusibleNumber.IsFusible (x + 1 / 2) := by
  refine isFusible_of_eq (FusibleNumber.IsFusible.fuse x x hx hx ?_) (by ring)
  simp

theorem isFusible_add_one {x : ℚ} (hx : FusibleNumber.IsFusible x) :
    FusibleNumber.IsFusible (x + 1) :=
  isFusible_of_eq (isFusible_add_half (isFusible_add_half hx)) (by ring)

theorem succ_gap_le_half {x y : ℚ} (hx : FusibleNumber.IsFusible x)
    (nmem : ∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo x y) :
    y - x ≤ 1 / 2 := by
  by_contra! hgt
  exact nmem (x + 1 / 2) (isFusible_add_half hx) ⟨by linarith, by linarith⟩

theorem isFusible_one_sub_inv_pow (k : ℕ) :
    FusibleNumber.IsFusible (1 - 1 / 2 ^ k) := by
  induction k with
  | zero => exact isFusible_of_eq FusibleNumber.IsFusible.zero (by norm_num)
  | succ k ih =>
    refine isFusible_of_eq
      (FusibleNumber.IsFusible.fuse 0 (1 - 1 / 2 ^ k) FusibleNumber.IsFusible.zero ih ?_) ?_
    · have hp := inv_two_pow_pos k
      have hle := inv_two_pow_le_one k
      rw [abs_lt]
      constructor <;> linarith
    · rw [inv_two_pow_succ]
      ring

theorem eq_one_sub_inv_pow_of_lt_one {q : ℚ} (hq : FusibleNumber.IsFusible q) (hlt : q < 1) :
    ∃ k : ℕ, q = 1 - 1 / 2 ^ k := by
  induction hq with
  | zero => exact ⟨0, by norm_num⟩
  | fuse a b ha hb _ iha ihb =>
    have ha0 := isFusible_nonneg ha
    have hb0 := isFusible_nonneg hb
    obtain ⟨i, rfl⟩ := iha (by linarith)
    obtain ⟨j, rfl⟩ := ihb (by linarith)
    rcases i with _ | i'
    · refine ⟨j + 1, ?_⟩
      have h0 : (1 : ℚ) / 2 ^ 0 = 1 := by norm_num
      rw [h0, inv_two_pow_succ]
      ring
    · rcases j with _ | j'
      · refine ⟨i' + 2, ?_⟩
        have h0 : (1 : ℚ) / 2 ^ 0 = 1 := by norm_num
        rw [h0, show i' + 2 = (i' + 1) + 1 by omega, inv_two_pow_succ (i' + 1)]
        ring
      · exfalso
        have hi := inv_two_pow_le_half (show 1 ≤ i' + 1 by omega)
        have hj := inv_two_pow_le_half (show 1 ≤ j' + 1 by omega)
        linarith

theorem isFusible_three_halves_sub {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    FusibleNumber.IsFusible (3 / 2 - 1 / 2 ^ a - 1 / 2 ^ b) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = d + 2 := ⟨a - 2, by omega⟩
  induction d generalizing b with
  | zero =>
    refine isFusible_of_eq
      (FusibleNumber.IsFusible.fuse (1 / 2) (1 - 1 / 2 ^ (b - 1))
        FusibleNumber.isFusible_one_half (isFusible_one_sub_inv_pow (b - 1)) ?_) ?_
    · have hp := inv_two_pow_pos (b - 1)
      have hle := inv_two_pow_le_one (b - 1)
      rw [abs_lt]
      constructor <;> linarith
    · have hb_pow : (1 : ℚ) / 2 ^ b = (1 / 2 ^ (b - 1)) / 2 := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, inv_two_pow_succ]
      have h02 : (1 : ℚ) / 2 ^ (0 + 2) = 1 / 4 := by norm_num
      rw [h02, hb_pow]
      ring
  | succ d ih =>
    let w : ℚ := 3 / 2 - 1 / 2 ^ (d + 2) - 1 / 2 ^ (b - 1)
    have hw : FusibleNumber.IsFusible w := ih (by omega) (by omega)
    refine isFusible_of_eq
      (FusibleNumber.IsFusible.fuse (1 / 2) w FusibleNumber.isFusible_one_half hw ?_) ?_
    · have hp1 := inv_two_pow_pos (d + 2)
      have hp2 := inv_two_pow_pos (b - 1)
      have hle1 := inv_two_pow_le_quarter (show 2 ≤ d + 2 by omega)
      have hle2 := inv_two_pow_le_quarter (show 2 ≤ b - 1 by omega)
      dsimp only [w]
      rw [abs_lt]
      constructor <;> linarith
    · have hb_pow : (1 : ℚ) / 2 ^ b = (1 / 2 ^ (b - 1)) / 2 := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, inv_two_pow_succ]
      dsimp only [w]
      rw [show d + 1 + 2 = (d + 2) + 1 by omega, inv_two_pow_succ (d + 2), hb_pow]
      ring

theorem fuse_step_lt_three_halves {u v : ℚ}
    (hu_le_v : u ≤ v) (huv : |u - v| < 1) (hsum : (u + v + 1) / 2 < 3 / 2)
    (hu_fus : FusibleNumber.IsFusible u) (hv_fus : FusibleNumber.IsFusible v)
    (ihv : v < 3 / 2 →
      (v < 1 ∧ ∃ k : ℕ, v = 1 - 1 / 2 ^ k) ∨
      ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ v = 3 / 2 - 1 / 2 ^ a - 1 / 2 ^ b) :
    ((u + v + 1) / 2 < 1 ∧ ∃ k : ℕ, (u + v + 1) / 2 = 1 - 1 / 2 ^ k) ∨
    ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ (u + v + 1) / 2 = 3 / 2 - 1 / 2 ^ a - 1 / 2 ^ b := by
  have hu_lt1 : u < 1 := by linarith
  obtain ⟨i, rfl⟩ := eq_one_sub_inv_pow_of_lt_one hu_fus hu_lt1
  have hpow0 : (1 : ℚ) / 2 ^ 0 = 1 := by norm_num
  have hpow1 : (1 : ℚ) / 2 ^ 1 = 1 / 2 := by norm_num
  have hpow2 : (1 : ℚ) / 2 ^ 2 = 1 / 4 := by norm_num
  rcases i with _ | i'
  · have hv0 : 0 ≤ v := isFusible_nonneg hv_fus
    rw [abs_lt, hpow0] at huv
    have hv_lt1 : v < 1 := by linarith
    obtain ⟨j, rfl⟩ := eq_one_sub_inv_pow_of_lt_one hv_fus hv_lt1
    left
    have hpj := inv_two_pow_pos j
    refine ⟨by rw [hpow0]; linarith, j + 1, ?_⟩
    rw [hpow0, inv_two_pow_succ]
    ring
  · have hi_le := inv_two_pow_le_half (show 1 ≤ i' + 1 by omega)
    have hv_lt32 : v < 3 / 2 := by linarith
    rcases ihv hv_lt32 with ⟨_, j, rfl⟩ | ⟨a, b, ha2, hab, rfl⟩
    · have hij : i' + 1 ≤ j := by
        by_contra! hlt_ji
        have hstrict := inv_two_pow_strictAnti hlt_ji
        linarith
      right
      refine ⟨i' + 2, j + 1, by omega, by omega, ?_⟩
      rw [show i' + 2 = (i' + 1) + 1 by omega, inv_two_pow_succ (i' + 1), inv_two_pow_succ j]
      ring
    · rcases i' with _ | i''
      · right
        refine ⟨a + 1, b + 1, by omega, by omega, ?_⟩
        change ((1 - 1 / 2 ^ 1) + (3 / 2 - 1 / 2 ^ a - 1 / 2 ^ b) + 1) / 2 = _
        rw [hpow1, inv_two_pow_succ a, inv_two_pow_succ b]
        ring
      · have ha_eq2 : a = 2 := by
          by_contra hne2
          have h1 := inv_two_pow_le_quarter (show 2 ≤ i'' + 1 + 1 by omega)
          have h2 := inv_two_pow_le_eighth (show 3 ≤ a by omega)
          have h3 := inv_two_pow_le_eighth (show 3 ≤ b by omega)
          linarith
        subst ha_eq2
        have hcases : i'' = 0 ∨ b = 2 := by
          by_contra! hboth
          have h1 := inv_two_pow_le_eighth (show 3 ≤ i'' + 1 + 1 by omega)
          have h3 := inv_two_pow_le_eighth (show 3 ≤ b by omega)
          rw [hpow2] at hsum
          linarith
        rcases hcases with rfl | rfl
        · right
          refine ⟨b + 2, b + 2, by omega, le_rfl, ?_⟩
          change ((1 - 1 / 2 ^ 2) + (3 / 2 - 1 / 2 ^ 2 - 1 / 2 ^ b) + 1) / 2 = _
          rw [hpow2, show b + 2 = (b + 1) + 1 by omega, inv_two_pow_succ (b + 1),
            inv_two_pow_succ b]
          ring
        · right
          refine ⟨i'' + 4, i'' + 4, by omega, le_rfl, ?_⟩
          have heq_idx : i'' + 1 + 1 = i'' + 2 := by omega
          rw [heq_idx, hpow2, show i'' + 4 = (i'' + 3) + 1 by omega,
            inv_two_pow_succ (i'' + 3), show i'' + 3 = (i'' + 2) + 1 by omega,
            inv_two_pow_succ (i'' + 2)]
          ring

theorem classify_lt_three_halves {q : ℚ} (hq : FusibleNumber.IsFusible q) :
    q < 3 / 2 →
      (q < 1 ∧ ∃ k : ℕ, q = 1 - 1 / 2 ^ k) ∨
      ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ q = 3 / 2 - 1 / 2 ^ a - 1 / 2 ^ b := by
  induction hq with
  | zero =>
    intro _
    exact Or.inl ⟨by norm_num, 0, by norm_num⟩
  | fuse u v hu hv huv ihu ihv =>
    intro hsum
    rcases le_total u v with huv_le | hvu_le
    · exact fuse_step_lt_three_halves huv_le huv hsum hu hv ihv
    · have huv' : |v - u| < 1 := by rwa [abs_sub_comm]
      have hsum' : (v + u + 1) / 2 < 3 / 2 := by linarith
      have hcomm : (u + v + 1) / 2 = (v + u + 1) / 2 := by ring
      rw [hcomm]
      exact fuse_step_lt_three_halves hvu_le huv' hsum' hv hu ihu

theorem conj_7_1_zero (y q : ℚ) (n : ℕ)
    (fus_y : FusibleNumber.IsFusible y) (hlt : 0 < y)
    (nmem : ∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo 0 y)
    (hq_fus : FusibleNumber.IsFusible q)
    (hq_mem : q ∈ Set.Ico (y + 1 - (y - 0) / 2 ^ n) (y + 1 - (y - 0) / 2 ^ (n + 1))) :
    FusibleNumber.IsFusible (2 * q - 1 - 0 - (2 - 1 / 2 ^ n) * (y - 0)) := by
  have hy_le_half : y ≤ 1 / 2 := by
    have h := succ_gap_le_half FusibleNumber.IsFusible.zero nmem
    linarith
  obtain ⟨k, hy_eq⟩ := eq_one_sub_inv_pow_of_lt_one fus_y (by linarith)
  have hk1 : k = 1 := by
    rcases k with _ | _ | k'
    · have h0 : (1 : ℚ) / 2 ^ 0 = 1 := by norm_num
      rw [h0] at hy_eq
      linarith
    · rfl
    · exfalso
      have hle := inv_two_pow_le_quarter (show 2 ≤ k' + 1 + 1 by omega)
      linarith
  subst hk1
  have hy_val : y = 1 / 2 := by norm_num at hy_eq; exact hy_eq
  subst hy_val
  rcases hq_mem with ⟨hq_ge, hq_lt⟩
  have hln : (1 / 2 : ℚ) + 1 - (1 / 2 - 0) / 2 ^ n = 3 / 2 - 1 / 2 ^ (n + 1) := by
    have hdiv : (1 / 2 - 0 : ℚ) / 2 ^ n = (1 / 2 ^ n) / 2 := by ring
    rw [hdiv, ← inv_two_pow_succ]
    ring
  have hln1 : (1 / 2 : ℚ) + 1 - (1 / 2 - 0) / 2 ^ (n + 1) = 3 / 2 - 1 / 2 ^ (n + 2) := by
    have hdiv : (1 / 2 - 0 : ℚ) / 2 ^ (n + 1) = (1 / 2 ^ (n + 1)) / 2 := by ring
    rw [hdiv, ← inv_two_pow_succ (n + 1)]
    ring
  rw [hln] at hq_ge
  rw [hln1] at hq_lt
  have hpow_le := inv_two_pow_le_half (show 1 ≤ n + 1 by omega)
  have hpow_pos := inv_two_pow_pos (n + 2)
  have hq_ge1 : 1 ≤ q := by linarith
  have hq_lt32 : q < 3 / 2 := by linarith
  rcases classify_lt_three_halves hq_fus hq_lt32 with ⟨hq_lt1, _⟩ | ⟨a, b, ha2, hab, hq_eq⟩
  · linarith
  · have ha_gt : n + 1 < a := by
      by_contra! ha_le
      have h1 := inv_two_pow_anti ha_le
      have h2 := inv_two_pow_pos b
      linarith
    have ha_lt : a < n + 3 := by
      by_contra! ha_ge
      have hb_ge : n + 3 ≤ b := le_trans ha_ge hab
      have h1 := inv_two_pow_anti ha_ge
      have h2 := inv_two_pow_anti hb_ge
      have hsum := inv_two_pow_add_self (n + 2)
      linarith
    have ha_eq : a = n + 2 := by omega
    subst ha_eq
    have hb_pow : (1 : ℚ) / 2 ^ b = (1 / 2 ^ (b - 1)) / 2 := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, inv_two_pow_succ]
    refine isFusible_of_eq (isFusible_one_sub_inv_pow (b - 1)) ?_
    rw [hq_eq, hb_pow, show n + 2 = (n + 1) + 1 by omega, inv_two_pow_succ (n + 1),
      inv_two_pow_succ n]
    ring

theorem isFusible_left_endpoint_ladder {x y : ℚ}
    (fus_x : FusibleNumber.IsFusible x) (hlt : x < y) (hgap : y - x ≤ 1 / 2)
    (hbase : FusibleNumber.IsFusible (2 * x + 1 - y)) :
    ∀ n : ℕ, FusibleNumber.IsFusible (x + 1 - (y - x) / 2 ^ n) := by
  intro n
  induction n with
  | zero => exact isFusible_of_eq hbase (by ring)
  | succ n ih =>
    let z : ℚ := x + 1 - (y - x) / 2 ^ n
    refine isFusible_of_eq (FusibleNumber.IsFusible.fuse x z fus_x ih ?_) ?_
    · have hpos : (0 : ℚ) < (y - x) / 2 ^ n := div_pos (by linarith) (by positivity)
      have hpow_ge1 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hdiv_le : (y - x) / 2 ^ n ≤ y - x := div_le_self (by linarith) hpow_ge1
      dsimp only [z]
      rw [abs_lt]
      constructor <;> linarith
    · dsimp only [z]
      rw [pow_succ]
      ring

/-- Base reflection invariant (`n = 0, q = x + 1` instance of Conjecture 7.1 for `x > 0`): for
every positive fusible number `x` and its fusible successor `y`, `2 * x + 1 - y` is fusible. -/
def H1 : Prop :=
  ∀ (x y : ℚ), 0 < x → x < y →
    FusibleNumber.IsFusible x →
    FusibleNumber.IsFusible y →
    (∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo x y) →
    FusibleNumber.IsFusible (2 * x + 1 - y)

/-- Strict-interior preimage fusibility for `x > 0`: for every positive fusible number `x`, its
successor `y`, and every fusible `q` strictly inside `(ℓ n, ℓ (n + 1))`, the determined fusion
partner `2 * q - 1 - x - (2 - 1 / 2 ^ n) * (y - x)` is fusible. -/
def H2 : Prop :=
  ∀ (x y q : ℚ) (n : ℕ), 0 < x → x < y →
    FusibleNumber.IsFusible x →
    FusibleNumber.IsFusible y →
    (∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo x y) →
    FusibleNumber.IsFusible q →
    q ∈ Set.Ioo (y + 1 - (y - x) / 2 ^ n) (y + 1 - (y - x) / 2 ^ (n + 1)) →
    FusibleNumber.IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * (y - x))

theorem main : H1 → H2 → type_of% @FusibleNumber.conj_7_1 := by
  intro h1 h2 x y q n fus_x fus_y hlt nmem m ℓ hq_fus hq_mem
  dsimp only [m, ℓ] at hq_mem ⊢
  have hx0 : 0 ≤ x := isFusible_nonneg fus_x
  rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
  · subst hx_eq
    exact conj_7_1_zero y q n fus_y hlt nmem hq_fus hq_mem
  · rcases hq_mem with ⟨hq_ge, hq_lt⟩
    rcases eq_or_lt_of_le hq_ge with hq_eq | hq_gt
    · have hbase := h1 x y hx_pos hlt fus_x fus_y nmem
      have hlad := isFusible_left_endpoint_ladder fus_x hlt (succ_gap_le_half fus_x nmem) hbase n
      exact isFusible_of_eq hlad (by rw [← hq_eq]; ring)
    · exact h2 x y q n hx_pos hlt fus_x fus_y nmem hq_fus ⟨hq_gt, hq_lt⟩

end OMA.R_FusibleNumber_conj_7_1_R1
