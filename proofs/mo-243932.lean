import OMAStatements.S_mo_243932
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Rat.Denumerable

namespace OMA.P_mo_243932

private def B : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.factorial (k + 4)

private def m (k : ℕ) : ℕ :=
  match k with
  | 0 => 24
  | k + 1 => k + 5

private lemma B_pos (k : ℕ) : 0 < B k := by
  cases k with
  | zero => simp [B]
  | succ k => exact Nat.factorial_pos _

private lemma m_ge_five (k : ℕ) : 5 ≤ m k := by
  cases k with
  | zero => norm_num [m]
  | succ k => dsimp [m]; omega

private lemma B_succ (k : ℕ) : B (k + 1) = B k * m k := by
  cases k with
  | zero => decide
  | succ k =>
    change Nat.factorial (k + 5) = Nat.factorial (k + 4) * (k + 5)
    rw [show k + 5 = (k + 4) + 1 by omega, Nat.factorial_succ]
    ring

private lemma B_dvd_B_of_le {j k : ℕ} (hjk : j ≤ k) : B j ∣ B k := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj; exact dvd_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact dvd_rfl
    · have hk : j ≤ k := Nat.lt_succ_iff.mp hlt
      exact dvd_trans (ih hk) ⟨m k, B_succ k⟩

private lemma B_mono {j k : ℕ} (hjk : j ≤ k) : B j ≤ B k :=
  Nat.le_of_dvd (B_pos k) (B_dvd_B_of_le hjk)

private lemma exists_dvd_B {b : ℤ} (hb : 0 < b) : ∃ k : ℕ, b ∣ (B k : ℤ) := by
  refine ⟨b.natAbs + 1, ?_⟩
  have h1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb.ne'
  have h2 : b.natAbs ≤ b.natAbs + 4 := by omega
  have hd : b.natAbs ∣ Nat.factorial (b.natAbs + 4) := Nat.dvd_factorial h1 h2
  change b ∣ (Nat.factorial (b.natAbs + 4) : ℤ)
  have hbz : b = (b.natAbs : ℤ) := by
    rw [Int.natAbs_of_nonneg hb.le]
  rw [hbz]
  exact_mod_cast hd

private lemma exists_lt_B (M : ℕ) : ∃ k : ℕ, M < B k := by
  refine ⟨M + 1, ?_⟩
  change M < Nat.factorial (M + 4)
  have h1 : M + 4 ≤ Nat.factorial (M + 4) := Nat.self_le_factorial (M + 4)
  omega

private def digit (k : ℕ) (x : ℤ) : ℕ :=
  ((x / (B k : ℤ)) % (m k : ℤ)).toNat

private lemma digit_lt (k : ℕ) (x : ℤ) : digit k x < m k := by
  dsimp [digit]
  have hm : (0 : ℤ) < (m k : ℤ) := by exact_mod_cast (by have := m_ge_five k; omega : 0 < m k)
  have h1 : 0 ≤ (x / (B k : ℤ)) % (m k : ℤ) := Int.emod_nonneg _ hm.ne'
  have h2 : (x / (B k : ℤ)) % (m k : ℤ) < (m k : ℤ) := Int.emod_lt_of_pos _ hm
  omega

private lemma digit_cast (k : ℕ) (x : ℤ) :
    (digit k x : ℤ) = (x / (B k : ℤ)) % (m k : ℤ) := by
  dsimp [digit]
  have hm : (0 : ℤ) < (m k : ℤ) := by exact_mod_cast (by have := m_ge_five k; omega : 0 < m k)
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')

private lemma emod_B_succ (k : ℕ) (x : ℤ) :
    x % (B (k + 1) : ℤ) = x % (B k : ℤ) + (B k : ℤ) * (digit k x : ℤ) := by
  have hBk : (0 : ℤ) < (B k : ℤ) := by exact_mod_cast B_pos k
  have hmk : (0 : ℤ) < (m k : ℤ) := by exact_mod_cast (by have := m_ge_five k; omega : 0 < m k)
  have hBsucc : (B (k + 1) : ℤ) = (B k : ℤ) * (m k : ℤ) := by exact_mod_cast B_succ k
  have hdiv1 : x = (B k : ℤ) * (x / (B k : ℤ)) + x % (B k : ℤ) := by
    have := Int.mul_ediv_add_emod x (B k : ℤ)
    linarith
  have hdiv2 : x / (B k : ℤ) = (m k : ℤ) * ((x / (B k : ℤ)) / (m k : ℤ)) + (digit k x : ℤ) := by
    rw [digit_cast]
    have := Int.mul_ediv_add_emod (x / (B k : ℤ)) (m k : ℤ)
    linarith
  have hx_eq : x = (x % (B k : ℤ) + (B k : ℤ) * (digit k x : ℤ)) +
      (B (k + 1) : ℤ) * ((x / (B k : ℤ)) / (m k : ℤ)) := by
    rw [hBsucc]
    calc x = (B k : ℤ) * (x / (B k : ℤ)) + x % (B k : ℤ) := hdiv1
      _ = (B k : ℤ) * ((m k : ℤ) * ((x / (B k : ℤ)) / (m k : ℤ)) + (digit k x : ℤ)) +
          x % (B k : ℤ) := by conv_lhs => lhs; rhs; rw [hdiv2]
      _ = (x % (B k : ℤ) + (B k : ℤ) * (digit k x : ℤ)) +
          ((B k : ℤ) * (m k : ℤ)) * ((x / (B k : ℤ)) / (m k : ℤ)) := by ring
  have hlo : 0 ≤ x % (B k : ℤ) + (B k : ℤ) * (digit k x : ℤ) := by
    have h1 := Int.emod_nonneg x hBk.ne'
    have h2 : (0 : ℤ) ≤ (digit k x : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hhi : x % (B k : ℤ) + (B k : ℤ) * (digit k x : ℤ) < (B (k + 1) : ℤ) := by
    have h1 := Int.emod_lt_of_pos x hBk
    have h2 : (digit k x : ℤ) + 1 ≤ (m k : ℤ) := by exact_mod_cast digit_lt k x
    rw [hBsucc]
    nlinarith
  conv_lhs => rw [hx_eq, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt hlo hhi

private lemma mod_B_eq_iff (k : ℕ) (x y : ℤ) :
    x % (B k : ℤ) = y % (B k : ℤ) ↔ ∀ j < k, digit j x = digit j y := by
  induction k with
  | zero =>
    simp [B]
  | succ k ih =>
    constructor
    · intro hmod
      have hdvd : (B k : ℤ) ∣ (B (k + 1) : ℤ) := by exact_mod_cast B_dvd_B_of_le (Nat.le_succ k)
      have hmod_k : x % (B k : ℤ) = y % (B k : ℤ) := by
        calc x % (B k : ℤ) = (x % (B (k + 1) : ℤ)) % (B k : ℤ) := (Int.emod_emod_of_dvd x hdvd).symm
          _ = (y % (B (k + 1) : ℤ)) % (B k : ℤ) := by rw [hmod]
          _ = y % (B k : ℤ) := Int.emod_emod_of_dvd y hdvd
      have hprev := ih.mp hmod_k
      have hk_eq : digit k x = digit k y := by
        rw [emod_B_succ, emod_B_succ, hmod_k] at hmod
        have hmul : (B k : ℤ) * (digit k x : ℤ) = (B k : ℤ) * (digit k y : ℤ) := by linarith
        have hBk : (B k : ℤ) ≠ 0 := by exact_mod_cast (B_pos k).ne'
        exact Int.ofNat.inj (mul_left_cancel₀ hBk hmul)
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev j hlt
      · exact hk_eq
    · intro hdigits
      have hmod_k : x % (B k : ℤ) = y % (B k : ℤ) :=
        ih.mpr fun j hj => hdigits j (Nat.lt_succ_of_lt hj)
      have hk_eq : digit k x = digit k y := hdigits k (Nat.lt_succ_self k)
      rw [emod_B_succ, emod_B_succ, hmod_k, hk_eq]

private lemma exists_digit_ne {x y : ℤ} (hxy : x ≠ y) : ∃ k : ℕ, digit k x ≠ digit k y := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := exists_lt_B (x.natAbs + y.natAbs)
  have hmod : x % (B k : ℤ) = y % (B k : ℤ) := (mod_B_eq_iff k x y).mpr fun j _ => h j
  have hdvd : (B k : ℤ) ∣ x - y := Int.dvd_iff_emod_eq_zero.mpr (by
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hq_ne
    have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq_ne
    have h1 : B k ≤ (x - y).natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (x - y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_sub_le x y
    omega
  rw [hq0, mul_zero] at hq
  exact hxy (sub_eq_zero.mp hq)

private lemma digit_add_B_mul_lt {K j : ℕ} (hj : j < K) (x c : ℤ) :
    digit j (x + c * (B K : ℤ)) = digit j x := by
  have hdvd : (B (j + 1) : ℤ) ∣ (B K : ℤ) := by exact_mod_cast B_dvd_B_of_le hj
  have hmod : (x + c * (B K : ℤ)) % (B (j + 1) : ℤ) = x % (B (j + 1) : ℤ) := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq, show c * ((B (j + 1) : ℤ) * q) = (B (j + 1) : ℤ) * (c * q) by ring,
      Int.add_mul_emod_self_left]
  exact (mod_B_eq_iff (j + 1) _ x).mp hmod j (Nat.lt_succ_self j)

private lemma digit_add_B_mul_self (K : ℕ) (x c : ℤ) :
    (digit K (x + c * (B K : ℤ)) : ℤ) = ((x / (B K : ℤ) + c) % (m K : ℤ)) := by
  rw [digit_cast]
  have hBk : (B K : ℤ) ≠ 0 := by exact_mod_cast (B_pos K).ne'
  rw [Int.add_mul_ediv_right _ _ hBk]

private lemma digit_tail (x : ℤ) :
    ∃ K : ℕ, ∀ k, K ≤ k → digit k x = 0 ∨ digit k x = m k - 1 := by
  obtain ⟨K, hK⟩ := exists_lt_B x.natAbs
  refine ⟨K, fun k hk => ?_⟩
  have hBk : x.natAbs < B k := lt_of_lt_of_le hK (B_mono hk)
  have hBk_pos : (0 : ℤ) < (B k : ℤ) := by exact_mod_cast B_pos k
  have hdiv_val : x / (B k : ℤ) = 0 ∨ x / (B k : ℤ) = -1 := by
    rcases le_or_gt 0 x with hx | hx
    · left
      have hxlt : x < (B k : ℤ) := by
        have := Int.natAbs_of_nonneg hx
        omega
      exact Int.ediv_eq_zero_of_lt hx hxlt
    · right
      have hx_lo : -(B k : ℤ) ≤ x := by
        have := Int.ofNat_natAbs_of_nonpos hx.le
        omega
      have hx_hi : x < 0 := hx
      have hadd_nn : 0 ≤ x + (B k : ℤ) := by linarith
      have hadd_lt : x + (B k : ℤ) < (B k : ℤ) := by linarith
      have hdiv0 : (x + (B k : ℤ)) / (B k : ℤ) = 0 := Int.ediv_eq_zero_of_lt hadd_nn hadd_lt
      have hdiv1 : (x + (B k : ℤ)) / (B k : ℤ) = x / (B k : ℤ) + 1 := by
        have h := Int.add_mul_ediv_right x 1 hBk_pos.ne'
        simpa [one_mul] using h
      linarith
  rcases hdiv_val with hd | hd
  · left
    have h0 : (digit k x : ℤ) = 0 := by rw [digit_cast, hd, Int.zero_emod]
    exact Int.ofNat.inj h0
  · right
    have hm_pos : (0 : ℤ) < (m k : ℤ) := by exact_mod_cast (by have := m_ge_five k; omega : 0 < m k)
    have hneg1 : ((-1 : ℤ) % (m k : ℤ)) = (m k : ℤ) - 1 := by
      have h1 : ((-1 : ℤ)) = (m k : ℤ) - 1 + (m k : ℤ) * (-1) := by ring
      conv_lhs => rw [h1, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    have hm1 : (digit k x : ℤ) = ((m k - 1 : ℕ) : ℤ) := by
      rw [digit_cast, hd, hneg1]
      have : 1 ≤ m k := by have := m_ge_five k; omega
      omega
    exact Int.ofNat.inj hm1

private def twist (k d : ℕ) : ℕ :=
  if d = 0 then 1
  else if d = 1 then 0
  else if d = m k - 1 then 2
  else if d = 2 then m k - 1
  else d

private lemma twist_two (k : ℕ) : twist k 2 = m k - 1 := by
  have hm1 : 4 ≤ m k - 1 := by have := m_ge_five k; omega
  have hne : (2 : ℕ) ≠ m k - 1 := by omega
  dsimp [twist]
  rw [if_neg hne]

private lemma twist_involutive (k d : ℕ) : twist k (twist k d) = d := by
  have hm : 5 ≤ m k := m_ge_five k
  by_cases h0 : d = 0
  · subst h0; simp [twist]
  by_cases h1 : d = 1
  · subst h1; simp [twist]
  by_cases hm1 : d = m k - 1
  · subst hm1
    have hne0 : m k - 1 ≠ 0 := by omega
    have hne1 : m k - 1 ≠ 1 := by omega
    have htw : twist k (m k - 1) = 2 := by
      dsimp [twist]; rw [if_neg hne0, if_neg hne1, if_pos rfl]
    rw [htw, twist_two]
  by_cases h2 : d = 2
  · subst h2
    rw [twist_two]
    have hne0 : m k - 1 ≠ 0 := by omega
    have hne1 : m k - 1 ≠ 1 := by omega
    dsimp [twist]; rw [if_neg hne0, if_neg hne1, if_pos rfl]
  · have htw : twist k d = d := by
      dsimp [twist]; rw [if_neg h0, if_neg h1, if_neg hm1, if_neg h2]
    rw [htw, htw]

private lemma twist_inj (k : ℕ) : Function.Injective (twist k) :=
  Function.Involutive.injective (twist_involutive k)

private lemma twist_lt {k d : ℕ} (hd : d < m k) : twist k d < m k := by
  have hm := m_ge_five k
  dsimp [twist]
  split_ifs <;> omega

private lemma twist_one (k : ℕ) : twist k 1 = 0 := by simp [twist]

private lemma twist_tail_bounds (k : ℕ) {d : ℕ} (hd : d = 0 ∨ d = m k - 1) :
    1 ≤ twist k d ∧ twist k d ≤ 2 := by
  have hm : 5 ≤ m k := m_ge_five k
  rcases hd with rfl | rfl
  · simp [twist]
  · have hne0 : m k - 1 ≠ 0 := by omega
    have hne1 : m k - 1 ≠ 1 := by omega
    dsimp [twist]
    rw [if_neg hne0, if_neg hne1, if_pos rfl]
    omega

private def lt_f (x y : ℤ) : Prop :=
  ∃ k : ℕ, (∀ j < k, digit j x = digit j y) ∧ twist k (digit k x) < twist k (digit k y)

private lemma lt_f_irrefl : ∀ x : ℤ, ¬ lt_f x x := by
  intro x ⟨k, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

private lemma lt_f_trans : ∀ x y z : ℤ, lt_f x y → lt_f y z → lt_f x z := by
  intro x y z ⟨k₁, h1, hlt1⟩ ⟨k₂, h2, hlt2⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun j hj => (h1 j hj).trans (h2 j (lt_trans hj hlt)), ?_⟩
    rw [← h2 k₁ hlt]
    exact hlt1
  · exact ⟨k₁, fun j hj => (h1 j hj).trans (h2 j hj), lt_trans hlt1 hlt2⟩
  · refine ⟨k₂, fun j hj => (h1 j (lt_trans hj hgt)).trans (h2 j hj), ?_⟩
    rw [h1 k₂ hgt]
    exact hlt2

private lemma lt_f_trichotomy : ∀ x y : ℤ, lt_f x y ∨ x = y ∨ lt_f y x := by
  intro x y
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · classical
    have hex := exists_digit_ne hxy
    let k : ℕ := Nat.find hex
    have hk_ne : digit k x ≠ digit k y := Nat.find_spec hex
    have hk_min : ∀ j < k, digit j x = digit j y := by
      intro j hj
      by_contra hne
      exact Nat.find_min hex hj hne
    have htw_ne : twist k (digit k x) ≠ twist k (digit k y) :=
      fun heq => hk_ne (twist_inj k heq)
    rcases lt_trichotomy (twist k (digit k x)) (twist k (digit k y)) with h1 | h2 | h3
    · exact Or.inl ⟨k, hk_min, h1⟩
    · exact absurd h2 htw_ne
    · exact Or.inr (Or.inr ⟨k, fun j hj => (hk_min j hj).symm, h3⟩)

private lemma shift_digit_eq {K : ℕ} (x : ℤ) (d : ℕ) (hd : d < m K) :
    let y : ℤ := x + ((d : ℤ) - (digit K x : ℤ)) * (B K : ℤ)
    (∀ j < K, digit j y = digit j x) ∧ digit K y = d := by
  intro y
  refine ⟨fun j hj => digit_add_B_mul_lt hj x _, ?_⟩
  have h_self := digit_add_B_mul_self K x ((d : ℤ) - (digit K x : ℤ))
  have hm_pos : (0 : ℤ) < (m K : ℤ) := by exact_mod_cast (by have := m_ge_five K; omega : 0 < m K)
  have hx_eq : x / (B K : ℤ) + ((d : ℤ) - (digit K x : ℤ)) =
      (d : ℤ) + (m K : ℤ) * ((x / (B K : ℤ)) / (m K : ℤ)) := by
    rw [digit_cast]
    have := Int.mul_ediv_add_emod (x / (B K : ℤ)) (m K : ℤ)
    linarith
  have hmod : (x / (B K : ℤ) + ((d : ℤ) - (digit K x : ℤ))) % (m K : ℤ) = (d : ℤ) := by
    rw [hx_eq, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (by exact_mod_cast hd)
  rw [hmod] at h_self
  exact Int.ofNat.inj h_self

private lemma exists_lt_f_in_coset (K₀ : ℕ) (x : ℤ) :
    ∃ y : ℤ, (B K₀ : ℤ) ∣ y - x ∧ lt_f y x := by
  obtain ⟨K₁, hK₁⟩ := digit_tail x
  let K : ℕ := max K₀ K₁
  have hKx := hK₁ K (le_max_right _ _)
  have htw := twist_tail_bounds K hKx
  have h1_lt : 1 < m K := by have := m_ge_five K; omega
  obtain ⟨hprev, hdig⟩ := shift_digit_eq x 1 h1_lt
  let y : ℤ := x + (((1 : ℕ) : ℤ) - (digit K x : ℤ)) * (B K : ℤ)
  have hprev' : ∀ j < K, digit j y = digit j x := hprev
  have hdig' : digit K y = 1 := hdig
  refine ⟨y, ?_, K, hprev', ?_⟩
  · have hdvd : (B K₀ : ℤ) ∣ (B K : ℤ) := by exact_mod_cast B_dvd_B_of_le (le_max_left _ _)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(((1 : ℕ) : ℤ) - (digit K x : ℤ)) * q, ?_⟩
    dsimp [y]; rw [hq]; ring
  · rw [hdig', twist_one]
    omega

private lemma exists_gt_f_in_coset (K₀ : ℕ) (x : ℤ) :
    ∃ z : ℤ, (B K₀ : ℤ) ∣ z - x ∧ lt_f x z := by
  obtain ⟨K₁, hK₁⟩ := digit_tail x
  let K : ℕ := max K₀ K₁
  have hKx := hK₁ K (le_max_right _ _)
  have htw := twist_tail_bounds K hKx
  have h2_lt : 2 < m K := by have := m_ge_five K; omega
  obtain ⟨hprev, hdig⟩ := shift_digit_eq x 2 h2_lt
  let z : ℤ := x + (((2 : ℕ) : ℤ) - (digit K x : ℤ)) * (B K : ℤ)
  have hprev' : ∀ j < K, digit j z = digit j x := hprev
  have hdig' : digit K z = 2 := hdig
  refine ⟨z, ?_, K, fun j hj => (hprev' j hj).symm, ?_⟩
  · have hdvd : (B K₀ : ℤ) ∣ (B K : ℤ) := by exact_mod_cast B_dvd_B_of_le (le_max_left _ _)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(((2 : ℕ) : ℤ) - (digit K x : ℤ)) * q, ?_⟩
    dsimp [z]; rw [hq]; ring
  · rw [hdig', twist_two]
    have hm := m_ge_five K
    omega

private lemma exists_between_f {x y : ℤ} (hxy : lt_f x y) :
    ∃ z : ℤ, lt_f x z ∧ lt_f z y := by
  rcases hxy with ⟨k, hk_eq, hk_lt⟩
  obtain ⟨K₁, hK₁⟩ := digit_tail x
  let K : ℕ := max (k + 1) K₁
  have hKx := hK₁ K (le_max_right _ _)
  have htw := twist_tail_bounds K hKx
  have h2_lt : 2 < m K := by have := m_ge_five K; omega
  obtain ⟨hprev, hdig⟩ := shift_digit_eq x 2 h2_lt
  let z : ℤ := x + (((2 : ℕ) : ℤ) - (digit K x : ℤ)) * (B K : ℤ)
  have hprev' : ∀ j < K, digit j z = digit j x := hprev
  have hdig' : digit K z = 2 := hdig
  refine ⟨z, ⟨K, fun j hj => (hprev' j hj).symm, ?_⟩, ⟨k, fun j hj => ?_, ?_⟩⟩
  · rw [hdig', twist_two]
    have hm := m_ge_five K
    omega
  · exact (hprev' j (lt_of_lt_of_le hj (Nat.le_trans (Nat.le_succ k) (le_max_left _ _)))).trans
      (hk_eq j hj)
  · rw [hprev' k (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _))]
    exact hk_lt

private def Furst : Type := ℤ
private def toZ (x : Furst) : ℤ := x
private def ofZ (x : ℤ) : Furst := x

theorem main_proof :
    let furstTop : TopologicalSpace ℤ :=
      TopologicalSpace.generateFrom {S : Set ℤ | ∃ (a b : ℤ), 0 < b ∧ S = {n : ℤ | b ∣ n - a}}
    Nonempty (@Homeomorph ℤ ℚ furstTop inferInstance) := by
  classical
  intro furstTop
  have hsto : IsStrictTotalOrder Furst (fun a b : Furst => lt_f (toZ a) (toZ b)) :=
    { irrefl := fun a => lt_f_irrefl (toZ a),
      trans := fun a b c => lt_f_trans (toZ a) (toZ b) (toZ c),
      trichotomous := fun a b hab hba => by
        rcases lt_f_trichotomy (toZ a) (toZ b) with h | heq | h
        · exact absurd h hab
        · exact heq
        · exact absurd h hba }
  let _instOrd : LinearOrder Furst :=
    @linearOrderOfSTO Furst (fun a b : Furst => lt_f (toZ a) (toZ b))
      hsto (fun _ _ => Classical.propDecidable _)
  have h_lt_eq : ∀ x y : Furst, (x < y) ↔ lt_f (toZ x) (toZ y) := fun _ _ => Iff.rfl
  have : Countable Furst := inferInstanceAs (Countable ℤ)
  have : Nonempty Furst := ⟨ofZ 0⟩
  have : NoMinOrder Furst := ⟨fun x => by
    obtain ⟨y, _, hyx⟩ := exists_lt_f_in_coset 0 (toZ x)
    exact ⟨ofZ y, hyx⟩⟩
  have : NoMaxOrder Furst := ⟨fun x => by
    obtain ⟨z, _, hxz⟩ := exists_gt_f_in_coset 0 (toZ x)
    exact ⟨ofZ z, hxz⟩⟩
  have : DenselyOrdered Furst := ⟨fun x y hxy => by
    obtain ⟨z, h1, h2⟩ := exists_between_f hxy
    exact ⟨ofZ z, h1, h2⟩⟩
  let furstTopF : TopologicalSpace Furst :=
    TopologicalSpace.generateFrom
      {S : Set Furst | ∃ (a b : ℤ), 0 < b ∧ S = {n : Furst | b ∣ toZ n - a}}
  have htop_le : furstTopF ≤ Preorder.topology Furst := by
    rw [Preorder.topology, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro s ⟨a, rfl | rfl⟩
    · let _instT : TopologicalSpace Furst := furstTopF
      change IsOpen (Set.Ioi a)
      rw [isOpen_iff_forall_mem_open]
      intro w hw
      rw [Set.mem_Ioi, h_lt_eq] at hw
      rcases hw with ⟨k, hk_eq, hk_lt⟩
      refine ⟨{n : Furst | (B (k + 1) : ℤ) ∣ toZ n - toZ w}, fun u hu => ?_, ?_, ?_⟩
      · change lt_f (toZ a) (toZ u)
        have hmod : toZ u % (B (k + 1) : ℤ) = toZ w % (B (k + 1) : ℤ) := by
          rcases hu with ⟨q, hq⟩
          have huw : toZ u = toZ w + (B (k + 1) : ℤ) * q := by linarith
          rw [huw, Int.add_mul_emod_self_left]
        have hdig := (mod_B_eq_iff (k + 1) (toZ u) (toZ w)).mp hmod
        refine ⟨k, fun j hj => (hk_eq j hj).trans (hdig j (Nat.lt_succ_of_lt hj)).symm, ?_⟩
        rw [hdig k (Nat.lt_succ_self k)]
        exact hk_lt
      · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨toZ w, (B (k + 1) : ℤ),
          by exact_mod_cast B_pos (k + 1), rfl⟩
      · exact ⟨0, by simp⟩
    · let _instT : TopologicalSpace Furst := furstTopF
      change IsOpen (Set.Iio a)
      rw [isOpen_iff_forall_mem_open]
      intro w hw
      rw [Set.mem_Iio, h_lt_eq] at hw
      rcases hw with ⟨k, hk_eq, hk_lt⟩
      refine ⟨{n : Furst | (B (k + 1) : ℤ) ∣ toZ n - toZ w}, fun u hu => ?_, ?_, ?_⟩
      · change lt_f (toZ u) (toZ a)
        have hmod : toZ u % (B (k + 1) : ℤ) = toZ w % (B (k + 1) : ℤ) := by
          rcases hu with ⟨q, hq⟩
          have huw : toZ u = toZ w + (B (k + 1) : ℤ) * q := by linarith
          rw [huw, Int.add_mul_emod_self_left]
        have hdig := (mod_B_eq_iff (k + 1) (toZ u) (toZ w)).mp hmod
        refine ⟨k, fun j hj => (hdig j (Nat.lt_succ_of_lt hj)).trans (hk_eq j hj), ?_⟩
        rw [hdig k (Nat.lt_succ_self k)]
        exact hk_lt
      · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨toZ w, (B (k + 1) : ℤ),
          by exact_mod_cast B_pos (k + 1), rfl⟩
      · exact ⟨0, by simp⟩
  have hle_top : Preorder.topology Furst ≤ furstTopF := by
    rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro s ⟨a, b, hb, rfl⟩
    let _instPreTop : TopologicalSpace Furst := Preorder.topology Furst
    have : OrderTopology Furst := ⟨rfl⟩
    change IsOpen {n : Furst | b ∣ toZ n - a}
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    obtain ⟨k, hbk⟩ := exists_dvd_B hb
    obtain ⟨y, hyw_dvd, hyw_lt⟩ := exists_lt_f_in_coset k (toZ w)
    obtain ⟨z, hzw_dvd, hwz_lt⟩ := exists_gt_f_in_coset k (toZ w)
    refine ⟨Set.Ioo (ofZ y) (ofZ z), fun u hu => ?_, isOpen_Ioo, ⟨hyw_lt, hwz_lt⟩⟩
    have hu' : lt_f y (toZ u) ∧ lt_f (toZ u) z := hu
    have hmod_uw : (B k : ℤ) ∣ toZ u - toZ w := by
      by_contra hdvd
      have hne : toZ u % (B k : ℤ) ≠ toZ w % (B k : ℤ) := fun heq =>
        hdvd (Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, heq, sub_self, Int.zero_emod]))
      have hnot := mt (mod_B_eq_iff k (toZ u) (toZ w)).mpr hne
      push Not at hnot
      have hex : ∃ j < k, digit j (toZ u) ≠ digit j (toZ w) := hnot
      let j₀ : ℕ := Nat.find hex
      have hj₀_lt : j₀ < k := (Nat.find_spec hex).1
      have hj₀_ne : digit j₀ (toZ u) ≠ digit j₀ (toZ w) := (Nat.find_spec hex).2
      have hj₀_min : ∀ j < j₀, digit j (toZ u) = digit j (toZ w) := fun j hj => by
        by_contra hne_j
        exact Nat.find_min hex hj ⟨lt_trans hj hj₀_lt, hne_j⟩
      have hyw_mod : y % (B k : ℤ) = toZ w % (B k : ℤ) := by
        rcases hyw_dvd with ⟨q, hq⟩
        rw [show y = toZ w + (B k : ℤ) * q by linarith, Int.add_mul_emod_self_left]
      have hzw_mod : z % (B k : ℤ) = toZ w % (B k : ℤ) := by
        rcases hzw_dvd with ⟨q, hq⟩
        rw [show z = toZ w + (B k : ℤ) * q by linarith, Int.add_mul_emod_self_left]
      have hyw_dig := (mod_B_eq_iff k y (toZ w)).mp hyw_mod
      have hzw_dig := (mod_B_eq_iff k z (toZ w)).mp hzw_mod
      have htw_ne : twist j₀ (digit j₀ (toZ u)) ≠ twist j₀ (digit j₀ (toZ w)) :=
        fun heq => hj₀_ne (twist_inj j₀ heq)
      rcases lt_trichotomy (twist j₀ (digit j₀ (toZ u))) (twist j₀ (digit j₀ (toZ w))) with hlt | heq | hgt
      · have huy : lt_f (toZ u) y := ⟨j₀, fun j hj => (hj₀_min j hj).trans
          (hyw_dig j (lt_trans hj hj₀_lt)).symm, by rw [hyw_dig j₀ hj₀_lt]; exact hlt⟩
        exact lt_f_irrefl y (lt_f_trans y (toZ u) y hu'.1 huy)
      · exact htw_ne heq
      · have hzu : lt_f z (toZ u) := ⟨j₀, fun j hj => (hzw_dig j (lt_trans hj hj₀_lt)).trans
          (hj₀_min j hj).symm, by rw [hzw_dig j₀ hj₀_lt]; exact hgt⟩
        exact lt_f_irrefl z (lt_f_trans z (toZ u) z hzu hu'.2)
    have hbuw : b ∣ toZ u - toZ w := dvd_trans hbk hmod_uw
    have hbua : b ∣ (toZ u - toZ w) + (toZ w - a) := dvd_add hbuw hw
    simpa [sub_add_sub_cancel] using hbua
  have htop_eq : furstTopF = Preorder.topology Furst :=
    le_antisymm htop_le hle_top
  let _instFurstTop : TopologicalSpace Furst := furstTopF
  have : OrderTopology Furst := ⟨htop_eq⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense Furst ℚ
  let eH : @Homeomorph Furst ℚ furstTopF inferInstance := e.toHomeomorph
  exact ⟨{
    toFun := fun n => eH (ofZ n)
    invFun := fun q => toZ (eH.symm q)
    left_inv := eH.left_inv
    right_inv := eH.right_inv
    continuous_toFun := eH.continuous_toFun
    continuous_invFun := eH.continuous_invFun
  }⟩

end OMA.P_mo_243932

theorem OMA.solution : type_of% @OMA.S_mo_243932.main :=
  OMA.P_mo_243932.main_proof
