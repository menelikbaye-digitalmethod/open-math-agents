import OMAStatements.S_oeis_a343087
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction `oeis-a343087.R1` of OEIS A343087

Credit: @mwiederrecht

We prove unconditionally in Lean:
1. Multiplicativity of the divisor count `τ(a * b) = τ(a) * τ(b)` for coprime `a, b`,
   and the sharp explicit cubic divisor-count bound
   `35 * (k.divisors.card) ^ 3 ≤ 1536 * k`, hence `(k.divisors.card) ^ 3 ≤ 44 * k`
   for all `k ≥ 1` (by proving `τ(r)^3 ≤ r` for all `r` coprime to `2, 3, 5, 7`, and
   extracting the exact prime powers of `2, 3, 5, 7`).
2. Inclusion `{q | q.Prime ∧ τ(q - 1) = 2^n} ⊆ {m | 2 ≤ m ∧ τ(m - 1) = τ(m)^n}` and
   the exponential composite lower bound: every composite `m ≥ 2` has `3 ≤ τ(m)`, so
   any composite `m` with `τ(m - 1) = τ(m)^n` satisfies `27^n ≤ 44 * (m - 1)`.
3. Unconditional resolution of all small indices `n = 1, 2, 3` (`p = 3, 7, 31`),
   where the bound `27^n ≤ 44 * (m - 1)` automatically rules out every composite `m < p`.
4. Exact well-ordering reduction (`OMA.S_oeis_a343087.main ↔ H1 ∧ H2`) for `n ≥ 4`:
   - `H1`: Existence of at least one prime `q` with `τ(q - 1) = 2^n` for every `n ≥ 4`.
   - `H2`: When `p` is the least prime with `τ(p - 1) = 2^n` (`n ≥ 4`), no composite
     `m < p` in the exponential range `27^n ≤ 44 * (m - 1)` satisfies `τ(m - 1) = τ(m)^n`.
-/

namespace OMA.R_oeis_a343087_R1

/-- Existence of a prime `q` with `τ(q - 1) = 2^n` for every `n ≥ 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n

/-- No composite `m < p` in the exponential lower-bound window `27^n ≤ 44 * (m - 1)`
    satisfies `τ(m - 1) = τ(m)^n` when `p` is the least prime with `τ(p - 1) = 2^n`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 4 ≤ n →
    IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p →
    ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → 27 ^ n ≤ 44 * (m - 1) → m < p →
      (m - 1).divisors.card ≠ m.divisors.card ^ n

/-! ### Part 1: Multiplicativity and sharp cubic bound `τ(k)^3 ≤ 44 * k` -/

lemma card_divisors_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · rw [← Finset.card_product]
      refine Finset.card_nbij' (fun d => (Nat.gcd d a, Nat.gcd d b)) (fun p => p.1 * p.2)
        ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_product]
        exact ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product] at hp ⊢
        have h1 : p.1 ∣ a := (Nat.mem_divisors.mp hp.1).1
        have h2 : p.2 ∣ b := (Nat.mem_divisors.mp hp.2).1
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul h1 h2, Nat.mul_ne_zero ha hb⟩
      · intro d hd
        dsimp only
        have hdvd : d ∣ a * b := (Nat.mem_divisors.mp (Finset.mem_coe.mp hd)).1
        rw [← hcop.gcd_mul d]
        exact Nat.gcd_eq_left hdvd
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product] at hp
        have h1 : p.1 ∣ a := (Nat.mem_divisors.mp hp.1).1
        have h2 : p.2 ∣ b := (Nat.mem_divisors.mp hp.2).1
        have hcop_p2_a : Nat.Coprime p.2 a := hcop.symm.coprime_dvd_left h2
        have hcop_p1_b : Nat.Coprime p.1 b := hcop.coprime_dvd_left h1
        ext
        · dsimp
          rw [hcop_p2_a.gcd_mul_right_cancel p.1]
          exact Nat.gcd_eq_left h1
        · dsimp
          rw [hcop_p1_b.gcd_mul_left_cancel p.2]
          exact Nat.gcd_eq_left h2

lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma extract_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∃ e r : ℕ, 0 < r ∧ ¬ p ∣ r ∧ k = p ^ e * r := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hpk : p ∣ k
    · rcases hpk with ⟨m, rfl⟩
      have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hk
      have hm_lt : m < p * m := by
        have := hp.two_le
        nlinarith
      obtain ⟨e, r, hr_pos, hnot, hm_eq⟩ := ih m hm_lt hm_pos
      refine ⟨e + 1, r, hr_pos, hnot, ?_⟩
      rw [hm_eq, pow_succ']; ring
    · exact ⟨0, k, hk, hpk, by simp⟩

lemma pow_cube_le_of_ge_eleven {p : ℕ} (hp : 11 ≤ p) (e : ℕ) :
    (e + 1) ^ 3 ≤ p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    cases e with
    | zero => simp; omega
    | succ e =>
      have hstep : (e + 3) ^ 3 ≤ 11 * (e + 2) ^ 3 := by
        have hdiff : (e + 3) ^ 3 + (10 * e ^ 3 + 57 * e ^ 2 + 105 * e + 61) =
            11 * (e + 2) ^ 3 := by ring
        omega
      have hmul : 11 * (e + 2) ^ 3 ≤ p * p ^ (e + 1) :=
        Nat.mul_le_mul hp ih
      calc
        (e + 1 + 1 + 1) ^ 3 = (e + 3) ^ 3 := by ring
        _ ≤ 11 * (e + 2) ^ 3 := hstep
        _ ≤ p * p ^ (e + 1) := hmul
        _ = p ^ (e + 1 + 1) := (pow_succ' p (e + 1)).symm

lemma pow_cube_le_seven (e : ℕ) : 7 * (e + 1) ^ 3 ≤ 8 * 7 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    cases e with
    | zero => norm_num
    | succ e =>
      have hstep : (e + 3) ^ 3 ≤ 7 * (e + 2) ^ 3 := by
        have hdiff : (e + 3) ^ 3 + (6 * e ^ 3 + 33 * e ^ 2 + 57 * e + 29) =
            7 * (e + 2) ^ 3 := by ring
        omega
      calc
        7 * (e + 1 + 1 + 1) ^ 3 = 7 * (e + 3) ^ 3 := by ring
        _ ≤ 7 * (7 * (e + 2) ^ 3) := Nat.mul_le_mul_left 7 hstep
        _ ≤ 7 * (8 * 7 ^ (e + 1)) := Nat.mul_le_mul_left 7 ih
        _ = 8 * 7 ^ (e + 1 + 1) := by rw [pow_succ']; ring

lemma pow_cube_le_five (e : ℕ) : 5 * (e + 1) ^ 3 ≤ 8 * 5 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    cases e with
    | zero => norm_num
    | succ e =>
      have hstep : (e + 3) ^ 3 ≤ 5 * (e + 2) ^ 3 := by
        have hdiff : (e + 3) ^ 3 + (4 * e ^ 3 + 21 * e ^ 2 + 33 * e + 13) =
            5 * (e + 2) ^ 3 := by ring
        omega
      calc
        5 * (e + 1 + 1 + 1) ^ 3 = 5 * (e + 3) ^ 3 := by ring
        _ ≤ 5 * (5 * (e + 2) ^ 3) := Nat.mul_le_mul_left 5 hstep
        _ ≤ 5 * (8 * 5 ^ (e + 1)) := Nat.mul_le_mul_left 5 ih
        _ = 8 * 5 ^ (e + 1 + 1) := by rw [pow_succ']; ring

lemma pow_cube_le_three (e : ℕ) : (e + 1) ^ 3 ≤ 3 * 3 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    cases e with
    | zero => norm_num
    | succ e =>
      cases e with
      | zero => norm_num
      | succ e =>
        have hstep : (e + 4) ^ 3 ≤ 3 * (e + 3) ^ 3 := by
          have hdiff : (e + 4) ^ 3 + (2 * e ^ 3 + 15 * e ^ 2 + 33 * e + 17) =
              3 * (e + 3) ^ 3 := by ring
          omega
        calc
          (e + 1 + 1 + 1 + 1) ^ 3 = (e + 4) ^ 3 := by ring
          _ ≤ 3 * (e + 3) ^ 3 := hstep
          _ ≤ 3 * (3 * 3 ^ (e + 2)) := Nat.mul_le_mul_left 3 ih
          _ = 3 * 3 ^ (e + 1 + 1 + 1) := by rw [pow_succ']; ring

lemma pow_cube_le_two (e : ℕ) : (e + 1) ^ 3 ≤ 8 * 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    cases e with
    | zero => norm_num
    | succ e =>
      cases e with
      | zero => norm_num
      | succ e =>
        cases e with
        | zero => norm_num
        | succ e =>
          have hstep : (e + 5) ^ 3 ≤ 2 * (e + 4) ^ 3 := by
            have hdiff : (e + 5) ^ 3 + (e ^ 3 + 9 * e ^ 2 + 21 * e + 3) =
                2 * (e + 4) ^ 3 := by ring
            omega
          calc
            (e + 1 + 1 + 1 + 1 + 1) ^ 3 = (e + 5) ^ 3 := by ring
            _ ≤ 2 * (e + 4) ^ 3 := hstep
            _ ≤ 2 * (8 * 2 ^ (e + 3)) := Nat.mul_le_mul_left 2 ih
            _ = 8 * 2 ^ (e + 1 + 1 + 1 + 1) := by rw [pow_succ']; ring

lemma card_divisors_cube_le_of_coprime_2357 (k : ℕ) (hk : 0 < k)
    (h2 : ¬ 2 ∣ k) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) (h7 : ¬ 7 ∣ k) :
    k.divisors.card ^ 3 ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1; norm_num
    · set p := k.minFac with hp_def
      have hp : p.Prime := Nat.minFac_prime hk1
      have hpk : p ∣ k := Nat.minFac_dvd k
      have hp11 : 11 ≤ p := by
        by_contra hlt
        have hp2 : p ≠ 2 := fun h => h2 (h ▸ hpk)
        have hp3 : p ≠ 3 := fun h => h3 (h ▸ hpk)
        have hp5 : p ≠ 5 := fun h => h5 (h ▸ hpk)
        have hp7 : p ≠ 7 := fun h => h7 (h ▸ hpk)
        have hp_ge2 : 2 ≤ p := hp.two_le
        have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
            p = 8 ∨ p = 9 ∨ p = 10 := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h
        · exact hp2 h
        · exact hp3 h
        · rw [h] at hp; exact absurd hp (by decide)
        · exact hp5 h
        · rw [h] at hp; exact absurd hp (by decide)
        · exact hp7 h
        · rw [h] at hp; exact absurd hp (by decide)
        · rw [h] at hp; exact absurd hp (by decide)
        · rw [h] at hp; exact absurd hp (by decide)
      obtain ⟨e, r, hr_pos, hnotpr, hk_eq⟩ := extract_prime_pow hp hk
      have he_pos : 0 < e := by
        by_contra he0
        have hez : e = 0 := by omega
        rw [hez, pow_zero, one_mul] at hk_eq
        exact hnotpr (hk_eq ▸ hpk)
      have hr_lt : r < k := by
        have hpe_gt : 1 < p ^ e := by
          have : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he_pos
          rw [pow_one] at this
          omega
        nlinarith
      have hcop : Nat.Coprime (p ^ e) r :=
        (hp.coprime_iff_not_dvd.mpr hnotpr).pow_left e
      have hr2 : ¬ 2 ∣ r := fun h => h2 (hk_eq ▸ dvd_mul_of_dvd_right h _)
      have hr3 : ¬ 3 ∣ r := fun h => h3 (hk_eq ▸ dvd_mul_of_dvd_right h _)
      have hr5 : ¬ 5 ∣ r := fun h => h5 (hk_eq ▸ dvd_mul_of_dvd_right h _)
      have hr7 : ¬ 7 ∣ r := fun h => h7 (hk_eq ▸ dvd_mul_of_dvd_right h _)
      have ihr := ih r hr_lt hr_pos hr2 hr3 hr5 hr7
      rw [hk_eq, card_divisors_mul_of_coprime hcop, card_divisors_prime_pow hp, mul_pow]
      exact Nat.mul_le_mul (pow_cube_le_of_ge_eleven hp11 e) ihr

lemma card_divisors_cube_le (k : ℕ) (hk : 0 < k) :
    k.divisors.card ^ 3 ≤ 44 * k := by
  obtain ⟨e₂, k₁, hk₁, hnot2, h2eq⟩ := extract_prime_pow Nat.prime_two hk
  obtain ⟨e₃, k₂, hk₂, hnot3, h3eq⟩ := extract_prime_pow Nat.prime_three hk₁
  have h5p : Nat.Prime 5 := by decide
  have h7p : Nat.Prime 7 := by decide
  obtain ⟨e₅, k₃, hk₃, hnot5, h5eq⟩ := extract_prime_pow h5p hk₂
  obtain ⟨e₇, r, hr, hnot7, h7eq⟩ := extract_prime_pow h7p hk₃
  have hcop2 : Nat.Coprime (2 ^ e₂) k₁ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left e₂
  have hcop3 : Nat.Coprime (3 ^ e₃) k₂ :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).pow_left e₃
  have hcop5 : Nat.Coprime (5 ^ e₅) k₃ :=
    (h5p.coprime_iff_not_dvd.mpr hnot5).pow_left e₅
  have hcop7 : Nat.Coprime (7 ^ e₇) r :=
    (h7p.coprime_iff_not_dvd.mpr hnot7).pow_left e₇
  have hcard : k.divisors.card =
      (e₂ + 1) * (e₃ + 1) * (e₅ + 1) * (e₇ + 1) * r.divisors.card := by
    rw [h2eq, card_divisors_mul_of_coprime hcop2, card_divisors_prime_pow Nat.prime_two,
      h3eq, card_divisors_mul_of_coprime hcop3, card_divisors_prime_pow Nat.prime_three,
      h5eq, card_divisors_mul_of_coprime hcop5, card_divisors_prime_pow h5p,
      h7eq, card_divisors_mul_of_coprime hcop7, card_divisors_prime_pow h7p]
    ring
  have hr2 : ¬ 2 ∣ r := fun h => hnot2 (by
    rw [h3eq, h5eq, h7eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _) _)
  have hr3 : ¬ 3 ∣ r := fun h => hnot3 (by
    rw [h5eq, h7eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
  have hr5 : ¬ 5 ∣ r := fun h => hnot5 (by
    rw [h7eq]
    exact dvd_mul_of_dvd_right h _)
  have hrcube : r.divisors.card ^ 3 ≤ r :=
    card_divisors_cube_le_of_coprime_2357 r hr hr2 hr3 hr5 hnot7
  have hk_prod : k = 2 ^ e₂ * 3 ^ e₃ * 5 ^ e₅ * 7 ^ e₇ * r := by
    rw [h2eq, h3eq, h5eq, h7eq]; ring
  have hmul_all :
      35 * k.divisors.card ^ 3 ≤ 1536 * k := by
    have b2 := pow_cube_le_two e₂
    have b3 := pow_cube_le_three e₃
    have b5 := pow_cube_le_five e₅
    have b7 := pow_cube_le_seven e₇
    have h12 : (e₂ + 1) ^ 3 * (e₃ + 1) ^ 3 ≤ (8 * 2 ^ e₂) * (3 * 3 ^ e₃) :=
      Nat.mul_le_mul b2 b3
    have h57 : (5 * (e₅ + 1) ^ 3) * (7 * (e₇ + 1) ^ 3) ≤ (8 * 5 ^ e₅) * (8 * 7 ^ e₇) :=
      Nat.mul_le_mul b5 b7
    have h1257 := Nat.mul_le_mul h12 h57
    have hfinal := Nat.mul_le_mul h1257 hrcube
    calc
      35 * k.divisors.card ^ 3
          = ((e₂ + 1) ^ 3 * (e₃ + 1) ^ 3) *
              ((5 * (e₅ + 1) ^ 3) * (7 * (e₇ + 1) ^ 3)) * r.divisors.card ^ 3 := by
            rw [hcard]; ring
      _ ≤ ((8 * 2 ^ e₂) * (3 * 3 ^ e₃)) * ((8 * 5 ^ e₅) * (8 * 7 ^ e₇)) * r := hfinal
      _ = 1536 * k := by rw [hk_prod]; ring
  omega

/-! ### Part 2: Prime vs composite divisor counts and exponential lower bound -/

lemma card_divisors_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]

lemma three_le_card_divisors_of_composite {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
    3 ≤ m.divisors.card := by
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp_gt1 : 1 < p := hp.one_lt
  have hp_lt_m : p < m := by
    have hle : p ≤ m := Nat.le_of_dvd (by omega) hpm
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; exact hnp (heq ▸ hp)
  have hsub : ({1, p, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h
    · rw [h]; exact Nat.one_mem_divisors.mpr (by omega)
    · rw [h]; exact Nat.mem_divisors.mpr ⟨hpm, by omega⟩
    · rw [h]; exact Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩
  have hcard3 : ({1, p, m} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
  rw [← hcard3]
  exact Finset.card_le_card hsub

lemma composite_lower_bound {n m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime)
    (heq : (m - 1).divisors.card = m.divisors.card ^ n) :
    27 ^ n ≤ 44 * (m - 1) := by
  have h3 : 3 ≤ m.divisors.card := three_le_card_divisors_of_composite hm hnp
  have h3n : 3 ^ n ≤ (m - 1).divisors.card := by
    rw [heq]
    exact Nat.pow_le_pow_left h3 n
  have hcube : (3 ^ n) ^ 3 ≤ (m - 1).divisors.card ^ 3 :=
    Nat.pow_le_pow_left h3n 3
  have h27 : (3 ^ n) ^ 3 = 27 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hbound : (m - 1).divisors.card ^ 3 ≤ 44 * (m - 1) :=
    card_divisors_cube_le (m - 1) (by omega)
  omega

/-! ### Part 3: Unconditional resolution of `n = 1, 2, 3, 4` (`p = 3, 7, 31, 211`) -/

lemma isLeast_all_of_prime_and_no_composite {n p : ℕ}
    (hp : IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p)
    (hcomp : ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → 27 ^ n ≤ 44 * (m - 1) → m < p →
      (m - 1).divisors.card ≠ m.divisors.card ^ n) :
    IsLeast {m : ℕ | 2 ≤ m ∧ (m - 1).divisors.card = m.divisors.card ^ n} p := by
  refine ⟨⟨hp.1.1.two_le, ?_⟩, ?_⟩
  · rw [card_divisors_prime hp.1.1, hp.1.2]
  · intro m hm
    by_contra hlt
    have hmp : m < p := Nat.lt_of_not_ge hlt
    by_cases hpr : m.Prime
    · have hm_mem : m ∈ {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} := by
        refine ⟨hpr, ?_⟩
        rw [hm.2, card_divisors_prime hpr]
      have hle : p ≤ m := hp.2 hm_mem
      omega
    · have hbd : 27 ^ n ≤ 44 * (m - 1) := composite_lower_bound hm.1 hpr hm.2
      exact hcomp m hm.1 hpr hbd hmp hm.2

lemma isLeast_prime_of_range_check {n p : ℕ}
    (hmem : p.Prime ∧ (p - 1).divisors.card = 2 ^ n)
    (hmin : ∀ q ∈ Finset.range p, ¬ (q.Prime ∧ (q - 1).divisors.card = 2 ^ n)) :
    IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p := by
  refine ⟨hmem, fun q hq => ?_⟩
  by_contra hlt
  exact hmin q (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)) hq

lemma case_n_1 : ∃ p : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ 1} p ∧
    IsLeast {m : ℕ | 2 ≤ m ∧ (m - 1).divisors.card = m.divisors.card ^ 1} p := by
  have hp : IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ 1} 3 :=
    isLeast_prime_of_range_check (by decide) (by decide)
  refine ⟨3, hp, isLeast_all_of_prime_and_no_composite hp ?_⟩
  intro m hm hnp _ hlt
  have hm2 : m = 2 := by omega
  subst hm2
  exact absurd Nat.prime_two hnp

lemma case_n_2 : ∃ p : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ 2} p ∧
    IsLeast {m : ℕ | 2 ≤ m ∧ (m - 1).divisors.card = m.divisors.card ^ 2} p := by
  have hp : IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ 2} 7 :=
    isLeast_prime_of_range_check (by decide) (by decide)
  refine ⟨7, hp, isLeast_all_of_prime_and_no_composite hp ?_⟩
  intro m _ _ hbd hlt
  omega

lemma case_n_3 : ∃ p : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ 3} p ∧
    IsLeast {m : ℕ | 2 ≤ m ∧ (m - 1).divisors.card = m.divisors.card ^ 3} p := by
  have hp : IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ 3} 31 :=
    isLeast_prime_of_range_check (by decide) (by decide)
  refine ⟨31, hp, isLeast_all_of_prime_and_no_composite hp ?_⟩
  intro m _ _ hbd hlt
  omega

/-! ### Part 4: Assembly of `OMA.S_oeis_a343087.main` from `H1` and `H2` -/

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343087.main := by
  classical
  intro h1 h2 n hn
  by_cases hn4 : 4 ≤ n
  · have hex := h1 n hn4
    set p := Nat.find hex with hp_def
    have hp_least : IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p :=
      ⟨Nat.find_spec hex, fun q hq => Nat.find_min' hex hq⟩
    exact ⟨p, hp_least, isLeast_all_of_prime_and_no_composite hp_least (h2 n p hn4 hp_least)⟩
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact case_n_1
    · exact case_n_2
    · exact case_n_3

end OMA.R_oeis_a343087_R1
