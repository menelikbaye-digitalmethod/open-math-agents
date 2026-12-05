import OMAStatements.S_oeis_a214853

-- Problem: A214853: Fibonacci numbers with only one 0 in the binary representation.
-- Upstream: formal-conjectures statements/oeis-a214853.lean:0 (declaration OMA.S_oeis_a214853.main)
-- Credit: @thijsmissiaen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.A214853

open Real

/-! ### Section 1: Golden ratio, Fibonacci/Lucas identities, and binary representation -/

private noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def ψ : ℝ := (1 - Real.sqrt 5) / 2

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ; nlinarith [sqrt5_sq]

private lemma psi_sq : ψ ^ 2 = ψ + 1 := by
  unfold ψ; nlinarith [sqrt5_sq]

private lemma phi_add_psi : φ + ψ = 1 := by
  unfold φ ψ; ring

private lemma phi_mul_psi : φ * ψ = -1 := by
  unfold φ ψ; nlinarith [sqrt5_sq]

private lemma phi_sub_psi : φ - ψ = Real.sqrt 5 := by
  unfold φ ψ; ring

private lemma phi_gt_one : (1 : ℝ) < φ := by
  unfold φ; linarith [sqrt5_gt_two]

private lemma phi_pos : (0 : ℝ) < φ := by linarith [phi_gt_one]

private lemma phi_lt_two : φ < 2 := by
  unfold φ; linarith [sqrt5_lt_three]

private lemma abs_psi_lt_one : |ψ| < 1 := by
  rw [abs_lt]
  unfold ψ
  constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]

private lemma abs_psi_pow_le_one (n : ℕ) : |ψ ^ n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (le_of_lt abs_psi_lt_one)

private def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

private lemma fib_binet (n : ℕ) : (Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) / Real.sqrt 5 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Nat.fib]
    | 1 =>
      simp only [Nat.fib_one, Nat.cast_one, pow_one]
      rw [phi_sub_psi, div_self sqrt5_ne_zero]
    | n + 2 =>
      rw [Nat.fib_add_two, Nat.cast_add, ih n (by omega), ih (n + 1) (by omega)]
      have h1 : φ ^ (n + 2) = φ ^ (n + 1) + φ ^ n := by
        calc φ ^ (n + 2) = φ ^ n * φ ^ 2 := by ring
          _ = φ ^ n * (φ + 1) := by rw [phi_sq]
          _ = φ ^ (n + 1) + φ ^ n := by ring
      have h2 : ψ ^ (n + 2) = ψ ^ (n + 1) + ψ ^ n := by
        calc ψ ^ (n + 2) = ψ ^ n * ψ ^ 2 := by ring
          _ = ψ ^ n * (ψ + 1) := by rw [psi_sq]
          _ = ψ ^ (n + 1) + ψ ^ n := by ring
      rw [h1, h2]; ring

private lemma luc_binet (n : ℕ) : (luc n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [luc]; norm_num
    | 1 =>
      simp only [luc, Nat.cast_one, pow_one]
      exact phi_add_psi.symm
    | n + 2 =>
      simp only [luc, Nat.cast_add]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      have h1 : φ ^ (n + 2) = φ ^ (n + 1) + φ ^ n := by
        calc φ ^ (n + 2) = φ ^ n * φ ^ 2 := by ring
          _ = φ ^ n * (φ + 1) := by rw [phi_sq]
          _ = φ ^ (n + 1) + φ ^ n := by ring
      have h2 : ψ ^ (n + 2) = ψ ^ (n + 1) + ψ ^ n := by
        calc ψ ^ (n + 2) = ψ ^ n * ψ ^ 2 := by ring
          _ = ψ ^ n * (ψ + 1) := by rw [psi_sq]
          _ = ψ ^ (n + 1) + ψ ^ n := by ring
      rw [h1, h2]; ring

private lemma fib_two_mul (m : ℕ) : Nat.fib (2 * m) = Nat.fib m * luc m := by
  have h : (Nat.fib (2 * m) : ℝ) = (Nat.fib m : ℝ) * (luc m : ℝ) := by
    rw [fib_binet, fib_binet, luc_binet]
    have : (φ ^ (2 * m) - ψ ^ (2 * m)) = (φ ^ m - ψ ^ m) * (φ ^ m + ψ ^ m) := by ring
    rw [this]; ring
  exact_mod_cast h

private lemma fib_four_mul_add_four (r : ℕ) :
    Nat.fib (4 * r + 4) + 1 = Nat.fib (2 * r + 1) * luc (2 * r + 3) := by
  have h : ((Nat.fib (4 * r + 4) + 1 : ℕ) : ℝ) = (Nat.fib (2 * r + 1) : ℝ) * (luc (2 * r + 3) : ℝ) := by
    push_cast
    rw [fib_binet, fib_binet, luc_binet]
    have hps : (φ * ψ) ^ (2 * r + 1) = -1 := by rw [phi_mul_psi]; simp [pow_add, pow_mul]
    have hdiff : ψ ^ 2 - φ ^ 2 = -Real.sqrt 5 := by
      rw [psi_sq, phi_sq]; linarith [phi_sub_psi]
    have hkey : (φ ^ (2 * r + 1) - ψ ^ (2 * r + 1)) * (φ ^ (2 * r + 3) + ψ ^ (2 * r + 3)) =
        φ ^ (4 * r + 4) - ψ ^ (4 * r + 4) + (φ * ψ) ^ (2 * r + 1) * (ψ ^ 2 - φ ^ 2) := by ring
    field_simp [sqrt5_ne_zero]
    rw [hkey, hps, hdiff]; ring
  exact_mod_cast h

private lemma fib_four_mul_add_one (r : ℕ) :
    Nat.fib (4 * r + 1) + 1 = Nat.fib (2 * r + 1) * luc (2 * r) := by
  have h : ((Nat.fib (4 * r + 1) + 1 : ℕ) : ℝ) = (Nat.fib (2 * r + 1) : ℝ) * (luc (2 * r) : ℝ) := by
    push_cast
    rw [fib_binet, fib_binet, luc_binet]
    have hps : (φ * ψ) ^ (2 * r) = 1 := by rw [phi_mul_psi]; simp [pow_mul]
    have hkey : (φ ^ (2 * r + 1) - ψ ^ (2 * r + 1)) * (φ ^ (2 * r) + ψ ^ (2 * r)) =
        φ ^ (4 * r + 1) - ψ ^ (4 * r + 1) + (φ * ψ) ^ (2 * r) * (φ - ψ) := by ring
    field_simp [sqrt5_ne_zero]
    rw [hkey, hps, phi_sub_psi]; ring
  exact_mod_cast h

private lemma fib_four_mul_add_two (r : ℕ) :
    Nat.fib (4 * r + 2) + 1 = Nat.fib (2 * r + 2) * luc (2 * r) := by
  have h : ((Nat.fib (4 * r + 2) + 1 : ℕ) : ℝ) = (Nat.fib (2 * r + 2) : ℝ) * (luc (2 * r) : ℝ) := by
    push_cast
    rw [fib_binet, fib_binet, luc_binet]
    have hps : (φ * ψ) ^ (2 * r) = 1 := by rw [phi_mul_psi]; simp [pow_mul]
    have hdiff : φ ^ 2 - ψ ^ 2 = Real.sqrt 5 := by
      rw [phi_sq, psi_sq]; linarith [phi_sub_psi]
    have hkey : (φ ^ (2 * r + 2) - ψ ^ (2 * r + 2)) * (φ ^ (2 * r) + ψ ^ (2 * r)) =
        φ ^ (4 * r + 2) - ψ ^ (4 * r + 2) + (φ * ψ) ^ (2 * r) * (φ ^ 2 - ψ ^ 2) := by ring
    field_simp [sqrt5_ne_zero]
    rw [hkey, hps, hdiff]; ring
  exact_mod_cast h

private lemma fib_four_mul_add_three (r : ℕ) :
    Nat.fib (4 * r + 3) + 1 = Nat.fib (2 * r + 1) * luc (2 * r + 2) := by
  have h : ((Nat.fib (4 * r + 3) + 1 : ℕ) : ℝ) = (Nat.fib (2 * r + 1) : ℝ) * (luc (2 * r + 2) : ℝ) := by
    push_cast
    rw [fib_binet, fib_binet, luc_binet]
    have hps : (φ * ψ) ^ (2 * r + 1) = -1 := by rw [phi_mul_psi]; simp [pow_add, pow_mul]
    have hkey : (φ ^ (2 * r + 1) - ψ ^ (2 * r + 1)) * (φ ^ (2 * r + 2) + ψ ^ (2 * r + 2)) =
        φ ^ (4 * r + 3) - ψ ^ (4 * r + 3) + (φ * ψ) ^ (2 * r + 1) * (ψ - φ) := by ring
    have hdiff : ψ - φ = -Real.sqrt 5 := by linarith [phi_sub_psi]
    field_simp [sqrt5_ne_zero]
    rw [hkey, hps, hdiff]; ring
  exact_mod_cast h

private lemma luc_mod_eight_period (k : ℕ) :
    luc (k + 12) % 8 = luc k % 8 ∧ luc (k + 13) % 8 = luc (k + 1) % 8 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : luc (k + 14) = luc (k + 13) + luc (k + 12) := rfl
    have h2 : luc (k + 2) = luc (k + 1) + luc k := rfl
    rw [h1, h2, Nat.add_mod, Nat.add_mod (luc (k + 1)), ih.1, ih.2]

private lemma luc_mod_eight_ne_zero (k : ℕ) : luc k % 8 ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 12
    · interval_cases k <;> decide
    · have := (luc_mod_eight_period (k - 12)).1
      have hsub : k - 12 + 12 = k := by omega
      rw [hsub] at this
      rw [this]
      exact ih (k - 12) (by omega)

private lemma luc_mod_four_period (k : ℕ) :
    luc (k + 6) % 4 = luc k % 4 ∧ luc (k + 7) % 4 = luc (k + 1) % 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : luc (k + 8) = luc (k + 7) + luc (k + 6) := rfl
    have h2 : luc (k + 2) = luc (k + 1) + luc k := rfl
    rw [h1, h2, Nat.add_mod, Nat.add_mod (luc (k + 1)), ih.1, ih.2]

private lemma luc_two_mul_mod_four_ne_zero (k : ℕ) : luc (2 * k) % 4 ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 3
    · interval_cases k <;> decide
    · have := (luc_mod_four_period (2 * (k - 3))).1
      have hsub : 2 * (k - 3) + 6 = 2 * k := by omega
      rw [hsub] at this
      rw [this]
      exact ih (k - 3) (by omega)

private lemma fib_mod_four_period (k : ℕ) :
    Nat.fib (k + 6) % 4 = Nat.fib k % 4 ∧ Nat.fib (k + 7) % 4 = Nat.fib (k + 1) % 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : Nat.fib (k + 1 + 7) = Nat.fib (k + 6) + Nat.fib (k + 7) := by
      rw [show k + 1 + 7 = (k + 6) + 2 by omega, Nat.fib_add_two]
    have h2 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [h1, h2, Nat.add_mod, ih.1, ih.2, ← Nat.add_mod]

private lemma fib_odd_mod_four_ne_zero (k : ℕ) : Nat.fib (2 * k + 1) % 4 ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 3
    · interval_cases k <;> decide
    · have := (fib_mod_four_period (2 * (k - 3) + 1)).1
      have hsub : 2 * (k - 3) + 1 + 6 = 2 * k + 1 := by omega
      rw [hsub] at this
      rw [this]
      exact ih (k - 3) (by omega)

private lemma pow_two_dvd_mul_bound {a b t s : ℕ} (h : 2 ^ t ∣ a * b) (hb : ¬ 2 ^ (s + 1) ∣ b) :
    2 ^ (t - s) ∣ a := by
  by_cases hts : t ≤ s
  · simp [Nat.sub_eq_zero_of_le hts]
  · push Not at hts
    have hprime : Nat.Prime 2 := Nat.prime_two
    have hba : b ≠ 0 := by intro h0; subst h0; exact hb (dvd_zero _)
    have h2 : ¬ 2 ^ (s + 1) ∣ b := hb
    -- Write b = 2^r * u with u odd, r ≤ s
    have hval : padicValNat 2 b ≤ s := by
      by_contra hc
      push Not at hc
      have hle : s + 1 ≤ padicValNat 2 b := hc
      exact h2 ((Nat.pow_dvd_pow 2 hle).trans pow_padicValNat_dvd)
    by_cases ha : a = 0
    · subst ha; exact dvd_zero _
    · have hmul : padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b :=
        padicValNat.mul ha hba
      have htle : t ≤ padicValNat 2 (a * b) :=
        (padicValNat_dvd_iff_le (mul_ne_zero ha hba)).mp h
      have hale : t - s ≤ padicValNat 2 a := by omega
      exact (Nat.pow_dvd_pow 2 hale).trans pow_padicValNat_dvd

private lemma pow_two_dvd_fib_le : ∀ k ≥ 1, ∀ t, 2 ^ t ∣ Nat.fib k → 2 ^ t ≤ 8 * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk t hdvd
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have h2m : m + m = 2 * m := by omega
      rw [h2m] at hdvd ⊢
      rw [fib_two_mul] at hdvd
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hr : r + r = 2 * r := by omega
        rw [hr] at hdvd
        have hluc4 : ¬ 2 ^ (1 + 1) ∣ luc (2 * r) := by
          intro h4
          exact luc_two_mul_mod_four_ne_zero r (Nat.mod_eq_zero_of_dvd h4)
        have hfm : 2 ^ (t - 1) ∣ Nat.fib (2 * r) := pow_two_dvd_mul_bound hdvd hluc4
        have hih := ih (2 * r) (by omega) (by omega) (t - 1) hfm
        by_cases ht : t = 0
        · subst ht; omega
        · have : 2 ^ t = 2 * 2 ^ (t - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t)]
            ring
          omega
      · have hfib4 : ¬ 2 ^ (1 + 1) ∣ Nat.fib (2 * r + 1) := by
          intro h4
          exact fib_odd_mod_four_ne_zero r (Nat.mod_eq_zero_of_dvd h4)
        have hluc8 : ¬ 2 ^ (2 + 1) ∣ luc (2 * r + 1) := by
          intro h8
          exact luc_mod_eight_ne_zero (2 * r + 1) (Nat.mod_eq_zero_of_dvd h8)
        have hd1 : 2 ^ (t - 2) ∣ Nat.fib (2 * r + 1) := pow_two_dvd_mul_bound hdvd hluc8
        have ht3 : t ≤ 3 := by
          by_contra hc; push Not at hc
          have : 2 ^ 2 ∣ Nat.fib (2 * r + 1) := (Nat.pow_dvd_pow 2 (by omega)).trans hd1
          exact hfib4 this
        calc 2 ^ t ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) ht3
          _ = 8 := by norm_num
          _ ≤ 8 * (2 * (2 * r + 1)) := by omega
    · have hfib4 : ¬ 2 ^ (1 + 1) ∣ Nat.fib (2 * m + 1) := by
        intro h4
        exact fib_odd_mod_four_ne_zero m (Nat.mod_eq_zero_of_dvd h4)
      have ht1 : t ≤ 1 := by
        by_contra hc; push Not at hc
        exact hfib4 ((Nat.pow_dvd_pow 2 (by omega)).trans hdvd)
      calc 2 ^ t ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) ht1
        _ = 2 := by norm_num
        _ ≤ 8 * (2 * m + 1) := by omega

private lemma pow_two_dvd_fib_add_one_le (n : ℕ) (hn : 1 ≤ n) (j : ℕ)
    (hdvd : 2 ^ j ∣ Nat.fib n + 1) : 2 ^ j ≤ 32 * (n + 1) := by
  have helper : ∀ a b, 1 ≤ a → a ≤ n + 1 → Nat.fib n + 1 = Nat.fib a * luc b → 2 ^ j ≤ 32 * (n + 1) := by
    intro a b ha1 han heq
    rw [heq] at hdvd
    have hluc8 : ¬ 2 ^ (2 + 1) ∣ luc b := by
      intro h8; exact luc_mod_eight_ne_zero b (Nat.mod_eq_zero_of_dvd h8)
    have hfa : 2 ^ (j - 2) ∣ Nat.fib a := pow_two_dvd_mul_bound hdvd hluc8
    have hbound := pow_two_dvd_fib_le a ha1 (j - 2) hfa
    by_cases hj : j < 2
    · have : 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ j = 4 * 2 ^ (j - 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ j)]
        ring
      omega
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨r, hr⟩ : ∃ r, n = 4 * r + 4 := ⟨n / 4 - 1, by omega⟩
    exact helper (2 * r + 1) (2 * r + 3) (by omega) (by omega) (by rw [hr]; exact fib_four_mul_add_four r)
  · obtain ⟨r, hr⟩ : ∃ r, n = 4 * r + 1 := ⟨n / 4, by omega⟩
    exact helper (2 * r + 1) (2 * r) (by omega) (by omega) (by rw [hr]; exact fib_four_mul_add_one r)
  · obtain ⟨r, hr⟩ : ∃ r, n = 4 * r + 2 := ⟨n / 4, by omega⟩
    exact helper (2 * r + 2) (2 * r) (by omega) (by omega) (by rw [hr]; exact fib_four_mul_add_two r)
  · obtain ⟨r, hr⟩ : ∃ r, n = 4 * r + 3 := ⟨n / 4, by omega⟩
    exact helper (2 * r + 1) (2 * r + 2) (by omega) (by omega) (by rw [hr]; exact fib_four_mul_add_three r)

private lemma ofDigits_two_all_ones :
    ∀ l : List ℕ, (∀ x ∈ l, x = 1) → Nat.ofDigits 2 l + 1 = 2 ^ l.length := by
  intro l
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
    intro h
    have ha : a = 1 := h a List.mem_cons_self
    have ht : ∀ x ∈ t, x = 1 := fun x hx => h x (List.mem_cons_of_mem a hx)
    subst ha
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    have := ih ht
    omega

private lemma ofDigits_two_count_zero_eq_one :
    ∀ l : List ℕ, (∀ x ∈ l, x < 2) → l.count 0 = 1 →
      ∃ j < l.length, l[j]? = some 0 ∧ Nat.ofDigits 2 l + 1 + 2 ^ j = 2 ^ l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro hlt hcnt
    have ha : a < 2 := hlt a List.mem_cons_self
    have ht : ∀ x ∈ t, x < 2 := fun x hx => hlt x (List.mem_cons_of_mem a hx)
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · simp only [List.count_cons_self] at hcnt
      have hcnt0 : t.count 0 = 0 := by omega
      have hones : ∀ x ∈ t, x = 1 := by
        intro x hx
        have hx2 := ht x hx
        have hx0 : x ≠ 0 := by
          intro h0; subst h0
          have : 0 < t.count 0 := List.count_pos_iff.mpr hx
          omega
        omega
      refine ⟨0, by simp, by simp, ?_⟩
      simp only [Nat.ofDigits_cons, pow_zero, List.length_cons, pow_succ]
      have := ofDigits_two_all_ones t hones
      omega
    · simp only [List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 0)] at hcnt
      obtain ⟨j, hjlt, hjget, hjeq⟩ := ih ht hcnt
      refine ⟨j + 1, by simp; omega, by simpa using hjget, ?_⟩
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
      omega

private lemma binZeroCount_eq_one_imp {m : ℕ} (hm : 0 < m)
    (hc : OMA.S_oeis_a214853.binZeroCount m = 1) :
    ∃ L j : ℕ, j + 2 ≤ L ∧ m + 1 + 2 ^ j = 2 ^ L := by
  unfold OMA.S_oeis_a214853.binZeroCount at hc
  rw [if_neg (by omega)] at hc
  set d := Nat.digits 2 m
  have hlt : ∀ x ∈ d, x < 2 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  obtain ⟨j, hjlt, hjget, hjeq⟩ := ofDigits_two_count_zero_eq_one d hlt hc
  rw [Nat.ofDigits_digits 2 m] at hjeq
  have hne : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : d.getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 (by omega)
  have hjne : j ≠ d.length - 1 := by
    intro heq
    have hgl : d[d.length - 1]? = some (d.getLast hne) := by
      rw [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))]
      congr 1
      exact (List.getLast_eq_getElem hne).symm
    rw [heq, hgl] at hjget
    exact hlast (Option.some.inj hjget)
  exact ⟨d.length, j, by omega, hjeq⟩

private lemma log_phi_ge : (47 / 100 : ℝ) ≤ Real.log φ := by
  rw [Real.le_log_iff_exp_le phi_pos]
  have hx : |(47 / 100 : ℝ)| ≤ 1 := by norm_num
  have hbd := Real.exp_bound hx (show 0 < 5 by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbd
  have hexp : Real.exp (47 / 100 : ℝ) ≤ 1605 / 1000 := by
    rw [abs_le] at hbd
    norm_num at hbd
    linarith
  have hphi : (1605 / 1000 : ℝ) ≤ φ := by
    unfold φ
    have : (221 / 100 : ℝ) ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 221 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  linarith

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hpos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  rw [abs_le]
  constructor
  · have h1 : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h1
    have h2 : (1 + u)⁻¹ - 1 = -u / (1 + u) := by field_simp [ne_of_gt hpos]; ring
    rw [h2] at h1
    have h3 : -u / (1 + u) ≤ 2 * |u| := by
      rw [div_le_iff₀ hpos]
      have hlo : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
      have hneg : -u ≤ |u| := neg_le_abs u
      nlinarith [abs_nonneg u]
    linarith
  · have h1 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hpos]
    linarith [le_abs_self u, abs_nonneg u]

private lemma fib_one_zero_approx :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, OMA.S_oeis_a214853.binZeroCount (Nat.fib n) = 1 →
      ∃ L : ℕ, L ≤ n ∧
        |((n : ℝ) * Real.log φ - (L : ℝ) * Real.log 2 - Real.log (Real.sqrt 5))| ≤
          Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) := by
  refine ⟨50000, ?_⟩
  intro n hn hcnt
  have hfib_pos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  obtain ⟨L, j, hjL, heq⟩ := binZeroCount_eq_one_imp hfib_pos hcnt
  have hdvd : 2 ^ j ∣ Nat.fib n + 1 := by
    have h1 : Nat.fib n + 1 = 2 ^ j * (2 ^ (L - j) - 1) := by
      have : 2 ^ L = 2 ^ j * 2 ^ (L - j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hge1 : 1 ≤ 2 ^ (L - j) := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    exact ⟨2 ^ (L - j) - 1, h1⟩
  have hj_le : 2 ^ j ≤ 32 * (n + 1) := pow_two_dvd_fib_add_one_le n (by omega) j hdvd
  -- Bound |φ^n / √5 - 2^L| ≤ 32 * n + 34
  have hdiff : |(2 : ℝ) ^ L - φ ^ n / Real.sqrt 5| ≤ 32 * (n : ℝ) + 34 := by
    have heqR : (Nat.fib n : ℝ) + 1 + (2 : ℝ) ^ j = (2 : ℝ) ^ L := by exact_mod_cast heq
    rw [fib_binet, sub_div] at heqR
    have hsub : (2 : ℝ) ^ L - φ ^ n / Real.sqrt 5 = (2 : ℝ) ^ j + 1 - ψ ^ n / Real.sqrt 5 := by
      linarith
    rw [hsub]
    have hpsi : |ψ ^ n / Real.sqrt 5| ≤ 1 := by
      rw [abs_div, abs_of_pos sqrt5_pos]
      have h1 := abs_psi_pow_le_one n
      have h2 := sqrt5_gt_two
      rw [div_le_one sqrt5_pos]; linarith
    have hjR : (2 : ℝ) ^ j ≤ 32 * ((n : ℝ) + 1) := by exact_mod_cast hj_le
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hpsi).1, (abs_le.mp hpsi).2]
  -- Show φ^n ≥ exp((47/100) * n) and exp((1/50) * n) ≥ 12 * (32*n + 34)
  have hphi_pow : Real.exp ((47 / 100 : ℝ) * (n : ℝ)) ≤ φ ^ n := by
    rw [← Real.rpow_natCast φ n, Real.rpow_def_of_pos phi_pos]
    apply Real.exp_le_exp.mpr
    nlinarith [log_phi_ge]
  have hexp_n50 : (12 : ℝ) * (32 * (n : ℝ) + 34) ≤ Real.exp ((n : ℝ) / 50) := by
    have hx : (0 : ℝ) ≤ (n : ℝ) / 50 := by positivity
    have h1 := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
    have hnR : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpoly : (12 : ℝ) * (32 * (n : ℝ) + 34) ≤ ((n : ℝ) / 50) ^ 3 / 6 := by nlinarith
    norm_num at h1
    nlinarith [pow_nonneg hx 2]
  have hu_bound : |(2 : ℝ) ^ L * Real.sqrt 5 / φ ^ n - 1| ≤
      (1 / 2 : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) := by
    have hphi_n_pos : (0 : ℝ) < φ ^ n := pow_pos phi_pos n
    have heq_u : (2 : ℝ) ^ L * Real.sqrt 5 / φ ^ n - 1 =
        ((2 : ℝ) ^ L - φ ^ n / Real.sqrt 5) * (Real.sqrt 5 / φ ^ n) := by
      field_simp [ne_of_gt hphi_n_pos, sqrt5_ne_zero]
    rw [heq_u, abs_mul, abs_of_pos (div_pos sqrt5_pos hphi_n_pos)]
    have hnum : (3 : ℝ) * (32 * (n : ℝ) + 34) ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) / 50) := by linarith
    calc |(2 : ℝ) ^ L - φ ^ n / Real.sqrt 5| * (Real.sqrt 5 / φ ^ n)
        ≤ (32 * (n : ℝ) + 34) * (3 / Real.exp ((47 / 100 : ℝ) * (n : ℝ))) := by
          gcongr
          linarith [sqrt5_lt_three]
      _ = (3 * (32 * (n : ℝ) + 34)) / Real.exp ((47 / 100 : ℝ) * (n : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * Real.exp ((n : ℝ) / 50)) / Real.exp ((47 / 100 : ℝ) * (n : ℝ)) := by
          gcongr
      _ = (1 / 2 : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) := by
          rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  have hu_half : |(2 : ℝ) ^ L * Real.sqrt 5 / φ ^ n - 1| ≤ 1 / 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have : Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hlog := abs_log_one_add_le hu_half
  have h1u : 1 + ((2 : ℝ) ^ L * Real.sqrt 5 / φ ^ n - 1) = (2 : ℝ) ^ L * Real.sqrt 5 / φ ^ n := by ring
  rw [h1u] at hlog
  have hlog_eq : Real.log ((2 : ℝ) ^ L * Real.sqrt 5 / φ ^ n) =
      -((n : ℝ) * Real.log φ - (L : ℝ) * Real.log 2 - Real.log (Real.sqrt 5)) := by
    rw [Real.log_div (by positivity) (ne_of_gt (pow_pos phi_pos n)),
        Real.log_mul (by positivity) sqrt5_ne_zero, Real.log_pow, Real.log_pow]
    ring
  rw [hlog_eq, abs_neg] at hlog
  -- Also prove L ≤ n
  have hL_le : L ≤ n := by
    have h2L_lt : (2 : ℝ) ^ L < (2 : ℝ) ^ n := by
      have h2L_eq : (2 : ℝ) ^ L ≤ φ ^ n + 32 * (n : ℝ) + 34 := by
        have := (abs_le.mp hdiff).2
        have h1 : φ ^ n / Real.sqrt 5 ≤ φ ^ n := div_le_self (le_of_lt (pow_pos phi_pos n)) (by linarith [sqrt5_gt_two])
        linarith
      have hphi_lt : φ < 17 / 10 := by
        unfold φ
        have : Real.sqrt 5 < 24 / 10 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24 / 10)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have hpow1 : φ ^ n ≤ (17 / 10 : ℝ) ^ n := pow_le_pow_left₀ (le_of_lt phi_pos) (le_of_lt hphi_lt) n
      have hratio : (17 / 10 : ℝ) ^ n + 32 * (n : ℝ) + 34 < (2 : ℝ) ^ n := by
        have h2n_ge : (2 : ℝ) ^ n ≥ (17 / 10 : ℝ) ^ n * (20 / 17 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        have h2017 : (20 / 17 : ℝ) ^ n ≥ 2 := by
          have : (1 : ℝ) + (n : ℝ) * (3 / 17 : ℝ) ≤ (1 + 3 / 17 : ℝ) ^ n :=
            one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 3 / 17) n
          have hnR : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hrew : (20 / 17 : ℝ) = 1 + 3 / 17 := by norm_num
          rw [hrew]; linarith
        have h17n : (17 / 10 : ℝ) ^ n > 32 * (n : ℝ) + 34 := by
          have hsq : (2 : ℝ) ≤ (17 / 10 : ℝ) ^ 2 := by norm_num
          have h17_ge : (2 : ℝ) ^ (n / 2) ≤ (17 / 10 : ℝ) ^ n := by
            calc (2 : ℝ) ^ (n / 2) ≤ ((17 / 10 : ℝ) ^ 2) ^ (n / 2) := pow_le_pow_left₀ (by norm_num) hsq _
              _ = (17 / 10 : ℝ) ^ (2 * (n / 2)) := by rw [← pow_mul]
              _ ≤ (17 / 10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
          have h2_half : 32 * (n : ℝ) + 34 < (2 : ℝ) ^ (n / 2) := by
            have hpoly : ∀ m ≥ 12, 64 * m + 68 < 2 ^ m := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => norm_num
              | succ m hm ihm => rw [pow_succ]; omega
            have hnat := hpoly (n / 2) (by omega)
            have hreal : (64 * (n / 2 : ℕ) + 68 : ℝ) < (2 : ℝ) ^ (n / 2) := by exact_mod_cast hnat
            have hn2 : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
            linarith
          linarith
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 17 / 10) n]
      linarith
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) (le_of_lt hc)
    linarith
  exact ⟨L, hL_le, by linarith⟩

/-! ### Section 2: Arithmetic in ℤ[φ], Liouville lower bound, and multiplicative independence -/

private abbrev ZPhi := ℤ × ℤ

private noncomputable def ZPhi.val (z : ZPhi) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * φ
private noncomputable def ZPhi.conj (z : ZPhi) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * ψ

private def ZPhi.zadd (a b : ZPhi) : ZPhi := (a.1 + b.1, a.2 + b.2)
private def ZPhi.zsmul (c : ℤ) (a : ZPhi) : ZPhi := (c * a.1, c * a.2)
private def ZPhi.zmul (a b : ZPhi) : ZPhi :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1 + a.2 * b.2)
private def ZPhi.zone : ZPhi := (1, 0)

private def ZPhi.zpow (a : ZPhi) : ℕ → ZPhi
  | 0 => ZPhi.zone
  | k + 1 => ZPhi.zmul (ZPhi.zpow a k) a

private lemma ZPhi.val_zadd (a b : ZPhi) : (a.zadd b).val = a.val + b.val := by
  simp [ZPhi.val, ZPhi.zadd]; ring

private lemma ZPhi.conj_zadd (a b : ZPhi) : (a.zadd b).conj = a.conj + b.conj := by
  simp [ZPhi.conj, ZPhi.zadd]; ring

private lemma ZPhi.val_zsmul (c : ℤ) (a : ZPhi) : (ZPhi.zsmul c a).val = (c : ℝ) * a.val := by
  simp [ZPhi.val, ZPhi.zsmul]; ring

private lemma ZPhi.conj_zsmul (c : ℤ) (a : ZPhi) : (ZPhi.zsmul c a).conj = (c : ℝ) * a.conj := by
  simp [ZPhi.conj, ZPhi.zsmul]; ring

private lemma ZPhi.val_zmul (a b : ZPhi) : (a.zmul b).val = a.val * b.val := by
  simp only [ZPhi.val, ZPhi.zmul, Int.cast_add, Int.cast_mul]
  calc (a.1 : ℝ) * b.1 + a.2 * b.2 + (a.1 * b.2 + a.2 * b.1 + a.2 * b.2) * φ
      = a.1 * b.1 + (a.1 * b.2 + a.2 * b.1) * φ + a.2 * b.2 * (φ + 1) := by ring
    _ = a.1 * b.1 + (a.1 * b.2 + a.2 * b.1) * φ + a.2 * b.2 * φ ^ 2 := by rw [phi_sq]
    _ = (a.1 + a.2 * φ) * (b.1 + b.2 * φ) := by ring

private lemma ZPhi.conj_zmul (a b : ZPhi) : (a.zmul b).conj = a.conj * b.conj := by
  simp only [ZPhi.conj, ZPhi.zmul, Int.cast_add, Int.cast_mul]
  calc (a.1 : ℝ) * b.1 + a.2 * b.2 + (a.1 * b.2 + a.2 * b.1 + a.2 * b.2) * ψ
      = a.1 * b.1 + (a.1 * b.2 + a.2 * b.1) * ψ + a.2 * b.2 * (ψ + 1) := by ring
    _ = a.1 * b.1 + (a.1 * b.2 + a.2 * b.1) * ψ + a.2 * b.2 * ψ ^ 2 := by rw [psi_sq]
    _ = (a.1 + a.2 * ψ) * (b.1 + b.2 * ψ) := by ring

private lemma ZPhi.val_zpow (a : ZPhi) (k : ℕ) : (a.zpow k).val = a.val ^ k := by
  induction k with
  | zero => simp [ZPhi.zpow, ZPhi.zone, ZPhi.val]
  | succ k ih => rw [ZPhi.zpow, ZPhi.val_zmul, ih, pow_succ]

private lemma ZPhi.conj_zpow (a : ZPhi) (k : ℕ) : (a.zpow k).conj = a.conj ^ k := by
  induction k with
  | zero => simp [ZPhi.zpow, ZPhi.zone, ZPhi.conj]
  | succ k ih => rw [ZPhi.zpow, ZPhi.conj_zmul, ih, pow_succ]

private lemma ZPhi.val_mul_conj (z : ZPhi) :
    z.val * z.conj = ((z.1 ^ 2 + z.1 * z.2 - z.2 ^ 2 : ℤ) : ℝ) := by
  simp only [ZPhi.val, ZPhi.conj, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow]
  calc ((z.1 : ℝ) + z.2 * φ) * (z.1 + z.2 * ψ)
      = z.1 ^ 2 + z.1 * z.2 * (φ + ψ) + z.2 ^ 2 * (φ * ψ) := by ring
    _ = z.1 ^ 2 + z.1 * z.2 * 1 + z.2 ^ 2 * (-1) := by rw [phi_add_psi, phi_mul_psi]
    _ = z.1 ^ 2 + z.1 * z.2 - z.2 ^ 2 := by ring

private lemma int_sq_ne_five_mul_sq (x y : ℤ) (h : x ^ 2 = 5 * y ^ 2) : x = 0 ∧ y = 0 := by
  have hnat : x.natAbs ^ 2 = 5 * y.natAbs ^ 2 := by
    have h1 : ((x.natAbs : ℤ) ^ 2) = 5 * ((y.natAbs : ℤ) ^ 2) := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact h
    exact_mod_cast h1
  have hy0 : y.natAbs = 0 := by
    by_contra hyne
    have hxne : x.natAbs ≠ 0 := by intro hx0; rw [hx0] at hnat; simp [hyne] at hnat
    have hprime : Nat.Prime 5 := by norm_num
    have : Fact (Nat.Prime 5) := ⟨hprime⟩
    have hv := congrArg (padicValNat 5) hnat
    rw [pow_two, pow_two, padicValNat.mul hxne hxne,
        padicValNat.mul (by norm_num) (mul_ne_zero hyne hyne),
        padicValNat.self (by norm_num), padicValNat.mul hyne hyne] at hv
    omega
  have hx0 : x.natAbs = 0 := by rw [hy0] at hnat; nlinarith
  exact ⟨Int.natAbs_eq_zero.mp hx0, Int.natAbs_eq_zero.mp hy0⟩

private lemma ZPhi.norm_ne_zero_of_val_ne_zero {z : ZPhi} (hz : z.val ≠ 0) :
    z.1 ^ 2 + z.1 * z.2 - z.2 ^ 2 ≠ 0 := by
  intro h0
  have hsq : (2 * z.1 + z.2) ^ 2 = 5 * z.2 ^ 2 := by linarith
  obtain ⟨h1, h2⟩ := int_sq_ne_five_mul_sq (2 * z.1 + z.2) z.2 hsq
  have hz1 : z.1 = 0 := by omega
  apply hz
  simp [ZPhi.val, hz1, h2]

private lemma ZPhi.liouville {z : ZPhi} (hz : z.val ≠ 0) :
    1 ≤ |z.val| * |z.conj| := by
  rw [← abs_mul, ZPhi.val_mul_conj]
  have hne := ZPhi.norm_ne_zero_of_val_ne_zero hz
  have h1 : (1 : ℤ) ≤ |z.1 ^ 2 + z.1 * z.2 - z.2 ^ 2| := Int.one_le_abs hne
  exact_mod_cast h1

private lemma ZPhi.eq_of_val_eq {a b : ZPhi} (h : a.val = b.val) : a = b := by
  let d : ZPhi := (a.1 - b.1, a.2 - b.2)
  have hsub : d.val = 0 := by
    dsimp only [d, ZPhi.val] at h ⊢
    push_cast
    linarith
  by_contra hne
  have hnz : d.1 ^ 2 + d.1 * d.2 - d.2 ^ 2 = 0 := by
    have := ZPhi.val_mul_conj d
    rw [hsub, zero_mul] at this
    exact_mod_cast this.symm
  have hsq : (2 * d.1 + d.2) ^ 2 = 5 * d.2 ^ 2 := by linarith
  obtain ⟨h1, h2⟩ := int_sq_ne_five_mul_sq _ _ hsq
  apply hne
  ext <;> dsimp only [d] at h1 h2 <;> omega

private def zPhiGen : ZPhi := (0, 1)
private def zTwoGen : ZPhi := (2, 0)
private def zSqrt5Gen : ZPhi := (-1, 2)

private lemma zPhiGen_val : zPhiGen.val = φ := by simp [zPhiGen, ZPhi.val]
private lemma zPhiGen_conj : zPhiGen.conj = ψ := by simp [zPhiGen, ZPhi.conj]
private lemma zTwoGen_val : zTwoGen.val = 2 := by simp [zTwoGen, ZPhi.val]
private lemma zTwoGen_conj : zTwoGen.conj = 2 := by simp [zTwoGen, ZPhi.conj]
private lemma zSqrt5Gen_val : zSqrt5Gen.val = Real.sqrt 5 := by
  simp [zSqrt5Gen, ZPhi.val, φ]; ring
private lemma zSqrt5Gen_conj : zSqrt5Gen.conj = -Real.sqrt 5 := by
  simp [zSqrt5Gen, ZPhi.conj, ψ]; ring

private def zMonomial (a b c : ℕ) : ZPhi :=
  ((zPhiGen.zpow a).zmul (zTwoGen.zpow b)).zmul (zSqrt5Gen.zpow c)

private lemma zMonomial_val (a b c : ℕ) :
    (zMonomial a b c).val = φ ^ a * (2 : ℝ) ^ b * Real.sqrt 5 ^ c := by
  simp [zMonomial, ZPhi.val_zmul, ZPhi.val_zpow, zPhiGen_val, zTwoGen_val, zSqrt5Gen_val]

private lemma zMonomial_conj (a b c : ℕ) :
    (zMonomial a b c).conj = ψ ^ a * (2 : ℝ) ^ b * (-Real.sqrt 5) ^ c := by
  simp [zMonomial, ZPhi.conj_zmul, ZPhi.conj_zpow, zPhiGen_conj, zTwoGen_conj, zSqrt5Gen_conj]

private lemma zMonomial_injective :
    Function.Injective (fun t : ℕ × ℕ × ℕ => φ ^ t.1 * (2 : ℝ) ^ t.2.1 * Real.sqrt 5 ^ t.2.2) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have hz : zMonomial a b c = zMonomial a' b' c' := by
    apply ZPhi.eq_of_val_eq
    rw [zMonomial_val, zMonomial_val]; exact h
  have hconj : (zMonomial a b c).conj = (zMonomial a' b' c').conj := congrArg ZPhi.conj hz
  have hnorm : |(zMonomial a b c).val * (zMonomial a b c).conj| =
      |(zMonomial a' b' c').val * (zMonomial a' b' c').conj| := by rw [hz]
  rw [zMonomial_val, zMonomial_conj, zMonomial_val, zMonomial_conj] at hnorm
  have hcalc : ∀ x y z : ℕ,
      |φ ^ x * (2 : ℝ) ^ y * Real.sqrt 5 ^ z * (ψ ^ x * (2 : ℝ) ^ y * (-Real.sqrt 5) ^ z)| =
        ((2 ^ (2 * y) * 5 ^ z : ℕ) : ℝ) := by
    intro x y z
    have h1 : φ ^ x * (2 : ℝ) ^ y * Real.sqrt 5 ^ z * (ψ ^ x * (2 : ℝ) ^ y * (-Real.sqrt 5) ^ z) =
        (φ * ψ) ^ x * (2 : ℝ) ^ (2 * y) * (-(Real.sqrt 5 ^ 2)) ^ z := by
      have : Real.sqrt 5 ^ z * (-Real.sqrt 5) ^ z = (-(Real.sqrt 5 ^ 2)) ^ z := by
        rw [← mul_pow]; congr 1; ring
      calc φ ^ x * (2 : ℝ) ^ y * Real.sqrt 5 ^ z * (ψ ^ x * (2 : ℝ) ^ y * (-Real.sqrt 5) ^ z)
          = (φ ^ x * ψ ^ x) * ((2 : ℝ) ^ y * (2 : ℝ) ^ y) * (Real.sqrt 5 ^ z * (-Real.sqrt 5) ^ z) := by ring
        _ = (φ * ψ) ^ x * (2 : ℝ) ^ (2 * y) * (-(Real.sqrt 5 ^ 2)) ^ z := by
            rw [← mul_pow, ← pow_add, two_mul, this]
    rw [h1, phi_mul_psi, sqrt5_sq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    push_cast; ring
  rw [hcalc, hcalc] at hnorm
  have hnat : 2 ^ (2 * b) * 5 ^ c = 2 ^ (2 * b') * 5 ^ c' := by exact_mod_cast hnorm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 := congrArg (padicValNat 2) hnat
  rw [padicValNat.mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      padicValNat.mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      padicValNat.prime_pow, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by intro hd; have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd; norm_num at this),
      padicValNat.eq_zero_of_not_dvd (by intro hd; have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd; norm_num at this)] at h2
  have hb : b = b' := by omega
  subst hb
  have hc_pow : 5 ^ c = 5 ^ c' := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) _) hnat
  have hc : c = c' := Nat.pow_right_injective (by norm_num) hc_pow
  subst hc
  have ha_pow : φ ^ a = φ ^ a' := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ b * Real.sqrt 5 ^ c := by positivity
    nlinarith [h]
  have ha : a = a' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_pow_right₀ phi_gt_one hlt) ha_pow
    · exact ne_of_gt (pow_lt_pow_right₀ phi_gt_one hgt) ha_pow
  simp [ha]

private lemma zMonomial_coords_bound (a b c D h : ℕ) (ha : a ≤ D * h) (hb : b ≤ D * h) (hc : c ≤ D * h) :
    |(zMonomial a b c).1| ≤ 5 * 8 ^ (D * h) ∧ |(zMonomial a b c).2| ≤ 2 * 8 ^ (D * h) := by
  set z := zMonomial a b c
  have hphi0 : 0 < φ := phi_pos
  have hsqrt50 : 0 < Real.sqrt 5 := sqrt5_pos
  have hval_le : |z.val| ≤ (8 : ℝ) ^ (D * h) := by
    rw [zMonomial_val, abs_of_pos (by positivity)]
    have hbase : φ * 2 * Real.sqrt 5 ≤ 8 := by
      have h5 : Real.sqrt 5 ≤ 23 / 10 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hp : φ ≤ 17 / 10 := by unfold φ; linarith
      nlinarith
    have hpa : φ ^ a ≤ φ ^ (D * h) := pow_le_pow_right₀ (le_of_lt phi_gt_one) ha
    have hpb : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (D * h) := pow_le_pow_right₀ (by norm_num) hb
    have hpc : Real.sqrt 5 ^ c ≤ Real.sqrt 5 ^ (D * h) :=
      pow_le_pow_right₀ (by linarith [sqrt5_gt_two]) hc
    calc φ ^ a * (2 : ℝ) ^ b * Real.sqrt 5 ^ c
        ≤ φ ^ (D * h) * (2 : ℝ) ^ (D * h) * Real.sqrt 5 ^ (D * h) := by gcongr
      _ = (φ * 2 * Real.sqrt 5) ^ (D * h) := by rw [mul_pow, mul_pow]
      _ ≤ (8 : ℝ) ^ (D * h) := pow_le_pow_left₀ (by positivity) hbase _
  have hconj_le : |z.conj| ≤ (8 : ℝ) ^ (D * h) := by
    rw [zMonomial_conj, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg, abs_of_pos sqrt5_pos]
    have h1 : |ψ| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg _) (le_of_lt abs_psi_lt_one)
    have hbase : (2 : ℝ) * Real.sqrt 5 ≤ 8 := by linarith [sqrt5_lt_three]
    have hpb : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (D * h) := pow_le_pow_right₀ (by norm_num) hb
    have hpc : Real.sqrt 5 ^ c ≤ Real.sqrt 5 ^ (D * h) :=
      pow_le_pow_right₀ (by linarith [sqrt5_gt_two]) hc
    calc |ψ| ^ a * (2 : ℝ) ^ b * Real.sqrt 5 ^ c
        ≤ 1 * (2 : ℝ) ^ (D * h) * Real.sqrt 5 ^ (D * h) := by gcongr
      _ = (2 * Real.sqrt 5) ^ (D * h) := by rw [one_mul, mul_pow]
      _ ≤ (8 : ℝ) ^ (D * h) := pow_le_pow_left₀ (by positivity) hbase _
  have hz2R : |(z.2 : ℝ)| ≤ 2 * (8 : ℝ) ^ (D * h) := by
    have hdiff : z.val - z.conj = (z.2 : ℝ) * Real.sqrt 5 := by
      simp only [ZPhi.val, ZPhi.conj]
      calc (z.1 : ℝ) + z.2 * φ - (z.1 + z.2 * ψ) = z.2 * (φ - ψ) := by ring
        _ = z.2 * Real.sqrt 5 := by rw [phi_sub_psi]
    have habs : |(z.2 : ℝ)| * Real.sqrt 5 ≤ 2 * (8 : ℝ) ^ (D * h) := by
      rw [← abs_of_pos sqrt5_pos, ← abs_mul, ← hdiff]
      calc |z.val - z.conj| ≤ |z.val| + |z.conj| := abs_sub _ _
        _ ≤ (8 : ℝ) ^ (D * h) + (8 : ℝ) ^ (D * h) := add_le_add hval_le hconj_le
        _ = 2 * (8 : ℝ) ^ (D * h) := by ring
    have h2 : (1 : ℝ) ≤ Real.sqrt 5 := by linarith [sqrt5_gt_two]
    nlinarith [abs_nonneg (z.2 : ℝ)]
  have hz1R : |(z.1 : ℝ)| ≤ 5 * (8 : ℝ) ^ (D * h) := by
    have hsum : (z.1 : ℝ) = z.val - (z.2 : ℝ) * φ := by simp [ZPhi.val]
    rw [hsum]
    have hphi2 : φ ≤ 2 := le_of_lt phi_lt_two
    calc |z.val - (z.2 : ℝ) * φ| ≤ |z.val| + |(z.2 : ℝ) * φ| := abs_sub _ _
      _ = |z.val| + |(z.2 : ℝ)| * φ := by rw [abs_mul, abs_of_pos phi_pos]
      _ ≤ (8 : ℝ) ^ (D * h) + (2 * (8 : ℝ) ^ (D * h)) * 2 := by gcongr
      _ = 5 * (8 : ℝ) ^ (D * h) := by ring
  constructor
  · exact_mod_cast hz1R
  · exact_mod_cast hz2R

/-! ### Section 3: Siegel's Lemma (Pigeonhole Principle) -/

private lemma siegel_lemma {V E : ℕ} (hV : 1 ≤ V) (hVE : 2 * E ≤ V)
    (A : Fin E → Fin V → ℤ) (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ B) :
    ∃ p : Fin V → ℤ, (∃ j, p j ≠ 0) ∧ (∀ j, |p j| ≤ 3 * V * B) ∧
      ∀ i, ∑ j, A i j * p j = 0 := by
  by_cases hE : E = 0
  · subst hE
    refine ⟨fun _ => 1, ⟨⟨0, hV⟩, by norm_num⟩, ?_, fun i => Fin.elim0 i⟩
    intro j
    have : (1 : ℤ) ≤ 3 * (V : ℤ) * (B : ℤ) := by nlinarith
    simpa using this
  · set K : ℕ := 3 * V * B
    have hsum_bound : ∀ (x : Fin V → Fin (K + 1)) (i : Fin E),
        -(V * B * K : ℤ) ≤ ∑ j : Fin V, A i j * (x j : ℤ) ∧
        ∑ j : Fin V, A i j * (x j : ℤ) ≤ (V * B * K : ℤ) := by
      intro x i
      rw [← abs_le]
      calc |∑ j : Fin V, A i j * (x j : ℤ)|
          ≤ ∑ j : Fin V, |A i j * (x j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin V, ((B : ℤ) * (K : ℤ)) := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            have hxj : (x j : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (x j).isLt
            exact mul_le_mul (hA i j) hxj (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        _ = (V : ℤ) * (B : ℤ) * (K : ℤ) := by simp [mul_assoc]
    let f : (Fin V → Fin (K + 1)) → (Fin E → Fin (2 * V * B * K + 1)) := fun x i =>
      ⟨(∑ j : Fin V, A i j * (x j : ℤ) + (V * B * K : ℤ)).toNat, by
        have hb := hsum_bound x i
        have hnonneg : 0 ≤ ∑ j : Fin V, A i j * (x j : ℤ) + (V * B * K : ℤ) := by linarith
        have hle : ∑ j : Fin V, A i j * (x j : ℤ) + (V * B * K : ℤ) ≤ (2 * V * B * K : ℤ) := by linarith
        have hnat : (∑ j : Fin V, A i j * (x j : ℤ) + (V * B * K : ℤ)).toNat ≤ 2 * V * B * K :=
          Int.toNat_le.mpr (by push_cast; linarith)
        omega⟩
    have hcard : Fintype.card (Fin E → Fin (2 * V * B * K + 1)) < Fintype.card (Fin V → Fin (K + 1)) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      have hbase : 2 * V * B * K + 1 < (K + 1) ^ 2 := by
        dsimp only [K]
        have hVB : 1 ≤ V * B := Nat.mul_pos hV hB
        nlinarith
      calc (2 * V * B * K + 1) ^ E
          < ((K + 1) ^ 2) ^ E := Nat.pow_lt_pow_left hbase hE
        _ = (K + 1) ^ (2 * E) := by rw [← pow_mul]
        _ ≤ (K + 1) ^ V := Nat.pow_le_pow_right (by omega) hVE
    obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    refine ⟨fun j => (x j : ℤ) - (y j : ℤ), ?_, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      apply hxy
      funext j
      have hj := hall j
      exact Fin.ext (by omega)
    · intro j
      have hx : (x j : ℤ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ (x j).isLt
      have hy : (y j : ℤ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ (y j).isLt
      have hx0 : (0 : ℤ) ≤ x j := Int.natCast_nonneg _
      have hy0 : (0 : ℤ) ≤ y j := Int.natCast_nonneg _
      rw [abs_le]
      dsimp only [K] at hx hy ⊢
      push_cast at hx hy ⊢
      constructor <;> linarith
    · intro i
      have hfi : (f x i).val = (f y i).val := congrArg Fin.val (congrFun hfxy i)
      dsimp only [f] at hfi
      have hbx := hsum_bound x i
      have hby := hsum_bound y i
      have heq_sum : ∑ j : Fin V, A i j * (x j : ℤ) = ∑ j : Fin V, A i j * (y j : ℤ) := by omega
      calc ∑ j : Fin V, A i j * ((x j : ℤ) - (y j : ℤ))
          = (∑ j : Fin V, A i j * (x j : ℤ)) - ∑ j : Fin V, A i j * (y j : ℤ) := by
            simp only [mul_sub, Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr heq_sum

/-! ### Section 5: Vandermonde Contradiction -/

private lemma vandermonde_contradiction (D : ℕ)
    (p : Fin (D + 1) × Fin (D + 1) × Fin (D + 1) → ℤ)
    (h_ne : ∃ idx, p idx ≠ 0)
    (h_vanish : ∀ h : ℕ, 1 ≤ h → h ≤ (D + 1) ^ 3 →
      ∑ idx : Fin (D + 1) × Fin (D + 1) × Fin (D + 1),
        (p idx : ℝ) * (φ ^ (idx.1 : ℕ) * (2 : ℝ) ^ (idx.2.1 : ℕ) * Real.sqrt 5 ^ (idx.2.2 : ℕ)) ^ h = 0) :
    False := by
  let N := (D + 1) ^ 3
  have hcard : Fintype.card (Fin (D + 1) × Fin (D + 1) × Fin (D + 1)) = N := by
    simp [N]; ring
  let e : Fin N ≃ Fin (D + 1) × Fin (D + 1) × Fin (D + 1) := (Fintype.equivFinOfCardEq hcard).symm
  let r : Fin N → ℝ := fun j =>
    φ ^ ((e j).1 : ℕ) * (2 : ℝ) ^ ((e j).2.1 : ℕ) * Real.sqrt 5 ^ ((e j).2.2 : ℕ)
  let v : Fin N → ℝ := fun j => (p (e j) : ℝ) * r j
  have hr_inj : Function.Injective r := by
    intro j₁ j₂ h
    have hinj : (((e j₁).1 : ℕ), ((e j₁).2.1 : ℕ), ((e j₁).2.2 : ℕ)) =
        (((e j₂).1 : ℕ), ((e j₂).2.1 : ℕ), ((e j₂).2.2 : ℕ)) :=
      zMonomial_injective h
    apply e.injective
    rcases Prod.mk.inj hinj with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
  have hfv : ∀ i : Fin N, ∑ j : Fin N, v j * r j ^ (i : ℕ) = 0 := by
    intro i
    have h1 := h_vanish (i.val + 1) (by omega) (by omega)
    rw [← e.sum_comp] at h1
    convert h1 using 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [v, r]
    rw [pow_succ']
    ring
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hr_inj hfv
  obtain ⟨idx, hidx⟩ := h_ne
  have hj := congrFun hv0 (e.symm idx)
  simp only [v, Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero] at hj
  rcases hj with hp0 | hr0
  · exact hidx (by exact_mod_cast hp0)
  · have hrpos : 0 < r (e.symm idx) := by
      dsimp only [r]
      have : 0 < φ := phi_pos
      have : 0 < Real.sqrt 5 := sqrt5_pos
      positivity
    linarith

/-! ### Section 4: Generalized Rolle's Theorem and Real Hermite Interpolation -/

private lemma iteratedDeriv_poly_eval (n : ℕ) (p : Polynomial ℝ) (x : ℝ) :
    iteratedDeriv n (fun t => p.eval t) x = (Polynomial.derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun t => p.eval t) = fun t => p.derivative.eval t := by
      ext t; exact Polynomial.deriv (p := p)
    rw [hd]
    exact ih p.derivative

private lemma differentiable_iteratedDeriv_poly_eval (p : Polynomial ℝ) (r : ℕ) :
    Differentiable ℝ (iteratedDeriv r (fun t => p.eval t)) := by
  have heq : iteratedDeriv r (fun t => p.eval t) = fun t => (Polynomial.derivative^[r] p).eval t :=
    funext (iteratedDeriv_poly_eval r p)
  rw [heq]
  exact (Polynomial.derivative^[r] p).differentiable

private lemma iteratedDeriv_sub_of_diff {f g : ℝ → ℝ}
    (hf : ∀ r, Differentiable ℝ (iteratedDeriv r f))
    (hg : ∀ r, Differentiable ℝ (iteratedDeriv r g)) :
    ∀ r x, iteratedDeriv r (fun t => f t - g t) x = iteratedDeriv r f x - iteratedDeriv r g x := by
  intro r
  induction r with
  | zero => intro x; simp
  | succ r ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun t => f t - g t) = fun t => iteratedDeriv r f t - iteratedDeriv r g t :=
      funext ih
    rw [hfun]
    exact deriv_sub (hf r x) (hg r x)

private lemma iteratedDeriv_const_mul_of_diff (c : ℝ) {f : ℝ → ℝ}
    (hf : ∀ r, Differentiable ℝ (iteratedDeriv r f)) :
    ∀ r x, iteratedDeriv r (fun t => c * f t) x = c * iteratedDeriv r f x := by
  intro r
  induction r with
  | zero => intro x; simp
  | succ r ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun t => c * f t) = fun t => c * iteratedDeriv r f t :=
      funext ih
    rw [hfun]
    exact deriv_const_mul c (hf r x)

private lemma poly_iteratedDeriv_eq_zero_of_natDegree_lt :
    ∀ (n : ℕ) (p : Polynomial ℝ), p.natDegree < n → Polynomial.derivative^[n] p = 0 := by
  intro n
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply]
    by_cases hp0 : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C]
      clear ih hp hp0 p
      induction n with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, Polynomial.derivative_zero]
    · apply ih
      have := Polynomial.natDegree_derivative_lt hp0
      omega

private lemma poly_iteratedDeriv_monic :
    ∀ (n : ℕ) (p : Polynomial ℝ), p.Monic → p.natDegree = n →
      Polynomial.derivative^[n] p = Polynomial.C (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro p hm hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    have hlc : p.coeff 0 = 1 := by
      have := hm.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at this
    simp [hlc]
  | succ n ih =>
    intro p hm hd
    rw [Function.iterate_succ_apply]
    have hdeg_pos : 0 < p.natDegree := by omega
    have hlc : p.coeff (n + 1) = 1 := by
      have := hm.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at this
    have hdeg_deriv : p.derivative.natDegree = n := by
      have h1 : (p.derivative.coeff n) = ((n + 1 : ℕ) : ℝ) := by
        rw [Polynomial.coeff_derivative, hlc, one_mul]; push_cast; ring
      have hne : p.derivative.coeff n ≠ 0 := by rw [h1]; positivity
      have hle : p.derivative.natDegree ≤ n := by
        have := Polynomial.natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
        omega
      have hge : n ≤ p.derivative.natDegree := Polynomial.le_natDegree_of_ne_zero hne
      omega
    have hlc_deriv : p.derivative.leadingCoeff = ((n + 1 : ℕ) : ℝ) := by
      rw [Polynomial.leadingCoeff, hdeg_deriv, Polynomial.coeff_derivative, hlc, one_mul]
      push_cast; ring
    let c : ℝ := ((n + 1 : ℕ) : ℝ)
    have hc_ne : c ≠ 0 := by positivity
    let q : Polynomial ℝ := Polynomial.C c⁻¹ * p.derivative
    have hq_monic : q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_deriv]
      exact inv_mul_cancel₀ hc_ne
    have hq_deg : q.natDegree = n := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hc_ne), hdeg_deriv]
    have hp_eq : p.derivative = Polynomial.C c * q := by
      dsimp only [q]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
    have hlin : ∀ (k : ℕ) (a : ℝ) (r : Polynomial ℝ),
        Polynomial.derivative^[k] (Polynomial.C a * r) = Polynomial.C a * Polynomial.derivative^[k] r := by
      intro k a r
      induction k generalizing r with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            Polynomial.derivative_C_mul, ihk]
    rw [hp_eq, hlin, ih q hq_monic hq_deg, ← Polynomial.C_mul, Nat.factorial_succ]
    congr 1; push_cast [c]; ring

private lemma poly_iteratedDeriv_dvd_pow_sub (a : ℝ) :
    ∀ (r M : ℕ) (p : Polynomial ℝ),
      (Polynomial.X - Polynomial.C a) ^ M ∣ p →
      (Polynomial.X - Polynomial.C a) ^ (M - r) ∣ Polynomial.derivative^[r] p := by
  intro r
  induction r with
  | zero => intro M p hp; simpa using hp
  | succ r ih =>
    intro M p hp
    rw [Function.iterate_succ_apply']
    have h1 := ih M p hp
    rcases h1 with ⟨s, hs⟩
    by_cases hMr : M ≤ r
    · simp [Nat.sub_eq_zero_of_le (by omega : M ≤ r + 1)]
    · have hk : M - r = (M - (r + 1)) + 1 := by omega
      rw [hs, hk, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      refine dvd_add ?_ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
      · rw [pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma poly_iteratedDeriv_eval_eq_zero_of_dvd (a : ℝ) (M r : ℕ) (hr : r < M)
    (p : Polynomial ℝ) (hdvd : (Polynomial.X - Polynomial.C a) ^ M ∣ p) :
    (Polynomial.derivative^[r] p).eval a = 0 := by
  have h1 := poly_iteratedDeriv_dvd_pow_sub a r M p hdvd
  rcases h1 with ⟨s, hs⟩
  have hk : M - r = (M - r - 1) + 1 := by omega
  rw [hs, hk, pow_succ, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul]

private lemma poly_iteratedDeriv_add (n : ℕ) (p q : Polynomial ℝ) :
    Polynomial.derivative^[n] (p + q) = Polynomial.derivative^[n] p + Polynomial.derivative^[n] q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
                     Polynomial.derivative_add, ih]

private lemma poly_iteratedDeriv_sub (n : ℕ) (p q : Polynomial ℝ) :
    Polynomial.derivative^[n] (p - q) = Polynomial.derivative^[n] p - Polynomial.derivative^[n] q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
                     Polynomial.derivative_sub, ih]

private lemma poly_iteratedDeriv_C_mul (n : ℕ) (c : ℝ) (p : Polynomial ℝ) :
    Polynomial.derivative^[n] (Polynomial.C c * p) = Polynomial.C c * Polynomial.derivative^[n] p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
                     Polynomial.derivative_C_mul, ih]

private lemma poly_iteratedDeriv_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → Polynomial ℝ) :
    Polynomial.derivative^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[n] (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction n with
    | zero => rfl
    | succ k ihk => rw [Function.iterate_succ_apply', ihk, Polynomial.derivative_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, poly_iteratedDeriv_add, ih]

private lemma poly_iteratedDeriv_taylor (a : ℝ) (M : ℕ) (c : ℕ → ℝ) (r : ℕ) (hr : r < M) :
    (Polynomial.derivative^[r]
      (∑ k ∈ Finset.range M, Polynomial.C (c k / (k.factorial : ℝ)) * (Polynomial.X - Polynomial.C a) ^ k)).eval a =
      c r := by
  rw [poly_iteratedDeriv_sum, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single r]
  · rw [poly_iteratedDeriv_C_mul]
    have hm : ((Polynomial.X - Polynomial.C a) ^ r).Monic :=
      (Polynomial.monic_X_sub_C a).pow r
    have hd : ((Polynomial.X - Polynomial.C a) ^ r).natDegree = r := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [poly_iteratedDeriv_monic r _ hm hd, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
    have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
    exact div_mul_cancel₀ (c r) hfac
  · intro k hk hkr
    rw [poly_iteratedDeriv_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rcases lt_or_gt_of_ne hkr with hlt | hgt
    · have hd : ((Polynomial.X - Polynomial.C a) ^ k).natDegree < r := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; exact hlt
      rw [poly_iteratedDeriv_eq_zero_of_natDegree_lt r _ hd, Polynomial.eval_zero, mul_zero]
    · rw [poly_iteratedDeriv_eval_eq_zero_of_dvd a k r hgt _ (dvd_refl _), mul_zero]
  · intro hr_not; exact absurd (Finset.mem_range.mpr hr) hr_not

private noncomputable def truncPoly (M : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range M, Polynomial.C (p.coeff k) * Polynomial.X ^ k

private lemma truncPoly_coeff (M : ℕ) (p : Polynomial ℝ) (k : ℕ) :
    (truncPoly M p).coeff k = if k < M then p.coeff k else 0 := by
  unfold truncPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < M
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hjk
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk]

private lemma truncPoly_natDegree_lt {M : ℕ} (hM : 1 ≤ M) (p : Polynomial ℝ) :
    (truncPoly M p).natDegree < M := by
  by_cases h0 : truncPoly M p = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · by_contra hge
    push Not at hge
    have hlc : (truncPoly M p).coeff (truncPoly M p).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr h0
    rw [truncPoly_coeff, if_neg (by omega)] at hlc
    exact hlc rfl

private lemma pow_X_dvd_sub_truncPoly (M : ℕ) (p : Polynomial ℝ) :
    Polynomial.X ^ M ∣ p - truncPoly M p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, truncPoly_coeff, if_pos hk, sub_self]

private noncomputable def truncInvLinear (M : ℕ) (d : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range M, Polynomial.C ((-1 : ℝ) ^ k / d ^ (k + 1)) * Polynomial.X ^ k

private lemma truncInvLinear_coeff (M : ℕ) (d : ℝ) (k : ℕ) :
    (truncInvLinear M d).coeff k = if k < M then (-1 : ℝ) ^ k / d ^ (k + 1) else 0 := by
  unfold truncInvLinear
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < M
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hjk; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk]

private lemma pow_X_dvd_linear_mul_truncInvLinear (M : ℕ) (d : ℝ) (hd : d ≠ 0) :
    Polynomial.X ^ M ∣ (Polynomial.C d + Polynomial.X) * truncInvLinear M d - 1 := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, truncInvLinear_coeff, if_pos hk, Polynomial.coeff_one_zero]
    simp [mul_inv_cancel₀ hd]
  | succ k =>
    rw [Polynomial.coeff_X_mul, truncInvLinear_coeff, if_pos hk, truncInvLinear_coeff,
        if_pos (by omega), Polynomial.coeff_one, if_neg (by omega), sub_zero]
    rw [pow_succ (-1 : ℝ), pow_succ d (k + 1)]
    field_simp [hd]
    ring

private noncomputable def truncInvList (M : ℕ) : List ℝ → Polynomial ℝ
  | [] => 1
  | d :: ds => truncPoly M (truncInvList M ds * truncInvLinear M d)

private lemma hockey_stick (L : ℕ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), Nat.choose (L + i) i = Nat.choose (L + 1 + k) k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : L + 1 + (k + 1) = (L + 1 + k) + 1 := by omega
    have h2 : L + (k + 1) = L + 1 + k := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

private lemma truncInvList_props (M : ℕ) (_hM : 1 ≤ M) :
    ∀ ds : List ℝ, (∀ d ∈ ds, 1 ≤ |d|) →
      (Polynomial.X ^ M ∣ (ds.map (fun d => Polynomial.C d + Polynomial.X)).prod * truncInvList M ds - 1) ∧
      (∀ k, |(truncInvList M ds).coeff k| ≤ (Nat.choose (ds.length + k) k : ℝ)) := by
  intro ds
  induction ds with
  | nil =>
    intro _
    refine ⟨by simp [truncInvList], ?_⟩
    intro k
    cases k with
    | zero => simp [truncInvList]
    | succ k => simp [truncInvList, Polynomial.coeff_one]
  | cons d ds ih =>
    intro hds
    have hd1 : 1 ≤ |d| := hds d List.mem_cons_self
    have hd0 : d ≠ 0 := by intro h; rw [h, abs_zero] at hd1; linarith
    have hds' : ∀ x ∈ ds, 1 ≤ |x| := fun x hx => hds x (List.mem_cons_of_mem d hx)
    obtain ⟨hdvd_ds, hcoeff_ds⟩ := ih hds'
    constructor
    · simp only [List.map_cons, List.prod_cons, truncInvList]
      set P := (ds.map (fun x => Polynomial.C x + Polynomial.X)).prod
      set S := truncInvList M ds
      set U := truncInvLinear M d
      have hU := pow_X_dvd_linear_mul_truncInvLinear M d hd0
      have hT := pow_X_dvd_sub_truncPoly M (S * U)
      have hid : (Polynomial.C d + Polynomial.X) * P * truncPoly M (S * U) - 1 =
          -((Polynomial.C d + Polynomial.X) * P) * (S * U - truncPoly M (S * U)) +
          ((Polynomial.C d + Polynomial.X) * U) * (P * S - 1) +
          ((Polynomial.C d + Polynomial.X) * U - 1) := by ring
      rw [hid]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hT _) (dvd_mul_of_dvd_right hdvd_ds _)) hU
    · intro k
      simp only [truncInvList, List.length_cons]
      rw [truncPoly_coeff]
      by_cases hk : k < M
      · rw [if_pos hk, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (truncInvList M ds).coeff i * (truncInvLinear M d).coeff j)]
        calc |∑ i ∈ Finset.range (k + 1), (truncInvList M ds).coeff i * (truncInvLinear M d).coeff (k - i)|
            ≤ ∑ i ∈ Finset.range (k + 1), |(truncInvList M ds).coeff i * (truncInvLinear M d).coeff (k - i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range (k + 1), (Nat.choose (ds.length + i) i : ℝ) := by
              apply Finset.sum_le_sum
              intro i _
              rw [abs_mul]
              have hx2 : |(truncInvLinear M d).coeff (k - i)| ≤ 1 := by
                rw [truncInvLinear_coeff]
                split_ifs
                · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow]
                  exact div_le_one_of_le₀ (one_le_pow₀ hd1) (by positivity)
                · norm_num
              have hx1 := hcoeff_ds i
              have hnonneg : (0 : ℝ) ≤ (Nat.choose (ds.length + i) i : ℝ) := by positivity
              calc |(truncInvList M ds).coeff i| * |(truncInvLinear M d).coeff (k - i)|
                  ≤ (Nat.choose (ds.length + i) i : ℝ) * 1 :=
                    mul_le_mul hx1 hx2 (abs_nonneg _) hnonneg
                _ = (Nat.choose (ds.length + i) i : ℝ) := mul_one _
          _ = (Nat.choose (ds.length + 1 + k) k : ℝ) := by exact_mod_cast hockey_stick ds.length k
      · rw [if_neg hk, abs_zero]; positivity

private lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · calc Nat.choose n k ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private lemma generalized_rolle (a b : ℝ) (_hab : a ≤ b) :
    ∀ (K : ℕ) (g : ℝ → ℝ), (∀ r < K, Continuous (iteratedDeriv r g)) →
      ∀ (s : Finset ℝ) (μ : ℝ → ℕ),
        (∀ x ∈ s, x ∈ Set.Icc a b) →
        (∀ x ∈ s, ∀ r < μ x, iteratedDeriv r g x = 0) →
        K + 1 ≤ ∑ x ∈ s, μ x →
        ∃ ξ ∈ Set.Icc a b, iteratedDeriv K g ξ = 0 := by
  intro K
  induction K with
  | zero =>
    intro g _ s μ hs hvan hsum
    have hne : ∃ x ∈ s, 0 < μ x := by
      by_contra hall
      push Not at hall
      have h0 : ∑ x ∈ s, μ x = 0 := Finset.sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (hall x hx))
      omega
    obtain ⟨x, hxs, hμx⟩ := hne
    exact ⟨x, hs x hxs, hvan x hxs 0 hμx⟩
  | succ K ih =>
    intro g hg s μ hs hvan hsum
    have hg0_cont : Continuous g := by simpa using hg 0 (by omega)
    let s' : Finset ℝ := s.filter (fun x => 0 < μ x)
    have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
    have hs'_sum : ∑ x ∈ s', μ x = ∑ x ∈ s, μ x := by
      apply Finset.sum_subset hs'_sub
      intro x hxs hxnot
      simp only [s', Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hxnot
      exact hxnot hxs
    have hs'_card_pos : 1 ≤ s'.card := by
      by_contra h0
      have hemp : s' = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp, Finset.sum_empty] at hs'_sum
      omega
    let L : List ℝ := s'.sort (· ≤ ·)
    have hL_len : L.length = s'.card := Finset.length_sort (· ≤ ·)
    have hL_mem : ∀ x, x ∈ L ↔ x ∈ s' := fun x => Finset.mem_sort (· ≤ ·)
    have hL_sorted : L.Pairwise (· < ·) := by
      have h1 : L.Pairwise (· ≤ ·) := Finset.pairwise_sort s' (· ≤ ·)
      have h2 : L.Pairwise (· ≠ ·) := Finset.sort_nodup s' (· ≤ ·)
      rw [List.pairwise_iff_getElem] at h1 h2 ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (h1 i j hi hj hij) (h2 i j hi hj hij)
    have hex_y : ∀ i : Fin (L.length - 1),
        ∃ y ∈ Set.Ioo (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)), deriv g y = 0 := by
      intro i
      have hlt : L[i.val]'(by omega) < L[i.val + 1]'(by omega) :=
        (List.pairwise_iff_getElem.mp hL_sorted) i.val (i.val + 1) (by omega) (by omega) (by omega)
      have h0a : g (L[i.val]'(by omega)) = 0 := by
        have hm : L[i.val]'(by omega) ∈ s' := (hL_mem _).mp (List.getElem_mem _)
        have hμ : 0 < μ (L[i.val]'(by omega)) := (Finset.mem_filter.mp hm).2
        simpa using hvan _ (hs'_sub hm) 0 hμ
      have h0b : g (L[i.val + 1]'(by omega)) = 0 := by
        have hm : L[i.val + 1]'(by omega) ∈ s' := (hL_mem _).mp (List.getElem_mem _)
        have hμ : 0 < μ (L[i.val + 1]'(by omega)) := (Finset.mem_filter.mp hm).2
        simpa using hvan _ (hs'_sub hm) 0 hμ
      exact exists_deriv_eq_zero hlt hg0_cont.continuousOn (h0a.trans h0b.symm)
    choose y hy_mem hy_deriv using hex_y
    have hy_inj : Function.Injective y := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : y i < L[i.val + 1]'(by omega) := (hy_mem i).2
        have h2 : L[i.val + 1]'(by omega) ≤ L[j.val]'(by omega) := by
          by_cases heq : i.val + 1 = j.val
          · simp [heq]
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hL_sorted) (i.val + 1) j.val (by omega) (by omega) (by omega))
        have h3 : L[j.val]'(by omega) < y j := (hy_mem j).1
        linarith
      · have h1 : y j < L[j.val + 1]'(by omega) := (hy_mem j).2
        have h2 : L[j.val + 1]'(by omega) ≤ L[i.val]'(by omega) := by
          by_cases heq : j.val + 1 = i.val
          · simp [heq]
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hL_sorted) (j.val + 1) i.val (by omega) (by omega) (by omega))
        have h3 : L[i.val]'(by omega) < y i := (hy_mem i).1
        linarith
    have hy_not_mem : ∀ i : Fin (L.length - 1), y i ∉ s' := by
      intro i hmem
      have hmL : y i ∈ L := (hL_mem _).mpr hmem
      obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hmL
      by_cases hki : k ≤ i.val
      · have hle : L[k]'hk ≤ L[i.val]'(by omega) := by
          by_cases heq : k = i.val
          · simp [heq]
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hL_sorted) k i.val hk (by omega) (by omega))
        linarith [(hy_mem i).1]
      · have hle : L[i.val + 1]'(by omega) ≤ L[k]'hk := by
          by_cases heq : i.val + 1 = k
          · simp [heq]
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hL_sorted) (i.val + 1) k (by omega) hk (by omega))
        linarith [(hy_mem i).2]
    let Y : Finset ℝ := Finset.univ.image y
    have hdisj : Disjoint s' Y := by
      rw [Finset.disjoint_right]
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hy_not_mem i
    let s_new : Finset ℝ := s' ∪ Y
    let μ_new : ℝ → ℕ := fun x => if x ∈ s' then μ x - 1 else 1
    have hdg : ∀ r < K, Continuous (iteratedDeriv r (deriv g)) := by
      intro r hr
      rw [← iteratedDeriv_succ']
      exact hg (r + 1) (by omega)
    have hs_new_mem : ∀ x ∈ s_new, x ∈ Set.Icc a b := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxs' | hxY
      · exact hs x (hs'_sub hxs')
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxY
        have hlo : a ≤ L[i.val]'(by omega) :=
          (hs _ (hs'_sub ((hL_mem _).mp (List.getElem_mem _)))).1
        have hhi : L[i.val + 1]'(by omega) ≤ b :=
          (hs _ (hs'_sub ((hL_mem _).mp (List.getElem_mem _)))).2
        exact ⟨le_of_lt (lt_of_le_of_lt hlo (hy_mem i).1), le_of_lt (lt_of_lt_of_le (hy_mem i).2 hhi)⟩
    have hvan_new : ∀ x ∈ s_new, ∀ r < μ_new x, iteratedDeriv r (deriv g) x = 0 := by
      intro x hx r hr
      by_cases hxs' : x ∈ s'
      · simp only [μ_new, if_pos hxs'] at hr
        rw [← iteratedDeriv_succ']
        have hμpos : 0 < μ x := (Finset.mem_filter.mp hxs').2
        exact hvan x (hs'_sub hxs') (r + 1) (by omega)
      · simp only [μ_new, if_neg hxs'] at hr
        have hr0 : r = 0 := by omega
        subst hr0
        rcases Finset.mem_union.mp hx with hxs'' | hxY
        · exact absurd hxs'' hxs'
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxY
          simpa using hy_deriv i
    have hsum_new : K + 1 ≤ ∑ x ∈ s_new, μ_new x := by
      rw [Finset.sum_union hdisj]
      have h1 : ∑ x ∈ s', μ_new x = ∑ x ∈ s', (μ x - 1) :=
        Finset.sum_congr rfl (fun x hx => if_pos hx)
      have h2 : ∑ x ∈ Y, μ_new x = Y.card := by
        calc ∑ x ∈ Y, μ_new x = ∑ _x ∈ Y, 1 := by
              apply Finset.sum_congr rfl
              intro x hx
              exact if_neg (Finset.disjoint_right.mp hdisj hx)
          _ = Y.card := by simp
      have hYcard : Y.card = s'.card - 1 := by
        rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin, hL_len]
      have hsub_sum : (∑ x ∈ s', (μ x - 1)) + s'.card = ∑ x ∈ s', μ x := by
        calc (∑ x ∈ s', (μ x - 1)) + s'.card
            = ∑ x ∈ s', ((μ x - 1) + 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ x ∈ s', μ x := by
              apply Finset.sum_congr rfl
              intro x hx
              have := (Finset.mem_filter.mp hx).2
              omega
      rw [h1, h2, hYcard]
      omega
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ := ih (deriv g) hdg s_new μ_new hs_new_mem hvan_new hsum_new
    exact ⟨ξ, hξ_mem, by rw [iteratedDeriv_succ']; exact hξ_zero⟩

private lemma hermite_poly_exists
    (H M : ℕ) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (vals : ℕ → ℕ → ℝ) (x₀ R_hi ε : ℝ)
    (hx₀_lo : (1 : ℝ) ≤ x₀) (hx₀_hi : x₀ ≤ R_hi) (hHR : (H : ℝ) ≤ R_hi)
    (hε : 0 ≤ ε) (h_small : ∀ h ∈ Finset.Icc 1 H, ∀ r < M, |vals h r| ≤ ε) :
    ∃ Q : Polynomial ℝ, Q.natDegree < H * M ∧
      (∀ h ∈ Finset.Icc 1 H, ∀ r < M, iteratedDeriv r (fun t => Q.eval t) (h : ℝ) = vals h r) ∧
      |Q.eval x₀| ≤ (H : ℝ) * (M : ℝ) ^ 2 * (2 * R_hi) ^ (H * M) * ε := by
  have hR_pos : (1 : ℝ) ≤ R_hi := le_trans hx₀_lo hx₀_hi
  let P_h (h : ℕ) : Polynomial ℝ :=
    ∏ j ∈ (Finset.Icc 1 H).erase h, (Polynomial.X - Polynomial.C (j : ℝ)) ^ M
  let ds_h (h : ℕ) : List ℝ :=
    (((Finset.Icc 1 H).erase h).toList.map (fun j : ℕ => List.replicate M ((h : ℝ) - (j : ℝ)))).flatten
  let S_h (h : ℕ) : Polynomial ℝ := truncInvList M (ds_h h)
  let T_h (h : ℕ) : Polynomial ℝ :=
    ∑ r ∈ Finset.range M, Polynomial.C (vals h r / (r.factorial : ℝ)) * Polynomial.X ^ r
  let R_h (h : ℕ) : Polynomial ℝ := truncPoly M (T_h h * S_h h)
  let Q : Polynomial ℝ :=
    ∑ h ∈ Finset.Icc 1 H, P_h h * (R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))
  have hds_props : ∀ h ∈ Finset.Icc 1 H,
      (ds_h h).length = (H - 1) * M ∧
      (∀ d ∈ ds_h h, 1 ≤ |d|) ∧
      ((ds_h h).map (fun d => Polynomial.C d + Polynomial.X)).prod =
        (P_h h).comp (Polynomial.X + Polynomial.C (h : ℝ)) := by
    intro h hh
    have hlen : (ds_h h).length = (H - 1) * M := by
      dsimp only [ds_h]
      rw [List.length_flatten, List.map_map]
      have : (List.map (List.length ∘ fun j : ℕ => List.replicate M ((h : ℝ) - (j : ℝ)))
          ((Finset.Icc 1 H).erase h).toList) =
          List.replicate (((Finset.Icc 1 H).erase h).toList.length) M := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2; simp
      rw [this, List.sum_replicate, smul_eq_mul, Finset.length_toList,
          Finset.card_erase_of_mem hh, Nat.card_Icc]
      congr 1
    have hge1 : ∀ d ∈ ds_h h, 1 ≤ |d| := by
      intro d hd
      dsimp only [ds_h] at hd
      rw [List.mem_flatten] at hd
      obtain ⟨l, hl, hdl⟩ := hd
      rw [List.mem_map] at hl
      obtain ⟨j, hj, rfl⟩ := hl
      have hd_eq : d = (h : ℝ) - (j : ℝ) := List.eq_of_mem_replicate hdl
      rw [hd_eq]
      have hjne : j ≠ h := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
      have hdiff : (1 : ℤ) ≤ |(h : ℤ) - (j : ℤ)| := Int.one_le_abs (by omega)
      exact_mod_cast hdiff
    have hprod : ((ds_h h).map (fun d => Polynomial.C d + Polynomial.X)).prod =
        (P_h h).comp (Polynomial.X + Polynomial.C (h : ℝ)) := by
      dsimp only [ds_h, P_h]
      rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
      have hcomp_prod : (∏ j ∈ (Finset.Icc 1 H).erase h, (Polynomial.X - Polynomial.C (j : ℝ)) ^ M).comp
          (Polynomial.X + Polynomial.C (h : ℝ)) =
          ∏ j ∈ (Finset.Icc 1 H).erase h, (Polynomial.C ((h : ℝ) - (j : ℝ)) + Polynomial.X) ^ M := by
        rw [Polynomial.prod_comp]
        apply Finset.prod_congr rfl
        intro j _
        rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        congr 1; ring
      rw [hcomp_prod]
      have hlist_prod : ∏ j ∈ (Finset.Icc 1 H).erase h, (Polynomial.C ((h : ℝ) - (j : ℝ)) + Polynomial.X) ^ M =
          (((Finset.Icc 1 H).erase h).toList.map (fun j : ℕ => (Polynomial.C ((h : ℝ) - (j : ℝ)) + Polynomial.X) ^ M)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hlist_prod]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, Function.comp_apply, List.map_replicate, List.prod_replicate]
    exact ⟨hlen, hge1, hprod⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · -- Degree bound
    have hterm_deg : ∀ h ∈ Finset.Icc 1 H,
        (P_h h * (R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))).natDegree < H * M := by
      intro h hh
      have hPh_deg : (P_h h).natDegree ≤ (H - 1) * M := by
        dsimp only [P_h]
        calc (∏ j ∈ (Finset.Icc 1 H).erase h, (Polynomial.X - Polynomial.C (j : ℝ)) ^ M).natDegree
            ≤ ∑ j ∈ (Finset.Icc 1 H).erase h, ((Polynomial.X - Polynomial.C (j : ℝ)) ^ M).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ = ∑ _j ∈ (Finset.Icc 1 H).erase h, M := by
              apply Finset.sum_congr rfl; intro j _
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          _ = (H - 1) * M := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hh, Nat.card_Icc]
              congr 1
      have hRh_deg : ((R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))).natDegree < M := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
        exact truncPoly_natDegree_lt hM _
      calc (P_h h * (R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))).natDegree
          ≤ (P_h h).natDegree + ((R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))).natDegree :=
            Polynomial.natDegree_mul_le
        _ < (H - 1) * M + M := by omega
        _ = H * M := by
            have : (H - 1) * M + M = (H - 1 + 1) * M := by ring
            rw [this, Nat.sub_add_cancel hH]
    have hle := Polynomial.natDegree_sum_le (Finset.Icc 1 H)
      (fun h => P_h h * (R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ)))
    have hsup : (Finset.Icc 1 H).sup
        (fun h => (P_h h * (R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))).natDegree) < H * M := by
      rw [Finset.sup_lt_iff (Nat.mul_pos hH hM)]
      exact hterm_deg
    exact lt_of_le_of_lt hle hsup
  · -- Interpolation property
    intro h hh r hr
    rw [iteratedDeriv_poly_eval]
    dsimp only [Q]
    rw [poly_iteratedDeriv_sum, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single h]
    · obtain ⟨_, hge1, hprod⟩ := hds_props h hh
      have hS := (truncInvList_props M hM (ds_h h) hge1).1
      rw [hprod] at hS
      have hR := pow_X_dvd_sub_truncPoly M (T_h h * S_h h)
      have hdvdY : Polynomial.X ^ M ∣ (P_h h).comp (Polynomial.X + Polynomial.C (h : ℝ)) * R_h h - T_h h := by
        have hid : (P_h h).comp (Polynomial.X + Polynomial.C (h : ℝ)) * R_h h - T_h h =
            -((P_h h).comp (Polynomial.X + Polynomial.C (h : ℝ))) * (T_h h * S_h h - R_h h) +
            T_h h * ((P_h h).comp (Polynomial.X + Polynomial.C (h : ℝ)) * S_h h - 1) := by ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_right hR _) (dvd_mul_of_dvd_right hS _)
      have hdvdX : (Polynomial.X - Polynomial.C (h : ℝ)) ^ M ∣
          P_h h * (R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ)) -
          (T_h h).comp (Polynomial.X - Polynomial.C (h : ℝ)) := by
        rcases hdvdY with ⟨w, hw⟩
        refine ⟨w.comp (Polynomial.X - Polynomial.C (h : ℝ)), ?_⟩
        have hc := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C (h : ℝ))) hw
        simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hc
        have hPback : ((P_h h).comp (Polynomial.X + Polynomial.C (h : ℝ))).comp (Polynomial.X - Polynomial.C (h : ℝ)) =
            P_h h := by
          rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
          have : Polynomial.X - Polynomial.C (h : ℝ) + Polynomial.C (h : ℝ) = Polynomial.X := by ring
          rw [this, Polynomial.comp_X]
        rw [hPback] at hc
        exact hc
      have hzero := poly_iteratedDeriv_eval_eq_zero_of_dvd (h : ℝ) M r hr _ hdvdX
      rw [poly_iteratedDeriv_sub, Polynomial.eval_sub, sub_eq_zero] at hzero
      rw [hzero]
      have hTcomp : (T_h h).comp (Polynomial.X - Polynomial.C (h : ℝ)) =
          ∑ k ∈ Finset.range M,
            Polynomial.C (vals h k / (k.factorial : ℝ)) * (Polynomial.X - Polynomial.C (h : ℝ)) ^ k := by
        dsimp only [T_h]
        rw [Polynomial.sum_comp]
        apply Finset.sum_congr rfl
        intro k _
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      rw [hTcomp]
      exact poly_iteratedDeriv_taylor (h : ℝ) M (fun k => vals h k) r hr
    · intro j hj hjh
      have hdvd : (Polynomial.X - Polynomial.C (h : ℝ)) ^ M ∣
          P_h j * (R_h j).comp (Polynomial.X - Polynomial.C (j : ℝ)) := by
        apply dvd_mul_of_dvd_left
        exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hjh, hh⟩)
      exact poly_iteratedDeriv_eval_eq_zero_of_dvd (h : ℝ) M r hr _ hdvd
    · intro hnot; exact absurd hh hnot
  · -- Evaluation bound |Q.eval x₀|
    dsimp only [Q]
    rw [Polynomial.eval_finsetSum]
    calc |∑ h ∈ Finset.Icc 1 H, (P_h h * (R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))).eval x₀|
        ≤ ∑ h ∈ Finset.Icc 1 H, |(P_h h * (R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))).eval x₀| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ Finset.Icc 1 H, ((M : ℝ) ^ 2 * (2 * R_hi) ^ (H * M) * ε) := by
          apply Finset.sum_le_sum
          intro h hh
          rw [Polynomial.eval_mul, abs_mul]
          obtain ⟨hlen, hge1, _⟩ := hds_props h hh
          have hHM_eq : (H - 1) * M + M = H * M := by
            have : (H - 1) * M + M = (H - 1 + 1) * M := by ring
            rw [this, Nat.sub_add_cancel hH]
          have hS_coeff : ∀ k < M, |(S_h h).coeff k| ≤ (2 : ℝ) ^ (H * M) := by
            intro k hk
            have h1 := (truncInvList_props M hM (ds_h h) hge1).2 k
            rw [hlen] at h1
            have h2 : Nat.choose ((H - 1) * M + k) k ≤ 2 ^ ((H - 1) * M + k) := choose_le_two_pow _ _
            have h4 : 2 ^ ((H - 1) * M + k) ≤ 2 ^ (H * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h5 : (Nat.choose ((H - 1) * M + k) k : ℝ) ≤ (2 : ℝ) ^ (H * M) := by exact_mod_cast le_trans h2 h4
            linarith
          have hT_coeff : ∀ k, |(T_h h).coeff k| ≤ ε := by
            intro k
            dsimp only [T_h]
            rw [Polynomial.finsetSum_coeff]
            by_cases hk : k < M
            · rw [Finset.sum_eq_single k]
              · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_true, mul_one,
                           abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
                have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
                exact le_trans (div_le_self (abs_nonneg _) hfac1) (h_small h hh k hk)
              · intro j _ hjk; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk]
              · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
            · rw [Finset.sum_eq_zero, abs_zero]
              · exact hε
              · intro j hj
                have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
                simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk]
          have hR_coeff : ∀ k < M, |(R_h h).coeff k| ≤ (M : ℝ) * (2 : ℝ) ^ (H * M) * ε := by
            intro k hk
            dsimp only [R_h]
            rw [truncPoly_coeff, if_pos hk, Polynomial.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (T_h h).coeff i * (S_h h).coeff j)]
            calc |∑ i ∈ Finset.range (k + 1), (T_h h).coeff i * (S_h h).coeff (k - i)|
                ≤ ∑ i ∈ Finset.range (k + 1), |(T_h h).coeff i * (S_h h).coeff (k - i)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i ∈ Finset.range (k + 1), (ε * (2 : ℝ) ^ (H * M)) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [abs_mul]
                  have hi2 : k - i < M := by omega
                  exact mul_le_mul (hT_coeff i) (hS_coeff (k - i) hi2) (abs_nonneg _) hε
              _ = ((k + 1 : ℕ) : ℝ) * (ε * (2 : ℝ) ^ (H * M)) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (M : ℝ) * (2 : ℝ) ^ (H * M) * ε := by
                  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
                  have h2p : (0 : ℝ) ≤ ε * (2 : ℝ) ^ (H * M) := by positivity
                  nlinarith
          have hPh_eval : |(P_h h).eval x₀| ≤ R_hi ^ ((H - 1) * M) := by
            dsimp only [P_h]
            rw [Polynomial.eval_prod, Finset.abs_prod]
            calc ∏ j ∈ (Finset.Icc 1 H).erase h, |((Polynomial.X - Polynomial.C (j : ℝ)) ^ M).eval x₀|
                ≤ ∏ _j ∈ (Finset.Icc 1 H).erase h, R_hi ^ M := by
                  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
                  intro j hj
                  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, abs_pow]
                  apply pow_le_pow_left₀ (abs_nonneg _)
                  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
                    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).1
                  have hjH : (j : ℝ) ≤ R_hi :=
                    le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).2) hHR
                  rw [abs_le]; constructor <;> linarith
              _ = R_hi ^ ((H - 1) * M) := by
                  rw [Finset.prod_const, ← pow_mul', Finset.card_erase_of_mem hh, Nat.card_Icc]
                  congr 1
          have hRh_eval : |((R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))).eval x₀| ≤
              (M : ℝ) ^ 2 * R_hi ^ M * (2 : ℝ) ^ (H * M) * ε := by
            rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            have hRsum : (R_h h).eval (x₀ - (h : ℝ)) =
                ∑ k ∈ Finset.range M, (R_h h).coeff k * (x₀ - (h : ℝ)) ^ k := by
              conv_lhs => dsimp only [R_h, truncPoly]
              rw [Polynomial.eval_finsetSum]
              apply Finset.sum_congr rfl
              intro k hk
              rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
              dsimp only [R_h]
              rw [truncPoly_coeff, if_pos (Finset.mem_range.mp hk)]
            rw [hRsum]
            have hxh : |x₀ - (h : ℝ)| ≤ R_hi := by
              have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).1
              have hhH : (h : ℝ) ≤ R_hi := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hh).2) hHR
              rw [abs_le]; constructor <;> linarith
            calc |∑ k ∈ Finset.range M, (R_h h).coeff k * (x₀ - (h : ℝ)) ^ k|
                ≤ ∑ k ∈ Finset.range M, |(R_h h).coeff k * (x₀ - (h : ℝ)) ^ k| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k ∈ Finset.range M, ((M : ℝ) * (2 : ℝ) ^ (H * M) * ε * R_hi ^ M) := by
                  apply Finset.sum_le_sum
                  intro k hk
                  rw [abs_mul, abs_pow]
                  have hkM : k < M := Finset.mem_range.mp hk
                  have hpow : |x₀ - (h : ℝ)| ^ k ≤ R_hi ^ M := by
                    calc |x₀ - (h : ℝ)| ^ k ≤ R_hi ^ k := pow_le_pow_left₀ (abs_nonneg _) hxh k
                      _ ≤ R_hi ^ M := pow_le_pow_right₀ hR_pos (le_of_lt hkM)
                  exact mul_le_mul (hR_coeff k hkM) hpow (pow_nonneg (abs_nonneg _) k) (by positivity)
              _ = (M : ℝ) ^ 2 * R_hi ^ M * (2 : ℝ) ^ (H * M) * ε := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          calc |(P_h h).eval x₀| * |((R_h h).comp (Polynomial.X - Polynomial.C (h : ℝ))).eval x₀|
              ≤ R_hi ^ ((H - 1) * M) * ((M : ℝ) ^ 2 * R_hi ^ M * (2 : ℝ) ^ (H * M) * ε) :=
                mul_le_mul hPh_eval hRh_eval (abs_nonneg _) (by positivity)
            _ = (M : ℝ) ^ 2 * (R_hi ^ ((H - 1) * M) * R_hi ^ M) * (2 : ℝ) ^ (H * M) * ε := by ring
            _ = (M : ℝ) ^ 2 * (2 * R_hi) ^ (H * M) * ε := by
                rw [← pow_add, hHM_eq, mul_pow]; ring
      _ = (H : ℝ) * (M : ℝ) ^ 2 * (2 * R_hi) ^ (H * M) * ε := by
          rw [Finset.sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]; ring

private lemma hermite_rolle_bound
    (H M : ℕ) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (f : ℝ → ℝ) (hf : ∀ r, Differentiable ℝ (iteratedDeriv r f))
    (x₀ R_hi : ℝ) (hx₀_lo : (1 : ℝ) ≤ x₀) (hx₀_hi : x₀ ≤ R_hi) (hHR : (H : ℝ) ≤ R_hi)
    (ε C_deriv : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C_deriv)
    (h_small : ∀ h ∈ Finset.Icc 1 H, ∀ r < M, |iteratedDeriv r f (h : ℝ)| ≤ ε)
    (h_deriv : ∀ ξ ∈ Set.Icc (1 : ℝ) R_hi, |iteratedDeriv (H * M) f ξ| ≤ C_deriv) :
    |f x₀| ≤ (C_deriv / ((H * M).factorial : ℝ)) * R_hi ^ (H * M) +
             (H : ℝ) * (M : ℝ) ^ 2 * (2 * R_hi) ^ (H * M) * ε := by
  have hR_pos : (1 : ℝ) ≤ R_hi := le_trans hx₀_lo hx₀_hi
  by_cases hhit : ∃ h ∈ Finset.Icc 1 H, x₀ = (h : ℝ)
  · obtain ⟨h, hh, rfl⟩ := hhit
    have h0 := h_small h hh 0 (by omega)
    simp only [iteratedDeriv_zero] at h0
    have h1 : (0 : ℝ) ≤ (C_deriv / ((H * M).factorial : ℝ)) * R_hi ^ (H * M) := by positivity
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hHM1 : (1 : ℝ) ≤ (H : ℝ) * (M : ℝ) ^ 2 := by nlinarith
    have h2R : (1 : ℝ) ≤ (2 * R_hi) ^ (H * M) := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (H : ℝ) * (M : ℝ) ^ 2 * (2 * R_hi) ^ (H * M) := by nlinarith
    nlinarith
  · push Not at hhit
    obtain ⟨Q, hQ_deg, hQ_interp, hQ_bound⟩ :=
      hermite_poly_exists H M hH hM (fun h r => iteratedDeriv r f (h : ℝ)) x₀ R_hi ε
        hx₀_lo hx₀_hi hHR hε h_small
    let P_base : Polynomial ℝ :=
      ∏ h ∈ Finset.Icc 1 H, (Polynomial.X - Polynomial.C (h : ℝ)) ^ M
    have hPx₀_ne : P_base.eval x₀ ≠ 0 := by
      dsimp only [P_base]
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro h hh
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero M (sub_ne_zero.mpr (hhit h hh))
    let A : ℝ := (f x₀ - Q.eval x₀) / P_base.eval x₀
    let g : ℝ → ℝ := fun x => f x - Q.eval x - A * P_base.eval x
    have hQ_diff : ∀ r, Differentiable ℝ (iteratedDeriv r (fun t => Q.eval t)) :=
      differentiable_iteratedDeriv_poly_eval Q
    have hP_diff : ∀ r, Differentiable ℝ (iteratedDeriv r (fun t => P_base.eval t)) :=
      differentiable_iteratedDeriv_poly_eval P_base
    have hAP_diff : ∀ r, Differentiable ℝ (iteratedDeriv r (fun t => A * P_base.eval t)) := by
      intro r
      have heq : iteratedDeriv r (fun t => A * P_base.eval t) =
          fun t => A * iteratedDeriv r (fun s => P_base.eval s) t :=
        funext (iteratedDeriv_const_mul_of_diff A hP_diff r)
      rw [heq]; exact (hP_diff r).const_mul A
    have hfQ_diff : ∀ r, Differentiable ℝ (iteratedDeriv r (fun t => f t - Q.eval t)) := by
      intro r
      have heq : iteratedDeriv r (fun t => f t - Q.eval t) =
          fun t => iteratedDeriv r f t - iteratedDeriv r (fun s => Q.eval s) t :=
        funext (iteratedDeriv_sub_of_diff hf hQ_diff r)
      rw [heq]; exact (hf r).sub (hQ_diff r)
    have hg_iter : ∀ r x,
        iteratedDeriv r g x =
          iteratedDeriv r f x - iteratedDeriv r (fun t => Q.eval t) x -
          A * iteratedDeriv r (fun t => P_base.eval t) x := by
      intro r x
      dsimp only [g]
      rw [iteratedDeriv_sub_of_diff hfQ_diff hAP_diff r x,
          iteratedDeriv_sub_of_diff hf hQ_diff r x,
          iteratedDeriv_const_mul_of_diff A hP_diff r x]
    have hg_cont : ∀ r < H * M, Continuous (iteratedDeriv r g) := by
      intro r _
      have heq : iteratedDeriv r g = fun x =>
          iteratedDeriv r f x - iteratedDeriv r (fun t => Q.eval t) x -
          A * iteratedDeriv r (fun t => P_base.eval t) x := funext (hg_iter r)
      rw [heq]
      exact ((hf r).continuous.sub (hQ_diff r).continuous).sub (continuous_const.mul (hP_diff r).continuous)
    let pts : Finset ℝ := insert x₀ ((Finset.Icc 1 H).image (fun h : ℕ => (h : ℝ)))
    let mult : ℝ → ℕ := fun x => if x = x₀ then 1 else M
    have hx₀_not_img : x₀ ∉ (Finset.Icc 1 H).image (fun h : ℕ => (h : ℝ)) := by
      intro hm
      obtain ⟨h, hh, heq⟩ := Finset.mem_image.mp hm
      exact hhit h hh heq.symm
    have hpts_mem : ∀ x ∈ pts, x ∈ Set.Icc (1 : ℝ) R_hi := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hximg
      · exact ⟨hx₀_lo, hx₀_hi⟩
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hximg
        exact ⟨by exact_mod_cast (Finset.mem_Icc.mp hh).1,
               le_trans (by exact_mod_cast (Finset.mem_Icc.mp hh).2) hHR⟩
    have hpts_van : ∀ x ∈ pts, ∀ r < mult x, iteratedDeriv r g x = 0 := by
      intro x hx r hr
      rcases Finset.mem_insert.mp hx with rfl | hximg
      · simp only [mult, if_true] at hr
        have hr0 : r = 0 := by omega
        subst hr0
        simp only [iteratedDeriv_zero, g, A]
        rw [div_mul_cancel₀ _ hPx₀_ne, sub_self]
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hximg
        have hne : (h : ℝ) ≠ x₀ := Ne.symm (hhit h hh)
        simp only [mult, if_neg hne] at hr
        rw [hg_iter, hQ_interp h hh r hr, sub_self, zero_sub]
        have hdvd : (Polynomial.X - Polynomial.C (h : ℝ)) ^ M ∣ P_base :=
          Finset.dvd_prod_of_mem _ hh
        rw [iteratedDeriv_poly_eval, poly_iteratedDeriv_eval_eq_zero_of_dvd (h : ℝ) M r hr _ hdvd,
            mul_zero, neg_zero]
    have hpts_sum : H * M + 1 ≤ ∑ x ∈ pts, mult x := by
      rw [Finset.sum_insert hx₀_not_img]
      simp only [mult, if_true]
      have hsum_img : ∑ x ∈ (Finset.Icc 1 H).image (fun h : ℕ => (h : ℝ)), (if x = x₀ then 1 else M) = H * M := by
        calc ∑ x ∈ (Finset.Icc 1 H).image (fun h : ℕ => (h : ℝ)), (if x = x₀ then 1 else M)
            = ∑ _x ∈ (Finset.Icc 1 H).image (fun h : ℕ => (h : ℝ)), M := by
              apply Finset.sum_congr rfl
              intro x hx
              have hne : x ≠ x₀ := fun h => hx₀_not_img (h ▸ hx)
              exact if_neg hne
          _ = ((Finset.Icc 1 H).image (fun h : ℕ => (h : ℝ))).card * M := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = H * M := by
              rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
              simp
      rw [hsum_img]; omega
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
      generalized_rolle 1 R_hi hR_pos (H * M) g hg_cont pts mult hpts_mem hpts_van hpts_sum
    rw [hg_iter] at hξ_zero
    have hQ_zero : iteratedDeriv (H * M) (fun t => Q.eval t) ξ = 0 := by
      rw [iteratedDeriv_poly_eval, poly_iteratedDeriv_eq_zero_of_natDegree_lt (H * M) Q hQ_deg, Polynomial.eval_zero]
    have hP_monic : P_base.Monic := by
      dsimp only [P_base]
      exact Polynomial.monic_prod_of_monic _ _ (fun h _ => (Polynomial.monic_X_sub_C (h : ℝ)).pow M)
    have hP_deg : P_base.natDegree = H * M := by
      dsimp only [P_base]
      rw [Polynomial.natDegree_prod_of_monic (s := Finset.Icc 1 H)
            (f := fun h : ℕ => (Polynomial.X - Polynomial.C (h : ℝ)) ^ M)
            (fun h _ => (Polynomial.monic_X_sub_C (h : ℝ)).pow M)]
      calc ∑ h ∈ Finset.Icc 1 H, ((Polynomial.X - Polynomial.C (h : ℝ)) ^ M).natDegree
          = ∑ _h ∈ Finset.Icc 1 H, M := by
            apply Finset.sum_congr rfl; intro h _
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        _ = H * M := by
            rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
    have hP_deriv : iteratedDeriv (H * M) (fun t => P_base.eval t) ξ = ((H * M).factorial : ℝ) := by
      rw [iteratedDeriv_poly_eval, poly_iteratedDeriv_monic (H * M) P_base hP_monic hP_deg, Polynomial.eval_C]
    rw [hQ_zero, sub_zero, hP_deriv] at hξ_zero
    have hA_eq : A = iteratedDeriv (H * M) f ξ / ((H * M).factorial : ℝ) := by
      have hfac : ((H * M).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac]
      linarith
    have hf_sub_Q : f x₀ - Q.eval x₀ = (iteratedDeriv (H * M) f ξ / ((H * M).factorial : ℝ)) * P_base.eval x₀ := by
      rw [← hA_eq]; dsimp only [A]; exact (div_mul_cancel₀ _ hPx₀_ne).symm
    have hP_eval : |P_base.eval x₀| ≤ R_hi ^ (H * M) := by
      dsimp only [P_base]
      rw [Polynomial.eval_prod, Finset.abs_prod]
      calc ∏ h ∈ Finset.Icc 1 H, |((Polynomial.X - Polynomial.C (h : ℝ)) ^ M).eval x₀|
          ≤ ∏ _h ∈ Finset.Icc 1 H, R_hi ^ M := by
            apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
            intro h hh
            rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, abs_pow]
            apply pow_le_pow_left₀ (abs_nonneg _)
            have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).1
            have hhH : (h : ℝ) ≤ R_hi := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hh).2) hHR
            rw [abs_le]; constructor <;> linarith
        _ = R_hi ^ (H * M) := by
            rw [Finset.prod_const, ← pow_mul', Nat.card_Icc]; simp
    have hrem : |f x₀ - Q.eval x₀| ≤ (C_deriv / ((H * M).factorial : ℝ)) * R_hi ^ (H * M) := by
      rw [hf_sub_Q, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((H * M).factorial : ℝ))]
      exact mul_le_mul (div_le_div_of_nonneg_right (h_deriv ξ hξ_mem) (by positivity))
        hP_eval (abs_nonneg _) (by positivity)
    calc |f x₀| = |(f x₀ - Q.eval x₀) + Q.eval x₀| := by ring_nf
      _ ≤ |f x₀ - Q.eval x₀| + |Q.eval x₀| := abs_add_le _ _
      _ ≤ (C_deriv / ((H * M).factorial : ℝ)) * R_hi ^ (H * M) +
          (H : ℝ) * (M : ℝ) ^ 2 * (2 * R_hi) ^ (H * M) * ε := add_le_add hrem hQ_bound

/-! ### Section 6: Exponential Sums, Auxiliary Function, and Extrapolation Step -/

private lemma iteratedDeriv_exp_sum {ι : Type*} (s : Finset ι) (c w : ι → ℝ) :
    ∀ (r : ℕ) (x : ℝ),
      iteratedDeriv r (fun t => ∑ i ∈ s, c i * Real.exp (w i * t)) x =
        ∑ i ∈ s, c i * (w i) ^ r * Real.exp (w i * x) := by
  intro r
  induction r with
  | zero => intro x; simp
  | succ r ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun t => ∑ i ∈ s, c i * Real.exp (w i * t)) =
        fun t => ∑ i ∈ s, c i * (w i) ^ r * Real.exp (w i * t) := funext ih
    rw [hfun]
    have hderiv : HasDerivAt (fun t => ∑ i ∈ s, c i * (w i) ^ r * Real.exp (w i * t))
        (∑ i ∈ s, c i * (w i) ^ (r + 1) * Real.exp (w i * x)) x := by
      apply HasDerivAt.fun_sum
      intro i _
      have h1 : HasDerivAt (fun t => w i * t) (w i) x := by
        simpa using (hasDerivAt_id x).const_mul (w i)
      have h2 : HasDerivAt (fun t => Real.exp (w i * t)) (Real.exp (w i * x) * w i) x :=
        h1.exp
      have h3 := h2.const_mul (c i * (w i) ^ r)
      have heq_val : c i * (w i) ^ r * (Real.exp (w i * x) * w i) =
          c i * (w i) ^ (r + 1) * Real.exp (w i * x) := by rw [pow_succ]; ring
      rwa [heq_val] at h3
    exact hderiv.deriv

private lemma differentiable_iteratedDeriv_exp_sum {ι : Type*} (s : Finset ι) (c w : ι → ℝ) (r : ℕ) :
    Differentiable ℝ (iteratedDeriv r (fun t => ∑ i ∈ s, c i * Real.exp (w i * t))) := by
  have hfun : iteratedDeriv r (fun t => ∑ i ∈ s, c i * Real.exp (w i * t)) =
      fun t => ∑ i ∈ s, c i * (w i) ^ r * Real.exp (w i * t) := funext (iteratedDeriv_exp_sum s c w r)
  rw [hfun]
  apply Differentiable.fun_sum
  intro i _
  exact (((differentiable_id.const_mul (w i)).exp).const_mul (c i * (w i) ^ r))

private lemma abs_exp_sub_one_le {u : ℝ} (hu : |u| ≤ 1) : |Real.exp u - 1| ≤ 2 * |u| := by
  have h := Real.exp_bound hu (show 0 < 1 by norm_num)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
             Nat.succ_eq_add_one, Nat.cast_add, mul_one] at h
  linarith

private lemma factorial_ge_pow_div_exp (N : ℕ) :
    ((N : ℝ) / Real.exp 1) ^ N ≤ (N.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)) (N + 1)
  have hterm : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp (N : ℝ) := by
    calc (N : ℝ) ^ N / (N.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (N + 1), (N : ℝ) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ => (N : ℝ) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
      _ ≤ Real.exp (N : ℝ) := hsum
  have hexp : Real.exp (N : ℝ) = (Real.exp 1) ^ N := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hterm
  rw [div_pow]
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ N := by positivity
  rw [div_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfac] at hterm
  linarith

private lemma exp_one_le_three : Real.exp 1 ≤ 3 :=
  le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))

private lemma log_two_add_log_sqrt5_le_two : Real.log 2 + Real.log (Real.sqrt 5) ≤ 2 := by
  rw [← Real.log_mul (by norm_num) sqrt5_ne_zero, Real.log_le_iff_le_exp (by positivity)]
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have he2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]; nlinarith
  linarith [sqrt5_lt_three]

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma log_three_le_two : Real.log 3 ≤ 2 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

private lemma log_five_le_two : Real.log 5 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]; nlinarith

private lemma log_eight_le_three : Real.log 8 ≤ 3 := by
  have : (8 : ℝ) = 2 ^ 3 := by norm_num
  rw [this, Real.log_pow]
  push_cast
  linarith [log_two_le_one]

private abbrev Idx3 (D : ℕ) := Fin (D + 1) × Fin (D + 1) × Fin (D + 1)

private noncomputable def bakerPhi (n L D : ℕ) (p : Idx3 D → ℤ) (m₁ m₂ h : ℕ) : ℝ :=
  ∑ idx : Idx3 D,
    (p idx : ℝ) *
    ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁ *
    ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂ *
    (φ ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h))

private noncomputable def bakerW (n L D : ℕ) (idx : Idx3 D) : ℝ :=
  ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) * Real.log 2 +
  ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) * Real.log (Real.sqrt 5)

private noncomputable def bakerG (n L D : ℕ) (p : Idx3 D → ℤ) (m₁ m₂ : ℕ) (x : ℝ) : ℝ :=
  ∑ idx : Idx3 D,
    ((p idx : ℝ) *
    ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁ *
    ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂) *
    Real.exp (bakerW n L D idx * x)

private lemma baker_siegel (n L t : ℕ)
    (ht : 2 ^ 24 ≤ t) (hn_lo : t ^ 60 ≤ n) (hLn : L ≤ n) :
    let H₀ := t ^ 2
    let D := t ^ 11
    let M₀ := 2 ^ 11 * t ^ 15
    let V := (D + 1) ^ 3
    let B := (2 * n * D) ^ M₀ * 5 * 8 ^ (D * H₀)
    ∃ p : Idx3 D → ℤ, (∃ idx, p idx ≠ 0) ∧ (∀ idx, |p idx| ≤ (3 * V * B : ℕ)) ∧
      ∀ h ∈ Finset.Icc 1 H₀, ∀ m₁ m₂ : ℕ, m₁ + m₂ < M₀ → bakerPhi n L D p m₁ m₂ h = 0 := by
  intro H₀ D M₀ V B
  have hD_pos : 1 ≤ D := by dsimp only [D]; exact Nat.one_le_pow _ _ (by omega)
  have hH₀_pos : 1 ≤ H₀ := by dsimp only [H₀]; exact Nat.one_le_pow _ _ (by omega)
  have hM₀_pos : 1 ≤ M₀ := by dsimp only [M₀]; exact Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ (by omega))
  have hn_pos : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn_lo
  have hV_pos : 1 ≤ V := by dsimp only [V]; exact Nat.one_le_pow _ _ (by omega)
  have h2nD_pos : 1 ≤ 2 * n * D := by nlinarith
  have hB_pos : 1 ≤ B := by
    dsimp only [B]
    exact Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ h2nD_pos) (by norm_num)) (Nat.one_le_pow _ _ (by norm_num))
  let E := H₀ * M₀ * M₀ * 2
  have hVE : 2 * E ≤ V := by
    have hE_eq : 2 * E = 2 ^ 24 * t ^ 32 := by dsimp only [E, H₀, M₀]; ring
    have hV_ge : t ^ 33 ≤ V := by
      dsimp only [V, D]
      calc t ^ 33 = (t ^ 11) ^ 3 := by ring
        _ ≤ (t ^ 11 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [hE_eq]
    calc 2 ^ 24 * t ^ 32 ≤ t * t ^ 32 := Nat.mul_le_mul_right _ ht
      _ = t ^ 33 := by ring
      _ ≤ V := hV_ge
  have hcardV : Fintype.card (Idx3 D) = V := by simp [Idx3, V]; ring
  let eV : Fin V ≃ Idx3 D := (Fintype.equivFinOfCardEq hcardV).symm
  have hcardE : Fintype.card (Fin H₀ × Fin M₀ × Fin M₀ × Fin 2) = E := by
    simp [E]; ring
  let eE : Fin E ≃ Fin H₀ × Fin M₀ × Fin M₀ × Fin 2 := (Fintype.equivFinOfCardEq hcardE).symm
  let A : Fin E → Fin V → ℤ := fun i j =>
    let (h_idx, m₁, m₂, comp) := eE i
    let idx := eV j
    if (m₁ : ℕ) + (m₂ : ℕ) < M₀ then
      let c_int : ℤ :=
        ((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₁ : ℕ) *
        ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₂ : ℕ)
      let z := zMonomial ((idx.1 : ℕ) * (h_idx.val + 1)) ((idx.2.1 : ℕ) * (h_idx.val + 1)) ((idx.2.2 : ℕ) * (h_idx.val + 1))
      if comp.val = 0 then c_int * z.1 else c_int * z.2
    else 0
  have hA_bound : ∀ i j, |A i j| ≤ (B : ℤ) := by
    intro i j
    dsimp only [A]
    split_ifs with hm hcomp
    · set h_idx := (eE i).1
      set m₁ := (eE i).2.1
      set m₂ := (eE i).2.2.1
      set idx := eV j
      set z := zMonomial ((idx.1 : ℕ) * (h_idx.val + 1)) ((idx.2.1 : ℕ) * (h_idx.val + 1)) ((idx.2.2 : ℕ) * (h_idx.val + 1))
      have hh_le : h_idx.val + 1 ≤ H₀ := h_idx.isLt
      have h1_le : (idx.1 : ℕ) * (h_idx.val + 1) ≤ D * H₀ :=
        Nat.mul_le_mul (Nat.le_of_lt_succ idx.1.isLt) hh_le
      have h2_le : (idx.2.1 : ℕ) * (h_idx.val + 1) ≤ D * H₀ :=
        Nat.mul_le_mul (Nat.le_of_lt_succ idx.2.1.isLt) hh_le
      have h3_le : (idx.2.2 : ℕ) * (h_idx.val + 1) ≤ D * H₀ :=
        Nat.mul_le_mul (Nat.le_of_lt_succ idx.2.2.isLt) hh_le
      have hz := zMonomial_coords_bound _ _ _ D H₀ h1_le h2_le h3_le
      have hc1 : n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) ≤ 2 * n * D := by
        have ha : (idx.2.1 : ℕ) ≤ D := Nat.le_of_lt_succ idx.2.1.isLt
        have hb : (idx.1 : ℕ) ≤ D := Nat.le_of_lt_succ idx.1.isLt
        calc n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) ≤ n * D + n * D :=
              Nat.add_le_add (Nat.mul_le_mul_left n ha) (Nat.mul_le_mul hLn hb)
          _ = 2 * n * D := by ring
      have hc2 : n * (idx.2.2 : ℕ) + (idx.1 : ℕ) ≤ 2 * n * D := by
        have ha : (idx.2.2 : ℕ) ≤ D := Nat.le_of_lt_succ idx.2.2.isLt
        have hb : (idx.1 : ℕ) ≤ D := Nat.le_of_lt_succ idx.1.isLt
        calc n * (idx.2.2 : ℕ) + (idx.1 : ℕ) ≤ n * D + n * D :=
              Nat.add_le_add (Nat.mul_le_mul_left n ha) (by nlinarith)
          _ = 2 * n * D := by ring
      have hc_le : (n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ)) ^ (m₁ : ℕ) *
          (n * (idx.2.2 : ℕ) + (idx.1 : ℕ)) ^ (m₂ : ℕ) ≤ (2 * n * D) ^ M₀ := by
        calc (n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ)) ^ (m₁ : ℕ) *
            (n * (idx.2.2 : ℕ) + (idx.1 : ℕ)) ^ (m₂ : ℕ)
            ≤ (2 * n * D) ^ (m₁ : ℕ) * (2 * n * D) ^ (m₂ : ℕ) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hc1 _) (Nat.pow_le_pow_left hc2 _)
          _ = (2 * n * D) ^ ((m₁ : ℕ) + (m₂ : ℕ)) := (pow_add _ _ _).symm
          _ ≤ (2 * n * D) ^ M₀ := Nat.pow_le_pow_right h2nD_pos (le_of_lt hm)
      have hc_leZ : (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₁ : ℕ) *
          ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₂ : ℕ)) ≤ ((2 * n * D) ^ M₀ : ℤ) := by
        exact_mod_cast hc_le
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₁ : ℕ) *
            ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₂ : ℕ)) * |z.1|
          ≤ ((2 * n * D) ^ M₀ : ℤ) * (5 * 8 ^ (D * H₀)) :=
            mul_le_mul hc_leZ hz.1 (abs_nonneg _) (by positivity)
        _ = (B : ℤ) := by dsimp only [B]; push_cast; ring
    · set h_idx := (eE i).1
      set m₁ := (eE i).2.1
      set m₂ := (eE i).2.2.1
      set idx := eV j
      set z := zMonomial ((idx.1 : ℕ) * (h_idx.val + 1)) ((idx.2.1 : ℕ) * (h_idx.val + 1)) ((idx.2.2 : ℕ) * (h_idx.val + 1))
      have hh_le : h_idx.val + 1 ≤ H₀ := h_idx.isLt
      have hz := zMonomial_coords_bound _ _ _ D H₀
        (Nat.mul_le_mul (Nat.le_of_lt_succ idx.1.isLt) hh_le)
        (Nat.mul_le_mul (Nat.le_of_lt_succ idx.2.1.isLt) hh_le)
        (Nat.mul_le_mul (Nat.le_of_lt_succ idx.2.2.isLt) hh_le)
      have hc1 : n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) ≤ 2 * n * D := by
        have ha : (idx.2.1 : ℕ) ≤ D := Nat.le_of_lt_succ idx.2.1.isLt
        have hb : (idx.1 : ℕ) ≤ D := Nat.le_of_lt_succ idx.1.isLt
        calc n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) ≤ n * D + n * D :=
              Nat.add_le_add (Nat.mul_le_mul_left n ha) (Nat.mul_le_mul hLn hb)
          _ = 2 * n * D := by ring
      have hc2 : n * (idx.2.2 : ℕ) + (idx.1 : ℕ) ≤ 2 * n * D := by
        have ha : (idx.2.2 : ℕ) ≤ D := Nat.le_of_lt_succ idx.2.2.isLt
        have hb : (idx.1 : ℕ) ≤ D := Nat.le_of_lt_succ idx.1.isLt
        calc n * (idx.2.2 : ℕ) + (idx.1 : ℕ) ≤ n * D + n * D :=
              Nat.add_le_add (Nat.mul_le_mul_left n ha) (by nlinarith)
          _ = 2 * n * D := by ring
      have hc_le : (n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ)) ^ (m₁ : ℕ) *
          (n * (idx.2.2 : ℕ) + (idx.1 : ℕ)) ^ (m₂ : ℕ) ≤ (2 * n * D) ^ M₀ := by
        calc (n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ)) ^ (m₁ : ℕ) *
            (n * (idx.2.2 : ℕ) + (idx.1 : ℕ)) ^ (m₂ : ℕ)
            ≤ (2 * n * D) ^ (m₁ : ℕ) * (2 * n * D) ^ (m₂ : ℕ) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hc1 _) (Nat.pow_le_pow_left hc2 _)
          _ = (2 * n * D) ^ ((m₁ : ℕ) + (m₂ : ℕ)) := (pow_add _ _ _).symm
          _ ≤ (2 * n * D) ^ M₀ := Nat.pow_le_pow_right h2nD_pos (le_of_lt hm)
      have hc_leZ : (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₁ : ℕ) *
          ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₂ : ℕ)) ≤ ((2 * n * D) ^ M₀ : ℤ) := by
        exact_mod_cast hc_le
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hz2 : |z.2| ≤ 5 * 8 ^ (D * H₀) := by linarith [hz.2, pow_nonneg (by norm_num : (0 : ℤ) ≤ 8) (D * H₀)]
      calc (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₁ : ℕ) *
            ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℤ) ^ (m₂ : ℕ)) * |z.2|
          ≤ ((2 * n * D) ^ M₀ : ℤ) * (5 * 8 ^ (D * H₀)) :=
            mul_le_mul hc_leZ hz2 (abs_nonneg _) (by positivity)
        _ = (B : ℤ) := by dsimp only [B]; push_cast; ring
    · rw [abs_zero]; exact Int.natCast_nonneg B
  obtain ⟨q, hq_ne, hq_bd, hq_eq⟩ := siegel_lemma hV_pos hVE A B hB_pos hA_bound
  let p : Idx3 D → ℤ := fun idx => q (eV.symm idx)
  refine ⟨p, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hq_ne
    exact ⟨eV j, by simpa [p] using hj⟩
  · intro idx
    have := hq_bd (eV.symm idx)
    push_cast at this ⊢
    exact this
  · intro h hh m₁ m₂ hm
    have hh1 := (Finset.mem_Icc.mp hh).1
    have hh2 := (Finset.mem_Icc.mp hh).2
    let h_idx : Fin H₀ := ⟨h - 1, by omega⟩
    let fm₁ : Fin M₀ := ⟨m₁, by omega⟩
    let fm₂ : Fin M₀ := ⟨m₂, by omega⟩
    have heq0 := hq_eq (eE.symm (h_idx, fm₁, fm₂, ⟨0, by norm_num⟩))
    have heq1 := hq_eq (eE.symm (h_idx, fm₁, fm₂, ⟨1, by norm_num⟩))
    simp only [A, Equiv.apply_symm_apply, h_idx, fm₁, fm₂, Nat.sub_add_cancel hh1, hm, ite_true,
               Nat.one_ne_zero, ite_false] at heq0 heq1
    have hsum0 : (∑ idx : Idx3 D,
        (p idx : ℝ) * (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℝ) ^ m₁ *
          ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℝ) ^ m₂) *
          ((zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).1 : ℝ)) = 0 := by
      have h0R : ((∑ j : Fin V,
          (((n * ((eV j).2.1 : ℕ) + L * ((eV j).1 : ℕ) : ℕ) : ℤ) ^ m₁ *
            ((n * ((eV j).2.2 : ℕ) + ((eV j).1 : ℕ) : ℕ) : ℤ) ^ m₂) *
            (zMonomial (((eV j).1 : ℕ) * h) (((eV j).2.1 : ℕ) * h) (((eV j).2.2 : ℕ) * h)).1 * q j : ℤ) : ℝ) = 0 := by
        exact_mod_cast heq0
      rw [← eV.sum_comp]
      rw [← h0R]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      simp only [p, Equiv.symm_apply_apply]; ring
    have hsum1 : (∑ idx : Idx3 D,
        (p idx : ℝ) * (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℝ) ^ m₁ *
          ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℝ) ^ m₂) *
          ((zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).2 : ℝ)) = 0 := by
      have h1R : ((∑ j : Fin V,
          (((n * ((eV j).2.1 : ℕ) + L * ((eV j).1 : ℕ) : ℕ) : ℤ) ^ m₁ *
            ((n * ((eV j).2.2 : ℕ) + ((eV j).1 : ℕ) : ℕ) : ℤ) ^ m₂) *
            (zMonomial (((eV j).1 : ℕ) * h) (((eV j).2.1 : ℕ) * h) (((eV j).2.2 : ℕ) * h)).2 * q j : ℤ) : ℝ) = 0 := by
        exact_mod_cast heq1
      rw [← eV.sum_comp]
      rw [← h1R]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      simp only [p, Equiv.symm_apply_apply]; ring
    have hcomb : (n : ℝ) ^ (m₁ + m₂) * bakerPhi n L D p m₁ m₂ h = 0 := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      calc (n : ℝ) ^ (m₁ + m₂) * bakerPhi n L D p m₁ m₂ h
          = ∑ idx : Idx3 D,
              (p idx : ℝ) *
              (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℝ) ^ m₁ *
                ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℝ) ^ m₂) *
              (zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).val := by
            unfold bakerPhi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro idx _
            rw [zMonomial_val, pow_add]
            have h1 : (n : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) =
                ((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℝ) := by
              push_cast; field_simp [hn0]
            have h2 : (n : ℝ) * ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) =
                ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℝ) := by
              push_cast; field_simp [hn0]
            rw [← h1, ← h2, mul_pow, mul_pow]
            ring
        _ = (∑ idx : Idx3 D,
              (p idx : ℝ) * (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℝ) ^ m₁ *
                ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℝ) ^ m₂) *
                ((zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).1 : ℝ)) +
            (∑ idx : Idx3 D,
              (p idx : ℝ) * (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℝ) ^ m₁ *
                ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℝ) ^ m₂) *
                ((zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).2 : ℝ)) * φ := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro idx _
            simp only [ZPhi.val]; ring
        _ = 0 + 0 * φ := by rw [hsum0, hsum1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hcomb).resolve_left (pow_ne_zero _ (by positivity))

private lemma baker_liouville (n L D M₀ P_max h H_next : ℕ)
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hLn : L ≤ n) (hh : h ≤ H_next)
    (p : Idx3 D → ℤ) (hp : ∀ idx, |p idx| ≤ (P_max : ℤ))
    (m₁ m₂ : ℕ) (hm : m₁ + m₂ < M₀)
    (hne : bakerPhi n L D p m₁ m₂ h ≠ 0) :
    1 ≤ |bakerPhi n L D p m₁ m₂ h| *
      ((n : ℝ) ^ M₀ * (((D + 1) ^ 3 : ℕ) : ℝ) * (P_max : ℝ) *
        (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let c_int : Idx3 D → ℤ := fun idx =>
    p idx *
    (((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℤ) ^ m₁ *
     ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℤ) ^ m₂)
  let Z : ZPhi :=
    (∑ idx : Idx3 D, c_int idx * (zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).1,
     ∑ idx : Idx3 D, c_int idx * (zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).2)
  have hZ_val : Z.val = (n : ℝ) ^ (m₁ + m₂) * bakerPhi n L D p m₁ m₂ h := by
    dsimp only [Z, ZPhi.val, c_int]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    unfold bakerPhi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro idx _
    have hz := zMonomial_val ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)
    dsimp only [ZPhi.val] at hz
    have h1 : (n : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) =
        (n : ℝ) * (idx.2.1 : ℝ) + (L : ℝ) * (idx.1 : ℝ) := by
      field_simp [hn0]
    have h2 : (n : ℝ) * ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) =
        (n : ℝ) * (idx.2.2 : ℝ) + (idx.1 : ℝ) := by
      field_simp [hn0]
    rw [pow_add, ← h1, ← h2, mul_pow, mul_pow, ← hz]
    ring
  have hZ_conj : Z.conj = ∑ idx : Idx3 D,
      (c_int idx : ℝ) * (zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).conj := by
    dsimp only [Z, ZPhi.conj]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro idx _
    ring
  have hZ_ne : Z.val ≠ 0 := by
    rw [hZ_val]
    exact mul_ne_zero (pow_ne_zero _ hn0) hne
  have hliou := ZPhi.liouville hZ_ne
  rw [hZ_val, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ))] at hliou
  have h2nD_pos : 1 ≤ 2 * n * D := by nlinarith
  have hconj_bd : |Z.conj| ≤
      (((D + 1) ^ 3 : ℕ) : ℝ) * (P_max : ℝ) * (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next) := by
    rw [hZ_conj]
    calc |∑ idx : Idx3 D, (c_int idx : ℝ) * (zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).conj|
        ≤ ∑ idx : Idx3 D, |(c_int idx : ℝ) * (zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).conj| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _idx : Idx3 D, ((P_max : ℝ) * (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next)) := by
          apply Finset.sum_le_sum
          intro idx _
          rw [abs_mul]
          have hc_bd : |(c_int idx : ℝ)| ≤ (P_max : ℝ) * (2 * (n : ℝ) * (D : ℝ)) ^ M₀ := by
            dsimp only [c_int]
            rw [Int.cast_mul, abs_mul]
            have hfac_nn : (0 : ℝ) ≤ ((((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℤ) ^ m₁ *
                ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℤ) ^ m₂ : ℤ) : ℝ) := by
              push_cast; positivity
            rw [abs_of_nonneg hfac_nn]
            have hpR : |(p idx : ℝ)| ≤ (P_max : ℝ) := by exact_mod_cast hp idx
            have hc1 : n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) ≤ 2 * n * D := by
              have ha : (idx.2.1 : ℕ) ≤ D := Nat.le_of_lt_succ idx.2.1.isLt
              have hb : (idx.1 : ℕ) ≤ D := Nat.le_of_lt_succ idx.1.isLt
              calc n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) ≤ n * D + n * D :=
                    Nat.add_le_add (Nat.mul_le_mul_left n ha) (Nat.mul_le_mul hLn hb)
                _ = 2 * n * D := by ring
            have hc2 : n * (idx.2.2 : ℕ) + (idx.1 : ℕ) ≤ 2 * n * D := by
              have ha : (idx.2.2 : ℕ) ≤ D := Nat.le_of_lt_succ idx.2.2.isLt
              have hb : (idx.1 : ℕ) ≤ D := Nat.le_of_lt_succ idx.1.isLt
              calc n * (idx.2.2 : ℕ) + (idx.1 : ℕ) ≤ n * D + n * D :=
                    Nat.add_le_add (Nat.mul_le_mul_left n ha) (by nlinarith)
                _ = 2 * n * D := by ring
            have hcm : (n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ)) ^ m₁ *
                (n * (idx.2.2 : ℕ) + (idx.1 : ℕ)) ^ m₂ ≤ (2 * n * D) ^ M₀ := by
              calc _ ≤ (2 * n * D) ^ m₁ * (2 * n * D) ^ m₂ :=
                    Nat.mul_le_mul (Nat.pow_le_pow_left hc1 _) (Nat.pow_le_pow_left hc2 _)
                _ = (2 * n * D) ^ (m₁ + m₂) := (pow_add _ _ _).symm
                _ ≤ (2 * n * D) ^ M₀ := Nat.pow_le_pow_right h2nD_pos (le_of_lt hm)
            have hcmR : ((((n * (idx.2.1 : ℕ) + L * (idx.1 : ℕ) : ℕ) : ℤ) ^ m₁ *
                ((n * (idx.2.2 : ℕ) + (idx.1 : ℕ) : ℕ) : ℤ) ^ m₂ : ℤ) : ℝ) ≤ (2 * (n : ℝ) * (D : ℝ)) ^ M₀ := by
              exact_mod_cast hcm
            exact mul_le_mul hpR hcmR hfac_nn (by positivity)
          have hz_conj : |(zMonomial ((idx.1 : ℕ) * h) ((idx.2.1 : ℕ) * h) ((idx.2.2 : ℕ) * h)).conj| ≤
              (8 : ℝ) ^ (D * H_next) := by
            rw [zMonomial_conj, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg, abs_of_pos sqrt5_pos]
            have h1 : |ψ| ^ ((idx.1 : ℕ) * h) ≤ 1 := pow_le_one₀ (abs_nonneg _) (le_of_lt abs_psi_lt_one)
            have h2 : (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) ≤ (2 : ℝ) ^ (D * H_next) :=
              pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (Nat.le_of_lt_succ idx.2.1.isLt) hh)
            have h3 : Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h) ≤ Real.sqrt 5 ^ (D * H_next) :=
              pow_le_pow_right₀ (by linarith [sqrt5_gt_two]) (Nat.mul_le_mul (Nat.le_of_lt_succ idx.2.2.isLt) hh)
            have hbase : (2 : ℝ) * Real.sqrt 5 ≤ 8 := by linarith [sqrt5_lt_three]
            have hsqrt50 : 0 < Real.sqrt 5 := sqrt5_pos
            calc |ψ| ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h)
                ≤ 1 * (2 : ℝ) ^ (D * H_next) * Real.sqrt 5 ^ (D * H_next) := by gcongr
              _ = (2 * Real.sqrt 5) ^ (D * H_next) := by rw [one_mul, mul_pow]
              _ ≤ (8 : ℝ) ^ (D * H_next) := pow_le_pow_left₀ (by positivity) hbase _
          exact mul_le_mul hc_bd hz_conj (abs_nonneg _) (by positivity)
      _ = (((D + 1) ^ 3 : ℕ) : ℝ) * (P_max : ℝ) * (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next) := by
          rw [Finset.sum_const, Finset.card_univ]
          have hcard : Fintype.card (Idx3 D) = (D + 1) ^ 3 := by simp [Idx3]; ring
          rw [hcard, nsmul_eq_mul]; ring
  have hn_pow : (n : ℝ) ^ (m₁ + m₂) ≤ (n : ℝ) ^ M₀ :=
    pow_le_pow_right₀ (by exact_mod_cast hn) (le_of_lt hm)
  calc 1 ≤ (n : ℝ) ^ (m₁ + m₂) * |bakerPhi n L D p m₁ m₂ h| * |Z.conj| := hliou
    _ = |bakerPhi n L D p m₁ m₂ h| * ((n : ℝ) ^ (m₁ + m₂) * |Z.conj|) := by ring
    _ ≤ |bakerPhi n L D p m₁ m₂ h| *
        ((n : ℝ) ^ M₀ * ((((D + 1) ^ 3 : ℕ) : ℝ) * (P_max : ℝ) *
          (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next))) := by
        gcongr
    _ = |bakerPhi n L D p m₁ m₂ h| *
        ((n : ℝ) ^ M₀ * (((D + 1) ^ 3 : ℕ) : ℝ) * (P_max : ℝ) *
          (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next)) := by ring

private lemma bakerG_sub_bakerPhi_le (n L D M₀ P_max h H_next : ℕ)
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hLn : L ≤ n) (hh : h ≤ H_next)
    (p : Idx3 D → ℤ) (hp : ∀ idx, |p idx| ≤ (P_max : ℤ))
    (hΛ : |((n : ℝ) * Real.log φ - (L : ℝ) * Real.log 2 - Real.log (Real.sqrt 5))| ≤
      Real.exp (-(9 / 20 : ℝ) * (n : ℝ)))
    (hsmall : (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) ≤ 1)
    (a b : ℕ) (hab : a + b < M₀) :
    |bakerG n L D p a b (h : ℝ) - bakerPhi n L D p a b h| ≤
      (((D + 1) ^ 3 : ℕ) : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next) *
        (2 * (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ))) := by
  set Λ : ℝ := (n : ℝ) * Real.log φ - (L : ℝ) * Real.log 2 - Real.log (Real.sqrt 5)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hphi0 : 0 < φ := phi_pos
  have hsqrt50 : 0 < Real.sqrt 5 := sqrt5_pos
  have hexp_eq : ∀ idx : Idx3 D,
      Real.exp (bakerW n L D idx * (h : ℝ)) =
        (φ ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h)) *
          Real.exp (-((idx.1 : ℝ) * (h : ℝ) * Λ / (n : ℝ))) := by
    intro idx
    have hw : bakerW n L D idx * (h : ℝ) =
        (((idx.1 : ℕ) * h : ℕ) : ℝ) * Real.log φ +
        (((idx.2.1 : ℕ) * h : ℕ) : ℝ) * Real.log 2 +
        (((idx.2.2 : ℕ) * h : ℕ) : ℝ) * Real.log (Real.sqrt 5) +
        (-((idx.1 : ℝ) * (h : ℝ) * Λ / (n : ℝ))) := by
      unfold bakerW
      dsimp only [Λ]
      push_cast
      field_simp [hn0]
      ring
    rw [hw, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log hphi0, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hsqrt50]
  unfold bakerG bakerPhi
  rw [← Finset.sum_sub_distrib]
  calc |∑ idx : Idx3 D,
        ((p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ a *
          ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ b * Real.exp (bakerW n L D idx * (h : ℝ)) -
         (p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ a *
          ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ b *
          (φ ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h)))|
      ≤ ∑ idx : Idx3 D,
          |(p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ a *
            ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ b *
            (φ ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h)) *
            (Real.exp (-((idx.1 : ℝ) * (h : ℝ) * Λ / (n : ℝ))) - 1)| := by
        calc _ ≤ ∑ idx : Idx3 D,
              |(p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ a *
                ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ b * Real.exp (bakerW n L D idx * (h : ℝ)) -
               (p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ a *
                ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ b *
                (φ ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = _ := by
              apply Finset.sum_congr rfl; intro idx _
              rw [hexp_eq idx]; congr 1; ring
    _ ≤ ∑ _idx : Idx3 D,
          ((P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next) *
            (2 * (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)))) := by
        apply Finset.sum_le_sum
        intro idx _
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        have hpR : |(p idx : ℝ)| ≤ (P_max : ℝ) := by exact_mod_cast hp idx
        have hβ2 : (L : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hLn)
        have hβ3 : (1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
        have h1_le : (idx.1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ idx.1.isLt
        have h2_le : (idx.2.1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ idx.2.1.isLt
        have h3_le : (idx.2.2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ idx.2.2.isLt
        have hlin1 : |(idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))| ≤ 2 * (D : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        have hlin2 : |(idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))| ≤ 2 * (D : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        have h2D1 : (1 : ℝ) ≤ 2 * (D : ℝ) := by
          have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
          linarith
        have hlin_pow : |((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ a| *
            |((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ b| ≤ (2 * (D : ℝ)) ^ M₀ := by
          rw [abs_pow, abs_pow]
          calc _ ≤ (2 * (D : ℝ)) ^ a * (2 * (D : ℝ)) ^ b :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hlin1 a)
                  (pow_le_pow_left₀ (abs_nonneg _) hlin2 b) (by positivity) (by positivity)
            _ = (2 * (D : ℝ)) ^ (a + b) := (pow_add _ _ _).symm
            _ ≤ (2 * (D : ℝ)) ^ M₀ := pow_le_pow_right₀ h2D1 (le_of_lt hab)
        have hmon : |φ ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h)| ≤
            (8 : ℝ) ^ (D * H_next) := by
          rw [abs_of_pos (by positivity)]
          have hbase : φ * 2 * Real.sqrt 5 ≤ 8 := by
            have h5 : Real.sqrt 5 ≤ 23 / 10 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 10)]
              exact Real.sqrt_le_sqrt (by norm_num)
            have hp' : φ ≤ 17 / 10 := by unfold φ; linarith
            nlinarith
          have hpa : φ ^ ((idx.1 : ℕ) * h) ≤ φ ^ (D * H_next) :=
            pow_le_pow_right₀ (le_of_lt phi_gt_one) (Nat.mul_le_mul (Nat.le_of_lt_succ idx.1.isLt) hh)
          have hpb : (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) ≤ (2 : ℝ) ^ (D * H_next) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (Nat.le_of_lt_succ idx.2.1.isLt) hh)
          have hpc : Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h) ≤ Real.sqrt 5 ^ (D * H_next) :=
            pow_le_pow_right₀ (by linarith [sqrt5_gt_two]) (Nat.mul_le_mul (Nat.le_of_lt_succ idx.2.2.isLt) hh)
          calc φ ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h)
              ≤ φ ^ (D * H_next) * (2 : ℝ) ^ (D * H_next) * Real.sqrt 5 ^ (D * H_next) := by gcongr
            _ = (φ * 2 * Real.sqrt 5) ^ (D * H_next) := by rw [mul_pow, mul_pow]
            _ ≤ (8 : ℝ) ^ (D * H_next) := pow_le_pow_left₀ (by positivity) hbase _
        have hu_le : |-((idx.1 : ℝ) * (h : ℝ) * Λ / (n : ℝ))| ≤
            (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) := by
          rw [abs_neg, abs_div, abs_mul, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (idx.1 : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (h : ℝ)),
              abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
          have hhR : (h : ℝ) ≤ (H_next : ℝ) := by exact_mod_cast hh
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          calc (idx.1 : ℝ) * (h : ℝ) * |Λ| / (n : ℝ)
              ≤ (idx.1 : ℝ) * (h : ℝ) * |Λ| := div_le_self (by positivity) hn1
            _ ≤ (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) := by gcongr
        have hexp_diff : |Real.exp (-((idx.1 : ℝ) * (h : ℝ) * Λ / (n : ℝ))) - 1| ≤
            2 * (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) := by
          calc _ ≤ 2 * |-((idx.1 : ℝ) * (h : ℝ) * Λ / (n : ℝ))| := abs_exp_sub_one_le (le_trans hu_le hsmall)
            _ ≤ 2 * ((D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ))) := by gcongr
            _ = 2 * (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) := by ring
        calc |(p idx : ℝ)| * |((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ a| *
              |((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ b| *
              |φ ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h)| *
              |Real.exp (-((idx.1 : ℝ) * (h : ℝ) * Λ / (n : ℝ))) - 1|
            = |(p idx : ℝ)| *
              (|((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ a| *
                |((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ b|) *
              |φ ^ ((idx.1 : ℕ) * h) * (2 : ℝ) ^ ((idx.2.1 : ℕ) * h) * Real.sqrt 5 ^ ((idx.2.2 : ℕ) * h)| *
              |Real.exp (-((idx.1 : ℝ) * (h : ℝ) * Λ / (n : ℝ))) - 1| := by ring
          _ ≤ (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next) *
              (2 * (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ))) := by gcongr
    _ = (((D + 1) ^ 3 : ℕ) : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next) *
        (2 * (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card (Idx3 D) = (D + 1) ^ 3 := by simp [Idx3]; ring
        rw [hcard, nsmul_eq_mul]; ring

private lemma bakerG_iteratedDeriv_binomial (n L D : ℕ) (p : Idx3 D → ℤ) (m₁ m₂ r : ℕ) (x : ℝ) :
    iteratedDeriv r (bakerG n L D p m₁ m₂) x =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℝ) * Real.log 2 ^ j * Real.log (Real.sqrt 5) ^ (r - j) *
          bakerG n L D p (m₁ + j) (m₂ + (r - j)) x := by
  have h1 := iteratedDeriv_exp_sum Finset.univ
    (fun idx : Idx3 D => (p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁ *
      ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂)
    (bakerW n L D) r x
  change iteratedDeriv r (fun t => ∑ idx : Idx3 D, _) x = _
  rw [h1]
  have hterm : ∀ idx : Idx3 D,
      (p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁ *
        ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂ *
        (bakerW n L D idx) ^ r * Real.exp (bakerW n L D idx * x) =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℝ) * Real.log 2 ^ j * Real.log (Real.sqrt 5) ^ (r - j) *
        ((p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ (m₁ + j) *
          ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ (m₂ + (r - j)) *
          Real.exp (bakerW n L D idx * x)) := by
    intro idx
    unfold bakerW
    rw [add_pow (((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) * Real.log 2)
          (((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) * Real.log (Real.sqrt 5)) r]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, mul_pow, pow_add, pow_add]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold bakerG
  rw [Finset.mul_sum]

private lemma bakerG_deriv_bound (n L D M₀ P_max H_next N : ℕ)
    (hn1 : 1 ≤ n) (hD1 : 1 ≤ D) (hLn : L ≤ n)
    (p : Idx3 D → ℤ) (hp : ∀ idx, |p idx| ≤ (P_max : ℤ))
    (m₁ m₂ : ℕ) (hm0 : m₁ + m₂ < M₀)
    (ξ : ℝ) (hξ : ξ ∈ Set.Icc (1 : ℝ) (H_next : ℝ)) :
    |iteratedDeriv N (bakerG n L D p m₁ m₂) ξ| ≤
      (((D + 1) ^ 3 : ℕ) : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ *
        (4 * (D : ℝ)) ^ N * Real.exp (4 * (D : ℝ) * (H_next : ℝ)) := by
  have hiter := iteratedDeriv_exp_sum Finset.univ
    (fun idx : Idx3 D => (p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁ *
      ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂)
    (bakerW n L D) N ξ
  change |iteratedDeriv N (fun t => ∑ idx : Idx3 D, _) ξ| ≤ _
  rw [hiter]
  have h2D1 : (1 : ℝ) ≤ 2 * (D : ℝ) := by
    have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    linarith
  calc |∑ idx : Idx3 D,
          (p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁ *
            ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂ *
            (bakerW n L D idx) ^ N * Real.exp (bakerW n L D idx * ξ)|
      ≤ ∑ idx : Idx3 D,
          |(p idx : ℝ) * ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁ *
            ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂ *
            (bakerW n L D idx) ^ N * Real.exp (bakerW n L D idx * ξ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _idx : Idx3 D,
          ((P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (4 * (D : ℝ)) ^ N * Real.exp (4 * (D : ℝ) * (H_next : ℝ))) := by
        apply Finset.sum_le_sum
        intro idx _
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hpR : |(p idx : ℝ)| ≤ (P_max : ℝ) := by exact_mod_cast hp idx
        have hβ2 : (L : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hLn)
        have hβ3 : (1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn1)
        have h1_le : (idx.1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ idx.1.isLt
        have h2_le : (idx.2.1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ idx.2.1.isLt
        have h3_le : (idx.2.2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ idx.2.2.isLt
        have hlin1 : |(idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))| ≤ 2 * (D : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          have : (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ)) ≤ (D : ℝ) * 1 :=
            mul_le_mul h1_le hβ2 (by positivity) (by positivity)
          linarith
        have hlin2 : |(idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))| ≤ 2 * (D : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          have : (idx.1 : ℝ) * (1 / (n : ℝ)) ≤ (D : ℝ) * 1 :=
            mul_le_mul h1_le hβ3 (by positivity) (by positivity)
          linarith
        have hlin_pow : |((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁| *
            |((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂| ≤ (2 * (D : ℝ)) ^ M₀ := by
          rw [abs_pow, abs_pow]
          calc _ ≤ (2 * (D : ℝ)) ^ m₁ * (2 * (D : ℝ)) ^ m₂ :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hlin1 m₁)
                  (pow_le_pow_left₀ (abs_nonneg _) hlin2 m₂) (by positivity) (by positivity)
            _ = (2 * (D : ℝ)) ^ (m₁ + m₂) := (pow_add _ _ _).symm
            _ ≤ (2 * (D : ℝ)) ^ M₀ := pow_le_pow_right₀ h2D1 (le_of_lt hm0)
        have hw_nn : 0 ≤ bakerW n L D idx := by
          unfold bakerW
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have : 0 ≤ Real.log (Real.sqrt 5) := Real.log_nonneg (by linarith [sqrt5_gt_two])
          positivity
        have hw_le : bakerW n L D idx ≤ 4 * (D : ℝ) := by
          unfold bakerW
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have hlog5_nn : 0 ≤ Real.log (Real.sqrt 5) := Real.log_nonneg (by linarith [sqrt5_gt_two])
          have ha1 : (idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ)) ≤ 2 * (D : ℝ) := by
            rwa [abs_of_nonneg (by positivity)] at hlin1
          have ha2 : (idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ)) ≤ 2 * (D : ℝ) := by
            rwa [abs_of_nonneg (by positivity)] at hlin2
          calc ((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) * Real.log 2 +
              ((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) * Real.log (Real.sqrt 5)
              ≤ (2 * (D : ℝ)) * Real.log 2 + (2 * (D : ℝ)) * Real.log (Real.sqrt 5) := by gcongr
            _ = (2 * (D : ℝ)) * (Real.log 2 + Real.log (Real.sqrt 5)) := by ring
            _ ≤ (2 * (D : ℝ)) * 2 := by gcongr; exact log_two_add_log_sqrt5_le_two
            _ = 4 * (D : ℝ) := by ring
        have hw_pow : |(bakerW n L D idx) ^ N| ≤ (4 * (D : ℝ)) ^ N := by
          rw [abs_pow, abs_of_nonneg hw_nn]
          exact pow_le_pow_left₀ hw_nn hw_le N
        have hexp_le : Real.exp (bakerW n L D idx * ξ) ≤ Real.exp (4 * (D : ℝ) * (H_next : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hξ0 : 0 ≤ ξ := by linarith [hξ.1]
          exact mul_le_mul hw_le hξ.2 hξ0 (by positivity)
        calc |(p idx : ℝ)| * |((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁| *
              |((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂| *
              |(bakerW n L D idx) ^ N| * Real.exp (bakerW n L D idx * ξ)
            = |(p idx : ℝ)| *
              (|((idx.2.1 : ℝ) + (idx.1 : ℝ) * ((L : ℝ) / (n : ℝ))) ^ m₁| *
                |((idx.2.2 : ℝ) + (idx.1 : ℝ) * (1 / (n : ℝ))) ^ m₂|) *
              |(bakerW n L D idx) ^ N| * Real.exp (bakerW n L D idx * ξ) := by ring
          _ ≤ (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (4 * (D : ℝ)) ^ N * Real.exp (4 * (D : ℝ) * (H_next : ℝ)) := by gcongr
    _ = (((D + 1) ^ 3 : ℕ) : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ *
          (4 * (D : ℝ)) ^ N * Real.exp (4 * (D : ℝ) * (H_next : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card (Idx3 D) = (D + 1) ^ 3 := by simp [Idx3]; ring
        rw [hcard, nsmul_eq_mul]; ring

private lemma baker_log_bounds (n t k : ℕ)
    (ht : 2 ^ 24 ≤ t) (hn_lo : t ^ 60 ≤ n) (hn_hi : n ≤ (2 * t) ^ 60) (hk : k < 11) :
    let H₀ : ℕ := t ^ 2
    let D : ℕ := t ^ 11
    let M₀ : ℕ := 2 ^ 11 * t ^ 15
    let V : ℕ := (D + 1) ^ 3
    let B : ℕ := (2 * n * D) ^ M₀ * 5 * 8 ^ (D * H₀)
    let P_max : ℕ := 3 * V * B
    let H_next : ℕ := t ^ (2 + 3 * (k + 1))
    Real.log (n : ℝ) ≤ 61 * (t : ℝ) ∧
    Real.log (D : ℝ) ≤ 11 * (t : ℝ) ∧
    Real.log (2 * (D : ℝ)) ≤ 12 * (t : ℝ) ∧
    Real.log (2 * (n : ℝ) * (D : ℝ)) ≤ 73 * (t : ℝ) ∧
    Real.log (V : ℝ) ≤ 34 * (t : ℝ) ∧
    Real.log (P_max : ℝ) ≤ 74 * (t : ℝ) * (M₀ : ℝ) + 3 * (D : ℝ) * (H₀ : ℝ) ∧
    Real.log (H_next : ℝ) ≤ 35 * (t : ℝ) ∧
    (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) ≤ 1 := by
  intro H₀ D M₀ V B P_max H_next
  have ht1 : 1 ≤ t := by omega
  have htR : (2 ^ 24 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htR1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn_lo
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have h2nD1 : 1 ≤ 2 * n * D := by nlinarith
  have hV_pos : (0 : ℝ) < (V : ℝ) := by positivity
  have hlog_n : Real.log (n : ℝ) ≤ 61 * (t : ℝ) := by
    have hnR : (n : ℝ) ≤ (2 * (t : ℝ)) ^ 60 := by exact_mod_cast hn_hi
    calc Real.log (n : ℝ) ≤ Real.log ((2 * (t : ℝ)) ^ 60) := Real.log_le_log (by positivity) hnR
      _ = 60 * (Real.log 2 + Real.log (t : ℝ)) := by
          rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)]; push_cast; rfl
      _ ≤ 60 * (1 + (t : ℝ)) := by linarith [log_two_le_one, log_le_self_of_pos (by positivity : (0 : ℝ) < (t : ℝ))]
      _ ≤ 61 * (t : ℝ) := by linarith
  have hlog_D : Real.log (D : ℝ) ≤ 11 * (t : ℝ) := by
    dsimp only [D]; push_cast; rw [Real.log_pow]; push_cast
    linarith [log_le_self_of_pos (by positivity : (0 : ℝ) < (t : ℝ))]
  have hlog_2D : Real.log (2 * (D : ℝ)) ≤ 12 * (t : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [log_two_le_one, hlog_D]
  have hlog_2nD : Real.log (2 * (n : ℝ) * (D : ℝ)) ≤ 73 * (t : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith [log_two_le_one, hlog_n, hlog_D]
  have hlog_V : Real.log (V : ℝ) ≤ 34 * (t : ℝ) := by
    have hV_le : (V : ℝ) ≤ (2 * (D : ℝ)) ^ 3 := by
      dsimp only [V]; push_cast
      have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc Real.log (V : ℝ) ≤ Real.log ((2 * (D : ℝ)) ^ 3) := Real.log_le_log hV_pos hV_le
      _ = 3 * Real.log (2 * (D : ℝ)) := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ 3 * (1 + 11 * (t : ℝ)) := by
          rw [Real.log_mul (by norm_num) (by positivity)]
          linarith [log_two_le_one, hlog_D]
      _ ≤ 34 * (t : ℝ) := by linarith
  have hlog_P : Real.log (P_max : ℝ) ≤ 74 * (t : ℝ) * (M₀ : ℝ) + 3 * (D : ℝ) * (H₀ : ℝ) := by
    have hP_eq : (P_max : ℝ) = 3 * (V : ℝ) * ((2 * (n : ℝ) * (D : ℝ)) ^ M₀ * 5 * (8 : ℝ) ^ (D * H₀)) := by
      dsimp only [P_max, B]; push_cast; ring
    rw [hP_eq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hV_pos),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
        Real.log_pow, Real.log_pow]
    have hM0_ge : (100 : ℝ) ≤ (M₀ : ℝ) := by
      have : 100 ≤ M₀ := by
        dsimp only [M₀]
        calc 100 ≤ 2 ^ 11 * 1 := by norm_num
          _ ≤ 2 ^ 11 * t ^ 15 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
      exact_mod_cast this
    have h1 : (M₀ : ℝ) * Real.log (2 * (n : ℝ) * (D : ℝ)) ≤ (M₀ : ℝ) * (73 * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_2nD (by positivity)
    have h2 : ((D * H₀ : ℕ) : ℝ) * Real.log 8 ≤ ((D * H₀ : ℕ) : ℝ) * 3 :=
      mul_le_mul_of_nonneg_left log_eight_le_three (by positivity)
    have h3 : 4 + 34 * (t : ℝ) ≤ (t : ℝ) * (M₀ : ℝ) := by nlinarith
    push_cast at h2 ⊢
    linarith [log_three_le_two, hlog_V, log_five_le_two]
  have hHnext_le_t35 : H_next ≤ t ^ 35 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlog_Hnext : Real.log (H_next : ℝ) ≤ 35 * (t : ℝ) := by
    have h1 : (H_next : ℝ) ≤ (t : ℝ) ^ 35 := by exact_mod_cast hHnext_le_t35
    calc Real.log (H_next : ℝ) ≤ Real.log ((t : ℝ) ^ 35) := Real.log_le_log (by positivity) h1
      _ = 35 * Real.log (t : ℝ) := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ 35 * (t : ℝ) := by linarith [log_le_self_of_pos (by positivity : (0 : ℝ) < (t : ℝ))]
  have hDH_le_t46 : D * H_next ≤ t ^ 46 := by
    calc D * H_next = t ^ 11 * t ^ (2 + 3 * (k + 1)) := rfl
      _ = t ^ (11 + (2 + 3 * (k + 1))) := (pow_add _ _ _).symm
      _ ≤ t ^ 46 := Nat.pow_le_pow_right (by omega) (by omega)
  have hsmall_eps : (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) ≤ 1 := by
    rw [show -(9 / 20 : ℝ) * (n : ℝ) = -((9 / 20 : ℝ) * (n : ℝ)) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_one (by positivity)]
    have h1 : (D : ℝ) * (H_next : ℝ) ≤ (t : ℝ) ^ 46 := by exact_mod_cast hDH_le_t46
    have h2 : (t : ℝ) ^ 46 ≤ (9 / 20 : ℝ) * (n : ℝ) := by
      have hn_ge : (t : ℝ) ^ 60 ≤ (n : ℝ) := by exact_mod_cast hn_lo
      have ht14 : (3 : ℝ) ≤ (t : ℝ) ^ 14 := by
        calc (3 : ℝ) ≤ (t : ℝ) ^ 1 := by linarith
          _ ≤ (t : ℝ) ^ 14 := pow_le_pow_right₀ htR1 (by norm_num)
      have hmul : (t : ℝ) ^ 46 * (t : ℝ) ^ 14 = (t : ℝ) ^ 60 := by ring
      have h3t : 3 * (t : ℝ) ^ 46 ≤ (t : ℝ) ^ 60 := by
        rw [← hmul, mul_comm (3 : ℝ)]
        exact mul_le_mul_of_nonneg_left ht14 (by positivity)
      linarith
    have h3 : (9 / 20 : ℝ) * (n : ℝ) ≤ Real.exp ((9 / 20 : ℝ) * (n : ℝ)) := by
      linarith [Real.add_one_le_exp ((9 / 20 : ℝ) * (n : ℝ))]
    linarith
  exact ⟨hlog_n, hlog_D, hlog_2D, hlog_2nD, hlog_V, hlog_P, hlog_Hnext, hsmall_eps⟩

private lemma baker_T1_bound (n t k : ℕ)
    (ht : 2 ^ 24 ≤ t) (hn_lo : t ^ 60 ≤ n) (hn_hi : n ≤ (2 * t) ^ 60) (hk : k < 11) :
    let H₀ : ℕ := t ^ 2
    let D : ℕ := t ^ 11
    let M₀ : ℕ := 2 ^ 11 * t ^ 15
    let V : ℕ := (D + 1) ^ 3
    let B : ℕ := (2 * n * D) ^ M₀ * 5 * 8 ^ (D * H₀)
    let P_max : ℕ := 3 * V * B
    let H : ℕ := t ^ (2 + 3 * k)
    let H_next : ℕ := t ^ (2 + 3 * (k + 1))
    let Mp : ℕ := 2 ^ (11 - (k + 1)) * t ^ 15
    let N : ℕ := H * Mp
    let D_low : ℝ := (n : ℝ) ^ M₀ * (V : ℝ) * (P_max : ℝ) * (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next)
    let C_deriv : ℝ := (V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (4 * (D : ℝ)) ^ N * Real.exp (4 * (D : ℝ) * (H_next : ℝ))
    let T1 : ℝ := (C_deriv / (N.factorial : ℝ)) * (H_next : ℝ) ^ N
    3 * T1 * D_low < 1 := by
  intro H₀ D M₀ V B P_max H H_next Mp N D_low C_deriv T1
  obtain ⟨hlog_n, _, hlog_2D, hlog_2nD, hlog_V, hlog_P, _, _⟩ := baker_log_bounds n t k ht hn_lo hn_hi hk
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn_lo
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have h2nD1 : 1 ≤ 2 * n * D := by nlinarith
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hMp1 : 1 ≤ Mp := Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have hB1 : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ h2nD1) (by norm_num)) (Nat.one_le_pow _ _ (by norm_num))
  have hP_pos : (0 : ℝ) < (P_max : ℝ) := by
    have : 1 ≤ P_max := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ (by omega))) hB1
    exact_mod_cast this
  have hC_pos : 0 < C_deriv := by positivity
  have hD_low_pos : 0 < D_low := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfac := factorial_ge_pow_div_exp N
  have hT1_ub : T1 ≤ (4 * Real.exp 1 * (D : ℝ) * (H_next : ℝ) / (N : ℝ)) ^ N *
      ((V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * Real.exp (4 * (D : ℝ) * (H_next : ℝ))) := by
    dsimp only [T1, C_deriv]
    have hdiv : C_deriv / (N.factorial : ℝ) ≤ C_deriv / ((N : ℝ) / Real.exp 1) ^ N :=
      div_le_div_of_nonneg_left (le_of_lt hC_pos) (by positivity) hfac
    calc _ ≤ (V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (4 * (D : ℝ)) ^ N *
            Real.exp (4 * (D : ℝ) * (H_next : ℝ)) / ((N : ℝ) / Real.exp 1) ^ N * (H_next : ℝ) ^ N :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (4 * Real.exp 1 * (D : ℝ) * (H_next : ℝ) / (N : ℝ)) ^ N *
          ((V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * Real.exp (4 * (D : ℝ) * (H_next : ℝ))) := by
          rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow]
          field_simp [ne_of_gt hN_pos, ne_of_gt (Real.exp_pos 1)]
          ring
  have hratio_le : 4 * Real.exp 1 * (D : ℝ) * (H_next : ℝ) / (N : ℝ) ≤ Real.exp (-1) := by
    have h36 : 36 * (D * H_next) ≤ N := by
      have hDH_eq : D * H_next = t ^ (16 + 3 * k) := by
        dsimp only [D, H_next]; rw [← pow_add]; congr 1; omega
      have hN_ge : t ^ (17 + 3 * k) ≤ N := by
        dsimp only [N, H, Mp]
        have h1 : 1 ≤ 2 ^ (11 - (k + 1)) := Nat.one_le_pow _ _ (by norm_num)
        calc t ^ (17 + 3 * k) = t ^ (2 + 3 * k) * (1 * t ^ 15) := by rw [one_mul, ← pow_add]; congr 1; omega
          _ ≤ t ^ (2 + 3 * k) * (2 ^ (11 - (k + 1)) * t ^ 15) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      rw [hDH_eq]
      calc 36 * t ^ (16 + 3 * k) ≤ t * t ^ (16 + 3 * k) := Nat.mul_le_mul_right _ (by omega)
        _ = t ^ (17 + 3 * k) := by rw [← pow_succ']; congr 1; omega
        _ ≤ N := hN_ge
    have h36R : 36 * ((D : ℝ) * (H_next : ℝ)) ≤ (N : ℝ) := by exact_mod_cast h36
    rw [div_le_iff₀ hN_pos, Real.exp_neg]
    have hinv : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) exp_one_le_three
    have h1 : 4 * Real.exp 1 * (D : ℝ) * (H_next : ℝ) ≤ 12 * ((D : ℝ) * (H_next : ℝ)) := by
      calc 4 * Real.exp 1 * (D : ℝ) * (H_next : ℝ) = (4 * Real.exp 1) * ((D : ℝ) * (H_next : ℝ)) := by ring
        _ ≤ 12 * ((D : ℝ) * (H_next : ℝ)) := mul_le_mul_of_nonneg_right (by linarith [exp_one_le_three]) (by positivity)
    have h2 : (1 / 3 : ℝ) * (N : ℝ) ≤ (Real.exp 1)⁻¹ * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hinv (le_of_lt hN_pos)
    linarith
  have hpow_exp : (4 * Real.exp 1 * (D : ℝ) * (H_next : ℝ) / (N : ℝ)) ^ N ≤ Real.exp (-(N : ℝ)) := by
    calc _ ≤ (Real.exp (-1)) ^ N := pow_le_pow_left₀ (by positivity) hratio_le N
      _ = Real.exp (-(N : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  let U1 : ℝ := 3 * Real.exp (-(N : ℝ)) *
      ((V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * Real.exp (4 * (D : ℝ) * (H_next : ℝ))) * D_low
  have h3T1_le : 3 * T1 * D_low ≤ U1 := by
    have hstep : T1 ≤ Real.exp (-(N : ℝ)) *
        ((V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * Real.exp (4 * (D : ℝ) * (H_next : ℝ))) :=
      le_trans hT1_ub (mul_le_mul_of_nonneg_right hpow_exp (by positivity))
    dsimp only [U1]
    have h3D : 0 ≤ 3 * D_low := by positivity
    have := mul_le_mul_of_nonneg_left hstep h3D
    linarith
  have hlog_U1 : Real.log U1 < 0 := by
    dsimp only [U1, D_low]
    have hU1_eq : 3 * Real.exp (-(N : ℝ)) *
        ((V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * Real.exp (4 * (D : ℝ) * (H_next : ℝ))) *
        ((n : ℝ) ^ M₀ * (V : ℝ) * (P_max : ℝ) * (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next)) =
        Real.exp (-(N : ℝ) + 4 * (D : ℝ) * (H_next : ℝ)) *
        (3 * (V : ℝ) ^ 2 * (P_max : ℝ) ^ 2 * (2 * (D : ℝ)) ^ M₀ * (n : ℝ) ^ M₀ *
          (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next)) := by
      rw [Real.exp_add]; ring
    rw [hU1_eq, Real.log_mul (by positivity) (by positivity), Real.log_exp,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have hH0_leR : (H₀ : ℝ) ≤ (H_next : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ t) (by omega : 2 ≤ 2 + 3 * (k + 1)))
    have hDH0_le : (D : ℝ) * (H₀ : ℝ) ≤ (D : ℝ) * (H_next : ℝ) :=
      mul_le_mul_of_nonneg_left hH0_leR (by positivity)
    have hm1 : (M₀ : ℝ) * Real.log (2 * (D : ℝ)) ≤ (M₀ : ℝ) * (12 * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_2D (by positivity)
    have hm2 : (M₀ : ℝ) * Real.log (n : ℝ) ≤ (M₀ : ℝ) * (61 * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_n (by positivity)
    have hm3 : (M₀ : ℝ) * Real.log (2 * (n : ℝ) * (D : ℝ)) ≤ (M₀ : ℝ) * (73 * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_2nD (by positivity)
    have hm4 : (D : ℝ) * (H_next : ℝ) * Real.log 8 ≤ (D : ℝ) * (H_next : ℝ) * 3 :=
      mul_le_mul_of_nonneg_left log_eight_le_three (by positivity)
    have h70 : 2 + 68 * (t : ℝ) ≤ 6 * (t : ℝ) * (M₀ : ℝ) := by
      have hM0_ge20 : (20 : ℝ) ≤ (M₀ : ℝ) := by
        have : 20 ≤ M₀ := by
          dsimp only [M₀]
          calc 20 ≤ 2 ^ 11 * 1 := by norm_num
            _ ≤ 2 ^ 11 * t ^ 15 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
        exact_mod_cast this
      have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      have htm : 20 * (t : ℝ) ≤ (t : ℝ) * (M₀ : ℝ) := by
        rw [mul_comm (20 : ℝ)]; exact mul_le_mul_of_nonneg_left hM0_ge20 (by positivity)
      linarith
    have hN_beats : 300 * (t : ℝ) * (M₀ : ℝ) + 13 * (D : ℝ) * (H_next : ℝ) < (N : ℝ) := by
      have hnat : 300 * t * M₀ + 13 * (D * H_next) < N := by
        have h1 : 300 * t * M₀ ≤ 614400 * t ^ (16 + 3 * k) := by
          dsimp only [M₀]
          calc 300 * t * (2 ^ 11 * t ^ 15) = 614400 * t ^ 16 := by ring
            _ ≤ 614400 * t ^ (16 + 3 * k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : D * H_next = t ^ (16 + 3 * k) := by
          dsimp only [D, H_next]; rw [← pow_add]; congr 1; omega
        have h3 : t ^ (17 + 3 * k) ≤ N := by
          dsimp only [N, H, Mp]
          have h1' : 1 ≤ 2 ^ (11 - (k + 1)) := Nat.one_le_pow _ _ (by norm_num)
          calc t ^ (17 + 3 * k) = t ^ (2 + 3 * k) * (1 * t ^ 15) := by rw [one_mul, ← pow_add]; congr 1; omega
            _ ≤ t ^ (2 + 3 * k) * (2 ^ (11 - (k + 1)) * t ^ 15) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1')
        rw [h2]
        calc 300 * t * M₀ + 13 * t ^ (16 + 3 * k)
            ≤ 614400 * t ^ (16 + 3 * k) + 13 * t ^ (16 + 3 * k) := Nat.add_le_add_right h1 _
          _ = 614413 * t ^ (16 + 3 * k) := by ring
          _ < t * t ^ (16 + 3 * k) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
          _ = t ^ (17 + 3 * k) := by rw [← pow_succ']; congr 1; omega
          _ ≤ N := h3
      have hnat' : 300 * t * M₀ + 13 * D * H_next < N := by rw [mul_assoc 13]; exact hnat
      exact_mod_cast hnat'
    linarith [log_three_le_two, hlog_V, hlog_P]
  have hU1_lt : U1 < 1 := by
    have hU1_pos : 0 < U1 := by dsimp only [U1]; positivity
    rw [← Real.exp_log hU1_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hlog_U1
  linarith

private lemma baker_T2_bound (n t k : ℕ)
    (ht : 2 ^ 24 ≤ t) (hn_lo : t ^ 60 ≤ n) (hn_hi : n ≤ (2 * t) ^ 60) (hk : k < 11) :
    let H₀ : ℕ := t ^ 2
    let D : ℕ := t ^ 11
    let M₀ : ℕ := 2 ^ 11 * t ^ 15
    let V : ℕ := (D + 1) ^ 3
    let B : ℕ := (2 * n * D) ^ M₀ * 5 * 8 ^ (D * H₀)
    let P_max : ℕ := 3 * V * B
    let H : ℕ := t ^ (2 + 3 * k)
    let H_next : ℕ := t ^ (2 + 3 * (k + 1))
    let Mp : ℕ := 2 ^ (11 - (k + 1)) * t ^ 15
    let N : ℕ := H * Mp
    let D_low : ℝ := (n : ℝ) ^ M₀ * (V : ℝ) * (P_max : ℝ) * (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next)
    let δ : ℝ := (V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next) *
      (2 * (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)))
    let ε : ℝ := (2 : ℝ) ^ M₀ * δ
    let T2 : ℝ := (H : ℝ) * (Mp : ℝ) ^ 2 * (2 * (H_next : ℝ)) ^ N * ε
    (3 * T2 * D_low < 1) ∧ (δ ≤ T2) := by
  intro H₀ D M₀ V B P_max H H_next Mp N D_low δ ε T2
  obtain ⟨hlog_n, hlog_D, hlog_2D, hlog_2nD, hlog_V, hlog_P, hlog_Hnext, _⟩ :=
    baker_log_bounds n t k ht hn_lo hn_hi hk
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn_lo
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have h2nD1 : 1 ≤ 2 * n * D := by nlinarith
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hMp1 : 1 ≤ Mp := Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have hB1 : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ h2nD1) (by norm_num)) (Nat.one_le_pow _ _ (by norm_num))
  have hP_pos : (0 : ℝ) < (P_max : ℝ) := by
    have : 1 ≤ P_max := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ (by omega))) hB1
    exact_mod_cast this
  have hHR : (H : ℝ) ≤ (H_next : ℝ) := by exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ t) (by omega : 2 + 3 * k ≤ 2 + 3 * (k + 1)))
  have hDH_le_t46 : D * H_next ≤ t ^ 46 := by
    calc D * H_next = t ^ 11 * t ^ (2 + 3 * (k + 1)) := rfl
      _ = t ^ (11 + (2 + 3 * (k + 1))) := (pow_add _ _ _).symm
      _ ≤ t ^ 46 := Nat.pow_le_pow_right (by omega) (by omega)
  have hT2_lt : 3 * T2 * D_low < 1 := by
    have hlog_T2 : Real.log (3 * T2 * D_low) < 0 := by
      have hT2_eq : 3 * T2 * D_low =
          Real.exp (-(9 / 20 : ℝ) * (n : ℝ)) *
          (3 * (H : ℝ) * (Mp : ℝ) ^ 2 * (2 * (H_next : ℝ)) ^ N * (2 : ℝ) ^ M₀ *
            (V : ℝ) ^ 2 * (P_max : ℝ) ^ 2 * (2 * (D : ℝ)) ^ M₀ * (n : ℝ) ^ M₀ *
            (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (2 * (D * H_next)) * (2 * (D : ℝ) * (H_next : ℝ))) := by
        dsimp only [T2, ε, δ, D_low]
        rw [show (8 : ℝ) ^ (2 * (D * H_next)) = (8 : ℝ) ^ (D * H_next) * (8 : ℝ) ^ (D * H_next) by
          rw [two_mul, pow_add]]
        ring
      rw [hT2_eq, Real.log_mul (by positivity) (by positivity), Real.log_exp,
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      have htR : (2 ^ 24 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hlog_H : Real.log (H : ℝ) ≤ 35 * (t : ℝ) :=
        le_trans (Real.log_le_log (by positivity) hHR) hlog_Hnext
      have hlog_Mp : Real.log (Mp : ℝ) ≤ 26 * (t : ℝ) := by
        have hMp_le : (Mp : ℝ) ≤ (2 : ℝ) ^ 11 * (t : ℝ) ^ 15 := by
          exact_mod_cast (Nat.mul_le_mul_right (t ^ 15) (Nat.pow_le_pow_right (by norm_num) (by omega : 11 - (k + 1) ≤ 11)))
        calc Real.log (Mp : ℝ) ≤ Real.log ((2 : ℝ) ^ 11 * (t : ℝ) ^ 15) := Real.log_le_log (by positivity) hMp_le
          _ = 11 * Real.log 2 + 15 * Real.log (t : ℝ) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; rfl
          _ ≤ 11 * 1 + 15 * (t : ℝ) := by linarith [log_two_le_one, log_le_self_of_pos (by positivity : (0 : ℝ) < (t : ℝ))]
          _ ≤ 26 * (t : ℝ) := by linarith
      have hlog_2Hnext : Real.log (2 * (H_next : ℝ)) ≤ 36 * (t : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        linarith [log_two_le_one, hlog_Hnext]
      have hlog_2DHnext : Real.log (2 * (D : ℝ) * (H_next : ℝ)) ≤ 47 * (t : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
        linarith [log_two_le_one, hlog_D, hlog_Hnext]
      have hH0_leR : (H₀ : ℝ) ≤ (H_next : ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ t) (by omega : 2 ≤ 2 + 3 * (k + 1)))
      have hDH0_le : (D : ℝ) * (H₀ : ℝ) ≤ (D : ℝ) * (H_next : ℝ) :=
        mul_le_mul_of_nonneg_left hH0_leR (by positivity)
      have hm0 : (N : ℝ) * Real.log (2 * (H_next : ℝ)) ≤ (N : ℝ) * (36 * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_2Hnext (by positivity)
      have hm1 : (M₀ : ℝ) * Real.log 2 ≤ (M₀ : ℝ) * (t : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [log_two_le_one]) (by positivity)
      have hm2 : (M₀ : ℝ) * Real.log (2 * (D : ℝ)) ≤ (M₀ : ℝ) * (12 * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_2D (by positivity)
      have hm3 : (M₀ : ℝ) * Real.log (n : ℝ) ≤ (M₀ : ℝ) * (61 * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_n (by positivity)
      have hm4 : (M₀ : ℝ) * Real.log (2 * (n : ℝ) * (D : ℝ)) ≤ (M₀ : ℝ) * (73 * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_2nD (by positivity)
      have hm5 : 2 * ((D : ℝ) * (H_next : ℝ)) * Real.log 8 ≤ 2 * ((D : ℝ) * (H_next : ℝ)) * 3 :=
        mul_le_mul_of_nonneg_left log_eight_le_three (by positivity)
      have h204 : 2 + 202 * (t : ℝ) ≤ 10 * (t : ℝ) * (M₀ : ℝ) := by
        have hM0_ge30 : (30 : ℝ) ≤ (M₀ : ℝ) := by
          have : 30 ≤ M₀ := by
            dsimp only [M₀]
            calc 30 ≤ 2 ^ 11 * 1 := by norm_num
              _ ≤ 2 ^ 11 * t ^ 15 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
          exact_mod_cast this
        have htm : 30 * (t : ℝ) ≤ (t : ℝ) * (M₀ : ℝ) := by
          rw [mul_comm (30 : ℝ)]; exact mul_le_mul_of_nonneg_left hM0_ge30 (by positivity)
        linarith
      have hN_le : N ≤ 2 ^ 10 * t ^ 47 := by
        dsimp only [N, H, Mp]
        calc t ^ (2 + 3 * k) * (2 ^ (11 - (k + 1)) * t ^ 15)
            = 2 ^ (11 - (k + 1)) * t ^ (17 + 3 * k) := by rw [← mul_assoc, mul_comm (t ^ (2 + 3 * k)), mul_assoc, ← pow_add]; congr 2; omega
          _ ≤ 2 ^ 10 * t ^ 47 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_le_pow_right (by omega) (by omega))
      have hbeats : 36 * (t : ℝ) * (N : ℝ) + 305 * (t : ℝ) * (M₀ : ℝ) + 12 * (D : ℝ) * (H_next : ℝ) <
          (9 / 20 : ℝ) * (n : ℝ) := by
        have hnat : 20 * (36 * t * N + 305 * t * M₀ + 12 * (D * H_next)) < 9 * t ^ 60 := by
          have h1 : 36 * t * N ≤ 36864 * t ^ 48 := by
            calc 36 * t * N ≤ 36 * t * (2 ^ 10 * t ^ 47) := Nat.mul_le_mul_left _ hN_le
              _ = 36864 * t ^ 48 := by ring
          have h2 : 305 * t * M₀ ≤ 624640 * t ^ 48 := by
            dsimp only [M₀]
            calc 305 * t * (2 ^ 11 * t ^ 15) = 624640 * t ^ 16 := by ring
              _ ≤ 624640 * t ^ 48 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
          have h3 : 12 * (D * H_next) ≤ 12 * t ^ 48 := by
            calc 12 * (D * H_next) ≤ 12 * t ^ 46 := Nat.mul_le_mul_left _ hDH_le_t46
              _ ≤ 12 * t ^ 48 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
          have h4 : 20 * (36864 + 624640 + 12) < 9 * t ^ 12 := by
            have ht12 : 2 ^ 24 ≤ t ^ 12 := le_trans ht (Nat.le_self_pow (by norm_num) t)
            omega
          calc 20 * (36 * t * N + 305 * t * M₀ + 12 * (D * H_next))
              ≤ 20 * (36864 * t ^ 48 + 624640 * t ^ 48 + 12 * t ^ 48) := Nat.mul_le_mul_left _ (by omega)
            _ = (20 * (36864 + 624640 + 12)) * t ^ 48 := by ring
            _ < (9 * t ^ 12) * t ^ 48 := Nat.mul_lt_mul_of_pos_right h4 (Nat.pow_pos (by omega))
            _ = 9 * t ^ 60 := by ring
        have hnatR : (20 : ℝ) * (36 * (t : ℝ) * (N : ℝ) + 305 * (t : ℝ) * (M₀ : ℝ) + 12 * ((D : ℝ) * (H_next : ℝ))) <
            9 * (t : ℝ) ^ 60 := by exact_mod_cast hnat
        have hnR : (t : ℝ) ^ 60 ≤ (n : ℝ) := by exact_mod_cast hn_lo
        linarith
      linarith [log_three_le_two, hlog_H, hlog_Mp, hlog_V, hlog_P, hlog_2DHnext]
    have hT2_pos : 0 < 3 * T2 * D_low := by positivity
    rw [← Real.exp_log hT2_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hlog_T2
  have hδ_le_T2 : δ ≤ T2 := by
    dsimp only [T2, ε]
    have ha : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    have hb : (1 : ℝ) ≤ (Mp : ℝ) := by exact_mod_cast hMp1
    have hc : (1 : ℝ) ≤ (2 * (H_next : ℝ)) ^ N := one_le_pow₀ (by linarith)
    have hd : (1 : ℝ) ≤ (2 : ℝ) ^ M₀ := one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ (H : ℝ) * (Mp : ℝ) ^ 2 * (2 * (H_next : ℝ)) ^ N * (2 : ℝ) ^ M₀ := by
      have hMp2 : (1 : ℝ) ≤ (Mp : ℝ) ^ 2 := one_le_pow₀ hb
      have hab : (1 : ℝ) ≤ (H : ℝ) * (Mp : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le ha hMp2
      have habc : (1 : ℝ) ≤ (H : ℝ) * (Mp : ℝ) ^ 2 * (2 * (H_next : ℝ)) ^ N :=
        one_le_mul_of_one_le_of_one_le hab hc
      exact one_le_mul_of_one_le_of_one_le habc hd
    have hδ_nn : 0 ≤ δ := by positivity
    calc δ = 1 * δ := (one_mul δ).symm
      _ ≤ ((H : ℝ) * (Mp : ℝ) ^ 2 * (2 * (H_next : ℝ)) ^ N * (2 : ℝ) ^ M₀) * δ :=
        mul_le_mul_of_nonneg_right h1 hδ_nn
      _ = (H : ℝ) * (Mp : ℝ) ^ 2 * (2 * (H_next : ℝ)) ^ N * ((2 : ℝ) ^ M₀ * δ) := by ring
  exact ⟨hT2_lt, hδ_le_T2⟩

private lemma baker_extrap_step (n L t k : ℕ)
    (ht : 2 ^ 24 ≤ t) (hn_lo : t ^ 60 ≤ n) (hn_hi : n ≤ (2 * t) ^ 60) (hLn : L ≤ n)
    (hk : k < 11)
    (hΛ : |((n : ℝ) * Real.log φ - (L : ℝ) * Real.log 2 - Real.log (Real.sqrt 5))| ≤
      Real.exp (-(9 / 20 : ℝ) * (n : ℝ)))
    (p : Idx3 (t ^ 11) → ℤ)
    (hp : ∀ idx, |p idx| ≤ ((3 * (t ^ 11 + 1) ^ 3 * ((2 * n * t ^ 11) ^ (2 ^ 11 * t ^ 15) * 5 * 8 ^ (t ^ 11 * t ^ 2)) : ℕ) : ℤ))
    (hprev : ∀ h ∈ Finset.Icc 1 (t ^ (2 + 3 * k)), ∀ m₁ m₂ : ℕ, m₁ + m₂ < 2 ^ (11 - k) * t ^ 15 →
      bakerPhi n L (t ^ 11) p m₁ m₂ h = 0) :
    ∀ h' ∈ Finset.Icc 1 (t ^ (2 + 3 * (k + 1))), ∀ m₁ m₂ : ℕ, m₁ + m₂ < 2 ^ (11 - (k + 1)) * t ^ 15 →
      bakerPhi n L (t ^ 11) p m₁ m₂ h' = 0 := by
  let H₀ : ℕ := t ^ 2
  let D : ℕ := t ^ 11
  let M₀ : ℕ := 2 ^ 11 * t ^ 15
  let V : ℕ := (D + 1) ^ 3
  let B : ℕ := (2 * n * D) ^ M₀ * 5 * 8 ^ (D * H₀)
  let P_max : ℕ := 3 * V * B
  let H : ℕ := t ^ (2 + 3 * k)
  let H_next : ℕ := t ^ (2 + 3 * (k + 1))
  let Mp : ℕ := 2 ^ (11 - (k + 1)) * t ^ 15
  let N : ℕ := H * Mp
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn_lo
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hMp1 : 1 ≤ Mp := Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have hH_le_Hnext : H ≤ H_next := Nat.pow_le_pow_right (by omega) (by omega)
  have hM_eq : 2 * Mp = 2 ^ (11 - k) * t ^ 15 := by
    dsimp only [Mp]
    have hexp : 11 - k = (11 - (k + 1)) + 1 := by omega
    rw [hexp, pow_succ']; ring
  have hMp_le_M0 : Mp ≤ M₀ := by
    dsimp only [Mp, M₀]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsmall_eps := (baker_log_bounds n t k ht hn_lo hn_hi hk).2.2.2.2.2.2.2
  have hT1_lt := baker_T1_bound n t k ht hn_lo hn_hi hk
  obtain ⟨hT2_lt, hδ_le_T2⟩ := baker_T2_bound n t k ht hn_lo hn_hi hk
  let D_low : ℝ := (n : ℝ) ^ M₀ * (V : ℝ) * (P_max : ℝ) * (2 * (n : ℝ) * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next)
  let δ : ℝ := (V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (8 : ℝ) ^ (D * H_next) *
    (2 * (D : ℝ) * (H_next : ℝ) * Real.exp (-(9 / 20 : ℝ) * (n : ℝ)))
  let ε : ℝ := (2 : ℝ) ^ M₀ * δ
  let C_deriv : ℝ := (V : ℝ) * (P_max : ℝ) * (2 * (D : ℝ)) ^ M₀ * (4 * (D : ℝ)) ^ N * Real.exp (4 * (D : ℝ) * (H_next : ℝ))
  let T1 : ℝ := (C_deriv / (N.factorial : ℝ)) * (H_next : ℝ) ^ N
  let T2 : ℝ := (H : ℝ) * (Mp : ℝ) ^ 2 * (2 * (H_next : ℝ)) ^ N * ε
  have h2nD1 : 1 ≤ 2 * n * D := by nlinarith
  have hP_nn : (0 : ℝ) ≤ (P_max : ℝ) := by positivity
  have hδ_nn : 0 ≤ δ := by positivity
  have hε_nn : 0 ≤ ε := by positivity
  have hC_nn : 0 ≤ C_deriv := by positivity
  have hD_low_nn : 0 ≤ D_low := by positivity
  intro h' hh' m₁ m₂ hm
  by_contra hne
  have hm0 : m₁ + m₂ < M₀ := lt_of_lt_of_le hm hMp_le_M0
  have hh'1 : (1 : ℝ) ≤ (h' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh').1
  have hh'2 : (h' : ℝ) ≤ (H_next : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh').2
  have hliou := baker_liouville n L D M₀ P_max h' H_next hn1 hD1 hLn (Finset.mem_Icc.mp hh').2 p hp m₁ m₂ hm0 hne
  have h_small : ∀ h ∈ Finset.Icc 1 H, ∀ r < Mp, |iteratedDeriv r (bakerG n L D p m₁ m₂) (h : ℝ)| ≤ ε := by
    intro h hh r hr
    rw [bakerG_iteratedDeriv_binomial]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog5_nn : 0 ≤ Real.log (Real.sqrt 5) := Real.log_nonneg (by linarith [sqrt5_gt_two])
    calc |∑ j ∈ Finset.range (r + 1),
            (Nat.choose r j : ℝ) * Real.log 2 ^ j * Real.log (Real.sqrt 5) ^ (r - j) *
              bakerG n L D p (m₁ + j) (m₂ + (r - j)) (h : ℝ)|
        ≤ ∑ j ∈ Finset.range (r + 1),
            |(Nat.choose r j : ℝ) * Real.log 2 ^ j * Real.log (Real.sqrt 5) ^ (r - j) *
              bakerG n L D p (m₁ + j) (m₂ + (r - j)) (h : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (r + 1),
            (Nat.choose r j : ℝ) * Real.log 2 ^ j * Real.log (Real.sqrt 5) ^ (r - j) * δ := by
          apply Finset.sum_le_sum
          intro j hj
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsum_deg : (m₁ + j) + (m₂ + (r - j)) < 2 ^ (11 - k) * t ^ 15 := by omega
          have hsum_M0 : (m₁ + j) + (m₂ + (r - j)) < M₀ := by
            calc _ < 2 * Mp := by omega
              _ = 2 ^ (11 - k) * t ^ 15 := hM_eq
              _ ≤ 2 ^ 11 * t ^ 15 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hphi0 := hprev h hh (m₁ + j) (m₂ + (r - j)) hsum_deg
          have hdiff := bakerG_sub_bakerPhi_le n L D M₀ P_max h H_next hn1 hD1 hLn
            (le_trans (Finset.mem_Icc.mp hh).2 hH_le_Hnext) p hp hΛ hsmall_eps (m₁ + j) (m₂ + (r - j)) hsum_M0
          rw [hphi0, sub_zero] at hdiff
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (Real.log 2 + Real.log (Real.sqrt 5)) ^ r * δ := by
          rw [← Finset.sum_mul, add_pow]
          congr 1
          apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ (2 : ℝ) ^ M₀ * δ := by
          have hpow1 : (Real.log 2 + Real.log (Real.sqrt 5)) ^ r ≤ (2 : ℝ) ^ r :=
            pow_le_pow_left₀ (by positivity) log_two_add_log_sqrt5_le_two r
          have hpow2 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ M₀ :=
            pow_le_pow_right₀ (by norm_num) (le_trans (le_of_lt hr) hMp_le_M0)
          exact mul_le_mul_of_nonneg_right (le_trans hpow1 hpow2) hδ_nn
  have h_deriv : ∀ ξ ∈ Set.Icc (1 : ℝ) (H_next : ℝ),
      |iteratedDeriv N (bakerG n L D p m₁ m₂) ξ| ≤ C_deriv :=
    fun ξ hξ => bakerG_deriv_bound n L D M₀ P_max H_next N hn1 hD1 hLn p hp m₁ m₂ hm0 ξ hξ
  have h_diff : ∀ r, Differentiable ℝ (iteratedDeriv r (bakerG n L D p m₁ m₂)) :=
    differentiable_iteratedDeriv_exp_sum Finset.univ _ _
  have hHR : (H : ℝ) ≤ (H_next : ℝ) := by exact_mod_cast hH_le_Hnext
  have h_hermite := hermite_rolle_bound H Mp hH1 hMp1 (bakerG n L D p m₁ m₂) h_diff
    (h' : ℝ) (H_next : ℝ) hh'1 hh'2 hHR ε C_deriv hε_nn hC_nn h_small h_deriv
  have h_g_sub := bakerG_sub_bakerPhi_le n L D M₀ P_max h' H_next hn1 hD1 hLn (Finset.mem_Icc.mp hh').2 p hp hΛ hsmall_eps m₁ m₂ hm0
  have hPhi_le : |bakerPhi n L D p m₁ m₂ h'| ≤ T1 + T2 + δ := by
    calc |bakerPhi n L D p m₁ m₂ h'|
        = |bakerG n L D p m₁ m₂ (h' : ℝ) - (bakerG n L D p m₁ m₂ (h' : ℝ) - bakerPhi n L D p m₁ m₂ h')| := by ring_nf
      _ ≤ |bakerG n L D p m₁ m₂ (h' : ℝ)| + |bakerG n L D p m₁ m₂ (h' : ℝ) - bakerPhi n L D p m₁ m₂ h'| := abs_sub _ _
      _ ≤ (T1 + T2) + δ := add_le_add h_hermite h_g_sub
  have hT1' : 3 * T1 * D_low < 1 := hT1_lt
  have hT2' : 3 * T2 * D_low < 1 := hT2_lt
  have hδ' : δ ≤ T2 := hδ_le_T2
  have hliou' : 1 ≤ |bakerPhi n L D p m₁ m₂ h'| * D_low := hliou
  have hprod : |bakerPhi n L D p m₁ m₂ h'| * D_low ≤ (T1 + T2 + δ) * D_low :=
    mul_le_mul_of_nonneg_right hPhi_le hD_low_nn
  have hδD : δ * D_low ≤ T2 * D_low := mul_le_mul_of_nonneg_right hδ' hD_low_nn
  linarith

/-! ### Section 7: Baker Contradiction and Main Finiteness Theorem -/

private lemma baker_contradiction (n L t : ℕ)
    (ht : 2 ^ 24 ≤ t) (hn_lo : t ^ 60 ≤ n) (hn_hi : n ≤ (2 * t) ^ 60) (hLn : L ≤ n)
    (hΛ : |((n : ℝ) * Real.log φ - (L : ℝ) * Real.log 2 - Real.log (Real.sqrt 5))| ≤
      Real.exp (-(9 / 20 : ℝ) * (n : ℝ))) : False := by
  obtain ⟨p, hp_ne, hp_bd, hp_init⟩ := baker_siegel n L t ht hn_lo hLn
  have h_ind : ∀ k ≤ 11,
      ∀ h ∈ Finset.Icc 1 (t ^ (2 + 3 * k)), ∀ m₁ m₂ : ℕ, m₁ + m₂ < 2 ^ (11 - k) * t ^ 15 →
        bakerPhi n L (t ^ 11) p m₁ m₂ h = 0 := by
    intro k hk
    induction k with
    | zero => simpa using hp_init
    | succ k ih =>
      exact baker_extrap_step n L t k ht hn_lo hn_hi hLn (by omega) hΛ p hp_bd (ih (by omega))
  have hfinal := h_ind 11 (le_refl 11)
  apply vandermonde_contradiction (t ^ 11) p hp_ne
  intro h hh1 hh2
  have hV_le : (t ^ 11 + 1) ^ 3 ≤ t ^ (2 + 3 * 11) := by
    have h1 : t ^ 11 + 1 ≤ 2 * t ^ 11 := by
      have : 1 ≤ t ^ 11 := Nat.one_le_pow _ _ (by omega)
      omega
    calc (t ^ 11 + 1) ^ 3 ≤ (2 * t ^ 11) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = 8 * t ^ 33 := by ring
      _ ≤ t ^ 2 * t ^ 33 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = t ^ (2 + 3 * 11) := by ring
  have h00 := hfinal h (Finset.mem_Icc.mpr ⟨hh1, le_trans hh2 hV_le⟩) 0 0
    (by simp; exact Nat.pow_pos (by omega))
  unfold bakerPhi at h00
  convert h00 using 1
  apply Finset.sum_congr rfl
  intro idx _
  simp only [pow_zero, mul_one, mul_pow, ← pow_mul]

private lemma exists_t_of_ge (n : ℕ) (hn : (2 ^ 24) ^ 60 ≤ n) :
    ∃ t : ℕ, 2 ^ 24 ≤ t ∧ t ^ 60 ≤ n ∧ n ≤ (2 * t) ^ 60 := by
  have hex : ∃ s : ℕ, n < (s + 1) ^ 60 := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by norm_num) (n + 1))⟩
  let t := Nat.find hex
  have ht_lt : n < (t + 1) ^ 60 := Nat.find_spec hex
  have ht_ge : 2 ^ 24 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h1 : (t + 1) ^ 60 ≤ (2 ^ 24) ^ 60 := Nat.pow_le_pow_left (by omega) 60
    omega
  have ht_lo : t ^ 60 ≤ n := by
    have hprev := Nat.find_min hex (show t - 1 < t by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hprev
    omega
  have ht_hi : n ≤ (2 * t) ^ 60 := by
    have h1 : (t + 1) ^ 60 ≤ (2 * t) ^ 60 := Nat.pow_le_pow_left (by omega) 60
    omega
  exact ⟨t, ht_ge, ht_lo, ht_hi⟩

end OMA.A214853

theorem OMA.solution : type_of% @OMA.S_oeis_a214853.main := by
  obtain ⟨N₀, hN₀⟩ := OMA.A214853.fib_one_zero_approx
  let N := max N₀ ((2 ^ 24) ^ 60)
  have hsub : OMA.S_oeis_a214853.S ⊆ Nat.fib '' Set.Iio N := by
    intro m hm
    rcases hm with ⟨⟨n, rfl⟩, hcnt⟩
    refine ⟨n, ?_, rfl⟩
    show n < N
    by_contra hge
    push Not at hge
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hge
    have hn1 : (2 ^ 24) ^ 60 ≤ n := le_trans (le_max_right _ _) hge
    obtain ⟨L, hLn, hΛ⟩ := hN₀ n hn0 hcnt
    obtain ⟨t, ht, ht_lo, ht_hi⟩ := OMA.A214853.exists_t_of_ge n hn1
    exact OMA.A214853.baker_contradiction n L t ht ht_lo ht_hi hLn hΛ
  exact ((Set.finite_Iio N).image Nat.fib).subset hsub
