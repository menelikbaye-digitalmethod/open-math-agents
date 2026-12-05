import OMAStatements.S_mo_326444
import Mathlib

namespace OMA.P326444

open OMA.S_mo_326444 Finset

/-- Moebius sum over the divisors of `g`. -/
lemma sum_moebius_divisors (g : ℕ) :
    ∑ d ∈ g.divisors, ArithmeticFunction.moebius d = if g = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F g) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- The indicator of coprimality as a Moebius sum. -/
lemma chi0_eq_sum (m n : ℕ) (hm : m ≠ 0) :
    chi0 m n = ∑ d ∈ m.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have h1 : (m.divisors.filter fun d => d ∣ n) = (Nat.gcd n m).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h3, h1⟩, Nat.gcd_ne_zero_right hm⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h2, hm⟩, h1⟩
  rw [← Finset.sum_filter, h1]
  have h2 := sum_moebius_divisors (Nat.gcd n m)
  have h3 : ∑ d ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius d : ℝ)
      = ((∑ d ∈ (Nat.gcd n m).divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [h3, h2]
  unfold chi0 Nat.Coprime
  split_ifs <;> simp

/-- Sum over the multiples of `d`. -/
lemma sum_multiples (d N : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, (if d ∣ n then f n else 0) = ∑ j ∈ Icc 1 (N / d), f (d * j) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_nbij' (fun j => d * j) (fun n => n / d)
  · intro j hj
    simp only [mem_Icc, mem_filter] at hj ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d j⟩
    · exact Nat.mul_pos hd (by omega)
    · calc d * j ≤ d * (N / d) := Nat.mul_le_mul_left d hj.2
        _ ≤ N := Nat.mul_div_le N d
  · intro n hn
    simp only [mem_Icc, mem_filter] at hn ⊢
    obtain ⟨⟨h1, h2⟩, c, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left c hd]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h; simp at h1
      · exact h
    · rw [Nat.le_div_iff_mul_le hd]
      rw [mul_comm]; exact h2
  · intro j _
    exact Nat.mul_div_cancel_left j hd
  · intro n hn
    simp only [mem_Icc, mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro j _
    rfl

/-- Moebius inversion for sums twisted by the principal character. -/
lemma sum_chi0 (k N : ℕ) (hk : k ≠ 0) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, f n * chi0 k n
      = ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) * ∑ j ∈ Icc 1 (N / d), f (d * j) := by
  have h1 : ∀ n ∈ Icc 1 N, f n * chi0 k n
      = ∑ d ∈ k.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * f n else 0) := by
    intro n _
    rw [chi0_eq_sum k n hk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs
    · ring
    · ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← sum_multiples d N hd0 f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs
  · rfl
  · ring

/-- Partial sums of `chi4`. -/
lemma sum_chi4 (M : ℕ) :
    ∑ j ∈ Icc 1 M, chi4 j = if M % 4 = 1 ∨ M % 4 = 2 then 1 else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h : M % 4 < 4 := Nat.mod_lt _ (by norm_num)
    unfold chi4
    interval_cases h' : M % 4 <;> simp [Nat.add_mod, h']

lemma abs_sum_chi4 (M : ℕ) : |∑ j ∈ Icc 1 M, chi4 j| ≤ 1 := by
  rw [sum_chi4]
  split_ifs <;> simp

lemma abs_chi4 (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> simp

lemma chi4_mul (d j : ℕ) : chi4 (d * j) = chi4 d * chi4 j := by
  have hd : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hj : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold chi4
  interval_cases hd' : d % 4 <;> interval_cases hj' : j % 4 <;> simp [Nat.mul_mod, hd', hj']

lemma abs_moebius_real (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  have h := @ArithmeticFunction.abs_moebius_le_one d
  have h2 : |(ArithmeticFunction.moebius d : ℝ)| = ((|ArithmeticFunction.moebius d| : ℤ) : ℝ) := by
    simp
  rw [h2]
  exact_mod_cast h

/-- The `chi4` part is bounded by the number of divisors. -/
lemma abs_chi4_part (k N : ℕ) (hk : k ≠ 0) :
    |∑ n ∈ Icc 1 N, chi4 n * chi0 k n| ≤ (k.divisors.card : ℝ) := by
  rw [sum_chi0 k N hk]
  calc |∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) * ∑ j ∈ Icc 1 (N / d), chi4 (d * j)|
      ≤ ∑ d ∈ k.divisors, |(ArithmeticFunction.moebius d : ℝ) * ∑ j ∈ Icc 1 (N / d), chi4 (d * j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ k.divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        have h1 : ∑ j ∈ Icc 1 (N / d), chi4 (d * j) = chi4 d * ∑ j ∈ Icc 1 (N / d), chi4 j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => chi4_mul d j
        rw [h1, abs_mul, abs_mul]
        have a1 := abs_moebius_real d
        have a2 := abs_chi4 d
        have a3 := abs_sum_chi4 (N / d)
        have b1 := abs_nonneg (ArithmeticFunction.moebius d : ℝ)
        have b2 := abs_nonneg (chi4 d)
        have b3 := abs_nonneg (∑ j ∈ Icc 1 (N / d), chi4 j)
        calc |(ArithmeticFunction.moebius d : ℝ)| * (|chi4 d| * |∑ j ∈ Icc 1 (N / d), chi4 j|)
            ≤ 1 * (1 * 1) := by gcongr
          _ = 1 := by norm_num
    _ = (k.divisors.card : ℝ) := by simp

/-- The totient as a Moebius sum. -/
lemma totient_eq_sum (m : ℕ) (hm : 0 < m) :
    (Nat.totient m : ℝ) = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * ((m : ℝ) / d) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).mp
    (by
      intro n _
      have := Nat.sum_totient n
      exact_mod_cast this) m hm
  rw [← h]
  rw [Nat.sum_divisorsAntidiagonal (f := fun i j => (ArithmeticFunction.moebius i : ℝ) * (j : ℝ))]
  apply Finset.sum_congr rfl
  intro d hd
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    positivity
  rw [Nat.cast_div hdm hd0]

lemma floor_div_bound (Y : ℝ) (hY : 0 ≤ Y) (d : ℕ) (hd : 0 < d) :
    |((⌊Y⌋₊ / d : ℕ) : ℝ) - Y / d| ≤ 1 := by
  rw [← Nat.floor_div_natCast]
  have h0 : 0 ≤ Y / d := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (Y / d)
  rw [abs_le]
  constructor <;> linarith

lemma card_divisors_two_mul (k : ℕ) : ((2 * k).divisors.card : ℝ) ≤ 2 * (k.divisors.card : ℝ) := by
  have h : (2 * k).divisors.card ≤ 2 * k.divisors.card := by
    open scoped Pointwise in
    rw [Nat.divisors_mul]
    calc (Nat.divisors 2 * k.divisors).card ≤ (Nat.divisors 2).card * k.divisors.card :=
          Finset.card_mul_le
      _ = 2 * k.divisors.card := by
          have : (Nat.divisors 2).card = 2 := by decide
          rw [this]
  exact_mod_cast h

/-- The principal part. -/
lemma abs_principal_part (k : ℕ) (hk : k ≠ 0) (Y : ℝ) (hY : 0 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, chi0 (2 * k) n - Y * ((Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ)))|
      ≤ 2 * (k.divisors.card : ℝ) := by
  have hm : 2 * k ≠ 0 := by omega
  have hm' : ((2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm
  have h1 : ∑ n ∈ Icc 1 ⌊Y⌋₊, chi0 (2 * k) n
      = ∑ d ∈ (2 * k).divisors, (ArithmeticFunction.moebius d : ℝ) * ((⌊Y⌋₊ / d : ℕ) : ℝ) := by
    have := sum_chi0 (2 * k) ⌊Y⌋₊ hm (fun _ => 1)
    simp only [one_mul] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro d _
    simp
  have h2 : Y * ((Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ)))
      = ∑ d ∈ (2 * k).divisors, (ArithmeticFunction.moebius d : ℝ) * (Y / d) := by
    rw [totient_eq_sum (2 * k) (by omega), Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    push_cast at hm' ⊢
    field_simp
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ (2 * k).divisors, ((ArithmeticFunction.moebius d : ℝ) * ((⌊Y⌋₊ / d : ℕ) : ℝ)
          - (ArithmeticFunction.moebius d : ℝ) * (Y / d))|
      ≤ ∑ d ∈ (2 * k).divisors, |(ArithmeticFunction.moebius d : ℝ) * ((⌊Y⌋₊ / d : ℕ) : ℝ)
          - (ArithmeticFunction.moebius d : ℝ) * (Y / d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (2 * k).divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [← mul_sub, abs_mul]
        have a1 := abs_moebius_real d
        have a2 := floor_div_bound Y hY d (Nat.pos_of_mem_divisors hd)
        have b1 := abs_nonneg (ArithmeticFunction.moebius d : ℝ)
        have b2 := abs_nonneg (((⌊Y⌋₊ / d : ℕ) : ℝ) - Y / d)
        calc |(ArithmeticFunction.moebius d : ℝ)| * |((⌊Y⌋₊ / d : ℕ) : ℝ) - Y / d|
            ≤ 1 * 1 := by gcongr
          _ = 1 := by norm_num
    _ = ((2 * k).divisors.card : ℝ) := by simp
    _ ≤ 2 * (k.divisors.card : ℝ) := card_divisors_two_mul k

lemma chi0_two_mul (k n : ℕ) : chi0 2 n * chi0 k n = chi0 (2 * k) n := by
  unfold chi0
  by_cases h1 : Nat.Coprime n 2
  · by_cases h2 : Nat.Coprime n k
    · rw [if_pos h1, if_pos h2, if_pos (Nat.coprime_mul_iff_right.mpr ⟨h1, h2⟩)]
      norm_num
    · rw [if_neg h2, if_neg (fun h => h2 (Nat.coprime_mul_iff_right.mp h).2)]
      simp
  · rw [if_neg h1, if_neg (fun h => h1 (Nat.coprime_mul_iff_right.mp h).1)]
    simp

lemma abs_chi0 (m n : ℕ) : |chi0 m n| ≤ 1 := by
  unfold chi0
  split_ifs <;> simp

/-- The inner sum. -/
lemma abs_inner (k : ℕ) (hk : k ≠ 0) (Y : ℝ) (hY : 0 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, (chi0 2 n + chi4 n) * chi0 k n
        - Y * ((Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ)))|
      ≤ 3 * (k.divisors.card : ℝ) := by
  have h1 : ∑ n ∈ Icc 1 ⌊Y⌋₊, (chi0 2 n + chi4 n) * chi0 k n
      = ∑ n ∈ Icc 1 ⌊Y⌋₊, chi0 (2 * k) n + ∑ n ∈ Icc 1 ⌊Y⌋₊, chi4 n * chi0 k n := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← chi0_two_mul]
    ring
  have h2 := abs_principal_part k hk Y hY
  have h3 := abs_chi4_part k ⌊Y⌋₊ hk
  rw [h1]
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

end OMA.P326444

theorem OMA.solution : type_of% @OMA.S_mo_326444.main := by
  open OMA.S_mo_326444 OMA.P326444 Finset in
  refine ⟨3 / 2, ?_⟩
  intro X hX k hk
  have hk0 : k ≠ 0 := by omega
  set ρ : ℝ := (Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ)) with hρ
  set τ : ℝ := (k.divisors.card : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hX0 : 0 ≤ X := by linarith
  have key : (1 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
            (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a *
              ∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
          - (1 / 2 : ℝ) * X * ρ *
            ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
              (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a / (a : ℝ) ^ 2
      = ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (1 / 2 : ℝ) * ((ArithmeticFunction.moebius a : ℝ)
          * chi0 (2 * k) a * (∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
            - X / (a : ℝ) ^ 2 * ρ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [key]
  calc |∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (1 / 2 : ℝ) * ((ArithmeticFunction.moebius a : ℝ)
          * chi0 (2 * k) a * (∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
            - X / (a : ℝ) ^ 2 * ρ))|
      ≤ ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, |(1 / 2 : ℝ) * ((ArithmeticFunction.moebius a : ℝ)
          * chi0 (2 * k) a * (∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
            - X / (a : ℝ) ^ 2 * ρ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (3 / 2 : ℝ) * τ := by
        apply Finset.sum_le_sum
        intro a _
        have hY : 0 ≤ X / (a : ℝ) ^ 2 := by positivity
        have a1 := abs_moebius_real a
        have a2 := abs_chi0 (2 * k) a
        have a3 := abs_inner k hk0 (X / (a : ℝ) ^ 2) hY
        have b1 := abs_nonneg (ArithmeticFunction.moebius a : ℝ)
        have b2 := abs_nonneg (chi0 (2 * k) a)
        rw [abs_mul, abs_mul, abs_mul]
        have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [h12]
        calc (1 / 2 : ℝ) * (|(ArithmeticFunction.moebius a : ℝ)| * |chi0 (2 * k) a|
              * |∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
                - X / (a : ℝ) ^ 2 * ρ|)
            ≤ (1 / 2 : ℝ) * (1 * 1 * (3 * τ)) := by gcongr
          _ = (3 / 2 : ℝ) * τ := by ring
    _ = (⌊Real.sqrt X⌋₊ : ℝ) * ((3 / 2 : ℝ) * τ) := by simp
    _ ≤ Real.sqrt X * ((3 / 2 : ℝ) * τ) := by
        have := Nat.floor_le (Real.sqrt_nonneg X)
        gcongr
    _ = 3 / 2 * Real.sqrt X * τ := by ring
