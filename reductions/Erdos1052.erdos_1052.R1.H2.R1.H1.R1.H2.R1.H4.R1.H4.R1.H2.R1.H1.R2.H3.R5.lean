import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3.R5 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3
-- Credit: @ChristFollower873461

/-!
# Repeated prime 19, a = 2 (mod 4): two near-solution cores are left

The unitary perfect number n has the single repeated odd prime 19, with exponent divisible by 32, and
a = v2(n) is 2 mod 4. P is the set of simple odd primes. Then 5 divides 2^a + 1 and 3 divides 5 + 1.

Proved below for a >= 22:
* 13 and 31 are not both simple (3, 5, 7, 13, 31 give 2.0327 > 2), and 13, 103, 127 are not all simple
  (`lower_kill` of the ancestor reduction).
* 13 or 31 is simple (`core19`): weights for `master_gen` with core prime 19. 3 weighs 8/5; the kept
  parents of 7 are at least 223 (181 + 1 = 2 * 7 * 13); the first leaf 37 = 2 * 19 - 1 has the kept
  parent 73 or a kept parent at least 2811, and the kept parents of 73 are at least 2335; the kept
  parents of 127 are at least 4063; the leaves other than 37 weigh at most
  (6859/6856)(1444/1442)(76/74). Total below 1.9960.

The cases H1, H2, H3 are chosen so that the frontier search of the merged `z = 13` and `z = 17`
sibling steps (by @aroth01 and @cristian-frunze; it takes z as a parameter) closes on them; I ran
its port for z = 19 from the start state with the named primes excluded:
* H1: 13 and 37 not simple. Closes in 185 steps.
* H2: 31 and 127 not simple. Closes in 220 steps.
* H3: 31 and 151 not simple. Closes in 214 steps.
* H4: the rest, two cores. Either 31 and 37 are simple and 13 is not (chains 31, 37, 61, 73, ...),
  or 13, 127, 151 are simple and 31, 103 are not (chains 13, 127, 151, 1663, 2887, ...). The search
  does not close on either.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen mersenne_bound
  two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 nx7 nx127 far_step far_of_small kept_parent_form zleaves_except2 table_close kk_le
    kill_7_13_31 kill_7_13_103_127)

/-- 13 and 37 do not divide n. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 13 ∣ n → ¬ 37 ∣ n → padicValNat 2 n ≤ A

/-- 31 and 127 do not divide n. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 31 ∣ n → ¬ 127 ∣ n → padicValNat 2 n ≤ A

/-- 31 and 151 do not divide n. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 31 ∣ n → ¬ 151 ∣ n → padicValNat 2 n ≤ A

/-- The remaining core: 31 and 37 divide n and 13 does not, or 13, 127, 151 divide n and 31, 103 do not. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ((¬ 13 ∣ n ∧ 31 ∣ n ∧ 37 ∣ n) ∨
      (13 ∣ n ∧ ¬ 31 ∣ n ∧ ¬ 103 ∣ n ∧ 127 ∣ n ∧ 151 ∣ n)) → padicValNat 2 n ≤ A

/-- A prime `37 * 2 ^ i * 19 ^ j - 1` is `73` or at least `2811`. -/
theorem shift37 (i j : ℕ) (hp : (37 * (2 ^ i * 19 ^ j) - 1).Prime) :
    37 * (2 ^ i * 19 ^ j) - 1 = 73 ∨ 2811 ≤ 37 * (2 ^ i * 19 ^ j) - 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hlt⟩ := hcon
  have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h19 : 1 ≤ 19 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hX : 2 ^ i * 19 ^ j < 76 := by
    by_contra h
    have h76 : 37 * 76 ≤ 37 * (2 ^ i * 19 ^ j) := Nat.mul_le_mul_left 37 (by omega)
    omega
  have hj : j < 2 := by
    by_contra h
    have h361 : 19 ^ 2 ≤ 19 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hi : i < 7 := by
    by_contra h
    have h128 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  interval_cases j <;> interval_cases i <;>
    first | (norm_num at hX; done) | (norm_num at hp; done) | (norm_num at hne; done)

/-- Kept parents of `37` (least odd prime factor other than `19`): `73`, or at least `2811`. -/
theorem nx37 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 37 ∣ p + 1) (hsq : ¬ 37 * 37 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({19} : Finset ℕ) → c' ∣ p + 1 → 37 ≤ c') :
    p = 73 ∨ 2811 ≤ p := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rcases kept_parent_form (by norm_num : Nat.Prime 37) (by norm_num) hd hsq hodd hl with
    ⟨i, j, hij⟩ | hbig
  · have hpe : p = 37 * (2 ^ i * 19 ^ j) - 1 := by omega
    rw [hpe] at hp ⊢
    exact shift37 i j hp
  · right
    omega

/-- Kept parents of `73` (least odd prime factor other than `19`) are at least `2335`. -/
theorem nx73 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 73 ∣ p + 1) (hsq : ¬ 73 * 73 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({19} : Finset ℕ) → c' ∣ p + 1 → 73 ≤ c') :
    2335 ≤ p := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rcases kept_parent_form (by norm_num : Nat.Prime 73) (by norm_num) hd hsq hodd hl with
    ⟨i, j, hij⟩ | hbig
  · have hpe : p = 73 * (2 ^ i * 19 ^ j) - 1 := by omega
    rw [hpe] at hp ⊢
    exact far_of_small (q0 := 73) (z := 19) (Nq := 2335) (i0 := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun i hi => by interval_cases i <;> norm_num) i j hp
  · omega

/-- A prime `p ≥ 181` with `7 ∣ p + 1` and `13 ∤ p + 1` is at least `223`. -/
theorem seven_far {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h181 : 181 ≤ p)
    (h13 : ¬ 13 ∣ p + 1) : 223 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk1 : 26 ≤ k := by omega
  have hk2 : k ≤ 31 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;> first | (norm_num at hp; done) | (norm_num at h13; done)

/-- Repeated prime `19`, `a = 2 (mod 4)`, `a ≥ 22`, `e ≥ 3`: `13` or `31` is a simple prime. -/
theorem core19 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (hzP : 19 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h13 : 13 ∉ P) (h31 : 31 ∉ P) : False := by
  classical
  have hz : Nat.Prime 19 := by norm_num
  obtain ⟨-, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19 ^ e → c ∈ ({19} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({19} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]
    rintro rfl
    exact hzP hc
  obtain ⟨w, hw3, hw5, hw7, hw31, hw37, hw73, hw127, hw⟩ : ∃ w : ℕ → ℚ, w 3 = 8 / 5 ∧
      w 5 = 6 / 5 ∧ w 7 = 8 / 7 * (224 / 222) ∧ w 31 = 1 ∧
      w 37 = 38 / 37 * (74 / 73 * (2336 / 2334)) ∧ w 73 = 74 / 73 * (2336 / 2334) ∧
      w 127 = 128 / 127 * (4064 / 4062) ∧
      ∀ x : ℕ, x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 31 → x ≠ 37 → x ≠ 73 → x ≠ 127 →
        w x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then 8 / 5 else if x = 5 then 6 / 5 else if x = 7 then 8 / 7 * (224 / 222)
      else if x = 31 then 1 else if x = 37 then 38 / 37 * (74 / 73 * (2336 / 2334))
      else if x = 73 then 74 / 73 * (2336 / 2334)
      else if x = 127 then 128 / 127 * (4064 / 4062) else ((x : ℚ) + 1) / ((x : ℚ) - 1),
      by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun x h1 h2 h3 h4 h5 h6 h7 => by simp [h1, h2, h3, h4, h5, h6, h7]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [hw3]
      norm_num
    by_cases e5 : p = 5
    · subst e5
      rw [hw5]
      norm_num
    by_cases e7 : p = 7
    · subst e7
      rw [hw7]
      norm_num
    by_cases e31 : p = 31
    · subst e31
      exact absurd hp h31
    by_cases e37 : p = 37
    · subst e37
      rw [hw37]
      norm_num
    by_cases e73 : p = 73
    · subst e73
      rw [hw73]
      norm_num
    by_cases e127 : p = 127
    · subst e127
      rw [hw127]
      norm_num
    rw [hw p e3 e5 e7 e31 e37 e73 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 31 ∨ c = 37 ∨ c = 73 ∨ c = 127 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hc (hw c hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2.1 hcon.2.2.2.2.1 hcon.2.2.2.2.2.1
      hcon.2.2.2.2.2.2)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({19} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    have hwp := (hBd p hp).2
    rcases hsp c hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp5 : p = 5 :=
        F3 3 Nat.prime_three (by norm_num) (hcz 3 hc) p hp 5 h5P hd (by norm_num)
      rw [hp5, hw5, hw3]
      norm_num
    · exact absurd hd (h5c p hp)
    · rcases nx7 (z := 19) (by norm_num) hpp hd
        (F6 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp) hl with rfl | hfar
      · exact absurd hp h13
      · have h223 : 223 ≤ p := seven_far hpp hd hfar (fun h13d =>
          h13 (F1 13 (by norm_num) (by norm_num) (by decide) p hp h13d))
        exact far_step (c := 7) (N := 223) (by norm_num) h223 hwp (by rw [hw7]; norm_num)
    · exact absurd hc h31
    · rcases nx37 hpp hp2 hd (F6 37 (by norm_num) (by norm_num) (hcz 37 hc) p hp) hl with
        rfl | hfar
      · rw [hw73, hw37]
        norm_num
      · exact far_step (c := 37) (N := 2811) (by norm_num) hfar hwp (by rw [hw37]; norm_num)
    · exact far_step (c := 73) (N := 2335) (by norm_num)
        (nx73 hpp hp2 hd (F6 73 (by norm_num) (by norm_num) (hcz 73 hc) p hp) hl) hwp
        (by rw [hw73]; norm_num)
    · exact far_step (c := 127) (N := 4063) (by norm_num)
        (nx127 (z := 19) (by norm_num) hpp hd hl) hwp (by rw [hw127]; norm_num)
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E w hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 19 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < w x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, w x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  -- the leaves `x` with `19 ∤ x + 1` are Mersenne primes
  have hM : ∏ x ∈ L.filter (fun x => ¬ 19 ∣ x + 1), w x ≤
      (w 3 * w 7 * w 31 * w 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · rw [hw3, hw7, hw31, hw127]
      norm_num
  -- the leaves `x` with `19 ∣ x + 1`: `37` has its own weight, the others the default one
  have h37le : ∏ x ∈ (L.filter (fun x => 19 ∣ x + 1)).filter (fun x => x = 37), w x ≤ w 37 := by
    rw [Finset.filter_eq']
    split_ifs
    · rw [Finset.prod_singleton]
    · rw [Finset.prod_empty, hw37]
      norm_num
  have hrest : ∏ x ∈ (L.filter (fun x => 19 ∣ x + 1)).filter (fun x => ¬ x = 37), w x ≤
      ∏ x ∈ (L.filter (fun x => 19 ∣ x + 1)).filter (fun x => ¬ x = 37),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
  have hE2 := zleaves_except2 (z := 19) (s := 2) (s2 := 2) (q0 := 37) hz (by norm_num)
    (fun k hk1 hk2 hp => by
      interval_cases k
      · norm_num
      · norm_num at hp)
    (fun k hk1 hk2 => by interval_cases k <;> norm_num)
    (fun x hx => hP x (hLP hx)) hleaf
  have hZ : ∏ x ∈ L.filter (fun x => 19 ∣ x + 1), w x ≤
      w 37 * (((19 : ℕ) : ℚ) ^ 3 / (((19 : ℕ) : ℚ) ^ 3 - 3) *
        ((((2 ^ 2 * 19 ^ 2 : ℕ) : ℚ) / (((2 ^ 2 * 19 ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ 2 * 19 : ℕ) : ℚ) / (((2 ^ 2 * 19 : ℕ) : ℚ) - 2)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 19 ∣ x + 1))
      (fun x => x = 37) w]
    exact mul_le_mul h37le (hrest.trans hE2)
      (Finset.prod_nonneg fun x hx =>
        (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (by rw [hw37]; norm_num)
  have hX : ∏ x ∈ L, w x ≤
      (w 37 * (((19 : ℕ) : ℚ) ^ 3 / (((19 : ℕ) : ℚ) ^ 3 - 3) *
        ((((2 ^ 2 * 19 ^ 2 : ℕ) : ℚ) / (((2 ^ 2 * 19 ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ 2 * 19 : ℕ) : ℚ) / (((2 ^ 2 * 19 : ℕ) : ℚ) - 2))))) *
        ((w 3 * w 7 * w 31 * w 127) * (2048 / 2047)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 19 ∣ x + 1) w]
    exact mul_le_mul hZ hM
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by rw [hw37]; norm_num)
  have hfin := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  rw [hw3, hw7, hw31, hw127, hw37] at hfin
  exact table_close hm hfin (by positivity) (kk_le (by norm_num) (le_refl 19) he)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)


/-- Repeated prime `19`, `a = 2 (mod 4)`: `13` and `31` are not both simple primes. -/
theorem core_in {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h13 : 13 ∈ P) (h31 : 31 ∈ P) : False := by
  have hz : Nat.Prime 19 := by norm_num
  obtain ⟨h3P, h5P, -, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19 ^ e → c ∈ ({19} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
  exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31

/-- Repeated prime `19`, `a = 2 (mod 4)`: `13`, `103` and `127` are not all simple primes. -/
theorem core_three {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h127 : 127 ∈ P) : False := by
  have hz : Nat.Prime 19 := by norm_num
  obtain ⟨h3P, h5P, -, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19 ^ e → c ∈ ({19} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
  exact kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max 21 (max A1 (max A2 (max A3 A4))), fun n h hS he h20 h28 ha => ?_⟩
  have b1 : A1 ≤ max 21 (max A1 (max A2 (max A3 A4))) := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : A2 ≤ max 21 (max A1 (max A2 (max A3 A4))) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b3 : A3 ≤ max 21 (max A1 (max A2 (max A3 A4))) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b4 : A4 ≤ max 21 (max A1 (max A2 (max A3 A4))) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  by_cases hsmall : padicValNat 2 n ≤ 21
  · exact hsmall.trans (le_max_left _ _)
  have hz : Nat.Prime 19 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 19 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 19).mpr rfl).2.2
  have he3 : 3 ≤ n.factorization 19 := by omega
  have hzP : 19 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ)) := fun hmem =>
    (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 19)
  have mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 19 →
      (q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ)) ↔ q ∣ n) := by
    intro q hq hq2 hqz
    simp [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hq, hq2, hqz, h.2.ne']
  have m13 := mem 13 (by norm_num) (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) (by norm_num) (by norm_num)
  have m37 := mem 37 (by norm_num) (by norm_num) (by norm_num)
  have m103 := mem 103 (by norm_num) (by norm_num) (by norm_num)
  have m127 := mem 127 (by norm_num) (by norm_num) (by norm_num)
  have m151 := mem 151 (by norm_num) (by norm_num) (by norm_num)
  by_cases d13 : 13 ∣ n
  · by_cases d31 : 31 ∣ n
    · exact (core_in hP E ha (m13.mpr d13) (m31.mpr d31)).elim
    by_cases d127 : 127 ∣ n
    swap
    · exact (h2 n h hS he h20 h28 ha d31 d127).trans b2
    by_cases d151 : 151 ∣ n
    swap
    · exact (h3 n h hS he h20 h28 ha d31 d151).trans b3
    by_cases d103 : 103 ∣ n
    · exact (core_three hP E ha (m13.mpr d13) (m103.mpr d103) (m127.mpr d127)).elim
    · exact (h4 n h hS he h20 h28 ha (Or.inr ⟨d13, d31, d103, d127, d151⟩)).trans b4
  · by_cases d31 : 31 ∣ n
    swap
    · exact (core19 hP E hzP ha (by omega) he3 (fun hm => d13 (m13.mp hm))
        (fun hm => d31 (m31.mp hm))).elim
    by_cases d37 : 37 ∣ n
    · exact (h4 n h hS he h20 h28 ha (Or.inl ⟨d13, d31, d37⟩)).trans b4
    · exact (h1 n h hS he h20 h28 ha d13 d37).trans b1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5
