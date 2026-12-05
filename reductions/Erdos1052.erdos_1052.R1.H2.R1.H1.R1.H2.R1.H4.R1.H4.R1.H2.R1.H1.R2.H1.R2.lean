import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1
-- Credit: @ChristFollower873461

/-!
# Repeated prime 11, a = 2 (mod 4): two near-solution cores are left

The unitary perfect number n has the single repeated odd prime 11, with exponent divisible by 32, and
a = v2(n) is 2 mod 4. P is the set of simple odd primes. Then 5 divides 2^a + 1 and 3 divides 5 + 1.

Proved below for a >= 22:
* 13 and 31 are not both simple: 3, 5, 7, 13, 31 give 2.0327 > 2 (`kill_7_13_31`).
* 13 or 31 is simple (`core11`): weights for `master_gen` with core prime 11. 3 weighs 8/5; a kept
  parent of 7 is 13 or at least 111; the first leaf 43 = 4 * 11 - 1 has kept parents at least 687; the
  kept parents of 127 are at least 2031; the leaves other than 43 weigh at most
  (1331/1328)(121/119)(2816/2814). Total below 1.9683.

The cases H1, H2, H3 are chosen so that the frontier search of the merged `z = 13` and `z = 17`
sibling steps (by @aroth01 and @cristian-frunze; it takes z as a parameter) closes on them; I ran
its port for z = 11 from the start state with the named primes excluded:
* H1: 13 and 43 not simple. Closes in 215 steps.
* H2: 13 and 61 not simple. Closes in 391 steps.
* H3: 13 not simple, and 127 not simple (761 steps) or 241 not simple (2207 steps).
* H4: the rest, two cores. Either 31, 43, 61, 127, 241 are simple and 13 is not, or 13 is simple
  and 31 is not. The search does not close on either.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen mersenne_bound
  two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step far_of_small kept_parent_form zleaves_except2 table_close kk_le kill_7_13_31)

/-- 13 and 43 do not divide n. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 13 ∣ n → ¬ 43 ∣ n → padicValNat 2 n ≤ A

/-- 13 and 61 do not divide n. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 13 ∣ n → ¬ 61 ∣ n → padicValNat 2 n ≤ A

/-- 13 does not divide n, and 127 or 241 does not divide n. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 13 ∣ n → (¬ 127 ∣ n ∨ ¬ 241 ∣ n) → padicValNat 2 n ≤ A

/-- The remaining core: 31, 43, 61, 127, 241 divide n and 13 does not, or 13 divides n and 31 does not. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ((¬ 13 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n ∧ 61 ∣ n ∧ 127 ∣ n ∧ 241 ∣ n) ∨ (13 ∣ n ∧ ¬ 31 ∣ n)) → padicValNat 2 n ≤ A

/-- A prime `7 * 2 ^ i * 11 ^ j - 1` is `13` or at least `111`. -/
theorem shift7 (i j : ℕ) (hp : (7 * (2 ^ i * 11 ^ j) - 1).Prime) :
    7 * (2 ^ i * 11 ^ j) - 1 = 13 ∨ 111 ≤ 7 * (2 ^ i * 11 ^ j) - 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hlt⟩ := hcon
  have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h11 : 1 ≤ 11 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hX : 2 ^ i * 11 ^ j < 16 := by
    by_contra h
    have h16 : 7 * 16 ≤ 7 * (2 ^ i * 11 ^ j) := Nat.mul_le_mul_left 7 (by omega)
    omega
  have hj : j < 2 := by
    by_contra h
    have h121 : 11 ^ 2 ≤ 11 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hi : i < 4 := by
    by_contra h
    have h16 : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  interval_cases j <;> interval_cases i <;>
    first | (norm_num at hX; done) | (norm_num at hp; done) | (norm_num at hne; done)

/-- Kept parents of `7` (least odd prime factor other than `11`): `13`, or at least `111`. -/
theorem nx7 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({11} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c') :
    p = 13 ∨ 111 ≤ p := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rcases kept_parent_form (by norm_num : Nat.Prime 7) (by norm_num) hd hsq hodd hl with
    ⟨i, j, hij⟩ | hbig
  · have hpe : p = 7 * (2 ^ i * 11 ^ j) - 1 := by omega
    rw [hpe] at hp ⊢
    exact shift7 i j hp
  · right
    omega

/-- Kept parents of `43` (least odd prime factor other than `11`) are at least `687`. -/
theorem nx43 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 43 ∣ p + 1) (hsq : ¬ 43 * 43 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({11} : Finset ℕ) → c' ∣ p + 1 → 43 ≤ c') :
    687 ≤ p := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rcases kept_parent_form (by norm_num : Nat.Prime 43) (by norm_num) hd hsq hodd hl with
    ⟨i, j, hij⟩ | hbig
  · have hpe : p = 43 * (2 ^ i * 11 ^ j) - 1 := by omega
    rw [hpe] at hp ⊢
    exact far_of_small (q0 := 43) (z := 11) (Nq := 687) (i0 := 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun i hi => by interval_cases i <;> norm_num) i j hp
  · omega

/-- Kept parents of `127` (least odd prime factor other than `11`) are at least `2031`. -/
theorem nx127 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 127 ∣ p + 1)
    (hsq : ¬ 127 * 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({11} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    2031 ≤ p := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rcases kept_parent_form (by norm_num : Nat.Prime 127) (by norm_num) hd hsq hodd hl with
    ⟨i, j, hij⟩ | hbig
  · have hpe : p = 127 * (2 ^ i * 11 ^ j) - 1 := by omega
    rw [hpe] at hp ⊢
    exact far_of_small (q0 := 127) (z := 11) (Nq := 2031) (i0 := 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun i hi => by interval_cases i <;> norm_num) i j hp
  · omega

/-- Repeated prime `11`, `a = 2 (mod 4)`: `13` and `31` are not both simple primes. -/
theorem core_in {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h13 : 13 ∈ P) (h31 : 31 ∈ P) : False := by
  have hz : Nat.Prime 11 := by norm_num
  obtain ⟨h3P, h5P, -, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
  exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31

/-- Repeated prime `11`, `a = 2 (mod 4)`, `a ≥ 22`, `e ≥ 3`: `13` or `31` is a simple prime. -/
theorem core11 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hzP : 11 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h13 : 13 ∉ P) (h31 : 31 ∉ P) : False := by
  classical
  have hz : Nat.Prime 11 := by norm_num
  obtain ⟨-, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({11} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]
    rintro rfl
    exact hzP hc
  obtain ⟨w, hw3, hw5, hw7, hw31, hw43, hw127, hw⟩ : ∃ w : ℕ → ℚ, w 3 = 8 / 5 ∧
      w 5 = 6 / 5 ∧ w 7 = 8 / 7 * (112 / 110) ∧ w 31 = 1 ∧
      w 43 = 44 / 43 * (688 / 686) ∧ w 127 = 128 / 127 * (2032 / 2030) ∧
      ∀ x : ℕ, x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 31 → x ≠ 43 → x ≠ 127 →
        w x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then 8 / 5 else if x = 5 then 6 / 5 else if x = 7 then 8 / 7 * (112 / 110)
      else if x = 31 then 1 else if x = 43 then 44 / 43 * (688 / 686)
      else if x = 127 then 128 / 127 * (2032 / 2030) else ((x : ℚ) + 1) / ((x : ℚ) - 1),
      by simp, by simp, by simp, by simp, by simp, by simp,
      fun x h1 h2 h3 h4 h5 h6 => by simp [h1, h2, h3, h4, h5, h6]⟩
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
    by_cases e43 : p = 43
    · subst e43
      rw [hw43]
      norm_num
    by_cases e127 : p = 127
    · subst e127
      rw [hw127]
      norm_num
    rw [hw p e3 e5 e7 e31 e43 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 31 ∨ c = 43 ∨ c = 127 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hc (hw c hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2.1 hcon.2.2.2.2.1 hcon.2.2.2.2.2)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({11} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    have hwp := (hBd p hp).2
    rcases hsp c hne with rfl | rfl | rfl | rfl | rfl | rfl
    · have hp5 : p = 5 :=
        F3 3 Nat.prime_three (by norm_num) (hcz 3 hc) p hp 5 h5P hd (by norm_num)
      rw [hp5, hw5, hw3]
      norm_num
    · exact absurd hd (h5c p hp)
    · rcases nx7 hpp hp2 hd (F6 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp) hl with
        rfl | hfar
      · exact absurd hp h13
      · exact far_step (c := 7) (N := 111) (by norm_num) hfar hwp (by rw [hw7]; norm_num)
    · exact absurd hc h31
    · exact far_step (c := 43) (N := 687) (by norm_num)
        (nx43 hpp hp2 hd (F6 43 (by norm_num) (by norm_num) (hcz 43 hc) p hp) hl) hwp
        (by rw [hw43]; norm_num)
    · exact far_step (c := 127) (N := 2031) (by norm_num)
        (nx127 hpp hp2 hd (F6 127 (by norm_num) (by norm_num) (hcz 127 hc) p hp) hl) hwp
        (by rw [hw127]; norm_num)
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E w hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 11 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < w x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, w x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  -- the leaves `x` with `11 ∤ x + 1` are Mersenne primes
  have hM : ∏ x ∈ L.filter (fun x => ¬ 11 ∣ x + 1), w x ≤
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
  -- the leaves `x` with `11 ∣ x + 1`: `43` has its own weight, the others the default one
  have h43le : ∏ x ∈ (L.filter (fun x => 11 ∣ x + 1)).filter (fun x => x = 43), w x ≤ w 43 := by
    rw [Finset.filter_eq']
    split_ifs
    · rw [Finset.prod_singleton]
    · rw [Finset.prod_empty, hw43]
      norm_num
  have hrest : ∏ x ∈ (L.filter (fun x => 11 ∣ x + 1)).filter (fun x => ¬ x = 43), w x ≤
      ∏ x ∈ (L.filter (fun x => 11 ∣ x + 1)).filter (fun x => ¬ x = 43),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
  have hE2 := zleaves_except2 (z := 11) (s := 8) (s2 := 0) (q0 := 43) hz (by norm_num)
    (fun k hk1 hk2 hp => by
      interval_cases k <;> first | (norm_num; done) | (norm_num at hp; done))
    (fun k hk1 hk2 => by omega)
    (fun x hx => hP x (hLP hx)) hleaf
  have hZ : ∏ x ∈ L.filter (fun x => 11 ∣ x + 1), w x ≤
      w 43 * (((11 : ℕ) : ℚ) ^ 3 / (((11 : ℕ) : ℚ) ^ 3 - 3) *
        ((((2 ^ 0 * 11 ^ 2 : ℕ) : ℚ) / (((2 ^ 0 * 11 ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ 8 * 11 : ℕ) : ℚ) / (((2 ^ 8 * 11 : ℕ) : ℚ) - 2)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 11 ∣ x + 1))
      (fun x => x = 43) w]
    exact mul_le_mul h43le (hrest.trans hE2)
      (Finset.prod_nonneg fun x hx =>
        (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (by rw [hw43]; norm_num)
  have hX : ∏ x ∈ L, w x ≤
      (w 43 * (((11 : ℕ) : ℚ) ^ 3 / (((11 : ℕ) : ℚ) ^ 3 - 3) *
        ((((2 ^ 0 * 11 ^ 2 : ℕ) : ℚ) / (((2 ^ 0 * 11 ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ 8 * 11 : ℕ) : ℚ) / (((2 ^ 8 * 11 : ℕ) : ℚ) - 2))))) *
        ((w 3 * w 7 * w 31 * w 127) * (2048 / 2047)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 11 ∣ x + 1) w]
    exact mul_le_mul hZ hM
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by rw [hw43]; norm_num)
  have hfin := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  rw [hw3, hw7, hw31, hw127, hw43] at hfin
  exact table_close hm hfin (by positivity) (kk_le (by norm_num) (le_refl 11) he)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H1 := by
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
  have hz : Nat.Prime 11 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 11 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 11).mpr rfl).2.2
  have he3 : 3 ≤ n.factorization 11 := by omega
  have hzP : 11 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ)) := fun hmem =>
    (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 11)
  have mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 →
      (q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ)) ↔ q ∣ n) := by
    intro q hq hq2 hqz
    simp [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hq, hq2, hqz, h.2.ne']
  have m13 := mem 13 (by norm_num) (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) (by norm_num) (by norm_num)
  have m43 := mem 43 (by norm_num) (by norm_num) (by norm_num)
  have m61 := mem 61 (by norm_num) (by norm_num) (by norm_num)
  have m127 := mem 127 (by norm_num) (by norm_num) (by norm_num)
  have m241 := mem 241 (by norm_num) (by norm_num) (by norm_num)
  by_cases d13 : 13 ∣ n
  · by_cases d31 : 31 ∣ n
    · exact (core_in hP E ha (m13.mpr d13) (m31.mpr d31)).elim
    · exact (h4 n h hS he h20 h28 ha (Or.inr ⟨d13, d31⟩)).trans b4
  · by_cases d31 : 31 ∣ n
    swap
    · exact (core11 hP E hzP ha (by omega) he3 (fun hm => d13 (m13.mp hm))
        (fun hm => d31 (m31.mp hm))).elim
    by_cases d43 : 43 ∣ n
    swap
    · exact (h1 n h hS he h20 h28 ha d13 d43).trans b1
    by_cases d61 : 61 ∣ n
    swap
    · exact (h2 n h hS he h20 h28 ha d13 d61).trans b2
    by_cases d127 : 127 ∣ n
    swap
    · exact (h3 n h hS he h20 h28 ha d13 (Or.inl d127)).trans b3
    by_cases d241 : 241 ∣ n
    swap
    · exact (h3 n h hS he h20 h28 ha d13 (Or.inr d241)).trans b3
    exact (h4 n h hS he h20 h28 ha (Or.inl ⟨d13, d31, d43, d61, d127, d241⟩)).trans b4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2
