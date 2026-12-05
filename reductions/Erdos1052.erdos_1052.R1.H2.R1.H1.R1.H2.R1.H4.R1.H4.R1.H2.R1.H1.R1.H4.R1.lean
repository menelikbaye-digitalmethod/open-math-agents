import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1

/-!
Reduction of ...H2.R1.H1.R1.H4: `z ∈ {11, 13, 17, 19}` is the only repeated odd prime of the unitary perfect number
`n`, `32 ∣ e`, `4 ∣ a`.  Proved here: `z = 13`, `z = 19` and `z = 11` are impossible, and for `z = 17` either `a ≤ 10` or
`a = 4 mod 8` and exactly one of `5`, `11` divides `n` (it is the only simple prime `p` with `3 ∣ p + 1`).
The two cases are `H1` and `H2`.

Credit: the weights of `7` and `13`, the leaf bounds and the disjunction `5 ∣ n ∨ 11 ∣ n` are those of
@pwamsley2015's notes #229185, #229702, #230163, #230609, #231337 on this step, reassembled here around one common
lemma `core`; the weights argument and the leaf bounds they rest on are by @adammcarter and @aroth01.
-/
-- uses note #229185
-- uses note #229702
-- uses note #230163
-- uses note #230609
-- uses note #231337

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4
-- Credit: @pat198707

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one
  master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (
  exists_fermat_prime two_pow_succ_dvd_pred v2_large v2_eq_three kk_le table_close zleaves_except2 ge_4097)

/-- `z = 17`, `a = 4 mod 8`, and `5` is the only simple prime `p` of `n` with `3 ∣ p + 1`. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 →
    padicValNat 2 n % 8 = 4 → padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    5 ∣ n → ¬ 11 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 3 ∣ p + 1 → p = 5 ∨ p = 2) →
    padicValNat 2 n ≤ A

/-- `z = 17`, `a = 4 mod 8`, and `11` is the only simple prime `p` of `n` with `3 ∣ p + 1`. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 →
    padicValNat 2 n % 8 = 4 → padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    11 ∣ n → ¬ 5 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 3 ∣ p + 1 → p = 11 ∨ p = 2) →
    padicValNat 2 n ≤ A

theorem core {m e z e0 : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz5 : 5 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ) (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hm : 11 ≤ m) (he : e0 ≤ e) (Zb : ℚ)
    (hZb : ∀ L : Finset ℕ, L ⊆ P → (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) →
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ Zb)
    (hnum : (1 + 1 / (2 : ℚ) ^ 11) * (((1 + z ^ e0 : ℕ) : ℚ) / ((z ^ e0 : ℕ) : ℚ)) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * Zb) < 2) :
    False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · exact h1
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx =>
      B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le
  have hC : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a1, a2, a3, a4⟩ := h1
    positivity
  have hX : ∏ x ∈ L, β x ≤ ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) *
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) hC
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by omega) (le_refl z) he) hC hZ0 (hZb L hLP hleaf) hnum

/-- A multiple of `c` minus one that is prime and at least `N`, from the weight of `N`. -/
theorem step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hbc : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hbc

/-- Some simple prime `q ≥ 257` has `3 ∣ q + 1`. -/
theorem pinned {m e z q e0 : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz5 : 5 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hqP : q ∈ P) (h3q : 3 ∣ q + 1) (hq : 257 ≤ q) (hm : 11 ≤ m) (he : e0 ≤ e) (Zb : ℚ)
    (hZb : ∀ L : Finset ℕ, L ⊆ P → (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) →
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ Zb)
    (hnum : (1 + 1 / (2 : ℚ) ^ 11) * (((1 + z ^ e0 : ℕ) : ℚ) / ((z ^ e0 : ℕ) : ℚ)) *
      (((4 / 3 * (258 / 256) * (44 / 35) * (16 / 15) * (64 / 63)) * (2048 / 2047)) * Zb) < 2) :
    False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  obtain ⟨β, hβ3, hβ7, hβ13, hβ⟩ : ∃ β : ℕ → ℚ, β 3 = 4 / 3 * (258 / 256) ∧ β 7 = 44 / 35 ∧
      β 13 = 11 / 10 ∧ ∀ x : ℕ, x ≠ 3 → x ≠ 7 → x ≠ 13 → β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then 4 / 3 * (258 / 256) else if x = 7 then 44 / 35 else if x = 13 then 11 / 10
      else ((x : ℚ) + 1) / ((x : ℚ) - 1), by simp, by simp, by simp,
      fun x h1 h2 h3 => by simp [h1, h2, h3]⟩
  have hβ31 : β 31 = 16 / 15 := by rw [hβ 31 (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hβ127 : β 127 = 64 / 63 := by rw [hβ 127 (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h1 : p = 3
    · subst h1; rw [hβ3]; norm_num
    by_cases h2 : p = 7
    · subst h2; rw [hβ7]; norm_num
    by_cases h3 : p = 13
    · subst h3; rw [hβ13]; norm_num
    rw [hβ p h1 h2 h3]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine core hP hz hz5 E β hBd ?_ (by rw [hβ3, hβ7, hβ31, hβ127]; norm_num) hm he Zb hZb
    (by rw [hβ3, hβ7, hβ31, hβ127]; exact hnum)
  intro p hp c hc hd hl hne
  have hpr := (hP p hp).1
  have hbp := (hBd p hp).2
  have hsp : c = 3 ∨ c = 7 ∨ c = 13 := by
    by_contra hcon
    push Not at hcon
    exact hne (hβ c hcon.1 hcon.2.1 hcon.2.2)
  rcases hsp with rfl | rfl | rfl
  · have hpq : p = q := F3 3 Nat.prime_three (by norm_num) h3z p hp q hqP hd h3q
    exact step (N := 257) (by norm_num) (hpq ▸ hq) hbp (by rw [hβ3]; norm_num)
  · by_cases h13 : p = 13
    · subst h13
      rw [hβ13, hβ7]
      norm_num
    have hg : 27 ≤ p := by
      by_contra! hh
      have heq : p = 6 ∨ p = 20 := by omega
      rcases heq with heq | heq <;> subst heq <;> norm_num at hpr
    exact step (N := 27) (by norm_num) hg hbp (by rw [hβ7]; norm_num)
  · have hg : 103 ≤ p := by
      by_contra! hh
      have heq : p = 12 ∨ p = 25 ∨ p = 38 ∨ p = 51 ∨ p = 64 ∨ p = 77 ∨ p = 90 := by omega
      rcases heq with heq | heq | heq | heq | heq | heq | heq <;> subst heq <;> norm_num at hpr
    exact step (N := 103) (by norm_num) hg hbp (by rw [hβ13]; norm_num)

/-- No simple prime among `5`, `11` (and `z = 17`): then the weights of `3, 7, 13, 23, 29, 31, 61` close `z = 17`. -/
theorem no_small {m e e0 : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hsml : ∀ p ∈ P, p ≠ 5 ∧ p ≠ 11 ∧ p ≠ 17) (hm : 11 ≤ m) (he : e0 ≤ e) (Zb : ℚ)
    (hZb : ∀ L : Finset ℕ, L ⊆ P → (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17) →
      ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ Zb)
    (hnum : (1 + 1 / (2 : ℚ) ^ 11) * (((1 + 17 ^ e0 : ℕ) : ℚ) / ((17 ^ e0 : ℕ) : ℚ)) *
      (((4 / 3 * (20 / 19) * (44 / 35) * (96 / 91) * (64 / 63)) * (2048 / 2047)) * Zb) < 2) :
    False := by
  have hz : Nat.Prime 17 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ3, hβ7, hβ13, hβ23, hβ29, hβ31, hβ61, hβ⟩ : ∃ β : ℕ → ℚ, β 3 = 4 / 3 * (20 / 19) ∧
      β 7 = 44 / 35 ∧ β 13 = 11 / 10 ∧ β 23 = 20 / 19 ∧ β 29 = 20 / 19 ∧ β 31 = 96 / 91 ∧ β 61 = 93 / 91 ∧
      ∀ x : ℕ, x ≠ 3 → x ≠ 7 → x ≠ 13 → x ≠ 23 → x ≠ 29 → x ≠ 31 → x ≠ 61 →
        β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then 4 / 3 * (20 / 19) else if x = 7 then 44 / 35 else if x = 13 then 11 / 10
      else if x = 23 then 20 / 19 else if x = 29 then 20 / 19 else if x = 31 then 96 / 91
      else if x = 61 then 93 / 91 else ((x : ℚ) + 1) / ((x : ℚ) - 1), by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, fun x h1 h2 h3 h4 h5 h6 h7 => by simp [h1, h2, h3, h4, h5, h6, h7]⟩
  have hβ127 : β 127 = 64 / 63 := by
    rw [hβ 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h1 : p = 3
    · subst h1; rw [hβ3]; norm_num
    by_cases h2 : p = 7
    · subst h2; rw [hβ7]; norm_num
    by_cases h3 : p = 13
    · subst h3; rw [hβ13]; norm_num
    by_cases h4 : p = 23
    · subst h4; rw [hβ23]; norm_num
    by_cases h5 : p = 29
    · subst h5; rw [hβ29]; norm_num
    by_cases h6 : p = 31
    · subst h6; rw [hβ31]; norm_num
    by_cases h7 : p = 61
    · subst h7; rw [hβ61]; norm_num
    rw [hβ p h1 h2 h3 h4 h5 h6 h7]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine core hP hz (by norm_num) E β hBd ?_ (by rw [hβ3, hβ7, hβ31, hβ127]; norm_num) hm he Zb hZb
    (by rw [hβ3, hβ7, hβ31, hβ127]; exact hnum)
  intro p hp c hc hd hl hne
  have hpr := (hP p hp).1
  have hp2 := (hP p hp).2
  have hbp := (hBd p hp).2
  obtain ⟨n5, n11, n17⟩ := hsml p hp
  have hsp : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 23 ∨ c = 29 ∨ c = 31 ∨ c = 61 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hcon
    exact hne (hβ c a1 a2 a3 a4 a5 a6 a7)
  have key : ∀ {N : ℕ}, p < N → p ∈ Finset.range N := fun h => Finset.mem_range.mpr h
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases h23 : p = 23
    · subst h23; rw [hβ23, hβ3]; norm_num
    by_cases h29 : p = 29
    · subst h29; rw [hβ29, hβ3]; norm_num
    have hg : 39 ≤ p := by
      by_contra! hh
      interval_cases p <;> first | omega | norm_num at hpr
    exact step (N := 39) (by norm_num) hg hbp (by rw [hβ3]; norm_num)
  · by_cases h13 : p = 13
    · subst h13; rw [hβ13, hβ7]; norm_num
    have hg : 27 ≤ p := by
      by_contra! hh
      interval_cases p <;> first | omega | norm_num at hpr
    exact step (N := 27) (by norm_num) hg hbp (by rw [hβ7]; norm_num)
  · have hg : 103 ≤ p := by
      by_contra! hh
      interval_cases p <;> first | omega | norm_num at hpr
    exact step (N := 103) (by norm_num) hg hbp (by rw [hβ13]; norm_num)
  · have hn137 : p ≠ 137 := by
      intro h137
      subst h137
      have h := F3 3 Nat.prime_three (by norm_num) (by decide) 23 hc 137 hp (by decide) (by decide)
      omega
    have hg : 229 ≤ p := by
      by_contra! hh
      obtain ⟨w, hw⟩ := hd
      have hw' : w < 10 := by omega
      interval_cases w <;> first | omega | (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hw; norm_num at hpr)
    exact step (N := 229) (by norm_num) hg hbp (by rw [hβ23]; norm_num)
  · have hg : 115 ≤ p := by
      by_contra! hh
      obtain ⟨w, hw⟩ := hd
      have hw' : w < 4 := by omega
      interval_cases w <;> first | omega | (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hw; norm_num at hpr)
    exact step (N := 115) (by norm_num) hg hbp (by rw [hβ29]; norm_num)
  · by_cases h61 : p = 61
    · subst h61; rw [hβ61, hβ31]; norm_num
    have hg : 123 ≤ p := by
      by_contra! hh
      obtain ⟨w, hw⟩ := hd
      have hw' : w < 4 := by omega
      interval_cases w <;> first | omega | (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hw; norm_num at hpr)
    exact step (N := 123) (by norm_num) hg hbp (by rw [hβ31]; norm_num)
  · have hg : 365 ≤ p := by
      by_contra! hh
      obtain ⟨w, hw⟩ := hd
      have hw' : w < 6 := by omega
      interval_cases w <;> first | omega | (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hw; norm_num at hpr)
    exact step (N := 365) (by norm_num) hg hbp (by rw [hβ61]; norm_num)

/-- The leaves over `z`, with one exceptional prime `q0`. -/
theorem leaf {z s q0 : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (hq0 : 2 ≤ q0)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 = q0) (L : Finset ℕ)
    (hp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hl : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) * (((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
        ((((2 ^ 0 * z ^ 2 : ℕ) : ℚ) / (((2 ^ 0 * z ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2)))) := by
  classical
  have ht := zleaves_except2 (L := L) (z := z) (s := s) (s2 := 0) (q0 := q0) hz hz5 hs
    (fun k h1 h2 => by omega) hp hl
  set T := L.filter (fun x => z ∣ x + 1) with hT
  have heq : T.filter (fun x => ¬ x = q0) = T.erase q0 := by
    ext x
    simp [and_comm]
  rw [heq] at ht
  have hq1 : (1 : ℚ) ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
    have : (2 : ℚ) ≤ q0 := by exact_mod_cast hq0
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hT0 : (0 : ℚ) ≤ ∏ x ∈ T.erase q0, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx =>
      B_nonneg (hp x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).1.one_lt.le
  by_cases h : q0 ∈ T
  · rw [← Finset.mul_prod_erase T _ h]
    exact mul_le_mul_of_nonneg_left ht (by linarith)
  · rw [Finset.erase_eq_of_notMem h] at ht hT0
    exact ht.trans (le_mul_of_one_le_left (hT0.trans ht) hq1)

/-- When `a ≠ 4 mod 8`, a prime `c = 2 mod 3` of `2 ^ a + 1` is a simple prime `≥ 257`. -/
theorem pin {a z e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz257 : z < 257)
    (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (ha : a ≠ 0) (ha4 : a % 4 = 0) (ha8 : a % 8 ≠ 4)
    (hr : ∀ r ∈ ({4, 5, 6, 7, 8, 9, 10} : Finset ℕ), a % 2 ^ (r + 1) ≠ 2 ^ r) :
    ∃ q ∈ P, 3 ∣ q + 1 ∧ 257 ≤ q := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, F2, -, -, -, -, -, -⟩ := facts hP hK E
  have hme : Even a := Nat.even_iff.mpr (by omega)
  obtain ⟨c, k, t, hc, hc2, hc3, hcm, hk, hcF, ht, hmt⟩ := exists_fermat_prime ha hme
  have hc257 : 257 ≤ c := by
    by_cases h16 : a % 16 = 8
    · obtain rfl : k = 3 := v2_eq_three ht hmt h16
      exact ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (by simpa using hcF)).ge
    · have hk11 := v2_large ht hmt ha4 ha8 h16 (hr 4 (by decide)) (hr 5 (by decide))
        (hr 6 (by decide)) (hr 7 (by decide)) (hr 8 (by decide)) (hr 9 (by decide)) (hr 10 (by decide))
      exact le_trans (by norm_num) (ge_4097 hc hk11 (two_pow_succ_dvd_pred hc hcF))
  exact ⟨c, F2 c hc hc2 (by rw [Finset.mem_singleton]; omega) hcm, by omega, hc257⟩

theorem sub7 : ({4, 5, 6, 7, 8, 9, 10} : Finset ℕ) ⊆
    ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ) := by
  decide

theorem dead_11 {m e q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hqP : q ∈ P) (h3q : 3 ∣ q + 1) (hq : 257 ≤ q) (hm : 11 ≤ m) (he : 3 ≤ e) : False := by
  have hz : Nat.Prime 11 := by norm_num
  have hs : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → (2 ^ k * 11 - 1).Prime → 2 ^ k * 11 - 1 = 43 := by
    intro k a1 a2
    interval_cases k <;> norm_num
  exact pinned (e0 := 3) hP hz (by norm_num) E hqP h3q hq hm he _
    (fun L hLP hl => leaf (s := 6) (q0 := 43) hz (by norm_num) (by norm_num) hs L (fun x hx => hP x (hLP hx)) hl)
    (by norm_num)

theorem dead_13 {m e q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 13 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 13 ^ e * ∏ p ∈ P, p)
    (hqP : q ∈ P) (h3q : 3 ∣ q + 1) (hq : 257 ≤ q) (hm : 11 ≤ m) (he : 3 ≤ e) : False := by
  have hz : Nat.Prime 13 := by norm_num
  have hs : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → (2 ^ k * 13 - 1).Prime → 2 ^ k * 13 - 1 = 103 := by
    intro k a1 a2
    interval_cases k <;> norm_num
  exact pinned (e0 := 3) hP hz (by norm_num) E hqP h3q hq hm he _
    (fun L hLP hl => leaf (s := 6) (q0 := 103) hz (by norm_num) (by norm_num) hs L (fun x hx => hP x (hLP hx)) hl)
    (by norm_num)

theorem dead_17 {m e q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hqP : q ∈ P) (h3q : 3 ∣ q + 1) (hq : 257 ≤ q) (hm : 11 ≤ m) (he : 3 ≤ e) : False := by
  have hz : Nat.Prime 17 := by norm_num
  have hs : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → (2 ^ k * 17 - 1).Prime → 2 ^ k * 17 - 1 = 67 := by
    intro k a1 a2
    interval_cases k <;> norm_num
  exact pinned (e0 := 3) hP hz (by norm_num) E hqP h3q hq hm he _
    (fun L hLP hl => leaf (s := 3) (q0 := 67) hz (by norm_num) (by norm_num) hs L (fun x hx => hP x (hLP hx)) hl)
    (by norm_num)

theorem dead_19 {m e q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (hqP : q ∈ P) (h3q : 3 ∣ q + 1) (hq : 257 ≤ q) (hm : 11 ≤ m) (he : 3 ≤ e) : False := by
  have hz : Nat.Prime 19 := by norm_num
  have hs : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → (2 ^ k * 19 - 1).Prime → 2 ^ k * 19 - 1 = 37 := by
    intro k a1 a2
    interval_cases k <;> norm_num
  exact pinned (e0 := 3) hP hz (by norm_num) E hqP h3q hq hm he _
    (fun L hLP hl => leaf (s := 2) (q0 := 37) hz (by norm_num) (by norm_num) hs L (fun x hx => hP x (hLP hx)) hl)
    (by norm_num)

theorem dead {m e z q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hzm : z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hqP : q ∈ P) (h3q : 3 ∣ q + 1) (hq : 257 ≤ q) (hm : 11 ≤ m) (he : 3 ≤ e) : False := by
  rcases hzm with rfl | rfl | rfl | rfl
  · exact dead_11 hP E hqP h3q hq hm he
  · exact dead_13 hP E hqP h3q hq hm he
  · exact dead_17 hP E hqP h3q hq hm he
  · exact dead_19 hP E hqP h3q hq hm he

theorem dead17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hsml : ∀ p ∈ P, p ≠ 5 ∧ p ≠ 11 ∧ p ≠ 17) (hm : 11 ≤ m) (he : 3 ≤ e) : False := by
  have hz : Nat.Prime 17 := by norm_num
  have hs : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → (2 ^ k * 17 - 1).Prime → 2 ^ k * 17 - 1 = 67 := by
    intro k a1 a2
    interval_cases k <;> norm_num
  exact no_small (e0 := 3) hP E hsml hm he _
    (fun L hLP hl => leaf (s := 3) (q0 := 67) hz (by norm_num) (by norm_num) hs L (fun x hx => hP x (hLP hx)) hl)
    (by norm_num)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
  classical
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max 10 (max A1 A2), fun n h z hz hzmem hS he c6 _ _ c20 c28 c8 c16 _ _ cr ha4 => ?_⟩
  by_cases hle : padicValNat 2 n ≤ 10
  · exact hle.trans (le_max_left _ _)
  have hm : 11 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzmem' := hzmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem'
  have hz2 : z ≠ 2 := by omega
  have hz5 : 5 ≤ z := by omega
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS z).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization z := by omega
  have he3 : 3 ≤ n.factorization z := by omega
  obtain ⟨P, hPdef⟩ : ∃ P, P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := ⟨_, rfl⟩
  rw [← hPdef] at hP E
  have hmemP : ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ z := by
    intro p
    rw [hPdef, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨b1, b2, b3, b4⟩, b5⟩
      exact ⟨b2, b3, b1, b5⟩
    · rintro ⟨b2, b3, b1, b5⟩
      exact ⟨⟨b1, b2, b3, h.2.ne'⟩, b5⟩
  have hr : ∀ r ∈ ({4, 5, 6, 7, 8, 9, 10} : Finset ℕ), padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r :=
    fun r hr' => cr r (sub7 hr')
  by_cases ha8 : padicValNat 2 n % 8 = 4
  · obtain rfl : z = 17 := by
      by_contra hne
      exact c8 hne ha8
    have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ n.factorization 17 → c ∈ ({17} : Finset ℕ) := fun c hc hcd =>
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
    have only : ∀ x ∈ P, 3 ∣ x + 1 → ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 3 ∣ p + 1 → p = x ∨ p = 2 := by
      intro x hx hx3 p hp hpn hp17 hp3
      by_cases hp2 : p = 2
      · exact Or.inr hp2
      · exact Or.inl (F3 3 Nat.prime_three (by norm_num) (by decide) p
          ((hmemP p).mpr ⟨hp, hpn, hp2, hp17⟩) x hx hp3 hx3)
    by_cases h5 : 5 ∣ n
    · have h5P : 5 ∈ P := (hmemP 5).mpr ⟨by norm_num, h5, by norm_num, by norm_num⟩
      have h11 : ¬ 11 ∣ n := by
        intro h11
        have := only 5 h5P (by norm_num) 11 (by norm_num) h11 (by norm_num) (by norm_num)
        omega
      exact (h1 n h hS he ha8 c6 c20 (c28 (by norm_num)) h5 h11 (only 5 h5P (by norm_num))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    by_cases h11 : 11 ∣ n
    · have h11P : 11 ∈ P := (hmemP 11).mpr ⟨by norm_num, h11, by norm_num, by norm_num⟩
      exact (h2 n h hS he ha8 c6 c20 (c28 (by norm_num)) h11 h5 (only 11 h11P (by norm_num))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    exfalso
    refine dead17 hP E ?_ hm he3
    intro p hp
    obtain ⟨_, hpn, _, hp17⟩ := (hmemP p).mp hp
    exact ⟨fun hh => h5 (hh ▸ hpn), fun hh => h11 (hh ▸ hpn), hp17⟩
  exfalso
  obtain ⟨q, hqP, h3q, hq⟩ := pin hP hz (by omega) E (by omega) ha4 ha8 hr
  exact dead hP hz hzmem' E hqP h3q hq hm he3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
