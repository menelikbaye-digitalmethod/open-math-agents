import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H3
-- Credit: @joshuadc11

/-!
Eliminates the branch `¬ 19 ∣ n ∧ ¬ 31 ∣ n` completely using `zleaves_except` (splitting on `67 ∣ n`),
forces `61 ∣ n ∨ 67 ∣ n ∨ 79 ∣ n ∨ 127 ∣ n` when `¬ 19 ∣ n ∧ 31 ∣ n`,
forces `37 ∣ n ∨ 67 ∣ n ∨ 127 ∣ n ∨ 151 ∣ n ∨ 271 ∣ n` when `19 ∣ n ∧ ¬ 31 ∣ n`,
and forces all remaining prime factors above `151` when `19 ∣ n ∧ 31 ∣ n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen mersenne_bound
  two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_nonneg zleaf_bound fiber_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill nx7 nx31 far_step
  zleaves_except table_close kk_le)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → 31 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ) → 151 < p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → ¬ 31 ∣ n →
    (37 ∣ n ∨ 67 ∣ n ∨ 127 ∣ n ∨ 151 ∣ n ∨ 271 ∣ n) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    ¬ 19 ∣ n → 31 ∣ n →
    (61 ∣ n ∨ 67 ∣ n ∨ 79 ∣ n ∨ 127 ∣ n) →
    padicValNat 2 n ≤ A

lemma weights_close_gen {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e)
    (β : ℕ → ℚ)
    (bounds : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hle : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (zbound : ℚ) (hz0 : 0 ≤ zbound)
    (hzbound : ∀ L : Finset ℕ, L ⊆ P →
      (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ ({17} : Finset ℕ)) →
      ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), β x ≤ zbound)
    (hlt : (1 + 1 / (2 : ℚ)^11) * (((1 + 17^4 : ℕ) : ℚ) / (17^4 : ℕ)) *
      ((β 3 * β 7 * β 31 * β 127 * (2048/2047)) * zbound) < 2) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L, sub, leaf, master⟩ := master_gen hP hK (by positivity) E β bounds edge
  have pos (x : ℕ) (hx : x ∈ L) : 0 < β x :=
    lt_of_lt_of_le (by positivity) (bounds x (sub hx)).1
  have mers := mersenne_bound β (L.filter (fun x => ¬ 17 ∣ x + 1))
    (fun x hx => (hP x (sub (Finset.mem_filter.mp hx).1)).1)
    (fun x hx => two_pow_of_no_odd_prime (fun c hc h2 hd =>
      (Finset.mem_filter.mp hx).2 ((Finset.mem_singleton.mp (leaf x (Finset.mem_filter.mp hx).1 c hc h2 hd)) ▸ hd)))
    (fun x hx => ⟨pos x (Finset.mem_filter.mp hx).1, (bounds x (sub (Finset.mem_filter.mp hx).1)).2⟩)
    hle
  have zw := hzbound L sub leaf
  let C : ℚ := (β 3 * β 7 * β 31 * β 127) * (2048 / 2047)
  have Cpos : 0 ≤ C := by
    obtain ⟨h3, h7, h31, h127⟩ := hle
    dsimp [C]
    positivity
  have prodBound := mul_le_mul mers zw
    (Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le) Cpos
  rw [mul_comm (∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x) _,
    Finset.prod_filter_mul_prod_filter_not] at prodBound
  have master' := master.trans (mul_le_mul_of_nonneg_left prodBound (by positivity))
  exact table_close ha master' (by positivity) (kk_le (by decide : 1 ≤ 17) (le_refl 17) he)
    Cpos hz0 (le_refl _) (by norm_num [C] at hlt ⊢; exact hlt)

private lemma zleaves_17_except67 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ ({17} : Finset ℕ)) :
    ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3)) *
        (((2 ^ 3 * 17 : ℕ) : ℚ) / (((2 ^ 3 * 17 : ℕ) : ℚ) - 2)) := by
  refine zleaves_except (z := 17) (s := 3) (q0 := 67) (by norm_num) (by norm_num)
    (fun k hk1 hk3 hp => by interval_cases k <;> first | rfl | (exfalso; norm_num at hp))
    hLp (fun x hx c hc h2 hd => Finset.mem_singleton.mp (hleaf x hx c hc h2 hd))

private lemma zleaves_17_except_67_271 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ ({17} : Finset ℕ)) :
    ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67 ∧ x ≠ 271),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3)) *
        (((2 ^ 5 * 17 : ℕ) : ℚ) / (((2 ^ 5 * 17 : ℕ) : ℚ) - 2)) := by
  classical
  have hz : Nat.Prime 17 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 17 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => 17 ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 17 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 17) (by norm_num)
      (fun c hc h2 hd => Finset.mem_singleton.mp (hleaf x hxL c hc h2 hd))
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (17 ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hA : ∏ x ∈ ((L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67 ∧ x ≠ 271)).filter
        (fun x => 17 ^ 2 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3) :=
    zleaf_bound (z := 17) (by norm_num) 2 (by norm_num) _ (fun x hx => by
      obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, j, hk, hj, hkj⟩ := hform x (Finset.mem_filter.mp hx1).1
      refine ⟨k, j, hk, ?_, hkj⟩
      by_contra hj2
      have hj1 : j = 1 := by omega
      subst hj1
      rw [hkj, pow_one, pow_two] at hzz
      exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hzz))
  have hB' : ∏ x ∈ ((L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67 ∧ x ≠ 271)).filter
        (fun x => ¬ 17 ^ 2 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((2 ^ 5 * 17 : ℕ) : ℚ) / (((2 ^ 5 * 17 : ℕ) : ℚ) - 2) :=
    fiber_bound (u := 2 ^ 5 * 17) (by norm_num) _ (fun x hx => by
      obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx2, hxq⟩ := Finset.mem_filter.mp hx1
      obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx2
      have hj1 : j = 1 := by
        by_contra hne
        apply hzz
        rw [hkj]
        exact Dvd.dvd.mul_left (pow_dvd_pow 17 (by omega)) _
      rw [hj1, pow_one] at hkj
      have hxL : x ∈ L := (Finset.mem_filter.mp hx2).1
      have hks : 5 < k := by
        by_contra hle
        have hx' : x = 2 ^ k * 17 - 1 := by omega
        have hxp : (2 ^ k * 17 - 1).Prime := hx' ▸ (hLp x hxL).1
        interval_cases k
        · norm_num at hxp
        · exact hxq.1 (by omega)
        · norm_num at hxp
        · exact hxq.2 (by omega)
        · norm_num at hxp
      refine ⟨k - 5, by omega, ?_⟩
      rw [hkj, ← mul_assoc, ← pow_add]
      congr 2
      omega)
  rw [← Finset.prod_filter_mul_prod_filter_not
    ((L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67 ∧ x ≠ 271)) (fun x => 17 ^ 2 ∣ x + 1)]
  exact mul_le_mul hA hB' (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1) (by norm_num)

private lemma nx5_no19 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp19 : p ≠ 19)
    (hd : 5 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h25 : ¬ 25 ∣ p + 1) : 79 ≤ p := by
  by_contra! small
  obtain ⟨k, hk⟩ := hd
  have hk16 : k < 16 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;> first
    | omega
    | (norm_num at hp; done)
    | (exact absurd (by decide) h3; done)
    | (exact absurd (by decide) h25; done)

private lemma nx5_no19_79 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp19 : p ≠ 19) (hp79 : p ≠ 79)
    (hd : 5 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h25 : ¬ 25 ∣ p + 1) : 109 ≤ p := by
  by_contra! small
  obtain ⟨k, hk⟩ := hd
  have hk22 : k < 22 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;> first
    | omega
    | (norm_num at hp; done)
    | (exact absurd (by decide) h3; done)
    | (exact absurd (by decide) h25; done)

private lemma nx19_no37_151 {p : ℕ} (hp : p.Prime) (hp37 : p ≠ 37) (hp151 : p ≠ 151)
    (hd : 19 ∣ p + 1)
    (hl : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → 19 ≤ d) :
    607 ≤ p := by
  by_contra! small
  obtain ⟨k, hk⟩ := hd
  have hk32 : k < 32 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 5 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 7 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 11 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 13 (by norm_num) (by decide) (by decide) (by decide); omega)

private lemma nx67 {p : ℕ} (hp : p.Prime) (hd : 67 ∣ p + 1)
    (hl : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → 67 ≤ d) :
    2143 ≤ p := by
  by_contra! small
  obtain ⟨k, hk⟩ := hd
  have hk32 : k < 32 := by omega
  obtain rfl : p = 67 * k - 1 := by omega
  interval_cases k <;> first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 5 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 7 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 11 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 13 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 19 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 23 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 29 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 31 (by norm_num) (by decide) (by decide) (by decide); omega)

private lemma no19_no31_no67 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e)
    (h5 : 5 ∈ P) (h13 : 13 ∉ P) (h19 : 19 ∉ P) (h31 : 31 ∉ P) (h67 : 67 ∉ P) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close, _, _, _, _, squareFree, _, _⟩ := facts hP hK E
  let β (p : ℕ) : ℚ :=
    if p = 3 then (4/3)*(6/5)*(80/78) else
    if p = 5 then (6/5)*(80/78) else
    if p = 7 then (8/7)*(182/180) else
    if p = 31 then 1 else
    if p = 127 then (128/127)*(4064/4062) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · subst p; exact (h31 hp).elim
    by_cases e127 : p = 127
    · subst p; norm_num [β]
    simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl changed
    have hpp := (hP p hp).1
    have hb := (bounds p hp).2
    by_cases ec3 : c = 3
    · subst c
      have hne5 : p = 5 ∨ 11 ≤ p := by
        by_contra! h
        have tab : ∀ j : Fin 11, j.val.Prime → j.val ≠ 2 → 3 ∣ j.val + 1 → j.val = 5 := by decide
        have herr := tab ⟨p, by omega⟩ hpp (hP p hp).2 hd
        exact h.1 herr
      rcases hne5 with rfl | hfar
      · norm_num [β]
      · exact far_step (c := 3) (N := 11) (by decide) hfar hb (by norm_num [β])
    by_cases ec5 : c = 5
    · subst c
      have h3 : ¬ 3 ∣ p + 1 := fun d3 => by
        have := hl 3 (by norm_num) (by decide) (by decide) d3
        omega
      have h25 : ¬ 25 ∣ p + 1 := squareFree 5 (by norm_num) (by decide) (by decide) p hp
      have hfar := nx5_no19 hpp (hP p hp).2 (fun e => h19 (e ▸ hp)) hd h3 h25
      exact far_step (c := 5) (N := 79) (by decide) hfar hb (by norm_num [β])
    by_cases ec7 : c = 7
    · subst c
      rcases nx7 (by decide : 17 ≤ 17) hpp hd
          (squareFree 7 (by norm_num) (by decide) (by decide) p hp) hl with rfl | hfar
      · exact (h13 hp).elim
      · exact far_step (c := 7) (N := 181) (by decide) hfar hb (by norm_num [β])
    by_cases ec31 : c = 31
    · subst c; exact (h31 hc).elim
    by_cases ec127 : c = 127
    · subst c
      have hfar : 4063 ≤ p := by
        by_contra! small
        obtain ⟨k, hk⟩ := hd
        have hk32 : k < 32 := by omega
        obtain rfl : p = 127 * k - 1 := by omega
        interval_cases k <;> first
          | omega
          | (norm_num at hpp; done)
          | (have := hl 3 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 5 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 7 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 13 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 19 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 23 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 29 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 31 (by norm_num) (by decide) (by decide) (by decide); omega)
      exact far_step (c := 127) (N := 4063) (by decide) hfar hb (by norm_num [β])
    exact (changed (by simp [β, ec3, ec5, ec7, ec31, ec127])).elim
  refine weights_close_gen hP E ha he β bounds edge (by norm_num [β])
    (((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3)) * (((2 ^ 3 * 17 : ℕ) : ℚ) / (((2 ^ 3 * 17 : ℕ) : ℚ) - 2)))
    (by norm_num) (fun L sub leaf => ?_) (by norm_num [β])
  have hno67 : L.filter (fun x => 17 ∣ x + 1) =
      (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hd⟩ => ⟨⟨hx, hd⟩, fun e => h67 (sub (e ▸ hx))⟩, fun ⟨h, _⟩ => h⟩
  rw [hno67]
  have hle : ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67), β x ≤
      ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => le_trans (by positivity) (bounds x (sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1)
      (fun x hx => (bounds x (sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).2)
  exact hle.trans (zleaves_17_except67 (fun x hx => hP x (sub hx)) leaf)

private lemma no19_no31_yes67 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e)
    (h13 : 13 ∉ P) (h19 : 19 ∉ P) (h31 : 31 ∉ P) (h67 : 67 ∈ P) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, squareFree, _, _⟩ := facts hP hK E
  let β (p : ℕ) : ℚ :=
    if p = 3 then (4/3)*(6/5)*(80/78) else
    if p = 5 then (6/5)*(80/78) else
    if p = 7 then (8/7)*(182/180) else
    if p = 31 then 1 else
    if p = 67 then (68/67)*(2144/2142) else
    if p = 127 then (128/127)*(4064/4062) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · subst p; exact (h31 hp).elim
    by_cases e67 : p = 67
    · subst p; norm_num [β]
    by_cases e127 : p = 127
    · subst p; norm_num [β]
    simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e67, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl changed
    have hpp := (hP p hp).1
    have hb := (bounds p hp).2
    by_cases ec3 : c = 3
    · subst c
      have hne5 : p = 5 ∨ 11 ≤ p := by
        by_contra! h
        have tab : ∀ j : Fin 11, j.val.Prime → j.val ≠ 2 → 3 ∣ j.val + 1 → j.val = 5 := by decide
        have herr := tab ⟨p, by omega⟩ hpp (hP p hp).2 hd
        exact h.1 herr
      rcases hne5 with rfl | hfar
      · norm_num [β]
      · exact far_step (c := 3) (N := 11) (by decide) hfar hb (by norm_num [β])
    by_cases ec5 : c = 5
    · subst c
      have h3 : ¬ 3 ∣ p + 1 := fun d3 => by
        have := hl 3 (by norm_num) (by decide) (by decide) d3
        omega
      have h25 : ¬ 25 ∣ p + 1 := squareFree 5 (by norm_num) (by decide) (by decide) p hp
      have hfar := nx5_no19 hpp (hP p hp).2 (fun e => h19 (e ▸ hp)) hd h3 h25
      exact far_step (c := 5) (N := 79) (by decide) hfar hb (by norm_num [β])
    by_cases ec7 : c = 7
    · subst c
      rcases nx7 (by decide : 17 ≤ 17) hpp hd
          (squareFree 7 (by norm_num) (by decide) (by decide) p hp) hl with rfl | hfar
      · exact (h13 hp).elim
      · exact far_step (c := 7) (N := 181) (by decide) hfar hb (by norm_num [β])
    by_cases ec31 : c = 31
    · subst c; exact (h31 hc).elim
    by_cases ec67 : c = 67
    · subst c
      have hfar := nx67 hpp hd hl
      exact far_step (c := 67) (N := 2143) (by decide) hfar hb (by norm_num [β])
    by_cases ec127 : c = 127
    · subst c
      have hfar : 4063 ≤ p := by
        by_contra! small
        obtain ⟨k, hk⟩ := hd
        have hk32 : k < 32 := by omega
        obtain rfl : p = 127 * k - 1 := by omega
        interval_cases k <;> first
          | omega
          | (norm_num at hpp; done)
          | (have := hl 3 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 5 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 7 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 13 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 19 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 23 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 29 (by norm_num) (by decide) (by decide) (by decide); omega)
          | (have := hl 31 (by norm_num) (by decide) (by decide) (by decide); omega)
      exact far_step (c := 127) (N := 4063) (by decide) hfar hb (by norm_num [β])
    exact (changed (by simp [β, ec3, ec5, ec7, ec31, ec67, ec127])).elim
  refine weights_close_gen hP E ha he β bounds edge (by norm_num [β])
    (β 67 * (((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3)) * (((2 ^ 3 * 17 : ℕ) : ℚ) / (((2 ^ 3 * 17 : ℕ) : ℚ) - 2))))
    (by norm_num [β]) (fun L sub leaf => ?_) (by norm_num [β])
  have htail : ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67), β x ≤
      ((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3)) *
        (((2 ^ 3 * 17 : ℕ) : ℚ) / (((2 ^ 3 * 17 : ℕ) : ℚ) - 2)) := by
    have hle : ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67), β x ≤
        ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67),
          (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => le_trans (by positivity) (bounds x (sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1)
        (fun x hx => (bounds x (sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).2)
    exact hle.trans (zleaves_17_except67 (fun x hx => hP x (sub hx)) leaf)
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 17 ∣ x + 1)) (fun x => x = 67)]
  have hpart1 : ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x = 67), β x ≤ β 67 := by
    by_cases hm : 67 ∈ L.filter (fun x => 17 ∣ x + 1)
    · have heq : (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x = 67) = {67} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_filter.mp (h ▸ hm), h⟩⟩
      rw [heq, Finset.prod_singleton]
    · have heq : (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x = 67) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx e
        exact hm (Finset.mem_filter.mpr (e ▸ hx))
      rw [heq, Finset.prod_empty]
      norm_num [β]
  exact mul_le_mul hpart1 htail (Finset.prod_nonneg fun x hx =>
    le_trans (by positivity) (bounds x (sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1)
    (by norm_num [β])

private lemma no19_yes31_none {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e)
    (h13 : 13 ∉ P) (h19 : 19 ∉ P) (h61 : 61 ∉ P) (h67 : 67 ∉ P) (h79 : 79 ∉ P) (h127 : 127 ∉ P) :
    False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, squareFree, _, _⟩ := facts hP hK E
  let β (p : ℕ) : ℚ :=
    if p = 3 then (4/3)*(6/5)*(110/108) else
    if p = 5 then (6/5)*(110/108) else
    if p = 7 then (8/7)*(182/180) else
    if p = 31 then (32/31)*(992/990) else
    if p = 127 then 1 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · subst p; norm_num [β]
    by_cases e127 : p = 127
    · subst p; exact (h127 hp).elim
    simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl changed
    have hpp := (hP p hp).1
    have hb := (bounds p hp).2
    by_cases ec3 : c = 3
    · subst c
      have hne5 : p = 5 ∨ 11 ≤ p := by
        by_contra! h
        have tab : ∀ j : Fin 11, j.val.Prime → j.val ≠ 2 → 3 ∣ j.val + 1 → j.val = 5 := by decide
        have herr := tab ⟨p, by omega⟩ hpp (hP p hp).2 hd
        exact h.1 herr
      rcases hne5 with rfl | hfar
      · norm_num [β]
      · exact far_step (c := 3) (N := 11) (by decide) hfar hb (by norm_num [β])
    by_cases ec5 : c = 5
    · subst c
      have h3 : ¬ 3 ∣ p + 1 := fun d3 => by
        have := hl 3 (by norm_num) (by decide) (by decide) d3
        omega
      have h25 : ¬ 25 ∣ p + 1 := squareFree 5 (by norm_num) (by decide) (by decide) p hp
      have hfar := nx5_no19_79 hpp (hP p hp).2 (fun e => h19 (e ▸ hp)) (fun e => h79 (e ▸ hp)) hd h3 h25
      exact far_step (c := 5) (N := 109) (by decide) hfar hb (by norm_num [β])
    by_cases ec7 : c = 7
    · subst c
      rcases nx7 (by decide : 17 ≤ 17) hpp hd
          (squareFree 7 (by norm_num) (by decide) (by decide) p hp) hl with rfl | hfar
      · exact (h13 hp).elim
      · exact far_step (c := 7) (N := 181) (by decide) hfar hb (by norm_num [β])
    by_cases ec31 : c = 31
    · subst c
      rcases nx31 (by decide : 17 ≤ 17) hpp hd hl with rfl | hfar
      · exact (h61 hp).elim
      · exact far_step (c := 31) (N := 991) (by decide) hfar hb (by norm_num [β])
    by_cases ec127 : c = 127
    · subst c; exact (h127 hc).elim
    exact (changed (by simp [β, ec3, ec5, ec7, ec31, ec127])).elim
  refine weights_close_gen hP E ha he β bounds edge (by norm_num [β])
    (((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3)) * (((2 ^ 3 * 17 : ℕ) : ℚ) / (((2 ^ 3 * 17 : ℕ) : ℚ) - 2)))
    (by norm_num) (fun L sub leaf => ?_) (by norm_num [β])
  have hno67 : L.filter (fun x => 17 ∣ x + 1) =
      (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hd⟩ => ⟨⟨hx, hd⟩, fun e => h67 (sub (e ▸ hx))⟩, fun ⟨h, _⟩ => h⟩
  rw [hno67]
  have hle : ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67), β x ≤
      ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => ¬ x = 67),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => le_trans (by positivity) (bounds x (sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1)
      (fun x hx => (bounds x (sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).2)
  exact hle.trans (zleaves_17_except67 (fun x hx => hP x (sub hx)) leaf)

private lemma yes19_no31_none {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e)
    (h13 : 13 ∉ P) (h19 : 19 ∈ P) (h31 : 31 ∉ P) (h37 : 37 ∉ P)
    (h67 : 67 ∉ P) (h127 : 127 ∉ P) (h151 : 151 ∉ P) (h271 : 271 ∉ P) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, unique, _, _, squareFree, _, _⟩ := facts hP hK E
  let β (p : ℕ) : ℚ :=
    if p = 3 then (4/3)*(6/5)*(20/19)*(608/606) else
    if p = 5 then (6/5)*(20/19)*(608/606) else
    if p = 7 then (8/7)*(182/180) else
    if p = 19 then (20/19)*(608/606) else
    if p = 31 then 1 else
    if p = 127 then 1 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · subst p; exact (h31 hp).elim
    by_cases e127 : p = 127
    · subst p; exact (h127 hp).elim
    simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e19, if_neg e31, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl changed
    have hpp := (hP p hp).1
    have hb := (bounds p hp).2
    by_cases ec3 : c = 3
    · subst c
      have hne5 : p = 5 ∨ 11 ≤ p := by
        by_contra! h
        have tab : ∀ j : Fin 11, j.val.Prime → j.val ≠ 2 → 3 ∣ j.val + 1 → j.val = 5 := by decide
        have herr := tab ⟨p, by omega⟩ hpp (hP p hp).2 hd
        exact h.1 herr
      rcases hne5 with rfl | hfar
      · norm_num [β]
      · exact far_step (c := 3) (N := 11) (by decide) hfar hb (by norm_num [β])
    by_cases ec5 : c = 5
    · subst c
      have hp19 : p = 19 :=
        unique 5 (by norm_num) (by decide) (by decide) p hp 19 h19 hd (by decide)
      subst p; norm_num [β]
    by_cases ec7 : c = 7
    · subst c
      rcases nx7 (by decide : 17 ≤ 17) hpp hd
          (squareFree 7 (by norm_num) (by decide) (by decide) p hp) hl with rfl | hfar
      · exact (h13 hp).elim
      · exact far_step (c := 7) (N := 181) (by decide) hfar hb (by norm_num [β])
    by_cases ec19 : c = 19
    · subst c
      have hfar := nx19_no37_151 hpp (fun e => h37 (e ▸ hp)) (fun e => h151 (e ▸ hp)) hd hl
      exact far_step (c := 19) (N := 607) (by decide) hfar hb (by norm_num [β])
    by_cases ec31 : c = 31
    · subst c; exact (h31 hc).elim
    by_cases ec127 : c = 127
    · subst c; exact (h127 hc).elim
    exact (changed (by simp [β, ec3, ec5, ec7, ec19, ec31, ec127])).elim
  refine weights_close_gen hP E ha he β bounds edge (by norm_num [β])
    (((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 3)) * (((2 ^ 5 * 17 : ℕ) : ℚ) / (((2 ^ 5 * 17 : ℕ) : ℚ) - 2)))
    (by norm_num) (fun L sub leaf => ?_) (by norm_num [β])
  have hno : L.filter (fun x => 17 ∣ x + 1) =
      (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67 ∧ x ≠ 271) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hd⟩ => ⟨⟨hx, hd⟩, fun e => h67 (sub (e ▸ hx)), fun e => h271 (sub (e ▸ hx))⟩,
      fun ⟨h, _⟩ => h⟩
  rw [hno]
  have hle : ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67 ∧ x ≠ 271), β x ≤
      ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67 ∧ x ≠ 271),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => le_trans (by positivity) (bounds x (sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1)
      (fun x hx => (bounds x (sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).2)
  exact hle.trans (zleaves_17_except_67_271 (fun x hx => hP x (sub hx)) leaf)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3.H3 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 10 (max A (max B C)), fun n h hrep he ha hcop h7n h5n h13n hsup => ?_⟩
  by_cases low : padicValNat 2 n ≤ 10
  · exact low.trans (le_max_left _ _)
  have hz : Nat.Prime 17 := by norm_num
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hrep 17).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 17 := by
    have hd : 256 ∣ n.factorization 17 := Nat.dvd_of_mod_eq_zero he
    have hpos : 0 < n.factorization 17 := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hrep
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have in_n (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have to_mem (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using h17⟩
  have not_mem (p : ℕ) (hd : ¬ p ∣ n) : p ∉ P := fun hp => hd (in_n p hp)
  have h5 : 5 ∈ P := to_mem 5 (by decide) (by decide) (by decide) h5n
  have h7 : 7 ∈ P := to_mem 7 (by decide) (by decide) (by decide) h7n
  have h13 : 13 ∉ P := not_mem 13 h13n
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close, _⟩ := facts hP hK E
  have h3 : 3 ∈ P := close 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  by_cases h19 : 19 ∣ n
  · have h19P : 19 ∈ P := to_mem 19 (by decide) (by decide) (by decide) h19
    by_cases h31 : 31 ∣ n
    · have h31P : 31 ∈ P := to_mem 31 (by decide) (by decide) (by decide) h31
      have base : ({3, 5, 7, 19, 31} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have gap151 (p : ℕ) (hp : p ∈ n.primeFactors)
          (hx : p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ)) : 151 < p := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        obtain ⟨h2, h3', h5', h7', h17', h19', h31'⟩ := hx
        have pp := Nat.mem_primeFactors.mp hp
        have pP := to_mem p pp.1 h2 h17' pp.2.1
        by_contra! small
        apply lower_kill hP hz E (S := insert p ({3, 5, 7, 19, 31} : Finset ℕ))
          (Finset.insert_subset pP base)
        have outside : p ∉ ({3, 5, 7, 19, 31} : Finset ℕ) := by
          simp [h3', h5', h7', h19', h31']
        rw [Finset.prod_insert outside]
        have pos : (0 : ℚ) < p := by exact_mod_cast pp.1.pos
        have leq : (p : ℚ) ≤ 151 := by exact_mod_cast small
        have step : (1 + 1 / (151 : ℚ)) ≤ 1 + 1 / (p : ℚ) :=
          add_le_add_right (one_div_le_one_div_of_le pos leq) 1
        have prod_val : (2 : ℚ) ≤ (1 + 1 / (151 : ℚ)) *
            ∏ q ∈ ({3, 5, 7, 19, 31} : Finset ℕ), (1 + 1 / (q : ℚ)) := by
          norm_num [Finset.prod_insert, Finset.prod_singleton]
        exact prod_val.trans (mul_le_mul_of_nonneg_right step (Finset.prod_nonneg fun _ _ => by positivity))
      have hh := hA n h hrep he ha hcop h7n h5n h13n hsup h19 h31 gap151
      omega
    · by_cases hsmall : 37 ∣ n ∨ 67 ∣ n ∨ 127 ∣ n ∨ 151 ∣ n ∨ 271 ∣ n
      · have hh := hB n h hrep he ha hcop h7n h5n h13n hsup h19 h31 hsmall
        omega
      · simp only [not_or] at hsmall
        obtain ⟨hn37, hn67, hn127, hn151, hn271⟩ := hsmall
        exact (yes19_no31_none hP E (by omega) he4 h13 h19P (not_mem 31 h31) (not_mem 37 hn37)
          (not_mem 67 hn67) (not_mem 127 hn127) (not_mem 151 hn151) (not_mem 271 hn271)).elim
  · by_cases h31 : 31 ∣ n
    · by_cases hsmall : 61 ∣ n ∨ 67 ∣ n ∨ 79 ∣ n ∨ 127 ∣ n
      · have hh := hC n h hrep he ha hcop h7n h5n h13n hsup h19 h31 hsmall
        omega
      · simp only [not_or] at hsmall
        obtain ⟨hn61, hn67, hn79, hn127⟩ := hsmall
        exact (no19_yes31_none hP E (by omega) he4 h13 (not_mem 19 h19)
          (not_mem 61 hn61) (not_mem 67 hn67) (not_mem 79 hn79) (not_mem 127 hn127)).elim
    · by_cases h67 : 67 ∣ n
      · exact (no19_no31_yes67 hP E (by omega) he4 h13 (not_mem 19 h19) (not_mem 31 h31)
          (to_mem 67 (by decide) (by decide) (by decide) h67)).elim
      · exact (no19_no31_no67 hP E (by omega) he4 h5 h13 (not_mem 19 h19) (not_mem 31 h31)
          (not_mem 67 h67)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1
