import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-!
# Prime support split when 257 is the unique repeated odd prime and 19 does not divide n

Starting from `5 ∣ n` and `¬ 19 ∣ n` (with `257` the unique repeated odd prime),
any unitary perfect number `n` with `11 ≤ padicValNat 2 n` satisfies:
1. `3 ∣ n` (since `3 ∣ 5 + 1`),
2. `7 ∣ n` (by a leaf-chain upper bound at `3` and `5`),
3. either `13 ∣ n` (in which case no odd prime `q ∈ (13, 64]` can divide `n`, as
   `(4/3) * (6/5) * (8/7) * (14/13) * (65/64) = 2`), or `¬ 13 ∣ n ∧ 31 ∣ n`
   (by a leaf-chain upper bound excluding `13`, `19`, and `31`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen mersenne_bound two_pow_of_no_odd_prime
   one_add_le_B B_anti)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (table_finish_skip lower_kill)

private theorem core_257 {e : ℕ} (c : ℕ) (hc : c.Prime) (hd : c ∣ 257 ^ e) :
    c ∈ ({257} : Finset ℕ) :=
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
    (hc.dvd_of_dvd_pow hd))

set_option maxRecDepth 16384 in
private theorem leaf_contradiction_257 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 11 ≤ m) (he : 2 ≤ e) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hBase : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hNum : (1 + 1 / (2 : ℚ) ^ 11) * ((1 + 257 ^ 2) / (257 ^ 2)) *
      ((β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((257 ^ 2 / (257 ^ 2 - 3)) * (2056 / 2054))) < 2) : False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP core_257 (by positivity) E β hBd hStep
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hL x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x :=
    fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      β 3 * β 7 * β 31 * β 127 * (2048 / 2047) := by
    apply mersenne_bound
    · exact fun x hx => (hP _ (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxn (hleaf x hxL c hc h2 hd ▸ hd))
    · exact fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1,
        (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩
    · exact hBase
  have hZ : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (hBd x (hLP (Finset.mem_filter.mp hx).1)).2)
  have hC : 0 ≤ β 3 * β 7 * β 31 * β 127 * (2048 / 2047) := by
    obtain ⟨h3, h7, h31, h127⟩ := hBase
    positivity
  refine table_finish_skip (z := 257) (s := 3) hP hz (by norm_num) ?_ hm he hC ?_ ?_
  · intro k hlow hhigh
    interval_cases k <;> norm_num
  · refine ⟨L, hLP, hleaf, hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) hC
  · norm_num at hNum ⊢
    exact hNum

set_option maxRecDepth 4096 in
private theorem seven_mem_of_five {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 11 ≤ m) (he : 2 ≤ e) (h5 : 5 ∈ P) : 7 ∈ P := by
  by_contra h7
  let w (p : ℕ) : ℚ :=
    if p = 3 then (4 / 3) * ((6 / 5) * (20 / 18))
    else if p = 5 then (6 / 5) * (20 / 18)
    else if p = 7 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hw_bd {p : ℕ} (hp : 2 ≤ p) (hp7 : p ≠ 7) :
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases h3 : p = 3
    · subst p; norm_num [w]
    by_cases h5' : p = 5
    · subst p; norm_num [w]
    simp only [w, if_neg h3, if_neg h5', if_neg hp7]
    exact ⟨one_add_le_B hp, le_rfl⟩
  apply leaf_contradiction_257 hP E hm he w
  · exact fun p hp => hw_bd (hP p hp).1.two_le (fun eq => h7 (eq ▸ hp))
  · intro p hp c hc hd _ hne
    have hc7 : c ≠ 7 := fun eq => h7 (eq ▸ hc)
    by_cases hc3 : c = 3
    · subst c
      obtain ⟨-, -, huniq, -, -, -, -⟩ := facts hP core_257 E
      have heq : p = 5 := huniq 3 Nat.prime_three (by norm_num) (by simp) p hp 5 h5 hd (by decide)
      subst p; norm_num [w]
    by_cases hc5 : c = 5
    · subst c
      have h19 : 19 ≤ p := by
        by_contra! hl
        have small : ∀ i : Fin 19, (i : ℕ).Prime → ¬ 5 ∣ (i : ℕ) + 1 := by decide
        exact small ⟨p, hl⟩ (hP p hp).1 hd
      have hwt := (hw_bd (hP p hp).1.two_le (fun eq => h7 (eq ▸ hp))).2
      have hfar := hwt.trans (B_anti (by decide : 2 ≤ 19) h19)
      exact (mul_le_mul_of_nonneg_left hfar (by positivity : (0 : ℚ) ≤ 1 + 1 / (5 : ℚ))).trans
        (by norm_num [w])
    exact (hne (by simp [w, hc3, hc5, hc7])).elim
  · norm_num [w]
  · norm_num [w]

private theorem thirteen_or_thirtyone_of_not_nineteen {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 11 ≤ m) (he : 2 ≤ e) (h19 : 19 ∉ P) : 13 ∈ P ∨ 31 ∈ P := by
  by_contra! hh
  obtain ⟨h13, h31⟩ := hh
  let w (p : ℕ) : ℚ :=
    if p = 3 then 4 / 3 * (6 / 5 * (80 / 78))
    else if p = 5 then 6 / 5 * (80 / 78)
    else if p = 7 then 8 / 7 * (98 / 96)
    else if p = 31 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hw_bd {p : ℕ} (hp : 2 ≤ p) (hp31 : p ≠ 31) :
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases h3 : p = 3
    · subst p; norm_num [w]
    by_cases h5 : p = 5
    · subst p; norm_num [w]
    by_cases h7 : p = 7
    · subst p; norm_num [w]
    simp only [w, if_neg h3, if_neg h5, if_neg h7, if_neg hp31]
    exact ⟨one_add_le_B hp, le_rfl⟩
  have hne {k : ℕ} (hk : k ∉ P) : ∀ p ∈ P, p ≠ k := fun _ hp eq => hk (eq ▸ hp)
  apply leaf_contradiction_257 hP E hm he w
  · exact fun p hp => hw_bd (hP p hp).1.two_le (hne h31 p hp)
  · intro p hp c hc hd hmin hs
    have hp_prime := (hP p hp).1
    have hp2 := (hP p hp).2
    have hb := (hw_bd hp_prime.two_le (hne h31 p hp)).2
    have hc31 := hne h31 c hc
    have hmin3 : 3 ∣ p + 1 → c ≤ 3 := fun h => hmin 3 Nat.prime_three (by decide) (by simp) h
    by_cases h3 : c = 3
    · subst c
      by_cases heq : p = 5
      · subst p; norm_num [w]
      have hn : 11 ≤ p := by
        by_contra! hl
        have hx : ∀ i : Fin 11, (i : ℕ).Prime → (i : ℕ) ≠ 2 → (i : ℕ) ≠ 5 →
            3 ∣ (i : ℕ) + 1 → False := by decide +kernel
        exact hx ⟨p, hl⟩ hp_prime hp2 heq hd
      have hu := hb.trans (B_anti (by decide : 2 ≤ 11) hn)
      exact (mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℚ) ≤ 1 + 1 / (3 : ℚ))).trans
        (by norm_num [w])
    by_cases h5 : c = 5
    · subst c
      have hn : 79 ≤ p := by
        by_contra! hl
        have hx : ∀ i : Fin 79, (i : ℕ).Prime → (i : ℕ) ≠ 19 → 5 ∣ (i : ℕ) + 1 →
            (3 ∣ (i : ℕ) + 1 → 5 ≤ 3) → False := by decide +kernel
        exact hx ⟨p, hl⟩ hp_prime (hne h19 p hp) hd hmin3
      have hu := hb.trans (B_anti (by decide : 2 ≤ 79) hn)
      exact (mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℚ) ≤ 1 + 1 / (5 : ℚ))).trans
        (by norm_num [w])
    by_cases h7 : c = 7
    · subst c
      have hn : 97 ≤ p := by
        by_contra! hl
        have hx : ∀ i : Fin 97, (i : ℕ).Prime → (i : ℕ) ≠ 13 → 7 ∣ (i : ℕ) + 1 →
            (3 ∣ (i : ℕ) + 1 → 7 ≤ 3) → False := by decide +kernel
        exact hx ⟨p, hl⟩ hp_prime (hne h13 p hp) hd hmin3
      have hu := hb.trans (B_anti (by decide : 2 ≤ 97) hn)
      exact (mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℚ) ≤ 1 + 1 / (7 : ℚ))).trans
        (by norm_num [w])
    exact (hs (by simp [w, h3, h5, h7, hc31])).elim
  · norm_num [w]
  · norm_num [w]

private theorem no_prime_le_64_of_thirteen {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    {q : ℕ} (hq : q ∈ P) (hq64 : q ≤ 64) : q ∈ ({3, 5, 7, 13} : Finset ℕ) := by
  by_contra hn
  apply lower_kill hP (by norm_num : Nat.Prime 257) E (S := insert q {3, 5, 7, 13})
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert hn, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP q hq).1.pos
    have hle : (q : ℚ) ≤ 64 := by exact_mod_cast hq64
    have hi : (1 : ℚ) / 64 ≤ 1 / (q : ℚ) := by
      rw [div_le_div_iff₀ (by norm_num) hq0]
      simpa using hle
    rw [one_div (q : ℚ)] at hi
    norm_num
    linarith

/-- Branch with `13 ∣ n`: all primes in `(13, 64]` are excluded from dividing `n`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → 13 < q → q ≤ 64 → ¬ q ∣ n) →
    padicValNat 2 n ≤ A

/-- Complementary branch without `13` and `19`, where `31 ∣ n` is forced. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 19 ∣ n → 31 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max 10 (max A1 A2), fun n h hS he32 ha16 dvd5 ndvd19 => ?_⟩
  by_cases ha : 11 ≤ padicValNat 2 n
  · have hn := h.2.ne'
    have hz : Nat.Prime 257 := by norm_num
    obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
    have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
    have he : 2 ≤ n.factorization 257 :=
      (hz.pow_dvd_iff_le_factorization hn).mp ((hS 257).mpr rfl).2.2
    obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
    have dvd_of_mem {q : ℕ} (hq : q ∈ P) : q ∣ n :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
    have mem_of_dvd {q : ℕ} (pq : q.Prime) (h2' : q ≠ 2) (hz' : q ≠ 257) (hq : q ∣ n) : q ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2', Nat.mem_primeFactors.mpr ⟨pq, hq, hn⟩⟩,
        fun hmem => hz' (Finset.mem_singleton.mp hmem)⟩
    have h5 : 5 ∈ P := mem_of_dvd (by decide) (by decide) (by decide) dvd5
    have h19 : 19 ∉ P := fun hm19 => ndvd19 (dvd_of_mem hm19)
    have h3 : 3 ∈ P := (facts hP core_257 E).1 3 Nat.prime_three (by decide) (by decide) 5 h5 (by decide)
    have h7 : 7 ∈ P := seven_mem_of_five hP E ha he h5
    by_cases h13 : 13 ∈ P
    · have hno64 : ∀ q : ℕ, q.Prime → 13 < q → q ≤ 64 → ¬ q ∣ n := by
        intro q hqprime hq13 hq64 hqdvd
        have hq2 : q ≠ 2 := by omega
        have hq257 : q ≠ 257 := by omega
        have hqmem := no_prime_le_64_of_thirteen hP E h3 h5 h7 h13
          (mem_of_dvd hqprime hq2 hq257 hqdvd) hq64
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
        rcases hqmem with rfl | rfl | rfl | rfl <;> omega
      exact (h1 n h hS he32 ha16 (dvd_of_mem h3) dvd5 (dvd_of_mem h7) (dvd_of_mem h13) hno64).trans
        ((le_max_left A1 A2).trans (le_max_right _ _))
    · have h31 : 31 ∈ P := (thirteen_or_thirtyone_of_not_nineteen hP E ha he h19).resolve_left h13
      have ndvd13 : ¬ 13 ∣ n := fun d13 => h13 (mem_of_dvd (by decide) (by decide) (by decide) d13)
      exact (h2 n h hS he32 ha16 (dvd_of_mem h3) dvd5 (dvd_of_mem h7) ndvd13 ndvd19
        (dvd_of_mem h31)).trans ((le_max_right A1 A2).trans (le_max_right _ _))
  · exact (by omega : padicValNat 2 n ≤ 10).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R2
