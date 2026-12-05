import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1

-- If a simple prime contributing a factor of 3 is below 5000, retain the
-- finite range for that prime. Otherwise the weight estimate forces the
-- simultaneous presence of 13, 19, and 31.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    padicValNat 2 n % 4 = 2 →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q + 1 ∧ q < 5000) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∧ 19 ∈ n.primeFactors ∧ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → 5000 ≤ q) →
    padicValNat 2 n ≤ A


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B master_gen mersenne_bound zleaf_form)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 step_ge)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2
  (weighted_five_leaves)

-- Adapt the chain weights in the parent reduction of @yuka30240.
theorem forced_three_of_large_source {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_h5 : 5 ∉ P)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ha : 10 ≤ a) (he : 4 ≤ e)
    (hlarge : ∀ p ∈ P, 3 ∣ p + 1 → 5000 ≤ p) :
    13 ∈ P ∧ 19 ∈ P ∧ 31 ∈ P := by
  classical
  let x : ℚ := 4 / 3 * (5001 / 4999)
  let y : ℚ := if 13 ∈ P then 64 / 51 else 7 / 6
  let z : ℚ := if 31 ∈ P then 16 / 15 else 1
  let t : ℚ := if 19 ∈ P then 75 / 64 else (75 / 64) * (9 / 10)
  let β (q : ℕ) : ℚ := if q = 3 then x else if q = 7 then y else if q = 11 then 8 / 7
    else if q = 13 then 56 / 51 else if q = 31 then z else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hweights : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    by_cases q3 : q = 3
    · subst q
      norm_num [β, x]
    by_cases q7 : q = 7
    · subst q
      by_cases h : 13 ∈ P <;> norm_num [β, y, h]
    by_cases q11 : q = 11
    · subst q
      norm_num [β]
    by_cases q13 : q = 13
    · subst q
      norm_num [β]
    by_cases q31 : q = 31
    · subst q
      norm_num [β, z, hq]
    simp only [β, if_neg q3, if_neg q7, if_neg q11, if_neg q13, if_neg q31, le_refl, and_true]
    exact one_add_le_B (hp q hq).1.two_le
  have hstep : ∀ p ∈ P, ∀ q ∈ P, q ∣ p + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ p + 1 → q ≤ c) →
      β q ≠ ((q : ℚ) + 1) / ((q : ℚ) - 1) → (1 + 1 / (q : ℚ)) * β p ≤ β q := by
    intro p hmem q hq hd _ hdiff
    by_cases q3 : q = 3
    · subst q
      apply step_ge (by decide) (hlarge p hmem hd) (hweights p hmem).2
      norm_num [β, x]
    by_cases q7 : q = 7
    · subst q
      have after13 (hn : p ≠ 13) : 41 ≤ p := by
        by_contra! hlt
        have trial : ∀ i : Fin 41, (i : ℕ).Prime → 7 ∣ (i : ℕ) + 1 → (i : ℕ) = 13 := by decide
        exact hn (trial ⟨p, hlt⟩ (hp p hmem).1 hd)
      by_cases h13 : 13 ∈ P
      · by_cases h13' : p = 13
        · subst p
          norm_num [β, y, h13]
        · apply step_ge (by decide) (after13 h13') (hweights p hmem).2
          norm_num [β, y, h13]
      have h97 : 97 ≤ p := by
        by_contra! hlt
        have trial : ∀ i : Fin 97, (i : ℕ).Prime → 7 ∣ (i : ℕ) + 1 →
            (i : ℕ) = 13 ∨ 3 ∣ (i : ℕ) + 1 := by decide
        rcases trial ⟨p, hlt⟩ (hp p hmem).1 hd with heq | hd3
        · exact h13 (heq ▸ hmem)
        · have h := hlarge p hmem hd3
          omega
      apply step_ge (by decide) h97 (hweights p hmem).2
      norm_num [β, y, h13]
    by_cases q11 : q = 11
    · subst q
      have h43 : 43 ≤ p := by
        by_contra! hlt
        have trial : ∀ t : Fin 43, (t : ℕ).Prime → ¬ 11 ∣ (t : ℕ) + 1 := by decide
        exact trial ⟨p, hlt⟩ (hp p hmem).1 hd
      apply step_ge (by decide) h43 (hweights p hmem).2
      norm_num [β]
    by_cases q13 : q = 13
    · subst q
      have h103 : 103 ≤ p := by
        by_contra! hlt
        have trial : ∀ i : Fin 103, (i : ℕ).Prime → ¬ 13 ∣ (i : ℕ) + 1 := by decide
        exact trial ⟨p, hlt⟩ (hp p hmem).1 hd
      apply step_ge (by decide) h103 (hweights p hmem).2
      norm_num [β]
    by_cases q31 : q = 31
    · subst q
      exact (hdiff (by norm_num [β, z, hq])).elim
    exact (hdiff (by simp [β, q3, q7, q11, q13, q31])).elim
  obtain ⟨L, hLP, hleaf, hbalance⟩ := master_gen hp (hK5 e) (by positivity) balance β hweights hstep
  have hpos (q : ℕ) (hq : q ∈ L) : 0 < β q := by
    exact lt_of_lt_of_le (by positivity) (hweights q (hLP hq)).1
  let M := L.filter (fun q => ∃ k, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k)
  have hx : 1 ≤ x := by norm_num [x]
  have hy : 1 ≤ y := by dsimp [y]; split_ifs <;> norm_num
  have hz1 : 1 ≤ z := by dsimp [z]; split_ifs <;> norm_num
  have hm := mersenne_bound β M
    (fun q hq => (hp q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨hpos q (Finset.mem_filter.mp hq).1, (hweights q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
    ⟨by simpa [β] using hx, by simpa [β] using hy, by simpa [β] using hz1, by norm_num [β]⟩
  have hz : ∏ q ∈ Z, β q ≤ t := by
    refine (Finset.prod_le_prod (fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq => (hweights q (hLP (Finset.mem_filter.mp hq).1)).2)).trans ?_
    have hpZ : ∀ q ∈ Z, q.Prime := fun q hq => (hp q (hLP (Finset.mem_filter.mp hq).1)).1
    have form : ∀ q ∈ Z, ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j := by
      intro q hq
      obtain ⟨hqL, hn⟩ := Finset.mem_filter.mp hq
      exact zleaf_form Nat.prime_five (by decide) (hp q (hLP hqL)).1 (hp q (hLP hqL)).2 (hleaf q hqL) hn
    by_cases h19 : 19 ∈ P
    · simpa only [t, if_pos h19] using weighted_five_leaves hpZ form
    · have h19Z : 19 ∉ Z := fun hq => h19 (hLP (Finset.mem_filter.mp hq).1)
      have h := weighted_five_leaves (L := insert 19 Z) (fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · decide
        · exact hpZ q hq) (fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨2, 1, by decide, by decide, by decide⟩
        · exact form q hq)
      rw [Finset.prod_insert h19Z] at h
      simp only [t, if_neg h19]
      norm_num only [Nat.cast_ofNat, show ((19 : ℚ) + 1) / (19 - 1) = 10 / 9 by norm_num] at h
      linarith
  have hm' : ∏ q ∈ M, β q ≤ (x * y * z * (64/63)) * (2048/2047) := by
    convert hm using 1
    norm_num [β]
  have hleaves := mul_le_mul hm' hz
    (Finset.prod_nonneg (s := Z) fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le)
    (by positivity)
  rw [show (∏ q ∈ M, β q) * ∏ q ∈ Z, β q = ∏ q ∈ L, β q from
    Finset.prod_filter_mul_prod_filter_not L _ β] at hleaves
  have htwo : 1 + 1 / (2 : ℚ) ^ a ≤ 1025 / 1024 := by
    have hpow : (2 : ℚ) ^ 10 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have hi : 1 / (2 : ℚ) ^ a ≤ 1 / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      norm_num at hpow ⊢
      linarith
    linarith
  have hfiv : ((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ) ≤ 626 / 625 := by
    have hpow : (5 : ℚ) ^ 4 ≤ 5 ^ e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num at hpow
    linarith
  have coeff := mul_le_mul htwo hfiv (by positivity) (by norm_num)
  have total := hbalance.trans (mul_le_mul coeff hleaves
    (Finset.prod_nonneg fun q hq => (hpos q hq).le) (by norm_num))
  simp only [x, y, z, t] at total
  split_ifs at total <;>
    first | (norm_num at total; done) | (exact ⟨by assumption, by assumption, by assumption⟩)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

set_option maxRecDepth 4096 in
theorem five_residues_68_86 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrepeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) :
    n.factorization 5 % 136 ≠ 68 ∧ n.factorization 5 % 172 ≠ 86 := by
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({5} : Finset ℕ))
  obtain ⟨hp, _, balance⟩ := setup hn hrepeated
  obtain ⟨closed, _, unique, _, _, _, initial, _⟩ := facts hp (hK5 _) balance
  constructor
  · intro he
    have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 68) he
    have h137 : 137 ∈ P := initial 137 (by decide) (by decide) (by decide)
      ((by norm_num : 137 ∣ 1 + 5 ^ 68).trans hd)
    have h23 : 23 ∈ P := closed 23 (by decide) (by decide) (by decide) 137 h137 (by decide)
    exact (by decide : (137 : ℕ) ≠ 23)
      (unique 3 (by decide) (by decide) (by decide) 137 h137 23 h23 (by decide) (by decide))
  · intro he
    have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 86) he
    have h173 : 173 ∈ P := initial 173 (by decide) (by decide) (by decide)
      ((by norm_num : 173 ∣ 1 + 5 ^ 86).trans hd)
    have h29 : 29 ∈ P := closed 29 (by decide) (by decide) (by decide) 173 h173 (by decide)
    exact (by decide : (173 : ℕ) ≠ 29)
      (unique 3 (by decide) (by decide) (by decide) 173 h173 29 h29 (by decide) (by decide))

theorem grow_dyadic_dvd {a b : ℕ} (hb : 0 < b) (hd : b ∣ a) (h : a % (2 * b) ≠ b) :
    2 * b ∣ a := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t, by ring⟩
  · exfalso
    apply h
    rw [show b * (2 * t + 1) = b + (2 * b) * t by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

theorem dyadic_dvd_from_sieve {a : ℕ} (h4 : 4 ∣ a)
    (hsieve : ∀ r : ℕ, 2 ≤ r → r ≤ 19 → a % 2 ^ (r + 1) ≠ 2 ^ r) :
    2 ^ 20 ∣ a := by
  have go (i : ℕ) (hi : i ≤ 18) : 2 ^ (i + 2) ∣ a := by
    induction i with
    | zero => exact h4
    | succ i ih =>
      have d := ih (by omega)
      have h := hsieve (i + 2) (by omega) (by omega)
      rw [pow_succ, mul_comm] at h
      simpa [pow_succ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
        grow_dyadic_dvd (b := 2 ^ (i + 2)) (by positivity) d h
  exact go 18 (by decide)

theorem dyadic_source_lower {r k : ℕ} (hk : r = k * 2097152 + 1) (hr : 1 < r) : 2097153 ≤ r := by
  omega

theorem three_dvd_succ_of_mod_two {r : ℕ} (h : r % 3 = 2) : 3 ∣ r + 1 := by
  omega

theorem small_three_source {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ha : 0 < a) (hae : Even a)
    (hsieve : ∀ r : ℕ, 2 ≤ r → r ≤ 19 → a % 2 ^ (r + 1) ≠ 2 ^ r)
    {q : ℕ} (hq : q ∈ P) (hq3 : 3 ∣ q + 1) (hsmall : q < 2097153) :
    a % 4 = 2 := by
  by_contra hres
  have h4 : 4 ∣ a := by have h := Nat.even_iff.mp hae; omega
  obtain ⟨t, ht⟩ := dyadic_dvd_from_sieve h4 hsieve
  have hmod : (2 ^ a + 1) % 3 = 2 := by
    obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨r, hr, hrdiv, hrmod⟩ := exists_prime_mod3 _ hmod
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 ha.ne')).mp hrdiv
    omega
  have hshape : r ∣ (2 ^ t) ^ (2 ^ 20) + 1 := by
    rwa [ht, mul_comm (2 ^ 20) t, pow_mul] at hrdiv
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hshape
  norm_num at hk
  have hlarge := dyadic_source_lower hk hr.one_lt
  obtain ⟨_, sourceTwo, unique, _, _, _, _, _⟩ := facts hp (hK5 e) balance
  have hr5 : r ≠ 5 := (lt_of_lt_of_le (by decide : 5 < 2097153) hlarge).ne'
  have hrP := sourceTwo r hr hr2 (by simpa only [Finset.mem_singleton] using hr5) hrdiv
  have heq := unique 3 Nat.prime_three (by decide) (by decide) q hq r hrP hq3 (three_dvd_succ_of_mod_two hrmod)
  rw [heq] at hsmall
  exact (Nat.not_lt_of_ge hlarge) hsmall

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 9 (max A B), ?_⟩
  intro n hn hrepeat he hfilt hfermat haEven heEven h3 h7 hmore hunique
  by_cases ht : padicValNat 2 n < 10
  · exact (Nat.le_of_lt_succ ht).trans (le_max_left 9 _)
  have ha10 : 10 ≤ padicValNat 2 n := Nat.le_of_not_gt ht
  obtain ⟨h68, h86⟩ := five_residues_68_86 hn hrepeat
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({5} : Finset ℕ))
  have memP (q : ℕ) : q ∈ P ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 := by
    simp [P, and_assoc, and_left_comm, and_comm]
  obtain ⟨hp, h5, bal⟩ := setup hn hrepeat
  by_cases hs : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q + 1 ∧ q < 5000
  · obtain ⟨q, hq, hq2, hq5, hq3, hlt⟩ := hs
    have hrows : ∀ r : ℕ, 2 ≤ r → r ≤ 19 → padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r := by
      intro r hlow hhigh
      apply hfermat
      interval_cases r <;> decide
    have hm := small_three_source hp bal (lt_of_lt_of_le (by decide : 0 < 10) ha10) haEven hrows
      ((memP q).mpr ⟨hq, hq2, hq5⟩) hq3 (hlt.trans (by decide : 5000 < 2097153))
    have hb := hA n hn hrepeat he hfilt hfermat haEven heEven h3 h7 hmore hunique h68 h86 hm
      ⟨q, hq, hq2, hq5, hq3, hlt⟩
    exact hb.trans ((le_max_left A B).trans (le_max_right 9 _))
  · have hlarge : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → 5000 ≤ q := by
      intro q hq h2 h5 hd
      exact Nat.le_of_not_gt (fun hlt => hs ⟨q, hq, h2, h5, hd, hlt⟩)
    have hbound : ∀ q ∈ P, 3 ∣ q + 1 → 5000 ≤ q := by
      intro q hq
      obtain ⟨hq', hn2, hn5⟩ := (memP q).mp hq
      exact hlarge q hq' hn2 hn5
    obtain ⟨h13, h19, h31⟩ := forced_three_of_large_source hp h5 bal ha10 ((by decide : 4 ≤ 41).trans he) hbound
    have hb := hB n hn hrepeat he hfilt hfermat haEven heEven h3 h7
      ⟨((memP _).mp h13).1, ((memP _).mp h19).1, ((memP _).mp h31).1⟩ hunique h68 h86 hlarge
    exact hb.trans ((le_max_right A B).trans (le_max_right 9 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1
