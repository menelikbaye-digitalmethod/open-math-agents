import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H2
-- Credit: @jeanibarz

namespace Erdos1052R1H2

theorem q_dvd_n {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  have e := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h
  have h1 : (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← e]; exact Finset.dvd_prod_of_mem _ hp
  have h2 : q ∣ 2 * n := (by rwa [add_comm] at hd : q ∣ 1 + p ^ n.factorization p).trans h1
  rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h3) hq2
  · exact h3

theorem pow_dvd {m e : ℕ} (h : e % (2 * m) = m) (hm : 0 < m) (x : ℕ) :
    x ^ m + 1 ∣ x ^ e + 1 := by
  have h1 : e = m * (2 * (e / (2 * m)) + 1) := by
    have := Nat.div_add_mod e (2 * m)
    rw [h] at this; nlinarith
  rw [h1, pow_mul]
  have := Odd.nat_add_dvd_pow_add_pow (x ^ m) 1 (n := 2 * (e / (2 * m)) + 1) (by simp)
  simpa using this

theorem p4 : 17 ∣ 65537 ^ 4 + 1 := by norm_num
theorem p8 : 257 ∣ 65537 ^ 8 + 1 := by norm_num
theorem p32 : 1409 ∣ 65537 ^ 32 + 1 := by norm_num
theorem p64 : 641 ∣ 65537 ^ 64 + 1 := by norm_num
theorem p2a : 8681 ∣ 65537 ^ 2 + 1 := by norm_num
theorem p2b : 49477 ∣ 65537 ^ 2 + 1 := by norm_num



theorem split_e {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (prod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (univ : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (sm : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (F2 : 65537 ^ 2 ∣ n) :
    n.factorization 65537 % 4 = 2 ∨ n.factorization 65537 % 32 = 16 ∨
      128 ∣ n.factorization 65537 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hpr : (65537 : ℕ).Prime := by norm_num
  have hmem : 65537 ∈ S := (hS 65537).mpr ⟨hpr, by norm_num, F2⟩
  have hpf : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self 65537 (by norm_num)).trans F2, hn0⟩
  have ev : Even (n.factorization 65537) :=
    (univ S subset_rfl (fun z hz => ⟨((hS z).mp hz).1, adm z hz⟩) prod).2 65537 hmem (by norm_num)
  have key : ∀ m q : ℕ, 0 < m → n.factorization 65537 % (2 * m) = m → q.Prime → q ≠ 2 →
      q ∣ 65537 ^ m + 1 → q ∣ n := by
    intro m q hm he hq hq2 hd
    exact q_dvd_n h hpf hq hq2 (hd.trans (pow_dvd he hm 65537))
  set e := n.factorization 65537 with he
  have ev' : e % 2 = 0 := Nat.even_iff.mp ev
  have c4 : e % 8 ≠ 4 := fun hc => by
    have := sm 17 (by norm_num) (key 4 17 (by norm_num) (by omega) (by norm_num) (by norm_num) p4) (by norm_num)
    norm_num at this
  have c8 : e % 16 ≠ 8 := fun hc => by
    have := sm 257 (by norm_num) (key 8 257 (by norm_num) (by omega) (by norm_num) (by norm_num) p8) (by norm_num)
    norm_num at this
  have c32 : e % 64 ≠ 32 := fun hc => by
    have := sm 1409 (by norm_num) (key 32 1409 (by norm_num) (by omega) (by norm_num) (by norm_num) p32) (by norm_num)
    norm_num at this
  have c64 : e % 128 ≠ 64 := fun hc => by
    have := sm 641 (by norm_num) (key 64 641 (by norm_num) (by omega) (by norm_num) (by norm_num) p64) (by norm_num)
    norm_num at this
  omega







theorem w_lb (w : ℕ) (hw : 3676 ≤ w)
    (hp : (28153027321848/28123344576175 : ℚ) * (((w:ℚ)+1)/((w:ℚ)-6)) ≤ 2101/2097) :
    8231 ≤ w := by
  by_contra hlt
  have hw' : (w:ℚ) ≤ 8230 := by exact_mod_cast (by omega : w ≤ 8230)
  have hw3 : (3676:ℚ) ≤ w := by exact_mod_cast hw
  have h1 : (8231:ℚ)/8224 ≤ ((w:ℚ)+1)/((w:ℚ)-6) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have : (28153027321848/28123344576175 : ℚ) * (8231/8224) ≤ 2101/2097 :=
    le_trans (by gcongr) hp
  norm_num at this

theorem rate4 (w : ℕ) (hw : 8231 ≤ w) :
    let c : ℚ := 4/3*(7866/7862)
    c * ((65537/(65537-1)) * ((8681/(8681-1)) * ((49477/(49477-1)) * ((w:ℚ)/((w:ℚ)-1)))) - 1)
      - ((c/65537 - 2/(3*(65537:ℚ)-2)) + (c/8681 - 2/(3*(8681:ℚ)-2))) ≤ 349/1000000 := by
  intro c
  have hw' : (8231:ℚ) ≤ w := by exact_mod_cast hw
  have h1 : (w:ℚ)/((w:ℚ)-1) ≤ 8231/8230 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2 : (0:ℚ) ≤ c * ((65537/(65537-1)) * ((8681/(8681-1)) * (49477/(49477-1)))) := by
    simp only [c]; norm_num
  have : c * ((65537/(65537-1)) * ((8681/(8681-1)) * ((49477/(49477-1)) * ((w:ℚ)/((w:ℚ)-1))))) ≤
      c * ((65537/(65537-1)) * ((8681/(8681-1)) * ((49477/(49477-1)) * (8231/8230)))) := by
    gcongr
  simp only [c] at this ⊢
  norm_num at this ⊢
  linarith



theorem fact_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  have h1 := (hp.dvd_iff_one_le_factorization hn).mp hd
  have h2 : ¬ 2 ≤ n.factorization p := fun h => hs ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

theorem case_d {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (prod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (card : 2 ≤ S.card) (F2 : 65537 ^ 2 ∣ n) (e2 : n.factorization 65537 % 4 = 2)
    (pos : ¬(8191 ∣ n ∧ ¬8191 ^ 2 ∣ n)) (k4 : S.card ≤ 4)
    (k7 : ¬(7927 ∣ n ∧ ¬7927 ^ 2 ∣ n) → S.card = 2) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hpr : (65537 : ℕ).Prime := by norm_num
  have hm65 : 65537 ∈ S := (hS 65537).mpr ⟨hpr, by norm_num, F2⟩
  have hpf : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self 65537 (by norm_num)).trans F2, hn0⟩
  have hdv : 65537 ^ 2 + 1 ∣ 65537 ^ n.factorization 65537 + 1 := pow_dvd (by omega) (by norm_num) 65537
  have d8681 : 8681 ∣ n := q_dvd_n h hpf (by norm_num) (by norm_num) (p2a.trans hdv)
  have d49477 : 49477 ∣ n := q_dvd_n h hpf (by norm_num) (by norm_num) (p2b.trans hdv)
  have m8681 : 8681 ∈ S := by
    by_contra hn
    have hs : ¬ 8681 ^ 2 ∣ n := fun hh => hn ((hS 8681).mpr ⟨by norm_num, by norm_num, hh⟩)
    have hf := fact_one hn0 (by norm_num) d8681 hs
    have hpf' : 8681 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, d8681, hn0⟩
    have := sm 1447 (by norm_num)
      (q_dvd_n h hpf' (by norm_num) (by norm_num) (by rw [hf]; norm_num)) (by norm_num)
    norm_num at this
  have m49477 : 49477 ∈ S := by
    by_contra hn
    have hs : ¬ 49477 ^ 2 ∣ n := fun hh => hn ((hS 49477).mpr ⟨by norm_num, by norm_num, hh⟩)
    have hf := fact_one hn0 (by norm_num) d49477 hs
    have hpf' : 49477 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, d49477, hn0⟩
    have := sm 11 (by norm_num)
      (q_dvd_n h hpf' (by norm_num) (by norm_num) (by rw [hf]; norm_num)) (by norm_num)
    norm_num at this
  have hT : ({65537, 8681, 49477} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTc : ({65537, 8681, 49477} : Finset ℕ).card = 3 := by decide
  have c3 : 3 ≤ S.card := hTc ▸ Finset.card_le_card hT
  have hp7 : 7927 ∣ n ∧ ¬7927 ^ 2 ∣ n := by
    by_contra hh
    have h2 := k7 hh
    rw [h2] at c3
    exact absurd c3 (by norm_num)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, adm z hz⟩
  have floor := KernelRestriction.kernel_min_card hNS prod
  have ker : ∀ r ∈ S, 2622 ≤ r := fun r hr => by have := floor r hr; clear * - this c3; omega
  have nec := KernelRestriction.necessary
    (B := {65537, 8681}) (L := 2622) h hS adm prod h3 h5 h7 h19 h31 sm h223 h991 h1783 ha
    (le_trans (by norm_num) c3) (Or.inl rfl) ker
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> norm_num)
  dsimp only at nec
  rw [if_pos hp7, if_neg pos] at nec
  have hc : S.card = 3 ∨ S.card = 4 := by clear * - c3 k4; omega
  rcases hc with hc3 | hc4
  · have hST : S = {65537, 8681, 49477} :=
      (Finset.eq_of_subset_of_card_le hT (by rw [hTc]; exact hc3.le)).symm
    subst hST
    norm_num [Finset.prod_insert, Finset.sum_pair] at nec
  · have hcard1 : (S \ {65537, 8681, 49477}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hT, hc4, hTc]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    have hwm : w ∈ S \ {65537, 8681, 49477} := by rw [hw]; exact Finset.mem_singleton_self w
    have hwS : w ∈ S := (Finset.mem_sdiff.mp hwm).1
    have hwT : w ∉ ({65537, 8681, 49477} : Finset ℕ) := (Finset.mem_sdiff.mp hwm).2
    have hSw : S = insert w {65537, 8681, 49477} := by
      ext x
      constructor
      · intro hx
        by_cases hxT : x ∈ ({65537, 8681, 49477} : Finset ℕ)
        · exact Finset.mem_insert_of_mem hxT
        · have : x ∈ S \ {65537, 8681, 49477} := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
          rw [hw] at this
          rw [Finset.mem_singleton.mp this]
          exact Finset.mem_insert_self _ _
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hwS
        · exact hT hx
    have w3676 : 3676 ≤ w := by
      have := floor w hwS
      rw [hc4] at this
      clear * - this
      omega
    rw [hc4] at prod
    subst hSw
    rw [Finset.prod_insert hwT] at prod
    have w8231 : 8231 ≤ w := by
      apply w_lb w w3676
      norm_num [Finset.prod_insert] at prod
      have e : ((w:ℚ) - 2 - 4) = w - 6 := by ring
      rw [e, mul_comm] at prod
      exact prod
    have r := rate4 w w8231
    rw [Finset.prod_insert hwT] at nec
    norm_num [Finset.prod_insert, Finset.sum_pair] at nec r
    linarith

end Erdos1052R1H2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1

open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (¬43 ∣ padicValNat 2 n) →
    (S.card = 2 → ∀ z ∈ S,z ≠ 65537 → z<8050 ∧ (z%3 = 2 → z<4340)) →
    (¬(8191 ∣ n ∧ ¬8191^2 ∣ n)) → S.card ≤ 4 →
    (¬(7927 ∣ n ∧ ¬7927^2 ∣ n) → S.card = 2) →
    n.factorization 65537 % 32 = 16 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (¬43 ∣ padicValNat 2 n) →
    (S.card = 2 → ∀ z ∈ S,z ≠ 65537 → z<8050 ∧ (z%3 = 2 → z<4340)) →
    (¬(8191 ∣ n ∧ ¬8191^2 ∣ n)) → S.card ≤ 4 →
    (¬(7927 ∣ n ∧ ¬7927^2 ∣ n) → S.card = 2) →
    128 ∣ n.factorization 65537 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n h sq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783 ha thick card res F2 no43 pair pos k4 k7
  rcases Erdos1052R1H2.split_e h hS adm prod univ sm F2 with c | c | c
  · exact (Erdos1052R1H2.case_d h hS adm prod h3 h5 h7 h19 h31 sm h223 h991 h1783 ha card F2 c pos k4 k7).elim
  · exact (hA1 n h sq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783 ha thick card res F2 no43 pair pos k4 k7 c).trans (le_max_left _ _)
  · exact (hA2 n h sq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783 ha thick card res F2 no43 pair pos k4 k7 c).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1
