import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2

/-! # Predecessor-and-source split for high-valuation distance-`1`/`2` predecessors of `3`

For a non-Mersenne simple odd prime `p ∈ S` with `2 < w p = (p + 1).factorization 2` and
`3 ∣ p + 1 ∨ ∃ u ∈ P, 3 ∣ u + 1 ∧ u ∣ p + 1` under `¬ 3 ∣ 2 ^ (n.factorization 2) + 1` and
`¬ 3 ∣ 1 + z ^ (n.factorization z)`:
* `Even (n.factorization 2)` holds unconditionally, `p % 8 = 7` rules out `p ∣ 2 ^ (n.factorization 2) + 1`,
  and `p ∣ 1 + z` is closed directly in `main` via `w p ≤ 11` (`z < 2100`).
* `H1`: `3 ∣ p + 1` (`p % 24 = 23`, `¬ 9 ∣ p + 1`) supplied by `(1 + z ^ e) / (1 + z)`, forcing
  `z % 3 = 1`, `Odd e`, `3 ≤ e`, `¬ z ∣ p + 1`, and `Squarefree (ordCompl[2] (p + 1))`.
* `H2`: `3 ∣ p + 1` (`p % 24 = 23`, `¬ 9 ∣ p + 1`) supplied by a larger non-Mersenne prime `q ∈ S`
  with `q % 3 = 1` and `p ∣ q + 1`.
* `H3`: `∃ u ∈ P, 3 ∣ u + 1 ∧ u ∣ p + 1` (`p % 24 = 7`, `¬ 3 ∣ p + 1`, `u < p`, `¬ 9 ∣ u + 1`,
  `¬ u * u ∣ p + 1`) supplied by `(1 + z ^ e) / (1 + z)` (`z % 3 = 1`, `Odd e`, `3 ≤ e`,
  `Squarefree (ordCompl[2] (p + 1))`).
* `H4`: `∃ u ∈ P, 3 ∣ u + 1 ∧ u ∣ p + 1` (`p % 24 = 7`, `¬ 3 ∣ p + 1`) supplied by a larger
  non-Mersenne prime `q ∈ S` with `q % 3 = 1` and `p ∣ q + 1`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H3
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H3_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)

lemma even_of_not_three_dvd_two_pow_succ {a : ℕ} (h : ¬ 3 ∣ 2 ^ a + 1) : Even a := by
  rcases Nat.even_or_odd a with hev | ⟨k, rfl⟩
  · exact hev
  · exfalso
    refine h (Nat.dvd_of_mod_eq_zero ?_)
    have hk : (2 ^ 2) ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
    rw [pow_add, pow_mul, pow_one, Nat.add_mod, Nat.mul_mod, hk]

lemma z_mod_three_eq_one {z e : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (he : Odd e)
    (h3 : ¬ 3 ∣ 1 + z ^ e) : z % 3 = 1 := by
  have hnot0 : z % 3 ≠ 0 := by
    intro h0
    have hd := Nat.dvd_of_mod_eq_zero h0
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hz).mp hd
    omega
  by_contra hne1
  have h2 : z % 3 = 2 := by omega
  obtain ⟨k, rfl⟩ := he
  refine h3 (Nat.dvd_of_mod_eq_zero ?_)
  have hk : (z ^ 2) ^ k % 3 = 1 := by
    rw [Nat.pow_mod, Nat.pow_mod z, h2]
    simp
  rw [pow_add, pow_mul, pow_one, Nat.add_mod, Nat.mul_mod, hk, h2]

lemma w_le_eleven_of_dvd_succ {p z : ℕ} (hz : z < 2100) (hd : p ∣ 1 + z) :
    (p + 1).factorization 2 ≤ 11 := by
  have hple : p ≤ 1 + z := Nat.le_of_dvd (by omega) hd
  have hd2 : 2 ^ (p + 1).factorization 2 ∣ p + 1 := Nat.ordProj_dvd (p + 1) 2
  have hpow : 2 ^ (p + 1).factorization 2 ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd2
  have hlt : 2 ^ (p + 1).factorization 2 < 2 ^ 12 := by
    have : p + 1 < 2 ^ 12 := by omega
    exact lt_of_le_of_lt hpow this
  have hexp : (p + 1).factorization 2 < 12 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

theorem no_binary_source {p a : ℕ} (hp : p.Prime) (residue : p % 8 = 7) :
    ¬ p ∣ 2 ^ a + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have sq := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr residue)
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have neg : (2 : ZMod p) ^ a = -1 := by linear_combination eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sq.pow a) (by omega)

theorem no_core_source {p z e : ℕ} (hp : p.Prime) (hz : z.Prime)
    (hz2 : z ≠ 2) (hpz : p ≠ z) (four : p % 4 = 3) (hit : z ∣ p + 1) : ¬ p ∣ 1 + z ^ e := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact z.Prime := ⟨hz⟩
  have negp : (p : ZMod z) = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).2 hit
    push_cast at eq
    linear_combination eq
  have sq : IsSquare (z : ZMod p) := by
    by_cases zone : z % 4 = 1
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := z) (q := p) zone (by omega)).mp
      rw [negp]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have := hz.odd_of_ne_two hz2
      have zthree : z % 4 = 3 := by obtain ⟨k, hk⟩ := this; omega
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three four zthree hpz).mpr
      rw [negp]
      exact fun h => ZMod.exists_sq_eq_neg_one_iff.mp h zthree
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have neg : (z : ZMod p) ^ e = -1 := by linear_combination eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sq.pow e) four

theorem odd_exp_of_mod_four_eq_three {p z e : ℕ} (hp : p.Prime)
    (four : p % 4 = 3) (hd : p ∣ 1 + z ^ e) : Odd e := by
  let : Fact p.Prime := ⟨hp⟩
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | hodd
  · exfalso
    have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at eq
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(z : ZMod p) ^ k, ?_⟩
      have he : (z : ZMod p) ^ e = (z : ZMod p) ^ k * (z : ZMod p) ^ k := by
        rw [hk, pow_add]
      linear_combination -eq + he
    exact ZMod.exists_sq_eq_neg_one_iff.mp hsq four
  · exact hodd

theorem succ_dvd_succ_pow_odd {z e : ℕ} (he : Odd e) : 1 + z ∣ 1 + z ^ e := by
  obtain ⟨k, rfl⟩ := he
  cases z with
  | zero => simp
  | succ m =>
    have hz1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have hd1 : 1 + (m + 1) ∣ (m + 1) ^ 2 - 1 := by
      refine ⟨m, ?_⟩
      zify [hz1]
      ring
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : (m + 1) ^ 2 - 1 ≤ (m + 1) ^ 2 * (1 + (m + 1) ^ (2 * k + 1)) := by
        have hle : (m + 1) ^ 2 ≤ (m + 1) ^ 2 * (1 + (m + 1) ^ (2 * k + 1)) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hstep : 1 + (m + 1) ^ (2 * (k + 1) + 1) =
          (m + 1) ^ 2 * (1 + (m + 1) ^ (2 * k + 1)) - ((m + 1) ^ 2 - 1) := by
        zify [hz1, h2]
        ring
      rw [hstep]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right ih _) hd1

theorem dvd_quot_of_odd_pow {p z e : ℕ} (hp : p.Prime) (he : Odd e)
    (hnd : ¬ p ∣ 1 + z) (hd : p ∣ 1 + z ^ e) : p ∣ (1 + z ^ e) / (1 + z) := by
  have hmul : (1 + z) * ((1 + z ^ e) / (1 + z)) = 1 + z ^ e :=
    Nat.mul_div_cancel' (succ_dvd_succ_pow_odd he)
  rw [← hmul] at hd
  exact (hp.dvd_mul.mp hd).resolve_left hnd

lemma squarefree_odd_part_of_no_z {p z : ℕ} (hnoz : ¬ z ∣ p + 1)
    (hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → ¬ c * c ∣ p + 1) :
    Squarefree (ordCompl[2] (p + 1)) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro c hc hcc
  have hc2 : c ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p)
      ((dvd_mul_right 2 2).trans hcc)
  have hcp : c * c ∣ p + 1 := hcc.trans (Nat.ordCompl_dvd (p + 1) 2)
  have hcz : c ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    rintro rfl
    exact hnoz ((dvd_mul_right c c).trans hcp)
  exact hsq c hc hc2 hcz hcp

lemma eight_dvd_of_two_lt_w {p : ℕ} (hw : 2 < (p + 1).factorization 2) :
    8 ∣ p + 1 ∧ p % 8 = 7 ∧ p % 4 = 3 ∧ 7 ≤ p := by
  have h8 : 8 ∣ p + 1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).2
      (by omega : 3 ≤ (p + 1).factorization 2)
  have hle : 8 ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h8
  exact ⟨h8, by omega, by omega, by omega⟩

lemma three_le_of_two_le_odd {e : ℕ} (h2 : 2 ≤ e) (ho : Odd e) : 3 ≤ e := by
  obtain ⟨k, hk⟩ := ho
  omega

lemma lt_of_odd_primes_dvd_succ {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : p ∣ q + 1) : p < q := by
  have hne : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hd)
  have hle := Nat.le_of_dvd (Nat.succ_pos q) hd
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  omega

lemma mod3_eq_one_of_prime_gt_three {q : ℕ} (hq : q.Prime) (hgt : 3 < q)
    (hno3 : ¬ 3 ∣ q + 1) : q % 3 = 1 := by
  have hnq3 : ¬ 3 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    omega
  have hm0 : q % 3 ≠ 0 := fun h => hnq3 (Nat.dvd_of_mod_eq_zero h)
  have hm1 : (q + 1) % 3 ≠ 0 := fun h => hno3 (Nat.dvd_of_mod_eq_zero h)
  omega

lemma mod24_of_eight_and_not_three {p : ℕ} (hp : p.Prime) (h8 : 8 ∣ p + 1)
    (hno3 : ¬ 3 ∣ p + 1) : p % 24 = 7 := by
  obtain ⟨j, hj⟩ := h8
  have hp3 : p % 3 = 1 := mod3_eq_one_of_prime_gt_three hp (by omega) hno3
  have hj3 : j % 3 = 1 := by omega
  have hp24 : p = 24 * (j / 3) + 7 := by omega
  omega

lemma simple_of_sole_repeated {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → n.factorization p = 1 := by
  intro p hp hp2 hpz
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  by_contra hf
  exact hpz ((hrep p).mp ⟨hpr, hp2, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

lemma ne_two_of_five_le {z : ℕ} (hlo : 5 ≤ z) : z ≠ 2 := by omega

lemma source_of_two_lt_w {a e z p : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hlo : 5 ≤ z) (hze2 : 2 ≤ e) (hnoz_3 : ¬ 3 ∣ 1 + z ^ e)
    (primes : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (sqSucc : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → ∀ r ∈ P, ¬ c * c ∣ r + 1)
    (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ r ∈ P, (r + 1) = 2 ^ (a + 1) * z ^ e * ∏ r ∈ P, r)
    (hpP : p ∈ P) (hpz : p ≠ z) (hw2 : 2 < (p + 1).factorization 2) (hp1z : ¬ p ∣ 1 + z) :
    (z % 3 = 1 ∧ Odd e ∧ 3 ≤ e ∧ ¬ z ∣ p + 1 ∧ p ∣ (1 + z ^ e) / (1 + z) ∧
      Squarefree (ordCompl[2] (p + 1))) ∨
    (∃ q ∈ P.filter (fun q => q + 1 ≠ 2 ^ (q + 1).factorization 2), p < q ∧ p ∣ q + 1) := by
  obtain ⟨_, hmod8, hmod4, _⟩ := eight_dvd_of_two_lt_w hw2
  have hpr := (primes p hpP).1
  have hp2 := (primes p hpP).2
  have dvdR := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t : ℕ => t) hpP)
    (2 ^ (a + 1) * z ^ e)
  rw [← E] at dvdR
  rcases hpr.dvd_mul.mp dvdR with hpow | hprod
  · left
    have hno2 : ¬ p ∣ 2 ^ a + 1 := no_binary_source hpr hmod8
    have hdivZ : p ∣ 1 + z ^ e := (hpr.dvd_mul.mp hpow).resolve_left hno2
    have hodde : Odd e := odd_exp_of_mod_four_eq_three hpr hmod4 hdivZ
    have he3 : 3 ≤ e := three_le_of_two_le_odd hze2 hodde
    have hz1 : z % 3 = 1 := z_mod_three_eq_one hz hlo hodde hnoz_3
    have hnoz : ¬ z ∣ p + 1 :=
      fun hit => no_core_source hpr hz (ne_two_of_five_le hlo) hpz hmod4 hit hdivZ
    have hdivQ : p ∣ (1 + z ^ e) / (1 + z) := dvd_quot_of_odd_pow hpr hodde hp1z hdivZ
    have hsqf : Squarefree (ordCompl[2] (p + 1)) :=
      squarefree_odd_part_of_no_z hnoz (fun c hc hc2 hcz => sqSucc c hc hc2 hcz p hpP)
    exact ⟨hz1, hodde, he3, hnoz, hdivQ, hsqf⟩
  · right
    obtain ⟨q, hqP, hpdvdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hprod
    have hqpr := (primes q hqP).1
    have hq2 := (primes q hqP).2
    have hlt : p < q := lt_of_odd_primes_dvd_succ hpr hp2 hqpr hq2 hpdvdq
    have hqS : q ∈ P.filter (fun q => q + 1 ≠ 2 ^ (q + 1).factorization 2) := by
      refine mem_filter.mpr ⟨hqP, ?_⟩
      intro hqpow
      have hd2 : p ∣ 2 ^ (q + 1).factorization 2 := hqpow ▸ hpdvdq
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hd2))
    exact ⟨q, hqS, hlt, hpdvdq⟩

lemma direct_three_props {z p : ℕ} {P : Finset ℕ}
    (hlo : 5 ≤ z)
    (primes : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (close : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → ∀ r ∈ P, c ∣ r + 1 → c ∈ P)
    (unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → ∀ r ∈ P, ∀ r' ∈ P, c ∣ r + 1 → c ∣ r' + 1 → r = r')
    (sqSucc : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → ∀ r ∈ P, ¬ c * c ∣ r + 1)
    (hpP : p ∈ P) (hw2 : 2 < (p + 1).factorization 2) (h3p : 3 ∣ p + 1) :
    3 ∈ P ∧ p % 24 = 23 ∧ ¬ 9 ∣ p + 1 ∧ (∀ r ∈ P, 3 ∣ r + 1 → r = p) ∧
      (∀ q ∈ P, p < q → q % 3 = 1) := by
  have n3z : 3 ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  obtain ⟨h8, _, _, hp7⟩ := eight_dvd_of_two_lt_w hw2
  have h3P : 3 ∈ P := close 3 Nat.prime_three (by decide) n3z p hpP h3p
  have hm24 : p % 24 = 23 := by obtain ⟨j, hj⟩ := h8; obtain ⟨k, hk⟩ := h3p; omega
  have hno9 : ¬ 9 ∣ p + 1 := by
    rw [show (9 : ℕ) = 3 * 3 by decide]
    exact sqSucc 3 Nat.prime_three (by decide) n3z p hpP
  have hunq : ∀ r ∈ P, 3 ∣ r + 1 → r = p :=
    fun r hr h3r => unique 3 Nat.prime_three (by decide) n3z r hr p hpP h3r h3p
  have hq1 : ∀ q ∈ P, p < q → q % 3 = 1 := by
    intro q hqP hlt
    have hno3q : ¬ 3 ∣ q + 1 := fun h3q => by
      have heq := hunq q hqP h3q
      omega
    exact mod3_eq_one_of_prime_gt_three (primes q hqP).1 (by omega) hno3q
  exact ⟨h3P, hm24, hno9, hunq, hq1⟩

lemma second_three_props {a e z u p : ℕ} {P : Finset ℕ}
    (hlo : 5 ≤ z)
    (primes : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (uz : u ∉ ({z} : Finset ℕ))
    (close : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → ∀ r ∈ P, c ∣ r + 1 → c ∈ P)
    (unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → ∀ r ∈ P, ∀ r' ∈ P, c ∣ r + 1 → c ∣ r' + 1 → r = r')
    (awayTwo : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → c ∣ 2 ^ a + 1 → ∀ r ∈ P, ¬ c ∣ r + 1)
    (sqSucc : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → ∀ r ∈ P, ¬ c * c ∣ r + 1)
    (awayZ : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) → c ∣ 1 + z ^ e → ∀ r ∈ P, ¬ c ∣ r + 1)
    (huP : u ∈ P) (hpP : p ∈ P) (hw2 : 2 < (p + 1).factorization 2)
    (h3u : 3 ∣ u + 1) (hup : u ∣ p + 1) :
    3 ∈ P ∧ p % 24 = 7 ∧ ¬ 3 ∣ p + 1 ∧
      (u < p ∧ ¬ 9 ∣ u + 1 ∧ ¬ u * u ∣ p + 1 ∧ ¬ u ∣ 2 ^ a + 1 ∧ ¬ u ∣ 1 + z ^ e) ∧
      (∀ q ∈ P, p < q → q % 3 = 1) := by
  have n3z : 3 ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  obtain ⟨h8, _, _, hp7⟩ := eight_dvd_of_two_lt_w hw2
  have hup_pr := primes u huP
  have hpp_pr := primes p hpP
  have h3P : 3 ∈ P := close 3 Nat.prime_three (by decide) n3z u huP h3u
  have hultp : u < p := lt_of_odd_primes_dvd_succ hup_pr.1 hup_pr.2 hpp_pr.1 hpp_pr.2 hup
  have hunq : ∀ r ∈ P, 3 ∣ r + 1 → r = u :=
    fun r hr h3r => unique 3 Nat.prime_three (by decide) n3z r hr u huP h3r h3u
  have hno3p : ¬ 3 ∣ p + 1 := fun h3p => by
    have heq := hunq p hpP h3p
    omega
  have hm24 : p % 24 = 7 := mod24_of_eight_and_not_three hpp_pr.1 h8 hno3p
  have hno9u : ¬ 9 ∣ u + 1 := by
    rw [show (9 : ℕ) = 3 * 3 by decide]
    exact sqSucc 3 Nat.prime_three (by decide) n3z u huP
  have hnouu : ¬ u * u ∣ p + 1 := sqSucc u hup_pr.1 hup_pr.2 uz p hpP
  have hnou2 : ¬ u ∣ 2 ^ a + 1 := fun hd => awayTwo u hup_pr.1 hup_pr.2 uz hd p hpP hup
  have hnouZ : ¬ u ∣ 1 + z ^ e := fun hd => awayZ u hup_pr.1 hup_pr.2 uz hd p hpP hup
  have hq1 : ∀ q ∈ P, p < q → q % 3 = 1 := by
    intro q hqP hlt
    have hno3q : ¬ 3 ∣ q + 1 := fun h3q => by
      have heq := hunq q hqP h3q
      omega
    exact mod3_eq_one_of_prime_gt_three (primes q hqP).1 (by omega) hno3q
  exact ⟨h3P, hm24, hno3p, ⟨hultp, hno9u, hnouu, hnou2, hnouZ⟩, hq1⟩

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p + 1).factorization 2
    let S := P.filter fun p => p + 1 ≠ 2 ^ w p
    Even (n.factorization 2) → ¬ 3 ∣ 2 ^ (n.factorization 2) + 1 →
    ¬ 3 ∣ 1 + z ^ (n.factorization z) →
    3 ∈ P → z % 3 = 1 → Odd (n.factorization z) → 3 ≤ n.factorization z →
    ∀ p ∈ S, 2 < w p → 3 ∣ p + 1 → p % 24 = 23 → ¬ 9 ∣ p + 1 →
      (∀ r ∈ P, 3 ∣ r + 1 → r = p) →
      ¬ z ∣ p + 1 → ¬ p ∣ 1 + z → p ∣ (1 + z ^ n.factorization z) / (1 + z) →
      Squarefree (ordCompl[2] (p + 1)) →
      w p ≤ C

def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p + 1).factorization 2
    let S := P.filter fun p => p + 1 ≠ 2 ^ w p
    Even (n.factorization 2) → ¬ 3 ∣ 2 ^ (n.factorization 2) + 1 →
    ¬ 3 ∣ 1 + z ^ (n.factorization z) → 3 ∈ P →
    ∀ p ∈ S, 2 < w p → 3 ∣ p + 1 → p % 24 = 23 → ¬ 9 ∣ p + 1 →
      (∀ r ∈ P, 3 ∣ r + 1 → r = p) →
      (∃ q ∈ S, p < q ∧ q % 3 = 1 ∧ p ∣ q + 1) →
      w p ≤ C

def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p + 1).factorization 2
    let S := P.filter fun p => p + 1 ≠ 2 ^ w p
    Even (n.factorization 2) → ¬ 3 ∣ 2 ^ (n.factorization 2) + 1 →
    ¬ 3 ∣ 1 + z ^ (n.factorization z) →
    3 ∈ P → z % 3 = 1 → Odd (n.factorization z) → 3 ≤ n.factorization z →
    ∀ p ∈ S, 2 < w p → p % 24 = 7 → ¬ 3 ∣ p + 1 →
      ¬ z ∣ p + 1 → ¬ p ∣ 1 + z → p ∣ (1 + z ^ n.factorization z) / (1 + z) →
      Squarefree (ordCompl[2] (p + 1)) →
      (∃ u ∈ P, u < p ∧ 3 ∣ u + 1 ∧ ¬ 9 ∣ u + 1 ∧ u ∣ p + 1 ∧ ¬ u * u ∣ p + 1 ∧
        ¬ u ∣ 2 ^ (n.factorization 2) + 1 ∧ ¬ u ∣ 1 + z ^ (n.factorization z)) →
      w p ≤ C

def H4 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p + 1).factorization 2
    let S := P.filter fun p => p + 1 ≠ 2 ^ w p
    Even (n.factorization 2) → ¬ 3 ∣ 2 ^ (n.factorization 2) + 1 →
    ¬ 3 ∣ 1 + z ^ (n.factorization z) → 3 ∈ P →
    ∀ p ∈ S, 2 < w p → p % 24 = 7 → ¬ 3 ∣ p + 1 →
      (∃ u ∈ P, u < p ∧ 3 ∣ u + 1 ∧ ¬ 9 ∣ u + 1 ∧ u ∣ p + 1 ∧ ¬ u * u ∣ p + 1 ∧
        ¬ u ∣ 2 ^ (n.factorization 2) + 1 ∧ ¬ u ∣ 1 + z ^ (n.factorization z)) →
      (∃ q ∈ S, p < q ∧ q % 3 = 1 ∧ p ∣ q + 1) →
      w p ≤ C

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2.H3 := by
  rintro ⟨C1, hC1⟩ ⟨C2, hC2⟩ ⟨C3, hC3⟩ ⟨C4, hC4⟩
  refine ⟨max 11 (max (max C1 C2) (max C3 C4)), ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7 P w S hno2_3 hnoz_3 p hpS hw2 hexc
  by_cases hp1z : p ∣ 1 + z
  · exact (w_le_eleven_of_dvd_succ hhi hp1z).trans (le_max_left _ _)
  have hev2 : Even (n.factorization 2) := even_of_not_three_dvd_two_pow_succ hno2_3
  have hzs : z ^ 2 ∣ n := ((hrep z).mpr rfl).2.2
  have hze2 : 2 ≤ n.factorization z := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp hzs
  have hzmem := Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs, hn.2.ne'⟩
  obtain ⟨primes, E⟩ := kernel_balance_one hn hzmem (ne_two_of_five_le hlo)
    (simple_of_sole_repeated hn hrep)
  obtain ⟨close, _, unique, awayTwo, _, sqSucc, _, awayZ⟩ := facts primes (prime_dvd_prime_pow hz) E
  have hpP : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    (mem_filter.mp hpS).1
  have hpz : p ≠ z := fun eq => (mem_filter.mp hpP).2 (mem_singleton.mpr eq)
  have hsrc := source_of_two_lt_w hz hlo hze2 hnoz_3 primes sqSucc E hpP hpz hw2 hp1z
  rcases hexc with h3p | ⟨u, huP, h3u, hup⟩
  · obtain ⟨h3P, hm24, hno9, hunq, hq1⟩ :=
      direct_three_props hlo primes close unique sqSucc hpP hw2 h3p
    rcases hsrc with ⟨hz1, hodde, he3, hnoz, hdivQ, hsqf⟩ | ⟨q, hqS, hlt, hpdvdq⟩
    · exact (hC1 n hn z hz hlo hhi hrep h7 hev2 hno2_3 hnoz_3 h3P hz1 hodde he3
        p hpS hw2 h3p hm24 hno9 hunq hnoz hp1z hdivQ hsqf).trans
        (((le_max_left C1 C2).trans (le_max_left _ _)).trans (le_max_right _ _))
    · have hqP := (mem_filter.mp hqS).1
      exact (hC2 n hn z hz hlo hhi hrep hmod h5 h7 hev2 hno2_3 hnoz_3 h3P
        p hpS hw2 h3p hm24 hno9 hunq ⟨q, hqS, hlt, hq1 q hqP hlt, hpdvdq⟩).trans
        (((le_max_right C1 C2).trans (le_max_left _ _)).trans (le_max_right _ _))
  · have uz : u ∉ ({z} : Finset ℕ) := (mem_filter.mp huP).2
    obtain ⟨h3P, hm24, hno3p, ⟨hultp, hno9u, hnouu, hnou2, hnouZ⟩, hq1⟩ :=
      second_three_props hlo primes uz close unique awayTwo sqSucc awayZ huP hpP hw2 h3u hup
    rcases hsrc with ⟨hz1, hodde, he3, hnoz, hdivQ, hsqf⟩ | ⟨q, hqS, hlt, hpdvdq⟩
    · exact (hC3 n hn z hz hlo hhi hrep h7 hev2 hno2_3 hnoz_3 h3P hz1 hodde he3
        p hpS hw2 hm24 hno3p hnoz hp1z hdivQ hsqf
        ⟨u, huP, hultp, h3u, hno9u, hup, hnouu, hnou2, hnouZ⟩).trans
        (((le_max_left C3 C4).trans (le_max_right _ _)).trans (le_max_right _ _))
    · have hqP := (mem_filter.mp hqS).1
      exact (hC4 n hn z hz hlo hhi hrep hmod h5 h7 hev2 hno2_3 hnoz_3 h3P
        p hpS hw2 hm24 hno3p ⟨u, huP, hultp, h3u, hno9u, hup, hnouu, hnou2, hnouZ⟩
        ⟨q, hqS, hlt, hq1 q hqP hlt, hpdvdq⟩).trans
        (((le_max_right C3 C4).trans (le_max_right _ _)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H3_R1
