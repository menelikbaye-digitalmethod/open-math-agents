import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3

-- Reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R3.H4.R1 of step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R3.H4
-- Credit: @deetilya

/-!
Reduce `Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R3.H4` along `n = B! ^ (k + 1) * (u + 1) - 1`
with `k + 1 ≤ B ≤ Q`:
1. Unconditionally settles the entire `p ≤ k + 1` conjunct using `L := fun _ => k + 1`:
   `p ^ (k + 1) ∣ B! ^ (k + 1) ∣ n + 1`, so `(n - i).factorization p = (i + 1).factorization p`,
   forcing `(n.choose (k + 1)).factorization p = 0` and `((k + 1)!).factorization p ≤ k + 1`.
2. Unconditionally eliminates buffer primes `k + 1 < p ≤ B` via `¬ p ∣ n - i`.
3. Unconditionally eliminates medium-prime deficits `B < p ≤ Q` outside density `1 / W` via
   `medium_primes_bad_bound` (Kummer carry lower bound along the coprime progression).
4. Unconditionally eliminates prime-square divisors `p ^ 2 ∣ n - i` for `Q < p` outside density
   `1 / W` via `square_sieve_bad_bound`.
5. Unconditionally handles top-shell (`n - i < p ^ 2 ≤ 2 * (n - i)`) and upper dyadic-shell
   carries.

This reduces the target cleanly to two density subgoals:
* `H1`: positive upper density of `√(2(n - i))`-smooth windows along `n = B! ^ (k + 1) * (u + 1) - 1`.
* `H2`: positive relative density among those smooth windows of a base-`p` carry in `(n - i) / p`
  for every non-upper-shell prime divisor `p > P₀` with `p ^ 2 ≤ n - i` and `¬ p ^ 2 ∣ n - i`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3_H4_R1

open Finset
open scoped Classical

/-- Positive upper density of `√(2(n - i))`-smooth windows along the factorial progression
`n = B.factorial ^ (k + 1) * (u + 1) - 1` for `5 ≤ k` and `k + 1 ≤ B`. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B C : ℕ, k + 1 ≤ B ∧ 0 < C ∧
    ∀ T₀ : ℕ, ∃ T ≥ T₀,
      T ≤ C * ((Finset.range T).filter fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ∣ n - i → p ^ 2 ≤ 2 * (n - i)).card

/-- Positive relative density among smooth windows of having a base-`p` carry in the cofactor
`(n - i) / p` for every prime `p > P₀` with `p ^ 2 ≤ n - i`, `¬ p ^ 2 ∣ n - i`, outside upper
dyadic shells. -/
def H2 : Prop :=
  ∀ k B : ℕ, 5 ≤ k → k + 1 ≤ B → ∃ P₀ D N₀ : ℕ, 0 < D ∧
    ∀ T ≥ N₀,
      let smooth := (Finset.range T).filter fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ∣ n - i → p ^ 2 ≤ 2 * (n - i)
      smooth.card ≤ D * (smooth.filter fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → P₀ < p → p ∣ n - i → p ^ 2 ≤ n - i → ¬ p ^ 2 ∣ n - i →
          (∀ m : ℕ, ¬ (p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2))) →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)).card

section Helpers

private lemma two_pow_mul_sum_div_le (m b : ℕ) :
    2 ^ b * (∑ j ∈ Ico 1 (b + 1), m / 2 ^ j) ≤ (2 ^ b - 1) * m := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hmem : b + 1 ∉ Ico 1 (b + 1) := by simp
    have hins : Ico 1 (b + 1 + 1) = insert (b + 1) (Ico 1 (b + 1)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hins, sum_insert hmem, mul_add]
    have hdiv : 2 ^ (b + 1) * (m / 2 ^ (b + 1)) ≤ m := Nat.mul_div_le m (2 ^ (b + 1))
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, Nat.mul_comm]
    have h1 : 2 ^ (b + 1) * (∑ j ∈ Ico 1 (b + 1), m / 2 ^ j) ≤ 2 * ((2 ^ b - 1) * m) := by
      rw [hpow, mul_assoc]
      exact Nat.mul_le_mul_left 2 ih
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (Nat.succ_pos 1)
    have hsub : 2 * ((2 ^ b - 1) * m) + m = (2 ^ (b + 1) - 1) * m := by
      zify [h2b, show 1 ≤ 2 ^ (b + 1) by omega]
      ring
    omega

private lemma factorial_factorization_le (m p : ℕ) (hp : p.Prime) :
    m.factorial.factorization p ≤ m := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  have hlog : Nat.log p m < m + 1 := by
    by_cases hm : m = 0
    · subst hm; simp
    · apply Nat.log_lt_of_lt_pow hm
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
      have h3 : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
  rw [padicValNat_factorial hlog]
  have hle2 : ∑ j ∈ Ico 1 (m + 1), m / p ^ j ≤ ∑ j ∈ Ico 1 (m + 1), m / 2 ^ j := by
    apply sum_le_sum
    intro j _
    exact Nat.div_le_div_left (Nat.pow_le_pow_left hp.two_le j) (by positivity)
  have hmul := two_pow_mul_sum_div_le m m
  have hlt : 2 ^ m * (∑ j ∈ Ico 1 (m + 1), m / 2 ^ j) ≤ 2 ^ m * m :=
    le_trans hmul (Nat.mul_le_mul_right m (Nat.sub_le _ _))
  have hle3 := Nat.le_of_mul_le_mul_left hlt (by positivity : 0 < 2 ^ m)
  omega

private lemma sub_factorization_eq_succ {n i k p : ℕ} (hp : p.Prime) (hkn : k + 1 ≤ n)
    (hik : i ≤ k) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hlt_pow : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hne1 : n - i ≠ 0 := by omega
  have hne2 : i + 1 ≠ 0 := by omega
  have hle_k : (i + 1).factorization p ≤ k := by
    by_contra hgt
    have hge : k + 1 ≤ (i + 1).factorization p := by omega
    have hd : p ^ (k + 1) ∣ i + 1 := (hp.pow_dvd_iff_le_factorization hne2).mpr hge
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hle_n : (n - i).factorization p ≤ k := by
    by_contra hgt
    have hge : k + 1 ≤ (n - i).factorization p := by omega
    have hd : p ^ (k + 1) ∣ n - i := (hp.pow_dvd_iff_le_factorization hne1).mpr hge
    have heq : (n - i) + (i + 1) = n + 1 := by omega
    have hd2 : p ^ (k + 1) ∣ i + 1 := (Nat.dvd_add_right hd).mp (heq ▸ hdvd)
    have := Nat.le_of_dvd (by omega) hd2
    omega
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization hne2).mp
    have hd1 : p ^ ((n - i).factorization p) ∣ n - i := Nat.ordProj_dvd (n - i) p
    have hdn1 : p ^ ((n - i).factorization p) ∣ n + 1 :=
      dvd_trans (pow_dvd_pow p (by omega)) hdvd
    have heq : (n - i) + (i + 1) = n + 1 := by omega
    exact (Nat.dvd_add_right hd1).mp (heq ▸ hdn1)
  · apply (hp.pow_dvd_iff_le_factorization hne1).mp
    have hd2 : p ^ ((i + 1).factorization p) ∣ i + 1 := Nat.ordProj_dvd (i + 1) p
    have hdn1 : p ^ ((i + 1).factorization p) ∣ n + 1 :=
      dvd_trans (pow_dvd_pow p (by omega)) hdvd
    have heq : (n - i) + (i + 1) = n + 1 := by omega
    exact (Nat.dvd_add_left hd2).mp (heq ▸ hdn1)

private lemma choose_factorization_eq_zero {n k p : ℕ} (hp : p.Prime) (hkn : k + 1 ≤ n)
    (hdvd : p ^ (k + 1) ∣ n + 1) : (n.choose (k + 1)).factorization p = 0 := by
  have hdesc_eq : n.descFactorial (k + 1) = (k + 1).factorial * n.choose (k + 1) :=
    Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
  have hprod_desc : n.descFactorial (k + 1) = ∏ i ∈ range (k + 1), (n - i) :=
    Nat.descFactorial_eq_prod_range n (k + 1)
  have hprod_fac : (k + 1).factorial = ∏ i ∈ range (k + 1), (i + 1) :=
    Nat.factorial_eq_prod_range_add_one (k + 1)
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    rw [hprod_desc]
    exact prod_ne_zero_iff.mpr (fun i hi => by have := mem_range.mp hi; omega)
  have hfac_ne : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero (k + 1)
  have hch_ne : n.choose (k + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
  have hfac_desc :
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
    rw [hprod_desc, hprod_fac,
      Nat.factorization_prod_apply (fun i hi => by have := mem_range.mp hi; omega),
      Nat.factorization_prod_apply (fun i _ => by omega)]
    apply sum_congr rfl
    intro i hi
    exact sub_factorization_eq_succ hp hkn (by have := mem_range.mp hi; omega) hdvd
  have hmul : (n.descFactorial (k + 1)).factorization p =
      ((k + 1).factorial).factorization p + (n.choose (k + 1)).factorization p := by
    rw [hdesc_eq, Nat.factorization_mul hfac_ne hch_ne, Finsupp.add_apply]
  omega

private lemma carry_count (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p (n + n) < b) :
    n.centralBinom.factorization p =
      ((Ico 1 b).filter fun j => p ^ j ≤ n % p ^ j + n % p ^ j).card := by
  simpa [Nat.centralBinom, two_mul] using Nat.factorization_choose' (n := n) (k := n) hp hb

private lemma centralBinom_factorization_eq_carry_card (n p : ℕ) (hp : p.Prime) :
    n.centralBinom.factorization p =
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have e : Ico 1 (Nat.log p (n + n) + 1) = Icc 1 (Nat.log p (2 * n)) := by
    rw [two_mul]
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  rw [carry_count n p (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _), e]
  simp only [two_mul]

private lemma quotient_carries_le (n p a : ℕ) (hp : p.Prime) :
    (n / p ^ a).centralBinom.factorization p ≤ n.centralBinom.factorization p := by
  let q := n / p ^ a
  let b := Nat.log p (n + n) + 1
  have hq : q ≤ n := Nat.div_le_self _ _
  have hb : Nat.log p (q + q) < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.add_le_add hq hq))
  change q.centralBinom.factorization p ≤ _
  rw [carry_count q p b hp hb, carry_count n p (a + b) hp (by dsimp [b]; omega)]
  apply card_le_card_of_injOn (fun j => a + j)
  · intro j hj
    obtain ⟨hj, hc⟩ := mem_filter.mp hj
    change a + j ∈ (Ico 1 (a + b)).filter _
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by have := (mem_Ico.mp hj).1; omega,
      by have := (mem_Ico.mp hj).2; omega⟩, ?_⟩
    rw [pow_add, Nat.mod_mul]
    have hmul := Nat.mul_le_mul_left (p ^ a) hc
    rw [Nat.mul_add] at hmul
    exact hmul.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro j _ l _ h
    exact Nat.add_left_cancel h

private lemma mod_carries_le (m p E : ℕ) (hp : p.Prime) :
    (m % p ^ E).centralBinom.factorization p ≤ m.centralBinom.factorization p := by
  let r := m % p ^ E
  let b := Nat.log p (m + m) + 1
  have hr_le : r ≤ m := Nat.mod_le m (p ^ E)
  have hr_lt : r < p ^ E := Nat.mod_lt m (pow_pos hp.pos E)
  have hb_r : Nat.log p (r + r) < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.add_le_add hr_le hr_le))
  have hb_m : Nat.log p (m + m) < b := Nat.lt_succ_self _
  change r.centralBinom.factorization p ≤ _
  rw [carry_count r p b hp hb_r, carry_count m p b hp hb_m]
  apply card_le_card
  intro j hj
  obtain ⟨hj_ico, hj_c⟩ := mem_filter.mp hj
  have hjE : j ≤ E := by
    by_contra! hgt
    have hp1 : p ^ (E + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
    have hmod_le : r % p ^ j ≤ r := Nat.mod_le r (p ^ j)
    have h2p : p ^ (E + 1) ≤ 2 * r := by
      have : p ^ j ≤ 2 * (r % p ^ j) := by omega
      omega
    have hpow : p * p ^ E ≤ 2 * r := by simpa [pow_succ'] using h2p
    have h2le : 2 ≤ p := hp.two_le
    nlinarith
  have hmod_eq : r % p ^ j = m % p ^ j := Nat.mod_mod_of_dvd m (pow_dvd_pow p hjE)
  refine mem_filter.mpr ⟨hj_ico, ?_⟩
  simpa [hmod_eq] using hj_c

private lemma carry_of_residue {m p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hc : p ^ j ≤ 2 * (m % p ^ j)) : 1 ≤ m.centralBinom.factorization p := by
  have hpow : p ^ j ≤ 2 * m := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m _))
  have hlog := Nat.le_log_of_pow_le hp.one_lt hpow
  rw [carry_count m p (Nat.log p (m + m) + 1) hp (by omega)]
  apply card_pos.mpr
  exact ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by simpa [two_mul] using Nat.lt_succ_of_le hlog⟩,
    by simpa [two_mul] using hc⟩⟩

private lemma one_carry_at_endpoint {n i p : ℕ} (hp : p.Prime) (hin : i ≤ n)
    (hip : i < p) (hd : p ∣ n - i)
    (hc : ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)) :
    1 ≤ n.centralBinom.factorization p := by
  obtain ⟨j, hj1, hj⟩ := hc
  have hq : n / p = (n - i) / p := by
    obtain ⟨u, hu⟩ := hd
    have hn : n = i + p * u := by omega
    calc
      n / p = (i + p * u) / p := by rw [hn]
      _ = u := by rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hip, Nat.zero_add]
      _ = (n - i) / p := by rw [hu, Nat.mul_div_cancel_left _ hp.pos]
  have transfer := quotient_carries_le n p 1 hp
  rw [pow_one, hq] at transfer
  exact (carry_of_residue hp hj1 hj).trans transfer

private lemma carry_of_lt_sq {n i p : ℕ} (hp : p.Prime) (hi : i ≤ n) (hip : i < p)
    (hd : p ∣ n - i) (hlow : p ^ 2 ≤ 2 * (n - i)) (hhigh : n - i < p ^ 2) :
    1 ≤ n.centralBinom.factorization p := by
  let q := (n - i) / p
  have hmul : p * q = n - i := Nat.mul_div_cancel' hd
  have hqp : q < p := by
    by_contra! hge
    have hsq : p ^ 2 ≤ p * q := by
      rw [pow_two]
      exact Nat.mul_le_mul_left p hge
    omega
  have hle_sub : n - i ≤ p ^ 2 - p := by
    have hqp1 : q ≤ p - 1 := by omega
    have hp_mul : p * q ≤ p * (p - 1) := Nat.mul_le_mul_left p hqp1
    have hsub : p * (p - 1) = p ^ 2 - p := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_two]
    omega
  have hn_lt : n < p ^ 2 := by
    have hp_pos : p ≤ p ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right p hp.pos
    omega
  have h2n : p ^ 2 ≤ 2 * n := by linarith [hlow, Nat.sub_le n i]
  have hmod : n % p ^ 2 = n := Nat.mod_eq_of_lt hn_lt
  exact carry_of_residue (j := 2) hp (by omega) (by rw [hmod]; exact h2n)

private lemma shift_div_pow_eq {n i p s : ℕ} (hp : 0 < p) (hi_lt : i < p) (hp_ni : p ∣ n - i)
    (hin : i ≤ n) (hs1 : 1 ≤ s) :
    n / p ^ s = (n - i) / p ^ s := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have hmul : (n - i) / p * p = n - i := Nat.div_mul_cancel hp_ni
  have hn_eq : n = i + ((n - i) / p) * p := by omega
  have hdiv1 : n / p = (n - i) / p := by
    conv_lhs => rw [hn_eq]
    rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi_lt, zero_add]
  rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv1, Nat.div_div_eq_div_mul, ← pow_succ']

private lemma dyadic_shell_large_digit {a p m : ℕ} (hp : 0 < p)
    (hlow : p ^ (m + 1) * (p + 1) ≤ 2 * a) (hhigh : a < p ^ (m + 2)) :
    p ≤ 2 * ((a / p ^ (m + 1)) % p) := by
  let ps := p ^ (m + 1)
  have hps_pos : 0 < ps := pow_pos hp (m + 1)
  let q := a / ps
  let rem := a % ps
  have hrem_lt : rem < ps := Nat.mod_lt a hps_pos
  have ha_eq : ps * q + rem = a := Nat.div_add_mod a ps
  have hqp : q < p := by
    by_contra! hge
    have hpow : p ^ (m + 2) = ps * p := by dsimp [ps]; exact pow_succ p (m + 1)
    have hle1 : ps * p ≤ ps * q := Nat.mul_le_mul_left ps hge
    have hle2 : ps * q ≤ a := by omega
    omega
  have hlt_mul : ps * (p + 1) < ps * (2 * q + 2) := by
    change p ^ (m + 1) * (p + 1) ≤ 2 * a at hlow
    change ps * (p + 1) ≤ 2 * a at hlow
    nlinarith
  have hlt_lin : p + 1 < 2 * q + 2 := Nat.lt_of_mul_lt_mul_left hlt_mul
  have hmod_eq : q % p = q := Nat.mod_eq_of_lt hqp
  change p ≤ 2 * (q % p)
  rw [hmod_eq]
  omega

private lemma dyadic_shell_carry {n i p m : ℕ} (hp : p.Prime) (hi : i ≤ n) (hip : i < p)
    (hd : p ∣ n - i) (hlow : p ^ (m + 1) * (p + 1) ≤ 2 * (n - i))
    (hhigh : n - i < p ^ (m + 2)) :
    1 ≤ n.centralBinom.factorization p := by
  have hdig : p ≤ 2 * (((n - i) / p ^ (m + 1)) % p) :=
    dyadic_shell_large_digit hp.pos hlow hhigh
  rw [← shift_div_pow_eq hp.pos hip hd hi (by omega)] at hdig
  have hmod_succ : n % p ^ (m + 2) = n % p ^ (m + 1) + p ^ (m + 1) * ((n / p ^ (m + 1)) % p) :=
    Nat.mod_pow_succ
  have hcarry : p ^ (m + 2) ≤ 2 * (n % p ^ (m + 2)) := by
    calc
      p ^ (m + 2) = p ^ (m + 1) * p := pow_succ p (m + 1)
      _ ≤ p ^ (m + 1) * (2 * ((n / p ^ (m + 1)) % p)) :=
        Nat.mul_le_mul_left (p ^ (m + 1)) hdig
      _ = 2 * (p ^ (m + 1) * ((n / p ^ (m + 1)) % p)) := by ring
      _ ≤ 2 * (n % p ^ (m + 1) + p ^ (m + 1) * ((n / p ^ (m + 1)) % p)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
      _ = 2 * (n % p ^ (m + 2)) := by rw [← hmod_succ]
  exact carry_of_residue hp (by omega) hcarry

private lemma sparse_blocks (p L : ℕ) (hp : p.Prime) (t M : ℕ) :
    let b := p ^ (L + 1)
    ((range (b ^ t * M)).filter (fun n => n.centralBinom.factorization p < L)).card ≤
      (b - 1) ^ t * M := by
  let b := p ^ (L + 1)
  change ((range (b ^ t * M)).filter _).card ≤ (b - 1) ^ t * M
  have hbpos : 0 < b := pow_pos hp.pos _
  induction t with
  | zero => simpa using (card_filter_le (range M) (fun n => n.centralBinom.factorization p < L))
  | succ t ih =>
    let prev := (range (b ^ t * M)).filter (fun n => n.centralBinom.factorization p < L)
    have bound : ((range (b ^ (t + 1) * M)).filter
        (fun n => n.centralBinom.factorization p < L)).card ≤ (prev ×ˢ range (b - 1)).card := by
      apply card_le_card_of_injOn (fun n => (n / b, n % b))
      · intro n hn
        obtain ⟨hnr, hnlow⟩ := mem_filter.mp hn
        have hlt := mem_range.mp hnr
        apply mem_product.mpr
        constructor
        · apply mem_filter.mpr
          refine ⟨mem_range.mpr (Nat.div_lt_of_lt_mul ?_), ?_⟩
          · simpa [pow_succ', Nat.mul_assoc] using hlt
          · exact (quotient_carries_le n p (L + 1) hp).trans_lt hnlow
        · apply mem_range.mpr
          have hr := Nat.mod_lt n hbpos
          by_contra! h
          have hlast : n % b + 1 = b := by omega
          have hd : b ∣ n + 1 := by
            refine ⟨n / b + 1, ?_⟩
            have hdiv := Nat.div_add_mod n b
            rw [Nat.mul_add, Nat.mul_one]
            omega
          have he := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp
            (hd.trans (Nat.succ_dvd_centralBinom n))
          change L + 1 ≤ _ at he
          omega
      · intro n _ m _ h
        have hq := congrArg Prod.fst h
        have hr := congrArg Prod.snd h
        change n / b = m / b at hq
        change n % b = m % b at hr
        rw [← Nat.div_add_mod n b, hq, hr, Nat.div_add_mod]
    rw [card_product, card_range] at bound
    calc
      _ ≤ prev.card * (b - 1) := bound
      _ ≤ ((b - 1) ^ t * M) * (b - 1) := Nat.mul_le_mul_right _ ih
      _ = (b - 1) ^ (t + 1) * M := by rw [pow_succ]; ac_rfl

private lemma sparse_blocks_prog (p L A : ℕ) (hp : p.Prime) (hcop : p.Coprime A) (hA : 0 < A)
    (t M : ℕ) :
    let b := p ^ (L + 1)
    ((range (b ^ t * M)).filter fun u =>
      (Nat.centralBinom (A * (u + 1) - 1)).factorization p < L).card ≤
      (b - 1) ^ t * M := by
  let b := p ^ (L + 1)
  let E := t * (L + 1)
  have hb_eq : b ^ t = p ^ E := by
    dsimp [b, E]
    rw [← pow_mul, Nat.mul_comm]
  have hb_pos : 0 < b ^ t := pow_pos (pow_pos hp.pos _) t
  let good_r := (range (b ^ t)).filter fun r => r.centralBinom.factorization p < L
  have hgood_r : good_r.card ≤ (b - 1) ^ t := by
    simpa [good_r, b] using sparse_blocks p L hp t 1
  have bound : ((range (b ^ t * M)).filter fun u =>
      (Nat.centralBinom (A * (u + 1) - 1)).factorization p < L).card ≤
      (range M ×ˢ good_r).card := by
    apply card_le_card_of_injOn (fun u => (u / b ^ t, (A * (u + 1) - 1) % b ^ t))
    · intro u hu
      obtain ⟨hur, hulow⟩ := mem_filter.mp hu
      have hult := mem_range.mp hur
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hult)), ?_⟩
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb_pos), ?_⟩
      rw [hb_eq]
      exact (mod_carries_le (A * (u + 1) - 1) p E hp).trans_lt hulow
    · intro u _ v _ huv
      have hq : u / b ^ t = v / b ^ t := congrArg Prod.fst huv
      have hr : (A * (u + 1) - 1) % b ^ t = (A * (v + 1) - 1) % b ^ t := congrArg Prod.snd huv
      have hm1 : 1 ≤ A * (u + 1) := Nat.mul_pos hA (Nat.succ_pos u)
      have hm2 : 1 ≤ A * (v + 1) := Nat.mul_pos hA (Nat.succ_pos v)
      have hmod1 : A * (u + 1) ≡ A * (v + 1) [MOD b ^ t] := by
        have h := Nat.ModEq.add_right 1
          (show (A * (u + 1) - 1) ≡ (A * (v + 1) - 1) [MOD b ^ t] from hr)
        simpa [Nat.sub_add_cancel hm1, Nat.sub_add_cancel hm2] using h
      have hcop_bt : (b ^ t).Coprime A := by
        rw [hb_eq]
        exact hcop.pow_left E
      have hmod2 : u + 1 ≡ v + 1 [MOD b ^ t] := hmod1.cancel_left_of_coprime hcop_bt
      have hmod3 : u % b ^ t = v % b ^ t := Nat.ModEq.add_right_cancel' 1 hmod2
      rw [← Nat.div_add_mod u (b ^ t), hq, hmod3, Nat.div_add_mod]
  calc
    _ ≤ (range M ×ˢ good_r).card := bound
    _ = M * good_r.card := by rw [card_product, card_range]
    _ ≤ M * (b - 1) ^ t := Nat.mul_le_mul_left M hgood_r
    _ = (b - 1) ^ t * M := Nat.mul_comm _ _

private lemma block_ratio (c t : ℕ) : (c + t) * c ^ t ≤ c * (c + 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = ((c + t + 1) * c) * c ^ t := by rw [pow_succ]; ring
      _ ≤ ((c + t) * (c + 1)) * c ^ t := Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((c + t) * c ^ t) * (c + 1) := by ring
      _ ≤ (c * (c + 1) ^ t) * (c + 1) := Nat.mul_le_mul_right _ ih
      _ = c * (c + 1) ^ (t + 1) := by rw [pow_succ, Nat.mul_assoc]

private lemma few_carries_prog (p A : ℕ) (hp : p.Prime) (hcop : p.Coprime A) (hA : 0 < A)
    (L W : ℕ) :
    ∃ N : ℕ, ∀ T ≥ N,
      W * ((range T).filter fun u =>
        (Nat.centralBinom (A * (u + 1) - 1)).factorization p < L).card ≤ T := by
  let b := p ^ (L + 1)
  let c := b - 1
  let t := 2 * W * c
  have hbp : 1 < b := hp.one_lt.trans_le (by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ L + 1 by omega))
  have hc : 0 < c := by dsimp [c]; omega
  have hbc : c + 1 = b := by dsimp [c]; omega
  have ratio : (2 * W) * c ^ t ≤ b ^ t := by
    apply Nat.le_of_mul_le_mul_left (c := c) _ hc
    calc
      c * ((2 * W) * c ^ t) = t * c ^ t := by dsimp [t]; ac_rfl
      _ ≤ (c + t) * c ^ t := Nat.mul_le_mul_right _ (by omega)
      _ ≤ c * (c + 1) ^ t := block_ratio c t
      _ = c * b ^ t := by rw [hbc]
  let P := b ^ t
  have hP : 0 < P := pow_pos (by omega) _
  refine ⟨P, fun T hT => ?_⟩
  let M := T / P + 1
  have hupper : T < P * M := Nat.lt_mul_div_succ T hP
  have hsize : P * M ≤ 2 * T := by
    have hd := Nat.mul_div_le T P
    dsimp [M]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let bad (Y : ℕ) := (range Y).filter fun u =>
    (Nat.centralBinom (A * (u + 1) - 1)).factorization p < L
  have hbad : (bad T).card ≤ c ^ t * M :=
    (card_le_card (filter_subset_filter _ (range_mono hupper.le))).trans
      (sparse_blocks_prog p L A hp hcop hA t M)
  change W * (bad T).card ≤ T
  have htwice : 2 * (W * (bad T).card) ≤ 2 * T := calc
    _ ≤ 2 * (W * (c ^ t * M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbad)
    _ = ((2 * W) * c ^ t) * M := by ac_rfl
    _ ≤ P * M := Nat.mul_le_mul_right _ ratio
    _ ≤ 2 * T := hsize
  omega

private lemma congruence_hit_card_le {M d i T : ℕ} (_hd : 0 < d) (hM : i + 2 ≤ M)
    (hcop : M.Coprime d) :
    ((range T).filter fun u => d ∣ (M * (u + 1) - 1) - i).card ≤ T / d + 1 := by
  let S := (range T).filter fun u => d ∣ (M * (u + 1) - 1) - i
  change S.card ≤ T / d + 1
  by_cases hne : S.Nonempty
  · let t0 := S.min' hne
    have ht0_mem : t0 ∈ S := min'_mem S hne
    have ht0_dvd : d ∣ (M * (t0 + 1) - 1) - i := (mem_filter.mp ht0_mem).2
    have h_dvd_diff : ∀ t ∈ S, d ∣ t - t0 := by
      intro t ht
      have ht_le : t0 ≤ t := min'_le S t ht
      have ht_dvd : d ∣ (M * (t + 1) - 1) - i := (mem_filter.mp ht).2
      have hMt0 : i + 2 ≤ M * (t0 + 1) := hM.trans (Nat.le_mul_of_pos_right M (by omega))
      have hMt : i + 2 ≤ M * (t + 1) := hM.trans (Nat.le_mul_of_pos_right M (by omega))
      have hmul_step : M * (t0 + 1) + M * (t - t0) = M * (t + 1) := by
        rw [← Nat.mul_add, show (t0 + 1) + (t - t0) = t + 1 by omega]
      have hdiff_eq : ((M * (t0 + 1) - 1) - i) + M * (t - t0) = (M * (t + 1) - 1) - i := by
        omega
      have hd_prod : d ∣ M * (t - t0) :=
        (Nat.dvd_add_iff_right ht0_dvd).mpr (hdiff_eq.symm ▸ ht_dvd)
      exact hcop.symm.dvd_of_dvd_mul_left hd_prod
    let φ : ℕ → ℕ := fun t => (t - t0) / d
    have hinj : Set.InjOn φ (S : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      have h1 : t0 ≤ t1 := min'_le S t1 ht1
      have h2 : t0 ≤ t2 := min'_le S t2 ht2
      have hd1 : d * φ t1 = t1 - t0 := Nat.mul_div_cancel' (h_dvd_diff t1 ht1)
      have hd2 : d * φ t2 = t2 - t0 := Nat.mul_div_cancel' (h_dvd_diff t2 ht2)
      rw [heq] at hd1
      omega
    have hsub : S.image φ ⊆ range (T / d + 1) := by
      intro y hy
      obtain ⟨t, htS, rfl⟩ := mem_image.mp hy
      have ht_lt : t < T := mem_range.mp (mem_filter.mp htS).1
      have hle_div : (t - t0) / d ≤ T / d := Nat.div_le_div_right (by omega)
      exact mem_range.mpr (Nat.lt_succ_of_le hle_div)
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (by simp)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

private lemma factorial_pow_ge_add_two {k B : ℕ} (hk : 2 ≤ k) (hBk : k + 1 ≤ B) :
    k + 2 ≤ B.factorial ^ (k + 1) := by
  have hfac_ge : B ≤ B.factorial := Nat.self_le_factorial B
  have hpow_ge : B.factorial ^ 2 ≤ B.factorial ^ (k + 1) :=
    Nat.pow_le_pow_right (Nat.factorial_pos B) (by omega)
  have hsq : k + 2 ≤ B.factorial ^ 2 := by nlinarith
  exact hsq.trans hpow_ge

private lemma medium_primes_bad_bound (k B Q W : ℕ) (hk : 2 ≤ k) (hBk : k + 1 ≤ B)
    (hBQ : B ≤ Q) (_hW : 0 < W) :
    ∃ T₁ : ℕ, ∀ T ≥ T₁, ∃ bad_med : Finset ℕ, W * bad_med.card ≤ T ∧
      ∀ u ∈ range T, u ∉ bad_med →
        ∀ p : ℕ, p.Prime → B < p → p ≤ Q → ∀ i ≤ k,
          (B.factorial ^ (k + 1) * (u + 1) - 1 - i).factorization p ≤
            (Nat.centralBinom (B.factorial ^ (k + 1) * (u + 1) - 1)).factorization p := by
  let A := B.factorial ^ (k + 1)
  have hA_ge : k + 2 ≤ A := factorial_pow_ge_add_two hk hBk
  have hA_pos : 0 < A := by omega
  let primes := (Ioc B Q).filter Nat.Prime
  have hprimes : ∀ p ∈ primes, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hcop : ∀ p ∈ primes, p.Coprime A := by
    intro p hp
    obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
    have hpB : B < p := (mem_Ioc.mp hmem).1
    apply Nat.Coprime.pow_right
    rw [hpr.coprime_iff_not_dvd, hpr.dvd_factorial]
    omega
  have hp_card : primes.card ≤ Q + 1 := by
    calc
      primes.card ≤ (Ioc B Q).card := card_filter_le _ _
      _ = Q - B := Nat.card_Ioc B Q
      _ ≤ Q + 1 := by omega
  let R := 4 * W * (Q + 1) * (k + 1)
  have hR_lt : R < 2 ^ R := Nat.lt_two_pow_self
  let thresh : ℕ → ℕ := fun p =>
    if hp : p.Prime ∧ p.Coprime A then
      (few_carries_prog p A hp.1 hp.2 hA_pos R (2 * W * (Q + 1))).choose
    else 0
  let N_low := primes.sup thresh
  refine ⟨max (2 ^ (R + 1)) N_low, fun T hT => ?_⟩
  have hT_pow : 2 ^ (R + 1) ≤ T := (le_max_left _ _).trans hT
  have hT_low : N_low ≤ T := (le_max_right _ _).trans hT
  let powers := primes.biUnion fun p =>
    (range (k + 1)).biUnion fun i =>
      (range T).filter fun u => p ^ (R + 1) ∣ A * (u + 1) - 1 - i
  let low := primes.biUnion fun p =>
    (range T).filter fun u => (Nat.centralBinom (A * (u + 1) - 1)).factorization p < R
  refine ⟨powers ∪ low, ?_, ?_⟩
  · have hpow_each : ∀ p ∈ primes, ∀ i ∈ range (k + 1),
        ((range T).filter fun u => p ^ (R + 1) ∣ A * (u + 1) - 1 - i).card ≤
          T / 2 ^ (R + 1) + 1 := by
      intro p hp i hi
      have hik : i < k + 1 := mem_range.mp hi
      have hpr := hprimes p hp
      have hcp := hcop p hp
      have hc := congruence_hit_card_le (M := A) (d := p ^ (R + 1)) (i := i) (T := T)
        (pow_pos hpr.pos _) (by omega) (hcp.symm.pow_right (R + 1))
      have hpow2 : 2 ^ (R + 1) ≤ p ^ (R + 1) := Nat.pow_le_pow_left hpr.two_le (R + 1)
      exact hc.trans (Nat.add_le_add_right (Nat.div_le_div_left hpow2 (by positivity)) 1)
    have hpow_sum : powers.card ≤ (Q + 1) * (k + 1) * (T / 2 ^ (R + 1) + 1) := by
      calc
        powers.card ≤ ∑ p ∈ primes, ∑ i ∈ range (k + 1),
            ((range T).filter fun u => p ^ (R + 1) ∣ A * (u + 1) - 1 - i).card :=
          card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le)
        _ ≤ ∑ _p ∈ primes, ∑ _i ∈ range (k + 1), (T / 2 ^ (R + 1) + 1) :=
          sum_le_sum fun p hp => sum_le_sum fun i hi => hpow_each p hp i hi
        _ = primes.card * ((k + 1) * (T / 2 ^ (R + 1) + 1)) := by simp
        _ ≤ (Q + 1) * ((k + 1) * (T / 2 ^ (R + 1) + 1)) := Nat.mul_le_mul_right _ hp_card
        _ = (Q + 1) * (k + 1) * (T / 2 ^ (R + 1) + 1) := by ring
    have hdiv_ge1 : 1 ≤ T / 2 ^ (R + 1) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hT_pow)
    have hpow_double : 2 * W * powers.card ≤ T := by
      calc
        2 * W * powers.card ≤ 2 * W * ((Q + 1) * (k + 1) * (T / 2 ^ (R + 1) + 1)) :=
          Nat.mul_le_mul_left _ hpow_sum
        _ ≤ 2 * W * ((Q + 1) * (k + 1) * (2 * (T / 2 ^ (R + 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = R * (T / 2 ^ (R + 1)) := by dsimp [R]; ring
        _ ≤ 2 ^ (R + 1) * (T / 2 ^ (R + 1)) := by
          apply Nat.mul_le_mul_right
          have h2R : 2 ^ R ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        _ ≤ T := Nat.mul_div_le T (2 ^ (R + 1))
    have hlow_mul : (Q + 1) * (2 * W * low.card) ≤ (Q + 1) * T := by
      have hlow_card : low.card ≤ ∑ p ∈ primes,
          ((range T).filter fun u => (Nat.centralBinom (A * (u + 1) - 1)).factorization p < R).card :=
        card_biUnion_le
      calc
        (Q + 1) * (2 * W * low.card)
          ≤ (Q + 1) * (2 * W * ∑ p ∈ primes,
              ((range T).filter fun u => (Nat.centralBinom (A * (u + 1) - 1)).factorization p < R).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlow_card)
        _ = ∑ p ∈ primes, (2 * W * (Q + 1)) *
              ((range T).filter fun u => (Nat.centralBinom (A * (u + 1) - 1)).factorization p < R).card := by
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun p _ => ?_
            ring
        _ ≤ ∑ _p ∈ primes, T := by
            refine sum_le_sum fun p hp => ?_
            have hpr := hprimes p hp
            have hcp := hcop p hp
            have hp_thresh : thresh p ≤ T := (le_sup (f := thresh) hp).trans hT_low
            have hp_thresh' :
                (few_carries_prog p A hpr hcp hA_pos R (2 * W * (Q + 1))).choose ≤ T := by
              dsimp [thresh] at hp_thresh
              rwa [dif_pos ⟨hpr, hcp⟩] at hp_thresh
            exact (few_carries_prog p A hpr hcp hA_pos R (2 * W * (Q + 1))).choose_spec T hp_thresh'
        _ = primes.card * T := by simp
        _ ≤ (Q + 1) * T := Nat.mul_le_mul_right T hp_card
    have hlow_double : 2 * W * low.card ≤ T :=
      Nat.le_of_mul_le_mul_left hlow_mul (by positivity)
    have hsum_union : 2 * W * (powers ∪ low).card ≤ 2 * T := by
      calc
        2 * W * (powers ∪ low).card ≤ 2 * W * (powers.card + low.card) :=
          Nat.mul_le_mul_left _ (card_union_le _ _)
        _ = 2 * W * powers.card + 2 * W * low.card := by ring
        _ ≤ T + T := Nat.add_le_add hpow_double hlow_double
        _ = 2 * T := by ring
    rw [mul_assoc] at hsum_union
    omega
  · intro u hu_mem hu_not p hp hBp hpQ i hik
    simp only [mem_union, not_or] at hu_not
    obtain ⟨hu_pow, hu_low⟩ := hu_not
    have hp_mem : p ∈ primes := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hpQ⟩, hp⟩
    have hni_nz : A * (u + 1) - 1 - i ≠ 0 := by
      have hu_mul : A ≤ A * (u + 1) := Nat.le_mul_of_pos_right A (Nat.succ_pos u)
      omega
    have hv_le : (A * (u + 1) - 1 - i).factorization p ≤ R := by
      by_contra! hgt
      have hd : p ^ (R + 1) ∣ A * (u + 1) - 1 - i :=
        (hp.pow_dvd_iff_le_factorization hni_nz).mpr hgt
      exact hu_pow (mem_biUnion.mpr ⟨p, hp_mem, mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
        mem_filter.mpr ⟨hu_mem, hd⟩⟩⟩)
    have hcb_ge : R ≤ (Nat.centralBinom (A * (u + 1) - 1)).factorization p := by
      by_contra! hlt
      exact hu_low (mem_biUnion.mpr ⟨p, hp_mem, mem_filter.mpr ⟨hu_mem, hlt⟩⟩)
    exact hv_le.trans hcb_ge

private lemma sq_step (T m : ℕ) (hm : 1 ≤ m) : T / (m + 1) ^ 2 + T / (m + 1) ≤ T / m := by
  rw [Nat.le_div_iff_mul_le hm]
  have hb : T / (m + 1) * (m + 1) ≤ T := Nat.div_mul_le_self T (m + 1)
  have ha : T / (m + 1) ^ 2 * (m + 1) ≤ T / (m + 1) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ (m + 1)
  generalize T / (m + 1) ^ 2 = a at *
  generalize T / (m + 1) = b at *
  have e1 : a * (m + 1) = a * m + a := by ring
  have e2 : b * (m + 1) = b * m + b := by ring
  have e3 : (a + b) * m = a * m + b * m := by ring
  omega

private lemma sq_tele (T Q : ℕ) (hQ : 1 ≤ Q) :
    ∀ M, Q ≤ M → (∑ m ∈ Ioc Q M, T / m ^ 2) + T / M ≤ T / Q := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hQM ih =>
    rw [sum_Ioc_succ_top hQM]
    have := sq_step T M (le_trans hQ hQM)
    omega

private lemma sq_key (A p i u d : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p ^ 2) A) (hA : i + 1 ≤ A)
    (hu : p ^ 2 ∣ A * (u + 1) - 1 - i) (hv : p ^ 2 ∣ A * (u + d + 1) - 1 - i)
    (h : u / p ^ 2 = (u + d) / p ^ 2) : d = 0 := by
  have hq : 0 < p ^ 2 := pow_pos hp.pos 2
  have e1 : A * (u + d + 1) = A * (u + 1) + A * d := by ring
  have h1 : A ≤ A * (u + 1) := Nat.le_mul_of_pos_right A (by omega)
  have e : A * (u + d + 1) - 1 - i - (A * (u + 1) - 1 - i) = A * d := by omega
  have hd : p ^ 2 ∣ A * d := e ▸ Nat.dvd_sub hv hu
  have hd2 : p ^ 2 ∣ d := hcop.dvd_of_dvd_mul_left hd
  obtain ⟨e', rfl⟩ := hd2
  rw [Nat.add_mul_div_left _ _ hq] at h
  have : e' = 0 := by omega
  simp [this]

private lemma sq_card_res (T A p i : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p ^ 2) A)
    (hA : i + 1 ≤ A) :
    ((range T).filter fun u => p ^ 2 ∣ A * (u + 1) - 1 - i).card ≤ T / p ^ 2 + 1 := by
  calc
    ((range T).filter fun u => p ^ 2 ∣ A * (u + 1) - 1 - i).card
      ≤ (range (T / p ^ 2 + 1)).card := by
        apply card_le_card_of_injOn (fun u => u / p ^ 2)
        · intro u hu
          simp only [coe_filter, Set.mem_ofPred_eq, mem_range, coe_range, Set.mem_Iio] at hu ⊢
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hu.1.le)
        · intro u hu v hv huv
          simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hu hv
          simp only at huv
          rcases le_total u v with huv' | huv'
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv'
            have := sq_key A p i u d hp hcop hA hu.2 (by simpa [Nat.add_assoc] using hv.2) huv
            simp [this]
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv'
            have := sq_key A p i v d hp hcop hA hv.2 (by simpa [Nat.add_assoc] using hu.2) huv.symm
            simp [this]
    _ = T / p ^ 2 + 1 := card_range _

private lemma square_sieve_bad_bound (k W Q A T : ℕ) (hAk : k + 2 ≤ A)
    (hQk : 2 * W * (k + 1) + k + 2 ≤ Q) (hcop : ∀ p, p.Prime → Q < p → Nat.Coprime p A)
    (hT : 4 * W ^ 2 * (k + 1) ^ 2 * A ≤ T) :
    W * ((range T).filter fun u =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ Q < p ∧ p ^ 2 ∣ A * (u + 1) - 1 - i).card ≤ T := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (A * T) := ⟨_, rfl⟩
  have hsub :
      (range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ Q < p ∧ p ^ 2 ∣ A * (u + 1) - 1 - i) ⊆
      (range (k + 1)).biUnion fun i => ((Ioc Q s).filter Nat.Prime).biUnion
        fun p => (range T).filter fun u => p ^ 2 ∣ A * (u + 1) - 1 - i := by
    intro u hu
    simp only [mem_filter, mem_range] at hu
    obtain ⟨huT, i, hik, p, hp, hQp, hdvd⟩ := hu
    simp only [mem_biUnion, mem_filter, mem_range, mem_Ioc]
    refine ⟨i, by omega, p, ⟨⟨hQp, ?_⟩, hp⟩, huT, hdvd⟩
    have h1 : A ≤ A * (u + 1) := Nat.le_mul_of_pos_right A (by omega)
    have hm : 1 ≤ A * (u + 1) - 1 - i := by omega
    have hle : p ^ 2 ≤ A * (u + 1) - 1 - i := Nat.le_of_dvd (by omega) hdvd
    have hle2 : A * (u + 1) ≤ A * T := Nat.mul_le_mul_left _ huT
    have hsq : p ^ 2 = p * p := sq p
    rw [hs, Nat.le_sqrt]
    omega
  have hsum : ∑ p ∈ Ioc Q s, (T / p ^ 2) + (s - Q) ≤ T / Q + s := by
    by_cases hQs : Q ≤ s
    · have h1 := sq_tele T Q (by omega) s hQs
      have h2 : s - Q ≤ s := Nat.sub_le s Q
      generalize (∑ p ∈ Ioc Q s, (T / p ^ 2)) = X at *
      generalize s - Q = Y at *
      generalize T / s = Z at *
      generalize T / Q = W' at *
      omega
    · rw [Ioc_eq_empty_of_le (by omega)]
      simp only [sum_empty]
      have h3 : s - Q = 0 := by omega
      rw [h3]
      exact Nat.zero_le _
  have hcard : ((range T).filter fun u =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ Q < p ∧ p ^ 2 ∣ A * (u + 1) - 1 - i).card ≤
      (k + 1) * (T / Q + s) := by
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ (Ioc Q s).filter Nat.Prime,
            ((range T).filter fun u => p ^ 2 ∣ A * (u + 1) - 1 - i).card :=
          card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
      _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ Ioc Q s, (T / p ^ 2 + 1) := by
          apply sum_le_sum
          intro i hi
          rw [mem_range] at hi
          refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
          intro p hp
          rw [mem_filter, mem_Ioc] at hp
          exact sq_card_res T A p i hp.2 (Nat.Coprime.pow_left 2 (hcop p hp.2 hp.1.1)) (by omega)
      _ = (k + 1) * (∑ p ∈ Ioc Q s, (T / p ^ 2) + (s - Q)) := by
          rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, Nat.card_Ioc,
            smul_eq_mul, mul_one]
      _ ≤ (k + 1) * (T / Q + s) := Nat.mul_le_mul_left _ hsum
  have h1 : 2 * W * (k + 1) * (T / Q) ≤ T := by
    calc
      2 * W * (k + 1) * (T / Q) ≤ Q * (T / Q) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ T := by rw [mul_comm]; exact Nat.div_mul_le_self T Q
  have h2 : 2 * W * (k + 1) * s ≤ T := by
    have hs2 : s * s ≤ A * T := hs ▸ Nat.sqrt_le (A * T)
    have hsq : (2 * W * (k + 1) * s) * (2 * W * (k + 1) * s) ≤ T * T := by
      calc
        (2 * W * (k + 1) * s) * (2 * W * (k + 1) * s)
          = 4 * W ^ 2 * (k + 1) ^ 2 * (s * s) := by ring
        _ ≤ 4 * W ^ 2 * (k + 1) ^ 2 * (A * T) := Nat.mul_le_mul_left _ hs2
        _ = (4 * W ^ 2 * (k + 1) ^ 2 * A) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right _ hT
    exact Nat.mul_self_le_mul_self_iff.mp hsq
  calc
    W * _ ≤ W * ((k + 1) * (T / Q + s)) := Nat.mul_le_mul_left _ hcard
    _ ≤ T := by nlinarith [h1, h2]

private lemma not_dvd_sub_of_dvd_succ {n i p : ℕ} (hi : i < n)
    (hdvd : p ∣ n + 1) (hlt : i + 1 < p) : ¬ p ∣ n - i := by
  intro hsub
  have heq : (n - i) + (i + 1) = n + 1 := by omega
  have hi1 : p ∣ i + 1 := (Nat.dvd_add_right hsub).mp (heq ▸ hdvd)
  exact Nat.not_dvd_of_pos_of_lt (by omega) hlt hi1

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3.H4 := by
  intro h1 h2 _ _ _ _ _ k hk5
  have hk2 : 2 ≤ k := by omega
  obtain ⟨B, C, hBk, hC_pos, hsmooth⟩ := h1 k hk5
  obtain ⟨P₀, D, N₀, hD_pos, hcarry⟩ := h2 k B hk5 hBk
  let A := B.factorial ^ (k + 1)
  have hAk : k + 2 ≤ A := factorial_pow_ge_add_two hk2 hBk
  let W := 3 * C * D
  have hW_pos : 0 < W := by positivity
  let Q := max B (max P₀ (2 * W * (k + 1) + k + 2))
  have hBQ : B ≤ Q := le_max_left _ _
  have hP0Q : P₀ ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hQk : 2 * W * (k + 1) + k + 2 ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T₁, hmed⟩ := medium_primes_bad_bound k B Q W hk2 hBk hBQ hW_pos
  let T₀ := max N₀ (max T₁ (max (4 * W ^ 2 * (k + 1) ^ 2 * A) 1))
  obtain ⟨T, hT_ge, hT_smooth⟩ := hsmooth T₀
  have hTN0 : N₀ ≤ T := (le_max_left _ _).trans hT_ge
  have hTT1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge
  have hT_sq : 4 * W ^ 2 * (k + 1) ^ 2 * A ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_ge
  have hT_pos : 1 ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_ge
  let smooth := (range T).filter fun u =>
    let n := A * (u + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ∣ n - i → p ^ 2 ≤ 2 * (n - i)
  let good := smooth.filter fun u =>
    let n := A * (u + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → P₀ < p → p ∣ n - i → p ^ 2 ≤ n - i → ¬ p ^ 2 ∣ n - i →
      (∀ m : ℕ, ¬ (p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2))) →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)
  have hgood_bound : 3 * T ≤ W * good.card := by
    have h1' : T ≤ C * smooth.card := hT_smooth
    have h2' : smooth.card ≤ D * good.card := hcarry T hTN0
    have h3' : T ≤ C * (D * good.card) := h1'.trans (Nat.mul_le_mul_left C h2')
    have h4' : 3 * T ≤ 3 * (C * (D * good.card)) := Nat.mul_le_mul_left 3 h3'
    calc
      3 * T ≤ 3 * (C * (D * good.card)) := h4'
      _ = W * good.card := by dsimp [W]; ring
  obtain ⟨bad_med, hbad_med_card, hbad_med_mem⟩ := hmed T hTT1
  let bad_sq := (range T).filter fun u =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ Q < p ∧ p ^ 2 ∣ A * (u + 1) - 1 - i
  have hcop_Q : ∀ p, p.Prime → Q < p → Nat.Coprime p A := by
    intro p hp hQp
    apply Nat.Coprime.pow_right
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  have hbad_sq_card : W * bad_sq.card ≤ T :=
    square_sieve_bad_bound k W Q A T hAk hQk hcop_Q hT_sq
  have hbad_union : W * (bad_med ∪ bad_sq).card ≤ 2 * T := by
    calc
      W * (bad_med ∪ bad_sq).card ≤ W * (bad_med.card + bad_sq.card) :=
        Nat.mul_le_mul_left W (card_union_le _ _)
      _ = W * bad_med.card + W * bad_sq.card := by ring
      _ ≤ T + T := Nat.add_le_add hbad_med_card hbad_sq_card
      _ = 2 * T := by ring
  have hlt_card : (bad_med ∪ bad_sq).card < good.card := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left W hle
    omega
  obtain ⟨u, hu_good, hu_not_bad⟩ := exists_mem_notMem_of_card_lt_card hlt_card
  simp only [mem_union, not_or] at hu_not_bad
  obtain ⟨hu_med, hu_sq⟩ := hu_not_bad
  obtain ⟨hu_smooth, hu_carries⟩ := mem_filter.mp hu_good
  obtain ⟨hu_range, hu_smooth_prop⟩ := mem_filter.mp hu_smooth
  let n := A * (u + 1) - 1
  have hA_mul_ge : k + 2 ≤ A * (u + 1) := hAk.trans (Nat.le_mul_of_pos_right A (Nat.succ_pos u))
  have hn1 : n + 1 = A * (u + 1) := by dsimp [n]; omega
  have hkn : k + 1 ≤ n := by dsimp [n]; omega
  refine ⟨n, hkn, ?_, ?_⟩
  · refine ⟨fun _ => k + 1, ?_⟩
    intro p hp hpk
    have hpB : p ≤ B := by omega
    have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
    have hppow : p ^ (k + 1) ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpfac (k + 1)) (u + 1)
    have hch0 : (n.choose (k + 1)).factorization p = 0 :=
      choose_factorization_eq_zero hp hkn hppow
    have hfac_le : ((k + 1).factorial).factorization p ≤ k + 1 :=
      factorial_factorization_le (k + 1) p hp
    exact ⟨hppow, by dsimp only; omega⟩
  · intro p hp hpk i hik
    rw [← centralBinom_factorization_eq_carry_card n p hp]
    by_cases hpB : p ≤ B
    · have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
      have hpA : p ∣ A := dvd_pow hpfac (by omega)
      have hpn1 : p ∣ n + 1 := hn1 ▸ dvd_mul_of_dvd_left hpA (u + 1)
      have hnd : ¬ p ∣ n - i := not_dvd_sub_of_dvd_succ (by omega) hpn1 (by omega)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      exact Nat.zero_le _
    · have hBp : B < p := by omega
      by_cases hpQ : p ≤ Q
      · exact hbad_med_mem u hu_range hu_med p hp hBp hpQ i hik
      · have hQp : Q < p := by omega
        by_cases hpdvd : p ∣ n - i
        · have hnsq : ¬ p ^ 2 ∣ n - i := fun hsq =>
            hu_sq (mem_filter.mpr ⟨hu_range, i, hik, p, hp, hQp, hsq⟩)
          have hval1 : (n - i).factorization p ≤ 1 := by
            by_contra! hgt
            exact hnsq ((hp.pow_dvd_iff_le_factorization (by omega : n - i ≠ 0)).mpr hgt)
          have hip : i < p := by omega
          have hin : i ≤ n := by omega
          have hcb_ge1 : 1 ≤ (Nat.centralBinom n).factorization p := by
            by_cases hlt_sq : n - i < p ^ 2
            · have hsm := hu_smooth_prop i hik p hp hBp hpdvd
              exact carry_of_lt_sq hp hin hip hpdvd hsm hlt_sq
            · have hge_sq : p ^ 2 ≤ n - i := by omega
              by_cases hshell : ∃ m : ℕ, p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2)
              · obtain ⟨m, hm1, hm2⟩ := hshell
                exact dyadic_shell_carry hp hin hip hpdvd hm1 hm2
              · push Not at hshell
                have hno_shell : ∀ m : ℕ, ¬ (p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2)) := by
                  intro m ⟨hm1, hm2⟩
                  exact absurd hm2 (not_lt.mpr (hshell m hm1))
                have hP0p : P₀ < p := hP0Q.trans_lt hQp
                exact one_carry_at_endpoint hp hin hip hpdvd
                  (hu_carries i hik p hp hP0p hpdvd hge_sq hnsq hno_shell)
          exact hval1.trans hcb_ge1
        · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
          exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3_H4_R1
