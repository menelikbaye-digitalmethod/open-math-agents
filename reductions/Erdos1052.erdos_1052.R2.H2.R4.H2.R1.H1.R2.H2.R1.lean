import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2
import Mathlib

/-!
Structural reduction of composite cyclotomic quotients
x_p = (2^(2^k * p) + 1) / (2^(2^k) + 1) in Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H1.R2.H2:

1. Construct the canonical shift-tree forest T : Nat ->* Nat (T 2 = 2, T q = q * T (1 + q))
   and extract the 2-adic expansion budget and odd-prime multiplicity budget
   v_r(T x_p) <= 1 + v_r(T c) from the abstract test functions f and g.
2. Unconditionally eliminate all p <= T c: for every p > T c, every prime factor q | x_p
   satisfies q >= 2 * p + 1 > T c, hence q does not divide T c. Since q^2 | x_p would force
   2 <= v_q(T x_p) <= 1 + v_q(T c) = 1, every surviving x_p is unconditionally Squarefree,
   coprime to T c, and has at least two distinct prime factors.
3. Unconditionally bound shifted prime-divisor counts for every surviving x_p:
   - for every odd prime r, #{q in x_p.primeFactors | r | q + 1} <= 1 + v_r(T c),
   - #{q in x_p.primeFactors | q % 3 = 2 or q % 8 = 3} <= 1 + v_3(T c).
4. Split by k into:
   - H1 (k = 0): squarefree composite Wagstaff numbers (2^p + 1) / 3 with x_p % 8 = 3 and
     an explicit prime factor q | x_p with q % 8 = 3.
   - H2 (k = 1): squarefree composite (4^p + 1) / 5 with the unconditional Sophie Germain
     coprime factorization x_p = u * v (Nat.Coprime u v, 2^p / 6 < u, 2^p / 6 < v).
   - H3 (k >= 2): squarefree composite generalized Wagstaff quotients with every prime
     factor q = 1 mod 8 and q = 1 mod (2 * p).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2_H2_R1

/-- Case k = 0: squarefree composite Wagstaff numbers x_p = (2^p + 1) / 3, coprime to T c,
with x_p % 8 = 3, at least one 3-mod-8 prime factor, and shifted-divisor bounds. -/
def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ q, Nat.Prime q → 3 ≤ q → T q = q * T (1 + q)) →
    ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
      {p : ℕ | p.Prime ∧ Odd p ∧ 5 ≤ p ∧
        let x := (2 ^ p + 1) / 3
        Squarefree x ∧ Nat.Coprime x (T c) ∧ 2 ≤ x.primeFactors.card ∧ x % 8 = 3 ∧
        (∃ q ∈ x.primeFactors, q % 8 = 3) ∧
        (∀ q ∈ x.primeFactors, 2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 3)) ∧
        (∀ r, Nat.Prime r → r ≠ 2 →
          (x.primeFactors.filter fun q => r ∣ q + 1).card ≤ 1 + (T c).factorization r) ∧
        (x.primeFactors.filter fun q => q % 3 = 2 ∨ q % 8 = 3).card ≤ 1 + (T c).factorization 3 ∧
        2 ^ (T x).factorization 2 ≤ 2 * 2 ^ (T c).factorization 2 * x ∧
        (∀ r, Nat.Prime r → r ≠ 2 → (T x).factorization r ≤ 1 + (T c).factorization r)}.Finite

/-- Case k = 1: squarefree composite quotients x_p = (4^p + 1) / 5 equipped with the
unconditional Sophie Germain coprime factorization x_p = u * v (2^p / 6 < u, v). -/
def H2 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ q, Nat.Prime q → 3 ≤ q → T q = q * T (1 + q)) →
    ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
      {p : ℕ | p.Prime ∧ Odd p ∧ 7 ≤ p ∧
        let x := (2 ^ (2 * p) + 1) / 5
        Squarefree x ∧ Nat.Coprime x (T c) ∧ 2 ≤ x.primeFactors.card ∧
        (∃ u v : ℕ, x = u * v ∧ Nat.Coprime u v ∧ 2 ^ p / 6 < u ∧ 2 ^ p / 6 < v) ∧
        (∀ q ∈ x.primeFactors, 2 * p ∣ q - 1 ∧ q % 4 = 1) ∧
        (∀ r, Nat.Prime r → r ≠ 2 →
          (x.primeFactors.filter fun q => r ∣ q + 1).card ≤ 1 + (T c).factorization r) ∧
        2 ^ (T x).factorization 2 ≤ 2 * 2 ^ (T c).factorization 2 * x ∧
        (∀ r, Nat.Prime r → r ≠ 2 → (T x).factorization r ≤ 1 + (T c).factorization r)}.Finite

/-- Case k >= 2: squarefree composite generalized Wagstaff quotients coprime to T c,
with at least two prime factors (all 1 mod 8 and 1 mod 2*p) and shifted-divisor bounds. -/
def H3 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ q, Nat.Prime q → 3 ≤ q → T q = q * T (1 + q)) →
    ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
      ∀ k : ℕ, 2 ≤ k →
        {p : ℕ | p.Prime ∧ Odd p ∧ ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1 ∧
          let x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
          Squarefree x ∧ Nat.Coprime x (T c) ∧ 2 ≤ x.primeFactors.card ∧
          (∀ q ∈ x.primeFactors, 2 * p ∣ q - 1 ∧ q % 8 = 1) ∧
          (∀ r, Nat.Prime r → r ≠ 2 →
            (x.primeFactors.filter fun q => r ∣ q + 1).card ≤ 1 + (T c).factorization r) ∧
          2 ^ (T x).factorization 2 ≤ 2 * 2 ^ (T c).factorization 2 * x ∧
          (∀ r, Nat.Prime r → r ≠ 2 → (T x).factorization r ≤ 1 + (T c).factorization r)}.Finite

theorem half_eq {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p) :
    1 + p = 2 * ((1 + p) / 2) := by
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  omega

theorem forest_exists : ∃ T : ℕ →* ℕ, T 2 = 2 ∧
    (∀ n, n ≠ 0 → T n ≠ 0) ∧
    ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p) := by
  let step (p : ℕ) (child : ∀ q : ℕ, q < p → ℕ+) : ℕ+ :=
    if h : 3 ≤ p then
      ⟨p, by omega⟩ * 2 *
        (((1 + p) / 2).primeFactorsList.attach.map (fun q =>
          child q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega))).prod
    else 2
  let w : ℕ → ℕ+ := Nat.lt_wfRel.wf.fix step
  have hw (p : ℕ) : w p = step p (fun q _ => w q) := WellFounded.fix_eq _ _ _
  let t (n : ℕ) : ℕ := if n = 0 then 0 else ((n.primeFactorsList.map w).prod : ℕ+)
  let T : ℕ →* ℕ := {
    toFun := t
    map_one' := by simp [t]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [t, ha]
      by_cases hb : b = 0
      · simp [t, hb]
      simp only [t, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]
      simp }
  have hprime (p : ℕ) (hp : Nat.Prime p) : T p = (w p : ℕ) := by
    change t p = _
    simp [t, hp.ne_zero, Nat.primeFactorsList_prime hp]
  have htwo : T 2 = 2 := by
    rw [hprime 2 Nat.prime_two, hw]
    rfl
  refine ⟨T, htwo, ?_, ?_⟩
  · intro n hn
    change t n ≠ 0
    simp [t, hn]
  · intro p hp h
    have hh : (1 + p) / 2 ≠ 0 := by omega
    conv_rhs => rw [half_eq hp h, map_mul, htwo]
    rw [hprime p hp, hw]
    simp only [step, dif_pos h, List.attach_map_val, PNat.mul_coe]
    change _ = p * (2 * t ((1 + p) / 2))
    simp only [t, if_neg hh]
    exact Nat.mul_assoc p 2 _

private theorem valuation_test (T : ℕ →* ℕ) (hnz : ∀ n, n ≠ 0 → T n ≠ 0) (r : ℕ) :
    ∃ g : ℕ →* ℕ, ∀ n, n ≠ 0 → g n = 2 ^ (T n).factorization r := by
  let g (n : ℕ) := if n = 0 then 0 else 2 ^ (T n).factorization r
  refine ⟨{ toFun := g, map_one' := by simp [g], map_mul' := ?_ }, ?_⟩
  · intro a b
    by_cases ha : a = 0
    · simp [g, ha]
    by_cases hb : b = 0
    · simp [g, hb]
    simp [g, ha, hb, mul_ne_zero ha hb, Nat.factorization_mul (hnz _ ha) (hnz _ hb), pow_add]
  · intro n hn
    exact if_neg hn

private theorem dominates (f : ℕ →* ℕ) (h2 : f 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → f p = f (1 + p)) (n : ℕ) : n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [h2]
    by_cases hp : Nat.Prime n
    · rw [hstep n hp (by omega), half_eq hp (by omega), map_mul, h2]
      have := ih ((1 + n) / 2) (by omega)
      omega
    · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
      calc n = d * (n / d) := he.symm
        _ ≤ f d * f (n / d) := Nat.mul_le_mul (ih _ hdn) (ih _ hq)
        _ = f n := by rw [← map_mul, he]

private theorem input_dvd (T : ℕ →* ℕ) (h2 : T 2 = 2)
    (hs : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) (n : ℕ) :
    n ≠ 0 → n ∣ T n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hle : n ≤ 2
    · interval_cases n
      · exact absurd rfl hn
      · simp
      · simp [h2]
    by_cases hp : n.Prime
    · rw [hs n hp (by omega)]
      exact dvd_mul_right n _
    · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq_lt : n / d < n := Nat.div_lt_self (by omega) (by omega)
      have hq_ne : n / d ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at he
        omega
      rw [← he, map_mul]
      exact mul_dvd_mul (ih d hdn (by omega)) (ih (n / d) hq_lt hq_ne)

private theorem T_fac_dvd {T : ℕ →* ℕ} (hnz : ∀ n, n ≠ 0 → T n ≠ 0)
    (r : ℕ) {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    (T a).factorization r ≤ (T b).factorization r := by
  obtain ⟨c, rfl⟩ := hab
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [map_mul, Nat.factorization_mul (hnz a ha) (hnz c hc), Finsupp.add_apply]
  exact Nat.le_add_right _ _

private theorem T_fac_prod {T : ℕ →* ℕ} (hnz : ∀ n, n ≠ 0 → T n ≠ 0)
    (r : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ S, f x ≠ 0) :
    (T (∏ x ∈ S, f x)).factorization r = ∑ x ∈ S, (T (f x)).factorization r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a S)
    have hS0 : ∀ x ∈ S, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod0 : (∏ x ∈ S, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS0
    rw [Nat.factorization_mul (hnz _ ha0) (hnz _ hprod0), Finsupp.add_apply, ih hS0]

private theorem factor_two_mod_three (n : ℕ) :
    n % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    have hn2 : 2 ≤ n := by omega
    by_cases hp : n.Prime
    · exact ⟨n, hp, dvd_refl n, h⟩
    · obtain ⟨p, hp_pr, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      obtain ⟨b, rfl⟩ := hpn
      by_cases h2 : p % 3 = 2
      · exact ⟨p, hp_pr, dvd_mul_right .., h2⟩
      · have hb : b % 3 = 2 := by
          rw [Nat.mul_mod] at h
          have := Nat.mod_lt p (by decide : 0 < 3)
          have := Nat.mod_lt b (by decide : 0 < 3)
          interval_cases x : p % 3 <;> interval_cases y : b % 3 <;> omega
        have hb_lt : b < p * b := by
          have hb_pos : 0 < b := by omega
          nlinarith [hp_pr.two_le]
        obtain ⟨q, hq, hd, hr⟩ := ih b hb_lt hb
        exact ⟨q, hq, dvd_mul_of_dvd_right hd _, hr⟩

private theorem T_fac3_three {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    (hnz : ∀ n, n ≠ 0 → T n ≠ 0) :
    1 ≤ (T 3).factorization 3 := by
  have hd : 3 ∣ T 3 := input_dvd T h2 hstep 3 (by decide)
  exact (Nat.prime_three.dvd_iff_one_le_factorization (hnz 3 (by decide))).mp hd

private theorem T_fac3_of_prime_mod_three_eq_two {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    (hnz : ∀ n, n ≠ 0 → T n ≠ 0)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hmod : q % 3 = 2) :
    1 ≤ (T q).factorization 3 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h3d : 3 ∣ 1 + q := by omega
  have h3T : 3 ∣ T (1 + q) := h3d.trans (input_dvd T h2 hstep (1 + q) (by omega))
  have h3Tq : 3 ∣ T q := by
    rw [hstep q hq hq3]
    exact dvd_mul_of_dvd_right h3T q
  exact (Nat.prime_three.dvd_iff_one_le_factorization (hnz q hq.ne_zero)).mp h3Tq

private theorem T_fac3_of_odd_mod_three_eq_two {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    (hnz : ∀ n, n ≠ 0 → T n ≠ 0)
    {m : ℕ} (hodd : Odd m) (hmod : m % 3 = 2) :
    1 ≤ (T m).factorization 3 := by
  obtain ⟨q, hq, hqm, hqmod⟩ := factor_two_mod_three m hmod
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hodd.not_two_dvd_nat hqm
  exact (T_fac3_of_prime_mod_three_eq_two h2 hstep hnz hq hq2 hqmod).trans
    (T_fac_dvd hnz 3 hodd.pos.ne' hqm)

private theorem T_fac3_of_prime_mod_eight_eq_three {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    (hnz : ∀ n, n ≠ 0 → T n ≠ 0)
    {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 3) :
    1 ≤ (T q).factorization 3 := by
  by_cases hq3 : q = 3
  · subst hq3
    exact T_fac3_three h2 hstep hnz
  by_cases hmod2 : q % 3 = 2
  · exact T_fac3_of_prime_mod_three_eq_two h2 hstep hnz hq (by omega) hmod2
  have hmod1 : q % 3 = 1 := by
    have hnd : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
    omega
  let u := (1 + q) / 4
  have hu_eq : 1 + q = 4 * u := by dsimp [u]; omega
  have hu_odd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have hu_mod : u % 3 = 2 := by dsimp [u]; omega
  have hu_fac : 1 ≤ (T u).factorization 3 := T_fac3_of_odd_mod_three_eq_two h2 hstep hnz hu_odd hu_mod
  have hu_dvd : u ∣ 1 + q := ⟨4, by rw [mul_comm, hu_eq]⟩
  have h1 : (T u).factorization 3 ≤ (T (1 + q)).factorization 3 :=
    T_fac_dvd hnz 3 (by omega) hu_dvd
  have h2le : (T (1 + q)).factorization 3 ≤ (T q).factorization 3 := by
    rw [hstep q hq (by omega), Nat.factorization_mul hq.ne_zero (hnz (1 + q) (by omega)),
      Finsupp.add_apply]
    exact Nat.le_add_left _ _
  exact hu_fac.trans (h1.trans h2le)

private theorem prime_dvd_two_pow_odd_add_one_mod_eight {n q : ℕ} (hn : Odd n)
    (hq : q.Prime) (hd : q ∣ 2 ^ n + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨j, rfl⟩ := hn
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2d : 2 ∣ 2 ^ (2 * j + 1) := dvd_pow_self 2 (by omega)
    have h2m : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp hd
    omega
  have hsq_dvd : q ∣ (2 ^ (j + 1)) ^ 2 + 2 := by
    have heq : (2 ^ (j + 1)) ^ 2 + 2 = 2 * (2 ^ (2 * j + 1) + 1) := by
      rw [← pow_mul]
      have : (j + 1) * 2 = (2 * j + 1) + 1 := by omega
      rw [this, pow_succ']
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right hd 2
  have h0 : (((2 ^ (j + 1)) ^ 2 + 2 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hsq_dvd
  push_cast at h0
  have hneg2 : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (j + 1), ?_⟩
    rw [← sq]
    linear_combination -h0
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hnot5 : q % 8 ≠ 5 := by
    intro h5
    have hneg1 : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    obtain ⟨a, ha⟩ := hneg1
    obtain ⟨b, hb⟩ := hneg2
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha
      exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)) ha
    have hinv : a⁻¹ * a⁻¹ = -1 := by
      have h1 : (a * a) * (a⁻¹ * a⁻¹) = 1 := by
        calc (a * a) * (a⁻¹ * a⁻¹) = (a * a⁻¹) * (a * a⁻¹) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ ha0]
          _ = 1 := mul_one 1
      rw [← ha] at h1
      linear_combination -h1
    have htwo : IsSquare (2 : ZMod q) := by
      refine ⟨b * a⁻¹, ?_⟩
      calc (2 : ZMod q) = (-1 : ZMod q) * (-2 : ZMod q) := by ring
        _ = (a⁻¹ * a⁻¹) * (b * b) := by rw [← hinv, hb]
        _ = (b * a⁻¹) * (b * a⁻¹) := by ring
    have hmod := (ZMod.exists_sq_eq_two_iff hq2).mp htwo
    omega
  have hnot7 : q % 8 ≠ 7 := by
    intro h7
    have htwo : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h7)
    obtain ⟨a, ha⟩ := htwo
    obtain ⟨b, hb⟩ := hneg2
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro hz
      have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha
      exact h2ne ha
    have hmul : (2 : ZMod q) * (a⁻¹ * a⁻¹) = 1 := by
      rw [ha]
      calc (a * a) * (a⁻¹ * a⁻¹) = (a * a⁻¹) * (a * a⁻¹) := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ ha0]
        _ = 1 := mul_one 1
    have hneg1 : IsSquare (-1 : ZMod q) := by
      refine ⟨b * a⁻¹, ?_⟩
      calc (-1 : ZMod q) = (-1 : ZMod q) * 1 := by ring
        _ = (-1 : ZMod q) * ((2 : ZMod q) * (a⁻¹ * a⁻¹)) := by rw [hmul]
        _ = (-2 : ZMod q) * (a⁻¹ * a⁻¹) := by ring
        _ = (b * b) * (a⁻¹ * a⁻¹) := by rw [hb]
        _ = (b * a⁻¹) * (b * a⁻¹) := by ring
    have hmod := ZMod.exists_sq_eq_neg_one_iff.mp hneg1
    omega
  omega

private theorem exists_prime_mod_eight_eq_three {m : ℕ}
    (hall : ∀ q : ℕ, q.Prime → q ∣ m → q % 8 = 1 ∨ q % 8 = 3) (hm : m % 8 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 8 = 3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm2 : 2 ≤ m := by omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    obtain ⟨b, rfl⟩ := hpm
    have hp8 := hall p hp (dvd_mul_right p b)
    rcases hp8 with h1 | h3
    · have hb8 : b % 8 = 3 := by
        rw [Nat.mul_mod, h1] at hm
        have := Nat.mod_lt b (by decide : 0 < 8)
        omega
      have hb_lt : b < p * b := by
        have hb_pos : 0 < b := by omega
        nlinarith [hp.two_le]
      obtain ⟨q, hq, hqb, hq8⟩ := ih b hb_lt (fun q hq hdb => hall q hq (dvd_mul_of_dvd_right hdb p)) hb8
      exact ⟨q, hq, dvd_mul_of_dvd_right hqb p, hq8⟩
    · exact ⟨p, hp, dvd_mul_right p b, h3⟩

/-- Unconditional Sophie Germain coprime split for (4^p + 1) / 5 when p >= 7 is odd. -/
theorem sophie_germain_coprime_split {p : ℕ} (hp_odd : Odd p) (hp7 : 7 ≤ p) :
    ∃ u v : ℕ, (2 ^ (2 * p) + 1) / 5 = u * v ∧ Nat.Coprime u v ∧
      2 ^ p / 6 < u ∧ 2 ^ p / 6 < v := by
  obtain ⟨m, rfl⟩ := hp_odd
  have hm3 : 3 ≤ m := by omega
  have hpow_le : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  let a := 2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1
  let b := 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1
  have hab : a * b = 2 ^ (2 * (2 * m + 1)) + 1 := by
    have h1 : 2 ^ (2 * (2 * m + 1)) = (2 ^ (2 * m + 1)) ^ 2 := by rw [mul_comm, pow_mul]
    have h2 : 2 * 2 ^ (2 * m + 1) = (2 ^ (m + 1)) ^ 2 := by
      rw [← pow_succ', ← pow_mul]
      congr 1
      omega
    dsimp only [a, b]
    zify [hpow_le] at h1 h2 ⊢
    linear_combination h1 - h2
  have hcop_ab : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    let r := (Nat.gcd a b).minFac
    have hrp : r.Prime := Nat.minFac_prime hg
    have hra : r ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a b)
    have hrb : r ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a b)
    have hr_sub : r ∣ b - a := Nat.dvd_sub hrb hra
    have hdiff : b - a = 2 ^ (m + 2) := by
      have h2 : 2 * 2 ^ (m + 1) = 2 ^ (m + 2) := by ring
      dsimp only [a, b]
      omega
    rw [hdiff] at hr_sub
    have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow hr_sub)
    have ha_odd : Odd a := by
      have h2a : 2 ∣ 2 ^ (2 * m + 1) := dvd_pow_self 2 (by omega)
      have h2b : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
      have h2sub : 2 ∣ 2 ^ (2 * m + 1) - 2 ^ (m + 1) := Nat.dvd_sub h2a h2b
      obtain ⟨t, ht⟩ := h2sub
      exact ⟨t, by dsimp only [a]; omega⟩
    exact ha_odd.not_two_dvd_nat (hr2 ▸ hra)
  have h5_dvd : 5 ∣ 2 ^ (2 * (2 * m + 1)) + 1 := by
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 4 1
  have h5_ab : 5 ∣ a * b := hab ▸ h5_dvd
  have h5_prime : Nat.Prime 5 := by decide
  have hgap : 8 * 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2m1_ge : 16 ≤ 2 ^ (m + 1) :=
    (by decide : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have ha_big : 2 ^ (2 * m + 1) / 6 < a / 5 := by
    have h6a : 5 * 2 ^ (2 * m + 1) + 30 ≤ 6 * (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) := by omega
    dsimp only [a]
    omega
  have hb_big : 2 ^ (2 * m + 1) / 6 < b / 5 := by
    have hle : a ≤ b := by
      have hsub : 2 ^ (2 * m + 1) - 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := Nat.sub_le _ _
      dsimp only [a, b]
      omega
    exact lt_of_lt_of_le ha_big (Nat.div_le_div_right hle)
  rcases h5_prime.dvd_mul.mp h5_ab with h5a | h5b
  · refine ⟨a / 5, b, ?_, ?_, ha_big, ?_⟩
    · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
      rw [Nat.mul_div_cancel' h5_dvd, ← mul_assoc, Nat.mul_div_cancel' h5a, hab]
    · exact hcop_ab.coprime_dvd_left (Nat.div_dvd_of_dvd h5a)
    · exact lt_of_lt_of_le hb_big (Nat.div_le_self b 5)
  · refine ⟨a, b / 5, ?_, ?_, ?_, hb_big⟩
    · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
      rw [Nat.mul_div_cancel' h5_dvd, ← mul_left_comm, Nat.mul_div_cancel' h5b, hab]
    · exact hcop_ab.coprime_dvd_right (Nat.div_dvd_of_dvd h5b)
    · exact lt_of_lt_of_le ha_big (Nat.div_le_self a 5)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2.H2 := by
  classical
  intro h0 h1 hge2 c hc hpow k
  obtain ⟨T, hT2, hTnz, hTstep⟩ := forest_exists
  have hbudget : ∀ x : ℕ, 0 < x →
      (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1 + q)) → f x ≤ 2 * f c * x) →
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q → g q ≤ (if q = r then 2 else 1) * g (1 + q)) → g x ≤ 2 * g c) →
      2 ^ (T x).factorization 2 ≤ 2 * 2 ^ (T c).factorization 2 * x ∧
        ∀ r, Nat.Prime r → r ≠ 2 → (T x).factorization r ≤ 1 + (T c).factorization r := by
    intro x hx hfx hgx
    constructor
    · obtain ⟨f, hf⟩ := valuation_test T hTnz 2
      have hf2 : f 2 = 2 := by rw [hf 2 (by decide), hT2, Nat.prime_two.factorization_self, pow_one]
      have hfstep : ∀ q, Nat.Prime q → 3 ≤ q → f q = f (1 + q) := by
        intro q hq hq3
        rw [hf q hq.ne_zero, hf (1 + q) (by omega), hTstep q hq hq3,
          Nat.factorization_mul hq.ne_zero (hTnz (1 + q) (by omega)), Finsupp.add_apply]
        have hq2 : q ≠ 2 := by omega
        have hqfac : q.factorization 2 = 0 := by
          rw [hq.factorization, Finsupp.single_apply, if_neg hq2]
        rw [hqfac, zero_add]
      have hfdom : ∀ n, n ≤ f n := dominates f hf2 hfstep
      have hres := hfx f hf2 hfdom (fun q hq hq3 => (hfstep q hq hq3).le)
      rwa [hf x hx.ne', hf c hc.pos.ne'] at hres
    · intro r hr hr2
      obtain ⟨g, hg⟩ := valuation_test T hTnz r
      have hg2 : g 2 = 1 := by
        rw [hg 2 (by decide), hT2, Nat.prime_two.factorization, Finsupp.single_apply,
          if_neg hr2.symm, pow_zero]
      have hgpos : ∀ n, 0 < n → 0 < g n := fun n hn => by rw [hg n hn.ne']; positivity
      have hgstep : ∀ q, Nat.Prime q → 3 ≤ q → g q ≤ (if q = r then 2 else 1) * g (1 + q) := by
        intro q hq hq3
        rw [hg q hq.ne_zero, hg (1 + q) (by omega), hTstep q hq hq3,
          Nat.factorization_mul hq.ne_zero (hTnz (1 + q) (by omega)), Finsupp.add_apply, pow_add]
        by_cases hqr : q = r
        · subst hqr
          simp [hq.factorization_self]
        · rw [if_neg hqr, one_mul, hq.factorization, Finsupp.single_apply, if_neg hqr,
            pow_zero, one_mul]
      have hres := hgx r g hg2 hgpos hgstep
      rw [hg x hx.ne', hg c hc.pos.ne', ← pow_succ'] at hres
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [Nat.add_comm] using hres)
  have hstruct : ∀ (p x : ℕ), 0 < x → ¬ x.Prime → 2 ≤ x → T c < p →
      (∀ q : ℕ, q.Prime → q ∣ x → 2 * p + 1 ≤ q) →
      (∀ r, Nat.Prime r → r ≠ 2 → (T x).factorization r ≤ 1 + (T c).factorization r) →
      Squarefree x ∧ Nat.Coprime x (T c) ∧ 2 ≤ x.primeFactors.card ∧
        (∀ r, Nat.Prime r → r ≠ 2 →
          (x.primeFactors.filter fun q => r ∣ q + 1).card ≤ 1 + (T c).factorization r) ∧
        (x.primeFactors.filter fun q => q % 3 = 2 ∨ q % 8 = 3).card ≤ 1 + (T c).factorization 3 := by
    intro p x hx_pos hx_comp hx2 hp_big hq_ge hbodd
    have hq_not_Tc : ∀ q : ℕ, q.Prime → q ∣ x → ¬ q ∣ T c := by
      intro q hq hqx hqTc
      have hle : q ≤ T c := Nat.le_of_dvd (Nat.pos_of_ne_zero (hTnz c hc.pos.ne')) hqTc
      have hge := hq_ge q hq hqx
      omega
    have hcop : Nat.Coprime x (T c) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hg
      let q := (Nat.gcd x (T c)).minFac
      have hqp : q.Prime := Nat.minFac_prime hg
      exact hq_not_Tc q hqp ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
        ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _))
    have hsqf : Squarefree x := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hq2
      have hqx : q ∣ x := (dvd_mul_left q q).trans hq2
      have hq2_ne : q ≠ 2 := by have := hq_ge q hq hqx; omega
      have hq_fac0 : (T c).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hq_not_Tc q hq hqx)
      have hq2_Tx : q ^ 2 ∣ T x := (sq q ▸ hq2).trans (input_dvd T hT2 hTstep x hx_pos.ne')
      have hfac_ge2 : 2 ≤ (T x).factorization q :=
        (hq.pow_dvd_iff_le_factorization (hTnz x hx_pos.ne')).mp hq2_Tx
      have hfac_le1 := hbodd q hq hq2_ne
      omega
    have hcard_ge2 : 2 ≤ x.primeFactors.card := by
      have hprod_eq : ∏ q ∈ x.primeFactors, q = x := Nat.prod_primeFactors_of_squarefree hsqf
      by_contra! hlt
      have hle1 : x.primeFactors.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero] at h0
        rw [h0, Finset.prod_empty] at hprod_eq
        omega
      · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
        rw [hq_eq, Finset.prod_singleton] at hprod_eq
        have hqp : q.Prime := (Nat.mem_primeFactors.mp (hq_eq ▸ Finset.mem_singleton_self q)).1
        exact hx_comp (hprod_eq ▸ hqp)
    have hprod_eq : ∏ q ∈ x.primeFactors, q = x := Nat.prod_primeFactors_of_squarefree hsqf
    have hshift_r : ∀ r, Nat.Prime r → r ≠ 2 →
        (x.primeFactors.filter fun q => r ∣ q + 1).card ≤ 1 + (T c).factorization r := by
      intro r hr hr2
      have hle_fac : (x.primeFactors.filter fun q => r ∣ q + 1).card ≤ (T x).factorization r := by
        calc (x.primeFactors.filter fun q => r ∣ q + 1).card
            = ∑ _q ∈ x.primeFactors.filter (fun q => r ∣ q + 1), 1 := by simp
          _ ≤ ∑ q ∈ x.primeFactors.filter (fun q => r ∣ q + 1), (T q).factorization r := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqmem := (Finset.mem_filter.mp hq).1
              have hrd := (Finset.mem_filter.mp hq).2
              have hqp := (Nat.mem_primeFactors.mp hqmem).1
              have hqx := (Nat.mem_primeFactors.mp hqmem).2.1
              have hq3 : 3 ≤ q := by have := hq_ge q hqp hqx; omega
              have hrT : r ∣ T (1 + q) :=
                (by simpa [Nat.add_comm] using hrd : r ∣ 1 + q).trans
                  (input_dvd T hT2 hTstep (1 + q) (by omega))
              have hrTq : r ∣ T q := by
                rw [hTstep q hqp hq3]
                exact dvd_mul_of_dvd_right hrT q
              exact (hr.dvd_iff_one_le_factorization (hTnz q hqp.ne_zero)).mp hrTq
          _ ≤ ∑ q ∈ x.primeFactors, (T q).factorization r :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
          _ = (T (∏ q ∈ x.primeFactors, q)).factorization r :=
              (T_fac_prod hTnz r x.primeFactors id
                (fun q hq => (Nat.mem_primeFactors.mp hq).1.ne_zero)).symm
          _ = (T x).factorization r := by rw [hprod_eq]
      exact hle_fac.trans (hbodd r hr hr2)
    have hshift_3 : (x.primeFactors.filter fun q => q % 3 = 2 ∨ q % 8 = 3).card ≤
        1 + (T c).factorization 3 := by
      have hle_fac : (x.primeFactors.filter fun q => q % 3 = 2 ∨ q % 8 = 3).card ≤
          (T x).factorization 3 := by
        calc (x.primeFactors.filter fun q => q % 3 = 2 ∨ q % 8 = 3).card
            = ∑ _q ∈ x.primeFactors.filter (fun q => q % 3 = 2 ∨ q % 8 = 3), 1 := by simp
          _ ≤ ∑ q ∈ x.primeFactors.filter (fun q => q % 3 = 2 ∨ q % 8 = 3), (T q).factorization 3 := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqmem := (Finset.mem_filter.mp hq).1
              have hcond := (Finset.mem_filter.mp hq).2
              have hqp := (Nat.mem_primeFactors.mp hqmem).1
              have hqx := (Nat.mem_primeFactors.mp hqmem).2.1
              have hq2 : q ≠ 2 := by have := hq_ge q hqp hqx; omega
              rcases hcond with h32 | h83
              · exact T_fac3_of_prime_mod_three_eq_two hT2 hTstep hTnz hqp hq2 h32
              · exact T_fac3_of_prime_mod_eight_eq_three hT2 hTstep hTnz hqp h83
          _ ≤ ∑ q ∈ x.primeFactors, (T q).factorization 3 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
          _ = (T (∏ q ∈ x.primeFactors, q)).factorization 3 :=
              (T_fac_prod hTnz 3 x.primeFactors id
                (fun q hq => (Nat.mem_primeFactors.mp hq).1.ne_zero)).symm
          _ = (T x).factorization 3 := by rw [hprod_eq]
      exact hle_fac.trans (hbodd 3 Nat.prime_three (by decide))
    exact ⟨hsqf, hcop, hcard_ge2, hshift_r, hshift_3⟩
  rcases Nat.lt_or_ge k 2 with hk_small | hk_ge2
  · interval_cases k
    · refine ((Set.finite_Iic (max (T c) 5)).union (h0 T hT2 hTstep c hc hpow)).subset ?_
      rintro p ⟨hp, hp_odd, _, hx_comp, hx_sq, hq_laws, hfx, hgx⟩
      by_cases hsmall : p ≤ max (T c) 5
      · exact Or.inl hsmall
      right
      have hp_big : T c < p := by omega
      have hp5 : 5 ≤ p := by omega
      set x := (2 ^ (2 ^ 0 * p) + 1) / (2 ^ (2 ^ 0 : ℕ) + 1)
      have hx_eq : x = (2 ^ p + 1) / 3 := by simp [x]
      have hx2 : 2 ≤ x := by nlinarith
      obtain ⟨hb2, hbodd⟩ := hbudget x (by omega) hfx hgx
      obtain ⟨hsqf, hcop, hcard2, hsr, hs3⟩ :=
        hstruct p x (by omega) hx_comp hx2 hp_big (fun q hq hd => (hq_laws q hq hd).2.1) hbodd
      have h3p : 3 ∣ 2 ^ p + 1 := by
        simpa only [one_pow] using hp_odd.nat_add_dvd_pow_add_pow 2 1
      have hx_mul3 : 3 * x = 2 ^ p + 1 := by rw [hx_eq]; exact Nat.mul_div_cancel' h3p
      have h8p : 8 ∣ 2 ^ p := (by decide : 8 = 2 ^ 3) ▸ pow_dvd_pow 2 (by omega)
      have hx8 : x % 8 = 3 := by omega
      have hall8 : ∀ q : ℕ, q.Prime → q ∣ x → q % 8 = 1 ∨ q % 8 = 3 := fun q hq hd =>
        prime_dvd_two_pow_odd_add_one_mod_eight hp_odd hq
          (hd.trans ⟨3, by rw [mul_comm, hx_mul3]⟩)
      obtain ⟨q₀, hq₀p, hq₀x, hq₀8⟩ := exists_prime_mod_eight_eq_three hall8 hx8
      have hq₀_mem : q₀ ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hq₀p, hq₀x, by omega⟩
      have hq_info : ∀ q ∈ x.primeFactors, 2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
        intro q hq
        obtain ⟨hqp, hqx, _⟩ := Nat.mem_primeFactors.mp hq
        exact ⟨(hq_laws q hqp hqx).1, hall8 q hqp hqx⟩
      rw [hx_eq] at hsqf hcop hcard2 hx8 hq₀_mem hq_info hsr hs3 hb2 hbodd
      exact ⟨hp, hp_odd, hp5, hsqf, hcop, hcard2, hx8, ⟨q₀, hq₀_mem, hq₀8⟩,
        hq_info, hsr, hs3, hb2, hbodd⟩
    · refine ((Set.finite_Iic (max (T c) 7)).union (h1 T hT2 hTstep c hc hpow)).subset ?_
      rintro p ⟨hp, hp_odd, _, hx_comp, hx_sq, hq_laws, hfx, hgx⟩
      by_cases hsmall : p ≤ max (T c) 7
      · exact Or.inl hsmall
      right
      have hp_big : T c < p := by omega
      have hp7 : 7 ≤ p := by omega
      set x := (2 ^ (2 ^ 1 * p) + 1) / (2 ^ (2 ^ 1 : ℕ) + 1)
      have hx_eq : x = (2 ^ (2 * p) + 1) / 5 := by simp [x]
      have hx2 : 2 ≤ x := by nlinarith
      obtain ⟨hb2, hbodd⟩ := hbudget x (by omega) hfx hgx
      obtain ⟨hsqf, hcop, hcard2, hsr, _⟩ :=
        hstruct p x (by omega) hx_comp hx2 hp_big (fun q hq hd => (hq_laws q hq hd).2.1) hbodd
      have hq_info : ∀ q ∈ x.primeFactors, 2 * p ∣ q - 1 ∧ q % 4 = 1 := by
        intro q hq
        obtain ⟨hqp, hqx, _⟩ := Nat.mem_primeFactors.mp hq
        exact ⟨(hq_laws q hqp hqx).1, (hq_laws q hqp hqx).2.2.2.1 (by decide)⟩
      rw [hx_eq] at hsqf hcop hcard2 hq_info hsr hb2 hbodd
      exact ⟨hp, hp_odd, hp7, hsqf, hcop, hcard2, sophie_germain_coprime_split hp_odd hp7,
        hq_info, hsr, hb2, hbodd⟩
  · refine ((Set.finite_Iic (T c)).union (hge2 T hT2 hTstep c hc hpow k hk_ge2)).subset ?_
    rintro p ⟨hp, hp_odd, hnotB, hx_comp, hx_sq, hq_laws, hfx, hgx⟩
    by_cases hsmall : p ≤ T c
    · exact Or.inl hsmall
    right
    have hp_big : T c < p := by omega
    set x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
    have hx2 : 2 ≤ x := by nlinarith
    obtain ⟨hb2, hbodd⟩ := hbudget x (by omega) hfx hgx
    obtain ⟨hsqf, hcop, hcard2, hsr, _⟩ :=
      hstruct p x (by omega) hx_comp hx2 hp_big (fun q hq hd => (hq_laws q hq hd).2.1) hbodd
    have hq_info : ∀ q ∈ x.primeFactors, 2 * p ∣ q - 1 ∧ q % 8 = 1 := by
      intro q hq
      obtain ⟨hqp, hqx, _⟩ := Nat.mem_primeFactors.mp hq
      exact ⟨(hq_laws q hqp hqx).1, (hq_laws q hqp hqx).2.2.2.2 hk_ge2⟩
    exact ⟨hp, hp_odd, hnotB, hsqf, hcop, hcard2, hq_info, hsr, hb2, hbodd⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2_H2_R1
