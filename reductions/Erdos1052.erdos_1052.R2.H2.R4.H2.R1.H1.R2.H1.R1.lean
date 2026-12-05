import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2
import Mathlib

/-!
Structural reduction of prime cyclotomic quotients
x_p = (2^(2^k * p) + 1) / (2^(2^k) + 1) in Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H1.R2.H1:

1. Construct the canonical shift-tree forest T : Nat ->* Nat (T 2 = 2, T q = q * T (1 + q))
   and extract both the 2-adic expansion budget and the odd-prime multiplicity budget
   v_r(T x_p) <= 1 + v_r(T c) from the abstract test functions f and g.
2. Eliminate k = 1 unconditionally via Sophie Germain's identity:
   4^p + 1 = (2^p - 2^((p+1)/2) + 1) * (2^p + 2^((p+1)/2) + 1),
   forcing (4^p + 1) / 5 to be composite for every odd p >= 5.
3. For k = 0 (Wagstaff primes x_p = (2^p + 1) / 3, H1), prove x_p + 1 = 4 * ((2^(p-2) + 1) / 3)
   and establish the 3-adic valuation lower bound on T((2^m + 1) / 3) for odd m, transferring
   v_3(T x_p) <= 1 + v_3(T c) to uniform bounds on omega(p - 2) and v_q(p - 2) for q != 1 mod 3.
4. For k >= 2 (generalized Wagstaff primes, H2), prove the universal slide identity
   x_p + (2^(2^k) - 1) = 2^(2^(k+1)) * x_{p-2} and the universal top-stem divisibility
   obstructions for p = 2 mod 3: 7 | 1 + (x_p - 1)/4 for even k >= 2 and
   13 | 1 + (x_p - 1)/128 for odd k >= 3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2_H1_R1

/-- Case k = 0 (Wagstaff primes x_p = (2^p + 1) / 3) equipped with the canonical
shift-tree forest T and the unconditional 3-adic bounds on p - 2. -/
def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ q, Nat.Prime q → 3 ≤ q → T q = q * T (1 + q)) →
    ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
      {p : ℕ | p.Prime ∧ Odd p ∧ 5 ≤ p ∧
        let x := (2 ^ p + 1) / 3
        x.Prime ∧ 2 * p ∣ x - 1 ∧
        2 ^ (T x).factorization 2 ≤ 2 * 2 ^ (T c).factorization 2 * x ∧
        (∀ r, Nat.Prime r → r ≠ 2 → (T x).factorization r ≤ 1 + (T c).factorization r) ∧
        (p - 2).primeFactors.card ≤ 1 + (T c).factorization 3 ∧
        (∀ q, Nat.Prime q → q % 3 ≠ 1 → (p - 2).factorization q ≤ 1 + (T c).factorization 3)}.Finite

/-- Case k >= 2 (generalized Wagstaff primes x_p = (2^(2^k * p) + 1) / (2^(2^k) + 1))
equipped with the canonical forest T, the universal slide identity, and the mod-7 / mod-13
top-stem obstructions for p = 2 mod 3. -/
def H2 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ q, Nat.Prime q → 3 ≤ q → T q = q * T (1 + q)) →
    ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
      ∀ k : ℕ, 2 ≤ k →
        {p : ℕ | p.Prime ∧ Odd p ∧ ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1 ∧
          let B := 2 ^ (2 ^ k : ℕ)
          let x := (2 ^ ((2 ^ k) * p) + 1) / (B + 1)
          x.Prime ∧ 2 * p ∣ x - 1 ∧ x % 8 = 1 ∧
          x + (B - 1) = B ^ 2 * ((2 ^ ((2 ^ k) * (p - 2)) + 1) / (B + 1)) ∧
          (Even k → p % 3 = 2 → 7 ∣ 1 + (x - 1) / 4) ∧
          (Odd k → p % 3 = 2 → 13 ∣ 1 + (x - 1) / 128) ∧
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
  have hw (p : ℕ) : w p = step p (fun q _ => w q) :=
    WellFounded.fix_eq _ _ _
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

private theorem T_fac3_dvd {T : ℕ →* ℕ} (hnz : ∀ n, n ≠ 0 → T n ≠ 0)
    {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    (T a).factorization 3 ≤ (T b).factorization 3 := by
  obtain ⟨c, rfl⟩ := hab
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [map_mul, Nat.factorization_mul (hnz a ha) (hnz c hc), Finsupp.add_apply]
  exact Nat.le_add_right _ _

private theorem T_fac3_prod {T : ℕ →* ℕ} (hnz : ∀ n, n ≠ 0 → T n ≠ 0)
    (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ S, f x ≠ 0) :
    (T (∏ x ∈ S, f x)).factorization 3 = ∑ x ∈ S, (T (f x)).factorization 3 := by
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
    (T_fac3_dvd hnz hodd.pos.ne' hqm)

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
    T_fac3_dvd hnz (by omega) hu_dvd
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

private theorem three_dvd_two_pow_odd_add_one {m : ℕ} (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow 2 1

private theorem two_pow_odd_add_one_dvd {a b : ℕ} (hb : Odd b) (hab : a ∣ b) :
    2 ^ a + 1 ∣ 2 ^ b + 1 := by
  obtain ⟨t, rfl⟩ := hab
  have ht : Odd t := hb.of_dvd_nat (dvd_mul_left t a)
  rw [pow_mul]
  simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2 ^ a) 1

private theorem odd_quot_mod_three {m p : ℕ} (hm : Odd m) (hp : Odd p) :
    ((2 ^ (m * p) + 1) / (2 ^ m + 1)) % 3 = p % 3 := by
  let M : ℕ := 2 ^ m
  have hdvd : M + 1 ∣ M ^ p + 1 := by
    simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow M 1
  let Q : ℕ := (M ^ p + 1) / (M + 1)
  have hQ_mul : (M + 1) * Q = M ^ p + 1 := Nat.mul_div_cancel' hdvd
  have hgeo : ∀ n : ℕ, ((M : ℤ) + 1) * ∑ j ∈ Finset.range n, (-(M : ℤ)) ^ j =
      1 - (-(M : ℤ)) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeo_p := hgeo p
  rw [hp.neg_pow] at hgeo_p
  have hQ_int : (Q : ℤ) = ∑ j ∈ Finset.range p, (-(M : ℤ)) ^ j := by
    have hmul_z : ((M : ℤ) + 1) * (Q : ℤ) = ((M : ℤ) + 1) * ∑ j ∈ Finset.range p, (-(M : ℤ)) ^ j := by
      rw [hgeo_p]
      have hz : ((M + 1) * Q : ℤ) = (M ^ p + 1 : ℤ) := by exact_mod_cast hQ_mul
      linarith
    have hne : ((M : ℤ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne hmul_z
  have hcast : ((Q : ℤ) : ZMod 3) = ((∑ j ∈ Finset.range p, (-(M : ℤ)) ^ j : ℤ) : ZMod 3) :=
    congrArg Int.cast hQ_int
  push_cast at hcast
  have hM3 : (M : ZMod 3) = -1 := by
    dsimp only [M]
    push_cast
    rw [show (2 : ZMod 3) = -1 by decide, hm.neg_one_pow]
  have hnegM : (-(M : ZMod 3)) = 1 := by rw [hM3]; ring
  simp only [hnegM, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcast
  have hmod : Q ≡ p [MOD 3] := (ZMod.natCast_eq_natCast_iff Q p 3).mp hcast
  change Q % 3 = p % 3 at hmod
  simpa only [Q, M, ← pow_mul] using hmod

private theorem T_fac3_prime_pow_quot {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    (hnz : ∀ n, n ≠ 0 → T n ≠ 0)
    {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (if p % 3 = 1 then 1 else e) ≤ (T ((2 ^ (p ^ e) + 1) / 3)).factorization 3 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  by_cases hmod1 : p % 3 = 1
  · simp only [if_pos hmod1]
    have hdvd_p : 2 ^ p + 1 ∣ 2 ^ (p ^ e) + 1 :=
      two_pow_odd_add_one_dvd (hp_odd.pow) (dvd_pow_self p (by omega))
    have h3p : 3 ∣ 2 ^ p + 1 := three_dvd_two_pow_odd_add_one hp_odd
    have h3pe : 3 ∣ 2 ^ (p ^ e) + 1 := three_dvd_two_pow_odd_add_one (hp_odd.pow)
    let Q := (2 ^ p + 1) / 3
    have hQ_mul : 3 * Q = 2 ^ p + 1 := Nat.mul_div_cancel' h3p
    have hQ_dvd : Q ∣ (2 ^ (p ^ e) + 1) / 3 := by
      obtain ⟨c, hc⟩ := hdvd_p
      refine ⟨c, ?_⟩
      have hmul : 3 * ((2 ^ (p ^ e) + 1) / 3) = 3 * (Q * c) := by
        rw [Nat.mul_div_cancel' h3pe, hc, ← hQ_mul, mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
    have h8 : 8 ∣ 2 ^ p := by
      have : 2 ^ 3 ∣ 2 ^ p := pow_dvd_pow 2 (by have := hp.two_le; omega)
      simpa using this
    have hQ8 : Q % 8 = 3 := by omega
    have hall : ∀ q : ℕ, q.Prime → q ∣ Q → q % 8 = 1 ∨ q % 8 = 3 := fun q hq hqQ =>
      prime_dvd_two_pow_odd_add_one_mod_eight hp_odd hq
        (hqQ.trans ⟨3, by rw [mul_comm, hQ_mul]⟩)
    obtain ⟨q, hq, hqQ, hq8⟩ := exists_prime_mod_eight_eq_three hall hQ8
    have hRne0 : (2 ^ (p ^ e) + 1) / 3 ≠ 0 := by
      have hmul := Nat.mul_div_cancel' h3pe
      have hpos : 0 < 2 ^ (p ^ e) + 1 := by positivity
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    exact (T_fac3_of_prime_mod_eight_eq_three h2 hstep hnz hq hq8).trans
      (T_fac3_dvd hnz hRne0 (hqQ.trans hQ_dvd))
  · simp only [if_neg hmod1]
    clear he
    induction e with
    | zero => simp
    | succ e ih =>
      have h3e : 3 ∣ 2 ^ (p ^ e) + 1 := three_dvd_two_pow_odd_add_one (hp_odd.pow)
      have h3e1 : 3 ∣ 2 ^ (p ^ (e + 1)) + 1 := three_dvd_two_pow_odd_add_one (hp_odd.pow)
      have hstep_dvd : 2 ^ (p ^ e) + 1 ∣ 2 ^ (p ^ (e + 1)) + 1 :=
        two_pow_odd_add_one_dvd (hp_odd.pow) (pow_dvd_pow p (Nat.le_succ e))
      set R := (2 ^ (p ^ e) + 1) / 3
      set Q := (2 ^ (p ^ (e + 1)) + 1) / (2 ^ (p ^ e) + 1)
      have hsplit : (2 ^ (p ^ (e + 1)) + 1) / 3 = R * Q := by
        have hmul : 3 * ((2 ^ (p ^ (e + 1)) + 1) / 3) = 3 * (R * Q) := by
          rw [Nat.mul_div_cancel' h3e1, ← mul_assoc, Nat.mul_div_cancel' h3e,
            Nat.mul_div_cancel' hstep_dvd]
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
      have hR0 : R ≠ 0 := by
        have hmul : 3 * R = 2 ^ (p ^ e) + 1 := Nat.mul_div_cancel' h3e
        have hpos : 0 < 2 ^ (p ^ e) + 1 := by positivity
        intro h0
        rw [h0, mul_zero] at hmul
        omega
      have hQ0 : Q ≠ 0 := by
        have hmul : (2 ^ (p ^ e) + 1) * Q = 2 ^ (p ^ (e + 1)) + 1 := Nat.mul_div_cancel' hstep_dvd
        have hpos : 0 < 2 ^ (p ^ (e + 1)) + 1 := by positivity
        intro h0
        rw [h0, mul_zero] at hmul
        omega
      have hQ_odd : Odd Q := by
        have hmul := Nat.mul_div_cancel' hstep_dvd
        have hpow_even : Even (2 ^ (p ^ (e + 1))) :=
          even_iff_two_dvd.mpr (dvd_pow_self 2 (pow_ne_zero _ hp.ne_zero))
        have hodd_rhs : Odd (2 ^ (p ^ (e + 1)) + 1) := hpow_even.add_odd (by decide)
        exact hodd_rhs.of_dvd_nat ⟨2 ^ (p ^ e) + 1, by rw [mul_comm, hmul]⟩
      have hQ_mod : Q % 3 = p % 3 := by
        simpa only [Q, pow_succ] using odd_quot_mod_three (hp_odd.pow (n := e)) hp_odd
      have hQ_fac3 : 1 ≤ (T Q).factorization 3 := by
        by_cases hp3 : p = 3
        · have h3Q : 3 ∣ Q := Nat.dvd_of_mod_eq_zero (by rw [hQ_mod, hp3])
          exact (T_fac3_three h2 hstep hnz).trans (T_fac3_dvd hnz hQ0 h3Q)
        · have hpmod2 : p % 3 = 2 := by
            have hnd : ¬ 3 ∣ p := fun hd =>
              hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
            omega
          exact T_fac3_of_odd_mod_three_eq_two h2 hstep hnz hQ_odd (hQ_mod.trans hpmod2)
      rw [hsplit, map_mul, Nat.factorization_mul (hnz R hR0) (hnz Q hQ0), Finsupp.add_apply]
      omega

private theorem not_three_dvd_quot_of_ne_three {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ 3 ∣ (2 ^ (p ^ e) + 1) / 3 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h3d : 3 ∣ 2 ^ (p ^ e) + 1 := three_dvd_two_pow_odd_add_one (hp_odd.pow)
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have hnd2 : ¬ 2 ∣ p := hp_odd.not_two_dvd_nat
    have hnd3 : ¬ 3 ∣ p := fun hd =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
    omega
  have hpe6 : (p ^ e) % 6 = 1 ∨ (p ^ e) % 6 = 5 := by
    clear h3d
    induction e with
    | zero => left; simp
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rcases hp6 with h' | h' <;> simp [h, h']
  let q := (p ^ e) / 6
  let r := (p ^ e) % 6
  have hdm : 6 * q + r = p ^ e := Nat.div_add_mod (p ^ e) 6
  have h26 : 2 ^ 6 ≡ 1 [MOD 9] := by decide
  have hpow : 2 ^ (p ^ e) ≡ 2 ^ r [MOD 9] := by
    rw [← hdm, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (h26.pow q).mul_right (2 ^ r)
  have hnot9 : ¬ 9 ∣ 2 ^ (p ^ e) + 1 := by
    intro h9
    have hrem : (2 ^ (p ^ e) + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
    change 2 ^ (p ^ e) % 9 = 2 ^ r % 9 at hpow
    rcases hpe6 with hr | hr
    · have : 2 ^ r % 9 = 2 := by dsimp [r]; rw [hr]; decide
      omega
    · have : 2 ^ r % 9 = 5 := by dsimp [r]; rw [hr]; decide
      omega
  intro hd
  apply hnot9
  have hmul : 3 * ((2 ^ (p ^ e) + 1) / 3) = 2 ^ (p ^ e) + 1 := Nat.mul_div_cancel' h3d
  rw [← hmul]
  exact Nat.mul_dvd_mul_left 3 hd

private theorem gcd_sub_left_aux {a b : ℕ} (h : b ≤ a) : Nat.gcd a b = Nat.gcd (a - b) b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right a b)
    exact (Nat.dvd_add_left (Nat.gcd_dvd_right a b)).mp
      (by rw [Nat.sub_add_cancel h]; exact Nat.gcd_dvd_left a b)
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (a - b) b)
    have hadd := dvd_add (Nat.gcd_dvd_left (a - b) b) (Nat.gcd_dvd_right (a - b) b)
    rwa [Nat.sub_add_cancel h] at hadd

private theorem prime_dvd_two_pow_sub_one_gcd {p a b : ℕ} (hp : p.Prime)
    (ha : p ∣ 2 ^ a - 1) (hb : p ∣ 2 ^ b - 1) : p ∣ 2 ^ (Nat.gcd a b) - 1 := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    rcases eq_or_ne b 0 with rfl | hb0
    · simpa using ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
      omega
    have hcop2 : ∀ m, Nat.Coprime p (2 ^ m) := fun m =>
      ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right m
    rcases le_or_gt b a with hba | hab
    · have hsplit : 2 ^ a - 1 = 2 ^ b * (2 ^ (a - b) - 1) + (2 ^ b - 1) := by
        have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
        have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
        have h3 : 1 ≤ 2 ^ (a - b) := Nat.one_le_pow (a - b) 2 (by decide)
        have hpow : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hba]
        zify [h1, h2, h3] at hpow ⊢
        linarith
      have hmul : p ∣ 2 ^ b * (2 ^ (a - b) - 1) := by
        rw [hsplit] at ha
        exact (Nat.dvd_add_left hb).mp ha
      have hsub : p ∣ 2 ^ (a - b) - 1 := (hcop2 b).dvd_of_dvd_mul_left hmul
      rw [gcd_sub_left_aux hba]
      exact ih (a - b + b) (by omega) hsub hb rfl
    · have hsplit : 2 ^ b - 1 = 2 ^ a * (2 ^ (b - a) - 1) + (2 ^ a - 1) := by
        have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
        have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
        have h3 : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow (b - a) 2 (by decide)
        have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
        zify [h1, h2, h3] at hpow ⊢
        linarith
      have hmul : p ∣ 2 ^ a * (2 ^ (b - a) - 1) := by
        rw [hsplit] at hb
        exact (Nat.dvd_add_left ha).mp hb
      have hsub : p ∣ 2 ^ (b - a) - 1 := (hcop2 a).dvd_of_dvd_mul_left hmul
      rw [Nat.gcd_comm a b, gcd_sub_left_aux hab.le, Nat.gcd_comm]
      exact ih (a + (b - a)) (by omega) ha hsub rfl

private theorem coprime_prime_pow_quot {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hne : p ≠ q) :
    Nat.Coprime ((2 ^ (p ^ e) + 1) / 3) ((2 ^ (q ^ d) + 1) / 3) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  let r := (Nat.gcd ((2 ^ (p ^ e) + 1) / 3) ((2 ^ (q ^ d) + 1) / 3)).minFac
  have hrp : r.Prime := Nat.minFac_prime hg
  have hr_dvd_p : r ∣ (2 ^ (p ^ e) + 1) / 3 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hr_dvd_q : r ∣ (2 ^ (q ^ d) + 1) / 3 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hr3 : r ≠ 3 := by
    intro hr3_eq
    by_cases hp3 : p = 3
    · exact not_three_dvd_quot_of_ne_three hq hq2 (by omega) (hr3_eq ▸ hr_dvd_q)
    · exact not_three_dvd_quot_of_ne_three hp hp2 hp3 (hr3_eq ▸ hr_dvd_p)
  have h3p : 3 ∣ 2 ^ (p ^ e) + 1 := three_dvd_two_pow_odd_add_one ((hp.odd_of_ne_two hp2).pow)
  have h3q : 3 ∣ 2 ^ (q ^ d) + 1 := three_dvd_two_pow_odd_add_one ((hq.odd_of_ne_two hq2).pow)
  have hd_add_p : r ∣ 2 ^ (p ^ e) + 1 :=
    hr_dvd_p.trans ⟨3, by rw [mul_comm, Nat.mul_div_cancel' h3p]⟩
  have hd_add_q : r ∣ 2 ^ (q ^ d) + 1 :=
    hr_dvd_q.trans ⟨3, by rw [mul_comm, Nat.mul_div_cancel' h3q]⟩
  have hsq_sub : ∀ m, 2 ^ m + 1 ∣ 2 ^ (2 * m) - 1 := fun m => by
    refine ⟨2 ^ m - 1, ?_⟩
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by decide)
    have hpow : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    zify [h1, h2] at hpow ⊢
    linear_combination hpow
  have hd_p : r ∣ 2 ^ (2 * p ^ e) - 1 := hd_add_p.trans (hsq_sub (p ^ e))
  have hd_q : r ∣ 2 ^ (2 * q ^ d) - 1 := hd_add_q.trans (hsq_sub (q ^ d))
  have hgcd_r := prime_dvd_two_pow_sub_one_gcd hrp hd_p hd_q
  have hcop_pq : Nat.Coprime (p ^ e) (q ^ d) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow e d
  have hgcd_exp : Nat.gcd (2 * p ^ e) (2 * q ^ d) = 2 := by
    rw [Nat.gcd_mul_left, hcop_pq.gcd_eq_one, mul_one]
  rw [hgcd_exp] at hgcd_r
  have heq3 : r = 3 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp (by simpa using hgcd_r)
  exact hr3 heq3

private theorem prod_dvd_of_pairwise_coprime {S : Finset ℕ} {f : ℕ → ℕ} {N : ℕ}
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ a ∈ S, f a ∣ N) :
    (∏ a ∈ S, f a) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hsub : (S : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)) :=
      hcop.mono (by simp)
    have hprod_dvd : (∏ x ∈ S, f x) ∣ N :=
      ih hsub (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have ha_cop : Nat.Coprime (f a) (∏ x ∈ S, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S)) hprod_dvd

/-- 3-adic valuation lower bound on T((2^n + 1) / 3) for every odd n. -/
theorem T_fac3_quot_lower_bound {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    (hnz : ∀ n, n ≠ 0 → T n ≠ 0) {n : ℕ} (hn : Odd n) :
    (∑ p ∈ n.primeFactors, if p % 3 = 1 then 1 else n.factorization p) ≤
      (T ((2 ^ n + 1) / 3)).factorization 3 := by
  classical
  set S := n.primeFactors
  let f : ℕ → ℕ := fun p => (2 ^ (p ^ n.factorization p) + 1) / 3
  have h3n : 3 ∣ 2 ^ n + 1 := three_dvd_two_pow_odd_add_one hn
  have hQ_ne0 : (2 ^ n + 1) / 3 ≠ 0 := by
    have hmul := Nat.mul_div_cancel' h3n
    have hpos : 0 < 2 ^ n + 1 := by positivity
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  have hp_props : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hn.not_two_dvd_nat hpd
    exact ⟨hpp, hp2, (hpp.dvd_iff_one_le_factorization hn0).mp hpd⟩
  have hf_dvd : ∀ p ∈ S, f p ∣ (2 ^ n + 1) / 3 := by
    intro p hp
    obtain ⟨hpp, hp2, _⟩ := hp_props p hp
    have h3d : 3 ∣ 2 ^ (p ^ n.factorization p) + 1 :=
      three_dvd_two_pow_odd_add_one ((hpp.odd_of_ne_two hp2).pow)
    have h3mul : 3 * f p = 2 ^ (p ^ n.factorization p) + 1 := Nat.mul_div_cancel' h3d
    obtain ⟨c, hc⟩ := two_pow_odd_add_one_dvd hn (Nat.ordProj_dvd n p)
    refine ⟨c, ?_⟩
    have hmul : 3 * ((2 ^ n + 1) / 3) = 3 * (f p * c) := by
      rw [Nat.mul_div_cancel' h3n, hc, ← h3mul, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
  have hf_cop : (S : Set ℕ).Pairwise (fun p q => Nat.Coprime (f p) (f q)) := by
    intro p hp q hq hne
    obtain ⟨hpp, hp2, _⟩ := hp_props p hp
    obtain ⟨hqp, hq2, _⟩ := hp_props q hq
    exact coprime_prime_pow_quot hpp hqp hp2 hq2 hne
  have hf_ne0 : ∀ p ∈ S, f p ≠ 0 := by
    intro p hp
    obtain ⟨hpp, hp2, _⟩ := hp_props p hp
    have h3d : 3 ∣ 2 ^ (p ^ n.factorization p) + 1 :=
      three_dvd_two_pow_odd_add_one ((hpp.odd_of_ne_two hp2).pow)
    have hmul := Nat.mul_div_cancel' h3d
    have hpos : 0 < 2 ^ (p ^ n.factorization p) + 1 := by positivity
    intro h0
    dsimp [f] at h0
    rw [h0, mul_zero] at hmul
    omega
  have hprod_dvd : (∏ p ∈ S, f p) ∣ (2 ^ n + 1) / 3 :=
    prod_dvd_of_pairwise_coprime hf_cop hf_dvd
  have hle_T := T_fac3_dvd hnz hQ_ne0 hprod_dvd
  rw [T_fac3_prod hnz S f hf_ne0] at hle_T
  have hsum_ge : (∑ p ∈ S, if p % 3 = 1 then 1 else n.factorization p) ≤
      ∑ p ∈ S, (T (f p)).factorization 3 := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpp, hp2, hge1⟩ := hp_props p hp
    exact T_fac3_prime_pow_quot h2 hstep hnz hpp hp2 hge1
  exact hsum_ge.trans hle_T

/-- Sophie Germain elimination of k = 1: (4^p + 1) / 5 is composite for every odd p >= 5. -/
theorem sophie_germain_composite {p : ℕ} (hp_odd : Odd p) (hp5 : 5 ≤ p) :
    ¬ ((2 ^ (2 * p) + 1) / 5).Prime := by
  obtain ⟨m, rfl⟩ := hp_odd
  have hm2 : 2 ≤ m := by omega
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
  have ha_gt5 : 5 < a := by
    have h1 : 2 ^ (m + 1) * 4 ≤ 2 ^ (2 * m + 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 8 ≤ 2 ^ (m + 1) := by
      calc (8 : ℕ) = 2 ^ 3 := by decide
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [a]
    omega
  have hb_gt5 : 5 < b := by
    have hsub : 2 ^ (2 * m + 1) - 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := Nat.sub_le _ _
    dsimp only [a, b] at ha_gt5 ⊢
    omega
  have h5_dvd : 5 ∣ 2 ^ (2 * (2 * m + 1)) + 1 := by
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 4 1
  have h5_ab : 5 ∣ a * b := hab ▸ h5_dvd
  have h5_prime : Nat.Prime 5 := by decide
  intro hx_prime
  rcases h5_prime.dvd_mul.mp h5_ab with h5a | h5b
  · have hmul : (a / 5) * b = (2 ^ (2 * (2 * m + 1)) + 1) / 5 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
      rw [Nat.mul_div_cancel' h5_dvd, ← mul_assoc, Nat.mul_div_cancel' h5a, hab]
    have ha5_gt1 : 1 < a / 5 := by
      have := Nat.mul_div_cancel' h5a
      omega
    have hunit := (hx_prime.eq_one_or_self_of_dvd (a / 5) ⟨b, hmul.symm⟩)
    rcases hunit with h1 | hself
    · omega
    · rw [← hmul] at hself
      have : (a / 5) * 1 < (a / 5) * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  · have hmul : a * (b / 5) = (2 ^ (2 * (2 * m + 1)) + 1) / 5 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
      rw [Nat.mul_div_cancel' h5_dvd, ← mul_left_comm, Nat.mul_div_cancel' h5b, hab]
    have hb5_gt1 : 1 < b / 5 := by
      have := Nat.mul_div_cancel' h5b
      omega
    have hunit := (hx_prime.eq_one_or_self_of_dvd a ⟨b / 5, hmul.symm⟩)
    rcases hunit with h1 | hself
    · omega
    · rw [← hmul] at hself
      have : a * 1 < a * (b / 5) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega

/-- Universal slide identity for x_p = (B^p + 1) / (B + 1) with B = 2^(2^k). -/
theorem universal_quotient_slide {k p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    let B := 2 ^ (2 ^ k : ℕ)
    (2 ^ ((2 ^ k) * p) + 1) / (B + 1) + (B - 1) =
      B ^ 2 * ((2 ^ ((2 ^ k) * (p - 2)) + 1) / (B + 1)) := by
  dsimp only
  set B := 2 ^ (2 ^ k : ℕ)
  have hB1 : 1 ≤ B := Nat.one_le_pow _ 2 (by decide)
  have hp2_odd : Odd (p - 2) := by
    obtain ⟨j, hj⟩ := hp_odd
    exact ⟨j - 1, by omega⟩
  have hdvd_p : B + 1 ∣ 2 ^ ((2 ^ k) * p) + 1 := by
    rw [pow_mul]
    simpa only [one_pow] using hp_odd.nat_add_dvd_pow_add_pow B 1
  have hdvd_p2 : B + 1 ∣ 2 ^ ((2 ^ k) * (p - 2)) + 1 := by
    rw [pow_mul]
    simpa only [one_pow] using hp2_odd.nat_add_dvd_pow_add_pow B 1
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < B + 1)
  rw [mul_add, Nat.mul_div_cancel' hdvd_p, ← mul_left_comm, Nat.mul_div_cancel' hdvd_p2]
  have hpow : 2 ^ ((2 ^ k) * p) = B ^ 2 * 2 ^ ((2 ^ k) * (p - 2)) := by
    dsimp only [B]
    rw [← pow_mul, ← pow_add]
    congr 1
    have : p = (p - 2) + 2 := by omega
    conv_lhs => rw [this]
    ring
  have hBsq : (B + 1) * (B - 1) + 1 = B ^ 2 := by
    zify [hB1]
    ring
  rw [hpow]
  have : B ^ 2 * (2 ^ ((2 ^ k) * (p - 2)) + 1) =
      B ^ 2 * 2 ^ ((2 ^ k) * (p - 2)) + B ^ 2 := by ring
  rw [this, ← hBsq]
  omega

/-- Universal mod-7 top-stem obstruction: for even k >= 2 and p = 2 mod 3, 7 | 1 + (x_p - 1)/4. -/
theorem even_k_mod_seven_stem {k p : ℕ} (hk2 : 2 ≤ k) (hkeven : Even k)
    (hp_odd : Odd p) (hp3 : 3 ≤ p) (hpmod : p % 3 = 2) :
    7 ∣ 1 + ((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1) - 1) / 4 := by
  set B := 2 ^ (2 ^ k : ℕ)
  set x := (2 ^ ((2 ^ k) * p) + 1) / (B + 1)
  have h4B : 4 ∣ B := by
    have : 2 ≤ 2 ^ k := by
      calc (2 : ℕ) = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide : 4 = 2 ^ 2) ▸ pow_dvd_pow 2 this
  have hslide := universal_quotient_slide (k := k) hp_odd hp3
  have h4x : 4 ∣ x - 1 := by
    have hB2 : 4 ∣ B ^ 2 := h4B.trans (dvd_pow_self B (by decide))
    have h1 : 1 ≤ x := by
      have hpos : 0 < B := by positivity
      have : B + 1 ≤ 2 ^ ((2 ^ k) * p) + 1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega))) 1
      exact Nat.div_pos this (by omega)
    have hB1 : 1 ≤ B := Nat.one_le_pow _ 2 (by decide)
    have hsub : x - 1 + B = B ^ 2 * ((2 ^ ((2 ^ k) * (p - 2)) + 1) / (B + 1)) := by
      have hslide' : x + (B - 1) = B ^ 2 * ((2 ^ ((2 ^ k) * (p - 2)) + 1) / (B + 1)) := hslide
      omega
    have hsum_dvd : 4 ∣ (x - 1) + B := by
      rw [hsub]
      exact dvd_mul_of_dvd_left hB2 _
    exact (Nat.dvd_add_left h4B).mp hsum_dvd
  have h4q : 4 * (1 + (x - 1) / 4) = x + 3 := by
    have h1 : 1 ≤ x := by
      have : B + 1 ≤ 2 ^ ((2 ^ k) * p) + 1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega))) 1
      exact Nat.div_pos this (by positivity)
    have hm := Nat.mul_div_cancel' h4x
    omega
  have h2k_mod3 : (2 ^ k) % 3 = 1 := by
    obtain ⟨m, rfl⟩ := hkeven
    rw [← two_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    have h4m : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    exact h4m m
  have hB_mod7 : B % 7 = 2 := by
    dsimp only [B]
    have hdm := Nat.div_add_mod (2 ^ k) 3
    rw [h2k_mod3] at hdm
    have h23 : 2 ^ 3 ≡ 1 [MOD 7] := by decide
    have hmod : 2 ^ (2 ^ k) ≡ 2 ^ 1 [MOD 7] := by
      rw [← hdm, pow_add, pow_mul]
      simpa only [one_pow, one_mul] using (h23.pow ((2 ^ k) / 3)).mul_right (2 ^ 1)
    exact hmod
  have hBp_mod7 : B ^ p % 7 = 4 := by
    have h1 : B ^ p ≡ 2 ^ p [MOD 7] := Nat.ModEq.pow p hB_mod7
    have hdm := Nat.div_add_mod p 3
    rw [hpmod] at hdm
    have h23 : 2 ^ 3 ≡ 1 [MOD 7] := by decide
    have h2 : 2 ^ p ≡ 2 ^ 2 [MOD 7] := by
      rw [← hdm, pow_add, pow_mul]
      simpa only [one_pow, one_mul] using (h23.pow (p / 3)).mul_right (2 ^ 2)
    exact h1.trans h2
  have hdvd_p : B + 1 ∣ 2 ^ ((2 ^ k) * p) + 1 := by
    rw [pow_mul]
    simpa only [one_pow] using hp_odd.nat_add_dvd_pow_add_pow B 1
  have hmul : (B + 1) * x = B ^ p + 1 := by
    have hm := Nat.mul_div_cancel' hdvd_p
    simpa only [x, B, pow_mul] using hm
  have hx_mod7 : x % 7 = 4 := by
    have hmod := congrArg (· % 7) hmul
    rw [Nat.mul_mod, Nat.add_mod B 1, Nat.add_mod (B ^ p) 1, hB_mod7, hBp_mod7] at hmod
    norm_num at hmod
    have := Nat.mod_lt x (by decide : 0 < 7)
    omega
  have h7_mul : 7 ∣ 4 * (1 + (x - 1) / 4) := by
    rw [h4q]
    omega
  exact (by decide : Nat.Coprime 7 4).dvd_of_dvd_mul_left h7_mul

/-- Universal mod-13 top-stem obstruction: for odd k >= 3 and p = 2 mod 3, 13 | 1 + (x_p - 1)/128. -/
theorem odd_k_mod_thirteen_stem {k p : ℕ} (hk3 : 3 ≤ k) (hkodd : Odd k)
    (hp_odd : Odd p) (hp3 : 3 ≤ p) (hpmod : p % 3 = 2) :
    13 ∣ 1 + ((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1) - 1) / 128 := by
  set B := 2 ^ (2 ^ k : ℕ)
  set x := (2 ^ ((2 ^ k) * p) + 1) / (B + 1)
  have h128B : 128 ∣ B := by
    have : 7 ≤ 2 ^ k := by
      calc (7 : ℕ) ≤ 2 ^ 3 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk3
    exact (by decide : 128 = 2 ^ 7) ▸ pow_dvd_pow 2 this
  have hslide := universal_quotient_slide (k := k) hp_odd hp3
  have h128x : 128 ∣ x - 1 := by
    have hB2 : 128 ∣ B ^ 2 := h128B.trans (dvd_pow_self B (by decide))
    have h1 : 1 ≤ x := by
      have : B + 1 ≤ 2 ^ ((2 ^ k) * p) + 1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega))) 1
      exact Nat.div_pos this (by positivity)
    have hB1 : 1 ≤ B := Nat.one_le_pow _ 2 (by decide)
    have hsub : x - 1 + B = B ^ 2 * ((2 ^ ((2 ^ k) * (p - 2)) + 1) / (B + 1)) := by
      have hslide' : x + (B - 1) = B ^ 2 * ((2 ^ ((2 ^ k) * (p - 2)) + 1) / (B + 1)) := hslide
      omega
    have hsum_dvd : 128 ∣ (x - 1) + B := by
      rw [hsub]
      exact dvd_mul_of_dvd_left hB2 _
    exact (Nat.dvd_add_left h128B).mp hsum_dvd
  have h128q : 128 * (1 + (x - 1) / 128) = x + 127 := by
    have h1 : 1 ≤ x := by
      have : B + 1 ≤ 2 ^ ((2 ^ k) * p) + 1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega))) 1
      exact Nat.div_pos this (by positivity)
    have hm := Nat.mul_div_cancel' h128x
    omega
  have h2k_mod12 : (2 ^ k) % 12 = 8 := by
    obtain ⟨m, rfl⟩ := hkodd
    have hsplit : 2 * m + 1 = 3 + 2 * (m - 1) := by omega
    rw [hsplit, pow_add, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
    have h84 : ∀ d : ℕ, (8 * 4 ^ d) % 12 = 8 := by
      intro d
      induction d with
      | zero => decide
      | succ t ih => rw [pow_succ, ← mul_assoc, Nat.mul_mod, ih]
    exact h84 (m - 1)
  have hB_mod13 : B % 13 = 9 := by
    dsimp only [B]
    have hdm := Nat.div_add_mod (2 ^ k) 12
    rw [h2k_mod12] at hdm
    have h212 : 2 ^ 12 ≡ 1 [MOD 13] := by decide
    have hmod : 2 ^ (2 ^ k) ≡ 2 ^ 8 [MOD 13] := by
      rw [← hdm, pow_add, pow_mul]
      simpa only [one_pow, one_mul] using (h212.pow ((2 ^ k) / 12)).mul_right (2 ^ 8)
    exact hmod
  have hBp_mod13 : B ^ p % 13 = 3 := by
    have h1 : B ^ p ≡ 9 ^ p [MOD 13] := Nat.ModEq.pow p hB_mod13
    have hdm := Nat.div_add_mod p 3
    rw [hpmod] at hdm
    have h93 : 9 ^ 3 ≡ 1 [MOD 13] := by decide
    have h2 : 9 ^ p ≡ 9 ^ 2 [MOD 13] := by
      rw [← hdm, pow_add, pow_mul]
      simpa only [one_pow, one_mul] using (h93.pow (p / 3)).mul_right (9 ^ 2)
    exact h1.trans h2
  have hdvd_p : B + 1 ∣ 2 ^ ((2 ^ k) * p) + 1 := by
    rw [pow_mul]
    simpa only [one_pow] using hp_odd.nat_add_dvd_pow_add_pow B 1
  have hmul : (B + 1) * x = B ^ p + 1 := by
    have hm := Nat.mul_div_cancel' hdvd_p
    simpa only [x, B, pow_mul] using hm
  have hx_mod13 : x % 13 = 3 := by
    have hmod := congrArg (· % 13) hmul
    rw [Nat.mul_mod, Nat.add_mod B 1, Nat.add_mod (B ^ p) 1, hB_mod13, hBp_mod13] at hmod
    norm_num at hmod
    have := Nat.mod_lt x (by decide : 0 < 13)
    omega
  have h13_mul : 13 ∣ 128 * (1 + (x - 1) / 128) := by
    rw [h128q]
    omega
  exact (by decide : Nat.Coprime 13 128).dvd_of_dvd_mul_left h13_mul

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2.H1 := by
  intro h0 hge2 c hc hpow k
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
  rcases Nat.lt_or_ge k 2 with hk_small | hk_ge2
  · interval_cases k
    · apply (h0 T hT2 hTstep c hc hpow).subset
      rintro p ⟨hp, hp_odd, hnot3, hx_pr, h2p, _, _, _, hfx, hgx⟩
      have hp_ne3 : p ≠ 3 := by
        rintro rfl
        exact hnot3 (by decide)
      have hp5 : 5 ≤ p := by
        obtain ⟨j, hj⟩ := hp_odd
        have := hp.two_le
        omega
      set x := (2 ^ (2 ^ 0 * p) + 1) / (2 ^ (2 ^ 0 : ℕ) + 1)
      have hx_eq : x = (2 ^ p + 1) / 3 := by simp [x]
      have hx_pos : 0 < x := hx_pr.pos
      obtain ⟨hb2, hbodd⟩ := hbudget x hx_pos hfx hgx
      have h3p : 3 ∣ 2 ^ p + 1 := three_dvd_two_pow_odd_add_one hp_odd
      have hpm2_odd : Odd (p - 2) := by obtain ⟨j, hj⟩ := hp_odd; exact ⟨j - 1, by omega⟩
      have h3pm2 : 3 ∣ 2 ^ (p - 2) + 1 := three_dvd_two_pow_odd_add_one hpm2_odd
      have hxp1 : 1 + x = 4 * ((2 ^ (p - 2) + 1) / 3) := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        rw [mul_add, hx_eq, Nat.mul_div_cancel' h3p, ← mul_left_comm, Nat.mul_div_cancel' h3pm2]
        have hpow : 2 ^ p = 4 * 2 ^ (p - 2) := by
          conv_lhs => rw [show p = (p - 2) + 2 by omega]
          rw [pow_add]
          ring
        rw [hpow]
        ring
      have hx3 : 3 ≤ x := by
        have h3mul : 3 * x = 2 ^ p + 1 := by rw [hx_eq]; exact Nat.mul_div_cancel' h3p
        have : 32 ≤ 2 ^ p := (by decide : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_right (by decide) hp5
        omega
      have hfac3_le : (T ((2 ^ (p - 2) + 1) / 3)).factorization 3 ≤ (T x).factorization 3 := by
        have hdvd_xp1 : (2 ^ (p - 2) + 1) / 3 ∣ 1 + x := ⟨4, by rw [mul_comm, hxp1]⟩
        have h1 := T_fac3_dvd hTnz (by omega) hdvd_xp1
        have h2le : (T (1 + x)).factorization 3 ≤ (T x).factorization 3 := by
          rw [hTstep x hx_pr hx3, Nat.factorization_mul hx_pr.ne_zero (hTnz (1 + x) (by omega)),
            Finsupp.add_apply]
          exact Nat.le_add_left _ _
        exact h1.trans h2le
      have hsum_le : (∑ q ∈ (p - 2).primeFactors, if q % 3 = 1 then 1 else (p - 2).factorization q) ≤
          1 + (T c).factorization 3 :=
        (T_fac3_quot_lower_bound hT2 hTstep hTnz hpm2_odd).trans
          (hfac3_le.trans (hbodd 3 Nat.prime_three (by decide)))
      have hcard_le : (p - 2).primeFactors.card ≤ 1 + (T c).factorization 3 := by
        calc (p - 2).primeFactors.card = ∑ _q ∈ (p - 2).primeFactors, 1 := by simp
          _ ≤ ∑ q ∈ (p - 2).primeFactors, if q % 3 = 1 then 1 else (p - 2).factorization q := by
            refine Finset.sum_le_sum fun q hq => ?_
            split_ifs
            · exact le_rfl
            · obtain ⟨hqp, hqd, hm0⟩ := Nat.mem_primeFactors.mp hq
              exact (hqp.dvd_iff_one_le_factorization hm0).mp hqd
          _ ≤ 1 + (T c).factorization 3 := hsum_le
      have hvp_le : ∀ q, Nat.Prime q → q % 3 ≠ 1 → (p - 2).factorization q ≤ 1 + (T c).factorization 3 := by
        intro q hq hq3
        by_cases hqd : q ∣ p - 2
        · have hq_mem : q ∈ (p - 2).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
          have hsingle := Finset.single_le_sum
            (f := fun r => if r % 3 = 1 then 1 else (p - 2).factorization r)
            (fun _ _ => Nat.zero_le _) hq_mem
          simp only [if_neg hq3] at hsingle
          exact hsingle.trans hsum_le
        · simp [Nat.factorization_eq_zero_of_not_dvd hqd]
      rw [hx_eq] at hx_pr h2p hb2 hbodd
      exact ⟨hp, hp_odd, hp5, hx_pr, h2p, hb2, hbodd, hcard_le, hvp_le⟩
    · apply (Set.finite_Iic 3).subset
      rintro p ⟨hp, hp_odd, _, hx_pr, _, _, _, _, _, _⟩
      change p ≤ 3
      by_contra! hp_gt3
      have hp5 : 5 ≤ p := by obtain ⟨j, hj⟩ := hp_odd; omega
      have hcomp := sophie_germain_composite hp_odd hp5
      exact hcomp (by simpa only [pow_one, show 2 ^ 2 + 1 = 5 by decide] using hx_pr)
  · apply (hge2 T hT2 hTstep c hc hpow k hk_ge2).subset
    rintro p ⟨hp, hp_odd, hnotB, hx_pr, h2p, _, _, hm8, hfx, hgx⟩
    have hp3 : 3 ≤ p := by obtain ⟨j, hj⟩ := hp_odd; have := hp.two_le; omega
    obtain ⟨hb2, hbodd⟩ := hbudget _ hx_pr.pos hfx hgx
    refine ⟨hp, hp_odd, hnotB, hx_pr, h2p, hm8 hk_ge2,
      universal_quotient_slide hp_odd hp3,
      fun heven hmod => even_k_mod_seven_stem hk_ge2 heven hp_odd hp3 hmod,
      fun hodd hmod => odd_k_mod_thirteen_stem (by obtain ⟨m, hm⟩ := hodd; omega) hodd hp_odd hp3 hmod,
      hb2, hbodd⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2_H1_R1
