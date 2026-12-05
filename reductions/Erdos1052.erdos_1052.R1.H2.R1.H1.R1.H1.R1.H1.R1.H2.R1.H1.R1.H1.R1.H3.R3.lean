import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3
-- Credit: @fullorgasm
-- Formalizes the mod-8 quadratic supplement and cyclotomic divisor charging bound (building on @MacChan1203 note #265951):
-- proves unconditionally that the exponent A = (sum_T v2(x+1)) + k + 7 has at most two distinct prime factors (1 <= omega(A) <= 2),
-- splitting H3 into the prime-power exponent case (omega(A) = 1) and the two-prime exponent case (omega(A) = 2).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3

-- H1: Prime-power exponent regime (omega(A) = 1).
def H1 : Prop := ∃ B : ℕ, ∀ p k e C, ((p = 5 ∧ k = 1 ∧ e = 3 ∧ C = 405) ∨
    (p = 11 ∧ k = 2 ∧ e = 3 ∧ C = 891) ∨ (p = 17 ∧ k = 1 ∧ e = 2 ∧ C = 459)) →
  ∀ T : Finset ℕ, (∀ x ∈ T, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) → p ∉ T →
  Odd ((∑ x ∈ T, (x + 1).factorization 2) + k + 7) →
  ((∑ x ∈ T, (x + 1).factorization 2) + k + 7).factorization 3 = 0 →
  (∑ x ∈ T, (x + 1).factorization 3) = e →
  (2 ^ ((∑ x ∈ T, (x + 1).factorization 2) + k + 7) + 1) * (∏ x ∈ T, (x + 1)) =
    2 ^ (∑ x ∈ T, (x + 1).factorization 2) * C * (∏ x ∈ T, x) →
  ((∑ x ∈ T, (x + 1).factorization 2) + k + 7).primeFactors.card = 1 →
  (∑ x ∈ T, (x + 1).factorization 2) + k + 7 ≤ B

-- H2: Two-prime-factor exponent regime (omega(A) = 2).
def H2 : Prop := ∃ B : ℕ, ∀ p k e C, ((p = 5 ∧ k = 1 ∧ e = 3 ∧ C = 405) ∨
    (p = 11 ∧ k = 2 ∧ e = 3 ∧ C = 891) ∨ (p = 17 ∧ k = 1 ∧ e = 2 ∧ C = 459)) →
  ∀ T : Finset ℕ, (∀ x ∈ T, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) → p ∉ T →
  Odd ((∑ x ∈ T, (x + 1).factorization 2) + k + 7) →
  ((∑ x ∈ T, (x + 1).factorization 2) + k + 7).factorization 3 = 0 →
  (∑ x ∈ T, (x + 1).factorization 3) = e →
  (2 ^ ((∑ x ∈ T, (x + 1).factorization 2) + k + 7) + 1) * (∏ x ∈ T, (x + 1)) =
    2 ^ (∑ x ∈ T, (x + 1).factorization 2) * C * (∏ x ∈ T, x) →
  ((∑ x ∈ T, (x + 1).factorization 2) + k + 7).primeFactors.card = 2 →
  (∑ x ∈ T, (x + 1).factorization 2) + k + 7 ≤ B

lemma val_eq {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hlo : p ^ k ∣ n) (hhi : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have lo := (hp.pow_dvd_iff_le_factorization hn).mp hlo
  have hi : ¬ k + 1 ≤ n.factorization p := fun h => hhi ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

lemma coprime_of_mul_dvd_sqfree {a b D : ℕ}
    (hsq : ∀ r : ℕ, r.Prime → ¬ r * r ∣ D) (hdvd : a * b ∣ D) : Nat.Coprime a b := by
  by_contra h
  obtain ⟨r, hr, hra, hrb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hsq r hr ((mul_dvd_mul hra hrb).trans hdvd)

lemma odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (hdvd : a ∣ b) : Odd a := by
  obtain ⟨c, rfl⟩ := hdvd
  by_contra he
  rw [Nat.not_odd_iff_even] at he
  obtain ⟨k, rfl⟩ := he
  obtain ⟨m, hm⟩ := hb
  have hmul : (k + k) * c = 2 * (k * c) := by ring
  omega

lemma three_dvd_two_pow_add_one_of_odd {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  suffices h : (2 ^ (2 * k + 1) + 1) % 3 = 0 from Nat.dvd_of_mod_eq_zero h
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    omega

lemma two_pow_add_one_mod8_of_ge3 {a : ℕ} (ha : 3 ≤ a) : (2 ^ a + 1) % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
  rw [pow_add]
  omega

lemma two_pow_add_one_dvd_of_odd_mul {u q : ℕ} (hq : Odd q) :
    2 ^ u + 1 ∣ 2 ^ (u * q) + 1 := by
  obtain ⟨k, rfl⟩ := hq
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction k with
  | zero =>
    rw [Nat.mul_zero, zero_add, mul_one]
  | succ k ih =>
    have hexp : u * (2 * (k + 1) + 1) = u * (2 * k + 1) + (u + u) := by ring
    rw [hexp, pow_add, pow_add]
    have hid : (2 : ℤ) ^ (u * (2 * k + 1)) * ((2 : ℤ) ^ u * (2 : ℤ) ^ u) + 1 =
        (2 : ℤ) ^ u * (2 : ℤ) ^ u * ((2 : ℤ) ^ (u * (2 * k + 1)) + 1) -
        ((2 : ℤ) ^ u + 1) * ((2 : ℤ) ^ u - 1) := by ring
    rw [hid]
    exact dvd_sub (ih.mul_left _) (dvd_mul_right _ _)

lemma two_pow_add_one_dvd_of_dvd_odd {u A : ℕ} (hodd : Odd A) (hdvd : u ∣ A) :
    2 ^ u + 1 ∣ 2 ^ A + 1 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : Odd q := odd_of_dvd_odd hodd ⟨u, mul_comm u q⟩
  exact two_pow_add_one_dvd_of_odd_mul hq

lemma pow_sub_one_dvd_pow_sub_one {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    x - 1 ∣ x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : 1 ≤ x ^ n := Nat.one_le_pow n x hx
    obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, (Nat.sub_add_cancel hx).symm⟩
    obtain ⟨b, hb⟩ : ∃ b, x ^ n = b + 1 := ⟨x ^ n - 1, (Nat.sub_add_cancel hxn).symm⟩
    have hstep : x ^ (n + 1) - 1 = x * (x ^ n - 1) + (x - 1) := by
      have hm : x ^ (n + 1) = x * b + a + 1 := by rw [pow_succ, hb, ha]; ring
      have hb' : x ^ n - 1 = b := by omega
      have ha' : x - 1 = a := by omega
      rw [hm, hb', ha']
      omega
    rw [hstep]
    exact dvd_add (ih.mul_left x) (dvd_refl _)

lemma two_pow_two_mul_sub_one (x : ℕ) :
    2 ^ (2 * x) - 1 = (2 ^ x + 1) * (2 ^ x - 1) := by
  have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by decide)
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ x = t + 1 := ⟨2 ^ x - 1, (Nat.sub_add_cancel hpos).symm⟩
  have hsq : 2 ^ (2 * x) = (2 ^ x + 1) * t + 1 := by
    rw [two_mul, pow_add, ht]
    ring
  have ht' : t = 2 ^ x - 1 := by omega
  rw [hsq, ht']
  omega

lemma gcd_two_pow_add_one_dvd {a b : ℕ} :
    Nat.gcd (2 ^ a + 1) (2 ^ b + 1) ∣ 2 ^ (Nat.gcd (2 * a) (2 * b)) - 1 := by
  have hdvd_sub : ∀ x : ℕ, 2 ^ x + 1 ∣ 2 ^ (2 * x) - 1 := fun x =>
    ⟨2 ^ x - 1, two_pow_two_mul_sub_one x⟩
  rw [← Nat.pow_sub_one_gcd_pow_sub_one 2 (2 * a) (2 * b)]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (hdvd_sub a))
    ((Nat.gcd_dvd_right _ _).trans (hdvd_sub b))

lemma gcd_two_pow_add_one_dvd_three {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (2 ^ a + 1) (2 ^ b + 1) ∣ 3 := by
  have h := gcd_two_pow_add_one_dvd (a := a) (b := b)
  rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at h
  exact h

lemma exists_prime_dvd_mod3_eq_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ q, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    have hqp : m.minFac.Prime := Nat.minFac_prime hm1
    have hqd : m.minFac ∣ m := Nat.minFac_dvd m
    have hq2 : 2 ≤ m.minFac := hqp.two_le
    have hmod3 : m.minFac % 3 = 0 ∨ m.minFac % 3 = 1 ∨ m.minFac % 3 = 2 := by omega
    rcases hmod3 with h0 | h1 | h2
    · exfalso
      have h3m : 3 ∣ m := (Nat.dvd_of_mod_eq_zero h0).trans hqd
      omega
    · rcases hqd with ⟨k, hk⟩
      have hk_mod : k % 3 = 2 := by
        have hmul := Nat.mul_mod m.minFac k 3
        rw [← hk, hm, h1] at hmul
        omega
      have hk_pos : 0 < k := by omega
      have hk_lt : k < m := by nlinarith
      obtain ⟨r, hrp, hrk, hr2⟩ := ih k hk_lt hk_mod
      exact ⟨r, hrp, hrk.trans ⟨m.minFac, by rw [mul_comm]; exact hk⟩, hr2⟩
    · exact ⟨m.minFac, hqp, hqd, h2⟩

lemma exists_prime_dvd_mod8_eq_three :
    ∀ X : ℕ, X % 8 = 3 → (∀ r, r.Prime → r ∣ X → r % 8 = 1 ∨ r % 8 = 3) →
      ∃ r, r.Prime ∧ r ∣ X ∧ r % 8 = 3 := by
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    intro hX hall
    have hX1 : X ≠ 1 := by omega
    have hqp : X.minFac.Prime := Nat.minFac_prime hX1
    have hqd : X.minFac ∣ X := Nat.minFac_dvd X
    have hq2 : 2 ≤ X.minFac := hqp.two_le
    rcases hall X.minFac hqp hqd with h1 | h3
    · rcases hqd with ⟨k, hk⟩
      have hk_mod : k % 8 = 3 := by
        have hmul := Nat.mul_mod X.minFac k 8
        rw [← hk, hX, h1] at hmul
        omega
      have hk_pos : 0 < k := by omega
      have hk_lt : k < X := by nlinarith
      obtain ⟨r, hrp, hrk, hr3⟩ := ih k hk_lt hk_mod
        (fun r hr hrd => hall r hr (hrd.trans ⟨X.minFac, by rw [mul_comm]; exact hk⟩))
      exact ⟨r, hrp, hrk.trans ⟨X.minFac, by rw [mul_comm]; exact hk⟩, hr3⟩
    · exact ⟨X.minFac, hqp, hqd, h3⟩

lemma prime_dvd_two_pow_add_one_mod8 {A r : ℕ} (hodd : Odd A) (hr : r.Prime)
    (hdvd : r ∣ 2 ^ A + 1) : r % 8 = 1 ∨ r % 8 = 3 := by
  obtain ⟨k, rfl⟩ := hodd
  have hr2 : r ≠ 2 := by
    intro h
    subst h
    have hd0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [pow_succ] at hd0
    omega
  have : Fact r.Prime := ⟨hr⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hr2).mp
  obtain ⟨c, hc⟩ := hdvd
  have hz : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod r) = 0 := by
    rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  push_cast at hz
  have hexp : k + 1 + (k + 1) = (2 * k + 1) + 1 := by omega
  have hmul : (2 : ZMod r) ^ (k + 1) * (2 : ZMod r) ^ (k + 1) = 2 * (2 : ZMod r) ^ (2 * k + 1) := by
    rw [← pow_add, hexp, pow_succ]
    ring
  have hpow : (2 : ZMod r) ^ (2 * k + 1) = -1 := eq_neg_of_add_eq_zero_left hz
  refine ⟨(2 : ZMod r) ^ (k + 1), ?_⟩
  rw [hmul, hpow]
  ring

lemma ledger_sqfree_and_mod8_cap {Q : Finset ℕ} {A w : ℕ}
    (hQ : ∀ x ∈ Q, x.Prime ∧ x ≠ 2 ∧ x ≠ 3)
    (hodd : Odd A)
    (hw3 : ∑ x ∈ Q, (x + 1).factorization 3 = 4)
    (hE : (2 ^ A + 1) * (∏ x ∈ Q, (x + 1)) = 2 ^ w * 243 * (∏ x ∈ Q, x)) :
    (∀ r : ℕ, r.Prime → ¬ r * r ∣ 2 ^ A + 1) ∧
    ((2 ^ A + 1).primeFactors.filter (fun r => r % 8 = 3)).card ≤ 5 := by
  classical
  set D := 2 ^ A + 1
  have hD0 : D ≠ 0 := by positivity
  have hmemQ : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 →
      r ∣ D * (∏ x ∈ Q, (x + 1)) → r ∈ Q := by
    intro r hr hr2 hr3 hdvd
    rw [hE] at hdvd
    rcases hr.dvd_mul.mp hdvd with h23 | hprod
    · rcases hr.dvd_mul.mp h23 with h2 | h243
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)) hr2
      · have h35 : r ∣ 3 ^ 5 := by norm_num; exact h243
        exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h35)) hr3
    · obtain ⟨x, hxQ, hrx⟩ := (Prime.dvd_finsetProd_iff hr.prime (g := fun x => x)).mp hprod
      have heq := (Nat.prime_dvd_prime_iff_eq hr (hQ x hxQ).1).mp hrx
      exact heq ▸ hxQ
  have hnosq_lhs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 →
      ¬ r * r ∣ D * (∏ x ∈ Q, (x + 1)) := by
    intro r hr hr2 hr3 hrr
    have hrQ : r ∈ Q := hmemQ r hr hr2 hr3 ((dvd_mul_left r r).trans hrr)
    rw [hE, ← Finset.mul_prod_erase Q (fun x => x) hrQ] at hrr
    have hrr' : r * r ∣ r * (2 ^ w * 243 * ∏ x ∈ Q.erase r, x) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hrr
    have hrd : r ∣ 2 ^ w * 243 * ∏ x ∈ Q.erase r, x :=
      Nat.dvd_of_mul_dvd_mul_left hr.pos hrr'
    rcases hr.dvd_mul.mp hrd with h23 | hrem
    · rcases hr.dvd_mul.mp h23 with h2 | h243
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2))
      · have h35 : r ∣ 3 ^ 5 := by norm_num; exact h243
        exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h35))
    · obtain ⟨x, hx, hrx⟩ := (Prime.dvd_finsetProd_iff hr.prime (g := fun x => x)).mp hrem
      have hxp := (hQ x (Finset.mem_of_mem_erase hx)).1
      exact Finset.ne_of_mem_erase hx ((Nat.prime_dvd_prime_iff_eq hr hxp).mp hrx).symm
  have h34_dvd : 3 ^ 4 ∣ ∏ x ∈ Q, (x + 1) := by
    have hprod_pow : (∏ x ∈ Q, 3 ^ ((x + 1).factorization 3)) ∣ ∏ x ∈ Q, (x + 1) :=
      Finset.prod_dvd_prod_of_dvd (fun x => 3 ^ ((x + 1).factorization 3)) (fun x => x + 1)
        (fun x _ => Nat.ordProj_dvd (x + 1) 3)
    rwa [Finset.prod_pow_eq_pow_sum, hw3] at hprod_pow
  have hno9 : ¬ 3 * 3 ∣ D := by
    intro h9
    have h36 : (3 * 3) * 3 ^ 4 ∣ D * (∏ x ∈ Q, (x + 1)) := mul_dvd_mul h9 h34_dvd
    rw [hE] at h36
    have h243 : 243 * 3 ∣ 243 * (2 ^ w * ∏ x ∈ Q, x) := by
      simpa [show (3 * 3) * 3 ^ 4 = 243 * 3 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h36
    have h3_rhs : 3 ∣ 2 ^ w * ∏ x ∈ Q, x := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 243) h243
    rcases Nat.prime_three.dvd_mul.mp h3_rhs with h2 | hprod
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h2)
    · obtain ⟨x, hxQ, h3x⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime (g := fun x => x)).mp hprod
      exact (hQ x hxQ).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ x hxQ).1).mp h3x).symm
  have hsqD : ∀ r : ℕ, r.Prime → ¬ r * r ∣ D := by
    intro r hr hrr
    by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨k, hk⟩ := hodd
      have hd2 : D % 2 = 1 := by dsimp [D]; rw [hk, pow_succ]; omega
      have hd0 := Nat.mod_eq_zero_of_dvd hrr
      omega
    · by_cases hr3 : r = 3
      · subst hr3; exact hno9 hrr
      · exact hnosq_lhs r hr hr2 hr3 (hrr.mul_right _)
  let E := Q.filter (fun q => 3 ∣ q + 1)
  have hE_card : E.card ≤ 4 := by
    have hle : ∑ q ∈ E, 1 ≤ ∑ q ∈ E, (q + 1).factorization 3 := by
      refine Finset.sum_le_sum fun q hq => ?_
      have h3d : 3 ∣ q + 1 := (Finset.mem_filter.mp hq).2
      exact (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp (by simpa using h3d)
    have hsub : ∑ q ∈ E, (q + 1).factorization 3 ≤ ∑ x ∈ Q, (x + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ Q)
    have hcard : E.card = ∑ q ∈ E, 1 := by simp
    omega
  let R3 := D.primeFactors.filter (fun r => r % 8 = 3 ∧ r ≠ 3)
  have hr_prop : ∀ r ∈ R3, r.Prime ∧ r ∣ D ∧ r ∈ Q ∧ r % 8 = 3 ∧ r ≠ 2 ∧ r ≠ 3 := by
    intro r hr
    obtain ⟨hrpf, hr8, hr3⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hrpf
    have hr2 : r ≠ 2 := by omega
    have hrQ : r ∈ Q := hmemQ r hrp hr2 hr3 (hrd.mul_right _)
    exact ⟨hrp, hrd, hrQ, hr8, hr2, hr3⟩
  have hex_supplier : ∀ r ∈ R3, ¬ 3 ∣ r + 1 → ∃ q ∈ E, q ∣ r + 1 := by
    intro r hr hnot3
    obtain ⟨hrp, _, hrQ, hr8, _, hr3⟩ := hr_prop r hr
    have hr_mod3 : r % 3 = 1 := by
      have : ¬ 3 ∣ r := fun h3r => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp h3r).symm
      omega
    let m := (r + 1) / 4
    have hm4 : 4 * m = r + 1 := by omega
    have hm_odd : m % 2 = 1 := by omega
    have hm_mod3 : m % 3 = 2 := by omega
    obtain ⟨q, hqp, hqm, hq_mod3⟩ := exists_prime_dvd_mod3_eq_two m hm_mod3
    have hq2 : q ≠ 2 := by
      intro h; subst h; have := Nat.mod_eq_zero_of_dvd hqm; omega
    have hq3 : q ≠ 3 := by omega
    have hqr1 : q ∣ r + 1 := hqm.trans ⟨4, by linarith⟩
    have hq_lhs : q ∣ D * (∏ x ∈ Q, (x + 1)) :=
      (hqr1.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hrQ)).mul_left D
    have hqQ : q ∈ Q := hmemQ q hqp hq2 hq3 hq_lhs
    have h3q1 : 3 ∣ q + 1 := by omega
    exact ⟨q, Finset.mem_filter.mpr ⟨hqQ, h3q1⟩, hqr1⟩
  let phi : ℕ → ℕ := fun r =>
    if 3 ∣ r + 1 then r
    else if h : ∃ q ∈ E, q ∣ r + 1 then h.choose else 0
  have hmaps : ∀ r ∈ R3, phi r ∈ E := by
    intro r hr
    dsimp only [phi]
    split_ifs with h3 hex
    · exact Finset.mem_filter.mpr ⟨(hr_prop r hr).2.2.1, h3⟩
    · exact hex.choose_spec.1
    · exact absurd (hex_supplier r hr h3) hex
  have hinj : ∀ r₁ ∈ R3, ∀ r₂ ∈ R3, phi r₁ = phi r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    have p₁ := hr_prop r₁ hr₁
    have p₂ := hr_prop r₂ hr₂
    by_cases c₁ : 3 ∣ r₁ + 1 <;> by_cases c₂ : 3 ∣ r₂ + 1
    · simp only [phi, c₁, c₂, ↓reduceIte] at heq
      exact heq
    · exfalso
      have hex₂ := hex_supplier r₂ hr₂ c₂
      have hphi₁ : phi r₁ = r₁ := by simp [phi, c₁]
      have hphi₂ : phi r₂ = hex₂.choose := by simp [phi, c₂, hex₂]
      have hqr₁ : hex₂.choose = r₁ := by omega
      have hq_dvd_r₂ : r₁ ∣ r₂ + 1 := hqr₁ ▸ hex₂.choose_spec.2
      have hrr : r₁ * r₁ ∣ D * (∏ x ∈ Q, (x + 1)) :=
        mul_dvd_mul p₁.2.1 (hq_dvd_r₂.trans (Finset.dvd_prod_of_mem (fun x => x + 1) p₂.2.2.1))
      exact hnosq_lhs r₁ p₁.1 p₁.2.2.2.2.1 p₁.2.2.2.2.2 hrr
    · exfalso
      have hex₁ := hex_supplier r₁ hr₁ c₁
      have hphi₁ : phi r₁ = hex₁.choose := by simp [phi, c₁, hex₁]
      have hphi₂ : phi r₂ = r₂ := by simp [phi, c₂]
      have hqr₂ : hex₁.choose = r₂ := by omega
      have hq_dvd_r₁ : r₂ ∣ r₁ + 1 := hqr₂ ▸ hex₁.choose_spec.2
      have hrr : r₂ * r₂ ∣ D * (∏ x ∈ Q, (x + 1)) :=
        mul_dvd_mul p₂.2.1 (hq_dvd_r₁.trans (Finset.dvd_prod_of_mem (fun x => x + 1) p₁.2.2.1))
      exact hnosq_lhs r₂ p₂.1 p₂.2.2.2.2.1 p₂.2.2.2.2.2 hrr
    · by_contra hne
      have hex₁ := hex_supplier r₁ hr₁ c₁
      have hex₂ := hex_supplier r₂ hr₂ c₂
      have hphi₁ : phi r₁ = hex₁.choose := by simp [phi, c₁, hex₁]
      have hphi₂ : phi r₂ = hex₂.choose := by simp [phi, c₂, hex₂]
      set q := hex₁.choose
      have hqE : q ∈ E := hex₁.choose_spec.1
      have hqQ : q ∈ Q := (Finset.mem_filter.mp hqE).1
      have hqd₁ : q ∣ r₁ + 1 := hex₁.choose_spec.2
      have hqd₂ : q ∣ r₂ + 1 := by
        have hch : hex₂.choose = q := by omega
        exact hch ▸ hex₂.choose_spec.2
      have hr₂e : r₂ ∈ Q.erase r₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, p₂.2.2.1⟩
      have hprod2 : (r₁ + 1) * (r₂ + 1) ∣ ∏ x ∈ Q, (x + 1) := by
        rw [← Finset.mul_prod_erase Q (fun x => x + 1) p₁.2.2.1,
            ← Finset.mul_prod_erase (Q.erase r₁) (fun x => x + 1) hr₂e]
        exact ⟨∏ x ∈ (Q.erase r₁).erase r₂, (x + 1), by ring⟩
      have hqq : q * q ∣ D * (∏ x ∈ Q, (x + 1)) :=
        ((mul_dvd_mul hqd₁ hqd₂).trans hprod2).mul_left D
      exact hnosq_lhs q (hQ q hqQ).1 (hQ q hqQ).2.1 (hQ q hqQ).2.2 hqq
  have hR3_card : R3.card ≤ E.card :=
    Finset.card_le_card_of_injOn phi hmaps hinj
  have hsub3 : D.primeFactors.filter (fun r => r % 8 = 3) ⊆ insert 3 R3 := by
    intro r hr
    obtain ⟨hrpf, hr8⟩ := Finset.mem_filter.mp hr
    by_cases h3 : r = 3
    · subst h3
      exact Finset.mem_insert_self 3 R3
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hrpf, hr8, h3⟩)
  have htot : (D.primeFactors.filter (fun r => r % 8 = 3)).card ≤ (insert 3 R3).card :=
    Finset.card_le_card hsub3
  have hins : (insert 3 R3).card ≤ R3.card + 1 := Finset.card_insert_le 3 R3
  exact ⟨hsqD, by omega⟩

lemma six_coprime_mod8_contra {D : ℕ} (hD0 : D ≠ 0)
    (hall8 : ∀ r : ℕ, r.Prime → r ∣ D → r % 8 = 1 ∨ r % 8 = 3)
    (hcap : (D.primeFactors.filter (fun r => r % 8 = 3)).card ≤ 5)
    {X₀ X₁ X₂ X₃ X₄ X₅ : ℕ}
    (hd₀ : X₀ ∣ D) (hd₁ : X₁ ∣ D) (hd₂ : X₂ ∣ D) (hd₃ : X₃ ∣ D) (hd₄ : X₄ ∣ D) (hd₅ : X₅ ∣ D)
    (hm₀ : X₀ % 8 = 3) (hm₁ : X₁ % 8 = 3) (hm₂ : X₂ % 8 = 3)
    (hm₃ : X₃ % 8 = 3) (hm₄ : X₄ % 8 = 3) (hm₅ : X₅ % 8 = 3)
    (c01 : Nat.Coprime X₀ X₁) (c02 : Nat.Coprime X₀ X₂) (c03 : Nat.Coprime X₀ X₃)
    (c04 : Nat.Coprime X₀ X₄) (c05 : Nat.Coprime X₀ X₅)
    (c12 : Nat.Coprime X₁ X₂) (c13 : Nat.Coprime X₁ X₃)
    (c14 : Nat.Coprime X₁ X₄) (c15 : Nat.Coprime X₁ X₅)
    (c23 : Nat.Coprime X₂ X₃) (c24 : Nat.Coprime X₂ X₄) (c25 : Nat.Coprime X₂ X₅)
    (c34 : Nat.Coprime X₃ X₄) (c35 : Nat.Coprime X₃ X₅)
    (c45 : Nat.Coprime X₄ X₅) : False := by
  classical
  have hpick : ∀ X : ℕ, X ∣ D → X % 8 = 3 →
      ∃ r ∈ D.primeFactors.filter (fun r => r % 8 = 3), r.Prime ∧ r ∣ X := by
    intro X hXD hX8
    obtain ⟨r, hrp, hrX, hr8⟩ := exists_prime_dvd_mod8_eq_three X hX8
      (fun r hr hrX => hall8 r hr (hrX.trans hXD))
    exact ⟨r, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, hrX.trans hXD, hD0⟩, hr8⟩, hrp, hrX⟩
  obtain ⟨r₀, hr₀S, hr₀p, hr₀d⟩ := hpick X₀ hd₀ hm₀
  obtain ⟨r₁, hr₁S, hr₁p, hr₁d⟩ := hpick X₁ hd₁ hm₁
  obtain ⟨r₂, hr₂S, hr₂p, hr₂d⟩ := hpick X₂ hd₂ hm₂
  obtain ⟨r₃, hr₃S, hr₃p, hr₃d⟩ := hpick X₃ hd₃ hm₃
  obtain ⟨r₄, hr₄S, hr₄p, hr₄d⟩ := hpick X₄ hd₄ hm₄
  obtain ⟨r₅, hr₅S, hr₅p, hr₅d⟩ := hpick X₅ hd₅ hm₅
  have hne : ∀ {X Y r s : ℕ}, Nat.Coprime X Y → r.Prime → r ∣ X → s ∣ Y → r ≠ s := by
    intro X Y r s hcop hrp hrX hsY heq
    subst heq
    have hg : r ∣ Nat.gcd X Y := Nat.dvd_gcd hrX hsY
    rw [hcop.gcd_eq_one] at hg
    exact absurd (Nat.le_of_dvd (by decide) hg) (by have := hrp.two_le; omega)
  have n01 := hne c01 hr₀p hr₀d hr₁d
  have n02 := hne c02 hr₀p hr₀d hr₂d
  have n03 := hne c03 hr₀p hr₀d hr₃d
  have n04 := hne c04 hr₀p hr₀d hr₄d
  have n05 := hne c05 hr₀p hr₀d hr₅d
  have n12 := hne c12 hr₁p hr₁d hr₂d
  have n13 := hne c13 hr₁p hr₁d hr₃d
  have n14 := hne c14 hr₁p hr₁d hr₄d
  have n15 := hne c15 hr₁p hr₁d hr₅d
  have n23 := hne c23 hr₂p hr₂d hr₃d
  have n24 := hne c24 hr₂p hr₂d hr₄d
  have n25 := hne c25 hr₂p hr₂d hr₅d
  have n34 := hne c34 hr₃p hr₃d hr₄d
  have n35 := hne c35 hr₃p hr₃d hr₅d
  have n45 := hne c45 hr₄p hr₄d hr₅d
  let W : Finset ℕ := {r₀, r₁, r₂, r₃, r₄, r₅}
  have hWsub : W ⊆ D.primeFactors.filter (fun r => r % 8 = 3) := by
    intro x hx
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hWcard : W.card = 6 := by
    dsimp only [W]
    rw [Finset.card_insert_of_notMem (by simp [n01, n02, n03, n04, n05]),
        Finset.card_insert_of_notMem (by simp [n12, n13, n14, n15]),
        Finset.card_insert_of_notMem (by simp [n23, n24, n25]),
        Finset.card_insert_of_notMem (by simp [n34, n35]),
        Finset.card_insert_of_notMem (by simp [n45]),
        Finset.card_singleton]
  have h6le5 : W.card ≤ (D.primeFactors.filter (fun r => r % 8 = 3)).card :=
    Finset.card_le_card hWsub
  omega

set_option maxHeartbeats 800000 in
lemma omega_le_two {A : ℕ}
    (hodd : Odd A)
    (hno3 : A.factorization 3 = 0)
    (hsqD : ∀ r : ℕ, r.Prime → ¬ r * r ∣ 2 ^ A + 1)
    (hcap : ((2 ^ A + 1).primeFactors.filter (fun r => r % 8 = 3)).card ≤ 5) :
    A.primeFactors.card ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < A.primeFactors.card)
  have hc1 : 0 < (A.primeFactors.erase p₁).card := by
    rw [Finset.card_erase_of_mem hp₁]; omega
  obtain ⟨p₂, hp₂e⟩ := Finset.card_pos.mp hc1
  have hc2 : 0 < ((A.primeFactors.erase p₁).erase p₂).card := by
    rw [Finset.card_erase_of_mem hp₂e, Finset.card_erase_of_mem hp₁]; omega
  obtain ⟨p₃, hp₃ee⟩ := Finset.card_pos.mp hc2
  have hp₂ : p₂ ∈ A.primeFactors := Finset.mem_of_mem_erase hp₂e
  have hp₃e : p₃ ∈ A.primeFactors.erase p₁ := Finset.mem_of_mem_erase hp₃ee
  have hp₃ : p₃ ∈ A.primeFactors := Finset.mem_of_mem_erase hp₃e
  have hne12 : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂e).symm
  have hne13 : p₁ ≠ p₃ := (Finset.ne_of_mem_erase hp₃e).symm
  have hne23 : p₂ ≠ p₃ := (Finset.ne_of_mem_erase hp₃ee).symm
  have hp_info : ∀ q ∈ A.primeFactors, q.Prime ∧ q ∣ A ∧ Odd q ∧ 5 ≤ q := by
    intro q hq
    obtain ⟨hqp, hqd, hA0⟩ := Nat.mem_primeFactors.mp hq
    have hq_odd : Odd q := odd_of_dvd_odd hodd hqd
    have hq2 : q ≠ 2 := by obtain ⟨m, hm⟩ := hq_odd; omega
    have hq3 : q ≠ 3 := by
      intro h; subst h
      have hpos : 0 < A.factorization 3 := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hA0 hqd
      omega
    have hq4 : q ≠ 4 := fun h => by subst h; exact absurd hqp (by decide)
    have hge2 := hqp.two_le
    exact ⟨hqp, hqd, hq_odd, by omega⟩
  obtain ⟨hp₁p, hp₁d, hp₁o, hp₁5⟩ := hp_info p₁ hp₁
  obtain ⟨hp₂p, hp₂d, hp₂o, hp₂5⟩ := hp_info p₂ hp₂
  obtain ⟨hp₃p, hp₃d, hp₃o, hp₃5⟩ := hp_info p₃ hp₃
  have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁p hp₂p).mpr hne12
  have hcop13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁p hp₃p).mpr hne13
  have hcop23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂p hp₃p).mpr hne23
  have hdvd12 : p₁ * p₂ ∣ A := hcop12.mul_dvd_of_dvd_of_dvd hp₁d hp₂d
  have hdvd13 : p₁ * p₃ ∣ A := hcop13.mul_dvd_of_dvd_of_dvd hp₁d hp₃d
  obtain ⟨F₁, hF₁⟩ := three_dvd_two_pow_add_one_of_odd hp₁o
  obtain ⟨F₂, hF₂⟩ := three_dvd_two_pow_add_one_of_odd hp₂o
  obtain ⟨F₃, hF₃⟩ := three_dvd_two_pow_add_one_of_odd hp₃o
  have hd1D : 3 * F₁ ∣ 2 ^ A + 1 := hF₁ ▸ two_pow_add_one_dvd_of_dvd_odd hodd hp₁d
  have hd2D : 3 * F₂ ∣ 2 ^ A + 1 := hF₂ ▸ two_pow_add_one_dvd_of_dvd_odd hodd hp₂d
  have hd3D : 3 * F₃ ∣ 2 ^ A + 1 := hF₃ ▸ two_pow_add_one_dvd_of_dvd_odd hodd hp₃d
  have hc3_1 : Nat.Coprime 3 F₁ := coprime_of_mul_dvd_sqfree hsqD hd1D
  have hc3_2 : Nat.Coprime 3 F₂ := coprime_of_mul_dvd_sqfree hsqD hd2D
  have hc3_3 : Nat.Coprime 3 F₃ := coprime_of_mul_dvd_sqfree hsqD hd3D
  have hmF₁ : F₁ % 8 = 3 := by
    have h8 := two_pow_add_one_mod8_of_ge3 (a := p₁) (by omega)
    rw [hF₁, Nat.mul_mod] at h8
    omega
  have hmF₂ : F₂ % 8 = 3 := by
    have h8 := two_pow_add_one_mod8_of_ge3 (a := p₂) (by omega)
    rw [hF₂, Nat.mul_mod] at h8
    omega
  have hmF₃ : F₃ % 8 = 3 := by
    have h8 := two_pow_add_one_mod8_of_ge3 (a := p₃) (by omega)
    rw [hF₃, Nat.mul_mod] at h8
    omega
  have hcopF : ∀ {x y Fx Fy : ℕ}, Nat.Coprime x y → 2 ^ x + 1 = 3 * Fx →
      2 ^ y + 1 = 3 * Fy → Nat.Coprime 3 Fx → Nat.Coprime Fx Fy := by
    intro x y Fx Fy hxy hx hy hc3x
    have hgd3 : Nat.gcd Fx Fy ∣ 3 := by
      have h1 : Nat.gcd Fx Fy ∣ 2 ^ x + 1 := (Nat.gcd_dvd_left Fx Fy).trans ⟨3, by rw [hx, mul_comm]⟩
      have h2 : Nat.gcd Fx Fy ∣ 2 ^ y + 1 := (Nat.gcd_dvd_right Fx Fy).trans ⟨3, by rw [hy, mul_comm]⟩
      exact (Nat.dvd_gcd h1 h2).trans (gcd_two_pow_add_one_dvd_three hxy)
    have hgd1 : Nat.gcd Fx Fy ∣ Nat.gcd 3 Fx := Nat.dvd_gcd hgd3 (Nat.gcd_dvd_left Fx Fy)
    rw [hc3x.gcd_eq_one, Nat.dvd_one] at hgd1
    exact hgd1
  have hcF12 : Nat.Coprime F₁ F₂ := hcopF hcop12 hF₁ hF₂ hc3_1
  have hcF13 : Nat.Coprime F₁ F₃ := hcopF hcop13 hF₁ hF₃ hc3_1
  have hcF23 : Nat.Coprime F₂ F₃ := hcopF hcop23 hF₂ hF₃ hc3_2
  have h3F1_dvd12 : 3 * F₁ ∣ 2 ^ (p₁ * p₂) + 1 := hF₁ ▸ two_pow_add_one_dvd_of_odd_mul hp₂o
  have hF2_dvd12 : F₂ ∣ 2 ^ (p₁ * p₂) + 1 := by
    have h : 3 * F₂ ∣ 2 ^ (p₂ * p₁) + 1 := hF₂ ▸ two_pow_add_one_dvd_of_odd_mul hp₁o
    rw [mul_comm p₂ p₁] at h
    exact (dvd_mul_left F₂ 3).trans h
  obtain ⟨F₁₂, hF₁₂⟩ : 3 * F₁ * F₂ ∣ 2 ^ (p₁ * p₂) + 1 :=
    (hc3_2.mul_left hcF12).mul_dvd_of_dvd_of_dvd h3F1_dvd12 hF2_dvd12
  have hd12D : 3 * F₁ * F₂ * F₁₂ ∣ 2 ^ A + 1 := hF₁₂ ▸ two_pow_add_one_dvd_of_dvd_odd hodd hdvd12
  have h3F1_dvd13 : 3 * F₁ ∣ 2 ^ (p₁ * p₃) + 1 := hF₁ ▸ two_pow_add_one_dvd_of_odd_mul hp₃o
  have hF3_dvd13 : F₃ ∣ 2 ^ (p₁ * p₃) + 1 := by
    have h : 3 * F₃ ∣ 2 ^ (p₃ * p₁) + 1 := hF₃ ▸ two_pow_add_one_dvd_of_odd_mul hp₁o
    rw [mul_comm p₃ p₁] at h
    exact (dvd_mul_left F₃ 3).trans h
  obtain ⟨F₁₃, hF₁₃⟩ : 3 * F₁ * F₃ ∣ 2 ^ (p₁ * p₃) + 1 :=
    (hc3_3.mul_left hcF13).mul_dvd_of_dvd_of_dvd h3F1_dvd13 hF3_dvd13
  have hd13D : 3 * F₁ * F₃ * F₁₃ ∣ 2 ^ A + 1 := hF₁₃ ▸ two_pow_add_one_dvd_of_dvd_odd hodd hdvd13
  have hmF₁₂ : F₁₂ % 8 = 3 := by
    have h8 := two_pow_add_one_mod8_of_ge3 (a := p₁ * p₂) (by nlinarith)
    rw [hF₁₂, Nat.mul_mod, Nat.mul_mod (3 * F₁) F₂ 8, Nat.mul_mod 3 F₁ 8, hmF₁, hmF₂] at h8
    norm_num at h8
    omega
  have hmF₁₃ : F₁₃ % 8 = 3 := by
    have h8 := two_pow_add_one_mod8_of_ge3 (a := p₁ * p₃) (by nlinarith)
    rw [hF₁₃, Nat.mul_mod, Nat.mul_mod (3 * F₁) F₃ 8, Nat.mul_mod 3 F₁ 8, hmF₁, hmF₃] at h8
    norm_num at h8
    omega
  have hc3_12 : Nat.Coprime 3 F₁₂ :=
    coprime_of_mul_dvd_sqfree hsqD ((show 3 * F₁₂ ∣ 3 * F₁ * F₂ * F₁₂ from ⟨F₁ * F₂, by ring⟩).trans hd12D)
  have hc1_12 : Nat.Coprime F₁ F₁₂ :=
    coprime_of_mul_dvd_sqfree hsqD ((show F₁ * F₁₂ ∣ 3 * F₁ * F₂ * F₁₂ from ⟨3 * F₂, by ring⟩).trans hd12D)
  have hc2_12 : Nat.Coprime F₂ F₁₂ :=
    coprime_of_mul_dvd_sqfree hsqD ((show F₂ * F₁₂ ∣ 3 * F₁ * F₂ * F₁₂ from ⟨3 * F₁, by ring⟩).trans hd12D)
  have hc3_13 : Nat.Coprime 3 F₁₃ :=
    coprime_of_mul_dvd_sqfree hsqD ((show 3 * F₁₃ ∣ 3 * F₁ * F₃ * F₁₃ from ⟨F₁ * F₃, by ring⟩).trans hd13D)
  have hc1_13 : Nat.Coprime F₁ F₁₃ :=
    coprime_of_mul_dvd_sqfree hsqD ((show F₁ * F₁₃ ∣ 3 * F₁ * F₃ * F₁₃ from ⟨3 * F₃, by ring⟩).trans hd13D)
  have hc3_F13' : Nat.Coprime F₃ F₁₃ :=
    coprime_of_mul_dvd_sqfree hsqD ((show F₃ * F₁₃ ∣ 3 * F₁ * F₃ * F₁₃ from ⟨3 * F₁, by ring⟩).trans hd13D)
  have hc3_F12' : Nat.Coprime F₃ F₁₂ := by
    have hcop_p : Nat.Coprime p₃ (p₁ * p₂) := hcop13.symm.mul_right hcop23.symm
    have h1 : Nat.gcd F₃ F₁₂ ∣ 2 ^ p₃ + 1 := (Nat.gcd_dvd_left _ _).trans ⟨3, by rw [hF₃, mul_comm]⟩
    have h2 : Nat.gcd F₃ F₁₂ ∣ 2 ^ (p₁ * p₂) + 1 :=
      (Nat.gcd_dvd_right _ _).trans ⟨3 * F₁ * F₂, by rw [hF₁₂, mul_comm]⟩
    have hgd3 : Nat.gcd F₃ F₁₂ ∣ 3 := (Nat.dvd_gcd h1 h2).trans (gcd_two_pow_add_one_dvd_three hcop_p)
    have hgd1 : Nat.gcd F₃ F₁₂ ∣ Nat.gcd 3 F₃ := Nat.dvd_gcd hgd3 (Nat.gcd_dvd_left _ _)
    rw [hc3_3.gcd_eq_one, Nat.dvd_one] at hgd1
    exact hgd1
  have hc2_13 : Nat.Coprime F₂ F₁₃ := by
    have hcop_p : Nat.Coprime p₂ (p₁ * p₃) := hcop12.symm.mul_right hcop23
    have h1 : Nat.gcd F₂ F₁₃ ∣ 2 ^ p₂ + 1 := (Nat.gcd_dvd_left _ _).trans ⟨3, by rw [hF₂, mul_comm]⟩
    have h2 : Nat.gcd F₂ F₁₃ ∣ 2 ^ (p₁ * p₃) + 1 :=
      (Nat.gcd_dvd_right _ _).trans ⟨3 * F₁ * F₃, by rw [hF₁₃, mul_comm]⟩
    have hgd3 : Nat.gcd F₂ F₁₃ ∣ 3 := (Nat.dvd_gcd h1 h2).trans (gcd_two_pow_add_one_dvd_three hcop_p)
    have hgd1 : Nat.gcd F₂ F₁₃ ∣ Nat.gcd 3 F₂ := Nat.dvd_gcd hgd3 (Nat.gcd_dvd_left _ _)
    rw [hc3_2.gcd_eq_one, Nat.dvd_one] at hgd1
    exact hgd1
  have hc12_13 : Nat.Coprime F₁₂ F₁₃ := by
    by_contra hnc
    obtain ⟨r, hrp, hr12, hr13⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hrd1 : r ∣ 2 ^ (p₁ * p₂) + 1 := hr12.trans ⟨3 * F₁ * F₂, by rw [hF₁₂, mul_comm]⟩
    have hrd2 : r ∣ 2 ^ (p₁ * p₃) + 1 := hr13.trans ⟨3 * F₁ * F₃, by rw [hF₁₃, mul_comm]⟩
    have hrgcd : r ∣ 2 ^ (Nat.gcd (2 * (p₁ * p₂)) (2 * (p₁ * p₃))) - 1 :=
      (Nat.dvd_gcd hrd1 hrd2).trans gcd_two_pow_add_one_dvd
    have hgcd_eq : Nat.gcd (2 * (p₁ * p₂)) (2 * (p₁ * p₃)) = 2 * p₁ := by
      rw [show 2 * (p₁ * p₂) = (2 * p₁) * p₂ by ring,
          show 2 * (p₁ * p₃) = (2 * p₁) * p₃ by ring,
          Nat.gcd_mul_left, hcop23.gcd_eq_one, mul_one]
    rw [hgcd_eq, two_pow_two_mul_sub_one p₁] at hrgcd
    rcases hrp.dvd_mul.mp hrgcd with hr_plus | hr_minus
    · rw [hF₁] at hr_plus
      have hcop31 : Nat.Coprime (3 * F₁) F₁₂ :=
        coprime_of_mul_dvd_sqfree hsqD ((show (3 * F₁) * F₁₂ ∣ 3 * F₁ * F₂ * F₁₂ from ⟨F₂, by ring⟩).trans hd12D)
      have hrd_one : r ∣ Nat.gcd (3 * F₁) F₁₂ := Nat.dvd_gcd hr_plus hr12
      rw [hcop31.gcd_eq_one] at hrd_one
      exact absurd (Nat.le_of_dvd (by decide) hrd_one) (by have := hrp.two_le; omega)
    · have hpos1 : 1 ≤ 2 ^ p₁ := Nat.one_le_pow p₁ 2 (by decide)
      have hsub_dvd : 2 ^ p₁ - 1 ∣ (2 ^ p₁) ^ p₂ - 1 := pow_sub_one_dvd_pow_sub_one hpos1 p₂
      rw [← pow_mul] at hsub_dvd
      have hr_sub12 : r ∣ 2 ^ (p₁ * p₂) - 1 := hr_minus.trans hsub_dvd
      have hpos12 : 1 ≤ 2 ^ (p₁ * p₂) := Nat.one_le_pow (p₁ * p₂) 2 (by decide)
      have hsum2 : (2 ^ (p₁ * p₂) + 1) - (2 ^ (p₁ * p₂) - 1) = 2 := by omega
      have hr2 : r ∣ 2 := hsum2 ▸ Nat.dvd_sub hrd1 hr_sub12
      have hreq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2
      subst hreq2
      have hd0 := Nat.mod_eq_zero_of_dvd hrd1
      have hp12_pos : 1 ≤ p₁ * p₂ := by nlinarith
      obtain ⟨m, hm⟩ : ∃ m, p₁ * p₂ = m + 1 := ⟨p₁ * p₂ - 1, by omega⟩
      rw [hm, pow_succ] at hd0
      omega
  exact six_coprime_mod8_contra (by positivity) (fun r hr hrd => prime_dvd_two_pow_add_one_mod8 hodd hr hrd)
    hcap
    (three_dvd_two_pow_add_one_of_odd hodd)
    ((dvd_mul_left F₁ 3).trans hd1D)
    ((dvd_mul_left F₂ 3).trans hd2D)
    ((dvd_mul_left F₃ 3).trans hd3D)
    ((dvd_mul_left F₁₂ (3 * F₁ * F₂)).trans hd12D)
    ((dvd_mul_left F₁₃ (3 * F₁ * F₃)).trans hd13D)
    (by decide) hmF₁ hmF₂ hmF₃ hmF₁₂ hmF₁₃
    hc3_1 hc3_2 hc3_3 hc3_12 hc3_13
    hcF12 hcF13 hc1_12 hc1_13
    hcF23 hc2_12 hc2_13
    hc3_F12' hc3_F13'
    hc12_13

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  rintro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
  refine ⟨max B₁ B₂, ?_⟩
  intro p k e C hcase T hT hpT hodd hno3 hw3 hbal
  set s := ∑ x ∈ T, (x + 1).factorization 2
  set A := s + k + 7
  let Q : Finset ℕ := insert p T
  have hp_info : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ (p + 1).factorization 3 + e = 4 ∧
      2 ^ k * 243 * p = (p + 1) * C ∧ 1 ≤ k := by
    rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
      rw [val_eq (n := 6) (p := 3) (k := 1) (by decide) Nat.prime_three (by decide) (by decide)]
    · refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
      rw [val_eq (n := 12) (p := 3) (k := 1) (by decide) Nat.prime_three (by decide) (by decide)]
    · refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
      rw [val_eq (n := 18) (p := 3) (k := 2) (by decide) Nat.prime_three (by decide) (by decide)]
  have hQ : ∀ x ∈ Q, x.Prime ∧ x ≠ 2 ∧ x ≠ 3 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact ⟨hp_info.1, hp_info.2.1, hp_info.2.2.1⟩
    · exact ⟨(hT x hxT).1, fun h => (hT x hxT).2 (by simp [h]), fun h => (hT x hxT).2 (by simp [h])⟩
  have hw3Q : ∑ x ∈ Q, (x + 1).factorization 3 = 4 := by
    rw [Finset.sum_insert hpT, hw3]
    exact hp_info.2.2.2.1
  have hEQ : (2 ^ A + 1) * (∏ x ∈ Q, (x + 1)) = 2 ^ (s + k) * 243 * (∏ x ∈ Q, x) := by
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT, pow_add (2 : ℕ) s k]
    calc
      (2 ^ A + 1) * ((p + 1) * ∏ x ∈ T, (x + 1))
          = (p + 1) * ((2 ^ A + 1) * ∏ x ∈ T, (x + 1)) := by ring
      _ = (p + 1) * (2 ^ s * C * ∏ x ∈ T, x) := by rw [hbal]
      _ = 2 ^ s * ((p + 1) * C) * ∏ x ∈ T, x := by ring
      _ = 2 ^ s * (2 ^ k * 243 * p) * ∏ x ∈ T, x := by rw [← hp_info.2.2.2.2.1]
      _ = 2 ^ s * 2 ^ k * 243 * (p * ∏ x ∈ T, x) := by ring
  obtain ⟨hsqD, hcap⟩ := ledger_sqfree_and_mod8_cap hQ hodd hw3Q hEQ
  have homega_le : A.primeFactors.card ≤ 2 := omega_le_two hodd hno3 hsqD hcap
  have hA_ge8 : 8 ≤ A := by have := hp_info.2.2.2.2.2; dsimp [A]; omega
  have homega_ge1 : 1 ≤ A.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hsplit : A.primeFactors.card = 1 ∨ A.primeFactors.card = 2 := by omega
  rcases hsplit with hc1 | hc2
  · exact (hB₁ p k e C hcase T hT hpT hodd hno3 hw3 hbal hc1).trans (le_max_left B₁ B₂)
  · exact (hB₂ p k e C hcase T hT hpT hodd hno3 hw3 hbal hc2).trans (le_max_right B₁ B₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3
