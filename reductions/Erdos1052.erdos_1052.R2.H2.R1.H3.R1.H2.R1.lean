import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2
-- Credit: @tsik2011-dev

/-!
# Structural reduction of stripped multi-prime residual equations

For any stripped residual balance equation
  `(2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p)`
with `Odd d`, `1 < d`, `max 5 k ≤ a`, and `∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d`, we establish:
1. Outside `d`: every odd prime `r ∤ d` appears at most once on the right-hand side, hence:
   - `2 ^ a + 1` is squarefree outside `d` and all its odd prime factors outside `d` belong to `T`;
   - every shift `1 + p` (`p ∈ T`) is squarefree outside `d`, coprime to `2 ^ a + 1` outside `d`,
     injective on odd primes outside `d`, and sends all odd prime factors outside `d` into `T`.
2. Inside `d`: for every `q ∈ d.primeFactors`, `v_q(2 ^ a + 1) + v_q(∏ p ∈ T, (1 + p)) = v_q(d)`,
   bounding both `q ^ (v_q(d) + 1) ∤ 2 ^ a + 1` and the number of shifts `p ∈ T` with `q ∣ 1 + p`.
3. Mod-3 / mod-6 obstructions when `¬ 3 ∣ d`: `a % 6 ≠ 3`, `Odd a → 3 ∈ T` (with no `p ∈ T`
   having `3 ∣ 1 + p`), and if every `q ∈ d.primeFactors` satisfies `q % 3 = 1`, then `3 ∈ T`
   unconditionally.

Split into `H1` (`3 ∣ d`) and `H2` (`¬ 3 ∣ d`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → 3 ∣ d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | max 5 k ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → ¬ r ^ 2 ∣ 2 ^ a + 1) ∧
      (∀ q ∈ d.primeFactors, ¬ q ^ (d.factorization q + 1) ∣ 2 ^ a + 1) ∧
      ∃ T : Finset ℕ,
        (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → r ∣ 2 ^ a + 1 → r ∈ T) ∧
        (∀ p ∈ T, ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → r ∣ 1 + p →
          r ∈ T ∧ ¬ r ^ 2 ∣ 1 + p ∧ ¬ r ∣ 2 ^ a + 1 ∧ ∀ p' ∈ T, r ∣ 1 + p' → p = p') ∧
        (∀ q ∈ d.primeFactors,
          (T.filter (fun p => q ∣ 1 + p)).card + (2 ^ a + 1).factorization q ≤ d.factorization q) ∧
        (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p)}.Finite

def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → ¬ 3 ∣ d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | max 5 k ≤ a ∧ a % 6 ≠ 3 ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → ¬ r ^ 2 ∣ 2 ^ a + 1) ∧
      (∀ q ∈ d.primeFactors, ¬ q ^ (d.factorization q + 1) ∣ 2 ^ a + 1) ∧
      ∃ T : Finset ℕ,
        (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
        (Odd a → 3 ∈ T ∧ ∀ p ∈ T, ¬ 3 ∣ 1 + p) ∧
        ((∀ q ∈ d.primeFactors, q % 3 = 1) → 3 ∈ T) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → r ∣ 2 ^ a + 1 → r ∈ T) ∧
        (∀ p ∈ T, ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → r ∣ 1 + p →
          r ∈ T ∧ ¬ r ^ 2 ∣ 1 + p ∧ ¬ r ∣ 2 ^ a + 1 ∧ ∀ p' ∈ T, r ∣ 1 + p' → p = p') ∧
        (∀ q ∈ d.primeFactors,
          (T.filter (fun p => q ∣ 1 + p)).card + (2 ^ a + 1).factorization q ≤ d.factorization q) ∧
        (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p)}.Finite

theorem mem_T_of_dvd_rhs {m d : ℕ} {T : Finset ℕ}
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ d)
    (hdvd : r ∣ 2 ^ m * d * ∏ p ∈ T, p) : r ∈ T := by
  have hcop2 : Nat.Coprime r (2 ^ m) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right m
  have hcopd : Nat.Coprime r d := hr.coprime_iff_not_dvd.mpr hrd
  have hdT : r ∣ ∏ p ∈ T, p := (hcop2.mul_right hcopd).dvd_of_dvd_mul_left hdvd
  obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hdT
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr (hpT p hp).1).mp hrp
  exact heq ▸ hp

theorem no_sq_dvd_rhs {m d : ℕ} {T : Finset ℕ}
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ d) :
    ¬ r ^ 2 ∣ 2 ^ m * d * ∏ p ∈ T, p := by
  intro hdvd
  have hcop2 : Nat.Coprime r (2 ^ m) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right m
  have hcopd : Nat.Coprime r d := hr.coprime_iff_not_dvd.mpr hrd
  have hcop : Nat.Coprime (r ^ 2) (2 ^ m * d) := (hcop2.mul_right hcopd).pow_left 2
  have hdT : r ^ 2 ∣ ∏ p ∈ T, p := hcop.dvd_of_dvd_mul_left hdvd
  have hrT : r ∈ T := mem_T_of_dvd_rhs hpT hr hr2 hrd
    (dvd_mul_of_dvd_right ((dvd_pow_self r (by decide)).trans hdT) (2 ^ m * d))
  rw [← Finset.mul_prod_erase T (fun x => x) hrT, pow_two] at hdT
  have hderase : r ∣ ∏ p ∈ T.erase r, p := Nat.dvd_of_mul_dvd_mul_left hr.pos hdT
  obtain ⟨p', hp', hrp'⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hderase
  have heq : r = p' := (Nat.prime_dvd_prime_iff_eq hr (hpT p' (Finset.mem_of_mem_erase hp')).1).mp hrp'
  exact Finset.ne_of_mem_erase hp' heq.symm

theorem seed_sqfree_outside {a k d : ℕ} {T : Finset ℕ}
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ d) :
    ¬ r ^ 2 ∣ 2 ^ a + 1 := by
  intro hsq
  have hLHS : r ^ 2 ∣ (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) := dvd_mul_of_dvd_left hsq _
  rw [hbal] at hLHS
  exact no_sq_dvd_rhs hpT hr hr2 hrd hLHS

theorem seed_forced_mem {a k d : ℕ} {T : Finset ℕ}
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ d)
    (hdr : r ∣ 2 ^ a + 1) : r ∈ T := by
  have hLHS : r ∣ (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) := dvd_mul_of_dvd_left hdr _
  rw [hbal] at hLHS
  exact mem_T_of_dvd_rhs hpT hr hr2 hrd hLHS

theorem shift_structure_outside {a k d : ℕ} {T : Finset ℕ}
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    {p : ℕ} (hp : p ∈ T) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ d)
    (hrp : r ∣ 1 + p) :
    r ∈ T ∧ ¬ r ^ 2 ∣ 1 + p ∧ ¬ r ∣ 2 ^ a + 1 ∧ ∀ p' ∈ T, r ∣ 1 + p' → p = p' := by
  have hprod : 1 + p ∣ ∏ x ∈ T, (1 + x) := Finset.dvd_prod_of_mem (fun x => 1 + x) hp
  have hrT : r ∈ T := by
    have hLHS : r ∣ (2 ^ a + 1) * (∏ x ∈ T, (1 + x)) := dvd_mul_of_dvd_right (hrp.trans hprod) _
    rw [hbal] at hLHS
    exact mem_T_of_dvd_rhs hpT hr hr2 hrd hLHS
  have hnsq : ¬ r ^ 2 ∣ 1 + p := by
    intro hsq
    have hLHS : r ^ 2 ∣ (2 ^ a + 1) * (∏ x ∈ T, (1 + x)) :=
      dvd_mul_of_dvd_right (hsq.trans hprod) _
    rw [hbal] at hLHS
    exact no_sq_dvd_rhs hpT hr hr2 hrd hLHS
  have hnseed : ¬ r ∣ 2 ^ a + 1 := by
    intro hseed
    have hmul : r ^ 2 ∣ (2 ^ a + 1) * (∏ x ∈ T, (1 + x)) := by
      rw [pow_two]
      exact Nat.mul_dvd_mul hseed (hrp.trans hprod)
    rw [hbal] at hmul
    exact no_sq_dvd_rhs hpT hr hr2 hrd hmul
  have hunique : ∀ p' ∈ T, r ∣ 1 + p' → p = p' := by
    intro p' hp' hrp'
    by_contra hne
    have h2 : r ^ 2 ∣ ∏ x ∈ T, (1 + x) := by
      have hp'E : p' ∈ T.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hp'⟩
      rw [← Finset.mul_prod_erase T (fun x => 1 + x) hp,
          ← Finset.mul_prod_erase (T.erase p) (fun x => 1 + x) hp'E, pow_two, ← mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hrp hrp') _
    have hLHS : r ^ 2 ∣ (2 ^ a + 1) * (∏ x ∈ T, (1 + x)) := dvd_mul_of_dvd_right h2 _
    rw [hbal] at hLHS
    exact no_sq_dvd_rhs hpT hr hr2 hrd hLHS
  exact ⟨hrT, hnsq, hnseed, hunique⟩

theorem core_valuation_eq {a k d q : ℕ} {T : Finset ℕ}
    (hd : Odd d) (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) (hq : q ∈ d.primeFactors) :
    (2 ^ a + 1).factorization q + (∏ p ∈ T, (1 + p)).factorization q = d.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hqd)
  have hqnT : q ∉ T := fun h => (hpT q h).2.2 hqd
  have h2a0 : 2 ^ a + 1 ≠ 0 := by positivity
  have hT10 : (∏ p ∈ T, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hT0 : (∏ p ∈ T, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hpT p hp).1.ne_zero
  have h2k0 : 2 ^ (a + 1 - k) ≠ 0 := pow_ne_zero _ (by decide)
  have hd0 : d ≠ 0 := hd.pos.ne'
  have hfac := congrArg (fun x => x.factorization q) hbal
  rw [Nat.factorization_mul h2a0 hT10,
      Nat.factorization_mul (mul_ne_zero h2k0 hd0) hT0,
      Nat.factorization_mul h2k0 hd0,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply] at hfac
  have hqpow : ¬ q ∣ 2 ^ (a + 1 - k) := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h))
  have hf1 : (2 ^ (a + 1 - k)).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqpow
  have hf2 : (∏ p ∈ T, p).factorization q = 0 := by
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.factorization_prime_prod (fun p hp => (hpT p hp).1) q,
        if_neg hqnT]
  rw [hf1, hf2, zero_add, add_zero] at hfac
  exact hfac

theorem core_pow_not_dvd_seed {a k d q : ℕ} {T : Finset ℕ}
    (hd : Odd d) (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) (hq : q ∈ d.primeFactors) :
    ¬ q ^ (d.factorization q + 1) ∣ 2 ^ a + 1 := by
  intro hdvd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have h2a0 : 2 ^ a + 1 ≠ 0 := by positivity
  have hle : d.factorization q + 1 ≤ (2 ^ a + 1).factorization q :=
    (hqp.pow_dvd_iff_le_factorization h2a0).mp hdvd
  have hval := core_valuation_eq hd hbal hpT hq
  omega

theorem core_shift_budget {a k d q : ℕ} {T : Finset ℕ}
    (hd : Odd d) (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) (hq : q ∈ d.primeFactors) :
    (T.filter (fun p => q ∣ 1 + p)).card + (2 ^ a + 1).factorization q ≤ d.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hT10 : (∏ p ∈ T, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hpow : q ^ (T.filter (fun p => q ∣ 1 + p)).card ∣ ∏ p ∈ T, (1 + p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => q ∣ 1 + p) (fun p => 1 + p),
        ← Finset.prod_const]
    exact dvd_mul_of_dvd_left
      (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (Finset.mem_filter.mp hp).2) _
  have hle : (T.filter (fun p => q ∣ 1 + p)).card ≤ (∏ p ∈ T, (1 + p)).factorization q :=
    (hqp.pow_dvd_iff_le_factorization hT10).mp hpow
  have hval := core_valuation_eq hd hbal hpT hq
  omega

theorem not_mod_six_eq_three {a k d : ℕ} {T : Finset ℕ}
    (h3d : ¬ 3 ∣ d) (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) : a % 6 ≠ 3 := by
  intro ha
  have h9 : 9 ∣ 2 ^ a + 1 := by
    have ha' : a = 3 * (2 * (a / 6) + 1) := by omega
    rw [ha', pow_mul]
    have hdiv := (show Odd (2 * (a / 6) + 1) from ⟨a / 6, rfl⟩).nat_add_dvd_pow_add_pow (2 ^ 3) 1
    rw [one_pow] at hdiv
    simpa only [show 2 ^ 3 + 1 = 9 by norm_num] using hdiv
  exact seed_sqfree_outside hbal hpT Nat.prime_three (by decide) h3d (by simpa only [show (3 : ℕ) ^ 2 = 9 by norm_num] using h9)

theorem odd_a_three_mem {a k d : ℕ} {T : Finset ℕ}
    (h3d : ¬ 3 ∣ d) (ha : Odd a)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) :
    3 ∈ T ∧ ∀ p ∈ T, ¬ 3 ∣ 1 + p := by
  have h3a : 3 ∣ 2 ^ a + 1 := by
    have hdiv := ha.nat_add_dvd_pow_add_pow 2 1
    simpa only [one_pow, pow_one] using hdiv
  have h3T : 3 ∈ T := seed_forced_mem hbal hpT Nat.prime_three (by decide) h3d h3a
  refine ⟨h3T, fun p hp h3p => ?_⟩
  exact (shift_structure_outside hbal hpT hp Nat.prime_three (by decide) h3d h3p).2.2.1 h3a

theorem list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

theorem exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := fun h0 => by
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega

theorem three_mem_of_all_one_mod_three {a k d : ℕ} {T : Finset ℕ}
    (hd : Odd d) (h3d : ¬ 3 ∣ d) (hmod1 : ∀ q ∈ d.primeFactors, q % 3 = 1)
    (ha5 : 5 ≤ a) (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hpT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) : 3 ∈ T := by
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · obtain ⟨m, hm⟩ : ∃ m, a = 2 * m := by
      obtain ⟨t, rfl⟩ := ha_even
      exact ⟨t, by omega⟩
    have h4 : ∀ t : ℕ, (2 ^ 2) ^ t % 3 = 1 := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
    have hmod3 : (2 ^ a + 1) % 3 = 2 := by
      rw [hm, pow_mul]
      have h4m := h4 m
      omega
    obtain ⟨c, hc, hcd, hc3⟩ := exists_prime_two_mod_three hmod3
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2a).mp hcd
      omega
    have hcd_not : ¬ c ∣ d := fun hdvd => by
      have h1 := hmod1 c (Nat.mem_primeFactors.mpr ⟨hc, hdvd, hd.pos.ne'⟩)
      omega
    have hcT : c ∈ T := seed_forced_mem hbal hpT hc hc2 hcd_not hcd
    have h3c : 3 ∣ 1 + c := Nat.dvd_of_mod_eq_zero (by omega)
    exact (shift_structure_outside hbal hpT hcT Nat.prime_three (by decide) h3d h3c).1
  · exact (odd_a_three_mem h3d ha_odd hbal hpT).1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 d k hd hd1 hdk hk2d hcard hng
  by_cases h3d : 3 ∣ d
  · refine (h1 d k hd hd1 h3d hdk hk2d hcard hng).subset ?_
    rintro a ⟨ha, T, hpT, hbal⟩
    refine ⟨ha,
      fun r hr hr2 hrd => seed_sqfree_outside hbal hpT hr hr2 hrd,
      fun q hq => core_pow_not_dvd_seed hd hbal hpT hq,
      T, hpT,
      fun r hr hr2 hrd hdr => seed_forced_mem hbal hpT hr hr2 hrd hdr,
      fun p hp r hr hr2 hrd hrp => shift_structure_outside hbal hpT hp hr hr2 hrd hrp,
      fun q hq => core_shift_budget hd hbal hpT hq,
      hbal⟩
  · refine (h2 d k hd hd1 h3d hdk hk2d hcard hng).subset ?_
    rintro a ⟨ha, T, hpT, hbal⟩
    have ha5 : 5 ≤ a := (le_max_left 5 k).trans ha
    refine ⟨ha, not_mod_six_eq_three h3d hbal hpT,
      fun r hr hr2 hrd => seed_sqfree_outside hbal hpT hr hr2 hrd,
      fun q hq => core_pow_not_dvd_seed hd hbal hpT hq,
      T, hpT,
      fun ha_odd => odd_a_three_mem h3d ha_odd hbal hpT,
      fun hmod1 => three_mem_of_all_one_mod_three hd h3d hmod1 ha5 hbal hpT,
      fun r hr hr2 hrd hdr => seed_forced_mem hbal hpT hr hr2 hrd hdr,
      fun p hp r hr hr2 hrd hrp => shift_structure_outside hbal hpT hp hr hr2 hrd hrp,
      fun q hq => core_shift_budget hd hbal hpT hq,
      hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1
