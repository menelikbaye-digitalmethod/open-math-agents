import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2
import Mathlib.FieldTheory.Finite.Basic

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2
-- Credit: @Carson1903

/-!
# Quadratic 2-Adic Mersenne Budget and Parent-Source Decomposition for R2.H2.R3.H1.R2.H2

For a fixed odd powerful core `c`, exponent `a >= 5`, and squarefree completion `S`, let
`M(p) = S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)` be the set of
simple Mersenne primes above 3 dividing `1 + p`. We prove unconditionally:
1. For every `p ∈ S` with `p ≤ c + 1`, `M(p).card ≤ c + 3`.
2. For every `p ∈ S`, the distinct primes `q ∈ M(p)` have product dividing `1 + p`, and their
   distinct odd Mersenne exponents `k = (1 + q).factorization 2 ≥ 3` obey the quadratic 2-adic
   budget `M(p).card ^ 2 + 2 * M(p).card ≤ a + 1`.
3. Every large parent `p ∈ S` (`c + 1 < p`) is either a seed divisor `p ∣ 2 ^ a + 1` (which
   further forces `2 ^ (a.factorization 2 + 1) ∣ p - 1`) or is fed by a strictly larger support
   prime `y ∈ S` (`p < y ∧ p ∣ 1 + y`).

This splits `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2` into two structurally distinct parent
regimes carrying these proven invariants (`H1` for seed-divisor parents, `H2` for support-fed
parents).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2

open scoped BigOperators

/-- Bound the simple Mersenne divisors of `1 + p` when `p ∈ S` is a seed divisor (`p ∣ 2 ^ a + 1`),
carrying the 2-adic congruence `2 ^ (a.factorization 2 + 1) ∣ p - 1`, product divisibility,
and the quadratic 2-adic budget `M.card ^ 2 + 2 * M.card ≤ a + 1`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p ∈ S, c + 1 < p → p ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ p - 1 →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
        (∏ q ∈ M, q) ∣ 1 + p → M.card ^ 2 + 2 * M.card ≤ a + 1 →
        M.card ≤ L

/-- Bound the simple Mersenne divisors of `1 + p` when `p ∈ S` is fed by a strictly larger
support prime `y ∈ S` (`p < y ∧ p ∣ 1 + y`), carrying product divisibility and the quadratic
2-adic budget `M.card ^ 2 + 2 * M.card ≤ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p ∈ S, c + 1 < p → (∃ y ∈ S, p < y ∧ p ∣ 1 + y) →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
        (∏ q ∈ M, q) ∣ 1 + p → M.card ^ 2 + 2 * M.card ≤ a + 1 →
        M.card ≤ L

/-- Every Mersenne prime `q > 3` satisfies `1 + q = 2 ^ e` with `e` odd and `3 ≤ e`. -/
lemma mersenne_exponent_odd_ge_three {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hmer : ordCompl[2] (1 + q) = 1) :
    3 ≤ (1 + q).factorization 2 ∧ Odd ((1 + q).factorization 2) ∧
      2 ^ (1 + q).factorization 2 = 1 + q := by
  set e := (1 + q).factorization 2
  have h2e : 2 ^ e = 1 + q := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hmer, mul_one] at hfac
    exact hfac
  have he3 : 3 ≤ e := by
    by_contra! hlt
    interval_cases e <;> norm_num at h2e <;> omega
  have he_odd : Odd e := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2dvd : 2 ∣ e := by omega
    obtain ⟨m, hm⟩ := h2dvd
    have hm2 : 2 ≤ m := by omega
    have h2m_ge4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
    have hfactor : q = (2 ^ m - 1) * (2 ^ m + 1) := by
      have h1 : 1 ≤ 2 ^ m := by omega
      have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      rw [hm] at h2e
      zify [h1, h2] at h2e ⊢
      rw [mul_comm 2 m, pow_mul] at h2e
      linarith [show ((2 ^ m : ℤ) ^ 2 - 1) = ((2 ^ m : ℤ) - 1) * ((2 ^ m : ℤ) + 1) by ring]
    have hdvd_sub : 2 ^ m - 1 ∣ q := ⟨2 ^ m + 1, hfactor⟩
    rcases hq.eq_one_or_self_of_dvd (2 ^ m - 1) hdvd_sub with h1 | hself
    · omega
    · have hgt : 2 ^ m - 1 < (2 ^ m - 1) * (2 ^ m + 1) :=
        lt_mul_of_one_lt_right (by omega) (by omega)
      omega
  exact ⟨he3, he_odd, h2e⟩

/-- The sum of `r` distinct odd integers `≥ 3` is at least `r ^ 2 + 2 * r`. -/
lemma sum_odd_ge_three (E : Finset ℕ) (hE : ∀ k ∈ E, 3 ≤ k ∧ Odd k) :
    E.card ^ 2 + 2 * E.card ≤ ∑ k ∈ E, k := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hne : E.Nonempty
    · set m := E.max' hne
      have hmE : m ∈ E := Finset.max'_mem E hne
      set E' := E.erase m
      have hsub : E' ⊂ E := Finset.erase_ssubset hmE
      have hih := ih E' hsub (fun k hk => hE k (Finset.mem_of_mem_erase hk))
      have hcard_eq : E.card = E'.card + 1 := (Finset.card_erase_add_one hmE).symm
      have hm_ge : 2 * E'.card + 3 ≤ m := by
        let g : ℕ → ℕ := fun k => (k - 3) / 2
        have hinj : Set.InjOn g (E : Set ℕ) := by
          intro x hx y hy hxy
          obtain ⟨hx3, ⟨ix, hix⟩⟩ := hE x hx
          obtain ⟨hy3, ⟨iy, hiy⟩⟩ := hE y hy
          dsimp [g] at hxy
          omega
        have hmaps : E.image g ⊆ Finset.range ((m - 3) / 2 + 1) := by
          intro z hz
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
          have hkm : k ≤ m := Finset.le_max' E k hk
          exact Finset.mem_range.mpr (by dsimp [g]; omega)
        have hcard_le : E.card ≤ (m - 3) / 2 + 1 := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hmaps).trans (by simp)
        obtain ⟨hm3, ⟨im, him⟩⟩ := hE m hmE
        omega
      have hsum_eq : ∑ k ∈ E, k = m + ∑ k ∈ E', k := (Finset.add_sum_erase E id hmE).symm
      rw [hsum_eq, hcard_eq]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- Product of distinct primes dividing `N` divides `N`. -/
lemma prod_primes_dvd {M : Finset ℕ} {N : ℕ} (hprime : ∀ q ∈ M, q.Prime)
    (hdvd : ∀ q ∈ M, q ∣ N) : (∏ q ∈ M, q) ∣ N := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert q M hq ih =>
    rw [Finset.prod_insert hq]
    have hqp := hprime q (Finset.mem_insert_self q M)
    have hcop : Nat.Coprime q (∏ s ∈ M, s) :=
      Nat.coprime_prod_right_iff.mpr fun s hs =>
        (Nat.coprime_primes hqp (hprime s (Finset.mem_insert_of_mem hs))).mpr
          (fun heq => hq (heq ▸ hs))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q M))
      (ih (fun s hs => hprime s (Finset.mem_insert_of_mem hs))
        (fun s hs => hdvd s (Finset.mem_insert_of_mem hs)))

/-- Quadratic 2-adic budget for distinct simple Mersenne primes `q > 3` in `S`. -/
lemma mersenne_quad_budget {a c : ℕ} {S M : Finset ℕ} (ha : 0 < a) (hc : Odd c) (hMS : M ⊆ S)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hM : ∀ q ∈ M, 3 < q ∧ ordCompl[2] (1 + q) = 1) :
    M.card ^ 2 + 2 * M.card ≤ a + 1 := by
  let f : ℕ → ℕ := fun q => (1 + q).factorization 2
  have hinj : Set.InjOn f (M : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    have h1 := (mersenne_exponent_odd_ge_three (hS q₁ (hMS hq₁)).1 (hM q₁ hq₁).1 (hM q₁ hq₁).2).2.2
    have h2 := (mersenne_exponent_odd_ge_three (hS q₂ (hMS hq₂)).1 (hM q₂ hq₂).1 (hM q₂ hq₂).2).2.2
    have : 1 + q₁ = 1 + q₂ := by rw [← h1, ← h2]; exact congrArg (2 ^ ·) hfeq
    omega
  have hE_prop : ∀ k ∈ M.image f, 3 ≤ k ∧ Odd k := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    have h := mersenne_exponent_odd_ge_three (hS q (hMS hq)).1 (hM q hq).1 (hM q hq).2
    exact ⟨h.1, h.2.1⟩
  have hquad : M.card ^ 2 + 2 * M.card ≤ ∑ q ∈ M, f q := by
    have h1 := sum_odd_ge_three (M.image f) hE_prop
    rw [Finset.card_image_of_injOn hinj, Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)] at h1
    exact h1
  have hdvd_prod : (∏ q ∈ M, (1 + q)) ∣ 2 * (2 ^ a * c) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact (Finset.prod_dvd_prod_of_subset M S (fun q => 1 + q) hMS).trans (dvd_mul_left _ _)
  have hprodM_ne0 : (∏ q ∈ M, (1 + q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprodS_ne0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hrhs_ne0 : 2 * (2 ^ a * c) * (∏ p ∈ S, p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0
  have hval_le := (Nat.factorization_le_iff_dvd hprodM_ne0 hrhs_ne0).mpr hdvd_prod 2
  have hlhs_val : (∏ q ∈ M, (1 + q)).factorization 2 = ∑ q ∈ M, f q := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2S : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro hd
    obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hd
    have hp2 : p = 2 := ((hS p hp).1.dvd_iff_eq Nat.prime_two.ne_one).mp h2p
    subst hp2
    have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
    exact (hS 2 hp).2 h2b
  have hrhs_val : (2 * (2 ^ a * c) * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0,
      Nat.factorization_mul (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'),
      Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.factorization_eq_zero_of_not_dvd h2S]
    omega
  rw [hlhs_val, hrhs_val] at hval_le
  exact hquad.trans hval_le

/-- If an odd prime `p` divides `2 ^ a + 1` with `a > 0`, then `2 ^ (a.factorization 2 + 1) ∣ p - 1`. -/
lemma seed_two_adic_congr {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0)
    (hdvd : p ∣ 2 ^ a + 1) : 2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2a_mod : (2 : ZMod p) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) this
    omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2z : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    exact h2_ne0 h2z
  set d := orderOf (2 : ZMod p)
  have hd_dvd_2a : d ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h2a_mod]
    ring
  have hd_not_dvd_a : ¬ d ∣ a := by
    intro h
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    exact hneg1_ne1 (h2a_mod.symm.trans h1)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_2a (by omega)
  have hd_dvd_pm1 : d ∣ p - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one h2_ne0
  have hd_val_ge : a.factorization 2 + 1 ≤ d.factorization 2 := by
    by_contra! hlt
    have hle : d.factorization 2 ≤ a.factorization 2 := by omega
    apply hd_not_dvd_a
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' ha]
    intro r
    by_cases hr2 : r = 2
    · subst hr2; exact hle
    · have h := (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd_2a r
      rw [Nat.factorization_mul (by decide) ha, Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hr2), zero_add] at h
      exact h
  exact ((Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').mpr hd_val_ge).trans hd_dvd_pm1

/-- Any large prime `p ∈ S` (`c + 1 < p`) either divides `2 ^ a + 1` or divides `1 + y` for some
strictly larger prime `y ∈ S`. -/
lemma large_parent_source {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hpS : p ∈ S) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c) (hp_big : c + 1 < p)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    p ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, p < y ∧ p ∣ 1 + y := by
  have hp := (hS p hpS).1
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (hS 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hd : p ∣ (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) _
  rcases hp.dvd_mul.mp hd with hu | hprod
  · left
    obtain ⟨q, _, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hu
    have hfac : (2 ^ a * c).factorization q = (if 2 = q then a else 0) + c.factorization q := by
      rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne',
        Nat.prime_two.factorization_pow, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hq2 : 2 = q
    · subst hq2
      have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
      rw [hfac, if_pos rfl, Nat.factorization_eq_zero_of_not_dvd h2c, add_zero, Nat.add_comm] at hpq
      exact hpq
    · exfalso
      rw [hfac, if_neg hq2, zero_add] at hpq
      have hle_c : q ^ c.factorization q ≤ c := Nat.ordProj_le q hc.pos.ne'
      have hle_p := Nat.le_of_dvd (by omega : 0 < 1 + q ^ c.factorization q) hpq
      omega
  · right
    obtain ⟨y, hyS, hpy⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
    have hy := (hS y hyS).1
    have hy2 : y ≠ 2 := by
      rintro rfl
      exact (hS 2 hyS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    have hlt : p < y := by
      obtain ⟨k, hk⟩ := hpy
      have hk2 : 2 ≤ k := by
        by_contra! hklt
        interval_cases k
        · omega
        · have hop := hp.odd_of_ne_two hp2
          have hoy := hy.odd_of_ne_two hy2
          obtain ⟨i, hi⟩ := hop
          obtain ⟨j, hj⟩ := hoy
          omega
      have := Nat.mul_le_mul_left p hk2
      have := hp.two_le
      omega
    exact ⟨y, hyS, hlt, hpy⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨L1, hL1⟩ := h1 c hc hpow
  obtain ⟨L2, hL2⟩ := h2 c hc hpow
  refine ⟨max (c + 3) (max L1 L2), ?_⟩
  intro a S b u ha hS4 hSu hS hbal p hpS
  set M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
  by_cases hsmall : p ≤ c + 1
  · have hsub : M ⊆ Finset.range (c + 3) := fun q hq => by
      have hqp := (Finset.mem_filter.mp hq).2.2.2
      have hle := Nat.le_of_dvd (by omega) hqp
      exact Finset.mem_range.mpr (by omega)
    exact ((Finset.card_le_card hsub).trans (by simp)).trans (le_max_left _ _)
  · have hp_big : c + 1 < p := by omega
    have hprod_dvd : (∏ q ∈ M, q) ∣ 1 + p :=
      prod_primes_dvd (fun q hq => (hS q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => (Finset.mem_filter.mp hq).2.2.2)
    have hquad : M.card ^ 2 + 2 * M.card ≤ a + 1 :=
      mersenne_quad_budget (by omega) hc (Finset.filter_subset _ _) hS hbal
        (fun q hq => ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2.1⟩)
    rcases large_parent_source (by omega) hc hpS hS hp_big hbal with hseed | hsup
    · have hp2 : p ≠ 2 := by
        rintro rfl
        exact (hS 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
      have hcongr := seed_two_adic_congr (hS p hpS).1 hp2 (by omega) hseed
      exact (hL1 a S ha hS4 hSu hS hbal p hpS hp_big hseed hcongr hprod_dvd hquad).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hL2 a S ha hS4 hSu hS hbal p hpS hp_big hsup hprod_dvd hquad).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2
