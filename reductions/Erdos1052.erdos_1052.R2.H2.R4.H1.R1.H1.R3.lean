import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1
import Mathlib

/-!
For any odd n, every prime divisor p of n contributes to the 3-adic
valuation of T(2^n + 1): primes p with p % 3 = 1 contribute at least 1
via quadratic reciprocity and the 3 mod 8 shift law, while p = 3 and
primes p % 3 = 2 contribute at least v_p(n) via the mod-3 lifting steps.

Applying H1 to n = 2^k - 1 bounds both the prime-factor count of 2^k - 1
and the multiplicity of every prime p not congruent to 1 mod 3 dividing
2^k - 1 by v_3(B). Elementary divisibility and mod-q^2 lifting on
2^(q^a) - 1 then transfer this bound to k itself, forcing both omega(k)
and v_q(k) for every prime q to be at most v_3(B).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R3

def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ n : ℕ, Odd n →
      1 + (∑ p ∈ n.primeFactors,
        if p % 3 = 1 then 1 else n.factorization p) ≤
      (T (2^n + 1)).factorization 3

def H2 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ A B : ℕ, {k : ℕ | let x := 2^(2^k : ℕ)+1
      let y := 2^(2^k-1 : ℕ)+1
      Nat.Prime x ∧ 2^(T y).factorization 2 ≤ A * x ∧
        (∀ r, Nat.Prime r → r ≠ 2 →
          (T y).factorization r ≤ 1 + B.factorization r) ∧
        (2^k - 1).primeFactors.card ≤ B.factorization 3 ∧
        (∀ p, Nat.Prime p → p % 3 ≠ 1 →
          (2^k - 1).factorization p ≤ B.factorization 3) ∧
        k.primeFactors.card ≤ B.factorization 3 ∧
        (∀ q, Nat.Prime q → k.factorization q ≤ B.factorization 3)}.Finite

theorem sub_one_dvd_pow_sub_one (a m : ℕ) : a - 1 ∣ a ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have h1 : 1 ≤ a := Nat.pos_of_ne_zero ha
    have h2 : 1 ≤ a ^ m := Nat.one_le_pow m a h1
    have hsplit : a ^ (m + 1) - 1 = a * (a ^ m - 1) + (a - 1) := by
      rw [pow_succ']
      have h3 : 1 ≤ a * a ^ m := by nlinarith
      zify [h1, h2, h3]
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)

theorem two_pow_sub_one_dvd {d k : ℕ} (h : d ∣ k) : 2 ^ d - 1 ∣ 2 ^ k - 1 := by
  obtain ⟨m, rfl⟩ := h
  rw [pow_mul]
  exact sub_one_dvd_pow_sub_one (2 ^ d) m

theorem gcd_sub_left_aux {a b : ℕ} (h : b ≤ a) : Nat.gcd a b = Nat.gcd (a - b) b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right a b)
    exact (Nat.dvd_add_left (Nat.gcd_dvd_right a b)).mp
      (by rw [Nat.sub_add_cancel h]; exact Nat.gcd_dvd_left a b)
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (a - b) b)
    have hadd := dvd_add (Nat.gcd_dvd_left (a - b) b) (Nat.gcd_dvd_right (a - b) b)
    rwa [Nat.sub_add_cancel h] at hadd

theorem prime_dvd_two_pow_sub_one_gcd {p a b : ℕ} (hp : p.Prime)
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

theorem card_primeFactors_le_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    k.primeFactors.card ≤ (2 ^ k - 1).primeFactors.card := by
  let f : ℕ → ℕ := fun q => (2 ^ q - 1).minFac
  have hne0 : 2 ^ k - 1 ≠ 0 := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hmaps : ∀ q ∈ k.primeFactors, f q ∈ (2 ^ k - 1).primeFactors := by
    intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqne1 : 2 ^ q - 1 ≠ 1 := by
      have : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hqp.two_le
      omega
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hqne1, (Nat.minFac_dvd _).trans (two_pow_sub_one_dvd hqd), hne0⟩
  have hinj : (k.primeFactors : Set ℕ).InjOn f := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    have hp₁ := (Nat.mem_primeFactors.mp hq₁).1
    have hp₂ := (Nat.mem_primeFactors.mp hq₂).1
    have hq₁ne1 : 2 ^ q₁ - 1 ≠ 1 := by
      have : 2 ^ 2 ≤ 2 ^ q₁ := Nat.pow_le_pow_right (by decide) hp₁.two_le
      omega
    have hrp : (f q₁).Prime := Nat.minFac_prime hq₁ne1
    have hd₁ : f q₁ ∣ 2 ^ q₁ - 1 := Nat.minFac_dvd _
    have hd₂ : f q₁ ∣ 2 ^ q₂ - 1 := heq ▸ Nat.minFac_dvd _
    have hgcd : Nat.gcd q₁ q₂ = 1 := (Nat.coprime_primes hp₁ hp₂).mpr hne
    have hd1 := prime_dvd_two_pow_sub_one_gcd hrp hd₁ hd₂
    rw [hgcd] at hd1
    exact hrp.not_dvd_one (by simpa using hd1)
  exact Finset.card_le_card_of_injOn f hmaps hinj

theorem mul_geom_sum_eq_pow_sub_one {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    (M - 1) * (∑ j ∈ Finset.range n, M ^ j) = M ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have h1 : 1 ≤ M ^ n := Nat.one_le_pow n M hM
    have h2 : 1 ≤ M ^ n * M := by nlinarith
    zify [hM, h1, h2]
    ring

theorem modEq_sum_range {m : ℕ} {f g : ℕ → ℕ} (n : ℕ)
    (h : ∀ j < n, f j ≡ g j [MOD m]) :
    (∑ j ∈ Finset.range n, f j) ≡ (∑ j ∈ Finset.range n, g j) [MOD m] := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h n (by omega))

theorem two_mul_sum_range (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, j = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring

theorem pow_modEq_linear_of_dvd {M q : ℕ} (hM : 1 ≤ M) (hq : q ∣ M - 1) (j : ℕ) :
    M ^ j ≡ 1 + j * (M - 1) [MOD q ^ 2] := by
  obtain ⟨s, hs⟩ := hq
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    have hM_eq : M = 1 + q * s := by omega
    have hstep := ih.mul_right M
    rw [← pow_succ] at hstep
    have hexp : (1 + j * (M - 1)) * M = (1 + (j + 1) * (M - 1)) + q ^ 2 * (j * s * s) := by
      rw [hs, hM_eq]
      ring
    rw [hexp] at hstep
    have hzero : q ^ 2 * (j * s * s) ≡ 0 [MOD q ^ 2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (q ^ 2) _)
    exact hstep.trans (by simpa only [add_zero] using (Nat.ModEq.refl _).add hzero)

theorem prime_pow_le_card_primeFactors_two_pow_sub_one {q : ℕ} (hq : q.Prime) (a : ℕ) :
    a ≤ (2 ^ (q ^ a) - 1).primeFactors.card := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hqa1 : 1 ≤ q ^ (a + 1) := Nat.one_le_pow _ _ hq.pos
    have hne0 : 2 ^ (q ^ (a + 1)) - 1 ≠ 0 := by
      have : 2 ^ 1 ≤ 2 ^ (q ^ (a + 1)) := Nat.pow_le_pow_right (by decide) hqa1
      omega
    have hdvd_prev : 2 ^ (q ^ a) - 1 ∣ 2 ^ (q ^ (a + 1)) - 1 :=
      two_pow_sub_one_dvd (pow_dvd_pow q (Nat.le_succ a))
    have hsub : (2 ^ (q ^ a) - 1).primeFactors ⊆ (2 ^ (q ^ (a + 1)) - 1).primeFactors := by
      intro r hr
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      exact Nat.mem_primeFactors.mpr ⟨hrp, hrd.trans hdvd_prev, hne0⟩
    suffices hnew : ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ (q ^ (a + 1)) - 1 ∧ ¬ r ∣ 2 ^ (q ^ a) - 1 by
      obtain ⟨r, hrp, hr1, hr2⟩ := hnew
      have hr_mem : r ∈ (2 ^ (q ^ (a + 1)) - 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hr1, hne0⟩
      have hr_nmem : r ∉ (2 ^ (q ^ a) - 1).primeFactors := fun h =>
        hr2 (Nat.mem_primeFactors.mp h).2.1
      have hsub' : insert r (2 ^ (q ^ a) - 1).primeFactors ⊆ (2 ^ (q ^ (a + 1)) - 1).primeFactors :=
        Finset.insert_subset hr_mem hsub
      have hcard := Finset.card_le_card hsub'
      rw [Finset.card_insert_of_notMem hr_nmem] at hcard
      omega
    by_cases hq2 : q = 2
    · subst hq2
      let F := 2 ^ (2 ^ a) + 1
      have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      have h2pow : 2 ≤ 2 ^ (2 ^ a) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h2a_pos
        simpa using this
      have hFne1 : F ≠ 1 := by dsimp [F]; omega
      let r := F.minFac
      have hrp : r.Prime := Nat.minFac_prime hFne1
      have hrF : r ∣ F := Nat.minFac_dvd F
      have hprod : (2 ^ (2 ^ a) - 1) * F = 2 ^ (2 ^ (a + 1)) - 1 := by
        have hpow : 2 ^ (2 ^ (a + 1)) = (2 ^ (2 ^ a)) ^ 2 := by rw [pow_succ, pow_mul]
        have h1 : 1 ≤ 2 ^ (2 ^ a) := by omega
        have h2 : 1 ≤ 2 ^ (2 ^ (a + 1)) := Nat.one_le_pow _ 2 (by decide)
        dsimp [F]
        zify [h1, h2] at hpow ⊢
        linear_combination -hpow
      refine ⟨r, hrp, hrF.trans ⟨2 ^ (2 ^ a) - 1, by rw [mul_comm, hprod]⟩, ?_⟩
      intro hrd
      have hsum2 : (2 ^ (2 ^ a) - 1) + 2 = F := by dsimp [F]; omega
      have hr2 : r ∣ 2 := (Nat.dvd_add_right hrd).mp (hsum2 ▸ hrF)
      have heq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2
      have h2dvd : 2 ∣ 2 ^ (2 ^ a) := dvd_pow_self 2 (by omega)
      rw [heq2] at hrF
      dsimp [F] at hrF
      omega
    · cases a with
      | zero =>
        have hne1 : 2 ^ q - 1 ≠ 1 := by
          have : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq.two_le
          omega
        refine ⟨(2 ^ q - 1).minFac, Nat.minFac_prime hne1, by simpa using Nat.minFac_dvd (2 ^ q - 1), ?_⟩
        simpa using (Nat.minFac_prime hne1).not_dvd_one
      | succ a =>
        let M := 2 ^ (q ^ (a + 1))
        let C := ∑ j ∈ Finset.range q, M ^ j
        have hM1_le : 1 ≤ M := Nat.one_le_pow _ 2 (by decide)
        have hfac : (M - 1) * C = 2 ^ (q ^ (a + 2)) - 1 := by
          have hpow : 2 ^ (q ^ (a + 2)) = M ^ q := by
            dsimp only [M]
            rw [pow_succ, pow_mul]
          rw [hpow]
          exact mul_geom_sum_eq_pow_sub_one hM1_le q
        have hCdvd : C ∣ 2 ^ (q ^ (a + 2)) - 1 := ⟨M - 1, by rw [mul_comm, hfac]⟩
        have hq_le_qa : q ≤ q ^ (a + 1) := by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ (a + 1) := Nat.pow_le_pow_right hq.pos (by omega)
        have hq_lt_M : q < M := lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by decide) hq_le_qa)
        have hM_le_C : M ≤ C := by
          simpa only [pow_one] using Finset.single_le_sum (f := fun j => M ^ j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hq.one_lt)
        have hq_lt_C : q < C := lt_of_lt_of_le hq_lt_M hM_le_C
        have hr_dvd_q : ∀ r, r ∣ M - 1 → r ∣ C → r ∣ q := by
          intro r hr1 hrC
          have hM1 : M ≡ 1 [MOD r] := by
            have h0 : M - 1 ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr hr1
            simpa [Nat.sub_add_cancel hM1_le] using h0.add_right 1
          have hCmod : C ≡ q [MOD r] := by
            have hsum := modEq_sum_range q (fun j _ => by simpa only [one_pow] using hM1.pow j)
            simpa [C] using hsum
          exact Nat.modEq_zero_iff_dvd.mp (hCmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hrC))
        by_cases hqM : q ∣ M - 1
        · obtain ⟨t, ht⟩ := hq.odd_of_ne_two hq2
          obtain ⟨s, hs⟩ := hqM
          have hsum_j : ∑ j ∈ Finset.range q, j = q * t := by
            have h2 := two_mul_sum_range q
            have hsub : q - 1 = 2 * t := by omega
            rw [hsub] at h2
            have hmul : 2 * ∑ j ∈ Finset.range q, j = 2 * (q * t) := by rw [h2]; ring
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
          have hC_mod_q2 : C ≡ q [MOD q ^ 2] := by
            have hsum := modEq_sum_range q (fun j _ => pow_modEq_linear_of_dvd hM1_le ⟨s, hs⟩ j)
            have hrhs : ∑ j ∈ Finset.range q, (1 + j * (M - 1)) = q + q ^ 2 * (t * s) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
                mul_one, ← Finset.sum_mul, hsum_j, hs]
              ring
            rw [hrhs] at hsum
            have hzero : q ^ 2 * (t * s) ≡ 0 [MOD q ^ 2] :=
              Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (q ^ 2) _)
            exact hsum.trans (by simpa only [add_zero] using (Nat.ModEq.refl q).add hzero)
          have hq_lt_q2 : q < q ^ 2 := by nlinarith [hq.two_le]
          have hC_rem : C % q ^ 2 = q := by
            change C % q ^ 2 = q % q ^ 2 at hC_mod_q2
            rw [hC_mod_q2, Nat.mod_eq_of_lt hq_lt_q2]
          have hq_dvd_C : q ∣ C := by
            have hdm := Nat.div_add_mod C (q ^ 2)
            rw [hC_rem] at hdm
            rw [← hdm, sq, mul_assoc]
            exact dvd_add (dvd_mul_right q _) (dvd_refl q)
          have hnq2_dvd_C : ¬ q ^ 2 ∣ C := by
            intro hd
            have := Nat.mod_eq_zero_of_dvd hd
            have := hq.pos
            omega
          let D := C / q
          have hqD : q * D = C := Nat.mul_div_cancel' hq_dvd_C
          have hD_ne1 : D ≠ 1 := by
            intro h1
            rw [h1, mul_one] at hqD
            omega
          have hnqD : ¬ q ∣ D := by
            intro hd
            apply hnq2_dvd_C
            rw [← hqD, sq]
            exact Nat.mul_dvd_mul_left q hd
          let r := D.minFac
          have hrp : r.Prime := Nat.minFac_prime hD_ne1
          have hrD : r ∣ D := Nat.minFac_dvd D
          have hrC : r ∣ C := hrD.trans ⟨q, by rw [mul_comm, hqD]⟩
          refine ⟨r, hrp, hrC.trans hCdvd, ?_⟩
          intro hrM
          have heq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hq).mp (hr_dvd_q r hrM hrC)
          exact hnqD (heq ▸ hrD)
        · have hCne1 : C ≠ 1 := by have := hq.two_le; omega
          let r := C.minFac
          have hrp : r.Prime := Nat.minFac_prime hCne1
          have hrC : r ∣ C := Nat.minFac_dvd C
          refine ⟨r, hrp, hrC.trans hCdvd, ?_⟩
          intro hrM
          have heq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hq).mp (hr_dvd_q r hrM hrC)
          exact hqM (heq ▸ hrM)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.H1 := by
  intro h1 h2 T hT2 hTstep A B
  apply (h2 T hT2 hTstep A B).subset
  intro k hk
  obtain ⟨hprime, htwo, hodd⟩ := hk
  refine ⟨hprime, htwo, hodd, ?_, ?_, ?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set n := 2 ^ k - 1 with hn_def
    have hn_odd : Odd n := by
      have hkpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
      exact ⟨2 ^ (k - 1) - 1, by dsimp [n]; omega⟩
    have hv3 := h1 T hT2 hTstep n hn_odd
    have hb3 := hodd 3 Nat.prime_three (by decide)
    have hsum : ∑ p ∈ n.primeFactors, (if p % 3 = 1 then 1 else n.factorization p) ≤
        B.factorization 3 := by omega
    have hle : n.primeFactors.card ≤
        ∑ p ∈ n.primeFactors, (if p % 3 = 1 then 1 else n.factorization p) := by
      calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun p hp => by
          split_ifs
          · exact le_rfl
          · obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hp
            exact (hpp.dvd_iff_one_le_factorization hn0).mp hpd
    exact hle.trans hsum
  · intro p hp hp3
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set n := 2 ^ k - 1 with hn_def
    have hn_odd : Odd n := by
      have hkpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
      exact ⟨2 ^ (k - 1) - 1, by dsimp [n]; omega⟩
    by_cases hpd : p ∣ n
    · have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn_odd.pos.ne'⟩
      have hv3 := h1 T hT2 hTstep n hn_odd
      have hb3 := hodd 3 Nat.prime_three (by decide)
      have hsingle := Finset.single_le_sum
        (f := fun r => if r % 3 = 1 then 1 else n.factorization r) (fun _ _ => Nat.zero_le _) hp_mem
      simp only [if_neg hp3] at hsingle
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set n := 2 ^ k - 1 with hn_def
    have hn_odd : Odd n := by
      have hkpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
      exact ⟨2 ^ (k - 1) - 1, by dsimp [n]; omega⟩
    have hv3 := h1 T hT2 hTstep n hn_odd
    have hb3 := hodd 3 Nat.prime_three (by decide)
    have hle : n.primeFactors.card ≤
        ∑ p ∈ n.primeFactors, (if p % 3 = 1 then 1 else n.factorization p) := by
      calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun p hp => by
          split_ifs
          · exact le_rfl
          · obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hp
            exact (hpp.dvd_iff_one_le_factorization hn0).mp hpd
    exact (card_primeFactors_le_two_pow_sub_one hkpos).trans (hle.trans (by omega))
  · intro q hq
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set n := 2 ^ k - 1 with hn_def
    have hn_odd : Odd n := by
      have hkpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
      exact ⟨2 ^ (k - 1) - 1, by dsimp [n]; omega⟩
    have hv3 := h1 T hT2 hTstep n hn_odd
    have hb3 := hodd 3 Nat.prime_three (by decide)
    have hle : n.primeFactors.card ≤
        ∑ p ∈ n.primeFactors, (if p % 3 = 1 then 1 else n.factorization p) := by
      calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun p hp => by
          split_ifs
          · exact le_rfl
          · obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hp
            exact (hpp.dvd_iff_one_le_factorization hn0).mp hpd
    have hdvd_k : q ^ k.factorization q ∣ k := Nat.ordProj_dvd k q
    have hdvd_n : 2 ^ (q ^ k.factorization q) - 1 ∣ n := two_pow_sub_one_dvd hdvd_k
    have hsub : (2 ^ (q ^ k.factorization q) - 1).primeFactors ⊆ n.primeFactors := by
      intro r hr
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      exact Nat.mem_primeFactors.mpr ⟨hrp, hrd.trans hdvd_n, hn_odd.pos.ne'⟩
    exact (prime_pow_le_card_primeFactors_two_pow_sub_one hq (k.factorization q)).trans
      ((Finset.card_le_card hsub).trans (hle.trans (by omega)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R3
