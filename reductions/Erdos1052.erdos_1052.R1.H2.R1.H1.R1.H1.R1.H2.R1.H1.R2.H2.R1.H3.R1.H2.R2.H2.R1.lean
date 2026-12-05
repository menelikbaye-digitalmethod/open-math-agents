import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2
import Mathlib.NumberTheory.Fermat

/-! A Fermat divisor outside 1 modulo five forces a composite odd divisor of the
unitary perfect number within three successive halves. A bound on the prime factors
of that divisor controls the Fermat level. At each remaining level it then suffices
to bound the first occurrence of each individual seed prime. -/
-- Credit: @csjune

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2 (fermat_to_pow_add_one)

private lemma component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp

private lemma binary_seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ (padicValNat 2 n) + 1 ∣ n := by
  have he : n.factorization 2 ≠ 0 := by rwa [Nat.factorization_def n Nat.prime_two, ← Nat.pos_iff_ne_zero]
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos he, hn.2.ne'⟩
  have ho : Odd (2 ^ (padicValNat 2 n) + 1) := (even_two.pow_of_ne_zero ha.ne').add_one
  apply ho.coprime_two_right.dvd_of_dvd_mul_left
  simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using component_dvd hn htwo

private lemma simple_exponent {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : n.factorization p ≤ 1 := by
  by_contra! h
  exact hp3 ((unique p).mp ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)

private lemma half_dvd {n q s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3)
    (hq : q.Prime) (hlarge : 3 < q) (hd : q ∣ n) (hhalf : q + 1 = 2 * s) : s ∣ n := by
  have lo := (hq.dvd_iff_one_le_factorization hn.2.ne').mp hd
  have hi := simple_exponent hn unique hq (by omega) (by omega)
  have he : n.factorization q = 1 := by omega
  have hb := component_dvd hn (Nat.mem_primeFactors.mpr ⟨hq, hd, hn.2.ne'⟩)
  rw [he, pow_one, Nat.add_comm, hhalf] at hb
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hb

private lemma bound_odd_divisor {n s B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) (he : n.factorization 3 = 11)
    (ho : Odd s) (hd : s ∣ n) (hs : ∀ r ∈ s.primeFactors, r ≤ B) :
    s ≤ B.factorial ^ 11 := by
  have hs0 := ho.pos.ne'
  have hf0 := (Nat.factorial_pos B).ne'
  apply Nat.le_of_dvd (pow_pos (Nat.factorial_pos B) _)
  apply (Nat.factorization_le_iff_dvd hs0 (pow_ne_zero _ hf0)).mp
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hz : s.factorization p = 0
  · simp [hz]
  have hp : p.Prime := by
    by_contra h
    exact hz (Nat.factorization_eq_zero_of_not_prime s h)
  have hpd := Nat.dvd_of_factorization_pos hz
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpd, hs0⟩
  have hm := (Nat.factorization_le_iff_dvd hs0 hn.2.ne').mpr hd p
  have hf := (hp.dvd_iff_one_le_factorization hf0).mp (Nat.dvd_factorial hp.pos (hs p hmem))
  by_cases hp3 : p = 3
  · subst p
    omega
  have hp2 : p ≠ 2 := fun eq => ho.not_two_dvd_nat (eq ▸ hpd)
  have := simple_exponent hn unique hp hp2 hp3
  omega

lemma fermat_factor_mod_five {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fermatNumber k ∧ p % 5 ≠ 1 := by
  have hfour : 4 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
  obtain ⟨c, hc⟩ := hfour
  have hres : Nat.fermatNumber k ≡ 2 [MOD 5] := by
    unfold Nat.fermatNumber
    rw [hc, pow_mul]
    have h : (2 ^ 4 : ℕ) ≡ 1 [MOD 5] := by decide
    simpa using (h.pow c).add (Nat.ModEq.refl 1)
  by_contra! hall
  have hprod : Nat.fermatNumber k ≡ 1 [MOD 5] := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.two_lt_fermatNumber k).ne_zero]
    have h := Nat.ModEq.prod (s := (Nat.fermatNumber k).primeFactors)
      (f := fun p => p ^ (Nat.fermatNumber k).factorization p) (g := fun _ => 1) (n := 5) (by
        intro p hp
        have hr : p ≡ 1 [MOD 5] := hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        simpa using hr.pow ((Nat.fermatNumber k).factorization p))
    simpa using h
  exact (by decide : ¬ (2 ≡ 1 [MOD 5])) (hres.symm.trans hprod)

private lemma five_avoids_prime {p : ℕ} (hp : p.Prime) (h : 5 < p) : ¬5 ∣ p := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp hd
  omega

/-- Follow prime successors until their first composite odd half. The factors
of a Fermat number are 1 modulo a large power of two. Modulo five the three
successive halves exhaust the remaining residues that can reach zero. -/
lemma forced_half {n k p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) (hk : 16 ≤ k)
    (hp : p.Prime) (hF : p ∣ Nat.fermatNumber k) (hr : p % 5 ≠ 1) (hpn : p ∣ n) :
    ∃ q s : ℕ, q.Prime ∧ q ∣ n ∧ (p = q ∨ p = 2 * q - 1 ∨ (2 * q - 1).Prime ∧ p = 4 * q - 3) ∧
      q + 1 = 2 * s ∧ Odd s ∧ 1 < s ∧ ¬s.Prime ∧ s ∣ n ∧ 2 ^ k ≤ 8 * s := by
  obtain ⟨c, hc⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) hp hF
  have hc0 : 0 < c := by
    by_contra! hz
    have := hp.two_le
    simp [show c = 0 by omega] at hc
    omega
  have hlower : 2 ^ k < p := by
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ k + 2)
    nlinarith only [hle, hc, Nat.mul_le_mul_right (2 ^ (k + 2)) hc0]
  have hpbig : 65536 < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hk) hlower
  obtain ⟨v, hv⟩ : 16 ∣ 2 ^ (k + 2) := Nat.pow_dvd_pow 2 (by omega : 4 ≤ k + 2)
  let b := c * v
  have hform : p = 16 * b + 1 := by rw [hc, hv]; dsimp [b]; ring
  have h1d : 8 * b + 1 ∣ n := half_dvd hn unique hp (by omega) hpn (by omega)
  by_cases h1 : (8 * b + 1).Prime
  · have h2d : 4 * b + 1 ∣ n := half_dvd hn unique h1 (by omega) h1d (by omega)
    by_cases h2 : (4 * b + 1).Prime
    · have h3d : 2 * b + 1 ∣ n := half_dvd hn unique h2 (by omega) h2d (by omega)
      have h3 : ¬(2 * b + 1).Prime := by
        intro h3p
        have z0 := five_avoids_prime hp (by omega)
        have z1 := five_avoids_prime h1 (by omega)
        have z2 := five_avoids_prime h2 (by omega)
        have z3 := five_avoids_prime h3p (by omega)
        have hb := Nat.mod_lt b (by decide : 0 < 5)
        interval_cases e : b % 5 <;> omega
      have hmiddle : (2 * (4 * b + 1) - 1).Prime := by
        rwa [show 2 * (4 * b + 1) - 1 = 8 * b + 1 by omega]
      exact ⟨_, _, h2, h2d, Or.inr (Or.inr ⟨hmiddle, by omega⟩), by omega,
        ⟨b, rfl⟩, by omega, h3, h3d, by omega⟩
    · exact ⟨_, _, h1, h1d, Or.inr (Or.inl (by omega)), by omega, ⟨2 * b, by omega⟩, by omega, h2, h2d, by omega⟩
  · exact ⟨p, _, hp, hpn, Or.inl rfl, by omega, ⟨4 * b, by omega⟩, by omega, h1, h1d, by omega⟩

/-- Bound the prime factors of the first composite odd half encountered below
a Fermat divisor outside 1 modulo 5. At most two prime half-steps precede it. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n k u p q s : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) → n.factorization 3 = 11 →
    5 ∣ n → 16 ≤ k → Odd u → padicValNat 2 n = 2 ^ k * u →
    p.Prime → p ∣ Nat.fermatNumber k → p % 5 ≠ 1 →
    q.Prime → q ∣ n → (p = q ∨ p = 2 * q - 1 ∨ (2 * q - 1).Prime ∧ p = 4 * q - 3) →
    q + 1 = 2 * s → Odd s → 1 < s → ¬s.Prime →
    ∀ r ∈ s.primeFactors, r ≤ B

/-- At a fixed Fermat level, bound the least odd index at which each
individual prime of the binary seed divides a seed at that level. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ T : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) → n.factorization 3 = 11 →
    5 ∣ n → 16 ≤ k → Odd u → padicValNat 2 n = 2 ^ k * u →
    ∀ p ∈ (2 ^ (padicValNat 2 n) + 1).primeFactors,
      ∃ j : ℕ, Odd j ∧ j ≤ T ∧ p ∣ 2 ^ (2 ^ k * j) + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2.H2 := by
  rintro ⟨B, hB⟩ hcover
  choose T hT using hcover
  let bound (k : ℕ) := (2 ^ (2 ^ k * T k) + 1).factorial ^ 11
  refine ⟨(Finset.range (8 * B.factorial ^ 11 + 1)).sup bound, ?_⟩
  intro n hn unique he _ _ _ h5 ha _ h16 _ _
  let a := padicValNat 2 n
  have ha0 : 0 < a := by dsimp [a]; omega
  obtain ⟨k, u, hu, hku⟩ := Nat.exists_eq_two_pow_mul_odd ha0.ne'
  have hk : 16 ≤ k := by
    have hfac : a.factorization 2 = k := by
      rw [hku, Nat.factorization_mul (by positivity) hu.pos.ne', Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat,
        add_zero]
    rw [← hfac]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization ha0.ne').mp h16
  have hdseed := binary_seed_dvd hn ha0
  have ho : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero ha0.ne').add_one
  obtain ⟨p, hp, hf, hr⟩ := fermat_factor_mod_five (k := k) (by omega)
  have hres : a % (2 * 2 ^ k) = 2 ^ k := by
    obtain ⟨j, hj⟩ := hu
    rw [hku, hj, show 2 ^ k * (2 * j + 1) = 2 * 2 ^ k * j + 2 ^ k by ring, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos k; omega)
  have hpn := dvd_trans (fermat_to_pow_add_one hres hf) hdseed
  obtain ⟨q, s, hq, hqn, hrel, hhalf, hodd, hs, hcomp, hsn, hks⟩ :=
    forced_half hn unique hk hp hf hr hpn
  have hsmall := bound_odd_divisor hn unique he hodd hsn
    (hB n k u p q s hn unique he h5 hk hu hku hp hf hr hq hqn hrel hhalf hodd hs hcomp)
  have hkr : k ∈ Finset.range (8 * B.factorial ^ 11 + 1) :=
    Finset.mem_range.mpr (by have := Nat.lt_pow_self (n := k) (by decide : 1 < 2); omega)
  apply Finset.le_sup_of_le (f := bound) hkr
  apply (Nat.lt_pow_self (n := a) (by decide : 1 < 2)).le.trans
  apply (Nat.le_succ _).trans
  apply bound_odd_divisor hn unique he ho hdseed
  intro r hrf
  obtain ⟨j, _, hj, hd⟩ := hT k n u hn unique he h5 hk hu hku r hrf
  apply (Nat.le_of_dvd (by positivity) hd).trans
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hj)) _

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2_H2_R1
