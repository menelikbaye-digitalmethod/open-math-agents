import OMAReductions.R_opg_giugas_conjecture_on_primality_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree

/-!
Reduce the original power sum modulo each prime divisor. A full residue
block has sum zero unless the exponent is divisible by p - 1, when it has
sum -1. Thus each prime divisor p must satisfy p - 1 ∣ n - 1 and n/p ≡ 1
modulo p. For squarefree n the second condition makes the sum of the
cofactors congruent to one modulo n. The two remaining cases distinguish
whether the integer (sum of the cofactors - 1) / n equals one or exceeds it.
Bounding the prime reciprocals above 23 by 1/23 gives respective minimum
factor counts of 9 and 32.
-/
namespace OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1

open Finset

private theorem residue_block {p e : ℕ} [Fact p.Prime] (he : e ≠ 0) :
    (∑ j ∈ range p, (j : ZMod p)^e) = if p-1 ∣ e then -1 else 0 := by
  classical
  have hp := Fact.out (p := p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let emb : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, Units.val_injective⟩
  have image : univ.map emb = univ.erase 0 := by
    ext x
    simpa only [mem_map, mem_univ, true_and, mem_erase, and_true, IsUnit, emb, Function.Embedding.coeFn_mk]
      using (isUnit_iff_ne_zero : IsUnit x ↔ x ≠ 0)
  have rep (j : Fin p) : ZMod.finEquiv p j = (j.val : ZMod p) := by
    rw [← ZMod.natCast_zmod_val (ZMod.finEquiv p j)]
    congr 1
    cases p with
    | zero => exact Fin.elim0 j
    | succ p => rfl
  calc
    (∑ j ∈ range p, (j : ZMod p)^e) =
        ∑ x : ZMod p, x^e := by
      rw [← Fin.sum_univ_eq_sum_range, ← (ZMod.finEquiv p).toEquiv.sum_comp]
      exact sum_congr rfl (fun j _ => congrArg (· ^ e) (rep j).symm)
    _ = ∑ x ∈ univ.erase (0 : ZMod p), x^e := by
      rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), zero_pow he, add_zero]
    _ = ∑ x : (ZMod p)ˣ, ((x^e : (ZMod p)ˣ) : ZMod p) := by
      simp [← image, emb]
    _ = _ := by simpa [ZMod.card] using FiniteField.sum_pow_units (ZMod p) e

private theorem blocks (p m e : ℕ) :
    (∑ j ∈ range (m*p), (j : ZMod p)^e) =
      (m : ZMod p) * ∑ j ∈ range p, (j : ZMod p)^e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact sum_congr rfl (fun j _ => by simp [Nat.cast_add, Nat.cast_mul])

private theorem local_conditions {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (h : (∑ j ∈ Icc 1 (n-1), (j : ZMod n)^(n-1)) = -1) :
    (p-1) ∣ (n-1) ∧ (n/p) % p = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have he : n-1 ≠ 0 := by omega
  let f := ZMod.castHom hd (ZMod p)
  have h' : (∑ j ∈ Icc 1 (n-1), (j : ZMod p)^(n-1)) = -1 := by
    simpa only [map_sum, map_pow, map_natCast, map_neg, map_one] using congrArg f h
  have cover : Icc 1 (n-1) = (range n).erase 0 := by
    ext j
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  have hrange : (∑ j ∈ range n, (j : ZMod p)^(n-1)) = -1 := by
    rw [← sum_erase_add _ _ (mem_range.mpr (by omega : 0 < n)),
      Nat.cast_zero, zero_pow he, add_zero]
    simpa only [cover] using h'
  have htotal : ((n/p : ℕ) : ZMod p) * (if p-1 ∣ n-1 then -1 else 0) = -1 := by
    rw [← residue_block he, ← blocks, Nat.div_mul_cancel hd]
    exact hrange
  by_cases hdvd : p-1 ∣ n-1
  · rw [if_pos hdvd, mul_neg, mul_one, neg_inj] at htotal
    refine ⟨hdvd, ?_⟩
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at htotal
    rwa [Nat.mod_eq_of_lt hp.one_lt] at htotal
  · simp [hdvd] at htotal

private def CofactorSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n/p

private theorem cofactor_congruence {n : ℕ} (hsq : Squarefree n)
    (hbig : 2 ≤ CofactorSum n) (hloc : ∀ p ∈ n.primeFactors, (n/p) % p = 1) :
    n ∣ CofactorSum n-1 := by
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hsq]
  rw [Nat.prod_primeFactors_dvd_iff (by omega : CofactorSum n-1 ≠ 0)]
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  apply hqp.mem_primeFactors _ (by omega)
  have hterm (p : ℕ) (hp : p ∈ n.primeFactors) (hne : p ≠ q) : q ∣ n/p := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hq' : q ∣ (n/p)*p := (Nat.div_mul_cancel hd).symm ▸ Nat.dvd_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp hq' with h | h
    · exact h
    · exact (hne (((Nat.prime_of_mem_primeFactors hp).dvd_iff_eq hqp.ne_one).mp h)).elim
  have hone : ((CofactorSum n : ℕ) : ZMod q) = 1 := by
    unfold CofactorSum
    rw [Nat.cast_sum, sum_eq_single q]
    · rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
        hloc q hq, Nat.mod_eq_of_lt hqp.one_lt]
    · intro p hp hne
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (hterm p hp hne)
    · exact fun h => (h hq).elim
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub (by omega : 1 ≤ CofactorSum n), Nat.cast_one, hone, sub_self])

private theorem odd_composite {n : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n)
    (hnp : ¬ n.Prime) (hloc : ∀ p : ℕ, p.Prime → p ∣ n → (p-1) ∣ (n-1)) :
    Odd n := by
  apply Nat.odd_iff.mpr
  by_contra! h
  have he : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hmul := Nat.div_mul_cancel he
  have hne : n/2 ≠ 1 := by
    intro heq
    apply hnp
    have hn' : n = 2 := by omega
    simpa [hn'] using Nat.prime_two
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hne
  have hqne : q ≠ 2 := by
    rintro rfl
    have h4 : 2*2 ∣ n := hmul ▸ Nat.mul_dvd_mul_right hqd 2
    exact (by decide : ¬ (2 : ℕ) ∣ 1) (isUnit_iff_dvd_one.mp (hsq 2 h4))
  have hmod : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hqne
  have hq' : q ∣ n := hqd.trans (Nat.div_dvd_of_dvd he)
  have heven : 2 ∣ q-1 := Nat.dvd_iff_mod_eq_zero.mpr (by have := hq.two_le; omega)
  have := Nat.dvd_iff_mod_eq_zero.mp (heven.trans (hloc q hq hq'))
  omega

private def smallOddPrimes : Finset ℕ := {3,5,7,11,13,17,19}

private def extraReciprocal (p : ℕ) : ℚ :=
  if p ∈ smallOddPrimes then 1/(p:ℚ) - 1/23 else 0

private theorem cofactor_upper {n c b : ℕ} (hn : Odd n) (hc : n.primeFactors.card ≤ c)
    (hb : (c:ℚ)/23 + ∑ p ∈ smallOddPrimes, extraReciprocal p ≤ b) :
    CofactorSum n ≤ b*n := by
  have lower (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_contra! h
    have htwo : p = 2 := by have := hprime.two_le; omega
    subst p
    have ho := Nat.odd_iff.mp hn
    have he := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mem_primeFactors hp)
    omega
  have bound (p : ℕ) (hp : p ∈ n.primeFactors) :
      1/(p:ℚ) ≤ 1/23 + extraReciprocal p := by
    unfold extraReciprocal
    split_ifs with h
    · linarith
    · have hp23 : 23 ≤ p := by
        by_contra! hlt
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hmin := lower p hp
        apply h
        interval_cases p <;> first
          | decide
          | exact False.elim ((show ¬ Nat.Prime _ from by decide) hprime)
      rw [add_zero]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp23)
  have extras :
      (∑ p ∈ n.primeFactors, extraReciprocal p) ≤ ∑ p ∈ smallOddPrimes, extraReciprocal p := by
    calc
      _ = ∑ p ∈ n.primeFactors.filter (· ∈ smallOddPrimes), extraReciprocal p := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p _
        by_cases h : p ∈ smallOddPrimes <;> simp [extraReciprocal, h]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
        intro p hp _
        rw [extraReciprocal, if_pos hp]
        have hp₀ : 0 < p := by
          simp [smallOddPrimes] at hp
          omega
        have hp₂₃ : p ≤ 23 := by
          simp [smallOddPrimes] at hp
          omega
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast hp₀) (by exact_mod_cast hp₂₃))
  have hsum : (∑ p ∈ n.primeFactors, 1/(p:ℚ)) ≤ b := by
    calc
      _ ≤ ∑ p ∈ n.primeFactors, (1/23 + extraReciprocal p) :=
        sum_le_sum (fun p hp => bound p hp)
      _ = (n.primeFactors.card:ℚ)/23 + ∑ p ∈ n.primeFactors, extraReciprocal p := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        ring
      _ ≤ (c:ℚ)/23 + ∑ p ∈ smallOddPrimes, extraReciprocal p :=
        add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num)) extras
      _ ≤ b := hb
  have hdiv : (CofactorSum n : ℚ) ≤ (n:ℚ) * ∑ p ∈ n.primeFactors, 1/(p:ℚ) := by
    rw [CofactorSum, Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    rw [mul_one_div]
    apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_mem_primeFactors hp)).mpr
    exact_mod_cast Nat.div_mul_le_self n p
  exact_mod_cast hdiv.trans (mul_comm (n:ℚ) (b:ℚ) ▸ mul_le_mul_of_nonneg_left hsum (by positivity))


/-- An odd squarefree composite of cofactor index one cannot satisfy both prime-local conditions. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree n → ¬ n.Prime → Odd n →
    9 ≤ n.primeFactors.card → (∑ p ∈ n.primeFactors, n/p) = n+1 →
    (∀ p : ℕ, p.Prime → p ∣ n → (p-1) ∣ (n-1) ∧ (n/p) % p = 1) → False

/-- The analogous exclusion for cofactor index at least two. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree n → ¬ n.Prime → Odd n →
    32 ≤ n.primeFactors.card →
    let S := ∑ p ∈ n.primeFactors, n/p
    2*n+1 ≤ S → n ∣ S-1 →
    (∀ p : ℕ, p.Prime → p ∣ n → (p-1) ∣ (n-1) ∧ (n/p) % p = 1) → False

theorem main : H1 → H2 → OMA.R_opg_giugas_conjecture_on_primality_R1.H2 := by
  intro h₁ h₂ n hn hsq ht
  by_contra hnp
  have localFacts p (hp : p.Prime) (hd : p ∣ n) := local_conditions hn hp hd ht
  have odd := odd_composite hn hsq hnp (fun p hp hd => (localFacts p hp hd).1)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hmem := hp.mem_primeFactors hpd (by omega : n ≠ 0)
  have hpdiv : 2 ≤ n/p := by
    have he := Nat.div_mul_cancel hpd
    by_contra! hl
    interval_cases n/p
    · omega
    · exact hnp (by simpa [show n = p by omega] using hp)
  have hsum : 2 ≤ CofactorSum n :=
    hpdiv.trans (single_le_sum (f := fun p => n/p) (fun _ _ => Nat.zero_le _) hmem)
  have hdvd := cofactor_congruence hsq hsum
    (fun q hq => (localFacts q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).2)
  obtain ⟨d, hd⟩ := hdvd
  have hdpos : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    rw [this, mul_zero] at hd
    omega
  by_cases h : d = 1
  · have hS : CofactorSum n = n+1 := by
      rw [h, mul_one] at hd
      omega
    have many : 9 ≤ n.primeFactors.card := by
      by_contra! hm
      have hu := cofactor_upper (c := 8) (b := 1) odd (by omega) (by
        norm_num [smallOddPrimes, extraReciprocal, Finset.sum_insert])
      omega
    exact h₁ n hn hsq hnp odd many hS localFacts
  · have hS : 2*n+1 ≤ CofactorSum n := by
      have hD : 2 ≤ d := by omega
      have := Nat.mul_le_mul_left n hD
      omega
    have many : 32 ≤ n.primeFactors.card := by
      by_contra! hm
      have hu := cofactor_upper (c := 31) (b := 2) odd (by omega) (by
        norm_num [smallOddPrimes, extraReciprocal, Finset.sum_insert])
      omega
    exact h₂ n hn hsq hnp odd many hS ⟨d,hd⟩ localFacts

end OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1

