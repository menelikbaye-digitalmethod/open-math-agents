import OMAStatements.S_oeis_a060254

/-!
Charles R. Greathouse IV conjectured that the nth prime which is the sum of two
consecutive composite numbers is asymptotic to n log n. Florian Luca, Joël Ouaknine
and James Worrell give a simultaneous prime-pair bound in Theorem 5 of A Universal
Skolem Set of Positive Lower Density (MFCS 2022), sufficient for this conclusion.
Matteo Bordignon and Ethan Simpson Lee give a stronger general polynomial bound.
Here a finite sieve and the prime number theorem for fixed progressions show
directly that a proportion tending to zero of the primes have a prime half-neighbor.
-/

/-
The fixed-progression prime number theorem, counting and enumeration lemmas, and
CRT counts below are extracted from Wanfang Chen's Apache-2.0 Erdős 279 proof:
https://github.com/WanfangChen/Erdos/tree/97cf619ff3621df225fce2918ff0adaa0d208275 .
The board-compatible proof has Git blob 2f8acfe7b32c69deac095da05d7aea4da1f70867.
This adaptation retains the declarations needed to prove the prime asymptotic for A060254.
The PNT and Wiener–Ikehara formalization includes Apache-2.0 code from
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/v4.27.0-rc1 .
The compatibility work is credited at https://github.com/lefttosolve2/open-math-agents/pull/3062 .
Mathlib is distributed under Apache-2.0. The original sieve adaptation carries
the following notice: Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Licensed under the Apache License, Version 2.0: https://www.apache.org/licenses/LICENSE-2.0 .
-/

namespace Erdos279

open Finset Filter

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

abbrev Prime := {p : Nat // IsPrime p}

theorem isPrime_iff_natPrime (p : Nat) : IsPrime p ↔ Nat.Prime p := by
  simp only [IsPrime, Nat.prime_def]

theorem Prime.natPrime (p : Prime) : Nat.Prime p.1 := (isPrime_iff_natPrime p.1).mp p.2

theorem Prime.two_le (p : Prime) : 2 ≤ p.1 := p.2.1

theorem Prime.pos (p : Prime) : 0 < p.1 := Nat.lt_of_lt_of_le Nat.zero_lt_two p.two_le

theorem Prime.one_lt (p : Prime) : 1 < p.1 := Nat.lt_of_lt_of_le Nat.one_lt_two p.two_le

def primeSubsetModulus (d : Finset Prime) : Nat := ∏ p ∈ d, p.1

theorem primeValues_ne_zero (d : Finset Prime) : ∀ p ∈ d, p.1 ≠ 0 := by
  intro p _hp
  exact Nat.ne_of_gt p.pos

theorem primeValues_pairwise_coprime (d : Finset Prime) : Set.Pairwise (d : Set Prime)
      (fun p q : Prime => p.1.Coprime q.1) := by
  intro p _hp q _hq hpq
  exact (Nat.coprime_primes p.natPrime q.natPrime).mpr fun hpqval => hpq (Subtype.ext hpqval)

theorem modEq_primeSubsetModulus_iff (u b : Nat) (d : Finset Prime) :
    u ≡ b [MOD primeSubsetModulus d] ↔ ∀ p ∈ d, u ≡ b [MOD p.1] := by
  classical
  induction d using Finset.induction_on with
  | empty =>
      simp [primeSubsetModulus, Nat.modEq_one]
  | @insert p d hpd ih =>
      have hcop : p.1.Coprime (∏ q ∈ d, q.1) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hqd
        exact (Nat.coprime_primes p.natPrime q.natPrime).mpr fun hpqval => hpd (by
              have hpq : p = q := Subtype.ext hpqval
              simpa [hpq] using hqd)
      rw [primeSubsetModulus, Finset.prod_insert hpd,
        ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
      change
        (u ≡ b [MOD p.1] ∧ u ≡ b [MOD primeSubsetModulus d]) ↔ ∀ q ∈ insert p d, u ≡ b [MOD q.1]
      rw [ih]
      simp [hpd]

theorem primeSubsetModulus_ne_zero (d : Finset Prime) : primeSubsetModulus d ≠ 0 := by
  classical
  rw [primeSubsetModulus]
  exact Finset.prod_ne_zero_iff.mpr fun p _hp => Nat.ne_of_gt p.pos

theorem primeSubsetModulus_pos (d : Finset Prime) : 0 < primeSubsetModulus d :=
  Nat.pos_of_ne_zero (primeSubsetModulus_ne_zero d)

theorem totient_primeSubsetModulus (d : Finset Prime) : Nat.totient (primeSubsetModulus d) =
      ∏ p ∈ d, (p.1 - 1) := by
  classical
  induction d using Finset.induction_on with
  | empty =>
      simp [primeSubsetModulus]
  | @insert p d hpd ih =>
      have hcop : p.1.Coprime (∏ q ∈ d, q.1) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hqd
        exact (Nat.coprime_primes p.natPrime q.natPrime).mpr fun hpqval => hpd (by
              have hpq : p = q := Subtype.ext hpqval
              simpa [hpq] using hqd)
      rw [primeSubsetModulus, Finset.prod_insert hpd,
        Nat.totient_mul hcop, Nat.totient_prime p.natPrime,
        Finset.prod_insert hpd]
      simpa [primeSubsetModulus] using congrArg (fun n => (p.1 - 1) * n) ih

noncomputable def controllerExclusionProduct (H : Finset Prime) : Real :=
  ∏ p ∈ H, (1 - 1 / ((p.1 : Real) - 1))

theorem prod_one_sub_le_exp_neg_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → Real)
    (hx0 : ∀ i ∈ s, 0 ≤ x i)
    (hx1 : ∀ i ∈ s, x i ≤ 1) :
    (∏ i ∈ s, (1 - x i)) ≤ Real.exp (-(∑ i ∈ s, x i)) := by
  calc
    (∏ i ∈ s, (1 - x i)) ≤ ∏ i ∈ s, Real.exp (-x i) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact sub_nonneg.mpr (hx1 i hi)
      · intro i _hi
        exact Real.one_sub_le_exp_neg (x i)
    _ = Real.exp (∑ i ∈ s, -x i) := by
      exact (Real.exp_sum s (fun i => -x i)).symm
    _ = Real.exp (-(∑ i ∈ s, x i)) := by
      rw [Finset.sum_neg_distrib]

noncomputable def nthPrimeScale (n : Nat) : Real := ((n + 2 : Nat) : Real) *
    Real.log ((n + 2 : Nat) : Real)

theorem nthPrimeScale_pos (n : Nat) : 0 < nthPrimeScale n := by
  unfold nthPrimeScale
  have hn : (1 : Real) < ((n + 2 : Nat) : Real) := by
    exact_mod_cast (by omega : 1 < n + 2)
  exact mul_pos (by positivity) (Real.log_pos hn)

theorem nthPrimeScale_ne_zero (n : Nat) : nthPrimeScale n ≠ 0 := (nthPrimeScale_pos n).ne'

noncomputable def primeCountingScale (x : Nat) : Real := ((x + 2 : Nat) : Real) /
    Real.log ((x + 2 : Nat) : Real)

theorem primeCountingScale_pos (x : Nat) : 0 < primeCountingScale x := by
  unfold primeCountingScale
  have hx : (1 : Real) < ((x + 2 : Nat) : Real) := by
    exact_mod_cast (by omega : 1 < x + 2)
  exact div_pos (by positivity) (Real.log_pos hx)

theorem primeCountingScale_ne_zero (x : Nat) : primeCountingScale x ≠ 0 :=
  (primeCountingScale_pos x).ne'

theorem primeCountingScale_tendsto_atTop : Tendsto primeCountingScale atTop atTop := by
  have hShift : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hReciprocal : Tendsto (fun n => (primeCountingScale n)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => inv_pos.mpr (primeCountingScale_pos n)⟩
    simpa [primeCountingScale, inv_div, Function.comp_def] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hShift
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp hReciprocal

noncomputable def predicateCount (P : Nat → Prop) (x : Nat) : Nat := by
  classical
  exact Nat.count P x

theorem predicateCount_add (P : Nat → Prop) (a b : Nat) : predicateCount P (a + b) =
      predicateCount P a +
        predicateCount (fun k => P (a + k)) b := by
  classical
  unfold predicateCount
  exact Nat.count_add P a b

def HasPrimeCountingAsymptotic (P : Nat → Prop) (density : Real) : Prop := Tendsto (fun x =>
      ((predicateCount P x : Nat) : Real) /
        primeCountingScale x)
    atTop (nhds density)

/-- Positive counting density implies that the counted set is infinite. -/
theorem infinite_of_counting {P : ℕ → Prop} {density : ℝ} (hd : 0 < density)
    (hc : HasPrimeCountingAsymptotic P density) : (Set.ofPred P).Infinite := by
  classical
  have h : Tendsto (fun n : ℕ => (predicateCount P n : ℝ)) atTop atTop := by
    change Tendsto (fun n : ℕ => (predicateCount P n : ℝ) / primeCountingScale n)
      atTop (nhds density) at hc
    refine (Tendsto.pos_mul_atTop hd hc primeCountingScale_tendsto_atTop).congr' ?_
    exact Eventually.of_forall fun n => div_mul_cancel₀ _ (primeCountingScale_ne_zero n)
  by_contra hInf
  let S := (Set.not_infinite.mp hInf).toFinset
  have hUpper (n : ℕ) : predicateCount P n ≤ S.card := by
    rw [predicateCount, Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun a ha => ?_
    simpa [S] using (Finset.mem_filter.mp ha).2
  obtain ⟨n, hn⟩ := (h.eventually_gt_atTop (S.card : ℝ)).exists
  exact (not_lt_of_ge (by exact_mod_cast hUpper n)) hn

theorem count_or_of_pointwise_disjoint (P Q : Nat → Prop) (hdisjoint : ∀ n, ¬ (P n ∧ Q n))
    (x : Nat) :
    predicateCount (fun n => P n ∨ Q n) x = predicateCount P x + predicateCount Q x := by
  classical
  unfold predicateCount
  induction x with
  | zero =>
      simp
  | succ x ih =>
      rw [Nat.count_succ, Nat.count_succ,
        Nat.count_succ, ih]
      by_cases hp : P x <;>
        by_cases hq : Q x <;>
        simp [hp, hq, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm]
      exact (hdisjoint x ⟨hp, hq⟩).elim

theorem count_exists_mem_finset {ι : Type*} [DecidableEq ι] (R : Finset ι) (A : ι → Nat → Prop)
    (hdisjoint : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ n, ¬ (A a n ∧ A b n))
    (x : Nat) :
    predicateCount (fun n => ∃ a ∈ R, A a n) x = ∑ a ∈ R, predicateCount (A a) x := by
  classical
  induction R using Finset.induction_on with
  | empty =>
      simp [predicateCount]
  | @insert a R ha ih =>
      have hhead : ∀ n, ¬ (A a n ∧ ∃ b ∈ R, A b n) := by
        intro n hn
        rcases hn with ⟨han, b, hbR, hbn⟩
        exact hdisjoint a (Finset.mem_insert_self a R)
            b (Finset.mem_insert_of_mem hbR)
            (by
              intro hab
              subst b
              exact ha hbR)
            n ⟨han, hbn⟩
      have htail : ∀ b ∈ R, ∀ c ∈ R, b ≠ c → ∀ n, ¬ (A b n ∧ A c n) := by
        intro b hb c hc hbc n
        exact hdisjoint b (Finset.mem_insert_of_mem hb)
            c (Finset.mem_insert_of_mem hc)
            hbc n
      have hor : predicateCount
              (fun n => A a n ∨ ∃ b ∈ R, A b n) x =
            predicateCount (A a) x +
              predicateCount (fun n => ∃ b ∈ R, A b n) x :=
        count_or_of_pointwise_disjoint
          (A a) (fun n => ∃ b ∈ R, A b n)
          hhead x
      calc
        predicateCount
            (fun n => ∃ b ∈ insert a R, A b n) x =
          predicateCount
            (fun n => A a n ∨ ∃ b ∈ R, A b n) x := by
              apply congrArg (fun P => predicateCount P x)
              funext n
              apply propext
              simp only [Finset.mem_insert]
              constructor
              · rintro ⟨b, hb, hbn⟩
                rcases hb with rfl | hbR
                · exact Or.inl hbn
                · exact Or.inr ⟨b, hbR, hbn⟩
              · rintro (han | ⟨b, hbR, hbn⟩)
                · exact ⟨a, Or.inl rfl, han⟩
                · exact ⟨b, Or.inr hbR, hbn⟩
        _ = predicateCount (A a) x +
            predicateCount (fun n => ∃ b ∈ R, A b n) x := hor
        _ = predicateCount (A a) x +
            ∑ b ∈ R, predicateCount (A b) x := by
              rw [ih htail]
        _ = ∑ b ∈ insert a R, predicateCount (A b) x := by
              simp [ha]

theorem hasPrimeCountingAsymptotic_exists_mem_finset {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (A : ι → Nat → Prop)
    (density : ι → Real)
    (hdisjoint : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ n, ¬ (A a n ∧ A b n))
    (hAsymptotic : ∀ a ∈ R,
        HasPrimeCountingAsymptotic
          (A a) (density a)) :
    HasPrimeCountingAsymptotic
      (fun n => ∃ a ∈ R, A a n)
      (∑ a ∈ R, density a) := by
  classical
  unfold HasPrimeCountingAsymptotic
  have hsum : Tendsto
        (fun x => ∑ a ∈ R,
            ((predicateCount (A a) x : Nat) : Real) /
              primeCountingScale x)
        atTop
        (nhds (∑ a ∈ R, density a)) := by
    exact tendsto_finset_sum R
        (fun a ha => by
          simpa [HasPrimeCountingAsymptotic] using hAsymptotic a ha)
  have heq : (fun x => ((predicateCount
          (fun n => ∃ a ∈ R, A a n) x : Nat) : Real) /
            primeCountingScale x) =
      (fun x => ∑ a ∈ R,
          ((predicateCount (A a) x : Nat) : Real) /
            primeCountingScale x) := by
    funext x
    rw [count_exists_mem_finset R A hdisjoint x]
    push_cast
    rw [Finset.sum_div]
  rw [heq]
  exact hsum

theorem HasPrimeCountingAsymptotic.congr_of_eventually_iff {P Q : Nat → Prop} {density : Real}
    (N : Nat)
    (hPQ : ∀ n, N ≤ n → (P n ↔ Q n))
    (hQ : HasPrimeCountingAsymptotic Q density) :
    HasPrimeCountingAsymptotic P density := by
  unfold HasPrimeCountingAsymptotic at hQ ⊢
  let cP : Real := predicateCount P N
  let cQ : Real := predicateCount Q N
  have hdiffEventually : (fun x => ((predicateCount P x : Nat) : Real) /
            primeCountingScale x -
          ((predicateCount Q x : Nat) : Real) /
            primeCountingScale x) =ᶠ[atTop]
      (fun x => (cP - cQ) /
          primeCountingScale x) := by
    filter_upwards [eventually_ge_atTop N] with x hx
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
    have htail : (fun k => P (N + k)) = (fun k => Q (N + k)) := by
      funext k
      apply propext
      exact hPQ (N + k) (Nat.le_add_right N k)
    have htailCount : predicateCount (fun k => P (N + k)) t =
          predicateCount (fun k => Q (N + k)) t :=
      congrArg (fun S => predicateCount S t) htail
    unfold cP cQ
    rw [predicateCount_add,
      predicateCount_add, htailCount]
    push_cast
    field_simp [primeCountingScale_ne_zero]
    ring
  have hdiffLimit : Tendsto
        (fun x => ((predicateCount P x : Nat) : Real) /
              primeCountingScale x -
            ((predicateCount Q x : Nat) : Real) /
              primeCountingScale x)
        atTop (nhds 0) := by
    apply Tendsto.congr' hdiffEventually.symm
    exact primeCountingScale_tendsto_atTop
        |>.const_div_atTop (cP - cQ)
  simpa only [sub_add_cancel, zero_add] using hdiffLimit.add hQ

def PrimeInModEq (q a n : Nat) : Prop := IsPrime n ∧ n ≡ a [MOD q]

def FixedProgressionPrimeNumberTheorem (q : Nat) : Prop := ∀ a : Nat, a.Coprime q →
    HasPrimeCountingAsymptotic
      (PrimeInModEq q a)
      (1 / (Nat.totient q : Real))

theorem primeInModEq_disjoint {q a b : Nat} (ha : a < q) (hb : b < q) (hab : a ≠ b) : ∀ n, ¬
      (PrimeInModEq q a n ∧ PrimeInModEq q b n) := by
  intro n hn
  have hna : n % q = a := by
    simpa [PrimeInModEq, Nat.ModEq,
      Nat.mod_eq_of_lt ha] using hn.1.2
  have hnb : n % q = b := by
    simpa [PrimeInModEq, Nat.ModEq,
      Nat.mod_eq_of_lt hb] using hn.2.2
  exact hab (hna.symm.trans hnb)

theorem fixedProgressionPNT_finiteUnion {q : Nat} (R : Finset Nat) (hRlt : ∀ a ∈ R, a < q)
    (hRcoprime : ∀ a ∈ R, a.Coprime q)
    (hPNT : FixedProgressionPrimeNumberTheorem q) :
    HasPrimeCountingAsymptotic
      (fun n => ∃ a ∈ R, PrimeInModEq q a n)
      ((R.card : Real) /
        (Nat.totient q : Real)) := by
  have hUnion := hasPrimeCountingAsymptotic_exists_mem_finset
      R (fun a => PrimeInModEq q a)
      (fun _ => 1 / (Nat.totient q : Real))
      (by
        intro a ha b hb hab n
        exact primeInModEq_disjoint
            (hRlt a ha) (hRlt b hb)
            hab n)
      (by
        intro a ha
        exact hPNT a (hRcoprime a ha))
  simpa [Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv] using hUnion

def reducedResiduesModulus (q : Nat) : Finset Nat := (Finset.range q).filter fun a => q.Coprime a

@[simp]
theorem mem_reducedResiduesModulus {q a : Nat} : a ∈ reducedResiduesModulus q ↔
      a < q ∧ q.Coprime a := by
  simp [reducedResiduesModulus]

def primeAvoidingResidues (H : Finset Prime) : Finset Nat := (reducedResiduesModulus
      (primeSubsetModulus H)).filter
    fun a => ∀ p ∈ H, a % p.1 ≠ 1

@[simp]
theorem mem_primeAvoidingResidues {H : Finset Prime} {a : Nat} : a ∈ primeAvoidingResidues H ↔
      a < primeSubsetModulus H ∧
      (primeSubsetModulus H).Coprime a ∧
      ∀ p ∈ H, a % p.1 ≠ 1 := by
  simp [primeAvoidingResidues, and_assoc]

theorem prime_coprime_primeSubsetModulus (p : Prime) (H : Finset Prime) (hpH : p ∉ H) :
    p.1.Coprime (primeSubsetModulus H) := by
  rw [primeSubsetModulus,
    Nat.coprime_prod_right_iff]
  intro q hq
  exact (Nat.coprime_primes
      p.natPrime q.natPrime).2
      (by
        intro hpq
        apply hpH
        have hpqPrime : p = q := Subtype.ext hpq
        simpa [hpqPrime] using hq)

/- The CRT count for classes avoiding zero and one. -/
theorem card_primeAvoidingResidues (H : Finset Prime) :
    (primeAvoidingResidues H).card = ∏ p ∈ H, (p.1 - 2) := by
  classical
  have hCoprime (p : Prime) (a : ℕ) : p.1.Coprime a ↔ a % p.1 ≠ 0 := by
    rw [p.natPrime.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  let residue : {a : ℕ // a ∈ primeAvoidingResidues H} →
      ((p : {p : Prime // p ∈ H}) → Fin (p.1.1 - 2)) :=
    fun a p => by
      have ha := mem_primeAvoidingResidues.mp a.2
      have hc := Nat.coprime_prod_left_iff.mp ha.2.1 p.1 p.2
      have hnz := (hCoprime p.1 a.1).mp hc
      have hno := ha.2.2 p.1 p.2
      have hlt := Nat.mod_lt a.1 p.1.pos
      exact ⟨a.1 % p.1.1 - 2, by omega⟩
  have hbij : Function.Bijective residue := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have ha := mem_primeAvoidingResidues.mp a.2
      have hb := mem_primeAvoidingResidues.mp b.2
      refine ((modEq_primeSubsetModulus_iff _ _ H).mpr ?_).eq_of_lt_of_lt ha.1 hb.1
      intro p hp
      have hnzA := (hCoprime p a.1).mp (Nat.coprime_prod_left_iff.mp ha.2.1 p hp)
      have hnzB := (hCoprime p b.1).mp (Nat.coprime_prod_left_iff.mp hb.2.1 p hp)
      have hnoA := ha.2.2 p hp
      have hnoB := hb.2.2 p hp
      have heq := congrArg Fin.val (congrFun hab ⟨p, hp⟩)
      change a.1 % p.1 - 2 = b.1 % p.1 - 2 at heq
      change a.1 % p.1 = b.1 % p.1
      omega
    · intro r
      let digits (p : Prime) := if hp : p ∈ H then (r ⟨p, hp⟩).1 + 2 else 2
      let a := Nat.chineseRemainderOfFinset digits (fun p : Prime => p.1) H
        (primeValues_ne_zero H) (primeValues_pairwise_coprime H)
      have ha : a.1 < primeSubsetModulus H := Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
      have hmod (p : Prime) (hp : p ∈ H) : a.1 % p.1 = (r ⟨p, hp⟩).1 + 2 := by
        have hbound : (r ⟨p, hp⟩).1 < p.1 - 2 := (r ⟨p, hp⟩).isLt
        have hdigit : (r ⟨p, hp⟩).1 + 2 < p.1 := by omega
        simpa [digits, hp, Nat.ModEq, Nat.mod_eq_of_lt hdigit] using a.2 p hp
      have hamem : a.1 ∈ primeAvoidingResidues H := by
        refine mem_primeAvoidingResidues.mpr ⟨ha, Nat.coprime_prod_left_iff.mpr ?_, ?_⟩
        · intro p hp
          rw [hCoprime, hmod p hp]
          omega
        · intro p hp
          rw [hmod p hp]
          omega
      refine ⟨⟨a.1, hamem⟩, ?_⟩
      funext p
      apply Fin.ext
      change a.1 % p.1.1 - 2 = (r p).1
      have hdigit := hmod p.1 p.2
      change a.1 % p.1.1 = (r p).1 + 2 at hdigit
      rw [hdigit]
      omega
  rw [← Finset.prod_attach H (fun p => p.1 - 2)]
  simpa [Fintype.card_pi] using Fintype.card_congr (Equiv.ofBijective residue hbij)

theorem one_sub_reciprocal_prime_pred (p : Prime) : 1 - 1 / ((p.1 : Real) - 1) =
      ((p.1 - 2 : Nat) : Real) /
        ((p.1 - 1 : Nat) : Real) := by
  have hpOneReal : (p.1 : Real) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast
      (Nat.ne_of_gt p.one_lt)
  rw [Nat.cast_sub p.natPrime.two_le,
    Nat.cast_sub p.one_lt.le]
  field_simp [hpOneReal]
  ring

theorem controllerExclusionProduct_eq_primeRatio (H : Finset Prime) : controllerExclusionProduct H =
      (∏ p ∈ H,
          ((p.1 - 2 : Nat) : Real)) /
        (∏ p ∈ H,
          ((p.1 - 1 : Nat) : Real)) := by
  unfold controllerExclusionProduct
  simp_rw [one_sub_reciprocal_prime_pred]
  rw [Finset.prod_div_distrib]

def HasImplicitNthAsymptotic (P : Nat → Prop) (hInf : Set.Infinite (setOf P))
    (density : Real) : Prop :=
  Tendsto
    (fun n : Nat => (n : Real) /
        primeCountingScale (Nat.nth P n))
    atTop (nhds density)

def HasNthLogRatio (P : Nat → Prop) (hInf : Set.Infinite (setOf P)) : Prop := Tendsto
    (fun n : Nat => Real.log
          ((Nat.nth P n : Nat) + 2 : Nat) /
        Real.log (n + 2 : Nat))
    atTop (nhds 1)

theorem predicateCount_nth_of_infinite (P : Nat → Prop) (hInf : Set.Infinite (setOf P)) (n : Nat) :
    predicateCount P (Nat.nth P n) = n := by
  classical
  unfold predicateCount
  exact Nat.count_nth_of_infinite hInf n

theorem HasPrimeCountingAsymptotic.toImplicitNth {P : Nat → Prop} {density : Real}
    (hInf : Set.Infinite (setOf P))
    (hCount : HasPrimeCountingAsymptotic P density) :
    HasImplicitNthAsymptotic
      P hInf density := by
  unfold HasPrimeCountingAsymptotic at hCount
  unfold HasImplicitNthAsymptotic
  have hnthTop : Tendsto (Nat.nth P) atTop atTop := (Nat.nth_strictMono hInf).tendsto_atTop
  have hcomp := hCount.comp hnthTop
  apply hcomp.congr'
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply,
    predicateCount_nth_of_infinite
      P hInf]

theorem nth_tendsto_atTop (P : Nat → Prop) (hInf : Set.Infinite (setOf P)) :
    Tendsto (Nat.nth P) atTop atTop :=
  (Nat.nth_strictMono hInf).tendsto_atTop

theorem nth_div_add_two_tendsto_one (P : Nat → Prop) (hInf : Set.Infinite (setOf P)) : Tendsto
      (fun n : Nat => ((Nat.nth P n : Nat) : Real) /
          (((Nat.nth P n : Nat) : Real) + 2))
      atTop (nhds 1) := by
  exact (tendsto_natCast_div_add_atTop
      (2 : Real)).comp
      (nth_tendsto_atTop P hInf)

theorem nthAsymptotic_of_implicit_and_logRatio (P : Nat → Prop) (hInf : Set.Infinite (setOf P))
    {density : Real}
    (hdensity : 0 < density)
    (hImplicit : HasImplicitNthAsymptotic
        P hInf density)
    (hLog : HasNthLogRatio P hInf) :
    Tendsto
      (fun n : Nat => ((Nat.nth P n : Nat) : Real) /
          nthPrimeScale n)
      atTop (nhds (1 / density)) := by
  have hInv : Tendsto
        (fun n : Nat => ((n : Real) /
            primeCountingScale
              (Nat.nth P n))⁻¹)
        atTop (nhds density⁻¹) :=
    hImplicit.inv₀ hdensity.ne'
  have hPrimeShift := nth_div_add_two_tendsto_one
      P hInf
  have hIndexShift : Tendsto
        (fun n : Nat => (n : Real) /
            ((n : Real) + 2))
        atTop (nhds 1) :=
    tendsto_natCast_div_add_atTop
      (2 : Real)
  have hProduct : Tendsto
        (fun n : Nat => ((n : Real) /
              primeCountingScale
                (Nat.nth P n))⁻¹ *
            (Real.log
                ((Nat.nth P n : Nat) + 2 : Nat) /
              Real.log (n + 2 : Nat)) *
            (((Nat.nth P n : Nat) : Real) /
              (((Nat.nth P n : Nat) : Real) + 2)) *
            ((n : Real) /
              ((n : Real) + 2)))
        atTop
        (nhds
          (density⁻¹ * 1 * 1 * 1)) :=
    ((hInv.mul hLog).mul hPrimeShift).mul
      hIndexShift
  have hEventually : (fun n : Nat => ((n : Real) /
              primeCountingScale
                (Nat.nth P n))⁻¹ *
            (Real.log
                ((Nat.nth P n : Nat) + 2 : Nat) /
              Real.log (n + 2 : Nat)) *
            (((Nat.nth P n : Nat) : Real) /
              (((Nat.nth P n : Nat) : Real) + 2)) *
            ((n : Real) /
              ((n : Real) + 2))) =ᶠ[atTop]
      (fun n : Nat => ((Nat.nth P n : Nat) : Real) /
          nthPrimeScale n) := by
    filter_upwards
      [eventually_ge_atTop 1] with n hn
    have hnPos : (0 : Real) < (n : Real) := by
      exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hnLog : Real.log ((n + 2 : Nat) : Real) ≠ 0 := by
      exact (Real.log_pos
          (by
            exact_mod_cast
              (by omega : 1 < n + 2))).ne'
    have hpPos : (0 : Real) < ((Nat.nth P n : Nat) : Real) := by
      have hpNatPos : 0 < Nat.nth P n := by
        have hstrict : Nat.nth P 0 < Nat.nth P n := (Nat.nth_lt_nth hInf).2
            (by omega)
        exact (Nat.zero_le
            (Nat.nth P 0)).trans_lt
            hstrict
      exact_mod_cast hpNatPos
    have hpLog : Real.log
            (((Nat.nth P n : Nat) + 2 : Nat) : Real) ≠
          0 := by
      exact (Real.log_pos
          (by
            exact_mod_cast
              (by omega : 1 < (Nat.nth P n : Nat) + 2))).ne'
    have hnLogCast : Real.log ((n : Real) + 2) ≠ 0 := by
      simpa [Nat.cast_add] using hnLog
    have hpLogCast : Real.log
            (((Nat.nth P n : Nat) : Real) + 2) ≠
          0 := by
      simpa [Nat.cast_add] using hpLog
    unfold primeCountingScale nthPrimeScale
    push_cast
    field_simp [hnPos.ne', hpPos.ne',
      hnLogCast, hpLogCast]
  have hFinal := hProduct.congr' hEventually
  simpa [div_eq_mul_inv] using hFinal

noncomputable def nthShiftValue (P : Nat → Prop) (n : Nat) : Real := (Nat.nth P n : Real) + 2

noncomputable def indexShiftValue (n : Nat) : Real := (n : Real) + 2

theorem nthShiftValue_pos (P : Nat → Prop) (n : Nat) : 0 < nthShiftValue P n := by
  unfold nthShiftValue
  positivity

theorem nthShiftValue_tendsto_atTop (P : Nat → Prop) (hInf : Set.Infinite (setOf P)) :
    Tendsto (nthShiftValue P) atTop atTop := by
  unfold nthShiftValue
  exact tendsto_atTop_add_const_right
      atTop 2
      (tendsto_natCast_atTop_atTop.comp
        (nth_tendsto_atTop P hInf))

theorem indexShiftValue_tendsto_atTop : Tendsto indexShiftValue atTop atTop := by
  unfold indexShiftValue
  exact tendsto_atTop_add_const_right
      atTop 2 tendsto_natCast_atTop_atTop

theorem index_log_div_shift_tendsto_one : Tendsto (fun n : Nat => Real.log (n : Real) /
          Real.log (indexShiftValue n))
      atTop (nhds 1) := by
  have hDifference : Tendsto
        (fun n : Nat => Real.log (indexShiftValue n) -
            Real.log (n : Real))
        atTop (nhds 0) := by
    simpa [indexShiftValue, Function.comp_def] using (Real.tendsto_log_comp_add_sub_log 2).comp
        tendsto_natCast_atTop_atTop
  have hIndexLogTop : Tendsto
        (fun n : Nat => Real.log (indexShiftValue n))
        atTop atTop :=
    Real.tendsto_log_atTop.comp
      indexShiftValue_tendsto_atTop
  have hDifferenceRatio : Tendsto
        (fun n : Nat => (Real.log (indexShiftValue n) -
              Real.log (n : Real)) /
            Real.log (indexShiftValue n))
        atTop (nhds 0) :=
    hDifference.div_atTop hIndexLogTop
  have hOneSub : Tendsto
        (fun n : Nat => 1 -
            (Real.log (indexShiftValue n) -
                Real.log (n : Real)) /
              Real.log (indexShiftValue n))
        atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hDifferenceRatio
  have hLogOne : ∀ᶠ n : Nat in atTop,
        1 ≤ Real.log (indexShiftValue n) :=
    hIndexLogTop.eventually_ge_atTop 1
  have hEventually : (fun n : Nat => 1 -
          (Real.log (indexShiftValue n) -
              Real.log (n : Real)) /
            Real.log (indexShiftValue n)) =ᶠ[atTop]
      (fun n : Nat => Real.log (n : Real) /
          Real.log (indexShiftValue n)) := by
    filter_upwards [hLogOne] with n hn
    have hne : Real.log (indexShiftValue n) ≠ 0 := by
      linarith
    field_simp [hne]
    ring
  simpa using hOneSub.congr' hEventually

/- Invert the prime-counting normalization using logarithms. -/
theorem implicitNth_to_logRatio (P : ℕ → Prop) (hInf : Set.Infinite (setOf P)) {density : ℝ}
    (hdensity : 0 < density) (hImplicit : HasImplicitNthAsymptotic P hInf density) :
    HasNthLogRatio P hInf := by
  let x := nthShiftValue P
  let y := indexShiftValue
  let s : ℕ → ℝ := fun n => x n / Real.log (x n)
  have hxTop : Tendsto x atTop atTop := nthShiftValue_tendsto_atTop P hInf
  have hxLogTop : Tendsto (fun n => Real.log (x n)) atTop atTop := Real.tendsto_log_atTop.comp hxTop
  have hyLogTop : Tendsto (fun n => Real.log (y n)) atTop atTop :=
    Real.tendsto_log_atTop.comp indexShiftValue_tendsto_atTop
  have hImplicit' : Tendsto (fun n : ℕ => (n : ℝ) / s n) atTop (nhds density) := by
    simpa [HasImplicitNthAsymptotic, primeCountingScale, s, x, nthShiftValue, Nat.cast_add]
      using hImplicit
  have hLogImplicit := (hImplicit'.log hdensity.ne').div_atTop hyLogTop
  have hLogY : Tendsto (fun n => Real.log (s n) / Real.log (y n)) atTop (nhds 1) := by
    have h := index_log_div_shift_tendsto_one.sub hLogImplicit
    simp only [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), hxLogTop.eventually_ge_atTop 1] with n hn hxn
    have hs : s n ≠ 0 := div_ne_zero (nthShiftValue_pos P n).ne' (by linarith)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    change Real.log (n : ℝ) / Real.log (y n) -
      Real.log ((n : ℝ) / s n) / Real.log (y n) = _
    rw [Real.log_div hn' hs, ← sub_div]
    ring_nf
  have hLogLog : Tendsto (fun n => Real.log (Real.log (x n)) / Real.log (x n)) atTop (nhds 0) :=
    (Asymptotics.IsLittleO.tendsto_div_nhds_zero Real.isLittleO_log_id_atTop).comp hxLogTop
  have hLogX : Tendsto (fun n => Real.log (s n) / Real.log (x n)) atTop (nhds 1) := by
    have h : Tendsto (fun n => 1 - Real.log (Real.log (x n)) / Real.log (x n)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hLogLog
    refine h.congr' ?_
    filter_upwards [hxLogTop.eventually_ge_atTop 1] with n hxn
    have hx : Real.log (x n) ≠ 0 := by linarith
    change _ = Real.log (x n / Real.log (x n)) / Real.log (x n)
    rw [Real.log_div (nthShiftValue_pos P n).ne' hx, sub_div, div_self hx]
  have hRatio : Tendsto (fun n => Real.log (x n) / Real.log (y n)) atTop (nhds 1) := by
    have h := hLogY.div hLogX (one_ne_zero : (1 : ℝ) ≠ 0)
    simp only [div_self (one_ne_zero : (1 : ℝ) ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [hxLogTop.eventually_ge_atTop 1, hyLogTop.eventually_ge_atTop 1,
      hLogX.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hxn hyn hsxn
    have hs : Real.log (s n) ≠ 0 := by
      intro hzero
      rw [hzero, zero_div] at hsxn
      exact (lt_irrefl 0) hsxn
    have hx : Real.log (x n) ≠ 0 := by linarith
    have hy : Real.log (y n) ≠ 0 := by linarith
    change (Real.log (s n) / Real.log (y n)) / (Real.log (s n) / Real.log (x n)) = _
    field_simp
  simpa [HasNthLogRatio, x, y, nthShiftValue, indexShiftValue, Nat.cast_add] using hRatio

theorem nthAsymptotic_of_counting (P : Nat → Prop) (hInf : Set.Infinite (setOf P)) {density : Real}
    (hdensity : 0 < density)
    (hCount : HasPrimeCountingAsymptotic
        P density) :
    Tendsto
      (fun n : Nat => ((Nat.nth P n : Nat) : Real) /
          nthPrimeScale n)
      atTop (nhds (1 / density)) := by
  have hImplicit := hCount.toImplicitNth hInf
  exact nthAsymptotic_of_implicit_and_logRatio
      P hInf hdensity hImplicit
      (implicitNth_to_logRatio
        P hInf hdensity hImplicit)

end Erdos279

section
open Filter Real
end
section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
/- Compactly supported smooth functions for the Wiener–Ikehara argument. -/
structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun
theorem CS.ext' {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x
structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1
structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)
abbrev W21 := W1 2 ℂ
section lemmas
noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)
lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const
omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)
end lemmas
namespace CS
variable {f : CS n E} {R x v : ℝ}
instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun
instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩
def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2
instance : Neg (CS n E) where neg := neg
@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl
def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩
instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul
@[simp] lemma smul_apply : (R • f) x = R • f x := rfl
lemma continuous (f : CS n E) : Continuous f := f.h1.continuous
noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv
lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt
lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  apply CS.ext'; intro x ; exact (f.hasDerivAt x |>.const_smul R).deriv
noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)
lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  apply CS.ext'; intro v ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv
lemma deriv_scale' {f : CS (n + 1) E} : (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]
lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • f.deriv (R⁻¹ • x)) x := by
  simpa [deriv_scale'] using hasDerivAt (f.scale R) x
lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]
lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩
end CS
namespace trunc
instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun
instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS
lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)
lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 := (g.h4 x).trans <| Set.indicator_le_self' (by simp) x
lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))
@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds
end trunc
namespace W1
instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun
lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous
lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f := f.smooth.differentiable (by simp)
lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]
noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)
lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt
def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)
instance : Sub (W1 n E) where sub := sub
lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih =>
      have hderiv : ⇑(SchwartzMap.derivCLM ℝ ℂ f) = _root_.deriv (f : ℝ → ℂ) := by
        funext x
        exact SchwartzMap.derivCLM_apply (𝕜 := ℝ) (F := ℂ) f x
      simpa [iteratedDeriv_succ', hderiv] using ih (f := SchwartzMap.derivCLM ℝ ℂ f)
noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz
end W1
namespace W21
variable {f : W21}
noncomputable def norm (f : ℝ → ℂ) : ℝ := (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)
lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f := add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))
noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun
noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz
def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv
instance : Coe (CS 2 ℂ) W21 where coe := ofCS2
instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩
instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f
lemma hf (f : W21) : Integrable f := f.integrable zero_le_two
lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two
lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl
end W21
set_option maxHeartbeats 800000 in
theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    simpa [h, h', CS.deriv_scale'] using (CS.hasDerivAt_scale (g : CS 2 ℝ) R v).const_sub 1
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)
  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4
  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v : deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1]
        convert (l5.add l7).deriv using 1
        · congr 1
        · ring
      simp_rw [this, F]
    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by
        change _root_.deriv g.toFun =ᶠ[𝓝 0] 0
        refine g.zero.deriv.trans ?_
        simp
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by
        change _root_.deriv g'.toFun =ᶠ[𝓝 0] 0
        refine evg'.deriv.trans ?_
        simp
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · rw [Filter.ZeroAtFilter]
        simpa [h] using ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4
end
section
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators
local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩
section lemmas
@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 := NNReal.coe_eq_one.mp z.norm_coe
@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]
@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x
@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x
@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} : 𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  simp [fourier_real_eq, ← integral_const_mul, Real.fourierChar, Circle.exp,
    ← smul_mul_assoc, mul_smul_comm]
end lemmas
theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) : (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

end
section
open ArithmeticFunction hiding log
open Nat hiding log
open Finset Topology
open BigOperators Filter Real Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev

end
section
open Filter Topology
namespace Asymptotics
variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}
variable [Norm E] [Norm F] [Norm G]
variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop
end Asymptotics
end
section
namespace Function
variable {α : Type*} [Zero α]
end Function
end
section
open MeasureTheory Set Real
open scoped ContDiff
lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]
end
section
open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate
variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]
@[simp] lemma W21.ofCS2_toFun (ψ : CS 2 ℂ) : (W21.ofCS2 ψ).toFun = ψ.toFun := rfl
@[simp] lemma W21.ofCS2_apply (ψ : CS 2 ℂ) (x : ℝ) : (W21.ofCS2 ψ : W21) x = ψ x := rfl
@[simp] lemma W21.sub_toFun (f g : W21) : (f - g).toFun = f.toFun - g.toFun := rfl
noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'
lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]
theorem norm_term_eq_nterm_re (s : ℂ) : ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s
lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]
instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop
lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]
lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group
lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by
  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith
lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    have hc : Continuous (fun p : ℝ × ℝ => ((rexp (-p.1 * (σ' - 1)) : ℝ) : ℂ) *
        ((𝐞 (Multiplicative.ofAdd (-(p.2 * (p.1 / (2 * π))))) : Circle) : ℂ)) := by
      apply Continuous.mul
      · fun_prop
      · exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (by fun_prop : Continuous fun p : ℝ × ℝ => -(p.2 * (p.1 / (2 * π)))))
    have := hc.measurable.mul (hcont.comp measurable_snd)
    convert this using 1
    funext p
    simp only [Function.uncurry, smul_eq_mul, Pi.mul_apply, Function.comp_apply]
    ring_nf
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2
lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith
lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring
lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by
  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  have e1 : ∀ u : ℝ, (↑(rexp (-u * (σ' - 1))) : ℂ) • 𝐞 (-(t * (u / (2 * π)))) • ψ t
      = cexp ((1 - σ' - t * I) * u) * ψ t := by
    intro u
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, smul_eq_mul, ofReal_exp,
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  simp_rw [e1, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx
lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)
lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm
lemma decay_bounds_cor (ψ : W21) : ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩
lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf
lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) : Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const c)).aestronglyMeasurable
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)
lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by
  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simp only [LSeries.term, h, ↓reduceIte]
      exact continuous_const.div₀
        (continuous_const.cpow (by fun_prop) (fun x => by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left
  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]
section nabla
variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}
def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i
def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)
def shift (u : α → E) (n : α) : E := u (n + 1)
@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]
lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) : cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]
@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]
lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])
lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)
omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]
omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]
end nabla
lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl
lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]
lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel
lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  change cumsum (a * b) (n + 1) =
    cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * (fun i => b (i + 1) - b i)) n
  simpa using summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)
lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'
lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1
lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO
lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]
lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }
lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one, eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩
lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]
lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := by omega
  simpa [r2] using hC (n - 1) r1
lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift, cumsum] using Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h
lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]
lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp
lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)
lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]
lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)
lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1
lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  · ext x
    simp only [Function.comp_apply]
    congr
    field_simp
    simp
  · rfl
lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp
lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)
lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h
lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb
theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring
lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le
lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1
lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring
lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by
  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by
        simpa [Function.comp_def] using
          (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)
  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))
lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb
lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)
lemma Real.log_eventually_gt_atTop (a : ℝ) : ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)
lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by
  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _
  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]
  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr e2), abs_of_pos (inv_pos.mpr e1)]
    exact inv_anti₀ e1 e3
  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    change nabla d =O[atTop] (fun n => (Real.log n) ^ 2)
    simpa [d] using (nnabla_mul_log_sq ((2 * π) ^ 2) hx)
  apply EventuallyEq.trans_isBigO l1
  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp
lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx
def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n
def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f
lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n
lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by
  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO
  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) := l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a, div_eq_mul_inv] using IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]
  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp
theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) : Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by
  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le
theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict
theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by
  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity
theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by
  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh
  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖
  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]
  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])
lemma limiting_fourier (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by
  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)
lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by
  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf
  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))
  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq]
    congr 1; ext t
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    field_simp
    try ring
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)
lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by
  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm
lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by
  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩
noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩
noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)
lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity
noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹
noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2
lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity
lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    have hpow := l4.pow 2
    have hpow' : HasDerivAt ((fun t : ℝ => a * log t) ^ 2)
        (2 * a ^ 2 * t⁻¹ * log t) t := hpow.congr_deriv (by ring)
    exact hpow'.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.pow_apply])
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    have hprod := (hasDerivAt_id' t).mul l2
    have hprod' : HasDerivAt (((fun x : ℝ => x) * fun t => 1 + (a * Real.log t) ^ 2))
        (pp a (log t)) t := by
      apply hprod.congr_deriv
      rw [show t * (2 * a ^ 2 * t⁻¹ * log t) = 2 * a ^ 2 * log t by
        rw [show t * (2 * a ^ 2 * t⁻¹ * log t) = (t * t⁻¹) * (2 * a ^ 2 * log t) by ring]
        rw [mul_inv_cancel₀ ht, one_mul]]
      simp only [pp]
      ring
    have hprod'' : HasDerivAt (fun t : ℝ => t * (1 + (a * Real.log t) ^ 2))
        (pp a (log t)) t :=
      hprod'.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.mul_apply])
    exact hprod''.congr_deriv (by
      simp only [pp]
      ring)
  change HasDerivAt (fun t : ℝ => (t * (1 + (a * log t) ^ 2))⁻¹) (hh' a t) t
  apply (l1.inv e1).congr_deriv
  simp only [hh', pp, hh]
  field_simp [inv_eq_one_div, e1, ht]
  ring
lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt
lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity
lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)
noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹
lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp
lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)
lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · have : 0 < 1 / (2 * π) := by positivity
    linarith
  · rw [div_lt_iff₀ (by positivity : 0 < 2 * π)]
    have hπ : (2 : ℝ) ≤ π := two_le_pi
    nlinarith
lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by
  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa [cumsum] using hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf
  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    have hcomm : (∑ i ∈ Finset.range (n - 1), (g i - g (i + 1)) * (C * (↑i + 1))) =
          ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) := by
      simp [smul_eq_mul, mul_comm, mul_left_comm]
    rw [hcomm]
    refine le_of_eq ?_
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring
lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring
lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 =>
      convert cancel_aux' hf hg hf' hg' (n + 2) using 1
      · simp [cumsum, Finset.sum_range_succ, add_comm, add_left_comm]
      · simp [cumsum_succ, Nat.cast_add, Nat.cast_ofNat, add_assoc, add_comm]
        ring
theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by
  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]
  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp
  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by
      simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp
  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith
  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)
  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  rw [← intervalIntegral.integral_add_adjacent_intervals]
  · exact _root_.add_le_add l1 l3
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp
lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]
  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹
  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have hder : HasDerivAt (fun t => log (t / c)) ((x / c)⁻¹ * (1 / c)) x :=
      @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _
        (l3 (x / c) (by positivity)) (l4 x)
    have heq : c / x * c⁻¹ = x⁻¹ := by
      field_simp [hc.ne', hx.ne']
    simpa [heq] using hder
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    have hder := (l1 x hx).const_mul (a * c / b)
    have heq : (a * c / b) * ((1 + (b * log (x / c)) ^ 2)⁻¹ * (b * x⁻¹)) = g' x := by
      simp only [g']
      field_simp [inv_eq_one_div, hb.ne', hc.ne', hx.ne']
    simpa [g, heq] using hder
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]
  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id
  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]
  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]
  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity
  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring
lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1
lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2
lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring
lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by
  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i
  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1
  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))
  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv
  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp
  refine (cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n).trans ?_
  apply mul_le_mul_of_nonneg_left ?_ l3
  simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]
  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  have hsum_ico : (∑ x_1 ∈ Finset.Ico 1 n,
          if x_1 = 0 then 1 else x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x)) =
        ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have : i ≠ 0 := by omega
    simp [this]
  rw [hsum_ico]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa [one_div, mul_inv_rev] using (this.mono_set Ioi_subset_Ici_self).integrable
lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by
  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx
lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx
variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  calc
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖
        = ‖f i / i‖ * ‖𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ := by
          rw [norm_mul]
    _ ≤ ‖f i / i‖ * (W21.norm ψ * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
            (norm_nonneg (f i / i))
    _ = W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
          simp only [Complex.norm_div, RCLike.norm_natCast]
          ring
lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))
lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  calc
    (∑' (i : ℕ), ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖)
        ≤ ∑' (i : ℕ),
            W21.norm ψ * (‖f i‖ / ↑i * (1 + (1 / (2 * π) * Real.log (↑i / x)) ^ 2)⁻¹) :=
          Summable.tsum_mono l1 (by simpa [smul_eq_mul] using l5.const_smul (W21.norm ψ)) l6
    _ = W21.norm ψ *
          ∑' (i : ℕ), ‖f i‖ / ↑i * (1 + (1 / (2 * π) * Real.log (↑i / x)) ^ 2)⁻¹ := by
          simpa [smul_eq_mul] using Summable.tsum_const_smul (W21.norm ψ) l5
lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by
  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)
lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by
  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const _)).norm.aestronglyMeasurable
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl
lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by
  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring
lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    change ‖S x (ψ - W21.ofCS2 (Ψ R)).toFun‖ < ε / 2
    have : 0 < 1 + M := by positivity
    have hbound : ‖S x (ψ - W21.ofCS2 (Ψ R)).toFun‖ ≤ W21.norm (ψ - W21.ofCS2 (Ψ R)).toFun * M := by
      simpa [S, S1, S2, M] using @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply hbound.trans_lt
    have hnorm : W21.norm (ψ - W21.ofCS2 (Ψ R)).toFun = W21.norm (ψ.toFun - (Ψ R).toFun) := by
      simp [W21.ofCS2]
    rw [hnorm]
    have hMle : M ≤ 1 + M := by linarith
    apply (mul_le_mul_of_nonneg_left hMle W21.norm_nonneg).trans_lt
    calc
      W21.norm (ψ.toFun - (Ψ R).toFun) * (1 + M)
          < (ε / 2 / (1 + M)) * (1 + M) := mul_lt_mul_of_pos_right hRψ this
      _ = ε / 2 := by field_simp [this.ne']
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]
  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict
  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)
lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'
lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f
noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2
@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl
lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))
lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus
lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2
theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩
lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by
  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this
theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε
  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]
  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε
  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]
lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by
  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    have hprod : HasCompactSupport
        (((fun x : ℝ => cexp (2 * ↑π * ↑x)) * fun x => Ψ (rexp (2 * π * x)))) :=
      (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
    rw [hasCompactSupport_iff_eventuallyEq] at hprod ⊢
    exact hprod.mono fun x hx => by
      simpa [h, Pi.mul_apply] using hx
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)
  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]
  have key := limiting_cor_schwartz g hf hcheby hG hG'
  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp
  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx
  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus
  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4
lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus
local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩
lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by
  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key
lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by
  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp
lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by
  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp
lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩
lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)
lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith
lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx
lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith
lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith
lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]
lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]
theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume (Function.support ψ ∩ Ioi 0) := by
      calc
        (1 : ENNReal) = volume (Ico (1 : ℝ) 2) := by
          simp [Real.volume_Ico]
          norm_num
        _ ≤ volume (Function.support ψ ∩ Ioi 0) := volume.mono r4
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this
lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith
lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]
lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]
lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]
lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]
lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]
lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop
lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring
noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N
lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    rw [Finset.range_eq_Ico] ; symm ; rw [Finset.range_eq_Ico]
    exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
      (Nat.ceil_le.mpr (mul_le_of_le_one_left N.cast_nonneg hε))
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]
lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [Real.dist_eq, ← S_sub_S h2.2] using l2.trans_lt h1
set_option maxHeartbeats 1000000 in
theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by
  have h_event : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (S f ε) atTop (𝓝 (A * (1 - ε))) := by
    have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    intro ε hε
    have hdisc := WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
    exact hdisc.congr' (Eventually.of_forall fun N => by simp [S])
  have hlim : Tendsto (fun ε : ℝ => A * (1 - ε)) (𝓝[>] 0) (𝓝 A) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hε.const_sub 1).const_mul A
  have hmain : Tendsto (S f 0) atTop (𝓝 A) :=
    (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto h_event hlim
  exact hmain.congr' (Eventually.of_forall fun N => by simp [S, cumsum])
end

section
open Real ArithmeticFunction ArithmeticFunction.vonMangoldt
theorem vonMangoldt_cheby : cheby (fun n => (vonMangoldt n : ℂ)) := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, Complex.norm_real, Real.norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

end

section

namespace Erdos279

open ArithmeticFunction
open ArithmeticFunction.vonMangoldt
open Complex Filter LSeries Set Topology

theorem residueClass_cheby {q : Nat} (a : ZMod q) :
    cheby (fun n => (residueClass a n : Complex)) := by
  obtain ⟨C, hC⟩ := vonMangoldt_cheby
  refine ⟨C, ?_⟩
  intro N
  have hCN := hC N
  unfold cumsum at hCN ⊢
  calc
    ∑ n ∈ Finset.range N, ‖(residueClass a n : Complex)‖ ≤
        ∑ n ∈ Finset.range N, ‖(vonMangoldt n : Complex)‖ := by
      gcongr with n hn
      have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      rw [Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (residueClass_nonneg a n),
        abs_of_nonneg hΛ]
      exact residueClass_le a n
    _ ≤ C * (N : Real) := hCN

theorem weightedProgressionPNT {q a : Nat} (hq : 0 < q) (ha : a.Coprime q) : Tendsto (fun N =>
        cumsum
          (residueClass (a : ZMod q)) N / (N : Real))
      atTop
      (nhds ((Nat.totient q : Real)⁻¹)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let az : ZMod q := a
  let f : Nat → Real := residueClass az
  let density : Real := (Nat.totient q : Real)⁻¹
  let G : Complex → Complex := LFunctionResidueClassAux az
  have haUnit : IsUnit az := by
    exact (ZMod.isUnit_iff_coprime a q).2 ha
  have hnonneg : 0 ≤ f := by
    intro n
    exact residueClass_nonneg az n
  have hsummable : ∀ σ : Real, 1 < σ → Summable
          (nterm (fun n => (f n : Complex)) σ) := by
    intro σ hσ
    have habscissa : abscissaOfAbsConv (fun n => (f n : Complex)) < (σ : Complex).re := by
      simpa [f] using (abscissaOfAbsConv_residueClass_le_one az).trans_lt
          (by exact_mod_cast hσ)
    have hL : LSeriesSummable (fun n => (f n : Complex)) (σ : Complex) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re habscissa
    simpa only [← nterm_eq_norm_term] using hL.norm
  have hcheby : cheby (fun n => (f n : Complex)) := by
    simpa [f] using residueClass_cheby az
  have hcontinuous : ContinuousOn G {s | 1 ≤ s.re} := by
    simpa [G] using continuousOn_LFunctionResidueClassAux az
  have hcastTotientInv : ((Nat.totient q : Complex)⁻¹) = (density : Complex) := by
    dsimp [density]
    rw [← Complex.ofReal_natCast]
    exact (Complex.ofReal_inv _).symm
  have hWI : Tendsto
        (fun N => cumsum f N / (N : Real))
        atTop
        (nhds density) := by
    apply WienerIkeharaTheorem'
      (A := density)
      (G := G)
      hnonneg hsummable hcheby hcontinuous
    intro s hs
    have hsource : G s = LSeries (fun n => (f n : Complex)) s -
            (Nat.totient q : Complex)⁻¹ / (s - 1) := by
      simpa only [G, f] using (eqOn_LFunctionResidueClassAux haUnit hs)
    calc
      G s = LSeries (fun n => (f n : Complex)) s -
            (Nat.totient q : Complex)⁻¹ / (s - 1) :=
        hsource
      _ = LSeries (fun n => (f n : Complex)) s -
            (density : Complex) /
              (s - 1) := by
        rw [hcastTotientInv]
  simpa [az, f, density] using hWI

end Erdos279
end

section

namespace Erdos279

open ArithmeticFunction Nat Finset BigOperators Filter Real
  Asymptotics
open scoped Chebyshev

theorem Asymptotics.IsEquivalent.sub_isLittleO_right {α β : Type*} [NormedAddCommGroup β]
    {u v w : α → β} {l : Filter α}
    (huv : IsEquivalent l u v)
    (huw : (u - w) =o[l] v) :
    IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact huv.sub_isLittleO huw

theorem isLittleO_sqrt_mul_log_atTop : (fun x : Real => x.sqrt * x.log) =o[atTop] (fun x => x) := by
  refine (isLittleO_mul_iff_isLittleO_div ?_).2 ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (Real.sqrt_ne_zero hx.le).2 hx.ne'
  · have heq : (fun x : ℝ => x / x.sqrt) = (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by
      funext x
      rw [div_sqrt, Real.sqrt_eq_rpow]
    change Real.log =o[atTop] (fun x : ℝ => x / x.sqrt)
    rw [heq]
    exact isLittleO_log_rpow_atTop (by norm_num)

theorem tendsto_floor_add_one_div_self_ap : Tendsto (fun x : Real => ((⌊x⌋₊ + 1 : Nat) : Real) / x)
      atTop (nhds 1) := by
  have hfloor := Asymptotics.isEquivalent_nat_floor (R := Real)
  have hfloor' : IsEquivalent atTop
        (fun x : Real => (⌊x⌋₊ : Real) + 1)
        _root_.id :=
    hfloor.add_isLittleO
      (Asymptotics.isLittleO_const_id_atTop 1)
  have htendsto := (isEquivalent_iff_tendsto_one
      (by
        filter_upwards [eventually_gt_atTop 0] with x hx hzero
        simp only [_root_.id] at hzero
        exact hx.ne' hzero)).1 hfloor'
  change Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℝ) + 1) / x) atTop (nhds 1) at htendsto
  simpa only [Nat.cast_add, Nat.cast_one] using htendsto

theorem isTheta_self_div_const_ap {c : Real} (hc : c ≠ 0) : (fun x : Real => x) =Θ[atTop]
      (fun x => x / c) := by
  have heq : (fun x : Real => x / c) = fun x => c⁻¹ * x := by
    funext x
    ring
  exact heq ▸
    ((isTheta_const_mul_left (inv_ne_zero hc)).2
      (isTheta_refl ..)).symm

theorem filter_prime_Iic_eq_Icc_ap (n : Nat) : filter Nat.Prime (Iic n) =
      filter Nat.Prime (Icc 1 n) := by
  ext p
  simp only [mem_filter, mem_Iic, mem_Icc,
    and_congr_left_iff]
  exact fun hp => ⟨fun h => ⟨hp.one_lt.le, h⟩,
      fun h => h.2⟩

theorem Icc_zero_eq_insert_ap (n : Nat) : Icc 0 n = insert 0 (Icc 1 n) := by
  ext m
  simp [mem_Icc]
  omega

noncomputable def progressionTheta (q a : Nat) (x : Real) : Real :=
  ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊),
    if p % q = a % q then Real.log p else 0

theorem progressionTheta_isEquivalent {q a : Nat} (hq : 0 < q) (ha : a.Coprime q) :
    progressionTheta q a ~[atTop]
      (fun x => x / (Nat.totient q : Real)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let psiAQ : Real → Real := fun x => ∑ n ∈ Icc 1 ⌊x⌋₊,
        if n % q = a % q then
          vonMangoldt n
        else 0
  have htotPos : (0 : Real) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hweighted : Tendsto
        (fun N => (∑ n ∈ Iio N,
              if n % q = a % q then
                vonMangoldt n
              else 0) / (N : Real))
        atTop
        (nhds (1 / (Nat.totient q : Real))) := by
    have hW := weightedProgressionPNT hq ha
    simpa only [one_div, cumsum, ← Nat.Iio_eq_range,
      ArithmeticFunction.vonMangoldt.residueClass,
      Set.indicator_apply, Set.mem_setOf_eq,
      ZMod.natCast_eq_natCast_iff'] using hW
  have hpsi : psiAQ ~[atTop]
        (fun x => x / (Nat.totient q : Real)) := by
    have hpsiEq (x : Real) : psiAQ x = ∑ n ∈ Iio (⌊x⌋₊ + 1),
            if n % q = a % q then
              vonMangoldt n
            else 0 := by
      simp only [psiAQ,
        show Icc 1 ⌊x⌋₊ = (Iio (⌊x⌋₊ + 1)).filter (1 ≤ ·) by
            ext n
            simp [mem_Icc, mem_filter,
              Nat.lt_add_one_iff]
            tauto,
        sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : 1 ≤ n
      · simp only [hn, ↓reduceIte]
      · push_neg at hn
        interval_cases n
        simp
    refine (isEquivalent_iff_tendsto_one ?_).2 ?_
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact div_ne_zero (by linarith) htotPos.ne'
    have hlim : Tendsto
          (fun x : Real => (∑ n ∈ Iio (⌊x⌋₊ + 1),
                if n % q = a % q then
                  vonMangoldt n
                else 0) /
              ((⌊x⌋₊ + 1 : Nat) : Real))
          atTop
          (nhds (1 / (Nat.totient q : Real))) := by
      have heq : (fun x : Real => (∑ n ∈ Iio (⌊x⌋₊ + 1),
                if n % q = a % q then
                  vonMangoldt n
                else 0) /
              ((⌊x⌋₊ + 1 : Nat) : Real)) =
            (fun N => (∑ n ∈ Iio N,
                  if n % q = a % q then
                    vonMangoldt n
                  else 0) / (N : Real)) ∘
              (fun x : Real => ⌊x⌋₊ + 1) := by
        funext x
        rfl
      exact heq ▸
        hweighted.comp
          ((tendsto_add_atTop_nat 1).comp
            tendsto_nat_floor_atTop)
    have hratio : (psiAQ /
            fun x => x / (Nat.totient q : Real)) =
          fun x => psiAQ x / x *
              (Nat.totient q : Real) := by
      funext x
      simp only [Pi.div_apply, div_div_eq_mul_div]
      ring
    rw [hratio,
      show (1 : Real) = 1 / (Nat.totient q : Real) * 1 *
            (Nat.totient q : Real) by
        field_simp]
    refine Tendsto.mul ?_ tendsto_const_nhds
    have hevent : (fun x => psiAQ x / x) =ᶠ[atTop]
          fun x => ((∑ n ∈ Iio (⌊x⌋₊ + 1),
                if n % q = a % q then
                  vonMangoldt n
                else 0) /
              ((⌊x⌋₊ + 1 : Nat) : Real)) *
            (((⌊x⌋₊ + 1 : Nat) : Real) / x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [hpsiEq]
      field_simp
    exact Tendsto.congr' hevent.symm
      (hlim.mul tendsto_floor_add_one_div_self_ap)
  refine Asymptotics.IsEquivalent.sub_isLittleO_right hpsi
    (IsBigO.trans_isLittleO
      (g := fun x => 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']
    refine ⟨1, one_pos,
      eventually_atTop.mpr ⟨2, fun x hx => ?_⟩⟩
    simp only [Pi.sub_apply, norm_eq_abs, one_mul]
    have hdiffNonneg : 0 ≤ psiAQ x - progressionTheta q a x := by
      simp only [psiAQ, progressionTheta, sub_nonneg]
      calc
        (∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊),
            if p % q = a % q then
              Real.log p
            else 0) ≤
          ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊),
            if p % q = a % q then
              vonMangoldt p
            else 0 := by
          apply sum_le_sum
          intro p hp
          split_ifs
          · simp [vonMangoldt_apply_prime
              (mem_filter.mp hp).2]
          · rfl
        _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊,
            if n % q = a % q then
              vonMangoldt n
            else 0 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [mem_filter, mem_Iic,
              mem_Icc] at hp ⊢
            exact ⟨hp.2.one_lt.le, hp.1⟩
          · intro n hn hnot
            split_ifs
            · exact vonMangoldt_nonneg
            · rfl
    have hdiffLe : psiAQ x - progressionTheta q a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
      simp only [psiAQ, progressionTheta,
        Chebyshev.psi_eq_sum_Icc,
        Chebyshev.theta_eq_sum_Icc]
      conv_rhs =>
        rw [Icc_zero_eq_insert_ap,
          sum_insert
            (by simp : (0 : Nat) ∉ Icc 1 ⌊x⌋₊),
          show vonMangoldt 0 = 0 by
            simp only [ArithmeticFunction.map_zero],
          zero_add,
          show filter Nat.Prime
                (insert 0 (Icc 1 ⌊x⌋₊)) =
              filter Nat.Prime (Icc 1 ⌊x⌋₊) by
            simp [filter_insert, Nat.not_prime_zero]]
      rw [filter_prime_Iic_eq_Icc_ap,
        ← sum_filter_add_sum_filter_not
          (Icc 1 ⌊x⌋₊) Nat.Prime,
        show
          (∑ p ∈ filter Nat.Prime
              (Icc 1 ⌊x⌋₊),
            if p % q = a % q then
              Real.log p
            else 0) =
          ∑ p ∈ filter Nat.Prime
              (Icc 1 ⌊x⌋₊),
            if p % q = a % q then
              vonMangoldt p
            else 0 by
          apply sum_congr rfl
          intro p hp
          simp only [mem_filter] at hp
          split_ifs
          · simp [vonMangoldt_apply_prime hp.2]
          · rfl,
        ← sum_filter_add_sum_filter_not
          (Icc 1 ⌊x⌋₊) Nat.Prime,
        show
          (∑ p ∈ filter Nat.Prime
              (Icc 1 ⌊x⌋₊),
            vonMangoldt p) =
          ∑ p ∈ filter Nat.Prime
              (Icc 1 ⌊x⌋₊),
            Real.log p by
          exact sum_congr rfl fun p hp => vonMangoldt_apply_prime
              (mem_filter.mp hp).2]
      have hnonprime : (∑ n ∈ (Icc 1 ⌊x⌋₊).filter
              (¬Nat.Prime ·),
            if n % q = a % q then
              vonMangoldt n
            else 0) ≤
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter
              (¬Nat.Prime ·),
            vonMangoldt n := by
        apply sum_le_sum
        intro n hn
        split_ifs
        · exact le_rfl
        · exact vonMangoldt_nonneg
      linarith
    rw [abs_of_nonneg hdiffNonneg,
      abs_of_nonneg (by bound)]
    exact hdiffLe.trans
      ((le_abs_self _).trans
        (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
          (by linarith)))
  · simpa only [mul_assoc] using (isLittleO_sqrt_mul_log_atTop.const_mul_left 2
        |>.trans_isTheta
          (isTheta_self_div_const_ap htotPos.ne'))

end Erdos279
end

section

namespace Erdos279

open ArithmeticFunction Nat Finset BigOperators Filter Real
  Asymptotics

noncomputable def progressionPrimes (q a : Nat) (x : Real) : Finset Nat :=
  (Iic ⌊x⌋₊).filter fun p => p.Prime ∧ p % q = a % q

noncomputable def progressionPrimeCountReal (q a : Nat) (x : Real) : Real :=
  ((progressionPrimes q a x).card : Real)

theorem progressionTheta_eq_sum_progressionPrimes (q a : Nat) (x : Real) : progressionTheta q a x =
      ∑ p ∈ progressionPrimes q a x,
        Real.log p := by
  classical
  unfold progressionTheta progressionPrimes
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext p
    simp [_root_.and_left_comm, and_assoc]
  · intro p hp
    simp only [Finset.mem_filter] at hp
    simp [hp.2.2]

theorem progressionTheta_le_count_mul_log {q a : Nat} {x : Real} (hx : 2 ≤ x) :
    progressionTheta q a x ≤ progressionPrimeCountReal q a x * Real.log x := by
  rw [progressionTheta_eq_sum_progressionPrimes]
  unfold progressionPrimeCountReal
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  simp only [one_mul]
  apply Real.strictMonoOn_log.monotoneOn
  · have hpPrime : p.Prime := (Finset.mem_filter.mp
        (show p ∈ progressionPrimes q a x from hp)).2.1
    show (0 : Real) < (p : Real)
    exact_mod_cast hpPrime.pos
  · show (0 : Real) < x
    exact lt_of_lt_of_le (by norm_num) hx
  · have hpLeFloor : p ≤ ⌊x⌋₊ := (Finset.mem_filter.mp
        (show p ∈ progressionPrimes q a x from hp)).1
        |> Finset.mem_Iic.mp
    exact (Nat.cast_le.mpr hpLeFloor).trans
      (Nat.floor_le (by linarith))

theorem theta_div_log_le_progressionPrimeCount {q a : Nat} {x : Real} (hx : 2 ≤ x) :
    progressionTheta q a x / Real.log x ≤ progressionPrimeCountReal q a x := by
  rw [div_le_iff₀ (Real.log_pos (by linarith))]
  simpa [mul_comm] using progressionTheta_le_count_mul_log
      (q := q) (a := a) hx

theorem small_progression_indicator_sum_le (q a : Nat) (x r : Real) :
    (∑ p ∈ progressionPrimes q a x,
        if p ≤ ⌊x ^ r⌋₊ then (1 : Real) else 0) ≤
      (⌊x ^ r⌋₊ : Real) + 1 := by
  classical
  have hnat : (∑ p ∈ progressionPrimes q a x,
          if p ≤ ⌊x ^ r⌋₊ then 1 else 0) ≤
        ⌊x ^ r⌋₊ + 1 := by
    calc
      (∑ p ∈ progressionPrimes q a x,
          if p ≤ ⌊x ^ r⌋₊ then 1 else 0) =
          ((progressionPrimes q a x).filter
            fun p => p ≤ ⌊x ^ r⌋₊).card := by
        simp
      _ ≤ (Iic ⌊x ^ r⌋₊).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter] at hp
        exact Finset.mem_Iic.mpr hp.2
      _ = ⌊x ^ r⌋₊ + 1 := by
        simp
  exact_mod_cast hnat

theorem one_le_log_div_add_small_indicator {q a : Nat} {x r : Real} (hx : 1 < x) (hr0 : 0 < r)
    {p : Nat} (hp : p ∈ progressionPrimes q a x) :
    (1 : Real) ≤ Real.log p / (r * Real.log x) +
        if p ≤ ⌊x ^ r⌋₊ then 1 else 0 := by
  have hden : 0 < r * Real.log x := mul_pos hr0 (Real.log_pos hx)
  by_cases hsmall : p ≤ ⌊x ^ r⌋₊
  · rw [if_pos hsmall]
    have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hlogp : 0 ≤ Real.log p := by
      exact Real.log_nonneg (by exact_mod_cast hpPrime.one_lt.le)
    have hquot : 0 ≤ Real.log p / (r * Real.log x) := div_nonneg hlogp hden.le
    linarith
  · rw [if_neg hsmall, add_zero,
      le_div_iff₀ hden]
    have hfloorLt : ⌊x ^ r⌋₊ < p := by
      omega
    have hyNonneg : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) r
    have hyLtP : x ^ r < (p : Real) := by
      exact (Nat.lt_floor_add_one (x ^ r)).trans_le
        (by exact_mod_cast hfloorLt)
    have hlog : Real.log (x ^ r) ≤ Real.log p := by
      exact Real.strictMonoOn_log.monotoneOn
        (Real.rpow_pos_of_pos (by linarith) r)
        (by
          have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2.1
          show (0 : Real) < (p : Real)
          exact_mod_cast hpPrime.pos)
        hyLtP.le
    rw [Real.log_rpow (by linarith)] at hlog
    simpa only [one_mul] using hlog

theorem progressionPrimeCount_le_theta_add_power {q a : Nat} {x r : Real}
    (hx : 1 < x) (hr0 : 0 < r) :
    progressionPrimeCountReal q a x ≤ progressionTheta q a x /
          (r * Real.log x) +
        (x ^ r + 1) := by
  classical
  have hsum : (∑ p ∈ progressionPrimes q a x, (1 : Real)) ≤ ∑ p ∈ progressionPrimes q a x,
          (Real.log p / (r * Real.log x) +
            if p ≤ ⌊x ^ r⌋₊ then 1 else 0) := by
    apply Finset.sum_le_sum
    intro p hp
    exact one_le_log_div_add_small_indicator
      hx hr0 hp
  have hfloor : (⌊x ^ r⌋₊ : Real) ≤ x ^ r := Nat.floor_le
      (Real.rpow_nonneg (by linarith) r)
  rw [Finset.sum_add_distrib,
    ← Finset.sum_div] at hsum
  calc
    progressionPrimeCountReal q a x = ∑ p ∈ progressionPrimes q a x,
          (1 : Real) := by
      unfold progressionPrimeCountReal
      simp
    _ ≤ (∑ p ∈ progressionPrimes q a x,
          Real.log p) / (r * Real.log x) +
          ∑ p ∈ progressionPrimes q a x,
            if p ≤ ⌊x ^ r⌋₊ then 1 else 0 :=
      hsum
    _ ≤ progressionTheta q a x /
            (r * Real.log x) +
          ((⌊x ^ r⌋₊ : Real) + 1) := by
      rw [← progressionTheta_eq_sum_progressionPrimes]
      gcongr
      exact small_progression_indicator_sum_le q a x r
    _ ≤ progressionTheta q a x /
            (r * Real.log x) +
          (x ^ r + 1) := by
      gcongr

theorem power_add_one_div_primeScale_tendsto_zero {r : Real} (hr : r < 1) : Tendsto (fun x : Real =>
        (x ^ r + 1) / (x / Real.log x))
      atTop (nhds 0) := by
  have h₁ := (isLittleO_log_rpow_atTop (sub_pos.mpr hr))
      |>.tendsto_div_nhds_zero
  have h₂ := Real.isLittleO_log_id_atTop
      |>.tendsto_div_nhds_zero
  have hadd := h₁.add h₂
  have heq : (fun x : Real => Real.log x / x ^ (1 - r) +
          Real.log x / x) =ᶠ[atTop]
      (fun x : Real => (x ^ r + 1) / (x / Real.log x)) := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hxne : x ≠ 0 := hx0.ne'
    have hpow : x ^ r * x ^ (1 - r) = x := by
      rw [← Real.rpow_add hx0]
      norm_num
    field_simp [hxne, hlog,
      (Real.rpow_pos_of_pos hx0 (1 - r)).ne']
    nlinarith
  simpa using hadd.congr' heq

theorem progressionPrimeCountReal_tendsto {q a : Nat} (hq : 0 < q) (ha : a.Coprime q) : Tendsto
      (fun x => progressionPrimeCountReal q a x /
          (x / Real.log x))
      atTop
      (nhds (1 / (Nat.totient q : Real))) := by
  let phi : Real := Nat.totient q
  let delta : Real := 1 / phi
  have hphi : 0 < phi := by
    dsimp [phi]
    exact_mod_cast Nat.totient_pos.mpr hq
  have hthetaEq := progressionTheta_isEquivalent hq ha
  have hdenomNe : ∀ᶠ x : Real in atTop,
        x / phi ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_ne_zero hx.ne' hphi.ne'
  have hthetaOne : Tendsto
        (fun x => progressionTheta q a x / (x / phi))
        atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hdenomNe).1
      (by simpa [phi] using hthetaEq)
  have hthetaRatio : Tendsto
        (fun x => progressionTheta q a x / x)
        atTop (nhds delta) := by
    have hdiv := hthetaOne.div_const phi
    apply hdiv.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp [hx.ne', hphi.ne']
  refine tendsto_order.2
    ⟨?_, ?_⟩
  · intro lower hlower
    have hthetaLower : ∀ᶠ x : Real in atTop,
          lower < progressionTheta q a x / x :=
      hthetaRatio.eventually (Ioi_mem_nhds hlower)
    filter_upwards
      [hthetaLower, eventually_ge_atTop 2] with x hθ hx
    have hscalePos : 0 < x / Real.log x := div_pos (by linarith)
        (Real.log_pos (by linarith))
    have hlowerCount := theta_div_log_le_progressionPrimeCount
        (q := q) (a := a) hx
    have hx0 : x ≠ 0 := by
      exact ne_of_gt
        (lt_of_lt_of_le (by norm_num) hx)
    have hlogx : Real.log x ≠ 0 := by
      exact (Real.log_pos
          (lt_of_lt_of_le (by norm_num) hx)).ne'
    have heq : progressionTheta q a x / x *
            (x / Real.log x) =
          progressionTheta q a x /
            Real.log x := by
      field_simp [hx0, hlogx]
    rw [lt_div_iff₀ hscalePos]
    calc
      lower * (x / Real.log x) < progressionTheta q a x / x *
            (x / Real.log x) :=
        mul_lt_mul_of_pos_right hθ hscalePos
      _ = progressionTheta q a x / Real.log x := heq
      _ ≤ progressionPrimeCountReal q a x := hlowerCount
  · intro upper hupper
    have hupperDelta : delta < upper := by
      simpa [delta, phi] using hupper
    have hdeltaPos : 0 < delta := by
      dsimp [delta]
      exact one_div_pos.mpr hphi
    have hupperPos : 0 < upper := hdeltaPos.trans hupperDelta
    let eta : Real := (upper - delta) /
        (4 * (upper + 1))
    let r : Real := 1 / (1 + eta)
    have heta : 0 < eta := by
      dsimp [eta]
      exact div_pos (sub_pos.mpr hupperDelta)
        (mul_pos (by norm_num) (by linarith))
    have hr0 : 0 < r := by
      dsimp [r]
      exact one_div_pos.mpr (by linarith)
    have hr1 : r < 1 := by
      dsimp [r]
      exact (div_lt_one (by positivity)).2
        (by linarith)
    have hsmall := power_add_one_div_primeScale_tendsto_zero hr1
    have hthetaUpper : ∀ᶠ x : Real in atTop,
          progressionTheta q a x / x < delta + (upper - delta) / 4 :=
      hthetaRatio.eventually
        (Iio_mem_nhds (by linarith))
    have hsmallUpper : ∀ᶠ x : Real in atTop,
          (x ^ r + 1) /
              (x / Real.log x) <
            (upper - delta) / 4 :=
      hsmall.eventually
        (Iio_mem_nhds (by linarith))
    filter_upwards
      [hthetaUpper, hsmallUpper,
        eventually_gt_atTop 1] with x hθ hsmallX hx
    have hscalePos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
    have hupperCount := progressionPrimeCount_le_theta_add_power
        (q := q) (a := a) hx hr0
    have hnormalized : progressionPrimeCountReal q a x /
              (x / Real.log x) ≤
          progressionTheta q a x / x / r +
            (x ^ r + 1) /
              (x / Real.log x) := by
      rw [div_le_iff₀ hscalePos]
      calc
        progressionPrimeCountReal q a x ≤ progressionTheta q a x /
                (r * Real.log x) +
              (x ^ r + 1) :=
          hupperCount
        _ = (progressionTheta q a x / x / r +
              (x ^ r + 1) /
                (x / Real.log x)) *
              (x / Real.log x) := by
          field_simp [show x ≠ 0 by linarith,
            (Real.log_pos hx).ne', hr0.ne']
    refine hnormalized.trans_lt ?_
    have hrInv : 1 / r = 1 + eta := by
      dsimp [r]
      field_simp
    have hthetaNonneg : 0 ≤ progressionTheta q a x / x := by
      apply div_nonneg
      · unfold progressionTheta
        positivity
      · linarith
    have hrInv' : r⁻¹ = 1 + eta := by
      simpa [one_div] using hrInv
    rw [div_eq_mul_inv, hrInv']
    have hetaUpper : upper * eta < (upper - delta) / 4 := by
      calc
        upper * eta = (upper * (upper - delta)) /
              (4 * (upper + 1)) := by
          dsimp [eta]
          ring
        _ < (upper - delta) / 4 := by
          rw [div_lt_iff₀
            (mul_pos (by norm_num) (by linarith))]
          nlinarith
    have hthetaLtUpper : progressionTheta q a x / x < upper := by
      linarith
    have hthetaEta : progressionTheta q a x / x * eta < (upper - delta) / 4 := by
      exact (mul_lt_mul_of_pos_right hthetaLtUpper heta).trans
          hetaUpper
    nlinarith

theorem progressionPrimeCountReal_natCast (q a x : Nat) : progressionPrimeCountReal q a (x : Real) =
      ((predicateCount (PrimeInModEq q a) (x + 1) : Nat) : Real) := by
  classical
  unfold progressionPrimeCountReal progressionPrimes predicateCount
  norm_cast
  rw [Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext p
  simp [PrimeInModEq, Nat.ModEq, Nat.lt_succ_iff,
    isPrime_iff_natPrime, and_comm, _root_.and_left_comm]

/- Prime counting in each fixed reduced progression. -/
theorem fixedProgressionPrimeNumberTheorem (q : Nat) (hq : 0 < q) :
    FixedProgressionPrimeNumberTheorem q := by
  intro a ha
  classical
  unfold HasPrimeCountingAsymptotic
  let P : Nat → Prop := PrimeInModEq q a
  have hcutoffTop : Tendsto
        (fun x : Nat => ((x + 2 : Nat) : Real))
        atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 2)
  have hreal := (progressionPrimeCountReal_tendsto hq ha).comp
      hcutoffTop
  have hshifted : Tendsto
        (fun x : Nat => ((predicateCount P (x + 3) : Nat) : Real) /
            primeCountingScale x)
        atTop
        (nhds (1 / (Nat.totient q : Real))) := by
    apply hreal.congr'
    apply Eventually.of_forall
    intro x
    simp only [Function.comp_apply]
    rw [progressionPrimeCountReal_natCast]
    unfold primeCountingScale
    dsimp [P]
  let tail : Nat → Nat := fun x => predicateCount (fun k => P (x + k)) 3
  have htailBound : ∀ x, tail x ≤ 3 := by
    intro x
    dsimp [tail, predicateCount]
    exact Nat.count_le (p := fun k => P (x + k))
  have htailZero : Tendsto
        (fun x : Nat => ((tail x : Nat) : Real) /
            primeCountingScale x)
        atTop (nhds 0) := by
    have hmajorant : Tendsto
          (fun x : Nat => (3 : Real) / primeCountingScale x)
          atTop (nhds 0) :=
      primeCountingScale_tendsto_atTop
        |>.const_div_atTop (3 : Real)
    refine squeeze_zero'
      (g := fun x : Nat => (3 : Real) / primeCountingScale x)
      ?_ ?_ hmajorant
    · exact Eventually.of_forall fun x => div_nonneg (by positivity)
          (primeCountingScale_pos x).le
    · exact Eventually.of_forall fun x => by
        apply div_le_div_of_nonneg_right
        · exact_mod_cast htailBound x
        · exact (primeCountingScale_pos x).le
  have hdifference := hshifted.sub htailZero
  have heq : (fun x : Nat => ((predicateCount P (x + 3) : Nat) : Real) /
              primeCountingScale x -
            ((tail x : Nat) : Real) /
              primeCountingScale x) =ᶠ[atTop]
      (fun x : Nat => ((predicateCount (PrimeInModEq q a) x : Nat) : Real) /
          primeCountingScale x) := by
    apply Eventually.of_forall
    intro x
    change
      ((predicateCount P (x + 3) : Nat) : Real) /
            primeCountingScale x -
          ((tail x : Nat) : Real) /
            primeCountingScale x =
        ((predicateCount (PrimeInModEq q a) x : Nat) : Real) /
          primeCountingScale x
    have hcount : predicateCount P (x + 3) = predicateCount P x + tail x := by
      simpa [tail] using predicateCount_add P x 3
    rw [hcount]
    dsimp [P]
    push_cast
    field_simp [primeCountingScale_ne_zero]
    ring
  simpa only [sub_zero] using hdifference.congr' heq

end Erdos279
end

open Erdos279 OMA.S_oeis_a060254

namespace Greathouse

private def reflected (q a : ℕ) : ℕ := (q - a) % q

private theorem reflected_twice {q a : ℕ} (ha : a < q) :
    reflected q (reflected q a) = a := by
  by_cases h : a = 0
  · simp [reflected, h]
  have hs : q - a < q := by omega
  have hd : q - (q - a) = a := by omega
  simp [reflected, Nat.mod_eq_of_lt hs, hd, Nat.mod_eq_of_lt ha]

private theorem coprime_remainder {q a : ℕ} (ha : q.Coprime a) : q.Coprime (a % q) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm q (a % q), ← Nat.gcd_rec q a]
  exact ha.gcd_eq_one

private theorem coprime_reflected {q a : ℕ} (ha : a < q) (hc : q.Coprime a) :
    q.Coprime (reflected q a) :=
  coprime_remainder ((Nat.coprime_self_sub_right ha.le).mpr hc)

def allowed (H : Finset Prime) : Finset ℕ :=
  primeAvoidingResidues H ∪ (primeAvoidingResidues H).image (reflected (primeSubsetModulus H))

theorem allowed_lt {H : Finset Prime} {a : ℕ} (ha : a ∈ allowed H) :
    a < primeSubsetModulus H := by
  rcases Finset.mem_union.mp ha with h | h
  · exact (mem_primeAvoidingResidues.mp h).1
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
    exact Nat.mod_lt _ (primeSubsetModulus_pos H)

theorem allowed_coprime {H : Finset Prime} {a : ℕ} (ha : a ∈ allowed H) :
    a.Coprime (primeSubsetModulus H) := by
  rcases Finset.mem_union.mp ha with h | h
  · exact (mem_primeAvoidingResidues.mp h).2.1.symm
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hbl, hbc, _⟩ := mem_primeAvoidingResidues.mp hb
    exact (coprime_reflected hbl hbc).symm

theorem card_allowed_le (H : Finset Prime) :
    (allowed H).card ≤ 2 * (primeAvoidingResidues H).card := by
  unfold allowed
  simpa only [two_mul] using
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

def survivor (H : Finset Prime) (n : ℕ) : Prop :=
  ∃ a ∈ allowed H, PrimeInModEq (primeSubsetModulus H) a n

private theorem large_prime_cases (H : Finset Prime) (hodd : ∀ p ∈ H, p.1 ≠ 2)
    {n : ℕ} (hn : n.Prime) (hlarge : 2 * primeSubsetModulus H + 5 ≤ n) :
    IsTerm n ∨ survivor H n := by
  let Q := primeSubsetModulus H
  let r := n % Q
  let k := n / 2
  change 2 * Q + 5 ≤ n at hlarge
  have hQ : 0 < Q := primeSubsetModulus_pos H
  have hr : r < Q := Nat.mod_lt _ hQ
  have hnr : n ≡ r [MOD Q] := (Nat.mod_modEq n Q).symm
  have hcQ : Q.Coprime n := (hn.coprime_iff_not_dvd.mpr
    (fun hd => by have := Nat.le_of_dvd hQ hd; omega)).symm
  have hcr : Q.Coprime r := coprime_remainder hcQ
  have hdiv (p : Prime) (hp : p ∈ H) : p.1 ∣ Q :=
    Finset.dvd_prod_of_mem (fun p : Prime => p.1) hp
  have h2 := hn.eq_two_or_odd.resolve_left (by omega)
  have hnk : n = 2*k+1 := by dsimp [k]; omega
  have avoid {j : ℕ} (hj : j.Prime) (hlarge' : Q < j)
      (p : Prime) (hp : p ∈ H) : ¬ p.1 ∣ 2*j := by
    intro h
    have hp2 := p.natPrime.two_le
    have hpQ := Nat.le_of_dvd hQ (hdiv p hp)
    rcases p.natPrime.dvd_mul.mp h with hd | hd
    · exact hodd p hp ((Nat.dvd_prime_two_le Nat.prime_two hp2).mp hd)
    · have := (Nat.dvd_prime_two_le hj hp2).mp hd
      omega
  have hklarge : Q < k := by omega
  have hnp := (isPrime_iff_natPrime n).mpr hn
  by_cases hk : k.Prime
  · right
    have hmem : r ∈ primeAvoidingResidues H := by
      refine mem_primeAvoidingResidues.mpr ⟨hr, hcr, ?_⟩
      intro p hp he
      have h1 : r ≡ 1 [MOD p.1] := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt p.natPrime.one_lt] using he
      have heq := (hnr.of_dvd (hdiv p hp)).trans h1
      rw [hnk] at heq
      exact avoid hk hklarge p hp (Nat.add_modEq_right_iff.mp heq)
    exact ⟨r, Finset.mem_union_left _ hmem, hnp, hnr⟩
  · by_cases hk' : (k+1).Prime
    · right
      let s := reflected Q r
      have hsum : s + n ≡ 0 [MOD Q] := by
        calc
          s + n ≡ (Q - r) + r [MOD Q] := (Nat.mod_modEq (Q-r) Q).add hnr
          _ = Q := Nat.sub_add_cancel hr.le
          _ ≡ 0 [MOD Q] := Nat.modulus_modEq_zero
      have hmem : s ∈ primeAvoidingResidues H := by
        refine mem_primeAvoidingResidues.mpr ⟨Nat.mod_lt _ hQ, coprime_reflected hr hcr, ?_⟩
        intro p hp he
        have h1 : s ≡ 1 [MOD p.1] := by
          simpa only [Nat.ModEq, Nat.mod_eq_of_lt p.natPrime.one_lt] using he
        have hplus := (h1.symm.add_right n).trans (hsum.of_dvd (hdiv p hp))
        have hd : p.1 ∣ 1 + n := Nat.modEq_zero_iff_dvd.mp hplus
        rw [show 1+n = 2*(k+1) by omega] at hd
        exact avoid hk' (by omega) p hp hd
      have him : r ∈ (primeAvoidingResidues H).image (reflected Q) :=
        Finset.mem_image.mpr ⟨s, hmem, reflected_twice hr⟩
      exact ⟨r, Finset.mem_union_right _ him, hnp, hnr⟩
    · exact Or.inl ⟨hn, k, ⟨by omega, hk⟩, ⟨by omega, hk'⟩, by omega⟩

theorem count_bound (H : Finset Prime) (hodd : ∀ p ∈ H, p.1 ≠ 2) :
    ∃ C : ℕ, ∀ x, predicateCount Nat.Prime x ≤
        predicateCount IsTerm x + predicateCount (survivor H) x + C := by
  classical
  let C := 2 * primeSubsetModulus H + 5
  refine ⟨C, ?_⟩
  intro x
  unfold predicateCount
  induction x with
  | zero => simp
  | succ x ih =>
    by_cases hx : x < C
    · apply le_trans (@Nat.count_le Nat.Prime (fun a => Classical.propDecidable (Nat.Prime a)) (x+1))
      exact (Nat.succ_le_of_lt hx).trans (Nat.le_add_left _ _)
    · have hcover := fun h : x.Prime => large_prime_cases H hodd h (Nat.le_of_not_gt hx)
      simp only [Nat.count_succ]
      split_ifs <;> first | omega | tauto

end Greathouse

namespace A060254Proof

open Finset Erdos279

private theorem odd_prime_sum_large (B : ℝ) :
    ∃ H : Finset Prime, (∀ p ∈ H, 2 < p.val) ∧ B < ∑ p ∈ H, (1 : ℝ) / p.val := by
  classical
  have unbounded : ∃ S : Finset Prime, B + 1 < ∑ p ∈ S, (1 : ℝ) / p.val := by
    by_contra! h
    let e : Nat.Primes ≃ Prime := Equiv.subtypeEquivRight fun n => (isPrime_iff_natPrime n).symm
    have hs : Summable (fun p : Prime => (1 : ℝ) / p.val) :=
      summable_of_sum_le (fun _ => by positivity) h
    exact Nat.Primes.not_summable_one_div (e.summable_iff.mpr hs)
  obtain ⟨S, hS⟩ := unbounded
  let two : Prime := ⟨2, (isPrime_iff_natPrime 2).mpr Nat.prime_two⟩
  refine ⟨S.erase two, ?_, ?_⟩
  · intro p hp
    have hne : p ≠ two := (mem_erase.mp hp).1
    have hne' : p.val ≠ 2 := fun h => hne (Subtype.ext h)
    exact lt_of_le_of_ne p.natPrime.two_le hne'.symm
  · by_cases ht : two ∈ S
    · have hs := S.sum_erase_add (fun p : Prime => (1 : ℝ) / p.val) ht
      have htwo : (1 : ℝ) / two.val = 1 / 2 := by rfl
      rw [htwo] at hs
      linarith
    · rw [Finset.erase_eq_of_notMem ht]
      linarith

/-- The relative size of the allowed reduced residue classes can be made arbitrarily small. -/
theorem sieveRatio_small (ε : ℝ) (hε : 0 < ε) :
    ∃ H : Finset Prime, (∀ p ∈ H, 2 < p.val) ∧
      ((primeAvoidingResidues H).card : ℝ) / (Nat.totient (primeSubsetModulus H) : ℝ) < ε := by
  classical
  obtain ⟨H, hH, hsum⟩ := odd_prime_sum_large (-Real.log ε)
  refine ⟨H, hH, ?_⟩
  have hp (p : Prime) : (2 : ℝ) ≤ p.val := by exact_mod_cast p.natPrime.two_le
  have hle : ∑ p ∈ H, 1 / (p.val : ℝ) ≤ ∑ p ∈ H, 1 / ((p.val : ℝ) - 1) := by
    refine Finset.sum_le_sum fun p _ => one_div_le_one_div_of_le (by linarith [hp p]) ?_
    linarith
  calc
    ((primeAvoidingResidues H).card : ℝ) / (Nat.totient (primeSubsetModulus H) : ℝ)
        = controllerExclusionProduct H := by
            rw [card_primeAvoidingResidues, totient_primeSubsetModulus,
              controllerExclusionProduct_eq_primeRatio]
            simp only [Nat.cast_prod]
    _ ≤ Real.exp (-(∑ p ∈ H, 1 / ((p.val : ℝ) - 1))) := by
      apply prod_one_sub_le_exp_neg_sum
      · intro p _
        exact (one_div_pos.mpr (by linarith [hp p])).le
      · intro p _
        exact (div_le_one (by linarith [hp p])).mpr (by linarith [hp p])
    _ < ε := by
      rw [← Real.exp_log hε]
      apply Real.exp_lt_exp.mpr
      linarith

end A060254Proof

namespace A060254Proof

open Filter Asymptotics

/-- The omitted proportion can be covered by sets of arbitrarily small density. -/
theorem retained_density {allPrimes retained : ℕ → ℝ}
    (hprime : Tendsto allPrimes atTop (nhds 1))
    (hle : ∀ n, retained n ≤ allPrimes n)
    (hcover : ∀ ε : ℝ, 0 < ε → ∃ (error : ℕ → ℝ) (d : ℝ),
      d < ε ∧ Tendsto error atTop (nhds d) ∧ ∀ n, allPrimes n ≤ retained n + error n) :
    Tendsto retained atTop (nhds 1) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨err, d, hd, herr, bound⟩ := hcover (1 - l) (sub_pos.mpr hl)
    have hlt : l < 1 - d := by linarith
    filter_upwards [(hprime.sub herr).eventually_const_lt hlt] with n hn
    change l < allPrimes n - err n at hn
    linarith [bound n]
  · intro u hu
    filter_upwards [hprime.eventually_lt_const hu] with n hn using (hle n).trans_lt hn

/-- Change the auxiliary zero-based index and the shifted prime scale to the OEIS convention. -/
theorem one_based {f : ℕ → ℝ}
    (h : f ~[atTop] (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ))) :
    (fun n : ℕ => f (n - 1)) ~[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnorm : Tendsto (norm ∘ (fun n : ℕ => (n : ℝ))) atTop atTop :=
    tendsto_norm_atTop_atTop.comp hnat
  have hsucc : (fun n : ℕ => (n : ℝ) + 1) ~[atTop] (fun n : ℕ => (n : ℝ)) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop hnorm
  apply (h.comp_tendsto (tendsto_sub_atTop_nat 1)).trans
  apply (hsucc.mul (hsucc.log hnat)).congr_left
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have he : n - 1 + 2 = n + 1 := by omega
  change (↑n + 1 : ℝ) * Real.log (↑n + 1) = ↑(n - 1 + 2) * Real.log ↑(n - 1 + 2)
  rw [he, Nat.cast_add, Nat.cast_one]

end A060254Proof

namespace A060254Proof

open Filter Asymptotics Erdos279 OMA.S_oeis_a060254

theorem primes_counting : HasPrimeCountingAsymptotic Nat.Prime 1 := by
  have hp := fixedProgressionPrimeNumberTheorem 1 (by decide) 0 (by decide)
  have he : PrimeInModEq 1 0 = Nat.Prime := by
    funext p
    simp [PrimeInModEq, Nat.ModEq, isPrime_iff_natPrime, Nat.mod_one]
  simpa [he] using hp

theorem terms_counting : HasPrimeCountingAsymptotic IsTerm 1 := by
  classical
  apply retained_density primes_counting
  · intro n
    apply div_le_div_of_nonneg_right _ (primeCountingScale_pos n).le
    norm_cast
    unfold predicateCount
    exact @Nat.count_mono_left IsTerm (fun a => Classical.propDecidable (IsTerm a))
      Nat.Prime (fun a => Classical.propDecidable (Nat.Prime a)) n (fun _ _ hp => hp.1)
  · intro ε hε
    obtain ⟨H, hodd, hratio⟩ := sieveRatio_small (ε / 2) (half_pos hε)
    let Q := primeSubsetModulus H
    let D := ((Greathouse.allowed H).card : ℝ) / (Nat.totient Q : ℝ)
    have hQ : 0 < Q := primeSubsetModulus_pos H
    have hphi : (0 : ℝ) ≤ Nat.totient Q := by positivity
    have hcard : ((Greathouse.allowed H).card : ℝ) ≤
        2 * ((primeAvoidingResidues H).card : ℝ) := by
      exact_mod_cast Greathouse.card_allowed_le H
    have hsmall : D < ε := by
      calc
        D ≤ (2 * ((primeAvoidingResidues H).card : ℝ)) / (Nat.totient Q : ℝ) :=
          div_le_div_of_nonneg_right hcard hphi
        _ = 2 * (((primeAvoidingResidues H).card : ℝ) / (Nat.totient Q : ℝ)) := by ring
        _ < ε := by dsimp [Q]; linarith
    have hs : HasPrimeCountingAsymptotic (Greathouse.survivor H) D :=
      fixedProgressionPNT_finiteUnion (Greathouse.allowed H)
        (fun _ ha => Greathouse.allowed_lt ha) (fun _ ha => Greathouse.allowed_coprime ha)
        (fixedProgressionPrimeNumberTheorem Q hQ)
    obtain ⟨C, hC⟩ := Greathouse.count_bound H fun p hp => (hodd p hp).ne'
    let e := fun n => (predicateCount (Greathouse.survivor H) n : ℝ) / primeCountingScale n +
      (C : ℝ) / primeCountingScale n
    refine ⟨e, D, hsmall, ?_, ?_⟩
    · have hc : Tendsto (fun n => (C : ℝ) / primeCountingScale n) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop primeCountingScale_tendsto_atTop
      simpa [e] using (show Tendsto _ atTop (nhds D) from hs).add hc
    · intro n
      have hb : (predicateCount Nat.Prime n : ℝ) ≤
          (predicateCount IsTerm n : ℝ) + (predicateCount (Greathouse.survivor H) n : ℝ) + C := by
        exact_mod_cast hC n
      simpa only [e, add_div, add_assoc] using
        div_le_div_of_nonneg_right hb (primeCountingScale_pos n).le

end A060254Proof

open Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_oeis_a060254.main := by
  have hc := A060254Proof.terms_counting
  have hi := Erdos279.infinite_of_counting (by norm_num) hc
  have hn := Erdos279.nthAsymptotic_of_counting _ hi (by norm_num) hc
  apply A060254Proof.one_based (f := fun n => (Nat.nth OMA.S_oeis_a060254.IsTerm n : ℝ))
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun n : ℕ => (Nat.nth OMA.S_oeis_a060254.IsTerm n : ℝ) /
    Erdos279.nthPrimeScale n) atTop (nhds 1)
  simpa [Pi.div_apply, Erdos279.nthPrimeScale] using hn

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
