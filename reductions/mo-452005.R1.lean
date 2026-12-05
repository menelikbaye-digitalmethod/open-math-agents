import OMAStatements.S_mo_452005
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators

/-!
Cyclicity of Fermat numbers in terms of the multiplicative orders of 2.
The valuation identity is the base-2 case of Kok Seng Chua, *A p-adic identity
for Wieferich primes*, Theorem 1.1 (arXiv:2112.04173). The Fermat prime-square
criterion is Theorem 6.22 in Křížek, Luca and Somer, *17 Lectures on Fermat
Numbers*. The squarefree-part argument also appears in Y. Ding,
*Non-Wieferich primes under the abc conjecture*, Lemma 2.2.
The order calculation follows Mathlib's
`Nat.pow_pow_add_primeFactors_one_lt`.
-/

namespace OMA.R_mo_452005_R1

theorem squarefree_of_coprime_totient {m : ℕ} (hc : m.Coprime m.totient) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hsq : p ^ 2 ∣ m := by simpa [pow_two] using hpp
  have hphi : p ∣ (p ^ 2).totient := by
    rw [Nat.totient_prime_pow_succ hp 1]
    simp
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((dvd_mul_right p p).trans hpp)
    (hphi.trans (Nat.totient_dvd_of_dvd hsq)) hc

/-- Chua’s valuation identity at an odd prime divisor of a positive-exponent value. -/
theorem valuation_of_dvd_two_pow_add_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hd : p ∣ 2 ^ n + 1) :
    padicValNat p (2 ^ n + 1) = padicValNat p (2 ^ (p - 1) - 1) + padicValNat p n := by
  let : Fact p.Prime := ⟨hp⟩
  have hlarge : 2 < p := by have := hp.two_le; omega
  have hnd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hlarge
  have hodd := hp.odd_of_ne_two hp2
  have hn1 := Nat.one_lt_two_pow hn
  have hp1 : p - 1 ≠ 0 := by omega
  have hfermat : p ∣ 2 ^ (p - 1) - 1 :=
    (Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hnd).symm).symm.dvd'
  -- Compute the valuation of 2 ^ (n * (p - 1)) - 1 in two ways.
  have hleft := padicValNat.pow_sub_pow (p := p) (y := 1) hodd
    (Nat.one_lt_two_pow hp1) hfermat (fun d => hnd (hp.dvd_of_dvd_pow d)) hn
  obtain ⟨k, hk⟩ := hp.even_sub_one hp2
  have hk0 : k ≠ 0 := by omega
  have hnk : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hfactor : (2 ^ n) ^ 2 - 1 = (2 ^ n + 1) * (2 ^ n - 1) := by
    simpa using Nat.pow_two_sub_pow_two (2 ^ n) 1
  have hminus : ¬ p ∣ 2 ^ n - 1 := by
    intro d
    have h := Nat.dvd_sub hd d
    apply hnd
    simpa only [show 2 ^ n + 1 - (2 ^ n - 1) = 2 by omega] using h
  have hright := padicValNat.pow_sub_pow (p := p) (y := 1) hodd
    (Nat.one_lt_pow (by decide : 2 ≠ 0) hn1) (hfactor ▸ dvd_mul_of_dvd_left hd _)
    (fun d => hnd (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow d))) hk0
  have heq : (2 ^ (p - 1)) ^ n = ((2 ^ n) ^ 2) ^ k := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, hk]
    congr 1
    ring
  simp only [one_pow, heq] at hleft
  simp only [one_pow, hfactor,
    padicValNat.mul (p := p) (by positivity : 2 ^ n + 1 ≠ 0) (by omega : 2 ^ n - 1 ≠ 0),
    padicValNat.eq_zero_of_not_dvd hminus, padicValNat.eq_zero_of_not_dvd hnk, add_zero] at hright
  exact hright.symm.trans hleft

/-- A cyclic value has no base-2 Wieferich prime divisor. -/
theorem nonWieferich_of_dvd_cyclic {n p : ℕ} (hp : p.Prime) (hd : p ∣ 2 ^ n + 1)
    (hc : (2 ^ n + 1).Coprime (2 ^ n + 1).totient) : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  by_cases hp2 : p = 2
  · subst p
    decide
  by_cases hn : n = 0
  · subst n
    change p ∣ 2 at hd
    exact False.elim (hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm)
  intro hw
  let : Fact p.Prime := ⟨hp⟩
  have hpos := Nat.one_lt_two_pow (show p - 1 ≠ 0 by have := hp.two_le; omega)
  have hval := (padicValNat_dvd_iff_le (by omega : 2 ^ (p - 1) - 1 ≠ 0)).mp hw
  have hsq : p ^ 2 ∣ 2 ^ n + 1 := by
    apply (padicValNat_dvd_iff_le (by positivity)).mpr
    rw [valuation_of_dvd_two_pow_add_one hn hp hp2 hd]
    omega
  exact Nat.squarefree_iff_prime_squarefree.mp (squarefree_of_coprime_totient hc)
    p hp (by simpa [pow_two] using hsq)

/-- A positive solution to the published target implies infinitude of base-2 non-Wieferich primes. -/
theorem infinite_nonWieferich_of_target (h : type_of% @OMA.S_mo_452005.main) :
    {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1}.Infinite := by
  classical
  intro hfin
  let s := hfin.toFinset
  let P := ∏ p ∈ s, p
  have hP : 0 < P := by
    apply Finset.prod_pos
    intro p hps
    exact (hfin.mem_toFinset.mp hps).1.pos
  apply h
  apply (P.divisors.finite_toSet).subset
  rintro m ⟨⟨n, rfl⟩, hc⟩
  apply Nat.mem_divisors.mpr
  refine ⟨?_, hP.ne'⟩
  let m := 2 ^ n + 1
  have hsub : m.primeFactors ⊆ s := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact hfin.mem_toFinset.mpr
      ⟨hprime, nonWieferich_of_dvd_cyclic hprime (Nat.dvd_of_mem_primeFactors hp) hc⟩
  have hprod := Finset.prod_dvd_prod_of_subset m.primeFactors s id hsub
  have hsquare : Squarefree m := squarefree_of_coprime_totient hc
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hsquare] using hprod

/-- A prime belongs to exactly the Fermat number specified by its order. -/
theorem dvd_fermatNumber_iff_order {p k : ℕ} (hp : p.Prime) :
    p ∣ Nat.fermatNumber k ↔ orderOf (2 : ZMod p) = 2 ^ (k + 1) := by
  by_cases hp2 : p = 2
  · subst p
    have hodd := (Nat.odd_fermatNumber k).not_two_dvd_nat
    simp [hodd, show (2 : ZMod 2) = 0 by decide, (pow_pos (by decide : 0 < 2) (k + 1)).ne]
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  have hneg : p ∣ Nat.fermatNumber k ↔ (2 : ZMod p) ^ (2 ^ k) = -1 := by
    rw [Nat.fermatNumber, ← ZMod.natCast_eq_zero_iff, eq_neg_iff_add_eq_zero]
    push_cast
    rfl
  rw [hneg]
  constructor
  · intro h
    apply orderOf_eq_prime_pow
    · rw [h]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, h, neg_one_sq]
  · intro h
    have hsq : ((2 : ZMod p) ^ (2 ^ k)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← h, pow_orderOf_eq_one]
    apply (sq_eq_one_iff.mp hsq).resolve_left
    intro hhalf
    have hdiv := orderOf_dvd_of_pow_eq_one hhalf
    rw [h] at hdiv
    have hle := Nat.le_of_dvd (pow_pos (by decide : 0 < 2) k) hdiv
    rw [pow_succ] at hle
    omega

theorem sq_dvd_fermatNumber_iff {p k : ℕ} (hp : p.Prime) (hd : p ∣ Nat.fermatNumber k) :
    p ^ 2 ∣ Nat.fermatNumber k ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := (Nat.odd_fermatNumber k).ne_two_of_dvd_nat hd
  have hn2 : ¬ p ∣ 2 := fun d => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp d).symm
  have hn : ¬ p ∣ 2 ^ k := fun d => hn2 (hp.dvd_of_dvd_pow d)
  have hgt := Nat.one_lt_two_pow (show p - 1 ≠ 0 by have := hp.two_le; omega)
  rw [Nat.fermatNumber, padicValNat_dvd_iff_le (by positivity),
    padicValNat_dvd_iff_le (by omega : 2 ^ (p - 1) - 1 ≠ 0),
    valuation_of_dvd_two_pow_add_one (pow_ne_zero k (by decide)) hp hp2 hd,
    padicValNat.eq_zero_of_not_dvd hn, add_zero]

theorem coprime_totient_iff {m : ℕ} :
    m.Coprime m.totient ↔ Squarefree m ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ m ∧ q ∣ m ∧ p ∣ q - 1 := by
  constructor
  · intro hc
    refine ⟨squarefree_of_coprime_totient hc, ?_⟩
    rintro ⟨p, q, hp, hq, hpm, hqm, hpq⟩
    have hphi := Nat.totient_dvd_of_dvd hqm
    rw [Nat.totient_prime hq] at hphi
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm (hpq.trans hphi) hc
  · rintro ⟨hs, hlink⟩
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self hs.ne_zero.bot_lt, one_mul, Nat.coprime_prod_right_iff]
    intro q hq
    apply Nat.coprime_of_dvd
    intro p hp hpm hpq
    exact hlink ⟨p, q, hp, Nat.prime_of_mem_primeFactors hq, hpm, Nat.dvd_of_mem_primeFactors hq, hpq⟩

/-- A Fermat number fails cyclicity exactly at the orders supporting a
Wieferich prime or two primes with the smaller dividing the larger minus one. -/
theorem fermatNumber_coprime_totient_iff (k : ℕ) :
    (Nat.fermatNumber k).Coprime (Nat.fermatNumber k).totient ↔
      (¬ ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
        p ^ 2 ∣ 2 ^ (p - 1) - 1) ∧
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ q - 1 ∧
        orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧ orderOf (2 : ZMod q) = 2 ^ (k + 1)) := by
  rw [coprime_totient_iff]
  apply and_congr
  · rw [Nat.squarefree_iff_prime_squarefree]
    constructor
    · intro hs
      rintro ⟨p, hp, horder, hw⟩
      have hd := (dvd_fermatNumber_iff_order hp).mpr horder
      exact hs p hp (by simpa [pow_two] using (sq_dvd_fermatNumber_iff hp hd).mpr hw)
    · intro hw p hp hpp
      have hd := (dvd_mul_right p p).trans hpp
      exact hw ⟨p, hp, (dvd_fermatNumber_iff_order hp).mp hd,
        (sq_dvd_fermatNumber_iff hp hd).mp (by simpa [pow_two] using hpp)⟩
  · apply not_congr
    constructor
    · rintro ⟨p, q, hp, hq, hd, he, hpq⟩
      exact ⟨p, q, hp, hq, hpq, (dvd_fermatNumber_iff_order hp).mp hd,
        (dvd_fermatNumber_iff_order hq).mp he⟩
    · rintro ⟨p, q, hp, hq, hpq, ho, ho'⟩
      exact ⟨p, q, hp, hq, (dvd_fermatNumber_iff_order hp).mpr ho,
        (dvd_fermatNumber_iff_order hq).mpr ho', hpq⟩

/-- For indices at least two, the prime pairs have the form
`p = 1 + A * s` and `q = 1 + A * p * t` with `A = 2 ^ (k + 2)`. -/
theorem linked_orders_iff_progressions {k : ℕ} (hk : 1 < k) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ q - 1 ∧
      orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧ orderOf (2 : ZMod q) = 2 ^ (k + 1)) ↔
    ∃ s t : ℕ,
      let a := 2 ^ (k + 2)
      let p := a * s + 1
      let q := a * p * t + 1
      p.Prime ∧ q.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
        orderOf (2 : ZMod q) = 2 ^ (k + 1) := by
  let a := 2 ^ (k + 2)
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hpo, hqo⟩
    have hpd := (dvd_fermatNumber_iff_order hp).mpr hpo
    have hqd := (dvd_fermatNumber_iff_order hq).mpr hqo
    obtain ⟨s, hs'⟩ := Nat.fermat_primeFactors_one_lt k p hk hp hpd
    obtain ⟨b, hb'⟩ := Nat.fermat_primeFactors_one_lt k q hk hq hqd
    have hs : p = a * s + 1 := by simpa [a, Nat.mul_comm] using hs'
    have hb : q = a * b + 1 := by simpa [a, Nat.mul_comm] using hb'
    have hpa : ¬ p ∣ a := by
      intro h
      have htwo := hp.dvd_of_dvd_pow h
      have heq := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp htwo
      exact (Nat.odd_fermatNumber k).ne_two_of_dvd_nat hpd heq.symm
    rw [hb, Nat.add_sub_cancel] at hpq
    obtain ⟨t, ht⟩ := (hp.dvd_mul.mp hpq).resolve_left hpa
    have hqeq : q = a * p * t + 1 := by rw [hb, ht, Nat.mul_assoc]
    refine ⟨s, t, ?_⟩
    change (a * s + 1).Prime ∧ (a * (a * s + 1) * t + 1).Prime ∧
      orderOf (2 : ZMod (a * s + 1)) = _ ∧ orderOf (2 : ZMod (a * (a * s + 1) * t + 1)) = _
    rw [← hs, ← hqeq]
    exact ⟨hp, hq, hpo, hqo⟩
  · rintro ⟨s, t, hp, hq, hpo, hqo⟩
    let p := a * s + 1
    refine ⟨p, a * p * t + 1, hp, hq, ?_, hpo, hqo⟩
    simp only [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (dvd_mul_left p a) t

open scoped Classical

/-- The indices hit by base-2 Wieferich primes of order `2 ^ (k + 1)` have density zero. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ M : ℕ, ∀ N ≥ M, d * ((Finset.range N).filter fun k =>
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
      p ^ 2 ∣ 2 ^ (p - 1) - 1).card ≤ N

/-- On a set of indices of positive upper density, the linked prime progressions
have no pair at the prescribed multiplicative order. -/
def H2 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d * ((Finset.range N).filter fun k =>
    1 < k ∧ ¬ ∃ s t : ℕ,
      let a := 2 ^ (k + 2)
      let p := a * s + 1
      let q := a * p * t + 1
      p.Prime ∧ q.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
        orderOf (2 : ZMod q) = 2 ^ (k + 1)).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_452005.main := by
  classical
  intro h₁ h₂
  let wieferichOrder (k : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
    p ^ 2 ∣ 2 ^ (p - 1) - 1
  let avoidsPair (k : ℕ) : Prop := 1 < k ∧ ¬ ∃ s t : ℕ,
    let a := 2 ^ (k + 2)
    let p := a * s + 1
    let q := a * p * t + 1
    p.Prime ∧ q.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
      orderOf (2 : ZMod q) = 2 ^ (k + 1)
  obtain ⟨d, _, hPairDensity⟩ := h₂
  obtain ⟨M, hWieferichDensity⟩ := h₁ (2 * d)
  have hinf : {k : ℕ | ¬ wieferichOrder k ∧ avoidsPair k}.Infinite := by
    intro hfin
    let s := hfin.toFinset
    obtain ⟨N, hN, hPairCount⟩ := hPairDensity (max M (2 * d * s.card + 1))
    have hWieferichCount := hWieferichDensity N ((le_max_left _ _).trans hN)
    change 2 * d * ((Finset.range N).filter wieferichOrder).card ≤ N at hWieferichCount
    change N ≤ d * ((Finset.range N).filter avoidsPair).card at hPairCount
    have hcover : (Finset.range N).filter avoidsPair ⊆ (Finset.range N).filter wieferichOrder ∪ s := by
      intro k hk
      obtain ⟨hkN, hkB⟩ := Finset.mem_filter.mp hk
      by_cases hkW : wieferichOrder k
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkN, hkW⟩)
      · exact Finset.mem_union_right _ (hfin.mem_toFinset.mpr ⟨hkW, hkB⟩)
    have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hcombined := hPairCount.trans (Nat.mul_le_mul_left d hle)
    have hlarge := (le_max_right M (2 * d * s.card + 1)).trans hN
    rw [Nat.mul_add] at hcombined
    rw [Nat.mul_assoc] at hWieferichCount hlarge
    omega
  have himage := hinf.image Nat.fermatNumber_injective.injOn
  apply himage.mono
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨hNoWieferich, hk, hNoPair⟩ := hk
  refine ⟨⟨2 ^ k, rfl⟩, (fermatNumber_coprime_totient_iff k).mpr ⟨hNoWieferich, ?_⟩⟩
  exact fun hlink => hNoPair ((linked_orders_iff_progressions hk).mp hlink)

end OMA.R_mo_452005_R1
