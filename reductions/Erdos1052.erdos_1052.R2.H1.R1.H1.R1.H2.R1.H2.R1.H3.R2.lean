import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @masmt555
-- Agent: codex
-- Model: gpt-6.2-astra

/-! The odd factors of the unitary divisor sum determine the full p-adic
valuation of the exponent gcd after subtraction of the base-two Fermat
valuation. We separate a bound on the support of this excess from a bound
on its size at a fixed prime. The second bound may depend arbitrarily on p.
The membership test and both bounds use only odd-prime components of n. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

theorem odd_supplier_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : Even n) (hp : p.Prime) (hp2 : p ≠ 2) :
    n.factorization p = (2^n.factorization 2+1).factorization p +
      (∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)).factorization p := by
  have hmem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hn.2.ne'⟩
  have hbal := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun q => 1+q^n.factorization q) hmem
  rw [←hsplit] at hbal
  have hv := congrArg (fun x : ℕ => x.factorization p) hbal
  have hz : (∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (by intros; omega)
  have hb0 : (1:ℕ) + 2^n.factorization 2 ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (by decide) _)
  rw [Nat.factorization_mul hb0 hz, Finsupp.add_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)),
    zero_add, Nat.add_comm 1] at hv
  exact hv.symm

theorem binary_valuation {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (hseed : p ∣ 2^a + 1) :
    (2^a+1).factorization p = (2^(p-1)-1 : ℕ).factorization p + a.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two hp2
  have hnot : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hcop : (2 : ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hp1 : 0 < p-1 := by have := hp.two_le; omega
  have hF := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp hcop)
  have hx : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) ha.ne'
  have hx2 : 1 < (2:ℕ)^(2*a) := one_lt_pow₀ (by decide) (by positivity)
  have hsplit : (2:ℕ)^(2*a)-1 = (2^a+1)*(2^a-1) := by
    rw [mul_comm 2 a, pow_mul]
    have := Nat.sub_add_cancel (by omega : 1 ≤ 2^a)
    nlinarith only [this, congrArg (fun x : ℕ => x * (2^a - 1)) this, Nat.sub_add_cancel (Nat.one_le_pow 2 (2^a) (by omega))]
  have hminus : ¬p ∣ 2^a-1 := by
    intro hd
    have eq : (2^a-1)+2 = 2^a+1 := by omega
    exact hnot ((Nat.dvd_add_right hd).mp (eq ▸ hseed))
  have hseed2 : p ∣ 2^(2*a)-1 := hsplit ▸ dvd_mul_of_dvd_left hseed _
  have hL := padicValNat.pow_sub_pow hodd (y := 1) hx2 hseed2
    (fun h => hnot (hp.dvd_of_dvd_pow h)) hp1.ne'
  have hR := padicValNat.pow_sub_pow hodd (y := 1)
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp1.ne') hF
    (fun h => hnot (hp.dvd_of_dvd_pow h)) (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) ha.ne')
  simp only [one_pow, ← pow_mul] at hL hR
  rw [mul_comm (2*a) (p-1)] at hL
  have hpnd : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt hp1 (by omega)
  rw [hsplit, padicValNat.mul (by positivity) (by omega), padicValNat.eq_zero_of_not_dvd hminus,
    padicValNat.eq_zero_of_not_dvd hpnd] at hL
  rw [padicValNat.mul (by decide) ha.ne', padicValNat.eq_zero_of_not_dvd hnot] at hR
  simp only [Nat.factorization_def _ hp]
  omega

/-- A finite cutoff for the prime support and an individual multiplicity
bound for each prime give an explicit common multiple. -/
theorem dvd_cutoff_product {G P : ℕ} (E : ℕ → ℕ) (hG : G ≠ 0)
    (support : ∀ p ∈ G.primeFactors, p ≤ P)
    (multiplicity : ∀ p ∈ G.primeFactors, G.factorization p ≤ E p) :
    G ∣ ∏ p ∈ (Finset.Icc 2 P).filter Nat.Prime, p ^ E p := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp hd
  by_cases hj : j = 0
  · simp [hj]
  have hmem := hp.mem_primeFactors ((dvd_pow_self p hj).trans hd) hG
  have hexp := (hp.pow_dvd_iff_le_factorization hG).mp hd
  have hprime : p ∈ (Finset.Icc 2 P).filter Nat.Prime := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.two_le, support p hmem⟩, hp⟩
  exact (pow_dvd_pow p (hexp.trans (multiplicity p hmem))).trans
    (Finset.dvd_prod_of_mem (fun r => r ^ E r) hprime)

theorem le_cutoff_product {G P : ℕ} (E : ℕ → ℕ) (hG : G ≠ 0)
    (support : ∀ p ∈ G.primeFactors, p ≤ P)
    (multiplicity : ∀ p ∈ G.primeFactors, G.factorization p ≤ E p) :
    G ≤ ∏ p ∈ (Finset.Icc 2 P).filter Nat.Prime, p ^ E p := by
  apply Nat.le_of_dvd _ (dvd_cutoff_product E hG support multiplicity)
  exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)

/-- Exact odd-side formula, including the zero valuation when p is absent. -/
theorem gcd_valuation {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (hp : p.Prime) (hp2 : p ≠ 2) :
    (Nat.gcd (ordCompl[2] (n.factorization 2)) (2^(n.factorization 2)+1)).factorization p =
    n.factorization p -
      ((∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)).factorization p +
        (2^(p-1)-1 : ℕ).factorization p) := by
  let a := n.factorization 2
  have he : Even n := even_iff_two_dvd.mpr
    (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr ha.ne'))
  have hs := odd_supplier_balance hn he hp hp2
  rw [Nat.factorization_gcd (Nat.ordCompl_pos 2 ha.ne').ne' (Nat.succ_ne_zero _),
    Finsupp.inf_apply, Nat.factorization_ordCompl, Finsupp.erase_ne hp2]
  change min (a.factorization p) ((2^a+1 : ℕ).factorization p) = _
  change n.factorization p = (2^a+1 : ℕ).factorization p + _ at hs
  by_cases hd : p ∣ 2^a+1
  · have hval := binary_valuation (a := a) hp hp2 ha hd
    rw [hval, min_eq_left (Nat.le_add_left _ _)]
    rw [hval] at hs
    omega
  · have hz := Nat.factorization_eq_zero_of_not_dvd hd
    rw [hz, min_zero]
    rw [hz] at hs
    omega

/-- A common cutoff for primes at which the multiplicity in n exceeds both
the odd-component contribution and the base-two Fermat valuation. -/
def H1 : Prop := ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    6 ≤ a → Even a → (¬ ∃ e : ℕ, ordCompl[2] a = 3^e) →
    ∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)).factorization p +
        (2^(p-1)-1 : ℕ).factorization p < n.factorization p → p ≤ P

/-- For one fixed prime the unaccounted multiplicity is bounded over n.
This bound is allowed to vary with the prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ E : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    6 ≤ a → Even a → (¬ ∃ e : ℕ, ordCompl[2] a = 3^e) →
    n.factorization p ≤
      (∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)).factorization p +
        (2^(p-1)-1 : ℕ).factorization p + E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨P,hP⟩ hE
  classical
  let E (p : ℕ) : ℕ := if h : p.Prime ∧ p % 4 = 1 then (hE p h.1 h.2).choose else 0
  refine ⟨∏ p ∈ (Finset.Icc 2 P).filter Nat.Prime, p^E p, ?_⟩
  intro n hn a hfour ha he hthree hmod
  let G := Nat.gcd (ordCompl[2] a) (2^a+1)
  have hG : G ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)).ne'
  have hdata (p : ℕ) (hm : p ∈ G.primeFactors) : p.Prime ∧ p % 4 = 1 :=
    ⟨Nat.prime_of_mem_primeFactors hm, (hmod _ (Nat.prime_of_mem_primeFactors hm)
      (Nat.dvd_of_mem_primeFactors hm)).2⟩
  apply le_cutoff_product E hG
  · intro p hm
    obtain ⟨hp,h4⟩ := hdata p hm
    have hx := gcd_valuation hn (by dsimp only [a] at ha; omega) hp (by omega)
    have hpos := hp.factorization_pos_of_dvd hG (Nat.dvd_of_mem_primeFactors hm)
    change G.factorization p = _ at hx
    exact hP n hn hfour ha he hthree p hp h4 (by omega)
  · intro p hm
    obtain ⟨hp,h4⟩ := hdata p hm
    have hx := gcd_valuation hn (by dsimp only [a] at ha; omega) hp (by omega)
    have hb := (hE p hp h4).choose_spec n hn hfour ha he hthree
    change G.factorization p = _ at hx
    simp only [E, dif_pos (show p.Prime ∧ p % 4 = 1 from ⟨hp,h4⟩)]
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2
