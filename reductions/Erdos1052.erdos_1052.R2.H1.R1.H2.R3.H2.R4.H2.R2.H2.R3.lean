import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2
import Mathlib

/-!
# Charging supplier exponent valuations to larger primes

For an odd prime q, the q-valuation of an exponent in a shift 1+r^e
is bounded by the number of its prime factors p congruent to 1 modulo q,
with a one-unit allowance at the binary base. Each q-power layer introduces
a fresh such prime. Double counting the layers across all suppliers bounds
their total by the global valuation mass of primes p congruent to 1 modulo q.
The two residual estimates bound the base contribution and this larger-prime
mass. The supplier LTE lemma is due to @rautej1 (desk note #410377,
also used in PR #102772). The new ingredient is the unconditional charge.
-/

-- Credit: @dotneet
-- uses note #410377

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2_H2_R3
open Finset
theorem quotient_common {x q p : ℕ} (ho : Odd q)
    (hxp : p ∣ x + 1) (hc : p ∣ (x^q+1)/(x+1)) : p ∣ q := by
  have hdiv : x+1 ∣ x^q+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  let c := (x^q+1)/(x+1)
  have hm : c*(x+1) = x^q+1 := Nat.div_mul_cancel hdiv
  have hgeom := geom_sum_mul (- (x : ℤ)) q
  have hpow : (-(x : ℤ))^q = -((x : ℤ)^q) := ho.neg_pow _
  rw [hpow] at hgeom
  have hcast : (c:ℤ)*((x:ℤ)+1)=(x:ℤ)^q+1 := by exact_mod_cast hm
  have hg : (∑ i ∈ range q, (-(x:ℤ))^i) = (c:ℤ) := by
    apply mul_right_cancel₀ (show ((x:ℤ)+1) ≠ 0 by positivity)
    linarith only [hgeom,hcast]
  have hmod := congrArg (fun z : ℤ => (z : ZMod p)) hg
  push_cast at hmod
  have hx0 := (ZMod.natCast_eq_zero_iff (x+1) p).mpr hxp
  push_cast at hx0
  have hx1 : -(x : ZMod p) = 1 := by linear_combination -hx0
  have hc0 : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).mpr hc
  apply (ZMod.natCast_eq_zero_iff q p).mp
  simpa [hx1,hc0] using hmod

theorem large_pow {x : ℕ} (hx : 3 ≤ x) {q : ℕ} (hq : 3 ≤ q) :
    q*(x+1) < x^q+1 := by
  induction q, hq using Nat.le_induction with
  | base => nlinarith [sq_nonneg (x:ℤ), Nat.pow_le_pow_left hx 2, Nat.pow_le_pow_left hx 3]
  | succ k hk ih =>
    rw [pow_succ]
    have hlin := Nat.mul_le_mul_right (x+1) (show 1 ≤ k by omega)
    have hpos : x + 1 ≤ x^k := by simpa using (le_trans hlin (Nat.le_of_lt_succ ih))
    nlinarith

theorem new_factor {x q : ℕ} (hx : 3 ≤ x) (hq : q.Prime) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x^q+1 ∧ ¬p ∣ x+1 := by
  let : Fact q.Prime := ⟨hq⟩
  let c := (x^q+1)/(x+1)
  have hdiv : x+1 ∣ x^q+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  have hm : c*(x+1)=x^q+1 := Nat.div_mul_cancel hdiv
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    rcases ho with ⟨t, ht⟩
    omega
  have hlarge := large_pow hx hq3
  have hqc : q < c := by
    by_contra! h
    have := Nat.mul_le_mul_right (x+1) h
    omega
  have hc0 : c ≠ 0 := by omega
  by_contra! hn
  have hunique : ∀ {p}, Nat.Prime p → p ∣ c → p = q := by
    intro p hp hd
    have hd' : p ∣ x^q+1 := hm ▸ dvd_mul_of_dvd_left hd _
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (quotient_common ho (hn p hp hd') hd)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hc0 hunique
  obtain ⟨p, hpp, hpc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  have hqd : q ∣ c := hunique hpp hpc ▸ hpc
  have hqbig : q ∣ x^q+1 := hm ▸ dvd_mul_of_dvd_left hqd _
  have hqs := hn q hq hqbig
  have hnot : ¬ q ∣ x := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_right h).mp hqs)
  have hlte := padicValNat.pow_add_pow ho hqs hnot ho
  simp only [one_pow] at hlte
  simp only [← Nat.factorization_def _ hq] at hlte
  have hval := congrArg (fun a : ℕ => a.factorization q) hm
  simp only [Nat.factorization_mul hc0 (by omega : x+1 ≠ 0), Finsupp.add_apply] at hval
  have h1 : c.factorization q = 1 := by
    simpa [Nat.Prime.factorization_self hq] using (show c.factorization q = q.factorization q by omega)
  have hlen := congrArg (fun a : ℕ => a.factorization q) hpow
  simp only [Nat.factorization_pow_self hq] at hlen
  have : c.primeFactorsList.length = 1 := by omega
  rw [this, pow_one] at hpow
  omega

theorem fresh_residue {x q p : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : Odd q)
    (hd : p ∣ x^q+1) (hn : ¬p ∣ x+1) : q ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hx
  have hpow : (-(x:ZMod p))^q = 1 := by rw [ho.neg_pow]; linear_combination -hx
  have hne : -(x:ZMod p) ≠ 1 := by
    intro h
    apply hn
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -h
  have hnz : -(x:ZMod p) ≠ 0 := by
    intro h
    simp [h, zero_pow hq.ne_zero] at hpow
  rw [← orderOf_eq_prime hpow hne]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)


theorem support_step {x q : ℕ} (hx : 3 ≤ x) (hq : q.Prime) (ho : Odd q) :
    (((x+1).primeFactors.filter fun p => q ∣ p-1)).card < (((x^q+1).primeFactors.filter fun p => q ∣ p-1)).card := by
  have hd : x+1 ∣ x^q+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  have sub : ((x+1).primeFactors.filter fun p => q ∣ p-1) ⊆ ((x^q+1).primeFactors.filter fun p => q ∣ p-1) :=
    Finset.filter_subset_filter _ (Nat.primeFactors_mono hd (by positivity))
  obtain ⟨p, hp, hnew, hold⟩ := new_factor hx hq ho
  have hmem : p ∈ ((x^q+1).primeFactors.filter fun p => q ∣ p-1) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hnew, by positivity⟩,
      fresh_residue hp hq ho hnew hold⟩
  have hnot : p ∉ ((x+1).primeFactors.filter fun p => q ∣ p-1) := fun h => hold
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => hnot (eq ▸ hmem)⟩)

theorem tower_bound {q x : ℕ} (hx : 3 ≤ x) (hq : q.Prime) (ho : Odd q) (t : ℕ) :
    t ≤ (((x^(q^t)+1).primeFactors.filter fun p => q ∣ p-1)).card := by
  induction t with
  | zero => omega
  | succ k ih =>
    have hk : 1 ≤ q^k := Nat.one_le_pow _ _ hq.pos
    have hxk : 3 ≤ x^(q^k) := le_trans hx (by
      simpa using pow_right_mono₀ (show 1 ≤ x by omega) hk)
    have hs := support_step hxk hq ho
    rw [pow_succ q, pow_mul]
    omega

theorem exponent_bound {q r e : ℕ} (hr : 2 ≤ r) (he : e ≠ 0) (hq : q.Prime) (ho : Odd q) :
    e.factorization q ≤ (((r^e+1).primeFactors.filter fun p => q ∣ p-1)).card + (if r=2 then 1 else 0) := by
  let t := e.factorization q
  let m := e / q^t
  have hm : m * q^t = e := Nat.div_mul_cancel (Nat.ordProj_dvd e q)
  have hmpos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => he (by rw [← hm, h, zero_mul]))
  have hb : r ≤ r^m := by simpa using pow_right_mono₀ (show 1 ≤ r by omega) hmpos
  by_cases h : 3 ≤ r^m
  · have ht := tower_bound h hq ho t
    rw [← pow_mul, hm] at ht
    change t ≤ _
    omega
  · have hr2 : r=2 := by omega
    simp only [hr2, if_true]
    change t ≤ _
    cases ht : t with
    | zero => omega
    | succ u =>
      have hq2 := hq.two_le
      have hi : 3 ≤ (r^m)^q := by
        have H := pow_right_mono₀ (show 1 ≤ r^m by omega) hq2
        nlinarith only [H, hb, hr, sq_nonneg (r^m-2:ℤ)]
      have hfinal := tower_bound hi hq ho u
      have heq : ((r^m)^q)^(q^u) = 2^e := by
        rw [← pow_mul, ← pow_succ', ← ht, ← pow_mul, hm, hr2]
      rw [heq] at hfinal
      omega

theorem factorization_shift {q r e : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hr : 1 < r) (he : e ≠ 0) (hs : q ∣ 1 + r ^ e) :
    (1 + r ^ e).factorization q =
      (r ^ (q - 1) - 1).factorization q + e.factorization q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have oddq := hq.odd_of_ne_two hodd
  have qgt : 2 < q := by have := hq.two_le; omega
  have hm : q - 1 ≠ 0 := by omega
  have htwo : ¬q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) qgt
  have hminus : ¬q ∣ q - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hbase : ¬q ∣ r := by
    intro h
    have hh : q ∣ r ^ e := h.trans (dvd_pow_self _ he)
    have : q ∣ 1 := (Nat.dvd_add_left hh).mp hs
    exact hq.not_dvd_one this
  have hcop := (hq.coprime_iff_not_dvd.mpr hbase).symm
  have hfermat := (Nat.ModEq.pow_totient hcop).symm.dvd'
  rw [Nat.totient_prime hq] at hfermat
  have hgt : 1 < r ^ e := one_lt_pow' hr he
  have hnofac : ¬q ∣ r ^ e - 1 := by
    intro hd
    have small := Nat.dvd_sub hs hd
    have diff : 1 + r ^ e - (r ^ e - 1) = 2 := by omega
    exact htwo (diff ▸ small)
  have hsplit : r ^ (e * 2) - 1 = (1 + r ^ e) * (r ^ e - 1) := by
    simpa only [pow_mul, one_pow, Nat.add_comm 1] using Nat.pow_two_sub_pow_two (r ^ e) 1
  have hsq : q ∣ r ^ (e * 2) - 1 := by
    rw [hsplit]
    exact dvd_mul_of_dvd_left hs _
  have hnodvd (k : ℕ) : ¬q ∣ r ^ k := fun h => hbase (hq.dvd_of_dvd_pow h)
  have lhs := padicValNat.pow_sub_pow (x := r ^ (e * 2)) (y := 1) oddq
    (one_lt_pow' hr (by positivity)) hsq (hnodvd _) hm
  have rhs := padicValNat.pow_sub_pow (x := r ^ (q - 1)) (y := 1) oddq
    (one_lt_pow' hr hm) hfermat (hnodvd _) (n := e * 2) (by positivity)
  simp only [one_pow, ← pow_mul] at lhs rhs
  rw [Nat.mul_comm (e * 2) (q - 1)] at lhs
  rw [hsplit, padicValNat.mul (by positivity) (by omega),
    padicValNat.eq_zero_of_not_dvd hnofac, padicValNat.eq_zero_of_not_dvd hminus] at lhs
  rw [padicValNat.mul he (by decide), padicValNat.eq_zero_of_not_dvd htwo] at rhs
  simp only [Nat.factorization_def _ hq]
  omega


private theorem charge {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (ho : Odd q) :
    (∑ r ∈ ((n.primeFactors.erase q).filter fun r => q ∣ (1 + r^n.factorization r)), (n.factorization r).factorization q) ≤
      (∑ p ∈ (n.primeFactors.filter fun p => q ∣ p-1), n.factorization p) + 1 := by
  obtain ⟨hnpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hbal
  change (∏ r ∈ n.primeFactors, (1 + r^n.factorization r)) = 2*n at hbal
  have hshift (r : ℕ) : (1 + r^n.factorization r) ≠ 0 := by dsimp; omega
  have subset (r : ℕ) (hr : r ∈ n.primeFactors) :
      (((1 + r^n.factorization r)).primeFactors.filter fun p => q ∣ p-1) ⊆ (n.primeFactors.filter fun p => q ∣ p-1) := by
    intro p hp
    obtain ⟨hps, hcon⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hps
    have hd := Nat.dvd_of_mem_primeFactors hps
    have h2n : p ∣ 2*n := hbal ▸ dvd_trans hd (Finset.dvd_prod_of_mem _ hr)
    have hne : p ≠ 2 := by rintro rfl; exact hq.not_dvd_one hcon
    have hd' : p ∣ n := (hpp.dvd_mul.mp h2n).resolve_left (fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hd', hnpos.ne'⟩,hcon⟩
  have entry (r : ℕ) (hr : r ∈ n.primeFactors) :
      ((((1 + r^n.factorization r)).primeFactors.filter fun p => q ∣ p-1)).card ≤ ∑ p ∈ (n.primeFactors.filter fun p => q ∣ p-1), ((1 + r^n.factorization r)).factorization p := calc
    _ = ∑ _p ∈ (((1 + r^n.factorization r)).primeFactors.filter fun p => q ∣ p-1), 1 := by simp
    _ ≤ ∑ p ∈ (((1 + r^n.factorization r)).primeFactors.filter fun p => q ∣ p-1), ((1 + r^n.factorization r)).factorization p := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      exact (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd (hshift r)
        (Nat.dvd_of_mem_primeFactors hp')
    _ ≤ _ := Finset.sum_le_sum_of_subset (subset r hr)
  have small : ((n.primeFactors.erase q).filter fun r => q ∣ (1 + r^n.factorization r)) ⊆ n.primeFactors := fun _ hr =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
  have expCap (r : ℕ) (hr : r ∈ n.primeFactors) :=
    exponent_bound (Nat.prime_of_mem_primeFactors hr).two_le
      ((Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hnpos.ne'
        (Nat.dvd_of_mem_primeFactors hr)).ne' hq ho
  calc
    _ ≤ ∑ r ∈ n.primeFactors, (n.factorization r).factorization q :=
      Finset.sum_le_sum_of_subset small
    _ ≤ ∑ r ∈ n.primeFactors, ((∑ p ∈ (n.primeFactors.filter fun p => q ∣ p-1), ((1 + r^n.factorization r)).factorization p) +
          (if r=2 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro r hr
      have ha := expCap r hr
      rw [Nat.add_comm (_^_) 1] at ha
      exact ha.trans (Nat.add_le_add_right (entry r hr) _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have mass (p : ℕ) (hp : p ∈ (n.primeFactors.filter fun p => q ∣ p-1)) :
          (∑ r ∈ n.primeFactors, ((1 + r^n.factorization r)).factorization p) = n.factorization p := by
        have hne : p ≠ 2 := by rintro rfl; exact hq.not_dvd_one (Finset.mem_filter.mp hp).2
        rw [← Nat.factorization_prod_apply (fun r _ => hshift r), hbal,
          Nat.factorization_mul (by decide : 2 ≠ 0) hnpos.ne', Finsupp.add_apply,
          Nat.prime_two.factorization, Finsupp.single_eq_of_ne hne, zero_add]
      rw [Finset.sum_congr rfl mass]
      apply Nat.add_le_add_left
      simp only [Finset.sum_ite_eq']
      split <;> decide

/-- Uniform base contribution of the actual suppliers. -/
def H1 : Prop := ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  q.Prime → q ≠ 2 → 2 ≤ n.factorization q →
  (∑ r ∈ ((n.primeFactors.erase q).filter fun r => q ∣ 1 + r^n.factorization r), (r^(q-1)-1).factorization q) ≤ B

/-- Uniform valuation mass of the prime divisors in the class 1 modulo q. -/
def H2 : Prop := ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  q.Prime → q ≠ 2 → 2 ≤ n.factorization q →
  (∑ p ∈ (n.primeFactors.filter fun p => q ∣ p-1), n.factorization p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2.H2 := by
  intro h1 h2 q
  obtain ⟨A,hA⟩ := h1 q
  obtain ⟨B,hB⟩ := h2 q
  refine ⟨A+B+1, fun n hn => ?_⟩
  dsimp only
  intro hS hq hc hbalance
  obtain ⟨r,hr,hdiv⟩ := (hq.prime.dvd_finsetProd_iff (fun p => p^n.factorization p)).mp hc
  obtain ⟨hrf, hr2, hre⟩ := Finset.mem_filter.mp hr
  have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hrf)).mp
    (hq.dvd_of_dvd_pow hdiv)
  subst r
  have hqe := hq.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hrf)
  have h2q : 2 ≤ n.factorization q := by omega
  have hbase := hA n hn hS hq hr2 h2q
  have hmass := hB n hn hS hq hr2 h2q
  have hcharge := charge hn hq (hq.odd_of_ne_two hr2)
  have hsum : (∑ r ∈ n.primeFactors.erase q, ((1 + r^n.factorization r)).factorization q) =
      ∑ r ∈ ((n.primeFactors.erase q).filter fun r => q ∣ (1 + r^n.factorization r)), ((1 + r^n.factorization r)).factorization q := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split <;> rename_i hd
    · rfl
    · exact (Nat.factorization_eq_zero_of_not_dvd hd).symm
  have hsplit : (∑ r ∈ ((n.primeFactors.erase q).filter fun r => q ∣ (1 + r^n.factorization r)), ((1 + r^n.factorization r)).factorization q) =
      (∑ r ∈ ((n.primeFactors.erase q).filter fun r => q ∣ (1 + r^n.factorization r)), (r^(q-1)-1).factorization q) +
        ∑ r ∈ ((n.primeFactors.erase q).filter fun r => q ∣ (1 + r^n.factorization r)), (n.factorization r).factorization q := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hrf' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
    have hrp := Nat.prime_of_mem_primeFactors hrf'
    exact factorization_shift hq hr2 hrp.one_lt
      (hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hrf')).ne'
      (Finset.mem_filter.mp hr).2
  change n.factorization q = ∑ r ∈ n.primeFactors.erase q, ((1 + r^n.factorization r)).factorization q at hbalance
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2_H2_R3
