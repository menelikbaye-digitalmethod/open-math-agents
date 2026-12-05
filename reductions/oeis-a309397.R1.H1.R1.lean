import OMAReductions.R_oeis_a309397_R1
import Mathlib

/-! # Fifth-order harmonic divisibility at prime indices

An odd composite prime power violates the A309397 numerator test only if the
prime square for the same prime already violates it. For a prime p ≥ 5 this
is equivalent to fifth-order divisibility of the numerator of H_(p−1).
The exponent no longer appears in either remaining hypothesis. The prime 3
is handled from the exact value H₈ = 761/280.

The split uses the published limit of 10^11 in the Wolstenholme-prime search of
Booker, Hathi, Mossinghoff and Trudgian (arXiv:2101.11157). The finite child asks
for the absence of fifth-order divisibility through this bound. The second child
asks for the precise allowable valuations at larger Wolstenholme primes. This
is the n=p−1 case of the conjecture attributed to Boyd in Carofiglio, Cherubini
and Gambini (DOI 10.1017/S0004972725100154, Conjecture 1.3).

The pairing argument proves the needed Duparc–Peremans reciprocal-unit
congruence (1955, Theorem 1; equation 58 of Meštrović, arXiv:1111.3057).
We use ellisjr’s harmonic numerator reduction (PR 57835). DanielJ1222 observed
the valuation descent under an initial bound in desk note 472477.
-/

namespace OMA.R_oeis_a309397_R1_H1_R1

namespace PrimeUnitSum

/-- The squares of all units sum to zero whenever 2 and 3 are units. -/
private theorem sum_unit_squares {R : Type*} [CommRing R] [Fintype Rˣ]
    (two : IsUnit (2:R)) (three : IsUnit (3:R)) : (∑ u : Rˣ, (u:R)^2) = 0 := by
  classical
  let s : R := ∑ u : Rˣ, (u:R)^2
  have perm := Equiv.sum_comp (Equiv.mulLeft two.unit) (fun u : Rˣ => (u:R)^2)
  change (∑ u : Rˣ, ((two.unit*u:Rˣ):R)^2) = s at perm
  simp only [Units.val_mul, IsUnit.unit_spec, mul_pow, ←Finset.mul_sum] at perm
  have zero : (3:R)*s = 0 := by linear_combination perm
  exact three.mul_right_inj.mp (by simpa only [mul_zero] using zero)

/-- Cancellation of the inverse squares of the reduced residues modulo p^a. -/
theorem square_zero (p a : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (ha : 0 < a) :
    (∑ k ∈ (Finset.range (p^a)).filter (fun k => ¬p∣k), ((k : ZMod (p^a))⁻¹)^2) = 0 := by
  classical
  have prime : p.Prime := Fact.out
  let : NeZero (p^a) := ⟨pow_ne_zero a prime.ne_zero⟩
  let R := ZMod (p^a)
  have hu (k : ℕ) : IsUnit (k : R) ↔ ¬p∣k := ZMod.isUnit_natCast_iff_not_dvd_pow prime ha
  have two : IsUnit (2:R) := (hu 2).2 (by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  have three : IsUnit (3:R) := (hu 3).2 (by intro h; have := Nat.le_of_dvd (by decide : 0<3) h; omega)
  have reindex : (∑ u : Rˣ, ((u:R)⁻¹)^2) =
      ∑ k ∈ (Finset.range (p^a)).filter (fun k => ¬p∣k), ((k:R)⁻¹)^2 := by
    apply Finset.sum_bij (fun (u : Rˣ) _ => (u:R).val)
    · intro u _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), (hu _).1 ?_⟩
      exact (ZMod.natCast_zmod_val (u : ZMod (p^a))).symm ▸ u.isUnit
    · intro u _ v _ h
      exact Units.ext (ZMod.val_injective _ h)
    · intro k hk
      obtain ⟨bnd,hk⟩ := Finset.mem_filter.mp hk
      have unit := (hu k).2 hk
      exact ⟨unit.unit,Finset.mem_univ _,by rw [IsUnit.unit_spec,ZMod.val_natCast_of_lt (Finset.mem_range.mp bnd)]⟩
    · intro u _
      rw [ZMod.natCast_zmod_val]
  rw [←reindex]
  have changeInv (u : Rˣ) : ((u:R)⁻¹)^2 = ((u⁻¹:Rˣ):R)^2 :=
    congrArg (· ^ 2) (ZMod.inv_coe_unit u)
  simp_rw [changeInv]
  exact (Equiv.sum_comp (Equiv.inv Rˣ) (fun u : Rˣ => (u:R)^2)).trans (sum_unit_squares two three)

end PrimeUnitSum

namespace PrimeUnitSum
open Finset


theorem member {p a k : ℕ} (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) : k < p^a ∧ ¬p∣k :=
  ⟨mem_range.mp (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩

theorem member_pos {p a k : ℕ} (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) : 0<k := by
  have h := (member hk).2
  by_contra! he
  simp [show k=0 by omega] at h

theorem reflect {p a k : ℕ} (ha : 0<a) (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) : p^a-k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)) := by
  obtain ⟨hlt, hn⟩ := member hk
  have hpos := member_pos hk
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
  intro hd
  have hp : p∣p^a := dvd_pow_self _ (by omega)
  exact hn (by simpa [Nat.sub_sub_self hlt.le] using Nat.dvd_sub hp hd)

theorem denom_dvd {p a k : ℕ} (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) : k ∣ ((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ) :=
  dvd_prod_of_mem id hk

theorem p_not_dvd_denom (p a : ℕ) [Fact p.Prime] : ¬p∣((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ) := by
  apply (Nat.prime_iff.mp (Fact.out : p.Prime)).not_dvd_finsetProd
  exact fun k hk => (member hk).2

theorem denom_pos (p a : ℕ) : 0<((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ) := Finset.prod_pos (fun _ h => member_pos h)

theorem odd_weight (p a : ℕ) [Fact p.Prime] (hp : 3≤p) :
    padicValRat p ((2:ℚ)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2)=0 := by
  have he : ¬ p∣2 := fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  have hh : padicValRat p (2:ℚ)=0 := by
    change padicValRat p ((2:ℕ):ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd he, Nat.cast_zero]
  rw [padicValRat.mul (by norm_num) (by exact_mod_cast (pow_pos (denom_pos p a) 2).ne'),
    hh, padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (p_not_dvd_denom p a)]
  simp

theorem sum_reflect {p a : ℕ} (ha : 0<a) (f : ℕ → ℚ) :
    (∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), f (p^a-k)) = ∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), f k := by
  apply sum_nbij' (fun k => p^a-k) (fun k => p^a-k) (fun _ => reflect ha) (fun _ => reflect ha)
  · intro k hk; exact Nat.sub_sub_self (member hk).1.le
  · intro k hk; exact Nat.sub_sub_self (member hk).1.le
  · intro _ _; rfl

theorem pair_identity (p a : ℕ) (ha : 0<a) :
    ((2:ℚ)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2) * (∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹) = (p^a:ℕ) * (((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ):ℚ) := by
  have reflected :=  sum_reflect (p:=p) ha (fun k => (k:ℚ)⁻¹)
  push_cast only [Nat.cast_sum, Nat.cast_mul]
  calc
    _ = (∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), ((k:ℚ)⁻¹+((p^a-k:ℕ):ℚ)⁻¹))*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2 := by
      rw [sum_add_distrib, reflected]; ring
    _ = _ := by
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro k hk
      have h := member hk
      have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast (member_pos hk).ne'
      have hl' : ((p^a-k:ℕ):ℚ) ≠ 0 := by exact_mod_cast (member_pos (reflect ha hk)).ne'
      rw [Nat.cast_div (denom_dvd hk) hk', Nat.cast_div (denom_dvd (reflect ha hk)) hl']
      have he : (k:ℚ) + ((p^a-k:ℕ):ℚ) = ((p^a:ℕ):ℚ) := by exact_mod_cast Nat.add_sub_of_le h.1.le
      rw [← he]
      field_simp
      ring

theorem harmonic_pos (p a : ℕ) [Fact p.Prime] (ha : 0<a) : 0<(∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h : 1 ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)) := mem_filter.mpr ⟨mem_range.mpr (one_lt_pow₀ hp (by omega)), by
    intro hd; have := Nat.le_of_dvd Nat.one_pos hd; omega⟩
  apply Finset.sum_pos' (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg k))
  exact ⟨1,h,by norm_num⟩

theorem pair_val_eq (p a : ℕ) [Fact p.Prime] (hp : 3≤p) (ha : 0<a) :
    padicValRat p ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹)) = a+(padicValNat p (((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ)):ℤ) := by
  have hw : (2:ℚ)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2 ≠ 0 := by
    have h : 0<(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ) := by exact_mod_cast denom_pos p a
    positivity
  have hu := (harmonic_pos p a ha).ne'
  have hN : ((p^a:ℕ):ℚ)≠0 := by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos a).ne'
  have hn : (((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ):ℚ) ≠ 0 := by
    intro h
    have := pair_identity p a ha
    rw [h,mul_zero] at this
    exact (mul_ne_zero hw hu) this
  have h := congrArg (padicValRat p) (pair_identity p a ha)
  rw [padicValRat.mul hw hu, odd_weight p a hp, zero_add, padicValRat.mul hN hn,
    Nat.cast_pow, padicValRat.pow, padicValRat.self (by omega), mul_one, padicValRat.of_nat] at h
  exact h

theorem pair_valuation (p a : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (ha : 0<a) :
    (a:ℤ) ≤ padicValRat p (∑ k ∈ (Finset.range (p^a)).filter (fun k=> ¬p∣k), (k:ℚ)⁻¹) := by
  change _ ≤ padicValRat p ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹))
  rw [pair_val_eq p a hp ha]
  omega
end PrimeUnitSum

namespace PrimeUnitSum
open Finset

theorem modular_quotient {p a k : ℕ} [Fact p.Prime] (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) :
    ((((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/k:ℕ):ZMod (p^a)) = (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ZMod (p^a))*(k:ZMod (p^a))⁻¹ := by
  have cop : Nat.Coprime k (p^a) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (member hk).2).symm.pow_right a
  have eq := congrArg (fun n : ℕ => (n:ZMod (p^a))) (Nat.div_mul_cancel (denom_dvd hk))
  simp only [Nat.cast_mul] at eq
  rw [← eq, mul_assoc, ZMod.coe_mul_inv_eq_one _ cop, mul_one]

theorem paired_dvd (p a : ℕ) [Fact p.Prime] (hp : 5≤p) (ha : 0<a) :
    p^a ∣ ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast only [Nat.cast_sum, Nat.cast_mul]
  calc
    _ = ∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)),
        (-(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ZMod (p^a))^2)*((k:ZMod (p^a))⁻¹)^2 := by
      apply sum_congr rfl
      intro k hk
      have hc : Nat.Coprime k (p^a) :=
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (member hk).2).symm.pow_right a
      have reflected : ((p^a-k:ℕ):ZMod (p^a)) = -(k:ZMod (p^a)) := by
        rw [Nat.cast_sub (member hk).1.le, ZMod.natCast_self, zero_sub]
      have invrefl : ((p^a-k:ℕ):ZMod (p^a))⁻¹ = -(k:ZMod (p^a))⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        rw [reflected, neg_mul_neg, ZMod.coe_mul_inv_eq_one _ hc]
      rw [modular_quotient hk, modular_quotient (reflect ha hk), invrefl]
      ring
    _ = 0 := by
      rw [← mul_sum, show (∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), ((k:ZMod (p^a))⁻¹)^2) = 0 from square_zero p a hp ha, mul_zero]

theorem valuation (p a : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (ha : 0<a) :
    (2*a:ℤ) ≤ padicValRat p (∑ k ∈ (Finset.range (p^a)).filter (fun k=> ¬p∣k), (k:ℚ)⁻¹) := by
  change _ ≤ padicValRat p ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹))
  rw [pair_val_eq p a (by omega) ha]
  have hpos : ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ) ≠ 0 := by
    intro h
    have ident := pair_identity p a ha
    have hD : (0:ℚ) < ((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ) := by exact_mod_cast denom_pos p a
    have hU := harmonic_pos p a ha
    rw [h,Nat.cast_zero,mul_zero] at ident
    nlinarith [mul_pos (show 0<(2:ℚ)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2 by positivity) hU]
  have h := (padicValNat_dvd_iff_le hpos).1 (paired_dvd p a hp ha)
  omega

end PrimeUnitSum

/-! Separate the denominators divisible by a fixed prime in a harmonic number,
and express divisibility of a reduced numerator using its rational valuation. -/

namespace PrimeHarmonicLayers

theorem harmonic_range {N : ℕ} (hN : 0 < N) :
    harmonic (N-1) = ∑ k ∈ Finset.range N, (k:ℚ)⁻¹ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  simp [harmonic, Finset.sum_range_succ']

theorem split_mul {p N : ℕ} (hp : 0 < p) (hN : 0 < N) :
    harmonic (p*N-1) = harmonic (N-1)/(p:ℚ) +
      ∑ k ∈ (Finset.range (p*N)).filter (fun k => ¬p ∣ k), (k:ℚ)⁻¹ := by
  classical
  rw [harmonic_range (Nat.mul_pos hp hN), harmonic_range hN]
  have part : ((Finset.range (p*N)).filter (p ∣ ·)) =
      (Finset.range N).image (p*·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, j, rfl⟩
      exact ⟨j, (Nat.mul_lt_mul_left hp).mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hp).mpr hj, dvd_mul_right p j⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p*N)) (p ∣ ·)]
  congr 1
  rw [part, Finset.sum_image (by intro a _ b _ eq; exact Nat.eq_of_mul_eq_mul_left hp eq),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [div_eq_mul_inv, mul_comm]

theorem split (p a : ℕ) [Fact p.Prime] :
    harmonic (p^(a+1)-1) = harmonic (p^a-1)/(p:ℚ) +
      ∑ k ∈ (Finset.range (p^(a+1))).filter (fun k => ¬p∣k), (k:ℚ)⁻¹ := by
  simpa only [pow_succ'] using split_mul (p := p) (N := p^a) (Fact.out : p.Prime).pos
    (pow_pos (Fact.out : p.Prime).pos a)

theorem num_iff {p k : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) (hk : 0 < k) :
    p^k ∣ q.num.natAbs ↔ (k : ℤ) ≤ padicValRat p q := by
  have prime : p.Prime := Fact.out
  have nonzero : q.num.natAbs ≠ 0 := by simpa using hq
  change p^k ∣ q.num.natAbs ↔ (k : ℤ) ≤ (padicValNat p q.num.natAbs : ℤ) - padicValNat p q.den
  constructor
  · intro h
    have hd : p ∣ q.num.natAbs := dvd_trans (dvd_pow_self p hk.ne') h
    have nd : ¬p ∣ q.den := by
      intro hp
      have hdiv := Nat.dvd_gcd hd hp
      rw [show q.num.natAbs.gcd q.den = 1 from q.reduced] at hdiv
      exact prime.not_dvd_one hdiv
    rw [padicValNat.eq_zero_of_not_dvd nd]
    have := (Nat.pow_dvd_iff_le_padicValNat prime.ne_one nonzero).1 h
    omega
  · intro h
    apply (Nat.pow_dvd_iff_le_padicValNat prime.ne_one nonzero).2
    omega


end PrimeHarmonicLayers

/-! The rational-valuation test on the registered harmonic numerator. -/

namespace PrimeHarmonicLayers

theorem harmonicNum_iff {p k m : ℕ} [Fact p.Prime] (hm : 0 < m) (hk : 0 < k) :
    p^k ∣ OMA.S_oeis_a309397.harmonicNum m ↔ (k : ℤ) ≤ padicValRat p (harmonic m) := by
  rw [OMA.S_oeis_a309397.harmonicNum, OMA.R_oeis_a309397_R1.sum_eq_harmonic]
  exact num_iff (harmonic_pos hm.ne').ne' hk

theorem square_iff {p a : ℕ} [Fact p.Prime] (ha : 0 < a) :
    (p^a)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p^a-1) ↔
      (2 : ℤ)*a ≤ padicValRat p (harmonic (p^a-1)) := by
  have hpa : 1 < p^a := one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'
  rw [← pow_mul, harmonicNum_iff (by omega) (by omega)]
  push_cast
  rw [mul_comm]


end PrimeHarmonicLayers

namespace HarmonicPropagation

/-- A term below the next unit shell loses exactly one unit of valuation. -/
theorem valuation_step {p : ℕ} [Fact p.Prime] {s t u : ℚ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (step : t = s / p + u)
    (gap : padicValRat p s - 1 < padicValRat p u) :
    padicValRat p t = padicValRat p s - 1 := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have divval : padicValRat p (s / p) = padicValRat p s - 1 := by
    rw [padicValRat.div hs hp, padicValRat.self (Fact.out : p.Prime).one_lt]
  rw [step, padicValRat.add_eq_of_lt (step ▸ ht) (div_ne_zero hs hp) hu (divval ▸ gap), divval]

/-- A sufficiently divisible shell does not affect a fixed divisibility test. -/
theorem threshold_step {p : ℕ} [Fact p.Prime] {s t u : ℚ} {z : ℤ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (step : t = s / p + u)
    (high : z ≤ padicValRat p u) :
    z ≤ padicValRat p t ↔ z + 1 ≤ padicValRat p s := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases good : z + 1 ≤ padicValRat p s
  · have lower := padicValRat.min_le_padicValRat_add (p := p) (step ▸ ht)
    rw [padicValRat.div hs hp, padicValRat.self (Fact.out : p.Prime).one_lt, ← step] at lower
    exact iff_of_true ((le_min (by omega) high).trans lower) good
  · have eqval := valuation_step hs ht hu step (by omega)
    omega

/-- Once the square-index valuation falls below four, every further index
loses exactly one unit, even with only a first-power unit-shell estimate. -/
theorem propagate {p : ℕ} [Fact p.Prime] (f u : ℕ → ℚ)
    (hf : ∀ k, 0 < k → f k ≠ 0) (hu : ∀ k, 0 < k → u k ≠ 0)
    (step : ∀ k, 0 < k → f (k + 1) = f k / p + u (k + 1))
    (high : ∀ k : ℕ, 3 ≤ k → (k : ℤ) ≤ padicValRat p (u k))
    (good : padicValRat p (f 2) < 4) (j : ℕ) :
    padicValRat p (f (j+2)) = padicValRat p (f 2) - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hhigh := high (j+3) (by omega)
    have gap : padicValRat p (f (j+2)) - 1 < padicValRat p (u (j+3)) := by
      rw [ih]; omega
    have next := valuation_step (hf (j+2) (by omega)) (hf (j+3) (by omega))
      (hu (j+3) (by omega)) (step (j+2) (by omega)) gap
    rw [next, ih]; omega

end HarmonicPropagation

namespace PrimeHarmonicCriterion

private theorem nonzero (p a : ℕ) [Fact p.Prime] (ha : 0<a) : harmonic (p^a-1) ≠ 0 := by
  apply (harmonic_pos ?_).ne'
  have := Nat.one_lt_pow (Nat.ne_of_gt ha) (Fact.out : p.Prime).one_lt
  omega

/-- Testing only the square index suffices to determine all subsequent valuations. -/
theorem above_square (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (good : padicValRat p (harmonic (p^2-1)) < 4) (j : ℕ) :
    padicValRat p (harmonic (p^(j+2)-1)) = padicValRat p (harmonic (p^2-1)) - j := by
  exact HarmonicPropagation.propagate (p := p) (fun k => harmonic (p^k-1))
    (fun a : ℕ => (∑ k ∈ (Finset.range (p^a)).filter (fun k => ¬p∣k), (k:ℚ)⁻¹)) (fun k hk => nonzero p k hk)
    (fun k hk => (PrimeUnitSum.harmonic_pos p k hk).ne')
    (fun k _ => PrimeHarmonicLayers.split p k)
    (fun k hk => PrimeUnitSum.pair_valuation p k hp (by omega)) good j

/-- For p≥5 the first layer transfers the fourth-order test at p² exactly to
   the fifth-order test at p. -/
theorem square_threshold (p : ℕ) [Fact p.Prime] (hp : 5≤p) :
    4 ≤ padicValRat p (harmonic (p^2-1)) ↔ 5 ≤ padicValRat p (harmonic (p-1)) := by
  have e := HarmonicPropagation.threshold_step (z := 4) (nonzero p 1 (by decide))
    (nonzero p 2 (by decide)) (PrimeUnitSum.harmonic_pos p 2 (by decide)).ne'
    (PrimeHarmonicLayers.split p 1) (PrimeUnitSum.valuation p 2 hp (by decide))
  simpa using e

/-- When the ordinary harmonic numerator fails the fifth-order test, the
   valuation has an explicit formula at every higher prime power. -/
theorem exact_above (p : ℕ) [Fact p.Prime] (hp : 5≤p)
    (good : padicValRat p (harmonic (p-1))<5) (j : ℕ) :
    padicValRat p (harmonic (p^(j+2)-1)) = padicValRat p (harmonic (p-1)) - (j+1) := by
  have square : padicValRat p (harmonic (p^2-1)) < 4 := lt_of_not_ge (fun h =>
    good.not_ge ((square_threshold p hp).1 h))
  have high := PrimeUnitSum.valuation p 2 hp (by decide)
  have gap : padicValRat p (harmonic (p^1-1)) - 1 <
      padicValRat p (∑ k ∈ (Finset.range (p^2)).filter (fun k => ¬p∣k), (k:ℚ)⁻¹) := by
    simp only [pow_one]; change (4:ℤ) ≤ padicValRat p (∑ k ∈ (Finset.range (p^2)).filter (fun k => ¬p∣k), (k:ℚ)⁻¹) at high
    omega
  have eq2 := HarmonicPropagation.valuation_step (nonzero p 1 (by decide))
    (nonzero p 2 (by decide)) (PrimeUnitSum.harmonic_pos p 2 (by decide)).ne'
    (PrimeHarmonicLayers.split p 1) gap
  simp only [pow_one] at eq2
  rw [above_square p (by omega) square j, eq2]; omega

/-- The prime 3 is outside Wolstenholme's congruence. Its entire tower starts
   from H₈=761/280 with 3-adic valuation zero. -/
theorem three_above (j : ℕ) : padicValRat 3 (harmonic (3^(j+2)-1)) = -(j:ℤ) := by
  have h8 : harmonic (3^2-1) = (761/280 : ℚ) := by
    change harmonic 8 = _
    norm_num [harmonic, Finset.sum_range_succ]
  have start : padicValRat 3 (harmonic (3^2-1)) = 0 := by
    rw [h8, padicValRat.div (by norm_num) (by norm_num)]
    change padicValRat 3 (761 : ℕ) - padicValRat 3 (280 : ℕ) = 0
    rw [padicValRat.of_nat, padicValRat.of_nat]
    rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣761),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣280)]; rfl
  rw [above_square 3 (by decide) (by omega) j, start]; omega

end PrimeHarmonicCriterion

namespace PrimeHarmonicCriterion

/-- The fifth-order divisibility at p is exactly the target's square-divisibility
   test at the single composite input p². -/
theorem registered_square_test (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p^2)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p^2-1) ↔
      p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) := by
  rw [PrimeHarmonicLayers.square_iff (p := p) (by decide : 0 < 2),
      PrimeHarmonicLayers.harmonicNum_iff (by omega : 0 < p-1) (by decide : 0 < 5)]
  exact square_threshold p hp

/-- At all odd primes, a failure at any exponent already implies failure at
   exponent two for the same prime. -/
theorem only_square (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (a : ℕ) (ha : 2 ≤ a) :
    (p^a)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p^a-1) →
    (p^2)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p^2-1) := by
  rw [PrimeHarmonicLayers.square_iff (p := p) (by omega : 0<a),
    PrimeHarmonicLayers.square_iff (p := p) (by decide : 0<2)]
  intro h
  by_contra fail
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
  have val := above_square p hp (by norm_num at fail; omega) j
  rw [Nat.add_comm 2 j] at h
  omega

/-- The registered prime-power assertion is equivalent to the absence of
   fifth-order divisibility at the ordinary harmonic indices p−1, p≥5. -/
theorem registered_iff : OMA.R_oeis_a309397_R1.H1 ↔
    ∀ p : ℕ, p.Prime → 5 ≤ p → ¬p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) := by
  constructor
  · intro root p hp large high
    let : Fact p.Prime := ⟨hp⟩
    have odd := hp.odd_of_ne_two (by omega)
    have notPrime : ¬(p^2).Prime := Nat.Prime.not_prime_pow (by decide)
    have pp : IsPrimePow (p^2) := (isPrimePow_nat_iff _).2 ⟨p,2,hp,by decide,rfl⟩
    exact root (p^2) (by nlinarith) (odd.pow) notPrime pp ((registered_square_test p large).2 high)
  · intro base n _ odd composite power hit
    obtain ⟨p,a,prime,positive,rfl⟩ := (isPrimePow_nat_iff n).1 power
    let : Fact p.Prime := ⟨prime⟩
    have a2 : 2 ≤ a := by
      by_contra h
      have a1 : a=1 := by omega
      exact composite (by simpa [a1] using prime)
    have p2 : p ≠ 2 := by
      rintro rfl
      have ht : Even ((2:ℕ)^a) := (even_two : Even (2:ℕ)).pow_of_ne_zero positive.ne'
      exact Nat.not_even_iff_odd.mpr odd ht
    have p3 : 3 ≤ p := by have := prime.two_le; omega
    have square := only_square p p3 a a2 hit
    by_cases p5 : 5 ≤ p
    · exact base p prime p5 ((registered_square_test p p5).1 square)
    · have e3 : p=3 := by
        have d := prime.eq_two_or_odd.resolve_left p2
        omega
      subst p
      have bound := (PrimeHarmonicLayers.square_iff (p := 3) (by decide : 0<2)).1 square
      have zero := three_above 0
      norm_num at zero bound
      omega

end PrimeHarmonicCriterion

/-- Finite prime-index check through the published search bound. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 10^11 →
  ¬p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1)

/-- Beyond that search, the valuation at any Wolstenholme prime is three or four. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 10^11 < p →
  p^3 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) →
  padicValRat p (harmonic (p-1)) = 3 ∨ padicValRat p (harmonic (p-1)) = 4

theorem main : H1 → H2 → OMA.R_oeis_a309397_R1.H1 := by
  intro finite large
  apply PrimeHarmonicCriterion.registered_iff.mpr
  intro p prime hp high
  by_cases short : p ≤ 10^11
  · exact finite p prime hp short high
  · let : Fact p.Prime := ⟨prime⟩
    have low : p^3 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) :=
      (pow_dvd_pow p (by decide : 3≤5)).trans high
    have bad := (PrimeHarmonicLayers.harmonicNum_iff (p:=p) (by omega : 0<p-1) (by decide : 0<5)).1 high
    rcases large p prime (by omega) low with three | four <;> omega

end OMA.R_oeis_a309397_R1_H1_R1
