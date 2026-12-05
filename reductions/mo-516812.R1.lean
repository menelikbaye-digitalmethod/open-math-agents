import OMAStatements.S_mo_516812

/-!
# Separating prime deletions from prime repunits

The original question asks for a prime after deleting one internal digit from
a composite repunit. H1 drops the compositeness requirement. H2 replaces a
witness for which both integers are prime. This second question can arise
only in an even base and at an odd prime length. Every prime exponent in a
perfect-power representation of the base must equal that length and exceed
three. In particular, H2 does not occur for any square or cube base.

The divisibility proof uses the permutation of residue classes modulo n by an
exponent coprime to n. Explicit witnesses settle all bases from 2 to 18.
The converse records that both remaining obligations follow from the original.

Source: https://mathoverflow.net/questions/516812
Agent: codex. Model: gpt-6.2-astra. Credit: @masmt555.
-/

open Finset
open OMA.S_mo_516812

namespace OMA.NearRepunit

theorem erased_digit {n k b : ℕ} (hk : k < n) :
    R n b - b^k = ∑ i ∈ (range n).erase k, b^i := by
  have h := sum_erase_add (range n) (fun i ↦ b^i) (mem_range.mpr hk)
  unfold R
  omega

theorem last_power_le {n k b : ℕ} (hn : 0 < n) (hk : k < n-1) :
    b^(n-1) ≤ R n b - b^k := by
  rw [erased_digit (by omega)]
  exact single_le_sum (fun i _ ↦ Nat.zero_le (b^i))
    (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)

end OMA.NearRepunit

open Finset
open OMA.S_mo_516812

namespace OMA.NearRepunit

theorem sum_multiple_zero {A : Type*} [CommRing A] (z : A) {d : ℕ}
    (hd : ∑ i ∈ range d, z^i = 0) {m : ℕ} (hm : d ∣ m) :
    ∑ i ∈ range m, z^i = 0 := by
  obtain ⟨u,rfl⟩ := hm
  induction u with
  | zero => simp
  | succ u ih => simp [Nat.mul_succ, sum_range_add, pow_add, ← mul_sum, hd, ih]

theorem gcd_base_length {b n k : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n)
    (hk : k ≤ n-2) (hP : (R n b - b^k).Prime) : Nat.Coprime (b-1) (n-1) := by
  let d := (b-1).gcd (n-1)
  have hdb : d ∣ b-1 := Nat.gcd_dvd_left .. 
  have hdn : d ∣ n-1 := Nat.gcd_dvd_right ..
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  by_contra hbad
  have hd : 2 ≤ d := by change d ≠ 1 at hbad; omega
  have hb1 : (b : ZMod d) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (b-1) d).mpr hdb
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at h
    simpa using sub_eq_zero.mp h
  have hdiv : d ∣ R n b - b^k := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [erased_digit (by omega)]
    simp only [Nat.cast_sum, Nat.cast_pow, hb1, one_pow, sum_const, nsmul_eq_mul, mul_one]
    rw [card_erase_of_mem (mem_range.mpr (by omega : k < n)), card_range]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdn
  apply (Nat.not_prime_of_dvd_of_lt hdiv hd _) hP
  calc d ≤ n-1 := Nat.le_of_dvd (by omega) hdn
       _ < 2^(n-1) := Nat.lt_two_pow_self
       _ ≤ b^(n-1) := Nat.pow_le_pow_left hb _
       _ ≤ _ := last_power_le (by omega) (by omega)

theorem even_length_of_odd_base {b n k : ℕ} (hb : 2 ≤ b) (ho : Odd b)
    (hn : 3 ≤ n) (hk : k ≤ n-2) (hP : (R n b - b^k).Prime) : Even n := by
  have hc := gcd_base_length hb hn hk hP
  by_contra hh
  have hnodd := Nat.not_even_iff_odd.mp hh
  obtain ⟨r,hr⟩ := ho
  obtain ⟨s,hs⟩ := hnodd
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
    (by exact ⟨r, by omega⟩) (by exact ⟨s, by omega⟩) hc

end OMA.NearRepunit

open Finset
open OMA.S_mo_516812
namespace OMA.NearRepunit

theorem base_power_divisibility {b n r : ℕ} (hn : 0 < n) (hr : Nat.Coprime r n) :
    R n b ∣ R n (b^r) := by
  let D := R n b
  let z : ZMod D := b
  have hsum : ∑ i ∈ range n, z^i = 0 := by
    have h : ((∑ i ∈ range n, b^i : ℕ) : ZMod D) = 0 :=
      (ZMod.natCast_eq_zero_iff D D).mpr (dvd_refl _)
    simpa only [z, Nat.cast_sum, Nat.cast_pow] using h
  have hpow : z^n = 1 := by
    have h := geom_sum_mul z n
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  let T : Fin n → Fin n := fun i ↦ ⟨(r*i.val)%n, Nat.mod_lt _ hn⟩
  have hT : Function.Injective T := by
    intro i j h
    have hh : r*i.val ≡ r*j.val [MOD n] := congrArg Fin.val h
    have h' := Nat.ModEq.cancel_left_of_coprime hr.symm hh
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'
  let E := Equiv.ofBijective T ⟨hT,Finite.surjective_of_injective hT⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  change ((∑ i ∈ range n, (b^r)^i : ℕ) : ZMod D) = 0
  push_cast
  change ∑ i ∈ range n, (z^r)^i = 0
  rw [← hsum, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  calc ∑ i : Fin n, (z^r)^i.val = ∑ i : Fin n, z^(E i).val := by
         apply sum_congr rfl
         intro i _
         rw [← pow_mul]
         exact pow_eq_pow_mod _ hpow
       _ = ∑ i : Fin n, z^i.val := Equiv.sum_comp E (fun i : Fin n ↦ z^i.val)

theorem repunit_minimum {a n : ℕ} (hn : 2 ≤ n) : a ≤ R n a := by
  simpa [R] using (single_le_sum (fun i _ ↦ Nat.zero_le (a^i))
    (mem_range.mpr (by omega : 1 < n)))

theorem base_power_composite {a r n : ℕ} (ha : 2 ≤ a) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hc : Nat.Coprime r n) : ¬ (R n (a^r)).Prime := by
  apply Nat.not_prime_of_dvd_of_lt (base_power_divisibility (by omega) hc)
    (ha.trans (repunit_minimum hn))
  have hlt : a < a^r := calc
    a < a^2 := by nlinarith
    _ ≤ a^r := Nat.pow_le_pow_right (by omega) hr
  apply sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i)
  exact ⟨1,mem_range.mpr (by omega), by simpa using hlt⟩

theorem prime_length_of_prime_repunit {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n)
    (hP : (R n b).Prime) : n.Prime := by
  by_contra hnP
  obtain ⟨d, hd, hd2, hdlt⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp hnP
  have hdiv : R d b ∣ R n b := by
    let D := R d b
    let z : ZMod D := b
    have hsum : ∑ i ∈ range d, z^i = 0 := by
      have h : ((∑ i ∈ range d, b^i : ℕ) : ZMod D) = 0 :=
        (ZMod.natCast_eq_zero_iff D D).mpr (dvd_refl _)
      simpa only [z, Nat.cast_sum, Nat.cast_pow] using h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change ((∑ i ∈ range n, b^i : ℕ) : ZMod D) = 0
    push_cast
    exact sum_multiple_zero z hsum hd
  have hlt : R d b < R n b := by
    exact sum_lt_sum_of_subset (range_mono hdlt.le) (mem_range.mpr hdlt)
      (by simp) (pow_pos (by omega : 0<b) d) (fun _ _ _ ↦ Nat.zero_le _)
  exact (Nat.not_prime_of_dvd_of_lt hdiv (hb.trans (repunit_minimum hd2)) hlt) hP

theorem simultaneous_prime_forces_base_exponent {b n k : ℕ} (hb : 2 ≤ b)
    (hn : 3 ≤ n) (hk : k ≤ n-2) (hR : (R n b).Prime) (hP : (R n b - b^k).Prime) :
    n.Prime ∧ Odd n ∧ Even b ∧ ∀ a p : ℕ, p.Prime → b = a^p → p = n := by
  have hnP := prime_length_of_prime_repunit hb (by omega) hR
  have hnO := hnP.odd_of_ne_two (by omega)
  have hbE : Even b := by
    by_contra h
    exact (Nat.not_even_iff_odd.mpr hnO) (even_length_of_odd_base hb (Nat.not_even_iff_odd.mp h) hn hk hP)
  refine ⟨hnP, hnO, hbE, ?_⟩
  intro a p hp hba
  by_contra hpn
  have ha : 2 ≤ a := by
    by_contra! hp'
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl|rfl <;> simp [hp.ne_zero] at hba <;> omega
  rw [hba] at hR
  exact (base_power_composite ha hp.two_le (by omega) (hp.coprime_iff_not_dvd.mpr
    (fun h ↦ hpn ((Nat.prime_dvd_prime_iff_eq hp hnP).mp h)))) hR

theorem simultaneous_prime_base_restriction {b n k : ℕ} (hb : 2 ≤ b)
    (hn : 3 ≤ n) (hk₀ : 1 ≤ k) (hk : k ≤ n-2) (hR : (R n b).Prime)
    (hP : (R n b-b^k).Prime) :
    n.Prime ∧ Even b ∧ ∀ a p : ℕ, p.Prime → b = a^p → p=n ∧ 5 ≤ p := by
  obtain ⟨hnP,hnO,hbE,he⟩ := simultaneous_prime_forces_base_exponent hb hn hk hR hP
  refine ⟨hnP,hbE,?_⟩
  intro a p hp hba
  obtain rfl := he a p hp hba
  refine ⟨rfl,?_⟩
  by_contra! hh
  have hn3 : p=3 := by obtain ⟨u,hu⟩ := hnO; omega
  subst p
  have hk1 : k=1 := by omega
  subst k
  have hval : R 3 b-b^1 = b^2+1 := by simp [R, sum_range_succ]; omega
  rw [hval,hba] at hP
  have ha : 2 ≤ a := by
    by_contra! h
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl|rfl <;> simp at hba <;> omega
  have hf : a^2+1 ∣ (a^3)^2+1 := by
    have hD := (by decide : Odd 3).nat_add_dvd_pow_add_pow (a^2) 1
    simpa [← pow_mul] using hD
  apply (Nat.not_prime_of_dvd_of_lt hf (by nlinarith) _) hP
  have h3 : a^2 < (a^3)^2 := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  omega

end OMA.NearRepunit

open OMA.S_mo_516812
namespace OMA.NearRepunit

theorem small_bases {b : ℕ} (hb : 2 ≤ b) (hB : b ≤ 18) :
    ∃ n k : ℕ, 3 ≤ n ∧ 1 ≤ k ∧ k ≤ n-2 ∧
      1 < R n b ∧ ¬ (R n b).Prime ∧ (R n b - b^k).Prime := by
  interval_cases b
  · refine ⟨4, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨3, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨6, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨3, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨6, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨5, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨3, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]
  · refine ⟨4, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [R, Finset.sum_range_succ]

end OMA.NearRepunit

open OMA.S_mo_516812
open OMA.NearRepunit

namespace OMA.R_mo_516812_R1

/-- Existence of a prime after deleting an internal digit, with no condition on
the repunit before the deletion. Explicit examples settle bases 2 through 18. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → ∃ n k : ℕ,
    3 ≤ n ∧ 1 ≤ k ∧ k ≤ n-2 ∧ (R n b-b^k).Prime

/-- If a repunit and a one-digit deletion are both prime, can a deletion
also produce a prime from a composite repunit in this same base? This
question only arises at the specified even bases and prime lengths. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Even b → ∀ p k : ℕ,
    3 ≤ p → p.Prime → 1 ≤ k → k ≤ p-2 →
    (∀ a r : ℕ, r.Prime → b = a^r → r=p ∧ 5 ≤ r) →
    (R p b).Prime → (R p b - b^k).Prime →
    ∃ m j : ℕ, 3 ≤ m ∧ 1 ≤ j ∧ j ≤ m-2 ∧ ¬ (R m b).Prime ∧ (R m b-b^j).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_516812.main := by
  intro h1 h2 b hb
  by_cases hsmall : b ≤ 18
  · exact small_bases hb hsmall
  have hlarge : 19 ≤ b := by omega
  obtain ⟨n,k,hn,hk,hkn,hnear⟩ := h1 b hlarge
  by_cases hfull : (R n b).Prime
  · obtain ⟨hp,hbe,hpow⟩ := simultaneous_prime_base_restriction hb hn hk hkn hfull hnear
    obtain ⟨m,j,hm,hj,hjm,hcomp,hnearp⟩ := h2 b hlarge hbe n k hn hp hk hkn hpow hfull hnear
    exact ⟨m,j,hm,hj,hjm,hb.trans (repunit_minimum (by omega)),hcomp,hnearp⟩
  · exact ⟨n,k,hn,hk,hkn,hb.trans (repunit_minimum (by omega)),hfull,hnear⟩

/-- Both parts follow from the requested universal statement. -/
theorem converse (h : type_of% @OMA.S_mo_516812.main) : H1 ∧ H2 := by
  constructor
  · intro b hb
    obtain ⟨n,k,hn,hk,hkn,_,_,hprime⟩ := h b (by omega)
    exact ⟨n,k,hn,hk,hkn,hprime⟩
  · intro b hb _ p k _ _ _ _ _ _ _
    obtain ⟨m,j,hm,hj,hjm,_,hcomp,hprime⟩ := h b (by omega)
    exact ⟨m,j,hm,hj,hjm,hcomp,hprime⟩

end OMA.R_mo_516812_R1
