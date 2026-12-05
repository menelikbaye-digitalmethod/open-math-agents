import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
The unique component supplying 7 has base q and exponent d*m, where d is
1 or 3, m is odd, and q^d is -1 modulo 7. For a prime l that is a quadratic
nonresidue modulo 7, the quotient between consecutive l-power levels is
congruent to l modulo 7. If l does not divide q^d+1, every such level
requires a distinct prime of the component, of prescribed multiplicative
order. If l divides q^d+1, lifting the exponent charges its multiplicity in n.

For a five exponent congruent to two modulo four, the parity of the exponent
at 13 detects whether 13 is the seven supplier. Comparing that parity with
the exact contribution from five can force another odd component at 13.

The unique supplier observation is due to CataP97 (desk note 275978).
The quotient congruence is from adammcarter's merged reduction. The order
argument adapts keithtyser's FivePrimePower.layer_factors, which credits
Kilian, Progren and adammcarter. Pixelstorm44 used the three quadratic nonresidues modulo 7
and a saturated 7 in a different, fixed-component branch.
-/
-- Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H1
-- Credit: @UlteriorAI
-- uses note #275978

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul exists_quot_mod prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2 (dvd_n_of_dvd_component)

private theorem odd_shift {x k : ℕ} (hk : Odd k) : x + 1 ∣ x ^ k + 1 := by
  simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow x 1

private theorem component_balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization r = n.factorization r := by
  have e := congrArg (fun v : ℕ => v.factorization r) (prod_eq_two_mul hn)
  have zero : (2 : ℕ).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization r = (2 * n).factorization r at e
  rw [Nat.factorization_prod_apply (fun p _ => by positivity)] at e
  simpa only [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    zero, zero_add, Nat.add_comm 1] using e

/-- The exponent one at 7 leaves a single contributing component. -/
private theorem donor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h7 : n.factorization 7 = 1) :
    ∃ q ∈ n.primeFactors, 7 ∣ q ^ n.factorization q + 1 ∧
      ∀ r ∈ n.primeFactors, r ≠ q → ¬ 7 ∣ r ^ n.factorization r + 1 := by
  have p7 : Nat.Prime 7 := by decide
  let f := fun p : ℕ => (p ^ n.factorization p + 1).factorization 7
  have total : ∑ p ∈ n.primeFactors, f p = 1 := (component_balance hn p7 (by decide)).trans h7
  obtain ⟨q, hq, hval⟩ : ∃ q ∈ n.primeFactors, 0 < f q := by
    by_contra! h
    have := Finset.sum_eq_zero (fun p hp => Nat.eq_zero_of_le_zero (h p hp))
    omega
  refine ⟨q, hq, Nat.dvd_of_factorization_pos hval.ne', ?_⟩
  intro r hr hne hd
  have vr : 0 < f r := p7.factorization_pos_of_dvd (by positivity) hd
  have le : f r ≤ ∑ p ∈ n.primeFactors.erase q, f p :=
    Finset.single_le_sum (fun p _ => Nat.zero_le (f p)) (Finset.mem_erase.mpr ⟨hne, hr⟩)
  rw [← Finset.sum_erase_add _ _ hq] at total
  omega

private theorem phases {q e : ℕ} (hd : 7 ∣ q ^ e + 1) :
    (q % 7 = 6 ∧ Odd e) ∨ ((q % 7 = 3 ∨ q % 7 = 5) ∧ ∃ m : ℕ, Odd m ∧ e = 3 * m) := by
  have val : q ^ e % 7 = 6 := by omega
  have nz : q % 7 ≠ 0 := by
    intro h
    cases e with
    | zero => simp at val
    | succ k => rw [pow_succ, Nat.mul_mod, h] at val; simp at val
  have table : ∀ a : Fin 7, a.val ≠ 0 → a.val ^ 6 % 7 = 1 := by decide
  have period : q ^ 6 ≡ 1 [MOD 7] := by
    change q ^ 6 % 7 = 1
    rw [Nat.pow_mod]
    exact table ⟨_, Nat.mod_lt _ (by decide)⟩ nz
  have red : q ^ e ≡ (q % 7) ^ (e % 6) [MOD 7] := calc
    q ^ e = q ^ (e % 6) * (q ^ 6) ^ (e/6) := by rw [←pow_mul, ←pow_add, Nat.mod_add_div]
    _ ≡ (q % 7) ^ (e % 6) * 1 ^ (e/6) [MOD 7] := ((Nat.mod_modEq _ _).symm.pow _).mul (period.pow _)
    _ = _ := by simp
  have test : ∀ a : Fin 7, ∀ t : Fin 6, a.val ^ t.val % 7 = 6 →
      (a.val = 6 ∧ t.val % 2 = 1) ∨ ((a.val = 3 ∨ a.val = 5) ∧ t.val = 3) := by decide
  have h := test ⟨q % 7, Nat.mod_lt _ (by decide)⟩ ⟨e % 6, Nat.mod_lt _ (by decide)⟩ ((show q ^ e % 7 = (q % 7) ^ (e % 6) % 7 from red).symm.trans val)
  change (_ ∧ e % 6 % 2 = 1) ∨ (_ ∧ e % 6 = 3) at h
  rcases h with ⟨hq, he⟩ | ⟨hq, he⟩
  · exact Or.inl ⟨hq, Nat.odd_iff.mpr (by omega)⟩
  · exact Or.inr ⟨hq, 2 * (e/6) + 1, ⟨_, rfl⟩, by omega⟩

/-- An odd multiplicity prime with nontrivial quadratic character exists whenever
    the whole product has nontrivial character modulo 7. -/
private theorem odd_nonsquare_prime {C : ℕ} (hC : C ^ 3 % 7 = 6) :
    ∃ r ∈ C.primeFactors, r ^ 3 % 7 = 6 ∧ Odd (C.factorization r) := by
  have nC : C ≠ 0 := by rintro rfl; norm_num at hC
  have no7 : ¬ 7 ∣ C := by
    intro h
    rw [Nat.pow_mod, Nat.mod_eq_zero_of_dvd h] at hC
    norm_num at hC
  by_contra! none
  have one (r : ℕ) (hr : r ∈ C.primeFactors) : (r ^ C.factorization r) ^ 3 ≡ 1 [MOD 7] := by
    have nz : r % 7 ≠ 0 := fun h => no7 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hr))
    have table : ∀ t : Fin 7, t.val ≠ 0 → t.val ^ 3 % 7 = 1 ∨ t.val ^ 3 % 7 = 6 := by decide
    have tag : r ^ 3 % 7 = 1 ∨ r ^ 3 % 7 = 6 := by rw [Nat.pow_mod]; exact table ⟨_, Nat.mod_lt _ (by decide)⟩ nz
    rw [←pow_mul, mul_comm, pow_mul]
    rcases tag with sq | ns
    · simpa only [one_pow] using (show r ^ 3 ≡ 1 [MOD 7] from sq).pow (C.factorization r)
    · obtain ⟨v, hv⟩ := Nat.not_odd_iff_even.mp (none r hr ns)
      rw [hv, ←two_mul, pow_mul]
      have square : (r ^ 3) ^ 2 ≡ 1 [MOD 7] := ((show r ^ 3 ≡ 6 [MOD 7] from ns).pow 2).trans (by decide)
      simpa only [one_pow] using square.pow v
  have all : (∏ r ∈ C.primeFactors, (r ^ C.factorization r) ^ 3) ≡ 1 [MOD 7] :=
    Nat.ModEq.prod_one one
  rw [Finset.prod_pow, prod_primeFactors_pow_self nC] at all
  change C ^ 3 % 7 = 1 at all
  omega

/-- Lifting at a prime already present in the bottom factor. -/
private theorem lift_valuation {x m r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ x + 1) (hm : Odd m) :
    (x ^ m + 1).factorization r = (x + 1).factorization r + m.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  have nx : ¬r ∣ x := fun h => hr.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  simpa only [one_pow, Nat.factorization_def _ hr] using
    (padicValNat.pow_add_pow (hr.odd_of_ne_two hr2) hd nx hm)

/-- A prime-power level of the odd exponent whose prime is absent from x+1.
The odd layer valuation persists in the full shift unless the witness divides m. -/
theorem prime_power_level {x m l j : ℕ} (hx : 7 ∣ x + 1) (hm : Odd m)
    (hl : l.Prime) (hl7 : l ^ 3 % 7 = 6) (hu : ¬l ∣ x + 1) (hd : l ^ (j + 1) ∣ m) :
    ∃ r : ℕ, r.Prime ∧ r ^ 3 % 7 = 6 ∧ r ∣ x ^ m + 1 ∧
      orderOf (-(x : ZMod r)) = l ^ (j + 1) ∧ l ^ (j + 1) ∣ r - 1 ∧
      (¬r ∣ m → Odd ((x ^ m + 1).factorization r)) := by
  let : Fact l.Prime := ⟨hl⟩
  have lo := hl.odd_of_ne_two (show l ≠ 2 from fun he => by subst l; norm_num at hl7)
  obtain ⟨k, hk⟩ := hd
  have ko := (Nat.odd_mul.mp (hk ▸ hm)).2
  obtain ⟨C, hC, hmod⟩ := exists_quot_mod (z := x ^ (l ^ j)) lo
  have layer : x ^ (l ^ (j + 1)) + 1 = (x ^ (l ^ j) + 1) * C := by
    rw [pow_succ l j, pow_mul]
    exact (Nat.add_comm _ _).trans hC
  have old7 : 7 ∣ x ^ (l ^ j) + 1 := hx.trans (odd_shift (lo.pow (n := j)))
  have cm : C ≡ l [MOD 7] := Nat.ModEq.of_dvd old7 hmod
  have cn : C ^ 3 % 7 = 6 := (show C ^ 3 % 7 = l ^ 3 % 7 from cm.pow 3).trans hl7
  obtain ⟨r, hr, ns, oddC⟩ := odd_nonsquare_prime cn
  have pp := Nat.prime_of_mem_primeFactors hr
  have rd := Nat.dvd_of_mem_primeFactors hr
  have r2 : r ≠ 2 := by rintro rfl; norm_num at ns
  let : Fact r.Prime := ⟨pp⟩
  have old : ¬r ∣ x ^ (l ^ j) + 1 := by
    intro h
    have eq : C % r = l % r := Nat.ModEq.of_dvd h hmod
    have rdl : r ∣ l := Nat.dvd_of_mod_eq_zero (eq.symm.trans (Nat.mod_eq_zero_of_dvd rd))
    obtain rfl := (Nat.prime_dvd_prime_iff_eq pp hl).mp rdl
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hz
    rw [ZMod.pow_card_pow] at hz
    exact hu ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz))
  have current : r ∣ x ^ (l ^ (j + 1)) + 1 := layer ▸ rd.mul_left _
  have iffpow (t : ℕ) : (-(x : ZMod r)) ^ (l ^ t) = 1 ↔ r ∣ x ^ (l ^ t) + 1 := by
    rw [Odd.neg_pow (lo.pow (n := t)), ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination - h
  have ord : orderOf (-(x : ZMod r)) = l ^ (j + 1) :=
    orderOf_eq_prime_pow (fun h => old ((iffpow j).mp h)) ((iffpow (j + 1)).mpr current)
  have nonzero : -(x : ZMod r) ≠ 0 := by
    intro zero
    have eq := (iffpow (j + 1)).mpr current
    rw [zero, zero_pow (pow_ne_zero _ hl.ne_zero)] at eq
    exact zero_ne_one eq
  have full : r ∣ x ^ m + 1 := by rw [hk, pow_mul]; exact current.trans (odd_shift ko)
  refine ⟨r, pp, ns, full, ord, ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero, ?_⟩
  intro rm
  have Cpos : C ≠ 0 := by rintro rfl; norm_num at cn
  have atLevel : Odd ((x ^ (l ^ (j + 1)) + 1).factorization r) := by
    rw [layer, Nat.factorization_mul (by positivity) Cpos, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd old, zero_add]
    exact oddC
  have rk : ¬ r ∣ k := fun h => rm (hk ▸ h.mul_left _)
  rw [hk, pow_mul, lift_valuation pp r2 current ko, Nat.factorization_eq_zero_of_not_dvd rk, add_zero]
  exact atLevel

private theorem other_source_of_parity {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (different : n.factorization r % 2 ≠ (q ^ n.factorization q + 1).factorization r % 2) :
    ∃ p ∈ n.primeFactors.erase q, Odd ((p ^ n.factorization p + 1).factorization r) := by
  have total := component_balance hn hr hr2
  rw [← Finset.sum_erase_add _ _ hq] at total
  by_contra! h
  have rest : (∑ p ∈ n.primeFactors.erase q, (p ^ n.factorization p + 1).factorization r) ≡ 0 [MOD 2] :=
    Nat.ModEq.sum_zero (fun p hp => Nat.even_iff.mp (Nat.not_odd_iff_even.mp (h p hp)))
  change (∑ p ∈ n.primeFactors.erase q, (p ^ n.factorization p + 1).factorization r) % 2 = 0 at rest
  omega

private theorem component_le {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (pp : r.Prime) (r2 : r ≠ 2) :
    (q ^ n.factorization q + 1).factorization r ≤ n.factorization r := by
  rw [← component_balance hn pp r2]
  exact Finset.single_le_sum (fun p _ => Nat.zero_le ((p ^ n.factorization p + 1).factorization r)) hq

/-- The prime-power divisors of m which do not lift at their own prime
    inject, by their orders, into distinct nonsquare prime divisors of the shift. -/
theorem exponent_constraints {n q x m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (h7 : n.factorization 7 = 1) (hx : 7 ∣ x + 1)
    (hm : Odd m) (he : q ^ n.factorization q = x ^ m)
    (unique7 : ∀ r ∈ n.primeFactors, r ≠ q → ¬ 7 ∣ r ^ n.factorization r + 1) :
    let U := m.divisors.filter (fun u => IsPrimePow u ∧ u.minFac ^ 3 % 7 = 6 ∧ ¬u.minFac ∣ x + 1)
    let W := n.primeFactors.filter (fun r => r ≠ q ∧ r ∣ x ^ m + 1 ∧ r ^ 3 % 7 = 6 ∧
      n.factorization r % 6 ≠ 3 ∧ (r % 7 = 6 → Even (n.factorization r)))
    ¬ 7 ∣ m ∧ (∀ l, l.Prime → l ≠ 2 → l ∣ x + 1 →
      (x + 1).factorization l + m.factorization l ≤ n.factorization l) ∧
    (∀ u ∈ U, ∃ r ∈ W, orderOf (-(x : ZMod r)) = u ∧ u ∣ r - 1 ∧
      (Even (n.factorization r) → r ∣ m ∨ ∃ p ∈ n.primeFactors.erase q,
        Odd ((p ^ n.factorization p + 1).factorization r))) ∧ U.card ≤ W.card := by
  classical
  intro U W
  have ram (l : ℕ) (pp : l.Prime) (l2 : l ≠ 2) (ld : l ∣ x + 1) :
      (x + 1).factorization l + m.factorization l ≤ n.factorization l := by
    rw [←lift_valuation pp l2 ld hm, ←he]
    exact component_le hn hq pp l2
  have n7 : ¬ 7 ∣ m := by
    intro d
    have p7 : Nat.Prime 7 := by decide
    have := p7.factorization_pos_of_dvd (n := x + 1) (by omega) hx
    have := p7.factorization_pos_of_dvd hm.pos.ne' d
    have := ram 7 p7 (by decide) hx
    omega
  have witnesses (u : ℕ) (hu : u∈U) : ∃ r ∈ W, orderOf (-(x : ZMod r)) = u ∧ u ∣ r - 1 ∧
      (Even (n.factorization r) → r ∣ m ∨ ∃ p ∈ n.primeFactors.erase q,
        Odd ((p ^ n.factorization p + 1).factorization r)) := by
    obtain ⟨ud, up, ns, unram⟩ := Finset.mem_filter.mp hu
    have udvd := (Nat.mem_divisors.mp ud).1
    obtain ⟨j, _, jpos, shape⟩ := (isPrimePow_nat_iff_bounded_log_minFac u).mp up
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have pp : u.minFac.Prime := Nat.minFac_prime (by rintro rfl; norm_num at ns)
    have eq : u.minFac ^ (j + 1) = u := shape.symm
    obtain ⟨r, rp, rns, rd, order, cong, oddVal⟩ := prime_power_level hx hm pp ns unram (eq ▸ udvd)
    have r2 : r ≠ 2 := by rintro rfl; norm_num at rns
    have full : r ∣ q ^ n.factorization q + 1 := he ▸ rd
    have rn := dvd_n_of_dvd_component hn hq rp r2 (by simpa only [Nat.add_comm 1] using full)
    have rmem := Nat.mem_primeFactors.mpr ⟨rp, rn, hn.2.ne'⟩
    have rq : r ≠ q := by
      rintro rfl
      have pos := rp.factorization_pos_of_dvd hn.2.ne' rn
      exact rp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self r pos.ne')).mp full)
    have off := unique7 r rmem rq
    have e6 : n.factorization r % 6 ≠ 3 := by
      intro h
      have d3 : 7 ∣ r ^ 3 + 1 := by omega
      have e : n.factorization r = 3 * (2 * (n.factorization r/6) + 1) := by omega
      rw [e, pow_mul] at off
      exact off (d3.trans (odd_shift ⟨_, rfl⟩))
    have even6 (h : r % 7 = 6) : Even (n.factorization r) := by
      apply Nat.not_odd_iff_even.mp
      intro odd
      exact off ((show 7 ∣ r + 1 by omega).trans (odd_shift odd))
    refine ⟨r, Finset.mem_filter.mpr ⟨rmem, rq, rd, rns, e6, even6⟩, order.trans eq, eq ▸ cong, ?_⟩
    intro er
    by_cases d : r ∣ m
    · exact Or.inl d
    · apply Or.inr
      apply other_source_of_parity hn hq rp r2
      rw [he, Nat.odd_iff.mp (oddVal d), Nat.even_iff.mp er]
      decide
  refine ⟨n7, ram, witnesses, ?_⟩
  have sub : U ⊆ W.image (fun r => orderOf (-(x : ZMod r))) := by
    intro u hu
    obtain ⟨r, hr, order, _⟩ := witnesses u hu
    exact Finset.mem_image.mpr ⟨r, hr, order⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- If the exponent at five is twice an odd integer, 13 is present. Its
    outgoing parity detects whether it supplies 7. A mismatch with the
    valuation arriving from five requires a further odd component at 13. -/
theorem thirteen_parity {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (five : 5 ^ 2 ∣ n) (hq : q∈n.primeFactors) (qodd : Odd (n.factorization q))
    (unique7 : ∀ r ∈ n.primeFactors, r ≠ q → ¬ 7 ∣ r ^ n.factorization r + 1)
    (binary : ¬ 13 ∣ 2 ^ n.factorization 2 + 1) (phase : n.factorization 5 % 4 = 2) :
    13 ∣ n ∧ (Odd (n.factorization 13) ↔ q = 13) ∧
    (5 ^ n.factorization 5 + 1).factorization 13 = 1 + (n.factorization 5).factorization 13 ∧
    (n.factorization 13 % 2 ≠ (1 + (n.factorization 5).factorization 13) % 2 →
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 13 ∧ Odd ((p ^ n.factorization p + 1).factorization 13)) := by
  let k := 2 * (n.factorization 5/4) + 1
  have oddK : Odd k := ⟨_, rfl⟩
  have eq : n.factorization 5 = 2 * k := by dsimp [k]; omega
  have p13 : Nat.Prime 13 := by decide
  have low : (5 ^ n.factorization 5 + 1).factorization 13 = 1 + (n.factorization 5).factorization 13 := by
    rw [eq, pow_mul, lift_valuation (x := 5 ^ 2) p13 (by decide) (by decide) oddK,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) oddK.pos.ne', Finsupp.add_apply]
    have w : (2 : ℕ).factorization 13 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have v : (5 ^ 2 + 1 : ℕ).factorization 13 = 1 := by
      rw [show (5 ^ 2 + 1 : ℕ) = 2 * 13 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, w, p13.factorization_self, zero_add]
    omega
  have in5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), (show 5 ∣ 5 ^ 2 by decide).trans five, hn.2.ne'⟩
  have d := Nat.dvd_of_factorization_pos (show (5 ^ n.factorization 5 + 1).factorization 13 ≠ 0 by omega)
  have in13 := dvd_n_of_dvd_component hn in5 p13 (by decide) (by simpa only [Nat.add_comm 1] using d)
  have mem := Nat.mem_primeFactors.mpr ⟨p13, in13, hn.2.ne'⟩
  have h13 : Odd (n.factorization 13) ↔ q = 13 := by
    constructor
    · intro odd
      by_contra ne
      exact unique7 13 mem (Ne.symm ne) ((show 7 ∣ 13 + 1 by decide).trans (odd_shift odd))
    · rintro rfl
      exact qodd
  refine ⟨in13, h13, low, ?_⟩
  intro diff
  rw [←low] at diff
  obtain ⟨p, hp, odd⟩ := other_source_of_parity hn in5 p13 (by decide) diff
  have pd := Nat.dvd_of_factorization_pos (Nat.ne_zero_of_lt odd.pos)
  have p2 : p ≠ 2 := by rintro rfl; exact binary pd
  have off : p ≠ 13 := by
    rintro rfl
    have pos := p13.factorization_pos_of_dvd hn.2.ne' in13
    exact p13.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 13 pos.ne')).mp pd)
  exact ⟨p, (Finset.mem_erase.mp hp).2, p2, (Finset.mem_erase.mp hp).1, off, odd⟩

/-- In the cubic case the quotient q²-q+1 has a prime besides the single 7.
Its order at -q is three, even when the remaining odd exponent equals one. -/
theorem first_cubic_level {n q m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q∈n.primeFactors) (h3 : ¬ 3 ∣ n) (h7 : n.factorization 7 = 1)
    (qbig : 7 < q) (q7 : q % 7 = 3 ∨ q % 7 = 5) (hm : Odd m) (he : n.factorization q = 3 * m) :
    ∃ r ∈ n.primeFactors, r ≠ 7 ∧ r ∣ q ^ 2 - q + 1 ∧ orderOf (-(q : ZMod r)) = 3 := by
  let C := q ^ 2 - q + 1
  have sum : (q + 1) * C = q ^ 3 + 1 := by
    dsimp [C]
    have h : q ≤ q ^ 2 := by nlinarith
    zify [h]; ring
  have cbig : 7 < C := by
    have bound : q + 7 ≤ q ^ 2 := by nlinarith [Nat.mul_le_mul_right q (show 2 ≤ q by omega)]
    dsimp [C]
    omega
  have t7 : 7 ∣ q ^ 3 + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod]
    rcases q7 with h|h <;> rw [h]
  have c7 : 7 ∣ C := by
    rw [←sum] at t7
    exact ((show Nat.Prime 7 by decide).dvd_mul.mp t7).resolve_left (by omega)
  obtain ⟨t, ht⟩ := c7
  have dt : 7 * t ∣ q ^ n.factorization q + 1 := by
    rw [←ht, he, pow_mul]
    exact (show C ∣ q ^ 3 + 1 from sum ▸ dvd_mul_left _ _).trans (odd_shift hm)
  have p7 : Nat.Prime 7 := by decide
  have tgood : ¬ 7 ∣ t := by
    intro td
    have sqd : 7 ^ 2 ∣ q ^ n.factorization q + 1 := (show 7 ^ 2 ∣ 7 * t by simpa only [pow_two] using Nat.mul_dvd_mul_left 7 td).trans dt
    have := (p7.pow_dvd_iff_le_factorization (by positivity)).mp sqd
    have := component_le hn hq p7 (by decide)
    omega
  let r := t.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rt : r ∣ t := Nat.minFac_dvd t
  have rc : r ∣ C := ht ▸ rt.mul_left _
  have new : r ∣ q ^ 3 + 1 := sum ▸ rc.mul_left _
  have rn : r ∣ n := by
    apply dvd_n_of_dvd_component hn hq rp
    · rintro h; rw [h] at rc
      have qo := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two (by omega)
      have oddC : Odd C := by
        have h : q ≤ q ^ 2 := by nlinarith
        have ev := Nat.odd_iff.mp qo
        have ev2 := Nat.odd_iff.mp (qo.pow (n := 2))
        apply Nat.odd_iff.mpr
        dsimp [C]; omega
      exact (Nat.not_even_iff_odd.mpr oddC) (even_iff_two_dvd.mpr rc)
    · rw [Nat.add_comm 1, he, pow_mul]
      exact new.trans (odd_shift hm)
  have old : ¬r ∣ q + 1 := by
    intro rd
    have cong : C ≡ 3 [MOD q + 1] := by
      obtain ⟨D, hD, hmod⟩ := exists_quot_mod (z := q) (by decide : Odd 3)
      have hDc : D = C := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1) (hD.symm.trans ((Nat.add_comm _ _).trans sum.symm))
      exact hDc ▸ hmod
    have d3 : r ∣ 3 := Nat.dvd_of_mod_eq_zero ((show C % r = 3 % r from Nat.ModEq.of_dvd rd cong).symm.trans (Nat.mod_eq_zero_of_dvd rc))
    exact h3 (((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp d3) ▸ rn)
  have order : orderOf (-(q : ZMod r)) = 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have base : -(q : ZMod r) ≠ 1 := by
      intro h
      apply old ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
      push_cast; linear_combination - h
    have top := (ZMod.natCast_eq_zero_iff _ _).mpr new
    push_cast at top
    apply (show orderOf (-(q : ZMod r)) = 3 ^ (0 + 1) from orderOf_eq_prime_pow (by simpa using base) ?_)
    rw [show (3 : ℕ) ^ (0 + 1) = 3 by decide, Odd.neg_pow (by decide : Odd 3)]
    linear_combination - top
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨rp, rn, hn.2.ne'⟩, fun h => tgood (h ▸ rt), rc, order⟩

/-- The ternary levels always count. The quinary levels also count when five
    is absent from the bottom factor, with disjoint orders in the two lists. -/
theorem three_five_count {m x : ℕ} (hm : m ≠ 0) (x3 : ¬ 3 ∣ x + 1) :
    let U := m.divisors.filter (fun u => IsPrimePow u ∧ u.minFac ^ 3 % 7 = 6 ∧ ¬u.minFac ∣ x + 1)
    m.factorization 3 + (if 5 ∣ x + 1 then 0 else m.factorization 5) ≤ U.card := by
  classical
  intro U
  let powers := fun p : ℕ => (Finset.range (m.factorization p)).image (fun j => p ^ (j + 1))
  have size {p : ℕ} (hp : p.Prime) : (powers p).card = m.factorization p := by
    have inject : Function.Injective (fun j : ℕ => p ^ (j + 1)) := by
      intro i j h
      have := (pow_right_strictMono₀ hp.one_lt).injective h
      omega
    simp only [powers, Finset.card_image_of_injective _ inject, Finset.card_range]
  have incl {p : ℕ} (hp : p.Prime) (ns : p ^ 3 % 7 = 6) (off : ¬p ∣ x + 1) : powers p ⊆ U := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have dvd := (hp.pow_dvd_iff_le_factorization hm).mpr (Finset.mem_range.mp hj : j + 1 ≤ m.factorization p)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd, hm⟩, hp.prime.isPrimePow.pow (by omega), ?_⟩
    rw [hp.pow_minFac (by omega)]
    exact ⟨ns, off⟩
  have three := incl Nat.prime_three (by decide) x3
  by_cases d5 : 5 ∣ x + 1
  · simpa [d5, size Nat.prime_three] using (Finset.card_le_card three)
  · have five := incl (show Nat.Prime 5 by decide) (by decide) d5
    have dis : Disjoint (powers 3) (powers 5) := by
      apply Finset.disjoint_left.mpr
      intro u h3 h5
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h3
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h5
      have eq := congrArg Nat.minFac (hi.trans hj.symm)
      rw [Nat.prime_three.pow_minFac (by omega), (show Nat.Prime 5 by decide).pow_minFac (by omega)] at eq
      contradiction
    have count := Finset.card_le_card (Finset.union_subset three five)
    rw [Finset.card_union_of_disjoint dis, size Nat.prime_three, size (show Nat.Prime 5 by decide)] at count
    simpa [d5] using count

/-- Bound the binary exponent when the seven supplier is minus one modulo seven. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → 8 ∣ padicValNat 2 n →
    136 ≤ padicValNat 2 n → 5 ^ 2 ∣ n → n.factorization 7 = 1 →
    5 ^ 2 ∣ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p) →
    (∃ z : ℕ, z.Prime ∧ z ^ 2 ∣ n ∧ 257 ≤ z ∧ z % 96 = 65 ∧
      Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧
        Odd ((1 + p ^ n.factorization p).factorization z)) →
    ∀ q ∈ n.primeFactors, q % 6 = 1 → q % 7 = 6 →
    let x := q
    let m := n.factorization q
    Odd m →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ 7 ∣ r ^ n.factorization r + 1) →
    (n.factorization 5 % 4 = 2 → 13 ∣ n ∧ (Odd (n.factorization 13) ↔ q = 13) ∧
      (5 ^ n.factorization 5 + 1).factorization 13 = 1 + (n.factorization 5).factorization 13 ∧
      (n.factorization 13 % 2 ≠ (1 + (n.factorization 5).factorization 13) % 2 →
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 13 ∧ Odd ((p ^ n.factorization p + 1).factorization 13))) →
    let U := m.divisors.filter (fun u => IsPrimePow u ∧ u.minFac ^ 3 % 7 = 6 ∧ ¬u.minFac ∣ x + 1)
    let W := n.primeFactors.filter (fun r => r ≠ q ∧ r ∣ x ^ m + 1 ∧ r ^ 3 % 7 = 6 ∧
      n.factorization r % 6 ≠ 3 ∧ (r % 7 = 6 → Even (n.factorization r)))
    ¬ 7 ∣ m → (∀ l, l.Prime → l ≠ 2 → l ∣ x + 1 →
      (x + 1).factorization l + m.factorization l ≤ n.factorization l) →
    (∀ u ∈ U, ∃ r ∈ W, orderOf (-(x : ZMod r)) = u ∧ u ∣ r - 1 ∧
      (Even (n.factorization r) → r ∣ m ∨ ∃ p ∈ n.primeFactors.erase q,
        Odd ((p ^ n.factorization p + 1).factorization r))) →
    m.factorization 3 + (if 5 ∣ x + 1 then 0 else m.factorization 5) ≤ U.card →
    U.card ≤ W.card → padicValNat 2 n ≤ A

/-- Bound the binary exponent when the first factor of seven occurs at the cubic level. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → 8 ∣ padicValNat 2 n →
    136 ≤ padicValNat 2 n → 5 ^ 2 ∣ n → n.factorization 7 = 1 →
    5 ^ 2 ∣ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p) →
    (∃ z : ℕ, z.Prime ∧ z ^ 2 ∣ n ∧ 257 ≤ z ∧ z % 96 = 65 ∧
      Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧
        Odd ((1 + p ^ n.factorization p).factorization z)) →
    ∀ q ∈ n.primeFactors, q % 6 = 1 → (q % 7 = 3 ∨ q % 7 = 5) →
    ∀ m : ℕ, Odd m → n.factorization q = 3 * m →
    (∃ r ∈ n.primeFactors, r ≠ 7 ∧ r ∣ q ^ 2 - q + 1 ∧ orderOf (-(q : ZMod r)) = 3) →
    let x := q ^ 3
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ 7 ∣ r ^ n.factorization r + 1) →
    (n.factorization 5 % 4 = 2 → 13 ∣ n ∧ (Odd (n.factorization 13) ↔ q = 13) ∧
      (5 ^ n.factorization 5 + 1).factorization 13 = 1 + (n.factorization 5).factorization 13 ∧
      (n.factorization 13 % 2 ≠ (1 + (n.factorization 5).factorization 13) % 2 →
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 13 ∧ Odd ((p ^ n.factorization p + 1).factorization 13))) →
    let U := m.divisors.filter (fun u => IsPrimePow u ∧ u.minFac ^ 3 % 7 = 6 ∧ ¬u.minFac ∣ x + 1)
    let W := n.primeFactors.filter (fun r => r ≠ q ∧ r ∣ x ^ m + 1 ∧ r ^ 3 % 7 = 6 ∧
      n.factorization r % 6 ≠ 3 ∧ (r % 7 = 6 → Even (n.factorization r)))
    ¬ 7 ∣ m → (∀ l, l.Prime → l ≠ 2 → l ∣ x + 1 →
      (x + 1).factorization l + m.factorization l ≤ n.factorization l) →
    (∀ u ∈ U, ∃ r ∈ W, orderOf (-(x : ZMod r)) = u ∧ u ∣ r - 1 ∧
      (Even (n.factorization r) → r ∣ m ∨ ∃ p ∈ n.primeFactors.erase q,
        Odd ((p ^ n.factorization p + 1).factorization r))) →
    m.factorization 3 + (if 5 ∣ x + 1 then 0 else m.factorization 5) ≤ U.card →
    U.card ≤ W.card → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS _ _ h3 ha8 ha _ _ even3 _ _ orders binaryWitness _ _ _ _ _ _ _ five h7 demand
  have fiveSq := ((hS 5).mp five).2.2
  have a8 : 8 ∣ padicValNat 2 n := Nat.dvd_of_mod_eq_zero ha8
  have no13 : ¬ 13 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
    intro hd
    exact (by decide : ¬ 2 ^ (3 + 2) ∣ 13 - 1) (orders 3 (by decide) a8 13 (by decide) hd)
  obtain ⟨z, zS, _, zlarge, z96, zOdd, zOther⟩ := binaryWitness
  obtain ⟨zprime, _, zsq⟩ := (hS z).mp zS
  have binary : ∃ z : ℕ, z.Prime ∧ z ^ 2 ∣ n ∧
    257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧ ∃ p ∈ n.primeFactors,
      p ≠ 2 ∧ p ≠ z ∧ Odd ((1 + p ^ n.factorization p).factorization z) :=
    ⟨z, zprime, zsq, zlarge, z96, zOdd, zOther⟩
  obtain ⟨q, hq, source, unique7⟩ := donor hn h7
  have q6 (oq : Odd (n.factorization q)) (ne : q ≠ 2) : q % 6 = 1 := by
    have h0 : q % 3 ≠ 0 := fun hh => h3 ((Nat.dvd_of_mod_eq_zero hh).trans (Nat.dvd_of_mem_primeFactors hq))
    have h2 : q % 3 ≠ 2 := fun hh => by have := even3 q hq hh; have := Nat.odd_iff.mp oq; omega
    have := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two ne)
    omega
  rcases phases source with ⟨res, odd⟩ | ⟨res, m, odd, he⟩
  · have six := q6 odd (by omega)
    obtain ⟨n7, ram, wit, card⟩ := exponent_constraints (x := q) hn hq h7 (by omega) odd rfl unique7
    exact (hA n hn h3 a8 ha fiveSq h7 demand binary q hq six res odd unique7
      (thirteen_parity hn fiveSq hq odd unique7 no13) n7 ram wit
      (three_five_count odd.pos.ne' (show ¬ 3 ∣ q + 1 by omega)) card).trans (le_max_left _ _)
  · have oq : Odd (n.factorization q) := he ▸ (show Odd 3 by decide).mul odd
    have six := q6 oq (by omega)
    have qbig : 7 < q := by rcases res with h|h <;> omega
    have start := first_cubic_level hn hq h3 h7 qbig res odd he
    have hx : 7 ∣ q ^ 3 + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.pow_mod]
      rcases res with h|h <;> rw [h]
    have q3mod : q ^ 3 % 3 = 1 := by rw [Nat.pow_mod, show q % 3 = 1 by omega]
    have power : q ^ n.factorization q = (q ^ 3) ^ m := by rw [he, pow_mul]
    obtain ⟨n7, ram, wit, card⟩ := exponent_constraints hn hq h7 hx odd power unique7
    exact (hB n hn h3 a8 ha fiveSq h7 demand binary q hq six res m odd he start unique7
      (thirteen_parity hn fiveSq hq oq unique7 no13) n7 ram wit
      (three_five_count odd.pos.ne' (show ¬ 3 ∣ q ^ 3 + 1 by omega)) card).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H1_R1
