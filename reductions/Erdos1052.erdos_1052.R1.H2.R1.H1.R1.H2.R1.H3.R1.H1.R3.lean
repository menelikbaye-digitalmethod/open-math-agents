import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Multiplicity

/-!
# Prime divisors of the odd exponent of 5

@bdolan02 formalized the 853 prime-divisor bound, the explicit divisor pair,
the fifth-power exclusion for 853 and the reduction. @ayutaz reported the eight exclusions below 397 in note 211428.
@thematthewdunlop-cpu reported overlapping successor-chain exclusions in note
240162. @futurum-dev previously proved the exponent coprimality in notes
206946 and 206948. @xlh1551 also formalized seed coprimality in
OddFiveSeedArithmetic.lean at bd1072f94debf484ed981b614803e9c72416a2ce.
FactorDB supplied candidate divisors. The Cunningham tables also list the 397 witness.
The balance and the sieve through 283 are @adammcarter's. The prime-square
lifting argument adapts @IBaklanov's base-three exponent-gcd proof, commit
41106b1a2d8a70dcc79bfcb1ec5c91f897e38f03.

If d divides the odd exponent e, then e and 1 + 5^d are coprime. In
particular 14737 and 88423 cannot both divide e. Every prime divisor of e is at least 853, and 853^5 cannot divide e.
The uniform bounds on the exponent of 2 for the two residual cases remain open here.
-/
-- uses note #211428
-- uses note #240162
-- uses note #206946
-- uses note #206948

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1
  (esieve odd_divisor_mod_six odd_of_dvd_odd)

/-- A prime dividing both the exponent and the shifted power occurs at least twice. -/
private theorem square_in_shift {p e : ℕ} (hp : p.Prime) (hop : Odd p)
    (pe : p ∣ e) (hit : p ∣ 1 + 5^e) : p^2 ∣ 1 + 5^e := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := pe
  let y := (5 : ℕ)^k
  have hpow : (5 : ℕ)^(p*k) = y^p := by rw [Nat.mul_comm p k, pow_mul]
  rw [hpow, add_comm 1] at hit ⊢
  have hdiv : p ∣ y+1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hit
    push_cast at hz
    rw [ZMod.pow_card] at hz
    exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact hz)
  have hn : ¬ p ∣ y := fun hy => hp.not_dvd_one ((Nat.dvd_add_right hy).mp hdiv)
  have hval := padicValNat.pow_add_pow (x := y) (y := 1) hop hdiv hn hop
  rw [one_pow, padicValNat_self] at hval
  apply (padicValNat_dvd_iff_le (by positivity : y^p+1 ≠ 0)).mpr
  rw [hval]
  exact Nat.add_le_add_right (one_le_padicValNat_of_dvd (by positivity) hdiv) 1

/-- The exponent is coprime to one plus five raised to each divisor of e. -/
theorem coprime_shift_of_dvd {a e d : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (ho : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p))
    (hd : d ∣ e) : Nat.Coprime e (1+5^d) := by
  have cop : Nat.Coprime e (1+5^e) := by
    refine Nat.coprime_of_dvd fun p hp hpe hit => ?_
    have hp2 : p ≠ 2 := fun hp2 => ho.not_two_dvd_nat (hp2 ▸ hpe)
    have hp5 : p ≠ 5 := by
      rintro rfl
      have h5 : 5 ∣ (5 : ℕ)^e := dvd_pow_self 5 (by rintro rfl; exact ho.not_two_dvd_nat (dvd_zero 2))
      exact (by decide : ¬ 5 ∣ 1) ((Nat.dvd_add_left h5).mp hit)
    have hs := square_in_shift hp (hp.odd_of_ne_two hp2) hpe hit
    rw [pow_two] at hs
    exact S_sq hS (hK5 e) balance hp hp2 (by simpa using hp5)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) _)
  exact cop.coprime_dvd_right (one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd (Nat.odd_iff.mp ho)))

/-- Both primes are one modulo six and exceed the range of the earlier divisor sieve. -/
theorem excluded_pair {a e : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (ho : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p)) :
    ¬ (14737 ∣ e ∧ 88423 ∣ e) := by
  rintro ⟨hd, hr⟩
  have hit : 88423 ∣ 1 + (5 : ℕ)^14737 := by decide +kernel
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨88423, by norm_num, hr, hit⟩
    (coprime_shift_of_dvd hS ho balance hd)

/-- Transfer the earlier sieve to the product orientation of the base-five branch.
    Its positivity and coprimality assumptions force all members of S to be odd. -/
theorem base_five_balance {a e : ℕ} {S : Finset ℕ} (ha : 0 < a) (he : 2 ≤ e) (ho : Odd e)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*5^e)
    (balance : (1+2^a)*(1+5^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*5^e)*(∏ p ∈ S, p)) :
    283 < e ∧ ∀ d, d ∣ e → d % 6 = 1 ∧ Nat.Coprime e (1+5^d) := by
  have primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨(hS p hp).1, ?_⟩
    rintro rfl
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have eqn : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p) := by
    simpa only [Nat.add_comm 1] using balance
  have hrs := Nat.odd_iff.mp ho
  constructor
  · by_contra! hle
    exact esieve primes eqn e (by omega) hle (by omega) (Nat.mod_eq_of_lt (by omega))
  · intro d hd
    exact ⟨odd_divisor_mod_six primes eqn (odd_of_dvd_odd hd hrs)
      (one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd hrs)), coprime_shift_of_dvd primes ho eqn hd⟩


/-- Any odd divisor congruent to two modulo three has a prime factor of that residue. -/
private theorem forbidden_factor {w : ℕ} (hw : w % 6 = 5) (hw5 : w % 5 ≠ 0) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ w ∧ 3 ∣ q+1 := by
  obtain ⟨q, hq, hd, hr⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 w (by omega)
  exact ⟨q, hq, fun h => by subst q; omega, fun h => by subst q; omega, hd, by omega⟩


-- Binary Lucas checker from @AlfredMelson (PR 41447), following Menelik Baye and @futurum-dev.
set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 12000 in
private theorem prime_114617 : Nat.Prime 114617 := by
  apply prime_of_cert 114617 3 [2, 2, 2, 14327] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_130457 : Nat.Prime 130457 := by
  apply prime_of_cert 130457 3 [2, 2, 2, 23, 709] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_231643 : Nat.Prime 231643 := by
  apply prime_of_cert 231643 3 [2, 3, 3, 17, 757] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_249583 : Nat.Prime 249583 := by
  apply prime_of_cert 249583 3 [2, 3, 41597] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_306209 : Nat.Prime 306209 := by
  apply prime_of_cert 306209 3 [2, 2, 2, 2, 2, 7, 1367] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_1801759 : Nat.Prime 1801759 := by
  apply prime_of_cert 1801759 12 [2, 3, 7, 42899] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_5054017 : Nat.Prime 5054017 := by
  apply prime_of_cert 5054017 5 [2, 2, 2, 2, 2, 2, 3, 11, 2393] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_10473667 : Nat.Prime 10473667 := by
  apply prime_of_cert 10473667 3 [2, 3, 7, 17, 14669] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_11413123 : Nat.Prime 11413123 := by
  apply prime_of_cert 11413123 3 [2, 3, 7, 439, 619] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_17481239 : Nat.Prime 17481239 := by
  apply prime_of_cert 17481239 17 [2, 67, 130457] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;>
    first | exact prime_130457 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_20216069 : Nat.Prime 20216069 := by
  apply prime_of_cert 20216069 2 [2, 2, 5054017] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;>
    first | exact prime_5054017 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_30258889 : Nat.Prime 30258889 := by
  apply prime_of_cert 30258889 7 [2, 2, 2, 3, 11, 114617] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_114617 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_121035557 : Nat.Prime 121035557 := by
  apply prime_of_cert 121035557 2 [2, 2, 30258889] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;>
    first | exact prime_30258889 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_321801569 : Nat.Prime 321801569 := by
  apply prime_of_cert 321801569 3 [2, 2, 2, 2, 2, 11, 17, 53777] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_411259637 : Nat.Prime 411259637 := by
  apply prime_of_cert 411259637 3 [2, 2, 19, 103, 107, 491] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_1445366047 : Nat.Prime 1445366047 := by
  apply prime_of_cert 1445366047 3 [2, 3, 23, 10473667] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact prime_10473667 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_7430065697 : Nat.Prime 7430065697 := by
  apply prime_of_cert 7430065697 3 [2, 2, 2, 2, 2, 17, 769, 17761] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_11735479157 : Nat.Prime 11735479157 := by
  apply prime_of_cert 11735479157 2 [2, 2, 50411, 58199] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
private theorem prime_103316464579 : Nat.Prime 103316464579 := by
  apply prime_of_cert 103316464579 2 [2, 3, 19, 503, 1801759] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_1801759 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_1130118689239 : Nat.Prime 1130118689239 := by
  apply prime_of_cert 1130118689239 19 [2, 3, 7, 11, 11, 11, 20216069] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_20216069 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_2112386248261 : Nat.Prime 2112386248261 := by
  apply prime_of_cert 2112386248261 2 [2, 2, 3, 3, 5, 11735479157] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_11735479157 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_567508524694081 : Nat.Prime 567508524694081 := by
  apply prime_of_cert 567508524694081 7 [2, 2, 2, 2, 2, 2, 3, 5, 409, 1445366047] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_1445366047 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_9982589927795057 : Nat.Prime 9982589927795057 := by
  apply prime_of_cert 9982589927795057 3 [2, 2, 2, 2, 11, 13, 249583, 17481239] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_249583 | exact prime_17481239 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_591097925263216450366741 : Nat.Prime 591097925263216450366741 := by
  apply prime_of_cert 591097925263216450366741 2 [2, 2, 3, 5, 19, 23, 23, 727, 1193, 1130118689239] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_1130118689239 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_19858777672439210774563927 : Nat.Prime 19858777672439210774563927 := by
  apply prime_of_cert 19858777672439210774563927 3 [2, 3, 3, 3, 541, 321801569, 2112386248261] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_321801569 | exact prime_2112386248261 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_1455507640854125220537681114343885303 : Nat.Prime 1455507640854125220537681114343885303 := by
  apply prime_of_cert 1455507640854125220537681114343885303 3 [2, 3, 739, 3533, 121035557, 7430065697, 103316464579] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_121035557 | exact prime_7430065697 | exact prime_103316464579 | norm_num

set_option maxRecDepth 12000 in
private theorem prime_224205719607000456255356322235560276043 : Nat.Prime 224205719607000456255356322235560276043 := by
  apply prime_of_cert 224205719607000456255356322235560276043 2 [2, 3, 3, 13, 691, 1103, 306209, 411259637, 9982589927795057] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_306209 | exact prime_411259637 | exact prime_9982589927795057 | norm_num

/-- Each row gives an odd divisor of the shifted power which is two modulo three.
FactorDB supplied candidate integers. The kernel verifies every divisibility and residue. -/
private def directRows : List (ℕ × ℕ) := [
  (307, 1229),
  (313, 90107330782710173585723984396630473536745919968792358417711960610369521),
  (331, 48989),
  (337, 99347042703101),
  (349, 8942070323),
  (367, 73219364069),
  (373, 11154375543111756821332089996502714524028241938815715700967871500680683519826453861993140068830879201),
  (379, 37850067509),
  (397, 37372787),
  (421, 205114040909),
  (433, 137082542813711740361),
  (439, 662755721911092119744737643749343823193619423487281),
  (457, 117220108378126490381762151218816684092066444528511689043053528260965023351980155831635995424109),
  (463, 64249516403),
  (487, 661750709145526762982572000157367120136361),
  (499, 1783427),
  (523, 2438031578522051897525216049164414381),
  (547, 4544685586647174925709),
  (571, 673781),
  (577, 420694163),
  (601, 229583),
  (607, 8820241118475321886431300400609229),
  (613, 21529787),
  (631, 89603),
  (643, 10289),
  (661, 41633747),
  (673, 212669),
  (709, 762742255222908265049),
  (733, 6502972242057829780289),
  (751, 128296856125241),
  (769, 8765063),
  (787, 267581),
  (811, 32441),
  (823, 25758122321),
  (829, 33161)]

private theorem direct_valid {d w : ℕ} (row : (d, w) ∈ directRows) :
    w % 6 = 5 ∧ w % 5 ≠ 0 ∧ w ∣ 1 + (5 : ℕ)^d := by
  have allRows : directRows.all (fun row =>
      decide (row.2 % 6 = 5 ∧ row.2 % 5 ≠ 0 ∧ row.2 ∣ 1 + (5 : ℕ)^row.1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allRows (d, w) row)

set_option maxRecDepth 6000 in
private theorem table_covers : ∀ i : Fin 853, 283 < i.val → i.val.Prime → i.val % 6 = 1 →
    i.val ∈ directRows.map Prod.fst ∨
    i.val = 409 ∨ i.val = 541 ∨ i.val = 619 ∨ i.val = 691 ∨
    i.val = 727 ∨ i.val = 739 ∨ i.val = 757 := by decide +kernel

/-- In the base-five balance, the odd core seed already supplies the sole copy of 3.
This rules out every residue-two prime forced into the simple support. -/
private theorem obstructionData {a e : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (oddExp : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p)) :
    (∀ q, q.Prime → q ≠ 2 → q ≠ 5 → q ∣ 1+5^e → q ∈ S) ∧
    (∀ q, q.Prime → q ≠ 2 → q ≠ 5 → ∀ p ∈ S, q ∣ p+1 → q ∈ S) ∧
    (∀ p ∈ S, ¬ 3 ∣ p+1) ∧
    (∀ p ∈ S, ∀ r ∈ S, 7 ∣ p+1 → 7 ∣ r+1 → p = r) := by
  obtain ⟨step, _, unique, _, _, _, seed, disjoint⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hS (hK5 e) balance
  have three : 3 ∣ 1 + 5^e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  exact ⟨fun q hp h2 h5 => seed q hp h2 (by simpa using h5),
    fun q hp h2 h5 => step q hp h2 (by simpa using h5),
    disjoint 3 Nat.prime_three (by decide) (by decide) three,
    unique 7 (by decide) (by decide) (by decide)⟩

private theorem dvd_shift_of_zmod {m b d : ℕ} (h : (1 : ZMod m) + (b : ZMod m) ^ d = 0) :
    m ∣ 1 + b ^ d := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h

/-- Repeated squaring modulo the witness certifies divisibility without expanding the power. -/
private theorem fifth_power_witness : (65580929747114612447 : ℕ) ∣ 1 + (5 : ℕ) ^ (853 ^ 5 : ℕ) := by
  have residue : (1 : ZMod 65580929747114612447) + 5 ^ (451590872919493 : ℕ) = 0 := by
    reduce_mod_char
  exact dvd_shift_of_zmod (m := 65580929747114612447) (b := 5) (d := 853 ^ 5) residue

/-- In the odd base-five case, even a mixed exponent cannot contain five factors of 853. -/
theorem fifth_power_not_dvd_five_exponent {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) : ¬ (853 ^ 5 : ℕ) ∣ n.factorization 5 := by
  intro hd
  obtain ⟨hS, _, balance⟩ := setup perfect onlyFive
  obtain ⟨seed, _, noThree, _⟩ := obstructionData hS oddExp balance
  have lift : 1 + (5 : ℕ) ^ (853 ^ 5 : ℕ) ∣ 1 + 5 ^ (n.factorization 5) :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd (Nat.odd_iff.mp oddExp))
  obtain ⟨q, hq, h2, h5, hqw, hthree⟩ :=
    forbidden_factor (w := 65580929747114612447) (by decide) (by decide)
  exact noThree q (seed q hq h2 h5 (hqw.trans (fifth_power_witness.trans lift))) hthree

/-- The multiplicity of 853 in the actual exponent of 5 is at most four. -/
theorem five_exponent_853_multiplicity {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) : (n.factorization 5).factorization 853 ≤ 4 := by
  have fifth := fifth_power_not_dvd_five_exponent perfect onlyFive oddExp
  have nonzero : n.factorization 5 ≠ 0 := fun eq => fifth (eq ▸ dvd_zero _)
  by_contra! high
  exact fifth (((by norm_num : Nat.Prime 853).pow_dvd_iff_le_factorization nonzero).mpr (by omega))

/-- Every prime divisor of an odd exponent on the sole repeated odd prime 5 is at least 853.
The argument applies directly to the product balance, uniformly in a and the simple primes. -/
theorem prime_divisor_ge_853 {a e : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (oddExp : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p))
    {d : ℕ} (hp : d.Prime) (hd : d ∣ e) : 853 ≤ d := by
  have oddResidue := Nat.odd_iff.mp oddExp
  have multiple := mod_of_dvd_odd hd oddResidue
  have lift : 1 + (5 : ℕ)^d ∣ 1 + 5^e := one_add_pow_dvd_of_odd_mul multiple
  have modSix := odd_divisor_mod_six hS balance (odd_of_dvd_odd hd oddResidue) lift
  have ltOld : 283 < d := by
    by_contra! h
    have := hp.two_le
    exact esieve hS balance d (by omega) h (by omega) multiple
  by_contra! small
  obtain ⟨seed, step, noThree, onlySeven⟩ := obstructionData hS oddExp balance
  have largeRoot {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h5 : r ≠ 5)
      (hit : r ∣ 1 + 5^d) : r ∈ S := seed r hr h2 h5 (hit.trans lift)
  have badShift {r w : ℕ} (hr : r ∈ S) (hw : w % 6 = 5) (hw5 : w % 5 ≠ 0)
      (hwr : w ∣ r+1) : False := by
    obtain ⟨q, hq, h2, h5, hqw, hthree⟩ := forbidden_factor hw hw5
    exact noThree q (step q hq h2 h5 r hr (hqw.trans hwr)) hthree
  rcases table_covers ⟨d, small⟩ ltOld hp modSix with direct | exceptional
  · obtain ⟨⟨t, w⟩, row, eq⟩ := List.mem_map.mp direct
    change t = d at eq
    subst t
    obtain ⟨hw, hw5, hit⟩ := direct_valid row
    obtain ⟨q, hq, h2, h5, hqw, hthree⟩ := forbidden_factor hw hw5
    exact noThree q (largeRoot hq h2 h5 (hqw.trans hit)) hthree
  · change d = 409 ∨ d = 541 ∨ d = 619 ∨ d = 691 ∨ d = 727 ∨ d = 739 ∨ d = 757 at exceptional
    rcases exceptional with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hroot := largeRoot prime_567508524694081 (by decide) (by decide) (by decide +kernel)
      exact badShift (w := 41) hroot (by decide) (by decide) (by decide)
    · have hroot := largeRoot prime_19858777672439210774563927 (by decide) (by decide) (by decide +kernel)
      exact badShift (w := 83) hroot (by decide) (by decide) (by decide)
    · have hroot := largeRoot prime_11413123 (by decide) (by decide) (by decide +kernel)
      exact badShift (w := 29) hroot (by decide) (by decide) (by decide)
    · have hroot := largeRoot prime_224205719607000456255356322235560276043 (by decide) (by decide) (by decide +kernel)
      exact badShift (w := 11) hroot (by decide) (by decide) (by decide)
    · have hroot := largeRoot prime_591097925263216450366741 (by decide) (by decide) (by decide +kernel)
      have h13 := step 13 (by decide) (by decide) (by decide) _ hroot (by decide)
      have collision := onlySeven _ hroot 13 h13 (by decide) (by decide)
      exact (by decide : 591097925263216450366741 ≠ 13) collision
    · have hroot := largeRoot prime_1455507640854125220537681114343885303 (by decide) (by decide) (by decide +kernel)
      exact badShift (w := 11) hroot (by decide) (by decide) (by decide)
    · have hroot := largeRoot prime_231643 (by decide) (by decide) (by decide +kernel)
      exact badShift (w := 8273) hroot (by decide) (by decide) (by decide)

/-- The exponent is a power of one prime at least 853 and one modulo six.
At the endpoint 853 only the first four powers remain. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (∃ p k : ℕ, p.Prime ∧ 853 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ (p = 853 → k ≤ 4) ∧
      p^k = n.factorization 5) →
    Even (padicValNat 2 n) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

/-- The exponent has at least two different prime factors. All its divisors
    satisfy the compatibility condition with the shifted powers of five. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    2 ≤ (n.factorization 5).primeFactors.card → 727609 ≤ n.factorization 5 →
    Odd (n.factorization 5) → (¬ (853 ^ 5 : ℕ) ∣ n.factorization 5) →
    (∀ p, p.Prime → p ∣ n.factorization 5 → 853 ≤ p ∧ p % 6 = 1) →
    (∀ d, d ∣ n.factorization 5 → Nat.Coprime (n.factorization 5) (1+5^d)) →
    Even (padicValNat 2 n) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨A, powerBound⟩ ⟨B, mixedBound⟩
  refine ⟨max A B, ?_⟩
  intro n perfect onlyFive oldLower oddExp residues _oldSieve evenA indices
  let e := n.factorization 5
  have primes (p : ℕ) (hp : p.Prime) (hd : p ∣ e) : 853 ≤ p ∧ p % 6 = 1 := by
    obtain ⟨hS, _, eqn⟩ := setup perfect onlyFive
    exact ⟨prime_divisor_ge_853 hS oddExp eqn hp hd, residues p hd⟩
  have fifth := fifth_power_not_dvd_five_exponent perfect onlyFive oddExp
  by_cases power : IsPrimePow e
  · obtain ⟨p, k, hp, hk, eq⟩ := (isPrimePow_nat_iff e).mp power
    have hd : p ∣ e := eq ▸ dvd_pow_self p hk.ne'
    have good := primes p hp hd
    have cap (endpoint : p = 853) : k ≤ 4 := by
      subst p
      by_contra! high
      apply fifth
      change (853 : ℕ)^5 ∣ e
      rw [← eq]
      exact pow_dvd_pow 853 (by omega)
    exact (powerBound n perfect onlyFive ⟨p, k, hp, good.1, good.2, hk, cap, eq⟩ evenA indices).trans
      (le_max_left A B)
  · have he : 2 ≤ e := by dsimp [e]; omega
    have many : 2 ≤ e.primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le he).mp power)
    have composite : ¬ e.Prime := fun hp => power hp.isPrimePow
    have least := (primes e.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd e)).1
    have lower : 727609 ≤ e := calc
      727609 = 853^2 := by decide
      _ ≤ e.minFac^2 := Nat.pow_le_pow_left least 2
      _ ≤ e := Nat.minFac_sq_le_self (by omega) composite
    obtain ⟨hS, _, eqn⟩ := setup perfect onlyFive
    exact (mixedBound n perfect onlyFive many lower oddExp fifth primes
      (fun _ hd => coprime_shift_of_dvd hS oddExp eqn hd) evenA indices).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3
