import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Write the binary exponent as b * 257^k with 257 not dividing b.
Each of the k successive quotients of 2^(b * 257^j) + 1 has exactly one
inherited factor of 257. After removing it the quotient is 2 modulo 3,
so it has a prime r = 2 modulo 3 occurring to odd multiplicity. The order
of -2^b modulo r distinguishes the layers. Lifting the exponent preserves
that odd multiplicity up to the full binary shift. Except for the unique
3-supplier, each such r is repeated with even exponent in n, so the odd
component shifts must also supply an odd total multiplicity at r.

The primitive-layer order argument builds on @kumagi, PR #69233. The
binary divisibility and the exceptional supplier rules come from the parent
reduction by @agentcarlosian, PR #66625.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1 (two_pow_add_one_dvd_n)

/-- At least one prime factor with odd multiplicity carries the sign modulo three. -/
private theorem odd_prime_mod_three {m : ℕ} (hm : m % 3 = 2) :
    ∃ r ∈ m.primeFactors, r % 3 = 2 ∧ m.factorization r % 2 = 1 := by
  by_contra! none
  have hm0 : m ≠ 0 := by omega
  have each (r : ℕ) (hr : r ∈ m.primeFactors) :
      (r : ZMod 3) ^ m.factorization r = 1 := by
    have rd := Nat.dvd_of_mem_primeFactors hr
    have rn : r % 3 ≠ 0 := by
      intro hz
      have := (Nat.dvd_of_mod_eq_zero hz).trans rd
      omega
    by_cases h : r % 3 = 1
    · have hcast := (ZMod.natCast_eq_natCast_iff r 1 3).mpr (show r ≡ 1 [MOD 3] from h)
      simp [hcast]
    · have h2 : r % 3 = 2 := by omega
      have val := none r hr h2
      obtain ⟨j, hj⟩ : 2 ∣ m.factorization r := by omega
      have hcast := (ZMod.natCast_eq_natCast_iff r 2 3).mpr (show r ≡ 2 [MOD 3] from h2)
      rw [hj, pow_mul, hcast, show ((2 : ℕ) : ZMod 3) ^ 2 = 1 by decide, one_pow]
  have one : (m : ZMod 3) = 1 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    push_cast
    exact Finset.prod_eq_one each
  have hmod := (ZMod.natCast_eq_natCast_iff m 1 3).mp (by simpa using one)
  change m % 3 = 1 at hmod
  omega

private theorem valuation_lift {r x u : ℕ} (pr : r.Prime) (ro : Odd r)
    (rd : r ∣ x + 1) (uo : Odd u) :
    (x ^ u + 1).factorization r = (x + 1).factorization r + u.factorization r := by
  let : Fact r.Prime := ⟨pr⟩
  have nd : ¬ r ∣ x := fun h => pr.not_dvd_one ((Nat.dvd_add_right h).mp rd)
  simpa only [Nat.factorization_def _ pr, one_pow] using
    (padicValNat.pow_add_pow (p := r) (x := x) (y := 1) ro rd nd uo)

set_option maxRecDepth 4096 in
private theorem layer_prime {x : ℕ} (evenX : 2 ∣ x) (res : x % 3 = 1) (start : 257 ∣ x+1)
    (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r % 3 = 2 ∧
      (x ^ (257 ^ (j+1)) + 1).factorization r % 2 = 1 ∧
      orderOf (-(x : ZMod r)) = 257 ^ (j+1) := by
  have pp : Nat.Prime 257 := by norm_num
  have po : Odd (257 : ℕ) := by decide
  let y := x ^ (257 ^ j)
  have first : 257 ∣ y+1 := start.trans (by
    simpa only [one_pow, y] using (po.pow (n := j)).nat_add_dvd_pow_add_pow x 1)
  have divides : y+1 ∣ y^257+1 := by
    simpa only [one_pow] using po.nat_add_dvd_pow_add_pow y 1
  obtain ⟨c, hc⟩ := divides
  have cn : c ≠ 0 := by intro h; simp [h] at hc
  have vc := valuation_lift pp po first po
  rw [hc, Nat.factorization_mul (by positivity) cn, Finsupp.add_apply,
    pp.factorization_self] at vc
  have vc1 : c.factorization 257 = 1 := by omega
  obtain ⟨d, hd⟩ := (pp.dvd_iff_one_le_factorization cn).mpr vc1.ge
  have dn : d ≠ 0 := by intro h; simp [h] at hd; contradiction
  have d257 : ¬ 257 ∣ d := by
    intro h
    have pv := pp.factorization_pos_of_dvd dn h
    rw [hd, Nat.factorization_mul (by decide) dn, Finsupp.add_apply,
      pp.factorization_self] at vc1
    omega
  have ym : y % 3 = 1 := by
    dsimp only [y]
    rw [Nat.pow_mod, res]; simp
  have ypm : y ^ 257 % 3 = 1 := by
    have h : y ^ 257 ≡ 1 [MOD 3] := by
      simpa only [one_pow] using (show y ≡ 1 [MOD 3] from ym).pow 257
    change y ^ 257 % 3 = 1 % 3 at h
    exact h.trans (by decide)
  have dm : d % 3 = 2 := by
    have eqmod := congrArg (· % 3) hc
    rw [Nat.add_mod (y^257), ypm, hd, Nat.mul_mod (y+1), Nat.add_mod y, ym,
      Nat.mul_mod 257] at eqmod
    rcases (show d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 by omega) with h | h | h <;>
      simp [h] at eqmod ⊢
  obtain ⟨r, hr, rmod, vo⟩ := odd_prime_mod_three dm
  have pr := Nat.prime_of_mem_primeFactors hr
  have rd := Nat.dvd_of_mem_primeFactors hr
  have r257 : r ≠ 257 := by rintro rfl; exact d257 rd
  have stepPower : x ^ (257 ^ (j+1)) = y ^ 257 := by
    rw [pow_succ 257 j, pow_mul]
  have fullEq : x ^ (257 ^ (j+1)) + 1 = (y+1) * (257*d) := by
    rw [stepPower, hc, hd]
  have rfull : r ∣ x ^ (257 ^ (j+1)) + 1 :=
    fullEq ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right rd 257) (y+1)
  have r2 : r ≠ 2 := by
    intro e
    have base := evenX.trans (dvd_pow_self x (pow_ne_zero (j+1) (by decide : (257:ℕ) ≠ 0)))
    exact (by decide : ¬ 2 ∣ (1:ℕ)) ((Nat.dvd_add_right base).mp (e ▸ rfull))
  have rnot : ¬ r ∣ 257 := fun h => r257 ((Nat.prime_dvd_prime_iff_eq pr pp).mp h)
  have vC : c.factorization r = d.factorization r := by
    rw [hd, Nat.factorization_mul (by decide) dn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd rnot, zero_add]
  have fresh : ¬ r ∣ y+1 := by
    intro old
    have v := valuation_lift pr (pr.odd_of_ne_two r2) old po
    rw [hc, Nat.factorization_mul (by positivity) cn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd rnot, vC] at v
    omega
  have vfull : (x ^ (257 ^ (j+1)) + 1).factorization r % 2 = 1 := by
    rw [stepPower, hc, Nat.factorization_mul (by positivity) cn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd fresh, zero_add, vC]
    exact vo
  refine ⟨r, pr, r2, r257, rmod, vfull, ?_⟩
  let : Fact r.Prime := ⟨pr⟩
  let : Fact (Nat.Prime 257) := ⟨pp⟩
  apply orderOf_eq_prime_pow
  · rw [(po.pow (n := j)).neg_pow]
    intro h
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    dsimp only [y]
    push_cast
    linear_combination -h
  · rw [(po.pow (n := j+1)).neg_pow]
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr rfull
    push_cast at h
    linear_combination -h

private theorem valuation_balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (apos : 0 < padicValNat 2 n) (r2 : r ≠ 2) :
    (2^padicValNat 2 n + 1).factorization r + (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)).factorization r =
      n.factorization r := by
  have he : n.factorization 2 = padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have hm : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  have eqn := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ hm, he, add_comm 1] at eqn
  have prod_ne : (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  change (2 ^ padicValNat 2 n + 1) * (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)) = 2*n at eqn
  have val := congrArg (fun s : ℕ => s.factorization r) eqn
  simpa only [Nat.factorization_mul (Nat.succ_ne_zero _) prod_ne,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm r2),
    zero_add] using val

/-- In the tower over a fixed b, each positive level contributes a different
order. At most the order of the exceptional supplier t can be missing. -/
theorem layer_orders {n b k t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (phase : padicValNat 2 n % 16 = 8) (split : padicValNat 2 n = b * 257^k)
    (repeated : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ t →
      r % 3 = 2 → 2 ∣ n.factorization r ∧ r ∈ S)
    (U : Finset ℕ)
    (include_order : ∀ r ∈ S, r % 3 = 2 → 257 ∣ r-1 → ¬ r ∣ 2^b+1 →
      2 ∣ n.factorization r → (2^padicValNat 2 n+1).factorization r % 2 = 1 →
      (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)).factorization r % 2 = 1 →
      orderOf (-((2^b : ℕ) : ZMod r)) ∈ U) :
    ∀ j < k, 257^(j+1) ∈ U ∨
      (t ≠ 257 ∧ orderOf (-((2^b : ℕ) : ZMod t)) = 257^(j+1)) := by
  intro j hj
  have bphase : b % 16 = 8 := by
    have unit : 257^k % 16 = 1 := by
      rw [Nat.pow_mod, show 257 % 16 = 1 by decide, one_pow]; decide
    rw [split, Nat.mul_mod, unit, mul_one, Nat.mod_mod] at phase
    exact phase
  let x : ℕ := 2 ^ b
  have po : Odd (257 : ℕ) := by decide
  have xe : 2 ∣ x := dvd_pow_self 2 (by omega : b ≠ 0)
  have xm : x % 3 = 1 := by
    obtain ⟨s, hs⟩ : 2 ∣ b := by omega
    dsimp only [x]
    rw [hs, pow_mul, Nat.pow_mod, show (2:ℕ)^2 % 3 = 1 by decide, one_pow]; decide
  have start : 257 ∣ x+1 := by
    have hb : b = 8 * (2 * (b / 16) + 1) := by omega
    have odd : Odd (2*(b/16)+1) := ⟨b/16, rfl⟩
    have d := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^8) 1
    change 257 ∣ 2^b+1
    rw [hb, pow_mul]
    simpa only [one_pow, show (2 : ℕ)^8+1 = 257 by decide] using d
  obtain ⟨r,pr,r2,r257,rm,vl,ord⟩ := layer_prime xe xm start j
  by_cases eq : r = t
  · right
    exact eq ▸ ⟨r257, ord⟩
  · left
    let : Fact r.Prime := ⟨pr⟩
    have xunit : (x : ZMod r) ≠ 0 := by
      intro hx
      have rd := (ZMod.natCast_eq_zero_iff _ _).mp hx
      have := pr.dvd_of_dvd_pow (show r ∣ 2^b from rd)
      exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp this)
    have big := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr xunit)
    rw [ord] at big
    have stride : 257 ∣ r-1 := (dvd_pow_self 257 (Nat.succ_ne_zero j)).trans big
    have large := Nat.le_of_dvd (by have := pr.two_le; omega : 0 < r-1) stride
    have newprime : ¬ r ∣ x+1 := by
      intro rd
      have hz := (ZMod.natCast_eq_zero_iff _ r).mpr rd
      push_cast at hz
      have he : -(x : ZMod r) = 1 := by linear_combination -hz
      rw [he, orderOf_one] at ord
      have gt : 1 < (257:ℕ)^(j+1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero j)
      omega
    let z := x^(257^(j+1))
    have rbase : r ∣ z+1 := (pr.dvd_iff_one_le_factorization (Nat.succ_ne_zero z)).mpr (by
      change 1 ≤ (x^(257^(j+1))+1).factorization r
      omega)
    have rest : ¬ r ∣ 257^(k-(j+1)) := by
      intro h
      have := pr.dvd_of_dvd_pow h
      exact r257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp this)
    have powers : z^(257^(k-(j+1))) = 2^padicValNat 2 n := by
      dsimp only [z,x]
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (show j+1 ≤ k by omega), ← pow_mul, ← split]
    have rv := valuation_lift pr (pr.odd_of_ne_two r2) rbase (po.pow (n := k-(j+1)))
    rw [powers, Nat.factorization_eq_zero_of_not_dvd rest, add_zero] at rv
    have vs : (2^padicValNat 2 n+1).factorization r % 2 = 1 := rv ▸ vl
    have vp : 1 ≤ (2^padicValNat 2 n+1).factorization r := by
      clear * - vs
      omega
    have rd := (pr.dvd_iff_one_le_factorization (Nat.succ_ne_zero (2^padicValNat 2 n))).mpr vp
    have rn := Nat.mem_primeFactors.mpr ⟨pr,rd.trans (two_pow_add_one_dvd_n hn),hn.2.ne'⟩
    obtain ⟨evenR, rS⟩ := repeated r rn r2 (by omega) (by omega) eq rm
    have bal := valuation_balance hn (by omega) r2
    have oddR : (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)).factorization r % 2 = 1 := by omega
    exact ord ▸ include_order r rS rm stride newprime evenR vs oddR

/-- The count loses no order when 257 itself is the exceptional supplier. -/
theorem count_layers {n b k t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (phase : padicValNat 2 n % 16 = 8) (split : padicValNat 2 n = b * 257^k)
    (repeated : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ t →
      r % 3 = 2 → 2 ∣ n.factorization r ∧ r ∈ S)
    (U : Finset ℕ)
    (include_order : ∀ r ∈ S, r % 3 = 2 → 257 ∣ r-1 → ¬ r ∣ 2^b+1 →
      2 ∣ n.factorization r → (2^padicValNat 2 n+1).factorization r % 2 = 1 →
      (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)).factorization r % 2 = 1 →
      orderOf (-((2^b : ℕ) : ZMod r)) ∈ U) :
    k ≤ U.card + (if t = 257 then 0 else 1) := by
  classical
  have inj : Function.Injective (fun j : ℕ => (257:ℕ)^(j+1)) := by
    intro i j e
    exact Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 257) e)
  have orders := layer_orders hn phase split repeated U include_order
  by_cases ht : t = 257
  · rw [if_pos ht, add_zero]
    have m := card_le_card_of_injOn (s := range k) (t := U)
      (fun j => 257^(j+1)) (fun j hj =>
        (orders j (mem_range.mp hj)).resolve_right (fun h => h.1 ht)) inj.injOn
    simpa only [card_range] using m
  · rw [if_neg ht]
    let u := orderOf (-((2^b : ℕ) : ZMod t))
    have m := card_le_card_of_injOn (s := range k) (t := insert u U)
      (fun j => 257^(j+1)) (fun j hj => by
        rcases orders j (mem_range.mp hj) with h | h
        · exact mem_insert_of_mem h
        · exact mem_insert.mpr (Or.inl h.2.symm)) inj.injOn
    simpa only [card_range] using m.trans (card_insert_le _ _)

/-- Every recorded order is one of the k positive levels of this tower. -/
theorem shared_order_count_le {n b k : ℕ} {R : Finset ℕ}
    (primes : ∀ r ∈ R, r.Prime ∧ ¬ r ∣ 2^b+1 ∧
      (2^padicValNat 2 n+1).factorization r % 2 = 1) (split : padicValNat 2 n = b * 257 ^ k) :
    (R.image (fun r => orderOf (-((2^b : ℕ) : ZMod r)))).card ≤ k := by
  classical
  let levels := (range k).image (fun j => (257:ℕ)^(j+1))
  have sub : (R.image (fun r => orderOf (-((2^b : ℕ) : ZMod r)))) ⊆ levels := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
    obtain ⟨pr, fresh, vs⟩ := primes r hr
    have vp : 1 ≤ (2^padicValNat 2 n+1).factorization r := by
      clear * - vs
      omega
    have rd := (pr.dvd_iff_one_le_factorization (Nat.succ_ne_zero (2^padicValNat 2 n))).mpr vp
    rw [split, pow_mul] at rd
    let z := -((2^b : ℕ) : ZMod r)
    have root : z ^ (257^k) = 1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ r).mpr rd
      dsimp only [z]
      rw [((by decide : Odd (257:ℕ)).pow (n := k)).neg_pow]
      push_cast at hz ⊢
      linear_combination -hz
    obtain ⟨i, ik, ord⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 257)).mp
      (orderOf_dvd_of_pow_eq_one root)
    cases i with
    | zero =>
      have eq : z = 1 := orderOf_eq_one_iff.mp (by simpa using ord)
      apply False.elim (fresh ?_)
      apply (ZMod.natCast_eq_zero_iff _ r).mp
      dsimp only [z] at eq
      push_cast at eq ⊢
      linear_combination -eq
    | succ i => exact mem_image.mpr ⟨i, mem_range.mpr (by omega), ord.symm⟩
  exact (card_le_card sub).trans (by simpa only [card_range] using
    (card_image_le (s := range k) (f := fun j => (257:ℕ)^(j+1))))


/-- Uniformly bound the part of the binary exponent coprime to 257. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 16 = 8 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      257 ∈ n.primeFactors ∧ (t = 257 ∨ (257 ∈ S ∧ 4 ∣ n.factorization 257 ∧ 257 ^ 4 ∣ n))) →
    ordCompl[257] (padicValNat 2 n) ≤ B

/-- At each fixed cofactor, bound the number of distinct orders seen at
repeated primes receiving odd multiplicity from both kinds of shifts. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 16 = 8 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      257 ∈ n.primeFactors ∧ (t = 257 ∨ (257 ∈ S ∧ 4 ∣ n.factorization 257 ∧ 257 ^ 4 ∣ n))) →
    ordCompl[257] (padicValNat 2 n) = b →
    let M := (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q))
    let R := S.filter (fun r => r % 3 = 2 ∧ 257 ∣ r-1 ∧ ¬ r ∣ 2^b+1 ∧
      2 ∣ n.factorization r ∧ (2^padicValNat 2 n+1).factorization r % 2 = 1 ∧
      M.factorization r % 2 = 1)
    (R.image (fun r => orderOf (-((2^b : ℕ) : ZMod r)))).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨B, bounded⟩ budgets
  choose C budget using budgets
  let cap := (range (B+1)).sup C
  refine ⟨B * 257^(cap+1), ?_⟩
  intro n hn S hs hc h3 e3 e5 sources five balance summand phase exceptional
  let b := ordCompl[257] (padicValNat 2 n)
  let k := (padicValNat 2 n).factorization 257
  have decomp : padicValNat 2 n = b*257^k :=
    (Nat.ordProj_mul_ordCompl_eq_self (padicValNat 2 n) 257).symm.trans (Nat.mul_comm _ _)
  let M : ℕ := (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q))
  let R := S.filter (fun r => r % 3 = 2 ∧ 257 ∣ r-1 ∧ ¬ r ∣ 2^b+1 ∧
      2 ∣ n.factorization r ∧ (2^padicValNat 2 n+1).factorization r % 2 = 1 ∧
      M.factorization r % 2 = 1)
  let U := R.image (fun r => orderOf (-((2^b : ℕ) : ZMod r)))
  have small : b ≤ B := bounded n hn S hs hc h3 e3 e5 sources five balance summand phase exceptional
  have used : U.card ≤ C b :=
    budget b n hn S hs hc h3 e3 e5 sources five balance summand phase exceptional rfl
  obtain ⟨t, _, _, _, _, _, _, _, rules, _⟩ := exceptional
  have counts := count_layers (S := S) (t := t) hn phase decomp
    (fun r hr h2 h3 h5 ht => (rules r hr h2 h3 h5 ht).1) U
    (fun r hr rm stride fresh evenR vs oddR =>
      mem_image.mpr ⟨r, mem_filter.mpr ⟨hr,rm,stride,fresh,evenR,vs,oddR⟩, rfl⟩)
  have all : C b ≤ cap := le_sup (f := C) (mem_range.mpr (Nat.lt_succ_of_le small))
  have height : k ≤ cap+1 := by split at counts <;> omega
  rw [decomp]
  exact Nat.mul_le_mul small (Nat.pow_le_pow_right (by decide) height)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
