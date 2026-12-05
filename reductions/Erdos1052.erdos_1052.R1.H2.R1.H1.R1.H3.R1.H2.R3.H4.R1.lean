import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3

/-!
# Prime powers in the exponent of two

Let a be the exponent of two in n. Choose a largest exact prime-power
component u = q^(k+1) of a, and put L = (2^u+1)/(2^(q^k)+1).
Every prime r of L has ord_r(-2) = u. In particular r > u, so r does
not divide a. Lifting the exponent then shows that its multiplicity in
L is exactly its multiplicity in 2^a+1. Desk note #255881 by
@billylubanski gives a counterexample when the condition on r is dropped.

For q congruent to 2 modulo 3, some r congruent to 2 modulo 3 occurs
oddly in L. Its even multiplicity in n forces an odd contribution from
another odd prime. For q congruent to 1 modulo 3, either a repeated
prime divides L with an explicit balance of multiplicities, or L is
squarefree and twice the product of its prime successors divides
n/(2^a+1).
Uniform bounds on the indices in these three tests give a factorial
bound on a.
-/

-- Reduction of the no-five case with the exponent of two congruent to 5 modulo 6.
-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_of_dvd_two_mul)

lemma odd_subcomponent {m d : ℕ} (hm : Odd m) (hd : d ∣ m) :
    2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have h := hm.of_dvd_nat (Nat.div_dvd_of_dvd hd)
  simpa only [one_pow, ← pow_mul, Nat.mul_div_cancel' hd] using
    h.nat_add_dvd_pow_add_pow (x := 2 ^ d) (y := 1)

lemma layer_geometric_sum {q k L : ℕ} (hq : Odd q)
    (hL : (2 ^ (q ^ k) + 1) * L = 2 ^ (q ^ (k + 1)) + 1) :
    (L : ℤ) = ∑ i ∈ Finset.range q, ((-2 : ℤ) ^ (q ^ k)) ^ i := by
  let G : ℤ := ∑ i ∈ Finset.range q, ((-2 : ℤ) ^ (q ^ k)) ^ i
  change (L : ℤ) = G
  have hgeom : G * ((-2 : ℤ) ^ (q ^ k) - 1) = ((-2 : ℤ) ^ (q ^ k)) ^ q - 1 :=
    geom_sum_mul _ _
  rw [← pow_mul, ← pow_succ, (hq.pow (n := k+1)).neg_pow, (hq.pow (n := k)).neg_pow] at hgeom
  have hcast : ((2 : ℤ) ^ (q ^ k) + 1) * L = 2 ^ (q ^ (k+1)) + 1 := by exact_mod_cast hL
  apply mul_right_cancel₀ (b := (2 : ℤ) ^ (q ^ k) + 1) (by positivity)
  linear_combination hcast + hgeom

lemma layer_cast {q k L : ℕ} (hq : Odd q)
    (hL : (2 ^ (q ^ k) + 1) * L = 2 ^ (q ^ (k + 1)) + 1) (r : ℕ) :
    (L : ZMod r) = ∑ i ∈ Finset.range q, ((-2 : ZMod r) ^ (q ^ k)) ^ i := by
  have h := congrArg (fun z : ℤ => (z : ZMod r)) (layer_geometric_sum hq hL)
  push_cast at h
  exact h

lemma layer_mod_three {q k L : ℕ} (hq : Odd q)
    (hL : (2 ^ (q ^ k) + 1) * L = 2 ^ (q ^ (k + 1)) + 1) :
    L % 3 = q % 3 := by
  apply (ZMod.natCast_eq_natCast_iff L q 3).mp
  simpa [show (-2 : ZMod 3) = 1 by decide] using layer_cast hq hL 3

lemma prime_not_in_own_layer {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (j : ℕ) :
    ¬ q ∣ 2 ^ (q ^ j) + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hf (i : ℕ) : (2 : ZMod q) ^ (q ^ i) = 2 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hz
  rw [hf] at hz
  have h3 : (3 : ZMod q) = 0 := by linear_combination hz
  exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 q).mp h3))

lemma prime_in_layer {q k L r : ℕ} (hq : q.Prime) (hqo : Odd q) (hq3 : q ≠ 3)
    (hL : (2 ^ (q ^ k) + 1) * L = 2 ^ (q ^ (k + 1)) + 1) (hr : r ∈ L.primeFactors) :
    r ≠ 2 ∧ ¬ r ∣ 2 ^ (q ^ k) + 1 ∧
      orderOf (-2 : ZMod r) = q ^ (k+1) ∧ q ^ (k+1) < r := by
  have rp := Nat.prime_of_mem_primeFactors hr
  let : Fact r.Prime := ⟨rp⟩
  let : Fact q.Prime := ⟨hq⟩
  have rd := Nat.dvd_of_mem_primeFactors hr
  have rtop : r ∣ 2 ^ (q ^ (k+1)) + 1 :=
    hL ▸ rd.trans (dvd_mul_left _ _)
  have r2 : r ≠ 2 := by
    intro eq
    have hexp : q ^ (k+1) ≠ 0 := pow_ne_zero _ hq.ne_zero
    have hd := dvd_pow_self 2 hexp
    rw [eq] at rtop
    omega
  have not_low : ¬ (-2 : ZMod r) ^ (q ^ k) = 1 := by
    intro h
    have hz := ((layer_cast hqo hL r).symm.trans ((ZMod.natCast_eq_zero_iff _ r).mpr rd))
    simp only [h, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hz
    have eq := (Nat.prime_dvd_prime_iff_eq rp hq).mp ((ZMod.natCast_eq_zero_iff _ r).mp hz)
    exact prime_not_in_own_layer hq hq3 (k+1) (eq ▸ rtop)
  have signed {j : ℕ} (hd : r ∣ 2 ^ (q ^ j) + 1) : (-2 : ZMod r) ^ (q ^ j) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    push_cast at hz
    rw [(hqo.pow (n := j)).neg_pow]
    linear_combination -hz
  have ho := orderOf_eq_prime_pow not_low (signed rtop)
  have nz : (-2 : ZMod r) ≠ 0 := by
    apply neg_ne_zero.mpr
    intro hz
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp hz))
  have hd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ho] at hd
  have high := Nat.le_of_dvd (Nat.sub_pos_of_lt rp.one_lt) hd
  have := rp.one_lt
  exact ⟨r2, fun h => not_low (signed h), ho, by omega⟩

lemma odd_factor_mod_three {L : ℕ} (h : L % 3 = 2) :
    ∃ r ∈ L.primeFactors, r % 3 = 2 ∧ Odd (L.factorization r) := by
  by_contra! hn
  have hnz : L ≠ 0 := by omega
  have hprod := congrArg (fun z : ℕ => (z : ZMod 3)) (Nat.prod_primeFactors_pow_factorization hnz)
  push_cast at hprod
  have hone (r : ℕ) (hr : r ∈ L.primeFactors) : (r : ZMod 3) ^ L.factorization r = 1 := by
    have h0 : r % 3 ≠ 0 := fun hz =>
      (show ¬ 3 ∣ L by omega) ((Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_of_mem_primeFactors hr))
    by_cases hr2 : r % 3 = 2
    · have hneg : (r : ZMod 3) = -1 := by rw [← ZMod.natCast_mod r 3, hr2]; decide
      rw [hneg]
      apply Even.neg_one_pow
      have he := hn r hr hr2
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at he
      omega
    · have hr1 : r % 3 = 1 := by have := Nat.mod_lt r (by decide : 0 < 3); omega
      rw [← ZMod.natCast_mod r 3, hr1]
      simp
  rw [Finset.prod_eq_one hone] at hprod
  have : L % 3 = 1 := (ZMod.natCast_eq_natCast_iff L 1 3).mp hprod
  omega

/-- The shifted power of two divides n because it is odd. -/
lemma seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hd : 2 ^ padicValNat 2 n + 1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, ← fact2_eq, Nat.add_comm]
    exact Finset.dvd_prod_of_mem _ htwo
  apply dvd_of_dvd_two_mul _ hd
  rw [Nat.coprime_two_right, Nat.odd_iff]
  have := dvd_pow_self 2 ha.ne'
  omega

/-- Above the prime divisors of a, the multiplicity in a layer survives in the full seed. -/
lemma layer_multiplicity {q k L a r : ℕ} (hq : q.Prime) (hqo : Odd q) (hq3 : q ≠ 3)
    (hL : (2 ^ (q ^ k) + 1) * L = 2 ^ (q ^ (k+1)) + 1) (hr : r ∈ L.primeFactors)
    (ha : Odd a) (hd : q ^ (k+1) ∣ a) (hra : ¬ r ∣ a) :
    (2 ^ a + 1).factorization r = L.factorization r := by
  have rp := Nat.prime_of_mem_primeFactors hr
  let : Fact r.Prime := ⟨rp⟩
  obtain ⟨r2, rlow, _, _⟩ := prime_in_layer hq hqo hq3 hL hr
  have ru : r ∣ 2 ^ (q ^ (k+1)) + 1 := hL ▸ (Nat.dvd_of_mem_primeFactors hr).trans (dvd_mul_left _ _)
  have rbase : ¬ r ∣ 2 ^ (q ^ (k+1)) := by
    intro h
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
  obtain ⟨m, hm⟩ := hd
  have mo := ha.of_dvd_nat (show m ∣ a from hm ▸ dvd_mul_left _ _)
  have rm : ¬ r ∣ m := fun h => hra (hm ▸ h.trans (dvd_mul_left _ _))
  have hlte := padicValNat.pow_add_pow (y := 1) (rp.eq_two_or_odd'.resolve_left r2) ru rbase mo
  simp only [one_pow, ← pow_mul, ← hm, padicValNat.eq_zero_of_not_dvd rm, Nat.add_zero] at hlte
  have hLpos : L ≠ 0 := by rintro rfl; simp at hr
  rw [Nat.factorization_def _ rp, hlte, ← Nat.factorization_def _ rp, ← hL,
    Nat.factorization_mul (by positivity) hLpos, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd rlow, Nat.zero_add]

/-- The odd sources account for the multiplicity missing from the seed. -/
lemma multiplicity_balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 1)
    (rp : r.Prime) (r2 : r ≠ 2) :
    n.factorization r = (2 ^ padicValNat 2 n + 1).factorization r +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization r := by
  obtain ⟨_, hprod, _⟩ := Erdos1052H2R3.prod_R_identities hn h3
  let T := (n.primeFactors.erase 2).erase 3
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have htwor : ¬ r ∣ 2 := fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  have hfour : ¬ r ∣ 4 := fun h => htwor (rp.dvd_of_dvd_pow (n := 2) (by simpa using h))
  have hfp : (∏ p ∈ T, f p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by dsimp [f]; positivity)
  have hval := congrArg (fun x : ℕ => x.factorization r) hprod
  change (2*n).factorization r = ((1+2^padicValNat 2 n) * (4 * ∏ p ∈ T, f p)).factorization r at hval
  simp only [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Nat.factorization_mul (show 1 + 2 ^ padicValNat 2 n ≠ 0 by positivity) (mul_ne_zero (by decide : (4:ℕ) ≠ 0) hfp),
    Nat.factorization_mul (by decide : 4 ≠ 0) hfp, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd htwor, Nat.factorization_eq_zero_of_not_dvd hfour,
    Nat.zero_add] at hval
  rw [Nat.factorization_prod_apply (fun p (_ : p ∈ T) => by dsimp [f]; positivity)] at hval
  rw [Nat.add_comm 1 (2 ^ _)] at hval
  exact hval

/-- A prime with even multiplicity in n and odd multiplicity in the seed
has odd multiplicity in the shifted component of a different odd prime. -/
lemma odd_source {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 1)
    (rp : r.Prime) (r2 : r ≠ 2) (he : n.factorization r % 2 = 0)
    (hseed : Odd ((2 ^ padicValNat 2 n + 1).factorization r)) :
    ∃ p ∈ (n.primeFactors.erase 2).erase 3, p ≠ r ∧
      Odd ((1 + p ^ n.factorization p).factorization r) := by
  let T := (n.primeFactors.erase 2).erase 3
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hval := multiplicity_balance hn h3 rp r2
  change n.factorization r = (2 ^ padicValNat 2 n + 1).factorization r +
    ∑ p ∈ T, (f p).factorization r at hval
  rw [Nat.odd_iff] at hseed
  have hex : ∃ p ∈ T, Odd ((f p).factorization r) := by
    by_contra! hnone
    have hall := Finset.even_sum (fun p => (f p).factorization r) (s := T)
      (fun p hp => Nat.not_odd_iff_even.mp (hnone p hp))
    rw [Nat.even_iff] at hall
    omega
  obtain ⟨p, hp, heodd⟩ := hex
  refine ⟨p, hp, ?_, heodd⟩
  rintro rfl
  have hp0 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos
    (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
  have hnd : ¬ p ∣ f p := by
    have hd := dvd_pow_self p (by omega : n.factorization p ≠ 0)
    intro hx
    have := (Nat.dvd_add_left hd).mp hx
    exact rp.not_dvd_one this
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.odd_iff] at heodd
  omega

/-- In the simple case the quotient is squarefree. Its prime successors
occur separately from the shifted powers of two and three in the unitary divisor sum. -/
lemma simple_layer {n L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hthree : n.factorization 3 = 1)
    (hL : L ∣ n) (hL0 : L ≠ 0) (hsm : ∀ r ∈ L.primeFactors, n.factorization r = 1)
    (hsmall : ∀ r ∈ L.primeFactors, 3 < r) :
    Squarefree L ∧ 2 * (2 ^ padicValNat 2 n + 1) * (∏ r ∈ L.primeFactors, (r+1)) ∣ n := by
  constructor
  · apply (Nat.squarefree_iff_factorization_le_one hL0).mpr
    intro r
    by_cases hr : r ∈ L.primeFactors
    · rw [← hsm r hr]
      exact (Nat.factorization_le_iff_dvd hL0 hn.2.ne').mpr hL r
    · have h0 : L.factorization r = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] using hr
      omega
  · let T := (n.primeFactors.erase 2).erase 3
    have subset : L.primeFactors ⊆ T := by
      intro r hr
      have hgt := hsmall r hr
      have hrn := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hr, (Nat.dvd_of_mem_primeFactors hr).trans hL, hn.2.ne'⟩
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hrn⟩⟩
    let f (r : ℕ) := 1 + r ^ n.factorization r
    have eq : (∏ r ∈ L.primeFactors, (r+1)) = ∏ r ∈ L.primeFactors, f r :=
      Finset.prod_congr rfl fun r hr => by simp only [f, hsm r hr, pow_one, Nat.add_comm]
    obtain ⟨m, hm⟩ := Finset.prod_dvd_prod_of_subset L.primeFactors T f subset
    have hprod := (Erdos1052H2R3.prod_R_identities hn hthree).2.1
    change 2 * n = (1 + 2 ^ padicValNat 2 n) * (4 * ∏ r ∈ T, f r) at hprod
    rw [hm, ← eq] at hprod
    refine ⟨m, ?_⟩
    linarith only [hprod]

/-- A layer prime is 1 or 3 modulo 8 because -2 has odd order. -/
lemma layer_residues {r u : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (hu : Odd u)
    (ho : orderOf (-2 : ZMod r) = u) :
    2*u ∣ r-1 ∧ (r % 8 = 1 ∨ r % 8 = 3) := by
  let : Fact r.Prime := ⟨rp⟩
  have nonzero : (-2 : ZMod r) ≠ 0 := by
    apply neg_ne_zero.mpr
    intro h
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  refine ⟨hu.coprime_two_left.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (rp.even_sub_one r2))
    (ho ▸ ZMod.orderOf_dvd_card_sub_one nonzero), (ZMod.exists_sq_eq_neg_two_iff r2).mp ?_⟩
  obtain ⟨m, hm⟩ := hu
  have hone : (-2 : ZMod r) ^ u = 1 := ho ▸ pow_orderOf_eq_one _
  refine ⟨(-2 : ZMod r) ^ (m+1), ?_⟩
  rw [← pow_add, show m + 1 + (m + 1) = u + 1 by omega, pow_succ, hone, one_mul]

lemma residue_five_of_odd_exponent {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (nf : ¬ 5 ∣ n) (hp : p ∈ n.primeFactors) (he : Odd (n.factorization p)) : p % 5 ≠ 4 := by
  intro h4
  have hz : (p : ZMod 5) = -1 := by rw [← ZMod.natCast_mod p 5, h4]; decide
  apply nf
  apply dvd_of_dvd_two_mul (by decide)
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn hp
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [hz, he.neg_one_pow]
  simp

/-- A prime that is 3 modulo 4 can only divide a shifted odd power. -/
lemma odd_exponent_of_source {p e r : ℕ} (rp : r.Prime) (hmod : r % 4 = 3)
    (hd : r ∣ 1 + p^e) : Odd e := by
  let : Fact r.Prime := ⟨rp⟩
  by_contra h
  obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at hz
  rw [hj, pow_add] at hz
  exact (ZMod.exists_sq_eq_neg_one_iff.mp
    (show IsSquare (-1 : ZMod r) from ⟨(p : ZMod r)^j, by linear_combination -hz⟩)) hmod

/-- Bounding the largest exact prime-power component of a bounds a by a factorial. -/
lemma bounded_by_factorial {a C : ℕ} (ha : 1 < a)
    (h : ∀ q ∈ a.primeFactors, ∀ k : ℕ, a.factorization q = k+1 →
      (∀ p ∈ a.primeFactors, p ^ a.factorization p ≤ q^(k+1)) → q^(k+1) ≤ C) : a ≤ C.factorial := by
  have ha0 : a ≠ 0 := by omega
  obtain ⟨d, dp, dd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  have hnon : a.primeFactors.Nonempty := ⟨d, Nat.mem_primeFactors.mpr ⟨dp, dd, ha0⟩⟩
  obtain ⟨q, hq, hmax⟩ := a.primeFactors.exists_max_image (fun p => p ^ a.factorization p) hnon
  have pos (p : ℕ) (hp : p ∈ a.primeFactors) : 0 < a.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd ha0 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pos q hq).ne'
  change a.factorization q = k+1 at hk
  have hmax' (p : ℕ) (hp : p ∈ a.primeFactors) : p ^ a.factorization p ≤ q^(k+1) := hk ▸ hmax p hp
  have hbound := h q hq k hk hmax'
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.factorization_le_iff_dvd ha0 (Nat.factorial_pos C).ne').mp
  intro p
  by_cases hp : p ∈ a.primeFactors
  · apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (Nat.factorial_pos C).ne').mp
    exact Nat.dvd_factorial (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) ((hmax' p hp).trans hbound)
  · have hz : a.factorization p = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] using hp
    simp [hz]

/-- For q congruent to 2 modulo 3, bound the orders at primes shared with an odd source. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 = 1 → ¬ 5 ∣ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let a := padicValNat 2 n
    a % 6 = 5 → 23 ≤ a → ∀ q k : ℕ, q.Prime → q % 3 = 2 →
    let u := q ^ (k+1)
    a.factorization q = k+1 → (∀ t ∈ a.primeFactors, t ^ a.factorization t ≤ u) →
    u ∣ a → ∀ r ∈ S, (r % 24 = 11 ∨ r % 24 = 17) → ¬ r ∣ a →
    orderOf (-2 : ZMod r) = u → Even (n.factorization r) → Odd ((2^a + 1).factorization r) →
    (∃ p ∈ (n.primeFactors.erase 2).erase 3, p ≠ r ∧
      Odd ((1 + p ^ n.factorization p).factorization r) ∧
      (r % 24 = 11 → Odd (n.factorization p) ∧ p % 3 = 1 ∧ p % 5 ≠ 4)) →
    u ≤ C

/-- For q congruent to 1 modulo 3, bound the orders when a repeated prime divides the quotient.
The sum measures exactly what the odd components must supply at that prime. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 = 1 → ¬ 5 ∣ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let a := padicValNat 2 n
    a % 6 = 5 → 23 ≤ a → ∀ q k : ℕ, q.Prime → q % 3 = 1 →
    let u := q ^ (k+1)
    let L := (2^u + 1) / (2^(q^k) + 1)
    a.factorization q = k+1 → (∀ t ∈ a.primeFactors, t ^ a.factorization t ≤ u) →
    u ∣ a → ∀ r ∈ S, r ∣ L → ¬ r ∣ a → (r % 8 = 1 ∨ r % 8 = 3) →
    orderOf (-2 : ZMod r) = u →
    n.factorization r = L.factorization r +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization r →
    u ≤ C

/-- Bound the indices of squarefree quotients whose simple prime factors
satisfy the residue restrictions and whose prime successors divide the remaining cofactor. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 = 1 → ¬ 5 ∣ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let a := padicValNat 2 n
    a % 6 = 5 → 23 ≤ a → ∀ q k : ℕ, q.Prime → q % 3 = 1 →
    let u := q ^ (k+1)
    let L := (2^u + 1) / (2^(q^k) + 1)
    a.factorization q = k+1 → (∀ t ∈ a.primeFactors, t ^ a.factorization t ≤ u) →
    u ∣ a → 1 < L → L ∣ n → Squarefree L →
    (∀ r ∈ L.primeFactors, n.factorization r = 1 ∧ (r % 24 = 1 ∨ r % 24 = 19) ∧
      r % 5 ≠ 4 ∧ ¬ r ∣ a ∧ 2*u ∣ r-1) →
    2 * (2^a + 1) * (∏ r ∈ L.primeFactors, (r+1)) ∣ n → u ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3.H4 := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ⟨C₃, h₃⟩
  refine ⟨(max C₁ (max C₂ C₃)).factorial, ?_⟩
  intro n hn S hS hc hna hthree ha6 ha23 _ _ nf _ _ _ _ hsimple hS_even _ _
  let a := padicValNat 2 n
  change a % 6 = 5 at ha6
  change 23 ≤ a at ha23
  have ha0 : a ≠ 0 := by omega
  have haodd : Odd a := Nat.odd_iff.mpr (by omega)
  apply bounded_by_factorial (a := a) (by omega)
  intro q hq k hk hmax
  have qp := Nat.prime_of_mem_primeFactors hq
  have qd := Nat.dvd_of_mem_primeFactors hq
  have q2 : q ≠ 2 := by rintro rfl; omega
  have q3 : q ≠ 3 := by rintro rfl; omega
  have qo := qp.eq_two_or_odd'.resolve_left q2
  let u := q ^ (k+1)
  let L := (2^u + 1) / (2^(q^k) + 1)
  have ud : u ∣ a := (qp.pow_dvd_iff_le_factorization ha0).mpr hk.ge
  have qt : q^k ∣ u := by dsimp [u]; rw [pow_succ]; exact dvd_mul_right _ _
  have low := odd_subcomponent (qo.pow (n := k+1)) qt
  have hL : (2^(q^k) + 1) * L = 2^u + 1 := Nat.mul_div_cancel' low
  have Ln : L ∣ n := (show L ∣ 2^u + 1 from hL ▸ dvd_mul_left _ _).trans
    ((odd_subcomponent haodd ud).trans (seed_dvd hn (by change 0 < a; omega)))
  have rp_mem (r : ℕ) (hr : r ∈ L.primeFactors) : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, (Nat.dvd_of_mem_primeFactors hr).trans Ln, hn.2.ne'⟩
  have escapes (r : ℕ) (hr : r ∈ L.primeFactors) (lt : u < r) : ¬ r ∣ a := by
    intro hd
    have rp := Nat.prime_of_mem_primeFactors hr
    have he := rp.factorization_pos_of_dvd ha0 hd
    exact lt.not_ge ((le_self_pow₀ rp.one_lt.le he.ne').trans
      (hmax r (Nat.mem_primeFactors.mpr ⟨rp, hd, ha0⟩)))
  have mod3_ne_zero {p : ℕ} (pp : p.Prime) (p3 : p ≠ 3) : p % 3 ≠ 0 := fun hz =>
    p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero hz)).symm
  by_cases hm : q % 3 = 2
  · have Lmod := (layer_mod_three qo hL).trans hm
    obtain ⟨r, hr, hr3, hodd⟩ := odd_factor_mod_three Lmod
    obtain ⟨r2, _, horder, lt⟩ := prime_in_layer qp qo q3 hL hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have ra := escapes r hr lt
    have ⟨_, r8⟩ := layer_residues rp r2 qo.pow horder
    have r24 : r % 24 = 11 ∨ r % 24 = 17 := by omega
    obtain ⟨rS, hre⟩ := Erdos1052H2R3.mem_S_of_mod3_eq_two hn hS hsimple hS_even rp r2 hr3
      (Nat.dvd_of_mem_primeFactors (rp_mem r hr))
    have hseed : Odd ((2^a+1).factorization r) := layer_multiplicity qp qo q3 hL hr haodd ud ra ▸ hodd
    obtain ⟨p, hp, hpr, hodd_source⟩ := odd_source hn hthree rp r2 hre hseed
    have hclass : r % 24 = 11 → Odd (n.factorization p) ∧ p % 3 = 1 ∧ p % 5 ≠ 4 := by
      intro h11
      obtain ⟨p3, hpe⟩ := Finset.mem_erase.mp hp
      obtain ⟨p2, hpn⟩ := Finset.mem_erase.mp hpe
      have pp := Nat.prime_of_mem_primeFactors hpn
      have eodd := odd_exponent_of_source rp (show r % 4 = 3 by omega)
        (Nat.dvd_of_factorization_pos hodd_source.pos.ne')
      have pmod : p % 3 ≠ 2 := by
        intro hpmod
        obtain ⟨_, he⟩ := Erdos1052H2R3.mem_S_of_mod3_eq_two hn hS hsimple hS_even pp p2 hpmod
          (Nat.dvd_of_mem_primeFactors hpn)
        have := Nat.odd_iff.mp eodd
        omega
      have pm3 := mod3_ne_zero pp p3
      exact ⟨eodd, by omega, residue_five_of_odd_exponent hn nf hpn eodd⟩
    have bound := h₁ n hn hthree nf S hS hc hna ha6 ha23 q k qp hm hk hmax ud r rS r24 ra horder
      (Nat.even_iff.mpr hre) hseed
      ⟨p, hp, hpr, hodd_source, hclass⟩
    exact bound.trans (le_max_left _ _)
  · have hqmod := mod3_ne_zero qp q3
    have q1 : q % 3 = 1 := by omega
    by_cases repeated : ∃ r ∈ L.primeFactors, r ∈ S
    · obtain ⟨r, hr, rS⟩ := repeated
      obtain ⟨r2, _, horder, lt⟩ := prime_in_layer qp qo q3 hL hr
      have rp := Nat.prime_of_mem_primeFactors hr
      have ra := escapes r hr lt
      have ⟨_, r8⟩ := layer_residues rp r2 qo.pow horder
      have hbal := multiplicity_balance hn hthree rp r2
      rw [layer_multiplicity qp qo q3 hL hr haodd ud ra] at hbal
      have bound := h₂ n hn hthree nf S hS hc hna ha6 ha23 q k qp q1 hk hmax ud r rS
        (Nat.dvd_of_mem_primeFactors hr) ra r8 horder hbal
      exact bound.trans ((le_max_left C₂ C₃).trans (le_max_right _ _))
    · have hsm (r : ℕ) (hr : r ∈ L.primeFactors) : n.factorization r = 1 := by
        obtain ⟨r2, _, _, _⟩ := prime_in_layer qp qo q3 hL hr
        have rp := Nat.prime_of_mem_primeFactors hr
        have hp := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (rp_mem r hr))
        by_contra hne
        exact repeated ⟨r, hr, (hS r).mpr ⟨rp, r2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩⟩
      have hlarge : 1 < L := by
        have hlt : q^k < u := by
          dsimp [u]
          rw [pow_succ]
          simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left qp.one_lt (pow_pos qp.pos k)
        have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
        by_contra! h
        have hh := Nat.mul_le_mul_left (2^(q^k)+1) h
        rw [hL, Nat.mul_one] at hh
        omega
      have hgt (r : ℕ) (hr : r ∈ L.primeFactors) : 3 < r := by
        have lt := (prime_in_layer qp qo q3 hL hr).2.2.2
        have hqu : q ≤ u := le_self_pow₀ qp.one_lt.le (Nat.succ_ne_zero k)
        have := qp.two_le
        omega
      obtain ⟨sqfree, hprod⟩ := simple_layer hn hthree Ln (by omega) hsm hgt
      apply (h₃ n hn hthree nf S hS hc hna ha6 ha23 q k qp q1 hk hmax ud hlarge Ln sqfree ?_ hprod).trans
        ((le_max_right C₂ C₃).trans (le_max_right _ _))
      intro r hr
      obtain ⟨r2, _, horder, lt⟩ := prime_in_layer qp qo q3 hL hr
      have rp := Nat.prime_of_mem_primeFactors hr
      obtain ⟨hd, r8⟩ := layer_residues rp r2 qo.pow horder
      have r3 := (hgt r hr).ne'
      have hr3 := mod3_ne_zero rp r3
      have hr3' := hsimple r (rp_mem r hr) r2 (hsm r hr)
      have r24 : r % 24 = 1 ∨ r % 24 = 19 := by omega
      have odd_e : Odd (n.factorization r) := by rw [hsm r hr]; decide
      exact ⟨hsm r hr, r24, residue_five_of_odd_exponent hn nf (rp_mem r hr) odd_e, escapes r hr lt, hd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H4_R1
