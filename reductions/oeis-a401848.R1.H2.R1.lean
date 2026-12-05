import OMAReductions.R_oeis_a401848_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

/-! # Prime-power outputs require an even base and a power-of-two exponent -/

namespace OMA.R_oeis_a401848_R1_H2_R1

private theorem product_lt_pow_add_one {x a : ℕ} (hx : 3 ≤ x) (ha : 3 ≤ a) :
    (x+1)*a < x^a+1 := by
  induction a,ha using Nat.le_induction with
  | base => nlinarith [Nat.mul_le_mul_left x hx]
  | succ a ha ih =>
    have hxa : x+1 ≤ x^a :=
      (by nlinarith : x+1 ≤ x^2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_succ, Nat.mul_succ]
    have hmul := Nat.mul_le_mul_left (x^a) (show 2 ≤ x by omega)
    omega

private theorem two_val_odd_pow_add_one {x a : ℕ} (hx : 2 ∣ x+1)
    (hxn : ¬ 2 ∣ x) (ha : Odd a) :
    padicValNat 2 (x^a+1) = padicValNat 2 (x+1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hxy : (2 : ℤ) ∣ (x : ℤ) - (-1) := by
    rw [sub_neg_eq_add]
    exact_mod_cast hx
  have hxno : ¬ (2 : ℤ) ∣ (x : ℤ) := by exact_mod_cast hxn
  have hano : ¬ (2 : ℤ) ∣ (a : ℤ) := by
    have han : ¬ 2 ∣ a := by
      rcases ha with ⟨q,hq⟩
      omega
    exact_mod_cast han
  have he := emultiplicity_pow_sub_pow_of_prime
    (Nat.prime_iff_prime_int.mp Nat.prime_two) hxy hxno hano
  rw [ha.neg_pow, one_pow, sub_neg_eq_add, sub_neg_eq_add] at he
  have he' : emultiplicity (2 : ℤ) ((x^a+1 : ℕ) : ℤ) =
      emultiplicity (2 : ℤ) ((x+1 : ℕ) : ℤ) := by exact_mod_cast he
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
    Int.natCast_emultiplicity, Int.natCast_emultiplicity,
    ← padicValNat_eq_emultiplicity (by omega : x^a+1 ≠ 0),
    ← padicValNat_eq_emultiplicity (by omega : x+1 ≠ 0)] at he'
  exact_mod_cast he'

/-- Beyond the exceptional small base, an odd exponent above one excludes prime powers. -/
private theorem odd_power_add_one_not_prime_power {x a : ℕ}
    (hx : 3 ≤ x) (ha : 3 ≤ a) (haOdd : Odd a) : ¬ IsPrimePow (x^a+1) := by
  intro h
  obtain ⟨p,k,hp,_,hk⟩ := (isPrimePow_nat_iff _).mp h
  let : Fact p.Prime := ⟨hp⟩
  have hd : x+1 ∣ p^k := by
    rw [hk]
    simpa only [one_pow] using (haOdd.nat_add_dvd_pow_add_pow (x:=x) (y:=1))
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hi0 : 0 < i := by cases i <;> simp_all
  have hpx : p ∣ x+1 := hi ▸ dvd_pow_self p hi0.ne'
  have hpn : ¬ p ∣ x := by
    intro hn
    have h1 : p ∣ 1 := by simpa using Nat.dvd_sub hpx hn
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have hval : k = i + padicValNat p a := by
    rcases hp.eq_two_or_odd with htwo | hodd
    · subst p
      have h2 := two_val_odd_pow_add_one hpx hpn haOdd
      have han : ¬ 2 ∣ a := by rcases haOdd with ⟨q,hq⟩; omega
      rw [padicValNat.eq_zero_of_not_dvd han, add_zero, ← hk, hi,
        padicValNat.prime_pow, padicValNat.prime_pow] at *
      exact h2
    · have he := padicValNat.pow_add_pow (p := p) (Nat.odd_iff.mpr hodd) hpx hpn haOdd
      simpa only [one_pow, ← hk, hi, padicValNat.prime_pow] using he
  have hle : p^(padicValNat p a) ≤ a := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hcontr : x^a+1 ≤ (x+1)*a := by
    rw [← hk, hval, pow_add, hi]
    exact Nat.mul_le_mul_left _ hle
  exact (product_lt_pow_add_one hx ha).not_ge hcontr


/-- If an exponent has an odd factor larger than one, the jump cannot be a prime power. -/
private theorem not_prime_power_of_exponent_not_two_power {x a : ℕ} (hx : 3 ≤ x)
    (ha : 3 ≤ a) (hn : ¬ ∃ j : ℕ, a=2^j) : ¬ IsPrimePow (x^a+1) := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a ≠ 0)
  have hm3 : 3 ≤ m := by
    by_contra! he
    have hm1 : m=1 := by rcases hm with ⟨j,hj⟩; omega
    exact hn ⟨k, by rw [hm1,mul_one]⟩
  rw [pow_mul]
  have hx3 : 3 ≤ x^(2^k) := by
    have h := Nat.pow_le_pow_right (by omega : 0 < x) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (by decide : (2:ℕ) ≠ 0)))
    simpa only [pow_one] using hx.trans (by simpa only [pow_one] using h)
  exact odd_power_add_one_not_prime_power hx3 hm3 hm

/-- An odd base never jumps to a prime power above exponent two. -/
private theorem not_prime_power_of_odd_base {x a : ℕ} (hx : 3 ≤ x) (ho : Odd x)
    (ha : 3 ≤ a) : ¬ IsPrimePow (x^a+1) := by
  rcases Nat.even_or_odd a with he | he
  · intro hp
    obtain ⟨p,k,hp,hk,h⟩ := (isPrimePow_nat_iff _).mp hp
    have hx2 : x^2 ≡ 1 [MOD 4] := by
      have hxodd : x % 4 = 1 ∨ x % 4 = 3 := by rcases ho with ⟨j,hj⟩; omega
      change x^2 % 4 = 1 % 4
      rw [pow_two, Nat.mul_mod]
      rcases hxodd with h1 | h1 <;> rw [h1]
    obtain ⟨j,hj⟩ := he
    have hax : x^a ≡ 1 [MOD 4] := by
      rw [show a=2*j by omega,pow_mul]
      simpa using hx2.pow j
    have hz : p^k ≡ 2 [MOD 4] := by rw [h]; exact hax.add_right 1
    have ht : 2 ∣ p^k := by
      have h := hz.of_dvd (by decide : 2 ∣ 4)
      exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl 2)))
    have heq : p=2 := ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow ht)).resolve_left (by decide) |>.symm
    subst p
    have hk1 : k=1 := by
      by_contra! hne
      have h4 : 4 ∣ 2^k := by
        change 2^2 ∣ 2^k
        exact pow_dvd_pow 2 (show 2 ≤ k by omega)
      change 2^k % 4 = 2 % 4 at hz
      rw [Nat.mod_eq_zero_of_dvd h4] at hz
      omega
    have hpos : 0 < x^a := by positivity
    have hle : x ≤ x^a := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 1≤a)
    simp [hk1] at h
    omega
  · exact odd_power_add_one_not_prime_power hx ha he


/-- Every prime divisor of a power-of-two jump at an even base is one modulo
twice the exponent. -/
private theorem prime_divisor_power_two_jump_odd {x p j : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hd : p ∣ x^(2^j)+1) : 2^(j+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  let y : ZMod p := (x : ZMod p)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have he : y^(2^j) = -1 := eq_neg_of_add_eq_zero_left hz
  have hnot : y^(2^j) ≠ 1 := by rw [he]; exact ZMod.neg_one_ne_one
  have hnon : y ≠ 0 := by
    intro hy
    rw [hy,zero_pow (pow_ne_zero _ (by decide))] at he
    exact neg_ne_zero.mpr one_ne_zero he.symm
  have hunit : y^(2^(j+1)) = 1 := by
    rw [pow_succ,pow_mul,he]
    norm_num
  obtain ⟨k,hk,hkpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one hunit)
  have hkeq : k=j+1 := by
    by_contra! hh
    have hle : k≤j := by omega
    have hdvd : orderOf y ∣ 2^j := hkpow ▸ pow_dvd_pow 2 hle
    exact hnot (orderOf_dvd_iff_pow_eq_one.1 hdvd)
  rw [hkeq] at hkpow
  exact hkpow ▸ ZMod.orderOf_dvd_card_sub_one hnon


private theorem prime_divisor_power_two_jump {x p j : ℕ} (hx : Even x) (hp : p.Prime)
    (hd : p ∣ x^(2^j)+1) : 2^(j+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by
    have hne : p ≠ 2 := by
      intro h
      subst p
      have he : 2 ∣ x := even_iff_two_dvd.mp hx
      have hpow : 2 ∣ x^(2^j) := he.trans (dvd_pow_self x (pow_ne_zero _ (by decide)))
      have h1 : 2 ∣ 1 := by simpa using Nat.dvd_sub hd hpow
      exact (by decide : ¬ (2 : ℕ) ∣ 1) h1
    have := hp.two_le
    omega
  exact prime_divisor_power_two_jump_odd hp hp2 hd

/-- Any power of two dividing the exponent gives a congruence on every odd
prime divisor of the jump, even when the exponent is not itself a power of two. -/
theorem odd_prime_divisor_jump_congruence {x a p j : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (ha : 2^j ∣ a) (hd : p ∣ x^a+1) :
    2^(j+1) ∣ p-1 := by
  obtain ⟨m,rfl⟩ := ha
  rw [mul_comm (2^j) m,pow_mul] at hd
  exact prime_divisor_power_two_jump_odd hp (by have := hp.two_le; omega) hd


open OMA.S_oeis_a401848

/-- If the current exponent is positive, the next two orbit entries are
congruent to one and two modulo the starting entry, respectively. -/
theorem first_two_jump_residues {x : ℕ} (hx : 2 ≤ x.primeFactors.card) :
    f x ≡ 1 [MOD x] ∧ f (f x) ≡ 2 [MOD x] := by
  have hpos : x.primeFactors.card-1 ≠ 0 := by omega
  have hzero : x^(x.primeFactors.card-1) ≡ 0 [MOD x] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ hpos)
  have hone : f x ≡ 1 [MOD x] := by simpa [f] using hzero.add_right 1
  refine ⟨hone,?_⟩
  have h := (hone.pow ((f x).primeFactors.card-1)).add_right 1
  simpa [f, one_pow] using h

theorem gcd_after_two_jumps {x : ℕ} (hx : 2 ≤ x.primeFactors.card) :
    Nat.gcd x (f (f x)) = Nat.gcd x 2 := by
  have h := (first_two_jump_residues hx).2
  change f (f x) % x = 2 % x at h
  rw [Nat.gcd_rec, h, ← Nat.gcd_rec]


/-- The jump has an even base and a power-of-two exponent. -/
private def exceptional (x : ℕ) : Prop :=
  Even x ∧ ∃ j : ℕ, x.primeFactors.card-1=2^j

/-- The exceptional initial states, for which a prime-power jump is possible. -/
def H1 : Prop := ∀ x j : ℕ, 4 ≤ x.primeFactors.card → Even x →
  x.primeFactors.card-1=2^j → 2 ≤ (f x).primeFactors.card →
  (∀ p ∈ (f x).primeFactors, 2^(j+1) ∣ p-1) →
  ∃ m : ℕ, f^[m] (f x) = 2

/-- All other initial states are tested after the jump, whose output has at least two
distinct prime factors. -/
def H2 : Prop := ∀ x : ℕ, 4 ≤ x.primeFactors.card → ¬ exceptional x →
  2 ≤ (f x).primeFactors.card →
  (∀ j : ℕ, 2^j ∣ x.primeFactors.card-1 →
    ∀ p ∈ (f x).primeFactors, p ≠ 2 → 2^(j+1) ∣ p-1) →
  ∃ m : ℕ, f^[m] (f x) = 2

theorem main : H1 → H2 → OMA.R_oeis_a401848_R1.H2 := by
  intro hspecial hrest x hx
  by_cases h : exceptional x
  · obtain ⟨he,j,hj⟩ := h
    apply OMA.R_oeis_a401848_R1.reach_of_reach_f
    by_cases hsmall : (f x).primeFactors.card ≤ 1
    · exact OMA.R_oeis_a401848_R1.reach_of_card_le_one (f x) hsmall
    · refine hspecial x j hx he hj (by omega) ?_
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hdiv := Nat.dvd_of_mem_primeFactors hp
      change p ∣ x^(x.primeFactors.card-1)+1 at hdiv
      rw [hj] at hdiv
      exact prime_divisor_power_two_jump he hp' hdiv
  have hx3 : 3 ≤ x := by
    by_contra! ht
    interval_cases x <;> simp_all [Nat.prime_two.primeFactors]
  have he3 : 3 ≤ x.primeFactors.card-1 := by omega
  have hpr : ¬ IsPrimePow (f x) := by
    rcases Nat.even_or_odd x with he | ho
    · exact not_prime_power_of_exponent_not_two_power hx3 he3 (fun hj => h ⟨he,hj⟩)
    · exact not_prime_power_of_odd_base hx3 ho he3
  have hf : 2 ≤ f x := by
    have hpos : 0 < x^(x.primeFactors.card-1) := pow_pos (by omega) _
    unfold f
    omega
  have hcount := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hf).mp hpr
  apply OMA.R_oeis_a401848_R1.reach_of_reach_f
  refine hrest x hx h (Finset.one_lt_card_iff_nontrivial.mpr hcount) ?_
  intro j hj p hp hp2
  exact odd_prime_divisor_jump_congruence (Nat.prime_of_mem_primeFactors hp) hp2 hj
    (Nat.dvd_of_mem_primeFactors hp)

end OMA.R_oeis_a401848_R1_H2_R1

