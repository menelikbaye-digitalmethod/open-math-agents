import OMAReductions.R_mo_342353_R1
import Mathlib

-- Credit: @SaveEnergy

namespace OMA.R_mo_342353_R1_H2_R1

private theorem lowDigit (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq (p - 1) k)
    push_cast at he
    rw [Nat.cast_sub (by omega : k ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, ih (by omega)] at he
    have hu : (k : ZMod p) + 1 ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      intro e
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk ((CharP.cast_eq_zero_iff (ZMod p) p (k + 1)).mp e)
    apply mul_right_cancel₀ hu
    rw [he, pow_succ]
    ring

/-- Removing the lowest base-p digit leaves a necessary congruence for the cofactor. -/
theorem prime_dvd_defect (p m : ℕ) (hp : p.Prime) (hop : Odd p) (hom : Odd m)
    (h :
      ((Nat.choose (p * m - 1) ((p * m - 1) / 2) : ℤ) ≡
        (-1 : ℤ) ^ ((p * m - 1) / 2) * 4 ^ (p * m - 1) [ZMOD ((p * m) : ℤ) ^ 3])) :
    p ∣ ((-1 : ℤ) ^ ((m - 1) / 2) * 4 ^ (m - 1) - (Nat.choose (m - 1) ((m - 1) / 2) : ℤ)).natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  obtain ⟨a, ha⟩ := hop
  obtain ⟨b, hb⟩ := hom
  have hpa : a < p := by omega
  have hnum : p * m - 1 = p * (m - 1) + (p - 1) := by
    rw [hb]
    simp [Nat.mul_add]
    omega
  have hhalf : (p * m - 1) / 2 = p * b + a := by
    have he : p * m = 2 * (p * b + a) + 1 := by
      rw [hb]
      calc
        p * (2 * b + 1) = 2 * (p * b) + p := by ring
        _ = 2 * (p * b + a) + 1 := by omega
    omega
  have hm : (m - 1) / 2 = b := by omega
  have hl := (ZMod.natCast_eq_natCast_iff _ _ p).2
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * m - 1) (k := (p * m - 1) / 2))
  rw [hhalf, hnum] at hl
  simp only [Nat.mul_add_mod_self_left, Nat.mul_add_div hp0, Nat.mod_eq_of_lt hpa,
    Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.div_eq_of_lt hpa,
    Nat.div_eq_of_lt (by omega : p - 1 < p), Nat.add_zero, Nat.cast_mul, lowDigit p a hpa] at hl
  have hd : (p : ℤ) ∣ ((p * m : ℕ) : ℤ) ^ 3 :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_right p m)).trans (dvd_pow_self _ (by decide))
  have hz := (ZMod.intCast_eq_intCast_iff _ _ p).2 (h.of_dvd hd)
  push_cast at hz
  rw [hhalf, hnum, hl, pow_add, pow_add, pow_mul, pow_mul,
    ZMod.pow_card, ZMod.pow_card] at hz
  have hfour : (4 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 4 := by
      intro h4
      have h2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      have := hp.two_le
      omega
    exact_mod_cast (show ((4 : ℕ) : ZMod p) ≠ 0 from fun e => hn ((CharP.cast_eq_zero_iff (ZMod p) p 4).mp e))
  rw [ZMod.pow_card_sub_one_eq_one hfour, mul_one] at hz
  have hco : ((m - 1).choose b : ZMod p) = (-1) ^ b * 4 ^ (m - 1) := by
    apply mul_left_cancel₀ (pow_ne_zero a (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)))
    linear_combination hz
  have hzco : (((-1 : ℤ) ^ ((m - 1) / 2) * 4 ^ (m - 1) - ((m - 1).choose ((m - 1) / 2) : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hm, hco, sub_self]
  exact Int.natCast_dvd_natCast.mp ((Int.dvd_natAbs).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzco))

/-- For a fixed nontrivial cofactor the prime-divisor test has finite support. -/
theorem defect_pos (m : ℕ) (hm : 1 < m) : 0 <
    ((-1 : ℤ) ^ ((m - 1) / 2) * 4 ^ (m - 1) -
      (Nat.choose (m - 1) ((m - 1) / 2) : ℤ)).natAbs := by
  have hlt : (m - 1).choose ((m - 1) / 2) < 4 ^ (m - 1) :=
    (Nat.choose_lt_two_pow _ _ (by omega)).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  have hz : ((m - 1).choose ((m - 1) / 2) : ℤ) < 4 ^ (m - 1) := by exact_mod_cast hlt
  have hnonneg : (0 : ℤ) ≤ ((m - 1).choose ((m - 1) / 2) : ℤ) := by positivity
  rw [Int.natAbs_pos]
  rcases neg_one_pow_eq_or ℤ ((m - 1) / 2) with h | h <;> rw [h] <;> linarith

private theorem morley_iff (n : ℕ) :
    ((Nat.choose (n - 1) ((n - 1) / 2) : ℤ) ≡ (-1 : ℤ) ^ ((n - 1) / 2) * 4 ^ (n - 1) [ZMOD (n : ℤ) ^ 3]) ↔
      n ^ 3 ∣ ((-1 : ℤ) ^ ((n - 1) / 2) * 4 ^ (n - 1) - (Nat.choose (n - 1) ((n - 1) / 2) : ℤ)).natAbs := by
  rw [Int.modEq_iff_dvd, ← Int.natCast_dvd_natCast, Nat.cast_pow, Int.dvd_natAbs]

private lemma fastDefect_eq (m : ℕ) :
    ((-1 : ℤ) ^ ((m - 1) / 2) * 4 ^ (m - 1) - (Nat.fast_choose (m - 1) ((m - 1) / 2) : ℤ)).natAbs =
      ((-1 : ℤ) ^ ((m - 1) / 2) * 4 ^ (m - 1) - (Nat.choose (m - 1) ((m - 1) / 2) : ℤ)).natAbs := by
  rw [Nat.choose_eq_fast_choose]

/-- A Lucas primality certificate avoids trial division at the largest
factor arising from a cofactor at most 31. -/
private theorem largeFactorPrime : Nat.Prime 1540754119 := by
  have hpow (k : ℕ) : (3 : ZMod 1540754119) ^ k = npowBinRecAuto k (3 : ZMod 1540754119) := by
    change npowRecAuto k (3 : ZMod 1540754119) = _
    rw [npowRec_eq_npowBinRec]
  apply lucas_primality 1540754119 (3 : ZMod 1540754119) (by
    rw [hpow]
    decide +kernel)
  intro q hq hdiv
  have hmem := (Nat.mem_primeFactorsList_iff_dvd (by decide : 1540754119 - 1 ≠ 0) hq).2 hdiv
  have htest : ∀ q ∈ (1540754119 - 1).primeFactorsList,
      npowBinRecAuto ((1540754119 - 1) / q) (3 : ZMod 1540754119) ≠ 1 := by decide +kernel
  rw [hpow]
  exact htest q hmem

set_option maxRecDepth 8192 in
private theorem factors27 (p : ℕ) (hp : p.Prime)
    (hd : p ∣ 4503599637771096) : p ∈ [2, 3, 40597, 1540754119] := by
  have hprod : 4503599637771096 = 2 ^ 3 * 3 ^ 2 * 40597 * 1540754119 := by decide
  rw [hprod, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at hd
  have heq {q : ℕ} (hq : q.Prime) (hdq : p ∣ q) : p = q :=
    ((Nat.dvd_prime hq).1 hdq).resolve_left hp.ne_one
  rcases hd with ((h | h) | h) | h
  · simp [heq Nat.prime_two (hp.dvd_of_dvd_pow h)]
  · simp [heq Nat.prime_three (hp.dvd_of_dvd_pow h)]
  · simp [heq (by norm_num1 : Nat.Prime 40597) h]
  · simp [heq largeFactorPrime h]

/-- The factor list makes the check finite for each cofactor. For large
products the certificate supplies a failed base-r digit instead of expanding
the binomial coefficient at the product. -/
private theorem smallCertificate :
    let d (k : ℕ) := ((-1 : ℤ) ^ ((k - 1) / 2) * 4 ^ (k - 1) -
      (Nat.fast_choose (k - 1) ((k - 1) / 2) : ℤ)).natAbs
    ∀ m : Fin 32, 1 < m.val → Odd m.val →
      ∀ p ∈ (if m.val = 27 then [2, 3, 40597, 1540754119] else (d m.val).primeFactorsList), Odd p →
        (∃ r ∈ m.val.primeFactorsList, ∃ i ∈ List.range 12,
          ((p * m.val - 1) / 2) / r ^ i % r > (p * m.val - 1) / r ^ i % r) ∨
        (p * m.val ≤ 1100 ∧ ¬ (p * m.val) ^ 3 ∣ d (p * m.val)) := by
  decide +kernel

theorem large_cofactor (p m : ℕ) (hp : p.Prime) (hop : Odd p) (hom : Odd m)
    (hm : 1 < m) (dig : (∀ r : ℕ, r.Prime → r ∣ p * m → ∀ i : ℕ,
    ((p * m - 1) / 2) / r ^ i % r ≤ (p * m - 1) / r ^ i % r)) (h :
      ((Nat.choose (p * m - 1) ((p * m - 1) / 2) : ℤ) ≡
        (-1 : ℤ) ^ ((p * m - 1) / 2) * 4 ^ (p * m - 1) [ZMOD ((p * m) : ℤ) ^ 3])) : 31 < m := by
  by_contra! hsmall
  have hc := smallCertificate ⟨m, by omega⟩ hm hom
  have hnz := (defect_pos m hm).ne'
  rw [← fastDefect_eq] at hnz
  have hd := prime_dvd_defect p m hp hop hom h
  rw [← fastDefect_eq] at hd
  have hmem := (Nat.mem_primeFactorsList_iff_dvd hnz hp).mpr hd
  have hs := hc p
  dsimp only [Fin.val_mk] at hs
  specialize hs (by
    split
    · rename_i he
      subst m
      have h27 : ((-1 : ℤ) ^ ((27 - 1) / 2) * 4 ^ (27 - 1) -
          (Nat.fast_choose (27 - 1) ((27 - 1) / 2) : ℤ)).natAbs = 4503599637771096 := by
        decide +kernel
      exact factors27 p hp (h27 ▸ hd)
    · exact hmem) hop
  rcases hs with ⟨r, hr, i, _, hlt⟩ | ⟨_, hfail⟩
  · have hrp := Nat.prime_of_mem_primeFactorsList hr
    have hrd := Nat.dvd_of_mem_primeFactorsList hr
    exact (not_lt_of_ge (dig r hrp (hrd.trans (dvd_mul_left m p)) i)) hlt
  · have hdiv := (morley_iff (p * m)).1 h
    rw [Nat.choose_eq_fast_choose] at hdiv
    exact hfail hdiv

/-- Ordered semiprimes. Each prime is selected from the divisors of the
other prime's defect. A square requires a sixth-power test at its prime. -/
def H1 : Prop :=
  let defect (k : ℕ) := ((-1 : ℤ) ^ ((k - 1) / 2) * 4 ^ (k - 1) -
    (Nat.choose (k - 1) ((k - 1) / 2) : ℤ)).natAbs
  ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → 31 < p → p ≤ q →
  p ∣ defect q → q ∣ defect p → (∀ r : ℕ, r.Prime → r ∣ p * q → ∀ i : ℕ,
    ((p * q - 1) / 2) / r ^ i % r ≤ (p * q - 1) / r ^ i % r) →
  (¬ p ^ (if p = q then 6 else 3) ∣ defect (p * q)) ∨ ¬ q ^ 3 ∣ defect (p * q)

/-- Products with a composite cofactor. All prime divisors must pass the
cofactor sieve. One failed test at a prime power suffices for rejection. -/
def H2 : Prop :=
  let defect (k : ℕ) := ((-1 : ℤ) ^ ((k - 1) / 2) * 4 ^ (k - 1) -
    (Nat.choose (k - 1) ((k - 1) / 2) : ℤ)).natAbs
  ∀ p m : ℕ, p.Prime → Odd (p * m) → 31 < m → ¬ m.Prime →
  (∀ r t : ℕ, r.Prime → p * m = r * t → 31 < t ∧ r ∣ defect t) → (∀ r : ℕ, r.Prime → r ∣ p * m → ∀ i : ℕ,
    ((p * m - 1) / 2) / r ^ i % r ≤ (p * m - 1) / r ^ i % r) →
  ∃ r e : ℕ, r.Prime ∧ r ^ e ∣ p * m ∧ ¬ (r ^ e) ^ 3 ∣ defect (p * m)

theorem main : H1 → H2 → OMA.R_mo_342353_R1.H2 := by
  intro hsemi hmulti n hn ho dig h
  by_contra hcomp
  let defect (k : ℕ) := ((-1 : ℤ) ^ ((k - 1) / 2) * 4 ^ (k - 1) -
    (Nat.choose (k - 1) ((k - 1) / 2) : ℤ)).natAbs
  have screen (r t : ℕ) (hr : r.Prime) (he : n = r * t) : 31 < t ∧ r ∣ defect t := by
    subst n
    obtain ⟨hor, hot⟩ := Nat.odd_mul.mp ho
    have ht : 1 < t := by
      by_contra! hle
      interval_cases t <;> simp_all
    exact ⟨large_cofactor r t hr hor hot ht dig h, prime_dvd_defect r t hr hor hot h⟩
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, he⟩ := Nat.minFac_dvd n
  change n = p * m at he
  have hpm : Odd (p * m) := he ▸ ho
  obtain ⟨hop, hom⟩ := Nat.odd_mul.mp hpm
  have hd : (∀ r : ℕ, r.Prime → r ∣ p * m → ∀ i : ℕ,
    ((p * m - 1) / 2) / r ^ i % r ≤ (p * m - 1) / r ^ i % r) := he ▸ dig
  have hn3 : (p * m) ^ 3 ∣ defect (p * m) := he ▸ (morley_iff n).1 h
  have hm := screen p m hp he
  by_cases hmp : m.Prime
  · have hs := screen m p hmp (he.trans (Nat.mul_comm _ _))
    have hp_le_m : p ≤ m := Nat.minFac_le_of_dvd hmp.two_le (he ▸ dvd_mul_left m p)
    rcases hsemi p m hp hmp hop hom hs.1 hp_le_m hm.2 hs.2 hd with hpbad | hmbad
    · apply hpbad
      apply Dvd.dvd.trans _ hn3
      by_cases eq : p = m
      · rw [← eq, if_pos rfl, ← sq, ← pow_mul]
      · rw [if_neg eq]
        exact pow_dvd_pow_of_dvd (dvd_mul_right p m) _
    · exact hmbad ((pow_dvd_pow_of_dvd (dvd_mul_left m p) 3).trans hn3)
  · obtain ⟨r, e, _, hre, hfail⟩ := hmulti p m hp hpm hm.1 hmp
      (fun r t hr hrt => screen r t hr (he.trans hrt)) hd
    exact hfail ((pow_dvd_pow_of_dvd hre 3).trans hn3)

end OMA.R_mo_342353_R1_H2_R1
