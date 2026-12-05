import OMAStatements.S_oeis_a103794

/-!
# Prime values via small roots modulo split primes

Credit: @csjune

For a prime exponent `p`, put `F(b) = (b+1)^p - b^p`. Each prime divisor of
`F(b)` is 1 modulo `p`, by the multiplicative order of `(b+1)/b` in its
residue field. If `q` is such a prime and `(b+1)^(p-1) ≤ q`, the cofactor is
at most `p`, hence is 1. Conversely, a prime value itself satisfies the bound.

The finite-field step counts all roots at a prime. The distribution step asks
for a prime where fewer than that many roots have large representatives.
-/

namespace OMA.R_oeis_a103794_R2

open Finset OMA.S_oeis_a103794

theorem ratio_pow {K : Type*} [Field K] {x : K} {p : ℕ} (hx : x ≠ 0) :
    (x+1)^p = x^p ↔ (1+x⁻¹)^p = 1 := by
  have hr : (x+1)/x = 1+x⁻¹ := by field_simp
  rw [← hr, div_pow, div_eq_one_iff_eq (pow_ne_zero p hx)]

theorem root_to_primitive {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) {x : K}
    (hx : (x+1)^p = x^p) : IsPrimitiveRoot (1+x⁻¹) p := by
  have hx0 : x ≠ 0 := by rintro rfl; simp [hp.ne_zero] at hx
  have hr := (ratio_pow hx0).1 hx
  have hne : 1+x⁻¹ ≠ 1 := by simpa using inv_ne_zero hx0
  let : Fact p.Prime := ⟨hp⟩
  rw [← orderOf_eq_prime hr hne]
  exact IsPrimitiveRoot.orderOf _

theorem divides_iff_root {p q b : ℕ} :
    q ∣ (b+1)^p-b^p ↔ ((b : ZMod q)+1)^p = (b : ZMod q)^p := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.pow_le_pow_left (by omega) _),
    sub_eq_zero, Nat.cast_pow, Nat.cast_pow, Nat.cast_add_one]

theorem divisor_congruence {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ (b+1)^p - b^p) : p ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h0 := divides_iff_root.mp hd
  have hr := root_to_primitive hp h0
  have hn : (1+(b : ZMod q)⁻¹) ≠ 0 := by
    intro hz
    have ht := hr.pow_eq_one
    simp [hz, hp.ne_zero] at ht
  exact hr.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one hn

/-- The outside terms in the geometric factorization bound each summand. -/
theorem gap_bounds (b e : ℕ) : (b+1)^e ≤ (b+1)^(e+1)-b^(e+1) ∧
    (b+1)^(e+1)-b^(e+1) ≤ (e+1)*(b+1)^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hle : b^(e+1) ≤ (b+1)^(e+1) := Nat.pow_le_pow_left (by omega) _
    have heq : (b+1)^(e+1+1) =
        ((b+1)^(e+1) + b*((b+1)^(e+1)-b^(e+1))) + b^(e+1+1) := by
      rw [pow_succ (b+1) (e+1), pow_succ b (e+1)]
      nlinarith [congrArg (fun z => b*z) (Nat.sub_add_cancel hle)]
    change (b+1)^(e+1) ≤ (b+1)^(e+1+1)-b^(e+1+1) ∧ _
    rw [heq, Nat.add_sub_cancel]
    refine ⟨by omega, ?_⟩
    calc
      _ ≤ (b+1)^(e+1) + (b+1)*((e+1)*(b+1)^e) :=
        Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_succ b) ih.2) _
      _ = (e+1+1)*(b+1)^(e+1) := by rw [pow_succ (b+1) e]; ring

/-- Existence of a prime value is equivalent to a split prime with a small root. -/
theorem prime_value_iff_small_root {p : ℕ} (hp : p.Prime) :
    (∃ b : ℕ, 0 < b ∧ Nat.Prime ((b+1)^p-b^p)) ↔
    ∃ q b : ℕ, q.Prime ∧ 0 < b ∧ (b+1)^(p-1) ≤ q ∧
      ((b : ZMod q)+1)^p = (b : ZMod q)^p := by
  have hbounds (b : ℕ) := gap_bounds b (p-1)
  simp only [Nat.sub_add_cancel hp.pos] at hbounds
  constructor
  · rintro ⟨b, hb, hprime⟩
    exact ⟨_, b, hprime, hb, (hbounds b).1, divides_iff_root.mp (dvd_refl _)⟩
  · rintro ⟨q, b, hq, hb, hsmall, hroot⟩
    obtain ⟨k, hk⟩ := divides_iff_root.mpr hroot
    have hupper := (hbounds b).2.trans (Nat.mul_le_mul_left p hsmall)
    rw [hk, Nat.mul_comm p q] at hupper
    have hkp : k ≤ p := by
      by_contra! hpk
      exact (Nat.mul_lt_mul_of_pos_left hpk hq.pos).not_ge hupper
    have hkpos : 0 < k := by
      have h := (Nat.pow_pos (Nat.succ_pos b) : 0 < (b+1)^(p-1)).trans_le (hbounds b).1
      rw [hk] at h
      exact Nat.pos_of_mul_pos_left h
    have hkone : k = 1 := by
      by_contra hne
      obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hne
      have hd : r ∣ (b+1)^p-b^p := hk ▸ hrk.trans (dvd_mul_left k q)
      have hd' := divisor_congruence hp hr hd
      have hpr := Nat.le_of_dvd (show 0 < r-1 by have := hr.one_lt; omega) hd'
      have hrle := Nat.le_of_dvd hkpos hrk
      omega
    exact ⟨b, hb, by simpa [hk, hkone] using hq⟩

/-- Count all forbidden residue classes for a fixed prime modulus. -/
def H1 : Prop := ∀ (p q : ℕ), p.Prime → ∀ [Fact q.Prime],
  (Finset.univ.filter (fun x : ZMod q => (x+1)^p = x^p)).card =
    if p ∣ q-1 then p-1 else 0

/-- Find a split prime where the large representatives do not account for all
`p-1` roots. The initial value `2^p-1` already settles the Mersenne prime case. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ¬ Nat.Prime (2^p-1) →
  ∃ q : ℕ, ∃ hq : q.Prime, let _ : Fact q.Prime := ⟨hq⟩
    p ∣ q-1 ∧ (Finset.univ.filter (fun x : ZMod q =>
      (x+1)^p = x^p ∧ q < (x.val+1)^(p-1))).card < p-1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103794.main := by
  intro hlocal hglobal n _
  let p := nthPrime n
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  by_cases hmer : Nat.Prime (2^p-1)
  · exact ⟨2, by decide, by simpa [p] using hmer⟩
  obtain ⟨q, hq, hd, hlarge⟩ := hglobal p hp hmer
  let : Fact q.Prime := ⟨hq⟩
  have htotal := hlocal p q hp
  rw [if_pos hd] at htotal
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hlarge.trans_eq htotal.symm)
  have hroot := (Finset.mem_filter.mp hx).2
  have hsmall : (x.val+1)^(p-1) ≤ q := by
    by_contra! h
    exact hx' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot, h⟩)
  have hx0 : 0 < x.val := by
    by_contra! h
    have he : x = 0 := x.val_eq_zero.mp (by omega)
    simp [he, hp.ne_zero] at hroot
  obtain ⟨b, hb, hprime⟩ := (prime_value_iff_small_root hp).2
    ⟨q, x.val, hq, hx0, hsmall, by simpa only [ZMod.natCast_zmod_val] using hroot⟩
  exact ⟨b+1, by omega, by simpa [p] using hprime⟩

end OMA.R_oeis_a103794_R2
