import FormalConjectures.OEIS.«196698»
import Mathlib.NumberTheory.LucasPrimality

/-! Exchange the large middle-power, outer-plus cases for an exact
single-prime-factor order certificate, then treat the residual indices. -/

namespace OMA.R_OeisA196698_conjecture_1_R2

private def term (n k : ℕ) (innerPlus outerPlus : Bool) : ℕ :=
  let x := if innerPlus then 3^n + 3^k else 3^n - 3^k
  if outerPlus then x + 1 else x - 1

private def orderCertificate (N k : ℕ) : Prop :=
  ∃ b : ZMod N, b ^ (3^k : ℕ) = 1 ∧ IsUnit (b ^ (3^(k-1) : ℕ) - 1)

private theorem prime_of_orderCertificate {N k : ℕ} (hN : 1 < N) (hk : 0 < k)
    (hsize : N < (3^k)^2) (hc : orderCertificate N k) : N.Prime := by
  by_contra hnp
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ N := Nat.minFac_dvd _
  have hsmall : p^2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨b, hfull, hunit⟩ := hc
  let f := ZMod.castHom pd (ZMod p)
  have hfull' : (f b) ^ (3^k : ℕ) = 1 := by
    simpa only [map_pow, map_one] using congrArg f hfull
  have hunit' : IsUnit ((f b) ^ (3^(k-1) : ℕ) - 1) := by
    simpa only [map_pow, map_sub, map_one] using hunit.map f
  have hnsmall : (f b) ^ (3^(k-1) : ℕ) ≠ 1 := by
    intro h
    rw [h, sub_self] at hunit'
    exact not_isUnit_zero hunit'
  have hb : f b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity)] at hfull'
    exact zero_ne_one hfull'
  have he : k-1+1 = k := by omega
  have ho : orderOf (f b) = 3^k := by
    simpa only [he] using orderOf_eq_prime_pow (p := 3) hnsmall
      (show (f b) ^ (3^(k-1+1) : ℕ) = 1 by rwa [he])
  have hd : 3^k ∣ p-1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hb
  have hle := Nat.le_of_dvd (show 0 < p-1 by have := hp.one_lt; omega) hd
  nlinarith only [hsmall, hsize, Nat.pow_le_pow_left (show 3^k ≤ p by omega) 2]

private theorem orderCertificate_of_prime {N k : ℕ} (hp : N.Prime) (hk : 0 < k)
    (hd : 3^k ∣ N-1) : orderCertificate N k := by
  have : Fact N.Prime := ⟨hp⟩
  obtain ⟨a, ha, hgen⟩ := reverse_lucas_primality N hp
  have hp3 : 3 ∣ N-1 := (dvd_pow_self 3 hk.ne').trans hd
  obtain ⟨m, hm⟩ := hd
  refine ⟨a^m, ?_, ?_⟩
  · rw [← pow_mul, mul_comm m, ← hm]
    exact ha
  have hpow : (3:ℕ)^k = 3 * 3^(k-1) := by
    simpa only [show k-1+1 = k by omega] using pow_succ' (3:ℕ) (k-1)
  have hquo : (N-1)/3 = 3^(k-1)*m := by
    rw [hm, hpow, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < (3:ℕ))]
  apply isUnit_iff_ne_zero.mpr
  apply sub_ne_zero.mpr
  rw [← pow_mul, mul_comm m, ← hquo]
  exact hgen 3 Nat.prime_three hp3

private theorem positive_bounds {n k : ℕ} (hk : k < n) (high : n < 2*k) (s : Bool) :
    1 < term n k s true ∧ term n k s true < (3^k)^2 ∧
    3^k ∣ term n k s true - 1 := by
  have hpos : 0 < (3 : ℕ)^k := by positivity
  have hgap : 3 * (3 : ℕ)^k ≤ 3^n := by
    simpa only [pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show k+1 ≤ n by omega)
  have hub : (3:ℕ)^n * 3 ≤ 3^(2*k) := by
    simpa only [pow_succ] using Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show n+1 ≤ 2*k by omega)
  have hdiv : (3:ℕ)^k ∣ 3^n := pow_dvd_pow 3 hk.le
  have heq : (3:ℕ)^(2*k) = (3^k)^2 := by rw [mul_comm, pow_mul]
  rw [heq] at hub
  cases s <;> simp only [term, Bool.false_eq_true, if_false, if_true, Nat.add_sub_cancel]
  · exact ⟨by omega, by omega, Nat.dvd_sub hdiv dvd_rfl⟩
  · exact ⟨by omega, by omega, Nat.dvd_add hdiv dvd_rfl⟩

private theorem positive_prime_iff {n k : ℕ} (hk : k < n) (high : n < 2*k) (s : Bool) :
    (term n k s true).Prime ↔ orderCertificate (term n k s true) k := by
  obtain ⟨hN, hsize, hd⟩ := positive_bounds hk high s
  have hkpos : 0 < k := by omega
  exact ⟨fun hp => orderCertificate_of_prime hp hkpos hd, prime_of_orderCertificate hN hkpos hsize⟩

private def fast (n : ℕ) : Prop :=
  ∃ (k : ℕ) (s : Bool), k < n ∧ n < 2*k ∧ orderCertificate (term n k s true) k

private def residual (n : ℕ) : Prop :=
  ∃ (k : ℕ) (s : Bool), k < n ∧
    ((term n k s false).Prime ∨ (2*k ≤ n ∧ (term n k s true).Prime))

private theorem counted {n k : ℕ} {innerPlus outerPlus : Bool}
    (hk : k < n) (hp : (term n k innerPlus outerPlus).Prime) : 0 < OeisA196698.a n := by
  unfold OeisA196698.a
  apply Finset.card_pos.mpr
  refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩, hp⟩⟩
  cases innerPlus <;> cases outerPlus <;> simp [term]

/-- For even indices without an order certificate, find a prime with outer minus
or with the middle exponent at most half the leading exponent. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ¬ fast n → residual n

/-- The residual search for odd leading exponents. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Odd n → ¬ fast n → residual n

theorem main : H1 → H2 → type_of% @OeisA196698.conjecture_1 := by
  intro he ho n hn
  by_cases hs : n ≤ 5
  · interval_cases n <;> simp [OeisA196698.a_1, OeisA196698.a_2, OeisA196698.a_3,
      OeisA196698.a_4, OeisA196698.a_5]
  by_cases hf : fast n
  · obtain ⟨k, s, hk, hsize, hc⟩ := hf
    exact counted hk ((positive_prime_iff hk hsize s).2 hc)
  have hr : residual n := by
    rcases Nat.even_or_odd n with h | h
    · exact he n (by omega) h hf
    · exact ho n (by omega) h hf
  obtain ⟨k, s, hk, h | ⟨_, h⟩⟩ := hr
  · exact counted hk h
  · exact counted hk h

end OMA.R_OeisA196698_conjecture_1_R2
