import OMAStatements.S_oeis_a063869
import Mathlib

/-! Proof. If `σ(x) = 3^n`, then for every prime power `p^k ∥ x` (`k ≥ 1`), `σ(p^k) = 1 + p + ⋯ + p^k`
divides `3^n`, so it is a power `3^m`.
* `p = 2`: `σ(2^k) = 2^(k+1) - 1 ≡ 7 (mod 8)` for `k ≥ 2`, while `3^m ≡ 1, 3 (mod 8)`; so `k = 1`.
* `p` odd: `σ(p^k) ≡ k + 1 (mod 2)` is odd, so `k` is even.
  * `p = 3`, or `p ≡ 2 (mod 3)`: then `σ(p^k) ≡ 1 (mod 3)` but `σ(p^k) > 1`, impossible.
  * `p ≡ 1 (mod 3)`: by lifting the exponent, `v₃(p^(k+1) - 1) = v₃(p - 1) + v₃(k + 1)`, so
    `m = v₃(σ(p^k)) = v₃(k + 1)` and `3^m ≤ k + 1 < σ(p^k)`, impossible.
Hence `x ∣ 2`, so `σ(x) ∈ {1, 3}`, contradicting `3^n ≥ 9`. -/

namespace OMA.P063869

open ArithmeticFunction Finset

lemma geom (r : ℕ) : ∀ n, r * (∑ i ∈ range n, (r + 1) ^ i) + 1 = (r + 1) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    nlinarith [ih]

lemma geom' (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ range n, p ^ i) + 1 = p ^ n := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  simpa using geom r n

lemma sum_parity (p : ℕ) (hp : p % 2 = 1) : ∀ n, (∑ i ∈ range n, p ^ i) % 2 = n % 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

lemma three_pow_mod8 : ∀ m : ℕ, 3 ^ m % 8 = 1 ∨ 3 ^ m % 8 = 3 := by
  intro m
  induction m with
  | zero => left; rfl
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

lemma sum_ge (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (hk : 1 ≤ k) : k + 2 ≤ ∑ i ∈ range (k + 1), p ^ i := by
  rw [sum_range_succ]
  have h1 : k ≤ ∑ i ∈ range k, p ^ i := by
    have := Finset.card_nsmul_le_sum (range k) (fun i => p ^ i) 1
      (fun i _ => Nat.one_le_pow _ _ (by omega))
    simpa using this
  have h2 : 2 ≤ p ^ k :=
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

lemma key (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm : sigma 1 (p ^ k) = 3 ^ m) : p = 2 ∧ k = 1 := by
  rw [sigma_one_apply_prime_pow hp] at hm
  set S := ∑ i ∈ range (k + 1), p ^ i with hS
  have hgeo := geom' p hp.one_lt.le (k + 1)
  rw [← hS] at hgeo
  have hSge := sum_ge p hp.two_le k hk
  rw [← hS] at hSge
  rcases hp.eq_two_or_odd with rfl | hodd
  · refine ⟨rfl, ?_⟩
    by_contra hk1
    have hk2 : 2 ≤ k := by omega
    have h8 : 2 ^ (k + 1) % 8 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, k + 1 = j + 3 := ⟨k - 2, by omega⟩
      rw [hj, pow_add]
      norm_num [Nat.mul_mod_left]
    have hS8 : S % 8 = 7 := by
      simp only [show (2 : ℕ) - 1 = 1 by rfl, one_mul] at hgeo
      omega
    rw [hm] at hS8
    rcases three_pow_mod8 m with h | h <;> omega
  · exfalso
    have hpar := sum_parity p hodd (k + 1)
    rw [← hS, hm] at hpar
    have h3odd : 3 ^ m % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hkeven : k % 2 = 0 := by omega
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hm
      omega
    have h3S : S % 3 = 0 := by
      rw [hm]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ]
      simp
    have hp3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hp3 with h0 | h1 | h2
    · -- p = 3
      have hp3 : p = 3 := by
        have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
          (by norm_num)
        omega
      subst hp3
      have : 3 ^ (k + 1) % 3 = 0 := by rw [pow_succ]; simp
      omega
    · -- p ≡ 1 (mod 3): lifting the exponent
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hlte := padicValNat.pow_sub_pow (p := 3) (by decide) (x := p) (y := 1)
        hp.one_lt (by omega) (by omega) (n := k + 1) (by omega)
      rw [one_pow] at hlte
      have hprod : p ^ (k + 1) - 1 = (p - 1) * S := by omega
      have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
      have hS0 : S ≠ 0 := by omega
      rw [hprod, padicValNat.mul hp1 hS0, hm, padicValNat.prime_pow] at hlte
      have hmv : m = padicValNat 3 (k + 1) := by omega
      have hdvd : 3 ^ m ∣ k + 1 := hmv ▸ pow_padicValNat_dvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      rw [← hm] at hle
      omega
    · -- p ≡ 2 (mod 3)
      have hpow : p ^ (k + 1) % 3 = 2 := by
        obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
        rw [hj, Nat.pow_mod, h2, pow_succ, pow_mul]
        norm_num [Nat.mul_mod, Nat.pow_mod]
      have hp1 : (p - 1) % 3 = 1 := by omega
      have : ((p - 1) * S) % 3 = 0 := by rw [Nat.mul_mod, h3S]; simp
      omega

end OMA.P063869

open OMA.P063869 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a063869.main := by
  rintro ⟨x, n, hn, hx⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [ArithmeticFunction.map_zero] at hx
    exact absurd hx.symm (by positivity)
  have hfac : ∀ p, p.Prime → p ∣ x → p = 2 ∧ x.factorization p = 1 := by
    intro p hp hpx
    have hk : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx0).mp hpx
    have hsplit : sigma 1 x = sigma 1 (p ^ x.factorization p) * sigma 1 (x / p ^ x.factorization p) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self x p]
      exact isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hx0).pow_left _)
    have hdvd : sigma 1 (p ^ x.factorization p) ∣ 3 ^ n := by
      rw [← hx, hsplit]
      exact dvd_mul_right _ _
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
    exact key p _ m hp hk hm
  have hx2 : x ∣ 2 := by
    rw [← Nat.factorization_le_iff_dvd hx0 (by norm_num), Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · by_cases hpx : p ∣ x
      · obtain ⟨rfl, h1⟩ := hfac p hp hpx
        rw [h1, Nat.Prime.factorization_self Nat.prime_two]
      · rw [Nat.factorization_eq_zero_of_not_dvd hpx]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime x hp]
      exact Nat.zero_le _
  have h9 : 9 ≤ 3 ^ n :=
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hxle := Nat.le_of_dvd (by norm_num) hx2
  interval_cases x
  · exact hx0 rfl
  · rw [isMultiplicative_sigma.map_one] at hx
    omega
  · have h2 := sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    simp at h2
    omega
