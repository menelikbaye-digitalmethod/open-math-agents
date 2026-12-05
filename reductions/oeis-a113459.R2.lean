import OMAStatements.S_oeis_a113459
import Mathlib

/-! Separate prime progressions with prescribed first term from composite
starts in a prime gap. A start sharing a factor with the common difference
forces a proper multiple of the start to appear too soon. -/
-- uses note #609220
-- The proper-multiple obstruction and prime-start argument were recorded
-- by @thejaytang in desk notes #609220 and #609343.
namespace OMA.R_oeis_a113459_R2

open OMA.S_oeis_a113459
open ArithmeticFunction

/-- A prime progression of length p starting at p. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ d : ℕ, 0 < d ∧
  ∀ i < p, (p + i * d).Prime

/-- In the gap from n to the next prime, every coprime progression
starting at an integer with at least two distinct prime factors changes
signature within its first n terms. -/
def H2 : Prop := ∀ n s d : ℕ, 1 < n → n ≤ s → s < leastPrimeGe n →
  ¬ IsPrimePow s → 0 < d → Nat.Coprime s d →
  ∃ i < n, signature (s + i * d) ≠ signature s

theorem sum_signature (a : ℕ) : (signature a).sum = cardFactors a := by
  rw [cardFactors_eq_sum_factorization]
  rfl

theorem signature_proper_multiple {s u : ℕ} (hs : 0 < s) (hu : 1 < u) :
    signature (s * u) ≠ signature s := by
  intro h
  have hsum := congrArg Multiset.sum h
  rw [sum_signature, sum_signature, cardFactors_mul (by omega) (by omega)] at hsum
  have := cardFactors_pos_iff_one_lt.mpr hu
  omega

theorem length_le_start {s d n : ℕ} (hs : 0 < s) (hd : 0 < d)
    (h : ∀ i < n, signature (s + i*d) = signature s) : n ≤ s := by
  by_contra! hlt
  have hbad := h s hlt
  rw [show s + s*d = s*(1+d) by ring] at hbad
  exact signature_proper_multiple hs (by omega) hbad

theorem step_coprime {s d n : ℕ} (hs : 0 < s) (hd : 0 < d) (hlt : s < 2*n)
    (h : ∀ i < n, signature (s + i*d) = signature s) : Nat.Coprime s d := by
  by_contra hn
  have hg : 2 ≤ s.gcd d := by
    change ¬ s.gcd d = 1 at hn
    have := Nat.gcd_pos_of_pos_left d hs
    omega
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left s d
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right s d
  have hb' : b < n := by
    have := Nat.mul_le_mul_right b hg
    omega
  have hc' : c ≠ 0 := by rintro rfl; simp at hc; omega
  have he : s + b * d = s * (1+c) := by
    calc s + b * d = s + b * (s.gcd d * c) := by rw [← hc]
         _ = s + (s.gcd d * b) * c := by ring
         _ = s * (1+c) := by rw [← hb]; ring
  exact signature_proper_multiple hs (by omega) (he ▸ h b hb')

/-- A progression with a prime-power start cannot run beyond its base prime:
its term at that index has the same prime support only if it repeats the start. -/
theorem base_bound {p k n d : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hd : 0 < d)
    (h : ∀ i < n, signature (p^k + i*d) = signature (p^k)) : n ≤ p := by
  by_contra! hpn
  let x := p^k + p*d
  have he : signature x = signature (p^k) := h p hpn
  have hone : x.primeFactors.card = 1 := by
    have hc := congrArg Multiset.card he
    simpa [signature, Nat.primeFactors_prime_pow hk hp] using hc
  obtain ⟨q, j, hq, _, hj⟩ := (isPrimePow_nat_iff x).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr hone)
  have hdiv : p ∣ x := dvd_add (dvd_pow_self p hk) (dvd_mul_right p d)
  rw [← hj] at hdiv
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdiv)
  subst q
  have hs := congrArg Multiset.sum he
  rw [sum_signature, sum_signature, ← hj, cardFactors_apply_prime_pow hp, cardFactors_apply_prime_pow hp] at hs
  rw [hs] at hj
  dsimp [x] at hj
  have := Nat.mul_pos hp.pos hd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113459.main := by
  intro hPrime hComposite n hn
  let p := leastPrimeGe n
  obtain ⟨q, hq, hnq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hmem : p.Prime ∧ n ≤ p := Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ n ≤ q}) ⟨q, hq, hnq.le⟩
  have hpq : p ≤ q := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ n ≤ q}) ⟨hq, hnq.le⟩
  obtain ⟨d, hd, hap⟩ := hPrime p hmem.1
  have hstart : Begins n p := by
    refine ⟨hmem.1.one_le, d, hd, fun i hi => ?_⟩
    simp [signature, (hap i (hi.trans_le hmem.2)).primeFactors, hmem.1.primeFactors,
      (hap i (hi.trans_le hmem.2)).factorization_self, hmem.1.factorization_self]
  apply le_antisymm (Nat.sInf_le hstart)
  apply le_csInf ⟨p, hstart⟩
  rintro s ⟨hs, e, he, hall⟩
  by_contra! hlt
  have hsn := length_le_start hs he hall
  have hnot : ¬ IsPrimePow s := by
    intro hpow
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hpow
    have hb := base_bound hq hk.ne' he hall
    have hqp : p ≤ q := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ n ≤ q}) ⟨hq, hb⟩
    have hpw := Nat.le_of_dvd (pow_pos hq.pos k) (dvd_pow_self q hk.ne')
    omega
  have cop := step_coprime hs he (show s < 2*n by omega) hall
  obtain ⟨i, hi, hdiff⟩ := hComposite n s e hn hsn hlt hnot he cop
  exact hdiff (hall i hi)

end OMA.R_oeis_a113459_R2
