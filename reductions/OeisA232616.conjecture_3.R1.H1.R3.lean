import OMAReductions.R_OeisA232616_conjecture_3_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Credit: @wesleyfei1

/-!
For a solution of x^n + n = z^2, every prime dividing x has even valuation
in n. The valuation of x^n at such a prime is strictly greater than that
of n. In the coprime case, an odd base and a square exponent n = t^2
give coprime factors z - t and z + t of x^n. Their separation, 2t, is
smaller than the gap between distinct positive n-th powers.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R3

private theorem shared_prime_even_valuation {x n z p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpx : p ∣ x) (hz : x ^ n + n = z ^ 2) :
    Even (n.factorization p) := by
  let e := n.factorization p
  have hn0 : n ≠ 0 := hn.ne'
  have hsmall : p ^ e ∣ n := (hp.pow_dvd_iff_le_factorization hn0).2 le_rfl
  have hen : e < n := by
    by_contra! h
    have hpd : p ^ n ∣ n := (pow_dvd_pow p h).trans hsmall
    exact (Nat.lt_pow_self hp.one_lt).not_ge (Nat.le_of_dvd hn hpd)
  have hbig : p ^ (e + 1) ∣ x ^ n := pow_dvd_pow_of_dvd_of_le hpx (by omega)
  have hneg : ¬ p ^ (e + 1) ∣ x ^ n + n := by
    intro hsum
    have hd : p ^ (e + 1) ∣ n := (Nat.dvd_add_iff_right hbig).mpr hsum
    have hle := (hp.pow_dvd_iff_le_factorization hn0).1 hd
    omega
  have hpos : x ^ n + n ≠ 0 := by omega
  have hsum : p ^ e ∣ x ^ n + n :=
    dvd_add ((pow_dvd_pow p (Nat.le_succ e)).trans hbig) hsmall
  have hFac : (x ^ n + n).factorization p = e := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (not_le.mp
        (fun hh => hneg ((hp.pow_dvd_iff_le_factorization hpos).2 hh)))
    · exact (hp.pow_dvd_iff_le_factorization hpos).1 hsum
  rw [hz, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] at hFac
  exact ⟨z.factorization p, by omega⟩

private theorem pow_gap (a n : ℕ) (ha : 1 ≤ a) :
    a ^ n + n ≤ (a + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hpow : 1 ≤ a ^ n := one_le_pow₀ ha
    calc
      a ^ n * a + (n + 1) ≤ a ^ n * a + a ^ n + (n * a + n) := by omega
      _ = (a ^ n + n) * (a + 1) := by ring
      _ ≤ (a + 1) ^ n * (a + 1) := Nat.mul_le_mul_right _ ih

private theorem coprime_odd_base_no_square_index {x n z : ℕ}
    (hx : 1 < x) (hn : 1 < n) (hno : ¬ 2 ∣ n) (hxo : Odd x)
    (hcop : Nat.Coprime x n) (hnSquare : IsSquare n) :
    x ^ n + n ≠ z ^ 2 := by
  intro heq
  obtain ⟨t, rfl⟩ := hnSquare
  simp only [pow_two] at heq
  have ht : 3 ≤ t := by
    by_contra! h
    interval_cases t <;> norm_num at *
  have hxp : 0 < x ^ (t * t) := pow_pos (by omega) _
  have htz : t < z := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 2
    simp only [pow_two] at hle
    omega
  have hprod : (z - t) * (z + t) = x ^ (t * t) := by
    rw [Nat.sub_mul]
    simp only [Nat.mul_add, Nat.mul_comm t z]
    omega
  have hxt : Nat.Coprime x t :=
    hcop.coprime_dvd_right (show t ∣ t * t from dvd_mul_right _ _)
  have hpc : Nat.Coprime (x ^ (t * t)) (2 * t) :=
    (hxo.coprime_two_right.mul_right hxt).pow_left _
  let g := Nat.gcd (z - t) (z + t)
  have hg₁ : g ∣ z - t := Nat.gcd_dvd_left _ _
  have hg₂ : g ∣ z + t := Nat.gcd_dvd_right _ _
  have hgprod : g ∣ x ^ (t * t) := hprod ▸ hg₁.trans (dvd_mul_right _ _)
  have hgdiff : g ∣ 2 * t := by
    have h := Nat.dvd_sub hg₂ hg₁
    rwa [show (z + t) - (z - t) = 2 * t by omega] at h
  have hgone : g = 1 := (hpc.coprime_dvd_left hgprod).eq_one_of_dvd hgdiff
  have hunit : IsUnit (gcd (z - t) (z + t)) := Nat.isUnit_iff.mpr hgone
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hunit hprod
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow
    (by rwa [gcd_comm]) (by rwa [mul_comm] : (z + t) * (z - t) = x ^ (t * t))
  have ha_pos : 1 ≤ a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    have hpos : t * t ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    rw [ha0, zero_pow hpos] at ha
    omega
  have hab : a < b := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h (t * t)
    omega
  have hgap := (pow_gap a (t * t) ha_pos).trans
    (Nat.pow_le_pow_left (show a + 1 ≤ b by omega) (t * t))
  have htn : 2 * t < t * t := by
    have hle := Nat.mul_le_mul_right t ht
    omega
  omega

/-- Coprime cases with an even base or a nonsquare exponent. -/
def H1 : Prop :=
  ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n →
    Nat.Coprime x n → ¬ (Odd x ∧ IsSquare n) → x ^ n + n ≠ z ^ 2

/-- Noncoprime cases with the necessary restrictions on prime valuations. -/
def H2 : Prop :=
  ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n →
    ¬ Nat.Coprime x n → ¬ Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ x → Even (n.factorization p)) →
    x ^ n + n ≠ z ^ 2

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1.H1 := by
  intro h1 h2 x z n hx hz hn hno heq
  by_cases hcop : Nat.Coprime x n
  · have hs : ¬ (Odd x ∧ IsSquare n) := fun ⟨ho, hsq⟩ =>
      coprime_odd_base_no_square_index hx hn hno ho hcop hsq heq
    exact h1 x z n hx hz hn hno hcop hs heq
  have heven (p : ℕ) (hp : p.Prime) (hpx : p ∣ x) : Even (n.factorization p) :=
    shared_prime_even_valuation (by omega) hp hpx heq
  have hnonsqfree : ¬ Squarefree n := by
    intro hfree
    obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hn0 : n ≠ 0 := by omega
    have h₁ : 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn0).1 (by simpa using hpn)
    have h₂ := (Nat.squarefree_iff_factorization_le_one hn0).1 hfree p
    obtain ⟨e, he⟩ := heven p hp hpx
    omega
  exact h2 x z n hx hz hn hno hcop hnonsqfree heven heq

end OMA.R_OeisA232616_conjecture_3_R1_H1_R3
