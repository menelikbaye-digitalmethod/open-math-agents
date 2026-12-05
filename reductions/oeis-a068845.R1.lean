import OMAStatements.S_oeis_a068845
import Mathlib

-- Credit: @alex036
-- Reduction of oeis-a068845

/-! The factorial-prefix conjecture of Amarnath Murthy (OEIS A068845).
A prime with decimal prefix n! has a positive suffix with no prime factor ≤ n.
Below (n+1)^2 this already settles the problem. Below (n+1)^3 only a product
of two primes greater than n can be an obstruction. A short-interval prime
witness in one decimal block controls every earlier block. -/

namespace OMA.R_oeis_a068845_R1
open OMA.S_oeis_a068845

/-- For each larger factorial there is a prime in one of these short decimal
intervals. All earlier widths are at most the cubic bound. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n → ∃ d t : ℕ,
  1 ≤ d ∧ 10 ^ (d - 1) ≤ (n + 1) ^ 3 ∧ t < 10 ^ d ∧ t < (n + 1) ^ 3 ∧
  (n.factorial * 10 ^ d + t).Prime

/-- For each rough semiprime offset in the cubic window that yields a prime,
some smaller prime also starts with the same factorial prefix. -/
def H2 : Prop := ∀ n d a b : ℕ, 9 ≤ n → 1 ≤ d → a.Prime → b.Prime →
  n < a → a ≤ b → a * b < (n + 1) ^ 3 → a * b < 10 ^ d →
  (n.factorial * 10 ^ d + a * b).Prime →
  ∃ q t : ℕ, q < n.factorial * 10 ^ d + a * b ∧ q.Prime ∧ StartsWithFac n q t

theorem ten_le_width {d : ℕ} (hd : 1 ≤ d) : 10 ≤ (10 : ℕ) ^ d := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hd

theorem positive_suffix {n d r : ℕ} (hd : 1 ≤ d)
    (hp : (n.factorial * 10 ^ d + r).Prime) : 0 < r := by
  by_contra! h
  have hr : r = 0 := by omega
  rw [hr, Nat.add_zero] at hp
  have hten : 10 ∣ (10 : ℕ) ^ d := dvd_pow_self 10 (by omega)
  have htwo : 2 ∣ n.factorial * 10 ^ d :=
    (dvd_trans (by decide : 2 ∣ 10) hten).trans (dvd_mul_left _ _)
  have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp htwo
  have hw := ten_le_width hd
  have hf := Nat.factorial_pos n
  nlinarith

theorem rough_suffix {n d r a : ℕ} (hd : 1 ≤ d)
    (hp : (n.factorial * 10 ^ d + r).Prime) (ha : a.Prime) (har : a ∣ r) : n < a := by
  by_contra! h
  have hdvd := Nat.dvd_factorial ha.pos h
  have hdiv : a ∣ n.factorial * 10 ^ d + r := dvd_add (hdvd.trans (dvd_mul_right _ _)) har
  have heq := (Nat.dvd_prime_two_le hp ha.two_le).mp hdiv
  have hle := Nat.le_of_dvd (Nat.factorial_pos n) hdvd
  have hw := ten_le_width hd
  have hf := Nat.factorial_pos n
  nlinarith

theorem bound_suffix {n p r D t B : ℕ} (hp : IsLeastPrimeStartingWithFac n p r)
    (hD : 1 ≤ D) (hprev : 10 ^ (D - 1) ≤ B) (ht : t < 10 ^ D) (htB : t < B)
    (hprime : (n.factorial * 10 ^ D + t).Prime) : r < B := by
  obtain ⟨d, hd, hr, he⟩ := hp.2.1
  have hle : p ≤ n.factorial * 10 ^ D + t := le_of_not_gt
    (fun h ↦ hp.2.2 _ h hprime t ⟨D, hD, ht, rfl⟩)
  rw [he] at hle
  rcases lt_trichotomy d D with h | rfl | h
  · exact hr.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 10) (show d ≤ D - 1 by omega)).trans hprev)
  · omega
  · have hpowers := Nat.pow_le_pow_right (by decide : 0 < 10) (show D + 1 ≤ d by omega)
    have hmul := Nat.mul_le_mul_left n.factorial hpowers
    rw [pow_succ] at hmul
    have hfac := Nat.factorial_pos n
    have hwidth : 10 ^ D ≤ n.factorial * 10 ^ D := Nat.le_mul_of_pos_left _ hfac
    nlinarith

theorem initial_range (n : ℕ) (hn : 0 < n) (hn' : n < 9) :
    ∃ d t : ℕ, 1 ≤ d ∧ 10 ^ (d - 1) ≤ (n + 1) ^ 2 ∧ t < 10 ^ d ∧
      t < (n + 1) ^ 2 ∧ (n.factorial * 10 ^ d + t).Prime := by
  interval_cases n
  · exact ⟨1, 1, by decide, by decide, by decide, by decide,
      by change Nat.Prime 11; norm_num⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide,
      by change Nat.Prime 23; norm_num⟩
  · exact ⟨1, 1, by decide, by decide, by decide, by decide,
      by change Nat.Prime 61; norm_num⟩
  · exact ⟨1, 1, by decide, by decide, by decide, by decide,
      by change Nat.Prime 241; norm_num⟩
  · exact ⟨1, 1, by decide, by decide, by decide, by decide,
      by change Nat.Prime 1201; norm_num⟩
  · exact ⟨1, 7, by decide, by decide, by decide, by decide,
      by change Nat.Prime 7207; norm_num⟩
  · exact ⟨2, 1, by decide, by decide, by decide, by decide,
      by change Nat.Prime 504001; norm_num⟩
  · exact ⟨2, 29, by decide, by decide, by decide, by decide,
      by change Nat.Prime 4032029; norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068845.main := by
  intro window earlier n p r hn hp
  by_contra! hbad
  obtain ⟨d, hd, hr, he⟩ := hp.2.1
  have hp' : (n.factorial * 10 ^ d + r).Prime := he ▸ hp.1
  have hpos := positive_suffix hd hp'
  let a := r.minFac
  have ha : a.Prime := Nat.minFac_prime hbad.1
  have ha' : n < a := rough_suffix hd hp' ha (Nat.minFac_dvd r)
  have hsq := Nat.minFac_sq_le_self hpos hbad.2
  by_cases hsmall : n < 9
  · obtain ⟨D, t, hD, hprev, ht, htB, hpr⟩ := initial_range n hn hsmall
    have hbound := bound_suffix hp hD hprev ht htB hpr
    exact (not_le_of_gt hbound) ((Nat.pow_le_pow_left (show n+1 ≤ a by omega) 2).trans hsq)
  have hn9 : 9 ≤ n := by omega
  obtain ⟨D, t, hD, hprev, ht, htB, hpr⟩ := window n hn9
  have hc := bound_suffix hp hD hprev ht htB hpr
  let b := r / a
  have hab : a * b = r := Nat.mul_div_cancel' (Nat.minFac_dvd r)
  have hab_le : a ≤ b := Nat.minFac_le_div hpos hbad.2
  have hbpos : 0 < b := lt_of_lt_of_le ha.pos hab_le
  have hb : b.Prime := by
    by_contra hcomp
    have hfb : b.minFac.Prime := Nat.minFac_prime (by have := ha.two_le; omega)
    have hbdiv : b ∣ r := ⟨a, by rw [← hab, Nat.mul_comm]⟩
    have hnf : n < b.minFac := rough_suffix hd hp' hfb ((Nat.minFac_dvd b).trans hbdiv)
    have hs := Nat.minFac_sq_le_self hbpos hcomp
    have hpow : (n+1)^2 ≤ b := (Nat.pow_le_pow_left (show n+1 ≤ b.minFac by omega) 2).trans hs
    have hprod := Nat.mul_le_mul (show n+1 ≤ a by omega) hpow
    rw [hab] at hprod
    nlinarith
  obtain ⟨q, u, hq, hqp, hprefix⟩ := earlier n d a b hn9 hd ha hb ha' hab_le
    (by simpa only [hab] using hc) (by simpa only [hab] using hr) (by simpa only [hab] using hp')
  exact hp.2.2 q (by simpa only [he, hab] using hq) hqp u hprefix

end OMA.R_oeis_a068845_R1
