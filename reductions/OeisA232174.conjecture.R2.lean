import FormalConjectures.OEIS.«232174»
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

-- Credit: @perturbedmuffin

/-!
After sieving to the cube-root scale of each form, every surviving value is a prime
or a semiprime. Their Liouville signs distinguish these cases. Separate the existence
of survivors, the first moments of their signs, and the correlation of the signs.
-/

namespace OMA.R_OeisA232174_conjecture_R2

open ArithmeticFunction
open scoped BigOperators Omega

/-- The finite initial range, with the same cutoff as the first reduction. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 6000 → OeisA232174.A n

/-- The simultaneous sieve at the cube-root scale leaves a candidate. -/
def H2 : Prop := ∀ n : ℕ, 6000 < n →
  let P := fun y : ℕ => n - y + n * y
  let Q := fun y : ℕ => (n - y) ^ 2 + n * y ^ 2
  ((Finset.Ico 1 n).filter fun y => n ^ 2 < (P y).minFac ^ 3 ∧ n < (Q y).minFac).Nonempty

/-- An upper bound for the sum of the two marginal Liouville moments. -/
def H3 : Prop := ∀ n : ℕ, 6000 < n →
  let P := fun y : ℕ => n - y + n * y
  let Q := fun y : ℕ => (n - y) ^ 2 + n * y ^ 2
  let S := (Finset.Ico 1 n).filter fun y => n ^ 2 < (P y).minFac ^ 3 ∧ n < (Q y).minFac
  4 * (∑ y ∈ S, (liouville (P y) + liouville (Q y))) ≤ (S.card : ℤ)

/-- A lower bound for the joint Liouville moment of the two forms. -/
def H4 : Prop := ∀ n : ℕ, 6000 < n →
  let P := fun y : ℕ => n - y + n * y
  let Q := fun y : ℕ => (n - y) ^ 2 + n * y ^ 2
  let S := (Finset.Ico 1 n).filter fun y => n ^ 2 < (P y).minFac ^ 3 ∧ n < (Q y).minFac
  0 ≤ (S.card : ℤ) + 2 * (∑ y ∈ S, liouville (P y * Q y))

lemma pow_length_le_prod_of_le (p : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, p ≤ a) :
    p ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma prime_or_liouville_eq_one {m : ℕ} (hm : 1 < m) (hs : m < m.minFac ^ 3) :
    m.Prime ∨ liouville m = 1 := by
  have hzero : m ≠ 0 := by omega
  have hprod : m.minFac ^ Ω m ≤ m := by
    have h := pow_length_le_prod_of_le m.minFac m.primeFactorsList fun p hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp)
    simpa only [cardFactors_apply, Nat.prod_primeFactorsList hzero] using h
  have htwo : Ω m ≤ 2 := by
    by_contra! h
    have hprime := Nat.minFac_prime (show m ≠ 1 by omega)
    have hbound : m.minFac ^ 3 ≤ m.minFac ^ Ω m :=
      Nat.pow_le_pow_right (by have := hprime.two_le; omega) (by omega)
    exact hs.not_ge (hbound.trans hprod)
  have hpos := cardFactors_pos_iff_one_lt.mpr hm
  rcases (show Ω m = 1 ∨ Ω m = 2 by omega) with h | h
  · exact Or.inl (cardFactors_eq_one_iff_prime.mp h)
  · exact Or.inr (by rw [liouville_apply hzero, h]; norm_num)

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA232174.conjecture := by
  intro initial occupancy marginal correlation n hn
  by_cases hsmall : n ≤ 6000
  · exact initial n hn hsmall
  have hlarge : 6000 < n := by omega
  have hnpos : 0 < n := by omega
  let P := fun y : ℕ => n - y + n * y
  let Q := fun y : ℕ => (n - y) ^ 2 + n * y ^ 2
  let S := (Finset.Ico 1 n).filter fun y => n ^ 2 < (P y).minFac ^ 3 ∧ n < (Q y).minFac
  have hcard : 0 < (S.card : ℤ) := by
    exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from occupancy n hlarge)
  have hmarginal : 4 * (∑ y ∈ S, (liouville (P y) + liouville (Q y))) ≤ (S.card : ℤ) :=
    marginal n hlarge
  have hcorrelation : 0 ≤ (S.card : ℤ) + 2 * (∑ y ∈ S, liouville (P y * Q y)) :=
    correlation n hlarge
  by_contra hnone
  have hpointwise (y : ℕ) (hy : y ∈ S) :
      liouville (P y) + liouville (Q y) = 1 + liouville (P y * Q y) := by
    obtain ⟨hrange, hPrough, hQrough⟩ := Finset.mem_filter.mp hy
    obtain ⟨hylo, hyhi⟩ := Finset.mem_Ico.mp hrange
    have hxpos : 0 < n - y := by omega
    have hPbig : 1 < P y := by
      have h := Nat.mul_le_mul_left n hylo
      dsimp [P]
      omega
    have hQbig : 1 < Q y := by
      have h := Nat.mul_le_mul_left n (Nat.one_le_pow 2 y hylo)
      dsimp [Q]
      omega
    have hPsmall : P y < n ^ 2 := by
      have h := Nat.mul_le_mul_left n (show y + 1 ≤ n by omega)
      rw [Nat.mul_add, Nat.mul_one] at h
      dsimp [P]
      rw [pow_two]
      omega
    have hQsmall : Q y < n ^ 3 := calc
      Q y ≤ n * (n - y) ^ 2 + n * y ^ 2 := by
        dsimp [Q]
        exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_right ((n - y) ^ 2) hnpos) _
      _ = n * ((n - y) ^ 2 + y ^ 2) := by ring
      _ < n * (n - y + y) ^ 2 := by
        apply Nat.mul_lt_mul_of_pos_left _ hnpos
        nlinarith [Nat.mul_pos hxpos hylo]
      _ = n ^ 3 := by rw [Nat.sub_add_cancel hyhi.le]; ring
    have hQcube : Q y < (Q y).minFac ^ 3 :=
      hQsmall.trans_le (Nat.pow_le_pow_left hQrough.le 3)
    have hsign : liouville (P y) = 1 ∨ liouville (Q y) = 1 := by
      rcases prime_or_liouville_eq_one hPbig (hPsmall.trans hPrough) with hp | hp
      · rcases prime_or_liouville_eq_one hQbig hQcube with hq | hq
        · exact (hnone ⟨n - y, y, hxpos, hylo, (Nat.sub_add_cancel hyhi.le).symm, hp, hq⟩).elim
        · exact Or.inr hq
      · exact Or.inl hp
    rw [liouville_apply_mul]
    rcases hsign with h | h <;> simp [h, add_comm]
  have hsum : (∑ y ∈ S, (liouville (P y) + liouville (Q y))) =
      (S.card : ℤ) + ∑ y ∈ S, liouville (P y * Q y) := by
    calc
      _ = ∑ y ∈ S, (1 + liouville (P y * Q y)) := Finset.sum_congr rfl hpointwise
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [hsum] at hmarginal
  linarith

end OMA.R_OeisA232174_conjecture_R2
