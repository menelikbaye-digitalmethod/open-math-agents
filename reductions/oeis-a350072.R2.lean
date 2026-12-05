import OMAStatements.S_oeis_a350072
import Mathlib

/-!
Bang–Zsigmondy restricts the possible exponent at each base prime to a
finite list determined by the prime support. Each divisor of the odd
geometric-sum length also imposes an order constraint on a different
successor prime. The remaining problem is a valuation-capacity bound
for assignments satisfying those constraints.

The geometric block identity is the one used by @yuka30240 in R1.
-/

namespace OMA.R_oeis_a350072_R2

open Finset OMA.S_oeis_a350072

private theorem next_prime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

private theorem geom_blocks (p a b : ℕ) :
    (∑ i ∈ range (a * b), p ^ i) =
      (∑ i ∈ range a, p ^ i) * ∑ j ∈ range b, (p ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    simp_rw [pow_add, ← mul_sum, ← pow_mul]
    ring

/-- The odd-length case of Bang–Zsigmondy, expressed for the geometric sum. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → 1 < r → Odd r →
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ j ∈ range r, p ^ j) ∧
      orderOf (p : ZMod q) = r ∧ r ∣ q - 1

/-- Valuation overflow for an assignment restricted by the primitive orders.
For fixed S, the condition with r = 2 * e p + 1 bounds every assigned
exponent by the maximum successor in S. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 0 < e p) →
    let G := fun p => ∑ j ∈ range (2 * e p + 1), p ^ j
    (∀ p ∈ S, ∀ r : ℕ, 1 < r → r ∣ 2 * e p + 1 →
      ∃ u ∈ S, nextPrime u ∣ G p ∧ orderOf (p : ZMod (nextPrime u)) = r ∧
        r ∣ nextPrime u - 1) →
    ∃ q : ℕ, q.Prime ∧
      (∑ u ∈ S, (nextPrime u ^ (2 * e u)).factorization q) <
        ∑ p ∈ S, (G p).factorization q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350072.main := by
  intro hPrimitive hCapacity n hn ha
  have hn0 : n ≠ 0 := by omega
  have hg := Nat.div_mul_cancel (Nat.gcd_dvd_left (ArithmeticFunction.sigma 1 (n ^ 2))
    (shift (n ^ 2)))
  unfold a at ha
  rw [ha, one_mul] at hg
  have hd := Nat.gcd_dvd_right (ArithmeticFunction.sigma 1 (n ^ 2)) (shift (n ^ 2))
  rw [hg] at hd
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (pow_ne_zero _ hn0), shift, Nat.primeFactors_pow n (by decide : 2 ≠ 0),
    Nat.factorization_pow] at hd
  simp only [mul_one, Finsupp.smul_apply, smul_eq_mul] at hd
  let S := n.primeFactors
  let e := n.factorization
  let G := fun p => ∑ j ∈ range (2 * e p + 1), p ^ j
  change (∏ p ∈ S, G p) ∣ ∏ u ∈ S, nextPrime u ^ (2 * e u) at hd
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 0 < e p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact ⟨hprime, hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)⟩
  have hOrders (p : ℕ) (hp : p ∈ S) (r : ℕ) (hr : 1 < r) (hrDvd : r ∣ 2 * e p + 1) :
      ∃ u ∈ S, nextPrime u ∣ G p ∧ orderOf (p : ZMod (nextPrime u)) = r ∧
        r ∣ nextPrime u - 1 := by
    have hOdd : Odd (2 * e p + 1) := ⟨e p, rfl⟩
    obtain ⟨q, hq, hqShort, hOrder, hOrderDvd⟩ :=
      hPrimitive p r (hS p hp).1 hr (hOdd.of_dvd_nat hrDvd)
    have hqG : q ∣ G p := by
      dsimp only [G]
      obtain ⟨k, hk⟩ := hrDvd
      rw [hk, geom_blocks]
      exact hqShort.trans (dvd_mul_right _ _)
    have hqShift : q ∣ ∏ u ∈ S, nextPrime u ^ (2 * e u) :=
      hqG.trans ((dvd_prod_of_mem G hp).trans hd)
    obtain ⟨u, hu, hqu⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqShift
    have hqu' := hq.dvd_of_dvd_pow hqu
    have heq := (Nat.prime_dvd_prime_iff_eq hq (next_prime u)).mp hqu'
    subst q
    exact ⟨u, hu, hqG, hOrder, hOrderDvd⟩
  obtain ⟨q, _, hOverflow⟩ :=
    hCapacity S e (Nat.nonempty_primeFactors.mpr hn) hS hOrders
  have hG (p : ℕ) (_ : p ∈ S) : G p ≠ 0 := by
    have h0 : 0 ∈ range (2 * e p + 1) := by simp
    have hle := single_le_sum (f := fun j : ℕ => p ^ j) (fun j _ => Nat.zero_le (p ^ j)) h0
    have hpos : 1 ≤ G p := by simpa [G] using hle
    omega
  have hShift (u : ℕ) (_ : u ∈ S) : nextPrime u ^ (2 * e u) ≠ 0 :=
    pow_ne_zero _ (next_prime u).ne_zero
  have hBound := (Nat.factorization_le_iff_dvd
    (prod_ne_zero_iff.mpr hG) (prod_ne_zero_iff.mpr hShift)).mpr hd q
  rw [Nat.factorization_prod_apply hG, Nat.factorization_prod_apply hShift] at hBound
  exact (not_lt_of_ge hBound) hOverflow

end OMA.R_oeis_a350072_R2
