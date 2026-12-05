import OMAReductions.R_mse_468037_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Squarefree

/-!
# Possible sources of 101 in a perfect divisor sum

Write an odd perfect number in Euler form N = q^k m². A factor 101 in σ(N) must come
from a prime-power component. If it comes from q, its multiplicative order modulo 101
divides 50. If it comes from a component of m², that order divides 25. The two
hypotheses exclude the remaining possibilities. We rule out the Euler prime 5 directly.
It would force 3·11·101 to divide m and force 5³ to divide the Euler component.
The resulting divisor 5³·3333² is abundant. The small-prime lists impose no bound on N.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R1
open ArithmeticFunction

private theorem source_order {r a : ℕ} (hr : r.Prime) (hs : 101 ∣ sigma 1 (r ^ a)) :
    orderOf (r : ZMod 101) ∣ 100 ∧ orderOf (r : ZMod 101) ∣ a + 1 := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hp : Nat.Prime 101 := Fact.out
  have hnz : (r : ZMod 101) ≠ 0 := by
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq hp hr).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
    subst r
    have hu : Nat.Coprime 101 (sigma 1 (101 ^ a)) := by
      rw [sigma_one_apply_prime_pow hp, geom_sum_succ]
      simp
    exact (hp.coprime_iff_not_dvd.mp hu) hs
  refine ⟨ZMod.orderOf_dvd_card_sub_one hnz, orderOf_dvd_of_pow_eq_one ?_⟩
  have hz := (ZMod.natCast_eq_zero_iff _ 101).mpr hs
  rw [sigma_one_apply_prime_pow hr, Nat.cast_sum] at hz
  simp only [Nat.cast_pow] at hz
  have hgeom := geom_sum_mul (r : ZMod 101) (a + 1)
  rw [hz, zero_mul] at hgeom
  exact sub_eq_zero.mp hgeom.symm

private theorem sum_blocks {n : ℕ} {x : ZMod n} {b : ℕ}
    (block : ∑ i ∈ Finset.range b, x ^ i = 0) (t : ℕ) :
    ∑ i ∈ Finset.range (b * t), x ^ i = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, block, mul_zero]

private theorem order_eq_from_divisors {x : ZMod 101} {d : ℕ} (hd : 0 < d)
    (hx : x ^ d = 1)
    (hmin : ∀ j ∈ Finset.range d, j ∣ d → 0 < j → x ^ j ≠ 1) : orderOf x = d := by
  have hdiv := orderOf_dvd_of_pow_eq_one hx
  have hle := Nat.le_of_dvd hd hdiv
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdiv hd
  by_contra hne
  have hlt : orderOf x < d := by omega
  exact hmin _ (Finset.mem_range.mpr hlt) hdiv hpos (pow_orderOf_eq_one x)

private theorem abundant_forced_divisor : Nat.Abundant (5 ^ 3 * 3333 ^ 2) := by
  apply Nat.abundant_iff_sum_divisors.mpr
  rw [← sigma_one_apply]
  rw [show (3333 : ℕ)^2 = 3^2 * (11^2 * 101^2) by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : (5^3).Coprime (3^2 * (11^2 * 101^2))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^2).Coprime (11^2 * 101^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (11^2).Coprime (101^2)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 101)]
  decide

/-- The Euler prime 5 cannot supply a factor 101: a divisor forced by its component
would already be abundant. This permits 5 dividing a square component. -/
private theorem five_not_euler_source {k m : ℕ} (hk : k % 4 = 1) (hcop : Nat.Coprime 5 m)
    (hn : Nat.Perfect (5 ^ k * m ^ 2)) : ¬ 101 ∣ sigma 1 (5 ^ k) := by
  intro hs
  have horder : orderOf ((5 : ℕ) : ZMod 101) = 25 :=
    order_eq_from_divisors (by decide) (by decide +kernel) (by decide +kernel)
  have hlen := (source_order (by decide : Nat.Prime 5) hs).2
  rw [horder] at hlen
  have hk50 : 50 ∣ k + 1 := by omega
  have hforced : 3333 ∣ sigma 1 (5 ^ k) := by
    apply (ZMod.natCast_eq_zero_iff _ 3333).mp
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5), Nat.cast_sum]
    simp only [Nat.cast_pow]
    obtain ⟨t, ht⟩ := hk50
    rw [ht]
    exact sum_blocks (by decide +kernel) t
  have hprod : sigma 1 (5 ^ k) * sigma 1 (m ^ 2) = 2 * (5 ^ k * m ^ 2) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left k).pow_right 2), sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have hdiv : 3333 ∣ 2 * (5 ^ k * m ^ 2) :=
    hprod ▸ hforced.trans (dvd_mul_right _ _)
  have hm2 := ((by decide : Nat.Coprime 3333 5).pow_right k).dvd_of_dvd_mul_left
    ((by decide : Nat.Coprime 3333 2).dvd_of_dvd_mul_left hdiv)
  have hsfree : Squarefree (3333 : ℕ) := by
    rw [show (3333 : ℕ) = 3 * (11 * 101) by decide,
      Nat.squarefree_mul (by decide : Nat.Coprime 3 (11 * 101)),
      Nat.squarefree_mul (by decide : Nat.Coprime 11 101)]
    exact ⟨(by decide : Nat.Prime 3).prime.squarefree,
      (by decide : Nat.Prime 11).prime.squarefree, (by decide : Nat.Prime 101).prime.squarefree⟩
  have hm := (hsfree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hm2
  have hd : 5 ^ 3 * 3333 ^ 2 ∣ 5 ^ k * m ^ 2 :=
    Nat.mul_dvd_mul (pow_dvd_pow 5 (by omega)) (pow_dvd_pow_of_dvd hm 2)
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient hn.2.ne).mp hn).1
    (abundant_forced_divisor.of_dvd hd hn.2.ne')

set_option maxRecDepth 8192 in
private theorem euler_candidates : ∀ s ∈ Finset.range 101, s.Prime → s % 4 = 1 → s ≠ 5 →
    (s : ZMod 101)^50 = 1 → s ∈ ([13, 17, 37, 97] : List ℕ) := by decide +kernel

set_option maxRecDepth 8192 in
private theorem square_candidates : ∀ s ∈ Finset.range 101, s.Prime →
    (s : ZMod 101)^25 = 1 → s ∈ ([5, 19, 31, 37, 71, 79, 97] : List ℕ) := by decide +kernel

/-- Exclude a contribution from the Euler prime with an admissible residue. -/
def H1 : Prop := ∀ q k m : ℕ, q.Prime → q % 4 = 1 → k % 4 = 1 → q.Coprime m →
    Odd (q ^ k * m ^ 2) → Nat.Perfect (q ^ k * m ^ 2) →
    (q : ZMod 101) ^ 50 = 1 → (q < 101 → q ∈ ([13, 17, 37, 97] : List ℕ)) →
    ¬ 101 ∣ sigma 1 (q ^ k)

/-- Exclude a contribution from a prime of the square part with an admissible residue. -/
def H2 : Prop := ∀ q k m r : ℕ, q.Prime → q % 4 = 1 → k % 4 = 1 → q.Coprime m →
    Odd (q ^ k * m ^ 2) → Nat.Perfect (q ^ k * m ^ 2) → r.Prime → r ∣ m →
    (r : ZMod 101) ^ 25 = 1 → (r < 101 → r ∈ ([5, 19, 31, 37, 71, 79, 97] : List ℕ)) →
    ¬ 101 ∣ sigma 1 (r ^ (2 * m.factorization r))

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1.H2 := by
  intro hEuler hSquare N q k m ho hN hq hq4 hk4 hqm hform hd _
  have hm : m ≠ 0 := by
    intro hz
    have hpos := hN.2
    simp [hform, hz] at hpos
  have hexp (s : ℕ) : N.factorization s = k * q.factorization s + 2 * m.factorization s := by
    rw [hform, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm)]
    simp [Nat.factorization_pow]
  have hp : Nat.Prime 101 := by decide
  have hsum : sigma 1 N = 2 * N :=
    (sigma_one_apply N).trans ((Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN)
  have hdprod : 101 ∣ ∏ r ∈ N.primeFactors, sigma 1 (r ^ N.factorization r) := by
    have hs : 101 ∣ sigma 1 N := hsum ▸ hd.trans (dvd_mul_left N 2)
    rw [isMultiplicative_sigma.multiplicative_factorization _ hN.2.ne'] at hs
    simpa [Finsupp.prod] using hs
  obtain ⟨r, hmem, hsource⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdprod
  have hr := Nat.prime_of_mem_primeFactors hmem
  obtain ⟨h100, hlen⟩ := source_order hr hsource
  have hb := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h100))
  by_cases heq : r = q
  · subst r
    have hmzero := Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hqm)
    have hexact : N.factorization q = k := by simpa [hq.factorization_self, hmzero] using hexp q
    rw [hexact] at hlen hsource
    have h4 : ¬ 4 ∣ orderOf (q : ZMod 101) := fun h => by
      have := h.trans hlen
      omega
    have tab : ∀ d ∈ Finset.range 101, d ∣ 100 → ¬ 4 ∣ d → d ∣ 50 := by decide
    have h50 := orderOf_dvd_iff_pow_eq_one.mp (tab _ hb h100 h4)
    have hnot5 : q ≠ 5 := by
      rintro rfl
      exact five_not_euler_source hk4 hqm (hform ▸ hN) hsource
    exact hEuler q k m hq hq4 hk4 hqm (hform ▸ ho) (hform ▸ hN) h50
      (fun h => euler_candidates _ (Finset.mem_range.mpr h) hq hq4 hnot5 h50) hsource
  · have hqzero := Nat.factorization_eq_zero_of_not_dvd
        (mt (Nat.prime_dvd_prime_iff_eq hr hq).mp heq)
    have hexact : N.factorization r = 2 * m.factorization r := by
      simpa [hqzero] using hexp r
    rw [hexact] at hlen hsource
    have hmpos := hr.factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors hmem)
    rw [hexact] at hmpos
    have hdm := (hr.dvd_iff_one_le_factorization hm).mpr (show 1 ≤ m.factorization r by omega)
    have h2 : ¬ 2 ∣ orderOf (r : ZMod 101) := fun h => by
      have := h.trans hlen
      omega
    have tab : ∀ d ∈ Finset.range 101, d ∣ 100 → ¬ 2 ∣ d → d ∣ 25 := by decide
    have h25 := orderOf_dvd_iff_pow_eq_one.mp (tab _ hb h100 h2)
    exact hSquare q k m r hq hq4 hk4 hqm (hform ▸ ho) (hform ▸ hN) hr hdm h25
      (fun h => square_candidates _ (Finset.mem_range.mpr h) hr h25) hsource

end OMA.R_mse_468037_R1_H2_R1_H2_R1
