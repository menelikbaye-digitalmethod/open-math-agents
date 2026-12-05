import FormalConjectures.ErdosProblems.«1093»
import Mathlib

-- Reduction Erdos1093.erdos_1093.parts.ii.R2 of Erdős Problem 1093 — ii
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 1093 (ii) from smooth near-collisions and height forcing

Call `C(n, k)` exceptional when `2 k ≤ n` and every prime factor of `C(n, k)` exceeds `k`.
Its deficiency counts the `i < k` for which `n - i` is `k`-smooth.

This is Kevin Barreto's conditional argument (erdosproblems.com, forum thread of problem 1093,
16 December 2025), with the two conjectures decoupled by fixing the exponents `4/3` and `4/5`.
Deficiency at least `2` gives two `k`-smooth terms `y = n - j < x = n - i` with `x - y < k`.
This is a pair of smooth numbers that are very close together:

* if `x` is large compared with `k` (`k ^ 3 < (log₂ x) ^ 4`), the pair `(y, x)` is one of the
  finitely many smooth near-collisions of `H1`, so `x`, and with it `n < 2 x`, is bounded;
* otherwise `log₂ n ≤ log₂ x + 1` is at most about `k ^ (3/4)`, and the height bound
  `log₂ n ≥ (k ^ 4 / c) ^ (1/5)` of `H2` bounds `k`:
  `k ^ 16 ≤ c ^ 4 (log₂ n) ^ 20 ≤ 16 ^ 5 c ^ 4 k ^ 15`.

Everything is stated with `Nat.log 2` (the floor of `log₂`), so `main` is pure arithmetic of
natural numbers.

* `H1` (smooth near-collisions): only finitely many pairs `0 < a < b` with
  `b - a < (log₂ b) ^ (4/3)` for which every prime factor of `a b` is below `(log₂ b) ^ (4/3)`.
  It follows from the strong form `κ₀ = 3/2` of the xyz conjecture of Lagarias and
  Soundararajan (J. Théor. Nombres Bordeaux 23 (2011), 209–234, §1.2). Divide `a`, `b - a`, `b`
  by `d = gcd(a, b) ≤ b - a`. This gives a primitive solution of `A + B = C` of height at least
  `b / (log₂ b) ^ (4/3)`, all of whose prime factors are below `(log₂ b) ^ (4/3)`, which is
  `(log H) ^ (4/3 + o(1))` and below `(log H) ^ (3/2 - ε)`. Each primitive solution comes from
  finitely many `d`. Heuristically the near-collision condition is weaker still: for the prime
  bound `(log X) ^ κ`, the expected number of such pairs in `[X, 2 X]` is
  `X ^ (1 - 2/κ + o(1))`, which tends to `0` for every `κ < 2`.
* `H2` (height forcing; Barreto's Conjecture B with exponent `4/5`): some `c` has
  `k ^ 4 ≤ c (log₂ n) ^ 5` for every exceptional `C(n, k)` of deficiency at least `2`. It follows
  from the target. By Erdős, Lacampagne and Selfridge (Math. Comp. 61 (1993), 215–224),
  positive deficiency forces `n ≪ 2 ^ k √k`; `H2` rules out the lower part
  `n < 2 ^ ((k ^ 4 / c) ^ (1/5))` of that window. There even exceptional `C(n, k)` of any
  deficiency are heuristically absent. By Lucas' theorem the `n` with `C(n, k)` free of primes
  `≤ k` have density `∏_{p ≤ k} ∏_j (1 - k_j / p)` (`k_j` the base-`p` digits of `k`). For
  `100 ≤ k ≤ 5000` its logarithm lies between `-1.56 k / log k` and `-0.95 k / log k`.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R2

open Erdos1093 Finset Nat

/-- Smooth near-collisions are finite: only finitely many pairs `0 < a < b` with
`(b - a) ^ 3 < (log₂ b) ^ 4` such that every prime factor `p` of `a b` has `p ^ 3 < (log₂ b) ^ 4`
(`log₂` is `Nat.log 2`). A consequence of the strong xyz conjecture of Lagarias and
Soundararajan. -/
def H1 : Prop :=
  {q : ℕ × ℕ | 0 < q.1 ∧ q.1 < q.2 ∧ (q.2 - q.1) ^ 3 < Nat.log 2 q.2 ^ 4 ∧
    ∀ p, p.Prime → p ∣ q.1 * q.2 → p ^ 3 < Nat.log 2 q.2 ^ 4}.Finite

/-- Height forcing: for some `c`, every exceptional `C(n, k)` (`2 k ≤ n`, every prime factor
above `k`) of deficiency at least `2` has `k ^ 4 ≤ c (log₂ n) ^ 5` (`log₂` is `Nat.log 2`). -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ k n : ℕ, 2 * k ≤ n → 1 < deficiency n k →
    (∀ p, p.Prime → p ∣ choose n k → k < p) → k ^ 4 ≤ c * Nat.log 2 n ^ 5

/-- Deficiency at least `2` gives two `k`-smooth terms `n - i`, `n - j` with `i < j < k`. -/
lemma two_smooth_terms {n k : ℕ} (hd : 1 < deficiency n k) :
    ∃ i j, i < j ∧ j < k ∧ n - i ∈ smoothNumbers (k + 1) ∧ n - j ∈ smoothNumbers (k + 1) := by
  unfold deficiency at hd
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hd
  have ha' := Finset.mem_filter.1 ha
  have hb' := Finset.mem_filter.1 hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, Finset.mem_range.1 hb'.1, ha'.2, hb'.2⟩
  · exact ⟨b, a, h, Finset.mem_range.1 ha'.1, hb'.2, ha'.2⟩

/-- `n < 2 x` gives `log₂ n ≤ log₂ x + 1`. -/
lemma log_le_log_add_one {n x : ℕ} (h : n < 2 * x) : Nat.log 2 n ≤ Nat.log 2 x + 1 := by
  have hx : x < 2 ^ (Nat.log 2 x).succ := Nat.lt_pow_succ_log_self (by norm_num) x
  have hn : n < 2 ^ (Nat.log 2 x + 2) := by
    calc n < 2 * x := h
      _ < 2 * 2 ^ (Nat.log 2 x).succ := by omega
      _ = 2 ^ (Nat.log 2 x + 2) := by rw [Nat.succ_eq_add_one]; ring
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  · have := Nat.log_lt_of_lt_pow (by omega) hn
    omega

/-- `a ^ 4 ≤ k ^ 3` forces `a ≤ k`. -/
lemma le_of_pow_four_le_pow_three {a k : ℕ} (h : a ^ 4 ≤ k ^ 3) : a ≤ k := by
  by_contra hlt
  replace hlt : k < a := Nat.lt_of_not_le hlt
  have h1 : k ^ 3 < a ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
  have h2 : a ^ 3 ≤ a ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- The arithmetic of the second case: `log₂ n ≤ log₂ x + 1`, `(log₂ x) ^ 4 ≤ k ^ 3` and
`k ^ 4 ≤ c (log₂ n) ^ 5` bound `k`. -/
lemma k_bound {k a b c : ℕ} (hb : b ≤ a + 1) (ha : a ^ 4 ≤ k ^ 3) (hk : k ^ 4 ≤ c * b ^ 5) :
    k ≤ 16 ^ 5 * c ^ 4 + c := by
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have hb5 : b ^ 5 ≤ 1 := by interval_cases b <;> simp
    have hk1 : k ^ 4 ≤ c := by
      calc k ^ 4 ≤ c * b ^ 5 := hk
        _ ≤ c * 1 := Nat.mul_le_mul_left c hb5
        _ = c := mul_one c
    have hkk : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    omega
  · have hba : b ≤ 2 * a := by omega
    have h4 : b ^ 4 ≤ 16 * k ^ 3 := by
      calc b ^ 4 ≤ (2 * a) ^ 4 := Nat.pow_le_pow_left hba 4
        _ = 16 * a ^ 4 := by ring
        _ ≤ 16 * k ^ 3 := Nat.mul_le_mul_left 16 ha
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · omega
    have h16 : k * k ^ 15 ≤ (c ^ 4 * 16 ^ 5) * k ^ 15 := by
      calc k * k ^ 15 = (k ^ 4) ^ 4 := by ring
        _ ≤ (c * b ^ 5) ^ 4 := Nat.pow_le_pow_left hk 4
        _ = c ^ 4 * (b ^ 4) ^ 5 := by ring
        _ ≤ c ^ 4 * (16 * k ^ 3) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 5)
        _ = (c ^ 4 * 16 ^ 5) * k ^ 15 := by ring
    have hkc : k ≤ c ^ 4 * 16 ^ 5 := le_of_mul_le_mul_right h16 (by positivity)
    calc k ≤ c ^ 4 * 16 ^ 5 := hkc
      _ = 16 ^ 5 * c ^ 4 := by ring
      _ ≤ 16 ^ 5 * c ^ 4 + c := Nat.le_add_right _ _

theorem main : H1 → H2 → type_of% @Erdos1093.erdos_1093.parts.ii := by
  intro h1 h2
  obtain ⟨c, hc⟩ := h2
  obtain ⟨⟨M1, M⟩, hM⟩ := h1.bddAbove
  obtain ⟨D, hD⟩ : ∃ D, 16 ^ 5 * c ^ 4 + c = D := ⟨_, rfl⟩
  refine ((Set.finite_Iic (M + D)).prod (Set.finite_Iic (2 * M + 2 ^ (M + D + 2)))).subset ?_
  rintro ⟨k, n⟩ hx
  have hx' : 2 * k ≤ n ∧ deficiency n k > 1 ∧ ∀ p, p.Prime → p ∣ choose n k → k < p := hx
  obtain ⟨hkn, hd, hC⟩ := hx'
  obtain ⟨i, j, hij, hjk, hxs, hys⟩ := two_smooth_terms hd
  have hprime : ∀ p, p.Prime → p ∣ (n - j) * (n - i) → p ≤ k := by
    intro p hp hpd
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · have := (mem_smoothNumbers'.1 hys) p hp h
      omega
    · have := (mem_smoothNumbers'.1 hxs) p hp h
      omega
  have hlog : Nat.log 2 n ≤ Nat.log 2 (n - i) + 1 := log_le_log_add_one (by omega)
  have hkey : k ^ 4 ≤ c * Nat.log 2 n ^ 5 := hc k n hkn hd hC
  simp only [Set.mem_prod, Set.mem_Iic]
  by_cases hA : k ^ 3 < Nat.log 2 (n - i) ^ 4
  · -- the pair `(n - j, n - i)` is one of the finitely many smooth near-collisions
    have hmem : (n - j, n - i) ∈ {q : ℕ × ℕ | 0 < q.1 ∧ q.1 < q.2 ∧
        (q.2 - q.1) ^ 3 < Nat.log 2 q.2 ^ 4 ∧
        ∀ p, p.Prime → p ∣ q.1 * q.2 → p ^ 3 < Nat.log 2 q.2 ^ 4} := by
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have hdiff : n - i - (n - j) ≤ k := by omega
        calc (n - i - (n - j)) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hdiff 3
          _ < Nat.log 2 (n - i) ^ 4 := hA
      · intro p hp hpd
        calc p ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (hprime p hp hpd) 3
          _ < Nat.log 2 (n - i) ^ 4 := hA
    have hxM : n - i ≤ M := (Prod.mk_le_mk.1 (hM hmem)).2
    have hnM : n ≤ 2 * M := by omega
    exact ⟨by omega, le_trans hnM (Nat.le_add_right _ _)⟩
  · -- `n - i` is small compared with `k`: then `H2` bounds `k`
    replace hA : Nat.log 2 (n - i) ^ 4 ≤ k ^ 3 := Nat.le_of_not_lt hA
    have hak : Nat.log 2 (n - i) ≤ k := le_of_pow_four_le_pow_three hA
    have hkD : k ≤ D := by
      rw [← hD]
      exact k_bound hlog hA hkey
    refine ⟨by omega, ?_⟩
    have hx2 : n - i < 2 ^ (Nat.log 2 (n - i)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    have hp1 : 2 ^ (Nat.log 2 (n - i)).succ ≤ 2 ^ (M + D + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp2 : 2 ^ (M + D + 2) = 2 * 2 ^ (M + D + 1) := by ring
    omega

end OMA.R_Erdos1093_erdos_1093_parts_ii_R2
