import OMAReductions.R_oeis_a256388_R1

/-!
# Odd case of OEIS A256388

For odd `n` and any `p ∈ primesFor n`:
- `p > n ≥ 1` and `p - n` has `cardFactors (p - n) = 2`, so `p ≠ 2`, hence `p` is odd.
- Thus `p - n = 2 * a` and `p + n = 2 * b` with `a, b ≥ 1`, `cardFactors a = cardFactors b = 1`,
  so `a` and `b` are prime with `b - a = n` odd.
- The only pair of primes with odd difference has the smaller prime equal to `2`, so `a = 2`,
  `p = n + 4`, and `b = n + 2`, giving `T (n + 2)`.
Conversely, if `T (n + 2)` holds, then `n + 4 ∈ primesFor n`, so `primesFor n = {n + 4}` has
cardinality `1`.
-/

namespace OMA.OeisA256388H1

open OMA.S_oeis_a256388

private lemma prime_of_cardFactors_two_mul {a : ℕ} (ha : a ≠ 0)
    (h : ArithmeticFunction.cardFactors (2 * a) = 2) : a.Prime := by
  rw [ArithmeticFunction.cardFactors_mul (by norm_num) ha,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at h
  have h1 : ArithmeticFunction.cardFactors a = 1 := by omega
  rw [ArithmeticFunction.cardFactors_eq_one_iff_prime] at h1
  exact h1

private lemma mem_primesFor_odd_iff {n p : ℕ} (hn : Odd n) :
    p ∈ primesFor n ↔ p = n + 4 ∧ T (n + 2) := by
  constructor
  · rintro ⟨hp, hnp, hsub, hadd⟩
    have hn1 : 1 ≤ n := by rcases hn with ⟨k, rfl⟩; omega
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      have h1 : 2 - n = 1 := by omega
      rw [h1] at hsub
      simp at hsub
    have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
    obtain ⟨a, ha⟩ : Even (p - n) := by
      rcases hn with ⟨k, rfl⟩
      rcases hp_odd with ⟨j, rfl⟩
      exact ⟨j - k, by omega⟩
    obtain ⟨b, hb⟩ : Even (p + n) := by
      rcases hn with ⟨k, rfl⟩
      rcases hp_odd with ⟨j, rfl⟩
      exact ⟨j + k + 1, by omega⟩
    have ha_eq : p - n = 2 * a := by omega
    have hb_eq : p + n = 2 * b := by omega
    have ha_ne : a ≠ 0 := by omega
    have hb_ne : b ≠ 0 := by omega
    rw [ha_eq] at hsub
    rw [hb_eq] at hadd
    have ha_prime : a.Prime := prime_of_cardFactors_two_mul ha_ne hsub
    have hb_prime : b.Prime := prime_of_cardFactors_two_mul hb_ne hadd
    have hdiff : b = a + n := by omega
    have ha2 : a = 2 := by
      by_contra hne
      have ha_odd : Odd a := ha_prime.odd_of_ne_two hne
      have hb_even : Even b := by
        rw [hdiff]
        exact ha_odd.add_odd hn
      have hb2 : b = 2 := hb_prime.even_iff.mp hb_even
      have ha2' := ha_prime.two_le
      omega
    have hp_eq : p = n + 4 := by omega
    have hb_eq' : b = n + 2 := by omega
    refine ⟨hp_eq, ?_, ?_⟩
    · rwa [← hb_eq']
    · rwa [← hp_eq]
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h2, by omega, ?_, ?_⟩
    · have h4 : n + 4 - n = 2 * 2 := by omega
      rw [h4, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
        ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
    · have h2n : n + 4 + n = 2 * (n + 2) := by omega
      rw [h2n, ArithmeticFunction.cardFactors_mul (by norm_num) (by omega),
        ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
        ArithmeticFunction.cardFactors_apply_prime h1]

end OMA.OeisA256388H1

theorem OMA.solution : OMA.R_oeis_a256388_R1.H1 := by
  open OMA.S_oeis_a256388 OMA.OeisA256388H1 in
  intro n hn
  have hn1 : 1 ≤ n := by rcases hn with ⟨k, rfl⟩; omega
  constructor
  · rintro ⟨_, hcard⟩
    have hne : (primesFor n).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨p, hp⟩ := hne
    exact ((mem_primesFor_odd_iff hn).mp hp).2
  · intro hT
    refine ⟨hn1, ?_⟩
    have hset : primesFor n = {n + 4} := by
      ext p
      rw [mem_primesFor_odd_iff hn, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hT⟩⟩
    rw [hset, Set.ncard_singleton]
