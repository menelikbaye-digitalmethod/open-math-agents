import OMAStatements.S_oeis_a250405
import Mathlib

-- Problem: A250405: numbers k such that the values of Euler phi on the divisors of k are pairwise
-- distinct and are exactly the proper divisors of k+1. Conjecture: the last term is 4294967295.
-- Upstream: formal-conjectures statements/oeis-a250405.lean:0 (declaration OMA.S_oeis_a250405.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. `4294967295 = 3 * 5 * 17 * 257 * 65537`, and adjoining a prime `p = 2 ^ a + 1` to `n`
doubles the set of totients of divisors: `{2 ^ i : i < a}` becomes `{2 ^ i : i < 2 * a}`. So the
totients of the 32 divisors are `2 ^ 0, ..., 2 ^ 31`, the proper divisors of `2 ^ 32`.

Conversely let `k` be a term. The totients of its divisors are pairwise distinct, so `k` is odd
(`phi 1 = phi 2`). A proper divisor of `k + 1` other than 1 is `phi d` with `d > 2`, hence even, so
`k + 1 = 2 ^ a`, every `phi d` with `d ∣ k` is a power of two, and `k` has `a` divisors. Then `k` is
squarefree (`phi (p * p) = p * (p - 1)` is not a power of two for odd `p`), so `a` is a power of
two. If `a ≥ 64` then `641 ∣ 2 ^ 64 - 1 ∣ k`, but `phi 641 = 640` is not a power of two. So
`a ≤ 32`.
-/

namespace FermatTotientProof

open Finset OMA.S_oeis_a250405
open scoped Pointwise

/-- Adjoining a prime `p = 2 ^ a + 1` doubles the set of totients of divisors. -/
lemma img_step (n p a : ℕ) (hp : p.Prime) (hn : ¬ p ∣ n)
    (h : n.divisors.image Nat.totient = (range a).image (2 ^ ·)) (hpa : p - 1 = 2 ^ a) :
    (n * p).divisors.image Nat.totient = (range (2 * a)).image (2 ^ ·) := by
  have hd : (n * p).divisors = n.divisors ∪ n.divisors.image (· * p) := by
    rw [Nat.divisors_mul, hp.divisors]
    ext x
    simp only [Finset.mem_mul, mem_insert, mem_singleton, mem_union, mem_image]
    constructor
    · rintro ⟨y, hy, z, (rfl | rfl), rfl⟩
      · left
        rwa [mul_one]
      · right
        exact ⟨y, hy, rfl⟩
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨x, hx, 1, Or.inl rfl, mul_one x⟩
      · exact ⟨y, hy, p, Or.inr rfl, rfl⟩
  have hφ : ∀ e ∈ n.divisors, Nat.totient (e * p) = Nat.totient e * 2 ^ a := by
    intro e he
    have hcop : Nat.Coprime e p :=
      Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hpe =>
        hn (hpe.trans (Nat.dvd_of_mem_divisors he)))
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, hpa]
  have h2 : (n.divisors.image (· * p)).image Nat.totient
      = (range a).image (fun i => 2 ^ i * 2 ^ a) := by
    have h3 : (n.divisors.image (· * p)).image Nat.totient
        = (n.divisors.image Nat.totient).image (· * 2 ^ a) := by
      ext x
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        exact ⟨_, ⟨e, he, rfl⟩, (hφ e he).symm⟩
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        exact ⟨_, ⟨e, he, rfl⟩, hφ e he⟩
    rw [h3, h, image_image]
    rfl
  rw [hd, image_union, h, h2]
  ext x
  simp only [mem_union, mem_image, mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨i + a, by omega, pow_add 2 i a⟩
  · rintro ⟨i, hi, rfl⟩
    rcases lt_or_ge i a with h1 | h1
    · exact Or.inl ⟨i, h1, rfl⟩
    · refine Or.inr ⟨i - a, by omega, ?_⟩
      rw [← pow_add]
      congr 1
      omega

lemma card_step (n p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ n) :
    (n * p).divisors.card = 2 * n.divisors.card := by
  have hcop : Nat.Coprime n p :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  rw [hcop.card_divisors_mul, hp.divisors, card_pair hp.one_lt.ne, mul_comm]

lemma img32 : (4294967295 : ℕ).divisors.image Nat.totient = (range 32).image (2 ^ ·) := by
  have h0 : (1 : ℕ).divisors.image Nat.totient = (range 1).image (2 ^ ·) := by decide
  have h1 := img_step 1 3 1 (by norm_num) (by norm_num) h0 (by norm_num)
  have h2 := img_step (1 * 3) 5 (2 * 1) (by norm_num) (by norm_num) h1 (by norm_num)
  have h3 := img_step (1 * 3 * 5) 17 (2 * (2 * 1)) (by norm_num) (by norm_num) h2 (by norm_num)
  have h4 := img_step (1 * 3 * 5 * 17) 257 (2 * (2 * (2 * 1))) (by norm_num) (by norm_num) h3
    (by norm_num)
  have h5 := img_step (1 * 3 * 5 * 17 * 257) 65537 (2 * (2 * (2 * (2 * 1)))) (by norm_num)
    (by norm_num) h4 (by norm_num)
  have e : 1 * 3 * 5 * 17 * 257 * 65537 = 4294967295 := by norm_num
  have e2 : 2 * (2 * (2 * (2 * (2 * 1)))) = 32 := by norm_num
  rw [e, e2] at h5
  exact h5

lemma card32 : (4294967295 : ℕ).divisors.card = 32 := by
  have h1 := card_step 1 3 (by norm_num) (by norm_num)
  have h2 := card_step (1 * 3) 5 (by norm_num) (by norm_num)
  have h3 := card_step (1 * 3 * 5) 17 (by norm_num) (by norm_num)
  have h4 := card_step (1 * 3 * 5 * 17) 257 (by norm_num) (by norm_num)
  have h5 := card_step (1 * 3 * 5 * 17 * 257) 65537 (by norm_num) (by norm_num)
  have e : 1 * 3 * 5 * 17 * 257 * 65537 = 4294967295 := by norm_num
  rw [e] at h5
  rw [h5, h4, h3, h2, h1, Nat.divisors_one, card_singleton]

lemma term32 : T 4294967295 := by
  unfold T
  refine ⟨by norm_num, ?_⟩
  have hinj : Set.InjOn Nat.totient ((4294967295 : ℕ).divisors : Set ℕ) := by
    rw [← card_image_iff, img32, card32,
      card_image_of_injective _ (Nat.pow_right_injective (le_refl 2)), card_range]
  rw [← image_val_of_injOn hinj, img32]
  have e : (4294967295 : ℕ) + 1 = 2 ^ 32 := by norm_num
  rw [e, Nat.properDivisors_prime_pow Nat.prime_two, map_eq_image]
  rfl

lemma bound (k : ℕ) (hT : T k) : k ≤ 4294967295 := by
  obtain ⟨hk, hm⟩ := hT
  have hk0 : k ≠ 0 := hk.ne'
  have hnd : (k.divisors.val.map Nat.totient).Nodup := by
    rw [hm]
    exact (Nat.properDivisors (k + 1)).nodup
  have hinj := (Multiset.nodup_map_iff_inj_on k.divisors.nodup).1 hnd
  have hodd : ¬ 2 ∣ k := by
    intro h2
    have := hinj 1 (by simp [hk0]) 2 (by simp [hk0, h2]) (by simp)
    omega
  have hmem : ∀ d, d ∣ k → Nat.totient d ∈ Nat.properDivisors (k + 1) := by
    intro d hd
    rw [← Finset.mem_val, ← hm, Multiset.mem_map]
    exact ⟨d, by simp [hd, hk0], rfl⟩
  have hmem' : ∀ m ∈ Nat.properDivisors (k + 1), ∃ d, d ∣ k ∧ Nat.totient d = m := by
    intro m hmm
    rw [← Finset.mem_val, ← hm, Multiset.mem_map] at hmm
    obtain ⟨d, hd, rfl⟩ := hmm
    exact ⟨d, Nat.dvd_of_mem_divisors (Finset.mem_def.2 hd), rfl⟩
  have hpow : ∀ {q : ℕ}, q.Prime → q ∣ k + 1 → q = 2 := by
    intro q hq hqk
    by_contra hq2
    have hqodd : ¬ 2 ∣ q := fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h).symm
    have hlt : q < k + 1 := by
      rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hqk) with h | h
      · exact h
      · exfalso
        apply hqodd
        rw [h]
        omega
    obtain ⟨d, hd, hdq⟩ := hmem' q (Nat.mem_properDivisors.2 ⟨hqk, hlt⟩)
    have hd0 : d ≠ 0 := fun h => hk0 (by
      rw [h] at hd
      exact Nat.eq_zero_of_zero_dvd hd)
    have hd2 : d ≠ 2 := fun h => hodd (h ▸ hd)
    rcases Nat.lt_or_ge 2 d with h | h
    · have h1 := Nat.totient_even h
      rw [hdq] at h1
      exact hqodd (even_iff_two_dvd.1 h1)
    · have hd1 : d = 1 := by omega
      rw [hd1, Nat.totient_one] at hdq
      exact hq.one_lt.ne hdq
  have hk1 : k + 1 = 2 ^ (k + 1).primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero k) hpow
  set a := (k + 1).primeFactorsList.length with ha
  have htwo : ∀ d, d ∣ k → ∃ i, Nat.totient d = 2 ^ i := by
    intro d hd
    have h1 := (Nat.mem_properDivisors.1 (hmem d hd)).1
    rw [hk1] at h1
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
    exact ⟨i, hi⟩
  have hcard : k.divisors.card = a := by
    have h1 := congrArg Multiset.card hm
    rw [Multiset.card_map, Finset.card_val, Finset.card_val, hk1,
      Nat.properDivisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range] at h1
    exact h1
  have hsq : Squarefree k := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    obtain ⟨i, hi⟩ := htwo (p * p) hpp
    have h1 : Nat.totient (p * p) = p * (p - 1) := by
      rw [← pow_two, Nat.totient_prime_pow hp (by norm_num)]
      simp
    have h2 : p ∣ 2 ^ i := by
      rw [← hi, h1]
      exact Dvd.intro _ rfl
    have h3 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)
    have h4 : p ∣ k := (Dvd.intro p rfl).trans hpp
    rw [h3] at h4
    exact hodd h4
  have hpow2 : a = 2 ^ k.primeFactors.card := by
    rw [← hcard, Nat.card_divisors hk0]
    refine Finset.prod_eq_pow_card fun p hp => ?_
    have h1 := hsq.natFactorization_le_one p
    have h2 : 0 < k.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk0
        (Nat.dvd_of_mem_primeFactors hp)
    show k.factorization p + 1 = 2
    omega
  have hr : k.primeFactors.card ≤ 5 := by
    by_contra hr
    have h64 : 2 ^ 6 ∣ a := by
      rw [hpow2]
      exact pow_dvd_pow 2 (by omega)
    have h1 : 2 ^ 2 ^ 6 - 1 ∣ 2 ^ a - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 h64
    have h2 : 641 ∣ 2 ^ 2 ^ 6 - 1 := by norm_num
    have h3 : 641 ∣ k := by
      have hk2 : k = 2 ^ a - 1 := by omega
      rw [hk2]
      exact h2.trans h1
    obtain ⟨i, hi⟩ := htwo 641 h3
    rw [Nat.totient_prime (by norm_num)] at hi
    have h5 : 5 ∣ 2 ^ i := ⟨128, by omega⟩
    have h6 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h5
    omega
  have ha32 : a ≤ 32 := by
    rw [hpow2]
    calc 2 ^ k.primeFactors.card ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hr
      _ = 32 := by norm_num
  have h7 : 2 ^ a ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) ha32
  have e : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  omega

end FermatTotientProof

theorem OMA.solution : type_of% @OMA.S_oeis_a250405.main :=
  ⟨FermatTotientProof.term32, FermatTotientProof.bound⟩
