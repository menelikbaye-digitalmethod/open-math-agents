import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-! # A one-variable test for the exponent-19 family

For a given 2-adic exponent, the unitary divisor numerator determines every
other simple prime factor. Start from its prime divisors outside the core and
iterate the eligible divisors of their shifts. The binary length of the
numerator bounds the number of rounds even when the support size is unknown.
The residual problems concern zeros of an explicit integer balance for the
Fermat-type exponents and the exponents with an odd divisor greater than one.
The core balance is imported from the ancestor reduction by @adammcarter.
-/

-- Credit: @hkvst
-- uses note #200044
-- uses note #199630

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2

private theorem smaller_supplier {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp3 : 3 ≤ p) (hd : p ∣ 1 + q) : p < q ∧ 2 * (p - 1) ≤ q - 1 := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp only [Nat.mul_one] at hk
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hq
    omega
  have h := Nat.mul_le_mul_left p (by omega : 2 ≤ k)
  omega

/-- For any feasible support, the iterated construction recovers it exactly.
This holds for an arbitrary positive core numerator and denominator. -/
theorem reconstruct {u b : ℕ} {S : Finset ℕ} (hu : 0 < u)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 * b ∧ 3 ≤ p ∧ p ≤ u)
    (bal : u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q) :
    let seed := u.primeFactors.filter (fun p => ¬ p ∣ 2 * b)
    let next := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (1 + q).primeFactors.filter (fun p => ¬ p ∣ 2 * b ∧ p < q))
    next^[Nat.log 2 u + 1] seed = S := by
  intro seed next
  have force {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ 2 * b)
      (hd : p ∣ u * ∏ q ∈ S, (1 + q)) : p ∈ S := by
    rw [bal] at hd
    have hprod := (hp.dvd_mul.mp hd).resolve_left hn
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp hpq]
  have seed_sub : seed ⊆ S := by
    intro p h
    obtain ⟨hpf,hn⟩ := Finset.mem_filter.mp h
    exact force (Nat.prime_of_mem_primeFactors hpf) hn ((Nat.dvd_of_mem_primeFactors hpf).mul_right _)
  have extend (T : Finset ℕ) (hT : T ⊆ S) : next T ⊆ S := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hT h
    obtain ⟨q, hq, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hpf, hn, _⟩ := Finset.mem_filter.mp h
    exact force (Nat.prime_of_mem_primeFactors hpf) hn
      (((Nat.dvd_of_mem_primeFactors hpf).trans (Finset.dvd_prod_of_mem (fun r => 1 + r) (hT hq))).mul_left _)
  have all_sub (i : ℕ) : next^[i] seed ⊆ S := by
    induction i with
    | zero => exact seed_sub
    | succ i ih => rw [Function.iterate_succ_apply']; exact extend _ ih
  have incl (i : ℕ) : seed ⊆ next^[i] seed := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans Finset.subset_union_left
  have reach (i : ℕ) : ∀ p ∈ S, u ≤ 2 ^ i * (p - 1) → p ∈ next^[i] seed := by
    induction i with
    | zero =>
      intro p hp h
      have ⟨_, _, h3, hle⟩ := hS p hp
      simp only [pow_zero, one_mul] at h
      omega
    | succ i ih =>
      intro p hp hlevel
      obtain ⟨hp', hn, hp3, _⟩ := hS p hp
      by_cases hpu : p ∣ u
      · exact incl _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp', hpu, hu.ne'⟩, hn⟩)
      have hright : p ∣ (2 * b) * ∏ q ∈ S, q := (Finset.dvd_prod_of_mem id hp).mul_left _
      rw [← bal] at hright
      obtain ⟨q, hq, hd⟩ := (hp'.prime.dvd_finsetProd_iff (fun q => 1 + q)).mp
        ((hp'.dvd_mul.mp hright).resolve_left hpu)
      obtain ⟨hq', _, hq3, _⟩ := hS q hq
      obtain ⟨hlt, hdbl⟩ := smaller_supplier (hp'.odd_of_ne_two (by omega))
        (hq'.odd_of_ne_two (by omega)) hp3 hd
      have hlevel' : u ≤ 2 ^ i * (q - 1) := calc
        u ≤ 2 ^ (i + 1) * (p - 1) := hlevel
        _ = 2 ^ i * (2 * (p - 1)) := by rw [pow_succ, mul_assoc]
        _ ≤ 2 ^ i * (q - 1) := Nat.mul_le_mul_left _ hdbl
      rw [Function.iterate_succ_apply']
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨q, ih q hq hlevel',
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp', hd, by omega⟩, hn, hlt⟩⟩))
  apply Finset.Subset.antisymm (all_sub _)
  intro p hp
  have hp3 := (hS p hp).2.2.1
  have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  exact reach _ p hp (hpow.le.trans (Nat.le_mul_of_pos_right _ (by omega)))

private theorem canonical_members (u b : ℕ) (i : ℕ) :
    let seed := u.primeFactors.filter (fun p => ¬ p ∣ 2 * b)
    let next := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (1 + q).primeFactors.filter (fun p => ¬ p ∣ 2 * b ∧ p < q))
    ∀ p ∈ next^[i] seed, p.Prime ∧ ¬ p ∣ 2 * b ∧ 3 ≤ p ∧ p ≤ u := by
  intro seed next
  have heligible {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ 2 * b) : 3 ≤ p := by
    have hp2 : p ≠ 2 := by rintro rfl; exact hn (dvd_mul_right _ _)
    have := hp.two_le
    omega
  induction i with
  | zero =>
    intro p hp
    obtain ⟨hpf, hn⟩ := Finset.mem_filter.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hpf
    exact ⟨hp', hn, heligible hp' hn, Nat.le_of_mem_primeFactors hpf⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ih p hp
    · obtain ⟨q, hq, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hpf, hn, hlt⟩ := Finset.mem_filter.mp hp
      have hp' := Nat.prime_of_mem_primeFactors hpf
      exact ⟨hp', hn, heligible hp' hn, hlt.le.trans (ih q hq).2.2.2⟩

private theorem support_le_numerator {u b : ℕ} {S : Finset ℕ} (hu : 0 < u)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (bal : u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q) :
    ∀ p ∈ S, p ≤ u := by
  intro p hp
  let m := S.max' ⟨p, hp⟩
  have hm : m ∈ S := Finset.max'_mem _ _
  obtain ⟨hmprime, hm3⟩ := hS m hm
  have hprod : m ∣ (2 * b) * ∏ q ∈ S, q := (Finset.dvd_prod_of_mem id hm).mul_left _
  rw [← bal] at hprod
  have hmu : m ∣ u := by
    rcases hmprime.dvd_mul.mp hprod with h | h
    · exact h
    obtain ⟨q, hq, hd⟩ := (hmprime.prime.dvd_finsetProd_iff (fun r => 1 + r)).mp h
    obtain ⟨hqprime, hq3⟩ := hS q hq
    have hlt := (smaller_supplier (hmprime.odd_of_ne_two (by omega))
      (hqprime.odd_of_ne_two (by omega)) hm3 hd).1
    exact ((Finset.le_max' S q hq).not_gt hlt).elim
  exact (Finset.le_max' S p hp).trans (Nat.le_of_dvd hu hmu)

/-- The scalar equality holds exactly when some eligible finite prime support
satisfies the balance. It therefore introduces no extraneous exponents at the
level of the kernel equation. -/
theorem exists_support_iff {u b : ℕ} (hu : 0 < u) :
    (∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 * b ∧ 3 ≤ p) ∧
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q) ↔
    let seed := u.primeFactors.filter (fun p => ¬ p ∣ 2 * b)
    let next := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (1 + q).primeFactors.filter (fun p => ¬ p ∣ 2 * b ∧ p < q))
    let C := next^[Nat.log 2 u + 1] seed
    u * (∏ q ∈ C, (1 + q)) = (2 * b) * ∏ q ∈ C, q := by
  constructor
  · rintro ⟨S, hS, bal⟩
    have leU := support_le_numerator hu (fun p hp => ⟨(hS p hp).1, (hS p hp).2.2⟩) bal
    have hC := reconstruct hu (fun p hp =>
      ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2, leU p hp⟩) bal
    dsimp only at hC ⊢
    rwa [hC]
  · dsimp only
    intro bal
    refine ⟨_, ?_, bal⟩
    intro p hp
    obtain ⟨hpr, hnb, h3, _⟩ := canonical_members u b (Nat.log 2 u + 1) p hp
    exact ⟨hpr, hnb, h3⟩

-- Powers of two, where the first variable factor of the numerator is a Fermat number.
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, (∃ j : ℕ, a = 2 ^ j) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 8, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397} : Finset ℕ),
      a % (2 * d) ≠ d) →
    let u := (2 ^ a + 1) * (1 + 3 ^ 19)
    let b := 2 ^ a * 3 ^ 19
    let seed := u.primeFactors.filter (fun p => ¬ p ∣ 2 * b)
    let next := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (1 + q).primeFactors.filter (fun p => ¬ p ∣ 2 * b ∧ p < q))
    let C := next^[Nat.log 2 u + 1] seed
    u * (∏ p ∈ C, (1 + p)) = (2 * b) * (∏ p ∈ C, p) → a ≤ A

-- Exponents of positive odd part greater than one.
def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 0 < a → (∀ j : ℕ, a ≠ 2 ^ j) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 8, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397} : Finset ℕ),
      a % (2 * d) ≠ d) →
    let u := (2 ^ a + 1) * (1 + 3 ^ 19)
    let b := 2 ^ a * 3 ^ 19
    let seed := u.primeFactors.filter (fun p => ¬ p ∣ 2 * b)
    let next := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (1 + q).primeFactors.filter (fun p => ¬ p ∣ 2 * b ∧ p < q))
    let C := next^[Nat.log 2 u + 1] seed
    u * (∏ p ∈ C, (1 + p)) = (2 * b) * (∏ p ∈ C, p) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hiff he sieve1 sieve2 sieve3
  let a := padicValNat 2 n
  have ha : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hn0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hiff r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3pf (by norm_num) hs
  rw [he, ha] at E
  let u := (2 ^ a + 1) * (1 + 3 ^ 19)
  let b := 2 ^ a * 3 ^ 19
  have hu : 0 < u := by dsimp [u]; positivity
  have bal : u * (∏ p ∈ P, (1 + p)) = (2 * b) * ∏ p ∈ P, p := by
    change (2 ^ a + 1) * (1 + 3 ^ 19) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 19 * ∏ p ∈ P, p at E
    simpa only [u, b, Nat.add_comm 1, pow_succ, mul_assoc, mul_comm, mul_left_comm] using E
  have hprime : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ 2 * b ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨hpp, hp2⟩ := hP p hp
    have hp3 : p ≠ 3 := by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp hp).2
    have hnb : ¬ p ∣ 2 * b := by
      intro hd
      rcases hpp.dvd_mul.mp hd with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h)
      · rcases hpp.dvd_mul.mp h with h | h
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h))
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow h))
    have := hpp.two_le
    exact ⟨hpp, hnb, by omega⟩
  have scalar := (exists_support_iff hu).mp ⟨P, hprime, bal⟩
  by_cases h0 : a = 0
  · change a ≤ _
    omega
  by_cases hpow : ∃ j : ℕ, a = 2 ^ j
  · exact (hA a hpow sieve1 sieve2 sieve3 scalar).trans (le_max_left _ _)
  · exact (hB a (by omega) (fun j h => hpow ⟨j, h⟩) sieve1 sieve2 sieve3 scalar).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2
