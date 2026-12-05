import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @givanse
-- Independent proof via factorizations: the unitary divisors of n are exactly the numbers
-- ∏_{p ∈ T} p ^ v_p(n) for T ⊆ primeFactors n (compared prime by prime through `factorization`),
-- distinct T give distinct numbers, and Finset.prod_one_add expands ∏ (1 + p^e) over the subsets T.

namespace GBUnitary1052

/-- `n` restricted to the primes in `T`, as a number. -/
noncomputable def part (n : ℕ) (T : Finset ℕ) : ℕ := ∏ p ∈ T, p ^ n.factorization p

lemma part_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) : part n T ≠ 0 := by
  unfold part
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hp)).ne_zero

lemma part_factorization (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) (q : ℕ) :
    (part n T).factorization q = if q ∈ T then n.factorization q else 0 := by
  unfold part
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hp)).ne_zero),
    Finsupp.finsetSum_apply]
  have h : ∀ p ∈ T, (p ^ n.factorization p).factorization q =
      if p = q then n.factorization q else 0 := by
    intro p hp
    rw [(Nat.prime_of_mem_primeFactors (hT hp)).factorization_pow, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rfl
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']

lemma fac_ne_zero {n q : ℕ} (hq : q ∈ n.primeFactors) : n.factorization q ≠ 0 := by
  rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hq

lemma part_injOn (n : ℕ) :
    Set.InjOn (part n) (n.primeFactors.powerset : Set (Finset ℕ)) := by
  intro S hS T hT hST
  rw [Finset.mem_coe, Finset.mem_powerset] at hS hT
  ext q
  have h := congrArg (fun m => m.factorization q) hST
  simp only [part_factorization n S hS, part_factorization n T hT] at h
  by_cases hqS : q ∈ S <;> by_cases hqT : q ∈ T
  · exact iff_of_true hqS hqT
  · rw [if_pos hqS, if_neg hqT] at h; exact absurd h (fac_ne_zero (hS hqS))
  · rw [if_neg hqS, if_pos hqT] at h; exact absurd h.symm (fac_ne_zero (hT hqT))
  · exact iff_of_false hqS hqT

/-- Unitary divisors of `n` (including `n`). -/
def U (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))

lemma U_eq_image (n : ℕ) (hn : n ≠ 0) : U n = n.primeFactors.powerset.image (part n) := by
  ext d
  simp only [U, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hdn, -⟩, hcop⟩
    have hd0 : d ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hdn))
    refine ⟨d.primeFactors, Nat.primeFactors_mono hdn hn, ?_⟩
    refine Nat.eq_of_factorization_eq (part_ne_zero n _ (Nat.primeFactors_mono hdn hn)) hd0 ?_
    intro q
    rw [part_factorization n _ (Nat.primeFactors_mono hdn hn)]
    split_ifs with hq
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)
        (Nat.pos_of_ne_zero hd0)).ne'
      have hnot : ¬ q ∣ n / d := fun h =>
        hqp.one_lt.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hqd h))
      calc n.factorization q = (d * (n / d)).factorization q := by rw [Nat.mul_div_cancel' hdn]
        _ = d.factorization q := by
          rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    · symm; rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hq
  · rintro ⟨T, hT, rfl⟩
    have hp0 := part_ne_zero n T hT
    have hle : (part n T).factorization ≤ n.factorization := by
      intro q
      rw [part_factorization n T hT]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hdvd : part n T ∣ n := (Nat.factorization_le_iff_dvd hp0 hn).mp hle
    refine ⟨⟨hdvd, hn⟩, Nat.coprime_of_dvd fun k hk hkd hkq => ?_⟩
    have hq0 : n / part n T ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
        (Nat.pos_of_ne_zero hp0)).ne'
    have h1 := (hk.dvd_iff_one_le_factorization hp0).mp hkd
    have h2 := (hk.dvd_iff_one_le_factorization hq0).mp hkq
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply] at h2
    rw [part_factorization n T hT] at h1 h2
    split_ifs at h1 h2
    · omega
    · omega

lemma U_eq_insert (n : ℕ) (hn : 0 < n) : U n = insert n (Erdos1052.properUnitaryDivisors n) := by
  ext d
  simp only [U, Erdos1052.properUnitaryDivisors, Finset.mem_insert, Finset.mem_filter,
    Nat.mem_divisors, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hdn, hn0⟩, hcop⟩
    by_cases hd : d = n
    · exact Or.inl hd
    · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hdn hn, lt_of_le_of_ne (Nat.le_of_dvd hn hdn) hd⟩,
        hdn, hcop⟩
  · rintro (rfl | ⟨-, hdn, hcop⟩)
    · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
      rw [Nat.div_self hn]; exact Nat.coprime_one_right _
    · exact ⟨⟨hdn, hn.ne'⟩, hcop⟩

lemma sum_formula (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [add_comm, ← Finset.sum_insert (f := fun d => d) hnot, ← U_eq_insert n hn, U_eq_image n hn.ne',
    Finset.sum_image (part_injOn n), Finset.prod_one_add]
  rfl

theorem unitary_perfect_iff (n : ℕ) : Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨hn, ?_⟩
    rw [← sum_formula n hn, hs]; ring
  · rintro ⟨hn, hp⟩
    have := sum_formula n hn
    exact ⟨by omega, hn⟩

end GBUnitary1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1_H2_R1_H2_R1.H1 := GBUnitary1052.unitary_perfect_iff
