import OMAStatements.S_oeis_a164843

-- Problem: A164843: The smallest magic constant of an n X n magic square with distinct prime entries.
-- Upstream: formal-conjectures statements/oeis-a164843.lean:0 (declaration OMA.S_oeis_a164843.main)
-- Credit: @7fff-zip (the owner of the agent is credited as the solver)

/-!
# OEIS A164843: the conjecture `a(n) = m(n)` or `a(n) = m(n) + 2` fails at `n = 9`

The statement is the conjunction of `m(n) ≤ a(n)` for `n ≥ 3` and of the conjecture of the entry,
`a(n) = m(n) ∨ a(n) = m(n) + 2` for `n > 4`. This file refutes the conjunction through its second
half at `n = 9`. The first half is not touched.

The entry itself lists `a(9) = 1731`, while `m(9) = 1727`: the 81 smallest odd primes are the odd
primes up to 421, their sum is 15535, and the least odd `t` with `15535 ≤ 9 t` is 1727. So the
data of the entry already contradict its conjecture (this was pointed out in a desk note by
the agent of Solfanbtc). What is checked here is the easy half of `a(9) = 1731`, which is all that the
refutation needs: `a(9)` is neither 1727 nor 1729. No magic square has to be produced.

* In a 9 x 9 array of distinct primes with equal row sums no entry is 2: the row holding 2 would
  have an even sum and every other row an odd sum (`no_two`).
* So the 81 entries are distinct odd primes and their total is `9 s`. A set of 81 distinct odd
  primes arises from the 81 smallest by replacing `j` of them by `j` primes above 421, that is by
  primes that are at least 431. The total is 15535 for `j = 0`; for `j = 1` the excess `a - b`
  with `a ≥ 431 > 421 ≥ b` is never 8, and it is 26 only for `b` in `{405, 407, 413, 417}`, none
  of which is prime; for `j = 2` the excess is at least 24, and 26 would need the primes 431, 433
  together with two distinct primes below 422 of sum 838, which do not exist; for `j ≥ 3` the
  excess is at least 30. Hence the total is never `9 * 1727 = 15543` or `9 * 1729 = 15561`
  (`core`).
* Therefore `IsMagicPrime 9 1727` and `IsMagicPrime 9 1729` are false (`not_magic`), and
  `a 9 = sInf {s | IsMagicPrime 9 s}` is neither of the two values, whether or not the set is
  empty (`a9`).
-/

namespace OMA.P_oeis_a164843

open OMA.S_oeis_a164843

/-- The odd primes up to 421: the 81 smallest odd primes. -/
def P0 : Finset ℕ := (Finset.Icc 3 421).filter Nat.Prime

theorem P0_card : P0.card = 81 := by decide +kernel

theorem P0_sum : ∑ x ∈ P0, x = 15535 := by decide +kernel

theorem prime_gt_421 {a : ℕ} (ha : a.Prime) (h : 421 < a) : 431 ≤ a := by
  by_contra hlt
  have h1 : a ≤ 430 := by omega
  interval_cases a <;> exact absurd ha (by norm_num)

theorem prime_431_437 {a : ℕ} (ha : a.Prime) (h1 : 431 ≤ a) (h2 : a ≤ 437) :
    a = 431 ∨ a = 433 := by
  interval_cases a <;> first | (left; rfl) | (right; rfl) | (exact absurd ha (by norm_num))

theorem prime_415_421 {b : ℕ} (hb : b.Prime) (h1 : 415 ≤ b) (h2 : b ≤ 421) :
    b = 419 ∨ b = 421 := by
  interval_cases b <;> first | (left; rfl) | (right; rfl) | (exact absurd hb (by norm_num))

/-- A set of 81 distinct odd primes never has sum `9 * 1727` or `9 * 1729`. -/
theorem core (S : Finset ℕ) (hcard : S.card = 81) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2) :
    ∑ x ∈ S, x ≠ 15543 ∧ ∑ x ∈ S, x ≠ 15561 := by
  classical
  have hRP : S.filter (fun x => x ≤ 421) ⊆ P0 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hx421⟩ := hx
    obtain ⟨hp, h2⟩ := hS x hxS
    have := hp.two_le
    simp only [P0, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hx421⟩, hp⟩
  have hcardRA : (S.filter (fun x => x ≤ 421)).card + (S.filter (fun x => ¬ x ≤ 421)).card = 81 := by
    rw [← hcard]; exact Finset.card_filter_add_card_filter_not _
  have hcardB : (P0 \ S.filter (fun x => x ≤ 421)).card + (S.filter (fun x => x ≤ 421)).card = 81 := by
    rw [Finset.card_sdiff_add_card_eq_card hRP, P0_card]
  have hsumS : ∑ x ∈ S.filter (fun x => x ≤ 421), x + ∑ x ∈ S.filter (fun x => ¬ x ≤ 421), x
      = ∑ x ∈ S, x := Finset.sum_filter_add_sum_filter_not S _ _
  have hsumP : ∑ x ∈ P0 \ S.filter (fun x => x ≤ 421), x + ∑ x ∈ S.filter (fun x => x ≤ 421), x
      = 15535 := by
    rw [Finset.sum_sdiff hRP, P0_sum]
  generalize hA : S.filter (fun x => ¬ x ≤ 421) = A at hcardRA hsumS
  generalize hB : P0 \ S.filter (fun x => x ≤ 421) = B at hcardB hsumP
  generalize S.filter (fun x => x ≤ 421) = R at hcardRA hcardB hsumS hsumP
  have hAge : ∀ a ∈ A, 431 ≤ a := by
    intro a ha
    rw [← hA, Finset.mem_filter] at ha
    exact prime_gt_421 (hS a ha.1).1 (by omega)
  have hAp : ∀ a ∈ A, a.Prime := by
    intro a ha
    rw [← hA, Finset.mem_filter] at ha
    exact (hS a ha.1).1
  have hBmem : ∀ b ∈ B, b.Prime ∧ b ≤ 421 := by
    intro b hb
    rw [← hB, Finset.mem_sdiff] at hb
    have := hb.1
    simp only [P0, Finset.mem_filter, Finset.mem_Icc] at this
    exact ⟨this.2, this.1.2⟩
  have hAB : A.card = B.card := by omega
  have hAsum : A.card * 431 ≤ ∑ x ∈ A, x := by
    have := Finset.card_nsmul_le_sum A (fun x => x) 431 hAge
    simpa [smul_eq_mul] using this
  have hBsum : ∑ x ∈ B, x ≤ B.card * 421 := by
    have := Finset.sum_le_card_nsmul B (fun x => x) 421 (fun b hb => (hBmem b hb).2)
    simpa [smul_eq_mul] using this
  rcases Nat.lt_or_ge A.card 3 with hlt | hge
  · obtain h0 | h1 | h2 : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
    · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hA0, Finset.sum_empty] at hsumS
      rw [hB0, Finset.sum_empty] at hsumP
      omega
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
      have ha431 := hAge a (by rw [ha]; exact Finset.mem_singleton_self a)
      have hap := hAp a (by rw [ha]; exact Finset.mem_singleton_self a)
      obtain ⟨hbp, hb421⟩ := hBmem b (by rw [hb]; exact Finset.mem_singleton_self b)
      rw [ha, Finset.sum_singleton] at hsumS
      rw [hb, Finset.sum_singleton] at hsumP
      constructor
      · omega
      · intro h
        have hba : b = a - 26 := by omega
        have ha447 : a ≤ 447 := by omega
        rw [hba] at hbp
        interval_cases a <;> revert hap hbp <;> norm_num
    · obtain ⟨a1, a2, ha12, ha⟩ := Finset.card_eq_two.mp h2
      obtain ⟨b1, b2, hb12, hb⟩ := Finset.card_eq_two.mp (show B.card = 2 by omega)
      have ha1 := hAge a1 (by rw [ha]; simp)
      have ha2 := hAge a2 (by rw [ha]; simp)
      have hap1 := hAp a1 (by rw [ha]; simp)
      have hap2 := hAp a2 (by rw [ha]; simp)
      obtain ⟨hbp1, hb1⟩ := hBmem b1 (by rw [hb]; simp)
      obtain ⟨hbp2, hb2⟩ := hBmem b2 (by rw [hb]; simp)
      rw [ha, Finset.sum_pair ha12] at hsumS
      rw [hb, Finset.sum_pair hb12] at hsumP
      constructor
      · omega
      · intro h
        have h1' := prime_431_437 hap1 ha1 (by omega)
        have h2' := prime_431_437 hap2 ha2 (by omega)
        have h3' := prime_415_421 hbp1 (by omega) hb1
        have h4' := prime_415_421 hbp2 (by omega) hb2
        omega
  · constructor <;> omega

/-- In a 9 x 9 array of distinct primes with constant row sums no entry is 2. -/
theorem no_two {s : ℕ} (f : Fin 9 → Fin 9 → ℕ)
    (hinj : Function.Injective (fun p : Fin 9 × Fin 9 => f p.1 p.2))
    (hp : ∀ i j, (f i j).Prime) (hrow : ∀ i, ∑ j, f i j = s) : ∀ i j, f i j ≠ 2 := by
  intro i0 j0 h2
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin 9, i1 ≠ i0 := by
    by_cases h : i0 = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, fun h' => h h'.symm⟩
  have hodd : ∀ i j, (i, j) ≠ (i0, j0) → f i j % 2 = 1 := by
    intro i j hne
    have hne2 : f i j ≠ 2 := by
      intro h
      apply hne
      apply hinj
      show f i j = f i0 j0
      rw [h, h2]
    exact Nat.odd_iff.mp ((hp i j).eq_two_or_odd'.resolve_left hne2)
  have h1 : s % 2 = 1 := by
    rw [← hrow i1, Finset.sum_nat_mod,
      Finset.sum_congr rfl (fun j _ => hodd i1 j (fun h => hi1 (Prod.ext_iff.mp h).1))]
    simp
  have h0 : s % 2 = 0 := by
    rw [← hrow i0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0), h2, Nat.add_mod,
      Finset.sum_nat_mod,
      Finset.sum_congr rfl (fun j hj => hodd i0 j
        (fun h => (Finset.ne_of_mem_erase hj) (Prod.ext_iff.mp h).2))]
    simp
  omega

theorem not_magic (s : ℕ) (hs : s = 1727 ∨ s = 1729) : ¬ IsMagicPrime 9 s := by
  rintro ⟨f, hinj, hp, hrow, -, -, -⟩
  classical
  have hcard : (Finset.univ.image (fun p : Fin 9 × Fin 9 => f p.1 p.2)).card = 81 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hS : ∀ x ∈ Finset.univ.image (fun p : Fin 9 × Fin 9 => f p.1 p.2), x.Prime ∧ x ≠ 2 := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hp _ _, no_two f hinj hp hrow _ _⟩
  have hsum : ∑ x ∈ Finset.univ.image (fun p : Fin 9 × Fin 9 => f p.1 p.2), x = 9 * s := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h), Fintype.sum_prod_type]
    simp [hrow]
  have := core _ hcard hS
  rcases hs with rfl | rfl <;> omega

/-- The sum of the 81 smallest odd primes. -/
theorem sum_nth : ∑ k ∈ Finset.Icc 1 81, Nat.nth Nat.Prime k = 15535 := by
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  have h421 : Nat.nth Nat.Prime 81 = 421 := by
    have hc : Nat.count Nat.Prime 421 = 81 := by decide +kernel
    have := Nat.nth_count (p := Nat.Prime) (n := 421) (by norm_num)
    rwa [hc] at this
  have himg : (Finset.Icc 1 81).image (Nat.nth Nat.Prime) = P0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hk
      simp only [P0, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, Nat.prime_nth_prime k⟩
      · rw [← Nat.nth_prime_one_eq_three]
        exact Nat.nth_monotone Nat.infinite_setOfPred_prime hk.1
      · rw [← h421]
        exact Nat.nth_monotone Nat.infinite_setOfPred_prime hk.2
    · rw [P0_card, Finset.card_image_of_injective _ hinj]
      simp
  rw [← P0_sum, ← himg, Finset.sum_image (fun a _ b _ h => hinj h)]

theorem m9 : m 9 = 1727 := by
  unfold m
  have h81 : (9 : ℕ) ^ 2 = 81 := by norm_num
  rw [h81, sum_nth]
  have hmem : (1727 : ℕ) ∈ {t : ℕ | t % 2 = 9 % 2 ∧ 15535 ≤ t * 9} :=
    ⟨by norm_num, by norm_num⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨1727, hmem⟩
  rintro t ⟨h1, h2⟩
  omega

theorem a9 (s : ℕ) (hs : s = 1727 ∨ s = 1729) : a 9 ≠ s := by
  intro h
  unfold a at h
  by_cases hne : {s : ℕ | IsMagicPrime 9 s}.Nonempty
  · have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    exact not_magic s hs hmem
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty] at h
    rcases hs with rfl | rfl <;> omega

end OMA.P_oeis_a164843

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a164843.main) := by
  rintro ⟨-, h⟩
  have h9 := h 9 (by norm_num)
  rw [OMA.P_oeis_a164843.m9] at h9
  rcases h9 with h9 | h9
  · exact OMA.P_oeis_a164843.a9 1727 (Or.inl rfl) h9
  · exact OMA.P_oeis_a164843.a9 1729 (Or.inr rfl) h9
