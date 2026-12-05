import FormalConjectures.ErdosProblems.«983»

/-! Erdős and Straus's bound (1970, p. 139): keep all primes ≤ √n, split the primes in (√n, n]
into heavy (dividing ≥ 2 elements of A) and light (≤ 1), and choose π(√n) + 1 large primes
either all heavy or containing all heavy primes. -/

open Finset Erdos983 Nat
open scoped Nat.Prime

theorem OMA.solution : type_of% @Erdos983.erdos_983.variants.upper_bound := by
  intro n
  by_cases hn : π n ≤ 2 * π n.sqrt + 1
  · exact (erdos_983.variants.le_primeCounting (lt_succ_self _)).trans hn
  refine f_le fun A hA hcard => ?_
  let P := primesLE n.sqrt
  let B := primesLE n \ P
  let F p := A.filter (p ∈ primeFactors ·)
  let H := B.filter fun p => 2 ≤ #(F p)
  have hHB : H ⊆ B := filter_subset _ _
  have hP : #P = π n.sqrt := by simp [P]
  have hB : #B + #P = π n := by grind [primesLE_card_eq_primeCounting, primesLE_mono n.sqrt_le_self]
  obtain ⟨T, hTB, hTc, hT⟩ : ∃ T ⊆ B, #T = #P + 1 ∧ (T ⊆ H ∨ H ⊆ T) :=
    (le_total (#P + 1) #H).elim
      (fun h => (exists_subset_card_eq h).imp fun _ ⟨h, c⟩ => ⟨h.trans hHB, c, .inl h⟩)
      fun h => (exists_subsuperset_card_eq hHB h (by omega)).imp fun _ ⟨h1, h2, c⟩ => ⟨h2, c, .inr h1⟩
  refine ⟨P ∪ T, by have : P ∩ T = ∅ := by { ext; grind }; grind,
    fun _ _ => by grind [mem_primesLE], ?_⟩
  dsimp [numSmooth]
  set S := A.filter fun m => ∀ p ∈ m.primeFactors, p ∈ P ∪ T
  rcases hT with hTH | hHT
  · have hfac {m p q} (hm : m ∈ F q) (hq : q ∈ T) (hp : p ∈ m.primeFactors) : p ∈ P ∨ p = q := by
      by_contra h
      simp [F] at hm hp
      have := le_of_dvd (by omega)
        (Nat.Prime.dvd_mul_of_dvd_ne (by grind) hp.1 hm.2.1 hp.2.1 hm.2.2.1)
      have h1 : n.sqrt < p ∧ n.sqrt < q := by grind [mem_primesLE]
      have := Nat.mul_le_mul h1.1 h1.2
      grind [n.lt_succ_sqrt]
    have : #T * 2 ≤ #S :=
      (card_nsmul_le_sum _ _ 2 fun _ hp => (mem_filter.1 (hTH hp)).2).trans <|
        (card_biUnion fun _ _ _ hq _ => disjoint_left.2 fun _ hmp hmq =>
          by grind [hfac hmq hq (mem_filter.1 hmp).2]).symm.trans_le <|
        card_le_card <| biUnion_subset.2 fun _ hq _ hmq =>
          mem_filter.2 ⟨by grind, fun _ hp => by grind [hfac hmq hq hp]⟩
    omega
  · have : #(A \ S) ≤ #(B \ T) * 1 :=
      (card_le_card fun _ hm => by
        simp [S] at hm
        obtain ⟨p, _, hpm, _⟩ := hm.2 hm.1
        have := le_of_dvd (by omega) hpm
        exact mem_biUnion.2 ⟨p, by grind [mem_primesLE], by simp [F, *]⟩).trans <|
      (card_biUnion_le (t := F)).trans <| sum_le_card_nsmul _ _ 1 fun _ _ => by grind
    grind
