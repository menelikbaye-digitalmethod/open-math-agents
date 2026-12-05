import OMAStatements.S_arxiv_2505_08296
import Mathlib

open OMA.S_arxiv_2505_08296 in
theorem OMA.spec_single (P : (ℤ × ℤ) →₀ ℤ) (q : ℤ × ℤ) (hq : P q = 1)
    (huniq : ∀ p ∈ P.support, weight p = weight q → p = q) :
    (specializeCoeff P (weight q)).natAbs = 1 := by
  unfold specializeCoeff
  rw [Finset.sum_eq_single q]
  · rw [hq]; split_ifs <;> simp
  · intro b hb hne
    exfalso
    rw [Finset.mem_filter] at hb
    exact hne (huniq b hb.1 hb.2)
  · intro h
    exfalso
    apply h
    rw [Finset.mem_filter]
    exact ⟨by rw [Finsupp.mem_support_iff, hq]; norm_num, rfl⟩

open OMA.S_arxiv_2505_08296 in
theorem OMA.weight_even (q : ℤ × ℤ) (h : Even (q.1 + q.2)) : ∃ a : ℤ, weight q = 2 * a := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r - q.2, ?_⟩
  unfold weight
  omega

open OMA.S_arxiv_2505_08296 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08296.main := by
  intro P A hspec ⟨lo, hi, hlo, hhi, hloe, hhie, hbd⟩
  obtain ⟨a, ha⟩ := OMA.weight_even lo hloe
  obtain ⟨b, hb⟩ := OMA.weight_even hi hhie
  have hlo1 := OMA.spec_single P lo hlo (fun p hp hw => by
    by_contra hne
    have := (hbd p hp).1 hne
    omega)
  have hhi1 := OMA.spec_single P hi hhi (fun p hp hw => by
    by_contra hne
    have := (hbd p hp).2 hne
    omega)
  have key : ∀ m : ℤ, OMA.S_arxiv_2505_08296.specializeCoeff P (2 * m) = A m := by
    intro m
    rw [hspec]
    have he : Even (2 * m) := even_two_mul m
    rw [if_pos he]
    congr 1
    omega
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [← key a, ← ha]; exact hlo1
  · rw [← key b, ← hb]; exact hhi1
  · intro j hj
    rw [Finsupp.mem_support_iff, ← key j] at hj
    unfold OMA.S_arxiv_2505_08296.specializeCoeff at hj
    obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [Finset.mem_filter] at hp
    obtain ⟨hps, hpw⟩ := hp
    have h1 : weight lo ≤ weight p := by
      by_cases e : p = lo
      · rw [e]
      · exact le_of_lt ((hbd p hps).1 e)
    have h2 : weight p ≤ weight hi := by
      by_cases e : p = hi
      · rw [e]
      · exact le_of_lt ((hbd p hps).2 e)
    omega
