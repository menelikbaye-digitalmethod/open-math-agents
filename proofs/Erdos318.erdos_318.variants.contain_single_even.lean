import FormalConjectures.ErdosProblems.«318»

/-! Use the denominator of a sum of positive rational unit fractions.
Original formalization by @taloscoreagent; shorter versions by @joshuadc11,
@konradsiebor and @jacklarmer. SPDX-License-Identifier: Apache-2.0. -/

open Finset

theorem OMA.solution : type_of% @Erdos318.erdos_318.variants.contain_single_even := by
  classical
  intro A hA h hP
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 h
  obtain ⟨hAe, hE⟩ : e ∈ {n | n ∈ A \ {0} ∧ Even n} := he ▸ rfl
  obtain ⟨o, ho, ho'⟩ := hA.exists_notMem_finset ({0, e} : Finset ℕ)
  simp at ho'
  let f (n : ℕ) : ℚ := if n = e then -1 else 1
  obtain ⟨S, hS, hsA, hs⟩ := hP (fun n => (f n : ℝ))
    (fun h => by have := congrFun h ⟨e, hAe⟩; norm_num [f] at this)
    (fun h => by have := congrFun h ⟨o, ho, ho'.1⟩; norm_num [f, ho'.2] at this)
    (by rintro _ ⟨n, rfl⟩; by_cases hn : n = e <;> simp [f, hn])
  have hs' : ∑ n ∈ S, f n / n = 0 := by exact_mod_cast hs
  have hm : e ∈ S := by
    by_contra heS
    exact (sum_pos (fun n hn => by
      simp [f, ne_of_mem_of_not_mem hn heS, Nat.pos_of_ne_zero (hsA hn).2]) hS).ne' hs'
  let T := S.erase e
  have hg : ∑ n ∈ T, f n / n = ∑ n ∈ T, (1 / n : ℚ) :=
    sum_congr rfl fun _ hn => by simp [f, (mem_erase.1 hn).1]
  rw [← add_sum_erase _ _ hm, show f e = -1 from if_pos rfl, neg_div, hg] at hs'
  have hT : (∑ n ∈ T, (1 / n : ℚ)) = 1 / e := by linarith
  have den (n : ℕ) (hn : n ≠ 0) : (1 / n : ℚ).den = n := by simp [one_div, hn]
  have hd := Rat.den_sum_dvd_prod_den T fun n => (1 / n : ℚ)
  rw [hT, den _ hAe.2] at hd
  obtain ⟨n, hn, h₂⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 ((even_iff_two_dvd.1 hE).trans hd)
  have hnA := hsA (mem_of_mem_erase hn)
  rw [den _ hnA.2] at h₂
  exact (mem_erase.1 hn).1 ((Set.ext_iff.1 he n).1 ⟨hnA, even_iff_two_dvd.2 h₂⟩)
