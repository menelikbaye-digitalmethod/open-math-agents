import OMAStatements.S_arxiv_2207_00802

open Polynomial

private theorem contains_degreeLT {K : Type} [Field K] (S : Submodule K K[X])
    (n : ℕ) (h : ∀ i < n, (X : K[X])^i ∈ S) : degreeLT K n ≤ S := by
  classical
  rw [degreeLT_eq_span_X_pow, Submodule.span_le]
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  exact h i (Finset.mem_range.mp hi)

private theorem powers_invariant {K : Type} [Field K] (S : Submodule K K[X])
    (stable : ∀ p ∈ S, p.divX ∈ S) (d : ℕ) (p : K[X])
    (hp : p ∈ S) (hp0 : p ≠ 0) (hd : p.natDegree = d) :
    ∀ i ≤ d, (X : K[X])^i ∈ S := by
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    have hlow (i : ℕ) (hi : i < d) : (X : K[X])^i ∈ S := by
      have hd' : p.divX.natDegree = d - 1 := by
        rw [natDegree_divX_eq_natDegree_tsub_one, hd]
      have hne : p.divX ≠ 0 := by
        intro h
        have hh := congrArg natDegree (divX_eq_zero_iff.mp h)
        rw [hd, natDegree_C] at hh
        omega
      exact ih (d-1) (by omega) p.divX (stable p hp) hne hd' i (by omega)
    have herase : p.eraseLead ∈ S := by
      apply contains_degreeLT S d hlow
      apply mem_degreeLT.mpr
      simpa only [degree_eq_natDegree hp0, hd] using degree_eraseLead_lt hp0
    have hlead : monomial d p.leadingCoeff ∈ S := by
      have hs := S.sub_mem hp herase
      rw [← self_sub_monomial_natDegree_leadingCoeff, sub_sub_cancel, hd] at hs
      exact hs
    have hm := S.smul_mem p.leadingCoeff⁻¹ hlead
    have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    have htop : (X : K[X])^d ∈ S := by
      simpa [X_pow_eq_monomial, smul_monomial, smul_eq_mul, hc] using hm
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · exact hlow i hi
    · exact htop

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_00802.main := by
  intro K _ n S hSn stable
  classical
  have hdegree {p : K[X]} (hp : p ∈ S) (hp0 : p ≠ 0) : p.natDegree < n :=
    (natDegree_lt_iff_degree_lt hp0).mpr (mem_degreeLT.mp (hSn hp))
  suffices h : ∃ ℓ, ℓ ≤ n ∧ S = degreeLT K ℓ by
    obtain ⟨ℓ, hℓ, hS⟩ := h
    refine ⟨ℓ, ⟨hℓ, hS⟩, fun j hj => ?_⟩
    have he : degreeLT K j = degreeLT K ℓ := hj.2.symm.trans hS
    have hle (a b : ℕ) (hsub : degreeLT K a ≤ degreeLT K b) : a ≤ b := by
      by_contra! hlt
      have hp : (X : K[X])^b ∈ degreeLT K a := by
        rw [mem_degreeLT, degree_X_pow]
        exact_mod_cast hlt
      have hb := mem_degreeLT.mp (hsub hp)
      rw [degree_X_pow] at hb
      exact lt_irrefl _ hb
    exact (hle j ℓ he.le).antisymm (hle ℓ j he.ge)
  by_cases hnon : ∃ p : K[X], p ∈ S ∧ p ≠ 0
  · let P (i : ℕ) := ∃ p : K[X], p ∈ S ∧ p ≠ 0 ∧ p.natDegree = i
    let d := Nat.findGreatest P n
    obtain ⟨q, hq, hq0⟩ := hnon
    have hd : P d := Nat.findGreatest_spec (hdegree hq hq0).le ⟨q, hq, hq0, rfl⟩
    obtain ⟨p, hp, hp0, hpdeg⟩ := hd
    refine ⟨d+1, by rw [← hpdeg]; exact hdegree hp hp0, le_antisymm ?_ ?_⟩
    · intro f hf
      by_cases hf0 : f = 0
      · simpa [hf0] using (degreeLT K (d+1)).zero_mem
      · apply mem_degreeLT.mpr
        apply (natDegree_lt_iff_degree_lt hf0).mp
        exact Nat.lt_succ_of_le
          (Nat.le_findGreatest (hdegree hf hf0).le ⟨f, hf, hf0, rfl⟩)
    · apply contains_degreeLT
      intro i hi
      exact powers_invariant S stable d p hp hp0 hpdeg i (Nat.le_of_lt_succ hi)
  · refine ⟨0, Nat.zero_le _, le_antisymm ?_ ?_⟩
    · intro p hp
      have hp0 : p = 0 := by by_contra hn; exact hnon ⟨p, hp, hn⟩
      simpa [hp0] using (degreeLT K 0).zero_mem
    · exact contains_degreeLT S 0 (by omega)
