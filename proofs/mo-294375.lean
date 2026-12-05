import OMAStatements.S_mo_294375
import Mathlib

/-!
# Empty assassin of `M / Γ(M)` forces `Γ(M / Γ(M)) = 0`

Let `𝔪` be the maximal ideal and `N = M / Γ_𝔪(M)`. Suppose `y ∈ Γ_𝔪(N)` is nonzero and take the
least `n` with `𝔪^n y = 0`. Then `n = k + 1` (as `𝔪^0 y = 0` would give `y = 0`), and by
minimality some `r ∈ 𝔪^k` has `r y ≠ 0`. The annihilator of `r y` contains `𝔪` (because
`𝔪 r ⊆ 𝔪^(k+1)`) and contains no unit, so it equals `𝔪`. Hence `𝔪` is an associated prime of
`N`, against the hypothesis. The hypothesis that `𝔪` is the only prime is not used.
-/

open OMA.S_mo_294375 in
theorem OMA.solution : type_of% @OMA.S_mo_294375.main := by
  intro R _ _ _ hAss M _ _
  classical
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  by_contra hy0
  have hy' : ∃ n : ℕ, ∀ r ∈ IsLocalRing.maximalIdeal R ^ n, r • y = 0 := hy
  have hspec := Nat.find_spec hy'
  have hne : Nat.find hy' ≠ 0 := by
    intro h0
    rw [h0] at hspec
    apply hy0
    have h1 := hspec 1 (by simp)
    simpa using h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hnot := Nat.find_min hy' (m := k) (by omega)
  rw [hk] at hspec
  simp only [not_forall] at hnot
  obtain ⟨r, hr, hry⟩ := hnot
  have hmem : IsLocalRing.maximalIdeal R ∈
      Ass R (M ⧸ torsionSub (IsLocalRing.maximalIdeal R) M) := by
    refine ⟨(IsLocalRing.maximalIdeal.isMaximal R).isPrime, r • y,
      fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · rw [← mul_smul]
      apply hspec
      rw [Nat.succ_eq_add_one, pow_succ']
      exact Ideal.mul_mem_mul hs hr
    · by_contra hns
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hns
      exact hry ((hns.smul_eq_zero).mp hs)
  rw [hAss M] at hmem
  exact (Set.mem_empty_iff_false _).mp hmem
