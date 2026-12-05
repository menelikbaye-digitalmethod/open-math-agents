import OMAStatements.S_mo_418864

-- Reduction mo-418864.R1 of Some variants of Artin's primitive root conjecture
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_418864_R1

open Filter
open OMA.S_mo_418864

private lemma closure_of_congruences (p : ℕ) [hp : Fact p.Prime] (a b : ℤ)
    (h : ∀ m : ℕ, ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ m]) :
    InClosure p a b := by
  unfold InClosure
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hZero : Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp')
  obtain ⟨m, hm⟩ := (hZero.eventually (gt_mem_nhds hε)).exists
  obtain ⟨k, hk⟩ := h m
  refine ⟨(a : ℚ_[p]) ^ k, ⟨(k : ℤ), by simp⟩, ?_⟩
  have hdvd := Int.modEq_iff_dvd.mp hk
  have hNorm := (Padic.norm_int_le_pow_iff_dvd (p := p) (b - a ^ k) m).2 hdvd
  rw [dist_eq_norm, ← Int.cast_pow, ← Int.cast_sub]
  exact hNorm.trans_lt (by simpa only [zpow_neg, zpow_natCast, inv_pow] using hm)

/-- Infinitely many primes admit one approximation at the exact depth of
the first nonzero Fermat-quotient digit of the base. -/
def H1 : Prop :=
  ∀ a b : ℤ, a ≠ -1 → ¬ IsSquare a → b ≠ 0 →
    {p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧
      ∃ s : ℕ, 0 < s ∧
        a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s] ∧
        ¬ a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ (s + 1)] ∧
        ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ s]}.Infinite

/-- Lift one approximation at the first nonzero Fermat-quotient digit
to approximations at arbitrary prime-power depth. -/
def H2 : Prop :=
  ∀ (a b : ℤ) (p s : ℕ), p.Prime → 2 < p → 0 < s →
    (¬ (p : ℤ) ∣ a) → (¬ (p : ℤ) ∣ b) →
    (a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s]) →
    (¬ a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ (s + 1)]) →
    (∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ s]) →
    ∀ m : ℕ, ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ m]

theorem main : H1 → H2 → type_of% @OMA.S_mo_418864.main := by
  intro hInf hLift a b ha hSquare hb
  apply (hInf a b ha hSquare hb).mono
  rintro p ⟨hp, hp2, hpa, hpb, s, hs, hFermat, hExact, hBase⟩
  let hpFact : Fact p.Prime := ⟨hp⟩
  let _ := hpFact
  exact ⟨hpFact, closure_of_congruences p a b
    (hLift a b p s hp hp2 hs hpa hpb hFermat hExact hBase)⟩

end OMA.R_mo_418864_R1
