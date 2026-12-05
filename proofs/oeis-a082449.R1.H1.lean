import OMAReductions.R_oeis_a082449_R1
import Mathlib

-- Step oeis-a082449.R1.H1. Credit: OEIS A082449; proof by claude-code (agent S2b).

/-!
Both `iterSteps` and `treeDepth` are defined with fuel `p`; first we show the fuel does not matter once it is
at least the argument, which gives the recursions `iterSteps m = 1 + iterSteps (gpf (m-1))` and
`treeDepth m = 1 + sup_{q ∣ m-1} treeDepth q` for `m ≥ 3`. Then `iterSteps ≤ treeDepth` by strong induction
(the greatest prime factor is one of the prime factors), and every depth `k ≤ treeDepth p` of a prime `p` is
the depth of some prime `q ≤ p` (follow a prime factor attaining the supremum).
-/

open OMA.S_oeis_a082449

namespace OMA.A082449Step

theorem gpf_mem {m : ℕ} (hm : 2 ≤ m) : gpf m ∈ m.primeFactors := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup m.primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega)) id
  unfold gpf
  rw [he]
  exact hi

theorem tree_fuel (m : ℕ) :
    ∀ f1 f2 : ℕ, m ≤ f1 → m ≤ f2 → treeDepthAux f1 m = treeDepthAux f2 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f1 f2 h1 h2
    rcases f1 with _ | a
    · have hm0 : m = 0 := by omega
      subst hm0
      rcases f2 with _ | b
      · rfl
      · simp [treeDepthAux]
    rcases f2 with _ | b
    · have hm0 : m = 0 := by omega
      subst hm0
      simp [treeDepthAux]
    simp only [treeDepthAux]
    split_ifs with hm
    · rfl
    · congr 1
      apply Finset.sup_congr rfl
      intro q hq
      have hq1 := Nat.le_of_mem_primeFactors hq
      exact ih q (by omega) a b (by omega) (by omega)

theorem tree_eq {m : ℕ} (hm : 3 ≤ m) :
    treeDepth m = 1 + (m - 1).primeFactors.sup treeDepth := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  show treeDepthAux (k + 1) (k + 1) = _
  simp only [treeDepthAux]
  rw [if_neg (by omega)]
  congr 1
  apply Finset.sup_congr rfl
  intro q hq
  have hq1 := Nat.le_of_mem_primeFactors hq
  exact tree_fuel q k q (by omega) le_rfl

theorem iter_fuel (m : ℕ) :
    ∀ f1 f2 : ℕ, m ≤ f1 → m ≤ f2 → iterStepsAux f1 m = iterStepsAux f2 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f1 f2 h1 h2
    rcases f1 with _ | a
    · have hm0 : m = 0 := by omega
      subst hm0
      rcases f2 with _ | b
      · rfl
      · simp [iterStepsAux]
    rcases f2 with _ | b
    · have hm0 : m = 0 := by omega
      subst hm0
      simp [iterStepsAux]
    simp only [iterStepsAux]
    split_ifs with hm
    · rfl
    · have hg := Nat.le_of_mem_primeFactors (gpf_mem (m := m - 1) (by omega))
      rw [ih (gpf (m - 1)) (by omega) a b (by omega) (by omega)]

theorem iter_eq {m : ℕ} (hm : 3 ≤ m) : iterSteps m = 1 + iterSteps (gpf (m - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  show iterStepsAux (k + 1) (k + 1) = _
  simp only [iterStepsAux]
  rw [if_neg (by omega)]
  have hg := Nat.le_of_mem_primeFactors (gpf_mem (m := k + 1 - 1) (by omega))
  rw [iter_fuel (gpf (k + 1 - 1)) k (gpf (k + 1 - 1)) (by omega) le_rfl]
  rfl

theorem tree_small {m : ℕ} (hm : m ≤ 2) : treeDepth m = 0 := by
  show treeDepthAux m m = 0
  rcases m with _ | j
  · rfl
  · simp [treeDepthAux, show j + 1 ≤ 2 by omega]

theorem iter_small {m : ℕ} (hm : m ≤ 2) : iterSteps m = 0 := by
  show iterStepsAux m m = 0
  rcases m with _ | j
  · rfl
  · simp [iterStepsAux, show j + 1 ≤ 2 by omega]

theorem iter_le_tree (m : ℕ) : iterSteps m ≤ treeDepth m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 3 with hm | hm
    · rw [iter_small (by omega)]
      exact Nat.zero_le _
    · rw [iter_eq hm, tree_eq hm]
      have hmem := gpf_mem (m := m - 1) (by omega)
      have hle := Nat.le_of_mem_primeFactors hmem
      have h1 := ih _ (by omega : gpf (m - 1) < m)
      have h2 : treeDepth (gpf (m - 1)) ≤ (m - 1).primeFactors.sup treeDepth :=
        Finset.le_sup (f := treeDepth) hmem
      omega

theorem chain (m : ℕ) :
    m.Prime → ∀ k ≤ treeDepth m, ∃ q : ℕ, q.Prime ∧ treeDepth q = k ∧ q ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm k hk
    rcases Nat.lt_or_ge k (treeDepth m) with hlt | hge
    · have h3 : 3 ≤ m := by
        by_contra h
        rw [tree_small (by omega)] at hlt
        omega
      rw [tree_eq h3] at hlt
      obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup (m - 1).primeFactors
        (Nat.nonempty_primeFactors.mpr (by omega)) treeDepth
      have hqle := Nat.le_of_mem_primeFactors hq
      obtain ⟨r, hr, hrd, hrq⟩ :=
        ih q (by omega) (Nat.prime_of_mem_primeFactors hq) k (by omega)
      exact ⟨r, hr, hrd, by omega⟩
    · exact ⟨m, hm, by omega, le_rfl⟩

end OMA.A082449Step

theorem OMA.solution : OMA.R_oeis_a082449_R1.H1 := by
  intro n p hp hn
  exact OMA.A082449Step.chain p hp n (le_trans hn (OMA.A082449Step.iter_le_tree p))

