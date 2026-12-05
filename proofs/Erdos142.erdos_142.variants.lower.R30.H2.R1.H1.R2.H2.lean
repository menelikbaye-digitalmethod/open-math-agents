import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2
import Mathlib

/-! Proof of `Erdos142.erdos_142.variants.lower.R30.H2.R1.H1.R2.H2`. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2_H2

open Filter Real

private theorem main_proof :
    ∀ N k b s : ℕ, 2 ≤ k → 0 < s → s < 4*N+1 →
      (∀ j < k, (b+j*s) % (4*N+1) ∈ Finset.Icc 1 N) →
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, ∃ i < k, a+j*d = (b+i*s) % (4*N+1) := by
  intro N k b s hk hs0 hsM hmem
  let M : ℕ := 4 * N + 1
  have hNM : 2 * N < M := by omega
  let r : ℕ → ℕ := fun j => (b + j * s) % M
  have hr_bnd : ∀ j < k, 1 ≤ r j ∧ r j ≤ N := fun j hj => Finset.mem_Icc.mp (hmem j hj)
  have hr_step : ∀ j, r (j + 1) = (r j + s) % M := by
    intro j
    dsimp only [r]
    rw [Nat.add_mul, one_mul, ← add_assoc, Nat.add_mod, Nat.mod_eq_of_lt hsM]
  by_cases hsN : s < N
  · have hlin : ∀ j < k, r j = r 0 + j * s := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hlt : r j + s < M := by have := (hr_bnd j (by omega)).2; omega
        rw [hr_step j, Nat.mod_eq_of_lt hlt, hprev, Nat.add_mul, one_mul, add_assoc]
    exact ⟨r 0, s, hs0, fun j hj => ⟨j, hj, (hlin j hj).symm⟩⟩
  · by_cases hsHi : M - N < s
    · let d := M - s
      have hd_pos : 0 < d := by omega
      have hd_lt : d < N := by omega
      have hdesc : ∀ j < k, r j + j * d = r 0 := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hrbj := hr_bnd j (by omega)
          have hrbj1 := hr_bnd (j + 1) hj
          have hge : d ≤ r j := by
            by_contra hlt
            have hsum_lt : r j + s < M := by omega
            have hstep := hr_step j
            rw [Nat.mod_eq_of_lt hsum_lt] at hstep
            omega
          have hmod : (r j + s) % M = r j - d := by
            rw [Nat.mod_eq_sub_mod (by omega), show r j + s - M = r j - d by omega,
                Nat.mod_eq_of_lt (by omega)]
          have hstep := hr_step j
          rw [hmod] at hstep
          rw [hstep, Nat.add_mul, one_mul]
          omega
      refine ⟨r (k - 1), d, hd_pos, fun j hj => ?_⟩
      refine ⟨k - 1 - j, by omega, ?_⟩
      change r (k - 1) + j * d = r (k - 1 - j)
      have h1 := hdesc (k - 1) (by omega)
      have h2 := hdesc (k - 1 - j) (by omega)
      have hsplit : (k - 1) * d = j * d + (k - 1 - j) * d := by
        rw [← Nat.add_mul, show j + (k - 1 - j) = k - 1 by omega]
      omega
    · exfalso
      have hr0 := hr_bnd 0 (by omega)
      have hr1 := hr_bnd 1 (by omega)
      have hstep := hr_step 0
      simp only [zero_add] at hstep
      by_cases hlt : r 0 + s < M
      · rw [Nat.mod_eq_of_lt hlt] at hstep
        omega
      · have heq : r 0 + s = M := by omega
        rw [heq, Nat.mod_self] at hstep
        omega

end OMA.P_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2_H2.main_proof
