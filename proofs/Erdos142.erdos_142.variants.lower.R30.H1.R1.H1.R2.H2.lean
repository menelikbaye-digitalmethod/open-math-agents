import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2
import Mathlib

/-! Proof of `Erdos142.erdos_142.variants.lower.R30.H1.R1.H1.R2.H2`. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2_H2

open Filter Real

private theorem main_proof :
    ∀ N : ℕ, 0 < N → ∀ (T : Finset ℕ) (f : ℕ → ℕ),
      (∀ x ∈ Finset.Icc 1 N, f x ∈ T) →
      ∃ (U : Finset ℕ) (g : ℕ → ℕ), U.card ≤ 2 * T.card ∧
        (∀ x < 2 * N, g x ∈ U) ∧
        ∀ k b s : ℕ, 2 ≤ k → 0 < s → s < 2 * N →
          (∀ j < k, g ((b + j * s) % (2 * N)) = g (b % (2 * N))) →
          ∃ a d c : ℕ, 0 < d ∧ ∀ j < k,
            a + j * d ∈ Finset.Icc 1 N ∧ f (a + j * d) = c := by
  intro N hN T f hf
  let U : Finset ℕ := T.image (fun y => 2 * y) ∪ T.image (fun y => 2 * y + 1)
  let g : ℕ → ℕ := fun x => if x < N then 2 * f (x + 1) else 2 * f (x - N + 1) + 1
  refine ⟨U, g, ?_, ?_, ?_⟩
  · calc U.card ≤ (T.image (fun y => 2 * y)).card + (T.image (fun y => 2 * y + 1)).card :=
          Finset.card_union_le _ _
      _ ≤ T.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * T.card := by ring
  · intro x hx
    dsimp only [g, U]
    split_ifs with h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f (x + 1), hf (x + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f (x - N + 1), hf (x - N + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩)
  · intro k b s hk hs0 hs2N hmono
    let r : ℕ → ℕ := fun j => (b + j * s) % (2 * N)
    have hr0_eq : r 0 = b % (2 * N) := by simp [r]
    have hr_lt : ∀ j, r j < 2 * N := fun j => Nat.mod_lt _ (by omega)
    have hr_step : ∀ j, r (j + 1) = (r j + s) % (2 * N) := by
      intro j; dsimp only [r]
      rw [Nat.add_mul, one_mul, ← add_assoc, Nat.add_mod, Nat.mod_eq_of_lt hs2N]
    have hsame_half : ∀ j < k, (r j < N ↔ r 0 < N) := by
      intro j hj
      have hgj : g (r j) = g (r 0) := by rw [hr0_eq]; exact hmono j hj
      dsimp only [g] at hgj
      split_ifs at hgj with h1 h2 h2 <;> omega
    let x : ℕ → ℕ := fun j => if r 0 < N then r j else r j - N
    have hx_lt : ∀ j < k, x j < N := by
      intro j hj
      have hrj := hr_lt j
      have hh := hsame_half j hj
      dsimp only [x]
      split_ifs with h0 <;> omega
    have hf_eq : ∀ j < k, f (x j + 1) = f (x 0 + 1) := by
      intro j hj
      have hgj : g (r j) = g (r 0) := by rw [hr0_eq]; exact hmono j hj
      have hh := hsame_half j hj
      dsimp only [g, x] at hgj ⊢
      split_ifs at hgj ⊢ with h1 h2 h2 <;> omega
    by_cases hsN : s < N
    · have hlin : ∀ j < k, x j = x 0 + j * s := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hstep := hr_step j
          have hh0 := hsame_half j (by omega)
          have hh1 := hsame_half (j + 1) hj
          have hrj := hr_lt j
          have hstep_x : x (j + 1) = x j + s := by
            dsimp only [x]
            split_ifs with h0
            · have hlt : r j + s < 2 * N := by omega
              rw [Nat.mod_eq_of_lt hlt] at hstep
              exact hstep
            · have hlt : r j + s < 2 * N := by
                by_contra hge
                have hmod : (r j + s) % (2 * N) = r j + s - 2 * N := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hmod] at hstep
                omega
              rw [Nat.mod_eq_of_lt hlt] at hstep
              omega
          rw [hstep_x, hprev, Nat.add_mul, one_mul, add_assoc]
      refine ⟨x 0 + 1, s, f (x 0 + 1), hs0, fun j hj => ?_⟩
      have heq : x 0 + 1 + j * s = x j + 1 := by rw [hlin j hj]; omega
      rw [heq]
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by have := hx_lt j hj; omega⟩, hf_eq j hj⟩
    · by_cases hsEq : s = N
      · exfalso
        have hstep := hr_step 0
        simp only [zero_add] at hstep
        rw [hsEq] at hstep
        have hr0 := hr_lt 0
        have hh1 := hsame_half 1 (by omega)
        by_cases h0 : r 0 < N
        · rw [Nat.mod_eq_of_lt (by omega)] at hstep
          omega
        · have hmod : (r 0 + N) % (2 * N) = r 0 - N := by
            rw [Nat.mod_eq_sub_mod (by omega), show r 0 + N - 2 * N = r 0 - N by omega,
                Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hstep
          omega
      · let d := 2 * N - s
        have hd_pos : 0 < d := by omega
        have hd_lt : d < N := by omega
        have hdesc : ∀ j < k, x j + j * d = x 0 := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ih =>
            intro hj
            have hprev := ih (by omega)
            have hstep := hr_step j
            have hh0 := hsame_half j (by omega)
            have hh1 := hsame_half (j + 1) hj
            have hrj := hr_lt j
            have hstep_x : x (j + 1) + d = x j := by
              dsimp only [x]
              split_ifs with h0
              · have hge : d ≤ r j := by
                  by_contra hlt
                  rw [Nat.mod_eq_of_lt (by omega)] at hstep
                  omega
                have hmod : (r j + s) % (2 * N) = r j - d := by
                  rw [Nat.mod_eq_sub_mod (by omega), show r j + s - 2 * N = r j - d by omega,
                      Nat.mod_eq_of_lt (by omega)]
                rw [hmod] at hstep
                omega
              · have hmod : (r j + s) % (2 * N) = r j - d := by
                  rw [Nat.mod_eq_sub_mod (by omega), show r j + s - 2 * N = r j - d by omega,
                      Nat.mod_eq_of_lt (by omega)]
                rw [hmod] at hstep
                omega
            rw [Nat.add_mul, one_mul]
            omega
        refine ⟨x (k - 1) + 1, d, f (x 0 + 1), hd_pos, fun j hj => ?_⟩
        have h1 := hdesc (k - 1) (by omega)
        have h2 := hdesc (k - 1 - j) (by omega)
        have hsplit : (k - 1) * d = j * d + (k - 1 - j) * d := by
          rw [← Nat.add_mul, show j + (k - 1 - j) = k - 1 by omega]
        have heq : x (k - 1) + 1 + j * d = x (k - 1 - j) + 1 := by omega
        rw [heq]
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, by have := hx_lt (k - 1 - j) (by omega); omega⟩,
          hf_eq (k - 1 - j) (by omega)⟩

end OMA.P_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2_H2.main_proof
