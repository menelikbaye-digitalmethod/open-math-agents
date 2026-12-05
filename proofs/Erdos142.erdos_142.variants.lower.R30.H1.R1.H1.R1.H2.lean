import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1.H2 := by
  intro N hN T f hf
  classical
  let U : Finset ℕ := T.image (fun c => 2 * c) ∪ T.image (fun c => 2 * c + 1)
  let g : ℕ → ℕ := fun x => if x < N then 2 * f (x + 1) else 2 * f (x - N + 1) + 1
  refine ⟨U, g, ?_, ?_, ?_⟩
  · calc U.card
        ≤ (T.image (fun c => 2 * c)).card + (T.image (fun c => 2 * c + 1)).card :=
          Finset.card_union_le _ _
      _ ≤ T.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * T.card := (two_mul T.card).symm
  · intro x hx
    dsimp only [U, g]
    split_ifs with hlt
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (hf (x + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (hf (x - N + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
  · intro k b s hk hs hs2N hconst
    let x : ℕ → ℕ := fun j => (b + j * s) % (2 * N)
    have hxj_lt (j : ℕ) : x j < 2 * N := Nat.mod_lt _ (by omega)
    have hgj (j : ℕ) (hj : j < k) : g (x j) = g (x 0) := by
      simpa [x] using hconst j hj
    have hhalf (j : ℕ) (hj : j < k) : (x j < N) ↔ (x 0 < N) := by
      have hm : g (x j) % 2 = g (x 0) % 2 := congrArg (· % 2) (hgj j hj)
      dsimp only [g] at hm
      split_ifs at hm <;> constructor <;> intro h <;> omega
    let y : ℕ → ℕ := fun j => if x 0 < N then x j + 1 else x j - N + 1
    have hy_mem (j : ℕ) (hj : j < k) : y j ∈ Finset.Icc 1 N := by
      have hh := hhalf j hj
      have hlt2 := hxj_lt j
      dsimp only [y]
      split_ifs with h0
      · have : x j < N := hh.mpr h0
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have : ¬ x j < N := fun h => h0 (hh.mp h)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hy_col (j : ℕ) (hj : j < k) : f (y j) = f (y 0) := by
      have heq := hgj j hj
      have hh := hhalf j hj
      dsimp only [g, y] at heq ⊢
      by_cases h0 : x 0 < N
      · have hxj : x j < N := hh.mpr h0
        rw [if_pos hxj, if_pos h0] at heq
        rw [if_pos h0, if_pos h0]
        omega
      · have hxj : ¬ x j < N := fun h => h0 (hh.mp h)
        rw [if_neg hxj, if_neg h0] at heq
        rw [if_neg h0, if_neg h0]
        omega
    have hx_step (j : ℕ) : x (j + 1) = (x j + s) % (2 * N) := by
      dsimp only [x]
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt hs2N]
    have hmod_cases (m : ℕ) (hm : m < 4 * N) :
        (m % (2 * N) = m ∧ m < 2 * N) ∨ (m % (2 * N) + 2 * N = m ∧ 2 * N ≤ m) := by
      by_cases h2 : m < 2 * N
      · left; exact ⟨Nat.mod_eq_of_lt h2, h2⟩
      · right
        have hge : 2 * N ≤ m := by omega
        have hlt' : m - 2 * N < 2 * N := by omega
        have hm_eq : m % (2 * N) = m - 2 * N :=
          (Nat.mod_eq_sub_mod hge).trans (Nat.mod_eq_of_lt hlt')
        exact ⟨by omega, hge⟩
    rcases lt_trichotomy s N with hs_lt | hs_eq | hs_gt
    · have hy_step (j : ℕ) (hj : j + 1 < k) : y (j + 1) = y j + s := by
        have hxs := hx_step j
        have hlt_j := hxj_lt j
        have hmc := hmod_cases (x j + s) (by omega)
        rw [← hxs] at hmc
        have hh0 := hhalf j (by omega)
        have hh1 := hhalf (j + 1) hj
        have hlt_j1 := hxj_lt (j + 1)
        dsimp only [y]
        split_ifs with h0
        · have : x j < N := hh0.mpr h0
          have : x (j + 1) < N := hh1.mpr h0
          rcases hmc with ⟨he, _⟩ | ⟨he, _⟩ <;> omega
        · have : ¬ x j < N := fun h => h0 (hh0.mp h)
          have : ¬ x (j + 1) < N := fun h => h0 (hh1.mp h)
          rcases hmc with ⟨he, _⟩ | ⟨he, _⟩ <;> omega
      have hy_add (j : ℕ) (hj : j < k) : y j = y 0 + j * s := by
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := ih (by omega)
          have h2 := hy_step j hj
          rw [Nat.succ_mul]
          omega
      refine ⟨y 0, s, f (y 0), hs, fun j hj => ?_⟩
      rw [← hy_add j hj]
      exact ⟨hy_mem j hj, hy_col j hj⟩
    · exfalso
      have hxs : x 1 = (x 0 + s) % (2 * N) := hx_step 0
      have hlt0 := hxj_lt 0
      have hlt1 := hxj_lt 1
      have hmc := hmod_cases (x 0 + s) (by omega)
      rw [← hxs] at hmc
      have hh1 := hhalf 1 (by omega)
      by_cases h0 : x 0 < N
      · have h1 : x 1 < N := hh1.mpr h0
        rcases hmc with ⟨he, hlt⟩ | ⟨he, hge⟩ <;> omega
      · have h1 : ¬ x 1 < N := fun h => h0 (hh1.mp h)
        rcases hmc with ⟨he, hlt⟩ | ⟨he, hge⟩ <;> omega
    · let d : ℕ := 2 * N - s
      have hd_pos : 0 < d := by omega
      have hy_step (j : ℕ) (hj : j + 1 < k) : y j = y (j + 1) + d := by
        have hxs := hx_step j
        have hlt_j := hxj_lt j
        have hlt_j1 := hxj_lt (j + 1)
        have hmc := hmod_cases (x j + s) (by omega)
        rw [← hxs] at hmc
        have hh0 := hhalf j (by omega)
        have hh1 := hhalf (j + 1) hj
        dsimp only [y, d]
        split_ifs with h0
        · have : x j < N := hh0.mpr h0
          have : x (j + 1) < N := hh1.mpr h0
          rcases hmc with ⟨he, _⟩ | ⟨he, _⟩ <;> omega
        · have : ¬ x j < N := fun h => h0 (hh0.mp h)
          have : ¬ x (j + 1) < N := fun h => h0 (hh1.mp h)
          rcases hmc with ⟨he, _⟩ | ⟨he, _⟩ <;> omega
      have hy_sub (j : ℕ) (hj : j < k) : y (k - 1 - j) = y (k - 1) + j * d := by
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := ih (by omega)
          have hidx : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
          have h2 := hy_step (k - 1 - (j + 1)) (by omega)
          rw [hidx] at h2
          rw [Nat.succ_mul]
          omega
      refine ⟨y (k - 1), d, f (y 0), hd_pos, fun j hj => ?_⟩
      rw [← hy_sub j hj]
      exact ⟨hy_mem (k - 1 - j) (by omega), hy_col (k - 1 - j) (by omega)⟩
