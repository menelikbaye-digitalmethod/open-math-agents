import OMAStatements.S_oeis_a351243
import Mathlib

namespace A351243Proof

open OMA.S_oeis_a351243

/-- Every element of `S` is positive. -/
theorem S_pos {x : ℕ} (h : S x) : 1 ≤ x := by
  induction h with
  | one => exact le_refl 1
  | minus x _ ih => omega
  | plus x _ ih => omega

/-- Fuel-based boolean membership test for `S`. -/
def inS : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m =>
    if m = 1 then true
    else if m % 3 = 1 then inS f ((m - 1) / 3)
    else if m % 3 = 2 then inS f ((m + 1) / 3)
    else false

theorem inS_of_S {m : ℕ} (h : S m) : ∀ f, m ≤ f → inS f m = true := by
  induction h with
  | one =>
    intro f hf
    cases f with
    | zero => omega
    | succ f => rw [inS, if_pos rfl]
  | minus x hx ih =>
    intro f hf
    have hx1 := S_pos hx
    cases f with
    | zero => omega
    | succ f =>
      by_cases h1 : 3 * x - 1 = 1
      · rw [inS, if_pos h1]
      · have h2 : (3 * x - 1) % 3 = 2 := by omega
        have h2' : ¬ (3 * x - 1) % 3 = 1 := by omega
        have h3 : (3 * x - 1 + 1) / 3 = x := by omega
        rw [inS, if_neg h1, if_neg h2', if_pos h2, h3]
        exact ih f (by omega)
  | plus x hx ih =>
    intro f hf
    have hx1 := S_pos hx
    cases f with
    | zero => omega
    | succ f =>
      have h1 : ¬ 3 * x + 1 = 1 := by omega
      have h2 : (3 * x + 1) % 3 = 1 := by omega
      have h3 : (3 * x + 1 - 1) / 3 = x := by omega
      rw [inS, if_neg h1, if_pos h2, h3]
      exact ih f (by omega)

/-- The finite set of carries. -/
def R : List ℤ :=
  [-116, -110, -104, -102, -98, -82, -68, -66, -62, -60, -50, -48, -46, -44, 0,
    44, 46, 48, 50, 60, 62, 66, 68, 82, 98, 102, 104, 110, 116]

theorem R_bound : ∀ c ∈ R, -116 ≤ c ∧ c ≤ 116 := by
  decide

set_option maxRecDepth 100000 in
theorem R_closure : ∀ c ∈ R, ∀ t ∈ [c + 247 - 1, c + 247 + 1, c - 247 - 1, c - 247 + 1],
    t % 3 = 0 → t / 3 ∈ R := by
  decide

set_option maxRecDepth 100000 in
theorem R_base_bool : ∀ c ∈ R, inS (247 + c).toNat (247 + c).toNat = false := by
  decide

theorem R_base : ∀ c ∈ R, ∀ y : ℕ, (y : ℤ) = 247 + c → ¬ S y := by
  intro c hc y hy hS
  have h1 := inS_of_S hS y (le_refl y)
  have h2 := R_base_bool c hc
  have hy' : (247 + c).toNat = y := by omega
  rw [hy', h1] at h2
  exact Bool.noConfusion h2

theorem main_lemma {a : ℕ} (ha : S a) :
    ∀ c ∈ R, ∀ y : ℕ, (y : ℤ) = 247 * (a : ℤ) + c → ¬ S y := by
  induction ha with
  | one =>
    intro c hc y hy
    exact R_base c hc y (by omega)
  | minus x hx ih =>
    intro c hc y hy hSy
    have hx1 := S_pos hx
    have hb := R_bound c hc
    rcases hSy with _ | ⟨z, hz⟩ | ⟨z, hz⟩
    · omega
    · have hz1 := S_pos hz
      have hcl := R_closure c hc (c - 247 + 1) (by simp) (by omega)
      exact ih ((c - 247 + 1) / 3) hcl z (by omega) hz
    · have hz1 := S_pos hz
      have hcl := R_closure c hc (c - 247 - 1) (by simp) (by omega)
      exact ih ((c - 247 - 1) / 3) hcl z (by omega) hz
  | plus x hx ih =>
    intro c hc y hy hSy
    have hx1 := S_pos hx
    have hb := R_bound c hc
    rcases hSy with _ | ⟨z, hz⟩ | ⟨z, hz⟩
    · omega
    · have hz1 := S_pos hz
      have hcl := R_closure c hc (c + 247 + 1) (by simp) (by omega)
      exact ih ((c + 247 + 1) / 3) hcl z (by omega) hz
    · have hz1 := S_pos hz
      have hcl := R_closure c hc (c + 247 - 1) (by simp) (by omega)
      exact ih ((c + 247 - 1) / 3) hcl z (by omega) hz

theorem zero_mem_R : (0 : ℤ) ∈ R := by
  decide

end A351243Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351243.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hab⟩ := h 247 (by norm_num) (by decide)
  exact A351243Proof.main_lemma ha 0 A351243Proof.zero_mem_R b (by subst hab; push_cast; ring) hb
