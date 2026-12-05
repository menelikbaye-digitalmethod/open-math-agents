import OMAReductions.R_oeis_a391055_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Short kernel-checked orbits settle all inputs through 512 and all starts whose
second iterate enters that interval. -/
namespace OMA.R_oeis_a391055_R1_H1_R1
open OMA.S_oeis_a391055

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem batch0 (j : Fin 64) : ∃ k : ℕ, f^[k] (1 + j.val) = 2 := by
  let times : Array ℕ := #[1, 0, 2, 3, 1, 7, 5, 2, 6, 11, 4, 7, 2, 4, 7, 6, 3, 5, 6, 8, 1, 9, 6, 6, 7, 5, 12, 4, 5, 3, 10, 7, 2, 12, 3, 13, 6, 7, 11, 5, 11, 14, 3, 7, 4, 8, 9, 6, 7, 13, 5, 12, 2, 7, 3, 3, 4, 6, 10, 5, 7, 4, 7, 7]
  have verified : ∀ j : Fin 64, f^[times[j.val]!] (1 + j.val) = 2 := by
    decide +kernel
  exact ⟨times[j.val]!, verified j⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem batch1 (j : Fin 64) : ∃ k : ℕ, f^[k] (65 + j.val) = 2 := by
  let times : Array ℕ := #[6, 8, 8, 12, 3, 6, 8, 11, 5, 10, 5, 5, 6, 10, 4, 6, 8, 7, 2, 7, 1, 7, 9, 3, 9, 8, 13, 4, 6, 5, 3, 4, 6, 11, 7, 4, 7, 6, 11, 11, 5, 6, 7, 3, 12, 10, 8, 8, 4, 6, 4, 10, 5, 9, 10, 7, 3, 7, 7, 7, 10, 10, 13, 5]
  have verified : ∀ j : Fin 64, f^[times[j.val]!] (65 + j.val) = 2 := by
    decide +kernel
  exact ⟨times[j.val]!, verified j⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem batch2 (j : Fin 64) : ∃ k : ℕ, f^[k] (129 + j.val) = 2 := by
  let times : Array ℕ := #[7, 7, 8, 8, 2, 11, 6, 7, 12, 3, 7, 6, 3, 8, 4, 4, 13, 6, 4, 10, 6, 12, 12, 7, 7, 9, 7, 9, 11, 7, 7, 7, 5, 5, 6, 6, 11, 9, 7, 8, 14, 6, 8, 10, 3, 13, 6, 7, 7, 8, 9, 7, 4, 7, 5, 5, 8, 4, 7, 5, 9, 10, 12, 5]
  have verified : ∀ j : Fin 64, f^[times[j.val]!] (129 + j.val) = 2 := by
    decide +kernel
  exact ⟨times[j.val]!, verified j⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem batch3 (j : Fin 64) : ∃ k : ℕ, f^[k] (193 + j.val) = 2 := by
  let times : Array ℕ := #[6, 3, 6, 11, 7, 4, 7, 13, 13, 9, 8, 8, 5, 14, 9, 2, 12, 8, 5, 3, 2, 8, 7, 11, 7, 9, 10, 12, 3, 6, 9, 9, 3, 7, 11, 13, 4, 9, 9, 12, 6, 7, 4, 8, 10, 3, 6, 12, 5, 9, 6, 6, 7, 5, 3, 7, 4, 8, 6, 10, 7, 13, 8, 6]
  have verified : ∀ j : Fin 64, f^[times[j.val]!] (193 + j.val) = 2 := by
    decide +kernel
  exact ⟨times[j.val]!, verified j⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem batch4 (j : Fin 64) : ∃ k : ℕ, f^[k] (257 + j.val) = 2 := by
  let times : Array ℕ := #[7, 11, 7, 9, 6, 10, 5, 8, 8, 10, 5, 7, 8, 5, 7, 4, 12, 8, 11, 10, 3, 8, 8, 6, 6, 5, 4, 3, 8, 13, 13, 4, 11, 9, 7, 11, 5, 4, 8, 14, 10, 10, 9, 3, 5, 11, 3, 3, 5, 9, 5, 7, 6, 7, 8, 8, 10, 12, 4, 6, 4, 13, 5, 11]
  have verified : ∀ j : Fin 64, f^[times[j.val]!] (257 + j.val) = 2 := by
    decide +kernel
  exact ⟨times[j.val]!, verified j⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem batch5 (j : Fin 64) : ∃ k : ℕ, f^[k] (321 + j.val) = 2 := by
  let times : Array ℕ := #[6, 11, 7, 8, 8, 10, 10, 8, 7, 9, 9, 5, 2, 11, 14, 11, 7, 6, 14, 9, 1, 5, 12, 12, 7, 9, 8, 7, 9, 4, 11, 13, 3, 7, 12, 6, 9, 4, 5, 10, 8, 8, 13, 13, 13, 12, 6, 4, 4, 8, 8, 9, 6, 9, 4, 6, 5, 12, 9, 7, 3, 7, 7, 5]
  have verified : ∀ j : Fin 64, f^[times[j.val]!] (321 + j.val) = 2 := by
    decide +kernel
  exact ⟨times[j.val]!, verified j⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem batch6 (j : Fin 64) : ∃ k : ℕ, f^[k] (385 + j.val) = 2 := by
  let times : Array ℕ := #[4, 8, 3, 7, 6, 8, 14, 8, 11, 3, 11, 12, 7, 7, 12, 4, 4, 9, 5, 4, 7, 3, 10, 6, 6, 9, 10, 7, 11, 5, 10, 9, 11, 7, 7, 7, 5, 5, 14, 9, 6, 9, 8, 8, 7, 8, 12, 9, 3, 8, 7, 4, 12, 6, 5, 10, 10, 6, 7, 4, 8, 12, 8, 9]
  have verified : ∀ j : Fin 64, f^[times[j.val]!] (385 + j.val) = 2 := by
    decide +kernel
  exact ⟨times[j.val]!, verified j⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem batch7 (j : Fin 64) : ∃ k : ℕ, f^[k] (449 + j.val) = 2 := by
  let times : Array ℕ := #[8, 7, 15, 11, 4, 10, 13, 7, 6, 5, 3, 8, 4, 6, 8, 8, 10, 11, 7, 7, 5, 3, 8, 13, 9, 9, 11, 10, 10, 12, 4, 9, 7, 9, 6, 14, 3, 9, 4, 6, 7, 6, 9, 6, 7, 11, 11, 10, 7, 7, 8, 5, 10, 13, 13, 10, 10, 11, 11, 8, 13, 13, 11, 3]
  have verified : ∀ j : Fin 64, f^[times[j.val]!] (449 + j.val) = 2 := by
    decide +kernel
  exact ⟨times[j.val]!, verified j⟩


private theorem bounded_orbit (x : ℕ) (hlo : 1 ≤ x) (hhi : x ≤ 512) :
    ∃ k : ℕ, f^[k] x = 2 := by
  let q := (x - 1) / 64
  let j : Fin 64 := ⟨(x - 1) % 64, Nat.mod_lt _ (by decide)⟩
  have hq : q < 8 := by dsimp [q]; omega
  have hx : x = 1 + 64 * q + j.val := by dsimp [q,j]; omega
  revert hx
  interval_cases q
  · intro hx
    exact hx.symm ▸ batch0 j
  · intro hx
    exact hx.symm ▸ batch1 j
  · intro hx
    exact hx.symm ▸ batch2 j
  · intro hx
    exact hx.symm ▸ batch3 j
  · intro hx
    exact hx.symm ▸ batch4 j
  · intro hx
    exact hx.symm ▸ batch5 j
  · intro hx
    exact hx.symm ▸ batch6 j
  · intro hx
    exact hx.symm ▸ batch7 j

private theorem second_value (x : ℕ) (hp : (3 * x + 1).Prime) :
    f^[2] x = gpf (9 * x + 4) := by
  have hfirst : f x = 3 * x + 1 := by
    unfold f gpf
    rw [hp.primeFactors]
    simp
  change f (f x) = gpf (9 * x + 4)
  rw [hfirst]
  unfold f
  congr 1
  ring

/-- The residual inputs in the zero residue class modulo four. -/
def H1 : Prop := ∀ x : ℕ, 512 < x → (3 * x + 1).Prime → 512 < gpf (9 * x + 4) →
    x % 4 = 0 → ∃ k : ℕ, f^[k] x = 2

/-- The residual inputs in the other residue classes. -/
def H2 : Prop := ∀ x : ℕ, 512 < x → (3 * x + 1).Prime → 512 < gpf (9 * x + 4) →
    x % 4 ≠ 0 → ∃ k : ℕ, f^[k] x = 2

theorem main : H1 → H2 → OMA.R_oeis_a391055_R1.H1 := by
  intro h1 h2 x hx hp
  by_cases hb : x ≤ 512
  · exact bounded_orbit x hx hb
  by_cases hs : gpf (9 * x + 4) ≤ 512
  · have hprime := (OMA.R_oeis_a391055_R1.gpf_spec (9 * x + 4) (by omega)).1
    obtain ⟨k,hk⟩ := bounded_orbit _ (by have := hprime.two_le; omega) hs
    exact ⟨k + 2, by rw [Function.iterate_add_apply, second_value x hp, hk]⟩
  · by_cases hr : x % 4 = 0
    · exact h1 x (by omega) hp (by omega) hr
    · exact h2 x (by omega) hp (by omega) hr

end OMA.R_oeis_a391055_R1_H1_R1
