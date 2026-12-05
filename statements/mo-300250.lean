import Mathlib
/-! # Absolute approximation of formal schemes
https://mathoverflow.net/questions/300250

An affine algebraic model of the completion obstruction: the completed ring contains
an element whose reductions are eventually constant, but which is not itself constant
at any finite stage. This disproves the asserted descent already for endomorphisms of
the free rank-one module.
-/
namespace OMA.S_mo_300250
noncomputable section
abbrev Z := PadicInt 2
def stage (n : ℕ) : Subring (ℕ → Z) where
 carrier := {f | ∀ i, n ≤ i → f i = f n}
 zero_mem' := by simp
 one_mem' := by simp
 add_mem' := by intro a b ha hb i hi; exact congrArg₂ (·+·) (ha i hi) (hb i hi)
 mul_mem' := by intro a b ha hb i hi; exact congrArg₂ (·*·) (ha i hi) (hb i hi)
 neg_mem' := by intro a ha i hi; exact congrArg Neg.neg (ha i hi)
def completed : Subring (ℕ → Z) where
 carrier := {f | ∀ k : ℕ, ∃ n : ℕ, ∀ i, n ≤ i → PadicInt.toZModPow k (f i) = PadicInt.toZModPow k (f n)}
 zero_mem' := by intro k; exact ⟨0, by simp⟩
 one_mem' := by intro k; exact ⟨0, by simp⟩
 add_mem' := by
  intro a b ha hb k; obtain ⟨n,hn⟩ := ha k; obtain ⟨m,hm⟩ := hb k
  refine ⟨max n m, fun i hi => ?_⟩
  simp only [Pi.add_apply,map_add]
  rw [hn i ((le_max_left ..).trans hi),hm i ((le_max_right ..).trans hi),hn _ (le_max_left ..),hm _ (le_max_right ..)]
 mul_mem' := by
  intro a b ha hb k; obtain ⟨n,hn⟩ := ha k; obtain ⟨m,hm⟩ := hb k
  refine ⟨max n m, fun i hi => ?_⟩
  simp only [Pi.mul_apply,map_mul]
  rw [hn i ((le_max_left ..).trans hi),hm i ((le_max_right ..).trans hi),hn _ (le_max_left ..),hm _ (le_max_right ..)]
 neg_mem' := by intro a ha k; obtain ⟨n,h⟩ := ha k; exact ⟨n, fun i hi => by simp only [Pi.neg_apply,map_neg,h i hi]⟩
def inc (n : ℕ) : stage n →+* completed := Subring.inclusion (by intro f hf k; exact ⟨n, fun i hi => congrArg _ (hf i hi)⟩)
theorem main : ¬ ∀ F : completed →ₗ[completed] completed, ∃ n, ∃ G : stage n →ₗ[stage n] stage n, F 1 = inc n (G 1) := by sorry
end
end OMA.S_mo_300250
