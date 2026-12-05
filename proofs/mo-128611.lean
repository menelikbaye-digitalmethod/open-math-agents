import OMAStatements.S_mo_128611
import Mathlib
namespace Counter
abbrev C := Multiplicative (ZMod 2)
abbrev G := ℕ → C
def H (n : ℕ) : Subgroup G where
 carrier := {g | ∀ j < n, g (j+1) = 1}
 one_mem' := by simp
 mul_mem' := by intro a b ha hb j hj; simp [Pi.mul_apply, ha j hj, hb j hj]
 inv_mem' := by intro a ha j hj; simp [Pi.inv_apply, ha j hj]
def spike (k : ℕ) : G := fun j => if j = k then Multiplicative.ofAdd 1 else 1
noncomputable def sign (a : C) : ℚ_[3] := if a = 1 then 1 else -1
noncomputable def rep : Representation ℚ_[3] G ℚ_[3] where
 toFun g := sign (g 0) • LinearMap.id
 map_one' := by ext; simp [sign]
 map_mul' a b := by
  have hs (x y : C) : sign (x*y) = sign x * sign y := by
   have h : ∀ x : C, x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
   have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
   have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
   rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;> simp [sign, h2, hne]
  ext; simp [Pi.mul_apply, hs, mul_comm]
end Counter
open Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128611.main) := by
 intro h
 have hp (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (f : G →* Q) (_ : Continuous f) (hf : Function.Surjective f) : IsPGroup 2 Q := by
  intro q; obtain ⟨g,rfl⟩ := hf q; use 1; rw [← map_pow]; have hg : g ^ (2^1) = 1 := by ext j; exact (by decide : ∀ x : C, x ^ (2^1) = 1) _
  rw [hg, map_one]
 have hd (i : ℕ) : H (i+1) < H i := by
  apply lt_of_le_of_ne
  · intro g hg j hj; exact hg j (by omega)
  · intro he
    have hm : spike (i+1) ∈ H i := by intro j hj; simp [spike, show j ≠ i by omega]
    rw [← he] at hm
    have hn := hm i (by omega)
    simpa [spike] using hn
 have hc : Continuous (fun x : G × ℚ_[3] => rep x.1 x.2) := by
  change Continuous (fun x : G × ℚ_[3] => sign (x.1 0) * x.2)
  exact ((continuous_of_discreteTopology : Continuous sign).comp ((continuous_apply 0).comp continuous_fst)).mul continuous_snd
 obtain ⟨W, -, ht, -, hw⟩ := h 2 3 (by decide) G hp H (by ext g; simp [H]) (fun _ => inferInstance) hd ℚ_[3] rep hc
 have hz (i : ℕ) : W i = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  have hm := (hw i v).2 (le_iSup (fun j : {j : ℕ // j ≤ i} => W j.val) ⟨i,le_rfl⟩ hv) (spike 0) (by intro j hj; simp [spike])
  change sign (spike 0 0) * v = v at hm
  have hs : sign (spike 0 0) = -1 := by simp [sign, spike]
  rw [hs] at hm
  change v = 0
  linear_combination -hm / 2
 exact top_ne_bot (ht.symm.trans (iSup_eq_bot.mpr hz))
