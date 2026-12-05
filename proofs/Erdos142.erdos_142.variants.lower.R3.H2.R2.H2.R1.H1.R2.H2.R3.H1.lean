import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R2_H2_R3
import Mathlib

/-!
# Progression-free subsets of ZMod p are no larger than progression-free subsets of [1, p]

Step H1 of reduction R3.H2.R2.H2.R1.H1.R2.H2.R3 of Erdős 142 (reduction by @DPS0340): for
k ≥ 2 and p > 0, a subset E of ZMod p containing no a + i d, i < k, with d ≠ 0 has at most
r_k(p) elements.

Proof. Let S be the set of representatives x.val + 1 in [1, p] of the elements of E, so
|S| = |E|. An integer progression a + i d, i < k, with d > 0 inside S has d < p (its first two
terms lie in [1, p]), so reducing mod p gives a progression in E with step d ≠ 0 mod p. Hence
S has no k-term progression of positive step and |S| ≤ r_k(p) by the definition of r_k.

Shorter version: reuse `apFree_iff` and `card_le_r` from the merged reduction R3 of Erdős 142
(credit @mucoucah) instead of restating them.
-/

namespace OMAModLift

open Erdos142

/-- A subset of ZMod p with no k-term progression of nonzero step has at most r_k(p) elements:
its set of representatives in [1, p] has no integer progression of positive step. -/
theorem modbound (k p : ℕ) (hk : 2 ≤ k) (hp : 0 < p) (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ Erdos142.r k p := by
  haveI : NeZero p := ⟨hp.ne'⟩
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = E.image (fun x : ZMod p => x.val + 1) := ⟨_, rfl⟩
  have hcard : S.card = E.card := by
    rw [hSdef]
    apply Finset.card_image_of_injective
    intro x y hxy
    exact ZMod.val_injective p (Nat.add_right_cancel hxy)
  have hS : S ⊆ Finset.Icc 1 p := by
    intro s hs
    rw [hSdef, Finset.mem_image] at hs
    obtain ⟨x, _, rfl⟩ := hs
    have h := ZMod.val_lt x
    rw [Finset.mem_Icc]
    omega
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff (by omega)]
    rintro ⟨a, d, hd, hterms⟩
    have hmem : ∀ i < k, ∃ x ∈ E, x.val + 1 = a + i * d := by
      intro i hi
      have h := hterms i hi
      rw [Finset.mem_coe, hSdef, Finset.mem_image] at h
      exact h
    obtain ⟨x0, hx0, e0⟩ := hmem 0 (by omega)
    obtain ⟨x1, hx1, e1⟩ := hmem 1 (by omega)
    have hdp : d < p := by
      have h := ZMod.val_lt x1
      omega
    apply hE
    refine ⟨x0, (d : ZMod p), ?_, ?_⟩
    · intro h0
      have h1 := (ZMod.natCast_eq_zero_iff d p).mp h0
      have h2 := Nat.le_of_dvd hd h1
      omega
    · intro i hi
      obtain ⟨x, hx, e⟩ := hmem i hi
      have hv : x.val = x0.val + i * d := by omega
      have hc : ((x0.val + i * d : ℕ) : ZMod p) = x0 + (i : ZMod p) * (d : ZMod p) := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      have hxe : x = x0 + (i : ZMod p) * (d : ZMod p) := by
        rw [← ZMod.natCast_zmod_val x, hv, hc]
      rw [← hxe]
      exact hx
  rw [← hcard]
  exact OMA.R_Erdos142_erdos_142_variants_lower_R3.card_le_r hS hfree

end OMAModLift

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R2_H2_R3.H1 :=
  fun k p hk hp E hE => OMAModLift.modbound k p hk hp E hE
