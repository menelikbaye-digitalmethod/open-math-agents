import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H2.R3.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): basic facts about `Erdos142.r` (max AP-free subset of `[1, N]`). -/

private lemma od_r_le {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R3.H1
  intro k p hk hp E hE
  classical
  haveI : NeZero p := ⟨by omega⟩
  have hcard : (E.image (fun x : ZMod p => x.val + 1)).card = E.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    have h : x.val = y.val := by simpa using hxy
    exact ZMod.val_injective p h
  rw [← hcard]
  apply od_r_le
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    have := ZMod.val_lt x
    simp only [Finset.mem_Icc]
    omega
  · intro t ht hap
    obtain ⟨a, d, htc0, heq⟩ := hap
    have htc : t.encard = (k : ℕ∞) := htc0
    have mem : ∀ n : ℕ, n < k → a + n * d ∈ E.image (fun x : ZMod p => x.val + 1) := by
      intro n hn
      have hmt : a + n * d ∈ t := by
        rw [heq]
        exact ⟨n, by exact_mod_cast hn, by simp [smul_eq_mul]⟩
      exact Finset.mem_coe.mp (ht hmt)
    have hd : d ≠ 0 := by
      rintro rfl
      have hsub : t ⊆ {a} := by
        rw [heq]
        rintro x ⟨n, -, rfl⟩
        simp
      have h1 : t.encard ≤ ({a} : Set ℕ).encard := by
        first
          | exact Set.encard_le_encard hsub
          | exact Set.encard_le_card hsub
          | exact Set.encard_mono hsub
      rw [htc, Set.encard_singleton] at h1
      have : k ≤ 1 := by exact_mod_cast h1
      omega
    have bound : ∀ n, n < k → 1 ≤ a + n * d ∧ a + n * d ≤ p := by
      intro n hn
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (mem n hn)
      have := ZMod.val_lt x
      omega
    have h0 := bound 0 (by omega)
    have h1 := bound 1 (by omega)
    simp only [zero_mul, one_mul, add_zero] at h0 h1
    have hD : ((d : ℕ) : ZMod p) ≠ 0 := by
      intro h
      rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
      have := Nat.le_of_dvd (by omega) h
      omega
    exfalso
    apply hE
    refine ⟨((a - 1 : ℕ) : ZMod p), ((d : ℕ) : ZMod p), hD, fun i hi => ?_⟩
    obtain ⟨x, hxE, hx⟩ := Finset.mem_image.mp (mem i hi)
    have hxv : x.val = (a - 1) + i * d := by omega
    have hxeq : x = ((a - 1 : ℕ) : ZMod p) + ((i : ℕ) : ZMod p) * ((d : ℕ) : ZMod p) := by
      have hc : ((x.val : ℕ) : ZMod p) = x := by
        first
          | exact ZMod.natCast_zmod_val x
          | exact ZMod.natCast_val_eq_self x
          | simp
      rw [← hc, hxv, Nat.cast_add, Nat.cast_mul]
    rw [← hxeq]
    exact hxE

end ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R3.H1 := ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R3_H1.leaf
