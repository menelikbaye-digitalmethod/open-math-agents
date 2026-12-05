import OMAStatements.S_mo_291754
import Mathlib

open OMA.S_mo_291754

namespace Mo291754

def I : Finset ℤ := (Finset.range 17).image fun n : ℕ => (n : ℤ) - 8
def cnt (m : ℤ) : ℕ := ((I ×ˢ I ×ˢ I).filter fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = m).card

lemma facts : 100 ≤ cnt 74 ∧ ∀ k : Fin 74, cnt k < 100 := by decide +kernel

lemma key (m : ℤ) (hm : m ≤ 80) (r : ℝ) (hr : r ^ 2 = m) : (spherePoints r).ncard = cnt m := by
  have hset : spherePoints r =
      ↑((I ×ˢ I ×ˢ I).filter fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = m) := by
    ext ⟨x, y, z⟩
    simp only [spherePoints, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_product, hr]
    refine ⟨fun h => ?_, fun ⟨_, h⟩ => by exact_mod_cast h⟩
    have h' : x ^ 2 + y ^ 2 + z ^ 2 = m := by exact_mod_cast h
    have hb {u : ℤ} (hu : u ^ 2 ≤ 80) : u ∈ I := by
      have : -8 ≤ u ∧ u ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      exact Finset.mem_image.mpr ⟨(u + 8).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    exact ⟨⟨hb (by nlinarith [sq_nonneg y, sq_nonneg z]),
      hb (by nlinarith [sq_nonneg x, sq_nonneg z]),
      hb (by nlinarith [sq_nonneg x, sq_nonneg y])⟩, h'⟩
  rw [hset, Set.ncard_coe_finset]; rfl

end Mo291754

open Mo291754 in
theorem OMA.solution : type_of% @OMA.S_mo_291754.main := by
  refine ⟨⟨Real.sqrt_nonneg _, ?_⟩, fun r ⟨_, hr⟩ => ?_⟩
  · rw [key 74 (by norm_num) _ (by norm_num)]; exact facts.1
  · by_contra! hlt
    obtain ⟨⟨x, y, z⟩, hp⟩ := Set.nonempty_of_ncard_ne_zero (s := spherePoints r) (by omega)
    simp only [spherePoints, Set.mem_setOf_eq] at hp
    set m : ℤ := x ^ 2 + y ^ 2 + z ^ 2
    have hmr : r ^ 2 = m := by push_cast [m]; linarith
    have hm0 : 0 ≤ m := by positivity
    have h74 : r ^ 2 < 74 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 74 by norm_num), Real.sqrt_nonneg 74]
    have hm74 : m < 74 := by exact_mod_cast (hmr ▸ h74 : (m : ℝ) < 74)
    have hc := key m (by omega) r hmr
    have hs := facts.2 ⟨m.toNat, by omega⟩
    simp [Int.toNat_of_nonneg hm0] at hs
    omega
