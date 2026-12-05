import OMAStatements.S_mo_405635
import Mathlib
open OMA.S_mo_405635 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_405635.main := by
  intro p m hp hm hc k Ω _ _ _ _ _ s t z htr ht i hz F hF _ hι hfrac hnorm B hAB hint hfield
  classical
  subst t
  let R := coord (k := k) s
  have hs : (s : Ω) ∈ R := Algebra.subset_adjoin (by simp)
  have hsi : (↑s⁻¹ : Ω) ∈ R := Algebra.subset_adjoin (by simp)
  have hsub : coord (k := k) (s^m) ≤ R := by
    apply Algebra.adjoin_le
    intro a ha
    rcases ha with rfl | ha
    · exact R.pow_mem hs m
    · obtain rfl : a = _ := ha
      simpa [inv_pow] using R.pow_mem hsi m
  have hsf : (s : Ω) ∈ F := hF hs
  let u : Ωˣ := z / s^i
  have hu : u^m = 1 := by
    rw [show u = _ from rfl, div_pow, hz, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm, div_self']
  let P : k[X] := X^m - 1
  have hP : P ≠ 0 := by simpa [P] using (X_pow_sub_C_ne_zero hm (1 : k))
  have hr : (u : Ω) ∈ (P.map (algebraMap k Ω)).roots := by
    apply (mem_roots (map_ne_zero hP)).mpr
    simpa [P, IsRoot] using sub_eq_zero.mpr (congrArg Units.val hu)
  rw [(IsAlgClosed.splits P).roots_map] at hr
  obtain ⟨c, _, hcu⟩ := Multiset.mem_map.mp hr
  have huf : (u : Ω) ∈ F := hcu ▸ F.algebraMap_mem c
  have hzf : (z : Ω) ∈ F := by
    simpa [u, div_mul_cancel₀ _ (zpow_ne_zero i s.ne_zero)] using F.mul_mem huf (F.toSubfield.zpow_mem hsf i)
  have hBF : IntermediateField.adjoin k (B : Set Ω) ≤ F := by
    rw [hfield, IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with rfl | ha
    · simpa using F.pow_mem hsf m
    · obtain rfl : a = _ := ha
      exact hzf
  intro b hb
  let b' : F := ⟨b, hBF (IntermediateField.subset_adjoin k _ hb)⟩
  obtain ⟨q, hq, hqb⟩ := hint b hb
  let j := Subalgebra.inclusion hsub
  have hi : IsIntegral R b' := by
    refine ⟨q.map j.toRingHom, hq.map _, ?_⟩
    apply Subtype.ext
    change F.val.toRingHom (eval₂ _ b' _) = 0
    rw [hom_eval₂, eval₂_map]
    convert hqb using 1
    congr 1
    ext a
    exact hι _
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hab := congrArg Subtype.val ha
  rw [hι] at hab
  change (a : Ω) = b at hab
  rw [← hab]
  exact a.property
