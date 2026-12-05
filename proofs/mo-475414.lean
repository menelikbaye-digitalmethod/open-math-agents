import OMAStatements.S_mo_475414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475414.main := by
  intro F L G U _ _ _ _ v w N r res frob f hf hv hw hr hker horder hnorm hres
  have htest (x : F) : res (r x) = 1 ↔ (f : ℤ) ∣ (v x).toAdd := by
    rw [hres, ← horder, orderOf_dvd_iff_zpow_eq_one]
  have hpre : ((res.comp r).ker : Set F) = {x : F | (f : ℤ) ∣ (v x).toAdd} := by
    ext x
    exact htest x
  have hsub : (v.ker : Set F) ⊆ ((res.comp r).ker : Set F) := by
    intro x hx
    change v x = 1 at hx
    change res (r x) = 1
    rw [hres, hx]
    simp
  refine ⟨?_, hpre, ?_⟩
  · ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hsub hx
    · intro hg
      change res g = 1 at hg
      obtain ⟨x, rfl⟩ := hr g
      obtain ⟨k, hk⟩ := (htest x).mp hg
      obtain ⟨y, hy⟩ := hw (Multiplicative.ofAdd k)
      have hvN : v (N y) = v x := by
        change (v (N y)).toAdd = (v x).toAdd
        rw [hnorm, hy, hk]
        rfl
      have hN : N y ∈ r.ker := by
        rw [hker]
        exact ⟨y, rfl⟩
      change r (N y) = 1 at hN
      refine ⟨x / N y, ?_, ?_⟩
      · change v (x / N y) = 1
        rw [map_div, hvN, div_self']
      · rw [map_div, hN, div_one]
  · refine ⟨hsub, ?_⟩
    intro hreverse
    obtain ⟨x, hx⟩ := hv (Multiplicative.ofAdd (f : ℤ))
    have hxpre : x ∈ ((res.comp r).ker : Set F) := by
      rw [hpre]
      change (f : ℤ) ∣ (v x).toAdd
      rw [hx]
      exact dvd_rfl
    have hxunit := hreverse hxpre
    change v x = 1 at hxunit
    rw [hx] at hxunit
    have hz : (f : ℤ) = 0 := congrArg Multiplicative.toAdd hxunit
    omega
