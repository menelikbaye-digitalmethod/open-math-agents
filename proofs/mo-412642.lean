import OMAStatements.S_mo_412642
import Mathlib

open OMA.S_mo_412642

namespace OMA.P_mo_412642

variable {G : Type} [Group G] (H K : Subgroup G) (x y : G)

def P (b : G) : (G ⧸ H) × (G ⧸ K) := (((1 : G) : G ⧸ H), ((x * b * y⁻¹ : G) : G ⧸ K))

theorem mem_self (b : G) : b ∈ dc H K x y b :=
  ⟨1, H.one_mem, 1, K.one_mem, by group⟩

theorem sub_of_mem {b b' : G} (h : b' ∈ dc H K x y b) : dc H K x y b' ⊆ dc H K x y b := by
  obtain ⟨h1, hh1, k1, hk1, rfl⟩ := h
  rintro g ⟨h2, hh2, k2, hk2, rfl⟩
  exact ⟨h2 * h1, H.mul_mem hh2 hh1, k1 * k2, K.mul_mem hk1 hk2, by group⟩

theorem symm_mem {b b' : G} (h : b' ∈ dc H K x y b) : b ∈ dc H K x y b' := by
  obtain ⟨h1, hh1, k1, hk1, rfl⟩ := h
  exact ⟨h1⁻¹, H.inv_mem hh1, k1⁻¹, K.inv_mem hk1, by group⟩

theorem dc_eq_of_mem {b b' : G} (h : b' ∈ dc H K x y b) : dc H K x y b' = dc H K x y b :=
  Set.Subset.antisymm (sub_of_mem H K x y h) (sub_of_mem H K x y (symm_mem H K x y h))

theorem orbit_eq_of_mem {b b' : G} (h : b' ∈ dc H K x y b) :
    MulAction.orbit G (P H K x y b') = MulAction.orbit G (P H K x y b) := by
  rw [MulAction.orbit_eq_iff]
  obtain ⟨h1, hh1, k1, hk1, rfl⟩ := h
  refine ⟨h1, ?_⟩
  simp only [P, Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rw [QuotientGroup.eq]; simpa using H.inv_mem hh1
  · rw [QuotientGroup.eq]
    have : (h1 * (x * b * y⁻¹))⁻¹ * (x * (x⁻¹ * h1 * x * b * (y⁻¹ * k1 * y)) * y⁻¹) = k1 := by
      group
    rw [this]; exact hk1

theorem mem_of_orbit_eq {b b' : G}
    (h : MulAction.orbit G (P H K x y b') = MulAction.orbit G (P H K x y b)) :
    b' ∈ dc H K x y b := by
  rw [MulAction.orbit_eq_iff] at h
  obtain ⟨g, hg⟩ := h
  simp only [P, Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, Prod.mk.injEq] at hg
  obtain ⟨h1, h2⟩ := hg
  rw [QuotientGroup.eq] at h1 h2
  have hgH : g ∈ H := by simpa using h1
  refine ⟨g, hgH, _, h2, ?_⟩
  group

theorem mem_fib (B : Subgroup G) {b : G} (hb : b ∈ B) : P H K x y b ∈ fib H K B x y :=
  ⟨1, x * b * y⁻¹, rfl, by
    have : (1 * x)⁻¹ * (x * b * y⁻¹ * y) = b := by group
    rw [this]; exact hb⟩

end OMA.P_mo_412642

open OMA.P_mo_412642 in
theorem OMA.solution : type_of% @OMA.S_mo_412642.main := by
  intro G _ H K B x y _ _
  let f : {D : Set G // ∃ b ∈ B, D = dc H K x y b} →
      {O : Set ((G ⧸ H) × (G ⧸ K)) // ∃ p ∈ fib H K B x y, O = MulAction.orbit G p} :=
    fun D => ⟨MulAction.orbit G (P H K x y D.2.choose), P H K x y D.2.choose,
      mem_fib H K x y B D.2.choose_spec.1, rfl⟩
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩ he
    have he' := congrArg Subtype.val he
    simp only [f] at he'
    have hm := mem_of_orbit_eq H K x y he'
    apply Subtype.ext
    simp only
    rw [hD1.choose_spec.2, hD2.choose_spec.2, dc_eq_of_mem H K x y hm]
  · rintro ⟨O, p, ⟨a, c, rfl, hb⟩, rfl⟩
    set b := (a * x)⁻¹ * (c * y) with hbdef
    refine ⟨⟨dc H K x y b, b, hb, rfl⟩, ?_⟩
    apply Subtype.ext
    simp only [f]
    set D : {D : Set G // ∃ b ∈ B, D = dc H K x y b} := ⟨dc H K x y b, b, hb, rfl⟩ with hD
    have hc := D.2.choose_spec.2
    have hm : b ∈ dc H K x y D.2.choose := by
      have : b ∈ D.1 := mem_self H K x y b
      rw [hc] at this; exact this
    rw [← orbit_eq_of_mem H K x y hm, MulAction.orbit_eq_iff]
    refine ⟨a⁻¹, ?_⟩
    simp only [P, Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, hbdef]
    congr 2
    · simp
    · group
  · intro b hb
    simp only [f]
    set D : {D : Set G // ∃ b ∈ B, D = dc H K x y b} := ⟨dc H K x y b, b, hb, rfl⟩ with hD
    have hc := D.2.choose_spec.2
    have hm : b ∈ dc H K x y D.2.choose := by
      have : b ∈ D.1 := mem_self H K x y b
      rw [hc] at this; exact this
    exact (orbit_eq_of_mem H K x y hm).symm
