import OMAStatements.S_mo_479053
import Mathlib

open OMA.S_mo_479053

theorem OMA.solution : type_of% @OMA.S_mo_479053.main := by
  intro p d n inst hd hn hdiv F L θ m hL hprim hθ
  have injI : Function.Injective (@incl p n inst) := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun h i)
  have injF : Function.Injective F := by
    intro x y h
    apply injI
    apply L.injective
    rw [hL, hL, h]
  obtain ⟨k,hk⟩ := hdiv
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h m
    apply hprim
    refine ⟨k • x, ?_⟩
    rw [← mul_smul, ← hk]
    apply injF
    rw [map_nsmul, hx, hθ]
  · intro G _ act c N hN hC
    let x := (d-2).factorial • act c m
    have hx : F x = N • m := by
      apply injI
      have h := hC m
      rw [hL] at h
      change incl (F ((d-2).factorial • act c m)) = _
      rw [map_nsmul]
      funext i
      simpa [incl, Pi.smul_apply] using congrFun h i
    have he : N • θ = p • (k • x) := by
      apply injF
      rw [← mul_smul, ← hk, map_nsmul, map_nsmul, hx, hθ, smul_comm]
    by_contra h
    have hcop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h).isCoprime
    obtain ⟨a,b,hab⟩ := hcop
    apply hprim
    refine ⟨a • θ + b • (k • x), ?_⟩
    calc
      θ = (a * (p : ℤ) + b * (N : ℤ)) • θ := by rw [hab, one_smul]
      _ = a • (p • θ) + b • (N • θ) := by simp only [add_smul, mul_smul, natCast_zsmul]
      _ = p • (a • θ + b • (k • x)) := by rw [he, smul_add, smul_comm a, smul_comm b]
