import OMAStatements.S_mo_278909

open OMA.S_mo_278909

variable {S N K : Type*} [Ring S] [AddCommGroup N] [Module S N] [AddCommGroup K] [Module S K]

private theorem kernelIntersection (h : IsBaer S N) (F : ℕ → Module.End S N) :
    ∃ C, IsCompl (⨅ n, LinearMap.ker (F n)) C := by
  let D := ⨅ n, LinearMap.ker (F n)
  let A := annihilator D
  obtain ⟨B, hB⟩ := h D
  let P := A.projection B hB
  let e := P 1
  have he : e ∈ A := Submodule.projection_apply_mem hB 1
  have hfix (f : Module.End S N) (hf : f ∈ A) : f * e = f := calc
    f * e = P (f • (1 : Module.End S N)) := (P.map_smul f 1).symm
    _ = f := by
      rw [smul_eq_mul, mul_one]
      exact Submodule.projection_apply_of_mem_left hB hf
  have hee : IsIdempotentElem e := hfix e he
  have hker : D = LinearMap.ker e := by
    apply le_antisymm
    · intro x hx
      exact he x hx
    · intro x hx
      change e x = 0 at hx
      apply (Submodule.mem_iInf _).mpr
      intro n
      have hf : F n ∈ A := fun y hy => ((Submodule.mem_iInf _).mp hy n : y ∈ LinearMap.ker (F n))
      have hfx := LinearMap.congr_fun (hfix (F n) hf) x
      change F n (e x) = F n x at hfx
      simpa [hx] using hfx.symm
  refine ⟨LinearMap.range e, ?_⟩
  change IsCompl D _
  rw [hker]
  exact (LinearMap.IsIdempotentElem.isCompl hee).symm

private theorem liftedComplement (i : N →ₗ[S] K) (r : K →ₗ[S] N)
    (hi : Function.LeftInverse r i) {D C : Submodule S N} (hC : IsCompl D C) :
    IsCompl (D.comap r) (C.map i) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ h ⟨y, hy, rfl⟩
    have hyd : y ∈ D := hi y ▸ h
    rw [Submodule.disjoint_def.mp hC.disjoint y hyd hy, map_zero]
  · apply codisjoint_iff.mpr
    apply Submodule.eq_top_iff'.mpr
    intro x
    have ht : r x ∈ D ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨d, hd, c, hc, hdc⟩ := Submodule.mem_sup.mp ht
    apply Submodule.mem_sup.mpr
    refine ⟨x - i c, ?_, i c, ⟨c, hc, rfl⟩, sub_add_cancel ..⟩
    change r (x - i c) ∈ D
    rwa [map_sub, hi, ← hdc, add_sub_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_278909.main := by
  intro R _ N K _ _ _ _ hN _ hi hj
  obtain ⟨i, r, hir⟩ := hi
  obtain ⟨j, s, hjs⟩ := hj
  have hi : Function.LeftInverse r i := LinearMap.congr_fun hir
  have hj : Function.LeftInverse s j := LinearMap.congr_fun hjs
  let A : Module.End (MulOpposite R) N := r.comp s
  let B : Module.End (MulOpposite R) N := LinearMap.id - j.comp s
  let F (n : ℕ) := B.comp (A ^ n)
  let D := ⨅ n, LinearMap.ker (F n)
  have hD (x : N) : x ∈ D ↔ ∀ n : ℕ, B ((A^n) x) = 0 := Submodule.mem_iInf _
  have hnext (x : N) : x ∈ D ↔ B x = 0 ∧ A x ∈ D := by
    rw [hD, hD]
    constructor
    · intro h
      exact ⟨by simpa using h 0, fun n => by simpa [pow_succ, Module.End.mul_apply] using h (n+1)⟩
    · rintro ⟨h₀, h⟩ (_ | n)
      · simpa using h₀
      · simpa [pow_succ, Module.End.mul_apply] using h n
  let L := D.comap r
  have hmap : L.map j = D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply (hnext _).mpr
      change j y - j (s (j y)) = 0 ∧ r (s (j y)) ∈ D
      simp [hj y, show r y ∈ D from hy]
    · intro hx
      obtain ⟨h₀, ha⟩ := (hnext x).mp hx
      exact ⟨s x, ha, (sub_eq_zero.mp h₀).symm⟩
  obtain ⟨C, hC⟩ := kernelIntersection hN F
  have hL := liftedComplement i r hi hC
  let left := (Submodule.equivMapOfInjective j hj.injective L).trans (LinearEquiv.ofEq _ _ hmap)
  let right := Submodule.equivMapOfInjective i hi.injective C
  exact ⟨(D.prodEquivOfIsCompl C hC).symm.trans
    ((left.symm.prodCongr right).trans (L.prodEquivOfIsCompl (C.map i) hL))⟩
