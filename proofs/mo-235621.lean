import OMAStatements.S_mo_235621
import Mathlib

open Polynomial in
noncomputable def OMA.P286.T : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun v n := (n : ℚ) * v n
  map_add' u v := by ext n; simp [mul_add]
  map_smul' a v := by ext n; simp; ring

open Polynomial in
theorem OMA.P286.aeval_T (p : ℚ[X]) (v : ℕ → ℚ) (n : ℕ) :
    (aeval OMA.P286.T p) v n = p.eval (n : ℚ) * v n := by
  revert v
  induction p using Polynomial.induction_on with
  | C a => intro v; simp [Module.algebraMap_end_apply]
  | add p q hp hq => intro v; simp [hp, hq, add_mul]
  | monomial k a h =>
    intro v
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, h, aeval_X]
    simp [OMA.P286.T]; ring

open Polynomial in
theorem OMA.P286.smul_T (p : ℚ[X]) (v : Module.AEval' OMA.P286.T) (n : ℕ) :
    (Module.AEval'.of OMA.P286.T).symm (p • v) n
      = p.eval (n : ℚ) * (Module.AEval'.of OMA.P286.T).symm v n := by
  rw [Module.AEval.of_symm_smul]
  exact OMA.P286.aeval_T p _ n

open Polynomial in
theorem OMA.P286.part1 : ¬ OMA.S_mo_235621.TorsionIsDirectFactor OMA.P286.T := by
  rintro ⟨C, hC⟩
  set e := Module.AEval'.of OMA.P286.T with he
  have hdis := Submodule.disjoint_def.mp hC.disjoint
  have hsup : ∀ x, ∃ t ∈ Submodule.torsion ℚ[X] (Module.AEval' OMA.P286.T), ∃ c ∈ C, t + c = x := by
    intro x
    have hx : x ∈ Submodule.torsion ℚ[X] (Module.AEval' OMA.P286.T) ⊔ C := by
      rw [codisjoint_iff.mp hC.codisjoint]; trivial
    exact Submodule.mem_sup.mp hx
  obtain ⟨t, ht, c, hc, htc⟩ := hsup (e (fun _ => 1))
  obtain ⟨⟨a, ha⟩, hat⟩ := (Submodule.mem_torsion_iff t).mp ht
  change a • t = 0 at hat
  have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, a.eval (n0 : ℚ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply ha0
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective
    intro n; exact hcon n
  have ht0 : e.symm t n0 = 0 := by
    have h1 : e.symm (a • t) n0 = e.symm 0 n0 := by rw [hat]
    rw [OMA.P286.smul_T] at h1
    simpa [hn0] using h1
  have hc1 : e.symm c n0 = 1 := by
    have h1 := congrArg (fun z => e.symm z n0) htc
    simp only [map_add, Pi.add_apply, LinearEquiv.symm_apply_apply] at h1
    rw [ht0] at h1; simpa using h1
  set q : ℚ[X] := X - Polynomial.C (n0 : ℚ) with hq
  have hq0 : q ≠ 0 := X_sub_C_ne_zero _
  set u := e (fun n => if n = n0 then 0 else e.symm c n / ((n : ℚ) - n0)) with hu
  have hw : q • u - c ∈ Submodule.torsion ℚ[X] (Module.AEval' OMA.P286.T) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨q, mem_nonZeroDivisors_of_ne_zero hq0⟩, ?_⟩
    change q • (q • u - c) = 0
    apply e.symm.injective
    funext n
    simp only [map_zero, Pi.zero_apply]
    rw [OMA.P286.smul_T, map_sub, Pi.sub_apply, OMA.P286.smul_T, hu, LinearEquiv.symm_apply_apply]
    by_cases hn : n = n0
    · subst hn; simp [hq]
    · have : (n : ℚ) - n0 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
      simp [hq, hn]
      right
      field_simp
      ring
  obtain ⟨t', ht', c', hc', htc'⟩ := hsup u
  have hkey : q • c' - c = 0 := by
    apply hdis
    · have : q • c' - c = (q • u - c) - q • t' := by rw [← htc', smul_add]; abel
      rw [this]
      exact Submodule.sub_mem _ hw (Submodule.smul_mem _ _ ht')
    · exact C.sub_mem (C.smul_mem _ hc') hc
  have h1 : e.symm (q • c' - c) n0 = e.symm 0 n0 := by rw [hkey]
  simp only [map_sub, map_zero, Pi.sub_apply, Pi.zero_apply] at h1
  rw [OMA.P286.smul_T, hc1] at h1
  simp [hq] at h1

open Polynomial in
theorem OMA.P286.part2 (F V : Type) [Field F] [AddCommGroup V] [Module F V] (T : V →ₗ[F] V)
    (hfree : Module.Free F[X] (Module.AEval' T ⧸ Submodule.torsion F[X] (Module.AEval' T))) :
    OMA.S_mo_235621.TorsionIsDirectFactor T := by
  set N := Submodule.torsion F[X] (Module.AEval' T)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id (Submodule.mkQ_surjective _)
  have hs' : ∀ y, N.mkQ (s y) = y := fun y => by
    have := congrArg (fun g => g y) hs; simpa using this
  refine ⟨LinearMap.range s, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨y, rfl⟩
    have h0 : N.mkQ (s y) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx
    rw [hs'] at h0; rw [h0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨x - s (N.mkQ x), ?_, s (N.mkQ x), ⟨_, rfl⟩, by abel⟩
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hs', sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_235621.main :=
  ⟨⟨ℚ, ℕ → ℚ, inferInstance, inferInstance, inferInstance, inferInstance, OMA.P286.T,
    OMA.P286.part1⟩, fun F V _ _ _ T h => OMA.P286.part2 F V T h⟩
