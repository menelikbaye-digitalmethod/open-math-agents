import OMAStatements.S_mo_302428
import Mathlib

/-! Proof.
* `minpoly = lcm p`: the lcm `L` kills every basis vector, so `aeval T L = 0` and `minpoly ∣ L`.
  Conversely `aeval T minpoly = 0` kills each `b i`, so `p i ∣ minpoly`. Both are monic.
* Diagonalizable ⇒ split and squarefree: every eigenvalue is a root of `minpoly`, so
  `q = ∏_{μ ∈ roots minpoly} (X - μ)` kills every eigenvector, hence (the eigenspaces span) all of
  `V`. So `minpoly ∣ q`, and `q` is split and squarefree; so is each `p i ∣ minpoly`.
* Split and squarefree ⇒ diagonalizable: a split squarefree `p i` is a product of distinct
  `X - μ`, and by coprimality `ker (aeval T (∏ (X - μ))) = ⨆ ker (T - μ)`. So each `b i` lies in
  the sum of the eigenspaces, and the basis spans. -/

namespace OMA.P_mo_302428

open Polynomial Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma ker_X_sub_C (T : Module.End K V) (a : K) :
    LinearMap.ker (aeval T (X - C a)) ≤ T.eigenspace a := by
  intro v hv
  rw [LinearMap.mem_ker, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply, sub_eq_zero] at hv
  exact Module.End.mem_eigenspace_iff.mpr hv

lemma ker_prod_le (T : Module.End K V) (s : Finset K) :
    LinearMap.ker (aeval T (∏ μ ∈ s, (X - C μ))) ≤ ⨆ μ : K, T.eigenspace μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one]
    intro v hv
    rw [LinearMap.mem_ker, Module.End.one_apply] at hv
    rw [hv]; exact Submodule.zero_mem _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : IsCoprime (X - C a) (∏ μ ∈ s, (X - C μ)) := by
      refine IsCoprime.prod_right fun μ hμ => ?_
      exact isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr
        (fun h => ha (h ▸ hμ))))
    rw [← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcop]
    refine sup_le ((ker_X_sub_C T a).trans (le_iSup _ a)) ih

lemma nodup_of_squarefree {f : K[X]} (_hf0 : f ≠ 0) (hsq : Squarefree f) : f.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra h
  rw [not_le] at h
  have hdvd : (X - C a) * (X - C a) ∣ f := by
    rw [← pow_two]
    exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd f a)
  exact not_isUnit_X_sub_C a (hsq _ hdvd)

lemma ker_split_le (T : Module.End K V) {f : K[X]} (hm : f.Monic) (hs : f.Splits)
    (hsq : Squarefree f) : LinearMap.ker (aeval T f) ≤ ⨆ μ : K, T.eigenspace μ := by
  have hnd := nodup_of_squarefree hm.ne_zero hsq
  have hf : f = ∏ μ ∈ (⟨f.roots, hnd⟩ : Finset K), (X - C μ) := by
    rw [Finset.prod_eq_multiset_prod]
    exact hs.eq_prod_roots_of_monic hm
  rw [hf]
  exact ker_prod_le T _

variable {ι : Type*}

theorem part1 [DecidableEq K] [Fintype ι] (T : Module.End K V) (b : Basis ι K V) (p : ι → K[X])
    (hp : ∀ i, (p i).Monic) (hlocal : ∀ i q, p i ∣ q ↔ aeval T q (b i) = 0) :
    minpoly K T = Finset.univ.lcm p := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hint : IsIntegral K T := Algebra.IsIntegral.isIntegral T
  have hL : aeval T (Finset.univ.lcm p) = 0 :=
    b.ext fun i => by
      rw [LinearMap.zero_apply]
      exact (hlocal i _).mp (Finset.dvd_lcm (Finset.mem_univ i))
  have h1 : minpoly K T ∣ Finset.univ.lcm p := minpoly.dvd K T hL
  have h2 : Finset.univ.lcm p ∣ minpoly K T :=
    Finset.lcm_dvd fun i _ => (hlocal i _).mpr (by rw [minpoly.aeval]; rfl)
  have hL0 : Finset.univ.lcm p ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨i, _, hi⟩
    exact (hp i).ne_zero hi
  have hLm : (Finset.univ.lcm p).Monic := by
    rw [← Finset.normalize_lcm]
    exact monic_normalize hL0
  exact eq_of_monic_of_associated (minpoly.monic hint) hLm (associated_of_dvd_dvd h1 h2)

theorem part2 [Fintype ι] (T : Module.End K V) (b : Basis ι K V) (p : ι → K[X])
    (hp : ∀ i, (p i).Monic) (hlocal : ∀ i q, p i ∣ q ↔ aeval T q (b i) = 0) :
    ((⨆ μ : K, T.eigenspace μ) = ⊤ ↔ ∀ i, (p i).Splits ∧ Squarefree (p i)) := by
  classical
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hint : IsIntegral K T := Algebra.IsIntegral.isIntegral T
  constructor
  · intro htop
    set s := (minpoly K T).roots.toFinset
    set q : K[X] := ∏ μ ∈ s, (X - C μ)
    have hq : aeval T q = 0 := by
      apply LinearMap.ext
      intro v
      have hv : v ∈ ⨆ μ : K, T.eigenspace μ := by rw [htop]; trivial
      have hle : (⨆ μ : K, T.eigenspace μ) ≤ LinearMap.ker (aeval T q) := by
        refine iSup_le fun μ w hw => ?_
        rw [LinearMap.mem_ker]
        by_cases hw0 : w = 0
        · rw [hw0, map_zero]
        · have hev : T.HasEigenvector μ w := ⟨hw, hw0⟩
          rw [Module.End.aeval_apply_of_hasEigenvector hev]
          have hroot : (minpoly K T).IsRoot μ :=
            Module.End.hasEigenvalue_iff_isRoot.mp (Module.End.hasEigenvalue_of_hasEigenvector hev)
          have hμ : μ ∈ s := by
            rw [Multiset.mem_toFinset, mem_roots (minpoly.ne_zero hint)]
            exact hroot
          have : q.eval μ = 0 := by
            rw [eval_prod]
            exact Finset.prod_eq_zero hμ (by simp)
          rw [this, zero_smul]
      exact hle hv
    have hdvd : minpoly K T ∣ q := minpoly.dvd K T hq
    have hqm : q.Monic := monic_prod_of_monic _ _ fun μ _ => monic_X_sub_C μ
    have hqs : q.Splits := Splits.prod fun μ _ => Splits.X_sub_C μ
    have hqsq : Squarefree q :=
      ((separable_prod_X_sub_C_iff' (f := id) (s := s)).mpr (fun x _ y _ h => h)).squarefree
    have hms : (minpoly K T).Splits := hqs.of_dvd hqm.ne_zero hdvd
    have hmsq : Squarefree (minpoly K T) := hqsq.squarefree_of_dvd hdvd
    intro i
    have hi : p i ∣ minpoly K T := (hlocal i _).mpr (by rw [minpoly.aeval]; rfl)
    exact ⟨hms.of_dvd (minpoly.ne_zero hint) hi, hmsq.squarefree_of_dvd hi⟩
  · intro h
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hb : b i ∈ LinearMap.ker (aeval T (p i)) := by
      rw [LinearMap.mem_ker]
      exact (hlocal i (p i)).mp dvd_rfl
    exact ker_split_le T (hp i) (h i).1 (h i).2 hb

theorem result : type_of% @OMA.S_mo_302428.main := by
  intro K V ι _ _ _ _ T b p hp hlocal
  letI : DecidableEq K := @OMA.S_mo_302428.statementFieldDecEq K
  exact ⟨part1 T b p hp hlocal, part2 T b p hp hlocal⟩

end OMA.P_mo_302428

theorem OMA.solution : type_of% @OMA.S_mo_302428.main := OMA.P_mo_302428.result
