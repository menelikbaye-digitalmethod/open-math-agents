import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1
import Mathlib

/-!
# Attainment for Erdős problem 1044

For positive `n`, the roots of `X ^ n - 1` are all on the unit circle.
-/

open Polynomial Erdos1044

theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1.H1 := by
  intro n hn
  refine ⟨X ^ n - 1, ?_, ?_, rfl⟩
  · let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    refine ⟨n, hn, fun i => ζ ^ (i : ℕ), ?_, ?_⟩
    · intro i
      simp [norm_pow, hζ.norm'_eq_one hn.ne']
    · have hroots : nthRoots n (1 : ℂ) = (Multiset.range n).map (fun k => ζ ^ k) := by
        simpa only [mul_one] using hζ.nthRoots_eq (one_pow n : (1 : ℂ) ^ n = 1)
      have hfactor :
          (X ^ n - C (1 : ℂ)) = ((nthRoots n (1 : ℂ)).map (fun z => X - C z)).prod :=
        (X_pow_sub_one_splits hζ).eq_prod_roots_of_monic (monic_X_pow_sub_C _ hn.ne')
      rw [← map_one C, hfactor, hroots, Multiset.map_map,
        Fin.prod_univ_eq_prod_range (fun k => X - C (ζ ^ k))]
      simp only [Finset.prod, Finset.range_val, Function.comp_apply]
  · -- The natural-degree calculation also appears in the degree-at-most-two proof by @koolkao.
    rw [← map_one C]
    exact natDegree_X_pow_sub_C
