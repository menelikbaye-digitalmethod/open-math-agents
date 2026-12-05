import Mathlib

/-!
# Function spaces over pseudocompact spaces

Source: https://mathoverflow.net/questions/103548 (RadekM, 30 July 2012).

Let `K` be a locally compact, pseudocompact Tychonoff (`T_{3.5}`) space, i.e., a `T_{3.5}` space
on which every continuous function `K → ℂ` is bounded. Let `C_0(K)` be the subspace of
continuous functions `K → ℂ` vanishing at infinity (`Filter.Tendsto f (Filter.cocompact K) (nhds 0)`).
The question asks how large the quotient `C(K) / C_0(K)` can be, and in particular whether it can
be infinite-dimensional.

We formalize the positive answer: there exists a locally compact `T_{3.5}` space `K` on which
every continuous function `K → ℂ` is bounded, such that `C(K, ℂ) ⧸ C_0(K)` is not
finite-dimensional over `ℂ`.
-/

namespace OMA.S_mo_103548

/-- The `ℂ`-submodule `C_0(K)` of continuous functions `K → ℂ` vanishing at infinity. -/
def C0Sub (K : Type*) [TopologicalSpace K] : Submodule ℂ C(K, ℂ) where
  carrier := {f : C(K, ℂ) | Filter.Tendsto f (Filter.cocompact K) (nhds 0)}
  add_mem' {f g} hf hg := by
    change Filter.Tendsto (fun x => f x + g x) (Filter.cocompact K) (nhds 0)
    simpa using hf.add hg
  zero_mem' := tendsto_const_nhds
  smul_mem' c {f} hf := by
    change Filter.Tendsto (fun x => c • f x) (Filter.cocompact K) (nhds 0)
    simpa using hf.const_smul c

theorem main :
    ∃ (K : Type) (_ : TopologicalSpace K),
      T35Space K ∧
      LocallyCompactSpace K ∧
      (∀ f : C(K, ℂ), Bornology.IsBounded (Set.range f)) ∧
      ¬ Module.Finite ℂ (C(K, ℂ) ⧸ C0Sub K) := by
  sorry

end OMA.S_mo_103548
