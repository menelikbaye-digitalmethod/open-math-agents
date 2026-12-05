import Mathlib

/-!
# Trace and exterior product

Source: https://mathoverflow.net/questions/338889
Credit: @xor2k

The question (MathOverflow 338889) reads, in part:
  Let V be a 2n-dimensional complex vector space with base {e_1,...,e_n,f_1,...,f_n}. Let
  W ⊂ ∧^n V be the subspace in the exterior product, with basis vectors
    e_{i_1} ∧ ... ∧ e_{i_k} ∧ f_{j_1} ∧ ... ∧ f_{j_{n-k}}
  where we take all possible indices such that {i_1,...,i_k} ∪ {j_1,...,j_{n-k}} is a set
  partition of {1,...,n}. Thus, W is 2^n-dimensional.
  [...]
  Question II: I am actually only interested in the case when T:V → V is defined as the
  cyclic shift,
    T(e_i) = e_{i+1}, T(e_n)=f_1, T(f_i) = f_{i+1}, T(f_n)=e_1,
  and powers of T. Here, the eigenvalues of T x_1,...,x_{2n} are simply the roots of
  t^{2n}-1=0.
  I think the trace should be prod_{j=1}^n (1+xi^j) where j is a primitive 2n-th root of
  unity, but I cannot really nail down the motivation.

What is stated: the guess of Question II for the cyclic shift T itself: T preserves W, and the
trace of T on W equals prod_{j=1}^n (1 + xi^j) for a primitive 2n-th root of unity xi
(the words where j is a primitive root are read as where xi is). Question I (a general
formula, no candidate) and the powers of T (no candidate is given) are not stated.

Reading choices:
* n ≥ 1; V = (Fin n ⊕ Fin n) → ℂ, where `e i` and `f i` (0-indexed, i = 0, ..., n-1) are the
  standard basis vectors at `Sum.inl i` and `Sum.inr i`.
* T is the linear map with T(e_i) = e_{i+1}, T(e_{n-1}) = f_0, T(f_i) = f_{i+1},
  T(f_{n-1}) = e_0 (0-indexed), and its extension to ∧^n V is `exteriorPower.map n T`.
* W is the span of the vectors v_S(1) ∧ ... ∧ v_S(n) with v_S(k) = e_k for k in S and
  v_S(k) = f_k otherwise, S running over the subsets of the index set; each is, up to sign, the
  basis vector of the question for the partition of the indices into S and its complement, so
  the span is the W of the question.
-/

namespace OMA.S_mo_338889

open exteriorPower

/-- The space `V`, with basis `e i = Pi.single (Sum.inl i) 1`, `f i = Pi.single (Sum.inr i) 1`. -/
abbrev V (n : ℕ) := (Fin n ⊕ Fin n) → ℂ

/-- The basis vector `e_i`. -/
noncomputable def e (n : ℕ) (i : Fin n) : V n := Pi.single (Sum.inl i) 1

/-- The basis vector `f_i`. -/
noncomputable def f (n : ℕ) (i : Fin n) : V n := Pi.single (Sum.inr i) 1

/-- The cyclic shift on the index set: `e_i ↦ e_{i+1}`, `e_{n-1} ↦ f_0`, `f_i ↦ f_{i+1}`,
`f_{n-1} ↦ e_0`. -/
def shift (n : ℕ) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl i => if h : (i : ℕ) + 1 < n then Sum.inl ⟨i + 1, h⟩ else Sum.inr ⟨0, by omega⟩
  | Sum.inr i => if h : (i : ℕ) + 1 < n then Sum.inr ⟨i + 1, h⟩ else Sum.inl ⟨0, by omega⟩

/-- The linear map `T : V → V` sending the basis vector at index `j` to the one at `shift j`. -/
noncomputable def T (n : ℕ) : V n →ₗ[ℂ] V n :=
  (Pi.basisFun ℂ (Fin n ⊕ Fin n)).constr ℂ (fun j => Pi.single (shift n j) 1)

/-- The vector `v_S(1) ∧ ... ∧ v_S(n)` with `v_S(k) = e_k` for `k ∈ S` and `f_k` otherwise. -/
noncomputable def wedge (n : ℕ) (S : Finset (Fin n)) : ⋀[ℂ]^n (V n) :=
  ιMulti ℂ n (fun k => if k ∈ S then e n k else f n k)

/-- The subspace `W` of `⋀^n V`. -/
noncomputable def W (n : ℕ) : Submodule ℂ (⋀[ℂ]^n (V n)) :=
  Submodule.span ℂ (Set.range (wedge n))

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ ξ : ℂ, IsPrimitiveRoot ξ (2 * n) →
    ∃ hW : ∀ w ∈ W n, map n (T n) w ∈ W n,
      LinearMap.trace ℂ (W n) ((map n (T n)).restrict hW) =
        ∏ j ∈ Finset.Icc 1 n, (1 + ξ ^ j) := by
  sorry

end OMA.S_mo_338889
