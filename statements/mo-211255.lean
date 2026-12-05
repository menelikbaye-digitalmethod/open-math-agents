import Mathlib

/-!
# Genus of k(T) is 0 without using Riemann-Roch

Source: https://mathoverflow.net/questions/211255
Credit: @Andyi955

For any field `k` and the rational function field `F = k(T)` (`RatFunc k`), let `X` be the set
of all places of `F/k` (the finite places `HeightOneSpectrum k[T]` together with the infinite
place `v_∞`). For any nonempty finite set `S ⊆ X`, let `O_S = {f ∈ F | ∀ v ∉ S, v(f) ≤ 1}` be
the `k`-subalgebra of `S`-integers, and for each `v ∈ S` let `F_v` be the completion of `F` at
`v` with valuation ring `O_v = {x ∈ F_v | v(x) ≤ 1}`.

Since `S` is finite, the direct sum `⨁_{v ∈ S} F_v / O_v` is canonically the finite product
`∀ v : S, CompletionAt v.1 ⧸ localIntegers v.1`. The genus of `F` is defined as the
`k`-dimension (`Module.rank k`) of the cokernel of the canonical `k`-linear map
`O_S → ⨁_{v ∈ S} F_v / O_v`. The theorem states that this cokernel has `k`-dimension `0` for
every field `k` and every nonempty finite set `S` of places.
-/

namespace OMA.S_mo_211255

/-- The places of the rational function field `k(T)` over `k`: the finite places corresponding to
height-one prime ideals of `k[T]` together with the place at infinity. -/
inductive Place (k : Type) [Field k] : Type
  | finite (v : IsDedekindDomain.HeightOneSpectrum (Polynomial k))
  | infty

/-- The multiplicative valuation on `k(T)` associated to each place `v` of `k(T)/k`. -/
noncomputable def placeValuation {k : Type} [Field k] :
    Place k → Valuation (RatFunc k) (WithZero (Multiplicative ℤ))
  | .finite p => p.valuation (RatFunc k)
  | .infty => letI := Classical.decEq (RatFunc k); RatFunc.inftyValuation k

/-- The completion `F_v` of `k(T)` at the place `v`. -/
def CompletionAt {k : Type} [Field k] (v : Place k) : Type :=
  (placeValuation v).Completion

noncomputable instance instFieldCompletionAt {k : Type} [Field k] (v : Place k) :
    Field (CompletionAt v) :=
  inferInstanceAs (Field (placeValuation v).Completion)

noncomputable instance instValuedCompletionAt {k : Type} [Field k] (v : Place k) :
    Valued (CompletionAt v) (WithZero (Multiplicative ℤ)) :=
  inferInstanceAs (Valued (placeValuation v).Completion (WithZero (Multiplicative ℤ)))

/-- The canonical embedding `k(T) →+* F_v` of `k(T)` into its completion at `v`. -/
noncomputable def toCompletion {k : Type} [Field k] (v : Place k) :
    RatFunc k →+* CompletionAt v :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (placeValuation v)).symm.toRingHom

noncomputable instance instAlgebraCompletionAt {k : Type} [Field k] (v : Place k) :
    Algebra k (CompletionAt v) :=
  ((toCompletion v).comp (algebraMap k (RatFunc k))).toAlgebra

/-- The valuation ring `O_v = {x ∈ F_v | v(x) ≤ 1}` viewed as a `k`-submodule of `F_v`. -/
noncomputable def localIntegers {k : Type} [Field k] (v : Place k) :
    Submodule k (CompletionAt v) where
  carrier := { x : CompletionAt v | Valued.v x ≤ 1 }
  zero_mem' := by simp
  add_mem' {x y} hx hy := (Valued.v.map_add x y).trans (max_le hx hy)
  smul_mem' c x hx := by
    change Valued.v (toCompletion v (algebraMap k (RatFunc k) c) * x) ≤ 1
    rw [map_mul]
    have hc : Valued.v (toCompletion v (algebraMap k (RatFunc k) c)) ≤ 1 := by
      change Valued.v ((WithVal.toVal (placeValuation v) (algebraMap k (RatFunc k) c) :
        WithVal (placeValuation v)) : (placeValuation v).Completion) ≤ 1
      rw [Valued.valuedCompletion_apply, WithVal.valued_toVal]
      cases v with
      | finite p =>
        change p.valuation (RatFunc k) (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c)) ≤ 1
        exact p.valuation_le_one (Polynomial.C c)
      | infty =>
        by_cases h0 : c = 0
        · simp [h0]
        · simp [placeValuation, RatFunc.algebraMap_eq_C, h0]
    exact mul_le_one' hc hx

/-- For a finite set `S` of places, the ring of `S`-integers
`O_S = {f ∈ k(T) | ∀ v ∉ S, v(f) ≤ 1}` as a `k`-subalgebra of `k(T)`. -/
noncomputable def ringOfSIntegers {k : Type} [Field k] (S : Finset (Place k)) :
    Subalgebra k (RatFunc k) where
  carrier := { f : RatFunc k | ∀ v : Place k, v ∉ S → placeValuation v f ≤ 1 }
  mul_mem' {a b} ha hb v hv := by
    rw [map_mul]
    exact mul_le_one' (ha v hv) (hb v hv)
  one_mem' v _ := by simp
  add_mem' {a b} ha hb v hv := ((placeValuation v).map_add a b).trans (max_le (ha v hv) (hb v hv))
  zero_mem' v _ := by simp
  algebraMap_mem' c v _ := by
    cases v with
    | finite p =>
      change p.valuation (RatFunc k) (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c)) ≤ 1
      exact p.valuation_le_one (Polynomial.C c)
    | infty =>
      by_cases h0 : c = 0
      · simp [h0]
      · simp [placeValuation, RatFunc.algebraMap_eq_C, h0]

/-- The canonical diagonal `k`-linear map `O_S → ⨁_{v ∈ S} F_v / O_v`. -/
noncomputable def principalPartMap {k : Type} [Field k] (S : Finset (Place k)) :
    ringOfSIntegers S →ₗ[k] (∀ v : S, CompletionAt v.1 ⧸ localIntegers v.1) where
  toFun f v := (localIntegers v.1).mkQ (toCompletion v.1 f.1)
  map_add' f g := by
    funext v
    change (localIntegers v.1).mkQ (toCompletion v.1 (f.1 + g.1)) =
      (localIntegers v.1).mkQ (toCompletion v.1 f.1) +
        (localIntegers v.1).mkQ (toCompletion v.1 g.1)
    rw [map_add, map_add]
  map_smul' c f := by
    funext v
    change (localIntegers v.1).mkQ (toCompletion v.1 (c • f.1)) =
      c • (localIntegers v.1).mkQ (toCompletion v.1 f.1)
    rw [Algebra.smul_def, map_mul, ← LinearMap.map_smul]
    rfl

/-- For any field `k` and any nonempty finite set `S` of places of `k(T)/k`, the cokernel of
`O_S → ⨁_{v ∈ S} F_v / O_v` has `k`-dimension `0`, i.e., the genus of `k(T)` is `0`. -/
theorem main :
    ∀ (k : Type) [Field k] (S : Finset (Place k)), S.Nonempty →
      Module.rank k
        ((∀ v : S, CompletionAt v.1 ⧸ localIntegers v.1) ⧸
          LinearMap.range (principalPartMap S)) = 0 := by
  sorry

end OMA.S_mo_211255
