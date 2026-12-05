import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Fin

/-!
# Proof of `KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H1`

Springer's theorem in the form `u(F((X))) = 2 u(F)` for a field `F` of characteristic not two,
with `F((X))` realised as `FractionRing F⟦X⟧`.

* Lower bound: if the diagonal form `⟨a⟩` is anisotropic over `F`, then `⟨a⟩ ⊥ X⟨a⟩` is anisotropic
  over `F((X))`: clear denominators, reduce modulo `X`, and divide by `X` (`springer`). This is
  the power series version of `Kaplansky.polynomial_shift`, `Kaplansky.polynomial_springer` and
  `Kaplansky.springer` from the merged proof of
  `KaplanskyUInvariant.u_invariant_values.variants.kaplansky_conjecture`, whose statements and
  proofs are adapted here.
* Upper bound: a power series with constant coefficient one is a square (explicit recursion for
  the coefficients, `exists_sq_of_constantCoeff_one`), so every nonzero element of `F((X))` is
  `X ^ e * c * r ^ 2` with `e < 2` and `c` a nonzero constant (`fraction_decomp`). A diagonal form
  of dimension greater than `2 u(F)` has more than `u(F)` coefficients with the same `e`, and the
  corresponding constants give an isotropic vector (`isotropic_of_block`).
-/

open scoped BigOperators
open PowerSeries

namespace SpringerDouble

/-- Coefficients of the square root of a power series with constant coefficient one. -/
noncomputable def sqrtCoeff {F : Type*} [Field F] (u : ℕ → F) : ℕ → F
  | 0 => 1
  | (n + 1) => (u (n + 1) - ∑ i : Fin n, sqrtCoeff u (i.1 + 1) * sqrtCoeff u (n - i.1)) / 2
termination_by k => k
decreasing_by
  · have := i.2
    omega
  · have := i.2
    omega

theorem sqrtCoeff_succ {F : Type*} [Field F] (u : ℕ → F) (n : ℕ) :
    sqrtCoeff u (n + 1) =
      (u (n + 1) - ∑ i ∈ Finset.range n, sqrtCoeff u (i + 1) * sqrtCoeff u (n - i)) / 2 := by
  rw [sqrtCoeff, Fin.sum_univ_eq_sum_range (fun i => sqrtCoeff u (i + 1) * sqrtCoeff u (n - i))]

/-- In characteristic not two a power series with constant coefficient one is a square. -/
theorem exists_sq_of_constantCoeff_one {F : Type*} [Field F] [NeZero (2 : F)] (f : F⟦X⟧)
    (hf : constantCoeff f = 1) : ∃ s : F⟦X⟧, f = s ^ 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine ⟨PowerSeries.mk (sqrtCoeff fun n => coeff n f), ?_⟩
  ext n
  rw [sq, coeff_mul]
  simp only [coeff_mk]
  cases n with
  | zero =>
    simp [sqrtCoeff, hf]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    simp only [Nat.sub_self]
    have h0 : sqrtCoeff (fun n => coeff n f) 0 = 1 := by simp [sqrtCoeff]
    rw [h0, sqrtCoeff_succ]
    field_simp
    ring

/-- A nonzero power series over a field of characteristic not two is a power of `X` times a
nonzero constant times a nonzero square. -/
theorem powerSeries_decomp {F : Type*} [Field F] [NeZero (2 : F)] (f : F⟦X⟧) (hf : f ≠ 0) :
    ∃ (k : ℕ) (c : F) (s : F⟦X⟧), c ≠ 0 ∧ s ≠ 0 ∧ f = X ^ k * C c * s ^ 2 := by
  set g := divXPowOrder f with hg
  set c := constantCoeff g with hc
  have hc0 : c ≠ 0 := fun h => hf (constantCoeff_divXPowOrder_eq_zero_iff.mp h)
  obtain ⟨s, hs⟩ := exists_sq_of_constantCoeff_one (C c⁻¹ * g) (by
    rw [map_mul, constantCoeff_C, ← hc, inv_mul_cancel₀ hc0])
  have hgs : g = C c * s ^ 2 := by
    rw [← hs, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  refine ⟨f.order.toNat, c, s, hc0, ?_, ?_⟩
  · rintro rfl
    apply hf
    rw [← X_pow_order_mul_divXPowOrder (f := f), ← hg, hgs]
    simp
  · rw [mul_assoc, ← hgs, hg, X_pow_order_mul_divXPowOrder]

/-- Every nonzero element of the fraction field of `F⟦X⟧` is `X ^ e` with `e < 2` times a nonzero
constant times a nonzero square. -/
theorem fraction_decomp {F : Type*} [Field F] [NeZero (2 : F)] {K : Type*} [Field K]
    [Algebra F⟦X⟧ K] [IsFractionRing F⟦X⟧ K] (w : K) (hw : w ≠ 0) :
    ∃ (e : ℕ) (c : F) (r : K), e < 2 ∧ c ≠ 0 ∧ r ≠ 0 ∧
      w = algebraMap F⟦X⟧ K X ^ e * algebraMap F⟦X⟧ K (C c) * r ^ 2 := by
  have inj : Function.Injective (algebraMap F⟦X⟧ K) := IsFractionRing.injective F⟦X⟧ K
  have ne0 : ∀ p : F⟦X⟧, p ≠ 0 → algebraMap F⟦X⟧ K p ≠ 0 := fun p hp h =>
    hp (inj (by rw [h, map_zero]))
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := F⟦X⟧) w
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hw
  obtain ⟨k, c, s, hc, hs, rfl⟩ := powerSeries_decomp a ha0
  obtain ⟨l, d, t, hd, ht, rfl⟩ := powerSeries_decomp b hb0
  have hX : algebraMap F⟦X⟧ K X ≠ 0 := ne0 _ X_ne_zero
  have hCd : algebraMap F⟦X⟧ K (C d) ≠ 0 := ne0 _ (by simpa using hd)
  have hCc : algebraMap F⟦X⟧ K (C c) ≠ 0 := ne0 _ (by simpa using hc)
  have hS : algebraMap F⟦X⟧ K s ≠ 0 := ne0 _ hs
  have hT : algebraMap F⟦X⟧ K t ≠ 0 := ne0 _ ht
  refine ⟨(k + l) % 2, c * d, algebraMap F⟦X⟧ K X ^ ((k + l) / 2) * algebraMap F⟦X⟧ K s /
    (algebraMap F⟦X⟧ K X ^ l * algebraMap F⟦X⟧ K (C d) * algebraMap F⟦X⟧ K t),
    Nat.mod_lt _ (by norm_num), mul_ne_zero hc hd, ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) hS)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hX) hCd) hT)
  · have hpow : algebraMap F⟦X⟧ K X ^ (k + l) =
        algebraMap F⟦X⟧ K X ^ ((k + l) % 2) * (algebraMap F⟦X⟧ K X ^ ((k + l) / 2)) ^ 2 := by
      rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]
    simp only [map_mul, map_pow]
    rw [div_pow, ← mul_div_assoc, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hX) hCd) (pow_ne_zero _ hT))
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hX) hCd) hT))]
    linear_combination (algebraMap F⟦X⟧ K (C c) * algebraMap F⟦X⟧ K (C d) *
      algebraMap F⟦X⟧ K s ^ 2 * algebraMap F⟦X⟧ K X ^ l * algebraMap F⟦X⟧ K (C d) *
      algebraMap F⟦X⟧ K t ^ 2) * hpow


/-- Reducing modulo `X` forces the first vector into the maximal ideal. Dividing its entries
by `X` and cancelling a common factor interchanges the two residual forms.
(Power series version of `Kaplansky.polynomial_shift` from the merged proof of
`KaplanskyUInvariant.u_invariant_values.variants.kaplansky_conjecture`.) -/
theorem powerSeries_shift {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    (a : ι → F) (b : κ → F) (ha : ∀ x : ι → F, (∑ i, a i * x i ^ 2) = 0 → ∀ i, x i = 0)
    (x : ι → F⟦X⟧) (y : κ → F⟦X⟧)
    (eqn : (∑ i, C (a i) * x i ^ 2) + X * (∑ j, C (b j) * y j ^ 2) = 0) :
    ∃ x' : ι → F⟦X⟧, (∀ i, x i = X * x' i) ∧
      (∑ j, C (b j) * y j ^ 2) + X * (∑ i, C (a i) * x' i ^ 2) = 0 := by
  have at0 := congrArg (constantCoeff (R := F)) eqn
  have zeros : ∀ i, constantCoeff (x i) = 0 := ha _ (by simpa [map_sum] using at0)
  choose x' hx' using fun i => X_dvd_iff.mpr (zeros i)
  refine ⟨x', hx', ?_⟩
  have cleared : (∑ i, C (a i) * x i ^ 2) = X ^ 2 * (∑ i, C (a i) * x' i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx' i]
    ring
  refine (mul_eq_zero.mp (?_ : X * ((∑ j, C (b j) * y j ^ 2) +
    X * (∑ i, C (a i) * x' i ^ 2)) = 0)).resolve_left X_ne_zero
  rw [cleared] at eqn
  rw [mul_add, ← mul_assoc, ← sq, add_comm]
  exact eqn

/-- The two residual forms determine every coefficient of a power series isotropic vector. -/
theorem powerSeries_springer {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    (a : ι → F) (b : κ → F)
    (ha : ∀ x : ι → F, (∑ i, a i * x i ^ 2) = 0 → ∀ i, x i = 0)
    (hb : ∀ y : κ → F, (∑ j, b j * y j ^ 2) = 0 → ∀ j, y j = 0)
    (x : ι → F⟦X⟧) (y : κ → F⟦X⟧)
    (eqn : (∑ i, C (a i) * x i ^ 2) + X * (∑ j, C (b j) * y j ^ 2) = 0) :
    (∀ i, x i = 0) ∧ (∀ j, y j = 0) := by
  have each (n : ℕ) : ∀ (x : ι → F⟦X⟧) (y : κ → F⟦X⟧),
      (∑ i, C (a i) * x i ^ 2) + X * (∑ j, C (b j) * y j ^ 2) = 0 →
      (∀ i, coeff n (x i) = 0) ∧ (∀ j, coeff n (y j) = 0) := by
    induction n with
    | zero =>
      intro x y eqn
      obtain ⟨x', hx', sw⟩ := powerSeries_shift a b ha x y eqn
      obtain ⟨y', hy', _⟩ := powerSeries_shift b a hb y x' sw
      exact ⟨fun i => by rw [hx' i]; simp, fun j => by rw [hy' j]; simp⟩
    | succ n ih =>
      intro x y eqn
      obtain ⟨x', hx', sw⟩ := powerSeries_shift a b ha x y eqn
      obtain ⟨y', hy', sw'⟩ := powerSeries_shift b a hb y x' sw
      obtain ⟨h1, h2⟩ := ih x' y' sw'
      exact ⟨fun i => by rw [hx' i, coeff_succ_X_mul]; exact h1 i,
        fun j => by rw [hy' j, coeff_succ_X_mul]; exact h2 j⟩
  constructor
  · intro i
    ext n
    simpa using (each n x y eqn).1 i
  · intro j
    ext n
    simpa using (each n x y eqn).2 j

/-- Clearing a common denominator preserves the isotropy of a diagonal form
and preserves a nonzero coordinate of its isotropic vector. -/
theorem clear_denominators {F ι : Type*} [Field F] [Fintype ι] {K : Type*} [Field K]
    [Algebra F⟦X⟧ K] [IsFractionRing F⟦X⟧ K]
    (w : ι → F⟦X⟧) (z : ι → K) (hz : ∃ i, z i ≠ 0)
    (eqn : ∑ i, algebraMap F⟦X⟧ K (w i) * z i ^ 2 = 0) :
    ∃ u : ι → F⟦X⟧, (∃ i, u i ≠ 0) ∧ ∑ i, w i * u i ^ 2 = 0 := by
  have inj : Function.Injective (algebraMap F⟦X⟧ K) := IsFractionRing.injective F⟦X⟧ K
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors F⟦X⟧) z
  choose u hu using hb
  have hu' : ∀ i, algebraMap F⟦X⟧ K (u i) = algebraMap F⟦X⟧ K (b : F⟦X⟧) * z i := fun i => by
    rw [hu i, Algebra.smul_def]
  have hb0 : algebraMap F⟦X⟧ K (b : F⟦X⟧) ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero b.2 (inj (by rw [h, map_zero]))
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hz
    refine ⟨i, fun h => ?_⟩
    have := hu' i
    rw [h, map_zero] at this
    exact mul_ne_zero hb0 hi this.symm
  · apply inj
    rw [map_zero, map_sum]
    calc ∑ i, algebraMap F⟦X⟧ K (w i * u i ^ 2)
        = ∑ i, (algebraMap F⟦X⟧ K (w i) * z i ^ 2) * algebraMap F⟦X⟧ K (b : F⟦X⟧) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, map_pow, hu' i]
          ring
      _ = (∑ i, algebraMap F⟦X⟧ K (w i) * z i ^ 2) * algebraMap F⟦X⟧ K (b : F⟦X⟧) ^ 2 := by
          rw [Finset.sum_mul]
      _ = 0 := by rw [eqn, zero_mul]

/-- Springer's parity argument for the `X`-adic valuation of the Laurent series field: if two
diagonal quadratic forms are anisotropic over `F`, then their orthogonal sum with the second
form multiplied by `X` is anisotropic over the fraction field of `F⟦X⟧`. -/
theorem springer {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] {K : Type*} [Field K]
    [Algebra F⟦X⟧ K] [IsFractionRing F⟦X⟧ K]
    (a : ι → F) (b : κ → F)
    (ha : ∀ x : ι → F, (∑ i, a i * x i ^ 2) = 0 → ∀ i, x i = 0)
    (hb : ∀ y : κ → F, (∑ j, b j * y j ^ 2) = 0 → ∀ j, y j = 0) :
    ∀ z : ι ⊕ κ → K, (∑ u, Sum.elim (fun i => algebraMap F⟦X⟧ K (C (a i)))
        (fun j => algebraMap F⟦X⟧ K X * algebraMap F⟦X⟧ K (C (b j))) u * z u ^ 2) = 0 →
      ∀ u, z u = 0 := by
  intro z hz i
  by_contra hi
  let w : ι ⊕ κ → F⟦X⟧ := Sum.elim (fun i => C (a i)) (fun j => X * C (b j))
  have rat : (∑ u, algebraMap F⟦X⟧ K (w u) * z u ^ 2) = 0 := by
    simpa only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_mul] using hz
  obtain ⟨p, ⟨u, hu⟩, eqn⟩ := clear_denominators w z ⟨i, hi⟩ rat
  have peq : (∑ i, C (a i) * p (.inl i) ^ 2) + X * (∑ j, C (b j) * p (.inr j) ^ 2) = 0 := by
    simpa only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum,
      mul_assoc] using eqn
  obtain ⟨zeroA, zeroB⟩ := powerSeries_springer a b ha hb _ _ peq
  cases u with
  | inl i => exact hu (zeroA i)
  | inr j => exact hu (zeroB j)

/-- In characteristic not two, an anisotropic form is an anisotropic diagonal form. -/
theorem exists_diag {L : Type*} [Field L] [NeZero (2 : L)] {n : ℕ}
    (Q : QuadraticForm L (Fin n → L)) (hQ : Q.Anisotropic) :
    ∃ w : Fin n → L, ∀ v : Fin n → L, ∑ i, w i * v i ^ 2 = 0 → v = 0 := by
  have := invertibleOfNonzero (two_ne_zero : (2 : L) ≠ 0)
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hW : (QuadraticMap.weightedSumSquares L w).Anisotropic := by
    intro v hv
    have h0 : Q (e.symm v) = 0 := by
      rw [← e.map_app (e.symm v)]
      simpa using hv
    simpa using hQ _ h0
  clear e
  have hm : Module.finrank L (Fin n → L) = n := by simp
  generalize Module.finrank L (Fin n → L) = m at w hW hm
  subst hm
  refine ⟨w, fun v hv => hW v ?_⟩
  rw [QuadraticMap.weightedSumSquares_apply]
  simpa [sq] using hv

/-- An anisotropic diagonal form on a finite index type gives a member of `anisotropicDims`. -/
theorem mem_dims_of_diag {L : Type*} [Field L] [NeZero (2 : L)] {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : Fintype.card ι = n) (w : ι → L)
    (hw : ∀ v : ι → L, ∑ i, w i * v i ^ 2 = 0 → ∀ i, v i = 0) :
    n ∈ QuadraticForm.anisotropicDims L := by
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hn
  refine QuadraticForm.mem_anisotropicDims_iff.mpr
    ⟨QuadraticMap.weightedSumSquares L (w ∘ e.symm), ?_⟩
  intro v hv
  rw [QuadraticMap.weightedSumSquares_apply] at hv
  have h := hw (v ∘ e) (by
    rw [← hv, ← Equiv.sum_comp e]
    simp [sq])
  funext j
  simpa using h (e.symm j)

/-- If more than `u(F)` diagonal coefficients lie in a common class `t * F * (squares)`, the
diagonal form is isotropic. -/
theorem isotropic_of_block {F : Type*} [Field F] [NeZero (2 : F)] {K : Type*} [Field K]
    [Algebra F⟦X⟧ K] {m n : ℕ}
    (hF : m + 1 ∉ QuadraticForm.anisotropicDims F)
    (w : Fin n → K) (c : Fin n → F) (r : Fin n → K) (t : K) (S : Finset (Fin n))
    (hS : m + 1 ≤ S.card) (hr : ∀ i ∈ S, r i ≠ 0)
    (hw : ∀ i ∈ S, w i = t * algebraMap F⟦X⟧ K (C (c i)) * r i ^ 2) :
    ∃ v : Fin n → K, v ≠ 0 ∧ ∑ i, w i * v i ^ 2 = 0 := by
  classical
  let f := S.orderEmbOfCardLe hS
  have hf : ∀ j, f j ∈ S := S.orderEmbOfCardLe_mem hS
  have hiso : ∃ z : Fin (m + 1) → F, z ≠ 0 ∧ ∑ j, c (f j) * z j ^ 2 = 0 := by
    by_contra hcon
    push Not at hcon
    apply hF
    refine QuadraticForm.mem_anisotropicDims_iff.mpr
      ⟨QuadraticMap.weightedSumSquares F (fun j => c (f j)), ?_⟩
    intro z hz
    by_contra hz0
    apply hcon z hz0
    rw [QuadraticMap.weightedSumSquares_apply] at hz
    simpa [sq] using hz
  obtain ⟨z, hz0, hz⟩ := hiso
  let φ : F →+* K := (algebraMap F⟦X⟧ K).comp C
  refine ⟨Function.extend f (fun j => φ (z j) / r (f j)) 0, ?_, ?_⟩
  · intro h
    apply hz0
    funext j
    have := congrFun h (f j)
    rw [f.injective.extend_apply] at this
    simpa [hr _ (hf j)] using this
  · rw [← Fintype.sum_of_injective f f.injective (fun j => t * φ (c (f j) * z j ^ 2))]
    · rw [← Finset.mul_sum, ← map_sum, hz, map_zero, mul_zero]
    · intro i hi
      rw [Function.extend_apply' _ _ _ (by simpa using hi)]
      simp
    · intro j
      rw [f.injective.extend_apply, hw _ (hf j), div_pow]
      have := hr _ (hf j)
      simp only [φ, RingHom.comp_apply, map_mul, map_pow]
      field_simp

/-- Springer's theorem: `u(F((X))) = 2 u(F)` in characteristic not two. -/
theorem double_step (m : ℕ) (F : Type) [Field F] [NeZero (2 : F)]
    (hF : IsGreatest (QuadraticForm.anisotropicDims F) m) :
    KaplanskyUInvariant.IsUInvariant (2 * m) := by
  classical
  let K : Type := FractionRing F⟦X⟧
  have h2K : (2 : K) ≠ 0 := by
    have h : ((algebraMap F⟦X⟧ K).comp (C : F →+* F⟦X⟧)) 2 = (2 : K) := map_ofNat _ 2
    rw [← h]
    exact (map_ne_zero _).mpr two_ne_zero
  have inst : NeZero (2 : K) := ⟨h2K⟩
  refine ⟨K, inferInstance, inst, ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := QuadraticForm.mem_anisotropicDims_iff.mp hF.1
    obtain ⟨a, ha⟩ := exists_diag Q hQ
    have ha' : ∀ x : Fin m → F, (∑ i, a i * x i ^ 2) = 0 → ∀ i, x i = 0 :=
      fun x hx i => congrFun (ha x hx) i
    exact mem_dims_of_diag (ι := Fin m ⊕ Fin m) (by simp; ring) _ (springer (K := K) a a ha' ha')
  · intro n hn
    by_contra hlt
    push Not at hlt
    obtain ⟨Q, hQ⟩ := QuadraticForm.mem_anisotropicDims_iff.mp hn
    obtain ⟨w, hw⟩ := exists_diag Q hQ
    have hw0 : ∀ i, w i ≠ 0 := by
      intro i hi
      have h := hw (Pi.single i 1) (by
        rw [Finset.sum_eq_single i]
        · rw [hi, zero_mul]
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · intro h
          exact absurd (Finset.mem_univ i) h)
      have := congrFun h i
      simp at this
    choose e c r he hc hr hwr using fun i => fraction_decomp (F := F) (w i) (hw0 i)
    have hm1 : m + 1 ∉ QuadraticForm.anisotropicDims F := fun h => by
      have := hF.2 h
      omega
    have hcard : (Finset.univ.filter (fun i => e i = 0)).card +
        (Finset.univ.filter (fun i => ¬ e i = 0)).card = n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have key : ∃ v : Fin n → K, v ≠ 0 ∧ ∑ i, w i * v i ^ 2 = 0 := by
      by_cases h0 : m + 1 ≤ (Finset.univ.filter (fun i => e i = 0)).card
      · refine isotropic_of_block hm1 w c r (algebraMap F⟦X⟧ K X ^ 0) _ h0 (fun i _ => hr i) ?_
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        rw [hwr i, hi']
      · have h1 : m + 1 ≤ (Finset.univ.filter (fun i => ¬ e i = 0)).card := by omega
        refine isotropic_of_block hm1 w c r (algebraMap F⟦X⟧ K X ^ 1) _ h1 (fun i _ => hr i) ?_
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        have h1 : e i = 1 := by
          have := he i
          omega
        rw [hwr i, h1]
    obtain ⟨v, hv0, hv⟩ := key
    exact hv0 (hw v hv)

end SpringerDouble

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2.H1 := by
  rintro m ⟨F, instF, inst2, hF⟩
  exact SpringerDouble.double_step m F hF
