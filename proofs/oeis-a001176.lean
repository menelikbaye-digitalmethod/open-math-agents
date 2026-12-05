import OMAStatements.S_oeis_a001176
import Mathlib
noncomputable section
abbrev φg := Real.goldenRatio
abbrev φc := Real.goldenConj
abbrev iR := Int.castRingHom
abbrev rg := Finset.range
lemma z0 (n p : ℕ) : (n : ZMod p) = 0 ↔ p ∣ n := ZMod.natCast_eq_zero_iff n p
lemma zp {p : ℕ} [Fact p.Prime] {a : ZMod p} (h : a ≠ 0) : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h
lemma dp {p q : ℕ} (h : p.Prime) (h2 : 2 ≤ q) : q ∣ p ↔ q = p := Nat.dvd_prime_two_le h h2
lemma cn {α : Type*} [Semiring α] [PartialOrder α] [IsOrderedRing α] (n : ℕ) : (0 : α) ≤ n := Nat.cast_nonneg n
lemma rn {x : ℝ} (h : 0 ≤ x) : ‖x‖ = x := Real.norm_of_nonneg h
lemma ld {m n : ℕ} (h : 0 < n) (d : m ∣ n) : m ≤ n := Nat.le_of_dvd h d
lemma zl {a b : ℕ} (h : a < b) : 0 < b := Nat.zero_lt_of_lt h
lemma cR : Continuous ((↑) : ℝ → ℂ) := Complex.continuous_ofReal
lemma mP (p : ℕ) [Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
lemma aL {F E : Type*} [Field F] [Field E] [Algebra F E] {S : Set E} {K : IntermediateField F E} : IntermediateField.adjoin F S ≤ K ↔ S ⊆ K := IntermediateField.adjoin_le_iff
lemma cf {α : Type*} [Fintype α] : Nat.card α = Fintype.card α := Nat.card_eq_fintype_card
open Module (finrank finrank_pos finrank_mul_finrank)

namespace C0

open Finset Function MeasureTheory Set intervalIntegral
open scoped ContDiff Manifold
lemma l7 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : HasCompactSupport f) (h' : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ C := by
  have b i : ∃ C, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ C :=
    (h'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (h.iteratedFDeriv i)
  choose A u using b
  refine ⟨max 0 ((range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, λ i hi y ↦ ?_⟩
  grw [u i y, ← le_max_right]
  exact le_sup' A (by grind)
lemma q8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    Integrable (λ x ↦ Real.exp x • g (Real.exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← Real.range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (λ x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g
lemma k8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    IntegrableOn (λ x ↦ x⁻¹ • g (Real.log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (q8 (λ x ↦ x⁻¹ • g (Real.log x))).symm
lemma l1 {b : ℝ} (hb : b ≠ 0) :
    Integrable λ x ↦ (1 + (b * x) ^ 2)⁻¹ :=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)
lemma j9 (x₀ : ℝ) (a : ℕ) (f : ℝ → ℝ)
    (j : AntitoneOn f (Ioc x₀ (x₀ + a))) (h : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x := by
  have b (k : ℕ) (hk : k + 1 ≤ a) :
      IntervalIntegrable f volume (x₀ + k) (x₀ + ↑(k + 1)) := by
    refine (h.mono_set ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by simp)]
    apply Set.Icc_subset_Icc <;> simp [-Nat.cast_add, hk]
  calc
    _ = ∑ i ∈ range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
    _ ≤ ∑ i ∈ range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
      gcongr with i hi
      rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
      have := b _ hi
      rify at hi this ⊢
      exact integral_mono_on_of_le_Ioo (by simp) (by simp) this λ _ _ ↦ by apply j <;> grind
    _ = _ := by
      convert! sum_integral_adjacent_intervals b
      simp [-Nat.cast_add]
lemma i1 {f c g : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i)
    (j : 0 ≤ g) (b : AntitoneOn g (Set.Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have v (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) := by
    simpa [sub_nonneg] using h k hk
  have u := Finset.sum_range_by_parts g (λ i ↦ c i - f i) n
  simp only [smul_eq_mul] at u
  simp_rw [← sub_mul, mul_comm (_ - _) (g _), u]
  rw [sub_nonneg]
  refine (sum_nonpos λ i hi ↦ ?_).trans (mul_nonneg (j (n - 1)) (v n le_rfl))
  have hi' := mem_range.mp hi
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (b (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (Nat.le_succ i)))
    (v (i + 1) (by omega))
lemma f7 {s t : Set ℝ} (j : IsOpen s)
    (b : IsClosed t) (h : t ⊆ s) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using
    exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, ℝ)) (n := ⊤) j b h
lemma l5 {R : Type*} [Ring R] {n : ℕ} (h : n ≠ 0) :
    (Polynomial.X ^ n - 1 : Polynomial R).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (1 : R) h

end C0

namespace A
open OMA.S_oeis_a001176
abbrev s5 := Filter.Tendsto (densityMod40 1 9 1) Filter.atTop (nhds (1 / 6))
abbrev s6 := Filter.Tendsto (densityMod40 1 9 2) Filter.atTop (nhds (2 / 3))
abbrev s7 := Filter.Tendsto (densityMod40 1 9 4) Filter.atTop (nhds (1 / 6))
abbrev s8 := Filter.Tendsto (densityMod40 21 29 1) Filter.atTop (nhds (1 / 2))
abbrev s9 := Filter.Tendsto (densityMod40 21 29 4) Filter.atTop (nhds (1 / 2))
end A

namespace R1
open Filter Topology Finset Matrix OMA.S_oeis_a001176

def H1 : Prop :=
  Tendsto (λ x : ℕ ↦     ((((rg x).filter λ p ↦ Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).filter
      λ p ↦ sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} % 4 = 2).card : ℝ) /
    (((rg x).filter λ p ↦ Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).card : ℝ))
    atTop (𝓝 (1 / 6))

def H2 : Prop :=
  Tendsto (λ x : ℕ ↦     ((((rg x).filter λ p ↦ Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).filter
      λ p ↦ Odd (sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k})).card : ℝ) /
    (((rg x).filter λ p ↦ Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).card : ℝ))
    atTop (𝓝 (1 / 6))

def H3 : Prop :=
  Tendsto (λ x : ℕ ↦     ((((rg x).filter λ p ↦ Nat.Prime p ∧ (p % 40 = 21 ∨ p % 40 = 29)).filter
      λ p ↦ Odd (sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k})).card : ℝ) /
    (((rg x).filter λ p ↦ Nat.Prime p ∧ (p % 40 = 21 ∨ p % 40 = 29)).card : ℝ))
    atTop (𝓝 (1 / 2))

lemma c0 (p : ℕ) (k : ℕ) :
    (!![(1 : ZMod p), 1; 1, 0]) ^ k =
      !![(Nat.fib (k + 1) : ZMod p), (Nat.fib k : ZMod p);
         (Nat.fib k : ZMod p), (Nat.fib (k + 1) : ZMod p) - (Nat.fib k : ZMod p)] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Nat.fib]
  | succ k ih =>
    rw [pow_succ', ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [mul_apply, Fin.sum_univ_two, Nat.fib_add_two]; try ring)

lemma i5 (p : ℕ) (k : ℕ) :
    ((!![(1 : ZMod p), 1; 1, 0]) ^ k).det = (-1 : ZMod p) ^ k := by
  rw [Matrix.det_pow, det_fin_two]
  simp

lemma n1 (p : ℕ) : IsUnit (!![(1 : ZMod p), 1; 1, 0]) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_fin_two]
  simp

lemma c1 {p d : ℕ} (b : p.Prime) :
    (∀ n : ℕ, Nat.fib (n + d) % p = Nat.fib n % p) ↔
      (!![(1 : ZMod p), 1; 1, 0]) ^ d = 1 := by
  have : Fact p.Prime := ⟨b⟩
  constructor
  · intro h
    have q : (Nat.fib d : ZMod p) = 0 := by
      have := h 0
      rw [zero_add, Nat.fib_zero, Nat.zero_mod] at this
      exact (z0 _ p).mpr (Nat.dvd_of_mod_eq_zero this)
    have r : (Nat.fib (d + 1) : ZMod p) = 1 := by
      have := h 1
      rw [add_comm 1 d, Nat.fib_one] at this
      have v : Nat.fib (d + 1) % p = 1 % p := this
      rw [← ZMod.natCast_mod (Nat.fib (d + 1)) p, v, ZMod.natCast_mod, Nat.cast_one]
    rw [c0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q, r]
  · intro k n
    have e : (!![(1 : ZMod p), 1; 1, 0]) ^ (n + d) = (!![(1 : ZMod p), 1; 1, 0]) ^ n := by
      rw [pow_add, k, mul_one]
    have u := congrFun (congrFun e 0) 1
    rw [c0, c0] at u
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one] at u
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp u

lemma i2 {p : ℕ} (h : p.Prime) :
    pisanoPeriod p = orderOf (!![(1 : ZMod p), 1; 1, 0]) := by
  have : Fact p.Prime := ⟨h⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  have v : IsUnit M := n1 p
  obtain ⟨u, z⟩ := v
  have j : 0 < orderOf M := by
    rw [← z, orderOf_units]
    exact orderOf_pos u
  have r : {d : ℕ | 0 < d ∧ ∀ n : ℕ, Nat.fib (n + d) % p = Nat.fib n % p}.Nonempty :=
    ⟨orderOf M, j, (c1 h).mpr (pow_orderOf_eq_one M)⟩
  have b := Nat.sInf_mem r
  have e : pisanoPeriod p ≤ orderOf M :=
    Nat.sInf_le ⟨j, (c1 h).mpr (pow_orderOf_eq_one M)⟩
  have k : orderOf M ≤ pisanoPeriod p := by
    have q : M ^ pisanoPeriod p = 1 :=
      (c1 h).mp b.2
    exact ld b.1 (orderOf_dvd_of_pow_eq_one q)
  exact le_antisymm e k
lemma b7 {p k : ℕ} (b : p.Prime) :
    p ∣ Nat.fib k ↔
      (!![(1 : ZMod p), 1; 1, 0]) ^ k = (Nat.fib (k + 1) : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have : Fact p.Prime := ⟨b⟩
  rw [c0]
  constructor
  · intro d
    have v : (Nat.fib k : ZMod p) = 0 := (z0 _ p).mpr d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v]
  · intro h
    have u := congrFun (congrFun h 0) 1
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
      Matrix.smul_apply, one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at u
    exact (z0 _ p).mp u
lemma a0 {p : ℕ} (j : p.Prime) :
    let rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
    0 < rho ∧ ∀ k : ℕ, p ∣ Nat.fib k ↔ rho ∣ k := by
  have : Fact p.Prime := ⟨j⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  have q := i2 j
  have r : 0 < pisanoPeriod p := by
    rw [q]
    obtain ⟨u, τ⟩ := n1 p
    rw [← τ, orderOf_units]
    exact orderOf_pos u
  have l : p ∣ Nat.fib (pisanoPeriod p) := by
    have α : M ^ pisanoPeriod p = 1 := by
      rw [q]; exact pow_orderOf_eq_one M
    have d := congrFun (congrFun α 0) 1
    rw [c0] at d
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at d
    exact (z0 _ p).mp d
  set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
  have ε : {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}.Nonempty := ⟨_, r, l⟩
  have v := Nat.sInf_mem ε
  refine ⟨v.1, λ k ↦ ?_⟩
  have m : ∀ a b : ℕ, p ∣ Nat.fib a → p ∣ Nat.fib b → p ∣ Nat.fib (a + b) := by
    intro a b μ ρ
    rw [b7 j] at μ ρ ⊢
    have β : M ^ (a + b) = ((Nat.fib (a + 1) : ZMod p) * (Nat.fib (b + 1) : ZMod p)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [pow_add, μ, ρ, smul_mul_smul_comm, mul_one]
    have d := congrFun (congrFun β 0) 1
    rw [c0] at d
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
      Matrix.smul_apply, one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at d
    exact (b7 j).mp ((z0 _ p).mp d)
  have e : ∀ t : ℕ, p ∣ Nat.fib (rho * t) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht => rw [Nat.mul_succ]; exact m (rho * t) rho iht v.2
  constructor
  · intro φ
    by_contra η
    have z : 0 < k % rho := Nat.pos_of_ne_zero (λ h ↦ η (Nat.dvd_of_mod_eq_zero h))
    have γ : k % rho < rho := Nat.mod_lt k v.1
    have δ : rho * (k / rho) + k % rho = k := Nat.div_add_mod k rho
    have n := (b7 j).mp (e (k / rho))
    have f := (b7 j).mp φ
    have x : (Nat.fib (rho * (k / rho) + 1) : ZMod p) ≠ 0 := by
      intro ψ
      have c := i5 p (rho * (k / rho))
      rw [n, ψ, zero_smul, Matrix.det_zero] at c
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) c.symm
    have g : M ^ (k % rho) =
        ((Nat.fib (rho * (k / rho) + 1) : ZMod p)⁻¹ * (Nat.fib (k + 1) : ZMod p)) •
          (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      have θ : M ^ (rho * (k / rho)) * M ^ (k % rho) = M ^ k := by rw [← pow_add, δ]
      rw [n, f, smul_mul_assoc, one_mul] at θ
      have ι := congrArg ((Nat.fib (rho * (k / rho) + 1) : ZMod p)⁻¹ • ·) θ
      rw [smul_smul, smul_smul, inv_mul_cancel₀ x, one_smul] at ι
      exact ι
    have d := congrFun (congrFun g 0) 1
    rw [c0] at d
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
      Matrix.smul_apply, one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at d
    have y : p ∣ Nat.fib (k % rho) := (z0 _ p).mp d
    have σ : rho ≤ k % rho := Nat.sInf_le ⟨z, y⟩
    omega
  · rintro ⟨t, rfl⟩
    exact e t

lemma l2 {p : ℕ} (v : p.Prime) (d : p ≠ 2) :
    let rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
    (Odd rho → fibZeros p = 4) ∧
    (rho % 4 = 2 → fibZeros p = 1) ∧
    (rho % 4 = 0 → fibZeros p = 2) := by
  have : Fact p.Prime := ⟨v⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
  obtain ⟨l, e⟩ := a0 v
  have φ : p ∣ Nat.fib rho := (e rho).mpr (dvd_refl rho)
  have n : M ^ rho = (Nat.fib (rho + 1) : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    (b7 v).mp φ
  set c : ZMod p := (Nat.fib (rho + 1) : ZMod p)
  
  have g := i2 v
  have γ : rho ∣ pisanoPeriod p := by
    have h1 : p ∣ Nat.fib (pisanoPeriod p) := by
      have hpow : M ^ pisanoPeriod p = 1 := by
        rw [g]; exact pow_orderOf_eq_one M
      have x := congrFun (congrFun hpow 0) 1
      rw [c0] at x
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
        one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at x
      exact (z0 _ p).mp x
    exact (e _).mp h1
  obtain ⟨q, hq⟩ := γ
  have ψ : fibZeros p = q := by
    unfold fibZeros
    rw [hq]
    have hset : (rg (rho * q)).filter (λ k ↦ Nat.fib k % p = 0) =
        (rg q).image (λ j ↦ rho * j) := by
      ext k
      simp only [mem_filter, mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hmod⟩
        obtain ⟨j, rfl⟩ := (e k).mp (Nat.dvd_of_mod_eq_zero hmod)
        exact ⟨j, Nat.lt_of_mul_lt_mul_left hk, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Nat.mul_lt_mul_of_pos_left hj l,
          Nat.mod_eq_zero_of_dvd ((e _).mpr (dvd_mul_right rho j))⟩
    rw [hset, Finset.card_image_of_injective _ (λ a b h ↦ Nat.eq_of_mul_eq_mul_left l h),
      Finset.card_range]
  have μ : q = orderOf c := by
    have τ : ∀ t : ℕ, M ^ (rho * t) = 1 ↔ c ^ t = 1 := by
      intro t
      rw [pow_mul, n, smul_pow, one_pow]
      constructor
      · intro h
        have δ := congrFun (congrFun h 0) 0
        simpa using δ
      · intro h
        rw [h, one_smul]
    have ε : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      have hord_pos : 0 < pisanoPeriod p := by
        rw [g]
        obtain ⟨u, hu⟩ := n1 p
        rw [← hu, orderOf_units]
        exact orderOf_pos u
      omega
    have f : c ^ q = 1 := (τ q).mp (by rw [← hq, g]; exact pow_orderOf_eq_one M)
    have hle1 : orderOf c ≤ q := ld ε (orderOf_dvd_of_pow_eq_one f)
    have h8 : q ≤ orderOf c := by
      have hc_ne : c ≠ 0 := by
        intro h0
        rw [h0, zero_pow ε.ne'] at f
        exact zero_ne_one f
      have ι : 0 < orderOf c := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q, ε, f⟩)
      have h6 : M ^ (rho * orderOf c) = 1 := (τ (orderOf c)).mpr (pow_orderOf_eq_one c)
      have h9 : pisanoPeriod p ∣ rho * orderOf c := by
        rw [g]; exact orderOf_dvd_of_pow_eq_one h6
      rw [hq] at h9
      exact ld ι ((mul_dvd_mul_iff_left l.ne').mp h9)
    exact le_antisymm h8 hle1
  have hfz : fibZeros p = orderOf c := ψ.trans μ
  have y : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by linear_combination -h
    have hd2 : p ∣ 2 := (z0 2 p).mp h2
    have := ld (by decide) hd2
    have := v.two_le
    omega
  have α : c ^ 2 = (-1 : ZMod p) ^ rho := by
    have hdet := i5 p rho
    rw [n, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
    exact hdet
  refine ⟨?_, ?_, ?_⟩
  · 
    intro hodd
    rw [hfz]
    rw [hodd.neg_one_pow] at α
    have hc4 : c ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, α]; ring
    have ρ : orderOf c ∣ 4 := orderOf_dvd_of_pow_eq_one hc4
    have ω : orderOf c ≠ 1 := by
      intro h1
      have hc1 : c = 1 := orderOf_eq_one_iff.mp h1
      rw [hc1, one_pow] at α
      exact y α.symm
    have hne2 : orderOf c ≠ 2 := by
      intro h2
      have := pow_orderOf_eq_one c
      rw [h2, α] at this
      exact y this
    have hle4 : orderOf c ≤ 4 := ld (by decide) ρ
    interval_cases orderOf c
    · norm_num at ρ
    · exact (ω rfl).elim
    · exact (hne2 rfl).elim
    · norm_num at ρ
    · rfl
  · 
    intro hmod2
    rw [hfz]
    let m := rho / 2
    have η : rho = 2 * m := by dsimp only [m]; omega
    have h7 : Odd m := by dsimp only [m]; exact ⟨rho / 4, by omega⟩
    have θ : 0 < m := by omega
    have hm_lt : m < rho := by omega
    have σ : (Nat.fib m : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ Nat.fib m := (z0 _ p).mp h0
      have := ld θ ((e m).mp hd)
      omega
    have β : M ^ m * M ^ m = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [← pow_add, ← two_mul, ← η, n]
    set a : ZMod p := (Nat.fib (m + 1) : ZMod p)
    set b : ZMod p := (Nat.fib m : ZMod p)
    have x := congrFun (congrFun β 0) 1
    have δ := congrFun (congrFun β 0) 0
    rw [c0] at x δ
    simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, Matrix.smul_apply, one_apply_eq,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one] at x δ
    have h2a : b = 2 * a := by
      have h3 : b * (2 * a - b) = 0 := by linear_combination x
      have h0 := (mul_eq_zero.mp h3).resolve_left σ
      linear_combination -h0
    have r := i5 p m
    rw [c0, det_fin_two] at r
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one] at r
    have z : c = -((-1 : ZMod p) ^ m) := by
      linear_combination -δ - r - a * h2a
    rw [h7.neg_one_pow, neg_neg] at z
    rw [z, orderOf_one]
  · 
    intro hmod0
    rw [hfz]
    let m := rho / 2
    have η : rho = 2 * m := by dsimp only [m]; omega
    have h4 : Even m := by dsimp only [m]; exact ⟨rho / 4, by omega⟩
    have θ : 0 < m := by omega
    have hm_lt : m < rho := by omega
    have σ : (Nat.fib m : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ Nat.fib m := (z0 _ p).mp h0
      have := ld θ ((e m).mp hd)
      omega
    have β : M ^ m * M ^ m = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [← pow_add, ← two_mul, ← η, n]
    set a : ZMod p := (Nat.fib (m + 1) : ZMod p)
    set b : ZMod p := (Nat.fib m : ZMod p)
    have x := congrFun (congrFun β 0) 1
    have δ := congrFun (congrFun β 0) 0
    rw [c0] at x δ
    simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, Matrix.smul_apply, one_apply_eq,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one] at x δ
    have h2a : b = 2 * a := by
      have h3 : b * (2 * a - b) = 0 := by linear_combination x
      have h0 := (mul_eq_zero.mp h3).resolve_left σ
      linear_combination -h0
    have r := i5 p m
    rw [c0, det_fin_two] at r
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one] at r
    have z : c = -((-1 : ZMod p) ^ m) := by
      linear_combination -δ - r - a * h2a
    rw [h4.neg_one_pow] at z
    rw [z]
    have h2 : (-1 : ZMod p) ^ 2 = 1 := by ring
    have h5 : orderOf (-1 : ZMod p) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have ω : orderOf (-1 : ZMod p) ≠ 1 := λ h1 ↦ y (orderOf_eq_one_iff.mp h1)
    have h8 : orderOf (-1 : ZMod p) ≤ 2 := ld (by decide) h5
    interval_cases orderOf (-1 : ZMod p)
    · norm_num at h5
    · exact (ω rfl).elim
    · rfl

lemma i6 {p : ℕ} (u : p.Prime) (b : p ≠ 2)
    (j : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ s α β : ZMod p, s ≠ 0 ∧ α * β = -1 ∧
      ∀ n : ℕ, s * (Nat.fib n : ZMod p) = α ^ n - β ^ n := by
  have : Fact p.Prime := ⟨u⟩
  have q : p ≠ 5 := by omega
  
  have g : IsSquare (5 : ZMod p) := by
    have c : legendreSym p 5 = 1 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have r := legendreSym.quadratic_reciprocity b (by decide : (5 : ℕ) ≠ 2) q
      have z : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
        exact ((show Even (5 / 2 : ℕ) by decide).mul_left (p / 2)).neg_one_pow
      rw [z] at r
      have v : ((p : ℤ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := by
        rw [Int.cast_natCast, ZMod.natCast_mod]
      have y : legendreSym 5 (p : ℤ) = 1 := by
        rcases j with h1 | h4
        · rw [legendreSym.eq_one_iff]
          · rw [v, h1]; exact ⟨1, by norm_num⟩
          · rw [v, h1]; norm_num
        · rw [legendreSym.eq_one_iff]
          · rw [v, h4]; exact ⟨2, by norm_num⟩
          · rw [v, h4]
            intro m
            have f := (z0 4 5).mp m
            norm_num at f
      rw [y, one_mul] at r
      exact r
    simpa using (legendreSym.eq_one_iff p (by
      intro m
      have f : p ∣ 5 := (z0 5 p).mp (by simpa using m)
      exact q ((dp (by decide : Nat.Prime 5) u.two_le).mp f))).mp c
  obtain ⟨s, a⟩ := g
  have e : s ^ 2 = 5 := by rw [sq, ← a]
  have l : s ≠ 0 := by
    intro m
    rw [m, zero_pow (by decide)] at e
    have t : p ∣ 5 := (z0 5 p).mp e.symm
    exact q ((dp (by decide : Nat.Prime 5) u.two_le).mp t)
  have d : (2 : ZMod p) ≠ 0 := by
    intro m
    have x : p ∣ 2 := (z0 2 p).mp m
    exact b ((dp Nat.prime_two u.two_le).mp x)
  let α : ZMod p := (1 + s) / 2
  let β : ZMod p := (1 - s) / 2
  have hα2 : α ^ 2 = α + 1 := by
    dsimp only [α]
    field_simp [d]
    linear_combination e
  have hβ2 : β ^ 2 = β + 1 := by
    dsimp only [β]
    field_simp [d]
    linear_combination e
  have hαβ : α * β = -1 := by
    dsimp only [α, β]
    field_simp [d]
    linear_combination -e
  
  have k : ∀ n : ℕ, s * (Nat.fib n : ZMod p) = α ^ n - β ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp
      | 1 =>
        simp only [Nat.fib_one, Nat.cast_one, mul_one, pow_one, α, β]
        field_simp [d]
        ring
      | n + 2 =>
        rw [Nat.fib_add_two, Nat.cast_add, mul_add, ih n (by omega), ih (n + 1) (by omega)]
        rw [pow_add α n 2, pow_add β n 2, hα2, hβ2]
        ring
  exact ⟨s, α, β, l, hαβ, k⟩

lemma c2 {p : ℕ} (b : p.Prime)
    (j : p % 5 = 1 ∨ p % 5 = 4) (u : p % 4 = 3) :
    sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} % 4 = 2 := by
  have : Fact p.Prime := ⟨b⟩
  have x : p ≠ 2 := by omega
  obtain ⟨s, α, β, η, hαβ, v⟩ := i6 b x j
  have hα : α ≠ 0 := by
    intro h
    rw [h, zero_mul] at hαβ
    exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hβ : β ≠ 0 := by
    intro h
    rw [h, mul_zero] at hαβ
    exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have c : (-1 : ZMod p) ≠ 1 := by
    intro h
    have f : (2 : ZMod p) = 0 := by linear_combination -h
    have a : p ∣ 2 := (z0 2 p).mp f
    have := ld (by decide) a
    have := b.two_le
    omega
  obtain ⟨_, l⟩ := a0 b
  let r := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
  let m := (p - 1) / 2
  have γ : 2 * m = p - 1 := by dsimp [m]; omega
  have d : Odd m := ⟨(p - 1) / 4, by dsimp [m]; omega⟩
  have e : r ∣ 2 * m := by
    apply (l _).mp
    rw [γ]
    have q := v (p - 1)
    rw [zp hα, zp hβ, sub_self] at q
    exact (z0 _ p).mp ((mul_eq_zero.mp q).resolve_left η)
  have n : ¬ r ∣ m := by
    intro a
    have δ := (z0 _ p).mpr ((l _).mpr a)
    have y := v m
    rw [δ, mul_zero] at y
    have y' : α ^ m = β ^ m := sub_eq_zero.mp y.symm
    have z : α ^ m * β ^ m = -1 := by
      rw [← mul_pow, hαβ, d.neg_one_pow]
    rw [← y', ← pow_two, ← pow_mul, mul_comm m 2, γ,
      zp hα] at z
    exact c z.symm
  have g : ¬ Odd r := by
    intro θ
    exact n (θ.coprime_two_right.dvd_of_dvd_mul_left e)
  have ε : ¬ 4 ∣ r := by
    intro h
    have t : 4 ∣ 2 * m := h.trans e
    rw [Nat.odd_iff] at d
    omega
  change r % 4 = 2
  rw [Nat.odd_iff] at g
  omega

lemma j0 {p : ℕ} (j : p.Prime) (b : p % 40 = 21 ∨ p % 40 = 29) :
    sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} % 4 ≠ 0 := by
  have : Fact p.Prime := ⟨j⟩
  have t : p ≠ 2 := by omega
  have r : p % 5 = 1 ∨ p % 5 = 4 := by omega
  obtain ⟨s, α, β, n, hαβ, l⟩ := i6 j t r
  have d : (2 : ZMod p) ≠ 0 := by
    intro c
    have x : p ∣ 2 := (z0 2 p).mp c
    have := ld (by decide) x
    omega
  
  let h := (p - 1) / 2
  have e : 2 * h = p - 1 := by dsimp only [h]; omega
  have q : Even h := ⟨(p - 1) / 4, by dsimp only [h]; omega⟩
  have f : 0 < h := by dsimp only [h]; omega
  have hα_ne : α ≠ 0 := λ c ↦ by rw [c, zero_mul] at hαβ; exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hβ_ne : β ≠ 0 := λ c ↦ by rw [c, mul_zero] at hαβ; exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hα_sq : (α ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm h 2, e]
    exact zp hα_ne
  have hβ_sq : (β ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm h 2, e]
    exact zp hβ_ne
  have u : α ^ h * β ^ h = 1 := by
    rw [← mul_pow, hαβ, q.neg_one_pow]
  have hαβ_eq : α ^ h = β ^ h := by
    rcases sq_eq_one_iff.mp hα_sq with h1 | h1 <;> rcases sq_eq_one_iff.mp hβ_sq with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, one_mul] at u
      have m : (2 : ZMod p) = 0 := by linear_combination -u
      exact absurd m d
    · rw [h1, h2, mul_one] at u
      have m : (2 : ZMod p) = 0 := by linear_combination -u
      exact absurd m d
    · rw [h1, h2]
  have z : p ∣ Nat.fib h := by
    have γ : s * (Nat.fib h : ZMod p) = 0 := by rw [l h, hαβ_eq, sub_self]
    exact (z0 _ p).mp ((mul_eq_zero.mp γ).resolve_left n)
  obtain ⟨_, v⟩ := a0 j
  have y : sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} ∣ h := (v h).mp z
  intro g
  have a : 4 ∣ h := (Nat.dvd_of_mod_eq_zero g).trans y
  have : h % 4 = 2 := by dsimp only [h]; omega
  omega
lemma main : H1 → H2 → H3 → (A.s5 ∧ A.s6 ∧
      A.s7 ∧ A.s8 ∧
      A.s9) := by
  classical
  intro m a ι
  
  have q : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      let j := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
      (fibZeros p = 1 ↔ j % 4 = 2) ∧
      (fibZeros p = 2 ↔ j % 4 = 0) ∧
      (fibZeros p = 4 ↔ Odd j) := by
    intro p b θ
    obtain ⟨g, m', a'⟩ := l2 b θ
    set j := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
    have d : Odd j ∨ j % 4 = 2 ∨ j % 4 = 0 := by
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | ho
      · by_cases γ : j % 4 = 0
        · exact Or.inr (Or.inr γ)
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inl ho
    refine ⟨⟨λ hv ↦ ?_, m'⟩, ⟨λ hv ↦ ?_, a'⟩, ⟨λ hv ↦ ?_, g⟩⟩
    · rcases d with ho | hm2 | hm0
      · rw [g ho] at hv; omega
      · exact hm2
      · rw [a' hm0] at hv; omega
    · rcases d with ho | hm2 | hm0
      · rw [g ho] at hv; omega
      · rw [m' hm2] at hv; omega
      · exact hm0
    · rcases d with ho | hm2 | hm0
      · exact ho
      · rw [m' hm2] at hv; omega
      · rw [a' hm0] at hv; omega
  
  have z : Tendsto (densityMod40 1 9 1) atTop (𝓝 (1 / 6)) := by
    refine m.congr λ x ↦ ?_
    unfold densityMod40 primesMod40
    congr 3
    apply filter_congr
    intro p b
    obtain ⟨_, u, e⟩ := mem_filter.mp b
    exact (q u (by omega)).1.symm
  
  have y : Tendsto (densityMod40 1 9 4) atTop (𝓝 (1 / 6)) := by
    refine a.congr λ x ↦ ?_
    unfold densityMod40 primesMod40
    congr 3
    apply filter_congr
    intro p b
    obtain ⟨_, u, e⟩ := mem_filter.mp b
    exact (q u (by omega)).2.2.symm
  
  have c : Tendsto (densityMod40 1 9 2) atTop (𝓝 (2 / 3)) := by
    have h : Tendsto (λ x : ℕ ↦         1 - densityMod40 1 9 1 x - densityMod40 1 9 4 x)
        atTop (𝓝 (1 - 1 / 6 - 1 / 6 : ℝ)) :=
      (tendsto_const_nhds.sub z).sub y
    rw [show (1 - 1 / 6 - 1 / 6 : ℝ) = 2 / 3 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 42] with x hx
    have α : (primesMod40 1 9 x).Nonempty :=
      ⟨41, mem_filter.mpr ⟨mem_range.mpr (by omega), by decide, Or.inl (by decide)⟩⟩
    have n : ((primesMod40 1 9 x).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr α).ne'
    set S := primesMod40 1 9 x
    have r : (S.filter (λ p ↦ fibZeros p = 1)).card +
        (S.filter (λ p ↦ fibZeros p = 2)).card +
        (S.filter (λ p ↦ fibZeros p = 4)).card = S.card := by
      have δ : Disjoint (S.filter (λ p ↦ fibZeros p = 1))
          (S.filter (λ p ↦ fibZeros p = 2)) :=
        Finset.disjoint_filter.mpr λ _ _ m a ↦ by omega
      have β : Disjoint (S.filter (λ p ↦ fibZeros p = 1) ∪
          S.filter (λ p ↦ fibZeros p = 2))
          (S.filter (λ p ↦ fibZeros p = 4)) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr λ _ _ m g ↦ by omega,
          Finset.disjoint_filter.mpr λ _ _ a g ↦ by omega⟩
      rw [← card_union_of_disjoint δ, ← card_union_of_disjoint β]
      congr 1
      ext p
      simp only [Finset.mem_union, mem_filter]
      constructor
      · rintro ((⟨b, _⟩ | ⟨b, _⟩) | ⟨b, _⟩) <;> exact b
      · intro b
        obtain ⟨_, u, e⟩ := mem_filter.mp b
        obtain ⟨g, m', a'⟩ := l2 u (by omega)
        set j := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
        rcases Nat.even_or_odd j with ⟨k, hk⟩ | ho
        · by_cases γ : j % 4 = 0
          · exact Or.inl (Or.inr ⟨b, a' γ⟩)
          · exact Or.inl (Or.inl ⟨b, m' (by omega)⟩)
        · exact Or.inr ⟨b, g ho⟩
    unfold densityMod40
    have t : ((S.filter (λ p ↦ fibZeros p = 1)).card : ℝ) +
        ((S.filter (λ p ↦ fibZeros p = 2)).card : ℝ) +
        ((S.filter (λ p ↦ fibZeros p = 4)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast r
    field_simp [n]
    linarith
  
  have v : Tendsto (densityMod40 21 29 4) atTop (𝓝 (1 / 2)) := by
    refine ι.congr λ x ↦ ?_
    unfold densityMod40 primesMod40
    congr 3
    apply filter_congr
    intro p b
    obtain ⟨_, u, e⟩ := mem_filter.mp b
    exact (q u (by omega)).2.2.symm
  
  have l : Tendsto (densityMod40 21 29 1) atTop (𝓝 (1 / 2)) := by
    have h : Tendsto (λ x : ℕ ↦ 1 - densityMod40 21 29 4 x)
        atTop (𝓝 (1 - 1 / 2 : ℝ)) := tendsto_const_nhds.sub v
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 30] with x hx
    have α : (primesMod40 21 29 x).Nonempty :=
      ⟨29, mem_filter.mpr ⟨mem_range.mpr (by omega), by decide, Or.inr (by decide)⟩⟩
    have n : ((primesMod40 21 29 x).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr α).ne'
    set S := primesMod40 21 29 x
    have r : (S.filter (λ p ↦ fibZeros p = 1)).card +
        (S.filter (λ p ↦ fibZeros p = 4)).card = S.card := by
      have ε : Disjoint (S.filter (λ p ↦ fibZeros p = 1))
          (S.filter (λ p ↦ fibZeros p = 4)) :=
        Finset.disjoint_filter.mpr λ _ _ m g ↦ by omega
      rw [← card_union_of_disjoint ε]
      congr 1
      ext p
      simp only [Finset.mem_union, mem_filter]
      constructor
      · rintro (⟨b, _⟩ | ⟨b, _⟩) <;> exact b
      · intro b
        obtain ⟨_, u, e⟩ := mem_filter.mp b
        obtain ⟨g, m', _⟩ := l2 u (by omega)
        have η := j0 u e
        set j := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
        rcases Nat.even_or_odd j with ⟨k, hk⟩ | ho
        · exact Or.inl ⟨b, m' (by omega)⟩
        · exact Or.inr ⟨b, g ho⟩
    unfold densityMod40
    have t : ((S.filter (λ p ↦ fibZeros p = 1)).card : ℝ) +
        ((S.filter (λ p ↦ fibZeros p = 4)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast r
    field_simp [n]
    linarith
  exact ⟨z, c, y, l, v⟩

end R1

section

open scoped Topology ContDiff
open Filter Metric Real Finset Function

namespace SchwartzMap

variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ1 : φ =ᶠ[𝓝 0] 1)
  (f : 𝓢(E, F))

include hφ hφc hφ1 in
lemma tendsto_seminorm_smulLeftCLM_comp_smul_sub (k n : ℕ) :
    Tendsto
      (λ ε : ℝ ↦ (smulLeftCLM F (λ x ↦ φ (ε • x)) f - f).seminorm ℝ k n) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, u, hφr⟩ := eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, v, j⟩ := C0.l7 hφc hφ n
  have hψ : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (λ z ↦ φ z - 1) y‖ ≤ A + 1 := by
    rintro (- | i) hi y
    · grind [norm_iteratedFDeriv_zero, norm_sub_le, norm_one, j 0 hi y]
    · rw [fun_iteratedFDeriv_sub_apply (hφ.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      linarith [j _ hi y]
  refine squeeze_zero' (g := λ ε ↦
      ‖ε‖ * (∑ i ∈ range (n + 1), n.choose i * (A + 1) * f.seminorm ℝ (k + 1) (n - i)) / r)
    (.of_forall λ _ ↦ apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have b : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (λ y ↦ φ (ε • y) - 1) x‖ ≤ A + 1 := by
    intro i hi x
    rw [iteratedFDeriv_comp_const_smul (f := λ z ↦ φ z - 1) _
      ((hφ.sub contDiff_const).of_le (mod_cast le_top)), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have h : ⇑(smulLeftCLM F (λ x ↦ φ (ε • x)) f - f) = λ x ↦ (φ (ε • x) - 1) • f x := by
    ext x
    simp [show (λ x ↦ φ (ε • x)).HasTemperateGrowth by fun_prop, sub_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) λ x ↦ ?_
  rw [h, le_div_iff₀ u]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have : (λ y ↦ (φ (ε • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y d
      simp [hφr (ε • y) d]
    calc
      _ = (0 : ℝ) := by simp [(this.iteratedFDeriv ℝ n).eq_of_nhds]
      _ ≤ _ := by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (λ y ↦ (φ (ε • y) - 1) • f y) x‖ * (‖ε‖ * ‖x‖) := by
          gcongr
      _ ≤ ‖ε‖ * ∑ i ∈ range (n + 1), n.choose i *
            ‖iteratedFDeriv ℝ i (λ y ↦ φ (ε • y) - 1) x‖ *
            (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
          grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
          simp only [mul_sum, sum_mul]
          exact (sum_congr rfl λ _ _ ↦ by ring).le
      _ ≤ _ := by
          gcongr with i hi
          · exact b i (by grind) x
          · exact le_seminorm ℝ _ _ f x

include hφ hφc hφ1 in
lemma tendsto_smulLeftCLM_comp_smul :
    Tendsto (λ ε : ℝ ↦ smulLeftCLM F (λ x ↦ φ (ε • x)) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (tendsto_seminorm_smulLeftCLM_comp_smul_sub hφ hφc hφ1 f k n).eventually
    (isOpen_Iio.mem_nhds hδ)

lemma dense_hasCompactSupport [FiniteDimensional ℝ E] :
    Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  intro f
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩ with hb
  refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h : HasCompactSupport (λ x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  rw [smulLeftCLM_apply <| h.hasTemperateGrowth <| b.contDiff.comp <| contDiff_const_smul _]
  exact h.smul_right

end SchwartzMap
end

section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap
  Function
open scoped Topology ContDiff ComplexConjugate

namespace SchwartzMap

variable (ψ : 𝓢(ℝ, ℂ)) (u : ℝ)
def Q : ℝ := (𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0
lemma Q_nonneg : 0 ≤ ψ.Q := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
lemma continuous_Q : Continuous Q :=
  (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (0, 0)).comp (by fun_prop)).add
    (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (2, 0)).comp (by fun_prop))
lemma norm_fourier_le_Q_mul : ‖𝓕 ψ u‖ ≤ ψ.Q * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2), Q]
  have h := norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]

end SchwartzMap

namespace WI
lemma i7 {x : ℝ} (hx : 0 < x) {s : ℂ} (h : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using h), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

variable (f : ℕ → ℝ) (A : ℝ) (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ)
abbrev c₀ := π⁻¹ * 2⁻¹
def S₁ : ℂ := ∑' n, term (λ n : ℕ ↦ (f n : ℂ)) σ n * φ (c₀ * log (n / x))
def S₂ : ℂ := A * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), rexp (-u * (σ - 1)) * φ (c₀ * u)
def S : ℂ := S₁ f σ φ x - S₂ A σ φ x
lemma v1 : S₂ A 1 φ x = A * ∫ u in Ici (-log x), φ (c₀ * u) := by
  simp [S₂]

variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ} (bound : ∀ n, ∑ i ∈ .range n, f i ≤ C * n)
  (hG : ContinuousOn G {s | 1 ≤ s.re})
  (hG' : EqOn G (λ s ↦ LSeries (λ n : ℕ ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) (hpos : 0 ≤ f)

include bound hpos in
lemma u8 : 0 ≤ C := (hpos 0).trans (by simpa using bound 1)

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include hpos bound hσ in
lemma t4 : LSeriesSummable (λ n : ℕ ↦ (f n : ℂ)) (σ : ℂ) := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hpos zero_le_one (by simpa)
  refine isBigO_of_le' (c := 2 * C) _ λ n ↦ ?_
  rw [norm_of_nonneg (Finset.sum_nonneg λ k _ ↦ hpos k), rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ .range (2 * n), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (by grind) λ k _ _ ↦ hpos k
    _ ≤ _ := (bound (2 * n)).trans_eq (by push_cast; ring)

include hx in
lemma l8 {n : ℕ} (h : n ≠ 0) (t : ℝ) :
    (𝐞 (-(c₀ * log (n / x) * t)) : ℂ) = x ^ (t * I) / n ^ (t * I) := by
  simp [fourierChar_apply, cpow_def_of_ne_zero, hx.ne', h, ← Complex.exp_sub, log_div,
    ofReal_log, hx.le]
  congr
  field

include bound hpos hx hσ in
lemma o5 :
    S₁ f σ (𝓕 ψ) x = ∫ t : ℝ, LSeries (λ n : ℕ ↦ (f n : ℂ)) (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term (λ n : ℕ ↦ (f n : ℂ)) σ n * 𝐞 (-(c₀ * log (n / x) * t)) • ψ t := by
      simp [S₁, fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (λ n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (λ n : ℕ ↦ (f n : ℂ)) σ n‖).mono' (by fun_prop)
          (.of_forall λ t ↦ by simp)
      · simpa [integral_const_mul] using
          (t4 bound hpos hσ).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases h : n = 0
      · simp [*]
      rw [Circle.smul_def, l8 hx h]
      simp [cpow_add, field, *]

include hx hσ in
lemma g8 (t : ℝ) :
    ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      x ^ (t * I) / (σ + t * I - 1) := by
  have : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
    rw [integral_Ici_eq_integral_Ioi]
    congr with u
    push_cast [fourierChar_apply, ← Complex.exp_add]
    congr 1
    field
  rw [this, i7 hx (by simpa using hσ), ofReal_cpow hx.le,
    mul_div_assoc', ← cpow_add _ _ (mod_cast hx.ne')]
  push_cast
  ring_nf

include hx hσ in
lemma l9 :
    S₂ A σ (𝓕 ψ) x = A * ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have h : IntegrableOn (λ u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [neg_mul, mul_neg, mul_comm _ (σ - 1)] using
      exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ)
  rw [S₂, mul_assoc]; congr 1
  calc
  _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
      ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * (c₀ * u))) • ψ t := by
    simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
  _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ :=
    congr(_ * $(integral_integral_swap ((Integrable.mul_prod h ψ.integrable.norm).mono'
      (by fun_prop) (.of_forall λ ⟨u, t⟩ ↦ by simp [Complex.norm_exp]))))
  _ = _ := by
    rw [← integral_const_mul]
    congr with t
    simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
    rw [← mul_assoc, g8 hx hσ]
    ring

include hx in
lemma k0 : Continuous λ t : ℝ ↦ (x : ℂ) ^ (t * I) :=
  continuous_const.cpow (by fun_prop) (by simp [hx])

include bound hpos hG hG' hx in
lemma j5 {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    {σ : ℝ} (hσ : 1 < σ) : S f A σ (𝓕 ψ) x = ∫ t : ℝ, G (σ + t * I) * ψ t * x ^ (t * I) := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have h := k0 hx
  have u : Continuous λ t : ℝ ↦ G (σ + t * I) :=
    hG.comp_continuous (by fun_prop) λ t ↦ (hσt t).le
  have j : Integrable λ t : ℝ ↦ G (σ + t * I) * ψ t * x ^ (t * I) :=
    ((u.mul ψ.continuous).mul h).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have b : Integrable λ t : ℝ ↦ A * (1 / (σ + t * I - 1) * ψ t * x ^ (t * I)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.mul_left.mul_right.mul_left
  rw [S, o5 bound hpos ψ hx hσ, l9 ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add j b]
  refine integral_congr_ae (.of_forall λ t ↦ ?_)
  simp only [hG' (hσt t)]
  ring

end FourierIdentities

section Weight

variable {a c t x : ℝ} {n : ℕ}
def w (t : ℝ) : ℝ := (t * (1 + (c₀ * log t) ^ 2))⁻¹
lemma r1 (h : 0 ≤ t) : 0 ≤ w t := by rw [w]; positivity
lemma r9 (j : t ≠ 0) : HasDerivAt w
    (- (c₀ ^ 2 * (log t + 1) ^ 2 + (1 - c₀) * (1 + c₀)) * w t ^ 2) t := by
  have : HasDerivAt (λ t ↦ t * (1 + (c₀ * log t) ^ 2))
      (1 + 2 * c₀ ^ 2 * log t + (c₀ * log t) ^ 2) t := by
    have h := (hasDerivAt_id' t).mul ((((hasDerivAt_log j).const_mul c₀).pow 2).const_add 1)
    refine h.congr_deriv ?_
    norm_num [id]
    field_simp [j]; ring
  refine (this.inv (mul_ne_zero j (by positivity))).congr_deriv ?_
  rw [div_eq_mul_inv, w, inv_pow]
  congr 1
  ring
lemma s0 : AntitoneOn w (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (λ _ _ ↦ (r9 (by grind)).continuousAt.continuousWithinAt)
    (λ _ _ ↦ (r9 (λ _ ↦ by simp_all)).hasDerivWithinAt)
    λ x _ ↦ ?_
  have : 0 < c₀ ^ 2 * (log x + 1) ^ 2 + (1 - c₀) * (1 + c₀) := by
    have : π⁻¹ ≤ 2⁻¹ := by simp [field, two_le_pi]
    positivity [(by nlinarith : 0 < 1 - π⁻¹ * 2⁻¹)]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity
lemma j1 (h : 0 < c) :
    IntegrableOn (λ t ↦ a * w (t / c)) (Ici 0) := by
  have (t) (ht : 0 < t) : t⁻¹ • (a * c * (1 + (c₀ * (log t - log c)) ^ 2)⁻¹) = a * w (t / c)
      := by
    have : 0 < 1 + (c₀ * (log t - log c)) ^ 2 := by positivity
    simp [w, log_div ht.ne' h.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((C0.k8 _).2
    (((C0.l1 (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    this measurableSet_Ioi
lemma o0 (hx : 0 < x) :
    AntitoneOn (λ t ↦ x⁻¹ * w (t / x)) (Ioc 0 n) := by
  intro u ⟨_, _⟩ v ⟨_, _⟩ huv
  apply mul_le_mul le_rfl ?_ (r1 (by positivity)) (by positivity)
  exact s0 (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by grw [huv])
lemma m6 (hx : 0 < x) :
    IntegrableOn (λ t ↦ x⁻¹ * w (t / x)) (Icc 0 n) :=
  .mono_set (j1 (by positivity)) Icc_subset_Ici_self
lemma u1 (hx : x ≠ 0) (t : ℝ) :
    x⁻¹ * w (t / x) = (t * (1 + (c₀ * log (t / x)) ^ 2))⁻¹ := by
  rw [w, ← mul_inv, ← mul_assoc, mul_div_cancel₀ t hx]
lemma q3 (hx : x ≠ 0) (h : 1 ≤ t) : x⁻¹ * w (t / x) ≤ 1 := by
  rw [u1 hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le h <|
    le_add_of_nonneg_right (sq_nonneg _)
lemma t9 (hx : 0 < x) :
    Antitone λ i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * w (i / x) := by
  intro i j h
  rcases eq_or_ne j 0 with rfl | hj
  · simp [Nat.le_zero.mp h]
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact q3 hx.ne' (mod_cast Nat.one_le_iff_ne_zero.mpr hj)
  · gcongr
    exact s0 (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by gcongr)

end Weight

section LimitingFourierIdentity
lemma k1 {ψ : ℝ → ℂ} :
    Tendsto (λ x : ℝ ↦ ∫ t, ψ t * x ^ (t * I)) atTop (𝓝 0) := by
  have : ∀ᶠ x : ℝ in atTop, ∫ t, ψ t * x ^ (t * I) = ∫ t, ψ t * exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx'
    refine integral_congr_ae (Eventually.of_forall λ _ ↦ ?_)
    simp [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx', mul_assoc]
  simp_rw [tendsto_congr' this]
  convert_to Tendsto (λ x ↦ 𝓕 ψ (-c₀ * log x)) atTop (𝓝 0)
  · ext; congr with _
    simp only [← ofReal_mul, mul_comm (ψ _), fourierChar, Circle.exp,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg]
    congr; field
  exact (zero_at_infty_fourier ψ).comp <| Tendsto.mono_right
    (tendsto_log_atTop.const_mul_atTop_of_neg (by simp [pi_pos])) atBot_le_cocompact
abbrev C₀ := 1 + ∫ t in Ioi 0, w t
lemma v6 : 0 ≤ C₀ :=
  add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi (by grind [r1]))

variable {x : ℝ} (Ψ : 𝓢(ℝ, ℂ)) (hΨ : HasCompactSupport Ψ) (hx : 1 ≤ x) (n : ℕ)

include hx in
lemma r2 :
    ∑ i ∈ .range n, (if i = 0 then 1 else x⁻¹ * w (i / x)) ≤ 1 + ∫ t in Ioi 0, w t := by
  have j : 0 < x := zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using v6
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹ * w (t / x) := by
      simpa using C0.j9 0 m (λ t ↦ x⁻¹ * w (t / x))
        (by simpa using o0 j)
        (by simpa using m6 j)
    _ = ∫ t in 0..m / x, w t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div w j.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ j.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, w t := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using (j1 (a := 1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) λ t b ↦ r1 b.le)
        (Filter.Eventually.of_forall (λ _ h ↦ Ioc_subset_Ioi_self h))

include bound hpos hx in
lemma l6 :
    ∑ i ∈ .range n, ‖f i‖ / i * (1 + (c₀ * log (i / x)) ^ 2)⁻¹ ≤ C * C₀ := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have := u8 bound hpos
  calc
    _ ≤ ∑ i ∈ .range n, ‖f i‖ * (if i = 0 then 1 else x⁻¹ * w (i / x)) := by
      gcongr 1 with i
      by_cases i = 0 <;> simp [*, w, field]
    _ ≤ ∑ i ∈ .range n, C * (if i = 0 then 1 else x⁻¹ * w (i / x)) :=
      C0.i1
        (λ k _ ↦ by simpa [mul_comm, rn (hpos _)] using bound k)
        (λ i ↦ by
          simp only [Pi.zero_apply]
          split_ifs
          exacts [zero_le_one, mul_nonneg (by positivity) (r1 (by positivity))])
        ((t9 h).antitoneOn _)
    _ ≤ C * C₀ := by
      rw [← Finset.mul_sum]
      gcongr
      exact r2 hx n

include bound hpos hx in
lemma e0 :
    Summable λ n ↦ ‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹ := summable_of_sum_range_le
  (λ _ ↦ by positivity) (λ n ↦ by simpa using l6 bound hpos hx n)
lemma k2 (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖(term f 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ ≤
    Ψ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) := by
  have h : term f 1 n = f n / n := by
    by_cases j : n = 0
    · simp [j]
    · simp [j]
  rw [h, norm_mul, norm_div, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (Ψ.norm_fourier_le_Q_mul (c₀ * log (n / x)))
    (by positivity)).trans_eq (by ring)

include bound hpos hx in
lemma v2 : Tendsto (S₁ f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₁ f 1 (𝓕 Ψ) x)) := by
  simp only [S₁]
  refine tendsto_tsum_of_dominated_convergence
    ((e0 bound hpos hx).mul_left Ψ.Q) (λ n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      have h : ∀ z : ℂ, (n : ℂ) ^ z ≠ 0 :=
        λ z ↦ Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn))
      have b : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have j : Continuous (λ z : ℝ ↦ (n : ℂ) ^ (z : ℂ)) :=
        cR.const_cpow (.inl b)
      exact (continuous_const.div₀ j (λ z ↦ h z)).mul continuous_const
  · refine eventually_nhdsWithin_of_forall λ σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((k2 Ψ x (λ n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n

include hx in
lemma v3 : Tendsto (S₂ A · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₂ A 1 (𝓕 Ψ) x)) := by
  have h : 0 < x := zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [h.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (λ t ↦ x * ‖𝓕 Ψ (c₀ * t)‖)
    (.of_forall λ _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall λ t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, rn (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log h

include hG hΨ hx in
lemma p0 :
    Tendsto (λ σ : ℝ ↦ ∫ t : ℝ, G (σ + t * I) * Ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * Ψ t * x ^ (t * I))) := by
  have h := k0 (zero_lt_one.trans_le hx)
  have j : Continuous λ p : ℝ × ℝ ↦ G (max p.1 1 + p.2 * I) :=
    hG.comp_continuous (by fun_prop) λ p ↦ by simp
  have b : Continuous (uncurry λ σ t : ℝ ↦ G (max σ 1 + t * I) * Ψ t * x ^ (t * I)) :=
    (j.mul (Ψ.continuous.comp continuous_snd)).mul (h.comp continuous_snd)
  have u (σ : ℝ) : ∫ (t : ℝ) in tsupport Ψ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) =
      ∫ t : ℝ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero λ t v ↦ by
      simp [image_eq_zero_of_notMem_tsupport v]
  have := (continuous_parametric_integral_of_continuous (μ := volume) b hΨ).tendsto 1
  simp only [u] at this
  simp only [max_self, ofReal_one] at this
  refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  simp only [max_eq_left hσ.le]

include bound hG hG' hpos hΨ in
lemma e6 :
    Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  apply (k1 (ψ := λ t ↦ G (1 + t * I) * (Ψ t))).congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [S]
  apply (tendsto_nhds_unique_of_eventuallyEq ((v2 bound hpos Ψ hx).sub (v3 Ψ hx))
    (p0 hG Ψ hΨ hx) _).symm
  exact (eventuallyEq_nhdsWithin_iff.mpr (.of_forall λ σ hσ ↦
    j5 bound hG hG' hpos (by linarith) hΨ hσ))

end LimitingFourierIdentity

section LimitingFourierIdentitySchwartz

variable (Ψ φ φ' : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)
lemma m0 (x : ℝ) :
    ‖∫ u in Ici (-log x), 𝓕 Ψ (c₀ * u)‖ ≤ Ψ.Q * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹ := by
  have h : Integrable λ u : ℝ ↦ Ψ.Q * (1 + (c₀ * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le h.integrableOn
    (.of_forall λ u ↦ Ψ.norm_fourier_le_Q_mul _)).trans
    (setIntegral_le_integral h (.of_forall λ _ ↦ mul_nonneg Ψ.Q_nonneg (by positivity)))

include bound hpos hx in
lemma i8 : Summable λ n ↦ ‖(term (λ n : ℕ ↦ (f n : ℂ)) 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ :=
  .of_nonneg_of_le (λ _ ↦ norm_nonneg _) (k2 Ψ x (λ n : ℕ ↦ (f n : ℂ)))
    (by simpa using (e0 bound hpos hx).const_smul Ψ.Q)

include bound hpos hx in
lemma v7 : S f A 1 (𝓕 (φ - φ')) x = S f A 1 (𝓕 φ) x - S f A 1 (𝓕 φ') x := by
  have j (ψ : 𝓢(ℝ, ℂ)) := (i8 bound hpos ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (λ u ↦ 𝓕 ψ (c₀ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  have h : 𝓕 (φ - φ') = 𝓕 φ - 𝓕 φ' :=
    map_sub (FourierTransform.fourierCLM ℝ (𝓢(ℝ, ℂ))) φ φ'
  simp only [S, S₁, v1, h, sub_apply, mul_sub, ofReal_one]
  rw [Summable.tsum_sub (j φ) (j φ'), integral_sub (hi φ) (hi φ')]
  ring

include bound hpos in
lemma q4 :
    ∃ K, ∀ (φ : 𝓢(ℝ, ℂ)) {x : ℝ}, 1 ≤ x → ‖S f A 1 (𝓕 φ) x‖ ≤ φ.Q * K := by
  refine ⟨C * C₀ + |A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹, λ φ x hx ↦ ?_⟩
  have h : ‖S₁ f 1 (𝓕 φ) x‖ ≤ φ.Q * (C * C₀) := by
    rw [S₁, ofReal_one]
    refine (norm_tsum_le_tsum_norm (i8 bound hpos φ hx)).trans ?_
    calc
      _ ≤ ∑' n, φ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) :=
        (i8 bound hpos φ hx).tsum_mono
          ((e0 bound hpos hx).mul_left _)
          λ n ↦ (k2 φ x (λ n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (λ _ ↦ by positivity)
          (l6 bound hpos hx)) φ.Q_nonneg
  have j : ‖S₂ A 1 (𝓕 φ) x‖ ≤ φ.Q * (|A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹) := by
    simp only [v1, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (m0 φ x) (abs_nonneg A)).trans_eq
      (by ring)
  rw [S]
  exact (norm_sub_le _ _).trans ((add_le_add h j).trans_eq (mul_add ..).symm)

include bound hG hG' hpos in
lemma p5 : Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  obtain ⟨K, h⟩ := q4 (A := A) bound hpos
  refine Metric.tendsto_nhds.mpr λ ε hε ↦ ?_
  obtain ⟨φ, hφQ : _ < ε / 2, hφcs⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | (Ψ - φ).Q * K < ε / 2}
    (isOpen_lt ((SchwartzMap.continuous_Q.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa [Q] using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (e6 bound hG hG' hpos φ hφcs) (ε / 2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  calc
    _ = ‖S f A 1 (𝓕 (Ψ - φ)) x + S f A 1 (𝓕 φ) x‖ := by
      rw [v7 bound hpos Ψ φ hx, sub_add_cancel]
    _ < _ := by grw [norm_add_le, hφ, h (Ψ - φ) hx, hφQ]; grind

end LimitingFourierIdentitySchwartz

section Smooth

variable {ψ : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hplus : tsupport ψ ⊆ Ioi 0)

include hplus in
lemma b2 : ∀ᶠ x in 𝓝 0, ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (λ h ↦ lt_irrefl 0 <| mem_Ioi.mp (hplus h))

include hsupp hplus in
lemma m7 : HasCompactSupport (ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp ⊢
  exact ⟨tendsto_exp_atBot <| b2 hplus,
    tendsto_exp_atTop hsupp.2⟩
lemma i9 (hψ : ∀ᶠ x in 𝓝 0, ψ x = 0) :
    ∀ᶠ x : ℝ in atTop, ∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hψ
  filter_upwards [eventually_gt_atTop ε⁻¹] with x hx
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (inv_pos.mpr ((inv_pos.mpr hε).trans hx)).le) λ y ⟨hy, hy'⟩ ↦ h ?_).symm
  rw [Real.dist_eq, sub_zero, abs_of_pos (Set.mem_Ioi.mp hy)]
  exact (le_of_not_gt (λ hlt ↦ hy' (Set.mem_Ioi.mpr hlt))).trans_lt (inv_lt_of_inv_lt₀ hε hx)

include hsmooth hsupp hplus in
lemma s2 : ∃ g : 𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g (c₀ * log y) = y * ψ y := by
  let h x := rexp (2 * π * x) * ψ (exp (2 * π * x))
  have j : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ λ x ↦ rexp (2 * π * x) := (contDiff_const.mul contDiff_id).exp
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have b : HasCompactSupport h := by
    simpa using! (m7 hsupp hplus).comp_smul two_pi_pos.ne' |>.mul_left
  refine ⟨𝓕⁻ (b.toSchwartzMap j), λ y u ↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, h]
  field_simp
  rw [exp_log u]

include bound hG hG' hpos hsmooth hsupp hplus in
lemma p1 : Tendsto (λ x ↦ (∑' n, f n * ψ (n / x)) / x)
    atTop (𝓝 (A * ∫ y in Ioi 0, ψ y)) := by
  obtain ⟨g, h⟩ := s2 hsmooth hsupp hplus
  have j : ∀ᶠ x in atTop,
      S f A 1 (𝓕 g) x = ∑' n, f n * ψ (n / x) / x - A * ∫ y in Ioi 0, ψ y := by
    filter_upwards [eventually_gt_atTop 0, i9
      (b2 hplus)] with x hx hint
    simp only [S, S₁, v1, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr λ n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [(b2 hplus).self_of_nhds]
      rw [h _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹ = rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_ * $(setIntegral_congr_fun measurableSet_Ioi λ u _ ↦ by
        rw [real_smul, ← h _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (p5 bound hG hG' hpos g).congr' j

include bound hG hG' hpos in
lemma c6 {Ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ Ψ)
    (hsupp : HasCompactSupport Ψ) (h : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (λ x ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  have := (continuous_re.tendsto _).comp (p1 bound hG hG' hpos
      (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
      (by rwa [tsupport, support_comp_eq]; simp))
  simp at this; norm_cast at this

end Smooth

lemma n2 {a b c d : ℝ} (e : 0 < a) (j : a < b) (u : b ≤ c) (v : c < d) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      indicator (Icc b c) 1 ≤ ψ ∧ ψ ≤ indicator (Ioo a d) 1 ∧
      c - b ≤ ∫ y in Ioi 0, ψ y ∧ ∫ y in Ioi 0, ψ y ≤ d - a := by
  obtain ⟨ψ, g, f, p, t⟩ := C0.f7
    isOpen_Ioo isClosed_Icc (Icc_subset_Ioo j v)
  have r := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (p ▸ Ioo_subset_Icc_self)
  have z := indicator_le' (λ x hx ↦ ((t x).mp hx).ge) λ x _ ↦ (f (mem_range_self x)).1
  have l : ψ ≤ indicator (Ioo a d) 1 := λ x ↦ le_indicator_apply
    (λ _ ↦ (f (mem_range_self x)).2) (by
      intro hx
      apply le_of_eq
      apply notMem_support.mp
      rwa [p])
  have m : tsupport ψ ⊆ Ioi 0 := by grind [tsupport, closure_Ioo]
  have n : Integrable ψ := g.continuous.integrable_of_hasCompactSupport r
  have k : ∫ y in Ioi 0, ψ y = _ := setIntegral_eq_integral_of_forall_compl_eq_zero λ x hx ↦
      notMem_support.1 λ h ↦ hx (m (subset_tsupport _ h))
  have q {s} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) : Integrable (indicator s (1 : ℝ → ℝ))
    := (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, g, r, m, z, l, ?_, ?_⟩
  · rw [k, ← volume_real_Icc_of_le u, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (q measurableSet_Icc (by simp)) n z
  · rw [k, ← volume_real_Ioo_of_le (by order), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono n (q measurableSet_Ioo (by simp)) l

include hpos bound hG hG' in
lemma u9 : 0 ≤ A := by
  obtain ⟨ψ, h, j, b, u, -, v, -⟩ :=
    n2 one_pos one_lt_two (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  have hψ (y : ℝ) : 0 ≤ ψ y := (indicator_nonneg (λ _ _ ↦ zero_le_one) y).trans (u y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (c6 bound hG hG' hpos h j b) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg λ n ↦ mul_nonneg (hpos n) (hψ _)) hx
lemma l4 {x : ℝ} {g : ℝ → ℝ} (h : HasCompactSupport g) (hx : 0 < x) :
    Summable λ n ↦ f n * g (n / x) := by
  obtain ⟨M, j⟩ := h.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  simp only [HasFiniteSupport, support_mul]
  apply Finite.inter_of_right
  rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), λ i hi ↦ by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (j hi))⟩
lemma d5 (u v : ℝ) :
    HasCompactSupport (indicator (Ico u v) (1 : ℝ → ℝ)) :=
  .of_support_subset_isCompact isCompact_Icc (support_indicator_subset.trans Ico_subset_Icc_self)
lemma j2 {N : ℕ} (h : (0 : ℝ) < N) (u : ℝ) :
    ∑' n, f n * (indicator (Ico u 1) 1 (n / N)) = ∑ i ∈ .Ico ⌈u * N⌉₊ N, f i := by
  rw [tsum_eq_sum (s := .Ico ⌈u * N⌉₊ N)]
  · apply Finset.sum_congr rfl
    simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, h]
  · simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, h]

include bound hG hG' hpos in
lemma m1 {c : ℝ} (h : c < A) :
    ∀ᶠ N : ℕ in atTop, c < (∑ i ∈ .range N, f i) / N := by
  have u : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < _ := (by fun_prop : ContinuousWithinAt
      (λ ε ↦ A * (1 - 3 * ε)) (Ioi 0) 0) (Ioi_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (u.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/3))).exists
  obtain ⟨ψ, v, b, d, -, e, _, -⟩ := n2 hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 - ε < 1)
  filter_upwards [(c6 bound hG hG' hpos v b d).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [u9 bound hG hG' hpos])
    (a := c)), eventually_gt_atTop 0] with N j _
  have : (0 : ℝ) < N := by norm_cast
  refine j.trans_le ?_
  simp only [comp_apply]
  grw [(e.trans (indicator_le_indicator_of_subset (by grind : Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    j2 this, zero_mul, Nat.ceil_zero, Nat.Ico_zero_eq_range]
  exacts [hpos _, l4 b this, l4 (d5 0 1) this]

include bound hG hG' hpos in
lemma m2 {c : ℝ} (h : A < c) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ .range N, f i) / N < c := by
  have v : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ < c := (by fun_prop : ContinuousWithinAt
      (λ ε ↦ A + 2 * C * ε + ε) (Ioi 0) 0) (Iio_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (v.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨ψ, d, u, e, k, -, -, _⟩ := n2 hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 < 1 + ε)
  have hcψ : A * ∫ y in Ioi 0, ψ y < c - 2 * C * ε - ε := by
    nlinarith [u9 bound hG hG' hpos]
  filter_upwards [(c6 bound hG hG' hpos d u e).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N b _ hN3
  have j : (0 : ℝ) < N := by norm_cast
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith : ⌈2 * ε * N⌉₊ ≤ N),
    add_div, ← j2 j, ((indicator_le_indicator_of_subset Ico_subset_Icc_self
    (by simp)).trans k) _, (by exact b : (∑' n, f n * ψ (n / N)) / N < _),
    bound, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN3]
  · field_simp; grind
  · exact u8 bound hpos
  · positivity
  exacts [hpos _, l4 (d5 _ _) j, l4 u j]

include bound hG hG' hpos in
lemma p6 : Tendsto (λ N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A) :=
  tendsto_order.mpr ⟨λ _ ↦ m1 bound hG hG' hpos,
    λ _ ↦ m2 bound hG hG' hpos⟩

include bound hG hG' hpos in
lemma p2 : Tendsto (λ x ↦ (∑ n ∈ .Icc 0 ⌊x⌋₊, f n) / x) atTop (𝓝 A) := by
  have : Tendsto (λ x ↦ (∑ i ∈ .range (⌊x⌋₊ + 1), f i) / (⌊x⌋₊ + 1) * ((⌊x⌋₊ + 1) / x)) atTop
      (𝓝 A) := by
    rw [← mul_one A]
    apply Tendsto.mul
    · simpa [Function.comp_def] using (p6 bound hG hG' hpos).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    · convert (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero <;> grind
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with x
  have : (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.range_eq_Icc_zero_sub_one _ (by lia)]
  simp [field]

end WI
end

section
open Nat hiding log
open Finset Real Asymptotics Filter
open ArithmeticFunction hiding log id
open scoped Nat.Prime
namespace Chebyshev
lemma sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, Λ i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

lemma isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  rw [isLittleO_iff_tendsto (by intro x hx; change x = 0 at hx; subst x; exact sqrt_zero)]
  apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop).congr
  grind

open Asymptotics Filter in
lemma isLittleO_sum_vonMangoldt_with_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (λ x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with P n, Λ n) -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' (.of_forall λ x ↦ ?_)).trans_isLittleO isLittleO_psi_sub_theta_id
  rw [Pi.sub_apply, norm_of_nonneg (sub_nonneg.mpr (theta_le_psi x)),
    psi_sub_theta_eq_sum_not_prime]
  simp_rw [sum_filter, ← sum_sub_distrib, ite_and]
  refine (norm_sum_le _ _).trans (sum_le_sum λ n _ ↦ ?_)
  split_ifs <;> simp [*, vonMangoldt_apply_prime, abs_of_nonneg]

lemma isLittleO_primeCounting_mul_log_sub_theta :
    (λ x ↦ π ⌊x⌋₊ * log x - θ x) =o[atTop] id := by
  refine (integral_theta_div_log_sq_isLittleO.mul_isBigO (isBigO_refl log atTop)).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2]
    grind [primeCounting_eq_theta_div_log_add_integral, Real.log_pos]
  · filter_upwards [eventually_gt_atTop 1] with x hx
    grind [log_pos hx]

lemma isLittleO_card_prime_with_mul_log_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (λ x : ℝ ↦ (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ P p} : ℝ) * log x -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' ?_).trans_isLittleO isLittleO_primeCounting_mul_log_sub_theta
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) : 0 ≤ log x - log n :=
    sub_nonneg.mpr (log_le_log (mod_cast (mem_Ioc.mp hn).1)
      ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hn).2))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, rn <| sum_nonneg <| by grind]
  calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, _ :=
      sum_le_sum_of_subset_of_nonneg (by grind) (by grind)
    _ = π ⌊x⌋₊ * log x - θ x := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← primesLE_eq_filter_Ioc_zero,
        primesLE_card_eq_primeCounting, theta_eq_sum_primesLE]
    _ ≤ _ := le_norm_self _

end Chebyshev
end

section

open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology Nat
lemma ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (λ x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (Nat.totient q)⁻¹) :=
  WI.p2 (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    (λ N ↦ (sum_le_sum λ i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N))
    (continuousOn_LFunctionResidueClassAux a)
    (λ s hs ↦ by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring)
    (residueClass_nonneg a)
lemma ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (h : a.Coprime q) :
    Tendsto (λ x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (Nat.totient q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr h)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]

namespace Chebyshev
lemma tendsto_sum_log_prime_modEq_div_atTop {q a : ℕ} [NeZero q] (h : a.Coprime q) :
    Tendsto (λ x : ℝ ↦ (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ a [MOD q], log p) / x) atTop
      (𝓝 (Nat.totient q)⁻¹) := by
  have hψ : Tendsto (λ x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop
      (𝓝 (Nat.totient q)⁻¹) :=
    (tendsto_sum_modEq_div_atTop h).congr λ x ↦ by
      rw [sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc] <;> simp
  simpa using (hψ.sub (isLittleO_sum_vonMangoldt_with_sum_prime_log_with
    (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr <| λ x ↦ by simp only [id_eq]; ring

end Chebyshev

namespace Nat
lemma tendsto_card_prime_modEq_mul_log_div_atTop {q a : ℕ} [NeZero q] (h : a.Coprime q) :
    Tendsto (λ x : ℝ ↦ #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]} * Real.log x / x) atTop
      (𝓝 (Nat.totient q)⁻¹) := by
  simpa using ((tendsto_sum_log_prime_modEq_div_atTop h).add
    (isLittleO_card_prime_with_mul_log_sum_prime_log_with
      (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr λ x ↦ by simp only [id_eq]; ring

end Nat
end

namespace PM
open Filter Topology
def Υ (Q : ℕ → Prop) (x : ℕ) : Finset ℕ := by
  classical
  exact (rg x).filter λ p ↦ p.Prime ∧ Q p
def κ (Q : ℕ → Prop) (x : ℕ) : ℝ :=
  (Υ Q x).card / ((Υ (λ _ ↦ True) x).card : ℝ)
def Γ (Q : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (κ Q) atTop (𝓝 d)
lemma a5 {Q : ℕ → Prop} {x p : ℕ} :
    p ∈ Υ Q x ↔ p < x ∧ p.Prime ∧ Q p := by
  classical
  simp [Υ]
lemma d6 {Q R : ℕ → Prop} (h : ∀ p, p.Prime → (Q p ↔ R p)) :
    κ Q = κ R := by
  funext x
  have v : Υ Q x = Υ R x := by
    ext p
    simp only [a5]
    constructor <;> rintro ⟨j, b, u⟩
    · exact ⟨j, b, (h p b).mp u⟩
    · exact ⟨j, b, (h p b).mpr u⟩
  simp [κ, v]
lemma ξ {Q R : ℕ → Prop} {d : ℝ}
    (h : ∀ p, p.Prime → (Q p ↔ R p)) : Γ Q d ↔ Γ R d := by
  unfold Γ
  rw [d6 h]
lemma c3 {Q R : ℕ → Prop} (h : ∀ p, p.Prime → Q p → ¬ R p) (x : ℕ) :
    κ (λ p ↦ Q p ∨ R p) x = κ Q x + κ R x := by
  classical
  have b : Υ (λ p ↦ Q p ∨ R p) x = Υ Q x ∪ Υ R x := by
    ext p
    simp only [a5, Finset.mem_union]
    tauto
  have u : Disjoint (Υ Q x) (Υ R x) := by
    refine Finset.disjoint_left.mpr λ p j hr ↦ ?_
    obtain ⟨_, v, j⟩ := a5.mp j
    exact h p v j (a5.mp hr).2.2
  simp [κ, b, Finset.card_union_of_disjoint u, add_div]
def d2 (r s p : ℕ) : Prop := p % 40 = r ∨ p % 40 = s
abbrev t5 := d2 1 9
abbrev u2 := d2 21 29
def d3 (p : ℕ) : Prop := p % 5 = 1 ∨ p % 5 = 4
def rank (p : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
def b0 (p : ℕ) : Prop := Odd (rank p)
def b4 (p : ℕ) : Prop := rank p % 4 = 2
def m8 (Q : ℕ → Prop) (p : ℕ) : Prop := d3 p ∧ Q p
def b6 (Q : ℕ → Prop) (p : ℕ) : Prop := m8 Q p ∧ p % 4 = 3
def a6 (Q : ℕ → Prop) (p : ℕ) : Prop := m8 Q p ∧ p % 8 = 5
lemma u3 (Q : ℕ → Prop) {p : ℕ} (j : p.Prime) :
    m8 Q p ↔ (b6 Q p ∨ a6 Q p) ∨ (t5 p ∧ Q p) := by
  have u := j.eq_two_or_odd
  unfold m8 b6 a6 t5 d2 d3
  constructor
  · rintro ⟨v, b⟩
    by_cases d : p % 4 = 3
    · exact Or.inl (Or.inl ⟨⟨v, b⟩, d⟩)
    by_cases e : p % 8 = 5
    · exact Or.inl (Or.inr ⟨⟨v, b⟩, e⟩)
    refine Or.inr ⟨?_, b⟩
    have k : p % 8 = 1 := by omega
    omega
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨hA, b⟩)
    · exact h
    · exact h
    · exact ⟨by omega, b⟩
lemma f4 (Q : ℕ → Prop) (p : ℕ) :
    a6 Q p ↔ u2 p ∧ Q p := by
  unfold a6 m8 d3 u2 d2
  constructor
  · rintro ⟨⟨j, h⟩, hmod⟩
    exact ⟨by omega, h⟩
  · rintro ⟨b, h⟩
    exact ⟨⟨by omega, h⟩, by omega⟩

lemma f6 (Q : ℕ → Prop) {d d₁ d₂ : ℝ}
    (h : Γ (m8 Q) d) (b : Γ (b6 Q) d₁)
    (j : Γ (a6 Q) d₂) :
    Γ (λ p ↦ t5 p ∧ Q p) (d - d₁ - d₂) := by
  have k (x : ℕ) : κ (m8 Q) x =
      κ (b6 Q) x + κ (a6 Q) x +
        κ (λ p ↦ t5 p ∧ Q p) x := by
    rw [d6 λ p u ↦ u3 Q u]
    rw [c3, c3]
    · intro p u v j
      exact (by have e := v.2; have q := j.2; omega)
    · intro p u v z
      have e := z.1
      unfold t5 d2 at e
      rcases v with b | j
      · have r := b.2
        omega
      · have r := j.2
        omega
  exact ((h.sub b).sub j).congr (λ x ↦ by linarith [k x])
lemma e1 {Q : ℕ → Prop} [DecidablePred Q] {r s : ℕ} {a b : ℝ}
    (h : Γ (λ p ↦ d2 r s p ∧ Q p) a)
    (j : Γ (d2 r s) b) (u : b ≠ 0) :
    Tendsto (λ x : ℕ ↦ ((((OMA.S_oeis_a001176.primesMod40 r s x).filter Q).card : ℝ) /
      ((OMA.S_oeis_a001176.primesMod40 r s x).card : ℝ))) atTop (𝓝 (a / b)) := by
  classical
  refine (h.div j u).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have k : 0 < (Υ (λ _ ↦ True) x).card :=
    Finset.card_pos.mpr ⟨2, a5.mpr ⟨by omega, Nat.prime_two, trivial⟩⟩
  have e : ((Υ (λ _ ↦ True) x).card : ℝ) ≠ 0 := by exact_mod_cast k.ne'
  have v : Υ (d2 r s) x = OMA.S_oeis_a001176.primesMod40 r s x := by
    ext p
    simp [a5, d2, OMA.S_oeis_a001176.primesMod40]
  have d : Υ (λ p ↦ d2 r s p ∧ Q p) x =
      (OMA.S_oeis_a001176.primesMod40 r s x).filter Q := by
    ext p
    rw [Finset.mem_filter, ← v, a5, a5]
    tauto
  change κ (λ p ↦ d2 r s p ∧ Q p) x / κ (d2 r s) x = _
  unfold κ
  rw [d, v]
  exact div_div_div_cancel_right₀ e _ _

lemma p7
    (k : Γ t5 (1 / 8))
    (q : Γ u2 (1 / 8))
    (d : Γ (m8 b0) (1 / 12))
    (b : Γ (b6 b0) 0)
    (j : Γ (a6 b0) (1 / 16))
    (e : Γ (m8 b4) (1 / 3))
    (u : Γ (b6 b4) (1 / 4))
    (v : Γ (a6 b4) (1 / 16)) :
    A.s5 ∧ A.s6 ∧
      A.s7 ∧ A.s8 ∧
      A.s9 := by
  classical
  apply R1.main
  · have h := f6 b4 e u v
    unfold R1.H1
    convert e1 h k (by norm_num) using 1 <;> try norm_num
    funext x
    unfold OMA.S_oeis_a001176.primesMod40
    congr 3
    ext p
    simp only [Finset.mem_filter, b4, rank]

  · have h := f6 b0 d b j
    unfold R1.H2
    convert e1 h k (by norm_num) using 1 <;> try norm_num
    funext x
    unfold OMA.S_oeis_a001176.primesMod40
    congr 3
    ext p
    simp only [Finset.mem_filter, b0, rank]

  · have h := (ξ (λ p _ ↦ f4 b0 p)).mp j
    unfold R1.H3
    convert e1 h q (by norm_num) using 1 <;> try norm_num
    funext x
    unfold OMA.S_oeis_a001176.primesMod40
    congr 3
    ext p
    simp only [Finset.mem_filter, b0, rank]
lemma b8 (Q : ℕ → Prop) (x : ℕ) :
    Υ Q x = by
      classical
      exact (Finset.Ioc 0 (x - 1)).filter λ p ↦ p.Prime ∧ Q p := by
  classical
  ext p
  simp only [a5, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨j, h, b⟩
    exact ⟨⟨h.pos, by omega⟩, h, b⟩
  · rintro ⟨⟨_, j⟩, h, b⟩
    have u := h.two_le
    exact ⟨by omega, h, b⟩
lemma d7 {q a : ℕ} [NeZero q] (h : a.Coprime q) :
    Γ (λ p ↦ p ≡ a [MOD q]) ((Nat.totient q : ℝ)⁻¹) := by
  classical
  let n : ℕ → ℝ := λ x ↦ ((x - 1 : ℕ) : ℝ)
  have v : Tendsto (λ x : ℕ ↦ x - 1) atTop atTop := by
    refine tendsto_atTop.mpr λ b ↦ ?_
    filter_upwards [eventually_ge_atTop (b + 1)] with x hx
    omega
  have e : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp v
  have j := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop h).comp e
  have u := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 1) (a := 0) (by decide)).comp e
  have j' : Tendsto (λ x ↦       (Υ (λ p ↦ p ≡ a [MOD q]) x).card * (Real.log (n x) / n x))
      atTop (𝓝 ((Nat.totient q : ℝ)⁻¹)) := by
    refine j.congr λ x ↦ ?_
    simp only [Function.comp_apply, n, Nat.floor_natCast, b8, mul_div_assoc]
    congr 3
    ext p
    simp
  have u' : Tendsto (λ x ↦       (Υ (λ _ ↦ True) x).card * (Real.log (n x) / n x)) atTop (𝓝 (1 : ℝ)) := by
    refine (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa using u).congr λ x ↦ ?_
    simp only [Function.comp_apply, n, Nat.floor_natCast, b8, mul_div_assoc]
    congr 3
    ext p
    simp [Nat.ModEq, Nat.mod_one]
  refine (div_one ((Nat.totient q : ℝ)⁻¹) ▸
    j'.div u' one_ne_zero).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have d : (1 : ℝ) < n x := by
    dsimp [n]
    exact_mod_cast (show 1 < x - 1 by omega)
  exact mul_div_mul_right _ _ (div_ne_zero (Real.log_pos d).ne' (by linarith))

lemma e2 {r s : ℕ} (j : r < 40) (b : s < 40)
    (j' : r.Coprime 40) (b' : s.Coprime 40) (u : r ≠ s) :
    Γ (d2 r s) (1 / 8) := by
  have h (a : ℕ) (ha : a < 40) (hc : a.Coprime 40) :
      Γ (λ p ↦ p % 40 = a) (1 / 16) := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, show Nat.totient 40 = 16 by decide, one_div]
      using d7 (q := 40) hc
  have k : ∀ p : ℕ, p.Prime → p % 40 = r → ¬ p % 40 = s := by
    intro p _ hp₁ hp₂
    exact u (hp₁.symm.trans hp₂)
  have e := (h r j j').add (h s b b')
  rw [show ((1 : ℝ) / 16 + 1 / 16) = 1 / 8 by norm_num] at e
  exact e.congr λ x ↦ (c3 k x).symm

lemma t0
    (hOdd : Γ (m8 b0) (1 / 12))
    (hOdd₁ : Γ (b6 b0) 0)
    (hOdd₂ : Γ (a6 b0) (1 / 16))
    (hTwo : Γ (m8 b4) (1 / 3))
    (hTwo₁ : Γ (b6 b4) (1 / 4))
    (hTwo₂ : Γ (a6 b4) (1 / 16)) :
    A.s5 ∧ A.s6 ∧
      A.s7 ∧ A.s8 ∧
      A.s9 :=
  p7
    (e2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e2 (by decide) (by decide) (by decide) (by decide) (by decide))
    hOdd hOdd₁ hOdd₂ hTwo hTwo₁ hTwo₂
lemma f1 : Γ (b6 b0) 0 := by
  refine (ξ (R := λ _ ↦ False) λ p b ↦ ?_).mpr ?_
  · refine iff_false_intro λ h ↦ ?_
    have j := R1.c2 b h.1.1 h.2
    have u : rank p % 2 = 1 := Nat.odd_iff.mp h.1.2
    change rank p % 4 = 2 at j
    omega
  · have h (x : ℕ) : κ (λ _ ↦ False) x = 0 := by
      classical
      simp [κ, Υ]
    exact tendsto_const_nhds.congr λ x ↦ (h x).symm
lemma f2 : Γ (b6 b4) (1 / 4) := by
  let Q (p : ℕ) := p % 20 = 11
  let R (p : ℕ) := p % 20 = 19
  have d : Γ Q (1 / 8) := by
    simpa [Q, Nat.ModEq, show Nat.totient 20 = 8 by decide, one_div]
      using d7 (q := 20) (a := 11) (by decide)
  have e : Γ R (1 / 8) := by
    simpa [R, Nat.ModEq, show Nat.totient 20 = 8 by decide, one_div]
      using d7 (q := 20) (a := 19) (by decide)
  have u : ∀ p : ℕ, p.Prime → Q p → ¬ R p := by
    dsimp [Q, R]
    omega
  refine (ξ (R := λ p ↦ Q p ∨ R p) λ p k ↦ ?_).mpr ?_
  · constructor
    · rintro ⟨⟨v, _⟩, b⟩
      unfold d3 at v
      dsimp [Q, R]
      omega
    · intro h
      change p % 20 = 11 ∨ p % 20 = 19 at h
      have v : p % 5 = 1 ∨ p % 5 = 4 := by omega
      have b : p % 4 = 3 := by omega
      exact ⟨⟨v, R1.c2 k v b⟩, b⟩
  · have j := d.add e
    rw [show ((1 : ℝ) / 8 + 1 / 8) = 1 / 4 by norm_num] at j
    exact j.congr λ x ↦ (c3 u x).symm
lemma g9
    (j : Γ (a6 b0) (1 / 16)) :
    Γ (a6 b4) (1 / 16) := by
  have z : Γ u2 (1 / 8) :=
    e2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e (p : ℕ) (r : p.Prime) :
      u2 p ↔ a6 b0 p ∨ a6 b4 p := by
    rw [f4, f4]
    constructor
    · intro b
      have y := R1.j0 r b
      change rank p % 4 ≠ 0 at y
      by_cases d : Odd (rank p)
      · exact Or.inl ⟨b, d⟩
      · rw [Nat.not_odd_iff] at d
        exact Or.inr ⟨b, by unfold b4; omega⟩
    · rintro (⟨b, _⟩ | ⟨b, _⟩) <;> exact b
  have u : ∀ p : ℕ, p.Prime → a6 b0 p → ¬ a6 b4 p := by
    intro p r d m
    have l := Nat.odd_iff.mp d.1.2
    have v := m.1.2
    unfold b4 at v
    omega
  have k (x : ℕ) := congrFun (d6 e) x
  have h := z.sub j
  rw [show ((1 : ℝ) / 8 - 1 / 16) = 1 / 16 by norm_num] at h
  refine h.congr λ x ↦ ?_
  have q := k x
  rw [c3 u] at q
  linarith

lemma o6
    (hOdd : Γ (m8 b0) (1 / 12))
    (hTwo : Γ (m8 b4) (1 / 3))
    (hOdd₂ : Γ (a6 b0) (1 / 16)) :
    A.s5 ∧ A.s6 ∧
      A.s7 ∧ A.s8 ∧
      A.s9 :=
  t0 hOdd f1 hOdd₂ hTwo
    f2 (g9 hOdd₂)
def ν (p : ℕ) : ℕ := padicValNat 2 (p - 1)
def b5 (Q : ℕ → Prop) (j p : ℕ) : Prop :=
  m8 Q p ∧ ν p = j
def m9 (Q : ℕ → Prop) (N p : ℕ) : Prop :=
  m8 Q p ∧ 2 ≤ ν p ∧ ν p < N + 2
def j3 (Q : ℕ → Prop) (p : ℕ) : Prop := m8 Q p ∧ 2 ≤ ν p
lemma χ {p : ℕ} (h : p.Prime) (j : ℕ) :
    j ≤ ν p ↔ p ≡ 1 [MOD 2 ^ j] := by
  have u : 1 ≤ p := h.one_lt.le
  have b : p - 1 ≠ 0 := by have := h.two_le; omega
  change j ≤ padicValNat 2 (p - 1) ↔ _
  rw [← padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) b]
  exact (Nat.modEq_iff_dvd' u).symm.trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
lemma m5 {p : ℕ} (j : p.Prime) (b : d3 p) :
    1 ≤ ν p := by
  apply (χ j 1).mpr
  have h := j.eq_two_or_odd
  unfold d3 at b
  change p % 2 = 1
  omega
lemma g5 (Q : ℕ → Prop) {p : ℕ} (j : p.Prime) :
    b6 Q p ↔ b5 Q 1 p := by
  unfold b6 b5
  constructor
  · rintro ⟨⟨b, d⟩, hm⟩
    have u := m5 j b
    have v : ¬ 2 ≤ ν p := by
      rw [χ j 2]
      change p % 4 ≠ 1
      omega
    exact ⟨⟨b, d⟩, by omega⟩
  · rintro ⟨e, k⟩
    have u : p % 2 = 1 := (χ j 1).mp (by omega)
    have v : p % 4 ≠ 1 := by
      exact λ h ↦ (show ¬ 2 ≤ ν p by omega) ((χ j 2).mpr h)
    exact ⟨e, by omega⟩
lemma n3 (Q : ℕ → Prop) {p : ℕ} (j : p.Prime) :
    a6 Q p ↔ b5 Q 2 p := by
  unfold a6 b5
  constructor
  · rintro ⟨b, d⟩
    have u : 2 ≤ ν p := (χ j 2).mpr (show p % 4 = 1 by omega)
    have v : ¬ 3 ≤ ν p := by
      rw [χ j 3]
      change p % 8 ≠ 1
      omega
    exact ⟨b, by omega⟩
  · rintro ⟨b, e⟩
    have u : p % 4 = 1 := (χ j 2).mp (by omega)
    have v : p % 8 ≠ 1 := by
      exact λ h ↦ (show ¬ 3 ≤ ν p by omega) ((χ j 3).mpr h)
    exact ⟨b, by omega⟩
lemma p3 {Q R : ℕ → Prop}
    (h : ∀ p, p.Prime → Q p → R p) (x : ℕ) : κ Q x ≤ κ R x := by
  have u : Υ Q x ⊆ Υ R x := by
    intro p hx
    obtain ⟨j, b, v⟩ := a5.mp hx
    exact a5.mpr ⟨j, b, h p b v⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card u) (by positivity)
lemma q9 (Q R : ℕ → Prop) (x : ℕ) :
    κ (λ p ↦ Q p ∨ R p) x ≤ κ Q x + κ R x := by
  classical
  have h : Υ (λ p ↦ Q p ∨ R p) x = Υ Q x ∪ Υ R x := by
    ext p
    simp only [a5, Finset.mem_union]
    tauto
  unfold κ
  rw [h, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le _ _) (by positivity)
lemma q2 (Q : ℕ → Prop) (N : ℕ)
    (b : ∀ j, 2 ≤ j → Γ (b5 Q j) ((1 / 4 : ℝ) ^ j)) :
    Γ (m9 Q N) ((1 - (1 / 4 : ℝ) ^ N) / 12) := by
  induction N with
  | zero =>
    have h (x : ℕ) : κ (m9 Q 0) x = 0 := by
      have d (p : ℕ) (_ : p.Prime) : m9 Q 0 p ↔ False := by
        refine iff_false_intro λ z ↦ ?_
        have l := z.2.1
        have m := z.2.2
        omega
      rw [d6 d]
      classical
      simp [κ, Υ]
    rw [show (1 - (1 / 4 : ℝ) ^ (0 : ℕ)) / 12 = 0 by norm_num]
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr λ x ↦ (h x).symm
  | succ N ih =>
    have k : ∀ p : ℕ, p.Prime → m9 Q N p → ¬ b5 Q (N + 2) p := by
      unfold m9 b5
      omega
    have e : ∀ p : ℕ, p.Prime →
        (m9 Q (N + 1) p ↔ m9 Q N p ∨ b5 Q (N + 2) p) := by
      intro p z
      constructor
      · rintro ⟨u, v, r⟩
        by_cases y : ν p < N + 2
        · exact Or.inl ⟨u, v, y⟩
        · exact Or.inr ⟨u, by omega⟩
      · rintro (⟨u, v, r⟩ | ⟨u, hcol⟩)
        · exact ⟨u, v, by omega⟩
        · exact ⟨u, by omega, by omega⟩
    have h := ih.add (b (N + 2) (by omega))
    have q : (1 - (1 / 4 : ℝ) ^ N) / 12 + (1 / 4) ^ (N + 2) =
        (1 - (1 / 4 : ℝ) ^ (N + 1)) / 12 := by rw [pow_add, pow_succ]; ring
    rw [q] at h
    refine (ξ e).mpr (h.congr λ x ↦ ?_)
    exact (c3 k x).symm
lemma o1 (Q : ℕ → Prop)
    (b : ∀ j, 2 ≤ j → Γ (b5 Q j) ((1 / 4 : ℝ) ^ j)) :
    Γ (j3 Q) (1 / 12) := by
  let e (N : ℕ) : ℝ := (1 - (1 / 4 : ℝ) ^ N) / 12
  let v (N : ℕ) (p : ℕ) : Prop := p ≡ 1 [MOD 2 ^ (N + 2)]
  let k (N : ℕ) : ℝ := ((Nat.totient (2 ^ (N + 2)) : ℕ) : ℝ)⁻¹
  have d : Tendsto e atTop (𝓝 (1 / 12)) := by
    have u := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
    simpa [e] using ((tendsto_const_nhds (x := (1 : ℝ))).sub u).div_const 12
  have r : Tendsto k atTop (𝓝 0) := by
    have u := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have n : Tendsto (λ N ↦ (1 / 2 : ℝ) ^ N * (1 / 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using u.mul_const (1 / 2)
    refine n.congr λ N ↦ ?_
    change _ = ((Nat.totient (2 ^ (N + 2)) : ℕ) : ℝ)⁻¹
    rw [show N + 2 = N + 1 + 1 by omega, Nat.totient_prime_pow_succ Nat.prime_two]
    simp [pow_succ, one_div, mul_comm, inv_pow]
  have q (N : ℕ) : Γ (v N) (k N) :=
    d7 (Nat.coprime_one_left _)
  have z (N p : ℕ) (_ : p.Prime) (h : m9 Q N p) : j3 Q p :=
    ⟨h.1, h.2.1⟩
  have y (N p : ℕ) (hp : p.Prime) (h : j3 Q p) :
      m9 Q N p ∨ v N p := by
    by_cases f : ν p < N + 2
    · exact Or.inl ⟨h.1, h.2, f⟩
    · exact Or.inr ((χ hp (N + 2)).mp (by omega))
  apply tendsto_order.mpr
  constructor
  · intro c b'
    obtain ⟨N, m⟩ := (d.eventually_const_lt b').exists
    filter_upwards [(q2 Q N b).eventually_const_lt m] with x hx
    exact hx.trans_le (p3 (z N) x)
  · intro c b'
    have l : Tendsto (λ N ↦ e N + k N) atTop (𝓝 (1 / 12)) := by
      simpa using d.add r
    obtain ⟨N, m⟩ := (l.eventually_lt_const b').exists
    have g := (q2 Q N b).add (q N)
    filter_upwards [g.eventually_lt_const m] with x hx
    exact ((p3 (y N) x).trans (q9 _ _ x)).trans_lt hx
lemma d1 (Q : ℕ → Prop) {d : ℝ}
    (b : Γ (b6 Q) d)
    (u : ∀ j, 2 ≤ j → Γ (b5 Q j) ((1 / 4 : ℝ) ^ j)) :
    Γ (m8 Q) (d + 1 / 12) := by
  have v (p : ℕ) (hp : p.Prime) : m8 Q p ↔ b6 Q p ∨ j3 Q p := by
    rw [g5 Q hp]
    constructor
    · intro k
      have q := m5 hp k.1
      by_cases h : ν p = 1
      · exact Or.inl ⟨k, h⟩
      · exact Or.inr ⟨k, by omega⟩
    · rintro (h | h) <;> exact h.1
  have e (p : ℕ) (hp : p.Prime) : b6 Q p → ¬ j3 Q p := by
    rw [g5 Q hp]
    unfold b5 j3
    omega
  exact (ξ v).mpr
    ((b.add (o1 Q u)).congr λ x ↦ (c3 e x).symm)
lemma o2
    (b : ∀ j, 2 ≤ j → Γ (b5 b0 j) ((1 / 4 : ℝ) ^ j))
    (u : ∀ j, 2 ≤ j → Γ (b5 b4 j) ((1 / 4 : ℝ) ^ j)) :
    A.s5 ∧ A.s6 ∧
      A.s7 ∧ A.s8 ∧
      A.s9 := by
  apply o6
  · simpa using d1 b0 f1 b
  · have h := d1 b4 f2 u
    norm_num at h ⊢
    exact h
  · have h := b 2 (by decide)
    rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at h
    exact (ξ (λ p v ↦ n3 b0 v)).mpr h

open Filter Topology

def Ω {p : ℕ} [Fact p.Prime] (s : ZMod p) : ZMod p := -(3 + s) / (2 : ZMod p)
lemma o3 {p : ℕ} [Fact p.Prime] (h : d3 p) :
    ∃ s : ZMod p, s ^ 2 = 5 := by
  have k := Fact.out (p := p.Prime)
  have v : p ≠ 2 := by unfold d3 at h; omega
  obtain ⟨s, a, b, r, d, j⟩ :=
    R1.i6 k v h
  have e : s = a - b := by simpa using j 1
  have q : s = (a - b) * (a + b) := by
    rw [mul_comm (a - b), ← sq_sub_sq]
    simpa using j 2
  have u : a + b = 1 := by
    apply mul_left_cancel₀ r
    simpa only [← e, mul_one] using q.symm
  refine ⟨s, ?_⟩
  calc
    s ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by rw [e]; ring
    _ = 5 := by rw [u, d]; ring
lemma c9 {p : ℕ} [Fact p.Prime] (j : p ≠ 2)
    {s : ZMod p} (b : s ^ 2 = 5) : Ω s * Ω (-s) = 1 := by
  have v := Fact.out (p := p.Prime)
  have u : (2 : ZMod p) ≠ 0 := by
    intro h
    exact j ((dp Nat.prime_two v.two_le).mp
      ((z0 2 p).mp h))
  unfold Ω
  field_simp [u]
  linear_combination -b
lemma e7 {p : ℕ} [Fact p.Prime] (u : p ≠ 2) (v : p ≠ 5)
    (s : ZMod p) (j : s ^ 2 = 5) (n : ℕ) :
    p ∣ Nat.fib n ↔ Ω s ^ n = 1 := by
  have m := Fact.out (p := p.Prime)
  have d : (2 : ZMod p) ≠ 0 := by
    intro h
    have y := (z0 2 p).mp h
    exact u ((dp Nat.prime_two m.two_le).mp y)
  have l : s ≠ 0 := by
    intro h
    have c : (5 : ZMod p) = 0 := by simpa [h] using j.symm
    have y := (z0 5 p).mp c
    exact v ((dp (by decide : Nat.Prime 5) m.two_le).mp y)
  let a : ZMod p := (1 + s) / 2
  let b : ZMod p := (1 - s) / 2
  have g : a ^ 2 = a + 1 := by
    dsimp [a]
    field_simp [d]
    linear_combination j
  have f : b ^ 2 = b + 1 := by
    dsimp [b]
    field_simp [d]
    linear_combination j
  have r : a * b = -1 := by
    dsimp [a, b]
    field_simp [d]
    linear_combination -j
  have z : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at r
    exact one_ne_zero (neg_eq_zero.mp r.symm)
  have e : Ω s = a / b := by
    have h : Ω s = -a ^ 2 := by
      rw [g]
      dsimp [Ω, a]
      field_simp [d]
      ring
    rw [h, eq_div_iff_mul_eq z]
    linear_combination -a * r
  have q : ∀ k : ℕ, s * (Nat.fib k : ZMod p) = a ^ k - b ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp
      | 1 =>
        simp only [Nat.fib_one, Nat.cast_one, mul_one, pow_one, a, b]
        field_simp [d]
        ring
      | k + 2 =>
        rw [Nat.fib_add_two, Nat.cast_add, mul_add, ih k (by omega), ih (k + 1) (by omega)]
        rw [pow_add a k 2, pow_add b k 2, g, f]
        ring
  rw [e, div_pow, div_eq_iff (pow_ne_zero n z), one_mul, ← sub_eq_zero,
    ← q, mul_eq_zero, or_iff_right l]
  exact (z0 (Nat.fib n) p).symm

lemma s3 {p m : ℕ} [Fact p.Prime] (j : m ∣ p - 1)
    {u : ZMod p} (b : u ≠ 0) :
    (∃ v : ZMod p, v ^ m = u) ↔ u ^ ((p - 1) / m) = 1 := by
  have t := Fact.out (p := p.Prime)
  have q : p - 1 ≠ 0 := by have := t.two_le; omega
  have y : m ≠ 0 := by
    rintro rfl
    exact q (zero_dvd_iff.mp j)
  have r : (p - 1) / m * m = p - 1 := Nat.div_mul_cancel j
  have e : 0 < (p - 1) / m := by
    apply Nat.pos_of_ne_zero
    intro h
    simp only [h, zero_mul] at r
    exact q r.symm
  constructor
  · rintro ⟨v, rfl⟩
    have a : v ≠ 0 := by rintro rfl; exact b (zero_pow y)
    rw [← pow_mul, mul_comm, r]
    exact zp a
  · intro h
    obtain ⟨g, f⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
    have d : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_powers f, cf, ZMod.card_units]
    obtain ⟨k, z⟩ := f (Units.mk0 u b)
    have z' : (g.val : ZMod p) ^ k = u := by
      exact congrArg (λ x : (ZMod p)ˣ ↦ x.val) z
    have n : p - 1 ∣ k * ((p - 1) / m) := by
      rw (occs := .pos [1]) [← d]
      apply orderOf_dvd_of_pow_eq_one
      apply Units.ext
      change (g.val : ZMod p) ^ (k * ((p - 1) / m)) = 1
      rw [pow_mul, z', h]
    have c : m ∣ k := by
      apply Nat.dvd_of_mul_dvd_mul_right e
      simpa only [mul_comm m ((p - 1) / m), r] using n
    obtain ⟨l, rfl⟩ := c
    refine ⟨g.val ^ l, ?_⟩
    rw [← pow_mul, mul_comm l m, z']
lemma u4 {p : ℕ} (j : p.Prime) (h : d3 p) : rank p ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨j⟩
  have b : p ≠ 2 := by unfold d3 at h; omega
  have v : p ≠ 5 := by unfold d3 at h; omega
  obtain ⟨s, u⟩ := o3 h
  obtain ⟨_, d⟩ := R1.a0 j
  apply (d _).mp
  apply (e7 b v s u _).mpr
  exact zp
    (left_ne_zero_of_mul_eq_one (c9 b u))

def Θ (a b p : ℕ) : Prop :=
  d3 p ∧ b ≤ ν p ∧ p ∣ Nat.fib ((p - 1) / 2 ^ a)
lemma j4 {p a b : ℕ} [Fact p.Prime] (j : a ≤ b)
    (h : d3 p) (s : ZMod p) (u : s ^ 2 = 5) :
    Θ a b p ↔
      p ≡ 1 [MOD 2 ^ b] ∧ ∃ v : ZMod p, v ^ (2 ^ a : ℕ) = Ω s := by
  have q := Fact.out (p := p.Prime)
  have e : p ≠ 2 := by unfold d3 at h; omega
  have k : p ≠ 5 := by unfold d3 at h; omega
  simp only [Θ, h, true_and, ← χ q]
  refine and_congr_right λ hb ↦ ?_
  have d : p - 1 ≠ 0 := by have := q.two_le; omega
  have r : (2 : ℕ) ^ a ∣ p - 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide) d).mpr (j.trans hb)
  exact (e7 e k s u _).trans
    (s3 r (left_ne_zero_of_mul_eq_one (c9 e u))).symm
lemma e8 {p a : ℕ} (h : p.Prime) (j : d3 p)
    (b : a ≤ ν p) :
    rank p ∣ (p - 1) / 2 ^ a ↔ padicValNat 2 (rank p) + a ≤ ν p := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have u : p - 1 ≠ 0 := by have := h.two_le; omega
  have r : (2 : ℕ) ^ a ∣ p - 1 := (padicValNat_dvd_iff_le u).mpr b
  have q : rank p ≠ 0 := Nat.ne_of_gt (R1.a0 h).1
  obtain ⟨k, e⟩ := u4 h j
  have v : k ≠ 0 := by rintro rfl; simp [u] at e
  have d : ν p = padicValNat 2 (rank p) + padicValNat 2 k := by
    unfold ν
    rw [e, padicValNat.mul q v]
  rw [Nat.dvd_div_iff_mul_dvd r, mul_comm, e,
    Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero q), padicValNat_dvd_iff_le v, d]
  omega
lemma e9 {p : ℕ} (h : p.Prime) :
    b0 p ↔ padicValNat 2 (rank p) = 0 := by
  have j : rank p ≠ 0 := Nat.ne_of_gt (R1.a0 h).1
  have b : 2 ∣ rank p ↔ 1 ≤ padicValNat 2 (rank p) := by
    simpa using (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) (n := 1) j)
  rw [b0, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero] at *
  omega
lemma p8 {p : ℕ} (h : p.Prime) :
    b4 p ↔ padicValNat 2 (rank p) = 1 := by
  have j : rank p ≠ 0 := Nat.ne_of_gt (R1.a0 h).1
  have b : 2 ∣ rank p ↔ 1 ≤ padicValNat 2 (rank p) := by
    simpa using (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) (n := 1) j)
  have u : 4 ∣ rank p ↔ 2 ≤ padicValNat 2 (rank p) := by
    exact (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) (n := 2) j)
  rw [Nat.dvd_iff_mod_eq_zero] at b u
  unfold b4
  omega
lemma r3 {j p : ℕ} (h : p.Prime) :
    b5 b0 j p ↔ Θ j j p ∧ ¬ Θ j (j + 1) p := by
  by_cases b : d3 p
  · have v := (R1.a0 h).2
    change ∀ k, p ∣ Nat.fib k ↔ rank p ∣ k at v
    by_cases u : j = ν p
    · have d := e8 h b u.le
      simp only [b5, m8, Θ, b, true_and, ← u, le_rfl,
        Nat.not_succ_le_self, false_and, not_false_eq_true, and_true, v,
        e9 h]
      omega
    · simp only [b5, m8, Θ, b, true_and, eq_comm (a := ν p),
        u, and_false, false_iff]
      omega
  · simp [b5, m8, Θ, b]
lemma r4 {j p : ℕ} (h : p.Prime) (b : 1 ≤ j) :
    b5 b4 j p ↔
      (Θ (j - 1) j p ∧ ¬ Θ (j - 1) (j + 1) p) ∧
      ¬ b5 b0 j p := by
  by_cases u : d3 p
  · have v := (R1.a0 h).2
    change ∀ k, p ∣ Nat.fib k ↔ rank p ∣ k at v
    by_cases d : j = ν p
    · have e := e8 h u (by omega : j - 1 ≤ ν p)
      simp only [b5, m8, Θ, u, true_and, ← d, le_rfl,
        Nat.not_succ_le_self, false_and, not_false_eq_true, and_true, v,
        e9 h, p8 h]
      omega
    · simp only [b5, m8, Θ, u, true_and, eq_comm (a := ν p),
        d, and_false, not_false_eq_true, and_true, false_iff]
      omega
  · simp [b5, m8, Θ, u]
lemma i0 {Q R : ℕ → Prop} {d e : ℝ}
    (j : ∀ p, p.Prime → R p → Q p)
    (b : Γ Q d) (h : Γ R e) :
    Γ (λ p ↦ Q p ∧ ¬ R p) (d - e) := by
  classical
  have v (x : ℕ) : κ Q x =
      κ R x + κ (λ p ↦ Q p ∧ ¬ R p) x := by
    rw [d6 (R := λ p ↦ R p ∨ Q p ∧ ¬ R p) (λ p k ↦ by
      by_cases u : R p
      · simp [u, j p k u]
      · simp [u]), c3]
    intro p _ u hx
    exact hx.2 u
  exact (b.sub h).congr λ x ↦ by linarith [v x]
lemma f5 {j : ℕ} (e : 2 ≤ j)
    (b : Γ (Θ j j) (2 * (1 / 4 : ℝ) ^ j))
    (u : Γ (Θ j (j + 1)) ((1 / 4 : ℝ) ^ j))
    (v : Γ (Θ (j - 1) j) (4 * (1 / 4 : ℝ) ^ j))
    (d : Γ (Θ (j - 1) (j + 1)) (2 * (1 / 4 : ℝ) ^ j)) :
    Γ (b5 b0 j) ((1 / 4 : ℝ) ^ j) ∧
      Γ (b5 b4 j) ((1 / 4 : ℝ) ^ j) := by
  have k (a : ℕ) (p : ℕ) (_ : p.Prime) (h : Θ a (j + 1) p) :
      Θ a j p := ⟨h.1, (Nat.le_succ j).trans h.2.1, h.2.2⟩
  have q := i0 (k j) b u
  rw [show 2 * (1 / 4 : ℝ) ^ j - (1 / 4 : ℝ) ^ j = (1 / 4 : ℝ) ^ j by ring] at q
  have q' := (ξ (λ _ r ↦ r3 (j := j) r)).mpr q
  have m := i0 (k (j - 1)) v d
  have z (p : ℕ) (r : p.Prime) (h : b5 b0 j p) :
      Θ (j - 1) j p ∧ ¬ Θ (j - 1) (j + 1) p := by
    obtain ⟨⟨y, q⟩, hc⟩ := h
    have l := (e9 r).mp q
    have n := (e8 r y (by omega : j - 1 ≤ ν p)).mpr (by omega)
    have g := (R1.a0 r).2 _ |>.mpr n
    exact ⟨⟨y, hc.ge, g⟩, λ h' ↦ by have := h'.2.1; omega⟩
  have h := i0 z m q'
  rw [show 4 * (1 / 4 : ℝ) ^ j - 2 * (1 / 4 : ℝ) ^ j - (1 / 4 : ℝ) ^ j =
      (1 / 4 : ℝ) ^ j by ring] at h
  exact ⟨q', (ξ (λ _ r ↦ r4 r (by omega))).mpr h⟩

lemma q5
    (h : ∀ j, 2 ≤ j →
      Γ (Θ j j) (2 * (1 / 4 : ℝ) ^ j) ∧
      Γ (Θ j (j + 1)) ((1 / 4 : ℝ) ^ j) ∧
      Γ (Θ (j - 1) j) (4 * (1 / 4 : ℝ) ^ j) ∧
      Γ (Θ (j - 1) (j + 1)) (2 * (1 / 4 : ℝ) ^ j)) :
    A.s5 ∧ A.s6 ∧
      A.s7 ∧ A.s8 ∧
      A.s9 := by
  have u j b := f5 b
    (h j b).1 (h j b).2.1 (h j b).2.2.1 (h j b).2.2.2
  exact o2 (λ j b ↦ (u j b).1) (λ j b ↦ (u j b).2)

open Polynomial
lemma k3 {p : ℕ} [Fact p.Prime] (j : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  exact j ((dp Nat.prime_two (Fact.out (p := p.Prime)).two_le).mp
    ((z0 2 p).mp h))
lemma r5 {p : ℕ} [Fact p.Prime] (b : p ≠ 2) (j : p ≠ 5)
    {s : ZMod p} (u : s ^ 2 = 5) : d3 p := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have q : (5 : ZMod p) ≠ 0 := by
    intro h
    exact j ((dp (by decide : Nat.Prime 5) (Fact.out (p := p.Prime)).two_le).mp
      ((z0 5 p).mp h))
  have j' : ((p : ℤ) : ZMod 5) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, z0]
    exact λ h ↦ j ((dp (Fact.out (p := p.Prime))
      (by decide : 2 ≤ 5)).mp h).symm
  have q' : ((5 : ℤ) : ZMod p) ≠ 0 := by simpa only [Int.cast_ofNat] using q
  have k : legendreSym p 5 = 1 :=
    (legendreSym.eq_one_iff p q').mpr ⟨s, by simpa only [Int.cast_ofNat, sq] using u.symm⟩
  have d := legendreSym.quadratic_reciprocity b (by decide : (5 : ℕ) ≠ 2) j
  have e : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 :=
    ((show Even (5 / 2 : ℕ) by decide).mul_left (p / 2)).neg_one_pow
  change legendreSym 5 (p : ℤ) * legendreSym p (5 : ℤ) = _ at d
  rw [k, e, mul_one] at d
  obtain ⟨r, z⟩ := (legendreSym.eq_one_iff 5 j').mp d
  have v : (p : ZMod 5) = ((r.val * r.val : ℕ) : ZMod 5) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact_mod_cast z
  have z' : p % 5 = (r.val * r.val) % 5 := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val v
  have y : p % 5 ≠ 0 := by
    intro h
    apply j'
    rw [Int.cast_natCast, ← ZMod.natCast_mod p 5, h, Nat.cast_zero]
  have l := r.val_lt
  unfold d3
  interval_cases h : r.val <;> norm_num [h] at z' <;> omega
lemma e3 {p m : ℕ} [Fact p.Prime] (h : m ≠ 0) :
    (∃ z : ZMod p, IsPrimitiveRoot z m) ↔ m ∣ p - 1 := by
  constructor
  · rintro ⟨z, u⟩
    have v : z ≠ 0 := by
      rintro rfl
      have b := u.pow_eq_one
      rw [zero_pow h] at b
      exact zero_ne_one b
    exact (u.pow_eq_one_iff_dvd _).mp (zp v)
  · intro k
    obtain ⟨g, e⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
    have d : p - 1 ≠ 0 := by have := (Fact.out (p := p.Prime)).two_le; omega
    have j : orderOf (g : ZMod p) = p - 1 := by
      rw [orderOf_units, orderOf_eq_card_of_forall_mem_powers e,
        cf, ZMod.card_units]
    refine ⟨(g : ZMod p) ^ ((p - 1) / m), IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
    simpa only [j] using
      (orderOf_pow_orderOf_div (x := (g : ZMod p)) (j ▸ d) (j ▸ k))
lemma t1 {p b : ℕ} [Fact p.Prime] (j : p ≠ 2) :
    (X ^ (2 ^ b : ℕ) - 1 : (ZMod p)[X]).Splits ↔ (2 ^ b : ℕ) ∣ p - 1 := by
  classical
  let m := (2 ^ b : ℕ)
  have k : m ≠ 0 := pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)
  let _ : NeZero m := ⟨k⟩
  change (X ^ m - 1 : (ZMod p)[X]).Splits ↔ m ∣ p - 1
  rw [← e3 k]
  constructor
  · intro h
    have d : (m : ZMod p) ≠ 0 := by
      push_cast [m]
      exact pow_ne_zero _ (k3 j)
    have e : (X ^ m - C (1 : ZMod p)).Separable :=
      separable_X_pow_sub_C 1 d one_ne_zero
    have u : (nthRoots m (1 : ZMod p)).card = m := by
      change (X ^ m - C (1 : ZMod p)).roots.card = m
      calc
        (X ^ m - C (1 : ZMod p)).roots.card = (X ^ m - C (1 : ZMod p)).natDegree :=
          splits_iff_card_roots.mp (by simpa only [map_one] using h)
        _ = m := natDegree_X_pow_sub_C
    have v : (nthRoots m (1 : ZMod p)).Nodup := nodup_roots e
    apply card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp
    rw [Nat.card_congr (rootsOfUnityEquivNthRoots (ZMod p) m), cf,
      Fintype.card_of_subtype (nthRoots m (1 : ZMod p)).toFinset (by simp),
      Multiset.toFinset_card_of_nodup v, u]
  · rintro ⟨z, q⟩
    simpa only [map_one] using X_pow_sub_C_splits_of_isPrimitiveRoot q (one_pow m : (1 : ZMod p) ^ m = 1)

def a2 (R : Type*) [CommRing R] (a : ℕ) : R[X] :=
  X ^ ((2 ^ a : ℕ) * 2) + (C 3 * X ^ (2 ^ a : ℕ) + 1)
lemma n4 {F : Type*} [Field F] (a : ℕ) :
    (a2 F a).natDegree = 2 ^ a * 2 := by
  have h : 0 < (2 : ℕ) ^ a := by positivity
  unfold a2
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  refine lt_of_le_of_lt (natDegree_add_le ..) ?_
  apply max_lt
  · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow]; omega)
  · rw [natDegree_one]
    omega
lemma p4 {p : ℕ} [Fact p.Prime] (h : p ≠ 2)
    (a : ℕ) (s : ZMod p) (j : s ^ 2 = 5) :
    a2 (ZMod p) a =
      (X ^ (2 ^ a : ℕ) - C (Ω s)) * (X ^ (2 ^ a : ℕ) - C (Ω (-s))) := by
  have u : Ω s + Ω (-s) = -3 := by
    unfold Ω
    field_simp [k3 h]
    ring
  have b := c9 h j
  unfold a2
  rw [pow_mul, show (C 3 : (ZMod p)[X]) = -(C (Ω s) + C (Ω (-s))) by
        rw [← map_add, u, map_neg, neg_neg],
      show (1 : (ZMod p)[X]) = C (Ω s) * C (Ω (-s)) by
        rw [← map_mul, b, map_one]]
  ring

lemma c8 {p a b : ℕ} [Fact p.Prime] (u : a ≤ b)
    (j : p ≠ 2) (d : p ≠ 5) :
    Θ a b p ↔
      (a2 (ZMod p) a).Splits ∧
      (X ^ (2 ^ b : ℕ) - 1 : (ZMod p)[X]).Splits := by
  have m := Fact.out (p := p.Prime)
  have e : p - 1 ≠ 0 := by have := m.two_le; omega
  have c : (2 ^ a : ℕ) ≠ 0 := by positivity
  rw [t1 j]
  constructor
  · intro h
    have y := (padicValNat_dvd_iff_le_of_ne_one (by decide) e).mpr h.2.1
    have f : (2 ^ a : ℕ) ∣ p - 1 := (pow_dvd_pow 2 u).trans y
    obtain ⟨s, r⟩ := o3 h.1
    obtain ⟨v, q⟩ := ((j4 u h.1 s r).mp h).2
    obtain ⟨z, g⟩ := (e3 c).mpr f
    have k : (v⁻¹) ^ (2 ^ a : ℕ) = Ω (-s) := by
      rw [inv_pow, q]
      have n := c9 j r
      calc
        (Ω s)⁻¹ = (Ω s)⁻¹ * 1 := by rw [mul_one]
        _ = Ω (-s) := by
          rw [← n, inv_mul_cancel_left₀ (left_ne_zero_of_mul_eq_one n)]
    refine ⟨?_, y⟩
    rw [p4 j a s r]
    exact (X_pow_sub_C_splits_of_isPrimitiveRoot g q).mul
      (X_pow_sub_C_splits_of_isPrimitiveRoot g k)
  · rintro ⟨h, y⟩
    have t : (a2 (ZMod p) a).degree ≠ 0 := by
      apply degree_ne_of_natDegree_ne
      rw [n4]
      positivity
    obtain ⟨v, q⟩ := h.exists_eval_eq_zero t
    simp only [a2, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one,
      pow_mul] at q
    let s : ZMod p := -2 * v ^ (2 ^ a : ℕ) - 3
    have r : s ^ 2 = 5 := by
      dsimp [s]
      linear_combination 4 * q
    have q' : v ^ (2 ^ a : ℕ) = Ω s := by
      unfold Ω s
      field_simp [k3 j]
      ring
    have l := r5 j d r
    refine (j4 u l s r).mpr ⟨?_, v, q'⟩
    exact (χ m b).mp
      ((padicValNat_dvd_iff_le_of_ne_one (by decide) e).mp y)

def b9 (a b p : ℕ) : Prop :=
  p ≠ 2 ∧ p ≠ 5 ∧ (a2 (ZMod p) a).Splits ∧
    (X ^ (2 ^ b : ℕ) - 1 : (ZMod p)[X]).Splits
lemma a9 {a b p : ℕ} (j : a ≤ b) (u : p.Prime) :
    Θ a b p ↔ b9 a b p := by
  let _ : Fact p.Prime := ⟨u⟩
  constructor
  · intro h
    have v := h.1
    have d : p ≠ 2 := by unfold d3 at v; omega
    have e : p ≠ 5 := by unfold d3 at v; omega
    exact ⟨d, e, (c8 j d e).mp h⟩
  · rintro ⟨d, e, k⟩
    exact (c8 j d e).mpr k

open Filter Topology Finset Asymptotics ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
lemma j6 (Q : ℕ → Prop) (A : ℕ → ℝ)
    (d : ℝ) (v : 0 < d) (u : ∀ n, 0 ≤ A n) (hΛ : ∀ n, A n ≤ d * ArithmeticFunction.vonMangoldt n)
    (B : ℕ) (e : ∀ p, p.Prime → B < p →
      A p = by classical exact if Q p then d * Real.log p else 0)
    (j : Tendsto (λ x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, A n) / x) atTop (𝓝 1)) :
    Γ Q (1 / d) := by
  classical
  have δ : A 0 = 0 := le_antisymm (by simpa using hΛ 0) (u 0)
  let k : ℕ → ℝ := λ n ↦ if n.Prime ∧ Q n then d * Real.log n else 0
  let E : ℝ := ∑ n ∈ Ioc 0 B, ‖A n - k n‖
  have φ : 0 ≤ E := sum_nonneg λ _ _ ↦ norm_nonneg _
  let A' : ℕ → ℝ := λ n ↦ if n.Prime then k n else A n
  have t (x : ℝ) : ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, A n) -
      ∑ n ∈ Ioc 0 ⌊x⌋₊, A' n‖ ≤ E := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have ρ (n : ℕ) (α : n ∈ Ioc 0 ⌊x⌋₊) :
        ‖A n - A' n‖ ≤ if n ≤ B then ‖A n - k n‖ else 0 := by
      by_cases m : n.Prime
      · by_cases ι : n ≤ B
        · simp [A', m, ι]
        · simp [A', k, m, ι, e n m (lt_of_not_ge ι)]
      · simp [A', m]; split_ifs <;> positivity
    refine (sum_le_sum ρ).trans ?_
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (by
      intro n α
      obtain ⟨θ, hi⟩ := mem_filter.mp α
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp θ).1, hi⟩)
      (λ _ _ _ ↦ norm_nonneg _)
  have z (x : ℝ) : ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, A' n) -
      d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p‖ ≤
      d * (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum, sum_filter,
      Finset.mul_sum, sum_filter, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum λ n _ ↦ ?_)
    by_cases μ : n.Prime
    · by_cases τ : Q n <;> simp [A', k, μ, τ]
    · simp [A', μ, rn (u n), hΛ n]
  have g (x : ℝ) :
      ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, A n) -
        d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p‖ ≤
      E + d * (Chebyshev.psi x - Chebyshev.theta x) := by
    have ε : (∑ n ∈ Ioc 0 ⌊x⌋₊, A n) -
        d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p =
        ((∑ n ∈ Ioc 0 ⌊x⌋₊, A n) - ∑ n ∈ Ioc 0 ⌊x⌋₊, A' n) +
        ((∑ n ∈ Ioc 0 ⌊x⌋₊, A' n) -
          d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p) := by ring
    rw [ε]
    exact (norm_add_le _ _).trans (add_le_add (t x) (z x))
  have y : (λ x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊, A n) -
      d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p) =o[atTop] id := by
    have σ := (isLittleO_const_id_atTop (c := E)).add
      ((Chebyshev.isLittleO_psi_sub_theta_id).const_mul_left d)
    refine (IsBigO.of_bound' (Eventually.of_forall λ x ↦ ?_)).trans_isLittleO σ
    exact (g x).trans (Real.le_norm_self _)
  have j' : Tendsto (λ x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊, A n) / x) atTop (𝓝 1) := by
    refine j.congr λ x ↦ ?_
    rw [← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le ⌊x⌋₊), δ, add_zero]
  have r : Tendsto (λ x : ℝ ↦       (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p) / x) atTop (𝓝 (1 / d)) := by
    have h := (j'.sub y.tendsto_div_nhds_zero).div_const d
    rw [sub_zero] at h
    refine h.congr λ x ↦ ?_
    simp only [id_eq]
    field_simp [v.ne']; ring
  have f : Tendsto (λ x : ℝ ↦       (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ Q p} : ℝ) * Real.log x / x) atTop (𝓝 (1 / d)) := by
    have h := r.add
      (Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with Q).tendsto_div_nhds_zero
    rw [add_zero] at h
    exact h.congr λ x ↦ by simp only [id_eq]; ring
  let n : ℕ → ℝ := λ x ↦ ((x - 1 : ℕ) : ℝ)
  have l : Tendsto (λ x : ℕ ↦ x - 1) atTop atTop := by
    refine tendsto_atTop.mpr λ b ↦ ?_
    filter_upwards [eventually_ge_atTop (b + 1)] with x hx
    omega
  have α : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp l
  have β : Tendsto (λ x ↦       (Υ Q x).card * (Real.log (n x) / n x))
      atTop (𝓝 (1 / d)) := by
    refine (f.comp α).congr λ x ↦ ?_
    simp only [Function.comp_apply, n, Nat.floor_natCast, b8, mul_div_assoc]
  have γ : Tendsto (λ x ↦       (Υ (λ _ ↦ True) x).card * (Real.log (n x) / n x))
      atTop (𝓝 (1 : ℝ)) := by
    have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
      (q := 1) (a := 0) (by decide)).comp α
    refine (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa using h).congr λ x ↦ ?_
    simp only [Function.comp_apply, n, Nat.floor_natCast, b8, mul_div_assoc]
    congr 3
    ext p
    simp [Nat.ModEq, Nat.mod_one]
  refine (div_one (1 / d) ▸ β.div γ one_ne_zero).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have η : (1 : ℝ) < n x := by
    dsimp [n]
    exact_mod_cast (show 1 < x - 1 by omega)
  exact mul_div_mul_right _ _ (div_ne_zero (Real.log_pos η).ne' (by linarith))
lemma m3
    (h : ∀ j, 2 ≤ j →
      Γ (b9 j j) (2 * (1 / 4 : ℝ) ^ j) ∧
      Γ (b9 j (j + 1)) ((1 / 4 : ℝ) ^ j) ∧
      Γ (b9 (j - 1) j) (4 * (1 / 4 : ℝ) ^ j) ∧
      Γ (b9 (j - 1) (j + 1)) (2 * (1 / 4 : ℝ) ^ j)) :
    A.s5 ∧ A.s6 ∧
      A.s7 ∧ A.s8 ∧
      A.s9 := by
  refine q5 λ j k ↦ ?_
  obtain ⟨u, v, d, e⟩ := h j k
  exact ⟨(ξ (λ _ b ↦ a9 (by omega) b)).mpr u,
    (ξ (λ _ b ↦ a9 (by omega) b)).mpr v,
    (ξ (λ _ b ↦ a9 (by omega) b)).mpr d,
    (ξ (λ _ b ↦ a9 (by omega) b)).mpr e⟩

end PM

namespace Z

open MeasureTheory Filter Topology NumberField Ideal Asymptotics Complex IsDedekindDomain Finset
  UniqueFactorizationMonoid NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units NumberField.mixedEmbedding.euclidean
  dirichletUnitTheorem
open scoped Real nonZeroDivisors Pointwise ENNReal Classical

def c4 (n : ℕ) (s : ℂ) := (n : ℂ) ^ (-s)
def v0 (n : ℕ) (s : ℂ) := (1 - c4 n s)⁻¹
def pN (K : Type*) [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K)) := absNorm P.asIdeal
def pF (K : Type*) [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) := v0 (pN K P) s
lemma t6 (n : ℕ) (h : 0 < n) (s : ℂ) : ‖c4 n s‖ = (n : ℝ) ^ (-s.re) := by
  simpa [c4] using norm_natCast_cpow_of_pos h (-s)
lemma v4 (K : Type*) [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K)) : 1 < pN K P := by
  have j : 0 < absNorm P.asIdeal := absNorm_pos_of_nonZeroDivisors ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  have b : absNorm P.asIdeal ≠ 1 := λ h ↦ P.isPrime.ne_top (absNorm_eq_one_iff.mp h)
  dsimp only [pN]; omega
lemma u5 (K : Type*) [Field K] [NumberField K] {t : ℝ} (j : 0 ≤ t) :
    ∑ k ∈ Icc 1 ⌊t⌋₊, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ) =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} : ℝ) := by
  rw [← Nat.cast_sum]; congr 1; rw [← add_left_inj 1]
  have h : Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} =
      Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ ⌊t⌋₊} := by
    simp_rw [Nat.le_floor_iff j]
  rw [h, ← card_norm_le_eq_card_norm_le_add_one,
    show Icc 1 ⌊t⌋₊ = Ioc 0 ⌊t⌋₊ from Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
    sum_Ioc_add_eq_sum_Icc (Nat.zero_le _),
    ← card_preimage_eq_sum_card_image_eq (λ k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]
lemma s1 (K : Type*) [Field K] [NumberField K] {s : ℂ} (j : 1 < s.re) :
    Summable (λ I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-s.re)) ∧
    HasSum (λ I : Ideal (𝓞 K) ↦ if I = 0 then (0 : ℂ) else c4 (absNorm I) s) (dedekindZeta K s) := by
  let a : ℕ → ℝ := λ n ↦ Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  have b : Tendsto (λ n : ℕ ↦ (∑ k ∈ Icc 1 n, a k) / n) atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr λ n ↦ ?_
    simpa [a] using congrArg (· / (n : ℝ)) (u5 K (cn n)).symm
  have z : (λ n : ℕ ↦ ∑ k ∈ Icc 1 n, a k) =O[atTop] λ n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using b)
  have d := LSeriesSummable_of_sum_norm_bigO_and_nonneg z (λ _ ↦ cn _) zero_le_one j
  have e := LSeriesSummable_of_sum_norm_bigO_and_nonneg z (λ _ ↦ cn _) zero_le_one (by simpa using j)
  have q : Summable (λ n : ℕ ↦ if n = 0 then (0 : ℝ) else a n * (n : ℝ) ^ (-s.re)) :=
    e.norm.congr λ n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, hn, ↓reduceIte, div_eq_mul_inv, norm_mul, norm_inv,
          Complex.norm_real, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Real.rpow_neg (cn _)]
        exact congrArg (· * _) (rn (cn _))
  have u : Summable (λ I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-s.re)) := by
    rw [← (Equiv.sigmaFiberEquiv absNorm).summable_iff]
    refine (summable_sigma_of_nonneg λ _ ↦ Real.rpow_nonneg (cn _) _).mpr
      ⟨λ n ↦ by have _ : Finite {I : Ideal (𝓞 K) // absNorm I = n} := (finite_setOfPred_absNorm_eq n).to_subtype; exact Summable.of_finite,
       q.congr λ n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte, Equiv.sigmaFiberEquiv_apply]
      exact ((tsum_congr (g := λ _ ↦ (0 : ℝ)) λ I ↦ by rw [I.2, Nat.cast_zero, Real.zero_rpow (by linarith : -s.re ≠ 0)]).trans tsum_zero).symm
    · simp only [hn, ↓reduceIte, a, Equiv.sigmaFiberEquiv_apply]
      have _ : Finite {I : Ideal (𝓞 K) // absNorm I = n} := (finite_setOfPred_absNorm_eq n).to_subtype
      exact ((tsum_congr (g := λ _ ↦ (n : ℝ) ^ (-s.re)) λ I ↦ by rw [I.2]).trans (by rw [tsum_const, nsmul_eq_mul])).symm
  refine ⟨u, ?_⟩
  have v : Summable (λ I : Ideal (𝓞 K) ↦ if I = 0 then (0 : ℂ) else c4 (absNorm I) s) :=
    Summable.of_norm <| u.congr λ I ↦ by
      by_cases h : I = 0
      · simp [h, Real.zero_rpow (by linarith : -s.re ≠ 0)]
      · simp only [h, ↓reduceIte]; exact (t6 _ (absNorm_pos_of_nonZeroDivisors ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩) s).symm
  have r : HasSum (λ n : ℕ ↦ ∑' I : {I : Ideal (𝓞 K) // absNorm I = n},
      if I.1 = 0 then (0 : ℂ) else c4 (absNorm I.1) s) (dedekindZeta K s) := by
    refine (show HasSum (LSeries.term (λ n ↦ (a n : ℂ)) s) (dedekindZeta K s) by
      rw [dedekindZeta, LSeries]; exact d.hasSum).congr_fun λ n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [LSeries.term_zero]
      exact (tsum_congr (g := λ _ ↦ (0 : ℂ)) λ I : {I : Ideal (𝓞 K) // absNorm I = 0} ↦ if_pos (show I.1 = 0 from absNorm_eq_zero_iff.mp I.2)).trans tsum_zero
    · simp only [LSeries.term_of_ne_zero hn, a]
      have _ : Finite {I : Ideal (𝓞 K) // absNorm I = n} := (finite_setOfPred_absNorm_eq n).to_subtype
      have y : ∀ I : {I : Ideal (𝓞 K) // absNorm I = n},
          (if I.1 = 0 then (0 : ℂ) else c4 (absNorm I.1) s) = c4 n s := λ I ↦ by
        rw [if_neg (λ h ↦ hn (by rw [← I.2, h, map_zero])), I.2]
      simp_rw [y, tsum_const, nsmul_eq_mul, c4, cpow_neg, div_eq_mul_inv, ofReal_natCast]
  rw [← (v.hasSum.tsum_fiberwise absNorm).unique r]
  exact v.hasSum
lemma p9 (K : Type*) [Field K] [NumberField K] {s : ℂ} (j : 1 < s.re) :
    HasProd (λ P : HeightOneSpectrum (𝓞 K) ↦ pF K P s) (dedekindZeta K s) := by
  obtain ⟨ρ, σ⟩ := s1 K j
  let f : Ideal (𝓞 K) → ℂ := λ I ↦ if I = 0 then 0 else c4 (absNorm I) s
  have u : Summable (λ I ↦ ‖f I‖) := ρ.congr λ I ↦ by
    by_cases h : I = 0
    · simp [f, h, Real.zero_rpow (by linarith : -s.re ≠ 0)]
    · simp only [f, h, ↓reduceIte]; exact (t6 _ (absNorm_pos_of_nonZeroDivisors ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩) s).symm
  let Sm (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (Ideal (𝓞 K)) :=
    {I | I ≠ 0 ∧ ∀ Q ∈ normalizedFactors I, ∃ P ∈ S, P.asIdeal = Q}
  have ψ : ∀ S, ∏ P ∈ S, pF K P s = ∑' I : Sm S, f I.1 := λ S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      rw [prod_empty]
      have l : (1 : Ideal (𝓞 K)) ∈ Sm ∅ := ⟨one_ne_zero, λ Q b ↦ by rw [normalizedFactors_one] at b; exact (Multiset.notMem_zero _ b).elim⟩
      rw [tsum_eq_single ⟨1, l⟩ λ ⟨I, d, m⟩ hne ↦ (hne <| Subtype.ext <| by
        have θ : normalizedFactors I = 0 := Multiset.eq_zero_iff_forall_notMem.mpr λ Q b ↦
          let ⟨P, hP, _⟩ := m Q b; notMem_empty P hP
        have n := prod_normalizedFactors d; rw [θ, Multiset.prod_zero] at n
        exact (associated_iff_eq.mp n).symm).elim]
      simp [f, c4]
    | @insert P S hPS ih =>
      rw [prod_insert hPS, ih]
      have c : ‖c4 (pN K P) s‖ < 1 := by
        rw [t6 _ (zl (v4 K P))]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast v4 K P) (by linarith)
      have t : HasSum (λ k : ℕ ↦ c4 (pN K P) s ^ k) (pF K P s) := hasSum_geometric_of_norm_lt_one c
      have ι : Summable (λ k : ℕ ↦ ‖c4 (pN K P) s ^ k‖) := by
        simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) c
      rw [← t.tsum_eq, tsum_mul_tsum_of_summable_norm ι (u.subtype _)]
      have v : normalizedFactors P.asIdeal = {P.asIdeal} := by
        rw [normalizedFactors_irreducible (Ideal.prime_of_isPrime P.ne_bot P.isPrime).irreducible, normalize_eq]
      let g : ℕ × Sm S → Sm (insert P S) := λ p ↦
        ⟨P.asIdeal ^ p.1 * p.2.1, mul_ne_zero (pow_ne_zero p.1 P.ne_bot) p.2.2.1, λ Q b ↦ by
          rw [normalizedFactors_mul (pow_ne_zero p.1 P.ne_bot) p.2.2.1] at b
          rcases Multiset.mem_add.mp b with l | h2
          · rw [normalizedFactors_pow, v, Multiset.nsmul_singleton, Multiset.mem_replicate] at l
            exact ⟨P, mem_insert_self P S, l.2.symm⟩
          · obtain ⟨R, z, b⟩ := p.2.2.2 Q h2; exact ⟨R, mem_insert_of_mem z, b⟩⟩
      have x : Function.Bijective g := ⟨by
        rintro ⟨k₁, ⟨J₁, l, τ⟩⟩ ⟨k₂, ⟨J₂, h2, hf2⟩⟩ η
        have η' : P.asIdeal ^ k₁ * J₁ = P.asIdeal ^ k₂ * J₂ := congrArg Subtype.val η
        have φ : ∀ k {J} (hJ : J ≠ 0) (m : ∀ Q ∈ normalizedFactors J, ∃ R ∈ S, R.asIdeal = Q),
            Multiset.count P.asIdeal (normalizedFactors (P.asIdeal ^ k * J)) = k := λ k J hJ m ↦ by
          rw [normalizedFactors_mul (pow_ne_zero k P.ne_bot) hJ, normalizedFactors_pow, v,
            Multiset.nsmul_singleton, Multiset.count_add, Multiset.count_replicate_self,
            Multiset.count_eq_zero.mpr λ h ↦ let ⟨R, z, hRP⟩ := m _ h; hPS (HeightOneSpectrum.ext hRP ▸ z),
            add_zero]
        have ω : k₁ = k₂ := by rw [← φ k₁ l τ, ← φ k₂ h2 hf2, η']
        subst ω; exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (pow_ne_zero k₁ P.ne_bot) η')), by
        rintro ⟨I, d, m⟩
        let k := Multiset.count P.asIdeal (normalizedFactors I)
        let r := (normalizedFactors I).filter (· ≠ P.asIdeal)
        have a : normalizedFactors I = Multiset.replicate k P.asIdeal + r := by
          ext Q; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
          by_cases b : P.asIdeal = Q
          · subst b; simp [k]
          · simp [b, Ne.symm b]
        have e : I = P.asIdeal ^ k * r.prod := by
          have n := prod_normalizedFactors d
          rw [a, Multiset.prod_add, Multiset.prod_replicate] at n
          exact (associated_iff_eq.mp n).symm
        have α : r.prod ≠ 0 := λ h ↦ d (by rw [e, h, mul_zero])
        have β : normalizedFactors r.prod = r := add_left_cancel <| (by
          conv_lhs => rw [e]
          rw [normalizedFactors_mul (pow_ne_zero k P.ne_bot) α, normalizedFactors_pow, v,
            Multiset.nsmul_singleton] : normalizedFactors I = _).symm.trans a
        refine ⟨⟨k, ⟨r.prod, α, λ Q b ↦ ?_⟩⟩, Subtype.ext e.symm⟩
        rw [β] at b; have b' := Multiset.mem_filter.mp b
        obtain ⟨R, z, δ⟩ := m Q b'.1
        rcases mem_insert.mp z with rfl | z'
        · exact (b'.2 δ.symm).elim
        · exact ⟨R, z', δ⟩⟩
      rw [← (Equiv.ofBijective g x).tsum_eq]
      refine tsum_congr λ ⟨k, ⟨J, hJ0, _⟩⟩ ↦ ?_
      change c4 (pN K P) s ^ k * f J = f (P.asIdeal ^ k * J)
      simp only [f, hJ0, mul_ne_zero (pow_ne_zero k P.ne_bot) hJ0, ↓reduceIte, c4, pN, map_mul, map_pow, Nat.cast_mul]
      rw [← ofReal_natCast (absNorm P.asIdeal ^ k), ← ofReal_natCast (absNorm J),
        mul_cpow_ofReal_nonneg (cn _) (cn _),
        ofReal_natCast, Nat.cast_pow, ← cpow_nat_mul, ← ofReal_natCast (absNorm P.asIdeal),
        ← ofReal_natCast k, cpow_mul_ofReal_nonneg (cn _), Real.rpow_natCast]
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (by
    simpa [HasSum, SummationFilter.unconditional_filter] using u.hasSum) (ε / 2) (half_pos hε)
  refine ⟨T.biUnion λ I ↦ (normalizedFactors I).toFinset.attach.image λ Q ↦
      ⟨Q.1, Ideal.isPrime_of_prime (prime_of_normalized_factor Q.1 (Multiset.mem_toFinset.mp Q.2)),
        (prime_of_normalized_factor Q.1 (Multiset.mem_toFinset.mp Q.2)).ne_zero⟩, λ S hS ↦ ?_⟩
  rw [ψ S, dist_eq_norm]
  have γ : ∀ I ∈ T, I ≠ 0 → I ∈ Sm S := λ I y d ↦ ⟨d, λ Q b ↦
    ⟨⟨Q, Ideal.isPrime_of_prime (prime_of_normalized_factor Q b),
      (prime_of_normalized_factor Q b).ne_zero⟩,
      hS (mem_biUnion.mpr ⟨I, y, mem_image.mpr
        ⟨⟨Q, Multiset.mem_toFinset.mpr b⟩, mem_attach _ _, rfl⟩⟩), rfl⟩⟩
  have q : (∑' I : Sm S, f I.1) - dedekindZeta K s = -∑' I, (Sm S)ᶜ.indicator f I := by
    rw [_root_.tsum_subtype, ← σ.tsum_eq, ← (u.of_norm.indicator _).tsum_sub u.of_norm, ← tsum_neg]
    exact tsum_congr λ I ↦ by by_cases h : I ∈ Sm S <;> simp [h]
  rw [q, norm_neg]
  have μ : Summable (λ I ↦ ‖(Sm S)ᶜ.indicator f I‖) :=
    (u.indicator (Sm S)ᶜ).congr λ I ↦ by by_cases h : I ∈ Sm S <;> simp [h]
  calc ‖∑' I, (Sm S)ᶜ.indicator f I‖
      ≤ ∑' I, ‖(Sm S)ᶜ.indicator f I‖ := norm_tsum_le_tsum_norm μ
    _ = (∑' I, ‖f I‖) - ∑' I, (Sm S).indicator (λ J ↦ ‖f J‖) I := by
        rw [← u.tsum_sub (u.indicator (Sm S))]
        exact tsum_congr λ I ↦ by by_cases h : I ∈ Sm S <;> simp [h]
    _ ≤ (∑' I, ‖f I‖) - ∑ I ∈ T, ‖f I‖ := by
        have h3 : ∑ I ∈ T, ‖f I‖ ≤ ∑' I, (Sm S).indicator (λ J ↦ ‖f J‖) I :=
          (sum_le_sum λ I y ↦ by
            by_cases d : I = 0
            · simp only [f, d, ↓reduceIte, norm_zero]; exact Set.indicator_nonneg (λ _ _ ↦ norm_nonneg _) _
            · rw [Set.indicator_of_mem (γ I y d)]).trans
            ((u.indicator (Sm S)).sum_le_tsum T λ I _ ↦ Set.indicator_nonneg (λ _ _ ↦ norm_nonneg _) I)
        linarith
    _ = dist (∑ I ∈ T, ‖f I‖) (∑' I, ‖f I‖) := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (u.sum_le_tsum T λ _ _ ↦ norm_nonneg _))]
    _ < ε := (hT T le_rfl).trans (half_lt_self hε)

abbrev t2 (m : ℕ) : Set (Fin m → ℝ) := Set.univ.pi λ _ ↦ Set.Icc (0 : ℝ) 1
def o7 {ι : Type*} (S : Set (ι → ℝ)) (ε : ℝ) : Set (ι → ℝ) := {y | ∃ x ∈ S, ∀ i, |y i - x i| ≤ ε}
lemma w3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ 1 f)
    {s : Set E} (j : IsCompact s) (b : Convex ℝ s) : ∃ L : NNReal, LipschitzOnWith L f s := by
  obtain ⟨C, u⟩ := j.exists_bound_of_continuousOn (h.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨Real.toNNReal (max C 0), b.lipschitzOnWith_of_nnnorm_fderiv_le
    (λ x _ ↦ (h.differentiable one_ne_zero).differentiableAt) λ x hx ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right _ _)]
  exact (u x hx).trans (le_max_left _ _)
lemma v9 {ι : Type*} [Fintype ι] {m : ℕ} (h : m + 1 = Fintype.card ι)
    {f : (Fin m → ℝ) → (ι → ℝ)} {L : NNReal} (b : LipschitzOnWith L f (t2 m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → volume (o7 (f '' t2 m) ε) ≤ ENNReal.ofReal (C * ε) := by
  refine ⟨4 ^ Fintype.card ι * ((L : ℝ) + 2) ^ m, by positivity, λ ε hε hε1 ↦ ?_⟩
  let q : ℕ := Nat.ceil ((L : ℝ) / ε); let M : ℕ := q + 1
  have v : 0 < M := Nat.succ_pos _
  have u : (0 : ℝ) < M := Nat.cast_pos.mpr v
  have n : (L : ℝ) / M ≤ ε := (div_le_iff₀ u).mpr <|
    ((div_le_iff₀ hε).mp (le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ q))).trans_eq (mul_comm _ _)
  have α : (M : ℝ) ≤ ((L : ℝ) + 2) / ε := by
    have e : (q : ℝ) * ε < (L : ℝ) + ε := by
      have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg L.2 hε.le) : (q : ℝ) < (L : ℝ) / ε + 1) hε
      rwa [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at this
    rw [le_div_iff₀ hε]; have β : (M : ℝ) = (q : ℝ) + 1 := by simp [M]
    rw [β, add_mul, one_mul]; linarith
  let p : (Fin m → Fin M) → (Fin m → ℝ) := λ k j ↦ (k j : ℝ) / M
  have g : ∀ k, p k ∈ t2 m := λ k j _ ↦ ⟨by positivity, (div_le_one u).mpr (by exact_mod_cast (k j).isLt.le)⟩
  have r : o7 (f '' t2 m) ε ⊆ ⋃ k : Fin m → Fin M,
      Set.univ.pi λ i : ι ↦ Set.Icc (f (p k) i - 2 * ε) (f (p k) i + 2 * ε) := by
    rintro y ⟨_, ⟨x, hxQ, rfl⟩, hy⟩
    let k : Fin m → Fin M := λ j ↦
      ⟨min ⌊(M : ℝ) * x j⌋₊ (M - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt v Nat.one_pos)⟩
    refine Set.mem_iUnion.mpr ⟨k, λ i _ ↦ ?_⟩
    have γ : dist x (p k) ≤ 1 / (M : ℝ) := (dist_pi_le_iff (by positivity)).mpr λ j ↦ by
      have ⟨hx0, hx1⟩ := hxQ j trivial
      rw [Real.dist_eq, abs_le]
      by_cases d : ⌊(M : ℝ) * x j⌋₊ < M - 1
      · have z : (k j : ℕ) = ⌊(M : ℝ) * x j⌋₊ := Nat.min_eq_left d.le
        have e : p k j ≤ x j := (div_le_iff₀' u).mpr (z ▸ Nat.floor_le (mul_nonneg u.le hx0))
        have β : x j ≤ p k j + 1 / (M : ℝ) := by
          dsimp only [p]; rw [← add_div, le_div_iff₀' u]; linarith [z ▸ Nat.lt_floor_add_one ((M : ℝ) * x j)]
        constructor <;> linarith
      · have z : (k j : ℕ) = M - 1 := Nat.min_eq_right (Nat.le_of_not_lt d)
        have e : p k j ≤ x j := by
          dsimp only [p]; rw [z]
          exact (div_le_iff₀' u).mpr ((Nat.cast_le.mpr (Nat.le_of_not_lt d)).trans (Nat.floor_le (mul_nonneg u.le hx0)))
        have c : p k j = 1 - 1 / (M : ℝ) := by
          dsimp only [p]; rw [z, Nat.cast_sub (Nat.succ_le_of_lt v), Nat.cast_one, sub_div, div_self u.ne']
        rw [c] at e ⊢; constructor <;> linarith
    have t : |f x i - f (p k) i| ≤ ε := by
      have e := (dist_pi_le_iff (mul_nonneg L.2 dist_nonneg)).mp (b.dist_le_mul x hxQ (p k) (g k)) i
      rw [Real.dist_eq] at e
      calc |f x i - f (p k) i| ≤ (L : ℝ) * (1 / M) := e.trans (mul_le_mul_of_nonneg_left γ L.2)
        _ = (L : ℝ) / M := by ring
        _ ≤ ε := n
    have l : |y i - f (p k) i| ≤ 2 * ε := by
      calc |y i - f (p k) i| = |(y i - f x i) + (f x i - f (p k) i)| := by ring_nf
        _ ≤ |y i - f x i| + |f x i - f (p k) i| := abs_add_le _ _
        _ ≤ 2 * ε := by linarith [hy i, t]
    exact ⟨by linarith [(abs_le.mp l).1], by linarith [(abs_le.mp l).2]⟩
  calc volume (o7 (f '' t2 m) ε)
      ≤ ∑ k : Fin m → Fin M, volume (Set.univ.pi λ i : ι ↦ Set.Icc (f (p k) i - 2 * ε) (f (p k) i + 2 * ε)) :=
        (measure_mono r).trans (measure_iUnion_fintype_le _ _)
    _ = (M : ℝ≥0∞) ^ m * ENNReal.ofReal (4 * ε) ^ Fintype.card ι := by
        simp_rw [volume_pi_pi, Real.volume_Icc, show ∀ a : ℝ, a + 2 * ε - (a - 2 * ε) = 4 * ε by intro a; ring,
          prod_const, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
    _ = ENNReal.ofReal ((M : ℝ) ^ m * (4 * ε) ^ Fintype.card ι) := by
        rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_pow u.le,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (4 ^ Fintype.card ι * ((L : ℝ) + 2) ^ m * ε) := ENNReal.ofReal_le_ofReal <| by
        calc (M : ℝ) ^ m * (4 * ε) ^ Fintype.card ι
            ≤ (((L : ℝ) + 2) / ε) ^ m * (4 * ε) ^ (m + 1) := by rw [← h]; gcongr
          _ = 4 ^ Fintype.card ι * ((L : ℝ) + 2) ^ m * ε := by
              rw [← h, div_pow, mul_pow, pow_succ ε m]; field_simp [pow_ne_zero m hε.ne']
lemma w4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {a b : E}
    (j : a ∈ U) (u : b ∉ U) : ∃ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • a + t • b) ∈ frontier U := by
  by_contra h; push Not at h
  let γ : ℝ → E := λ t ↦ (1 - t) • a + t • b
  have hγ : Continuous γ := by fun_prop
  obtain ⟨t, _, d, r⟩ := isPreconnected_Icc _ _ (isOpen_interior.preimage hγ)
    (isClosed_closure.isOpen_compl.preimage hγ)
    (λ t q ↦ by
      by_cases k : γ t ∈ U
      · exact Or.inl (by_contra λ hi ↦ h t q ⟨subset_closure k, hi⟩)
      · exact Or.inr λ hc ↦ h t q ⟨hc, λ hi ↦ k (interior_subset hi)⟩)
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, by
      have e : γ 0 = a := by simp [γ]
      rw [Set.mem_preimage, e]
      have v : a ∉ frontier U := e ▸ h 0 (Set.left_mem_Icc.mpr zero_le_one)
      exact by_contra λ hi ↦ v ⟨subset_closure j, hi⟩⟩
    ⟨1, Set.right_mem_Icc.mpr zero_le_one, by
      have d : γ 1 = b := by simp [γ]
      rw [Set.mem_preimage, Set.mem_compl_iff, d]
      have v : b ∉ frontier U := d ▸ h 1 (Set.right_mem_Icc.mpr zero_le_one)
      exact λ hc ↦ v ⟨hc, λ hi ↦ u (interior_subset hi)⟩⟩
  exact r (interior_subset_closure d)
lemma w6 {ι : Type*} [Fintype ι] [Nonempty ι] {U : Set (ι → ℝ)} (b : Bornology.IsBounded U)
    {C : ℝ} (u : 0 ≤ C) (v : ∀ ε, 0 < ε → ε ≤ 1 → volume (o7 (frontier U) ε) ≤ ENNReal.ofReal (C * ε))
    {t : ℝ} (d : 1 ≤ t) :
    |(Nat.card {z : ι → ℤ | (λ i ↦ (z i : ℝ)) ∈ t • U} : ℝ) -
      t ^ Fintype.card ι * volume.real U| ≤ C * t ^ (Fintype.card ι - 1) := by
  have q : 0 < t := lt_of_lt_of_le zero_lt_one d
  let r := t⁻¹
  have e : 0 < r := inv_pos.mpr q
  have l : r ≤ 1 := inv_le_one_of_one_le₀ d
  let F : Set (ι → ℤ) := {z | (λ i ↦ r * (z i : ℝ)) ∈ U}
  have f : {z : ι → ℤ | (λ i ↦ (z i : ℝ)) ∈ t • U} = F := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ q.ne', F]; rfl
  obtain ⟨R, hR⟩ := b.subset_closedBall 0
  have m : F.Finite :=
    (Set.Finite.pi λ _ ↦ Set.finite_Icc (Int.floor (-R / r) - 1) (Int.ceil (R / r) + 1)).subset λ z hz i _ ↦ by
      have n : |(z i : ℝ)| ≤ R / r := by
        have p := ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (λ j ↦ r * (z j : ℝ)) i).trans
          (mem_closedBall_zero_iff.mp (hR hz)))
        rw [abs_mul, abs_of_pos e] at p; exact (le_div_iff₀' e).mpr p
      have : Int.floor (-R / r) ≤ z i := Int.floor_le_iff.mpr (by linarith [(abs_le.mp n).1, neg_div r R])
      have : z i ≤ Int.ceil (R / r) := Int.le_ceil_iff.mpr (by linarith [(abs_le.mp n).2])
      exact ⟨by omega, by omega⟩
  let Ff := m.toFinset
  let γ : (ι → ℤ) → Set (ι → ℝ) := λ z ↦ Set.univ.pi λ i ↦ Set.Ico (r * (z i : ℝ)) (r * ((z i : ℝ) + 1))
  let A := ⋃ z ∈ Ff, γ z
  have hA : volume A = ENNReal.ofReal ((Ff.card : ℝ) * r ^ Fintype.card ι) := by
    rw [measure_biUnion_finset (λ z₁ _ z₂ _ hne ↦ Set.disjoint_left.mpr λ x n p ↦ by
      obtain ⟨i, hi⟩ : ∃ i, z₁ i ≠ z₂ i := by by_contra h; push Not at h; exact hne (funext h)
      rcases lt_or_gt_of_ne hi with h | h
      · have : (z₁ i : ℝ) + 1 ≤ z₂ i := by exact_mod_cast Int.add_one_le_iff.mpr h
        nlinarith [(n i trivial).2, (p i trivial).1]
      · have : (z₂ i : ℝ) + 1 ≤ z₁ i := by exact_mod_cast Int.add_one_le_iff.mpr h
        nlinarith [(p i trivial).2, (n i trivial).1])
      (λ _ _ ↦ MeasurableSet.univ_pi λ _ ↦ measurableSet_Ico)]
    have δ : ∀ z, volume (γ z) = ENNReal.ofReal r ^ Fintype.card ι := λ z ↦ by
      rw [volume_pi_pi]; simp_rw [Real.volume_Ico, show ∀ a : ℝ, r * (a + 1) - r * a = r by intro a; ring, prod_const, card_univ]
    rw [sum_congr rfl λ z _ ↦ δ z, sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (cn _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow e.le]
  have η : A \ U ⊆ o7 (frontier U) r := by
    rintro x ⟨hxA, hxU⟩
    rcases Set.mem_iUnion₂.mp hxA with ⟨z, hz, g⟩
    have θ : (λ i ↦ r * (z i : ℝ)) ∈ U := m.mem_toFinset.mp hz
    obtain ⟨s₀, k, ω⟩ := w4 θ hxU
    refine ⟨_, ω, λ i ↦ ?_⟩
    have hi := g i trivial
    have n : x i - ((1 - s₀) * (r * (z i : ℝ)) + s₀ * x i) = (1 - s₀) * (x i - r * (z i : ℝ)) := by ring
    change |x i - ((1 - s₀) * (r * (z i : ℝ)) + s₀ * x i)| ≤ r
    rw [n, abs_mul, abs_of_nonneg (sub_nonneg.mpr k.2), abs_of_nonneg (sub_nonneg.mpr hi.1)]
    nlinarith [k.1, k.2, hi.1, hi.2]
  have μ : U \ A ⊆ o7 (frontier U) r := by
    rintro x ⟨hxU, hxA⟩
    let z : ι → ℤ := λ i ↦ Int.floor (x i / r)
    have g : x ∈ γ z := λ i _ ↦
      ⟨(le_div_iff₀' e).mp (Int.floor_le _), (div_lt_iff₀' e).mp (Int.lt_floor_add_one _)⟩
    obtain ⟨s₀, k, ω⟩ := w4 hxU λ hm ↦ hxA (Set.mem_iUnion₂.mpr ⟨z, m.mem_toFinset.mpr hm, g⟩)
    refine ⟨_, ω, λ i ↦ ?_⟩
    have hi := g i trivial
    have n : x i - ((1 - s₀) * x i + s₀ * (r * (z i : ℝ))) = s₀ * (x i - r * (z i : ℝ)) := by ring
    change |x i - ((1 - s₀) * x i + s₀ * (r * (z i : ℝ)))| ≤ r
    rw [n, abs_mul, abs_of_nonneg k.1, abs_of_nonneg (sub_nonneg.mpr hi.1)]
    nlinarith [k.1, k.2, hi.1, hi.2]
  have y : volume U = ENNReal.ofReal (volume.real U) := (ENNReal.ofReal_toReal b.measure_lt_top.ne).symm
  have α : volume A ≤ volume U + ENNReal.ofReal (C * r) :=
    (measure_mono λ x hx ↦ if h : x ∈ U then Or.inl h else Or.inr (η ⟨hx, h⟩)).trans
      ((measure_union_le _ _).trans (by gcongr; exact v r e l))
  have β : volume U ≤ volume A + ENNReal.ofReal (C * r) :=
    (measure_mono λ x hx ↦ if h : x ∈ A then Or.inl h else Or.inr (μ ⟨hx, h⟩)).trans
      ((measure_union_le _ _).trans (by gcongr; exact v r e l))
  rw [hA, y, ← ENNReal.ofReal_add measureReal_nonneg (mul_nonneg u e.le)] at α
  rw [hA, y, ← ENNReal.ofReal_add (by positivity) (mul_nonneg u e.le)] at β
  have l' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg (mul_nonneg u e.le))).mp α
  have ρ' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp β
  have c : Nat.card {z : ι → ℤ | (λ i ↦ (z i : ℝ)) ∈ t • U} = Ff.card := by
    rw [f, ← m.coe_toFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [c, abs_le]
  have σ : t ^ Fintype.card ι * r ^ Fintype.card ι = 1 := by rw [← mul_pow, mul_inv_cancel₀ q.ne', one_pow]
  have τ : t ^ Fintype.card ι * r = t ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel Fintype.card_pos, pow_succ, mul_assoc, mul_inv_cancel₀ q.ne', mul_one]
  have φ := mul_le_mul_of_nonneg_left l' (pow_nonneg q.le (Fintype.card ι))
  have ψ := mul_le_mul_of_nonneg_left ρ' (pow_nonneg q.le (Fintype.card ι))
  constructor <;> nlinarith [σ, τ, φ, ψ]
lemma w5 (K : Type) [Field K] [NumberField K] :
    ∃ (α : Type) (_ : Fintype α) (f : α → (Fin (finrank ℚ K - 1) → ℝ) → mixedSpace K),
      (∀ a, ContDiff ℝ 1 (f a)) ∧ frontier (normLeOne K) ⊆ ⋃ a, f a '' t2 _ := by
  have g : ContDiff ℝ 1 (expMapBasis : realSpace K → realSpace K) :=
    (contDiff_pi.mpr λ w ↦ (contDiff_const.mul (contDiff_apply ℝ ℝ w)).exp).comp
      (completeBasis K).equivFunL.symm.contDiff
  let Φ : realSpace K → realSpace K := λ u ↦ u w₀ • expMapBasis (Function.update u w₀ 0)
  have hΦ : ContDiff ℝ 1 Φ := (contDiff_apply ℝ ℝ w₀).smul <| g.comp <| contDiff_pi.mpr λ w ↦ by
    by_cases d : w = w₀
    · subst d; simp [Function.update_self]; exact contDiff_const
    · simp [Function.update_of_ne d]; exact contDiff_apply ℝ ℝ w
  let α := InfinitePlace K × Bool × ({w : InfinitePlace K // IsReal w} → Bool)
  let e : ∀ w : InfinitePlace K,
      ({v : InfinitePlace K // v ≠ w} ⊕ {v : InfinitePlace K // IsComplex v}) ≃ Fin (finrank ℚ K - 1) :=
    λ w ↦ Fintype.equivOfCardEq <| by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have := card_eq_nrRealPlaces_add_nrComplexPlaces K
      have := (card_add_two_mul_card_eq_rank K).symm
      have : 1 ≤ Fintype.card (InfinitePlace K) := Fintype.card_pos
      change Fintype.card (InfinitePlace K) - 1 + nrComplexPlaces K = finrank ℚ K - 1
      omega
  let k : InfinitePlace K → Bool → (Fin (finrank ℚ K - 1) → ℝ) → realSpace K :=
    λ ws b x w ↦ if h : w = ws then (if b then 1 else 0) else x (e ws (Sum.inl ⟨w, h⟩))
  let f : α → (Fin (finrank ℚ K - 1) → ℝ) → mixedSpace K := λ ⟨ws, b, σ⟩ x ↦
    (λ w ↦ (if σ w then (1 : ℝ) else -1) * Φ (k ws b x) w.1,
     λ w ↦ (Φ (k ws b x) w.1 : ℂ) * Complex.exp (2 * π * x (e ws (Sum.inr w)) * I))
  refine ⟨α, inferInstance, f, λ ⟨ws, b, σ⟩ ↦ ?_, λ x hx ↦ ?_⟩
  · have p : ContDiff ℝ 1 (k ws b) := contDiff_pi.mpr λ w ↦ by
      dsimp only [k]; by_cases d : w = ws
      · simp only [dif_pos d]; exact contDiff_const
      · simp only [dif_neg d]; exact contDiff_apply ℝ ℝ (e ws (Sum.inl ⟨w, d⟩))
    have m := hΦ.comp p
    exact ContDiff.prodMk
      (contDiff_pi.mpr λ w ↦ contDiff_const.mul ((contDiff_apply ℝ ℝ w.1).comp m))
      (contDiff_pi.mpr λ w ↦ (ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ w.1).comp m)).mul
        ((contDiff_const.mul (ofRealCLM.contDiff.comp
          (contDiff_apply ℝ ℝ (e ws (Sum.inr w))))).mul contDiff_const).cexp)
  · obtain ⟨c, ι, _, ⟨y, δ, rfl⟩, m⟩ := closure_normLeOne_subset K hx.1
    let u := Function.update y w₀ c
    have t : ∀ w, u w ∈ Set.Icc (0 : ℝ) 1 := λ w ↦ by
      by_cases d : w = w₀
      · subst d; simpa [u] using ι
      · have := δ w trivial; simp only [d, ↓reduceIte] at this; simpa [u, d] using this
    have hΦu : Φ u = normAtAllPlaces x := by
      have β : y w₀ = 0 := by simpa using δ w₀ trivial
      have l : Function.update u w₀ 0 = y := funext λ w ↦ by
        by_cases d : w = w₀
        · subst d; simp [β]
        · simp [u, d]
      change u w₀ • expMapBasis (Function.update u w₀ 0) = _
      rw [l]; simpa [u] using m
    have ⟨ws, b, hb⟩ : ∃ ws b, u ws = if b then 1 else 0 := by
      by_contra z; push Not at z
      have n : ∀ w, 0 < u w ∧ u w < 1 := λ w ↦
        ⟨lt_of_le_of_ne (t w).1 (Ne.symm (by simpa using z w false)),
         lt_of_le_of_ne (t w).2 (by simpa using z w true)⟩
      refine hx.2 (subset_interior_normLeOne K ?_)
      rw [Set.mem_preimage, ← hΦu]
      refine ⟨Function.update u w₀ (Real.log (u w₀)), ?_, ?_⟩
      · rw [interior_paramSet]; intro w _; by_cases d : w = w₀
        · subst d; simp only [↓reduceIte, Function.update_self, Set.mem_Iio]
          exact Real.log_neg (n _).1 (n _).2
        · simp only [d, ↓reduceIte, Function.update_of_ne d, Set.mem_Ioo]; exact n w
      · rw [expMapBasis_apply'', Function.update_self, Real.exp_log (n _).1]
        congr 2; ext w; by_cases d : w = w₀ <;> simp [d]
    have hθ : ∀ w : {w : InfinitePlace K // IsComplex w},
        ∃ θ ∈ Set.Icc (0 : ℝ) 1, (normAtAllPlaces x w.1 : ℂ) * Complex.exp (2 * π * θ * I) = x.2 w := λ w ↦ by
      have z : normAtAllPlaces x w.1 = ‖x.2 w‖ := by simp [normAtPlace_apply_of_isComplex w.2]
      by_cases r : x.2 w = 0
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [z, r]⟩
      · let a := Complex.arg (x.2 w)
        have ε := neg_pi_lt_arg (x.2 w); have η := arg_le_pi (x.2 w)
        let θ := if 0 ≤ a then a / (2 * π) else (a + 2 * π) / (2 * π)
        refine ⟨θ, by dsimp only [θ]; split_ifs with h <;> [exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Real.pi_pos])⟩;
          exact ⟨div_nonneg (by linarith [Real.pi_pos]) (by positivity), (div_le_one (by positivity)).mpr (by linarith [Real.pi_pos])⟩], ?_⟩
        rw [z]; dsimp only [θ]; split_ifs
        · rw [show (2 : ℂ) * π * (a / (2 * π) : ℝ) * I = a * I by push_cast; field_simp [Real.pi_ne_zero]]
          exact norm_mul_exp_arg_mul_I _
        · rw [show (2 : ℂ) * π * ((a + 2 * π) / (2 * π) : ℝ) * I = a * I + 2 * π * I by push_cast; field_simp [Real.pi_ne_zero],
            exp_add, exp_two_pi_mul_I, mul_one]
          exact norm_mul_exp_arg_mul_I _
    choose θ hθm hθe using hθ
    let q : Fin (finrank ℚ K - 1) → ℝ := λ j ↦
      match (e ws).symm j with | Sum.inl w => u w.1 | Sum.inr w => θ w
    refine Set.mem_iUnion.mpr ⟨(ws, b, λ w ↦ decide (0 ≤ x.1 w)), q, λ j _ ↦ ?_, ?_⟩
    · dsimp only [q]; cases (e ws).symm j with | inl w => exact t w.1 | inr w => exact hθm w
    · have γ : k ws b q = u := funext λ w ↦ by
        dsimp only [k, q]; by_cases d : w = ws
        · subst d; simp [hb]
        · simp only [dif_neg d, Equiv.symm_apply_apply]
      ext w
      · change (if decide (0 ≤ x.1 w) then (1 : ℝ) else -1) * Φ (k ws b q) w.1 = x.1 w
        rw [γ, hΦu, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.2]
        by_cases r : 0 ≤ x.1 w
        · simp [r, abs_of_nonneg r]
        · push Not at r; simp [not_le.mpr r, abs_of_neg r]
      · change (Φ (k ws b q) w.1 : ℂ) * Complex.exp (2 * π * q (e ws (Sum.inr w)) * I) = x.2 w
        rw [γ, hΦu]; simpa [q] using hθe w
lemma v8 (K : Type) [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰)
    (L : Submodule ℤ (euclidean.mixedSpace K))
    (v : (L : Set (euclidean.mixedSpace K)) = (toMixed K) ⁻¹' (idealLattice K (FractionalIdeal.mk0 K J)))
    [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ L)
    {s t : ℝ} (j : 0 < t) (u : t ^ finrank ℚ K = s) :
    Nat.card {z : ι → ℤ | (λ i ↦ (z i : ℝ)) ∈
        t • ((b.ofZLatticeBasis ℝ).equivFun '' ((toMixed K) ⁻¹' normLeOne K))} =
      Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s} := by
  let U := (b.ofZLatticeBasis ℝ).equivFun '' ((toMixed K) ⁻¹' normLeOne K)
  have k : 0 < s := u ▸ pow_pos j _
  have e : ∀ z : ι → ℤ, (λ i ↦ (z i : ℝ)) ∈ t • U ↔
      ∃ x ∈ ((toMixed K) ⁻¹' {y ∈ fundamentalCone K | mixedEmbedding.norm y ≤ s}) ∩ (L : Set (euclidean.mixedSpace K)),
        (b.ofZLatticeBasis ℝ).equivFun x = λ i ↦ (z i : ℝ) := λ z ↦
    ⟨λ ⟨_, ⟨x, hx, rfl⟩, htu⟩ ↦ ⟨t • x, ⟨by
      rw [Set.mem_preimage, map_smul]
      exact ⟨(smul_mem_iff_mem j.ne').mpr hx.1, by
        rw [mixedEmbedding.norm_smul, abs_of_pos j, u]; exact mul_le_of_le_one_right k.le hx.2⟩, by
      have g : t • x ∈ Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ)) := by
        rw [Module.Basis.mem_span_iff_repr_mem]
        exact λ i ↦ ⟨z i, by change (z i : ℝ) = (b.ofZLatticeBasis ℝ).equivFun (t • x) i; rw [map_smul]; exact (congrFun htu i).symm⟩
      rwa [b.ofZLatticeBasis_span ℝ] at g
      ⟩, by rw [map_smul]; exact htu⟩,
     λ ⟨x, ⟨hx1, _⟩, d⟩ ↦ ⟨t⁻¹ • (b.ofZLatticeBasis ℝ).equivFun x, ⟨t⁻¹ • x, by
      rw [Set.mem_preimage, map_smul]
      refine ⟨(smul_mem_iff_mem (inv_pos.mpr j).ne').mpr hx1.1, ?_⟩
      change mixedEmbedding.norm (t⁻¹ • (toMixed K) x) ≤ 1
      rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr j), inv_pow, u]
      exact (inv_mul_le_iff₀ k).mpr (by linarith [hx1.2]), map_smul _ _ _⟩,
      by change t • (t⁻¹ • _) = _; rw [smul_inv_smul₀ j.ne', d]⟩⟩
  have l : Nat.card {z : ι → ℤ | (λ i ↦ (z i : ℝ)) ∈ t • U} =
      Nat.card ↑(((toMixed K) ⁻¹' {y ∈ fundamentalCone K | mixedEmbedding.norm y ≤ s}) ∩ (L : Set (euclidean.mixedSpace K))) :=
    Nat.card_congr <| Equiv.ofBijective
      (λ z ↦ ⟨(b.ofZLatticeBasis ℝ).equivFun.symm (λ i ↦ (z.1 i : ℝ)), by
        obtain ⟨x, hx, d⟩ := (e z.1).mp z.2; rwa [← d, LinearEquiv.symm_apply_apply]⟩)
      ⟨λ z₁ z₂ h ↦ Subtype.ext <| funext λ i ↦ Int.cast_injective (α := ℝ) <| by
        have h' := congrFun (congrArg (b.ofZLatticeBasis ℝ).equivFun (congrArg Subtype.val h)) i
        simp only [LinearEquiv.apply_symm_apply] at h'; exact h',
       λ ⟨x, hx⟩ ↦ by
        have q : x ∈ Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ)) := (b.ofZLatticeBasis_span ℝ).symm ▸ hx.2
        rw [Module.Basis.mem_span_iff_repr_mem] at q
        choose z r using q
        have r' : (b.ofZLatticeBasis ℝ).equivFun x = λ i ↦ (z i : ℝ) := funext λ i ↦ (r i).symm
        exact ⟨⟨z, (e z).mpr ⟨x, hx, r'⟩⟩, Subtype.ext (by dsimp only; rw [← r', LinearEquiv.symm_apply_apply])⟩⟩
  rw [l, v]
  refine Nat.card_congr <| (((toMixed K).toEquiv.image _).trans (Equiv.subtypeEquivProp ?_)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ (mixedEmbedding.norm · ≤ s)).symm
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    mem_idealSet, SetLike.mem_coe, mem_idealLattice, FractionalIdeal.coe_mk0]
  constructor
  · rintro ⟨_, ⟨⟨e, m⟩, _, ⟨a, n, rfl⟩, hya⟩, rfl⟩; exact ⟨⟨e, a, n, hya⟩, m⟩
  · rintro ⟨⟨e, ⟨a, n, rfl⟩⟩, m⟩; exact ⟨(toMixed K).symm (mixedEmbedding K a), ⟨⟨e, m⟩, ⟨(a : K), by simp [n], rfl⟩⟩, rfl⟩
lemma w0 (K : Type) [Field K] [NumberField K] (C : ClassGroup (𝓞 K)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, 1 ≤ X →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X ∧ ClassGroup.mk0 I = C} : ℝ) -
        (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
          (torsionOrder K * Real.sqrt |discr K|) * X| ≤ M * X ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  let L := ZLattice.comap ℝ (idealLattice K (FractionalIdeal.mk0 K J)) (toMixed K).toLinearMap
  let b := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  have j : Fintype.card ι = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, euclidean.finrank]
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (j ▸ finrank_pos)
  let T : mixedSpace K →L[ℝ] (ι → ℝ) :=
    (b.ofZLatticeBasis ℝ).equivFunL.toContinuousLinearMap.comp (toMixed K).symm.toContinuousLinearMap
  let eH := (toMixed K).symm.toHomeomorph.trans (b.ofZLatticeBasis ℝ).equivFunL.toHomeomorph
  let U := (b.ofZLatticeBasis ℝ).equivFun '' ((toMixed K) ⁻¹' normLeOne K)
  have v : U = T '' normLeOne K := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨toMixed K x, hx, by simp [T]; rfl⟩
    · rintro ⟨z, σ, rfl⟩; exact ⟨(toMixed K).symm z, by simpa using σ, rfl⟩
  have q : frontier U = T '' frontier (normLeOne K) := by
    have : U = eH '' normLeOne K := v; rw [this, ← Homeomorph.image_frontier]; rfl
  obtain ⟨α, _, g, τ, φ⟩ := w5 K
  have r : ∀ a, ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      volume (o7 ((T ∘ g a) '' t2 _) ε) ≤ ENNReal.ofReal (Ca * ε) := λ a ↦ by
    obtain ⟨La, ψ⟩ := w3 (τ a) (isCompact_univ_pi λ _ ↦ isCompact_Icc) (convex_pi λ _ _ ↦ convex_Icc _ _)
    exact v9 ((Nat.sub_add_cancel finrank_pos).trans j.symm) (T.lipschitz.comp_lipschitzOnWith ψ)
  choose Ca e ω using r
  let Cs := ∑ a : α, Ca a
  have β : 0 ≤ Cs := sum_nonneg λ a _ ↦ e a
  have γ : ∀ ε, 0 < ε → ε ≤ 1 → volume (o7 (frontier U) ε) ≤ ENNReal.ofReal (Cs * ε) := λ ε hε hε1 ↦ by
    have l : frontier U ⊆ ⋃ a, (T ∘ g a) '' t2 _ := by
      rw [q]; rintro _ ⟨z, σ, rfl⟩; obtain ⟨a, x, hx, rfl⟩ := Set.mem_iUnion.mp (φ σ)
      exact Set.mem_iUnion.mpr ⟨a, x, hx, rfl⟩
    calc volume (o7 (frontier U) ε)
        ≤ ∑ a, volume (o7 ((T ∘ g a) '' t2 _) ε) :=
          (measure_mono λ y hy ↦ by obtain ⟨x, hx, h⟩ := hy; obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (l hx); exact Set.mem_iUnion.mpr ⟨a, x, ha, h⟩).trans
            (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ a, ENNReal.ofReal (Ca a * ε) := sum_le_sum λ a _ ↦ ω a ε hε hε1
      _ = ENNReal.ofReal (Cs * ε) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (λ a _ ↦ mul_nonneg (e a) hε.le), ← sum_mul]
  have k : 0 < (absNorm (J : Ideal (𝓞 K)) : ℝ) := Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J)
  have δ : (1 : ℝ) ≤ absNorm (J : Ideal (𝓞 K)) := by exact_mod_cast absNorm_pos_of_nonZeroDivisors J
  have u : 0 < (torsionOrder K : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos K)
  let n := finrank ℚ K
  have m : (0 : ℝ) < n := Nat.cast_pos.mpr finrank_pos
  refine ⟨Cs / torsionOrder K * (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (1 - (n : ℝ)⁻¹), by positivity, λ X hX ↦ ?_⟩
  let s := X * absNorm (J : Ideal (𝓞 K))
  have η : 1 ≤ s := one_le_mul_of_one_le_of_one_le hX δ
  let t := s ^ (n : ℝ)⁻¹
  have c : 1 ≤ t := Real.one_le_rpow η (by positivity)
  have θ : 0 < t := lt_of_lt_of_le zero_lt_one c
  have f : t ^ Fintype.card ι = s := by
    rw [j, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ m.ne', Real.rpow_one]
  have p : t ^ (Fintype.card ι - 1) = s ^ (1 - (n : ℝ)⁻¹) := by
    rw [j, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1
    rw [Nat.cast_sub finrank_pos, Nat.cast_one]
    change (n : ℝ)⁻¹ * ((n : ℝ) - 1) = 1 - (n : ℝ)⁻¹; field_simp [m.ne']
  have μ : (Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X ∧ ClassGroup.mk0 I = C} : ℝ) =
      (Nat.card {z : ι → ℤ | (λ i ↦ (z i : ℝ)) ∈ t • U} : ℝ) / torsionOrder K := by
    have h1 : Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X ∧ ClassGroup.mk0 I = C} =
        Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal (I : Ideal (𝓞 K)) ∧
          (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s} := by
      dsimp only [s]; simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
      refine Nat.card_congr <| ((Equiv.dvd J).subtypeEquiv λ I ↦ ?_).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (λ I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _)
      rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
      simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
        inv_mul_eq_one, Nat.cast_mul, mul_comm X, eq_comm, and_comm, and_congr_left_iff]
      exact λ _ ↦ (mul_le_mul_iff_of_pos_left k).symm
    rw [h1, v8 K J L (ZLattice.coe_comap ℝ _ _) b θ (j ▸ f),
      (card_isPrincipal_dvd_norm_le K J s).symm.trans (mul_comm _ _), Nat.cast_mul, mul_div_cancel_left₀ _ u.ne']
  have ρ : volume.real U * absNorm (J : Ideal (𝓞 K)) / torsionOrder K =
      (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
        (torsionOrder K * Real.sqrt |discr K|) := by
    rw [measureReal_def,
      ZLattice.volume_image_eq_volume_div_covolume' L b ((toMixed K).continuous.measurable (measurableSet_normLeOne K)).nullMeasurableSet,
      ENNReal.toReal_div, ENNReal.toReal_ofReal (ZLattice.covolume_pos L volume).le,
      (volumePreserving_toMixed K).measure_preimage (measurableSet_normLeOne K).nullMeasurableSet,
      volume_normLeOne, ZLattice.covolume_comap _ _ _ (volumePreserving_toMixed K),
      covolume_idealLattice, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.coe_toReal, NNReal.coe_real_pi,
      ENNReal.toReal_ofReal (regulator_pos K).le, FractionalIdeal.coe_mk0,
      FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hd : Real.sqrt |(discr K : ℝ)| ≠ 0 :=
      (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
    field_simp [k.ne', u.ne', hd]
    rw [mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * (2 * π) = π by ring, mul_comm]
  have d := w6 (v.symm ▸ T.lipschitz.isBounded_image (isBounded_normLeOne K)) β γ c
  rw [f, p] at d
  have hm : (Nat.card {z : ι → ℤ | (λ i ↦ (z i : ℝ)) ∈ t • U} : ℝ) / torsionOrder K -
      (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
        (torsionOrder K * Real.sqrt |discr K|) * X =
      ((Nat.card {z : ι → ℤ | (λ i ↦ (z i : ℝ)) ∈ t • U} : ℝ) - s * volume.real U) / torsionOrder K := by
    rw [← ρ]; dsimp only [s]; field_simp [u.ne']
  rw [μ, hm, abs_div, abs_of_pos u]
  calc _ ≤ Cs * s ^ (1 - (n : ℝ)⁻¹) / torsionOrder K := div_le_div_of_nonneg_right d u.le
    _ = _ := by dsimp only [s]; rw [Real.mul_rpow (by linarith) k.le]; ring
lemma w1 (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 1 ≤ t →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} : ℝ) -
        dedekindZeta_residue K * t| ≤ M * t ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  choose MC h u using w0 K
  refine ⟨∑ C : ClassGroup (𝓞 K), MC C, sum_nonneg λ C _ ↦ h C, λ t d ↦ ?_⟩
  have v : 0 ≤ t := by linarith
  have j : (Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} : ℝ) =
      ∑ C : ClassGroup (𝓞 K), (Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t ∧ ClassGroup.mk0 I = C} : ℝ) := by
    have : Fintype {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} := by
      simp_rw [← Nat.le_floor_iff v]; exact @Fintype.ofFinite _ (finite_setOfPred_absNorm_le₀ ⌊t⌋₊)
    let e := λ C : ClassGroup (𝓞 K) ↦ Equiv.subtypeSubtypeEquivSubtypeInter
      (λ I : (Ideal (𝓞 K))⁰ ↦ (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t) (λ I ↦ ClassGroup.mk0 I = C)
    simp_rw [← Nat.card_congr (e _), cf, Fintype.subtype_card]
    rw [Fintype.card, card_eq_sum_card_fiberwise (f := λ I ↦ ClassGroup.mk0 I.1)
      (t := Finset.univ) (λ _ _ ↦ mem_univ _), Nat.cast_sum]
  have b : dedekindZeta_residue K * t = ∑ _C : ClassGroup (𝓞 K),
      (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
        (torsionOrder K * Real.sqrt |discr K|) * t := by
    rw [sum_const, card_univ, nsmul_eq_mul, dedekindZeta_residue_def, ← classNumber]; ring
  rw [j, b, ← sum_sub_distrib, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum λ C _ ↦ u C t d)
lemma v5 {E : ℝ → ℝ} {M σ : ℝ} (b : 0 ≤ M) (j : Measurable E)
    (h : ∀ t : ℝ, 1 ≤ t → |E t| ≤ M * t ^ σ) :
    (∀ s : ℂ, σ < s.re → IntegrableOn (λ t : ℝ ↦ (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1)) ∧
    DifferentiableOn ℂ (λ s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) {s : ℂ | σ < s.re} := by
  have d : ∀ z : ℂ, AEStronglyMeasurable (λ t : ℝ ↦ (t : ℂ) ^ z) (volume.restrict (Set.Ioi 1)) := λ z ↦
    ContinuousOn.aestronglyMeasurable (λ t v ↦
      (continuousAt_ofReal_cpow_const _ _ (Or.inr (zero_lt_one.trans v).ne')).continuousWithinAt) measurableSet_Ioi
  have e : ∀ s : ℂ, σ < s.re → IntegrableOn (λ t : ℝ ↦ (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := λ s g ↦
    ((integrableOn_Ioi_rpow_of_lt (a := σ - s.re - 1) (by linarith) zero_lt_one).const_mul M).mono'
      ((cR.measurable.comp j).aestronglyMeasurable.mul (d _)) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t v
      have u : 0 < t := zero_lt_one.trans v
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos u]
      simp only [neg_re, add_re, one_re]
      calc |E t| * t ^ (-(s.re + 1)) ≤ M * t ^ σ * t ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right (h t v.le) (Real.rpow_nonneg u.le _)
        _ = M * t ^ (σ - s.re - 1) := by rw [mul_assoc, ← Real.rpow_add u]; ring_nf
  refine ⟨e, λ s₀ q ↦ ?_⟩
  change σ < s₀.re at q
  let δ := (s₀.re - σ) / 2; let σ₀ := s₀.re - δ; let α := (σ₀ - σ) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hα : 0 < α := by dsimp only [α, σ₀, δ]; linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 1))
    (F := λ s t ↦ (E t : ℂ) * (t : ℂ) ^ (-(s + 1)))
    (F' := λ s t ↦ -(E t : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)))
    (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall λ _ ↦ (cR.measurable.comp j).aestronglyMeasurable.mul (d _))
    (e s₀ q)
    (((cR.measurable.comp j).neg.mul
      (cR.measurable.comp Real.measurable_log)).aestronglyMeasurable.mul (d _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t v s g
      have u : 0 < t := zero_lt_one.trans v
      have l : σ₀ ≤ s.re := by
        have := (abs_re_le_norm (s - s₀)).trans (by rwa [← dist_eq_norm] : ‖s - s₀‖ < δ).le
        rw [sub_re, abs_le] at this; linarith
      have r : Real.log t ≤ t ^ α / α := (le_div_iff₀ hα).mpr <| by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos u α)
        rw [Real.log_rpow u] at this; linarith
      have k := Real.log_nonneg v.le
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        rn k, norm_cpow_eq_rpow_re_of_pos u]
      simp only [neg_re, add_re, one_re]
      calc |E t| * Real.log t * t ^ (-(s.re + 1))
          ≤ M * t ^ σ * (t ^ α / α) * t ^ (-(σ₀ + 1)) :=
            mul_le_mul (mul_le_mul (h t v.le) r k (by positivity))
              (Real.rpow_le_rpow_of_exponent_le v.le (by linarith)) (Real.rpow_nonneg u.le _) (by positivity)
        _ = (M / α) * (t ^ σ * t ^ α * t ^ (-(σ₀ + 1))) := by ring
        _ = (M / α) * t ^ (-(1 + α)) := by rw [← Real.rpow_add u, ← Real.rpow_add u]; congr 2; dsimp only [α]; ring)
    ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (M / α))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t v s _
      have u : 0 < t := zero_lt_one.trans v
      have y : HasDerivAt (λ z : ℂ ↦ -(z + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      have m := (HasDerivAt.const_cpow y (Or.inl (ofReal_ne_zero.mpr u.ne'))).const_mul (E t : ℂ)
      have n : (E t : ℂ) * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) =
          -(E t : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        rw [← ofReal_log u.le]; ring
      rwa [n] at m)).2.differentiableAt.differentiableWithinAt
lemma w2 (K : Type) [Field K] [NumberField K] :
    ∃ σ : ℝ, σ < 1 ∧ ∃ f g : ℂ → ℂ,
      DifferentiableOn ℂ f ({s | σ < s.re} \ {1}) ∧ DifferentiableOn ℂ g {s | σ < s.re} ∧
      (∀ s, 1 < s.re → f s = dedekindZeta K s) ∧ (∀ s, s ≠ 1 → g s = (s - 1) * f s) ∧
      g 1 = (dedekindZeta_residue K : ℂ) := by
  obtain ⟨M, θ, x⟩ := w1 K
  let σ : ℝ := 1 - (finrank ℚ K : ℝ)⁻¹
  have hσ : σ < 1 := sub_lt_self 1 (inv_pos.mpr (Nat.cast_pos.mpr finrank_pos))
  let c := dedekindZeta_residue K
  let a : ℕ → ℝ := λ k ↦ Nat.card {I : Ideal (𝓞 K) // absNorm I = k}
  let E : ℝ → ℝ := λ t ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, a k) - c * t
  have b : ∀ t : ℝ, 1 ≤ t → |E t| ≤ M * t ^ σ := λ t γ ↦ by
    dsimp only [E, c, σ]; rw [u5 K (by linarith)]; exact x t γ
  have u : Measurable E := by
    have δ : Measurable (λ t : ℝ ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, a k) :=
      Monotone.measurable λ _ _ h ↦ sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (Nat.floor_mono h)) λ _ _ _ ↦ cn _
    exact δ.sub (measurable_const.mul measurable_id)
  obtain ⟨α, β⟩ := v5 θ u b
  let I : ℂ → ℂ := λ s ↦ ∫ t in Set.Ioi (1 : ℝ), (E t : ℂ) * (t : ℂ) ^ (-(s + 1))
  let h : ℂ → ℂ := λ s ↦ (c : ℂ) + s * I s
  let f : ℂ → ℂ := λ s ↦ h s + (c : ℂ) / (s - 1)
  let g : ℂ → ℂ := λ s ↦ (s - 1) * h s + (c : ℂ)
  have v : DifferentiableOn ℂ h {s | σ < s.re} := (differentiableOn_const _).add (differentiableOn_id.mul β)
  have z : DifferentiableOn ℂ f ({s | σ < s.re} \ {1}) := (v.mono Set.sdiff_subset).add ((differentiableOn_const _).div (differentiableOn_id.sub (differentiableOn_const _)) λ _ j ↦ sub_ne_zero.mpr j.2)
  have y : DifferentiableOn ℂ g {s | σ < s.re} := ((differentiableOn_id.sub (differentiableOn_const _)).mul v).add (differentiableOn_const _)
  refine ⟨σ, hσ, f, g, z, y, ?_, ?_, ?_⟩
  · intro s j
    have ε : (λ m : ℕ ↦ ∑ k ∈ Icc 1 m, a k) =O[atTop] λ m : ℕ ↦ (m : ℝ) ^ (1 : ℝ) :=
      IsBigO.of_bound (M + |c|) <| by
        filter_upwards [eventually_ge_atTop 1] with m ι
        have d : (1 : ℝ) ≤ m := by exact_mod_cast ι
        have δ := b m d
        have μ : (m : ℝ) ^ σ ≤ m := by simpa using Real.rpow_le_rpow_of_exponent_le d hσ.le
        have u : E m = (∑ k ∈ Icc 1 m, a k) - c * m := by dsimp only [E]; rw [Nat.floor_natCast]
        rw [Real.rpow_one, rn (sum_nonneg λ _ _ ↦ cn _),
          rn (by linarith)]
        nlinarith [le_abs_self (E m), mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith : (0 : ℝ) ≤ m)]
    have e := LSeries_eq_mul_integral_of_nonneg a zero_le_one (by simpa using j) ε (λ _ ↦ cn _)
    have l : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (a k : ℂ)) * (t : ℂ) ^ (-(s + 1)) =
        I s + ∫ t in Set.Ioi (1 : ℝ), (c : ℂ) * (t : ℂ) ^ (-s) := by
      rw [← integral_add (α s (hσ.trans j)) ((integrableOn_Ioi_cpow_of_lt (by simpa using j) zero_lt_one).const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi λ t γ ↦ ?_
      have q : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans γ).ne'
      have η : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
        rw [show -(s + 1) = -s - 1 by ring, cpow_sub _ _ q, cpow_one, mul_div_cancel₀ _ q]
      rw [show (∑ k ∈ Icc 1 ⌊t⌋₊, (a k : ℂ)) = (E t : ℂ) + (c : ℂ) * t by dsimp only [E]; push_cast; ring,
        add_mul, mul_assoc, η]
    have r : s - 1 ≠ 0 := sub_ne_zero.mpr λ h ↦ lt_irrefl _ (by rwa [h, one_re] at j)
    have n : ∫ t in Set.Ioi (1 : ℝ), (c : ℂ) * (t : ℂ) ^ (-s) = (c : ℂ) / (s - 1) := by
      rw [integral_const_mul, integral_Ioi_cpow_of_lt (by simpa using j) zero_lt_one,
        ofReal_one, Complex.one_cpow, show -s + 1 = -(s - 1) by ring]
      field_simp [r]
    have p : dedekindZeta K s = LSeries (λ k ↦ (a k : ℂ)) s := by simp [dedekindZeta, a]
    rw [p, e, l, n]; dsimp only [f, h]; rw [mul_add, add_comm (c : ℂ), add_assoc]; congr 1; field_simp [r]; ring

  · intro s j; dsimp only [g, f]; rw [mul_add (s - 1) (h s), mul_div_cancel₀ _ (sub_ne_zero.mpr j)]
  · dsimp only [g]; rw [sub_self, zero_mul, zero_add]
end Z

namespace PM.D

open Complex Filter Asymptotics NumberField IsDedekindDomain Z
open scoped Topology
lemma r6 {a : ℝ} (h : 0 ≤ a) (j : a < 1)
    {z : ℂ} (b : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re +
      (-log (1 - a * z ^ 2)).re := by
  have u : ‖(a : ℂ)‖ < 1 := by simp only [Complex.norm_of_nonneg h, j]
  have v : ‖a * z‖ < 1 := by rwa [norm_mul, b, mul_one]
  have d : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, b, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log u).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log v).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log d) |>.tsum_eq]
  refine tsum_nonneg λ n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, b]
    convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring
lemma n5 (n : ℕ) (j : 1 < n)
    (u : ℝ) (b : 1 < u) (y : ℝ) :
    1 ≤ ‖Z.v0 n u ^ 3 *
      Z.v0 n (u + I * y) ^ 4 *
      Z.v0 n (u + 2 * I * y)‖ := by
  let a := (n : ℝ) ^ (-u)
  let z := (n : ℂ) ^ (-(I * y))
  have d : (n : ℂ) ≠ 0 := by exact_mod_cast (zl j).ne'
  have k : (1 : ℝ) < n := by exact_mod_cast j
  have e : 0 ≤ a := by positivity
  have q : a < 1 := by
    dsimp only [a]
    rw [Real.rpow_neg (cn n), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow k (by linarith))
  have r : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_natCast_cpow_of_pos (zl j)]
    simp [mul_re]
  have l : Z.c4 n u = a := by
    rw [Z.c4, ← ofReal_neg, ofReal_cpow (cn n), ofReal_natCast]
  have g : Z.c4 n (u + I * y) = a * z := by
    rw [Z.c4, neg_add, cpow_add _ _ d]
    exact congrArg (· * z) l
  have c : Z.c4 n (u + 2 * I * y) = a * z ^ 2 := by
    rw [Z.c4, neg_add, cpow_add _ _ d,
      show -(2 * I * (y : ℂ)) = (2 : ℕ) * -(I * y) by ring, cpow_nat_mul]
    exact congrArg (· * z ^ 2) l
  have v (w : ℂ) (hw : ‖w‖ < 1) : ‖(1 - w)⁻¹‖ = Real.exp (-log (1 - w)).re := by
    have m : 1 - w ≠ 0 := by
      intro h
      have : w = 1 := (sub_eq_zero.mp h).symm
      simp [this] at hw
    rw [← norm_exp, exp_neg, exp_log m]
  unfold Z.v0
  rw [l, g, c, norm_mul, norm_mul, norm_pow, norm_pow, v, v, v,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    Real.one_le_exp_iff]
  · exact r6 e q r
  · rwa [norm_mul, norm_pow, r, one_pow, mul_one, Complex.norm_of_nonneg e]
  · rwa [norm_mul, r, mul_one, Complex.norm_of_nonneg e]
  · rwa [Complex.norm_of_nonneg e]
lemma g6 (K : Type*) [Field K] [NumberField K]
    {u : ℝ} (h : 1 < u) (y : ℝ) :
    1 ≤ ‖dedekindZeta K u ^ 3 * dedekindZeta K (u + I * y) ^ 4 *
      dedekindZeta K (u + 2 * I * y)‖ := by
  have j : 1 < (u : ℂ).re := by simpa using h
  have b : 1 < ((u : ℂ) + I * y).re := by simpa [mul_re] using h
  have v : 1 < ((u : ℂ) + 2 * I * y).re := by simpa [mul_re] using h
  have d := ((Z.p9 K j).pow 3).mul
    ((Z.p9 K b).pow 4) |>.mul
    (Z.p9 K v)
  refine ge_of_tendsto' (continuous_norm.continuousAt.tendsto.comp d) λ s ↦ ?_
  simp only [Function.comp_apply, norm_prod]
  exact Finset.one_le_prod λ P _ ↦ n5 _ (Z.v4 K P) u h y
lemma r7 (K : Type*) [Field K] [NumberField K]
    {f : ℂ → ℂ} (j : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) :
    (λ x : ℝ ↦ f (1 + x)) =O[𝓝[>] 0] λ x ↦ (1 : ℂ) / x := by
  have b : Tendsto (λ x : ℝ ↦ 1 + x) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have u : Continuous (λ x : ℝ ↦ 1 + x) := by fun_prop
      simpa using u.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have h := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp b
  have h' : Tendsto (λ x : ℝ ↦ (x : ℂ) * f (1 + x)) (𝓝[>] 0)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    simp only [Function.comp_apply, ofReal_add, ofReal_one, add_sub_cancel_left]
    rw [j _ (by simpa using hx')]
  exact (isBigO_mul_iff_isBigO_div (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.mpr (show 0 < x from hx).ne')).mp
    (by simpa only [mul_comm] using h'.isBigO_one ℂ)
lemma j7 (K : Type*) [Field K] [NumberField K]
    {f : ℂ → ℂ} {σ : ℝ} (hσ : σ < 1) (u : DifferentiableOn ℂ f ({s | σ < s.re} \ {1}))
    (j : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    {s : ℂ} (v : s.re = 1) (b : s ≠ 1) : f s ≠ 0 := by
  have e : IsOpen ({w : ℂ | σ < w.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have g (y : ℝ) (l : y ≠ 0) : 1 + I * (y : ℂ) ≠ 1 := by simp [l]
  have d : s = 1 + I * s.im := by
    conv_lhs => rw [← re_add_im s, v, ofReal_one, mul_comm]
  let y := s.im
  change s = 1 + I * (y : ℂ) at d
  have l : y ≠ 0 := by intro h; simp [h] at d; exact b d
  intro r
  have c : f (1 + I * (y : ℂ)) = 0 := d ▸ r
  have p (t : ℝ) (ht0 : t ≠ 0) : DifferentiableAt ℂ f (1 + I * (t : ℂ)) :=
    u.differentiableAt (e.mem_nhds ⟨by simpa [mul_re] using hσ, g t ht0⟩)
  have H₁ : (λ x : ℝ ↦ f (1 + x + I * (y : ℂ))) =O[𝓝[>] 0] λ x ↦ (x : ℂ) := by
    simp_rw [add_comm (1 : ℂ), add_assoc]
    have m : HasDerivAt f (deriv f (1 + I * (y : ℂ))) (0 + (1 + I * (y : ℂ))) := by
      simpa only [zero_add] using (p y l).hasDerivAt
    simpa only [zero_add, c, sub_zero] using
      (Complex.isBigO_comp_ofReal_nhds
        (m.comp_add_const 0 _).differentiableAt.isBigO_sub) |>.mono nhdsWithin_le_nhds
  have H₂ : (λ x : ℝ ↦ f (1 + x + 2 * I * (y : ℂ))) =O[𝓝[>] 0] λ _ ↦ (1 : ℂ) := by
    have n : 1 + 2 * I * (y : ℂ) ≠ 1 := by simp [l]
    have a := (u.differentiableAt (e.mem_nhds ⟨by simpa [mul_re] using hσ, n⟩)).continuousAt
    have α : Continuous (λ x : ℝ ↦ (1 : ℂ) + x + 2 * I * (y : ℂ)) := by fun_prop
    have z : Tendsto (λ x : ℝ ↦ (1 : ℂ) + x + 2 * I * (y : ℂ))
        (𝓝 0) (𝓝 (1 + 2 * I * (y : ℂ))) := by
      simpa only [ofReal_zero, add_zero] using (α.continuousAt (x := (0 : ℝ))).tendsto
    exact (a.tendsto.comp z).isBigO_one ℂ |>.mono nhdsWithin_le_nhds
  have k (x : ℝ) : ((1 / x) ^ 3 * x ^ 4 * 1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · field_simp [ofReal_ne_zero.mpr h]
  have H := ((r7 K j).pow 3).mul ((H₁.pow 4).mul H₂)
  simp only [← mul_assoc, k] at H
  have H₀ : (λ _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0]
      λ x ↦ f (1 + x) ^ 3 * (f (1 + x + I * (y : ℂ)) ^ 4 *
        f (1 + x + 2 * I * (y : ℂ))) := by
    apply IsBigO.of_bound'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have q : 1 < (1 + x : ℝ) := by linarith
    have β : 1 < (1 + (x : ℂ)).re := by simpa
    have γ : 1 < (1 + (x : ℂ) + I * y).re := by simpa [mul_re]
    have δ : 1 < (1 + (x : ℂ) + 2 * I * y).re := by simpa [mul_re]
    rw [norm_one, j _ β, j _ γ, j _ δ, ← mul_assoc]
    simpa only [ofReal_add, ofReal_one] using g6 K q y
  have H' := (H₀.trans (by simpa only [mul_assoc] using H)).norm_right
  simp only [norm_real] at H'
  exact isLittleO_irrefl (.of_forall (λ _ ↦ one_ne_zero)) <|
    H'.of_norm_right.trans_isLittleO <| isLittleO_id_one.mono nhdsWithin_le_nhds
lemma g2 (K : Type) [Field K] [NumberField K] :
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
      ∀ s, 1 < s.re →
        G s = -deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1) := by
  obtain ⟨σ, hσ, f, g, α, y, j, e, r⟩ := Z.w2 K
  have v (z : ℂ) (u : 1 ≤ z.re) (b : z ≠ 1) : f z ≠ 0 := by
    rcases u.eq_or_lt with h | h
    · exact j7 K hσ α j h.symm b
    · rw [j _ h]
      intro k
      have m : z = (z.re : ℂ) + I * z.im := by
        conv_lhs => rw [← re_add_im z, mul_comm]
      have a := g6 K h z.im
      rw [← m, k, zero_pow (by decide), mul_zero, zero_mul, norm_zero] at a
      norm_num at a
  have q (z : ℂ) (u : 1 ≤ z.re) : g z ≠ 0 := by
    by_cases l : z = 1
    · rw [l, r]
      exact ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
    · rw [e z l]
      exact mul_ne_zero (sub_ne_zero.mpr l) (v z u l)
  refine ⟨λ z ↦ -deriv g z / g z, ?_, ?_⟩
  · have y' : AnalyticOnNhd ℂ g {s | σ < s.re} :=
      y.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
    exact ((y'.deriv.continuousOn.mono λ z u ↦ hσ.trans_le u).neg).div
      (y.continuousOn.mono λ z u ↦ hσ.trans_le u) λ z u ↦ q z u
  · intro z u
    have b : z ≠ 1 := by rintro rfl; norm_num at u
    have d : IsOpen ({w : ℂ | σ < w.re} \ {1}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    have n := α.differentiableAt (d.mem_nhds ⟨hσ.trans u, b⟩)
    have c : (λ s ↦ (s - 1) * f s) =ᶠ[𝓝 z] g := by
      filter_upwards [eventually_ne_nhds b] with w x using (e w x).symm
    have p : deriv g z = f z + (z - 1) * deriv f z := by
      have β := (((hasDerivAt_id z).sub_const 1).mul n.hasDerivAt).congr_of_eventuallyEq c.symm
      simpa only [id_eq, one_mul] using β.deriv
    have t : f =ᶠ[𝓝 z] dedekindZeta K := by
      filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds u] with w x
      exact j w x
    change -deriv g z / g z = _
    rw [p, e _ b, ← j _ u, ← t.deriv_eq]
    field_simp [sub_ne_zero.mpr b, v _ u.le b]
    ring

open Ideal Algebra NumberField ArithmeticFunction
open scoped NumberField ArithmeticFunction.vonMangoldt
def Δ (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}
def a3 (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ := by
  classical
  let p := n.minFac
  let P := Δ p
  let f := P.inertiaDegIn (𝓞 K)
  let g := (P.primesOver (𝓞 K)).ncard
  exact if IsPrimePow n ∧ f ∣ n.factorization p then (g * f : ℕ) * Real.log p else 0
lemma k4 (K : Type) [Field K] [NumberField K] (n : ℕ) :
    0 ≤ a3 K n := by
  dsimp only [a3]
  split_ifs
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast Nat.minFac_pos n))
  · rfl
lemma n6 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    a3 K n ≤ (finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  classical
  dsimp only [a3]
  split_ifs with h
  · have j : n.minFac.Prime := Nat.minFac_prime h.1.ne_one
    let P := Δ n.minFac
    let _ : Fact n.minFac.Prime := ⟨j⟩
    let _ : P.IsMaximal := mP n.minFac
    let _ : P.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : P.IsMaximal)
    have v : 1 ≤ P.ramificationIdxIn (𝓞 K) :=
      Nat.one_le_iff_ne_zero.mpr (Ideal.ramificationIdxIn_ne_zero Gal(K/ℚ))
    have u := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 K) Gal(K/ℚ)
    rw [IsGalois.card_aut_eq_finrank] at u
    have b : (P.primesOver (𝓞 K)).ncard * P.inertiaDegIn (𝓞 K) ≤ finrank ℚ K := by
      rw [← u]
      calc
        _ ≤ _ * P.ramificationIdxIn (𝓞 K) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_le_iff.mp v)
        _ = _ := by ac_rfl
    rw [vonMangoldt_apply, if_pos h.1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b)
      (Real.log_nonneg (by exact_mod_cast Nat.minFac_pos n))
  · exact mul_nonneg (by positivity) vonMangoldt_nonneg
def g3 (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  (Δ p).ramificationIdxIn (𝓞 K) = 1 ∧
    (Δ p).inertiaDegIn (𝓞 K) = 1
lemma o8 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (b : p.Prime) (j : (NumberField.discr K).natAbs < p) :
    a3 K p = by classical
      exact if g3 K p then (finrank ℚ K : ℝ) * Real.log p else 0 := by
  classical
  let P := Δ p
  let _ : Fact p.Prime := ⟨b⟩
  let _ : P.IsMaximal := mP p
  let _ : P.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : P.IsMaximal)
  have k : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro h
    have v : p ∣ (NumberField.discr K).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact (not_le_of_gt j) (ld (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) v)
  have d : IsUnramifiedIn (𝓞 K) P :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp b)).mp k
  obtain ⟨J⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 K)))
  let _ : J.1.IsPrime := J.2.1
  let _ : J.1.LiesOver P := J.2.2
  have e : P.ramificationIdxIn (𝓞 K) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx P J Gal(K/ℚ)]
    exact d.ramificationIdx_eq_one J.2.2
  have u := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank, e, one_mul] at u
  unfold a3 g3
  simp only [b.minFac_eq, b.factorization_self, b.prime.isPrimePow, true_and, Nat.dvd_one]
  change (if P.inertiaDegIn (𝓞 K) = 1 then
    ((P.primesOver (𝓞 K)).ncard * P.inertiaDegIn (𝓞 K) : ℕ) * Real.log p else 0) = _
  rw [show (Δ p).ramificationIdxIn (𝓞 K) = 1 from e, u]
  simp [P]

open Complex Ideal IsDedekindDomain NumberField Z
open scoped NumberField ArithmeticFunction.vonMangoldt
open ArithmeticFunction
def o4 (K : Type) [Field K] [NumberField K]
    (J : HeightOneSpectrum (𝓞 K)) : Nat.Primes := by
  let _ : J.asIdeal.IsPrime := J.isPrime
  let _ : NeZero J.asIdeal := ⟨J.ne_bot⟩
  exact ⟨absNorm (J.asIdeal.under ℤ), Nat.absNorm_under_prime J.asIdeal⟩
def c5 (K : Type) [Field K] [NumberField K] (p : ℕ) : ℕ :=
  (Δ p).inertiaDegIn (𝓞 K)
def f8 (K : Type) [Field K] [NumberField K] (p : ℕ) : ℕ :=
  ((Δ p).primesOver (𝓞 K)).ncard
lemma n0 (p : ℕ) : absNorm (Δ p) = p := by
  simp [Δ, absNorm_span_singleton, Algebra.norm_self]
def l3 (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    {J : HeightOneSpectrum (𝓞 K) // o4 K J = p} ≃
      ((Δ p).primesOver (𝓞 K)) where
  toFun J := ⟨J.1.asIdeal, J.1.isPrime, by
    rw [Ideal.liesOver_iff]
    have h := congrArg Subtype.val J.2
    change absNorm (J.1.asIdeal.under ℤ) = (p : ℕ) at h
    rw [Δ, ← h, Int.ideal_span_absNorm_eq_self]⟩
  invFun J := by
    let _ : J.1.LiesOver (Δ p) := J.2.2
    have j : Δ p ≠ ⊥ := by
      exact λ h ↦ p.prop.ne_zero (Int.natCast_eq_zero.mp
        (span_singleton_eq_bot.mp h))
    refine ⟨⟨J.1, J.2.1, ne_bot_of_liesOver_of_ne_bot j J.1⟩, Subtype.ext ?_⟩
    change absNorm (J.1.under ℤ) = (p : ℕ)
    rw [show J.1.under ℤ = Δ p from (Ideal.over_def J.1 _).symm,
      n0]
  left_inv J := by
    apply Subtype.ext
    exact HeightOneSpectrum.asIdeal_injective rfl
  right_inv J := Subtype.ext rfl
lemma q0 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) (J : {J : HeightOneSpectrum (𝓞 K) // o4 K J = p}) :
    Z.pN K J = (p : ℕ) ^ c5 K p := by
  let P := Δ p
  let _ : Fact (p : ℕ).Prime := ⟨p.prop⟩
  let _ : P.IsMaximal := mP (p : ℕ)
  let _ : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  let _ : J.1.asIdeal.IsPrime := J.1.isPrime
  let _ : J.1.asIdeal.LiesOver P := (l3 K p J).2.2
  simp only [Z.pN, c5]
  rw [inertiaDegIn_eq_inertiaDeg P J.1.asIdeal Gal(K/ℚ)]
  let _ : J.1.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    (l3 K p J).2.2
  exact (Ideal.pow_inertiaDeg (p : ℕ) J.1.asIdeal).symm
lemma n7 (K : Type) [Field K] [NumberField K] {s : ℂ} (j : 1 < s.re) :
    Summable (λ J : HeightOneSpectrum (𝓞 K) ↦ -log (1 - Z.c4 (Z.pN K J) s)) := by
  have h := ((Z.s1 K j).1).comp_injective HeightOneSpectrum.asIdeal_injective
  have h' : Summable λ J : HeightOneSpectrum (𝓞 K) ↦       ‖Z.c4 (Z.pN K J) s‖ :=
    h.congr λ J ↦ (Z.t6 _ (zl (Z.v4 K J)) s).symm
  exact h'.of_norm.clog_one_sub.neg
lemma u6 (K : Type) [Field K] [NumberField K] {s : ℂ} (h : 1 < s.re) :
    exp (∑' J : HeightOneSpectrum (𝓞 K), -log (1 - Z.c4 (Z.pN K J) s)) =
      dedekindZeta K s := by
  have u := (n7 K h).hasSum.cexp
  have v : HasProd (λ J : HeightOneSpectrum (𝓞 K) ↦ Z.pF K J s) _ :=
    u.congr_fun λ J ↦ by
      have j : ‖Z.c4 (Z.pN K J) s‖ < 1 := by
        have b := Z.v4 K J
        rw [Z.t6 _ (zl b)]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast b) (by linarith)
      have d : 1 - Z.c4 (Z.pN K J) s ≠ 0 := by
        intro e
        rw [← sub_eq_zero.mp e, norm_one] at j
        exact (lt_irrefl _) j
      simp [Function.comp_apply, exp_neg, exp_log d, Z.pF, Z.v0]
  exact v.unique (Z.p9 K h)
lemma t3 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {s : ℂ} (j : 1 < s.re) :
    (∑' J : HeightOneSpectrum (𝓞 K), -log (1 - Z.c4 (Z.pN K J) s)) =
      ∑' p : Nat.Primes, (f8 K p : ℂ) *
        (-log (1 - Z.c4 ((p : ℕ) ^ c5 K p) s)) := by
  have h := ((n7 K j).hasSum.tsum_fiberwise (o4 K)).tsum_eq
  rw [← h]
  apply tsum_congr
  intro p
  change (∑' J : {J : HeightOneSpectrum (𝓞 K) // o4 K J = p},
      -log (1 - Z.c4 (Z.pN K J) s)) = _
  simp_rw [q0 K p, tsum_const, nsmul_eq_mul, f8,
    ← Nat.card_coe_set_eq, Nat.card_congr (l3 K p)]
def a1 (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  ((a3 K n / Real.log n : ℝ) : ℂ)
lemma l0 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (n : ℕ) : ‖a1 K n‖ ≤ finrank ℚ K := by
  rcases n with _ | n
  · simp [a1]
  rcases n with _ | n
  · simp [a1]
  have h : 0 < Real.log ((n + 1 + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n + 1 + 1 by omega))
  simp only [a1, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (k4 K _) h.le), div_le_iff₀ h]
  exact (n6 K _).trans
    (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (by positivity))
lemma k5 (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    {j : ℕ} (b : j ≠ 0) :
    a1 K ((p : ℕ) ^ j) = (by
      classical
      exact if c5 K (p : ℕ) ∣ j then (f8 K p : ℂ) * c5 K p / j else 0) := by
  classical
  have v := p.prop.log_ne_zero
  unfold a1 a3
  simp only [Nat.pow_minFac b, p.prop.minFac_eq, Nat.factorization_pow_self p.prop,
    isPrimePow_pow_iff b, p.prop.prime.isPrimePow, true_and, Nat.cast_pow, Real.log_pow,
    c5, f8]
  split_ifs with h
  · simp only [h, if_true]
    have u : Complex.log ((p : ℕ) : ℂ) ≠ 0 := by
      rw [← ofReal_natCast, ← ofReal_log (cn _)]
      exact ofReal_ne_zero.mpr v
    push_cast
    field_simp [u, show (j : ℂ) ≠ 0 by exact_mod_cast b]
  · simp [h]
lemma q1 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) {s : ℂ} (j : 1 < s.re) :
    (f8 K p : ℂ) * (-log (1 - Z.c4 ((p : ℕ) ^ c5 K p) s)) =
      ∑' k : ℕ, a1 K ((p : ℕ) ^ (k + 1)) *
        (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ (-s) := by
  classical
  let f := c5 K p
  let P := Δ p
  let _ : Fact (p : ℕ).Prime := ⟨p.prop⟩
  let _ : P.IsMaximal := mP (p : ℕ)
  let _ : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  have r : 0 < f := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))
  have d : 1 < (p : ℕ) ^ f := one_lt_pow₀ p.prop.one_lt r.ne'
  have v : ‖Z.c4 ((p : ℕ) ^ f) s‖ < 1 := by
    rw [Z.t6 _ (zl d)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast d) (by linarith)
  rw [← (hasSum_taylorSeries_neg_log' v).tsum_eq, ← tsum_mul_left]
  let m : ℕ → ℕ := λ k ↦ (k + 1) * f - 1
  have q (k : ℕ) : m k + 1 = (k + 1) * f := by
    exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) r)
  have e : Function.Injective m := by
    intro a b h
    have c : (a + 1) * f = (b + 1) * f := by rw [← q, h, q]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right r c)
  let W : ℕ → ℂ := λ k ↦ a1 K ((p : ℕ) ^ (k + 1)) *
        (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ (-s)
  have t (k : ℕ) (n : k ∉ Set.range m) : W k = 0 := by
    have z : ¬ f ∣ k + 1 := by
      rintro ⟨l, g⟩
      cases l with
      | zero => simp at g
      | succ l =>
          apply n
          refine ⟨l, ?_⟩
          have x := q l
          rw [mul_comm f] at g
          omega
    simp [W, k5 K p (Nat.succ_ne_zero k), f] at *
    simp [z]
  have hsupp : Function.support W ⊆ Set.range m := by
    intro k n
    by_contra h
    exact n (t k h)
  change _ = ∑' k, W k
  rw [← e.tsum_eq hsupp]
  apply tsum_congr
  intro k
  have α : f ∣ m k + 1 := by rw [q]; exact dvd_mul_left _ _
  have u := k5 K p (Nat.succ_ne_zero (m k))
  change a1 K ((p : ℕ) ^ (m k + 1)) =
      (if f ∣ m k + 1 then (f8 K p : ℂ) * (f : ℂ) / ((m k + 1 : ℕ) : ℂ) else 0) at u
  rw [if_pos α] at u
  have y : (Z.c4 ((p : ℕ) ^ f) s) ^ (k + 1) =
      (((p : ℕ) ^ ((k + 1) * f) : ℕ) : ℂ) ^ (-s) := by
    rw [Z.c4, ← cpow_nat_mul, natCast_cpow_natCast_mul, ← Nat.cast_pow,
      ← pow_mul, mul_comm f (k + 1)]
  change (f8 K p : ℂ) * ((Z.c4 ((p : ℕ) ^ f) s) ^ (k + 1) /
    ((k : ℂ) + 1)) = W (m k)
  dsimp only [W]
  rw [u, y, q]
  push_cast
  field_simp [show (f : ℂ) ≠ 0 by exact_mod_cast r.ne',
    show (k : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k]
lemma d4 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {s : ℂ} (j : 1 < s.re) :
    exp (LSeries (a1 K) s) = dedekindZeta K s := by
  rw [← u6 K j, t3 K j]
  congr 1
  simp_rw [q1 K _ j]
  rw [LSeries_def₀ (by simp [a1])]
  simp only [div_eq_mul_inv, ← cpow_neg]
  symm
  let W := λ n : ℕ ↦ a1 K n * ((n : ℂ) ^ (-s))
  change (∑' (p : Nat.Primes) (k : ℕ), W (p ^ (k + 1))) = ∑' n, W n
  have hsupp : Function.support W ⊆ {n | IsPrimePow n} := by
    intro n u
    contrapose! u
    change ¬ IsPrimePow n at u
    simp [W, a1, a3, u]
  have b : Summable W := by
    have v : LSeriesSummable (a1 K) s :=
      LSeriesSummable_of_bounded_of_one_lt_re (λ n _ ↦ l0 K n) j
    apply v.congr
    intro n
    by_cases h : n = 0
    · subst n
      simp [W, a1]
    · rw [LSeries.term_of_ne_zero h]
      simp [W, div_eq_mul_inv, cpow_neg]
  exact (tsum_eq_tsum_primes_of_support_subset_prime_powers b hsupp).symm
lemma o9 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {s : ℂ} (h : 1 < s.re) :
    LSeries (λ n ↦ (a3 K n : ℂ)) s =
      -deriv (dedekindZeta K) s / dedekindZeta K s := by
  have j : LSeries.abscissaOfAbsConv (a1 K) < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := 0) (by
      refine ⟨(finrank ℚ K : ℝ), ?_⟩
      intro n e
      simpa using l0 K n)).trans_lt (by simpa using (show (1 : EReal) < s.re by exact_mod_cast h))
  have b := (LSeries_hasDerivAt j).cexp
  have v : (λ z ↦ exp (LSeries (a1 K) z)) =ᶠ[nhds s] dedekindZeta K := by
    filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds h] with z k using
      d4 K k
  rw [(b.congr_of_eventuallyEq v.symm).deriv, d4 K h]
  have u : dedekindZeta K s ≠ 0 :=
    d4 K h ▸ exp_ne_zero _
  rw [mul_neg, neg_neg, mul_div_cancel_left₀ _ u]
  refine LSeries_congr (λ {n} e ↦ ?_) _
  by_cases q : n = 1
  · subst n
    simp [a3]
  have d : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  change (a3 K n : ℂ) =
    Complex.log (n : ℂ) * ((a3 K n / Real.log n : ℝ) : ℂ)
  rw [← ofReal_natCast n, ← ofReal_log (cn n), ← ofReal_mul]
  congr 1
  field_simp [d]

end PM.D

namespace PM

open Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
lemma i3 (K : Type) [Field K] [NumberField K]
    (Q : ℕ → Prop) (A : ℕ → ℝ) (d : ℝ) (j : 0 < d)
    (b : ∀ n, 0 ≤ A n) (hΛ : ∀ n, A n ≤ d * ArithmeticFunction.vonMangoldt n)
    (B : ℕ) (u : ∀ p, p.Prime → B < p →
      A p = by classical exact if Q p then d * Real.log p else 0)
    (h : ∀ s : ℂ, 1 < s.re →
      LSeries (λ n ↦ (A n : ℂ)) s =
        -deriv (NumberField.dedekindZeta K) s / NumberField.dedekindZeta K s) :
    Γ Q (1 / d) := by
  classical
  obtain ⟨G, v, v'⟩ := D.g2 K
  have k (n : ℕ) :
      ∑ i ∈ rg n, A i ≤ (d * (Real.log 4 + 4)) * n := by
    calc
      _ ≤ ∑ i ∈ rg n, d * ArithmeticFunction.vonMangoldt i := Finset.sum_le_sum λ i _ ↦ hΛ i
      _ = d * ∑ i ∈ rg n, ArithmeticFunction.vonMangoldt i := by rw [Finset.mul_sum]
      _ ≤ d * ((Real.log 4 + 4) * n) :=
        mul_le_mul_of_nonneg_left (Chebyshev.sum_range_vonMangoldt_le n) j.le
      _ = _ := by ring
  have v'' : Set.EqOn G (λ s ↦       LSeries (λ n ↦ (A n : ℂ)) s - (1 : ℂ) / (s - 1)) {s | 1 < s.re} :=
    λ s e ↦ by
      change G s = LSeries (λ n ↦ (A n : ℂ)) s - 1 / (s - 1)
      rw [v' s e, h s e]
  exact j6 Q A d j b hΛ B u
    (WI.p2 k v v'' b)

open NumberField
lemma e4
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (Q : ℕ → Prop)
    (B : ℕ) (h : ∀ p, p.Prime → B < p → (Q p ↔ D.g3 K p)) :
    Γ Q (1 / (finrank ℚ K : ℝ)) := by
  classical
  apply i3 K Q (D.a3 K)
    (finrank ℚ K) (by exact_mod_cast finrank_pos)
    (D.k4 K) (D.n6 K)
    (max B (NumberField.discr K).natAbs)
  · intro p j b
    have u : B < p := (le_max_left _ _).trans_lt b
    have v : (NumberField.discr K).natAbs < p := (le_max_right _ _).trans_lt b
    rw [D.o8 K j v, h p j u]
  · exact λ _ d ↦ D.o9 K d

end PM

namespace PM.D

open Ideal IsDedekindDomain Polynomial Algebra NumberField
open scoped NumberField

set_option maxHeartbeats 2400000 in
lemma f9
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (f : ℤ[X]) (j : f.Monic) [IsSplittingField ℚ K (f.map (iR ℚ))]
    {p : ℕ} (u : p.Prime)
    (d : IsUnramifiedIn (𝓞 K) (Δ p))
    (b : (f.map (iR (ZMod p))).Separable) :
    g3 K p ↔ (f.map (iR (ZMod p))).Splits := by
  classical
  let P := Δ p
  let _ : Fact p.Prime := ⟨u⟩
  let _ : P.IsMaximal := mP p
  let _ : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  obtain ⟨Jsub⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 K)))
  let J := Jsub.1
  let _ : J.IsPrime := Jsub.2.1
  let _ : J.LiesOver P := Jsub.2.2
  have hP : P ≠ ⊥ := by
    intro h
    exact u.ne_zero (Int.natCast_eq_zero.mp (span_singleton_eq_bot.mp h))
  have hJ : J ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot hP J
  let _ : J.IsMaximal := (inferInstance : J.IsPrime).isMaximal hJ
  let _ : Field ((𝓞 K) ⧸ J) := Ideal.Quotient.field J
  let _ : Finite ((𝓞 K) ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  let OQ := (𝓞 K) ⧸ J
  have l : J.under ℤ = P := (Ideal.over_def J P).symm
  let e : ℤ ⧸ P ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  let ϕ : ZMod p →+* OQ := (Ideal.quotientMap J (algebraMap ℤ (𝓞 K)) l.ge).comp e.symm
  let _ : CharP OQ p := CharP.of_ringHom_of_ne_zero ϕ p u.ne_zero
  have a : Nat.card (ℤ ⧸ J.under ℤ) = p := by
    rw [l, Nat.card_congr e.toEquiv, cf, ZMod.card]
  have he : P.ramificationIdxIn (𝓞 K) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx P J Gal(K/ℚ)]
    exact d.ramificationIdx_eq_one (inferInstance : J.LiesOver P)
  have n : Nat.card OQ = p ^ P.inertiaDegIn (𝓞 K) := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg P J Gal(K/ℚ)]
    change Nat.card ((𝓞 K) ⧸ J) = p ^ J.inertiaDeg ℤ
    let _ : J.LiesOver (Ideal.span {(p : ℤ)}) := Jsub.2.2
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using (Ideal.pow_inertiaDeg p J).symm
  let k := f.map (iR (𝓞 K))
  let fp := f.map (iR (ZMod p))
  let m : 𝓞 K →+* K := algebraMap (𝓞 K) K
  let π : 𝓞 K →+* OQ := Ideal.Quotient.mk J
  have r : k.map π = fp.map ϕ := by
    simp only [k, fp, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  let fQ := f.map (iR ℚ)
  have c : k.map m = fQ.map (algebraMap ℚ K) := by
    simp only [k, fQ, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have q : k.Splits := by
    apply Polynomial.Splits.of_splits_map_of_injective (i := m)
      (FaithfulSMul.algebraMap_injective (𝓞 K) K) (c.symm ▸ IsSplittingField.splits K fQ)
    intro z hz
    have μ := (Polynomial.mem_roots ((j.map _).map _).ne_zero).mp hz
    have h1 : aeval z f = 0 := by
      change (k.map m).eval z = 0 at μ
      have ρ : m.comp (iR (𝓞 K)) = algebraMap ℤ K := Subsingleton.elim _ _
      simpa only [k, Polynomial.map_map, ρ, Polynomial.eval_map_algebraMap] using μ
    refine ⟨⟨z, ⟨f, j, h1⟩⟩, rfl⟩
  have γ : (k.map π).Separable := r.symm ▸ b.map
  have δ : k.map π = ((k.roots.map π).map λ x ↦ (X : OQ[X]) - C x).prod := by
    have h := congrArg (Polynomial.map π) (q.eq_prod_roots_of_monic (j.map _))
    simpa only [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_apply, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C] using h
  have α : (k.map π).roots = k.roots.map π := by
    rw [δ, roots_multiset_prod_X_sub_C]
  have t : (k.roots.map π).Nodup := α ▸ Polynomial.nodup_roots γ
  have g : ∀ x ∈ k.roots, ∀ y ∈ k.roots, π x = π y → x = y :=
    (Multiset.nodup_map_iff_inj_on (Multiset.Nodup.of_map π t)).mp t
  constructor
  · rintro ⟨_, hf⟩
    have ε : Nat.card OQ = p := by
      rw [n, hf, pow_one]
    let _ := Fintype.ofFinite OQ
    have η : Function.Surjective ϕ := by
      by_contra! h
      have τ := Fintype.card_lt_of_injective_not_surjective ϕ ϕ.injective h
      rw [ZMod.card, ← cf, ε] at τ
      exact (lt_irrefl p) τ
    apply Polynomial.Splits.of_splits_map ϕ (r ▸ q.map π)
    exact λ z _ ↦ η z
  · intro h4
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) J
    let σO := MulSemiringAction.toAlgHom ℤ (𝓞 K) σ
    have hσ' (x : 𝓞 K) : π (σO x) = (π x) ^ p := by
      simpa only [← map_pow, a] using (AlgHom.IsArithFrobAt.mk_apply hσ x)
    have θ (x : 𝓞 K) (hx : x ∈ k.roots) : σO x = x := by
      have hx' := (Polynomial.mem_roots (j.map _).ne_zero).mp hx
      have hσmap : k.map σO.toRingHom = k := by
        simp only [k, Polynomial.map_map]
        congr 1
        exact Subsingleton.elim _ _
      have φ : (k.map σO.toRingHom).IsRoot (σO x) := hx'.map
      rw [hσmap] at φ
      have ι : σO x ∈ k.roots :=
        (Polynomial.mem_roots (j.map _).ne_zero).mpr φ
      have hπ : (fp.map ϕ).IsRoot (π x) := r ▸ hx'.map
      obtain ⟨v, hv⟩ := h4.mem_range_of_isRoot (j.map _).ne_zero hπ
      have h2 : v ^ p = v := by
        simpa only [ZMod.card] using FiniteField.pow_card v
      apply g _ ι _ hx
      rw [hσ', ← hv, ← map_pow, h2]
    have hσ1 : σ = 1 := by
      apply AlgEquiv.ext
      intro zz
      suffices hh : σ.toAlgHom = (1 : Gal(K/ℚ)).toAlgHom from DFunLike.congr_fun hh zz
      refine AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K fQ) ?_
      intro z hz
      have h3 : (k.map m).IsRoot z := by
        rw [c]
        exact (mem_roots ((j.map _).map _).ne_zero).mp (by simpa [rootSet_def, aroots] using hz)
      have ψ : z ∈ (k.map m).roots := (mem_roots ((j.map _).map _).ne_zero).mpr h3
      rw [q.roots_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)] at ψ
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ψ
      change σ (m x) = m x
      change m (σO x) = m x
      exact congrArg m (θ x hx)
    have ω (x : OQ) : x ^ p = x := by
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
      simpa only [σO, hσ1, MulSemiringAction.toAlgHom_apply, one_smul] using (hσ' v).symm
    have h0 : (⊥ : Subfield OQ) = ⊤ :=
      top_unique λ x _ ↦ (Subfield.mem_bot_iff_pow_eq_self OQ p).mpr (ω x)
    have β : Nat.card OQ = p := by
      rw [← Nat.card_congr (Subfield.topEquiv (K := OQ)).toEquiv, ← h0, Subfield.card_bot OQ p]
    change P.ramificationIdxIn (𝓞 K) = 1 ∧ P.inertiaDegIn (𝓞 K) = 1
    refine ⟨he, ?_⟩
    apply (Nat.pow_right_inj u.one_lt).mp
    rw [pow_one, ← n, β]
lemma i4 (f : ℤ[X]) (b : f.Monic)
    (j : (f.map (iR ℚ)).Separable) (p : ℕ) [Fact p.Prime]
    (d : (f.resultant f.derivative).natAbs < p) :
    (f.map (iR (ZMod p))).Separable := by
  by_cases r : f.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero b r]
    simp
  have e : f.resultant f.derivative ≠ 0 := by
    intro h
    have k : (f.map (iR ℚ)).resultant
        (f.map (iR ℚ)).derivative = 0 := by
      rw [Polynomial.derivative_map, natDegree_map_eq_of_injective Int.cast_injective,
        natDegree_map_eq_of_injective Int.cast_injective, resultant_map_map, h, map_zero]
    exact (resultant_eq_zero_iff.mp k).2 j
  have e' : (↑(f.resultant f.derivative) : ZMod p) ≠ 0 := by
    intro h
    have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have l : p ∣ (f.resultant f.derivative).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr y
    exact (not_le_of_gt d) (ld (Int.natAbs_pos.mpr e) l)
  obtain ⟨u, v, _, _, z⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl le_rfl (Or.inl r)
  have q := congrArg (Polynomial.map (iR (ZMod p))) z
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at q
  let R : (ZMod p)[X] := C ((↑(f.resultant f.derivative) : ZMod p)⁻¹)
  change IsCoprime _ _
  refine ⟨R * u.map (iR (ZMod p)), R * v.map (iR (ZMod p)), ?_⟩
  calc
    _ = R * ((f.map (iR (ZMod p))) * (u.map (iR (ZMod p))) +
        (f.map (iR (ZMod p))).derivative * (v.map (iR (ZMod p)))) := by ring
    _ = 1 := by
      rw [q]
      dsimp [R]
      rw [← map_mul, inv_mul_cancel₀ e', map_one]

end PM.D

namespace PM

open Polynomial NumberField Algebra
def υ (R : Type*) [CommRing R] (a b : ℕ) : R[X] :=
  a2 R a * (X ^ (2 ^ b : ℕ) - 1)
lemma g0 {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)
    (a b : ℕ) : (υ R a b).map i = υ S a b := by
  simp [υ, a2, map_ofNat]
lemma k6 (R : Type*) [CommRing R] [Nontrivial R] (a : ℕ) :
    (a2 R a).Monic := by
  have j : 0 < (2 : ℕ) ^ a := by positivity
  apply monic_X_pow_add
  refine (degree_add_le _ _).trans_lt ?_
  apply max_lt
  · refine degree_le_natDegree.trans_lt ?_
    have h := natDegree_C_mul_le (3 : R) (X ^ (2 ^ a : ℕ))
    rw [natDegree_X_pow] at h
    exact_mod_cast (show (C (3 : R) * X ^ (2 ^ a : ℕ)).natDegree < 2 ^ a * 2 by omega)
  · simp
lemma f0 (R : Type*) [CommRing R] [Nontrivial R] (a b : ℕ) :
    (υ R a b).Monic :=
  (k6 R a).mul (C0.l5 (by positivity))
lemma g7 {F : Type*} [Field F] {P Q : F[X]} {c : F}
    (j : c ≠ 0) (h : P ∣ Q - C c) : IsCoprime P Q := by
  obtain ⟨T, u⟩ := h
  have b : Q = P * T + C c := sub_eq_iff_eq_add.mp u
  refine ⟨-C c⁻¹ * T, C c⁻¹, ?_⟩
  rw [b]
  calc
    _ = C c⁻¹ * C c := by ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ j, map_one]
lemma e5 {a b : ℕ} (j : a ≤ b) :
    (υ ℚ a b).Separable := by
  apply (Polynomial.separable_map (algebraMap ℚ ℝ)).mp
  rw [g0]
  let m := (2 : ℕ) ^ a
  let l := (2 : ℕ) ^ (b - a)
  have y : m ≠ 0 := by positivity
  have α : l ≠ 0 := by positivity
  have β : (2 : ℕ) ^ b = m * l := by
    dsimp [m, l]
    rw [← pow_add, Nat.add_sub_of_le j]
  let s : ℝ := Real.sqrt 5
  have g : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have f : s ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  let u : ℝ := -(3 + s) / 2
  let v : ℝ := -(3 - s) / 2
  have q : u * v = 1 := by
    dsimp [u, v]
    nlinarith only [g]
  have r : u + v = -3 := by dsimp [u, v]; ring
  have p : u ≠ v := by intro h; exact f (by dsimp [u, v] at h; linarith)
  have γ : u ^ 2 + 3 * u + 1 = 0 := by dsimp [u]; nlinarith only [g]
  have δ : v ^ 2 + 3 * v + 1 = 0 := by dsimp [v]; nlinarith only [g]
  have d (x : ℝ) (hx : x ^ 2 + 3 * x + 1 = 0) : x ^ l ≠ 1 := by
    intro h
    have e : |x| ^ l = 1 := by rw [← abs_pow, h, abs_one]
    have e' := (pow_eq_one_iff_of_nonneg (abs_nonneg x) α).mp e
    rcases le_or_gt 0 x with h₀ | h₀
    · rw [abs_of_nonneg h₀] at e'
      rw [e'] at hx
      norm_num at hx
    · rw [abs_of_neg h₀] at e'
      have : x = -1 := by linarith
      rw [this] at hx
      norm_num at hx
  let U : ℝ[X] := X ^ m - C u
  let V : ℝ[X] := X ^ m - C v
  let W : ℝ[X] := X ^ (m * l) - 1
  have k : a2 ℝ a = U * V := by
    change X ^ (m * 2) + (C 3 * X ^ m + 1) = _
    rw [pow_mul, show (C 3 : ℝ[X]) = -(C u + C v) by rw [← map_add, r, map_neg, neg_neg],
      show (1 : ℝ[X]) = C u * C v by rw [← map_mul, q, map_one]]
    dsimp [U, V]
    ring
  have ε : U.Separable := separable_X_pow_sub_C u (by exact_mod_cast y)
    (left_ne_zero_of_mul_eq_one q)
  have η : V.Separable := separable_X_pow_sub_C v (by exact_mod_cast y)
    (right_ne_zero_of_mul_eq_one q)
  have t : IsCoprime U V := by
    apply g7 (c := u - v) (sub_ne_zero.mpr p)
    have h : V - C (u - v) = U := by simp only [U, V, map_sub]; ring
    rw [h]
  have z (x : ℝ) (hx : x ^ 2 + 3 * x + 1 = 0) :
      IsCoprime (X ^ m - C x) W := by
    apply g7 (c := x ^ l - 1) (sub_ne_zero.mpr (d x hx))
    have θ : W - C (x ^ l - 1) = (X ^ m : ℝ[X]) ^ l - (C x) ^ l := by
      simp only [W, pow_mul, map_sub, map_pow, map_one]
      ring
    rw [θ]
    exact sub_dvd_pow_sub_pow _ _ _
  have ι : W.Separable := by
    simpa only [W, map_one] using
      (separable_X_pow_sub_C (1 : ℝ) (n := m * l) (by exact_mod_cast mul_ne_zero y α) one_ne_zero)
  rw [υ, k, β]
  exact (ε.mul η t).mul ι ((z u γ).mul_left (z v δ))
abbrev g1 (a b : ℕ) := (υ ℚ a b).SplittingField
lemma b1 {a b : ℕ} (j : a ≤ b) :
    Γ (b9 a b)
      (1 / (finrank ℚ (g1 a b) : ℝ)) := by
  let K := g1 a b
  let _ : NumberField K := ⟨⟩
  let _ : IsSplittingField ℚ K (υ ℚ a b) :=
    Polynomial.IsSplittingField.splittingField (υ ℚ a b)
  let _ : IsGalois ℚ K :=
    IsGalois.of_separable_splitting_field (e5 j)
  let f := υ ℤ a b
  have u : f.map (iR ℚ) = υ ℚ a b := g0 _ a b
  let _ : IsSplittingField ℚ K (f.map (iR ℚ)) := u.symm ▸ inferInstance
  apply e4 K _
    (max 5 (max (NumberField.discr K).natAbs (f.resultant f.derivative).natAbs))
  intro p k y
  let _ : Fact p.Prime := ⟨k⟩
  have l : 5 < p := (le_max_left _ _).trans_lt y
  have q : (NumberField.discr K).natAbs < p := by omega
  have r : (f.resultant f.derivative).natAbs < p := by omega
  have v : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro h
    have z : p ∣ (NumberField.discr K).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact q.not_ge (ld (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) z)
  have d : IsUnramifiedIn (𝓞 K) (D.Δ p) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp k)).mp v
  have e := D.i4 f (f0 ℤ a b)
    (u.symm ▸ e5 j) p r
  rw [D.f9 K f (f0 ℤ a b) k d e,
    g0, υ, splits_mul (k6 _ _).ne_zero
      (C0.l5 (by positivity)).ne_zero]
  exact ⟨λ h ↦ h.2.2, λ h ↦ ⟨by omega, by omega, h⟩⟩
lemma d8 (j k : ℕ) (b : k ≤ 2 * j) :
    (1 : ℝ) / 2 ^ (2 * j - k) = 2 ^ k * (1 / 4 : ℝ) ^ j := by
  rw [div_pow, one_pow, show (4 : ℝ) ^ j = 2 ^ (2 * j) by rw [pow_mul]; norm_num]
  have h : (2 : ℝ) ^ (2 * j) = 2 ^ (2 * j - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel b]
  rw [h]
  field_simp

lemma k9
    (h : ∀ j, 2 ≤ j →
      finrank ℚ (g1 j j) = 2 ^ (2 * j - 1) ∧
      finrank ℚ (g1 j (j + 1)) = 2 ^ (2 * j) ∧
      finrank ℚ (g1 (j - 1) j) = 2 ^ (2 * j - 2) ∧
      finrank ℚ (g1 (j - 1) (j + 1)) = 2 ^ (2 * j - 1)) :
    A.s5 ∧ A.s6 ∧ A.s7 ∧
      A.s8 ∧ A.s9 := by
  apply m3
  intro j k
  obtain ⟨u, v, d, e⟩ := h j k
  have H₁ := b1 (a := j) (b := j) le_rfl
  have H₂ := b1 (a := j) (b := j + 1) (Nat.le_succ j)
  have H₃ := b1 (a := j - 1) (b := j) (Nat.sub_le j 1)
  have H₄ := b1 (a := j - 1) (b := j + 1) (by omega)
  rw [u, Nat.cast_pow, Nat.cast_ofNat, d8 j 1 (by omega), pow_one] at H₁
  rw [v, Nat.cast_pow, Nat.cast_ofNat, ← Nat.sub_zero (2 * j),
    d8 j 0 (by omega), pow_zero, one_mul] at H₂
  rw [d, Nat.cast_pow, Nat.cast_ofNat, d8 j 2 (by omega)] at H₃
  rw [e, Nat.cast_pow, Nat.cast_ofNat, d8 j 1 (by omega), pow_one] at H₄
  exact ⟨H₁, H₂, by norm_num at H₃; exact H₃, H₄⟩

open Polynomial Complex
lemma m4 (r : ℝ) (h : r ^ 2 = r + 1)
    (j : Irrational r) :
    minpoly ℚ (r : ℂ) = (X ^ 2 - (X + 1) : ℚ[X]) := by
  let f : ℚ[X] := X ^ 2 - (X + 1)
  have v : (X + (1 : ℚ[X])).degree = 1 := by
    simpa only [map_one] using degree_X_add_C (1 : ℚ)
  have y : f.Monic := monic_X_pow_sub (by rw [v]; norm_num)
  have l : aeval (r : ℂ) f = 0 := by
    simp only [f, map_sub, map_add, map_one, map_pow, aeval_X]
    norm_cast
    linarith [h]
  have d : IsIntegral ℚ (r : ℂ) := ⟨f, y, l⟩
  have k : (r : ℂ) ∉ (algebraMap ℚ ℂ).range := by
    rintro ⟨q, m⟩
    exact j ⟨q, by simpa using congrArg Complex.re m⟩
  have u : (X + (1 : ℚ[X])).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ℚ)
  have b : (X ^ 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow 2
  have z : f.natDegree = 2 := by
    apply (natDegree_sub_eq_left_of_natDegree_lt ?_).trans b
    rw [u, b]
    decide
  have e : 2 ≤ (minpoly ℚ (r : ℂ)).natDegree :=
    (minpoly.two_le_natDegree_iff d).mpr k
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic d) y
    (minpoly.dvd _ _ l) (z.trans_le e)).symm

lemma j8
    (E : IntermediateField ℚ ℂ) [hE : IsAbelianGalois ℚ E] (x : E) :
    (x : ℂ) ^ 2 ≠ (φg : ℂ) := by
  intro hx
  have d := congrArg Complex.re hx
  have q := congrArg Complex.im hx
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im] at d q
  have r : (x : ℂ).im = 0 := by
    by_contra h
    have b : (x : ℂ).re = 0 := by
      have v : (x : ℂ).re * (x : ℂ).im = 0 := by linarith
      exact (mul_eq_zero.mp v).resolve_right h
    rw [b, zero_mul, zero_sub] at d
    nlinarith [Real.goldenRatio_pos, sq_nonneg (x : ℂ).im]
  let F := IntermediateField.adjoin ℚ ({(x : ℂ)} : Set ℂ)
  have l : F ≤ E := aL.mpr
    (Set.singleton_subset_iff.mpr x.2)
  let _ : IsAbelianGalois ℚ F :=
    @IsAbelianGalois.of_algHom ℚ F E _ _ _ _ _ (IntermediateField.inclusion l) hE
  let j := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have m : F ≤ j.fieldRange := by
    apply aL.mpr
    refine Set.singleton_subset_iff.mpr ⟨(x : ℂ).re, ?_⟩
    change ((x : ℂ).re : ℂ) = (x : ℂ)
    exact Complex.ext rfl (by simpa using r.symm)
  let u : F := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ (x : ℂ)⟩
  let α : F := u ^ 2
  let β : F := 1 - α
  have hα : (α : ℂ) = (φg : ℂ) := hx
  have hβ : (β : ℂ) = (φc : ℂ) := by
    change 1 - (α : ℂ) = _
    rw [hα, ← ofReal_one, ← ofReal_sub, Real.one_sub_goldenConj]
  have e : IsConjRoot ℚ β α := by
    change minpoly ℚ β = minpoly ℚ α
    calc
      minpoly ℚ β = minpoly ℚ (β : ℂ) :=
        (minpoly.algHom_eq F.val F.val.injective β).symm
      _ = minpoly ℚ (α : ℂ) := by
        rw [hβ, hα, m4 _ Real.goldenConj_sq Real.goldenConj_irrational,
          m4 _ Real.goldenRatio_sq Real.goldenRatio_irrational]
      _ = minpoly ℚ α := minpoly.algHom_eq F.val F.val.injective α
  obtain ⟨σ, hσ⟩ := e.exists_algEquiv
  have hσpow : (σ u) ^ 2 = β := by
    rw [← map_pow]
    exact hσ
  obtain ⟨y, g⟩ := (AlgHom.mem_fieldRange.mp (m (σ u).2))
  change (y : ℂ) = (σ u : ℂ) at g
  have n := congrArg (λ z : F ↦ (z : ℂ)) hσpow
  change (σ u : ℂ) ^ 2 = (β : ℂ) at n
  rw [← g, hβ, ← ofReal_pow] at n
  have k : y ^ 2 = φc := ofReal_injective n
  nlinarith only [sq_nonneg y, k, Real.goldenConj_neg]

open scoped IntermediateField
open IntermediateField Polynomial
lemma n8 (F L : Type*) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (a : ℕ) {s ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 ^ a)) (b : ¬ IsSquare s) {x : L}
    (hx : x ^ (2 ^ a : ℕ) = algebraMap F L s) (j : F⟮x⟯ = ⊤) :
    finrank F L = 2 ^ a := by
  let n := (2 : ℕ) ^ a
  have f : n ≠ 0 := by positivity
  let _ : NeZero n := ⟨f⟩
  have e : s ≠ 0 := by
    rintro rfl
    exact b (IsSquare.zero)
  have v : x ≠ 0 := by
    intro h
    rw [h, zero_pow f] at hx
    exact e ((algebraMap F L).injective (hx.symm.trans (map_zero _).symm))
  have hζ' : IsPrimitiveRoot (algebraMap F L ζ) n :=
    hζ.map_of_injective (algebraMap F L).injective
  let u (σ : Gal(L/F)) := σ x / x
  have g (σ : Gal(L/F)) : u σ ^ n = 1 := by
    dsimp [u]
    rw [div_pow, ← map_pow, hx, AlgEquiv.commutes]
    exact div_self (by intro h; exact e ((algebraMap F L).injective (by simpa using h)))
  have q (σ τ : Gal(L/F)) : σ (u τ) = u τ := by
    obtain ⟨i, _, hi⟩ := hζ'.eq_pow_of_pow_eq_one (g τ)
    rw [← hi, ← map_pow, AlgEquiv.commutes]
  let ρ : Gal(L/F) →* rootsOfUnity n L :=
    { toFun := λ σ ↦ rootsOfUnity.mkOfPowEq _ (g σ)
      map_one' := by
        apply rootsOfUnity.coe_injective
        change x / x = 1
        exact div_self v
      map_mul' := by
        intro σ τ
        apply rootsOfUnity.coe_injective
        change σ (τ x) / x = u σ * u τ
        have hτ : τ x = u τ * x := (div_mul_cancel₀ _ v).symm
        rw [hτ, map_mul, q]
        change u τ * σ x / x = (σ x / x) * u τ
        ring }
  have hρ : Function.Injective ρ := by
    intro σ τ h
    have g : u σ = u τ := congrArg (λ z : rootsOfUnity n L ↦ (z.val : L)) h
    have hx' : σ x = τ x := by
      calc
        σ x = u σ * x := (div_mul_cancel₀ _ v).symm
        _ = u τ * x := congrArg (· * x) g
        _ = τ x := div_mul_cancel₀ _ v
    apply AlgEquiv.ext
    intro zz
    suffices c : σ.toAlgHom = τ.toAlgHom from DFunLike.congr_fun c zz
    refine AlgHom.ext_of_adjoin_eq_top (Algebra.adjoin_eq_top_of_primitive_element (IsAlgebraic.of_finite F x) j) ?_
    intro z η
    simpa [Set.mem_singleton_iff.mp η] using hx'
  have p := Subgroup.card_dvd_of_injective ρ hρ
  rw [IsGalois.card_aut_eq_finrank F L, hζ'.card_rootsOfUnity] at p
  obtain ⟨k, γ, d⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp p
  have c : k = a := by
    by_contra hh
    have α : k < a := lt_of_le_of_ne γ hh
    have r : finrank F L ∣ 2 ^ (a - 1) := by
      rw [d]
      exact pow_dvd_pow _ (by omega)
    have β : (2 : ℕ) ^ a = 2 ^ (a - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have l : x ^ (2 ^ (a - 1) : ℕ) ∈ (⊥ : IntermediateField F L) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro σ
      have hσ : σ ^ (finrank F L) = 1 := by
        rw [← IsGalois.card_aut_eq_finrank F L]
        exact pow_card_eq_one' (x := σ)
      have hρσ : ρ σ ^ (finrank F L) = 1 := by rw [← map_pow, hσ, map_one]
      have m : u σ ^ (2 ^ (a - 1) : ℕ) = 1 := by
        obtain ⟨t, δ⟩ := r
        rw [δ, pow_mul]
        have h := congrArg (λ z : rootsOfUnity n L ↦ (z.val : L)) hρσ
        change u σ ^ (finrank F L) = 1 at h
        rw [h, one_pow]
      change σ (x ^ _) = x ^ _
      rw [map_pow, show σ x = u σ * x from (div_mul_cancel₀ _ v).symm, mul_pow,
        m, one_mul]
    obtain ⟨y, ε⟩ := IntermediateField.mem_bot.mp l
    apply b
    refine ⟨y, ?_⟩
    apply (algebraMap F L).injective
    rw [← sq, map_pow, ε, ← pow_mul, ← β, hx]
  simpa only [c] using d

open Complex IntermediateField Polynomial
open scoped IntermediateField
def b3 (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
lemma Ξ (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (b3 n) n := Complex.isPrimitiveRoot_exp n hn
def a7 (n : ℕ) : IntermediateField ℚ ℂ := ℚ⟮b3 n⟯
instance complexCyclo_cyclotomic (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (a7 n) :=
  (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ ℂ
    (a7 n) (Ξ n (NeZero.ne n))).mpr rfl
lemma t7 (n : ℕ) [NeZero n] :
    IsAbelianGalois ℚ (a7 n) := IsCyclotomicExtension.isAbelianGalois {n} ℚ _
lemma f3 {n : ℕ} [NeZero n] {z : ℂ} (h : z ^ n = 1) :
    z ∈ a7 n := by
  obtain ⟨i, _, rfl⟩ := (Ξ n (NeZero.ne n)).eq_pow_of_pow_eq_one h
  exact pow_mem (mem_adjoin_simple_self ℚ _) _
def g4 : IntermediateField ℚ ℂ := ℚ⟮(φg : ℂ)⟯
lemma k7 : g4 ≤ a7 5 := by
  let z := b3 5
  let C := a7 5
  have k : z ∈ C := mem_adjoin_simple_self ℚ z
  have u := Ξ 5 (by decide : (5 : ℕ) ≠ 0)
  change IsPrimitiveRoot z 5 at u
  let t := 1 + z + z ^ 4
  have q : t ∈ C := add_mem (add_mem (one_mem C) k) (pow_mem k _)
  have j := u.geom_sum_eq_zero (by decide : 1 < (5 : ℕ))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at j
  have b := u.pow_eq_one
  have v : z ^ 8 = z ^ 3 := by
    rw [show (8 : ℕ) = 5 + 3 by decide, pow_add, b, one_mul]
  have d : t ^ 2 - t - 1 = 0 := by
    dsimp [t]
    linear_combination (norm := ring_nf) j + 2 * (b : z ^ 5 = 1) + v
  have r : ((φg : ℂ) + (φc : ℂ)) = 1 := by
    exact_mod_cast Real.goldenRatio_add_goldenConj
  have y : ((φg : ℂ) * (φc : ℂ)) = -1 := by
    exact_mod_cast Real.goldenRatio_mul_goldenConj
  have l : (t - (φg : ℂ)) * (t - (φc : ℂ)) = 0 := by
    linear_combination d - t * r + y
  apply aL.mpr
  apply Set.singleton_subset_iff.mpr
  rcases mul_eq_zero.mp l with h | h
  · exact sub_eq_zero.mp h ▸ q
  · have m : (φc : ℂ) ∈ C := sub_eq_zero.mp h ▸ q
    have e : (1 : ℂ) - (φc : ℂ) = (φg : ℂ) := by
      rw [← ofReal_one, ← ofReal_sub, Real.one_sub_goldenRatio]
    exact e ▸ sub_mem (one_mem C) m
lemma r0 : finrank ℚ g4 = 2 := by
  let f : ℚ[X] := X ^ 2 - (X + 1)
  have h := (m4 _ Real.goldenRatio_sq Real.goldenRatio_irrational)
  have u : (X + (1 : ℚ[X])).degree = 1 := by
    simpa only [map_one] using degree_X_add_C (1 : ℚ)
  have b : (X + (1 : ℚ[X])).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ℚ)
  have j : (X ^ 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow 2
  have v : f.Monic := monic_X_pow_sub (by rw [u]; norm_num)
  have hi : IsIntegral ℚ (φg : ℂ) := by
    apply minpoly.ne_zero_iff.mp
    rw [h]
    exact v.ne_zero
  rw [g4, IntermediateField.adjoin.finrank hi, h]
  apply (natDegree_sub_eq_left_of_natDegree_lt ?_).trans j
  rw [b, j]
  decide
def a8 (b : ℕ) : IntermediateField ℚ ℂ := g4 ⊔ a7 (2 ^ b)
lemma s4 {b : ℕ} (h : 1 ≤ b) :
    finrank ℚ (a8 b) = 2 ^ b := by
  let n := (2 : ℕ) ^ b
  let _ : NeZero n := ⟨by positivity⟩
  let C₁ := a7 5
  let C₂ := a7 n
  let u : IsCyclotomicExtension {5} ℚ C₁ := complexCyclo_cyclotomic 5
  let v : IsCyclotomicExtension {n} ℚ C₂ := complexCyclo_cyclotomic n
  have j : Nat.Coprime 5 n := (by decide : Nat.Coprime 5 2).pow_right b
  let _ : FiniteDimensional ℚ C₁ := IsCyclotomicExtension.finite_of_singleton 5 ℚ _
  let _ : FiniteDimensional ℚ C₂ := IsCyclotomicExtension.finite_of_singleton n ℚ _
  let _ : NeZero (Nat.lcm 5 n) := ⟨Nat.lcm_ne_zero (by decide) (NeZero.ne n)⟩
  let _ : IsCyclotomicExtension {Nat.lcm 5 n} ℚ (C₁ ⊔ C₂ : IntermediateField ℚ ℂ) :=
    @IntermediateField.isCyclotomicExtension_lcm_sup ℚ ℂ _ _ _ 5 n C₁ C₂
      u v inferInstance inferInstance
  have q := IsCyclotomicExtension.finrank C₁ (cyclotomic.irreducible_rat (by decide : 0 < 5))
  have e := IsCyclotomicExtension.finrank C₂ (cyclotomic.irreducible_rat (NeZero.pos n))
  have r := IsCyclotomicExtension.finrank (C₁ ⊔ C₂ : IntermediateField ℚ ℂ)
    (cyclotomic.irreducible_rat (NeZero.pos (Nat.lcm 5 n)))
  have d : C₁.LinearDisjoint C₂ := by
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    rw [q, e, r, j.lcm_eq_mul, Nat.totient_mul j]
  change finrank ℚ ↥(g4 ⊔ C₂) = 2 ^ b
  rw [(d.of_le k7 le_rfl).finrank_sup, r0, e]
  dsimp [n]
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ Nat.prime_two, pow_succ]
  ring

open Complex IntermediateField Polynomial
open scoped IntermediateField
lemma d0 {n m : ℕ} [NeZero m] (h : n ∣ m) :
    a7 n ≤ a7 m := by
  apply aL.mpr
  apply Set.singleton_subset_iff.mpr
  obtain ⟨k, rfl⟩ := h
  have j : n ≠ 0 := by
    intro j
    exact NeZero.ne (n * k) (by simp [j])
  apply f3
  rw [pow_mul, (Ξ n j).pow_eq_one, one_pow]
lemma u0 {b c : ℕ} (h : b ≤ c) : a8 b ≤ a8 c :=
  sup_le_sup_left (d0 (pow_dvd_pow 2 h)) _
lemma u7 (b : ℕ) : IsAbelianGalois ℚ (a8 b) := by
  have u : 5 ∣ 5 * 2 ^ b := dvd_mul_right 5 _
  have v : 2 ^ b ∣ 5 * 2 ^ b := dvd_mul_left _ 5
  let _ : NeZero (5 * 2 ^ b : ℕ) := ⟨by positivity⟩
  let h : IsAbelianGalois ℚ (a7 (5 * 2 ^ b)) := t7 (5 * 2 ^ b)
  have j : a8 b ≤ a7 (5 * 2 ^ b) :=
    sup_le (k7.trans (d0 u)) (d0 v)
  exact @IsAbelianGalois.of_algHom ℚ (a8 b) (a7 (5 * 2 ^ b))
    _ _ _ _ _ (inclusion j) h
lemma n9 (b : ℕ) : (φg : ℂ) ∈ a8 b :=
  (le_sup_left : g4 ≤ a8 b)
    (mem_adjoin_simple_self ℚ (φg : ℂ))
lemma a4 {b c : ℕ} (hbc : c ≤ b) {z : ℂ}
    (hz : z ^ (2 ^ c : ℕ) = 1) : z ∈ a8 b :=
  (le_sup_right : a7 (2 ^ b) ≤ a8 b)
    (d0 (pow_dvd_pow 2 hbc) (f3 hz))
lemma q6 (a : ℕ) :
    b3 (2 ^ (a + 1)) ^ (2 ^ a : ℕ) = -1 := by
  apply IsPrimitiveRoot.eq_neg_one_of_two_right
  have h := (Ξ (2 ^ (a + 1)) (by positivity)).pow_of_dvd
    (p := 2 ^ a) (by positivity) (by rw [pow_succ]; exact dvd_mul_right _ 2)
  have j : (2 : ℕ) ^ (a + 1) / 2 ^ a = 2 := by
    rw [pow_succ, Nat.mul_div_cancel_left _ (by positivity)]
  rwa [j] at h
lemma q7 {a b : ℕ} (j : 1 ≤ a) (h : 2 ≤ b) :
    ∃ (s : a8 b) (x : ℂ), ¬ IsSquare s ∧ x ^ (2 ^ (a - 1) : ℕ) = (s : ℂ) ∧
      x ^ (2 ^ a : ℕ) = -((φg : ℂ) ^ 2) := by
  let φ : a8 b := ⟨(φg : ℂ), n9 b⟩
  let z : a8 b := ⟨b3 (2 ^ 2), a4 h
    (Ξ (2 ^ 2) (by positivity)).pow_eq_one⟩
  let s := z * φ
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (s : ℂ) (n := 2 ^ (a - 1)) (by positivity)
  refine ⟨s, x, ?_, hx, ?_⟩
  · rintro ⟨v, r⟩
    let B := a8 (max b 3)
    let _ := u7 (max b 3)
    let u := b3 (2 ^ 3)
    have y : u ^ 2 = b3 (2 ^ 2) := by
      unfold u b3
      rw [pow_two, ← Complex.exp_add]
      push_cast
      congr 1
      ring
    have e : u ∈ B := a4 (le_max_right b 3)
      (Ξ (2 ^ 3) (by positivity)).pow_eq_one
    have k : u ≠ 0 := Complex.exp_ne_zero _
    have q : (v : ℂ) ∈ B := u0 (le_max_left b 3) v.2
    apply j8 B ⟨(v : ℂ) / u, div_mem q e⟩
    have r' : (v : ℂ) ^ 2 = b3 (2 ^ 2) * (φg : ℂ) := by
      rw [sq]
      exact congrArg (λ w : a8 b ↦ (w : ℂ)) r.symm
    change ((v : ℂ) / u) ^ 2 = _
    rw [div_pow, r', ← y, mul_div_cancel_left₀ _ (pow_ne_zero _ k)]
  · have d : (2 : ℕ) ^ a = 2 ^ (a - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [d, pow_mul, hx]
    change (b3 (2 ^ 2) * (φg : ℂ)) ^ 2 = _
    rw [mul_pow, show b3 (2 ^ 2) ^ 2 = -1 from q6 1, neg_one_mul]

open Complex IntermediateField Polynomial
open scoped IntermediateField
lemma t8 {b c : ℕ} (j : c ≤ b) {s : a8 b} {x : ℂ}
    (u : ¬ IsSquare s) (hx : x ^ (2 ^ c : ℕ) = (s : ℂ)) :
    finrank (a8 b) ((a8 b)⟮x⟯ : IntermediateField (a8 b) ℂ) =
      2 ^ c := by
  let B := a8 b
  let E := B⟮x⟯
  let n := (2 : ℕ) ^ c
  let P : B[X] := X ^ n - C s
  have e : n ≠ 0 := by positivity
  have m : P.Monic := monic_X_pow_sub_C s e
  have d : (P.map (algebraMap B ℂ)).Splits := IsAlgClosed.splits _
  have v (w : ℂ) : w ∈ P.rootSet ℂ ↔ w ^ n = (s : ℂ) := by
    rw [m.mem_rootSet]
    simp [P, sub_eq_zero, show algebraMap B ℂ s = (s : ℂ) from rfl]
  have k : x ≠ 0 := by
    intro h
    rw [h, zero_pow e] at hx
    have z : s = 0 := Subtype.ext hx.symm
    exact u (z ▸ IsSquare.zero)
  have q : x ∈ E := mem_adjoin_simple_self B x
  have g : E = IntermediateField.adjoin B (P.rootSet ℂ) := by
    apply le_antisymm
    · exact aL.mpr
        (Set.singleton_subset_iff.mpr (subset_adjoin B _ ((v x).mpr hx)))
    · apply aL.mpr
      intro w β
      have a : (w / x) ^ n = 1 := by
        rw [div_pow, (v w).mp β, ← hx, div_self (pow_ne_zero _ k)]
      have y := a4 j a
      have l : w / x ∈ E := E.algebraMap_mem (⟨w / x, y⟩ : B)
      exact (div_mul_cancel₀ w k) ▸ mul_mem l q
  let _ : IsSplittingField B E P := g.symm ▸ IntermediateField.adjoin_rootSet_isSplittingField d
  let _ : FiniteDimensional B E := IsSplittingField.finiteDimensional E P
  let _ : IsGalois B E := IsGalois.of_separable_splitting_field (p := P)
    (separable_X_pow_sub_C s (by exact_mod_cast e) (by
      intro h
      exact u (h ▸ IsSquare.zero)))
  let ζ : B := ⟨b3 n, a4 j
    (Ξ n e).pow_eq_one⟩
  have hζ : IsPrimitiveRoot ζ n :=
    (Ξ n e : IsPrimitiveRoot (B.val ζ) n).of_map_of_injective
      B.val.injective
  let t : E := ⟨x, q⟩
  have α : t ^ n = algebraMap B E s := Subtype.ext hx
  have r : B⟮t⟯ = ⊤ := by
    apply (IntermediateField.map_injective (f := E.val))
    change IntermediateField.lift B⟮t⟯ = IntermediateField.lift (⊤ : IntermediateField B E)
    rw [lift_adjoin_simple, lift_top]
  exact n8 B E c hζ u α r
lemma c7 (a b : ℕ) (z : ℂ) :
    z ∈ (υ ℚ a b).rootSet ℂ ↔
      z ^ (2 ^ a : ℕ) = -((φg : ℂ) ^ 2) ∨
      z ^ (2 ^ a : ℕ) = -((φc : ℂ) ^ 2) ∨ z ^ (2 ^ b : ℕ) = 1 := by
  rw [(f0 ℚ a b).mem_rootSet]
  let φ := (φg : ℂ)
  let ψ := (φc : ℂ)
  let w := z ^ (2 ^ a : ℕ)
  have hφ : φ ^ 2 = φ + 1 := by dsimp [φ]; exact_mod_cast Real.goldenRatio_sq
  have hψ : ψ ^ 2 = ψ + 1 := by dsimp [ψ]; exact_mod_cast Real.goldenConj_sq
  have j : φ + ψ = 1 := by dsimp [φ, ψ]; exact_mod_cast Real.goldenRatio_add_goldenConj
  have h : φ * ψ = -1 := by dsimp [φ, ψ]; exact_mod_cast Real.goldenRatio_mul_goldenConj
  have j' : φ ^ 2 + ψ ^ 2 = 3 := by linear_combination hφ + hψ + j
  have h' : φ ^ 2 * ψ ^ 2 = 1 := by rw [← mul_pow, h]; norm_num
  have u : w ^ 2 + (3 * w + 1) = (w + φ ^ 2) * (w + ψ ^ 2) := by
    linear_combination -w * j' - h'
  simp only [υ, a2, map_mul, map_add, map_sub,
    map_pow, map_one, aeval_X, aeval_C]
  rw [pow_mul]
  change ((w ^ 2 + (3 * w + 1)) * (z ^ (2 ^ b : ℕ) - 1) = 0) ↔ _
  rw [u, mul_eq_zero, mul_eq_zero, or_assoc]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg, w, φ, ψ]
lemma d9 {a b : ℕ} (u : 1 ≤ a) (v : 2 ≤ b) (j : a ≤ b) :
    finrank ℚ (g1 a b) = 2 ^ (a + b - 1) := by
  obtain ⟨s, x, β, hx, d⟩ := q7 u v
  let B := a8 b
  let E : IntermediateField B ℂ := B⟮x⟯
  let F := E.restrictScalars ℚ
  let P := υ ℚ a b
  let R := IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have k : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let φ := (φg : ℂ)
  let ψ := (φc : ℂ)
  have m : x ∈ F := mem_adjoin_simple_self B x
  have α : F = R := by
    apply le_antisymm
    · have n : x ∈ R := subset_adjoin ℚ _
        ((c7 a b x).mpr (Or.inl d))
      have hζR : b3 (2 ^ b) ∈ R := subset_adjoin ℚ _
        ((c7 a b _).mpr
          (Or.inr (Or.inr (Ξ (2 ^ b) (by positivity)).pow_eq_one)))
      have hφ : φ ^ 2 = φ + 1 := by dsimp [φ]; exact_mod_cast Real.goldenRatio_sq
      have hφeq : φ = -(x ^ (2 ^ a : ℕ)) - 1 := by
        change x ^ (2 ^ a : ℕ) = -(φ ^ 2) at d
        rw [d, hφ]
        ring
      have hφR : φ ∈ R := hφeq ▸ sub_mem (neg_mem (pow_mem n _)) (one_mem R)
      have f : B ≤ R := sup_le
        (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hφR))
        (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζR))
      have p : E ≤ extendScalars f :=
        adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr n)
      exact p
    · apply aL.mpr
      intro z γ
      have t : φ * ψ = -1 := by dsimp [φ, ψ]; exact_mod_cast Real.goldenRatio_mul_goldenConj
      have hφ0 : φ ≠ 0 := left_ne_zero_of_mul_eq_one (by
        calc
          φ * (-ψ) = -(φ * ψ) := by ring
          _ = 1 := by rw [t, neg_neg])
      have g : x ≠ 0 := by
        intro h
        rw [h, zero_pow (by positivity)] at d
        exact pow_ne_zero _ hφ0 (neg_eq_zero.mp d.symm)
      have hi : (x⁻¹) ^ (2 ^ a : ℕ) = -(ψ ^ 2) := by
        rw [inv_pow, d]
        change (-(φ ^ 2))⁻¹ = -(ψ ^ 2)
        apply inv_eq_of_mul_eq_one_left
        rw [neg_mul_neg, ← mul_pow, mul_comm ψ φ, t]
        norm_num
      have q (y : ℂ) (hyF : y ∈ F) (hy0 : y ≠ 0)
          (hzy : z ^ (2 ^ a : ℕ) = y ^ (2 ^ a : ℕ)) : z ∈ F := by
        have c : (z / y) ^ (2 ^ a : ℕ) = 1 := by rw [div_pow, hzy, div_self (pow_ne_zero _ hy0)]
        have r := a4 j c
        have l : z / y ∈ F := E.algebraMap_mem (⟨z / y, r⟩ : B)
        exact (div_mul_cancel₀ z hy0) ▸ mul_mem l hyF
      rcases (c7 a b z).mp γ with h | h | h
      · exact q x m g (h.trans d.symm)
      · exact q x⁻¹ (inv_mem m) (inv_ne_zero g) (h.trans hi.symm)
      · exact E.algebraMap_mem (⟨z, a4 le_rfl h⟩ : B)
  let _ : IsSplittingField ℚ F P := α.symm ▸ IntermediateField.adjoin_rootSet_isSplittingField k
  let e := IsSplittingField.algEquiv F P
  change finrank ℚ P.SplittingField = _
  rw [← e.toLinearEquiv.finrank_eq]
  change finrank ℚ E = _
  rw [← finrank_mul_finrank ℚ B E, s4 (show 1 ≤ b by omega),
    t8 (show a - 1 ≤ b by omega) β hx, ← pow_add]
  congr 1
  omega
lemma r8 :
    A.s5 ∧ A.s6 ∧ A.s7 ∧
      A.s8 ∧ A.s9 := by
  apply k9
  intro j h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d9 (by omega) h le_rfl]
    congr 1
    omega
  · rw [d9 (by omega) (by omega) (Nat.le_succ j)]
    congr 1
    omega
  · rw [d9 (by omega) h (Nat.sub_le j 1)]
    congr 1
    omega
  · rw [d9 (by omega) (by omega) (show j - 1 ≤ j + 1 by omega)]
    congr 1
    omega

end PM
theorem OMA.solution : type_of% @OMA.S_oeis_a001176.main :=
  PM.r8
