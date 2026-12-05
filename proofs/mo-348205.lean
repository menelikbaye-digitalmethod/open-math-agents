import OMAStatements.S_mo_348205
import Mathlib

/-!
Disproof for mo-348205.

`main` claims that for every nonarchimedean local field `K`, every completion `C` of an algebraic
closure of `K`, and every family `f_1, ..., f_n` of power series with coefficients in `O_K` whose
Jacobian at `0` is invertible, every common zero of the `f_j` in the open unit polydisk of `C^n`
has coordinates separable algebraic over `K`. This is false; the zeros need not be isolated.

Idea of the counterexample, step by step.
1. Take `K = ℚ_2`, `C = ℂ_2` (Mathlib's completion of the algebraic closure of `ℚ_2`, which is
   algebraically closed and in which the image of the algebraic closure is dense), `n = 2`, and
   `f_j = X_j * (2 + X_0 + X_1)`, the image of an integer polynomial, so every coefficient has
   norm at most `1`. The Jacobian at `0` is `2 * identity`, of determinant `4 ≠ 0`.
2. For every `a` with `‖a‖ < 1`, the point `x = (a, -2 - a)` lies in the open unit polydisk (the
   norm is ultrametric and `‖2‖ = 1/2`) and kills both `f_j`, because `2 + x_0 + x_1 = 0`. The
   power series are polynomials, so their `tsum` value is the polynomial value.
3. It remains to find `a` in `ℂ_2` with `‖a‖ < 1` that is not integral (equivalently not
   algebraic) over `ℚ_2`. Suppose every element of `ℂ_p` were integral. For `d, N` let `S d N`
   be the set of roots of monic polynomials of degree `d` whose coefficients have norm at most
   `N`. Each `S d N` is closed: it is the projection along a compact factor (a product of closed
   balls of the proper space `ℚ_p`) of a closed set. Their countable union would be all of
   `ℂ_p`, which is complete, so by the Baire category theorem some `S d N` contains a ball
   `B(a, ε)`. Pick a prime `q > d * d` and `β` with `β ^ q = p`; then `b = a + p ^ k β` lies in
   the ball for large `k`, so `a` and `b` both have degree at most `d`, hence
   `β = (b - a) / p ^ k` lies in `ℚ_p(a) ⊔ ℚ_p(b)`, of degree at most `d * d`. But `X ^ q - p`
   is irreducible over `ℚ_p` (`p` is not a `q`-th power, by valuations), so `β` has degree `q`,
   a contradiction. Scaling by a power of `p` then gives a non-integral element of norm `< 1`.
4. Elements of the separable closure are integral, so `x_0 = a` is not in `K^s`, contradicting
   `main`.
-/

open Polynomial

namespace OMA.Mo348205Proof

variable (p : ℕ) [Fact p.Prime]

/-- elements of `ℂ_[p]` that are roots of a monic polynomial of degree `d` with coefficients of norm at most `N` -/
def S (d N : ℕ) : Set ℂ_[p] :=
  {a | ∃ c : Fin d → ℚ_[p], (∀ i, ‖c i‖ ≤ N) ∧
      a ^ d + ∑ i : Fin d, algebraMap ℚ_[p] ℂ_[p] (c i) * a ^ (i : ℕ) = 0}

lemma isClosed_S (d N : ℕ) : IsClosed (S p d N) := by
  let B : Set (Fin d → ℚ_[p]) := Set.pi Set.univ (fun _ => Metric.closedBall 0 N)
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let F : B × ℂ_[p] → ℂ_[p] := fun q =>
    q.2 ^ d + ∑ i : Fin d, algebraMap ℚ_[p] ℂ_[p] ((q.1 : Fin d → ℚ_[p]) i) * q.2 ^ (i : ℕ)
  have hF : Continuous F := by
    have hm : Continuous (algebraMap ℚ_[p] ℂ_[p]) := (algebraMap_isometry ℚ_[p] ℂ_[p]).continuous
    exact (continuous_snd.pow d).add (continuous_finsetSum _ fun i _ =>
      (hm.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_snd.pow _))
  have hclosed : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
  have himg : S p d N = Prod.snd '' (F ⁻¹' {0}) := by
    ext a
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨(⟨c, fun i _ => by simpa using hc i⟩, a), h, rfl⟩
    · rintro ⟨⟨⟨c, hcB⟩, b⟩, h, rfl⟩
      refine ⟨c, fun i => by simpa using hcB i (Set.mem_univ _), h⟩
  rw [himg]
  exact isClosedMap_snd_of_compactSpace _ hclosed


lemma exists_mem_S_of_isIntegral {a : ℂ_[p]} (ha : IsIntegral ℚ_[p] a) :
    ∃ dN : ℕ × ℕ, a ∈ S p dN.1 dN.2 := by
  set P := minpoly ℚ_[p] a with hP
  have hmon : P.Monic := minpoly.monic ha
  set d := P.natDegree
  let c : Fin d → ℚ_[p] := fun i => P.coeff i
  refine ⟨(d, ⌈∑ i : Fin d, ‖c i‖⌉₊), c, fun i => ?_, ?_⟩
  · calc ‖c i‖ ≤ ∑ j : Fin d, ‖c j‖ :=
          Finset.single_le_sum (f := fun j => ‖c j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := Nat.le_ceil _
  · have h0 : aeval a P = 0 := minpoly.aeval _ _
    rw [hmon.as_sum] at h0
    simpa [Finset.sum_range, c, aeval_def, eval₂_finsetSum, Algebra.smul_def] using h0

lemma isIntegral_of_mem_S {d N : ℕ} {a : ℂ_[p]} (ha : a ∈ S p d N) :
    IsIntegral ℚ_[p] a ∧ (minpoly ℚ_[p] a).natDegree ≤ d := by
  obtain ⟨c, -, h⟩ := ha
  set Q : ℚ_[p][X] := X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)
  have hdeg := degree_sum_fin_lt c
  have hmon : Q.Monic := monic_X_pow_add hdeg
  have hQ : aeval a Q = 0 := by
    simpa [Q, aeval_def, eval₂_finsetSum, Algebra.smul_def] using h
  have hint : IsIntegral ℚ_[p] a := ⟨Q, hmon, hQ⟩
  refine ⟨hint, ?_⟩
  have hnat : Q.natDegree = d := by
    rw [natDegree_add_eq_left_of_degree_lt (by simpa using hdeg), natDegree_X_pow]
  calc (minpoly ℚ_[p] a).natDegree ≤ Q.natDegree := natDegree_le_natDegree (minpoly.min _ _ hmon hQ)
    _ = d := hnat

lemma not_pow_eq_p {q : ℕ} (hq : q.Prime) : ∀ b : ℚ_[p], b ^ q ≠ (p : ℚ_[p]) := by
  intro b hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne_zero] at hb
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hb.symm
  have := congrArg Padic.valuation hb
  rw [Padic.valuation_pow, Padic.valuation_p] at this
  have h1 : (q : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) this
  exact hq.one_lt.ne' (by exact_mod_cast h1)


lemma norm_algebraMap_C (x : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] x‖ = ‖x‖ := norm_algebraMap' _ x

lemma not_all_isIntegral : ¬ ∀ a : ℂ_[p], IsIntegral ℚ_[p] a := by
  intro hall
  have hU : ⋃ dN : ℕ × ℕ, S p dN.1 dN.2 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨dN, h⟩ := exists_mem_S_of_isIntegral p (hall a)
    exact Set.mem_iUnion.mpr ⟨dN, h⟩
  obtain ⟨⟨d, N⟩, a, ha⟩ := nonempty_interior_of_iUnion_of_closed (fun dN : ℕ × ℕ => isClosed_S p dN.1 dN.2) hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (d * d + 1)
  have hpprime : p.Prime := Fact.out
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p])) hq.pos
  have hpnorm : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hpprime.one_lt)
  have hβle : ‖β‖ ≤ 1 := by
    have h1 : ‖β‖ ^ q = (p : ℝ)⁻¹ := by
      rw [← norm_pow, hβ, norm_algebraMap_C, hpnorm]
    by_contra hcon
    push Not at hcon
    have : 1 < ‖β‖ ^ q := one_lt_pow₀ hcon hq.ne_zero
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp1
  set t : ℚ_[p] := (p : ℚ_[p]) ^ k with ht
  have ht0 : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hpprime.ne_zero)
  set b : ℂ_[p] := a + algebraMap ℚ_[p] ℂ_[p] t * β with hb
  have hbmem : b ∈ S p d N := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hb, add_sub_cancel_left, norm_mul, norm_algebraMap_C, ht,
      norm_pow, hpnorm]
    calc ((p : ℝ)⁻¹) ^ k * ‖β‖ ≤ ((p : ℝ)⁻¹) ^ k * 1 :=
          mul_le_mul_of_nonneg_left hβle (by positivity)
      _ < ε := by simpa using hk
  obtain ⟨hai, had⟩ := isIntegral_of_mem_S p (interior_subset ha)
  obtain ⟨hbi, hbd⟩ := isIntegral_of_mem_S p hbmem
  set E : IntermediateField ℚ_[p] ℂ_[p] := IntermediateField.adjoin ℚ_[p] {a} ⊔
    IntermediateField.adjoin ℚ_[p] {b} with hE
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {a}) :=
    IntermediateField.adjoin.finiteDimensional hai
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {b}) :=
    IntermediateField.adjoin.finiteDimensional hbi
  have hEfin : Module.finrank ℚ_[p] E ≤ d * d := by
    calc Module.finrank ℚ_[p] E ≤ Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {a}) *
          Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {b}) :=
          IntermediateField.finrank_sup_le _ _
      _ ≤ d * d := by
          rw [IntermediateField.adjoin.finrank hai, IntermediateField.adjoin.finrank hbi]
          exact Nat.mul_le_mul had hbd
  have haE : a ∈ E := le_sup_left (a := IntermediateField.adjoin ℚ_[p] {a})
    (IntermediateField.mem_adjoin_simple_self ℚ_[p] a)
  have hbE : b ∈ E := le_sup_right (a := IntermediateField.adjoin ℚ_[p] {a})
    (IntermediateField.mem_adjoin_simple_self ℚ_[p] b)
  have hβeq : β = (b - a) * algebraMap ℚ_[p] ℂ_[p] t⁻¹ := by
    rw [hb, add_sub_cancel_left, mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ht0, map_one,
      one_mul]
  have hβE : β ∈ E := by
    rw [hβeq]
    exact E.mul_mem (E.sub_mem hbE haE) (E.algebraMap_mem _)
  have hmin : X ^ q - C (p : ℚ_[p]) = minpoly ℚ_[p] β :=
    minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hq (not_pow_eq_p p hq))
      (by simp [hβ]) (monic_X_pow_sub_C _ hq.ne_zero)
  have hdegβ : (minpoly ℚ_[p] β).natDegree = q := by
    rw [← hmin, natDegree_X_pow_sub_C]
  have hle : (minpoly ℚ_[p] (⟨β, hβE⟩ : E)).natDegree ≤ Module.finrank ℚ_[p] E :=
    minpoly.natDegree_le _
  rw [IntermediateField.minpoly_eq, hdegβ] at hle
  omega


lemma exists_small_not_isIntegral : ∃ a : ℂ_[p], ‖a‖ < 1 ∧ ¬ IsIntegral ℚ_[p] a := by
  by_contra hcon
  push Not at hcon
  apply not_all_isIntegral p
  intro z
  have hpprime : p.Prime := Fact.out
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hpprime.one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖z‖ + 1) by positivity) hp1
  set t : ℚ_[p] := (p : ℚ_[p]) ^ k with ht
  have ht0 : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hpprime.ne_zero)
  have hsmall : ‖algebraMap ℚ_[p] ℂ_[p] t * z‖ < 1 := by
    rw [norm_mul, norm_algebraMap_C, ht, norm_pow, Padic.norm_p]
    have h1 : ((p : ℝ)⁻¹) ^ k * (‖z‖ + 1) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hk
      exact hk
    nlinarith [norm_nonneg z, pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p)) k]
  have hi := hcon _ hsmall
  have hz : z = algebraMap ℚ_[p] ℂ_[p] t⁻¹ * (algebraMap ℚ_[p] ℂ_[p] t * z) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht0, map_one, one_mul]
  rw [hz]
  exact (isIntegral_algebraMap).mul hi

end OMA.Mo348205Proof

namespace OMA.Mo348205Proof

open MvPolynomial in
/-- the integer polynomials `X_j (2 + X_0 + X_1)` -/
noncomputable def PZ (j : Fin 2) : MvPolynomial (Fin 2) ℤ := X j * (MvPolynomial.C 2 + X 0 + X 1)

noncomputable def P2 (j : Fin 2) : MvPolynomial (Fin 2) ℚ_[2] :=
  MvPolynomial.map (Int.castRingHom ℚ_[2]) (PZ j)

lemma coeff_P2_norm (j : Fin 2) (m : Fin 2 →₀ ℕ) :
    ‖MvPowerSeries.coeff m ((P2 j : MvPowerSeries (Fin 2) ℚ_[2]))‖ ≤ 1 := by
  rw [MvPolynomial.coeff_coe, P2, MvPolynomial.coeff_map]
  exact Padic.norm_int_le_one _

lemma jac_P2 : (OMA.S_mo_348205.jacobianAtZero (fun j => (P2 j : MvPowerSeries (Fin 2) ℚ_[2]))).det = 4 := by
  rw [Matrix.det_fin_two]
  simp only [OMA.S_mo_348205.jacobianAtZero, Matrix.of_apply, MvPolynomial.coeff_coe, P2, PZ,
    MvPolynomial.coeff_map]
  simp [mul_add, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
  rw [show (2 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 2 by simp, MvPolynomial.coeff_zero_C]
  norm_num

lemma eval_P2 (x : Fin 2 → ℂ_[2]) (j : Fin 2) :
    OMA.S_mo_348205.evalAt (P2 j : MvPowerSeries (Fin 2) ℚ_[2]) x = MvPolynomial.aeval x (P2 j) := by
  unfold OMA.S_mo_348205.evalAt
  rw [tsum_eq_sum (s := (P2 j).support) ?_]
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp [MvPolynomial.coeff_coe, Finsupp.prod]
  · intro m hm
    simp [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hm]

end OMA.Mo348205Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348205.main) := by
  intro h
  obtain ⟨a, ha1, hai⟩ := OMA.Mo348205Proof.exists_small_not_isIntegral 2
  have hdense : Dense {z : ℂ_[2] | IsAlgebraic ℚ_[2] z} := by
    refine Dense.mono ?_ (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl 2))
    rintro _ ⟨y, rfl⟩
    have hy : IsAlgebraic ℚ_[2] y := Algebra.IsAlgebraic.isAlgebraic y
    exact hy.algHom (IsScalarTower.toAlgHom ℚ_[2] (PadicAlgCl 2) ℂ_[2])
  have h2 : ‖(2 : ℂ_[2])‖ = (2 : ℝ)⁻¹ := by
    have : (2 : ℂ_[2]) = algebraMap ℚ_[2] ℂ_[2] ((2 : ℕ) : ℚ_[2]) := by
      rw [Nat.cast_ofNat, map_ofNat]
    rw [this, OMA.Mo348205Proof.norm_algebraMap_C, Padic.norm_p]
    norm_num
  let x : Fin 2 → ℂ_[2] := ![a, -2 - a]
  have hx : ∀ i, ‖x i‖ < 1 := by
    rw [Fin.forall_fin_two]
    refine ⟨by simpa [x] using ha1, ?_⟩
    show ‖-2 - a‖ < 1
    rw [show -2 - a = -(2 + a) by ring, norm_neg]
    calc ‖2 + a‖ ≤ max ‖(2 : ℂ_[2])‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := by
        rw [h2]
        exact max_lt (by norm_num) ha1
  have heval : ∀ j, OMA.S_mo_348205.evalAt
      ((fun j => (OMA.Mo348205Proof.P2 j : MvPowerSeries (Fin 2) ℚ_[2])) j) x = 0 := by
    intro j
    rw [OMA.Mo348205Proof.eval_P2]
    simp only [OMA.Mo348205Proof.P2, OMA.Mo348205Proof.PZ, map_mul, map_add]
    simp [x]
  have hmem := h ℚ_[2] ℂ_[2] hdense 2 (fun j => (OMA.Mo348205Proof.P2 j : MvPowerSeries (Fin 2) ℚ_[2]))
    (fun j m => OMA.Mo348205Proof.coeff_P2_norm j m) (by rw [OMA.Mo348205Proof.jac_P2]; norm_num) x hx heval 0
  exact hai (mem_separableClosure_iff.mp hmem).isIntegral
