import OMAStatements.S_oeis_a119242
import Mathlib

/-! P. Shiu, *On the number of square-full integers between successive squares*,
Mathematika 27 (1980), 171–178, DOI 10.1112/S0025579300010056. This file proves
the existence statement recorded in OEIS A119242. It combines representation by
a square times a squarefree cube, finite-dimensional Fourier equidistribution
and a summable upper bound for the omitted squarefree parts.
Catalogue statement by @jarrettbranch. Lean formalization by @bdolan02 with
Codex (gpt-6.2-astra). -/

/-! Rational linear independence of the positive squarefree radicals. In the
algebraic numbers, their Galois characters are distinct. Dedekind's linear
independence of characters now detects every rational coefficient. -/

namespace SquarefullGaps

private lemma squarefree_eq_of_square_product {m n : ℕ} (hm : Squarefree m)
    (hn : Squarefree n) (h : IsSquare (m * n)) : m = n := by
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := fun he => (mul_ne_zero hm.ne_zero hn.ne_zero) (by simpa [he] using hr)
  apply Nat.eq_of_factorization_eq hm.ne_zero hn.ne_zero
  intro p
  have he := congrArg (fun a : ℕ => a.factorization p) hr
  simp only [Nat.factorization_mul hm.ne_zero hn.ne_zero, Nat.factorization_mul hr0 hr0,
    Finsupp.add_apply] at he
  have hm1 := hm.natFactorization_le_one p
  have hn1 := hn.natFactorization_le_one p
  omega

private noncomputable abbrev AlgNum := algebraicClosure ℚ ℂ
private abbrev Aut := AlgNum ≃ₐ[ℚ] AlgNum
abbrev SquarefreeIndex := {n : ℕ // Squarefree n}

private noncomputable def radical (n : SquarefreeIndex) : AlgNum := by
  refine ⟨((Real.sqrt (n.val : ℝ) : ℝ) : ℂ), mem_algebraicClosure_iff'.2 ?_⟩
  apply IsIntegral.of_pow (n := 2) (by decide)
  have hs : ((Real.sqrt (n.val : ℝ) : ℝ) : ℂ) ^ 2 = (n.val : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n.val)
  rw [hs]
  exact isIntegral_natCast (R := ℚ) n.val

private lemma radical_sq (n : SquarefreeIndex) : radical n ^ 2 = (n.val : AlgNum) := by
  apply Subtype.ext
  change ((Real.sqrt (n.val : ℝ) : ℝ) : ℂ) ^ 2 = (n.val : ℂ)
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n.val)

private lemma radical_ne (n : SquarefreeIndex) : radical n ≠ 0 := by
  intro h
  have hz : (n.val : AlgNum) = 0 := by rw [← radical_sq, h]; norm_num
  exact n.property.ne_zero (by exact_mod_cast hz)

private lemma conjugate_sign (n : SquarefreeIndex) (g : Aut) :
    g (radical n) = radical n ∨ g (radical n) = -radical n := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, radical_sq, map_natCast]

private noncomputable def signCharacter (n : SquarefreeIndex) : Aut →* AlgNum where
  toFun g := g (radical n) / radical n
  map_one' := by simp [radical_ne n]
  map_mul' f g := by
    change f (g (radical n)) / radical n =
      (f (radical n) / radical n) * (g (radical n) / radical n)
    rcases conjugate_sign n g with hg | hg <;> simp [hg, radical_ne n, neg_div]

private lemma signCharacter_injective : Function.Injective signCharacter := by
  let _ : IsAlgClosure ℚ AlgNum := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : IsGalois ℚ AlgNum := IsAlgClosure.isGalois ℚ AlgNum
  intro m n h
  have hfix : ∀ g : Aut, g (radical m / radical n) = radical m / radical n := by
    intro g
    have e := DFunLike.congr_fun h g
    change g (radical m) / radical m = g (radical n) / radical n at e
    have hn : g (radical n) ≠ 0 := by simpa using g.injective.ne (radical_ne n)
    rw [map_div₀, div_eq_div_iff hn (radical_ne n)]
    linear_combination (div_eq_div_iff (radical_ne m) (radical_ne n)).mp e
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := ℚ) (radical m / radical n)).2 hfix
  have hqmul : (q : AlgNum) * radical n = radical m :=
    (eq_div_iff (radical_ne n)).mp hq
  have hmn : (q : AlgNum) ^ 2 * (n.val : AlgNum) = (m.val : AlgNum) := by
    calc
      _ = ((q : AlgNum) * radical n) ^ 2 := by rw [mul_pow, radical_sq]
      _ = radical m ^ 2 := congrArg (fun x : AlgNum => x ^ 2) hqmul
      _ = _ := radical_sq m
  have he : q ^ 2 * (n.val : ℚ) = (m.val : ℚ) := by exact_mod_cast hmn
  apply Subtype.ext
  apply squarefree_eq_of_square_product m.property n.property
  apply Rat.isSquare_natCast_iff.mp
  push_cast
  use q * n.val
  rw [← he]
  ring

private lemma radical_independent : LinearIndependent ℚ radical := by
  classical
  have hc := (linearIndependent_monoidHom Aut AlgNum).comp signCharacter
    signCharacter_injective
  apply linearIndependent_iff'.2
  intro s c h i hi
  have hf : ∑ j ∈ s, ((c j : AlgNum) * radical j) •
      ((signCharacter j : Aut → AlgNum)) = 0 := by
    funext g
    have hg := congrArg (fun x : AlgNum => g x) h
    simp only [map_sum, map_zero, Algebra.smul_def, map_mul, AlgEquiv.commutes] at hg
    change ∑ j ∈ s, (c j : AlgNum) * g (radical j) = 0 at hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    convert hg using 1
    apply Finset.sum_congr rfl
    intro j _
    change (c j : AlgNum) * radical j * (g (radical j) / radical j) = _
    field_simp [radical_ne j]
  have hzero := (linearIndependent_iff'.1 hc) s
    (fun j => (c j : AlgNum) * radical j) hf i hi
  have hci := (mul_eq_zero.mp hzero).resolve_right (radical_ne i)
  exact_mod_cast hci

/-- The positive square roots of all squarefree naturals are linearly independent
when viewed as vectors over the rationals. The index `1` supplies the constant `1`. -/
theorem squarefree_sqrt_linearIndependent :
    LinearIndependent ℚ (fun n : SquarefreeIndex => Real.sqrt (n.val : ℝ)) := by
  apply LinearIndependent.of_comp (Complex.ofRealLI.toLinearMap.restrictScalars ℚ)
  exact radical_independent.map' (algebraicClosure ℚ ℂ).val.toLinearMap
    (LinearMap.ker_eq_bot_of_injective (algebraicClosure ℚ ℂ).val.injective)


/-- Reindexing gives the usual statement for any family of distinct positive
squarefree natural numbers, with no restriction on the size of the family. -/
theorem sqrt_linearIndependent_of_injective {ι : Type*} {f : ι → ℕ}
    (hf : Function.Injective f) (hs : ∀ i, Squarefree (f i)) :
    LinearIndependent ℚ (fun i => Real.sqrt (f i : ℝ)) :=
  squarefree_sqrt_linearIndependent.comp (fun i => (⟨f i,hs i⟩ : SquarefreeIndex))
    (fun _ _ h => hf (congrArg Subtype.val h))

end SquarefullGaps

namespace SquarefullGaps
open OMA.S_oeis_a119242 (IsPowerful)

private lemma squarefree_part_unique {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : Squarefree u) (hv : Squarefree v) (h : a ^ 2 * u = b ^ 2 * v) : u = v := by
  apply Nat.eq_of_factorization_eq hu.ne_zero hv.ne_zero
  intro p
  have he := congrArg (fun m : ℕ => m.factorization p) h
  simp only [Nat.factorization_mul (pow_ne_zero _ ha.ne') hu.ne_zero,
    Nat.factorization_mul (pow_ne_zero _ hb.ne') hv.ne_zero, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at he
  have hu1 := hu.natFactorization_le_one p
  have hv1 := hv.natFactorization_le_one p
  omega

theorem powerful_representation {m : ℕ} (h : IsPowerful m) :
    ∃ a b : ℕ, 0 < a ∧ Squarefree b ∧ m = a ^ 2 * b ^ 3 := by
  obtain ⟨b, d, hb, hd, hm, hsf⟩ := Nat.sq_mul_squarefree_of_pos h.1
  have hbd : b ∣ d := by
    apply (Nat.factorization_le_iff_dvd hb.ne' hd.ne').mp
    intro p
    by_cases he : b.factorization p = 0
    · simp [he]
    · have hp : p.Prime := by
        by_contra hnp
        exact he (Nat.factorization_eq_zero_of_not_prime b hnp)
      have hpb : p ∣ b := by
        by_contra hnd
        exact he (Nat.factorization_eq_zero_of_not_dvd hnd)
      have hmp : p ^ 2 ∣ m := h.2 p hp (hm ▸ dvd_mul_of_dvd_right hpb _)
      have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.1)).mp hmp
      rw [← hm, Nat.factorization_mul (pow_ne_zero _ hd.ne') hb.ne',
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hle
      have h1 := hsf.natFactorization_le_one p
      omega
  obtain ⟨a, ha⟩ := hbd
  refine ⟨a, b, ?_, hsf, ?_⟩
  · by_contra! hz
    simp [show a = 0 by omega] at ha
    omega
  · rw [← hm, ha]
    ring

theorem powerful_of_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsPowerful (a ^ 2 * b ^ 3) := by
  refine ⟨Nat.mul_pos (pow_pos ha _) (pow_pos hb _), ?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
  · apply dvd_mul_of_dvd_right _ _
    exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
      (pow_dvd_pow b (by decide : 2 ≤ 3))

noncomputable def stride (b : ℕ) : ℝ := b * Real.sqrt b
noncomputable def weight (b : ℕ) : ℝ := (stride b)⁻¹
def Slot (k b a : ℕ) : Prop := (k : ℝ) < a * stride b ∧ (a : ℝ) * stride b < k + 1
def Hit (k b : ℕ) : Prop := ∃ a, Slot k b a

theorem stride_nonneg (b : ℕ) : 0 ≤ stride b := by unfold stride; positivity
theorem stride_sq (b : ℕ) : stride b ^ 2 = (b : ℝ) ^ 3 := by
  rw [stride, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem stride_gt_one {b : ℕ} (hb : 2 ≤ b) : 1 < stride b := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hs : 1 ≤ Real.sqrt (b : ℝ) := (Real.one_le_sqrt).2 (by linarith)
  unfold stride
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (b : ℝ) by positivity)]

theorem slot_iff {k b a : ℕ} :
    Slot k b a ↔ k ^ 2 < a ^ 2 * b ^ 3 ∧ a ^ 2 * b ^ 3 < (k + 1) ^ 2 := by
  have hg : 0 ≤ (a : ℝ) * stride b := mul_nonneg (Nat.cast_nonneg _) (stride_nonneg _)
  have hka : (k : ℝ) < a * stride b ↔ (k : ℝ) ^ 2 < (a : ℝ)^2 * (b : ℝ)^3 := by
    rw [← stride_sq, ← mul_pow, sq_lt_sq₀ (by positivity) hg]
  have hak : (a : ℝ) * stride b < k + 1 ↔ (a : ℝ)^2 * (b : ℝ)^3 < ((k : ℝ) + 1)^2 := by
    rw [← stride_sq, ← mul_pow, sq_lt_sq₀ hg (by positivity)]
  rw [Slot, hka, hak]
  exact_mod_cast Iff.rfl

theorem slot_pos {k b a : ℕ} (h : Slot k b a) : 0 < a := by
  by_contra! hz
  have := h.1
  simp [show a = 0 by omega] at this
  exact (Nat.cast_nonneg k).not_gt this

theorem slot_unique {k b a a' : ℕ} (hb : 2 ≤ b) (h : Slot k b a) (h' : Slot k b a') :
    a = a' := by
  have aux : ∀ {u v : ℕ}, Slot k b u → Slot k b v → u ≤ v := by
    intro u v hu hv
    by_contra! hh
    have hl : (v : ℝ) + 1 ≤ u := by exact_mod_cast hh
    have he := mul_le_mul_of_nonneg_right hl (stride_nonneg b)
    linarith [hu.2, hv.1, stride_gt_one hb, show ((v : ℝ) + 1) * stride b = v * stride b + stride b by ring]
  exact le_antisymm (aux h h') (aux h' h)

theorem core_unique {k a b a' b' : ℕ} (h : Slot k b a) (h' : Slot k b' a')
    (hb : Squarefree b) (hb' : Squarefree b') (he : a^2 * b^3 = a'^2 * b'^3) : b = b' := by
  apply squarefree_part_unique (a := a*b) (b := a'*b') (by
    exact Nat.mul_pos (slot_pos h) (Nat.pos_of_ne_zero hb.ne_zero)) (by
    exact Nat.mul_pos (slot_pos h') (Nat.pos_of_ne_zero hb'.ne_zero)) hb hb'
  nlinarith only [he]

end SquarefullGaps

namespace SquarefullGaps
open OMA.S_oeis_a119242 (IsPowerful)
open Finset Set
open scoped Classical
noncomputable section

theorem gap_card_of_pattern (k : ℕ) (T : Finset ℕ)
    (hT : ∀ b ∈ T, Squarefree b ∧ 2 ≤ b)
    (pattern : ∀ b, Squarefree b → 2 ≤ b → (Hit k b ↔ b ∈ T)) :
    {m : ℕ | k^2 < m ∧ m < (k+1)^2 ∧ IsPowerful m}.ncard = T.card := by
  classical
  let A (b : ℕ) := if h : Hit k b then h.choose else 0
  have hA {b} (h : Hit k b) : Slot k b (A b) := by simpa [A, h] using h.choose_spec
  let f (b : ℕ) := (A b)^2 * b^3
  have hmap (b : ℕ) (hb : b ∈ T) : Slot k b (A b) :=
    hA ((pattern _ (hT b hb).1 (hT b hb).2).2 hb)
  have hf : Set.BijOn f (T : Set ℕ) {m : ℕ | k^2 < m ∧ m < (k+1)^2 ∧ IsPowerful m} := by
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      have hs := hmap b hb
      exact ⟨(slot_iff.mp hs).1, (slot_iff.mp hs).2,
        powerful_of_product (slot_pos hs) (by have := (hT b hb).2; omega)⟩
    · intro b hb c hc eq
      exact core_unique (hmap b hb) (hmap c hc) (hT _ hb).1 (hT _ hc).1 eq
    · intro m hm
      obtain ⟨hl, hu, hp⟩ := hm
      obtain ⟨a,b,ha,hb,rfl⟩ := powerful_representation hp
      have hs : Slot k b a := slot_iff.mpr ⟨hl,hu⟩
      have hb2 : 2 ≤ b := by
        by_contra! small
        have hb1 : b = 1 := by have := hb.ne_zero; omega
        rw [hb1] at hl hu
        simp only [one_pow, mul_one] at hl hu
        have h1 : k < a := by nlinarith only [hl, Nat.zero_le k, Nat.zero_le a]
        have h2 : a < k+1 := by nlinarith only [hu, Nat.zero_le k, Nat.zero_le a]
        omega
      have hit : Hit k b := ⟨a,hs⟩
      exact ⟨b,(pattern _ hb hb2).1 hit, by change (A b)^2*b^3 = _; rw [slot_unique hb2 (hA hit) hs]⟩
  simpa using hf.ncard_eq.symm

/-- Each coefficient determines at most one gap. A hit among the first `N`
gaps uses a positive coefficient at most `⌊N / (b * √b)⌋`. -/
theorem card_hit_bound (N b : ℕ) (hb : 2 ≤ b) :
    (((range N).filter (Hit · b)).card : ℝ) ≤ N * weight b := by
  classical
  let A (k : ℕ) := if h : Hit k b then h.choose else 0
  have hA {k} (h : Hit k b) : Slot k b (A k) := by simpa [A,h] using h.choose_spec
  have hpos := lt_trans zero_lt_one (stride_gt_one hb)
  have hcard : ((range N).filter (Hit · b)).card ≤
      (Finset.Icc 1 ⌊(N : ℝ) * weight b⌋₊).card := by
    apply Finset.card_le_card_of_injOn A
    · intro k hk
      obtain ⟨hkN,hs⟩ := Finset.mem_filter.mp hk
      have hk' : (k:ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_range.mp hkN)
      have hle : (A k : ℝ) ≤ N * weight b := by
        rw [weight, ← div_eq_mul_inv, le_div_iff₀ hpos]
        exact ((hA hs).2.trans_le hk').le
      exact Finset.mem_Icc.mpr ⟨slot_pos (hA hs), Nat.le_floor hle⟩
    · intro k hk l hl hkl
      have h1 := hA (Finset.mem_filter.mp hk).2
      have h2 := hA (Finset.mem_filter.mp hl).2
      rw [Slot] at h1 h2
      rw [hkl] at h1
      have r1 : (k:ℝ) < l+1 := h1.1.trans h2.2
      have r2 : (l:ℝ) < k+1 := h2.1.trans h1.2
      exact_mod_cast (show k=l by
        have t1 : k < l+1 := by exact_mod_cast r1
        have t2 : l < k+1 := by exact_mod_cast r2
        omega)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (stride_nonneg b))))

theorem hit_index_bound {k b N : ℕ} (hk : k < N) (hb : 2 ≤ b) (h : Hit k b) : b ≤ N^2 := by
  obtain ⟨a,hs⟩ := h
  have ha := slot_pos hs
  have h1 : b ≤ b^3 := by
    calc b = b^1 := (pow_one _).symm
       _ ≤ b^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : b^3 ≤ a^2*b^3 := Nat.le_mul_of_pos_left _ (pow_pos ha _)
  exact le_trans (h1.trans h2) ((slot_iff.mp hs).2.le.trans (Nat.pow_le_pow_left hk 2))

end
end SquarefullGaps

/-! The empirical Dirac measure calculation follows Air-crypto's one-dimensional
argument in the checked solution of MathOverflow 233214. The Fourier density
on finite products is David Loeffler's Mathlib formalization. -/

namespace SquarefullGaps
open Finset Set Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ]; simp⟩

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private def empirical (x : ℕ → X) (N : ℕ) : Measure X :=
  ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ range (N+1), Measure.dirac (x k)

private instance (x : ℕ → X) (N : ℕ) : IsProbabilityMeasure (empirical x N) := by
  constructor
  rw [empirical, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, sum_const, card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

private lemma emp_integral (x : ℕ → X) (N : ℕ) (f : X → ℂ) :
    ∫ t, f t ∂(empirical x N) = (∑ k ∈ range (N+1), f (x k)) / (N+1 : ℕ) := by
  rw [empirical, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_eq_div]
  · intro k _
    exact integrable_dirac (by simp)

private lemma emp_value (x : ℕ → X) (N : ℕ) (U : Set X) [DecidablePred (· ∈ U)] :
    ((empirical x N) U).toReal =
      (((range (N+1)).filter fun k => x k ∈ U).card : ℝ) / (N+1 : ℕ) := by
  rw [empirical, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_natCast]

private lemma geom_average (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    Tendsto (fun N : ℕ => (∑ k ∈ range (N+1), z ^ k) / (N+1 : ℕ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound (N : ℕ) : ‖(∑ k ∈ range (N+1), z^k) / (N+1 : ℕ)‖ ≤
      (2 / ‖z-1‖) / (N+1 : ℕ) := by
    rw [geom_sum_eq h1, norm_div, norm_div]
    simp only [Complex.norm_natCast]
    gcongr
    calc ‖z^(N+1) - 1‖ ≤ ‖z^(N+1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hz]; norm_num
  apply squeeze_zero (fun _ => norm_nonneg _) hbound
  have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop ht

variable {ι : Type*} [Fintype ι]

private lemma monomial_orbit (m : ι → ℤ) (x : UnitAddTorus ι) (k : ℕ) :
    UnitAddTorus.mFourier m (k • x) = (UnitAddTorus.mFourier m x) ^ k := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.smul_apply, fourier_apply,
    smul_comm (m _) k, AddCircle.toCircle_nsmul, Circle.coe_pow, ← Finset.prod_pow]

private lemma monomial_integral (m : ι → ℤ) (hm : m ≠ 0) :
    ∫ x : UnitAddTorus ι, UnitAddTorus.mFourier m x = 0 := by
  change (∫ x : ι → UnitAddCircle, ∏ i, fourier (m i) (x i)) = 0
  rw [integral_fintype_prod_volume_eq_prod]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa [funext_iff] using hm
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact integral_eq_zero_of_add_right_eq_neg (g := ((1 / 2 / m i : ℝ) : UnitAddCircle))
    fun t => fourier_add_half_inv_index hi one_pos t

private lemma integral_lipschitz {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] :
    LipschitzWith 1 (fun f : C(Y,ℂ) => ∫ y, f y ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hf : Integrable (fun y => f y) μ := (BoundedContinuousFunction.mkOfCompact f).integrable μ
  have hg : Integrable (fun y => g y) μ := (BoundedContinuousFunction.mkOfCompact g).integrable μ
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← integral_sub hf hg]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f-g‖)
    (f := fun y => f y - g y) (ae_of_all _ fun y => (f-g).norm_coe_le_norm y)

private def orbitProbability (x : UnitAddTorus ι) (N : ℕ) : ProbabilityMeasure (UnitAddTorus ι) :=
  ⟨empirical (fun k : ℕ => k • x) N, inferInstance⟩

private def haarProbability (ι : Type*) [Fintype ι] : ProbabilityMeasure (UnitAddTorus ι) :=
  ⟨volume, inferInstance⟩

private theorem kronecker_weak (x : UnitAddTorus ι)
    (hx : ∀ m : ι → ℤ, m ≠ 0 → UnitAddTorus.mFourier m x ≠ 1) :
    Tendsto (orbitProbability x) atTop (𝓝 (haarProbability ι)) := by
  classical
  let μ := empirical (fun k : ℕ => k • x)
  let I (ν : Measure (UnitAddTorus ι)) (f : C(UnitAddTorus ι, ℂ)) := ∫ y, f y ∂ν
  have hint (ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure ν] (f : C(UnitAddTorus ι, ℂ)) :
      Integrable f ν := (BoundedContinuousFunction.mkOfCompact f).integrable ν
  let S : Submodule ℂ C(UnitAddTorus ι, ℂ) := {
    carrier := {f | Tendsto (fun N => I (μ N) f) atTop (𝓝 (I volume f))}
    zero_mem' := by simp [I]
    add_mem' := by
      intro f g hf hg
      simpa only [Set.mem_ofPred_eq, I, ContinuousMap.add_apply,
        integral_add (hint _ _) (hint _ _)] using hf.add hg
    smul_mem' := by
      intro c f hf
      simpa only [Set.mem_ofPred_eq, I, ContinuousMap.smul_apply, smul_eq_mul,
        integral_const_mul] using hf.const_mul c }
  have hspan : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    change Tendsto _ atTop (𝓝 (∫ y : UnitAddTorus ι, UnitAddTorus.mFourier m y))
    by_cases hm : m = 0
    · subst m; simp [I, UnitAddTorus.mFourier_zero, μ]
    · rw [monomial_integral m hm]
      simpa only [I, μ, emp_integral, monomial_orbit] using
        geom_average (UnitAddTorus.mFourier m x) (by simp only [UnitAddTorus.mFourier, fourier_apply, ContinuousMap.coe_mk,
          norm_prod, Circle.norm_coe, Finset.prod_const_one]) (hx m hm)
  have hclosed : IsClosed (S : Set C(UnitAddTorus ι, ℂ)) :=
    (LipschitzWith.uniformEquicontinuous (fun N => I (μ N)) 1
      (fun N => integral_lipschitz (μ N))).equicontinuous.isClosed_setOfPred_tendsto
      (integral_lipschitz volume).continuous
  have hall : ⊤ ≤ S := by
    rw [← UnitAddTorus.span_mFourier_closure_eq_top]
    exact (Submodule.topologicalClosure_minimal _ hspan hclosed)
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2
  intro f
  exact hall (show f.toContinuousMap ∈ (⊤ : Submodule ℂ C(UnitAddTorus ι, ℂ)) from trivial)

/-- For every nonnegative `c` below the Haar volume of an open set, some
initial segment of the orbit spends more than a fraction `c` in the set. -/
theorem torus_open_visits (x : UnitAddTorus ι)
    (hx : ∀ m : ι → ℤ, m ≠ 0 → UnitAddTorus.mFourier m x ≠ 1)
    (U : Set (UnitAddTorus ι)) (hU : IsOpen U) [DecidablePred (· ∈ U)]
    (c : ℝ) (hc : 0 ≤ c) (hvol : ENNReal.ofReal c < volume U) :
    ∃ N : ℕ, c * (N+1 : ℕ) <
      (((range (N+1)).filter fun k : ℕ => k • x ∈ U).card : ℝ) := by
  by_contra! h
  have hweak := kronecker_weak x hx
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hU
  change volume U ≤ atTop.liminf (fun N : ℕ => empirical (fun k : ℕ => k • x) N U) at hu
  have hle : ∀ N : ℕ, empirical (fun k : ℕ => k • x) N U ≤ ENNReal.ofReal c := by
    intro N
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr
    rw [emp_value, div_le_iff₀ (by positivity)]
    exact h N
  exact hvol.not_ge (hu.trans (Filter.liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hle))))

/-- A rationally nonresonant frequency vector has no nontrivial monomial
equal to one. The sign here matches the upper endpoint test for a square gap. -/
theorem monomial_nonresonance (w : ι → ℝ)
    (hw : ∀ (m : ι → ℤ) (z : ℤ), (∑ i, (m i : ℝ) * w i) = z → m = 0) :
    ∀ m : ι → ℤ, m ≠ 0 →
      UnitAddTorus.mFourier m (fun i => ((-w i : ℝ) : UnitAddCircle)) ≠ 1 := by
  intro m hm he
  let t : ℝ := ∑ i, (m i : ℝ) * w i
  have heq :
      UnitAddTorus.mFourier m (fun i => ((-w i : ℝ) : UnitAddCircle)) =
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * ((-t : ℝ) : ℂ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
      Complex.ofReal_one, div_one, Complex.ofReal_neg]
    rw [← Complex.exp_sum]
    congr 1
    simp only [t, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      mul_neg, Finset.sum_neg_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp (heq.symm.trans he)
  have hnonzero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have htz : ((-t : ℝ) : ℂ) = z := by
    apply mul_left_cancel₀ hnonzero
    simpa [mul_comm] using hz
  have htz' : -t = z := by exact_mod_cast htz
  exact hm (hw m (-z) (by change t = _; push_cast; linarith))

end
end SquarefullGaps

namespace SquarefullGaps
open Finset Filter Set
open scoped Topology
noncomputable section

theorem weight_pos {b : ℕ} (h : 2 ≤ b) : 0 < weight b :=
  inv_pos.mpr ((stride_gt_one h).trans' zero_lt_one)

theorem weight_lt_one {b : ℕ} (h : 2 ≤ b) : weight b < 1 := by
  rw [weight]
  exact inv_lt_one_of_one_lt₀ (stride_gt_one h)

theorem weight_summable : Summable weight := by
  have hs := (Real.summable_nat_rpow_inv (p := (3:ℝ)/2)).mpr (by norm_num)
  apply hs.congr
  intro b
  by_cases hb : b = 0
  · subst b; norm_num [weight,stride,Real.zero_rpow]
  · have hpos : 0 < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    rfl

theorem weight_sqrt {b : ℕ} (hb : 2 ≤ b) : weight b = Real.sqrt b / (b : ℝ)^2 := by
  have hpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hsq := Real.sq_sqrt hpos.le
  have hs := Real.sqrt_pos.2 hpos
  unfold weight stride
  field_simp
  nlinarith only [hsq]

/-- No nonzero integer combination of these frequencies is an integer. -/
theorem weight_nonresonance (s : Finset ℕ) (hs : ∀ b ∈ s, Squarefree b ∧ 2 ≤ b)
    (m : (i : s) → ℤ) (z : ℤ) (h : ∑ i : s, (m i : ℝ) * weight i.val = z) :
    m = 0 := by
  classical
  let v : Option s → SquarefreeIndex
    | none => ⟨1, squarefree_one⟩
    | some i => ⟨i.val, (hs i.val i.property).1⟩
  have hv : Function.Injective v := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have hh : (1:ℕ) = j.val := congrArg Subtype.val he
        have := (hs j j.property).2
        omega
    | some i =>
      cases j with
      | none =>
        have hh : i.val = 1 := congrArg Subtype.val he
        have := (hs i i.property).2
        omega
      | some j => exact congrArg some (Subtype.ext (congrArg (fun x : SquarefreeIndex => x.val) he))
  let c : Option s → ℚ
    | none => -z
    | some i => (m i : ℚ) / (i.val : ℚ)^2
  have hl := squarefree_sqrt_linearIndependent.comp v hv
  have hlin : ∑ j : Option s, c j • (Real.sqrt ((v j).val : ℝ)) = 0 := by
    rw [Fintype.sum_option]
    simp only [v,c,Real.sqrt_one, Nat.cast_one, Algebra.smul_def, map_neg, map_intCast,
      map_div₀, map_pow, map_natCast, mul_one]
    have e : ∑ i : s, (m i : ℝ) / (i.val : ℝ)^2 * Real.sqrt i.val = z := by
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [weight_sqrt (hs i i.property).2]
      ring
    linarith
  funext i
  have hi := (linearIndependent_iff'.1 hl) univ c hlin (.some i) (mem_univ _)
  change (m i : ℚ) / (i.val : ℚ)^2 = 0 at hi
  have hn : (i.val : ℚ) ≠ 0 := by have := (hs i i.property).2; positivity
  have : (m i : ℚ) = 0 := (div_eq_zero_iff.mp hi).resolve_right (pow_ne_zero _ hn)
  exact_mod_cast this

/-- Every finite selection of the prescribed hit and miss intervals has volume
bounded below by the same positive number. -/
theorem positive_pattern_weight (T : Finset ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Finset ℕ, (∀ b ∈ s, 2 ≤ b) →
      δ ≤ ∏ b ∈ s, if b ∈ T then weight b else 1 - weight b := by
  classical
  let f (b : ℕ) : ℝ := if 2 ≤ b then (if b ∈ T then weight b else 1-weight b) else 1
  have hfpos (b : ℕ) : 0 < f b := by
    simp only [f]; split_ifs with h h'
    · exact weight_pos h
    · linarith [weight_lt_one h]
    · norm_num
  have hfle (b : ℕ) : f b ≤ 1 := by
    simp only [f]; split_ifs with h h'
    · exact (weight_lt_one h).le
    · linarith [weight_pos h]
    · rfl
  have hf : Summable (fun b => f b - 1) := by
    apply weight_summable.neg.congr_cofinite
    filter_upwards [T.finite_toSet.eventually_cofinite_notMem,
      (Set.finite_lt_nat 2).eventually_cofinite_notMem] with b hb hb'
    have h2 : 2 ≤ b := by change ¬ b < 2 at hb'; omega
    simp [f, h2, show b ∉ T from hb]
  have hsum : Summable (fun b => Real.log (f b)) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hf
  refine ⟨Real.exp (∑' b, Real.log (f b)), Real.exp_pos _, ?_⟩
  intro s hs
  have hsumle := hsum.neg.sum_le_tsum s (fun b _ => neg_nonneg.mpr (Real.log_nonpos (hfpos b).le (hfle b)))
  have he : (∑' b, Real.log (f b)) ≤ ∑ b ∈ s, Real.log (f b) := by
    simpa only [Finset.sum_neg_distrib, tsum_neg, neg_le_neg_iff] using hsumle
  calc
    _ ≤ Real.exp (∑ b ∈ s, Real.log (f b)) := Real.exp_le_exp.mpr he
    _ = ∏ b ∈ s, f b := by simp only [Real.exp_sum, Real.exp_log (hfpos _)]
    _ = _ := Finset.prod_congr rfl (fun b hb => by simp [f, hs b hb])

end
end SquarefullGaps

namespace SquarefullGaps
open Finset Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

private def arc (l r : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioo l r

private theorem arc_open (l r : ℝ) : IsOpen (arc l r) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

private theorem arc_volume {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) :
    volume (arc l r) = ENNReal.ofReal (r-l) := by
  rw [AddCircle.add_projection_respects_measure 1 0 (arc_open _ _).measurableSet]
  convert Real.volume_Ioo (a := l) (b := r) using 2
  ext y
  constructor
  · rintro ⟨⟨u,hu,he⟩,hy⟩
    have hu' : u ∈ Ioc 0 (0+1 : ℝ) := ⟨hl.trans_lt hu.1, by linarith [hu.2]⟩
    have : u=y := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1:ℝ)) hu' hy).mp he
    simpa [← this] using hu
  · intro hy
    exact ⟨⟨y,hy,rfl⟩,hl.trans_lt hy.1,by linarith [hy.2]⟩

private theorem arc_integer {k : ℕ} {w l r : ℝ}
    (h : ((-(k:ℝ)*w : ℝ) : UnitAddCircle) ∈ arc l r) :
    ∃ z : ℤ, l < (z : ℝ) - k*w ∧ (z : ℝ)-k*w < r := by
  obtain ⟨y,hy,he⟩ := h
  have h0 : ((y - (-(k:ℝ)*w) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, he, sub_self]
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  simp only [zsmul_eq_mul, mul_one] at hz
  exact ⟨z, by linarith [hy.1], by linarith [hy.2]⟩

private theorem slot_scaled {k b a : ℕ} (hb : 2 ≤ b) :
    Slot k b a ↔ (k : ℝ)*weight b < a ∧ (a:ℝ) < (k+1 : ℝ)*weight b := by
  have hs : 0 < stride b := zero_lt_one.trans (stride_gt_one hb)
  simp only [Slot, weight, ← div_eq_mul_inv, div_lt_iff₀ hs, lt_div_iff₀ hs]

private theorem hit_of_arc {k b : ℕ} (hb : 2 ≤ b)
    (h : ((-(k:ℝ)*weight b : ℝ) : UnitAddCircle) ∈ arc 0 (weight b)) : Hit k b := by
  obtain ⟨z,hz1,hz2⟩ := arc_integer h
  have hk0 : 0 ≤ (k:ℝ)*weight b := mul_nonneg (Nat.cast_nonneg _) (weight_pos hb).le
  have hz : 0 ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by linarith)
  refine ⟨z.toNat,(slot_scaled hb).2 ?_⟩
  have e : (z.toNat : ℝ) = z := by exact_mod_cast (Int.toNat_of_nonneg hz)
  rw [e]
  constructor <;> linarith

private theorem not_hit_of_arc {k b : ℕ} (hb : 2 ≤ b)
    (h : ((-(k:ℝ)*weight b : ℝ) : UnitAddCircle) ∈ arc (weight b) 1) : ¬ Hit k b := by
  obtain ⟨z,hz1,hz2⟩ := arc_integer h
  rintro ⟨a,ha⟩
  obtain ⟨h1,h2⟩ := (slot_scaled hb).1 ha
  have h₁ : (a : ℤ) < z := by exact_mod_cast (show (a : ℝ) < z by linarith)
  have h₂ : z < (a : ℤ)+1 := by exact_mod_cast (show (z : ℝ) < a+1 by linarith)
  omega

def boxVisits (T s : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (range N).filter fun k => (∀ b ∈ s, (Hit k b ↔ b ∈ T))

/-- A finite hit/miss pattern has at least the Haar volume of its open box
as an upper limiting frequency. -/
theorem many_box_visits (T s : Finset ℕ) (hs : ∀ b ∈ s, Squarefree b ∧ 2 ≤ b)
    (c : ℝ) (hc : 0 ≤ c)
    (hvol : c < ∏ b ∈ s, if b ∈ T then weight b else 1-weight b) :
    ∃ N : ℕ, c * (N+1 : ℕ) < ((boxVisits T s (N+1)).card : ℝ) := by
  classical
  let l (b : ℕ) : ℝ := if b ∈ T then 0 else weight b
  let r (b : ℕ) : ℝ := if b ∈ T then weight b else 1
  let U : Set (UnitAddTorus s) := Set.univ.pi (fun b : s => arc (l b) (r b))
  let x : UnitAddTorus s := fun b => ((-weight b.val : ℝ) : UnitAddCircle)
  have hop : IsOpen U := isOpen_set_pi Set.finite_univ fun b _ => arc_open _ _
  have hv : volume U = ENNReal.ofReal (∏ b ∈ s, if b ∈ T then weight b else 1-weight b) := by
    change (Measure.pi (fun _ : s => (volume : Measure UnitAddCircle))) _ = _
    rw [Measure.pi_pi]
    rw [← Finset.prod_coe_sort s]
    rw [ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro b _
      have hw₀ := (weight_pos (hs b b.property).2).le
      have hw₁ := (weight_lt_one (hs b b.property).2).le
      by_cases ht : b.val ∈ T
      · simpa [l,r,ht] using arc_volume (l := 0) (r := weight b) (by rfl) hw₁
      · simpa [l,r,ht] using arc_volume (l := weight b) (r := 1) hw₀ (by rfl)
    · intro b _
      by_cases ht : b.val ∈ T <;> simp [ht, (weight_pos (hs b b.property).2).le,
        sub_nonneg.mpr (weight_lt_one (hs b b.property).2).le]
  have hn := monomial_nonresonance (fun i : s => weight i.val) (weight_nonresonance s hs)
  have hpos := (ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hvol)).2 hvol
  obtain ⟨N,hN⟩ := torus_open_visits x hn U hop c hc (hv ▸ hpos)
  refine ⟨N, hN.trans_le (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro k hk
  obtain ⟨hkN,hku⟩ := Finset.mem_filter.mp hk
  apply Finset.mem_filter.mpr
  refine ⟨hkN, ?_⟩
  intro b hb
  let i : s := ⟨b,hb⟩
  have hk' := hku i (Set.mem_univ i)
  have eq : (k • x) i = ((-(k : ℝ)*weight b : ℝ) : UnitAddCircle) := by
    change k • ((-weight b : ℝ) : UnitAddCircle) = _
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    ring
  rw [eq] at hk'
  have hb2 := (hs b hb).2
  by_cases ht : b ∈ T
  · simpa [ht] using hit_of_arc hb2 (by simpa [l,r,i,ht] using hk')
  · simpa [ht] using not_hit_of_arc hb2 (by simpa [l,r,i,ht] using hk')

end
end SquarefullGaps

/-! The square-gap theorem of P. Shiu (1980), in the existence form recorded
in OEIS A119242. The formulation and the definition of powerful integers were
contributed to the catalogue by @jarrettbranch. -/

namespace SquarefullGaps
open Finset Set Filter
open scoped Topology Classical
noncomputable section

private theorem positive_gap {k b : ℕ} (hb : 2 ≤ b) (hit : Hit k b) : 1 ≤ k := by
  obtain ⟨a,ha⟩ := hit
  by_contra! hk
  have he : k = 0 := by omega
  have hu := (slot_iff.mp ha).2
  have hpos := slot_pos ha
  have h1 : 1 ≤ a^2*b^3 := Nat.mul_pos (pow_pos hpos _) (pow_pos (by omega) _)
  simp [he] at hu
  omega

theorem shiu_gap (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧
    {m : ℕ | k^2 < m ∧ m < (k+1)^2 ∧ OMA.S_oeis_a119242.IsPowerful m}.ncard = n := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1,by decide, ?_⟩
    have h := gap_card_of_pattern 1 ∅ (by simp) (by
      intro b _ hb
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨a,ha⟩
      have h1 := slot_pos ha
      have h2 := (slot_iff.mp ha).2
      have hb3 : 2^3 ≤ b^3 := Nat.pow_le_pow_left hb 3
      have ha2 : b^3 ≤ a^2*b^3 := Nat.le_mul_of_pos_left _ (pow_pos h1 _)
      omega)
    simpa using h
  obtain ⟨T, hprimes, hcard⟩ := (Nat.infinite_setOfPred_prime).exists_subset_card_eq n
  have hT (b) (hb : b ∈ T) : Squarefree b ∧ 2 ≤ b := ⟨(hprimes hb).squarefree,(hprimes hb).two_le⟩
  obtain ⟨δ,hδ,hvol⟩ := positive_pattern_weight T
  have hc : 0 < δ/2 := half_pos hδ
  obtain ⟨F,hF⟩ := weight_summable.vanishing (Iio_mem_nhds hc)
  -- Prescribe the desired parts in `T` and exclude every other relevant part in `F`.
  let s := T ∪ F.filter (fun b => Squarefree b ∧ 2 ≤ b)
  have hs (b) (hb : b ∈ s) : Squarefree b ∧ 2 ≤ b := by
    rcases Finset.mem_union.mp hb with ht | hf
    · exact hT b ht
    · exact (Finset.mem_filter.mp hf).2
  have hTs : T ⊆ s := Finset.subset_union_left
  obtain ⟨N,hvis⟩ := many_box_visits T s hs (δ/2) hc.le
    ((half_lt_self hδ).trans_le (hvol s (fun b hb => (hs b hb).2)))
  let t := ((range ((N+1)^2+1)).filter (fun b => Squarefree b ∧ 2 ≤ b)) \ s
  have hdisj : Disjoint t F := by
    rw [Finset.disjoint_left]
    intro b hb hf
    obtain ⟨hfilt,hns⟩ := Finset.mem_sdiff.mp hb
    exact hns (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf,(Finset.mem_filter.mp hfilt).2⟩))
  have htail : ∑ b ∈ t, weight b < δ/2 := hF t hdisj
  -- Among the finite-pattern visits, discard gaps hit by any remaining squarefree part.
  let hits (b : ℕ) := (range (N+1)).filter (Hit · b)
  let dirty := t.biUnion hits
  have hbad : (dirty.card : ℝ) ≤ ((N+1 : ℕ) : ℝ) * ∑ b ∈ t, weight b := by
    calc
      _ ≤ ((∑ b ∈ t, (hits b).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := t) (t := hits))
      _ = ∑ b ∈ t, ((hits b).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ b ∈ t, ((N+1 : ℕ) : ℝ) * weight b := by
        apply Finset.sum_le_sum
        intro b hb
        exact card_hit_bound (N+1) b ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2).2
      _ = _ := (Finset.mul_sum ..).symm
  have hlt : dirty.card < (boxVisits T s (N+1)).card := by
    have he := hbad.trans_lt (mul_lt_mul_of_pos_left htail (show (0:ℝ) < (N+1 : ℕ) by positivity))
    apply Nat.cast_lt (α := ℝ) |>.mp
    exact he.trans (by simpa only [mul_comm (δ/2)] using hvis)
  obtain ⟨k,hvisit,hclean⟩ := Finset.not_subset.mp (fun h => hlt.not_ge (Finset.card_le_card h))
  obtain ⟨hkr,localPattern⟩ := Finset.mem_filter.mp hvisit
  have pattern (b) (hb : Squarefree b) (hb2 : 2 ≤ b) : (Hit k b ↔ b ∈ T) := by
    by_cases hbs : b ∈ s
    · exact localPattern b hbs
    · have hbt : b ∉ T := fun h => hbs (hTs h)
      refine ⟨?_,fun h => False.elim (hbt h)⟩
      intro hit
      have bound := hit_index_bound (Finset.mem_range.mp hkr) hb2 hit
      have hbin : b ∈ t := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hb,hb2⟩,hbs⟩
      exact False.elim (hclean (Finset.mem_biUnion.mpr ⟨b,hbin,Finset.mem_filter.mpr ⟨hkr,hit⟩⟩))
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  exact ⟨k,positive_gap (hT b hb).2 ((pattern b (hT b hb).1 (hT b hb).2).2 hb),
    (gap_card_of_pattern k T hT pattern).trans hcard⟩

end
end SquarefullGaps

theorem OMA.solution : type_of% @OMA.S_oeis_a119242.main := SquarefullGaps.shiu_gap
