import OMAStatements.S_mo_429251

-- Problem: mo-429251
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The factorization method follows Mei-Chu Chang, Factorization in generalized
-- arithmetic progressions, GAFA 13 (2003), and her Appendix on arithmetic
-- progressions in multiplicative groups, Theorem 1.
-- The specialization follows Terry Tao, Hilbert's Fifth Problem and Related Topics, §2.9.

open scoped BigOperators

namespace MO429251

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def progression (n : ℕ) (v : Fin 3 → Plane) : Set Plane :=
  Set.range (fun a : Fin 3 → Fin (n + 1) => ∑ i : Fin 3, ((a i).val : ℝ) • v i)

theorem progression_finite (n : ℕ) (v : Fin 3 → Plane) : (progression n v).Finite :=
  Set.finite_range _

/-- Move from Euclidean coordinates to the complex plane. -/
def asComplex : Plane →ₗ[ℝ] ℂ where
  toFun x := ⟨x.ofLp 0, x.ofLp 1⟩
  map_add' x y := by apply Complex.ext <;> rfl
  map_smul' t x := by apply Complex.ext <;> simp

theorem asComplex_injective : Function.Injective asComplex := by
  intro x y h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem normSq_asComplex (x : Plane) : Complex.normSq (asComplex x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change x.ofLp 0 * x.ofLp 0 + x.ofLp 1 * x.ofLp 1 = _
  simp [Real.norm_eq_abs, pow_two]

theorem on_sphere_mul_conj (x c : Plane) (r : ℝ) (hr : r ≠ 0)
    (hx : x ∈ Metric.sphere c r) :
    let z := asComplex (x - c) / (r : ℂ)
    z * starRingEnd ℂ z = 1 := by
  have hn : ‖x - c‖ = r := (dist_eq_norm x c).symm.trans (Metric.mem_sphere.mp hx)
  dsimp
  rw [Complex.mul_conj, map_div₀, normSq_asComplex, hn, Complex.normSq_ofReal]
  norm_cast
  simp [pow_two, hr]

end MO429251

open scoped BigOperators
open Filter Polynomial

namespace MO429251

private noncomputable abbrev hfilter : Filter ℕ := (hyperfilter ℕ).toFilter
private noncomputable abbrev GermC := Germ hfilter ℂ

private noncomputable def gmk : (ℕ → ℂ) →+* GermC := Germ.coeRingHom hfilter

private theorem gmk_surj : Function.Surjective gmk := by
  intro x
  induction x using Germ.inductionOn with
  | h f => exact ⟨f, rfl⟩

private theorem gmk_eq {a b : ℕ → ℂ} : gmk a = gmk b ↔ ∀ᶠ i in hfilter, a i = b i :=
  Germ.coe_eq

private theorem germC_algClosed : IsAlgClosed GermC := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  have hl : p ∈ Polynomial.lifts gmk :=
    (Polynomial.lifts_iff_coeff_lifts (f := gmk) p).mpr fun j => gmk_surj (p.coeff j)
  obtain ⟨q, hq, hqd, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  have hroot (i : ℕ) : ∃ x : ℂ, (q.map (Pi.evalRingHom (fun _ : ℕ => ℂ) i)).IsRoot x := by
    apply IsAlgClosed.exists_root
    rw [hqm.degree_map, hqd]
    exact (degree_pos_of_irreducible hi).ne'
  choose f hf using hroot
  refine ⟨gmk f, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom]
  exact gmk_eq.mpr (Eventually.of_forall fun i => by
    have hi := (hf i).eq_zero
    rw [Polynomial.eval_map] at hi
    change q.eval f i = 0
    rw [← show Pi.evalRingHom (fun _ : ℕ => ℂ) i (q.eval f) = q.eval f i from rfl,
      ← Polynomial.eval₂_hom]
    exact hi)

private def boundedZ (B : ℕ → ℕ) (hB : ∀ i, 2 ≤ B i) : Subring GermC where
  carrier := {z | ∃ a : ℕ → ℤ, gmk (fun i => (a i : ℂ)) = z ∧
    ∃ k : ℕ, ∀ i, (a i).natAbs ≤ B i ^ k}
  zero_mem' := ⟨0, by rw [← gmk.map_zero]; congr 1; funext i; simp, 0, by simp⟩
  one_mem' := ⟨1, by rw [← gmk.map_one]; congr 1; funext i; simp, 0, by simp⟩
  neg_mem' := by
    rintro z ⟨a, rfl, k, hk⟩
    refine ⟨-a, ?_, k, by simpa⟩
    rw [← gmk.map_neg]
    congr 1
    funext i
    simp
  add_mem' := by
    rintro z w ⟨a, rfl, k, hk⟩ ⟨b, rfl, l, hl⟩
    refine ⟨a + b, ?_, max k l + 1, fun i => ?_⟩
    · rw [← gmk.map_add]
      congr 1
      funext i
      simp
    · have hBi := hB i
      have hki := (hk i).trans (Nat.pow_le_pow_right (by omega) (le_max_left k l))
      have hli := (hl i).trans (Nat.pow_le_pow_right (by omega) (le_max_right k l))
      change (a i + b i).natAbs ≤ _
      calc
        _ ≤ (a i).natAbs + (b i).natAbs := Int.natAbs_add_le _ _
        _ ≤ B i ^ max k l + B i ^ max k l := Nat.add_le_add hki hli
        _ = B i ^ max k l * 2 := by omega
        _ ≤ B i ^ (max k l + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (hB i)
  mul_mem' := by
    rintro z w ⟨a, rfl, k, hk⟩ ⟨b, rfl, l, hl⟩
    refine ⟨a * b, ?_, k + l, fun i => ?_⟩
    · rw [← gmk.map_mul]
      congr 1
      funext i
      simp
    · change (a i * b i).natAbs ≤ _
      rw [Int.natAbs_mul, pow_add]
      exact Nat.mul_le_mul (hk i) (hl i)

private theorem simultaneousIntegral {S E : Type*} [CommRing S] [IsDomain S] [Field E]
    [Algebra S E] [FaithfulSMul S E] {β : Type*} [Fintype β] (x : β → E)
    [Algebra (FractionRing S) E] [IsScalarTower S (FractionRing S) E]
    (hx : ∀ i, IsIntegral (FractionRing S) (x i)) :
    ∃ d : S, d ≠ 0 ∧ ∀ i, IsIntegral S (algebraMap S E d * x i) := by
  classical
  choose ds hds using fun i =>
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors S) (x i) (hx i)
  refine ⟨∏ i, (ds i : S), Finset.prod_ne_zero_iff.mpr fun i _ => ?_, fun i => ?_⟩
  · exact (mem_nonZeroDivisors_iff_ne_zero.mp (ds i).2)
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc]
    apply (isIntegral_algebraMap : IsIntegral S (algebraMap S E _)).mul
    simpa [Submonoid.smul_def, Algebra.smul_def] using hds i

private theorem exists_integral_solution {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsAlgClosed E] {β ι : Type*} [Finite β] (q : ι → MvPolynomial β F)
    (x : β → E) (hx : ∀ i, MvPolynomial.aeval x (q i) = 0) :
    ∃ y : β → E, (∀ i, MvPolynomial.aeval y (q i) = 0) ∧ ∀ j, IsIntegral F (y j) := by
  let I : Ideal (MvPolynomial β F) := Ideal.span (Set.range q)
  have hI : I ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := Ideal.span_le.mpr
    (by rintro _ ⟨i, rfl⟩; exact hx i)
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I
    (ne_top_of_le_ne_top (RingHom.ker_ne_top _) hI)
  let : IsAlgClosed (algebraicClosure F E) := IsAlgClosure.isAlgClosed F
  obtain ⟨y, hy⟩ :=
    MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (algebraicClosure F E) hJ
  let emb := (algebraicClosure F E).val
  refine ⟨fun j => emb (y j), fun i => ?_, fun j => (y j).2⟩
  have h : MvPolynomial.aeval y (q i) = 0 := by
    have hi := hIJ (Ideal.subset_span (Set.mem_range_self i))
    rw [hy, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hi
    exact hi
  simpa only [MvPolynomial.comp_aeval_apply, map_zero] using congrArg emb h

private theorem bounded_monic_lift (B : ℕ → ℕ) (hB : ∀ i, 2 ≤ B i)
    (p : Polynomial (boundedZ B hB)) (hp : p.Monic) (w : ℕ → ℂ)
    (hw : p.eval₂ (algebraMap (boundedZ B hB) GermC) (gmk w) = 0) :
    ∃ k : ℕ, ∀ᶠ t in hfilter, ∃ q : Polynomial ℤ, q.Monic ∧ q.natDegree ≤ k ∧
      (∀ j, (q.coeff j).natAbs ≤ B t ^ k) ∧ q.eval₂ (Int.castRingHom ℂ) (w t) = 0 := by
  classical
  let d := p.natDegree
  have hs (j : Fin d) : ∃ a : ℕ → ℤ,
      gmk (fun i => (a i : ℂ)) = (p.coeff j : GermC) ∧
      ∃ k : ℕ, ∀ i, (a i).natAbs ≤ B i ^ k := (p.coeff j).2
  choose a ha e he using hs
  let k := max d (Finset.univ.sup e)
  have hk (j : Fin d) : e j ≤ k := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  let q (t : ℕ) : ℤ[X] := X ^ d + ∑ j : Fin d, C (a j t) * X ^ (j : ℕ)
  have hqmon (t : ℕ) : (q t).Monic := monic_X_pow_add (by exact degree_sum_fin_lt _)
  have hqdeg (t : ℕ) : (q t).natDegree = d := by
    refine le_antisymm ?_ ?_
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [q, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
        Polynomial.coeff_X_pow, fun j : Fin d => j.isLt.ne']
  have hcoeff (t j : ℕ) : ((q t).coeff j).natAbs ≤ B t ^ k := by
    have hBt : 0 < B t := by have := hB t; omega
    by_cases hj : j < d
    · let j' : Fin d := ⟨j, hj⟩
      have heq : (q t).coeff j = a j' t := by
        simp only [q, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, if_neg (by omega : j ≠ d), zero_add, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single j']
        · simp [j']
        · intro b _ hb
          exact if_neg (fun h => hb (Fin.ext h.symm))
        · simp
      rw [heq]
      exact (he j' t).trans (Nat.pow_le_pow_right hBt (hk j'))
    · by_cases heq : j = d
      · rw [heq, ← hqdeg t, Polynomial.coeff_natDegree, (hqmon t).leadingCoeff]
        simpa using Nat.one_le_pow k _ hBt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hqdeg t]; omega)]
        exact Nat.zero_le _
  have heav : ∀ᶠ t in hfilter, (q t).eval₂ (Int.castRingHom ℂ) (w t) = 0 := by
    have heq : gmk (fun t => (q t).eval₂ (Int.castRingHom ℂ) (w t)) =
        p.eval₂ (algebraMap (boundedZ B hB) GermC) (gmk w) := by
      have hp' : p = X ^ d + ∑ j : Fin d, C (p.coeff j) * X ^ (j : ℕ) := by
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => C (p.coeff j) * X ^ j)]
        exact hp.as_sum
      conv_rhs => rw [hp']
      simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change gmk (fun t => w t ^ d + ∑ j : Fin d, (a j t : ℂ) * w t ^ (j : ℕ)) = _
      have ht : (fun t => w t ^ d +
          ∑ j : Fin d, (a j t : ℂ) * w t ^ (j : ℕ)) =
          w ^ d + ∑ j : Fin d, (fun t => (a j t : ℂ)) * w ^ (j : ℕ) := by
        funext t
        simp [Finset.sum_apply]
      rw [ht, map_add, map_pow, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, map_pow, ha j]
      rfl
    exact gmk_eq.mp (heq.trans (hw.trans gmk.map_zero.symm))
  exact ⟨k, heav.mono fun t ht => ⟨q t, hqmon t, (hqdeg t).le.trans (le_max_left _ _),
    hcoeff t, ht⟩⟩

def templateEval {R : Type*} [CommRing R] {α β : Type*} (p : MvPolynomial (α ⊕ β) ℤ)
    (c : α → R) (x : β → R) : R :=
  p.eval₂ (Int.castRingHom R) (Sum.elim c x)

theorem map_templateEval {R T : Type*} [CommRing R] [CommRing T] {α β : Type*}
    (f : R →+* T) (p : MvPolynomial (α ⊕ β) ℤ) (c : α → R) (x : β → R) :
    f (templateEval p c x) = templateEval p (fun j => f (c j)) (fun j => f (x j)) := by
  unfold templateEval
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · ext z; simp
  · funext j
    cases j <;> rfl

private noncomputable def templatePolynomial {F : Type*} [Field F] {α β : Type*}
    (p : MvPolynomial (α ⊕ β) ℤ) (c : α → F) : MvPolynomial β F :=
  p.eval₂ ((MvPolynomial.C : F →+* MvPolynomial β F).comp (Int.castRingHom F))
    (Sum.elim (fun j => MvPolynomial.C (c j)) MvPolynomial.X)

private theorem aeval_templatePolynomial {F E : Type*} [Field F] [Field E] [Algebra F E]
    {α β : Type*} (p : MvPolynomial (α ⊕ β) ℤ) (c : α → F) (x : β → E) :
    MvPolynomial.aeval x (templatePolynomial p c) =
      templateEval p (fun j => algebraMap F E (c j)) x := by
  unfold templatePolynomial templateEval
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.hom_eval₂]
  congr 1
  · ext z
    simp
  · funext j
    cases j <;> simp

private theorem templateEval_germ {α β : Type*} (p : MvPolynomial (α ⊕ β) ℤ)
    (c : α → ℕ → ℂ) (x : β → ℕ → ℂ) :
    templateEval p (fun j => gmk (c j)) (fun j => gmk (x j)) =
      gmk (fun i => templateEval p (fun j => c j i) (fun j => x j i)) := by
  rw [← map_templateEval]
  congr 1
  funext i
  exact map_templateEval (Pi.evalRingHom (fun _ : ℕ => ℂ) i) p c x

/-- For fixed polynomial templates, integral input parameters of height at most `B`
give a solution with bounded degrees and polynomially bounded scaled coefficients. -/
theorem bounded_specialization {α β ι : Type*} [Fintype β] [Finite ι]
    (p : ι → MvPolynomial (α ⊕ β) ℤ) :
    ∃ k : ℕ, ∀ (B : ℕ), 2 ≤ B → ∀ (c : α → ℤ), (∀ j, (c j).natAbs ≤ B) →
      (∃ x : β → ℂ, ∀ i, templateEval (p i) (fun j => (c j : ℂ)) x = 0) →
      ∃ (x : β → ℂ) (d : ℤ), d ≠ 0 ∧ d.natAbs ≤ B ^ k ∧
        (∀ i, templateEval (p i) (fun j => (c j : ℂ)) x = 0) ∧
        ∀ j, ∃ q : ℤ[X], q.Monic ∧ q.natDegree ≤ k ∧
          (∀ l, (q.coeff l).natAbs ≤ B ^ k) ∧
          q.eval₂ (Int.castRingHom ℂ) ((d : ℂ) * x j) = 0 := by
  classical
  by_contra! hn
  choose B hB c hc hsol hbad using hn
  choose xs hxs using hsol
  let S := boundedZ B hB
  let F := FractionRing S
  let : Algebra F GermC := FractionRing.liftAlgebra S GermC
  let : IsScalarTower S F GermC := FractionRing.isScalarTower_liftAlgebra S GermC
  let : IsAlgClosed GermC := germC_algClosed
  let g (j : α) : S := ⟨gmk (fun t => (c t j : ℂ)), fun t => c t j, rfl, 1,
    fun t => by simpa using hc t j⟩
  let ps (i : ι) : MvPolynomial β F :=
    templatePolynomial (p i) (fun j => algebraMap S F (g j))
  have hx (i : ι) : MvPolynomial.aeval (fun j => gmk (fun t => xs t j)) (ps i) = 0 := by
    unfold ps
    rw [aeval_templatePolynomial]
    simp only [← IsScalarTower.algebraMap_apply]
    change templateEval (p i) (fun j => gmk (fun t => (c t j : ℂ)))
      (fun j => gmk (fun t => xs t j)) = 0
    rw [templateEval_germ]
    exact gmk_eq.mpr (Eventually.of_forall fun t => hxs t i)
  obtain ⟨x, hx, hxi⟩ := exists_integral_solution ps _ hx
  obtain ⟨d, hd, hdx⟩ := simultaneousIntegral (S := S) x hxi
  obtain ⟨z, hz, k, hk⟩ := d.2
  choose y hy using fun j => gmk_surj (x j)
  have hz0 : ∀ᶠ t in hfilter, z t ≠ 0 := by
    apply (Ultrafilter.eventually_not).2
    intro h
    apply hd
    apply Subtype.ext
    rw [← hz]
    exact gmk_eq.mpr (h.mono fun t ht => by simp [ht])
  have hev : ∀ᶠ t in hfilter, ∀ i, templateEval (p i) (fun j => (c t j : ℂ)) (y · t) = 0 := by
    apply eventually_all.mpr
    intro i
    have hi := hx i
    unfold ps at hi
    rw [aeval_templatePolynomial] at hi
    simp only [← IsScalarTower.algebraMap_apply] at hi
    rw [show x = fun j => gmk (y j) from funext fun j => (hy j).symm] at hi
    change templateEval (p i) (fun j => gmk (fun t => (c t j : ℂ)))
      (fun j => gmk (y j)) = 0 at hi
    rw [templateEval_germ] at hi
    exact gmk_eq.mp (hi.trans gmk.map_zero.symm)
  choose q hqmon hqzero using hdx
  have hb (j : β) := bounded_monic_lift B hB (q j) (hqmon j)
    (fun t => (z t : ℂ) * y j t) (by
      have hh := hqzero j
      change Polynomial.eval₂ (algebraMap S GermC) ((d : GermC) * x j) (q j) = 0 at hh
      rw [← hz, ← hy j, ← map_mul] at hh
      exact hh)
  choose e he using hb
  let l := max k (Finset.univ.sup e)
  have hle (j : β) : e j ≤ l := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  have ht : ∀ᶠ t : ℕ in hfilter, l ≤ t := Nat.hyperfilter_le_atTop (eventually_ge_atTop l)
  obtain ⟨t, ht, hzt, hst, hqt⟩ := (ht.and (hz0.and (hev.and (eventually_all.mpr he)))).exists
  have htB : 0 < B t := by have := hB t; omega
  obtain ⟨j, hj⟩ := hbad t (y · t) (z t) hzt
    ((hk t).trans (Nat.pow_le_pow_right htB ((le_max_left _ _).trans ht))) hst
  obtain ⟨q', hq'm, hq'd, hq'c, hq'z⟩ := hqt j
  exact hj q' hq'm (hq'd.trans ((hle j).trans ht))
    (fun s => (hq'c s).trans (Nat.pow_le_pow_right htB ((hle j).trans ht))) hq'z

end MO429251

open scoped BigOperators
open Finset

namespace MO429251

def intLin {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (a : ι → ℤ) (x : ι → R) : R :=
  ∑ i, (a i : R) * x i

def ratLin {ι : Type*} [Fintype ι] (x : ι → ℂ) : (ι → ℚ) →ₗ[ℚ] ℂ where
  toFun a := ∑ i, (a i : ℂ) * x i
  map_add' a b := by
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp [Pi.smul_apply, Rat.smul_def, mul_assoc, Finset.mul_sum]

@[simp] theorem ratLin_int {ι : Type*} [Fintype ι] (a : ι → ℤ) (x : ι → ℂ) :
    ratLin x (fun i => (a i : ℚ)) = intLin a x := by simp [ratLin, intLin]

@[simp] theorem intLin_map {R T : Type*} [CommRing R] [CommRing T]
    {ι : Type*} [Fintype ι] (f : R →+* T) (a : ι → ℤ) (x : ι → R) :
    f (intLin a x) = intLin a (fun i => f (x i)) := by simp [intLin]

theorem intLin_mul_const {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (x : ι → R) (d : R) :
    intLin a (fun i => d * x i) = d * intLin a x := by
  simp only [intLin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem intLin_sub_left {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a b : ι → ℤ) (x : ι → R) :
    intLin (fun i => a i - b i) x = intLin a x - intLin b x := by
  simp [intLin, sub_mul, Finset.sum_sub_distrib]

private def directions {α V : Type*} [AddCommGroup V] [Module ℚ V]
    (w : α → V) (s : Finset α) : Submodule ℚ V :=
  Submodule.span ℚ (Set.image2 (fun a b => w a - w b) (s : Set α) (s : Set α))

/-- A bounded family of values separating each pair gives a cardinal bound in finite dimension. -/
theorem card_le_pow_of_linear_tests {α V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (w : α → V) (s : Finset α) (T : ℝ) (hT : 1 ≤ T)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      ∃ f : V →ₗ[ℚ] ℂ, f (w a) ≠ f (w b) ∧ ((s.image (f ∘ w)).card : ℝ) ≤ T) :
    (s.card : ℝ) ≤ T ^ Module.finrank ℚ V := by
  classical
  have main (m : ℕ) : ∀ s : Finset α,
      Module.finrank ℚ (directions w s) = m →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        ∃ f : V →ₗ[ℚ] ℂ, f (w a) ≠ f (w b) ∧ ((s.image (f ∘ w)).card : ℝ) ≤ T) →
      (s.card : ℝ) ≤ T ^ m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hm hs
      by_cases hc : s.card ≤ 1
      · exact (show (s.card : ℝ) ≤ 1 by exact_mod_cast hc).trans (one_le_pow₀ hT)
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_not_ge hc)
      obtain ⟨f, hf, hfc⟩ := hs a ha b hb hab
      let y (z : ℂ) := s.filter (fun a => f (w a) = z)
      have hz (z : ℂ) : directions w (y z) ≤ directions w s ⊓ LinearMap.ker f := by
        refine Submodule.span_le.mpr ?_
        rintro x ⟨u, hu, v, hv, rfl⟩
        have hu' := Finset.mem_filter.mp (show u ∈ y z from hu)
        have hv' := Finset.mem_filter.mp (show v ∈ y z from hv)
        refine ⟨Submodule.subset_span ⟨u, hu'.1, v, hv'.1, rfl⟩, ?_⟩
        change w u - w v ∈ LinearMap.ker f
        rw [LinearMap.mem_ker, map_sub, hu'.2, hv'.2, sub_self]
      have hlt (z : ℂ) : Module.finrank ℚ (directions w (y z)) < m := by
        rw [← hm]
        apply Submodule.finrank_lt_finrank_of_lt
        apply lt_of_le_of_ne ((hz z).trans inf_le_left)
        intro h'
        have hmemb : w a - w b ∈ directions w s := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
        rw [← h'] at hmemb
        have hzero : w a - w b ∈ LinearMap.ker f := (hz z hmemb).2
        exact hf (sub_eq_zero.mp (by simpa only [map_sub] using LinearMap.mem_ker.mp hzero))
      have hmpos : 0 < m := (Nat.zero_le _).trans_lt (hlt 0)
      have hcy (z : ℂ) : ((y z).card : ℝ) ≤ T ^ (m - 1) := by
        refine (ih _ (hlt z) (y z) rfl ?_).trans
          (pow_le_pow_right₀ hT (Nat.le_pred_of_lt (hlt z)))
        intro u hu v hv huv
        obtain ⟨g, hg, hgi⟩ := hs u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
        exact ⟨g, hg, (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image
          (Finset.filter_subset _ _)))).trans hgi⟩
      calc
        (s.card : ℝ) = ∑ z ∈ s.image (f ∘ w), ((y z).card : ℝ) := by
          exact_mod_cast (Finset.card_eq_sum_card_image (f := f ∘ w) (s := s))
        _ ≤ ∑ _ ∈ s.image (f ∘ w), T ^ (m - 1) :=
          Finset.sum_le_sum fun z _ => hcy z
        _ = ((s.image (f ∘ w)).card : ℝ) * T ^ (m - 1) := by simp
        _ ≤ T ^ m := by
          calc
            _ ≤ T * T ^ (m - 1) := mul_le_mul_of_nonneg_right hfc (by positivity)
            _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hmpos]
  exact (main _ s rfl h).trans (pow_le_pow_right₀ hT (Submodule.finrank_le _))

/-- Any collection of integer rows has a spanning list of bounded length. -/
theorem bounded_spanning_rows {α ι : Type*} [Fintype ι] (s : Finset α)
    (a : α → ι → ℤ) :
    ∃ b : Fin (Fintype.card ι) → ι → ℤ,
      (∀ i, b i = 0 ∨ ∃ x ∈ s, b i = a x) ∧
      ∀ x ∈ s, (fun j => (a x j : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun i j => (b i j : ℚ))) := by
  classical
  let U := (fun x j => (a x j : ℚ)) '' (s : Set α)
  let d := Module.finrank ℚ (Submodule.span ℚ U)
  have hd : d ≤ Fintype.card ι := by
    simpa [d, Module.finrank_pi] using (Submodule.finrank_le (Submodule.span ℚ U))
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ U
  have hs (i : Fin d) : ∃ x ∈ s, (fun j => (a x j : ℚ)) = f i := hf i
  choose t ht htf using hs
  let b (i : Fin (Fintype.card ι)) : ι → ℤ :=
    if hi : i.val < d then a (t ⟨i.val, hi⟩) else 0
  refine ⟨b, fun i => ?_, fun x hx => ?_⟩
  · by_cases hi : i.val < d
    · exact Or.inr ⟨_, ht ⟨i.val, hi⟩, dif_pos hi⟩
    · exact Or.inl (dif_neg hi)
  have hsub : Set.range f ⊆ Set.range (fun i j => (b i j : ℚ)) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨i.val, i.isLt.trans_le hd⟩, ?_⟩
    have hbi : b ⟨i.val, i.isLt.trans_le hd⟩ = a (t i) :=
      dif_pos (show i.val < d from i.isLt)
    change (fun j => (b ⟨i.val, i.isLt.trans_le hd⟩ j : ℚ)) = f i
    rw [hbi]
    exact htf i
  apply Submodule.span_mono hsub
  rw [hspan]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

end MO429251

open scoped BigOperators NumberField
open Finset MvPolynomial

namespace MO429251

private abbrev MomentIndex (α : Type*) := Unit ⊕ (α × α)
private abbrev RowIndex (α : Type*) [Fintype α] := Fin (Fintype.card (MomentIndex α))
private abbrev ParamIndex (α : Type*) [Fintype α] := (RowIndex α × MomentIndex α) ⊕ α
private abbrev VarIndex (α : Type*) := Option (Bool × α)

private def moments {α : Type*} (a : α → ℤ) : MomentIndex α → ℤ :=
  Sum.elim (fun _ => 1) (fun ij => a ij.1 * a ij.2)

private def momentCoeff {R : Type*} [CommRing R] {α : Type*}
    (x y : α → R) : MomentIndex α → R :=
  Sum.elim (fun _ => -1) (fun ij => x ij.1 * y ij.2)

private theorem intLin_moments {R : Type*} [CommRing R] {α : Type*} [Fintype α]
    (a : α → ℤ) (x y : α → R) :
    intLin (moments a) (momentCoeff x y) = intLin a x * intLin a y - 1 := by
  simp only [intLin, Fintype.sum_sum_type, moments, momentCoeff, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, Int.cast_one, one_mul, Int.cast_mul, Fintype.sum_prod_type]
  rw [sub_eq_add_neg, add_comm (-1)]
  congr 1
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private noncomputable def productSystem (α : Type*) [Fintype α] :
    Option (RowIndex α) → MvPolynomial (ParamIndex α ⊕ VarIndex α) ℤ
  | none => (∑ i : α, X (.inl (.inr i)) * X (.inr (some (false, i)))) * X (.inr none) - 1
  | some j =>
    ∑ i : MomentIndex α, X (.inl (.inl (j, i))) *
      momentCoeff (fun i : α => X (.inr (some (false, i)))) (fun i : α => X (.inr (some (true, i)))) i

private def prodParams {α : Type*} [Fintype α] (b : RowIndex α → MomentIndex α → ℤ)
    (w : α → ℤ) : ParamIndex α → ℤ :=
  Sum.elim (fun ji => b ji.1 ji.2) w

private theorem productSystem_eval_none {α : Type*} [Fintype α]
    (b : RowIndex α → MomentIndex α → ℤ) (w : α → ℤ) (v : VarIndex α → ℂ) :
    templateEval (productSystem α none) (fun j => (prodParams b w j : ℂ)) v =
      intLin w (fun i => v (some (false, i))) * v none - 1 := by
  unfold templateEval intLin
  simp [productSystem, prodParams]

private theorem productSystem_eval_some {α : Type*} [Fintype α]
    (b : RowIndex α → MomentIndex α → ℤ) (w : α → ℤ) (v : VarIndex α → ℂ)
    (j : RowIndex α) :
    templateEval (productSystem α (some j)) (fun j => (prodParams b w j : ℂ)) v =
      intLin (b j) (momentCoeff (fun i => v (some (false, i))) (fun i => v (some (true, i)))) := by
  unfold templateEval intLin
  simp only [productSystem, ← MvPolynomial.coe_eval₂Hom, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
    Sum.elim_inl, prodParams]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  cases i <;> simp [momentCoeff]

/-- Preserve any one prescribed nonzero linear combination when specializing product equations. -/
theorem specialize_products (α : Type) [Fintype α] :
    ∃ k : ℕ, ∀ (N : ℕ), 0 < N → ∀ (s : Finset (α → ℤ)),
      (∀ a ∈ s, ∀ i, (a i).natAbs ≤ N) →
      ∀ (w : α → ℤ), (∀ i, (w i).natAbs ≤ 2 * N) →
      (∃ x y : α → ℂ, (∀ a ∈ s, intLin a x * intLin a y = 1) ∧ intLin w x ≠ 0) →
      ∃ (x y : α → ℂ) (d : ℤ), d ≠ 0 ∧ d.natAbs ≤ (2 * N ^ 2) ^ k ∧
        (∀ a ∈ s, intLin a x * intLin a y = 1) ∧ intLin w x ≠ 0 ∧
        (∀ i : Bool × α, ∃ p : ℤ[X], p.Monic ∧ p.natDegree ≤ k ∧
          (∀ j, (p.coeff j).natAbs ≤ (2 * N ^ 2) ^ k) ∧
          p.eval₂ (Int.castRingHom ℂ) ((d : ℂ) * (if i.1 then y i.2 else x i.2)) = 0) := by
  classical
  obtain ⟨k, hk⟩ := bounded_specialization (productSystem α)
  refine ⟨k, ?_⟩
  intro N hN s hs w hw h
  obtain ⟨x, y, hxy, hwx⟩ := h
  obtain ⟨b, hb, hspan⟩ := bounded_spanning_rows s moments
  let B := 2 * N ^ 2
  have hNN : N ≤ N ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right N hN
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hparam (i : ParamIndex α) : (prodParams b w i).natAbs ≤ B := by
    rcases i with ⟨j, i⟩ | i
    · change (b j i).natAbs ≤ B
      rcases hb j with hzero | ⟨a, ha, he⟩
      · simp [hzero]
      · rw [he]
        cases i with
        | inl u => simpa [moments] using (by omega : 1 ≤ B)
        | inr ij =>
          simp only [moments, Sum.elim_inr, Int.natAbs_mul]
          exact (Nat.mul_le_mul (hs a ha ij.1) (hs a ha ij.2)).trans (by
            rw [← pow_two]
            dsimp [B]
            omega)
    · exact (hw i).trans (Nat.mul_le_mul_left 2 hNN)
  let z : VarIndex α → ℂ := fun i => match i with
    | none => (intLin w x)⁻¹
    | some (j, i) => if j then y i else x i
  have hz (i : Option (RowIndex α)) :
      templateEval (productSystem α i) (fun j => (prodParams b w j : ℂ)) z = 0 := by
    cases i with
    | none => simp [productSystem_eval_none, z, hwx]
    | some i =>
      simp only [productSystem_eval_some, z, Bool.false_eq_true, if_false, if_true]
      rcases hb i with hzero | ⟨a, ha, he⟩
      · simp [hzero, intLin]
      · rw [he, intLin_moments, hxy a ha, sub_self]
  obtain ⟨v, d, hd, hdB, hv, hmon⟩ := hk B hB (prodParams b w) hparam ⟨z, hz⟩
  let u : α → ℂ := fun i => v (some (false, i))
  let t : α → ℂ := fun i => v (some (true, i))
  refine ⟨u, t, d, hd, hdB, ?_, ?_, ?_⟩
  · let f := ratLin (momentCoeff u t)
    have hker : Submodule.span ℚ (Set.range (fun i j => (b i j : ℚ))) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have h := hv (some i)
      rw [productSystem_eval_some] at h
      exact LinearMap.mem_ker.mpr (by simpa [f, u, t] using h)
    intro a ha
    have hh := LinearMap.mem_ker.mp (hker (hspan a ha))
    simpa [f, intLin_moments, sub_eq_zero] using hh
  · have h := hv none
    rw [productSystem_eval_none] at h
    intro hzero
    change intLin w (fun i => v (some (false, i))) = 0 at hzero
    simp [hzero] at h
  · rintro ⟨j, i⟩
    cases j
    · simpa [u, t] using hmon (some (false, i))
    · simpa [u, t] using hmon (some (true, i))

end MO429251

open scoped BigOperators NumberField NNReal IntermediateField
open Polynomial Finset

namespace MO429251

private theorem norm_le_of_monic_root (p : ℤ[X]) (hp : p.Monic) (B : ℕ)
    (hB : ∀ i, (p.coeff i).natAbs ≤ B) (z : ℂ)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) : ‖z‖ ≤ (B : ℝ) + 1 := by
  let P := p.map (Int.castRingHom ℂ)
  have hP : P.Monic := hp.map _
  have hPr : P.IsRoot z := by simpa [P, Polynomial.IsRoot, Polynomial.eval_map] using hz
  have hC : P.cauchyBound ≤ (B : ℝ≥0) + 1 := by
    rw [Polynomial.cauchyBound, hP.leadingCoeff, nnnorm_one, div_one]
    apply add_le_add_left
    apply Finset.sup_le
    intro j _
    change ‖P.coeff j‖ ≤ (B : ℝ)
    rw [Polynomial.coeff_map]
    change ‖(p.coeff j : ℂ)‖ ≤ (B : ℝ)
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hB j
  have h := (hPr.norm_lt_cauchyBound hP.ne_zero).le.trans hC
  exact_mod_cast h

private theorem finrank_sup_finset_le {α : Type*} (s : Finset α)
    (F : α → IntermediateField ℚ ℂ) (D : ℕ) (h : ∀ i ∈ s, Module.finrank ℚ (F i) ≤ D) :
    Module.finrank ℚ (s.sup F : IntermediateField ℚ ℂ) ≤ D ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ) ≤ D ^ 0
    rw [IntermediateField.finrank_bot, pow_zero]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, pow_succ']
    exact (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul
      (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Short monic integer equations put finitely many values in a controlled number field. -/
theorem field_of_monic_roots {α : Type} [Fintype α] (w : α → ℂ) (k H : ℕ)
    (hw : ∀ j, ∃ p : ℤ[X], p.Monic ∧ p.natDegree ≤ k ∧
      (∀ l, (p.coeff l).natAbs ≤ H) ∧ p.eval₂ (Int.castRingHom ℂ) (w j) = 0) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (v : α → 𝓞 K),
      Module.finrank ℚ K ≤ k ^ Fintype.card α ∧
      (∀ j, ((v j : K) : ℂ) = w j) ∧
      ∀ j (σ : K →+* ℂ), ‖σ (v j : K)‖ ≤ (H : ℝ) + 1 := by
  classical
  choose p hp hd hH hwz using hw
  have hi (j : α) : IsIntegral ℤ (w j) := ⟨p j, hp j, hwz j⟩
  have hiQ (j : α) : IsIntegral ℚ (w j) := (hi j).tower_top
  let F (j : α) := ℚ⟮w j⟯
  let K := (Finset.univ : Finset α).sup F
  let : ∀ j, FiniteDimensional ℚ (F j) := fun j =>
    IntermediateField.adjoin.finiteDimensional (hiQ j)
  let : FiniteDimensional ℚ K := by
    unfold K
    rw [Finset.sup_eq_iSup]
    exact IntermediateField.finiteDimensional_iSup_of_finset
  let hK : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hF (j : α) : Module.finrank ℚ (F j) ≤ k := by
    rw [IntermediateField.adjoin.finrank (hiQ j)]
    let pj := (p j).map (Int.castRingHom ℚ)
    have hpm : pj.Monic := (hp j).map _
    have hpz : Polynomial.aeval (w j) pj = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      convert hwz j using 2
      exact Subsingleton.elim _ _
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ (w j) hpm hpz)).trans (by
      simpa only [pj, (hp j).natDegree_map] using hd j)
  have hmem (j : α) : w j ∈ K :=
    (Finset.le_sup (f := F) (Finset.mem_univ j)) (IntermediateField.mem_adjoin_simple_self ℚ (w j))
  let x (j : α) : K := ⟨w j, hmem j⟩
  have hpx (j : α) : (p j).eval₂ (Int.castRingHom K) (x j) = 0 := by
    apply K.val.injective
    rw [map_zero]
    have ht := Polynomial.eval₂_at_apply (p := (p j).map (Int.castRingHom K)) K.val.toRingHom (x j)
    rw [Polynomial.eval_map, Polynomial.eval₂_map] at ht
    rw [← ht]
    exact (hwz j)
  let v (j : α) : 𝓞 K := ⟨x j, p j, hp j, hpx j⟩
  refine ⟨K, hK, v, ?_, fun _ => rfl, fun j σ => ?_⟩
  · simpa only [Finset.card_univ] using
      finrank_sup_finset_le (Finset.univ : Finset α) F k (fun j _ => hF j)
  · apply norm_le_of_monic_root (p j) (hp j) H (hH j)
    have ht := Polynomial.eval₂_at_apply (p := (p j).map (Int.castRingHom K)) σ (x j)
    rw [Polynomial.eval_map, Polynomial.eval₂_map] at ht
    have hhom : σ.comp (Int.castRingHom K) = Int.castRingHom ℂ := Subsingleton.elim _ _
    rw [hhom, hpx j, map_zero] at ht
    exact ht

end MO429251

open scoped BigOperators NumberField
open Finset UniqueFactorizationMonoid

namespace MO429251

private theorem linear_le_exponential (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, (m : ℝ) + 1 ≤ C * (2 : ℝ) ^ (e * m) := by
  let a := Real.log 2 * e
  have ha : 0 < a := mul_pos (Real.log_pos (by norm_num)) he
  let C := max 1 (1 / a)
  have hC : 1 ≤ C := le_max_left _ _
  have hCa : 1 ≤ C * a := (div_le_iff₀ ha).mp (le_max_right _ _)
  refine ⟨C, hC, fun m => ?_⟩
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc]
  change (m : ℝ) + 1 ≤ C * Real.exp (a * m)
  calc
    _ ≤ (C * a) * m + C := by
      have hh := mul_le_mul_of_nonneg_right hCa (by positivity : 0 ≤ (m : ℝ))
      linarith
    _ = C * (a * m + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (zero_le_one.trans hC)

private theorem succ_le_two_pow_real (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith

private theorem card_divisor_choices {M : Type*} [CommMonoidWithZero M]
    [UniqueFactorizationMonoid M] [NormalizationMonoid M] [Subsingleton Mˣ] [Nontrivial M]
    [DecidableEq M]
    (I : M) (hI : I ≠ 0) :
    Finite {J : M // J ∣ I} ∧
      Nat.card {J : M // J ∣ I} ≤
        ∏ P ∈ (normalizedFactors I).toFinset, ((normalizedFactors I).count P + 1) := by
  classical
  let s := (normalizedFactors I).toFinset
  have hz (J : {J : M // J ∣ I}) : (J : M) ≠ 0 :=
    fun h => hI (zero_dvd_iff.mp (h ▸ J.2))
  have hs (J : {J : M // J ∣ I}) : normalizedFactors (J : M) ≤ normalizedFactors I :=
    (dvd_iff_normalizedFactors_le_normalizedFactors (hz J) hI).mp J.2
  let code (J : {J : M // J ∣ I}) (P : s) : Fin ((normalizedFactors I).count (P : M) + 1) :=
    ⟨(normalizedFactors (J : M)).count (P : M), Nat.lt_succ_of_le (Multiset.count_le_of_le _ (hs J))⟩
  have hinj : Function.Injective code := by
    intro J K h
    apply Subtype.ext
    apply associated_iff_eq.mp
    apply (associated_iff_normalizedFactors_eq_normalizedFactors (hz J) (hz K)).mpr
    apply Multiset.ext'
    intro P
    by_cases hp : P ∈ s
    · exact congrArg Fin.val (congrFun h ⟨P, hp⟩)
    · have hz' : (normalizedFactors I).count P = 0 := Multiset.count_eq_zero.mpr
        (fun h => hp (Multiset.mem_toFinset.mpr h))
      have hJ := Multiset.count_le_of_le P (hs J)
      have hK := Multiset.count_le_of_le P (hs K)
      omega
  refine ⟨Finite.of_injective code hinj, (Nat.card_le_card_of_injective code hinj).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, ← s.prod_coe_sort]
  simp [s]

private theorem norm_prod_factors {K : Type*} [Field K] [NumberField K]
    [DecidableEq (Ideal (𝓞 K))]
    (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    ∏ P ∈ (normalizedFactors I).toFinset, (P.absNorm : ℝ) ^ (normalizedFactors I).count P =
      (I.absNorm : ℝ) := by
  classical
  have hmul : (normalizedFactors I).prod = I := associated_iff_eq.mp (prod_normalizedFactors hI)
  let f : Ideal (𝓞 K) →* ℝ := (Nat.castRingHom ℝ).toMonoidHom.comp Ideal.absNorm.toMonoidHom
  change (∏ P ∈ (normalizedFactors I).toFinset, f P ^ (normalizedFactors I).count P) = f I
  calc
    _ = ((normalizedFactors I).map f).prod := (Finset.prod_multiset_map_count _ f).symm
    _ = f (normalizedFactors I).prod := (map_multiset_prod f _).symm
    _ = _ := by rw [hmul]

private theorem small_ideal_count {K : Type*} [Field K] [NumberField K]
    (D Q : ℕ) (hD : Module.finrank ℚ K ≤ D) (s : Finset (Ideal (𝓞 K)))
    (hs : ∀ P ∈ s, 0 < P.absNorm ∧ P.absNorm ≤ Q) :
    s.card ≤ 2 ^ (Q.factorial ^ D) := by
  classical
  let A := Ideal.span ({(Q.factorial : 𝓞 K)} : Set (𝓞 K))
  let π := Ideal.Quotient.mk A
  have ha (P : s) : A ≤ (P : Ideal (𝓞 K)) := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (hs P P.2).1 (hs P P.2).2
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have hA : A.absNorm = Q.factorial ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  let : Finite ((𝓞 K) ⧸ A) := (Ideal.absNorm_ne_zero_iff A).mp (by rw [hA]; positivity)
  let := Fintype.ofFinite ((𝓞 K) ⧸ A)
  let code (P : s) : Set ((𝓞 K) ⧸ A) := π '' (P : Ideal (𝓞 K))
  have hinj : Function.Injective code := by
    intro P R h
    apply Subtype.ext
    ext x
    have hmem (J : s) : π x ∈ code J ↔ x ∈ (J : Ideal (𝓞 K)) := by
      constructor
      · rintro ⟨y, hy, heq⟩
        have hxy : x - y ∈ A := Ideal.Quotient.eq.mp heq.symm
        rw [← sub_add_cancel x y]
        exact (J : Ideal (𝓞 K)).add_mem (ha J hxy) hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    rw [← hmem P, ← hmem R, h]
  calc
    s.card = Nat.card s := by simp [Nat.card_eq_fintype_card]
    _ ≤ Nat.card (Set ((𝓞 K) ⧸ A)) := Nat.card_le_card_of_injective code hinj
    _ = 2 ^ A.absNorm := by
      rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card]
      rfl
    _ ≤ _ := by
      rw [hA]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (Nat.factorial_pos _) hD)

/-- A divisor estimate uniform in the number field when the degree is bounded. -/
theorem ideal_divisor_bound (D : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ D → ∀ (I : Ideal (𝓞 K)), I ≠ 0 →
        Finite {J : Ideal (𝓞 K) // J ∣ I} ∧
        (Nat.card {J : Ideal (𝓞 K) // J ∣ I} : ℝ) ≤ C * (I.absNorm : ℝ) ^ e := by
  classical
  obtain ⟨A, hA, hAe⟩ := linear_le_exponential e he
  obtain ⟨Q : ℕ, hQ⟩ := exists_nat_gt ((2 : ℝ) ^ e⁻¹)
  have hQe : (2 : ℝ) ≤ (Q : ℝ) ^ e := by
    calc
      _ = ((2 : ℝ) ^ e⁻¹) ^ e := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ he.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hQ.le he.le
  refine ⟨A ^ (2 ^ (Q.factorial ^ D) : ℕ), one_le_pow₀ hA, ?_⟩
  intro K _ _ hD I hI
  obtain ⟨hfin, hcard⟩ := card_divisor_choices I hI
  let s := (normalizedFactors I).toFinset
  let small := s.filter (fun P => P.absNorm ≤ Q)
  let m (P : Ideal (𝓞 K)) := (normalizedFactors I).count P
  have hreal : (Nat.card {J : Ideal (𝓞 K) // J ∣ I} : ℝ) ≤ ∏ P ∈ s, ((m P : ℝ) + 1) := by
    exact_mod_cast hcard
  refine ⟨hfin, hreal.trans ?_⟩
  have hP (P : Ideal (𝓞 K)) (hp : P ∈ s) : 2 ≤ P.absNorm := by
    have hprime := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
    have hpos : P.absNorm ≠ 0 := fun h => hprime.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
    have hne : P.absNorm ≠ 1 := fun h =>
      hprime.not_isUnit ((Ideal.absNorm_eq_one_iff.mp h) ▸ Ideal.isUnit_iff.mpr rfl)
    omega
  have hsmall : small.card ≤ 2 ^ (Q.factorial ^ D) := by
    apply small_ideal_count D Q hD small
    intro P hP'
    exact ⟨(hP P (mem_filter.mp hP').1).trans_lt' (by decide), (mem_filter.mp hP').2⟩
  have step (P : Ideal (𝓞 K)) (hp : P ∈ s) :
      (m P : ℝ) + 1 ≤ (if P.absNorm ≤ Q then A else 1) *
        ((P.absNorm : ℝ) ^ m P) ^ e := by
    have h2 : (2 : ℝ) ≤ P.absNorm := by exact_mod_cast hP P hp
    by_cases hd : P.absNorm ≤ Q
    · rw [if_pos hd]
      calc
        _ ≤ A * (2 : ℝ) ^ (e * (m P : ℝ)) := hAe _
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
          rw [← Real.rpow_natCast_mul (by positivity), mul_comm (m P : ℝ)]
          exact Real.rpow_le_rpow (by norm_num) h2 (by positivity)
    · rw [if_neg hd, one_mul, ← Real.rpow_natCast_mul (by positivity), mul_comm (m P : ℝ),
        Real.rpow_mul (by positivity), Real.rpow_natCast]
      refine (succ_le_two_pow_real _).trans (pow_le_pow_left₀ (by norm_num) ?_ _)
      exact hQe.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (lt_of_not_ge hd).le) he.le)
  have hprod : (∏ P ∈ s, (if P.absNorm ≤ Q then A else 1)) = A ^ small.card := by
    rw [← Finset.prod_filter]
    simp [small]
  calc
    (∏ P ∈ s, ((m P : ℝ) + 1)) ≤
        ∏ P ∈ s, (if P.absNorm ≤ Q then A else 1) * (((P.absNorm : ℝ) ^ m P) ^ e) :=
      Finset.prod_le_prod (fun _ _ => by positivity) step
    _ = A ^ small.card * (I.absNorm : ℝ) ^ e := by
      rw [Finset.prod_mul_distrib, hprod, Real.finsetProd_rpow s _ (fun _ _ => by positivity),
        norm_prod_factors I hI]
    _ ≤ A ^ (2 ^ (Q.factorial ^ D) : ℕ) * (I.absNorm : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hsmall) (by positivity)

end MO429251

open scoped BigOperators NumberField
open Finset

namespace MO429251

private noncomputable def radialStep (z : ℂ) : ℝ := Real.exp (⌊Real.log ‖z‖⌋ : ℤ)

private noncomputable def complexLabel (z : ℂ) : ℤ × (ℤ × ℤ) :=
  (⌊Real.log ‖z‖⌋, ⌊2 * z.re / radialStep z⌋, ⌊2 * z.im / radialStep z⌋)

private noncomputable def complexLabels (B : ℝ) : Finset (ℤ × (ℤ × ℤ)) :=
  (Finset.Icc (-⌈Real.log B⌉) ⌈Real.log B⌉).product
    ((Finset.Icc (-6 : ℤ) 6).product (Finset.Icc (-6 : ℤ) 6))

private theorem radialStep_bounds {z : ℂ} (hz : z ≠ 0) :
    0 < radialStep z ∧ radialStep z ≤ ‖z‖ ∧ ‖z‖ < 3 * radialStep z := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · conv_rhs => rw [← Real.exp_log (norm_pos_iff.mpr hz)]
    exact Real.exp_le_exp.mpr (Int.floor_le _)
  · have h := Real.exp_lt_exp.mpr (Int.lt_floor_add_one (Real.log ‖z‖))
    rw [Real.exp_log (norm_pos_iff.mpr hz), Real.exp_add] at h
    exact h.trans_le (by
      unfold radialStep
      simpa only [mul_comm (3 : ℝ)] using
        (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
          (Real.exp_pos (⌊Real.log ‖z‖⌋ : ℤ)).le))

private theorem complexLabel_mem {B : ℝ} (hB : 0 < B) {z : ℂ}
    (hz : B⁻¹ ≤ ‖z‖) (hz' : ‖z‖ ≤ B) : complexLabel z ∈ complexLabels B := by
  have hzn : z ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hB).trans_le hz)
  obtain ⟨hs, _, hsz⟩ := radialStep_bounds hzn
  have hlow : -Real.log B ≤ Real.log ‖z‖ := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hB) hz
  have hhigh : Real.log ‖z‖ ≤ Real.log B := Real.log_le_log (norm_pos_iff.mpr hzn) hz'
  have hcoord (u : ℝ) (hu : |u| ≤ ‖z‖) : -6 ≤ ⌊2 * u / radialStep z⌋ ∧
      ⌊2 * u / radialStep z⌋ ≤ 6 := by
    have h := hu.trans_lt hsz
    rw [abs_lt] at h
    refine ⟨Int.le_floor.mpr ?_, Int.floor_le_iff.mpr ?_⟩
    · rw [le_div_iff₀ hs]
      push_cast
      linarith
    · rw [div_lt_iff₀ hs]
      push_cast
      linarith
  obtain ⟨hr₁, hr₂⟩ := hcoord z.re (Complex.abs_re_le_norm z)
  obtain ⟨hi₁, hi₂⟩ := hcoord z.im (Complex.abs_im_le_norm z)
  simp only [complexLabel, complexLabels, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Icc]
  refine ⟨⟨Int.le_floor.mpr ?_, Int.floor_le_iff.mpr ?_⟩, ⟨hr₁, hr₂⟩, hi₁, hi₂⟩
  · rw [Int.cast_neg]
    exact (neg_le_neg (Int.le_ceil _)).trans hlow
  · linarith [Int.le_ceil (Real.log B)]

private theorem abs_sub_lt_one_of_floor_eq {u v : ℝ} (h : ⌊u⌋ = ⌊v⌋) : |u - v| < 1 := by
  have h' := congrArg (fun n : ℤ => (n : ℝ)) h
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le u, Int.floor_le v, Int.lt_floor_add_one u,
    Int.lt_floor_add_one v]

private theorem norm_sub_lt_of_complexLabel_eq {z w : ℂ} (hw : w ≠ 0)
    (h : complexLabel z = complexLabel w) : ‖z - w‖ < ‖w‖ := by
  have hs : radialStep z = radialStep w := by
    unfold radialStep
    rw [show ⌊Real.log ‖z‖⌋ = ⌊Real.log ‖w‖⌋ from congrArg Prod.fst h]
  obtain ⟨hp, hle, _⟩ := radialStep_bounds hw
  have hcoord {u v : ℝ} (hu : ⌊2 * u / radialStep w⌋ = ⌊2 * v / radialStep w⌋) :
      |u - v| < radialStep w / 2 := by
    have h := abs_sub_lt_one_of_floor_eq hu
    have he : 2 * u / radialStep w - 2 * v / radialStep w =
        (2 / radialStep w) * (u - v) := by ring
    rw [he, abs_mul, abs_of_pos (div_pos (by norm_num) hp), div_mul_eq_mul_div,
      div_lt_iff₀ hp, one_mul] at h
    linarith
  have hr := congrArg (fun p : ℤ × (ℤ × ℤ) => p.2.1) h
  have hi := congrArg (fun p : ℤ × (ℤ × ℤ) => p.2.2) h
  change ⌊2 * z.re / radialStep z⌋ = ⌊2 * w.re / radialStep w⌋ at hr
  change ⌊2 * z.im / radialStep z⌋ = ⌊2 * w.im / radialStep w⌋ at hi
  rw [hs] at hr hi
  refine (Complex.norm_le_abs_re_add_abs_im (z - w)).trans_lt ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith [hcoord hr, hcoord hi]

private theorem card_complexLabels (B : ℝ) (hB : 1 ≤ B) :
    ((complexLabels B).card : ℝ) ≤ 845 * (Real.log B + 1) := by
  have hp : (0 : ℝ) ≤ Real.log B := Real.log_nonneg hB
  have hn : 0 ≤ ⌈Real.log B⌉ := Int.ceil_nonneg hp
  have h : -⌈Real.log B⌉ ≤ ⌈Real.log B⌉ + 1 := by omega
  have hc := Int.card_Icc_of_le (-⌈Real.log B⌉) ⌈Real.log B⌉ h
  simp only [complexLabels, Finset.product_eq_sprod, Finset.card_product]
  have hsmall : (Finset.Icc (-6 : ℤ) 6).card = 13 := by decide
  rw [hsmall]
  push_cast
  have hcr : ((Finset.Icc (-⌈Real.log B⌉) ⌈Real.log B⌉).card : ℝ) =
      2 * (⌈Real.log B⌉ : ℤ) + 1 := by exact_mod_cast (show
        ((Finset.Icc (-⌈Real.log B⌉) ⌈Real.log B⌉).card : ℤ) = 2 * ⌈Real.log B⌉ + 1 by omega)
  rw [hcr]
  linarith [Int.ceil_lt_add_one (Real.log B)]

private theorem principal_factor_card {K : Type*} [Field K] [NumberField K]
    (B : ℝ) (hB : 1 ≤ B) {m : ℕ} (hm : 0 < m) (s : Finset (𝓞 K))
    (hs : ∀ x ∈ s, ∃ y : 𝓞 K, x * y = (m : 𝓞 K) ∧
      ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ B ∧ ‖σ (y : K)‖ ≤ B)
    (hfin : Finite {J : Ideal (𝓞 K) // J ∣ Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K))}) :
    s.card ≤ (Nat.card {J : Ideal (𝓞 K) // J ∣ Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K))}) *
      (complexLabels B).card ^ Module.finrank ℚ K := by
  classical
  let : Finite {J : Ideal (𝓞 K) // J ∣ Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K))} := hfin
  let lab (x : s) (σ : K →+* ℂ) : complexLabels B := by
    refine ⟨complexLabel (σ (x.1 : K)), ?_⟩
    obtain ⟨y, hxy, hσ⟩ := hs x.1 x.2
    refine complexLabel_mem (zero_lt_one.trans_le hB) ?_ (hσ σ).1
    have hxyn : ‖σ (x.1 : K)‖ * ‖σ (y : K)‖ = (m : ℝ) := by
      rw [← norm_mul, ← map_mul, ← map_mul]
      change ‖σ ((x.1 * y : 𝓞 K) : K)‖ = _
      rw [hxy]
      simp
    have hmul : (1 : ℝ) ≤ ‖σ (x.1 : K)‖ * B := by
      calc
        _ ≤ (m : ℝ) := by exact_mod_cast hm
        _ = ‖σ (x.1 : K)‖ * ‖σ (y : K)‖ := hxyn.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hσ σ).2 (norm_nonneg _)
    exact (inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le hB)).mpr hmul
  let code (x : s) : {J : Ideal (𝓞 K) // J ∣ Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K))} ×
      ((K →+* ℂ) → complexLabels B) := by
    refine ⟨⟨Ideal.span ({x.1} : Set (𝓞 K)), ?_⟩, lab x⟩
    obtain ⟨y, hxy, _⟩ := hs x.1 x.2
    exact ⟨Ideal.span ({y} : Set (𝓞 K)), by rw [Ideal.span_singleton_mul_span_singleton, hxy]⟩
  have hinj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    have hsxy : Ideal.span ({x.1} : Set (𝓞 K)) = Ideal.span ({y.1} : Set (𝓞 K)) :=
      congrArg (fun z => z.1.val) h
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp
      (hsxy ▸ Ideal.mem_span_singleton_self x.1)
    by_contra hn
    have haz : a - 1 ≠ 0 := by
      intro hz
      apply hn
      rw [ha, sub_eq_zero.mp hz, mul_one]
    obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm (K := K) haz
    have hlab : complexLabel (σ (x.1 : K)) = complexLabel (σ (y.1 : K)) :=
      congrArg (fun z => (z.2 σ).val) h
    have hyn : σ (y.1 : K) ≠ 0 := by
      obtain ⟨y', hy', _⟩ := hs y.1 y.2
      intro hzero
      have he : σ (y.1 : K) * σ (y' : K) = (m : ℂ) := by
        rw [← map_mul, ← map_mul]
        change σ ((y.1 * y' : 𝓞 K) : K) = _
        rw [hy']
        simp
      simp [hzero] at he
      exact hm.ne' (by exact_mod_cast he.symm)
    have hlt := norm_sub_lt_of_complexLabel_eq hyn hlab
    have he : σ (x.1 : K) - σ (y.1 : K) = σ ((a - 1 : 𝓞 K) : K) * σ (y.1 : K) := by
      rw [ha]
      push_cast
      simp only [map_mul, map_sub, map_one]
      ring
    rw [he, norm_mul] at hlt
    have hle : ‖σ (y.1 : K)‖ ≤ ‖σ ((a - 1 : 𝓞 K) : K)‖ * ‖σ (y.1 : K)‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ (norm_nonneg (σ (y.1 : K)))
    exact (not_lt_of_ge hle) hlt
  have hc := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_prod, Nat.card_fun] at hc
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, NumberField.Embeddings.card] using hc

end MO429251

open scoped BigOperators NumberField
open Finset

namespace MO429251

/-- Count integral factors with bounded conjugates in number fields of bounded degree. -/
theorem bounded_factor_count (D L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ D → ∀ (B m : ℕ), 2 ≤ B → 0 < m → m ≤ B ^ L →
      ∀ (s : Finset (𝓞 K)),
        (∀ x ∈ s, ∃ y : 𝓞 K, x * y = (m : 𝓞 K) ∧
          ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ (B : ℝ) ^ L ∧ ‖σ (y : K)‖ ≤ (B : ℝ) ^ L) →
        (s.card : ℝ) ≤ C * (B : ℝ) ^ ε := by
  classical
  let e := ε / (↑(L * D + D + 1) : ℝ)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨C, hC, hCe⟩ := ideal_divisor_bound D e he
  let A := 845 * ((L : ℝ) / e + 1)
  have hA : 1 ≤ A := by dsimp [A]; have := div_nonneg (Nat.cast_nonneg L) he.le; linarith
  refine ⟨C * A ^ D, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hA), ?_⟩
  intro K _ _ hD B m hB hm hmB s hs
  let d := Module.finrank ℚ K
  let I := Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K))
  have hI : I.absNorm = m ^ d := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hInz : I ≠ 0 := by
    intro hi
    have hh := Ideal.absNorm_eq_zero_iff.mpr (show I = ⊥ from hi)
    rw [hI] at hh
    exact (pow_ne_zero _ hm.ne') hh
  obtain ⟨hfin, hdiv⟩ := hCe K hD I hInz
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hBL : (1 : ℝ) ≤ (B : ℝ) ^ L := one_le_pow₀ hB1
  have hcount := principal_factor_card ((B : ℝ) ^ L) hBL hm s hs hfin
  let b := (complexLabels ((B : ℝ) ^ L)).card
  have hcount' : (s.card : ℝ) ≤ (Nat.card {J : Ideal (𝓞 K) // J ∣ I} : ℝ) * (b : ℝ) ^ d := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hcount
  have hp : (I.absNorm : ℝ) ^ e ≤ (B : ℝ) ^ ((↑(L * D) : ℝ) * e) := by
    rw [Real.rpow_natCast_mul (Nat.cast_nonneg B), hI, Nat.cast_pow]
    apply Real.rpow_le_rpow (by positivity) _ he.le
    have hmB' : (m : ℝ) ≤ (B : ℝ) ^ L := by exact_mod_cast hmB
    calc
      (m : ℝ) ^ d ≤ ((B : ℝ) ^ L) ^ d := pow_le_pow_left₀ (by positivity) hmB' _
      _ = (B : ℝ) ^ (L * d) := (pow_mul _ _ _).symm
      _ ≤ (B : ℝ) ^ (L * D) := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left L hD)
  have hBe : (1 : ℝ) ≤ (B : ℝ) ^ e := Real.one_le_rpow hB1 he.le
  have hb : (b : ℝ) ≤ A * (B : ℝ) ^ e := by
    refine (card_complexLabels _ hBL).trans ?_
    rw [Real.log_pow]
    calc
      845 * ((L : ℝ) * Real.log B + 1) ≤ 845 * ((L : ℝ) * ((B : ℝ) ^ e / e) + (B : ℝ) ^ e) := by
        gcongr
        exact Real.log_natCast_le_rpow_div B he
      _ = _ := by dsimp [A]; ring
  have hBdeg : ((b : ℝ) ^ d) ≤ A ^ D * (B : ℝ) ^ ((D : ℝ) * e) := by
    calc
      _ ≤ (A * (B : ℝ) ^ e) ^ d := pow_le_pow_left₀ (by positivity) hb _
      _ ≤ (A * (B : ℝ) ^ e) ^ D :=
        pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hA hBe) hD
      _ = _ := by
        rw [mul_pow, mul_comm (D : ℝ), Real.rpow_mul (Nat.cast_nonneg B), Real.rpow_natCast]
  have hE : (↑(L * D) : ℝ) * e + (D : ℝ) * e ≤ ε := by
    have hEq : (↑(L * D + D + 1) : ℝ) * e = ε := by
      dsimp [e]
      have hpos : (0 : ℝ) < (↑(L * D + D + 1) : ℝ) := by positivity
      field_simp
    push_cast at hEq ⊢
    nlinarith
  calc
    (s.card : ℝ) ≤ _ := hcount'
    _ ≤ (C * (B : ℝ) ^ ((↑(L * D) : ℝ) * e)) *
          (A ^ D * (B : ℝ) ^ ((D : ℝ) * e)) := by
      refine mul_le_mul (hdiv.trans (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hC)))
        hBdeg (by positivity) (by positivity)
    _ = (C * A ^ D) * (B : ℝ) ^ ((↑(L * D) : ℝ) * e + (D : ℝ) * e) := by
      rw [Real.rpow_add (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB1 hE) (by positivity)

end MO429251

open scoped BigOperators NumberField
open Finset

namespace MO429251

private theorem intLin_embedding_bound {K α : Type*} [Field K] [NumberField K] [Fintype α]
    (a : α → ℤ) (v : α → 𝓞 K) (σ : K →+* ℂ) (N B k : ℕ) (hB : 2 ≤ B) (hNB : N ≤ B)
    (ha : ∀ i, (a i).natAbs ≤ N) (hv : ∀ i, ‖σ (v i : K)‖ ≤ (B : ℝ) ^ k + 1) :
    ‖σ ((intLin a v : 𝓞 K) : K)‖ ≤ (B : ℝ) ^ (Fintype.card α + k + 2) := by
  let f : 𝓞 K →+* ℂ := σ.comp (algebraMap (𝓞 K) K)
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hN : (N : ℝ) ≤ B := by exact_mod_cast hNB
  have hBk : (B : ℝ) ^ k + 1 ≤ (B : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    have h0 := one_le_pow₀ hB1 (n := k)
    have h1 := mul_le_mul_of_nonneg_left hB2 (by positivity : 0 ≤ (B : ℝ) ^ k)
    linarith
  change ‖f (intLin a v)‖ ≤ _
  rw [intLin_map]
  unfold intLin
  calc
    _ ≤ ∑ i : α, ‖(a i : ℂ) * f (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : α, (B : ℝ) * (B : ℝ) ^ (k + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      apply mul_le_mul ((show ((a i).natAbs : ℝ) ≤ N by exact_mod_cast ha i).trans hN)
        ((hv i).trans hBk) (norm_nonneg _) (by positivity)
    _ = (Fintype.card α : ℝ) * (B : ℝ) * (B : ℝ) ^ (k + 1) := by
      simp [mul_assoc]
    _ ≤ _ := by
      have hc : (Fintype.card α : ℝ) ≤ (B : ℝ) ^ Fintype.card α := by
        have := succ_le_two_pow_real (Fintype.card α)
        exact (le_add_of_nonneg_right (by norm_num)).trans
          (this.trans (pow_le_pow_left₀ (by norm_num) hB2 _))
      calc
        _ ≤ (B : ℝ) ^ Fintype.card α * (B : ℝ) * (B : ℝ) ^ (k + 1) := by gcongr
        _ = _ := by
          rw [← pow_succ, ← pow_add]
          congr 1
          omega

/-- The subpolynomial bound for a fixed number of coefficient coordinates. -/
theorem product_progression_count (α : Type) [Fintype α] (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ (s : Finset (α → ℤ)),
      (∀ a ∈ s, ∀ i, (a i).natAbs ≤ N) →
      ∀ (x y : α → ℂ), (∀ a ∈ s, intLin a x * intLin a y = 1) →
      Set.InjOn (fun a => intLin a x) (s : Set (α → ℤ)) →
      (s.card : ℝ) ≤ C * (N : ℝ) ^ ε := by
  classical
  let m := Fintype.card α
  let e := ε / (↑(2 * m + 1) : ℝ)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨k, hk⟩ := specialize_products α
  let D := k ^ Fintype.card (Bool × α)
  let L := 2 * k + m + 3
  obtain ⟨C, hC, hCb⟩ := bounded_factor_count D L e he
  refine ⟨C ^ m * (2 : ℝ) ^ ((m : ℝ) * e), by have := zero_lt_one.trans_le hC; positivity, ?_⟩
  intro N hN s hs x y hxy hinj
  let B := 2 * N ^ 2
  have hN2 : N ≤ N ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right N hN
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hNB : N ≤ B := by dsimp [B]; omega
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  let S := C * (B : ℝ) ^ e
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hB1 he.le)
  let w (a : α → ℤ) : α → ℚ := fun i => (a i : ℚ)
  have htest (a : α → ℤ) (ha : a ∈ s) (b : α → ℤ) (hb : b ∈ s) (hab : a ≠ b) :
      ∃ f : (α → ℚ) →ₗ[ℚ] ℂ, f (w a) ≠ f (w b) ∧ ((s.image (f ∘ w)).card : ℝ) ≤ S := by
    let v : α → ℤ := fun i => a i - b i
    have hv (i : α) : (v i).natAbs ≤ 2 * N := by
      exact (Int.natAbs_sub_le (a i) (b i)).trans (by have := hs a ha i; have := hs b hb i; omega)
    have hne : intLin v x ≠ 0 := by
      rw [intLin_sub_left, sub_ne_zero]
      exact fun h => hab (hinj ha hb h)
    obtain ⟨u, t, d, hd, hdB, hprod, hsep, hmon⟩ := hk N hN s hs v hv ⟨x, y, hxy, hne⟩
    obtain ⟨K, hK, z, hDeg, hz, hnorm⟩ := field_of_monic_roots
      (fun i : Bool × α => (d : ℂ) * (if i.1 then t i.2 else u i.2)) k (B ^ k) hmon
    let : NumberField K := hK
    let f := ratLin (fun i => (d : ℂ) * u i)
    have hsep' : f (w a) ≠ f (w b) := by
      have hdiff : intLin a u ≠ intLin b u := by
        rw [intLin_sub_left, sub_ne_zero] at hsep
        exact hsep
      change ratLin _ (fun i => (a i : ℚ)) ≠ ratLin _ (fun i => (b i : ℚ))
      rw [ratLin_int, ratLin_int, intLin_mul_const, intLin_mul_const]
      intro h
      exact hdiff (mul_left_cancel₀ (by exact_mod_cast hd) h)
    refine ⟨f, hsep', ?_⟩
    let F (c : α → ℤ) : 𝓞 K := intLin c (fun i => z (false, i))
    let G (c : α → ℤ) : 𝓞 K := intLin c (fun i => z (true, i))
    let emb : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
    have hembinj : Function.Injective emb := K.val.injective.comp NumberField.RingOfIntegers.coe_injective
    have hemb (q : Bool) (c : α → ℤ) :
        emb (intLin c (fun i => z (q, i))) =
          (d : ℂ) * intLin c (fun i => if q then t i else u i) := by
      rw [intLin_map, ← intLin_mul_const]
      congr 1
      funext i
      exact hz (q, i)
    have hF (c : α → ℤ) : emb (F c) = f (w c) := by
      exact (hemb false c).trans (by
        change _ = ratLin _ (fun i => (c i : ℚ))
        rw [ratLin_int, intLin_mul_const]
        simp)
    have hcast : ((d.natAbs ^ 2 : ℕ) : ℂ) = (d : ℂ) ^ 2 := by
      simpa only [Int.cast_natCast, Int.cast_pow, Nat.cast_pow] using
        congrArg (fun a : ℤ => (a : ℂ)) (Int.natAbs_sq d)
    have hnorm' (q : Bool) (c : α → ℤ) (hc : c ∈ s) (σ : K →+* ℂ) :
        ‖σ ((intLin c (fun i => z (q, i)) : 𝓞 K) : K)‖ ≤ (B : ℝ) ^ L := by
      refine (intLin_embedding_bound c _ σ N B k hB hNB (hs c hc)
        (fun i => by simpa only [Nat.cast_pow] using hnorm (q, i) σ)).trans ?_
      apply pow_le_pow_right₀ hB1
      dsimp [L, m]
      omega
    have hFF : ((s.image F).card : ℝ) ≤ S := by
      refine hCb K hDeg B (d.natAbs ^ 2) hB (pow_pos (Int.natAbs_pos.mpr hd) _) ?_ (s.image F) ?_
      · calc
          _ ≤ (B ^ k) ^ 2 := Nat.pow_le_pow_left hdB _
          _ = B ^ (k * 2) := (pow_mul _ _ _).symm
          _ ≤ _ := by
            apply Nat.pow_le_pow_right (by omega)
            dsimp [L]
            omega
      · intro c hc
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hc
        refine ⟨G a', ?_, fun σ => ⟨hnorm' false a' ha' σ, hnorm' true a' ha' σ⟩⟩
        apply hembinj
        rw [map_mul, map_natCast, hcast, hF]
        change f (w a') * emb (intLin a' (fun i => z (true, i))) = _
        rw [hemb true]
        simp only [f, w, ratLin_int, intLin_mul_const, if_true]
        calc
          _ = (d : ℂ) ^ 2 * (intLin a' u * intLin a' t) := by ring
          _ = _ := by rw [hprod a' ha', mul_one]
    have hmap : s.image (f ∘ w) = (s.image F).image emb := by
      rw [Finset.image_image]
      congr 1
      funext c
      exact (hF c).symm
    rw [hmap, Finset.card_image_of_injective _ hembinj]
    exact hFF
  have hc := card_le_pow_of_linear_tests w s S hS htest
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hPow : (2 : ℝ) * ((m : ℝ) * e) ≤ ε := by
    have hh : (↑(2 * m + 1) : ℝ) * e = ε := by
      dsimp [e]
      have hp : (0 : ℝ) < (↑(2 * m + 1) : ℝ) := by positivity
      field_simp
    push_cast at hh
    nlinarith
  calc
    (s.card : ℝ) ≤ S ^ m := by simpa only [Module.finrank_pi, m] using hc
    _ = (C ^ m * (2 : ℝ) ^ ((m : ℝ) * e)) * (N : ℝ) ^ ((2 : ℝ) * ((m : ℝ) * e)) := by
      have he' : ((B : ℝ) ^ e) ^ m = (B : ℝ) ^ ((m : ℝ) * e) := by
        rw [mul_comm (m : ℝ), Real.rpow_mul (Nat.cast_nonneg B), Real.rpow_natCast]
      have hb' : (B : ℝ) = 2 * (N : ℝ) ^ 2 := by dsimp [B]; push_cast; rfl
      rw [show S ^ m = C ^ m * ((B : ℝ) ^ e) ^ m from mul_pow .., he', hb',
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
        ← Real.rpow_natCast_mul (by positivity) 2 ((m : ℝ) * e)]
      simp only [Nat.cast_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hPow) (by positivity)

end MO429251

open MO429251

theorem OMA.solution : type_of% @OMA.S_mo_429251.main := by
  classical
  intro ε hε
  obtain ⟨C, hC, hCC⟩ := product_progression_count (Fin 4) ε hε
  refine ⟨C, hC, ?_⟩
  intro n hn v _ _ c r hr
  let E := progression n v ∩ Metric.sphere c r
  change (E.ncard : ℝ) ≤ _
  have hE : E.Finite := (progression_finite n v).subset Set.inter_subset_left
  let S := hE.toFinset
  have hrepr (p : S) : ∃ a : Fin 3 → Fin (n + 1),
      ∑ i : Fin 3, ((a i).val : ℝ) • v i = (p : Plane) :=
    (hE.mem_toFinset.mp p.2).1
  choose a ha using hrepr
  let A (p : S) : Fin 4 → ℤ := Fin.cons 1 (fun i => ((a p i).val : ℤ))
  let x : Fin 4 → ℂ := Fin.cons (-(asComplex c) / (r : ℂ))
    (fun i => asComplex (v i) / (r : ℂ))
  let y : Fin 4 → ℂ := fun i => starRingEnd ℂ (x i)
  have heval (p : S) : intLin (A p) x = asComplex ((p : Plane) - c) / (r : ℂ) := by
    have h := congrArg asComplex (ha p)
    simp only [map_sum, map_smul, Complex.real_smul] at h
    push_cast at h
    unfold intLin
    rw [Fin.sum_univ_succ]
    simp only [A, x, Fin.cons_zero, Fin.cons_succ, Int.cast_one,
      one_mul, Int.cast_natCast, ← mul_div_assoc, ← Finset.sum_div, ← add_div, map_sub]
    congr 1
    rw [h]
    ring
  have hh (p : S) : intLin (A p) x * intLin (A p) y = 1 := by
    rw [show intLin (A p) y = starRingEnd ℂ (intLin (A p) x) from (intLin_map _ _ _).symm,
      heval]
    exact on_sphere_mul_conj (p : Plane) c r hr.ne' (hE.mem_toFinset.mp p.2).2
  have hinj : Function.Injective (fun p : S => intLin (A p) x) := by
    intro p q hpq
    change intLin (A p) x = intLin (A q) x at hpq
    rw [heval p, heval q] at hpq
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h := asComplex_injective (div_left_inj' hr' |>.mp hpq)
    apply Subtype.ext
    exact sub_left_inj.mp h
  let T := S.attach.image A
  have hcard : T.card = E.ncard := by
    rw [Finset.card_image_of_injective _ (fun p q h => hinj (congrArg (fun b => intLin b x) h)),
      Finset.card_attach]
    exact (Set.ncard_eq_toFinset_card E hE).symm
  rw [← hcard]
  refine hCC n hn T ?_ x y ?_ ?_
  · intro b hb i
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [A] using Nat.succ_le_of_lt hn
    · simpa [A] using (Nat.lt_succ_iff.mp (a p j).isLt)
  · intro b hb
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
    exact hh p
  · intro b hb b' hb' he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hb'
    exact congrArg A (hinj he)
