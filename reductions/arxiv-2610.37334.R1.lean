import OMAStatements.S_arxiv_2610_37334
import Mathlib

/-!
# Reduction of arxiv-2610.37334 (conjugacy growth series: rational if and only if virtually abelian)

Notation of the statement file. For a finite subset `S` of a group `G`, `conjugacyGrowth S` is the
power series whose `n`-th coefficient is the number of conjugacy classes of `G` that contain a
product of at most `n` elements of `S` (`coeff_conjugacyGrowth`). `RationalSeries F` says
`q * F = p` for polynomials `p`, `q` over `ℚ` with `q ≠ 0`. The target: for every finitely
presented group `G` and every finite symmetric generating set `S`, the series `conjugacyGrowth S`
is rational if and only if `G` is virtually abelian.

Proved here with no hypothesis:

* Rational series: `rationalSeries_add`, `rationalSeries_neg`, `rationalSeries_sub`,
  `rationalSeries_sum`, `rationalSeries_polynomial_mul`, `rationalSeries_X_pow_mul`,
  `rationalSeries_of_polynomial_mul`, `rationalSeries_of_one_sub_X_mul`,
  `rationalSeries_mk_of_finite_support`, `rationalSeries_mk_cumulative` (partial sums),
  `rationalSeries_mk_of_eventually_const`.
* `mem_classesOfWords`, `coeff_conjugacyGrowth`: the classes and the coefficients in terms of
  lists of elements of `S`.
* `rationalSeries_conjugacyGrowth_of_finite_conjClasses`: a group with finitely many conjugacy
  classes has a rational series, for every finite `S`. `iff_of_finite`: the target holds for every
  finite group.
* `rationalSeries_conjugacyGrowth_of_commute`: in an abelian group the series is rational for
  every finite subset `S` (symmetry and generation are not needed). This is the rationality of the
  growth series of a finitely generated abelian group for an arbitrary finite generating set.
  The proof: `exists_normalForms` takes the lexicographically least exponent vector in each fibre
  of the map `ℕ^(k+1) → G × ℕ` (exponents of the `k` elements of `S` and one slack variable, to
  the product and the degree). The normal forms are a down-set of `ℕ^(k+1)`. Then
  `rationalSeries_downset`: the series that counts the points of a down-set of `ℕ^k` by degree is
  rational. The induction on `k` cuts the down-set into slices, and the slices are constant from
  some index on by Dickson's lemma (`downsets_stabilize`).
* `conjugacyGrowth_eq_of_mulEquiv`, `virtuallyAbelian_of_mulEquiv`, `exists_transfer`,
  `exists_small_model`: the series and the two group properties are invariant under isomorphism,
  and a finitely presented group in any universe is isomorphic to one in `Type`.
* `finite_of_virtuallyAbelian_of_finite_conjClasses`, `finite_of_target_of_finite_conjClasses`:
  the target implies that every finitely presented group with finitely many conjugacy classes is
  finite.

The reduction is `main : H1 → H2 → target`.

* `H1`: the series is rational for an infinite, non-abelian, virtually abelian group in `Type`.
  This is part of a theorem of Evetts (Rational growth in virtually abelian groups, Illinois J.
  Math. 63 (2019)). It is not formalized here.
* `H2`: the open direction for groups in `Type`. A finitely presented group that is not virtually
  abelian has an irrational series for every finite symmetric generating set.

The finite groups, the abelian groups and the change of universe are done in this file.
-/

namespace OMA.R_arxiv_2610_37334_R1

open OMA.S_arxiv_2610_37334

universe u v

/-- Evetts: rationality for infinite, non-abelian, virtually abelian groups in `Type`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], VirtuallyAbelian G → Infinite G → (∃ a b : G, a * b ≠ b * a) →
    ∀ S : Finset G, (∀ a ∈ S, a⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      RationalSeries (conjugacyGrowth S)

/-- The open direction, for groups in `Type`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], HasFinitePresentation G → ¬ VirtuallyAbelian G →
    ∀ S : Finset G, (∀ a ∈ S, a⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      ¬ RationalSeries (conjugacyGrowth S)

/-! ### Rational power series -/

theorem coeff_algebraMap (p : Polynomial ℚ) (n : ℕ) :
    PowerSeries.coeff n (algebraMap (Polynomial ℚ) (PowerSeries ℚ) p) = p.coeff n := by
  rw [PowerSeries.algebraMap_apply']
  simp

theorem algebraMap_X :
    algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X = PowerSeries.X := by
  ext n
  simp [coeff_algebraMap, Polynomial.coeff_X, PowerSeries.coeff_X, eq_comm]

theorem rationalSeries_algebraMap (p : Polynomial ℚ) :
    RationalSeries (algebraMap (Polynomial ℚ) (PowerSeries ℚ) p) :=
  ⟨p, 1, one_ne_zero, by rw [map_one, one_mul]⟩

theorem rationalSeries_zero : RationalSeries 0 :=
  ⟨0, 1, one_ne_zero, by simp⟩

theorem rationalSeries_add {F G : PowerSeries ℚ} (hF : RationalSeries F)
    (hG : RationalSeries G) : RationalSeries (F + G) := by
  obtain ⟨p, q, hq, h⟩ := hF
  obtain ⟨p', q', hq', h'⟩ := hG
  refine ⟨p * q' + p' * q, q * q', mul_ne_zero hq hq', ?_⟩
  simp only [map_mul, map_add]
  rw [← h, ← h']
  ring

theorem rationalSeries_neg {F : PowerSeries ℚ} (hF : RationalSeries F) : RationalSeries (-F) := by
  obtain ⟨p, q, hq, h⟩ := hF
  refine ⟨-p, q, hq, ?_⟩
  rw [map_neg, ← h]
  ring

theorem rationalSeries_sub {F G : PowerSeries ℚ} (hF : RationalSeries F)
    (hG : RationalSeries G) : RationalSeries (F - G) := by
  rw [sub_eq_add_neg]
  exact rationalSeries_add hF (rationalSeries_neg hG)

theorem rationalSeries_polynomial_mul (r : Polynomial ℚ) {F : PowerSeries ℚ}
    (hF : RationalSeries F) :
    RationalSeries (algebraMap (Polynomial ℚ) (PowerSeries ℚ) r * F) := by
  obtain ⟨p, q, hq, h⟩ := hF
  refine ⟨r * p, q, hq, ?_⟩
  rw [map_mul, ← h]
  ring

theorem rationalSeries_X_pow_mul (j : ℕ) {F : PowerSeries ℚ} (hF : RationalSeries F) :
    RationalSeries (PowerSeries.X ^ j * F) := by
  have h := rationalSeries_polynomial_mul (Polynomial.X ^ j) hF
  rwa [map_pow, algebraMap_X] at h

theorem rationalSeries_of_polynomial_mul (r : Polynomial ℚ) (hr : r ≠ 0) {F : PowerSeries ℚ}
    (hF : RationalSeries (algebraMap (Polynomial ℚ) (PowerSeries ℚ) r * F)) :
    RationalSeries F := by
  obtain ⟨p, q, hq, h⟩ := hF
  refine ⟨p, q * r, mul_ne_zero hq hr, ?_⟩
  rw [map_mul, mul_assoc, h]

theorem rationalSeries_of_one_sub_X_mul {F : PowerSeries ℚ}
    (hF : RationalSeries ((1 - PowerSeries.X) * F)) : RationalSeries F := by
  refine rationalSeries_of_polynomial_mul (1 - Polynomial.X) ?_ ?_
  · intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0
  · rwa [map_sub, map_one, algebraMap_X]

theorem rationalSeries_sum {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, RationalSeries (F i)) : RationalSeries (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rationalSeries_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rationalSeries_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem rationalSeries_mk_of_finite_support (d : ℕ → ℚ) (n₀ : ℕ) (h : ∀ n, n₀ < n → d n = 0) :
    RationalSeries (PowerSeries.mk d) := by
  have hd : PowerSeries.mk d = algebraMap (Polynomial ℚ) (PowerSeries ℚ)
      (∑ i ∈ Finset.range (n₀ + 1), Polynomial.monomial i (d i)) := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_algebraMap, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hn
    · rfl
    · exact h n (by omega)
  rw [hd]
  exact rationalSeries_algebraMap _

theorem rationalSeries_mk_cumulative (a : ℕ → ℚ) (h : RationalSeries (PowerSeries.mk a)) :
    RationalSeries (PowerSeries.mk fun n => ∑ i ∈ Finset.range (n + 1), a i) := by
  apply rationalSeries_of_one_sub_X_mul
  have hmul : (1 - PowerSeries.X) * (PowerSeries.mk fun n => ∑ i ∈ Finset.range (n + 1), a i) =
      PowerSeries.mk a := by
    ext n
    rw [sub_mul, one_mul, map_sub]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, Finset.sum_range_succ _ (n + 1)]
      ring
  rw [hmul]
  exact h

theorem rationalSeries_mk_of_eventually_const (a : ℕ → ℚ) (n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → a n = a n₀) : RationalSeries (PowerSeries.mk a) := by
  have hd : RationalSeries (PowerSeries.mk fun n => if n = 0 then a 0 else a n - a (n - 1)) := by
    apply rationalSeries_mk_of_finite_support _ n₀
    intro n hn
    have h0 : n ≠ 0 := by omega
    simp only [h0, ↓reduceIte]
    rw [h n (by omega), h (n - 1) (by omega), sub_self]
  have hsum : ∀ n, ∑ i ∈ Finset.range (n + 1), (if i = 0 then a 0 else a i - a (i - 1)) = a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : n + 1 ≠ 0 := by omega
      simp only [h1, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hc := rationalSeries_mk_cumulative _ hd
  simp only [hsum] at hc
  exact hc

theorem eventually_const_of_monotone_of_bounded (c : ℕ → ℕ) (hc : Monotone c) (B : ℕ)
    (hB : ∀ n, c n ≤ B) : ∃ n₀, ∀ n, n₀ ≤ n → c n = c n₀ := by
  have hbdd : BddAbove (Set.range c) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
  obtain ⟨n₀, hn₀⟩ := Nat.sSup_mem (Set.range_nonempty c) hbdd
  refine ⟨n₀, fun n hn => le_antisymm ?_ (hc hn)⟩
  rw [hn₀]
  exact le_csSup hbdd (Set.mem_range_self n)

/-! ### The conjugacy growth series -/

theorem mem_classesOfWords {G : Type u} [Group G] (S : Finset G) (n : ℕ) (c : ConjClasses G) :
    c ∈ classesOfWords S n ↔
      ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ ConjClasses.mk l.prod = c := by
  unfold classesOfWords
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨word, rfl⟩
    refine ⟨List.ofFn fun i => (word i).val, by simp, ?_, rfl⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (word i).2
  · rintro ⟨l, rfl, hl, rfl⟩
    refine ⟨fun i => ⟨l.get i, hl _ (List.get_mem l i)⟩, ?_⟩
    exact congrArg (fun m : List G => ConjClasses.mk m.prod) (List.ofFn_get l)

theorem coeff_conjugacyGrowth {G : Type u} [Group G] (S : Finset G) (n : ℕ) :
    PowerSeries.coeff n (conjugacyGrowth S) =
      (Set.ncard {c : ConjClasses G | ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, x ∈ S) ∧
        ConjClasses.mk l.prod = c} : ℚ) := by
  unfold conjugacyGrowth
  rw [PowerSeries.coeff_mk, ← Set.ncard_coe_finset]
  refine congrArg (fun s : Set (ConjClasses G) => (s.ncard : ℚ)) ?_
  ext c
  simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Finset.mem_coe, Set.mem_Iio,
    mem_classesOfWords, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, l, rfl, hS, rfl⟩
    exact ⟨l, by omega, hS, rfl⟩
  · rintro ⟨l, hl, hS, rfl⟩
    exact ⟨l.length, by omega, l, rfl, hS, rfl⟩

theorem rationalSeries_conjugacyGrowth_of_finite_conjClasses {G : Type u} [Group G]
    [Finite (ConjClasses G)] (S : Finset G) : RationalSeries (conjugacyGrowth S) := by
  have hmono : Monotone fun n => Set.ncard {c : ConjClasses G | ∃ l : List G, l.length ≤ n ∧
      (∀ x ∈ l, x ∈ S) ∧ ConjClasses.mk l.prod = c} := by
    intro m n hmn
    beta_reduce
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro c ⟨l, hl, hS, rfl⟩
    exact ⟨l, hl.trans hmn, hS, rfl⟩
  obtain ⟨n₀, hn₀⟩ := eventually_const_of_monotone_of_bounded _ hmono (Nat.card (ConjClasses G))
    (fun n => Set.ncard_le_card _)
  have h : conjugacyGrowth S = PowerSeries.mk fun n => ((Set.ncard {c : ConjClasses G |
      ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, x ∈ S) ∧ ConjClasses.mk l.prod = c} : ℕ) : ℚ) := by
    ext n
    rw [coeff_conjugacyGrowth, PowerSeries.coeff_mk]
  rw [h]
  apply rationalSeries_mk_of_eventually_const _ n₀
  intro n hn
  exact congrArg (Nat.cast : ℕ → ℚ) (hn₀ n hn)

theorem virtuallyAbelian_of_finite {G : Type u} [Group G] [Finite G] : VirtuallyAbelian G :=
  ⟨⊥, inferInstance, fun _ _ => Subsingleton.elim _ _⟩

theorem virtuallyAbelian_of_commute {G : Type u} [Group G] (hc : ∀ a b : G, a * b = b * a) :
    VirtuallyAbelian G :=
  ⟨⊤, inferInstance, fun a b => Subtype.ext (hc a b)⟩

theorem iff_of_finite {G : Type u} [Group G] [Finite G] (S : Finset G) :
    RationalSeries (conjugacyGrowth S) ↔ VirtuallyAbelian G := by
  have : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  exact ⟨fun _ => virtuallyAbelian_of_finite,
    fun _ => rationalSeries_conjugacyGrowth_of_finite_conjClasses S⟩

/-! ### Invariance under isomorphism, and a model in `Type` -/

theorem virtuallyAbelian_of_mulEquiv {G' : Type v} {G : Type u} [Group G'] [Group G]
    (e : G' ≃* G) (h : VirtuallyAbelian G) : VirtuallyAbelian G' := by
  obtain ⟨H, hfi, hcomm⟩ := h
  refine ⟨H.comap e.toMonoidHom, ⟨?_⟩, ?_⟩
  · rw [Subgroup.index_comap_of_surjective H e.surjective]
    exact hfi.index_ne_zero
  · intro a b
    apply Subtype.ext
    apply e.injective
    have h1 := congrArg Subtype.val (hcomm ⟨e a.1, a.2⟩ ⟨e b.1, b.2⟩)
    show e (a.1 * b.1) = e (b.1 * a.1)
    rw [map_mul, map_mul]
    exact h1

theorem conjugacyGrowth_eq_of_mulEquiv {G' : Type v} {G : Type u} [Group G'] [Group G]
    (e : G' ≃* G) (S' : Finset G') (S : Finset G) (hS : ∀ y : G', y ∈ S' ↔ e y ∈ S) :
    conjugacyGrowth S' = conjugacyGrowth S := by
  have hinj : Function.Injective (ConjClasses.map e.toMonoidHom) := by
    apply Function.LeftInverse.injective (g := ConjClasses.map e.symm.toMonoidHom)
    intro c
    obtain ⟨a, rfl⟩ := ConjClasses.exists_rep c
    show ConjClasses.mk (e.symm (e a)) = ConjClasses.mk a
    rw [e.symm_apply_apply]
  ext n
  rw [coeff_conjugacyGrowth, coeff_conjugacyGrowth]
  congr 1
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext c
  constructor
  · rintro ⟨c', ⟨l, hl1, hl2, rfl⟩, rfl⟩
    refine ⟨l.map e, by simpa using hl1, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hS y).mp (hl2 y hy)
    · show ConjClasses.mk (l.map e).prod = ConjClasses.mk (e l.prod)
      rw [map_list_prod]
  · rintro ⟨l, hl1, hl2, rfl⟩
    refine ⟨ConjClasses.mk (l.map e.symm).prod, ⟨l.map e.symm, by simpa using hl1, ?_, rfl⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [hS, e.apply_symm_apply]
      exact hl2 y hy
    · show ConjClasses.mk (e (l.map e.symm).prod) = ConjClasses.mk l.prod
      rw [map_list_prod, List.map_map]
      simp

theorem exists_transfer {G' : Type v} {G : Type u} [Group G'] [Group G] (e : G' ≃* G)
    (S : Finset G) (hsym : ∀ a ∈ S, a⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ S' : Finset G', (∀ a ∈ S', a⁻¹ ∈ S') ∧ Subgroup.closure (S' : Set G') = ⊤ ∧
      conjugacyGrowth S' = conjugacyGrowth S := by
  classical
  have hmem : ∀ y : G', y ∈ S.preimage e e.injective.injOn ↔ e y ∈ S :=
    fun y => Finset.mem_preimage
  refine ⟨S.preimage e e.injective.injOn, ?_, ?_, conjugacyGrowth_eq_of_mulEquiv e _ S hmem⟩
  · intro a ha
    rw [hmem] at ha ⊢
    rw [map_inv]
    exact hsym _ ha
  · have himg : (e.toMonoidHom '' ((S.preimage e e.injective.injOn : Finset G') : Set G')) =
        (S : Set G) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hmem y).mp hy
      · intro hx
        exact ⟨e.symm x, (hmem _).mpr (by rw [e.apply_symm_apply]; exact hx),
          e.apply_symm_apply x⟩
    have h1 : (Subgroup.closure ((S.preimage e e.injective.injOn : Finset G') : Set G')).map
        e.toMonoidHom = ⊤ := by
      rw [MonoidHom.map_closure, himg, hgen]
    have h2 := Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective
      (Subgroup.closure ((S.preimage e e.injective.injOn : Finset G') : Set G'))
    rw [h1, Subgroup.comap_top] at h2
    exact h2.symm

theorem exists_small_model {G : Type u} [Group G] (h : HasFinitePresentation G) :
    ∃ (Q : Type) (_ : Group Q), HasFinitePresentation Q ∧ Nonempty (Q ≃* G) := by
  obtain ⟨a, rels, pres, hsurj, hker⟩ := h
  refine ⟨FreeGroup (Fin a) ⧸ pres.ker, inferInstance,
    ⟨a, rels, QuotientGroup.mk' pres.ker, QuotientGroup.mk'_surjective _, ?_⟩,
    ⟨QuotientGroup.quotientKerEquivOfSurjective pres hsurj⟩⟩
  rw [QuotientGroup.ker_mk', hker]

/-! ### Counting the points of a down-set of `ℕ^k` by degree -/

theorem sum_antidiagonalTuple_succ (k n : ℕ) (f : (Fin (k + 1) → ℕ) → ℚ) :
    ∑ w ∈ Finset.Nat.antidiagonalTuple (k + 1) n, f w =
      ∑ j ∈ Finset.range (n + 1), ∑ u ∈ Finset.Nat.antidiagonalTuple k (n - j),
        f (Fin.cons j u) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun w _ => (⟨w 0, Fin.tail w⟩ : Σ _ : ℕ, Fin k → ℕ))
    (fun x _ => Fin.cons x.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hw
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨by omega, ?_⟩
    show ∑ i : Fin k, w i.succ = n - w 0
    omega
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hx
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro w _
    exact Fin.cons_self_tail w
  · intro x _
    simp
  · intro w _
    rw [Fin.cons_self_tail]

theorem rationalSeries_of_slices (a : ℕ → ℕ → ℚ) (J : ℕ) (c : ℕ → ℚ)
    (hc : ∀ n, c n = ∑ j ∈ Finset.range (n + 1), a (min j J) (n - j))
    (ha : ∀ j, j ≤ J → RationalSeries (PowerSeries.mk (a j))) :
    RationalSeries (PowerSeries.mk c) := by
  have hB : RationalSeries (PowerSeries.mk fun n => ∑ i ∈ Finset.range (n + 1), a J i) :=
    rationalSeries_mk_cumulative _ (ha J le_rfl)
  have hD : RationalSeries (∑ j ∈ Finset.range J,
      PowerSeries.X ^ j * (PowerSeries.mk (a j) - PowerSeries.mk (a J))) :=
    rationalSeries_sum _ _ fun j hj => rationalSeries_X_pow_mul j
      (rationalSeries_sub (ha j (Finset.mem_range.mp hj).le) (ha J le_rfl))
  have hEq : PowerSeries.mk c = (PowerSeries.mk fun n => ∑ i ∈ Finset.range (n + 1), a J i) +
      ∑ j ∈ Finset.range J, PowerSeries.X ^ j * (PowerSeries.mk (a j) - PowerSeries.mk (a J)) := by
    ext n
    simp only [map_add, map_sum, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', map_sub]
    rw [hc n]
    have h1 : ∑ j ∈ Finset.range (n + 1), (a (min j J) (n - j) - a J (n - j)) =
        ∑ j ∈ Finset.range J, if j ≤ n then a j (n - j) - a J (n - j) else 0 := by
      rw [← Finset.sum_filter,
        ← Finset.sum_filter_of_ne (s := Finset.range (n + 1)) (p := fun j => j < J)]
      · refine Finset.sum_congr ?_ ?_
        · ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        · intro j hj
          rw [min_eq_left (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le]
      · intro j _ hne
        by_contra hj
        apply hne
        rw [min_eq_right (not_lt.mp hj), sub_self]
    have h2 : ∑ j ∈ Finset.range (n + 1), a J (n - j) = ∑ i ∈ Finset.range (n + 1), a J i := by
      have h3 := Finset.sum_range_reflect (fun i => a J i) (n + 1)
      simpa using h3
    rw [Finset.sum_sub_distrib] at h1
    linarith
  rw [hEq]
  exact rationalSeries_add hB hD

theorem downsets_stabilize (k : ℕ) (D : ℕ → Set (Fin k → ℕ))
    (hdown : ∀ j v w, v ≤ w → w ∈ D j → v ∈ D j) (hanti : ∀ j, D (j + 1) ⊆ D j) :
    ∃ J, ∀ j, J ≤ j → D j = D J := by
  by_contra hcon
  push Not at hcon
  have hanti' : ∀ i j, i ≤ j → D j ⊆ D i := fun i j hij => antitone_nat_of_succ_le hanti hij
  choose g hg using hcon
  have hx : ∀ J, ∃ v, v ∈ D J ∧ v ∉ D (g J) := by
    intro J
    by_contra h
    push Not at h
    exact (hg J).2 (Set.Subset.antisymm (hanti' _ _ (hg J).1) h)
  choose x hx using hx
  have hmono : Monotone fun i => g^[i] 0 := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact (hg _).1
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (α := Fin k → ℕ) (fun i => x (g^[i] 0))
  have h1 : x (g^[n] 0) ∈ D (g^[n] 0) := (hx _).1
  have h2 : g^[m + 1] 0 ≤ g^[n] 0 := hmono (Nat.succ_le_of_lt hmn)
  have h3 : x (g^[n] 0) ∈ D (g^[m + 1] 0) := hanti' _ _ h2 h1
  rw [Function.iterate_succ_apply'] at h3
  exact (hx (g^[m] 0)).2 (hdown _ _ _ hle h3)

theorem rationalSeries_downset : ∀ (k : ℕ) (N : Set (Fin k → ℕ)),
    (∀ v w, v ≤ w → w ∈ N → v ∈ N) →
    RationalSeries (PowerSeries.mk fun n =>
      ∑ v ∈ Finset.Nat.antidiagonalTuple k n, N.indicator (fun _ => (1 : ℚ)) v) := by
  classical
  intro k
  induction k with
  | zero =>
    intro N _
    apply rationalSeries_mk_of_finite_support _ 0
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp
  | succ k ih =>
    intro N hdown
    have hD : ∀ j v w, v ≤ w → w ∈ {u : Fin k → ℕ | Fin.cons j u ∈ N} →
        v ∈ {u : Fin k → ℕ | Fin.cons j u ∈ N} := by
      intro j v w hvw hw
      exact hdown (Fin.cons j v) (Fin.cons j w) (Fin.cons_le_cons.mpr ⟨le_rfl, hvw⟩) hw
    have hanti : ∀ j, {u : Fin k → ℕ | Fin.cons (j + 1) u ∈ N} ⊆
        {u : Fin k → ℕ | Fin.cons j u ∈ N} := by
      intro j u hu
      exact hdown (Fin.cons j u) (Fin.cons (j + 1) u)
        (Fin.cons_le_cons.mpr ⟨Nat.le_succ j, le_rfl⟩) hu
    obtain ⟨J, hJ⟩ := downsets_stabilize k (fun j => {u : Fin k → ℕ | Fin.cons j u ∈ N}) hD hanti
    apply rationalSeries_of_slices
      (fun j m => ∑ u ∈ Finset.Nat.antidiagonalTuple k m,
        {u : Fin k → ℕ | Fin.cons j u ∈ N}.indicator (fun _ => (1 : ℚ)) u) J
    · intro n
      rw [sum_antidiagonalTuple_succ]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmin : {u : Fin k → ℕ | Fin.cons (min j J) u ∈ N} =
          {u : Fin k → ℕ | Fin.cons j u ∈ N} := by
        rcases le_total j J with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h]
          exact (hJ j h).symm
      rw [hmin]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [Set.indicator_apply]
    · intro j _
      exact ih _ (hD j)

/-! ### Normal forms in a commutative monoid -/

theorem exists_normalForms (k : ℕ) {M : Type*} (φ : (Fin k → ℕ) → M)
    (hφ : ∀ v v' w, φ v = φ v' → φ (v + w) = φ (v' + w)) :
    ∃ N : Set (Fin k → ℕ), (∀ v w, v ≤ w → w ∈ N → v ∈ N) ∧ (∀ v, ∃ w ∈ N, φ w = φ v) ∧
      (∀ v ∈ N, ∀ w ∈ N, φ v = φ w → v = w) := by
  let m : MonomialOrder (Fin k) := MonomialOrder.lex
  let ρ : (Fin k → ℕ) ≃+ m.syn := Finsupp.addEquivFunOnFinite.symm.trans m.toSyn
  refine ⟨{v | ∀ v', φ v' = φ v → ρ v ≤ ρ v'}, ?_, ?_, ?_⟩
  · intro v w hvw hw v' hv'
    obtain ⟨u, rfl⟩ := exists_add_of_le hvw
    have h := hw (v' + u) (hφ _ _ u hv')
    rw [map_add, map_add] at h
    exact le_of_add_le_add_right h
  · intro v
    obtain ⟨r, ⟨w, hw, rfl⟩, hmin⟩ := wellFounded_lt.has_min
      {r : m.syn | ∃ w, φ w = φ v ∧ ρ w = r} ⟨ρ v, v, rfl, rfl⟩
    refine ⟨w, fun v' hv' => ?_, hw⟩
    exact not_lt.mp (hmin (ρ v') ⟨v', hv'.trans hw, rfl⟩)
  · intro v hv w hw h
    exact ρ.injective (le_antisymm (hv w h.symm) (hw v h))

theorem sum_pi_single_one {k : ℕ} (i : Fin k) : ∑ j, (Pi.single i 1 : Fin k → ℕ) j = 1 := by
  simp

theorem prod_pow_pi_single {M : Type*} [CommMonoid M] {k : ℕ} (t : Fin k → M) (i : Fin k) :
    ∏ j, t j ^ (Pi.single i 1 : Fin k → ℕ) j = t i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem exists_vec_of_list {M : Type*} [CommMonoid M] {k : ℕ} (t : Fin k → M) (l : List M)
    (hl : ∀ g ∈ l, ∃ i, t i = g) :
    ∃ x : Fin k → ℕ, ∑ i, x i = l.length ∧ ∏ i, t i ^ x i = l.prod := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons g l ih =>
    obtain ⟨i, rfl⟩ := hl g (by simp)
    obtain ⟨x, hx1, hx2⟩ := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
    refine ⟨Pi.single i 1 + x, ?_, ?_⟩
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, sum_pi_single_one, hx1, List.length_cons, add_comm]
    · simp only [Pi.add_apply, pow_add]
      rw [Finset.prod_mul_distrib, prod_pow_pi_single, hx2, List.prod_cons]

theorem exists_list_of_vec {M : Type*} [CommMonoid M] {k : ℕ} (t : Fin k → M) :
    ∀ (n : ℕ) (x : Fin k → ℕ), ∑ i, x i = n →
      ∃ l : List M, l.length = n ∧ (∀ g ∈ l, ∃ i, t i = g) ∧ l.prod = ∏ i, t i ^ x i := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by
      funext i
      exact Finset.sum_eq_zero_iff.mp hx i (Finset.mem_univ i)
    subst hx0
    exact ⟨[], rfl, by simp, by simp⟩
  | succ n ih =>
    intro x hx
    have hex : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero fun i _ => h i] at hx
      omega
    obtain ⟨i, hi⟩ := hex
    obtain ⟨y, rfl⟩ : ∃ y : Fin k → ℕ, x = (Pi.single i 1 : Fin k → ℕ) + y := by
      refine ⟨Function.update x i (x i - 1), ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj
        show x j = (Pi.single j 1 : Fin k → ℕ) j + Function.update x j (x j - 1) j
        rw [Pi.single_eq_same, Function.update_self]
        omega
      · show x j = (Pi.single i 1 : Fin k → ℕ) j + Function.update x i (x i - 1) j
        rw [Pi.single_eq_of_ne hj, Function.update_of_ne hj, zero_add]
    simp only [Pi.add_apply] at hx
    rw [Finset.sum_add_distrib, sum_pi_single_one] at hx
    obtain ⟨l, hl1, hl2, hl3⟩ := ih y (by omega)
    refine ⟨t i :: l, by simp [hl1], ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨i, rfl⟩
      · exact hl2 g hg
    · simp only [Pi.add_apply, pow_add]
      rw [Finset.prod_mul_distrib, prod_pow_pi_single, List.prod_cons, hl3]

/-! ### Abelian groups -/

theorem rationalSeries_conjugacyGrowth_commGroup {G : Type u} [CommGroup G] (S : Finset G) :
    RationalSeries (conjugacyGrowth S) := by
  classical
  have ht1 : ∀ i : Fin S.card, (S.equivFin.symm i).val ∈ S := fun i => (S.equivFin.symm i).2
  have ht2 : ∀ g ∈ S, ∃ i : Fin S.card, (S.equivFin.symm i).val = g :=
    fun g hg => ⟨S.equivFin ⟨g, hg⟩, by simp⟩
  have hφ : ∀ v v' w : Fin (S.card + 1) → ℕ,
      ((∏ i, (S.equivFin.symm i).val ^ v i.succ, ∑ i, v i) : G × ℕ) =
        (∏ i, (S.equivFin.symm i).val ^ v' i.succ, ∑ i, v' i) →
      ((∏ i, (S.equivFin.symm i).val ^ (v + w) i.succ, ∑ i, (v + w) i) : G × ℕ) =
        (∏ i, (S.equivFin.symm i).val ^ (v' + w) i.succ, ∑ i, (v' + w) i) := by
    intro v v' w h
    simp only [Prod.mk.injEq] at h ⊢
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Finset.sum_add_distrib, h.1, h.2,
      and_self]
  obtain ⟨N, hdown, hex, huniq⟩ := exists_normalForms (S.card + 1)
    (fun w : Fin (S.card + 1) → ℕ =>
      ((∏ i, (S.equivFin.symm i).val ^ w i.succ, ∑ i, w i) : G × ℕ)) hφ
  have hcoeff : ∀ n, PowerSeries.coeff n (conjugacyGrowth S) =
      ∑ w ∈ Finset.Nat.antidiagonalTuple (S.card + 1) n, N.indicator (fun _ => (1 : ℚ)) w := by
    intro n
    rw [coeff_conjugacyGrowth]
    have hcard : ∑ w ∈ Finset.Nat.antidiagonalTuple (S.card + 1) n,
        N.indicator (fun _ => (1 : ℚ)) w =
          (((Finset.Nat.antidiagonalTuple (S.card + 1) n).filter (· ∈ N)).card : ℚ) := by
      simp [Set.indicator_apply]
    rw [hcard, ← Set.ncard_coe_finset]
    congr 1
    symm
    apply Set.ncard_congr (fun w _ => ConjClasses.mk (∏ i, (S.equivFin.symm i).val ^ w i.succ))
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hw
      obtain ⟨l, hl1, hl2, hl3⟩ :=
        exists_list_of_vec (fun i : Fin S.card => (S.equivFin.symm i).val) _
          (fun i => w i.succ) rfl
      refine ⟨l, ?_, fun g hg => ?_, by rw [hl3]⟩
      · have h1 := hw.1
        rw [Fin.sum_univ_succ] at h1
        omega
      · obtain ⟨i, rfl⟩ := hl2 g hg
        exact ht1 i
    · intro w w' hw hw' h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hw hw'
      exact huniq w hw.2 w' hw'.2 (Prod.ext (ConjClasses.mk_injective h) (hw.1.trans hw'.1.symm))
    · rintro c ⟨l, hl1, hl2, rfl⟩
      obtain ⟨x, hx1, hx2⟩ := exists_vec_of_list (fun i : Fin S.card => (S.equivFin.symm i).val) l
        (fun g hg => ht2 g (hl2 g hg))
      obtain ⟨w, hwN, hw⟩ := hex (Fin.cons (n - l.length) x)
      simp only [Prod.mk.injEq, Fin.cons_succ] at hw
      refine ⟨w, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
        refine ⟨?_, hwN⟩
        rw [hw.2, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · rw [hw.1, hx2]
  have hEq : conjugacyGrowth S = PowerSeries.mk fun n =>
      ∑ w ∈ Finset.Nat.antidiagonalTuple (S.card + 1) n, N.indicator (fun _ => (1 : ℚ)) w := by
    ext n
    rw [hcoeff, PowerSeries.coeff_mk]
  rw [hEq]
  exact rationalSeries_downset (S.card + 1) N hdown

theorem rationalSeries_conjugacyGrowth_of_commute {G : Type u} [Group G]
    (hc : ∀ a b : G, a * b = b * a) (S : Finset G) : RationalSeries (conjugacyGrowth S) := by
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hc }
  exact rationalSeries_conjugacyGrowth_commGroup S

/-! ### Groups with finitely many conjugacy classes -/

theorem exists_generators_of_hasFinitePresentation {G : Type u} [Group G]
    (h : HasFinitePresentation G) :
    ∃ S : Finset G, (∀ a ∈ S, a⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ := by
  classical
  obtain ⟨a, rels, pres, hsurj, -⟩ := h
  have h1 : Subgroup.closure (pres '' Set.range (FreeGroup.of : Fin a → FreeGroup (Fin a))) =
      ⊤ := by
    rw [← MonoidHom.map_closure, FreeGroup.closure_range_of,
      Subgroup.map_top_of_surjective pres hsurj]
  refine ⟨Finset.univ.image (fun i : Fin a => pres (FreeGroup.of i)) ∪
    Finset.univ.image (fun i : Fin a => (pres (FreeGroup.of i))⁻¹), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [inv_inv]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · rw [eq_top_iff, ← h1]
    apply Subgroup.closure_mono
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

theorem finite_of_virtuallyAbelian_of_finite_conjClasses {G : Type u} [Group G]
    (h : VirtuallyAbelian G) [Finite (ConjClasses G)] : Finite G := by
  obtain ⟨H, hfi, hcomm⟩ := h
  have hclass : ∀ x : G, x ∈ H → {y : G | IsConj x y}.Finite := by
    intro x hx
    have hlift : ∀ a b : G, (QuotientGroup.leftRel H) a b → a * x * a⁻¹ = b * x * b⁻¹ := by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      have hk : a⁻¹ * b * x = x * (a⁻¹ * b) :=
        congrArg Subtype.val (hcomm ⟨a⁻¹ * b, hab⟩ ⟨x, hx⟩)
      calc a * x * a⁻¹ = a * (x * (a⁻¹ * b)) * (a⁻¹ * b)⁻¹ * a⁻¹ := by group
        _ = a * (a⁻¹ * b * x) * (a⁻¹ * b)⁻¹ * a⁻¹ := by rw [← hk]
        _ = b * x * b⁻¹ := by group
    have hsub : {y : G | IsConj x y} ⊆
        Set.range (fun q : G ⧸ H => Quotient.liftOn' q (fun a => a * x * a⁻¹) hlift) := by
      intro y hy
      obtain ⟨c, hc⟩ := isConj_iff.mp hy
      exact ⟨QuotientGroup.mk c, hc⟩
    exact (Set.finite_range _).subset hsub
  have hH : (H : Set G).Finite := by
    have hpiece : ∀ c : ConjClasses G, {y : G | y ∈ H ∧ ConjClasses.mk y = c}.Finite := by
      intro c
      by_cases hne : ∃ x, x ∈ H ∧ ConjClasses.mk x = c
      · obtain ⟨x, hx, rfl⟩ := hne
        refine (hclass x hx).subset ?_
        rintro y ⟨-, hy⟩
        exact ConjClasses.mk_eq_mk_iff_isConj.mp hy.symm
      · refine Set.Finite.subset Set.finite_empty ?_
        rintro y ⟨hy, hyc⟩
        exact absurd ⟨y, hy, hyc⟩ hne
    refine (Set.finite_iUnion hpiece).subset ?_
    intro y hy
    exact Set.mem_iUnion.mpr ⟨ConjClasses.mk y, hy, rfl⟩
  have hHfin : Finite H := hH.to_subtype
  have hcard : Nat.card H * H.index = Nat.card G := H.card_mul_index
  apply Nat.finite_of_card_ne_zero
  rw [← hcard]
  exact mul_ne_zero Nat.card_pos.ne' hfi.index_ne_zero

theorem finite_of_target_of_finite_conjClasses
    (hmain : type_of% @OMA.S_arxiv_2610_37334.main.{u}) (G : Type u) [Group G]
    (hfp : HasFinitePresentation G) [Finite (ConjClasses G)] : Finite G := by
  obtain ⟨S, hsym, hgen⟩ := exists_generators_of_hasFinitePresentation hfp
  exact finite_of_virtuallyAbelian_of_finite_conjClasses
    ((hmain G hfp S hsym hgen).mp (rationalSeries_conjugacyGrowth_of_finite_conjClasses S))

/-! ### The reduction -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_37334.main := by
  intro h1 h2 G _ hfp S hsym hgen
  by_cases hfin : Finite G
  · exact iff_of_finite S
  by_cases hcomm : ∀ a b : G, a * b = b * a
  · exact ⟨fun _ => virtuallyAbelian_of_commute hcomm,
      fun _ => rationalSeries_conjugacyGrowth_of_commute hcomm S⟩
  obtain ⟨Q, _, hQ, ⟨e⟩⟩ := exists_small_model hfp
  obtain ⟨S', hsym', hgen', hcg⟩ := exists_transfer e S hsym hgen
  rw [← hcg]
  by_cases hva : VirtuallyAbelian G
  · refine ⟨fun _ => hva, fun _ => ?_⟩
    have : Infinite G := not_finite_iff_infinite.mp hfin
    refine h1 Q (virtuallyAbelian_of_mulEquiv e hva) (Infinite.of_surjective e e.surjective) ?_
      S' hsym' hgen'
    push Not at hcomm
    obtain ⟨a, b, hab⟩ := hcomm
    exact ⟨e.symm a, e.symm b, fun h => hab (by simpa using congrArg e h)⟩
  · exact ⟨fun hr => absurd hr (h2 Q hQ (fun hq => hva (virtuallyAbelian_of_mulEquiv e.symm hq))
      S' hsym' hgen'), fun h => absurd h hva⟩

end OMA.R_arxiv_2610_37334_R1
