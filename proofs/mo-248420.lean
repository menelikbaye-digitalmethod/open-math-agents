import OMAStatements.S_mo_248420

/-!
The subgroup is an increasing union of finite groups acting compatibly on growing finite-dimensional
subspaces. To extend one stage, round the Haar masses of a common finite partition of the compact
unitary group down to integer sample counts. Old group elements permute the sample labels exactly.
Matching the sample and its translate within the coarse cells gives a permutation that approximates
the new unitary. The embedding sends a vector to the normalized tuple of its inverse sample images.

We schedule countably many strong approximation requirements. The compatible isometries extend
from the dense union of the subspaces, and each finite stage supplies an exact Følner set.
-/

open scoped BigOperators
open Function InnerProductSpace MeasureTheory Set TopologicalSpace

namespace LTS248420

private theorem measurableCells {K : Type} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (cell : K → (Fin n → Bool)),
      (∀ i, MeasurableSet {x | cell x = i}) ∧
      ∀ x y, cell x = cell y → dist x y < δ := by
  classical
  have hh : 0 < δ / 2 := by linarith
  obtain ⟨s, hs, hc⟩ := (Metric.totallyBounded_iff.mp
    (isCompact_univ (X := K)).totallyBounded) (δ / 2) hh
  let _ := hs.fintype
  let t := (Fintype.equivFin s).symm
  let n := Fintype.card s
  let cell (x : K) (i : Fin n) : Bool := decide (x ∈ Metric.ball (t i : K) (δ / 2))
  refine ⟨n, cell, ?_, ?_⟩
  · intro i
    have he : {x | cell x = i} = ⋂ j : Fin n,
        if i j then Metric.ball (t j : K) (δ / 2) else (Metric.ball (t j : K) (δ / 2))ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [funext_iff]
      apply forall_congr'
      intro j
      cases i j <;> simp [cell]
    rw [he]
    apply MeasurableSet.iInter
    intro j
    split <;> first | exact Metric.isOpen_ball.measurableSet | exact Metric.isOpen_ball.measurableSet.compl
  · intro x y hxy
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ x))
    let j : Fin n := (Fintype.equivFin s) ⟨a, ha⟩
    have hj : (t j : K) = a := by simp [t, j]
    have hx : cell x j = true := by simpa [cell, hj] using hxa
    have hy : cell y j = true := (congrFun hxy j).symm.trans hx
    have hya : dist y a < δ / 2 := by simpa [cell, hj, Metric.mem_ball] using hy
    have hxa' : dist x a < δ / 2 := hxa
    linarith [dist_triangle x a y, dist_comm a y]

private theorem sumMeasureFibers {K I : Type} [MeasurableSpace K] [Fintype I]
    (μ : Measure K) [IsFiniteMeasure μ] (label : K → I)
    (hm : ∀ i, MeasurableSet {x | label x = i}) (P : I → Prop) [DecidablePred P] :
    (∑ i ∈ Finset.univ.filter P, μ.real {x | label x = i}) = μ.real {x | P (label x)} := by
  classical
  let J := {i // P i}
  let C (i : J) := {x : K | label x = i.1}
  have hd : Pairwise (Disjoint on C) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hne (Subtype.ext (hx.symm.trans hy))
  have he : (⋃ i : J, C i) = {x | P (label x)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      change P (label x)
      change label x = i.1 at hi
      exact hi.symm ▸ i.2
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨label x, hx⟩, rfl⟩
  rw [← he, measureReal_iUnion_fintype hd (fun i => hm i.1)]
  exact Finset.sum_subtype (p := P) (s := Finset.univ.filter P)
    (fun i => by simp) (fun i => μ.real {x | label x = i})

private theorem floorSample {K I : Type} [MeasurableSpace K] [Nonempty K] [Fintype I]
    (μ : Measure K) [IsProbabilityMeasure μ] (label : K → I)
    (hm : ∀ i, MeasurableSet {x | label x = i}) (N : ℕ) :
    ∃ (M : ℕ) (sample : Fin M → K),
      N - Fintype.card I ≤ M ∧ M ≤ N ∧
      ∀ (P : I → Prop) [DecidablePred P],
        (Fintype.card {i : Fin M // P (label (sample i))} : ℝ) ≤
          (N : ℝ) * μ.real {x | P (label x)} := by
  classical
  let w (i : I) : ℝ := μ.real {x | label x = i}
  let count (i : I) := ⌊(N : ℝ) * w i⌋₊
  have hw (i) : 0 ≤ w i := ENNReal.toReal_nonneg
  have hc (i) : (count i : ℝ) ≤ (N : ℝ) * w i := Nat.floor_le (by positivity)
  have hd (i) : (N : ℝ) * w i ≤ (count i : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hsum : ∑ i, w i = 1 := by
    simpa [w, measureReal_def] using sumMeasureFibers μ label hm (fun _ => True)
  let X := Σ i : I, Fin (count i)
  let M := Fintype.card X
  let e : Fin M ≃ X := (Fintype.equivFin X).symm
  have hpoint (x : X) : ∃ y : K, label y = x.1 := by
    have hx : (0 : ℝ) < count x.1 := by exact_mod_cast Nat.zero_lt_of_lt x.2.isLt
    have h : 0 < w x.1 := by
      by_contra! hz
      have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) hz
      linarith [hc x.1]
    change 0 < μ.real {y | label y = x.1} at h
    exact MeasureTheory.nonempty_of_measureReal_ne_zero h.ne'
  let point (x : X) : K := (hpoint x).choose
  let sample (j : Fin M) : K := point (e j)
  have hs (j : Fin M) : label (sample j) = (e j).1 := (hpoint (e j)).choose_spec
  have hM : M = ∑ i, count i := by simp [M, X, Fintype.card_sigma]
  have hN : (∑ i, (N : ℝ) * w i) = N := by rw [← Finset.mul_sum, hsum, mul_one]
  have hm₁ : (M : ℝ) ≤ N := by
    rw [hM, Nat.cast_sum, ← hN]
    exact Finset.sum_le_sum fun i _ => hc i
  have hm₂ : (N : ℝ) ≤ (M : ℝ) + (Fintype.card I : ℝ) := by
    rw [hM, Nat.cast_sum, ← hN]
    calc
      (∑ i, (N : ℝ) * w i) ≤ ∑ i, ((count i : ℝ) + 1) :=
        Finset.sum_le_sum fun i _ => hd i
      _ = _ := by simp [Finset.sum_add_distrib]
  have hm₁' : M ≤ N := by exact_mod_cast hm₁
  have hm₂' : N ≤ M + Fintype.card I := by exact_mod_cast hm₂
  refine ⟨M, sample, by omega, hm₁', ?_⟩
  intro P instP
  let e₁ : {i : Fin M // P (label (sample i))} ≃ {x : X // P x.1} :=
    e.subtypeEquiv fun i => by rw [hs]
  let e₂ : {x : X // P x.1} ≃ Σ i : {j // P j}, Fin (count i.1) :=
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      invFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_fin]
  calc
    (∑ i : {j // P j}, (count i.1 : ℝ)) ≤ ∑ i : {j // P j}, (N : ℝ) * w i.1 :=
      Finset.sum_le_sum fun i _ => hc i.1
    _ = _ := by
      rw [← Finset.mul_sum, ← sumMeasureFibers μ label hm P]
      congr 1
      exact (Finset.sum_subtype (p := P) (s := Finset.univ.filter P)
        (fun i => by simp) w).symm

private theorem matchCells {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (left right : X → I) :
    ∃ (e : Equiv.Perm X) (S : Finset X),
      (∀ x ∈ S, left x = right (e x)) ∧
      S.card = ∑ i : I, min (Fintype.card {x // left x = i}) (Fintype.card {x // right x = i}) := by
  classical
  let L (i : I) := Fintype.card {x // left x = i}
  let R (i : I) := Fintype.card {x // right x = i}
  let D := Σ i : I, Fin (min (L i) (R i))
  let l (i : I) := Fintype.equivFin {x // left x = i}
  let r (i : I) := Fintype.equivFin {x // right x = i}
  let a (z : D) : X := ((l z.1).symm (Fin.castLE (min_le_left _ _) z.2)).1
  let b (z : D) : X := ((r z.1).symm (Fin.castLE (min_le_right _ _) z.2)).1
  have ha (z : D) : left (a z) = z.1 := ((l z.1).symm _).2
  have hb (z : D) : right (b z) = z.1 := ((r z.1).symm _).2
  have hau : Injective a := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := (ha _).symm.trans ((congrArg left h).trans (ha _))
    subst i'
    have hj := (l i).symm.injective (Subtype.ext h)
    have hval := congrArg (fun t => t.val) hj
    exact congrArg (Sigma.mk i) (Fin.ext hval)
  have hbu : Injective b := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := (hb _).symm.trans ((congrArg right h).trans (hb _))
    subst i'
    have hj := (r i).symm.injective (Subtype.ext h)
    have hval := congrArg (fun t => t.val) hj
    exact congrArg (Sigma.mk i) (Fin.ext hval)
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair a b hau hbu
  let S := Finset.univ.image a
  refine ⟨e, S, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
    rw [he, ha, hb]
  · simp [S, Finset.card_image_of_injective _ hau, D, Fintype.card_sigma, L, R]

private theorem cardProdFiber {A B : Type} [Fintype A] [Fintype B]
    (P : A → B → Prop) [DecidablePred fun x : A × B => P x.1 x.2]
    [(a : A) → DecidablePred (P a)] :
    Fintype.card {x : A × B // P x.1 x.2} = ∑ a : A, Fintype.card {b : B // P a b} := by
  let e : {x : A × B // P x.1 x.2} ≃ Σ a : A, {b : B // P a b} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

set_option maxHeartbeats 1200000 in
private theorem compactSample {K F : Type} [Group K] [MetricSpace K] [CompactSpace K]
    [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [Group F] [Fintype F]
    (ρ : F →* K) (t : K) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (M : ℕ) (q : F × Fin M → K) (e : Equiv.Perm (F × Fin M)) (S : Finset (F × Fin M)),
      0 < M ∧ (∀ g h i, q (g * h, i) = ρ g * q (h, i)) ∧
      (∀ x ∈ S, dist (q (e x)) (t * q x) < δ) ∧
      (Fintype.card (F × Fin M) : ℝ) - S.card ≤ η * (Fintype.card (F × Fin M) : ℝ) := by
  classical
  obtain ⟨d, cell, hm, hcell⟩ := measurableCells (K := K) hδ
  let I := Fin d → Bool
  let J := Bool × F → I
  let code (x : K) : J := fun a =>
    if a.1 then cell (t * (ρ a.2 * x)) else cell (ρ a.2 * x)
  have hc (j : J) : MeasurableSet {x | code x = j} := by
    have h : {x | code x = j} = ⋂ a : Bool × F, {x | code x a = j a} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact funext_iff
    rw [h]
    apply MeasurableSet.iInter
    intro a
    rcases a with ⟨b, g⟩
    cases b
    · change MeasurableSet ((fun x => ρ g * x) ⁻¹' {x | cell x = j (false, g)})
      exact (hm _).preimage (continuous_const.mul continuous_id).measurable
    · change MeasurableSet ((fun x => t * (ρ g * x)) ⁻¹' {x | cell x = j (true, g)})
      exact (hm _).preimage (continuous_const.mul (continuous_const.mul continuous_id)).measurable
  let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K₀
  let _ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K₀)⟩
  have hμ : ∑ i : I, μ.real {x | cell x = i} = 1 := by
    simpa [measureReal_def] using sumMeasureFibers μ cell hm (fun _ => True)
  let c : ℝ := Fintype.card J
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (c + 1) + 2 * (c + 1) / η)
  have hc₀ : 0 ≤ c := by positivity
  have hc₁ : 2 * c < N := by linarith [div_nonneg (show 0 ≤ 2*(c+1) by positivity) hη.le]
  have hc₂ : 2 * c ≤ η * N := by
    have hd : 2 * (c + 1) / η < N := by linarith
    have hh := (div_lt_iff₀ hη).mp hd
    nlinarith
  obtain ⟨M, u, hM₀, hM₁, hu⟩ := floorSample μ code hc N
  have hM₂ : N ≤ M + Fintype.card J := by omega
  have hM₃ : (N : ℝ) ≤ M + c := by
    dsimp [c]
    exact_mod_cast hM₂
  have hM₄ : (N : ℝ) / 2 ≤ M := by linarith
  have hM : 0 < M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  have hfrac : (N : ℝ) - M ≤ η * M := by
    have hb := mul_le_mul_of_nonneg_left hM₄ hη.le
    nlinarith
  let X := F × Fin M
  let q (x : X) : K := ρ x.1 * u x.2
  let left (x : X) : I := cell (t * q x)
  let right (x : X) : I := cell (q x)
  obtain ⟨e, S, he, hS⟩ := matchCells left right
  have hleft (g : F) (i : I) :
      (Fintype.card {j : Fin M // left (g, j) = i} : ℝ) ≤
        N * μ.real {x | cell x = i} := by
    have h := hu (fun j : J => j (true, g) = i)
    change (Fintype.card {j : Fin M // left (g, j) = i} : ℝ) ≤
      N * μ.real ((fun x => t * (ρ g * x)) ⁻¹' {x | cell x = i}) at h
    rw [show (fun x : K => t * (ρ g * x)) = (fun x => (t * ρ g) * x) from
      funext fun x => (mul_assoc _ _ _).symm, measureReal_def, MeasureTheory.measure_preimage_mul,
      ← measureReal_def] at h
    exact h
  have hright (g : F) (i : I) :
      (Fintype.card {j : Fin M // right (g, j) = i} : ℝ) ≤
        N * μ.real {x | cell x = i} := by
    have h := hu (fun j : J => j (false, g) = i)
    change (Fintype.card {j : Fin M // right (g, j) = i} : ℝ) ≤
      N * μ.real ((fun x => ρ g * x) ⁻¹' {x | cell x = i}) at h
    rw [measureReal_def, MeasureTheory.measure_preimage_mul, ← measureReal_def] at h
    exact h
  let C : ℝ := Fintype.card F
  let L (i : I) := Fintype.card {x : X // left x = i}
  let R (i : I) := Fintype.card {x : X // right x = i}
  have hL (i : I) : (L i : ℝ) ≤ C * N * μ.real {x | cell x = i} := by
    rw [show L i = ∑ g : F, Fintype.card {j : Fin M // left (g, j) = i} from
      cardProdFiber (fun g j => left (g, j) = i),
      Nat.cast_sum, mul_assoc]
    simpa [C, nsmul_eq_mul] using (Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hleft g i)
  have hR (i : I) : (R i : ℝ) ≤ C * N * μ.real {x | cell x = i} := by
    rw [show R i = ∑ g : F, Fintype.card {j : Fin M // right (g, j) = i} from
      cardProdFiber (fun g j => right (g, j) = i),
      Nat.cast_sum, mul_assoc]
    simpa [C, nsmul_eq_mul] using (Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hright g i)
  have hLs : (∑ i : I, (L i : ℝ)) = Fintype.card X := by
    have hh : ∑ i : I, L i = Fintype.card X := by
      simpa [L, Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv left)
    exact_mod_cast hh
  have hRs : (∑ i : I, (R i : ℝ)) = Fintype.card X := by
    have hh : ∑ i : I, R i = Fintype.card X := by
      simpa [R, Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv right)
    exact_mod_cast hh
  have hbound : 2 * (Fintype.card X : ℝ) - C * N ≤ (S.card : ℝ) := by
    rw [hS, Nat.cast_sum]
    have hmin (i : I) : (L i : ℝ) + R i - C * N * μ.real {x | cell x = i} ≤
        ((min (L i) (R i) : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      exact le_min (by linarith [hR i]) (by linarith [hL i])
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hmin i)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hLs, hRs, hμ, mul_one] at hh
    exact (le_of_eq (by ring : 2 * (Fintype.card X : ℝ) - C * N =
      (Fintype.card X : ℝ) + Fintype.card X - C * N)).trans hh
  refine ⟨M, q, e, S, hM, ?_, ?_, ?_⟩
  · intro g h i
    simp [q, map_mul, mul_assoc]
  · intro x hx
    exact hcell _ _ (he x hx).symm
  · have hX : (Fintype.card X : ℝ) = C * (M : ℝ) := by simp [X, C]
    have hh := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ C by positivity)
    change (Fintype.card X : ℝ) - S.card ≤ η * (Fintype.card X : ℝ)
    nlinarith [hbound]
private noncomputable abbrev UnitGroup (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] := unitary (V →L[ℂ] V)

section FiniteModel

variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private abbrev SampleSpace (X V : Type) := PiLp 2 (fun _ : X => V)

private noncomputable def permAction : Equiv.Perm X →* (SampleSpace X V ≃ₗᵢ[ℂ] SampleSpace X V) where
  toFun e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ V e
  map_one' := by ext v i; rfl
  map_mul' e f := by ext v i; rfl

omit [CompleteSpace V] in
@[simp] private theorem permAction_coord (e : Equiv.Perm X) (v : SampleSpace X V) (i : X) :
    (permAction e v).ofLp i = v.ofLp (e.symm i) := rfl

private noncomputable def sampleScale (X : Type) [Fintype X] : ℝ :=
  Real.sqrt ((Fintype.card X : ℝ)⁻¹)

private theorem sampleScale_nonneg : 0 ≤ sampleScale X := Real.sqrt_nonneg _

private theorem sampleScale_sq : sampleScale X ^ 2 = (Fintype.card X : ℝ)⁻¹ :=
  Real.sq_sqrt (by positivity)

private noncomputable def sampleEmbedding [Nonempty X] (q : X → UnitGroup V) :
    V →ₗᵢ[ℂ] SampleSpace X V where
  toFun v := WithLp.toLp 2 (fun i => (sampleScale X : ℂ) • (((q i)⁻¹ : UnitGroup V) : V →L[ℂ] V) v)
  map_add' v w := by
    apply WithLp.ofLp_injective
    funext i
    simp [map_add, smul_add]
  map_smul' c v := by
    apply WithLp.ofLp_injective
    funext i
    change (sampleScale X : ℂ) • (((q i)⁻¹ : UnitGroup V) : V →L[ℂ] V) (c • v) =
      c • ((sampleScale X : ℂ) • (((q i)⁻¹ : UnitGroup V) : V →L[ℂ] V) v)
    rw [map_smul, smul_comm]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ i : X, ‖(sampleScale X : ℂ) • (((q i)⁻¹ : UnitGroup V) : V →L[ℂ] V) v‖ ^ 2) = ‖v‖ ^ 2
    have hcard : (Fintype.card X : ℝ) ≠ 0 := by positivity
    simp [norm_smul, abs_of_nonneg (sampleScale_nonneg (X := X)),
      Unitary.norm_map, mul_pow, sampleScale_sq, hcard]

@[simp] private theorem sampleEmbedding_coord [Nonempty X] (q : X → UnitGroup V) (v : V) (i : X) :
    (sampleEmbedding q v).ofLp i = (sampleScale X : ℂ) • (((q i)⁻¹ : UnitGroup V) : V →L[ℂ] V) v := rfl

private theorem sample_intertwines [Nonempty X] (q : X → UnitGroup V) (e : Equiv.Perm X)
    (u : UnitGroup V) (h : ∀ i, q (e i) = u * q i) (v : V) :
    permAction e (sampleEmbedding q v) = sampleEmbedding q ((u : V →L[ℂ] V) v) := by
  apply WithLp.ofLp_injective
  funext i
  rw [permAction_coord, sampleEmbedding_coord, sampleEmbedding_coord]
  have he : q i = u * q (e.symm i) := by simpa using h (e.symm i)
  rw [he, mul_inv_rev]
  change (sampleScale X : ℂ) • (((q (e.symm i))⁻¹ : UnitGroup V) : V →L[ℂ] V) v =
      (sampleScale X : ℂ) •
        (((q (e.symm i))⁻¹ : UnitGroup V) : V →L[ℂ] V)
          ((((u⁻¹ * u : UnitGroup V) : V →L[ℂ] V)) v)
  rw [inv_mul_cancel]
  rfl

private theorem sampleCoordDist (q r t : UnitGroup V) (v : V) :
    ‖((q⁻¹ : UnitGroup V) : V →L[ℂ] V) v -
      ((r⁻¹ : UnitGroup V) : V →L[ℂ] V) ((t : V →L[ℂ] V) v)‖ ≤
        dist r (t * q) * ‖v‖ := by
  let w := ((q⁻¹ : UnitGroup V) : V →L[ℂ] V) v
  rw [← Unitary.norm_map r, map_sub]
  change ‖(r : V →L[ℂ] V) w - ((r * (r⁻¹ * t) : UnitGroup V) : V →L[ℂ] V) v‖ ≤ _
  rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hv : (q : V →L[ℂ] V) w = v := by
    change ((q * q⁻¹ : UnitGroup V) : V →L[ℂ] V) v = v
    rw [mul_inv_cancel]
    rfl
  have hsub : (r : V →L[ℂ] V) w - (t : V →L[ℂ] V) v =
      ((r : V →L[ℂ] V) - ((t * q : UnitGroup V) : V →L[ℂ] V)) w := by
    change (r : V →L[ℂ] V) w - (t : V →L[ℂ] V) v =
      (r : V →L[ℂ] V) w - (t : V →L[ℂ] V) ((q : V →L[ℂ] V) w)
    rw [hv]
  change ‖(r : V →L[ℂ] V) w - (t : V →L[ℂ] V) v‖ ≤ _
  rw [hsub]
  calc
    _ ≤ ‖(r : V →L[ℂ] V) - ((t * q : UnitGroup V) : V →L[ℂ] V)‖ * ‖w‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = _ := by
      rw [show ‖w‖ = ‖v‖ from Unitary.norm_map _ _]
      change ‖(r : V →L[ℂ] V) - ((t * q : UnitGroup V) : V →L[ℂ] V)‖ * ‖v‖ =
        dist (r : V →L[ℂ] V) ((t * q : UnitGroup V) : V →L[ℂ] V) * ‖v‖
      rw [dist_eq_norm]

end FiniteModel

section SampleApprox

variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem sampleApprox [Nonempty X] (q : X → UnitGroup V) (e : Equiv.Perm X)
    (t : UnitGroup V) (S : Finset X) {ε : ℝ} (hε : 0 < ε)
    (hclose : ∀ i ∈ S, dist (q (e i)) (t * q i) < ε / 2)
    (hcount : (Fintype.card X : ℝ) - S.card ≤ (ε ^ 2 / 16) * (Fintype.card X : ℝ)) (v : V) :
    ‖permAction e (sampleEmbedding q v) - sampleEmbedding q ((t : V →L[ℂ] V) v)‖ ≤ ε * ‖v‖ := by
  classical
  let z := permAction e (sampleEmbedding q v) - sampleEmbedding q ((t : V →L[ℂ] V) v)
  let c := sampleScale X
  let N : ℝ := Fintype.card X
  have hN : 0 < N := by positivity
  have hc : 0 ≤ c := sampleScale_nonneg
  have hcN : c ^ 2 = N⁻¹ := sampleScale_sq
  let f (i : X) := ‖z.ofLp (e i)‖
  have hsum : ‖z‖ ^ 2 = ∑ i : X, f i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact (Equiv.sum_comp (e : X ≃ X) (fun i => ‖z.ofLp i‖ ^ 2)).symm
  have hcoord (i : X) : f i = c *
      ‖(((q i)⁻¹ : UnitGroup V) : V →L[ℂ] V) v -
        (((q (e i))⁻¹ : UnitGroup V) : V →L[ℂ] V) ((t : V →L[ℂ] V) v)‖ := by
    change ‖((permAction e (sampleEmbedding q v)).ofLp (e i)) -
      (sampleEmbedding q ((t : V →L[ℂ] V) v)).ofLp (e i)‖ = _
    simp only [permAction_coord, Equiv.symm_apply_apply, sampleEmbedding_coord, ← smul_sub, norm_smul]
    simp [c, abs_of_nonneg hc]
  have hgood (i : X) (hi : i ∈ S) : f i ≤ c * (ε / 2 * ‖v‖) := by
    rw [hcoord]
    gcongr
    exact (sampleCoordDist (q i) (q (e i)) t v).trans <|
      mul_le_mul_of_nonneg_right (hclose i hi).le (norm_nonneg _)
  have hbad (i : X) : f i ≤ c * (2 * ‖v‖) := by
    rw [hcoord]
    gcongr
    exact (norm_sub_le _ _).trans (by simp [Unitary.norm_map, two_mul])
  have hsum₂ : (∑ i : X, f i ^ 2) ≤
      (S.card : ℝ) * (c * (ε / 2 * ‖v‖)) ^ 2 +
        (N - S.card) * (c * (2 * ‖v‖)) ^ 2 := by
    calc
      (∑ i : X, f i ^ 2) ≤
          ∑ i : X, if i ∈ S then (c * (ε / 2 * ‖v‖)) ^ 2 else (c * (2 * ‖v‖)) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hgood i hi)
        · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hbad i)
      _ = _ := by
        rw [Finset.sum_ite]
        have hs : (Finset.univ.filter fun i : X => i ∈ S) = S := by ext i; simp
        have hs' : (Finset.univ.filter fun i : X => i ∉ S) = Sᶜ := by ext i; simp
        rw [hs, hs']
        have hsc : S.card ≤ Fintype.card X := S.card_le_univ
        simp [Finset.card_compl, Nat.cast_sub hsc, nsmul_eq_mul, N]
  change ‖z‖ ≤ ε * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hsum]
  apply hsum₂.trans
  have hS : (S.card : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast S.card_le_univ
  have hcount' : N - (S.card : ℝ) ≤ (ε ^ 2 / 16) * N := hcount
  calc
    _ ≤ N * (c * (ε / 2 * ‖v‖)) ^ 2 + ((ε ^ 2 / 16) * N) * (c * (2 * ‖v‖)) ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_right hS (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hcount' (sq_nonneg _))
    _ = N * c ^ 2 * (ε ^ 2 * ‖v‖ ^ 2 / 2) := by ring
    _ ≤ (ε * ‖v‖) ^ 2 := by
      rw [hcN, mul_inv_cancel₀ hN.ne', one_mul, mul_pow]
      nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖v‖)]

end SampleApprox

private def leftPerm (F Y : Type) [Group F] : F →* Equiv.Perm (F × Y) where
  toFun g := (Equiv.mulLeft g).prodCongr (Equiv.refl Y)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp [mul_assoc]

private theorem finiteStep {F V : Type} [Group F] [Fintype F] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (ρ : F →* (V ≃ₗᵢ[ℂ] V)) (T : V ≃ₗᵢ[ℂ] V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ), 0 < M ∧
      ∃ (j : V →ₗᵢ[ℂ] SampleSpace (F × Fin M) V) (e : Equiv.Perm (F × Fin M)),
        (∀ g v, permAction (leftPerm F (Fin M) g) (j v) = j (ρ g v)) ∧
        ∀ v, ‖permAction e (j v) - j (T v)‖ ≤ ε * ‖v‖ := by
  classical
  let K := UnitGroup V
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (by
    apply (isCompact_closedBall (0 : V →L[ℂ] V) 1).of_isClosed_subset isClosed_unitary
    intro x hx
    have h : ‖x‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
      intro v
      simpa only [one_mul] using (Unitary.norm_map (⟨x, hx⟩ : K) v).le)
    simpa [Metric.mem_closedBall, dist_zero_right] using h)
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let ρ' : F →* K := Unitary.linearIsometryEquiv.symm.toMonoidHom.comp ρ
  let t : K := Unitary.linearIsometryEquiv.symm T
  obtain ⟨M, q, e, S, hM, hq, hclose, hcount⟩ :=
    compactSample ρ' t (δ := ε / 2) (η := ε ^ 2 / 16) (by positivity) (by positivity)
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine ⟨M, hM, sampleEmbedding q, e, ?_, ?_⟩
  · intro g v
    apply sample_intertwines (u := ρ' g)
    rintro ⟨a, i⟩
    exact hq g a i
  · intro v
    exact sampleApprox q e t S hε hclose hcount v

section HilbertExtensions

variable {H V W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private noncomputable def conjugate (e : V ≃ₗᵢ[ℂ] W) : (V ≃ₗᵢ[ℂ] V) →* (W ≃ₗᵢ[ℂ] W) where
  toFun g := e.symm.trans (g.trans e)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

@[simp] private theorem conjugate_apply (e : V ≃ₗᵢ[ℂ] W) (g : V ≃ₗᵢ[ℂ] V) (x : W) :
    conjugate e g x = e (g (e.symm x)) := rfl

private noncomputable def extendOrthogonal (P : Submodule ℂ V) [P.HasOrthogonalProjection] :
    (P ≃ₗᵢ[ℂ] P) →* (V ≃ₗᵢ[ℂ] V) :=
  (conjugate P.orthogonalDecomposition.symm).comp
    { toFun := fun f => f.withLpProdCongr 2 (LinearIsometryEquiv.refl ℂ Pᗮ)
      map_one' := by ext x; rfl
      map_mul' f g := by ext x; rfl }

private theorem decompose_in (P : Submodule ℂ V) [P.HasOrthogonalProjection] (x : P) :
    P.orthogonalDecomposition (x : V) = WithLp.toLp 2 (x, 0) := by
  apply P.orthogonalDecomposition.symm.injective
  simp [Submodule.orthogonalDecomposition_symm_apply]

@[simp] private theorem extendOrthogonal_apply (P : Submodule ℂ V) [P.HasOrthogonalProjection]
    (f : P ≃ₗᵢ[ℂ] P) (x : P) : extendOrthogonal P f x = (f x : V) := by
  change P.orthogonalDecomposition.symm
    ((f.withLpProdCongr 2 (LinearIsometryEquiv.refl ℂ Pᗮ)) (P.orthogonalDecomposition (x : V))) = _
  rw [decompose_in]
  simp [Submodule.orthogonalDecomposition_symm_apply]

private theorem finiteIntoInfinite [FiniteDimensional ℂ V] (hW : ¬ FiniteDimensional ℂ W) :
    Nonempty (V →ₗᵢ[ℂ] W) := by
  classical
  let n := Module.finrank ℂ V
  have hW' : Cardinal.aleph0 ≤ Module.rank ℂ W :=
    not_lt.mp (fun h => hW (Module.rank_lt_aleph0_iff.mp h))
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (R := ℂ) (M := W) (n := n)
    ((Cardinal.natCast_lt_aleph0 (n := n)).le.trans hW')
  let b := stdOrthonormalBasis ℂ V
  let f := b.toBasis.constr ℂ (gramSchmidtNormed ℂ v)
  refine ⟨f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal ?_⟩
  have hf : f ∘ b.toBasis = gramSchmidtNormed ℂ v := by
    funext i
    simp [f]
  rw [hf]
  exact gramSchmidtNormed_orthonormal hv

private theorem extendBack [FiniteDimensional ℂ V] (P : Submodule ℂ H) [FiniteDimensional ℂ P]
    (hinf : ¬ FiniteDimensional ℂ H) (j : P →ₗᵢ[ℂ] V) :
    ∃ b : V →ₗᵢ[ℂ] H, ∀ x : P, b (j x) = (x : H) := by
  classical
  have hP : ¬ FiniteDimensional ℂ Pᗮ := by
    intro h
    let _ : FiniteDimensional ℂ Pᗮ := h
    exact hinf (FiniteDimensional.of_injective
      ((WithLp.linearEquiv 2 ℂ (P × Pᗮ)).toLinearMap.comp P.orthogonalDecomposition.toLinearMap)
      ((WithLp.linearEquiv 2 ℂ (P × Pᗮ)).injective.comp P.orthogonalDecomposition.injective))
  let Q := LinearMap.range j.toLinearMap
  obtain ⟨k⟩ := finiteIntoInfinite (V := Qᗮ) hP
  let b : V →ₗᵢ[ℂ] H := P.orthogonalDecomposition.symm.toLinearIsometry.comp
    ((j.equivRange.symm.toLinearIsometry.withLpProdMap 2 k).comp Q.orthogonalDecomposition.toLinearIsometry)
  refine ⟨b, fun x => ?_⟩
  change P.orthogonalDecomposition.symm
    ((j.equivRange.symm.toLinearIsometry.withLpProdMap 2 k) (Q.orthogonalDecomposition (j x))) = _
  change P.orthogonalDecomposition.symm
    ((j.equivRange.symm.toLinearIsometry.withLpProdMap 2 k)
      (Q.orthogonalDecomposition ((j.equivRange x : Q) : V))) = _
  rw [decompose_in]
  simp [Submodule.orthogonalDecomposition_symm_apply]

private theorem enlargeAction (P Q : Submodule ℂ H) [FiniteDimensional ℂ P]
    (h : P ≤ Q) {F : Type} [Group F] (ρ : F →* (P ≃ₗᵢ[ℂ] P)) :
    ∃ φ : F →* (Q ≃ₗᵢ[ℂ] Q), ∀ (g : F) (x : P),
      (φ g ⟨x.1, h x.2⟩ : H) = (ρ g x : H) := by
  let inc : P →ₗᵢ[ℂ] Q := ⟨Submodule.inclusion h, fun _ => rfl⟩
  let S := LinearMap.range inc.toLinearMap
  let e : P ≃ₗᵢ[ℂ] S := inc.equivRange
  let ψ : (P ≃ₗᵢ[ℂ] P) →* (S ≃ₗᵢ[ℂ] S) := conjugate (V := P) (W := S) e
  let φ : F →* (Q ≃ₗᵢ[ℂ] Q) := (extendOrthogonal S).comp (ψ.comp ρ)
  refine ⟨φ, fun g x => ?_⟩
  have he (y : P) : ((e y : S) : Q) = ⟨y.1, h y.2⟩ := rfl
  have hφ (y : P) : φ g ((e y : S) : Q) = ((e (ρ g y) : S) : Q) := by
    simp only [φ, ψ, MonoidHom.comp_apply, extendOrthogonal_apply,
      conjugate_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← he x, hφ, he]

end HilbertExtensions

section Stages

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private structure Stage (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  W : Submodule ℂ H
  [finiteW : FiniteDimensional ℂ W]
  G : Type
  [groupG : Group G]
  [finiteG : Fintype G]
  action : G →* (W ≃ₗᵢ[ℂ] W)

private instance (s : Stage H) : FiniteDimensional ℂ s.W := s.finiteW
private instance (s : Stage H) : Group s.G := s.groupG
private instance (s : Stage H) : Fintype s.G := s.finiteG

private structure StageExtension (s t : Stage H) where
  le : s.W ≤ t.W
  embed : s.G →* t.G
  agrees : ∀ (g : s.G) (x : s.W),
    (t.action (embed g) ⟨x.1, le x.2⟩ : H) = (s.action g x : H)

private structure StageResult (s : Stage H) (U : H ≃ₗᵢ[ℂ] H) (S : Finset H) (ε : ℝ) where
  stage : Stage H
  extension : StageExtension s stage
  mem : ∀ x ∈ S, x ∈ stage.W
  g : stage.G
  error : ∀ x (hx : x ∈ S),
    ‖(stage.action g ⟨x, mem x hx⟩ : H) - U x‖ ≤ ε * ‖x‖

private theorem stageStep (hinf : ¬ FiniteDimensional ℂ H) (s : Stage H)
    (U : H ≃ₗᵢ[ℂ] H) (S : Finset H) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (StageResult s U S ε) := by
  classical
  let P := Submodule.span ℂ (S : Set H)
  let _ : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite ℂ S.finite_toSet
  let O := P.map U.toLinearEquiv.toLinearMap
  let _ : FiniteDimensional ℂ O := Module.Finite.map _ _
  let W := s.W ⊔ (P ⊔ O)
  let _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_sup _ _
  let _ : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hs : s.W ≤ W := le_sup_left
  have hp : P ≤ W := le_sup_left.trans le_sup_right
  have ho : O ≤ W := le_sup_right.trans le_sup_right
  obtain ⟨ρ, hρ⟩ := enlargeAction s.W W hs s.action
  let D := P.comap W.subtype
  let L : D →ₗᵢ[ℂ] W :=
    { toFun := fun x => ⟨U (x.1 : H), ho (Submodule.mem_map_of_mem x.2)⟩
      map_add' := by intro x y; ext; simp
      map_smul' := by intro a x; ext; simp
      norm_map' := by intro x; exact U.norm_map (x.1 : H) }
  let T : W ≃ₗᵢ[ℂ] W := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.injective_iff_surjective.mp L.extend.injective)
  have hT (x : W) (hx : (x : H) ∈ P) : (T x : H) = U x := by
    change (L.extend (⟨x, hx⟩ : D) : H) = _
    rw [LinearIsometry.extend_apply]
    rfl
  obtain ⟨M, hM, j, e, hj, happ⟩ := finiteStep ρ T hε
  let X := s.G × Fin M
  let V := SampleSpace X W
  obtain ⟨b, hb⟩ := extendBack (V := V) W hinf j
  let Z := LinearMap.range b.toLinearMap
  let c : V ≃ₗᵢ[ℂ] Z := b.equivRange
  have hW : W ≤ Z := by
    intro x hx
    exact ⟨j ⟨x, hx⟩, hb ⟨x, hx⟩⟩
  let t : Stage H :=
    { W := Z
      G := Equiv.Perm X
      action := (conjugate c).comp permAction }
  have hc (x : W) : c.symm ⟨(x : H), hW x.2⟩ = j x := by
    apply c.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact Subtype.ext (hb x).symm
  let emb := leftPerm s.G (Fin M)
  have hag (g : s.G) (x : s.W) :
      (t.action (emb g) ⟨(x : H), hW (hs x.2)⟩ : H) = (s.action g x : H) := by
    let y : W := ⟨x.1, hs x.2⟩
    change b (permAction (emb g) (c.symm ⟨(y : H), hW y.2⟩)) = _
    rw [hc, hj, hb]
    exact hρ g x
  have hm (x : H) (hx : x ∈ S) : x ∈ t.W := hW (hp (Submodule.subset_span hx))
  refine ⟨⟨t, ⟨hs.trans hW, emb, hag⟩, hm, e, ?_⟩⟩
  intro x hx
  let y : W := ⟨x, hp (Submodule.subset_span hx)⟩
  change ‖b (permAction e (c.symm ⟨(y : H), hW y.2⟩)) - U y‖ ≤ ε * ‖(y : H)‖
  rw [hc, ← hT y (Submodule.subset_span hx), ← hb (T y), ← map_sub, b.norm_map]
  exact happ y

end Stages
section Chain

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private structure Chain (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  stage : ℕ → Stage H
  link : ∀ n, StageExtension (stage n) (stage (n + 1))

variable (C : Chain H)

private theorem Chain.monotone : Monotone (fun n => (C.stage n).W) :=
  monotone_nat_of_le_succ fun n => (C.link n).le

private abbrev Chain.domain := ⨆ n, (C.stage n).W

private theorem Chain.exists_stage (w : C.domain) : ∃ n, (w : H) ∈ (C.stage n).W :=
  (Submodule.mem_iSup_of_directed (fun n => (C.stage n).W) C.monotone.directed_le).mp w.2

private noncomputable def Chain.embedding {i j : ℕ} (h : i ≤ j) : (C.stage i).G →* (C.stage j).G :=
  Nat.leRec (motive := fun j _ => (C.stage i).G →* (C.stage j).G)
    (MonoidHom.id _) (fun n _ m => (C.link n).embed.comp m) h

@[simp] private theorem Chain.embedding_self (i : ℕ) : C.embedding (le_refl i) = MonoidHom.id _ := by
  simp [Chain.embedding, Nat.leRec_self]

private theorem Chain.embedding_succ {i j : ℕ} (h : i ≤ j) :
    C.embedding (Nat.le_succ_of_le h) = (C.link j).embed.comp (C.embedding h) := by
  unfold Chain.embedding
  exact Nat.leRec_succ _ _ h

private theorem Chain.embedding_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (g : (C.stage i).G) :
    C.embedding hjk (C.embedding hij g) = C.embedding (hij.trans hjk) g := by
  induction hjk with
  | refl => simp
  | @step k h ih =>
    rw [C.embedding_succ h, MonoidHom.comp_apply, ih, C.embedding_succ (hij.trans h), MonoidHom.comp_apply]

private theorem Chain.agrees {i j : ℕ} (h : i ≤ j) (g : (C.stage i).G) (w : (C.stage i).W) :
    ((C.stage j).action (C.embedding h g) ⟨w.1, C.monotone h w.2⟩ : H) =
      ((C.stage i).action g w : H) := by
  induction h with
  | refl => simp
  | @step k h ih =>
    rw [C.embedding_succ h, MonoidHom.comp_apply]
    exact ((C.link k).agrees (C.embedding h g) ⟨w.1, C.monotone h w.2⟩).trans ih

private noncomputable def Chain.stageOf (w : C.domain) : ℕ := (C.exists_stage w).choose

private theorem Chain.mem_stageOf (w : C.domain) : (w : H) ∈ (C.stage (C.stageOf w)).W :=
  (C.exists_stage w).choose_spec

private noncomputable def Chain.raw (i : ℕ) (g : (C.stage i).G) (w : C.domain) : C.domain :=
  let n := max i (C.stageOf w)
  let y := (C.stage n).action (C.embedding (le_max_left i (C.stageOf w)) g)
    ⟨w.1, C.monotone (le_max_right i (C.stageOf w)) (C.mem_stageOf w)⟩
  ⟨y.1, Submodule.mem_iSup_of_mem n y.2⟩

private theorem Chain.raw_apply {i j : ℕ} (h : i ≤ j) (g : (C.stage i).G) (w : C.domain)
    (hw : (w : H) ∈ (C.stage j).W) :
    (C.raw i g w : H) = ((C.stage j).action (C.embedding h g) ⟨w.1, hw⟩ : H) := by
  let m := max i (C.stageOf w)
  have hi : i ≤ m := le_max_left ..
  have hm : (w : H) ∈ (C.stage m).W := C.monotone (le_max_right ..) (C.mem_stageOf w)
  let k := max m j
  have hmk : m ≤ k := le_max_left ..
  have hjk : j ≤ k := le_max_right ..
  have ha := C.agrees hmk (C.embedding hi g) (⟨w.1, hm⟩ : (C.stage m).W)
  have hb := C.agrees hjk (C.embedding h g) (⟨w.1, hw⟩ : (C.stage j).W)
  rw [C.embedding_comp hi hmk] at ha
  rw [C.embedding_comp h hjk] at hb
  exact ha.symm.trans hb

private noncomputable def Chain.rawIsometry (i : ℕ) (g : (C.stage i).G) : C.domain →ₗᵢ[ℂ] C.domain where
  toFun := C.raw i g
  map_add' x y := by
    let n := max i (max (C.stageOf x) (C.stageOf y))
    have hi : i ≤ n := le_max_left ..
    have hx : (x : H) ∈ (C.stage n).W := C.monotone (by dsimp [n]; omega) (C.mem_stageOf x)
    have hy : (y : H) ∈ (C.stage n).W := C.monotone (by dsimp [n]; omega) (C.mem_stageOf y)
    apply Subtype.ext
    change (C.raw i g (x + y) : H) = (C.raw i g x : H) + (C.raw i g y : H)
    rw [C.raw_apply hi g (x + y) (Submodule.add_mem _ hx hy), C.raw_apply hi g x hx, C.raw_apply hi g y hy]
    exact congrArg Subtype.val (((C.stage n).action (C.embedding hi g)).map_add ⟨x.1,hx⟩ ⟨y.1,hy⟩)
  map_smul' a x := by
    let n := max i (C.stageOf x)
    have hi : i ≤ n := le_max_left ..
    have hx : (x : H) ∈ (C.stage n).W := C.monotone (le_max_right ..) (C.mem_stageOf x)
    apply Subtype.ext
    change (C.raw i g (a • x) : H) = a • (C.raw i g x : H)
    rw [C.raw_apply hi g (a • x) (Submodule.smul_mem _ a hx), C.raw_apply hi g x hx]
    exact congrArg Subtype.val (((C.stage n).action (C.embedding hi g)).map_smul a ⟨x.1, hx⟩)
  norm_map' x := by
    let n := max i (C.stageOf x)
    have hi : i ≤ n := le_max_left ..
    have hx : (x : H) ∈ (C.stage n).W := C.monotone (le_max_right ..) (C.mem_stageOf x)
    change ‖(C.raw i g x : H)‖ = ‖(x : H)‖
    rw [C.raw_apply hi g x hx]
    exact ((C.stage n).action (C.embedding hi g)).norm_map ⟨x.1, hx⟩

private theorem Chain.raw_mul (i : ℕ) (g h : (C.stage i).G) (x : C.domain) :
    C.raw i (g * h) x = C.raw i g (C.raw i h x) := by
  let n := max i (C.stageOf x)
  have hi : i ≤ n := le_max_left ..
  have hx : (x : H) ∈ (C.stage n).W := C.monotone (le_max_right ..) (C.mem_stageOf x)
  have hy : (C.raw i h x : H) ∈ (C.stage n).W := by
    rw [C.raw_apply hi h x hx]
    exact Subtype.property _
  apply Subtype.ext
  rw [C.raw_apply hi (g*h) x hx, C.raw_apply hi g _ hy, map_mul, map_mul]
  have he : (⟨(C.raw i h x : H), hy⟩ : (C.stage n).W) = (C.stage n).action (C.embedding hi h) ⟨x.1,hx⟩ :=
    Subtype.ext (C.raw_apply hi h x hx)
  rw [he]
  rfl

private theorem Chain.raw_one (i : ℕ) (x : C.domain) : C.raw i 1 x = x := by
  let n := max i (C.stageOf x)
  have hi : i ≤ n := le_max_left ..
  have hx : (x : H) ∈ (C.stage n).W := C.monotone (le_max_right ..) (C.mem_stageOf x)
  apply Subtype.ext
  rw [C.raw_apply hi 1 x hx, map_one, map_one]
  rfl

end Chain
section Limit

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem eq_of_dense {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {A : Set H} (hA : Dense A) {f g : H → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ A, f x = g x) (x : H) : f x = g x :=
  (isClosed_eq hf hg).closure_subset_iff.mpr h (hA x)

variable (C : Chain H)
variable (hd : DenseRange ((↑) : C.domain → H))

private noncomputable def Chain.clm (i : ℕ) (g : (C.stage i).G) : H →L[ℂ] H :=
  ((C.domain.subtypeₗᵢ.comp (C.rawIsometry i g)).toContinuousLinearMap).extend C.domain.subtypeL

include hd

private theorem Chain.clm_apply (i : ℕ) (g : (C.stage i).G) (x : C.domain) :
    C.clm i g (x : H) = (C.raw i g x : H) :=
  ContinuousLinearMap.extend_eq _ hd C.domain.subtypeₗᵢ.isometry.isUniformInducing x

private theorem Chain.clm_norm (i : ℕ) (g : (C.stage i).G) (x : H) : ‖C.clm i g x‖ = ‖x‖ := by
  apply eq_of_dense hd ((C.clm i g).continuous.norm) continuous_norm _ x
  rintro _ ⟨w, rfl⟩
  rw [C.clm_apply hd i g w]
  exact (C.rawIsometry i g).norm_map w

private theorem Chain.clm_one (i : ℕ) : C.clm i 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply eq_of_dense hd (C.clm i 1).continuous (1 : H →L[ℂ] H).continuous _ x
  rintro _ ⟨w, rfl⟩
  rw [C.clm_apply hd i 1 w, C.raw_one]
  rfl

private theorem Chain.clm_mul (i : ℕ) (g h : (C.stage i).G) :
    C.clm i (g * h) = C.clm i g * C.clm i h := by
  apply ContinuousLinearMap.ext
  intro x
  apply eq_of_dense hd (C.clm i (g*h)).continuous ((C.clm i g) * (C.clm i h)).continuous _ x
  rintro _ ⟨w, rfl⟩
  change C.clm i (g*h) (w : H) = C.clm i g (C.clm i h (w : H))
  rw [C.clm_apply hd i (g*h) w, C.clm_apply hd i h w, C.clm_apply hd i g (C.raw i h w), C.raw_mul]

private noncomputable def Chain.global (i : ℕ) : (C.stage i).G →* (H ≃ₗᵢ[ℂ] H) where
  toFun g := LinearIsometryEquiv.ofSurjective
    ({ toLinearMap := (C.clm i g).toLinearMap
       norm_map' := C.clm_norm hd i g } : H →ₗᵢ[ℂ] H) (by
      intro x
      refine ⟨C.clm i g⁻¹ x, ?_⟩
      change (C.clm i g * C.clm i g⁻¹) x = x
      rw [← C.clm_mul hd, mul_inv_cancel, C.clm_one hd]
      rfl)
  map_one' := by
    ext x
    change C.clm i 1 x = x
    rw [C.clm_one hd]
    rfl
  map_mul' g h := by
    ext x
    change C.clm i (g * h) x = (C.clm i g * C.clm i h) x
    rw [C.clm_mul hd]

private theorem Chain.global_agrees (i : ℕ) (g : (C.stage i).G) (x : (C.stage i).W) :
    C.global hd i g (x : H) = ((C.stage i).action g x : H) := by
  let w : C.domain := ⟨x.1, Submodule.mem_iSup_of_mem i x.2⟩
  change C.clm i g (w : H) = _
  rw [C.clm_apply hd i g w, C.raw_apply (le_refl i) g w x.2, C.embedding_self, MonoidHom.id_apply]

private theorem Chain.global_eq {i j : ℕ} (h : i ≤ j) (g : (C.stage i).G) :
    C.global hd j (C.embedding h g) = C.global hd i g := by
  ext x
  change C.clm j (C.embedding h g) x = C.clm i g x
  apply eq_of_dense hd (C.clm j (C.embedding h g)).continuous (C.clm i g).continuous _ x
  rintro _ ⟨w, rfl⟩
  let n := max j (C.stageOf w)
  have hj : j ≤ n := le_max_left ..
  have hw : (w : H) ∈ (C.stage n).W := C.monotone (le_max_right ..) (C.mem_stageOf w)
  rw [C.clm_apply hd j _ w, C.clm_apply hd i g w, C.raw_apply hj _ w hw,
    C.raw_apply (h.trans hj) g w hw, C.embedding_comp h hj]

end Limit
section Density

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem strongTargets [SeparableSpace H] (w : ℕ → H) :
    ∃ u : ℕ → (H ≃ₗᵢ[ℂ] H), ∀ (U : H ≃ₗᵢ[ℂ] H) (I : Finset ℕ) (ε : ℝ), 0 < ε →
      ∃ a, ∀ i ∈ I, dist (u a (w i)) (U (w i)) < ε := by
  classical
  let eval (U : H ≃ₗᵢ[ℂ] H) : ℕ → H := fun n => U (w n)
  let A := Set.range eval
  let _ : Nonempty A := ⟨⟨eval 1, Set.mem_range_self 1⟩⟩
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq A
  have hh (n : ℕ) : ∃ U, eval U = (a n).1 := (a n).2
  choose u hu using hh
  refine ⟨u, fun U I ε hε => ?_⟩
  let O : Set A := ⋂ i ∈ I, (fun f : A => f.1 i) ⁻¹' Metric.ball (U (w i)) ε
  have hO : IsOpen O := isOpen_biInter_finset fun i _ =>
    Metric.isOpen_ball.preimage ((continuous_apply i).comp continuous_subtype_val)
  have hne : O.Nonempty := by
    refine ⟨⟨eval U, Set.mem_range_self U⟩, ?_⟩
    apply Set.mem_iInter₂.mpr
    intro i hi
    exact Metric.mem_ball_self hε
  obtain ⟨n, hn⟩ := ha.exists_mem_open hO hne
  refine ⟨n, fun i hi => ?_⟩
  have h := Set.mem_iInter₂.mp hn i hi
  change dist ((a n).1 i) (U (w i)) < ε at h
  rw [← hu n] at h
  exact h

private noncomputable def testVectors (w : ℕ → H) (n : ℕ) : Finset H := by
  classical
  exact (Finset.range n).image w

private noncomputable def rate (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private noncomputable def nextStage (h : ¬ FiniteDimensional ℂ H) (u : ℕ → (H ≃ₗᵢ[ℂ] H))
    (w : ℕ → H) (n : ℕ) (s : Stage H) :
    StageResult s (u (Nat.unpair n).1) (testVectors w (Nat.unpair n).2) (rate (Nat.unpair n).2) :=
  Classical.choice (stageStep h s _ _ (by unfold rate; positivity))

private noncomputable def initialStage (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Stage H where
  W := ⊥
  G := PUnit
  action := 1

private noncomputable def stageSeq (h : ¬ FiniteDimensional ℂ H) (u : ℕ → (H ≃ₗᵢ[ℂ] H))
    (w : ℕ → H) : ℕ → Stage H
  | 0 => initialStage H
  | n + 1 => (nextStage h u w n (stageSeq h u w n)).stage

private noncomputable def constructChain (h : ¬ FiniteDimensional ℂ H) (u : ℕ → (H ≃ₗᵢ[ℂ] H))
    (w : ℕ → H) : Chain H where
  stage := stageSeq h u w
  link n := (nextStage h u w n (stageSeq h u w n)).extension

private theorem chain_realizes (h : ¬ FiniteDimensional ℂ H) (u : ℕ → (H ≃ₗᵢ[ℂ] H))
    (w : ℕ → H) (a m : ℕ) :
    let C := constructChain h u w
    ∃ (n : ℕ) (g : (C.stage n).G), ∀ i < m, ∃ hi : w i ∈ (C.stage n).W,
      ‖((C.stage n).action g ⟨w i, hi⟩ : H) - u a (w i)‖ ≤ rate m * ‖w i‖ := by
  classical
  dsimp only
  let n := Nat.pair a m
  let t := nextStage h u w n (stageSeq h u w n)
  refine ⟨n + 1, t.g, fun i hi => ?_⟩
  have hm : w i ∈ testVectors w (Nat.unpair n).2 := by
    unfold testVectors
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    simpa only [Finset.mem_range, n, Nat.unpair_pair] using hi
  refine ⟨t.mem _ hm, ?_⟩
  change ‖(t.stage.action t.g ⟨w i, t.mem _ hm⟩ : H) - u a (w i)‖ ≤ rate m * ‖w i‖
  simpa only [n, Nat.unpair_pair] using (t.error (w i) hm)

variable [CompleteSpace H]

omit [CompleteSpace H] in
private theorem chain_dense_domain (h : ¬ FiniteDimensional ℂ H) (u : ℕ → (H ≃ₗᵢ[ℂ] H))
    {w : ℕ → H} (hw : DenseRange w) :
    let C := constructChain h u w
    DenseRange ((↑) : C.domain → H) := by
  dsimp only
  apply hw.mono
  rintro _ ⟨i, rfl⟩
  obtain ⟨n, g, hg⟩ := chain_realizes h u w 0 (i + 1)
  obtain ⟨hi, -⟩ := hg i (Nat.lt_succ_self i)
  exact ⟨⟨w i, Submodule.mem_iSup_of_mem n hi⟩, rfl⟩

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem rate_small_on (w : ℕ → H) (I : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∀ i ∈ I, i < m ∧ rate m * ‖w i‖ < ε := by
  classical
  let B := ∑ i ∈ I, ‖w i‖
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
  let m := max n (I.sup id + 1)
  have hnm : n ≤ m := le_max_left ..
  have hB : B < ε * ((m : ℝ) + 1) := by
    have hh := (div_lt_iff₀ hε).mp hn
    have hm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    nlinarith [mul_le_mul_of_nonneg_left hm hε.le]
  refine ⟨m, fun i hi => ⟨?_, ?_⟩⟩
  · exact (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans_le (le_max_right ..)
  · have hb : ‖w i‖ ≤ B := Finset.single_le_sum (fun j _ => norm_nonneg (w j)) hi
    rw [rate, mul_comm, ← div_eq_mul_inv]
    exact (div_lt_iff₀ (by positivity)).mpr (hb.trans_lt hB)

private theorem chain_strong_density (h : ¬ FiniteDimensional ℂ H) (u : ℕ → (H ≃ₗᵢ[ℂ] H))
    (w : ℕ → H) (hw : DenseRange w)
    (hu : ∀ (U : H ≃ₗᵢ[ℂ] H) (I : Finset ℕ) (ε : ℝ), 0 < ε →
      ∃ a, ∀ i ∈ I, dist (u a (w i)) (U (w i)) < ε)
    (U : H ≃ₗᵢ[ℂ] H) (S : Finset H) (ε : ℝ) (hε : 0 < ε) :
    let C := constructChain h u w
    let hd := chain_dense_domain h u hw
    ∃ n, ∃ g : (C.stage n).G, ∀ x ∈ S, dist (C.global hd n g x) (U x) < ε := by
  classical
  dsimp only
  have hp (x : H) : ∃ i, dist (w i) x < ε / 8 := by
    simpa only [dist_comm] using hw.exists_dist_lt x (ε := ε / 8) (by positivity)
  choose idx hi using hp
  let I := S.image idx
  obtain ⟨a, ha⟩ := hu U I (ε / 4) (by positivity)
  obtain ⟨m, hm⟩ := rate_small_on w I (ε := ε / 4) (by positivity)
  obtain ⟨n, g, hg⟩ := chain_realizes h u w a m
  let C := constructChain h u w
  let hd := chain_dense_domain h u hw
  refine ⟨n, g, fun x hx => ?_⟩
  let i := idx x
  have hI : i ∈ I := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨h₁, h₂⟩ := hm i hI
  obtain ⟨hy, h₃⟩ := hg i h₁
  let e := C.global hd n g
  have h₄ : dist (e (w i)) (u a (w i)) < ε / 4 := by
    rw [dist_eq_norm, C.global_agrees hd n g ⟨w i, hy⟩]
    exact h₃.trans_lt h₂
  have h₅ : dist (e x) (e (w i)) < ε / 8 := by
    rw [e.isometry.dist_eq, dist_comm]
    exact hi x
  have h₆ : dist (U (w i)) (U x) < ε / 8 := by
    rw [U.isometry.dist_eq]
    exact hi x
  have h₇ := ha i hI
  change dist (e x) (U x) < ε
  linarith [dist_triangle (e x) (e (w i)) (U x),
    dist_triangle (e (w i)) (u a (w i)) (U x),
    dist_triangle (u a (w i)) (U (w i)) (U x)]

end Density
private noncomputable abbrev Hilbert2 := lp (fun _ : ℕ => ℂ) 2

private theorem hilbert2_separable : SeparableSpace Hilbert2 := by
  let E (n : ℕ) (v : Fin n → ℂ) : Hilbert2 :=
    ∑ i : Fin n, lp.single 2 i.1 (v i)
  let R := ⋃ n : ℕ, Set.range (E n)
  have hE (n : ℕ) : Continuous (E n) := by
    apply continuous_finsetSum
    intro i _
    exact (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i.1).continuous.comp (continuous_apply i)
  have hs : TopologicalSpace.IsSeparable R := TopologicalSpace.IsSeparable.iUnion fun n =>
    TopologicalSpace.isSeparable_range (hE n)
  have hd : Dense R := by
    intro x
    have hx := (lp.hasSum_single (p := 2) (by simp) (f := x)).tendsto_sum_nat
    apply mem_closure_of_tendsto hx
    apply Filter.Eventually.of_forall
    intro n
    apply Set.mem_iUnion.mpr
    refine ⟨n, ⟨fun i => x i.1, ?_⟩⟩
    exact Fin.sum_univ_eq_sum_range (fun i => lp.single 2 i (x i)) n
  exact hd.isSeparable_iff.mp hs

private theorem hilbert2_not_finite : ¬ FiniteDimensional ℂ Hilbert2 := by
  classical
  intro h
  let _ : FiniteDimensional ℂ Hilbert2 := h
  let b (i : ℕ) : Hilbert2 := lp.single 2 i 1
  have hb : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show ⟪b i, b j⟫_ℂ = ⟪(1 : ℂ), b j i⟫_ℂ by exact lp.inner_single_left i 1 (b j)]
    by_cases hij : i = j
    · subst j
      simp [b]
    · simp [b, hij]
  simpa using hb.linearIndependent.lt_aleph0_of_finiteDimensional

private theorem chainCountable {G : Type} [Group G] (A : ℕ → Subgroup G)
    (hA : Monotone A) (hf : ∀ n, (A n : Set G).Finite) : Countable (⨆ n, A n : Subgroup G) := by
  have h : ((⨆ n, A n : Subgroup G) : Set G).Countable := by
    rw [Subgroup.coe_iSup_of_directed hA.directed_le]
    exact Set.countable_iUnion fun n => (hf n).countable
  exact h.to_subtype

private theorem chainFolner {G : Type} [Group G] (A : ℕ → Subgroup G)
    (hA : Monotone A) (hf : ∀ n, (A n : Set G).Finite) :
    OMA.S_mo_248420.Folner (⨆ n, A n : Subgroup G) := by
  classical
  unfold OMA.S_mo_248420.Folner
  let Γ := ⨆ n, A n
  let dec : DecidableEq Γ := fun a b => Classical.propDecidable (a = b)
  intro S ε hε
  have hfind (x : Γ) : ∃ n, (x : G) ∈ A n :=
    (Subgroup.mem_iSup_of_directed hA.directed_le).mp x.2
  choose k hk using hfind
  let m := S.sup k
  have hm (x : Γ) (hx : x ∈ S) : (x : G) ∈ A m := hA (Finset.le_sup (f := k) hx) (hk x)
  let e : A m → Γ := fun x => ⟨x.1, le_iSup A m x.2⟩
  let _ := (hf m).fintype
  let F : Finset Γ := Finset.univ.image e
  have hF (x : Γ) : x ∈ F ↔ (x : G) ∈ A m := by
    constructor
    · intro hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
      rw [← hax]
      exact a.2
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x.1, hx⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  refine ⟨F, ⟨1, (hF 1).mpr (A m).one_mem⟩, fun s hs => ?_⟩
  refine le_trans (b := (0 : ℝ)) ?_ ?_
  · apply le_of_eq
    apply Nat.cast_eq_zero.mpr
    apply Finset.card_eq_zero.mpr
    apply (@Finset.sdiff_eq_empty_iff_subset Γ dec _ _).mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (@Finset.mem_image Γ Γ dec (s * ·) F x).mp hx
    exact (hF (s * y)).mpr ((A m).mul_mem (hm s hs) ((hF y).mp hy))
  · exact mul_nonneg hε.le (Nat.cast_nonneg _)
private theorem solutionImpl : type_of% @OMA.S_mo_248420.main := by
  classical
  let _ : SeparableSpace Hilbert2 := hilbert2_separable
  obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq Hilbert2
  obtain ⟨u, hu⟩ := strongTargets w
  let h := hilbert2_not_finite
  let C := constructChain h u w
  let hd := chain_dense_domain h u hw
  let wrap : (Hilbert2 ≃ₗᵢ[ℂ] Hilbert2) ≃* UnitGroup Hilbert2 := Unitary.linearIsometryEquiv.symm
  let A (n : ℕ) : Subgroup (UnitGroup Hilbert2) := (wrap.toMonoidHom.comp (C.global hd n)).range
  have hA : Monotone A := by
    intro i j hij x hx
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hx
    refine MonoidHom.mem_range.mpr ⟨C.embedding hij g, ?_⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, C.global_eq hd hij g]
  have hf (n : ℕ) : (A n : Set (UnitGroup Hilbert2)).Finite := Set.finite_range _
  refine ⟨⨆ n, A n, chainCountable A hA hf, chainFolner A hA hf, ?_⟩
  intro U S ε hε
  let U' : Hilbert2 ≃ₗᵢ[ℂ] Hilbert2 := Unitary.linearIsometryEquiv U
  obtain ⟨n, g, hg⟩ := chain_strong_density h u w hw hu U' S ε hε
  let a := wrap (C.global hd n g)
  have ha : a ∈ A n := MonoidHom.mem_range.mpr ⟨g, rfl⟩
  refine ⟨a, le_iSup A n ha, fun x hx => ?_⟩
  change ‖C.global hd n g x - U' x‖ < ε
  simpa only [dist_eq_norm] using hg x hx

end LTS248420

theorem OMA.solution : type_of% @OMA.S_mo_248420.main := LTS248420.solutionImpl
