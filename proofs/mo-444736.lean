import OMAStatements.S_mo_444736

open OMA.S_mo_444736

namespace OMA_mo_444736

private lemma card_G_ne_zero (G : Type) [Group G] [Fintype G] : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'

private lemma coeff_mul_eq_sum {G : Type} [Group G] [Fintype G]
    (a b : MonoidAlgebra ℂ G) (g : G) :
    (a * b).coeff g = ∑ x : G, a.coeff x * b.coeff (x⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => by simp)]

private lemma coeff_mul_eq_sum_right {G : Type} [Group G] [Fintype G]
    (a b : MonoidAlgebra ℂ G) (g : G) :
    (a * b).coeff g = ∑ x : G, a.coeff (g * x⁻¹) * b.coeff x := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ => by simp)]

private lemma eq_sum_single {G : Type} [Group G] [Fintype G] (a : MonoidAlgebra ℂ G) :
    a = ∑ g : G, a.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single a]
  rw [Finsupp.sum_fintype _ _ (fun _ => MonoidAlgebra.single_zero _)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [MonoidAlgebra.smul_single', mul_one]

private lemma charOfIdempotent_eq_sum {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (e : MonoidAlgebra ℂ G) (h : G) :
    charOfIdempotent e h = ∑ x : G, e.coeff (x⁻¹ * h⁻¹ * x) := by
  unfold charOfIdempotent
  let b := MonoidAlgebra.basis G ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (MonoidAlgebra.single h (1 : ℂ) * (MonoidAlgebra.single x (1 : ℂ) * e)).coeff x = _
  rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_single_mul_apply, one_mul, mul_inv_rev]

private lemma trace_leftMulOnIdeal_eq {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (e : MonoidAlgebra ℂ G) (he : e * e = e) (h : G) :
    LinearMap.trace ℂ (leftIdeal e) (leftMulOnIdeal e h) = charOfIdempotent e h := by
  have : Module.Finite ℂ (MonoidAlgebra ℂ G) := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  let P : Module.End ℂ (MonoidAlgebra ℂ G) := LinearMap.mulRight ℂ e
  let L : Module.End ℂ (MonoidAlgebra ℂ G) := LinearMap.mulLeft ℂ (MonoidAlgebra.single h 1)
  have hP_idem : ∀ v, P (P v) = P v := fun v => by
    simp only [P, LinearMap.mulRight_apply, mul_assoc, he]
  have hP_on_ideal : ∀ v ∈ leftIdeal e, P v = v := by
    rintro v ⟨a, rfl⟩
    exact hP_idem a
  have hcompl : IsCompl (leftIdeal e) (LinearMap.ker P) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hv1 hv2
      have h1 := hP_on_ideal v hv1
      rw [LinearMap.mem_ker] at hv2
      exact h1.symm.trans hv2
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨P v, ⟨v, rfl⟩, v - P v, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hP_idem, sub_self]
  let eIso : (leftIdeal e × LinearMap.ker P) ≃ₗ[ℂ] MonoidAlgebra ℂ G :=
    Submodule.prodEquivOfIsCompl (leftIdeal e) (LinearMap.ker P) hcompl
  have hconj : L ∘ₗ P = eIso.conj (LinearMap.prodMap (leftMulOnIdeal e h) 0) := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨u, w⟩, rfl⟩ := eIso.surjective v
    have h1 : eIso.conj (LinearMap.prodMap (leftMulOnIdeal e h) 0) (eIso (u, w)) =
        eIso (LinearMap.prodMap (leftMulOnIdeal e h) 0 (u, w)) := by
      simp [LinearEquiv.conj_apply]
    rw [h1]
    have heIso : ∀ (x : leftIdeal e) (y : LinearMap.ker P),
        eIso (x, y) = (x : MonoidAlgebra ℂ G) + (y : MonoidAlgebra ℂ G) := fun _ _ => rfl
    rw [heIso, LinearMap.comp_apply, map_add, hP_on_ideal u.1 u.2,
      LinearMap.mem_ker.mp w.2, add_zero]
    simp [LinearMap.prodMap_apply, heIso, leftMulOnIdeal, L]
  unfold charOfIdempotent
  change LinearMap.trace ℂ (leftIdeal e) (leftMulOnIdeal e h) =
    LinearMap.trace ℂ (MonoidAlgebra ℂ G) (L ∘ₗ P)
  rw [hconj, LinearMap.trace_conj', LinearMap.trace_prodMap', map_zero, add_zero]

private lemma charOfIdempotent_eq_conjClass {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (e : MonoidAlgebra ℂ G) (h : G) :
    charOfIdempotent e h =
      (Fintype.card {x : G // x * h = h * x} : ℂ) *
        ∑ g ∈ Finset.univ.filter (fun g : G => ∃ x : G, x⁻¹ * h⁻¹ * x = g), e.coeff g := by
  rw [charOfIdempotent_eq_sum]
  let C : Finset G := Finset.univ.filter (fun g : G => ∃ x : G, x⁻¹ * h⁻¹ * x = g)
  have hmaps : ∀ x ∈ (Finset.univ : Finset G), x⁻¹ * h⁻¹ * x ∈ C := fun x _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hg).2
  have hconst : ∑ x ∈ Finset.univ.filter (fun x : G => x⁻¹ * h⁻¹ * x = g),
      e.coeff (x⁻¹ * h⁻¹ * x) =
      ((Finset.univ.filter (fun x : G => x⁻¹ * h⁻¹ * x = g)).card : ℂ) * e.coeff g := by
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  congr 1
  have hcard : (Finset.univ.filter (fun x : G => x⁻¹ * h⁻¹ * x = g)).card =
      Fintype.card {x : G // x * h = h * x} := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun x hx => ⟨x * x₀⁻¹, by
        have hx' : x⁻¹ * h⁻¹ * x = x₀⁻¹ * h⁻¹ * x₀ :=
          (Finset.mem_filter.mp hx).2.trans hx₀.symm
        have h1 : (x * x₀⁻¹)⁻¹ * h⁻¹ * (x * x₀⁻¹) = h⁻¹ := by
          calc (x * x₀⁻¹)⁻¹ * h⁻¹ * (x * x₀⁻¹)
              = x₀ * (x⁻¹ * h⁻¹ * x) * x₀⁻¹ := by group
            _ = x₀ * (x₀⁻¹ * h⁻¹ * x₀) * x₀⁻¹ := by rw [hx']
            _ = h⁻¹ := by group
        have h2 : (x * x₀⁻¹) * h⁻¹ = h⁻¹ * (x * x₀⁻¹) := by
          calc (x * x₀⁻¹) * h⁻¹
              = (x * x₀⁻¹) * ((x * x₀⁻¹)⁻¹ * h⁻¹ * (x * x₀⁻¹)) := by rw [h1]
            _ = h⁻¹ * (x * x₀⁻¹) := by group
        calc (x * x₀⁻¹) * h
            = h * (h⁻¹ * (x * x₀⁻¹)) * h := by group
          _ = h * ((x * x₀⁻¹) * h⁻¹) * h := by rw [← h2]
          _ = h * (x * x₀⁻¹) := by group⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ heq => by
        have hval : x₁ * x₀⁻¹ = x₂ * x₀⁻¹ := congrArg Subtype.val heq
        exact mul_right_cancel hval)
      (fun ⟨y, hy⟩ _ => ⟨y * x₀, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hinv : y⁻¹ * h⁻¹ * y = h⁻¹ := by
          calc y⁻¹ * h⁻¹ * y
              = y⁻¹ * h⁻¹ * (y * h) * h⁻¹ := by group
            _ = y⁻¹ * h⁻¹ * (h * y) * h⁻¹ := by rw [hy]
            _ = h⁻¹ := by group
        calc (y * x₀)⁻¹ * h⁻¹ * (y * x₀)
            = x₀⁻¹ * (y⁻¹ * h⁻¹ * y) * x₀ := by group
          _ = x₀⁻¹ * h⁻¹ * x₀ := by rw [hinv]
          _ = g := hx₀,
        Subtype.ext (by group)⟩)
  exact_mod_cast hcard

private lemma schur_lemma {G : Type} [Group G] {d : ℕ} (hd : 1 ≤ d)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hirred : IsIrredMatRep ρ)
    (M : Matrix (Fin d) (Fin d) ℂ) (hcomm : ∀ g : G, ρ g * M = M * ρ g) :
    ∃ μ : ℂ, M = μ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have : Nontrivial (Fin d → ℂ) :=
    ⟨⟨0, fun _ => 1, fun h => zero_ne_one (congrFun h ⟨0, by omega⟩)⟩⟩
  let T : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' M
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  let W : Submodule ℂ (Fin d → ℂ) := T.eigenspace μ
  have hWinv : ∀ g : G, ∀ v ∈ W, (ρ g).mulVec v ∈ W := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change M.mulVec ((ρ g).mulVec v) = μ • (ρ g).mulVec v
    rw [Matrix.mulVec_mulVec, ← hcomm g, ← Matrix.mulVec_mulVec]
    change (ρ g).mulVec (T v) = _
    rw [hv, Matrix.mulVec_smul]
  have hWtop : W = ⊤ := (hirred W hWinv).resolve_left hμ
  refine ⟨μ, Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro v
  have hv : v ∈ W := hWtop.symm ▸ Submodule.mem_top
  rw [Module.End.mem_eigenspace_iff] at hv
  simpa [T, Matrix.toLin'_apply] using hv

private lemma schur_avg {G : Type} [Group G] [Fintype G] {d : ℕ} (hd : 1 ≤ d)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hirred : IsIrredMatRep ρ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ∑ g : G, ρ g * A * ρ g⁻¹ =
      (((Fintype.card G : ℂ) / (d : ℂ)) * A.trace) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let S : Matrix (Fin d) (Fin d) ℂ := ∑ g : G, ρ g * A * ρ g⁻¹
  have hcomm : ∀ h : G, ρ h * S = S * ρ h := by
    intro h
    simp only [S, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    change ρ h * (ρ g * A * ρ g⁻¹) = ρ (h * g) * A * ρ (h * g)⁻¹ * ρ h
    simp only [← mul_assoc, ← map_mul]
    rw [mul_assoc (ρ (h * g) * A), ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  obtain ⟨μ, hμ⟩ := schur_lemma hd ρ hirred S hcomm
  have htr_lhs : S.trace = (Fintype.card G : ℂ) * A.trace := by
    have hterm : ∀ g : G, (ρ g * A * ρ g⁻¹).trace = A.trace := fun g => by
      rw [Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
    simp [S, hterm]
  have htr_rhs : (μ • (1 : Matrix (Fin d) (Fin d) ℂ)).trace = (d : ℂ) * μ := by
    simp [Matrix.trace]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμ_eq : μ = ((Fintype.card G : ℂ) / (d : ℂ)) * A.trace := by
    have htr : (d : ℂ) * μ = (Fintype.card G : ℂ) * A.trace := by
      rw [← htr_rhs, ← hμ, htr_lhs]
    field_simp [hd0]
    linear_combination htr
  simpa [S, hμ_eq] using hμ

private lemma schur_ortho {G : Type} [Group G] [Fintype G] {d : ℕ} (hd : 1 ≤ d)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hirred : IsIrredMatRep ρ)
    (a j k b : Fin d) :
    ∑ g : G, (ρ g) a j * (ρ g⁻¹) k b =
      ((Fintype.card G : ℂ) / (d : ℂ)) * (if j = k then 1 else 0) * (if a = b then 1 else 0) := by
  let E : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r s => if r = j ∧ s = k then 1 else 0
  have h := congrFun (congrFun (schur_avg hd ρ hirred E) a) b
  have htr : E.trace = if j = k then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, E, Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk]
  have hlhs : (∑ g : G, ρ g * E * ρ g⁻¹) a b = ∑ g : G, (ρ g) a j * (ρ g⁻¹) k b := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, E, Matrix.of_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    calc ∑ s : Fin d,
            (∑ r : Fin d, (ρ g) a r * (if r = j ∧ s = k then (1 : ℂ) else 0)) * (ρ g⁻¹) s b
        = ∑ s : Fin d, (if s = k then (ρ g) a j else 0) * (ρ g⁻¹) s b := by
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          by_cases hsk : s = k
          · subst hsk
            simp
          · simp [hsk]
      _ = (ρ g) a j * (ρ g⁻¹) k b := by simp
  rw [hlhs, htr] at h
  simpa [Matrix.smul_apply, Matrix.one_apply, mul_assoc] using h

private lemma matIdempotent_coeff {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (g : G) :
    (matIdempotent ρ i).coeff g = ((d : ℂ) / (Fintype.card G : ℂ)) * (ρ g⁻¹) i i := by
  simp [matIdempotent, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

private lemma centIdempotent_coeff {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    (centIdempotent ρ).coeff g = ((d : ℂ) / (Fintype.card G : ℂ)) * (ρ g⁻¹).trace := by
  simp [centIdempotent, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

private lemma matIdempotent_mul {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : 1 ≤ d) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hirred : IsIrredMatRep ρ)
    (i j : Fin d) :
    matIdempotent ρ i * matIdempotent ρ j = if i = j then matIdempotent ρ i else 0 := by
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := card_G_ne_zero G
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_mul_eq_sum]
  simp_rw [matIdempotent_coeff]
  have hexp : ∀ x : G, (ρ (x⁻¹ * g)⁻¹) j j = ∑ a : Fin d, (ρ g⁻¹) j a * (ρ x) a j := fun x => by
    rw [mul_inv_rev, inv_inv, map_mul, Matrix.mul_apply]
  simp_rw [hexp]
  have hrearr :
      ∑ x : G, (((d : ℂ) / (Fintype.card G : ℂ)) * (ρ x⁻¹) i i) *
        (((d : ℂ) / (Fintype.card G : ℂ)) * ∑ a : Fin d, (ρ g⁻¹) j a * (ρ x) a j) =
      ((d : ℂ) / (Fintype.card G : ℂ)) ^ 2 *
        ∑ a : Fin d, (ρ g⁻¹) j a * ∑ x : G, (ρ x) a j * (ρ x⁻¹) i i := by
    rw [Finset.mul_sum]
    trans ∑ x : G, ∑ a : Fin d,
        ((d : ℂ) / (Fintype.card G : ℂ)) ^ 2 * ((ρ g⁻¹) j a * ((ρ x) a j * (ρ x⁻¹) i i))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hrearr]
  simp_rw [schur_ortho hd ρ hirred _ j i i]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      matIdempotent_coeff]
    field_simp [hG0, hd0]
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji]

private lemma sum_matIdempotent {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    ∑ i : Fin d, matIdempotent ρ i = centIdempotent ρ := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [matIdempotent_coeff, centIdempotent_coeff]
  rw [← Finset.mul_sum, Matrix.trace]
  rfl

private lemma centIdempotent_mul_self {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : 1 ≤ d) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hirred : IsIrredMatRep ρ) :
    centIdempotent ρ * centIdempotent ρ = centIdempotent ρ := by
  rw [← sum_matIdempotent, Finset.sum_mul]
  simp_rw [Finset.mul_sum, matIdempotent_mul hd ρ hirred]
  simp

private lemma centIdempotent_central {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (a : MonoidAlgebra ℂ G) :
    a * centIdempotent ρ = centIdempotent ρ * a := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_mul_eq_sum, coeff_mul_eq_sum_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [centIdempotent_coeff, centIdempotent_coeff, mul_inv_rev, mul_inv_rev, inv_inv,
    map_mul, map_mul, Matrix.trace_mul_comm]
  ring

private lemma matIdempotent_ne_zero {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : 1 ≤ d) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    matIdempotent ρ i ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff 1) h
  rw [matIdempotent_coeff] at h1
  simp only [inv_one, map_one, Matrix.one_apply_eq, mul_one, MonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h1
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := card_G_ne_zero G
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_ne_zero hd0 hG0 h1

private lemma matIdempotent_sandwich_single {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : 1 ≤ d) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hirred : IsIrredMatRep ρ)
    (i : Fin d) (h : G) :
    matIdempotent ρ i * MonoidAlgebra.single h (1 : ℂ) * matIdempotent ρ i =
      (ρ h) i i • matIdempotent ρ i := by
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := card_G_ne_zero G
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_mul_eq_sum]
  simp_rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, matIdempotent_coeff]
  have hexp1 : ∀ y : G, (ρ (y * h⁻¹)⁻¹) i i = ∑ b : Fin d, (ρ h) i b * (ρ y⁻¹) b i := fun y => by
    rw [mul_inv_rev, inv_inv, map_mul, Matrix.mul_apply]
  have hexp2 : ∀ y : G, (ρ (y⁻¹ * g)⁻¹) i i = ∑ a : Fin d, (ρ g⁻¹) i a * (ρ y) a i := fun y => by
    rw [mul_inv_rev, inv_inv, map_mul, Matrix.mul_apply]
  simp_rw [hexp1, hexp2]
  have hrearr :
      ∑ y : G, (((d : ℂ) / (Fintype.card G : ℂ)) * ∑ b : Fin d, (ρ h) i b * (ρ y⁻¹) b i) *
        (((d : ℂ) / (Fintype.card G : ℂ)) * ∑ a : Fin d, (ρ g⁻¹) i a * (ρ y) a i) =
      ((d : ℂ) / (Fintype.card G : ℂ)) ^ 2 *
        ∑ a : Fin d, ∑ b : Fin d,
          (ρ g⁻¹) i a * (ρ h) i b * ∑ y : G, (ρ y) a i * (ρ y⁻¹) b i := by
    trans ∑ y : G, ∑ a : Fin d, ∑ b : Fin d,
        ((d : ℂ) / (Fintype.card G : ℂ)) ^ 2 *
          ((ρ g⁻¹) i a * (ρ h) i b * ((ρ y) a i * (ρ y⁻¹) b i))
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hrearr]
  simp_rw [schur_ortho hd ρ hirred _ i _ i]
  simp [matIdempotent_coeff]
  field_simp [hG0, hd0]

private lemma matIdempotent_primitive {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : 1 ≤ d) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hirred : IsIrredMatRep ρ)
    (i : Fin d) (f₁ f₂ : MonoidAlgebra ℂ G)
    (hf₁ : f₁ * f₁ = f₁) (hf₂ : f₂ * f₂ = f₂) (h12 : f₁ * f₂ = 0) (h21 : f₂ * f₁ = 0)
    (hsum : matIdempotent ρ i = f₁ + f₂) : f₁ = 0 ∨ f₂ = 0 := by
  have hsand : ∀ x : MonoidAlgebra ℂ G,
      ∃ c : ℂ, matIdempotent ρ i * x * matIdempotent ρ i = c • matIdempotent ρ i := by
    intro x
    refine ⟨∑ h : G, x.coeff h * (ρ h) i i, ?_⟩
    conv_lhs => rw [eq_sum_single x]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, matIdempotent_sandwich_single hd ρ hirred i h, smul_smul]
  have hf₁_eq : matIdempotent ρ i * f₁ * matIdempotent ρ i = f₁ := by
    rw [hsum, add_mul, hf₁, h21, add_zero, mul_add, hf₁, h12, add_zero]
  have hf₂_eq : matIdempotent ρ i * f₂ * matIdempotent ρ i = f₂ := by
    rw [hsum, add_mul, h12, hf₂, zero_add, mul_add, h21, hf₂, zero_add]
  obtain ⟨c₁, hc₁⟩ := hsand f₁
  obtain ⟨c₂, hc₂⟩ := hsand f₂
  rw [hf₁_eq] at hc₁
  rw [hf₂_eq] at hc₂
  have hprod : (c₁ * c₂) • matIdempotent ρ i = 0 := by
    have he2 : matIdempotent ρ i * matIdempotent ρ i = matIdempotent ρ i := by
      simpa using matIdempotent_mul hd ρ hirred i i
    calc (c₁ * c₂) • matIdempotent ρ i
        = (c₁ * c₂) • (matIdempotent ρ i * matIdempotent ρ i) := by rw [he2]
      _ = (c₁ • matIdempotent ρ i) * (c₂ • matIdempotent ρ i) := by
          rw [smul_mul_smul_comm]
      _ = f₁ * f₂ := by rw [← hc₁, ← hc₂]
      _ = 0 := h12
  rcases smul_eq_zero.mp hprod with hcc | he0
  · rcases mul_eq_zero.mp hcc with h0 | h0
    · left
      rw [hc₁, h0, zero_smul]
    · right
      rw [hc₂, h0, zero_smul]
  · exact absurd he0 (matIdempotent_ne_zero hd ρ i)

private lemma matIdempotent_char {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : 1 ≤ d) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hirred : IsIrredMatRep ρ)
    (i : Fin d) (h : G) :
    charOfIdempotent (matIdempotent ρ i) h = (ρ h).trace := by
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := card_G_ne_zero G
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [charOfIdempotent_eq_sum]
  simp_rw [matIdempotent_coeff]
  rw [← Finset.mul_sum]
  have hsum : ∑ x : G, (ρ (x⁻¹ * h⁻¹ * x)⁻¹) i i = (∑ y : G, ρ y * ρ h * ρ y⁻¹) i i := by
    rw [Matrix.sum_apply]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
    simp only [Equiv.inv_apply, mul_inv_rev, inv_inv, map_mul, mul_assoc]
  rw [hsum, schur_avg hd ρ hirred (ρ h)]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  field_simp [hG0, hd0]

private lemma central_idempotent_obstruction {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd2 : 2 ≤ d) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hirred : IsIrredMatRep ρ) :
    ¬ ∃ e : MonoidAlgebra ℂ G,
      e * e = e ∧
      (∀ a : MonoidAlgebra ℂ G, a * e = e * a) ∧
      (∀ h : G, charOfIdempotent e h = (ρ h).trace) := by
  rintro ⟨e, he_idem, he_cent, he_char⟩
  have hd1 : 1 ≤ d := by omega
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := card_G_ne_zero G
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Φ : MonoidAlgebra ℂ G → Matrix (Fin d) (Fin d) ℂ := fun a => ∑ g : G, a.coeff g • ρ g
  have hΦ_mul : ∀ a b : MonoidAlgebra ℂ G, Φ (a * b) = Φ a * Φ b := by
    intro a b
    dsimp only [Φ]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
    have hlhs : ∑ g : G, (a * b).coeff g • ρ g =
        ∑ x : G, ∑ g : G, (a.coeff x * b.coeff (x⁻¹ * g)) • ρ g := by
      simp_rw [coeff_mul_eq_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
    rw [hlhs]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun g => ?_
    change (a.coeff x * b.coeff (x⁻¹ * g)) • ρ g = (a.coeff x * b.coeff (x⁻¹ * g)) • ρ (x * (x⁻¹ * g))
    rw [mul_inv_cancel_left]
  have hΦ_single : ∀ g : G, Φ (MonoidAlgebra.single g (1 : ℂ)) = ρ g := fun g => by
    simp [Φ, Finsupp.single_apply]
  have hΦ_comm : ∀ g : G, ρ g * Φ e = Φ e * ρ g := fun g => by
    rw [← hΦ_single g, ← hΦ_mul, ← hΦ_mul, he_cent]
  obtain ⟨μ, hμ⟩ := schur_lemma hd1 ρ hirred (Φ e) hΦ_comm
  have hμ_idem : μ * μ = μ := by
    have hsq : Φ e * Φ e = Φ e := by rw [← hΦ_mul, he_idem]
    rw [hμ, smul_mul_smul_comm, one_mul] at hsq
    have h00 := congrFun (congrFun hsq ⟨0, by omega⟩) ⟨0, by omega⟩
    simpa [Matrix.smul_apply, Matrix.one_apply_eq] using h00
  have he_conj_inv : ∀ x h : G, e.coeff (x⁻¹ * h⁻¹ * x) = e.coeff h⁻¹ := fun x h => by
    have h1 := congrArg (fun a : MonoidAlgebra ℂ G => a.coeff (h⁻¹ * x))
      (he_cent (MonoidAlgebra.single x 1))
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one, mul_assoc, mul_inv_cancel] at h1
    simpa [mul_assoc] using h1
  have hchar_cent : ∀ h : G, charOfIdempotent e h = (Fintype.card G : ℂ) * e.coeff h⁻¹ := fun h => by
    rw [charOfIdempotent_eq_sum]
    simp_rw [he_conj_inv _ h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hway1 : ∑ h : G, charOfIdempotent e h * (ρ h⁻¹).trace = (Fintype.card G : ℂ) := by
    simp_rw [he_char, Matrix.trace, Matrix.diag_apply]
    trans ∑ i : Fin d, ∑ j : Fin d, ∑ h : G, (ρ h) i i * (ρ h⁻¹) j j
    · trans ∑ h : G, ∑ i : Fin d, ∑ j : Fin d, (ρ h) i i * (ρ h⁻¹) j j
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    · simp_rw [schur_ortho hd1 ρ hirred]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd0]
  have hway2 : ∑ h : G, charOfIdempotent e h * (ρ h⁻¹).trace =
      (Fintype.card G : ℂ) * ((d : ℂ) * μ) := by
    simp_rw [hchar_cent, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hinv : ∑ h : G, e.coeff h⁻¹ * (ρ h⁻¹).trace = ∑ g : G, e.coeff g * (ρ g).trace :=
      Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
    rw [hinv]
    have htrΦ : (Φ e).trace = ∑ g : G, e.coeff g * (ρ g).trace := by
      simp [Φ]
    rw [← htrΦ, hμ]
    simp [Matrix.trace]
  have h1 : (d : ℂ) * μ = 1 := by
    have hEq : (Fintype.card G : ℂ) * ((d : ℂ) * μ) = (Fintype.card G : ℂ) * 1 := by
      rw [← hway2, hway1, mul_one]
    exact mul_left_cancel₀ hG0 hEq
  have hμ01 : μ = 0 ∨ μ = 1 := by
    have hfac : μ * (μ - 1) = 0 := by linear_combination hμ_idem
    rcases mul_eq_zero.mp hfac with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  rcases hμ01 with rfl | rfl
  · simp at h1
  · rw [mul_one] at h1
    have hd_eq : d = 1 := Nat.cast_injective (R := ℂ) (by simpa using h1)
    omega

end OMA_mo_444736

theorem OMA.solution : type_of% @OMA.S_mo_444736.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ e he h
    exact ⟨OMA_mo_444736.trace_leftMulOnIdeal_eq e he h,
      OMA_mo_444736.charOfIdempotent_eq_sum e h,
      OMA_mo_444736.charOfIdempotent_eq_conjClass e h⟩
  · intro G _ _ _ d hd ρ hirred
    refine ⟨OMA_mo_444736.matIdempotent_mul hd ρ hirred,
      ⟨OMA_mo_444736.sum_matIdempotent ρ,
       OMA_mo_444736.centIdempotent_mul_self hd ρ hirred,
       OMA_mo_444736.centIdempotent_central ρ⟩,
      fun i => ⟨OMA_mo_444736.matIdempotent_ne_zero hd ρ i,
        OMA_mo_444736.matIdempotent_primitive hd ρ hirred i⟩,
      OMA_mo_444736.matIdempotent_char hd ρ hirred⟩
  · intro G _ _ _ d hd2 ρ hirred
    exact OMA_mo_444736.central_idempotent_obstruction hd2 ρ hirred
