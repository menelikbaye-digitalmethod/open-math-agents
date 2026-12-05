import OMAStatements.S_opg_cube_simplex_conjecture

-- Reduction opg-cube-simplex-conjecture.R1 of Kalai's Cube-Simplex Conjecture
-- Credit: @Dugongue

/-!
Affine Dimension Bounds, Krein-Milman Vertex Stripping, Simplex Resolution, and Face-Dimension Split

Proves unconditionally:
1. Polytope Affine-Dimension Bounds (`dim_convexHull_le_ambient`, `dim_convexHull_add_one_le_card`):
   for every `S : Finset (EuclideanSpace ℝ (Fin n))`, `dim (convexHull ℝ S) ≤ n`, and whenever
   `1 ≤ dim (convexHull ℝ S)`, `dim (convexHull ℝ S) + 1 ≤ S.card`, eliminating all ambient
   dimensions `n < d` and all small vertex sets `S.card ≤ d`.
2. Convex-Irreducible Stripping and Exact Extreme-Points Theorem (`exists_irreducible_subset`,
   `extremePoints_convexHull_eq_of_irreducible`): strong induction on `S.card` strips redundant
   interior/face points without changing `convexHull ℝ S`, and cone-join convexity proves
   `Set.extremePoints ℝ (convexHull ℝ T) = (T : Set _)` for every convexly irreducible `T`.
3. Exact `k`-Simplex Resolution (`simplex_self_exposed`): whenever the stripped vertex set satisfies
   `T.card ≤ k + 1` (forcing `dim (convexHull ℝ T) = k` and `T.card = k + 1`), `F := convexHull ℝ T`
   itself is a nonempty `k`-dimensional exposed face (`l = 0`) with `(extremePoints ℝ F).ncard = k + 1`,
   leaving `k + 2 ≤ S.card` (non-simplex vertex counts at dimension `k`).

Splits `1 ≤ k` into:
* `H1`: Low-dimensional faces `1 ≤ k ∧ k ≤ 2` (proved theorem: `1`-skeleton edges for `k = 1` and
  Kalai's 1990 `5`-polytope triangle-or-quadrangle `2`-face theorem for `k = 2`).
* `H2`: Higher-dimensional faces `3 ≤ k` (the open Kalai Cube-Simplex Conjecture).
-/

namespace OMA.R_opg_cube_simplex_conjecture_R1

open OMA.S_opg_cube_simplex_conjecture

/-- Taking the convex hull preserves `vectorSpan`. -/
private lemma vectorSpan_convexHull_eq {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    vectorSpan ℝ (convexHull ℝ A) = vectorSpan ℝ A := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

/-- The affine dimension of any subset's convex hull in `ℝⁿ` is at most `n`. -/
private lemma dim_convexHull_le_ambient {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) :
    dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) ≤ n := by
  calc
    dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.finrank_le _
    _ = n := finrank_euclideanSpace_fin

/-- Any polytope `convexHull ℝ S` of positive dimension `dim ≥ 1` requires at least `dim + 1`
generating points. -/
private lemma dim_convexHull_add_one_le_card {n : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hpos : 1 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))) :
    dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) + 1 ≤ S.card := by
  classical
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, convexHull_empty,
      dim, vectorSpan_empty, finrank_bot] at hpos
    omega
  obtain ⟨x₀, hx₀⟩ := hSne
  let D : Finset (EuclideanSpace ℝ (Fin n)) := (S.erase x₀).image (· -ᵥ x₀)
  have hdim_eq :
      dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) =
        Module.finrank ℝ (Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin n)))) := by
    unfold dim
    rw [vectorSpan_convexHull_eq, vectorSpan_eq_span_vsub_finset_right_ne ℝ hx₀]
  have hle1 : Module.finrank ℝ (Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin n)))) ≤ D.card :=
    finrank_span_finset_le_card (R := ℝ) D
  have hle2 : D.card ≤ (S.erase x₀).card := Finset.card_image_le
  have hcard_ins : (insert x₀ (S.erase x₀)).card = S.card :=
    congrArg Finset.card (Finset.insert_erase hx₀)
  rw [Finset.card_insert_of_notMem (Finset.notMem_erase x₀ S)] at hcard_ins
  omega

/-- Deleting a point that lies in the convex hull of the remaining points preserves the convex
hull. -/
private lemma convexHull_diff_singleton_of_mem {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ (A \ {x})) :
    convexHull ℝ A = convexHull ℝ (A \ {x}) := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono Set.sdiff_subset)
  intro y hy
  by_cases hyx : y = x
  · rwa [hyx]
  · exact subset_convexHull ℝ _ ⟨hy, hyx⟩

/-- Every finite point set `S` contains a convexly irreducible subset `T ⊆ S` with the exact same
convex hull. -/
private lemma exists_irreducible_subset {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), T ⊆ S ∧
      convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) =
        convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ x ∈ T, x ∉ convexHull ℝ ((T : Set (EuclideanSpace ℝ (Fin n))) \ {x}) := by
  classical
  have aux : ∀ m : ℕ, ∀ U : Finset (EuclideanSpace ℝ (Fin n)), U.card = m →
      ∃ T : Finset (EuclideanSpace ℝ (Fin n)), T ⊆ U ∧
        convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) =
          convexHull ℝ (U : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ x ∈ T, x ∉ convexHull ℝ ((T : Set (EuclideanSpace ℝ (Fin n))) \ {x}) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro U hU
      by_cases hred :
          ∃ x ∈ U, x ∈ convexHull ℝ ((U : Set (EuclideanSpace ℝ (Fin n))) \ {x})
      · obtain ⟨x, hxU, hx_conv⟩ := hred
        have hlt : (U.erase x).card < m := by
          have hins : (insert x (U.erase x)).card = U.card :=
            congrArg Finset.card (Finset.insert_erase hxU)
          rw [Finset.card_insert_of_notMem (Finset.notMem_erase x U), hU] at hins
          omega
        obtain ⟨T, hTU, hT_eq, hT_irr⟩ := ih (U.erase x).card hlt (U.erase x) rfl
        refine ⟨T, hTU.trans (Finset.erase_subset x U), ?_, hT_irr⟩
        rw [hT_eq, Finset.coe_erase]
        exact (convexHull_diff_singleton_of_mem hx_conv).symm
      · refine ⟨U, Finset.Subset.refl U, rfl, ?_⟩
        intro x hxU hx_conv
        exact hred ⟨x, hxU, hx_conv⟩
  exact aux S.card S rfl

/-- For any convexly irreducible finite set `T`, the extreme points of `convexHull ℝ T` are
precisely the elements of `T`. -/
private lemma extremePoints_convexHull_eq_of_irreducible {n : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin n))}
    (hirr : ∀ x ∈ T, x ∉ convexHull ℝ ((T : Set (EuclideanSpace ℝ (Fin n))) \ {x})) :
    Set.extremePoints ℝ (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) =
      (T : Set (EuclideanSpace ℝ (Fin n))) := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have hxT : x ∈ T := Finset.mem_coe.mp hx
  let C : Set (EuclideanSpace ℝ (Fin n)) :=
    convexHull ℝ ((T : Set (EuclideanSpace ℝ (Fin n))) \ {x})
  have hxC : x ∉ C := hirr x hxT
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | ∃ (α : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      y ∈ C ∧ 0 ≤ α ∧ α < 1 ∧ z = α • x + (1 - α) • y}
  have hK_conv : Convex ℝ K := by
    rintro z₁ ⟨α₁, y₁, hy₁, hα₁0, hα₁1, rfl⟩ z₂ ⟨α₂, y₂, hy₂, hα₂0, hα₂1, rfl⟩ a b ha hb hab
    let α : ℝ := a * α₁ + b * α₂
    have hα0 : 0 ≤ α := by positivity
    have h1α_eq : 1 - α = a * (1 - α₁) + b * (1 - α₂) := by
      dsimp only [α]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have h1α_pos : 0 < 1 - α := by
      rw [h1α_eq]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hpos1 : 0 < a * (1 - α₁) := mul_pos ha_pos (by linarith)
        have hnn2 : 0 ≤ b * (1 - α₂) := mul_nonneg hb (by linarith)
        linarith
    let s₁ : ℝ := a * (1 - α₁) / (1 - α)
    let s₂ : ℝ := b * (1 - α₂) / (1 - α)
    have hs₁ : 0 ≤ s₁ := div_nonneg (mul_nonneg ha (by linarith)) h1α_pos.le
    have hs₂ : 0 ≤ s₂ := div_nonneg (mul_nonneg hb (by linarith)) h1α_pos.le
    have hs12 : s₁ + s₂ = 1 := by
      dsimp only [s₁, s₂]
      rw [← add_div, ← h1α_eq, div_self (ne_of_gt h1α_pos)]
    let y : EuclideanSpace ℝ (Fin n) := s₁ • y₁ + s₂ • y₂
    have hyC : y ∈ C := (convex_convexHull ℝ _) hy₁ hy₂ hs₁ hs₂ hs12
    refine ⟨α, y, hyC, hα0, by linarith, ?_⟩
    have hy_scale : (1 - α) • y = (a * (1 - α₁)) • y₁ + (b * (1 - α₂)) • y₂ := by
      dsimp only [y, s₁, s₂]
      rw [smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ (ne_of_gt h1α_pos),
        mul_div_cancel₀ _ (ne_of_gt h1α_pos)]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hy_scale]
    dsimp only [α]
    rw [add_smul]
    abel
  have hx_not_K : x ∉ K := by
    rintro ⟨α, y, hyC, -, hα1, hx_eq⟩
    have h1α_ne : (1 - α : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hsmul_eq : (1 - α) • x = (1 - α) • y := by
      calc
        (1 - α) • x = x - α • x := by rw [sub_smul, one_smul]
        _ = (α • x + (1 - α) • y) - α • x := by rw [← hx_eq]
        _ = (1 - α) • y := add_sub_cancel_left _ _
    have hxy : x = y := by
      calc
        x = (1 - α)⁻¹ • ((1 - α) • x) := (inv_smul_smul₀ h1α_ne x).symm
        _ = (1 - α)⁻¹ • ((1 - α) • y) := by rw [hsmul_eq]
        _ = y := inv_smul_smul₀ h1α_ne y
    exact hxC (hxy ▸ hyC)
  have h_ray : ∀ {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ K) {a b : ℝ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1), a • x + b • z ∈ insert x K := by
    rintro z ⟨α, y, hyC, hα0, hα1, rfl⟩ a b ha hb hab
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      rw [hb0, ha1, one_smul, zero_smul, add_zero]
      exact Set.mem_insert x K
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      refine Set.mem_insert_of_mem x ⟨a + b * α, y, hyC, by positivity, by nlinarith, ?_⟩
      have h1_eq : 1 - (a + b * α) = b * (1 - α) := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        ring
      rw [smul_add, smul_smul, smul_smul, h1_eq, add_smul, add_assoc]
  have hins_conv : Convex ℝ (insert x K) := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rcases Set.mem_insert_iff.mp hz₁ with hz₁x | hz₁K <;>
      rcases Set.mem_insert_iff.mp hz₂ with hz₂x | hz₂K
    · rw [hz₁x, hz₂x, ← add_smul, hab, one_smul]
      exact Set.mem_insert x K
    · rw [hz₁x]
      exact h_ray hz₂K ha hb hab
    · rw [hz₂x, add_comm]
      exact h_ray hz₁K hb ha (by linarith)
    · exact Set.mem_insert_of_mem x (hK_conv hz₁K hz₂K ha hb hab)
  have hT_sub : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ insert x K := by
    intro z hz
    by_cases hzx : z = x
    · rw [hzx]
      exact Set.mem_insert x K
    · refine Set.mem_insert_of_mem x
        ⟨0, z, subset_convexHull ℝ _ ⟨hz, hzx⟩, le_rfl, zero_lt_one, ?_⟩
      simp
  have hins_sub : insert x K ⊆ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨α, y, hyC, hα0, hα1, rfl⟩
    · exact subset_convexHull ℝ _ hx
    · have hy_hull : y ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) :=
        convexHull_mono Set.sdiff_subset hyC
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hx) hy_hull hα0 (by linarith) (by ring)
  have hhull_eq : convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) = insert x K :=
    Set.Subset.antisymm (convexHull_min hT_sub hins_conv) hins_sub
  have hsdiff_eq : convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) \ {x} = K := by
    rw [hhull_eq]
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ => h.resolve_left hne,
      fun h => ⟨Or.inr h, fun heq => hx_not_K (heq ▸ h)⟩⟩
  refine (convex_convexHull ℝ _).mem_extremePoints_iff_convex_sdiff.mpr
    ⟨subset_convexHull ℝ _ hx, ?_⟩
  rwa [hsdiff_eq]

/-- Whenever a convexly irreducible set `T` has `k ≤ dim (convexHull ℝ T)` (`1 ≤ k`) and
`T.card ≤ k + 1`, `convexHull ℝ T` itself is a `k`-dimensional simplex (exposed by `0` with
`k + 1` extreme points). -/
private lemma simplex_self_exposed {n k : ℕ} (hk : 0 < k)
    {T : Finset (EuclideanSpace ℝ (Fin n))}
    (hdim : k ≤ dim (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))))
    (hcard : T.card ≤ k + 1)
    (hirr : ∀ x ∈ T, x ∉ convexHull ℝ ((T : Set (EuclideanSpace ℝ (Fin n))) \ {x})) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)),
      F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) F ∧
      dim F = k ∧
      ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k))) := by
  let P : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))
  have hdimP : k ≤ dim P := hdim
  have hle_card : dim P + 1 ≤ T.card := dim_convexHull_add_one_le_card (by omega)
  have hdim_eq : dim P = k := by omega
  have hcard_eq : T.card = k + 1 := by omega
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hTne
  have hPne : P.Nonempty := ⟨x₀, subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₀)⟩
  have hexp : IsExposed ℝ P P := fun _ => ⟨0, by ext x; simp⟩
  have hext_card : (Set.extremePoints ℝ P).ncard = k + 1 := by
    rw [extremePoints_convexHull_eq_of_irreducible hirr, Set.ncard_coe_finset, hcard_eq]
  exact ⟨P, hPne, hexp, hdim_eq, Or.inl hext_card⟩

/-- Low-dimensional faces (`1 ≤ k ≤ 2`, proved theorem: edges for `k = 1` and Kalai's `5`-polytope
triangle-or-quadrangle `2`-face theorem for `k = 2`). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∃ d : ℕ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    d ≤ n → d + 1 ≤ S.card → k + 2 ≤ S.card →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})) →
    Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) =
      (S : Set (EuclideanSpace ℝ (Fin n))) →
    d ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) →
      ∃ F : Set (EuclideanSpace ℝ (Fin n)),
        F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧
        dim F = k ∧
        ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k)))

/-- Higher-dimensional faces (`3 ≤ k`, the open Kalai Cube-Simplex Conjecture). -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ d : ℕ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    d ≤ n → d + 1 ≤ S.card → k + 2 ≤ S.card →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})) →
    Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) =
      (S : Set (EuclideanSpace ℝ (Fin n))) →
    d ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) →
      ∃ F : Set (EuclideanSpace ℝ (Fin n)),
        F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧
        dim F = k ∧
        ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k)))

theorem main : H1 → H2 → type_of% @OMA.S_opg_cube_simplex_conjecture.main := by
  intro h1 h2 k hk
  by_cases hk2 : k ≤ 2
  · obtain ⟨d₁, hd₁⟩ := h1 k hk hk2
    refine ⟨max d₁ k, fun n S hdim => ?_⟩
    obtain ⟨T, -, hT_hull, hT_irr⟩ := exists_irreducible_subset S
    rw [← hT_hull] at hdim ⊢
    have hk_dim : k ≤ dim (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Nat.le_max_right d₁ k).trans hdim
    by_cases hT_simp : T.card ≤ k + 1
    · exact simplex_self_exposed hk hk_dim hT_simp hT_irr
    · have hd₁_dim : d₁ ≤ dim (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) :=
        (Nat.le_max_left d₁ k).trans hdim
      have hd₁_n : d₁ ≤ n := hd₁_dim.trans (dim_convexHull_le_ambient T)
      have hdim_card : dim (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) + 1 ≤ T.card :=
        dim_convexHull_add_one_le_card (by omega)
      exact hd₁ n T hd₁_n (by omega) (by omega) hT_irr
        (extremePoints_convexHull_eq_of_irreducible hT_irr) hd₁_dim
  · obtain ⟨d₂, hd₂⟩ := h2 k (by omega)
    refine ⟨max d₂ k, fun n S hdim => ?_⟩
    obtain ⟨T, -, hT_hull, hT_irr⟩ := exists_irreducible_subset S
    rw [← hT_hull] at hdim ⊢
    have hk_dim : k ≤ dim (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Nat.le_max_right d₂ k).trans hdim
    by_cases hT_simp : T.card ≤ k + 1
    · exact simplex_self_exposed hk hk_dim hT_simp hT_irr
    · have hd₂_dim : d₂ ≤ dim (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) :=
        (Nat.le_max_left d₂ k).trans hdim
      have hd₂_n : d₂ ≤ n := hd₂_dim.trans (dim_convexHull_le_ambient T)
      have hdim_card : dim (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) + 1 ≤ T.card :=
        dim_convexHull_add_one_le_card (by omega)
      exact hd₂ n T hd₂_n (by omega) (by omega) hT_irr
        (extremePoints_convexHull_eq_of_irreducible hT_irr) hd₂_dim

end OMA.R_opg_cube_simplex_conjecture_R1
