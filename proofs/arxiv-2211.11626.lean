import OMAStatements.S_arxiv_2211_11626
import Mathlib

namespace OMA.P_arxiv_2211_11626

open OMA.S_arxiv_2211_11626
open Submodule

private abbrev plane (k : Type) [Field k] {X : Type} [AddCommGroup X] [Module k X]
    (x y : X) : Submodule k X :=
  span k ({x, y} : Set X)

private theorem plane_rank_of_independent {k X : Type} [Field k] [AddCommGroup X]
    [Module k X] {x y : X} (h : LinearIndependent k ![x, y]) :
    Module.finrank k (plane k x y) = 2 := by
  rw [plane, ← Matrix.range_cons_cons_empty x y ![], finrank_span_eq_card h, Fintype.card_fin]

private theorem plane_zero_rank :
    Module.finrank E (plane E (0 : V) 0) = 0 := by
  rw [plane, span_insert_zero, span_zero_singleton, finrank_bot]

private theorem plane_rank_le_one {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    {x y : X} {a : k} (h : a • x = y) : Module.finrank k (plane k x y) ≤ 1 := by
  subst y
  have hle : plane k x (a • x) ≤ span k ({x} : Set X) := by
    refine span_le.mpr ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact subset_span (by simp)
    · exact smul_mem _ _ (subset_span (by simp))
  exact (Submodule.finrank_mono hle).trans (by simpa using finrank_span_le_card ({x} : Set X))

private theorem independent_of_plane_rank_two {k X : Type} [Field k] [AddCommGroup X]
    [Module k X] {x y : X} (h : Module.finrank k (plane k x y) = 2) :
    LinearIndependent k ![x, y] := by
  have hx : x ≠ 0 := by
    rintro rfl
    have hle : Module.finrank k (plane k (0 : X) y) ≤ 1 := by
      rw [plane, span_insert_zero]
      simpa using finrank_span_le_card ({y} : Set X)
    omega
  rw [LinearIndependent.pair_iff' hx]
  intro a ha
  have := plane_rank_le_one ha
  omega

private theorem binary_plane_rank {X : Type} [AddCommGroup X] [Module F X]
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) (hyx : y ≠ x) :
    Module.finrank F (plane F x y) = 2 := by
  apply plane_rank_of_independent
  rw [LinearIndependent.pair_iff' hx]
  intro a
  have hValues : ∀ c : F, c = 0 ∨ c = 1 := by decide
  rcases hValues a with rfl | rfl
  · simpa only [zero_smul] using hy.symm
  · simpa only [one_smul] using hyx.symm

private theorem span_image_plane {k X Y : Type} [Field k] [Algebra F k]
    [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [Module k Y]
    [IsScalarTower F k Y] (f : X →ₗ[F] Y) (x y : X) :
    span k (f '' (plane F x y : Set X)) = plane k (f x) (f y) := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hz
    exact mem_span_pair.mpr ⟨algebraMap F k a, algebraMap F k b, by simp⟩
  · refine span_le.mpr ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact subset_span ⟨x, subset_span (by simp), rfl⟩
    · exact subset_span ⟨y, subset_span (by simp), rfl⟩

private noncomputable def projectionRankSum (U : Submodule F (V × V)) : ℕ :=
  summandRank (U.map (LinearMap.fst F V V)) + summandRank (U.map (LinearMap.snd F V V))

private theorem projection_rank_sum_plane (x y : V × V) :
    projectionRankSum (plane F x y) =
      Module.finrank E (plane E x.1 y.1) + Module.finrank E (plane E x.2 y.2) := by
  simp only [projectionRankSum, summandRank, Submodule.map_coe]
  exact congrArg₂ (· + ·)
    (congrArg (fun U : Submodule E V => Module.finrank E U)
      (span_image_plane (k := E) (LinearMap.fst F V V) x y))
    (congrArg (fun U : Submodule E V => Module.finrank E U)
      (span_image_plane (k := E) (LinearMap.snd F V V) x y))

private theorem projection_rank_pos {U : Submodule F (V × V)}
    (p : (V × V) →ₗ[F] V) {x : V × V} (hx : x ∈ U) (hp : p x ≠ 0) :
    0 < summandRank (U.map p) := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨p x, subset_span ⟨x, hx, rfl⟩⟩, ?_⟩
  intro h
  exact hp (congrArg Subtype.val h)

private theorem rank_sum_pos_of_mem {U : Submodule F (V × V)} {x : V × V}
    (hx : x ∈ U) (hn : x ≠ 0) : 0 < projectionRankSum U := by
  by_cases h : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun h₂ => hn (Prod.ext h h₂)
    have := projection_rank_pos (LinearMap.snd F V V) hx h₂
    unfold projectionRankSum
    omega
  · have := projection_rank_pos (LinearMap.fst F V V) hx h
    unfold projectionRankSum
    omega

-- A proper subspace of a plane has dimension at most one.
private theorem sum_independent_of_small_rank {U : Submodule F (V × V)}
    (hd : Module.finrank F U ≤ 2) (hr : Module.finrank F U ≤ projectionRankSum U) :
    sumIndependent U := by
  intro W hWU
  change Module.finrank F W ≤ projectionRankSum W
  by_cases hTwo : 2 ≤ Module.finrank F W
  · have hEq := Submodule.eq_of_le_of_finrank_le hWU (hd.trans hTwo)
    subst W
    exact hr
  · by_cases hPos : 0 < Module.finrank F W
    · obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
      have hRank := rank_sum_pos_of_mem x.property (fun hh => hx (Subtype.ext hh))
      omega
    · omega

section Representation

variable {K : Type} [Field K] [Algebra F K]
variable {g : (V × V) →ₗ[F] (Fin 4 → K)}

private abbrev RepresentsSum (g : (V × V) →ₗ[F] (Fin 4 → K)) :=
  ∀ U, sumIndependent U ↔ imageRank K g U = Module.finrank F U

private theorem map_ne_zero_of_representation (hg : RepresentsSum g) {x : V × V}
    (hx : x ≠ 0) : g x ≠ 0 := by
  intro hgx
  let U := span F ({x} : Set (V × V))
  have hdim : Module.finrank F U = 1 := finrank_span_singleton hx
  have hr := rank_sum_pos_of_mem (U := U) (subset_span (by simp)) hx
  have hIndep : sumIndependent U := sum_independent_of_small_rank (by omega) (by omega)
  have hIm : span K (g '' (U : Set (V × V))) = ⊥ := by
    rw [span_eq_bot]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
    simp [hgx]
  have hZero := congrArg (fun W : Submodule K (Fin 4 → K) => Module.finrank K W) hIm
  rw [finrank_bot] at hZero
  change imageRank K g U = 0 at hZero
  have h := (hg U).mp hIndep
  omega

private theorem represents_pair (hg : RepresentsSum g) {x y : V × V}
    (hx : x ≠ 0) (hy : y ≠ 0) (hyx : y ≠ x) :
    sumIndependent (plane F x y) ↔ LinearIndependent K ![g x, g y] := by
  rw [hg, binary_plane_rank hx hy hyx, imageRank, span_image_plane]
  exact ⟨independent_of_plane_rank_two, plane_rank_of_independent⟩

private noncomputable def axis (left : Bool) : V →ₗ[F] (V × V) :=
  if left then LinearMap.inl F V V else LinearMap.inr F V V

private theorem axis_injective (side : Bool) : Function.Injective (axis side) := by
  intro x y h
  cases side
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h

private noncomputable abbrev first : V := (1, 0)
private noncomputable abbrev second : V := (0, 1)

private theorem axes_independent (hg : RepresentsSum g) (side : Bool) :
    LinearIndependent K ![g (axis side first), g (axis side second)] := by
  have hFirst : first ≠ 0 := by simp [first]
  have hSecond : second ≠ 0 := by simp [second]
  have hDiff : second ≠ first := by simp [first, second]
  have hAxis (x : V) (hx : x ≠ 0) : axis side x ≠ 0 := fun h =>
    hx (axis_injective side (h.trans (map_zero _).symm))
  have hFirst' := hAxis first hFirst
  have hSecond' := hAxis second hSecond
  have hDiff' := (axis_injective side).ne hDiff
  apply (represents_pair hg hFirst' hSecond' hDiff').mp
  have hd := binary_plane_rank hFirst' hSecond' hDiff'
  apply sum_independent_of_small_rank (by omega)
  rw [hd, projection_rank_sum_plane]
  have hBase : LinearIndependent E ![first, second] := by
    refine LinearIndependent.pair_iff.mpr ?_
    intro a b hab
    exact ⟨by simpa [first, second] using congrArg Prod.fst hab,
      by simpa [first, second] using congrArg Prod.snd hab⟩
  have hRank := plane_rank_of_independent hBase
  cases side
  · change 2 ≤ Module.finrank E (plane E (0 : V) 0) + Module.finrank E (plane E first second)
    rw [plane_zero_rank, hRank] <;> decide
  · change 2 ≤ Module.finrank E (plane E first second) + Module.finrank E (plane E (0 : V) 0)
    rw [plane_zero_rank, hRank] <;> decide

private theorem axis_collinear (hg : RepresentsSum g) (side : Bool)
    {ω : E} (hω₀ : ω ≠ 0) (hω₁ : ω ≠ 1) {x : V} (hx : x ≠ 0) :
    ∃ a : K, g (axis side (ω • x)) = a • g (axis side x) := by
  have hFirst : axis side x ≠ 0 := fun h =>
    hx (axis_injective side (h.trans (map_zero _).symm))
  have hSecond : axis side (ω • x) ≠ 0 := fun h =>
    (smul_ne_zero hω₀ hx) (axis_injective side (h.trans (map_zero _).symm))
  have hDiff : axis side (ω • x) ≠ axis side x := by
    intro h
    have hmul := axis_injective side h
    have hz : (ω - 1) • x = 0 := by rw [sub_smul, one_smul, hmul, sub_self]
    exact (smul_ne_zero (sub_ne_zero.mpr hω₁) hx) hz
  -- The plane projects to an extension-field line in one summand and zero in the other.
  have hDep : ¬ sumIndependent (plane F (axis side x) (axis side (ω • x))) := by
    intro h
    have hle := h _ le_rfl
    change _ ≤ projectionRankSum _ at hle
    rw [binary_plane_rank hFirst hSecond hDiff, projection_rank_sum_plane] at hle
    have hRank := plane_rank_le_one (k := E) (x := x) (a := ω) rfl
    cases side
    · change 2 ≤ Module.finrank E (plane E (0 : V) 0) + Module.finrank E (plane E x (ω • x)) at hle
      rw [plane_zero_rank, zero_add] at hle
      exact (by decide : ¬ 2 ≤ 1) (hle.trans hRank)
    · change 2 ≤ Module.finrank E (plane E x (ω • x)) + Module.finrank E (plane E (0 : V) 0) at hle
      rw [plane_zero_rank, add_zero] at hle
      exact (by decide : ¬ 2 ≤ 1) (hle.trans hRank)
  have hNot := mt (represents_pair hg hFirst hSecond hDiff).mpr hDep
  rw [LinearIndependent.pair_iff' (map_ne_zero_of_representation hg hFirst)] at hNot
  push Not at hNot
  obtain ⟨a, ha⟩ := hNot
  exact ⟨a, ha.symm⟩

private theorem coefficient_of_root (f : V →ₗ[F] (Fin 4 → K)) {ω : E}
    (hRoot : ω ^ 2 = ω + 1)
    (hBase : LinearIndependent K ![f first, f second])
    (hLine : ∀ x : V, x ≠ 0 → ∃ a : K, f (ω • x) = a • f x) :
    ∃ a : K, a ^ 2 = a + 1 ∧ f (ω • first) = a • f first := by
  have hCoefficients (a b c d : K)
      (h : a • f first + b • f second = c • f first + d • f second) :
      a = c ∧ b = d := by
    have hz := sub_eq_zero.mpr h
    rw [add_sub_add_comm, ← sub_smul, ← sub_smul] at hz
    obtain ⟨ha, hb⟩ := (LinearIndependent.pair_iff.mp hBase) (a - c) (b - d) hz
    exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
  obtain ⟨a, ha⟩ := hLine first (by simp [first])
  obtain ⟨b, hb⟩ := hLine second (by simp [second])
  -- Comparing coefficients on the sum of the two basis vectors identifies the multipliers.
  obtain ⟨c, hc⟩ := hLine (first + second) (by simp [first, second])
  rw [smul_add, map_add, map_add, ha, hb, smul_add] at hc
  obtain ⟨hac, hbc⟩ := hCoefficients a b c c hc
  have hb' : f (ω • second) = a • f second := by rw [hb, hbc, ← hac]
  obtain ⟨d, hd⟩ := hLine (ω • first + second) (by simp [first, second])
  rw [smul_add, smul_smul, ← pow_two, hRoot, add_smul, one_smul,
    map_add, map_add, map_add, ha, hb', smul_add, smul_smul] at hd
  obtain ⟨h₁, h₂⟩ := hCoefficients (a + 1) a (d * a) d
    (by simpa only [add_smul, one_smul] using hd)
  exact ⟨a, by simpa [← h₂, pow_two] using h₁.symm, ha⟩

private theorem obstruction (hg : RepresentsSum g) {ω : E}
    (hω₀ : ω ≠ 0) (hω₁ : ω ≠ 1) (hRoot : ω ^ 2 = ω + 1) : False := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  let f₁ := g.comp (axis true)
  let f₂ := g.comp (axis false)
  obtain ⟨a, ha, haFirst⟩ := coefficient_of_root f₁ hRoot (axes_independent hg true)
    (fun x hx => axis_collinear hg true hω₀ hω₁ hx)
  obtain ⟨b, hb, hbFirst⟩ := coefficient_of_root f₂ hRoot (axes_independent hg false)
    (fun x hx => axis_collinear hg false hω₀ hω₁ hx)
  have hSumSq : (a + b) ^ 2 = a + b := by
    rw [CharTwo.add_sq, ha, hb, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  have hRoots : a = b ∨ a = b + 1 := by
    have h : (a + b) * ((a + b) - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_two, hSumSq, sub_self]
    have hCancel : (a + b) + b = a := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rcases mul_eq_zero.mp h with hz | hOne
    · left
      simpa only [hCancel, zero_add] using congrArg (· + b) hz
    · right
      calc
        a = (a + b) + b := hCancel.symm
        _ = 1 + b := congrArg (· + b) (sub_eq_zero.mp hOne)
        _ = b + 1 := add_comm _ _
  obtain ⟨θ, hθ⟩ : ∃ θ : E, f₂ (θ • first) = a • f₂ first := by
    rcases hRoots with rfl | hab
    · exact ⟨ω, hbFirst⟩
    · refine ⟨ω + 1, ?_⟩
      rw [add_smul, one_smul, map_add, hbFirst, hab, add_smul, one_smul]
  -- Both projections contribute to the rank, but the representation sends these
  -- two binary vectors to multiples of a single vector.
  let x : V × V := (first, first)
  let y : V × V := (ω • first, θ • first)
  have hx : x ≠ 0 := by simp [x, first]
  have hy : y ≠ 0 := by
    intro h
    exact (smul_ne_zero hω₀ (show first ≠ 0 by simp [first])) (congrArg Prod.fst h)
  have hyx : y ≠ x := by
    intro h
    exact hω₁ (by simpa [y, x, first] using congrArg (fun z : V × V => z.1.1) h)
  have hd := binary_plane_rank hx hy hyx
  have hIndep : sumIndependent (plane F x y) := by
    apply sum_independent_of_small_rank (by omega)
    have hm : x ∈ plane F x y := subset_span (by simp)
    have h1 := projection_rank_pos (LinearMap.fst F V V) hm (by simp [x, first])
    have h2 := projection_rank_pos (LinearMap.snd F V V) hm (by simp [x, first])
    unfold projectionRankSum
    omega
  have hImage := (represents_pair hg hx hy hyx).mp hIndep
  rw [LinearIndependent.pair_iff' (map_ne_zero_of_representation hg hx)] at hImage
  apply hImage a
  have hX : g x = f₁ first + f₂ first := by
    simp [f₁, f₂, ← map_add, axis, x]
  have hY : g y = f₁ (ω • first) + f₂ (θ • first) := by
    simp [f₁, f₂, ← map_add, axis, y]
  rw [hX, hY, haFirst, hθ, smul_add]

end Representation

private theorem exists_root : ∃ ω : E, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 = ω + 1 := by
  classical
  let := Fintype.ofFinite E
  have hCard : Fintype.card E = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hex : ∃ ω : E, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra! h
    have hs : (Finset.univ : Finset E) ⊆ {0, 1} := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have hle := Finset.card_le_card hs
    simp [hCard, zero_ne_one] at hle
  obtain ⟨ω, hω₀, hω₁⟩ := hex
  have hp := FiniteField.pow_card_sub_one_eq_one ω hω₀
  rw [hCard] at hp
  have hMul : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc
      _ = ω ^ 3 - 1 := by ring
      _ = 0 := by rw [show ω ^ 3 = 1 from hp, sub_self]
  have hZero := (mul_eq_zero.mp hMul).resolve_left (sub_ne_zero.mpr hω₁)
  refine ⟨ω, hω₀, hω₁, add_right_cancel (b := ω + 1) ?_⟩
  rw [CharTwo.add_self_eq_zero, ← add_assoc, hZero]

end OMA.P_arxiv_2211_11626

open OMA.S_arxiv_2211_11626 OMA.P_arxiv_2211_11626

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_11626.main := by
  rintro K _ _ _ ⟨g, hg⟩
  obtain ⟨ω, hω₀, hω₁, hRoot⟩ := exists_root
  exact obstruction hg hω₀ hω₁ hRoot
