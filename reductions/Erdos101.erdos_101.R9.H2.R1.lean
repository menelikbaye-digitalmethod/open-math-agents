import OMAReductions.R_Erdos101_erdos_101_R9

/-!
# Cross-product plane determination and four-partite rainbow central-plane core in R^3

We reduce `OMA.R_Erdos101_erdos_101_R9.H2` (subquadratic bound for pairwise linearly
independent four-point central planes in `ℝ³`) to a strictly four-partite rainbow
minimum-degree central-plane core `(V_0, V_1, V_2, V_3; W')` with linear part sizes.

Unconditionally, we prove:
1. `central_plane_unique_of_indep_pair`: if `u, v ∈ Fin 3 → ℝ` are linearly
   independent (`u ≠ 0`, `v ≠ 0`, `∀ t : ℝ, u ≠ t • v`), then any two nonzero
   normal vectors `w1, w2 ∈ Fin 3 → ℝ` orthogonal to both `u` and `v` are scalar
   multiples of each other (`∃ t : ℝ, w1 = t • w2`) — proved explicitly via the
   3D cross product `u × v ≠ 0` and Lagrange/Jacobi identities.
2. `central_plane_part_lower_bound`: in any nonempty four-partite rainbow
   minimum-degree central-plane core `(V_parts, W')` with pairwise linearly
   independent normals `W'`, unique plane determination forces
   `δ * |V| ≤ (V_parts i).card` for every `i : Fin 4`.

The reduction splits `OMA.R_Erdos101_erdos_101_R9.H2` into:
- `H1`: Four-partite rainbow minimum-degree central-plane core extraction via
  `Fin 4` coloring averaging (`1 / 256`) and single-set minimum-cardinality
  feasible pruning (`1 / 512`).
- `H2`: Sparsity for strictly four-partite rainbow minimum-degree four-point
  central-plane cores in `ℝ³` with linear part sizes `δ * |V| ≤ |V_i|`.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1

open scoped Classical

/-- Four-partite rainbow minimum-degree central-plane core extraction in `ℝ³`:
from any dense family `W` of exact four-point central plane normals (`ε * |V|² < |W|`),
extract pairwise disjoint subsets `Vp : Fin 4 → Finset (Fin 3 → ℝ)` (`Vp i ⊆ V`)
and a dense subfamily `W' ⊆ W` (`δ * |V|² ≤ |W'|`) whose planes each contain a
vector from every `Vp i` and in which every `v ∈ Vp i` lies on at least `δ * |V|`
central planes of `W'`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ V W : Finset (Fin 3 → ℝ),
    (∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
    ε * (V.card : ℝ) ^ 2 < (W.card : ℝ) →
    ∃ Vp : Fin 4 → Finset (Fin 3 → ℝ),
      (∀ i, Vp i ⊆ V) ∧
      (∀ i j, i ≠ j → Disjoint (Vp i) (Vp j)) ∧
      ∃ W' ⊆ W, δ * (V.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ∧
        (∀ w ∈ W', ∀ i : Fin 4, ∃ v ∈ Vp i, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) ∧
        (∀ i : Fin 4, ∀ v ∈ Vp i,
          δ * (V.card : ℝ) ≤
            ((W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ))

/-- Sparsity for strictly four-partite rainbow minimum-degree four-point central
plane cores in `ℝ³` with linear part sizes `δ * |V| ≤ |Vp i|`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ V : Finset (Fin 3 → ℝ),
    N ≤ V.card →
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
    ∀ Vp : Fin 4 → Finset (Fin 3 → ℝ),
      (∀ i, Vp i ⊆ V) →
      (∀ i j, i ≠ j → Disjoint (Vp i) (Vp j)) →
      (∀ i : Fin 4, δ * (V.card : ℝ) ≤ ((Vp i).card : ℝ)) →
      ∀ W' : Finset (Fin 3 → ℝ),
        (∀ w ∈ W', w ≠ 0 ∧
          (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 ∧
          ∀ i : Fin 4, ∃ v ∈ Vp i, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) →
        (∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
        (∀ i : Fin 4, ∀ v ∈ Vp i,
          δ * (V.card : ℝ) ≤
            ((W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ)) →
        (W'.card : ℝ) < δ * (V.card : ℝ) ^ 2

/-- Any two linearly independent vectors `u, v ∈ Fin 3 → ℝ` have a nonzero 3D
cross product `c = (u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0)`. -/
lemma cross_ne_zero_of_indep {u v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hindep : ∀ t : ℝ, u ≠ t • v) :
    u 1 * v 2 - u 2 * v 1 ≠ 0 ∨ u 2 * v 0 - u 0 * v 2 ≠ 0 ∨ u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hc0, hc1, hc2⟩ := h
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hv
    funext i
    fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2]
  rcases hvne with h0 | h1 | h2
  · apply hindep (u 0 / v 0)
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
  · apply hindep (u 1 / v 1)
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
  · apply hindep (u 2 / v 2)
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]

/-- Any vector `w` orthogonal to two linearly independent vectors `u, v ∈ Fin 3 → ℝ`
is a scalar multiple of their 3D cross product `c`. -/
lemma orthog_is_smul_cross {u v w : Fin 3 → ℝ} (hv : v ≠ 0)
    (hindep : ∀ t : ℝ, u ≠ t • v)
    (huw : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0)
    (hvw : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) :
    let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
    ∃ s : ℝ, w = s • c := by
  intro c
  have hcne := cross_ne_zero_of_indep hv hindep
  have hc0 : c 0 = u 1 * v 2 - u 2 * v 1 := rfl
  have hc1 : c 1 = u 2 * v 0 - u 0 * v 2 := rfl
  have hc2 : c 2 = u 0 * v 1 - u 1 * v 0 := rfl
  have hrel01 : w 0 * c 1 = w 1 * c 0 := by
    rw [hc0, hc1]
    linear_combination u 2 * hvw - v 2 * huw
  have hrel02 : w 0 * c 2 = w 2 * c 0 := by
    rw [hc0, hc2]
    linear_combination v 1 * huw - u 1 * hvw
  have hrel12 : w 1 * c 2 = w 2 * c 1 := by
    rw [hc1, hc2]
    linear_combination u 0 * hvw - v 0 * huw
  rcases hcne with h0 | h1 | h2
  · rw [← hc0] at h0
    refine ⟨w 0 / c 0, ?_⟩
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
  · rw [← hc1] at h1
    refine ⟨w 1 / c 1, ?_⟩
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
  · rw [← hc2] at h2
    refine ⟨w 2 / c 2, ?_⟩
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]

/-- Two nonzero normal vectors `w1, w2 ∈ Fin 3 → ℝ` orthogonal to two linearly
independent vectors `u, v` must be scalar multiples of each other. -/
theorem central_plane_unique_of_indep_pair {u v w1 w2 : Fin 3 → ℝ}
    (hv : v ≠ 0) (hindep : ∀ t : ℝ, u ≠ t • v) (hw2 : w2 ≠ 0)
    (h1u : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h1v : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0)
    (h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0) :
    ∃ t : ℝ, w1 = t • w2 := by
  obtain ⟨s1, hs1⟩ := orthog_is_smul_cross hv hindep h1u h1v
  obtain ⟨s2, hs2⟩ := orthog_is_smul_cross hv hindep h2u h2v
  have hs2ne : s2 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hs2
    exact hw2 hs2
  refine ⟨s1 / s2, ?_⟩
  rw [hs1, hs2, smul_smul, div_mul_cancel₀ s1 hs2ne]

/-- In a nonempty four-partite rainbow minimum-degree central-plane core `(Vp, W')`
with pairwise linearly independent points and normals, unique plane determination
forces `δ * |V| ≤ (Vp i).card` for every `i : Fin 4`. -/
theorem central_plane_part_lower_bound {V W' : Finset (Fin 3 → ℝ)}
    {Vp : Fin 4 → Finset (Fin 3 → ℝ)} {δ : ℝ}
    (hVne0 : ∀ v ∈ V, v ≠ 0)
    (hVindep : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hVpV : ∀ i, Vp i ⊆ V)
    (hVpDisj : ∀ i j, i ≠ j → Disjoint (Vp i) (Vp j))
    (hW'ne : W'.Nonempty)
    (hW'ne0 : ∀ w ∈ W', w ≠ 0)
    (hW'indep : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    (hW'rain : ∀ w ∈ W', ∀ i : Fin 4, ∃ v ∈ Vp i, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    (hdeg : ∀ i : Fin 4, ∀ v ∈ Vp i,
      δ * (V.card : ℝ) ≤
        ((W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ)) :
    ∀ i : Fin 4, δ * (V.card : ℝ) ≤ ((Vp i).card : ℝ) := by
  intro i
  obtain ⟨w0, hw0⟩ := hW'ne
  let j : Fin 4 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> simp [j]
  obtain ⟨u0, hu0Vj, _⟩ := hW'rain w0 hw0 j
  let star := W'.filter (fun w => w 0 * u0 0 + w 1 * u0 1 + w 2 * u0 2 = 0)
  have hstar_card : δ * (V.card : ℝ) ≤ (star.card : ℝ) := hdeg j u0 hu0Vj
  have hpick : ∀ w ∈ star, ∃ v ∈ Vp i, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := fun w hw =>
    hW'rain w (Finset.mem_filter.mp hw).1 i
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w => if hw : w ∈ star then Classical.choose (hpick w hw) else 0
  have hf_sub : star.image f ⊆ Vp i := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    simpa [f, dif_pos hw] using (Classical.choose_spec (hpick w hw)).1
  have hf_inj : Set.InjOn f (star : Set (Fin 3 → ℝ)) := by
    intro w1 hw1 w2 hw2 heq
    by_contra hne
    have h1 := Classical.choose_spec (hpick w1 hw1)
    have h2 := Classical.choose_spec (hpick w2 hw2)
    have hf1 : f w1 = Classical.choose (hpick w1 hw1) := dif_pos hw1
    have hf2 : f w2 = Classical.choose (hpick w2 hw2) := dif_pos hw2
    let v := f w1
    have hvVi : v ∈ Vp i := by simpa [v, hf1] using h1.1
    have hv1 : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0 := by simpa [v, hf1] using h1.2
    have hv2 : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0 := by
      have : v = Classical.choose (hpick w2 hw2) := heq.trans hf2
      rw [this]; exact h2.2
    have hu01 : w1 0 * u0 0 + w1 1 * u0 1 + w1 2 * u0 2 = 0 := (Finset.mem_filter.mp hw1).2
    have hu02 : w2 0 * u0 0 + w2 1 * u0 1 + w2 2 * u0 2 = 0 := (Finset.mem_filter.mp hw2).2
    have hu0v : u0 ≠ v := fun h => Finset.disjoint_left.mp (hVpDisj i j hij) hvVi (h ▸ hu0Vj)
    have hind : ∀ t : ℝ, u0 ≠ t • v := hVindep u0 (hVpV j hu0Vj) v (hVpV i hvVi) hu0v
    obtain ⟨t, ht⟩ := central_plane_unique_of_indep_pair (hVne0 v (hVpV i hvVi)) hind
      (hW'ne0 w2 (Finset.mem_filter.mp hw2).1) hu01 hv1 hu02 hv2
    exact hW'indep w1 (Finset.mem_filter.mp hw1).1 w2 (Finset.mem_filter.mp hw2).1 hne t ht
  have hle : star.card ≤ (Vp i).card := by
    rw [← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card hf_sub
  exact hstar_card.trans (by exact_mod_cast hle)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9.H2 := by
  intro h1 h2 ε hε
  obtain ⟨δ, hδ, hcore⟩ := h1 ε hε
  obtain ⟨N, hsparse⟩ := h2 δ hδ
  refine ⟨max N 1, ?_⟩
  intro V W hN hVne0 hVindep hfive hW4 hWindep
  by_contra hgt
  push Not at hgt
  have hN' : N ≤ V.card := (le_max_left N 1).trans hN
  have hVpos : 1 ≤ V.card := (le_max_right N 1).trans hN
  obtain ⟨Vp, hVpV, hVpDisj, W', hW'W, hW'card, hW'rain, hdeg⟩ := hcore V W hW4 hgt
  have hW'ne : W'.Nonempty := by
    apply Finset.card_pos.mp
    have hVposR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : 0 < V.card)
    have hposR : (0 : ℝ) < (W'.card : ℝ) := lt_of_lt_of_le (by positivity) hW'card
    exact_mod_cast hposR
  have hW'ne0 : ∀ w ∈ W', w ≠ 0 := fun w hw => (hW4 w (hW'W hw)).1
  have hW'indep : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2 :=
    fun w1 hw1 w2 hw2 hne t => hWindep w1 (hW'W hw1) w2 (hW'W hw2) hne t
  have hVlb := central_plane_part_lower_bound hVne0 hVindep hVpV hVpDisj hW'ne hW'ne0 hW'indep
    hW'rain hdeg
  have hW'prop : ∀ w ∈ W', w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 ∧
      ∀ i : Fin 4, ∃ v ∈ Vp i, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 :=
    fun w hw => ⟨(hW4 w (hW'W hw)).1, (hW4 w (hW'W hw)).2, hW'rain w hw⟩
  have hlt := hsparse V hN' hVne0 hVindep hfive Vp hVpV hVpDisj hVlb W' hW'prop hW'indep hdeg
  linarith

end OMA.R_Erdos101_erdos_101_R9_H2_R1
