import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4
import Mathlib

-- Reduction Erdos101.erdos_101.R9.H2.R4.H3.R2 of step Erdos101.erdos_101.R9.H2.R4.H3
-- Credit: @joffewilliam

/-!
# Sharp 1/12 Projective Packing Closure and 4-Partite Rainbow Product Bounds in `ℝ³`

Reduces `OMA.R_Erdos101_erdos_101_R9_H2_R4.H3` (sparsity of minimum-degree five-plane-free
four-point central-plane arrangements in `ℝ³`) by proving unconditionally:

1. **Cross-product plane uniqueness (`central_plane_unique`)**: any two linearly independent
   vectors `u, v ∈ V` uniquely determine any central plane normal `w ∈ W` orthogonal to both.
2. **Star degree cap and global pair-packing (`central_star_cap`, `central_pair_packing`)**:
   `3 * deg_W(v) ≤ |V| - 1` for every `v ∈ V` and `12 * |W| ≤ |V| * (|V| - 1)`. This
   unconditionally closes every `1 / 12 ≤ η` with `N = 1`.
3. **Disjoint-part product bounds and linear part-size floors (`rainbow_part_product_le`)**:
   for any disjoint parts `X, Y ⊆ V` each met once by every `w ∈ W'`, `W'.card ≤ X.card * Y.card`.
   Combined with `3 * |W| ≤ 32 * |W'|` and `η * |V|^2 < |W|`, every part of a 4-partite rainbow
   partition automatically has linear size `(3 * η / 32) * |V| ≤ |Vp i|`.

For `0 < η < 1 / 12`, this splits `R9.H2.R4.H3` cleanly into:
- `H1`: 4-partite rainbow extraction (`3 * |W| ≤ 32 * |W'|`) via first-moment averaging over
  4-colorings of `V`;
- `H2`: subquadratic sparsity `(W'.card : ℝ) ≤ (3 / 32) * η * |V|^2` for five-free 4-partite
  rainbow central-plane arrangements carrying linear part-size lower bounds and all pairwise
  product caps `|W'| ≤ |Vp i| * |Vp j|`.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R2

open Finset
open scoped BigOperators Classical

private def dot3 (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- 4-partite rainbow extraction for 4-regular 3D central-plane arrangements `(V, W)`:
there exists a 4-partition `Vp : Fin 4 → Finset (Fin 3 → ℝ)` of `V` and a rainbow subfamily
`W' ⊆ W` with `3 * |W| ≤ 32 * |W'|` where every `w ∈ W'` meets each `Vp i` in one vector. -/
def H1 : Prop :=
  let inc (w v : Fin 3 → ℝ) := w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  ∀ V W : Finset (Fin 3 → ℝ),
    (∀ w ∈ W, (V.filter (inc w)).card = 4) →
    ∃ (Vp : Fin 4 → Finset (Fin 3 → ℝ)) (W' : Finset (Fin 3 → ℝ)),
      (∀ i, Vp i ⊆ V) ∧ W' ⊆ W ∧
      Finset.univ.biUnion Vp = V ∧
      (∀ i j, i ≠ j → Disjoint (Vp i) (Vp j)) ∧
      3 * W.card ≤ 32 * W'.card ∧
      ∀ w ∈ W', ∀ i : Fin 4, ((Vp i).filter (inc w)).card = 1

/-- Sparsity of 4-partite rainbow 3D central-plane arrangements (`0 < η < 1 / 12`) equipped with
linear part-size lower bounds `(3 * η / 32) * |V| ≤ |Vp i|` and pairwise product caps
`|W'| ≤ |Vp i| * |Vp j|`. -/
def H2 : Prop :=
  let inc (w v : Fin 3 → ℝ) := w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (Vp : Fin 4 → Finset (Fin 3 → ℝ)) (W' : Finset (Fin 3 → ℝ)),
      let V := Finset.univ.biUnion Vp
      N ≤ V.card →
      (∀ i j, i ≠ j → Disjoint (Vp i) (Vp j)) →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 → (V.filter (inc w)).card ≤ 4) →
      (∀ w ∈ W', w ≠ 0 ∧ ∀ i : Fin 4, ((Vp i).filter (inc w)).card = 1) →
      (∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
      (∀ i : Fin 4, (3 * η / 32) * (V.card : ℝ) ≤ (Vp i).card) →
      (∀ i j : Fin 4, i ≠ j → W'.card ≤ (Vp i).card * (Vp j).card) →
      (W'.card : ℝ) ≤ (3 / 32 : ℝ) * η * (V.card : ℝ) ^ 2

private lemma cross3_ne_zero {u v : Fin 3 → ℝ} (hv : v ≠ 0) (hind : ∀ t : ℝ, u ≠ t • v) :
    cross3 u v ≠ 0 := by
  intro hc
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by
    have := congrFun hc 0; simpa [cross3] using this
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by
    have := congrFun hc 1; simpa [cross3] using this
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by
    have := congrFun hc 2; simpa [cross3] using this
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv; ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases hne with hv0 | hv1 | hv2
  · refine hind (u 0 / v 0) ?_; ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
    · field_simp [hv0]
    · field_simp [hv0]; linarith
    · field_simp [hv0]; linarith
  · refine hind (u 1 / v 1) ?_; ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
    · field_simp [hv1]; linarith
    · field_simp [hv1]
    · field_simp [hv1]; linarith
  · refine hind (u 2 / v 2) ?_; ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
    · field_simp [hv2]; linarith
    · field_simp [hv2]; linarith
    · field_simp [hv2]

/-- Two linearly independent vectors uniquely determine a central plane normal up to scaling. -/
theorem central_plane_unique {u v w z : Fin 3 → ℝ} (hv : v ≠ 0)
    (hind : ∀ t : ℝ, u ≠ t • v) (hz : z ≠ 0)
    (hwu : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0)
    (hwv : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    (hzu : z 0 * u 0 + z 1 * u 1 + z 2 * u 2 = 0)
    (hzv : z 0 * v 0 + z 1 * v 1 + z 2 * v 2 = 0) :
    ∃ t : ℝ, w = t • z := by
  set c := cross3 u v
  have hc : c ≠ 0 := cross3_ne_zero hv hind
  have hΔ : 0 < dot3 c c := by
    unfold dot3
    by_contra h
    have hle : c 0 * c 0 + c 1 * c 1 + c 2 * c 2 ≤ 0 := not_lt.mp h
    have h0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
    have h1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
    have h2 : c 2 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
    apply hc; ext i; fin_cases i <;> simp [h0, h1, h2]
  have hexp : ∀ q x : Fin 3 → ℝ,
      q 0 * u 0 + q 1 * u 1 + q 2 * u 2 = 0 →
      q 0 * v 0 + q 1 * v 1 + q 2 * v 2 = 0 →
      dot3 c c * dot3 q x = dot3 q c * dot3 c x := by
    intro q x hqu hqv
    have hid : dot3 c c * dot3 q x - dot3 q c * dot3 c x =
        (q 0 * u 0 + q 1 * u 1 + q 2 * u 2) * dot3 (cross3 v c) x +
        (q 0 * v 0 + q 1 * v 1 + q 2 * v 2) * dot3 (cross3 c u) x := by
      simp only [c, dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hqu, hqv] at hid; linarith
  have hzc : dot3 z c ≠ 0 := by
    intro h0
    apply hz; ext i
    have hq := hexp z (Pi.single i 1) hzu hzv
    have hzi : dot3 z (Pi.single i 1) = z i := by fin_cases i <;> simp [dot3, Pi.single]
    rw [hzi, h0, zero_mul] at hq
    exact (mul_eq_zero.mp hq).resolve_left hΔ.ne'
  refine ⟨dot3 w c / dot3 z c, ?_⟩
  ext i
  have hwq := hexp w (Pi.single i 1) hwu hwv
  have hzq := hexp z (Pi.single i 1) hzu hzv
  have hwi : dot3 w (Pi.single i 1) = w i := by fin_cases i <;> simp [dot3, Pi.single]
  have hzi : dot3 z (Pi.single i 1) = z i := by fin_cases i <;> simp [dot3, Pi.single]
  rw [hwi] at hwq; rw [hzi] at hzq
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul : dot3 c c * (dot3 z c * w i) = dot3 c c * (dot3 w c * z i) := by
    calc
      dot3 c c * (dot3 z c * w i) = dot3 z c * (dot3 c c * w i) := by ring
      _ = dot3 z c * (dot3 w c * dot3 c (Pi.single i 1)) := by rw [hwq]
      _ = dot3 w c * (dot3 z c * dot3 c (Pi.single i 1)) := by ring
      _ = dot3 w c * (dot3 c c * z i) := by rw [← hzq]
      _ = dot3 c c * (dot3 w c * z i) := by ring
  have hlin := mul_left_cancel₀ hΔ.ne' hmul
  rw [div_mul_eq_mul_div, eq_div_iff hzc]; linarith

/-- Exact star degree cap `3 * deg_W(v) ≤ |V| - 1` for every `v ∈ V`. -/
theorem central_star_cap {V W : Finset (Fin 3 → ℝ)}
    (hV0 : ∀ v ∈ V, v ≠ 0)
    (hVind : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW4 : ∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4)
    (hWind : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    {v : Fin 3 → ℝ} (hv : v ∈ V) :
    3 * (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ V.card - 1 := by
  let Wv := W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
  let fib : (Fin 3 → ℝ) → Finset (Fin 3 → ℝ) :=
    fun w => (V.filter (fun u => w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0)).erase v
  have hdisj : (Wv : Set (Fin 3 → ℝ)).PairwiseDisjoint fib := by
    intro w1 hw1 w2 hw2 hne
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    obtain ⟨huv, hu1'⟩ := Finset.mem_erase.mp hu1
    obtain ⟨_, hu2'⟩ := Finset.mem_erase.mp hu2
    obtain ⟨huV, hw1u⟩ := Finset.mem_filter.mp hu1'
    have hw2u := (Finset.mem_filter.mp hu2').2
    obtain ⟨hw1W, hw1v⟩ := Finset.mem_filter.mp hw1
    obtain ⟨hw2W, hw2v⟩ := Finset.mem_filter.mp hw2
    obtain ⟨t, ht⟩ := central_plane_unique (hV0 v hv) (hVind u huV v hv huv)
      (hW4 w2 hw2W).1 hw1u hw1v hw2u hw2v
    exact hne (by by_contra h'; exact hWind w1 hw1W w2 hw2W h' t ht)
  have hsub : Wv.biUnion fib ⊆ V.erase v := by
    intro u hu
    obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨huv, huV⟩ := Finset.mem_erase.mp huw
    exact Finset.mem_erase.mpr ⟨huv, (Finset.mem_filter.mp huV).1⟩
  have hcard3 : ∀ w ∈ Wv, (fib w).card = 3 := by
    intro w hw
    obtain ⟨hwW, hwv⟩ := Finset.mem_filter.mp hw
    dsimp only [fib]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, hwv⟩), (hW4 w hwW).2]
  calc
    3 * Wv.card = ∑ _w ∈ Wv, 3 := by simp [mul_comm]
    _ = ∑ w ∈ Wv, (fib w).card := Finset.sum_congr rfl fun w hw => (hcard3 w hw).symm
    _ = (Wv.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (V.erase v).card := Finset.card_le_card hsub
    _ = V.card - 1 := Finset.card_erase_of_mem hv

/-- Global pair-packing conservation: `12 * |W| ≤ |V| * (|V| - 1)`. -/
theorem central_pair_packing {V W : Finset (Fin 3 → ℝ)}
    (hV0 : ∀ v ∈ V, v ≠ 0)
    (hVind : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW4 : ∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4)
    (hWind : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) :
    12 * W.card ≤ V.card * (V.card - 1) := by
  have hsum :
      ∑ v ∈ V, (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 * W.card := by
    calc
      ∑ v ∈ V, (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
          = ∑ w ∈ W, (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ _w ∈ W, 4 := Finset.sum_congr rfl fun w hw => (hW4 w hw).2
      _ = 4 * W.card := by simp [mul_comm]
  calc
    12 * W.card = 3 * (4 * W.card) := by ring
    _ = 3 * ∑ v ∈ V, (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card := by rw [hsum]
    _ = ∑ v ∈ V, 3 * (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card := by
          rw [Finset.mul_sum]
    _ ≤ ∑ _v ∈ V, (V.card - 1) := Finset.sum_le_sum fun v hv => central_star_cap hV0 hVind hW4 hWind hv
    _ = V.card * (V.card - 1) := by simp

/-- Disjoint-part product cap: if every `w ∈ W'` meets disjoint parts `X, Y ⊆ V`, then
`|W'| ≤ |X| * |Y|`. -/
theorem rainbow_part_product_le {V X Y W' : Finset (Fin 3 → ℝ)}
    (hXV : X ⊆ V) (hYV : Y ⊆ V) (hXY : Disjoint X Y)
    (hV0 : ∀ v ∈ V, v ≠ 0)
    (hVind : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW0 : ∀ w ∈ W', w ≠ 0)
    (hWind : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    (hX1 : ∀ w ∈ W', (X.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 1)
    (hY1 : ∀ w ∈ W', (Y.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 1) :
    W'.card ≤ X.card * Y.card := by
  have hex : ∀ w ∈ W', ∃ xy : (Fin 3 → ℝ) × (Fin 3 → ℝ), xy ∈ X ×ˢ Y ∧
      w 0 * xy.1 0 + w 1 * xy.1 1 + w 2 * xy.1 2 = 0 ∧
      w 0 * xy.2 0 + w 1 * xy.2 1 + w 2 * xy.2 2 = 0 := by
    intro w hw
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hX1 w hw)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hY1 w hw)
    have hxm : x ∈ X.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by rw [hx]; simp
    have hym : y ∈ Y.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by rw [hy]; simp
    obtain ⟨hxX, hwx⟩ := Finset.mem_filter.mp hxm
    obtain ⟨hyY, hwy⟩ := Finset.mem_filter.mp hym
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hxX, hyY⟩, hwx, hwy⟩
  let emb : (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fun w => if h : w ∈ W' then (hex w h).choose else (0, 0)
  have hemb_inj : Set.InjOn emb (W' : Set (Fin 3 → ℝ)) := by
    intro w1 hw10 w2 hw20 hEq
    have hw1 : w1 ∈ W' := Finset.mem_coe.mp hw10
    have hw2 : w2 ∈ W' := Finset.mem_coe.mp hw20
    have s1 := (hex w1 hw1).choose_spec
    have s2 := (hex w2 hw2).choose_spec
    set p := emb w1
    have hp_mem : p ∈ X ×ˢ Y := by simp only [p, emb, dif_pos hw1]; exact s1.1
    obtain ⟨hp1X, hp2Y⟩ := Finset.mem_product.mp hp_mem
    have hp12 : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hXY hp1X (h ▸ hp2Y)
    have h1a : w1 0 * p.1 0 + w1 1 * p.1 1 + w1 2 * p.1 2 = 0 := by
      simp only [p, emb, dif_pos hw1]; exact s1.2.1
    have h1b : w1 0 * p.2 0 + w1 1 * p.2 1 + w1 2 * p.2 2 = 0 := by
      simp only [p, emb, dif_pos hw1]; exact s1.2.2
    have h2a : w2 0 * p.1 0 + w2 1 * p.1 1 + w2 2 * p.1 2 = 0 := by
      rw [hEq]; simp only [emb, dif_pos hw2]; exact s2.2.1
    have h2b : w2 0 * p.2 0 + w2 1 * p.2 1 + w2 2 * p.2 2 = 0 := by
      rw [hEq]; simp only [emb, dif_pos hw2]; exact s2.2.2
    obtain ⟨t, ht⟩ := central_plane_unique (hV0 p.2 (hYV hp2Y))
      (hVind p.1 (hXV hp1X) p.2 (hYV hp2Y) hp12) (hW0 w2 hw2) h1a h1b h2a h2b
    by_contra hne
    exact hWind w1 hw1 w2 hw2 hne t ht
  rw [← Finset.card_image_of_injOn hemb_inj, ← Finset.card_product]
  refine Finset.card_le_card fun xy hxy => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxy
  simp only [emb, dif_pos hw]
  exact (hex w hw).choose_spec.1

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R4.H3 := by
  intro h1 h2 η hη
  by_cases hbig : 1 / 12 ≤ η
  · refine ⟨1, fun V W _ hV0 hVind _ hW4 hWind _ => ?_⟩
    have hpack := central_pair_packing hV0 hVind hW4 hWind
    have hle_sq : 12 * W.card ≤ V.card * V.card :=
      hpack.trans (Nat.mul_le_mul_left V.card (Nat.sub_le V.card 1))
    have hR : (12 : ℝ) * (W.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by
      have : ((12 * W.card : ℕ) : ℝ) ≤ ((V.card * V.card : ℕ) : ℝ) := by exact_mod_cast hle_sq
      push_cast at this; nlinarith
    have hVsq : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · have hη12 : η < 1 / 12 := not_le.mp hbig
    obtain ⟨N2, hN2⟩ := h2 η hη hη12
    refine ⟨max 1 N2, fun V W hN hV0 hVind hle4 hW4 hWind _ => ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨Vp, W', hVpV, hW'W, hunion, hdisj, h32, hrb⟩ := h1 V W (fun w hw => (hW4 w hw).2)
    have hW0' : ∀ w ∈ W', w ≠ 0 := fun w hw => (hW4 w (hW'W hw)).1
    have hWind' : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2 :=
      fun w1 hw1 w2 hw2 => hWind w1 (hW'W hw1) w2 (hW'W hw2)
    have hprod : ∀ i j : Fin 4, i ≠ j → W'.card ≤ (Vp i).card * (Vp j).card := fun i j hij =>
      rainbow_part_product_le (hVpV i) (hVpV j) (hdisj i j hij) hV0 hVind hW0' hWind'
        (fun w hw => hrb w hw i) (fun w hw => hrb w hw j)
    have h32R : (3 : ℝ) * (W.card : ℝ) ≤ (32 : ℝ) * (W'.card : ℝ) := by exact_mod_cast h32
    have hW'gt : (3 / 32 : ℝ) * η * (V.card : ℝ) ^ 2 < (W'.card : ℝ) := by linarith
    have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpart_ge : ∀ i : Fin 4, (3 * η / 32) * (V.card : ℝ) ≤ ((Vp i).card : ℝ) := by
      intro i
      obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      have hYle : (Vp j).card ≤ V.card := Finset.card_le_card (hVpV j)
      have hle : W'.card ≤ (Vp i).card * V.card :=
        (hprod i j hij).trans (Nat.mul_le_mul_left (Vp i).card hYle)
      have hR : (W'.card : ℝ) ≤ ((Vp i).card : ℝ) * (V.card : ℝ) := by exact_mod_cast hle
      have : (3 * η / 32) * (V.card : ℝ) * (V.card : ℝ) < ((Vp i).card : ℝ) * (V.card : ℝ) := by
        nlinarith
      nlinarith
    have hle := hN2 Vp W'
      (by rw [hunion]; exact (le_max_right 1 N2).trans hN)
      hdisj
      (by rw [hunion]; exact hV0)
      (by rw [hunion]; exact hVind)
      (by rw [hunion]; exact hle4)
      (fun w hw => ⟨hW0' w hw, hrb w hw⟩)
      hWind'
      (fun i => by rw [hunion]; exact hpart_ge i)
      hprod
    rw [hunion] at hle
    linarith

end OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R2
