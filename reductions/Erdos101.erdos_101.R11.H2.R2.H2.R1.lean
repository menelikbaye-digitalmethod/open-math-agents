import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R11.H2.R2.H2.R1 of step Erdos101.erdos_101.R11.H2.R2.H2
-- Credit: @joffewilliam

/-!
# Complex `(0, 1)`-Pencil Transverse Embedding and Minimum-Degree Core Peeling (`R11.H2.R2.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R11_H2_R2.H2` (subquadratic sparsity of `(0, 1)`-gauge-fixed,
five-free, `C_4`-free complex collinear-quadruple configurations with canonical cross-ratios in
`(0, 1/2]` and dense `(0, 1)`-pencil intersection) by proving unconditionally:

1. **Exact complex `C_4`-free star degree cap and global pair-packing (`complex_star_cap`,
   `complex_pair_packing`)**: `3 * deg_Q(z) ≤ |Z| - 1` for every `z ∈ Z`, and
   `12 * |Q| ≤ |Z| * (|Z| - 1)`.
2. **Exact `(0, 1)`-pencil transverse web bounds (`complex_zero_one_web_bounds`)**:
   for `Q0 = {F ∈ Q | 0 ∈ F}`, `Q1 = {F ∈ Q | 1 ∈ F}`, and the non-focal intersection web
   `W = {w ∈ Z \ {0, 1} | ∃ F1 ∈ Q0, ∃ F2 ∈ Q1, F1 ≠ F2 ∧ w ∈ F1 ∧ w ∈ F2}`, `C_4`-freeness
   gives an injective map `W → Q0 × Q1`, yielding `W.card ≤ Q0.card * Q1.card`,
   `W.card ≤ 3 * Q0.card`, `W.card ≤ 3 * Q1.card`, `3 * Q0.card ≤ Z.card - 1`,
   `3 * Q1.card ≤ Z.card - 1`, and `η ^ 2 * |Z| - 2 ≤ |W|`.

This splits `R11.H2.R2.H2` cleanly into:
- `H1`: iterative complete-quadruple minimum-degree core peeling extracting `(Z', Q')` with
  `(η / 2) * |Z|^2 ≤ |Q'|`, `6 * η * |Z|^2 ≤ |Z'|^2`, and `deg_{Q'}(z) ≥ (η / 2) * |Z|` on `Z'`;
- `H2`: sparsity of `(0, 1)`-gauge-fixed complex configurations equipped with BOTH the transverse
  `(0, 1)`-pencil web `(Q0, Q1, W)` and a strictly minimum-degree complete-quadruple core `(Z', Q')`.
-/

namespace OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R1

open Finset
open scoped BigOperators Classical

/-- Iterative complete-quadruple minimum-degree core peeling for `C_4`-free complex 4-uniform
families `(Z, Q)`: from `η * |Z|^2 ≤ |Q|`, extract `(Z', Q')` preserving `∀ F ∈ Q', F ⊆ Z'` with
`(η / 2) * |Z|^2 ≤ |Q'|`, `6 * η * |Z|^2 ≤ |Z'|^2`, and `deg_{Q'}(z) ≥ (η / 2) * |Z|` for all `z ∈ Z'`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 →
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)),
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) →
      (∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2) →
      η * (Z.card : ℝ) ^ 2 ≤ (Q.card : ℝ) →
      ∃ (Z' : Finset ℂ) (Q' : Finset (Finset ℂ)),
        Z' ⊆ Z ∧ Q' ⊆ Q ∧
        (∀ F ∈ Q', F ⊆ Z' ∧ F.card = 4) ∧
        (η / 2) * (Z.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) ∧
        (6 * η) * (Z.card : ℝ) ^ 2 ≤ (Z'.card : ℝ) ^ 2 ∧
        ∀ z ∈ Z', (η / 2) * (Z.card : ℝ) ≤ ((Q'.filter (fun F => z ∈ F)).card : ℝ)

/-- Sparsity of `(0, 1)`-gauge-fixed, five-free, `C_4`-free complex collinear-quadruple
configurations carrying a transverse `(0, 1)`-pencil web `(Q0, Q1, W)` and a minimum-degree
complete-quadruple core `(Z', Q')`. -/
def H2 : Prop :=
  let coll (F : Finset ℂ) := ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (Z Z' W : Finset ℂ) (Q Q' Q0 Q1 : Finset (Finset ℂ)),
      N ≤ Z.card → (0 : ℂ) ∈ Z → (1 : ℂ) ∈ Z →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 → ¬ coll F) →
      (∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧ coll F ∧
        ∃ w0 w1 w2 w3 : ℂ, F = {w0, w1, w2, w3} ∧
          w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
          let lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
          lam.im = 0 ∧ 0 < lam.re ∧ lam.re ≤ 1 / 2) →
      Q0 = Q.filter (fun F => (0 : ℂ) ∈ F) → Q1 = Q.filter (fun F => (1 : ℂ) ∈ F) →
      W ⊆ Z → (0 : ℂ) ∉ W → (1 : ℂ) ∉ W →
      η ^ 2 * (Z.card : ℝ) - 2 ≤ (W.card : ℝ) →
      W.card ≤ 3 * Q0.card → W.card ≤ 3 * Q1.card →
      3 * Q0.card ≤ Z.card - 1 → 3 * Q1.card ≤ Z.card - 1 →
      W.card ≤ Q0.card * Q1.card →
      (∀ w ∈ W, ∃ F1 ∈ Q0, ∃ F2 ∈ Q1, F1 ≠ F2 ∧ w ∈ F1 ∧ w ∈ F2) →
      Z' ⊆ Z → Q' ⊆ Q → (∀ F ∈ Q', F ⊆ Z' ∧ F.card = 4) →
      (6 * η) * (Z.card : ℝ) ^ 2 ≤ (Z'.card : ℝ) ^ 2 →
      (∀ z ∈ Z', (η / 2) * (Z.card : ℝ) ≤ ((Q'.filter (fun F => z ∈ F)).card : ℝ)) →
      (Q'.card : ℝ) < (η / 2) * (Z.card : ℝ) ^ 2

/-- Star degree cap `3 * deg_Q(z) ≤ |Z| - 1` for any `C_4`-free 4-uniform complex family. -/
theorem complex_star_cap {Z : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hQ4 : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4)
    (hc4 : ∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2)
    {z : ℂ} (hz : z ∈ Z) :
    3 * (Q.filter (fun F => z ∈ F)).card ≤ Z.card - 1 := by
  let Qz := Q.filter (fun F => z ∈ F)
  let fib : Finset ℂ → Finset ℂ := fun F => F.erase z
  have hdisj : (Qz : Set (Finset ℂ)).PairwiseDisjoint fib := by
    intro F1 hF1 F2 hF2 hne
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    obtain ⟨hwz, hwF1⟩ := Finset.mem_erase.mp hw1
    obtain ⟨_, hwF2⟩ := Finset.mem_erase.mp hw2
    obtain ⟨hF1Q, hzF1⟩ := Finset.mem_filter.mp hF1
    obtain ⟨hF2Q, hzF2⟩ := Finset.mem_filter.mp hF2
    have hsub : ({w, z} : Finset ℂ) ⊆ F1 ∩ F2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hwF1, hwF2⟩
      · exact Finset.mem_inter.mpr ⟨hzF1, hzF2⟩
    have h2 : 2 ≤ (F1 ∩ F2).card := by
      have hc2 : ({w, z} : Finset ℂ).card = 2 := Finset.card_pair hwz
      exact hc2 ▸ Finset.card_le_card hsub
    exact hne (hc4 F1 hF1Q F2 hF2Q h2)
  have hsub : Qz.biUnion fib ⊆ Z.erase z := by
    intro w hw
    obtain ⟨F, hF, hwF⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hwz, hwF'⟩ := Finset.mem_erase.mp hwF
    exact Finset.mem_erase.mpr ⟨hwz, (hQ4 F (Finset.mem_filter.mp hF).1).1 hwF'⟩
  have hcard3 : ∀ F ∈ Qz, (fib F).card = 3 := by
    intro F hF
    obtain ⟨hFQ, hzF⟩ := Finset.mem_filter.mp hF
    dsimp only [fib]
    rw [Finset.card_erase_of_mem hzF, (hQ4 F hFQ).2]
  calc
    3 * Qz.card = ∑ _F ∈ Qz, 3 := by simp [mul_comm]
    _ = ∑ F ∈ Qz, (fib F).card := Finset.sum_congr rfl fun F hF => (hcard3 F hF).symm
    _ = (Qz.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Z.erase z).card := Finset.card_le_card hsub
    _ = Z.card - 1 := Finset.card_erase_of_mem hz

/-- Global pair-packing conservation `12 * |Q| ≤ |Z| * (|Z| - 1)` for `C_4`-free 4-uniform families. -/
theorem complex_pair_packing {Z : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hQ4 : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4)
    (hc4 : ∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2) :
    12 * Q.card ≤ Z.card * (Z.card - 1) := by
  have hsum : ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card = 4 * Q.card := by
    calc
      ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card
          = ∑ F ∈ Q, (Z.filter (fun z => z ∈ F)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ F ∈ Q, F.card := Finset.sum_congr rfl fun F hF => by
            congr 1; ext z; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨(hQ4 F hF).1 h, h⟩⟩
      _ = ∑ _F ∈ Q, 4 := Finset.sum_congr rfl fun F hF => (hQ4 F hF).2
      _ = 4 * Q.card := by simp [mul_comm]
  calc
    12 * Q.card = 3 * (4 * Q.card) := by ring
    _ = 3 * ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card := by rw [hsum]
    _ = ∑ z ∈ Z, 3 * (Q.filter (fun F => z ∈ F)).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _z ∈ Z, (Z.card - 1) := Finset.sum_le_sum fun z hz => complex_star_cap hQ4 hc4 hz
    _ = Z.card * (Z.card - 1) := by simp

/-- Transverse `(0, 1)`-pencil web bounds: 3-to-1 fiber caps and injective grid cap `|W| ≤ |Q0| * |Q1|`. -/
theorem complex_zero_one_web_bounds {Z : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hQ4 : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4)
    (hc4 : ∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2) :
    let Q0 := Q.filter (fun F => (0 : ℂ) ∈ F)
    let Q1 := Q.filter (fun F => (1 : ℂ) ∈ F)
    let W := Z.filter (fun w => w ≠ 0 ∧ w ≠ 1 ∧
      ∃ F1 ∈ Q0, ∃ F2 ∈ Q1, F1 ≠ F2 ∧ w ∈ F1 ∧ w ∈ F2)
    W.card ≤ 3 * Q0.card ∧ W.card ≤ 3 * Q1.card ∧ W.card ≤ Q0.card * Q1.card := by
  intro Q0 Q1 W
  have hW0 : W.card ≤ 3 * Q0.card := by
    have hsub : W ⊆ Q0.biUnion (fun F => F.erase (0 : ℂ)) := by
      intro w hw
      obtain ⟨_, hw0, _, F1, hF1, _, _, _, hwF1, _⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_biUnion.mpr ⟨F1, hF1, Finset.mem_erase.mpr ⟨hw0, hwF1⟩⟩
    calc
      W.card ≤ (Q0.biUnion (fun F => F.erase (0 : ℂ))).card := Finset.card_le_card hsub
      _ ≤ ∑ F ∈ Q0, (F.erase (0 : ℂ)).card := Finset.card_biUnion_le
      _ = ∑ _F ∈ Q0, 3 := Finset.sum_congr rfl fun F hF => by
        obtain ⟨hFQ, h0F⟩ := Finset.mem_filter.mp hF
        rw [Finset.card_erase_of_mem h0F, (hQ4 F hFQ).2]
      _ = 3 * Q0.card := by simp [mul_comm]
  have hW1 : W.card ≤ 3 * Q1.card := by
    have hsub : W ⊆ Q1.biUnion (fun F => F.erase (1 : ℂ)) := by
      intro w hw
      obtain ⟨_, _, hw1, _, _, F2, hF2, _, _, hwF2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_biUnion.mpr ⟨F2, hF2, Finset.mem_erase.mpr ⟨hw1, hwF2⟩⟩
    calc
      W.card ≤ (Q1.biUnion (fun F => F.erase (1 : ℂ))).card := Finset.card_le_card hsub
      _ ≤ ∑ F ∈ Q1, (F.erase (1 : ℂ)).card := Finset.card_biUnion_le
      _ = ∑ _F ∈ Q1, 3 := Finset.sum_congr rfl fun F hF => by
        obtain ⟨hFQ, h1F⟩ := Finset.mem_filter.mp hF
        rw [Finset.card_erase_of_mem h1F, (hQ4 F hFQ).2]
      _ = 3 * Q1.card := by simp [mul_comm]
  have hWgrid : W.card ≤ Q0.card * Q1.card := by
    have hex : ∀ w ∈ W, ∃ pair : Finset ℂ × Finset ℂ, pair ∈ Q0 ×ˢ Q1 ∧
        pair.1 ≠ pair.2 ∧ w ∈ pair.1 ∧ w ∈ pair.2 := by
      intro w hw
      obtain ⟨_, _, _, F1, hF1, F2, hF2, hne, hw1, hw2⟩ := Finset.mem_filter.mp hw
      exact ⟨(F1, F2), Finset.mem_product.mpr ⟨hF1, hF2⟩, hne, hw1, hw2⟩
    let emb : ℂ → Finset ℂ × Finset ℂ := fun w => if h : w ∈ W then (hex w h).choose else (∅, ∅)
    have hemb_inj : Set.InjOn emb (W : Set ℂ) := by
      intro u hu0 v hv0 huv
      have hu : u ∈ W := Finset.mem_coe.mp hu0
      have hv : v ∈ W := Finset.mem_coe.mp hv0
      by_contra hne_uv
      have su := (hex u hu).choose_spec
      have sv := (hex v hv).choose_spec
      have hne_F : (emb u).1 ≠ (emb u).2 := by simp only [emb, dif_pos hu]; exact su.2.1
      have hF1Q : (emb u).1 ∈ Q := (Finset.mem_filter.mp (Finset.mem_product.mp
        (by simp only [emb, dif_pos hu]; exact su.1)).1).1
      have hF2Q : (emb u).2 ∈ Q := (Finset.mem_filter.mp (Finset.mem_product.mp
        (by simp only [emb, dif_pos hu]; exact su.1)).2).1
      have hu1 : u ∈ (emb u).1 := by simp only [emb, dif_pos hu]; exact su.2.2.1
      have hu2 : u ∈ (emb u).2 := by simp only [emb, dif_pos hu]; exact su.2.2.2
      have hv1 : v ∈ (emb u).1 := by rw [huv]; simp only [emb, dif_pos hv]; exact sv.2.2.1
      have hv2 : v ∈ (emb u).2 := by rw [huv]; simp only [emb, dif_pos hv]; exact sv.2.2.2
      have hsub : ({u, v} : Finset ℂ) ⊆ (emb u).1 ∩ (emb u).2 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hu1, hu2⟩
        · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
      have h2 : 2 ≤ ((emb u).1 ∩ (emb u).2).card := by
        have hc2 : ({u, v} : Finset ℂ).card = 2 := Finset.card_pair hne_uv
        exact hc2 ▸ Finset.card_le_card hsub
      exact hne_F (hc4 _ hF1Q _ hF2Q h2)
    rw [← Finset.card_image_of_injOn hemb_inj, ← Finset.card_product]
    refine Finset.card_le_card fun pair hpair => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hpair
    simp only [emb, dif_pos hw]
    exact (hex w hw).choose_spec.1
  exact ⟨hW0, hW1, hWgrid⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R2.H2 := by
  intro h1 h2 η hη hη12
  obtain ⟨N2, hN2⟩ := h2 η hη hη12
  refine ⟨N2, fun Z Q hN h0Z h1Z h5 hc4 hQprop hW01 => ?_⟩
  by_contra hge
  push Not at hge
  have hQ4 : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 := fun F hF => ⟨(hQprop F hF).1, (hQprop F hF).2.1⟩
  obtain ⟨Z', Q', hZ'Z, hQ'Q, hQ'4, hQ'ge, hZ'sq, hdeg'⟩ := h1 η hη hη12 Z Q hQ4 hc4 hge
  set Q0 := Q.filter (fun F => (0 : ℂ) ∈ F)
  set Q1 := Q.filter (fun F => (1 : ℂ) ∈ F)
  set W := Z.filter (fun w => w ≠ 0 ∧ w ≠ 1 ∧
    ∃ F1 ∈ Q0, ∃ F2 ∈ Q1, F1 ≠ F2 ∧ w ∈ F1 ∧ w ∈ F2)
  set W_all := Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
    F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2)
  have hWall_sub : W_all ⊆ W ∪ ({(0 : ℂ), (1 : ℂ)} : Finset ℂ) := by
    intro w hw
    obtain ⟨hwZ, F1, hF1, F2, hF2, hne, h0F1, hwF1, h1F2, hwF2⟩ := Finset.mem_filter.mp hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · by_cases hw1 : w = 1
      · simp [hw1]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwZ, hw0, hw1,
          F1, Finset.mem_filter.mpr ⟨hF1, h0F1⟩, F2, Finset.mem_filter.mpr ⟨hF2, h1F2⟩,
          hne, hwF1, hwF2⟩)
  have hW_ge : η ^ 2 * (Z.card : ℝ) - 2 ≤ (W.card : ℝ) := by
    have hnat : W_all.card ≤ W.card + 2 := by
      calc
        W_all.card ≤ (W ∪ ({(0 : ℂ), (1 : ℂ)} : Finset ℂ)).card := Finset.card_le_card hWall_sub
        _ ≤ W.card + ({(0 : ℂ), (1 : ℂ)} : Finset ℂ).card := Finset.card_union_le _ _
        _ ≤ W.card + 2 := Nat.add_le_add_left (by
            have : ({(0 : ℂ), (1 : ℂ)} : Finset ℂ).card = 2 := Finset.card_pair (by norm_num)
            omega) _
    have hR : (W_all.card : ℝ) ≤ (W.card : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  obtain ⟨hcap0, hcap1, hgrid⟩ := complex_zero_one_web_bounds hQ4 hc4
  have hstar0 := complex_star_cap hQ4 hc4 h0Z
  have hstar1 := complex_star_cap hQ4 hc4 h1Z
  have h0notW : (0 : ℂ) ∉ W := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have h1notW : (1 : ℂ) ∉ W := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
  have hWprop : ∀ w ∈ W, ∃ F1 ∈ Q0, ∃ F2 ∈ Q1, F1 ≠ F2 ∧ w ∈ F1 ∧ w ∈ F2 :=
    fun w hw => (Finset.mem_filter.mp hw).2.2.2
  have hlt := hN2 Z Z' W Q Q' Q0 Q1 hN h0Z h1Z h5 hc4 hQprop rfl rfl (Finset.filter_subset _ Z)
    h0notW h1notW hW_ge hcap0 hcap1 hstar0 hstar1 hgrid hWprop hZ'Z hQ'Q hQ'4 hZ'sq hdeg'
  linarith

end OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R1
