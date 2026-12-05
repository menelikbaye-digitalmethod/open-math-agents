import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R11.H2.R1.H3.R3 of step Erdos101.erdos_101.R11.H2.R1.H3
-- Credit: @joffewilliam

/-!
# Sharp 1/12 & 1/3 Density Closure and 4-Partite Complex Rainbow Product Bounds (`R11.H2.R1.H3.R2`)

Reduces `OMA.R_Erdos101_erdos_101_R11_H2_R1.H3` (complex collinear-quadruple sparsity with
pair-packing, hinge energy, and dyadic bucket `(W, D)`) by proving unconditionally:

1. **Sharp universal `1 / 12` closure on `η`**: `12 * |Q| ≤ |Z| * (|Z| - 1)` unconditionally
   closes every `1 / 12 ≤ η` with `N = 1`.
2. **Sharp universal `1 / 3` closure on `c`**: `c * |Z| ≤ D` and `3 * D ≤ |Z|` unconditionally
   close every `1 / 3 < c` with `N = 1`.
3. **4-partite rainbow pairwise product bounds and linear part floors (`complex_rainbow_prod_le`)**:
   using `OMA.R_Erdos101_erdos_101_R11.complex_quad_unique_of_two_pts`, for any 4-partition
   `Zp : Fin 4 → Finset ℂ` of `Z` and rainbow subfamily `Q' ⊆ Q` with `3 * |Q| ≤ 32 * |Q'|`,
   every pair `i ≠ j` obeys `|Q'| ≤ |Zp i| * |Zp j|`, forcing `(3 * η / 32) * |Z| ≤ |Zp i|`
   for every `i : Fin 4` whenever `η * |Z|^2 ≤ |Q|`.

For `0 < η < 1 / 12` and `0 < c ≤ 1 / 3`, this splits `R11.H2.R1.H3` cleanly into:
- `H1`: 4-partite rainbow extraction (`3 * |Q| ≤ 32 * |Q'|`) via first-moment averaging over
  4-colorings of `Z`;
- `H2`: subquadratic sparsity `(Q'.card : ℝ) < (3 / 32) * η * |Z|^2` for 4-partite rainbow
  five-free complex configurations carrying the dyadic bucket `(W, D)`, linear part floors,
  and all pairwise product caps `|Q'| ≤ |Zp i| * |Zp j|`.
-/

namespace OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R3

open Finset
open scoped BigOperators Classical

/-- 4-partite rainbow extraction for 4-uniform complex hypergraphs `(Z, Q)`:
there exists a 4-partition `Zp : Fin 4 → Finset ℂ` of `Z` and a rainbow subfamily `Q' ⊆ Q` with
`3 * |Q| ≤ 32 * |Q'|` where every `F ∈ Q'` intersects each `Zp i` in exactly one point. -/
def H1 : Prop :=
  ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)),
    (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) →
    ∃ (Zp : Fin 4 → Finset ℂ) (Q' : Finset (Finset ℂ)),
      (∀ i, Zp i ⊆ Z) ∧ Q' ⊆ Q ∧
      Finset.univ.biUnion Zp = Z ∧
      (∀ i j, i ≠ j → Disjoint (Zp i) (Zp j)) ∧
      3 * Q.card ≤ 32 * Q'.card ∧
      ∀ F ∈ Q', ∀ i : Fin 4, (F ∩ Zp i).card = 1

/-- Sparsity of 4-partite rainbow five-free complex collinear-quadruple configurations
(`0 < η < 1 / 12`, `0 < c ≤ 1 / 3`) carrying the dyadic bucket `(W, D)`, linear part floors,
and pairwise product caps `|Q'| ≤ |Zp i| * |Zp j|`. -/
def H2 : Prop :=
  let coll (F : Finset ℂ) := ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0
  ∀ η c : ℝ, 0 < η → η < 1 / 12 → 0 < c → c ≤ 1 / 3 → ∃ N : ℕ,
    ∀ (Zp : Fin 4 → Finset ℂ) (Q Q' : Finset (Finset ℂ)) (W : Finset ℂ) (D : ℕ),
      let Z := Finset.univ.biUnion Zp
      N ≤ Z.card →
      (∀ i j, i ≠ j → Disjoint (Zp i) (Zp j)) →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 → ¬ coll F) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧ coll F ∧
        ∀ z0 ∈ F, ∀ z1 ∈ F, ∀ z2 ∈ F, ∀ z3 ∈ F,
          z0 ≠ z1 → z0 ≠ z2 → z0 ≠ z3 → z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
          let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
          cr.im = 0 ∧ cr ≠ 0 ∧ cr ≠ 1) →
      Q' ⊆ Q → (∀ F ∈ Q', ∀ i : Fin 4, (F ∩ Zp i).card = 1) →
      (∀ i : Fin 4, (3 * η / 32) * (Z.card : ℝ) ≤ (Zp i).card) →
      (∀ i j : Fin 4, i ≠ j → Q'.card ≤ (Zp i).card * (Zp j).card) →
      W ⊆ Z → c * (Z.card : ℝ) ≤ (W.card : ℝ) →
      c * (Z.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ Z.card →
      (∀ z ∈ W, D ≤ (Q.filter (fun F => z ∈ F)).card ∧ (Q.filter (fun F => z ∈ F)).card < 2 * D) →
      (Q'.card : ℝ) < (3 / 32 : ℝ) * η * (Z.card : ℝ) ^ 2

/-- Disjoint-part product cap `|Q'| ≤ |X| * |Y|` for five-free complex collinear quadruples. -/
theorem complex_rainbow_prod_le {Z X Y : Finset ℂ} {Q' : Finset (Finset ℂ)}
    (hXY : Disjoint X Y)
    (h5 : ∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0))
    (hQ' : ∀ F ∈ Q', F ⊆ Z ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    (hX1 : ∀ F ∈ Q', (F ∩ X).card = 1)
    (hY1 : ∀ F ∈ Q', (F ∩ Y).card = 1) :
    Q'.card ≤ X.card * Y.card := by
  have hex : ∀ F ∈ Q', ∃ xy : ℂ × ℂ, xy ∈ X ×ˢ Y ∧ xy.1 ∈ F ∧ xy.2 ∈ F := by
    intro F hF
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hX1 F hF)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hY1 F hF)
    have hxm : x ∈ F ∩ X := by rw [hx]; simp
    have hym : y ∈ F ∩ Y := by rw [hy]; simp
    exact ⟨(x, y), Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hxm).2, (Finset.mem_inter.mp hym).2⟩,
      (Finset.mem_inter.mp hxm).1, (Finset.mem_inter.mp hym).1⟩
  let emb : Finset ℂ → ℂ × ℂ := fun F => if h : F ∈ Q' then (hex F h).choose else (0, 0)
  have hinj : Set.InjOn emb (Q' : Set (Finset ℂ)) := by
    intro F1 hF10 F2 hF20 hEq
    have hF1 : F1 ∈ Q' := Finset.mem_coe.mp hF10
    have hF2 : F2 ∈ Q' := Finset.mem_coe.mp hF20
    have s1 := (hex F1 hF1).choose_spec
    have s2 := (hex F2 hF2).choose_spec
    set xy := emb F1
    have hxy_mem : xy ∈ X ×ˢ Y := by simp only [xy, emb, dif_pos hF1]; exact s1.1
    obtain ⟨hxX, hyY⟩ := Finset.mem_product.mp hxy_mem
    have hne : xy.1 ≠ xy.2 := fun h => Finset.disjoint_left.mp hXY hxX (h ▸ hyY)
    have h1x : xy.1 ∈ F1 := by simp only [xy, emb, dif_pos hF1]; exact s1.2.1
    have h1y : xy.2 ∈ F1 := by simp only [xy, emb, dif_pos hF1]; exact s1.2.2
    have h2x : xy.1 ∈ F2 := by rw [hEq]; simp only [emb, dif_pos hF2]; exact s2.2.1
    have h2y : xy.2 ∈ F2 := by rw [hEq]; simp only [emb, dif_pos hF2]; exact s2.2.2
    exact OMA.R_Erdos101_erdos_101_R11.complex_quad_unique_of_two_pts h5
      (hQ' F1 hF1).1 (hQ' F1 hF1).2.1 (hQ' F1 hF1).2.2
      (hQ' F2 hF2).1 (hQ' F2 hF2).2.1 (hQ' F2 hF2).2.2 hne h1x h1y h2x h2y
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
  refine Finset.card_le_card fun xy hxy => ?_
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hxy
  simp only [emb, dif_pos hF]
  exact (hex F hF).choose_spec.1

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R1.H3 := by
  intro h1 h2 η c hη hc
  by_cases hbig_eta : 1 / 12 ≤ η
  · refine ⟨1, fun Z Q W D hN _ _ _ hpack _ _ _ _ _ _ _ => ?_⟩
    have hZpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((Z.card - 1 : ℕ) : ℝ) = (Z.card : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ Z.card by omega), Nat.cast_one]
    have hR : (12 : ℝ) * (Q.card : ℝ) ≤ (Z.card : ℝ) * ((Z.card : ℝ) - 1) := by
      have : ((12 * Q.card : ℕ) : ℝ) ≤ ((Z.card * (Z.card - 1) : ℕ) : ℝ) := by exact_mod_cast hpack
      push_cast [hsub] at this; linarith
    have hZsq : (0 : ℝ) < (Z.card : ℝ) ^ 2 := sq_pos_of_pos hZpos
    nlinarith
  · have hη12 : η < 1 / 12 := not_le.mp hbig_eta
    by_cases hbig_c : 1 / 3 < c
    · refine ⟨1, fun Z Q W D hN _ _ _ _ _ _ _ hDge hDle _ _ => ?_⟩
      have hZpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hDleR : (3 : ℝ) * (D : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hDle
      nlinarith
    · have hc3 : c ≤ 1 / 3 := not_lt.mp hbig_c
      obtain ⟨N2, hN2⟩ := h2 η c hη hη12 hc hc3
      refine ⟨max 1 N2, fun Z Q W D hN h5 hQprop _ _ _ hWZ hWcard hDge hDle _ hWdeg => ?_⟩
      by_contra hge
      push Not at hge
      obtain ⟨Zp, Q', hZpZ, hQ'Q, hunion, hdisj, h32, hrb⟩ :=
        h1 Z Q (fun F hF => ⟨(hQprop F hF).1, (hQprop F hF).2.1⟩)
      have hQ'col : ∀ F ∈ Q', F ⊆ Z ∧ F.card = 4 ∧
          ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0 :=
        fun F hF => ⟨(hQprop F (hQ'Q hF)).1, (hQprop F (hQ'Q hF)).2.1, (hQprop F (hQ'Q hF)).2.2.1⟩
      have hprod : ∀ i j : Fin 4, i ≠ j → Q'.card ≤ (Zp i).card * (Zp j).card := fun i j hij =>
        complex_rainbow_prod_le (hdisj i j hij) h5 hQ'col
          (fun F hF => hrb F hF i) (fun F hF => hrb F hF j)
      have h32R : (3 : ℝ) * (Q.card : ℝ) ≤ (32 : ℝ) * (Q'.card : ℝ) := by exact_mod_cast h32
      have hQ'ge : (3 / 32 : ℝ) * η * (Z.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by linarith
      have hZpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpart_ge : ∀ i : Fin 4, (3 * η / 32) * (Z.card : ℝ) ≤ ((Zp i).card : ℝ) := by
        intro i
        obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by
          fin_cases i
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        have hle : Q'.card ≤ (Zp i).card * Z.card :=
          (hprod i j hij).trans (Nat.mul_le_mul_left (Zp i).card (Finset.card_le_card (hZpZ j)))
        have hR : (Q'.card : ℝ) ≤ ((Zp i).card : ℝ) * (Z.card : ℝ) := by exact_mod_cast hle
        nlinarith
      have hlt := hN2 Zp Q Q' W D
        (by rw [hunion]; exact (le_max_right 1 N2).trans hN)
        hdisj
        (by rw [hunion]; exact h5)
        (by rw [hunion]; exact hQprop)
        hQ'Q hrb
        (fun i => by rw [hunion]; exact hpart_ge i)
        hprod
        (by rw [hunion]; exact hWZ)
        (by rw [hunion]; exact hWcard)
        (by rw [hunion]; exact hDge)
        (by rw [hunion]; exact hDle)
        hWdeg
      rw [hunion] at hlt
      linarith

end OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R3
