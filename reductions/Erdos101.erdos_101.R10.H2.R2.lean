import OMAReductions.R_Erdos101_erdos_101_R10
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Tactic

/-!
# Spherical Rainbow 4-Web Extraction, Pair-Packing, and Stereographic Cubic Exclusion for `Erdos101.R10.H2`

We reduce `OMA.R_Erdos101_erdos_101_R10.H2` (subquadratic sparsity of minimum-degree five-free
North-Pole circle systems `(U, C)` on the punctured unit sphere `S² \ {N}`) by proving three
unconditional spherical-geometric and algebraic theorems inside this reduction:

1. **Spherical disjoint-part product bound and Steiner pair-packing (`sphere_card_le_prod_parts`,
   `sphere_pair_packing`)**: Using `north_plane_unique_of_two_sphere_pts`, distinct canonical
   North-Pole planes in `C` determine pairwise-disjoint ordered point pairs in `U.offDiag`,
   giving `C.card ≤ X.card * Y.card` for disjoint incident parts `X, Y ⊆ U` and
   `12 * C.card ≤ U.card * (U.card - 1)`.
2. **Global North-Pole circle polynomial vanishing (`sphere_vanish_on_circle`)**: Via the rational
   stereographic chart `u ↦ (u 0 / (1 - u 2), u 1 / (1 - u 2))` on `S² \ {N}`, any polynomial
   `F ∈ ℝ[X, Y]` of total degree `≤ 3` vanishing on four `U`-points of a canonical North-Pole
   circle `n` vanishes at every point of `S² \ {N}` lying on that circle.
3. **Unconditional stereographic cubic exclusion (`sphere_four_circle_le_three_of_deg_le_three`)**:
   Using canonical normal orientation `0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1)` and a generic planar
   transversal through a non-zero point of `F`, any nonzero polynomial `F ∈ ℝ[X, Y]` of total
   degree `≤ 3` captures all four `U`-points in stereographic coordinates for at most `3`
   canonical North-Pole circles `n ∈ C`.

This splits `OMA.R_Erdos101_erdos_101_R10.H2` into:
- `H1`: four-partite rainbow minimum-degree North-Pole circle 4-web extraction on `S² \ {N}`; and
- `H2`: subquadratic sparsity for regularized 4-partite rainbow North-Pole circle 4-webs equipped
  with linear part sizes, pair-packing, and stereographic `deg F ≤ 3` exclusion.
-/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R2

open MvPolynomial
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R10 (north_plane_unique_of_two_sphere_pts)

/-- Four-partite rainbow minimum-degree North-Pole circle 4-web extraction on `S² \ {N}`: from
any dense four-regular system `(U, C)` (`η * |U|² ≤ |C|`), extract four pairwise-disjoint subsets
`U0, U1, U2, U3 ⊆ U` and `C' ⊆ C` with `ρ * |U|² ≤ |C'|` in which every circle of `C'` meets each
`Ui` in `1` point and every point in `U0 ∪ U1 ∪ U2 ∪ U3` lies on at least `ρ * |U|` circles of `C'`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ U C : Finset (Fin 3 → ℝ),
      (∀ n ∈ C, (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
      η * (U.card : ℝ) ^ 2 ≤ C.card →
      ∃ U0 U1 U2 U3 C' : Finset (Fin 3 → ℝ),
        U0 ⊆ U ∧ U1 ⊆ U ∧ U2 ⊆ U ∧ U3 ⊆ U ∧ C' ⊆ C ∧
        Disjoint U0 U1 ∧ Disjoint U0 U2 ∧ Disjoint U0 U3 ∧
        Disjoint U1 U2 ∧ Disjoint U1 U3 ∧ Disjoint U2 U3 ∧
        ρ * (U.card : ℝ) ^ 2 ≤ C'.card ∧
        (∀ n ∈ C',
          (U0.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
          (U1.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
          (U2.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
          (U3.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1) ∧
        ∀ u ∈ U0 ∪ U1 ∪ U2 ∪ U3,
          ρ * (U.card : ℝ) ≤
            (C'.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card

/-- Subquadratic sparsity for regularized 4-partite rainbow North-Pole circle 4-webs on `S² \ {N}`
equipped with linear part sizes, pair-packing, and stereographic `deg F ≤ 3` exclusion. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ U0 U1 U2 U3 C : Finset (Fin 3 → ℝ),
      let W := U0 ∪ U1 ∪ U2 ∪ U3
      N ≤ W.card →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      (∀ u ∈ W, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
        (W.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4) →
      12 * C.card ≤ W.card * (W.card - 1) →
      ρ * (W.card : ℝ) ≤ U0.card → ρ * (W.card : ℝ) ≤ U1.card →
      ρ * (W.card : ℝ) ≤ U2.card → ρ * (W.card : ℝ) ≤ U3.card →
      (∀ n ∈ C,
        (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
        (U0.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (U1.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (U2.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (U3.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1) →
      (∀ u ∈ W, ρ * (W.card : ℝ) ≤
        (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card) →
      (∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
        (C.filter (fun n => ∀ u ∈ W, n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 →
          MvPolynomial.eval ![u 0 / (1 - u 2), u 1 / (1 - u 2)] F = 0)).card ≤ 3) →
      (C.card : ℝ) < ρ * (W.card : ℝ) ^ 2

/-- Disjoint parts `X, Y ⊆ S² \ {N}` bound canonical North-Pole circles meeting both by `|X| * |Y|`. -/
lemma sphere_card_le_prod_parts {X Y C : Finset (Fin 3 → ℝ)}
    (hdisj : Disjoint X Y)
    (hXs : ∀ u ∈ X, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hYs : ∀ u ∈ Y, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hCcanon : ∀ n ∈ C, n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1)))
    (hXY : ∀ n ∈ C,
      (∃ a ∈ X, n 0 * a 0 + n 1 * a 1 + n 2 * (1 - a 2) = 0) ∧
      (∃ b ∈ Y, n 0 * b 0 + n 1 * b 1 + n 2 * (1 - b 2) = 0)) :
    C.card ≤ X.card * Y.card := by
  have hex : ∀ n ∈ C, ∃ ab : (Fin 3 → ℝ) × (Fin 3 → ℝ), ab.1 ∈ X ∧ ab.2 ∈ Y ∧
      n 0 * ab.1 0 + n 1 * ab.1 1 + n 2 * (1 - ab.1 2) = 0 ∧
      n 0 * ab.2 0 + n 1 * ab.2 1 + n 2 * (1 - ab.2 2) = 0 := by
    intro n hn
    obtain ⟨⟨a, ha, hna⟩, ⟨b, hb, hnb⟩⟩ := hXY n hn
    exact ⟨(a, b), ha, hb, hna, hnb⟩
  choose f hfX hfY hfa hfb using hex
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun n => if h : n ∈ C then f n h else (0, 0)
  have hle : C.card ≤ (X ×ˢ Y).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro n hn
      have hnm : n ∈ C := hn
      change g n ∈ X ×ˢ Y
      dsimp only [g]
      rw [dif_pos hnm]
      exact Finset.mem_product.mpr ⟨hfX n hnm, hfY n hnm⟩
    · intro n1 hn1 n2 hn2 heq
      have h1 : n1 ∈ C := hn1
      have h2 : n2 ∈ C := hn2
      have hfeq : f n1 h1 = f n2 h2 := by
        change g n1 = g n2 at heq
        dsimp only [g] at heq
        rwa [dif_pos h1, dif_pos h2] at heq
      have hne : (f n1 h1).1 ≠ (f n1 h1).2 := fun h =>
        Finset.disjoint_left.mp hdisj (hfX n1 h1) (h ▸ hfY n1 h1)
      have h2a : n2 0 * (f n1 h1).1 0 + n2 1 * (f n1 h1).1 1 + n2 2 * (1 - (f n1 h1).1 2) = 0 := by
        rw [hfeq]; exact hfa n2 h2
      have h2b : n2 0 * (f n1 h1).2 0 + n2 1 * (f n1 h1).2 1 + n2 2 * (1 - (f n1 h1).2 2) = 0 := by
        rw [hfeq]; exact hfb n2 h2
      exact north_plane_unique_of_two_sphere_pts
        (hXs _ (hfX n1 h1)) (hYs _ (hfY n1 h1)) hne
        (hCcanon n1 h1) (hCcanon n2 h2)
        (hfa n1 h1) (hfb n1 h1) h2a h2b
  simpa [Finset.card_product] using hle

/-- Exact Steiner pair-packing bound `12 * |C| ≤ |W| * (|W| - 1)` on `S² \ {N}`. -/
lemma sphere_pair_packing {W C : Finset (Fin 3 → ℝ)}
    (hWs : ∀ u ∈ W, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hC4 : ∀ n ∈ C,
      (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (W.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) :
    12 * C.card ≤ W.card * (W.card - 1) := by
  let pairsOf : (Fin 3 → ℝ) → Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    fun n => (W.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).offDiag
  have hdisj : (C : Set (Fin 3 → ℝ)).PairwiseDisjoint pairsOf := by
    intro n1 hn1 n2 hn2 hne
    refine Finset.disjoint_left.mpr fun ab hab1 hab2 => ?_
    obtain ⟨h1a, h1b, hab_ne⟩ := Finset.mem_offDiag.mp hab1
    obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp hab2
    exact hne (north_plane_unique_of_two_sphere_pts
      (hWs _ (Finset.mem_filter.mp h1a).1)
      (hWs _ (Finset.mem_filter.mp h1b).1) hab_ne
      (hC4 n1 hn1).1 (hC4 n2 hn2).1
      (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2
      (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2)
  have hcard12 : ∀ n ∈ C, (pairsOf n).card = 12 := by
    intro n hn
    dsimp [pairsOf]
    rw [Finset.offDiag_card, (hC4 n hn).2]
  have hsub : C.biUnion pairsOf ⊆ W.offDiag := by
    intro ab hab
    obtain ⟨n, _, habn⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp habn
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hne⟩
  calc
    12 * C.card = ∑ n ∈ C, (pairsOf n).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (C.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.offDiag.card := Finset.card_le_card hsub
    _ = W.card * W.card - W.card := W.offDiag_card
    _ = W.card * (W.card - 1) := (Nat.mul_sub_one W.card W.card).symm

lemma eval_line_poly2 (F : MvPolynomial (Fin 2) ℝ) (a v : Fin 2 → ℝ) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).eval t =
      MvPolynomial.eval (fun i => a i + t * v i) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih]
    ring

lemma natDegree_line_poly2_le (F : MvPolynomial (Fin 2) ℝ) (a v : Fin 2 → ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).natDegree ≤
      F.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u F).natDegree ≤ F.totalDegree
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (F.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree := (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ F.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma stereo_chart_inj {u v : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 2 < 1)
    (heq : (![u 0 / (1 - u 2), u 1 / (1 - u 2)] : Fin 2 → ℝ) =
           ![v 0 / (1 - v 2), v 1 / (1 - v 2)]) : u = v := by
  have h0 : u 0 / (1 - u 2) = v 0 / (1 - v 2) := congrFun heq 0
  have h1 : u 1 / (1 - u 2) = v 1 / (1 - v 2) := congrFun heq 1
  have hdu : 1 - u 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu.2)
  have hdv : 1 - v 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv.2)
  have hid_u : (u 0 / (1 - u 2)) ^ 2 + (u 1 / (1 - u 2)) ^ 2 + 1 = 2 / (1 - u 2) := by
    field_simp [hdu]
    linear_combination hu.1
  have hid_v : (v 0 / (1 - v 2)) ^ 2 + (v 1 / (1 - v 2)) ^ 2 + 1 = 2 / (1 - v 2) := by
    field_simp [hdv]
    linear_combination hv.1
  have hrec_eq : 2 / (1 - u 2) = 2 / (1 - v 2) := by rw [← hid_u, h0, h1, hid_v]
  have hu2_eq : u 2 = v 2 := by
    have hcross := (div_eq_div_iff hdu hdv).mp hrec_eq
    linarith
  have hu0_eq : u 0 = v 0 := by
    rw [hu2_eq] at h0
    exact (div_left_inj' hdv).mp h0
  have hu1_eq : u 1 = v 1 := by
    rw [hu2_eq] at h1
    exact (div_left_inj' hdv).mp h1
  ext i
  fin_cases i
  · exact hu0_eq
  · exact hu1_eq
  · exact hu2_eq

/-- A polynomial of total degree `≤ 3` vanishing in stereographic coordinates on four `W`-points
of a canonical North-Pole circle `n` vanishes on the entire planar line `n 0 * x 0 + n 1 * x 1 + n 2 = 0`. -/
lemma sphere_vanish_on_planar_line {W : Finset (Fin 3 → ℝ)}
    (hWs : ∀ u ∈ W, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    {n : Fin 3 → ℝ} (hn_norm : n 0 ^ 2 + n 1 ^ 2 = 1)
    (hn4 : (W.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4)
    {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 3)
    (hvan : ∀ u ∈ W, n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 →
      MvPolynomial.eval ![u 0 / (1 - u 2), u 1 / (1 - u 2)] F = 0) :
    ∀ x : Fin 2 → ℝ, n 0 * x 0 + n 1 * x 1 + n 2 = 0 → MvPolynomial.eval x F = 0 := by
  let a0 : Fin 2 → ℝ := ![-n 2 * n 0, -n 2 * n 1]
  let v : Fin 2 → ℝ := ![-n 1, n 0]
  let tOf : (Fin 2 → ℝ) → ℝ := fun x => n 0 * x 1 - n 1 * x 0
  have hparam : ∀ x : Fin 2 → ℝ, n 0 * x 0 + n 1 * x 1 + n 2 = 0 →
      x = fun i => a0 i + tOf x * v i := by
    intro x hx
    ext i
    fin_cases i
    · change x 0 = a0 0 + tOf x * v 0
      simp only [a0, v, tOf, Matrix.cons_val_zero]
      linear_combination -x 0 * hn_norm + n 0 * hx
    · change x 1 = a0 1 + tOf x * v 1
      simp only [a0, v, tOf, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination -x 1 * hn_norm + n 1 * hx
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (a0 i) + Polynomial.C (v i) * Polynomial.X) F
  have hg_zero : g = 0 := by
    by_contra hg0
    let S4 : Finset (Fin 3 → ℝ) := W.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    let f : (Fin 3 → ℝ) → ℝ := fun u => tOf ![u 0 / (1 - u 2), u 1 / (1 - u 2)]
    have hon_line : ∀ u ∈ S4,
        n 0 * (u 0 / (1 - u 2)) + n 1 * (u 1 / (1 - u 2)) + n 2 = 0 := by
      intro u hu
      obtain ⟨huW, hun⟩ := Finset.mem_filter.mp hu
      have hdu : 1 - u 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hWs u huW).2)
      field_simp [hdu]
      linarith
    have hfinj : Set.InjOn f (S4 : Set (Fin 3 → ℝ)) := by
      intro u1 hu1 u2 hu2 heq
      have h1 := hparam ![u1 0 / (1 - u1 2), u1 1 / (1 - u1 2)] (hon_line u1 hu1)
      have h2 := hparam ![u2 0 / (1 - u2 2), u2 1 / (1 - u2 2)] (hon_line u2 hu2)
      have hchart : (![u1 0 / (1 - u1 2), u1 1 / (1 - u1 2)] : Fin 2 → ℝ) =
          ![u2 0 / (1 - u2 2), u2 1 / (1 - u2 2)] := by
        rw [h1, h2]
        dsimp [f] at heq
        rw [heq]
      exact stereo_chart_inj (hWs u1 (Finset.mem_filter.mp hu1).1)
        (hWs u2 (Finset.mem_filter.mp hu2).1) hchart
    let R : Finset ℝ := S4.image f
    have hR_card : R.card = 4 := (Finset.card_image_of_injOn hfinj).trans hn4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨u, huS4, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨huW, hun⟩ := Finset.mem_filter.mp huS4
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly2]
      have hch := hparam ![u 0 / (1 - u 2), u 1 / (1 - u 2)] (hon_line u huS4)
      dsimp [f]
      rw [← hch]
      exact hvan u huW hun
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly2_le F a0 v).trans hd
    omega
  intro x hx
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hx, ← eval_line_poly2 F a0 v (tOf x)]
  exact hev

/-- Any nonzero polynomial `F ∈ ℝ[X, Y]` of total degree `≤ 3` vanishes in stereographic
coordinates on all four `W`-points for at most `3` canonical North-Pole circles `n ∈ C`. -/
lemma sphere_four_circle_le_three_of_deg_le_three {W C : Finset (Fin 3 → ℝ)}
    (hWs : ∀ u ∈ W, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hC4 : ∀ n ∈ C,
      (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (W.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4)
    {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) (hd : F.totalDegree ≤ 3) :
    (C.filter (fun n => ∀ u ∈ W, n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 →
      MvPolynomial.eval ![u 0 / (1 - u 2), u 1 / (1 - u 2)] F = 0)).card ≤ 3 := by
  let CF := C.filter (fun n => ∀ u ∈ W, n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 →
    MvPolynomial.eval ![u 0 / (1 - u 2), u 1 / (1 - u 2)] F = 0)
  have hp0_ex : ∃ p0 : Fin 2 → ℝ, MvPolynomial.eval p0 F ≠ 0 := by
    by_contra! hall
    apply hF
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall x
  obtain ⟨p0, hp0F⟩ := hp0_ex
  let r : (Fin 3 → ℝ) → ℝ := fun n => -(n 0 * p0 0 + n 1 * p0 1 + n 2)
  have hr_nz : ∀ n ∈ CF, r n ≠ 0 := by
    intro n hn hr0
    obtain ⟨hnC, hnvan⟩ := Finset.mem_filter.mp hn
    have hon : n 0 * p0 0 + n 1 * p0 1 + n 2 = 0 := by dsimp [r] at hr0; linarith
    exact hp0F (sphere_vanish_on_planar_line hWs (hC4 n hnC).1.1 (hC4 n hnC).2 hd hnvan p0 hon)
  let bad1 : Finset ℝ := CF.image (fun n => -n 0 / n 1)
  let bad2 : Finset ℝ := (CF ×ˢ CF).image (fun nn =>
    (r nn.2 * nn.1 0 - r nn.1 * nn.2 0) / (r nn.1 * nn.2 1 - r nn.2 * nn.1 1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ n ∈ CF, n 0 + s * n 1 ≠ 0 := by
    intro n hn h0
    obtain ⟨hnC, _⟩ := Finset.mem_filter.mp hn
    by_cases hn1_0 : n 1 = 0
    · rw [hn1_0, mul_zero, add_zero] at h0
      have hnorm := (hC4 n hnC).1.1
      rw [h0, hn1_0] at hnorm
      norm_num at hnorm
    · apply hs1
      refine Finset.mem_image.mpr ⟨n, hn, ?_⟩
      field_simp [hn1_0]
      linarith
  let v : Fin 2 → ℝ := ![1, s]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) F
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly2] at hev
    have hp0_eq : (fun i : Fin 2 => p0 i + 0 * v i) = p0 := by ext i; ring
    rw [hp0_eq] at hev
    exact hp0F hev
  let tval : (Fin 3 → ℝ) → ℝ := fun n => r n / (n 0 + s * n 1)
  have ht_inj : Set.InjOn tval (CF : Set (Fin 3 → ℝ)) := by
    intro n1 hn1 n2 hn2 hxy
    have hd1 : n1 0 + s * n1 1 ≠ 0 := hden_nz n1 hn1
    have hd2 : n2 0 + s * n2 1 ≠ 0 := hden_nz n2 hn2
    have hcross : r n1 * (n2 0 + s * n2 1) = r n2 * (n1 0 + s * n1 1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r n1 * n2 1 - r n2 * n1 1 = 0
    · have hnum : r n2 * n1 0 - r n1 * n2 0 = 0 := by
        linear_combination -hcross + s * hcoef
      obtain ⟨hn1C, _⟩ := Finset.mem_filter.mp hn1
      obtain ⟨hn2C, _⟩ := Finset.mem_filter.mp hn2
      have hnorm1 := (hC4 n1 hn1C).1.1
      have hnorm2 := (hC4 n2 hn2C).1.1
      have hr1_nz : r n1 ≠ 0 := hr_nz n1 hn1
      have hrsq : (r n1 - r n2) * (r n1 + r n2) = 0 := by
        linear_combination -(r n1) ^ 2 * hnorm2 + (r n2) ^ 2 * hnorm1 -
          (r n2 * n1 0 + r n1 * n2 0) * hnum + (r n1 * n2 1 + r n2 * n1 1) * hcoef
      rcases mul_eq_zero.mp hrsq with hsub0 | hadd0
      · have hr_eq : r n2 - r n1 = 0 := by linarith
        have he0 : n1 0 = n2 0 := by
          have : r n1 * (n1 0 - n2 0) = 0 := by linear_combination hnum - n1 0 * hr_eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr1_nz)
        have he1 : n1 1 = n2 1 := by
          have : r n1 * (n2 1 - n1 1) = 0 := by linear_combination hcoef + n1 1 * hr_eq
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr1_nz)).symm
        have he2 : n1 2 = n2 2 := by
          dsimp [r] at hr_eq
          rw [he0, he1] at hr_eq
          linarith
        ext i; fin_cases i
        · exact he0
        · exact he1
        · exact he2
      · exfalso
        have hr_neg : r n2 + r n1 = 0 := by linarith
        have hn0_neg : n2 0 = -n1 0 := by
          have : r n1 * (n2 0 + n1 0) = 0 := by linear_combination -hnum + n1 0 * hr_neg
          linarith [(mul_eq_zero.mp this).resolve_left hr1_nz]
        have hn1_neg : n2 1 = -n1 1 := by
          have : r n1 * (n2 1 + n1 1) = 0 := by linear_combination hcoef + n1 1 * hr_neg
          linarith [(mul_eq_zero.mp this).resolve_left hr1_nz]
        rcases (hC4 n1 hn1C).1.2 with h1p | ⟨h1z, h1p⟩
        · rcases (hC4 n2 hn2C).1.2 with h2p | ⟨h2z, _⟩ <;> linarith
        · rcases (hC4 n2 hn2C).1.2 with h2p | ⟨_, h2p⟩ <;> linarith
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(n1, n2), Finset.mem_product.mpr ⟨hn1, hn2⟩, ?_⟩
      field_simp [hcoef]
      linear_combination -hcross
  let R : Finset ℝ := CF.image tval
  have hR_card : R.card = CF.card := Finset.card_image_of_injOn ht_inj
  have hR_sub : R.val ⊆ h.roots := by
    intro t ht
    obtain ⟨n, hnCF, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hnC, hnvan⟩ := Finset.mem_filter.mp hnCF
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly2]
    have hon : n 0 * (p0 0 + tval n * v 0) + n 1 * (p0 1 + tval n * v 1) + n 2 = 0 := by
      have hden := hden_nz n hnCF
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, tval, r]
      have hmul : -(n 0 * p0 0 + n 1 * p0 1 + n 2) / (n 0 + s * n 1) * (n 0 + s * n 1) =
          -(n 0 * p0 0 + n 1 * p0 1 + n 2) := div_mul_cancel₀ _ hden
      linear_combination hmul
    exact sphere_vanish_on_planar_line hWs (hC4 n hnC).1.1 (hC4 n hnC).2 hd hnvan _ hon
  have hle : R.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly2_le F p0 v).trans hd
  change CF.card ≤ 3
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10.H2 := by
  intro h1 h2 η hη
  obtain ⟨ρ, hρ, hreg⟩ := h1 η hη
  obtain ⟨N1, hsparse⟩ := h2 ρ hρ
  obtain ⟨K, hK⟩ := exists_nat_gt ((N1 : ℝ) / ρ)
  refine ⟨max K 1, ?_⟩
  intro U C hUcard hUsphere hU5 hC4 _hdeg
  by_contra! hCdense
  have hK_le : K ≤ U.card := (le_max_left K 1).trans hUcard
  have h1_le : 1 ≤ U.card := (le_max_right K 1).trans hUcard
  obtain ⟨U0, U1, U2, U3, C', h0U, h1U, h2U, h3U, hC'C,
    hd01, hd02, hd03, hd12, hd13, hd23, hC'dense, hC'rb, hC'deg⟩ :=
    hreg U C (fun n hn => (hC4 n hn).2) hCdense
  let W : Finset (Fin 3 → ℝ) := U0 ∪ U1 ∪ U2 ∪ U3
  have hW_sub : W ⊆ U := by
    intro u hu
    simp only [W, Finset.mem_union] at hu
    rcases hu with ((h | h) | h) | h
    · exact h0U h
    · exact h1U h
    · exact h2U h
    · exact h3U h
  have hW_le_U : (W.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hW_sub
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
  have hpart_ex : ∀ (X : Finset (Fin 3 → ℝ)) (n : Fin 3 → ℝ),
      (X.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 →
      ∃ u ∈ X, n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 := by
    intro X n hc1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
    have hum : u ∈ X.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) := by
      rw [hu]; exact Finset.mem_singleton_self u
    exact ⟨u, (Finset.mem_filter.mp hum).1, (Finset.mem_filter.mp hum).2⟩
  have hpart_lb : ∀ {X Y : Finset (Fin 3 → ℝ)}, Disjoint X Y → X ⊆ U → Y ⊆ U →
      (∀ n ∈ C',
        (X.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (Y.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1) →
      ρ * (U.card : ℝ) ≤ X.card := by
    intro X Y hXY hXU hYU hXYn
    have hprod : C'.card ≤ X.card * Y.card :=
      sphere_card_le_prod_parts hXY
        (fun u hu => hUsphere u (hXU hu))
        (fun u hu => hUsphere u (hYU hu))
        (fun n hn => (hC4 n (hC'C hn)).1)
        (fun n hn => ⟨hpart_ex X n (hXYn n hn).1, hpart_ex Y n (hXYn n hn).2⟩)
    have hprod2 : C'.card ≤ X.card * U.card :=
      hprod.trans (Nat.mul_le_mul_left X.card (Finset.card_le_card hYU))
    have hreal : (C'.card : ℝ) ≤ (X.card : ℝ) * (U.card : ℝ) := by exact_mod_cast hprod2
    have hmul : (ρ * (U.card : ℝ)) * (U.card : ℝ) ≤ (X.card : ℝ) * (U.card : ℝ) := by
      have hsq : (ρ * (U.card : ℝ)) * (U.card : ℝ) = ρ * (U.card : ℝ) ^ 2 := by ring
      rw [hsq]
      exact hC'dense.trans hreal
    exact le_of_mul_le_mul_right hmul hUpos
  have hU0_lb : ρ * (U.card : ℝ) ≤ U0.card :=
    hpart_lb hd01 h0U h1U fun n hn => ⟨(hC'rb n hn).1, (hC'rb n hn).2.1⟩
  have hU1_lb : ρ * (U.card : ℝ) ≤ U1.card :=
    hpart_lb hd01.symm h1U h0U fun n hn => ⟨(hC'rb n hn).2.1, (hC'rb n hn).1⟩
  have hU2_lb : ρ * (U.card : ℝ) ≤ U2.card :=
    hpart_lb hd02.symm h2U h0U fun n hn => ⟨(hC'rb n hn).2.2.1, (hC'rb n hn).1⟩
  have hU3_lb : ρ * (U.card : ℝ) ≤ U3.card :=
    hpart_lb hd03.symm h3U h0U fun n hn => ⟨(hC'rb n hn).2.2.2, (hC'rb n hn).1⟩
  have hW_lb : ρ * (U.card : ℝ) ≤ W.card := by
    have h0W : U0 ⊆ W := by intro u hu; simp [W, hu]
    exact hU0_lb.trans (by exact_mod_cast Finset.card_le_card h0W)
  have hN1_le_W : N1 ≤ W.card := by
    have hlt : (N1 : ℝ) < (K : ℝ) * ρ := (div_lt_iff₀ hρ).mp hK
    have hKU : (K : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hK_le
    have hNW : (N1 : ℝ) ≤ (W.card : ℝ) :=
      le_trans hlt.le (le_trans (mul_le_mul_of_nonneg_right hKU hρ.le) (by rw [mul_comm]; exact hW_lb))
    exact_mod_cast hNW
  have hWsphere : ∀ u ∈ W, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1 :=
    fun u hu => hUsphere u (hW_sub hu)
  have hW5 : ∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
      (W.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4 :=
    fun n hn => (Finset.card_le_card (Finset.filter_subset_filter _ hW_sub)).trans (hU5 n hn)
  have hC'_four_W : ∀ n ∈ C',
      (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (W.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4 := by
    intro n hn
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hC'rb n hn
    refine ⟨(hC4 n (hC'C hn)).1, ?_⟩
    have hpart_flt : W.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) =
        U0.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) ∪
        U1.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) ∪
        U2.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) ∪
        U3.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) := by
      ext u
      simp only [W, Finset.mem_filter, Finset.mem_union]
      tauto
    rw [hpart_flt]
    have hd_flt : ∀ {X Y : Finset (Fin 3 → ℝ)}, Disjoint X Y →
        Disjoint (X.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0))
          (Y.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)) := fun hXY =>
      hXY.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hu1 : Disjoint (U0.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) ∪
        U1.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0))
        (U2.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)) :=
      Finset.disjoint_union_left.mpr ⟨hd_flt hd02, hd_flt hd12⟩
    have hu2 : Disjoint (U0.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) ∪
        U1.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) ∪
        U2.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0))
        (U3.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_flt hd03, hd_flt hd13⟩, hd_flt hd23⟩
    rw [Finset.card_union_of_disjoint hu2, Finset.card_union_of_disjoint hu1,
      Finset.card_union_of_disjoint (hd_flt hd01), hc0, hc1, hc2, hc3]
  have hpack_W : 12 * C'.card ≤ W.card * (W.card - 1) := sphere_pair_packing hWsphere hC'_four_W
  have hU0_W : ρ * (W.card : ℝ) ≤ U0.card := (mul_le_mul_of_nonneg_left hW_le_U hρ.le).trans hU0_lb
  have hU1_W : ρ * (W.card : ℝ) ≤ U1.card := (mul_le_mul_of_nonneg_left hW_le_U hρ.le).trans hU1_lb
  have hU2_W : ρ * (W.card : ℝ) ≤ U2.card := (mul_le_mul_of_nonneg_left hW_le_U hρ.le).trans hU2_lb
  have hU3_W : ρ * (W.card : ℝ) ≤ U3.card := (mul_le_mul_of_nonneg_left hW_le_U hρ.le).trans hU3_lb
  have hC'_rb_canon : ∀ n ∈ C',
      (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (U0.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
      (U1.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
      (U2.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
      (U3.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 :=
    fun n hn => ⟨(hC4 n (hC'C hn)).1, hC'rb n hn⟩
  have hdeg_W : ∀ u ∈ W, ρ * (W.card : ℝ) ≤
      (C'.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card :=
    fun u hu => (mul_le_mul_of_nonneg_left hW_le_U hρ.le).trans (hC'deg u hu)
  have hcubic_W : ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
      (C'.filter (fun n => ∀ u ∈ W, n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 →
        MvPolynomial.eval ![u 0 / (1 - u 2), u 1 / (1 - u 2)] F = 0)).card ≤ 3 :=
    fun F hF0 hFdeg => sphere_four_circle_le_three_of_deg_le_three hWsphere hC'_four_W hF0 hFdeg
  have hlt := hsparse U0 U1 U2 U3 C' hN1_le_W
    hd01 hd02 hd03 hd12 hd13 hd23 hWsphere hW5 hpack_W
    hU0_W hU1_W hU2_W hU3_W hC'_rb_canon hdeg_W hcubic_W
  have hWsq_le : ρ * (W.card : ℝ) ^ 2 ≤ ρ * (U.card : ℝ) ^ 2 := by gcongr
  linarith

end OMA.R_Erdos101_erdos_101_R10_H2_R2
