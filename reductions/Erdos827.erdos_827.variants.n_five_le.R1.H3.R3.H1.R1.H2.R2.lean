import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2
-- Reused code: counting, parallelogram, and fan four-cycle infrastructure from @bnb9001
-- (n_five_le.R1.H3.R3, n_five_le.R1.H3.R3.H1.R1, and n_five_le.R1.H3.R3.H2.R1.H2.R1), which
-- itself builds on @ivillar (#4882), @Genbox (#1550), Marcus Buffett (#4926), and @lettucrisp (#25886).

/-! # Erdős 827, two dense radii: rectangular hyperbolas, link-graph pair bounds, and fan dichotomy

We prove three unconditional constraints on any 37-point set `X ⊂ ℝ²` in general position without a
rainbow five-set (five points whose ten triples have pairwise distinct circumradii):

1. **Rectangular hyperbola cap (`≤ 32` points).** Every rectangular hyperbola (or perpendicular line
   pair) containing at least 33 points of `X` directly yields a rainbow five-set. Indeed, any
   non-degenerate rectangular hyperbola is similar to `xy = 1` (preserving equal circumradii), and
   on a single monotone arc `t > 1` with `u_i = t_i²`, `4 R² = (u₁u₂u₃ + u₁⁻¹u₂⁻¹u₃⁻¹) + Σ(u_i + u_i⁻¹) + 2`
   is strictly increasing in each `u_i`. Among any 9 points on one arc (forced by `33 = 4·8 + 1`
   across the four monotone arcs), picking the four smallest `u_0 < u_1 < u_2 < u_3` leaves only one
   incomparable triple pair `({0,3,4},{1,2,3})` that can match for at most one choice of the fifth
   point, and at most three further single-root exclusions among the remaining 5 points.

2. **Fan four-cycles and hyperbola incidences (`P ≤ M`, `I ≤ 28 P`).** Every fan four-cycle `Q` at
   an apex `a` is a parallelogram (`b₁ + b₃ = b₂ + b₄`), so point reflection pairs its faces with
   equal circumradii (`P ≤ M`), and all apexes of `Q` together with `Q` itself lie on a single
   rectangular hyperbola centred at `(b₁ + b₂ + b₃ + b₄)/4`. By (1), each fan four-cycle has at
   most `32 - 4 = 28` apexes, giving `I ≤ 28 P`.

3. **Pair-deficit and total-pair bounds (`Def ≤ 12700`, `112 S ≥ 32427540 + 2252 Def`).** In each
   vertex link graph of max degree 2 with `m` edges and `k` edge-adjacent pairs, `m ≤ 18` and
   `k ≥ 2m - 36` give `m(m - 1) ≤ 17 m + 8 k` and `m(m - 1) ≤ 17 m + 7 k + (k + 2(k - m))`, which
   combine with the fan-four-cycle vertex bound (`2 Ea + 3 Aa ≤ Sa + 1260 + 2 tria + 4 Ia`), the
   naive shadow bound (`33 D + E ≥ 435897`), and the exact shadow budget (`25 D + E ≥ 389277`) to
   force `Def ≤ 12700` (equivalently at least 4972 unordered equal-radius edge-adjacent triangle
   pairs) and `112 S ≥ 32427540 + 2252 Def`.

Splitting on the fan four-cycle count `P` at `153 = C(18, 2)` (the maximum number of parallelograms
sharing one centre) gives two complementary hypotheses:
* `H1`: `P ≤ 153`, where the bounds sharpen further to `Def ≤ 12676` and `S ≥ 292212 + 19 Def`.
* `H2`: `P ≥ 154`, where `Def ≤ 12700` and `112 S ≥ 32427540 + 2252 Def` hold alongside at least
  154 fan four-cycle parallelograms. -/

namespace OMA.DenseTwoRed
open Finset EuclideanGeometry Erdos827 OMA.DenseMany
open scoped Classical

/- Section 1: Rectangular hyperbolas with ≥ 33 points contain a rainbow 5-set -/

/-- Any two strictly increasing triples in `Fin 5` are either coordinatewise comparable or one of
the 5 incomparable pairs (up to swap). -/
lemma fin5_triples_dichotomy :
    ∀ i1 j1 k1 i2 j2 k2 : Fin 5,
      i1 < j1 → j1 < k1 → i2 < j2 → j2 < k2 →
      (i1 ≤ i2 ∧ j1 ≤ j2 ∧ k1 ≤ k2) ∨ (i2 ≤ i1 ∧ j2 ≤ j1 ∧ k2 ≤ k1) ∨
      ((i1, j1, k1) = (0, 1, 4) ∧ (i2, j2, k2) = (0, 2, 3)) ∨
      ((i2, j2, k2) = (0, 1, 4) ∧ (i1, j1, k1) = (0, 2, 3)) ∨
      ((i1, j1, k1) = (0, 1, 4) ∧ (i2, j2, k2) = (1, 2, 3)) ∨
      ((i2, j2, k2) = (0, 1, 4) ∧ (i1, j1, k1) = (1, 2, 3)) ∨
      ((i1, j1, k1) = (0, 2, 4) ∧ (i2, j2, k2) = (1, 2, 3)) ∨
      ((i2, j2, k2) = (0, 2, 4) ∧ (i1, j1, k1) = (1, 2, 3)) ∨
      ((i1, j1, k1) = (0, 3, 4) ∧ (i2, j2, k2) = (1, 2, 3)) ∨
      ((i2, j2, k2) = (0, 3, 4) ∧ (i1, j1, k1) = (1, 2, 3)) ∨
      ((i1, j1, k1) = (0, 3, 4) ∧ (i2, j2, k2) = (1, 2, 4)) ∨
      ((i2, j2, k2) = (0, 3, 4) ∧ (i1, j1, k1) = (1, 2, 4)) := by
  intro i1 j1 k1 i2 j2 k2 h1 h2 h3 h4
  have hi1 := i1.isLt; have hj1 := j1.isLt; have hk1 := k1.isLt
  have hi2 := i2.isLt; have hj2 := j2.isLt; have hk2 := k2.isLt
  by_cases hle1 : i1 ≤ i2 ∧ j1 ≤ j2 ∧ k1 ≤ k2
  · exact Or.inl hle1
  by_cases hle2 : i2 ≤ i1 ∧ j2 ≤ j1 ∧ k2 ≤ k1
  · exact Or.inr (Or.inl hle2)
  by_cases c1 : i1 ≤ i2
  · by_cases c2 : j1 ≤ j2
    · have h : (i1.val = 0 ∧ j1.val = 1 ∧ k1.val = 4 ∧ i2.val = 0 ∧ j2.val = 2 ∧ k2.val = 3) ∨
               (i1.val = 0 ∧ j1.val = 1 ∧ k1.val = 4 ∧ i2.val = 1 ∧ j2.val = 2 ∧ k2.val = 3) ∨
               (i1.val = 0 ∧ j1.val = 2 ∧ k1.val = 4 ∧ i2.val = 1 ∧ j2.val = 2 ∧ k2.val = 3) := by
        simp only [Fin.le_def, Fin.lt_def] at *; omega
      rcases h with ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩))))))
    · have h : (i1.val = 0 ∧ j1.val = 3 ∧ k1.val = 4 ∧ i2.val = 1 ∧ j2.val = 2 ∧ k2.val = 3) ∨
               (i1.val = 0 ∧ j1.val = 3 ∧ k1.val = 4 ∧ i2.val = 1 ∧ j2.val = 2 ∧ k2.val = 4) ∨
               (i2.val = 0 ∧ j2.val = 1 ∧ k2.val = 4 ∧ i1.val = 0 ∧ j1.val = 2 ∧ k1.val = 3) := by
        simp only [Fin.le_def, Fin.lt_def] at *; omega
      rcases h with ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩)))
  · by_cases c2 : j2 ≤ j1
    · have h : (i2.val = 0 ∧ j2.val = 1 ∧ k2.val = 4 ∧ i1.val = 0 ∧ j1.val = 2 ∧ k1.val = 3) ∨
               (i2.val = 0 ∧ j2.val = 1 ∧ k2.val = 4 ∧ i1.val = 1 ∧ j1.val = 2 ∧ k1.val = 3) ∨
               (i2.val = 0 ∧ j2.val = 2 ∧ k2.val = 4 ∧ i1.val = 1 ∧ j1.val = 2 ∧ k1.val = 3) := by
        simp only [Fin.le_def, Fin.lt_def] at *; omega
      rcases h with ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩)))))))
    · have h : (i2.val = 0 ∧ j2.val = 3 ∧ k2.val = 4 ∧ i1.val = 1 ∧ j1.val = 2 ∧ k1.val = 3) ∨
               (i2.val = 0 ∧ j2.val = 3 ∧ k2.val = 4 ∧ i1.val = 1 ∧ j1.val = 2 ∧ k1.val = 4) := by
        simp only [Fin.le_def, Fin.lt_def] at *; omega
      rcases h with ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by ext <;> simp [a,b,c], by ext <;> simp [d,e,f]⟩))))))))))

open scoped Classical

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma F_eq_sum {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (u * v + 1) * (v * w + 1) * (w * u + 1) / (u * v * w) =
    u * v * w + (u * v * w)⁻¹ + (u + u⁻¹) + (v + v⁻¹) + (w + w⁻¹) := by
  field_simp
  ring

lemma add_inv_strictMono {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    x + x⁻¹ < y + y⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy1 : 1 < x * y := by nlinarith
  have hdiff : (y + y⁻¹) - (x + x⁻¹) = (y - x) * (x * y - 1) / (x * y) := by
    field_simp
    ring
  have hpos : 0 < (y - x) * (x * y - 1) / (x * y) := by positivity
  linarith

lemma F_strictMono_right (u v : ℝ) {x y : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hx : 1 ≤ x) (hxy : x < y) :
    (u * v + 1) * (v * x + 1) * (x * u + 1) / (u * v * x) <
    (u * v + 1) * (v * y + 1) * (y * u + 1) / (u * v * y) := by
  have hu0 : u ≠ 0 := by linarith
  have hv0 : v ≠ 0 := by linarith
  have hx0 : x ≠ 0 := by linarith
  have hy0 : y ≠ 0 := by linarith
  rw [F_eq_sum hu0 hv0 hx0, F_eq_sum hu0 hv0 hy0]
  have huv : 1 ≤ u * v := by nlinarith
  have h1 : 1 ≤ u * v * x := by nlinarith
  have h2 : u * v * x < u * v * y := by nlinarith
  have hm1 := add_inv_strictMono h1 h2
  have hm2 := add_inv_strictMono hx hxy
  linarith

lemma F_strictMono_three {a1 a2 a3 b1 b2 b3 : ℝ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (hstrict : a1 < b1 ∨ a2 < b2 ∨ a3 < b3) :
    (a1 * a2 + 1) * (a2 * a3 + 1) * (a3 * a1 + 1) / (a1 * a2 * a3) <
    (b1 * b2 + 1) * (b2 * b3 + 1) * (b3 * b1 + 1) / (b1 * b2 * b3) := by
  have hb1 : 1 ≤ b1 := le_trans ha1 h1
  have hb2 : 1 ≤ b2 := le_trans ha2 h2
  have hb3 : 1 ≤ b3 := le_trans ha3 h3
  have ha10 : a1 ≠ 0 := by linarith
  have ha20 : a2 ≠ 0 := by linarith
  have ha30 : a3 ≠ 0 := by linarith
  have hb10 : b1 ≠ 0 := by linarith
  have hb20 : b2 ≠ 0 := by linarith
  have hb30 : b3 ≠ 0 := by linarith
  rw [F_eq_sum ha10 ha20 ha30, F_eq_sum hb10 hb20 hb30]
  have hle_ai (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) : x + x⁻¹ ≤ y + y⁻¹ := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (add_inv_strictMono hx hlt)
  have ha12 : 1 ≤ a1 * a2 := by nlinarith
  have hb12 : 1 ≤ b1 * b2 := by nlinarith
  have hp1 : 1 ≤ a1 * a2 * a3 := by nlinarith
  have hprod : a1 * a2 * a3 < b1 * b2 * b3 := by
    rcases hstrict with hs | hs | hs
    · have hab : a1 * a2 < b1 * b2 := by nlinarith
      have h_1 : a1 * a2 * a3 < b1 * b2 * a3 := mul_lt_mul_of_pos_right hab (by linarith)
      have h_2 : b1 * b2 * a3 ≤ b1 * b2 * b3 := mul_le_mul_of_nonneg_left h3 (by linarith)
      linarith
    · have hab : a1 * a2 < b1 * b2 := by nlinarith
      have h_1 : a1 * a2 * a3 < b1 * b2 * a3 := mul_lt_mul_of_pos_right hab (by linarith)
      have h_2 : b1 * b2 * a3 ≤ b1 * b2 * b3 := mul_le_mul_of_nonneg_left h3 (by linarith)
      linarith
    · have hab : a1 * a2 ≤ b1 * b2 := by nlinarith
      have h_1 : a1 * a2 * a3 ≤ b1 * b2 * a3 := mul_le_mul_of_nonneg_right hab (by linarith)
      have h_2 : b1 * b2 * a3 < b1 * b2 * b3 := mul_lt_mul_of_pos_left hs (by linarith)
      linarith
  have hm0 := add_inv_strictMono hp1 hprod
  have hm1 := hle_ai a1 b1 ha1 h1
  have hm2 := hle_ai a2 b2 ha2 h2
  have hm3 := hle_ai a3 b3 ha3 h3
  linarith

lemma E4_E5_at_most_one {u1 u2 u3 u4 : ℝ}
    (h0 : 1 ≤ u1) (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4) :
    ∀ x y : ℝ, u4 < x → u4 < y →
      ((u1 * u4 + 1) * (u4 * x + 1) * (x * u1 + 1) / (u1 * u4 * x) =
       (u2 * u3 + 1) * (u3 * u4 + 1) * (u4 * u2 + 1) / (u2 * u3 * u4) ∨
       (u1 * u4 + 1) * (u4 * x + 1) * (x * u1 + 1) / (u1 * u4 * x) =
       (u2 * u3 + 1) * (u3 * x + 1) * (x * u2 + 1) / (u2 * u3 * x)) →
      ((u1 * u4 + 1) * (u4 * y + 1) * (y * u1 + 1) / (u1 * u4 * y) =
       (u2 * u3 + 1) * (u3 * u4 + 1) * (u4 * u2 + 1) / (u2 * u3 * u4) ∨
       (u1 * u4 + 1) * (u4 * y + 1) * (y * u1 + 1) / (u1 * u4 * y) =
       (u2 * u3 + 1) * (u3 * y + 1) * (y * u2 + 1) / (u2 * u3 * y)) →
      x = y := by
  have hu1 : 0 < u1 := by linarith
  have hu2 : 0 < u2 := by linarith
  have hu3 : 0 < u3 := by linarith
  have hu4 : 0 < u4 := by linarith
  have hu4_1 : 1 ≤ u4 := by linarith
  have hge_case (hprod : u2 * u3 ≤ u1 * u4) :
      ∀ t : ℝ, u4 ≤ t →
        (u2 * u3 + 1) * (u3 * t + 1) * (t * u2 + 1) / (u2 * u3 * t) <
        (u1 * u4 + 1) * (u4 * t + 1) * (t * u1 + 1) / (u1 * u4 * t) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    rw [F_eq_sum (by linarith) (by linarith) (by linarith),
        F_eq_sum (by linarith) (by linarith) (by linarith)]
    set u4' := u2 * u3 / u1
    have hu4'_le : u4' ≤ u4 := (div_le_iff₀ hu1).mpr (by linarith)
    have hu4'_ge : 1 ≤ u4' := (le_div_iff₀ hu1).mpr (by nlinarith)
    have hu4'_pos : 0 < u4' := by linarith
    have hstep1 : u4' + u4'⁻¹ ≤ u4 + u4⁻¹ := by
      rcases eq_or_lt_of_le hu4'_le with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (add_inv_strictMono hu4'_ge hlt)
    have hsum_pos : u2 + u3 < u1 + u4' := by
      have hdiff : (u1 + u4') - (u2 + u3) = (u2 - u1) * (u3 - u1) / u1 := by
        dsimp only [u4']; field_simp; ring
      have : 0 < (u2 - u1) * (u3 - u1) / u1 := by
        have h1 : 0 < u2 - u1 := by linarith
        have h2 : 0 < u3 - u1 := by linarith
        positivity
      linarith
    have hinv_pos : u2⁻¹ + u3⁻¹ < u1⁻¹ + u4'⁻¹ := by
      have hdiff : (u1⁻¹ + u4'⁻¹) - (u2⁻¹ + u3⁻¹) = (u2 - u1) * (u3 - u1) / (u1 * u2 * u3) := by
        dsimp only [u4']; field_simp; ring
      have : 0 < (u2 - u1) * (u3 - u1) / (u1 * u2 * u3) := by
        have h1 : 0 < u2 - u1 := by linarith
        have h2 : 0 < u3 - u1 := by linarith
        positivity
      linarith
    have hprod_le : u2 * u3 * t + (u2 * u3 * t)⁻¹ ≤ u1 * u4 * t + (u1 * u4 * t)⁻¹ := by
      have h23 : 1 ≤ u2 * u3 := by nlinarith
      have h1 : 1 ≤ u2 * u3 * t := by nlinarith
      have h2 : u2 * u3 * t ≤ u1 * u4 * t := by nlinarith
      rcases eq_or_lt_of_le h2 with heq | hlt
      · rw [heq]
      · exact le_of_lt (add_inv_strictMono h1 hlt)
    linarith
  by_cases hprod : u2 * u3 ≤ u1 * u4
  · intro x y hx hy hEx _
    exfalso
    rcases hEx with h4 | h5
    · have hgt1 := hge_case hprod u4 le_rfl
      have hgt2 := F_strictMono_right u1 u4 h0 hu4_1 hu4_1 hx
      linarith
    · have hgt := hge_case hprod x (le_of_lt hx)
      linarith
  · push Not at hprod
    have hg_dec : ∀ a b : ℝ, 1 ≤ a → a < b →
        ((u1 * u4 + 1) * (u4 * b + 1) * (b * u1 + 1) / (u1 * u4 * b) -
         (u2 * u3 + 1) * (u3 * b + 1) * (b * u2 + 1) / (u2 * u3 * b)) <
        ((u1 * u4 + 1) * (u4 * a + 1) * (a * u1 + 1) / (u1 * u4 * a) -
         (u2 * u3 + 1) * (u3 * a + 1) * (a * u2 + 1) / (u2 * u3 * a)) := by
      intro a b ha hab
      have ha0 : 0 < a := by linarith
      have hb0 : 0 < b := by linarith
      rw [F_eq_sum (by linarith) (by linarith) (by linarith),
          F_eq_sum (by linarith) (by linarith) (by linarith),
          F_eq_sum (by linarith) (by linarith) (by linarith),
          F_eq_sum (by linarith) (by linarith) (by linarith)]
      have hdiff :
          ((u1 * u4 * a + (u1 * u4 * a)⁻¹) - (u2 * u3 * a + (u2 * u3 * a)⁻¹)) -
          ((u1 * u4 * b + (u1 * u4 * b)⁻¹) - (u2 * u3 * b + (u2 * u3 * b)⁻¹)) =
          (u2 * u3 - u1 * u4) * (b - a) * (u1 * u2 * u3 * u4 * a * b + 1) /
            (u1 * u2 * u3 * u4 * a * b) := by
        field_simp; ring
      have hpos : 0 < (u2 * u3 - u1 * u4) * (b - a) * (u1 * u2 * u3 * u4 * a * b + 1) /
            (u1 * u2 * u3 * u4 * a * b) := by
        have h1 : 0 < u2 * u3 - u1 * u4 := by linarith
        have h2 : 0 < b - a := by linarith
        positivity
      linarith
    by_cases hgu4 :
        (u2 * u3 + 1) * (u3 * u4 + 1) * (u4 * u2 + 1) / (u2 * u3 * u4) <
        (u1 * u4 + 1) * (u4 * u4 + 1) * (u4 * u1 + 1) / (u1 * u4 * u4)
    · intro x y hx hy hEx hEy
      have noE4 : ∀ t : ℝ, u4 < t →
          (u1 * u4 + 1) * (u4 * t + 1) * (t * u1 + 1) / (u1 * u4 * t) ≠
          (u2 * u3 + 1) * (u3 * u4 + 1) * (u4 * u2 + 1) / (u2 * u3 * u4) := by
        intro t ht
        have hinc := F_strictMono_right u1 u4 h0 hu4_1 hu4_1 ht
        linarith
      have hx5 := hEx.resolve_left (noE4 x hx)
      have hy5 := hEy.resolve_left (noE4 y hy)
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have := hg_dec x y (by linarith) hlt; linarith
      · rfl
      · have := hg_dec y x (by linarith) hgt; linarith
    · push Not at hgu4
      intro x y hx hy hEx hEy
      have noE5 : ∀ t : ℝ, u4 < t →
          (u1 * u4 + 1) * (u4 * t + 1) * (t * u1 + 1) / (u1 * u4 * t) ≠
          (u2 * u3 + 1) * (u3 * t + 1) * (t * u2 + 1) / (u2 * u3 * t) := by
        intro t ht
        have hdec := hg_dec u4 t hu4_1 ht
        linarith
      have hx4 := hEx.resolve_right (noE5 x hx)
      have hy4 := hEy.resolve_right (noE5 y hy)
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have := F_strictMono_right u1 u4 h0 hu4_1 (by linarith) hlt; linarith
      · rfl
      · have := F_strictMono_right u1 u4 h0 hu4_1 (by linarith) hgt; linarith

lemma onCircle_xy_one {p1 p2 p3 : ℝ²}
    (hp1 : p1 0 * p1 1 = 1) (hp2 : p2 0 * p2 1 = 1) (hp3 : p3 0 * p3 1 = 1) :
    let u1 := p1 0 ^ 2; let u2 := p2 0 ^ 2; let u3 := p3 0 ^ 2
    OnCircleOfRadius {p1, p2, p3}
      (Real.sqrt ((u1 * u2 + 1) * (u2 * u3 + 1) * (u3 * u1 + 1) / (4 * u1 * u2 * u3))) := by
  intro u1 u2 u3
  have ht1 : p1 0 ≠ 0 := fun h => by rw [h, zero_mul] at hp1; norm_num at hp1
  have ht2 : p2 0 ≠ 0 := fun h => by rw [h, zero_mul] at hp2; norm_num at hp2
  have ht3 : p3 0 ≠ 0 := fun h => by rw [h, zero_mul] at hp3; norm_num at hp3
  have hy1 : p1 1 = (p1 0)⁻¹ := eq_inv_of_mul_eq_one_right hp1
  have hy2 : p2 1 = (p2 0)⁻¹ := eq_inv_of_mul_eq_one_right hp2
  have hy3 : p3 1 = (p3 0)⁻¹ := eq_inv_of_mul_eq_one_right hp3
  let o : ℝ² := !₂[
    (p1 0 + p2 0 + p3 0 + (p1 0 * p2 0 * p3 0)⁻¹) / 2,
    ((p1 0)⁻¹ + (p2 0)⁻¹ + (p3 0)⁻¹ + p1 0 * p2 0 * p3 0) / 2
  ]
  refine ⟨o, fun p hp => ?_⟩
  have hsq : dist p o ^ 2 =
      (u1 * u2 + 1) * (u2 * u3 + 1) * (u3 * u1 + 1) / (4 * u1 * u2 * u3) := by
    rw [dist_sq]
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simp only [o, Matrix.cons_val_zero, Matrix.cons_val_one, hy1, u1, u2, u3]
      field_simp; ring
    · simp only [o, Matrix.cons_val_zero, Matrix.cons_val_one, hy2, u1, u2, u3]
      field_simp; ring
    · simp only [o, Matrix.cons_val_zero, Matrix.cons_val_one, hy3, u1, u2, u3]
      field_simp; ring
  have hdist := Real.sqrt_sq (dist_nonneg (x := p) (y := o))
  rw [← hdist, hsq]

lemma exists_good_fifth (v : Fin 9 → ℝ) (h0 : 1 ≤ v 0) (hmono : StrictMono v) :
    ∃ k : Fin 5,
      let w : Fin 5 → ℝ := ![v 0, v 1, v 2, v 3, v ⟨4 + k.val, by omega⟩]
      ∀ i1 j1 k1 i2 j2 k2 : Fin 5,
        i1 < j1 → j1 < k1 → i2 < j2 → j2 < k2 →
        (w i1 * w j1 + 1) * (w j1 * w k1 + 1) * (w k1 * w i1 + 1) / (w i1 * w j1 * w k1) =
        (w i2 * w j2 + 1) * (w j2 * w k2 + 1) * (w k2 * w i2 + 1) / (w i2 * w j2 * w k2) →
        i1 = i2 ∧ j1 = j2 ∧ k1 = k2 := by
  let u1 := v 0; let u2 := v 1; let u3 := v 2; let u4 := v 3
  have h12 : u1 < u2 := hmono (by decide : (0 : Fin 9) < 1)
  have h23 : u2 < u3 := hmono (by decide : (1 : Fin 9) < 2)
  have h34 : u3 < u4 := hmono (by decide : (2 : Fin 9) < 3)
  have hu2_1 : 1 ≤ u2 := by linarith
  have hu3_1 : 1 ≤ u3 := by linarith
  have hu4_1 : 1 ≤ u4 := by linarith
  let F (a b c : ℝ) : ℝ := (a * b + 1) * (b * c + 1) * (c * a + 1) / (a * b * c)
  let x (k : Fin 5) : ℝ := v ⟨4 + k.val, by omega⟩
  have hx_gt (k : Fin 5) : u4 < x k := hmono (show (3 : Fin 9) < ⟨4 + k.val, by omega⟩ by
    change 3 < 4 + k.val; omega)
  have hx_inj : Function.Injective x := fun a b hab => by
    have := hmono.injective hab
    exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
  let B1 := (univ : Finset (Fin 5)).filter fun k => F u1 u2 (x k) = F u1 u3 u4
  let B2 := (univ : Finset (Fin 5)).filter fun k => F u1 u2 (x k) = F u2 u3 u4
  let B3 := (univ : Finset (Fin 5)).filter fun k => F u1 u3 (x k) = F u2 u3 u4
  let B4 := (univ : Finset (Fin 5)).filter fun k =>
    F u1 u4 (x k) = F u2 u3 u4 ∨ F u1 u4 (x k) = F u2 u3 (x k)
  have cB1 : B1.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    have ea := (mem_filter.mp ha).2; have eb := (mem_filter.mp hb).2
    apply hx_inj
    rcases lt_trichotomy (x a) (x b) with hlt | heq | hgt
    · have := F_strictMono_right u1 u2 h0 hu2_1 (by linarith [hx_gt a]) hlt; linarith
    · exact heq
    · have := F_strictMono_right u1 u2 h0 hu2_1 (by linarith [hx_gt b]) hgt; linarith
  have cB2 : B2.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    have ea := (mem_filter.mp ha).2; have eb := (mem_filter.mp hb).2
    apply hx_inj
    rcases lt_trichotomy (x a) (x b) with hlt | heq | hgt
    · have := F_strictMono_right u1 u2 h0 hu2_1 (by linarith [hx_gt a]) hlt; linarith
    · exact heq
    · have := F_strictMono_right u1 u2 h0 hu2_1 (by linarith [hx_gt b]) hgt; linarith
  have cB3 : B3.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    have ea := (mem_filter.mp ha).2; have eb := (mem_filter.mp hb).2
    apply hx_inj
    rcases lt_trichotomy (x a) (x b) with hlt | heq | hgt
    · have := F_strictMono_right u1 u3 h0 hu3_1 (by linarith [hx_gt a]) hlt; linarith
    · exact heq
    · have := F_strictMono_right u1 u3 h0 hu3_1 (by linarith [hx_gt b]) hgt; linarith
  have cB4 : B4.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    have ea := (mem_filter.mp ha).2; have eb := (mem_filter.mp hb).2
    exact hx_inj (E4_E5_at_most_one h0 h12 h23 h34 (x a) (x b) (hx_gt a) (hx_gt b) ea eb)
  have hcov : (B1 ∪ B2 ∪ B3 ∪ B4).card < (univ : Finset (Fin 5)).card := by
    have h1 := card_union_le (B1 ∪ B2 ∪ B3) B4
    have h2 := card_union_le (B1 ∪ B2) B3
    have h3 := card_union_le B1 B2
    rw [card_fin]
    omega
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hcov
  have hk1 : F u1 u2 (x k) ≠ F u1 u3 u4 := fun h => hk (by simp [B1, h])
  have hk2 : F u1 u2 (x k) ≠ F u2 u3 u4 := fun h => hk (by simp [B2, h])
  have hk3 : F u1 u3 (x k) ≠ F u2 u3 u4 := fun h => hk (by simp [B3, h])
  have hk4 : F u1 u4 (x k) ≠ F u2 u3 u4 := fun h => hk (by simp [B4, h])
  have hk5 : F u1 u4 (x k) ≠ F u2 u3 (x k) := fun h => hk (by simp [B4, h])
  refine ⟨k, ?_⟩
  intro w i1 j1 k1 i2 j2 k2 hij1 hjk1 hij2 hjk2 heq
  have h45 : u4 < x k := hx_gt k
  have hw_mono : StrictMono w := by
    let idx : Fin 5 → Fin 9 := fun a =>
      if h : a.val < 4 then ⟨a.val, by omega⟩ else ⟨4 + k.val, by omega⟩
    have hidx : StrictMono idx := by
      intro a b hab
      change (idx a).val < (idx b).val
      dsimp only [idx]
      split_ifs <;> simp only [Fin.lt_def] at * <;> omega
    have hw_eq : w = v ∘ idx := by
      funext a; fin_cases a <;> rfl
    rw [hw_eq]
    exact hmono.comp hidx
  have hw_ge1 (a : Fin 5) : 1 ≤ w a := by
    have : (0 : Fin 5) ≤ a := Fin.zero_le a
    rcases eq_or_lt_of_le this with rfl | hlt
    · exact h0
    · exact le_of_lt (lt_of_le_of_lt h0 (hw_mono hlt))
  have hw_le {a b : Fin 5} (h : a ≤ b) : w a ≤ w b := hw_mono.monotone h
  change F (w i1) (w j1) (w k1) = F (w i2) (w j2) (w k2) at heq
  rcases fin5_triples_dichotomy i1 j1 k1 i2 j2 k2 hij1 hjk1 hij2 hjk2 with
    ⟨hi, hj, hk'⟩ | ⟨hi, hj, hk'⟩ |
    ⟨hA, hB⟩ | ⟨hB, hA⟩ | ⟨hA, hB⟩ | ⟨hB, hA⟩ | ⟨hA, hB⟩ | ⟨hB, hA⟩ |
    ⟨hA, hB⟩ | ⟨hB, hA⟩ | ⟨hA, hB⟩ | ⟨hB, hA⟩
  · by_contra hne
    have hlt : w i1 < w i2 ∨ w j1 < w j2 ∨ w k1 < w k2 := by
      rcases eq_or_lt_of_le hi with rfl | h
      · rcases eq_or_lt_of_le hj with rfl | h
        · rcases eq_or_lt_of_le hk' with rfl | h
          · exact (hne ⟨rfl, rfl, rfl⟩).elim
          · exact Or.inr (Or.inr (hw_mono h))
        · exact Or.inr (Or.inl (hw_mono h))
      · exact Or.inl (hw_mono h)
    exact ne_of_lt (F_strictMono_three (hw_ge1 i1) (hw_ge1 j1) (hw_ge1 k1)
      (hw_le hi) (hw_le hj) (hw_le hk') hlt) heq
  · by_contra hne
    have hlt : w i2 < w i1 ∨ w j2 < w j1 ∨ w k2 < w k1 := by
      rcases eq_or_lt_of_le hi with rfl | h
      · rcases eq_or_lt_of_le hj with rfl | h
        · rcases eq_or_lt_of_le hk' with rfl | h
          · exact (hne ⟨rfl, rfl, rfl⟩).elim
          · exact Or.inr (Or.inr (hw_mono h))
        · exact Or.inr (Or.inl (hw_mono h))
      · exact Or.inl (hw_mono h)
    exact ne_of_gt (F_strictMono_three (hw_ge1 i2) (hw_ge1 j2) (hw_ge1 k2)
      (hw_le hi) (hw_le hj) (hw_le hk') hlt) heq
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk1 heq).elim
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk1 heq.symm).elim
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk2 heq).elim
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk2 heq.symm).elim
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk3 heq).elim
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk3 heq.symm).elim
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk4 heq).elim
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk4 heq.symm).elim
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk5 heq).elim
  · rcases Prod.mk.inj hA with ⟨rfl, hA'⟩; rcases Prod.mk.inj hA' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hB with ⟨rfl, hB'⟩; rcases Prod.mk.inj hB' with ⟨rfl, rfl⟩
    exact (hk5 heq.symm).elim

lemma xy_one_rainbow_five (S : Finset ℝ²) (hcard : 33 ≤ S.card)
    (hxy : ∀ p ∈ S, p 0 * p 1 = 1) :
    ∃ Y ⊆ S, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let U := S.image (fun p : ℝ² => p 0 ^ 2)
  have hfib (u : ℝ) : (S.filter fun p => p 0 ^ 2 = u).card ≤ 2 := by
    by_contra! hlt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hlt
    obtain ⟨haS, ha2⟩ := mem_filter.mp ha
    obtain ⟨hbS, hb2⟩ := mem_filter.mp hb
    obtain ⟨hcS, hc2⟩ := mem_filter.mp hc
    have hxy_eq {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) (h0 : p 0 = q 0) : p = q := by
      have h1 : p 1 = q 1 := by
        rw [eq_inv_of_mul_eq_one_right (hxy p hp), eq_inv_of_mul_eq_one_right (hxy q hq), h0]
      exact ext2 h0 h1
    have hsq1 : a 0 = b 0 ∨ a 0 = -b 0 := sq_eq_sq_iff_eq_or_eq_neg.mp (ha2.trans hb2.symm)
    have hsq2 : a 0 = c 0 ∨ a 0 = -c 0 := sq_eq_sq_iff_eq_or_eq_neg.mp (ha2.trans hc2.symm)
    rcases hsq1 with h1 | h1
    · exact hab (hxy_eq haS hbS h1)
    · rcases hsq2 with h2 | h2
      · exact hac (hxy_eq haS hcS h2)
      · exact hbc (hxy_eq hbS hcS (by linarith))
  have hUcard : 17 ≤ U.card := by
    have hsum := card_eq_sum_card_fiberwise (f := fun p : ℝ² => p 0 ^ 2) (s := S) (t := U)
      (fun p hp => mem_image_of_mem _ hp)
    have hle : ∑ u ∈ U, (S.filter fun p => p 0 ^ 2 = u).card ≤ ∑ _u ∈ U, 2 :=
      sum_le_sum fun u _ => hfib u
    rw [sum_const, smul_eq_mul] at hle
    omega
  have hUpos : ∀ u ∈ U, 0 < u := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    have hp0 : p 0 ≠ 0 := fun h => by have := hxy p hp; rw [h, zero_mul] at this; norm_num at this
    exact sq_pos_of_ne_zero hp0
  let Uge := U.filter (fun u => 1 ≤ u)
  let Ule := U.filter (fun u => u ≤ 1)
  have hcov : U ⊆ Uge ∪ Ule := fun u hu => by
    rw [mem_union, mem_filter, mem_filter]
    rcases le_total 1 u with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  have hge_or_le : 9 ≤ Uge.card ∨ 9 ≤ Ule.card := by
    have := (card_le_card hcov).trans (card_union_le Uge Ule)
    omega
  have hbuild : ∃ (V : Finset ℝ) (inv : Bool) (pick : ℝ → ℝ²),
      9 ≤ V.card ∧ (∀ v ∈ V, 1 ≤ v) ∧ (∀ v ∈ V, pick v ∈ S) ∧
      ∀ v ∈ V, if inv then (pick v 0 ^ 2)⁻¹ = v else pick v 0 ^ 2 = v := by
    rcases hge_or_le with hge | hle
    · have hex : ∀ v ∈ Uge, ∃ p ∈ S, p 0 ^ 2 = v := fun v hv =>
        mem_image.mp (mem_filter.mp hv).1
      choose! pick hpickS hpickEq using hex
      exact ⟨Uge, false, pick, hge, fun v hv => (mem_filter.mp hv).2, hpickS, fun v hv => hpickEq v hv⟩
    · let V := Ule.image (·⁻¹)
      have hVcard : V.card = Ule.card := card_image_of_injOn fun a _ b _ h => inv_injective h
      have hex : ∀ v ∈ V, ∃ p ∈ S, (p 0 ^ 2)⁻¹ = v := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
        obtain ⟨p, hpS, hpu⟩ := mem_image.mp (mem_filter.mp hu).1
        exact ⟨p, hpS, by rw [hpu]⟩
      choose! pick hpickS hpickEq using hex
      refine ⟨V, true, pick, by omega, ?_, hpickS, fun v hv => hpickEq v hv⟩
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      exact (one_le_inv₀ (hUpos u (mem_filter.mp hu).1)).mpr (mem_filter.mp hu).2
  obtain ⟨V, inv, pick, hVcard, hV1, hpickS, hpickEq⟩ := hbuild
  let L := V.sort (· ≤ ·)
  have hLlen : 9 ≤ L.length := by rw [length_sort]; exact hVcard
  have hLnodup : L.Nodup := sort_nodup V (· ≤ ·)
  have hLsorted : L.Pairwise (· ≤ ·) := pairwise_sort V (· ≤ ·)
  let v : Fin 9 → ℝ := fun i => L[i.val]'(by omega)
  have hv_mem (i : Fin 9) : v i ∈ V := (mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
  have hv_mono : StrictMono v := by
    intro i j hij
    have hle := List.pairwise_iff_getElem.mp hLsorted i.val j.val (by omega) (by omega) hij
    have hne : L[i.val]'(by omega) ≠ L[j.val]'(by omega) := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hLnodup).mp heq
      exact ne_of_lt hij (Fin.ext this)
    exact lt_of_le_of_ne hle hne
  obtain ⟨k, hk⟩ := exists_good_fifth v (hV1 (v 0) (hv_mem 0)) hv_mono
  let w : Fin 5 → ℝ := ![v 0, v 1, v 2, v 3, v ⟨4 + k.val, by omega⟩]
  have hw_mem (i : Fin 5) : w i ∈ V := by
    fin_cases i <;> exact hv_mem _
  have hw_mono : StrictMono w := by
    let idx : Fin 5 → Fin 9 := fun a =>
      if h : a.val < 4 then ⟨a.val, by omega⟩ else ⟨4 + k.val, by omega⟩
    have hidx : StrictMono idx := by
      intro a b hab
      change (idx a).val < (idx b).val
      dsimp only [idx]
      split_ifs <;> simp only [Fin.lt_def] at * <;> omega
    have hw_eq : w = v ∘ idx := by
      funext a; fin_cases a <;> rfl
    rw [hw_eq]
    exact hv_mono.comp hidx
  let pts : Fin 5 → ℝ² := fun i => pick (w i)
  have hpts_inj : Function.Injective pts := by
    intro i j heq
    have hwi := hpickEq (w i) (hw_mem i)
    have hwj := hpickEq (w j) (hw_mem j)
    have hweq : w i = w j := by
      cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwi hwj
      · rw [← hwi, ← hwj, show pick (w i) = pick (w j) from heq]
      · rw [← hwi, ← hwj, show pick (w i) = pick (w j) from heq]
    exact hw_mono.injective hweq
  let Y := (univ : Finset (Fin 5)).image pts
  have hYsub : Y ⊆ S := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hpickS (w i) (hw_mem i)
  have hYcard : Y.card = 5 := by
    rw [card_image_of_injective _ hpts_inj, card_fin]
  have hrad : ∀ i j l : Fin 5, i < j → j < l →
      OnCircleOfRadius {pts i, pts j, pts l}
        (Real.sqrt ((w i * w j + 1) * (w j * w l + 1) * (w l * w i + 1) / (4 * w i * w j * w l))) := by
    intro i j l hij hjl
    have h1 := onCircle_xy_one (hxy _ (hpickS _ (hw_mem i)))
      (hxy _ (hpickS _ (hw_mem j))) (hxy _ (hpickS _ (hw_mem l)))
    have hei := hpickEq (w i) (hw_mem i)
    have hej := hpickEq (w j) (hw_mem j)
    have hel := hpickEq (w l) (hw_mem l)
    have hwi0 : w i ≠ 0 := by linarith [hV1 (w i) (hw_mem i)]
    have hwj0 : w j ≠ 0 := by linarith [hV1 (w j) (hw_mem j)]
    have hwl0 : w l ≠ 0 := by linarith [hV1 (w l) (hw_mem l)]
    cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] at hei hej hel
    · simpa only [pts, hei, hej, hel] using h1
    · have hpi : pts i 0 ^ 2 = (w i)⁻¹ := inv_eq_iff_eq_inv.mp hei
      have hpj : pts j 0 ^ 2 = (w j)⁻¹ := inv_eq_iff_eq_inv.mp hej
      have hpl : pts l 0 ^ 2 = (w l)⁻¹ := inv_eq_iff_eq_inv.mp hel
      have heq_arg :
          ((pts i 0 ^ 2 * pts j 0 ^ 2 + 1) * (pts j 0 ^ 2 * pts l 0 ^ 2 + 1) *
            (pts l 0 ^ 2 * pts i 0 ^ 2 + 1)) / (4 * pts i 0 ^ 2 * pts j 0 ^ 2 * pts l 0 ^ 2) =
          (w i * w j + 1) * (w j * w l + 1) * (w l * w i + 1) / (4 * w i * w j * w l) := by
        rw [hpi, hpj, hpl]
        field_simp
        ring
      have h1' : OnCircleOfRadius {pts i, pts j, pts l}
          (Real.sqrt (((pts i 0 ^ 2 * pts j 0 ^ 2 + 1) * (pts j 0 ^ 2 * pts l 0 ^ 2 + 1) *
            (pts l 0 ^ 2 * pts i 0 ^ 2 + 1)) / (4 * pts i 0 ^ 2 * pts j 0 ^ 2 * pts l 0 ^ 2))) := h1
      rwa [heq_arg] at h1'
  have rad_uniq : ∀ {T : Finset ℝ²}, T.card = 3 → ∀ {r s : ℝ},
      OnCircleOfRadius T r → OnCircleOfRadius T s → r = s := by
    intro T hT r s hr hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
    obtain ⟨o1, ho1⟩ := hr
    obtain ⟨o2, ho2⟩ := hs
    by_cases he : o1 = o2
    · exact (ho1 a (by simp)).symm.trans (he ▸ ho2 a (by simp))
    · exfalso
      have h2 := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) he hab
        (ho1 a (by simp)) (ho1 b (by simp)) (ho1 c (by simp))
        (ho2 a (by simp)) (ho2 b (by simp)) (ho2 c (by simp))
      rcases h2 with h | h
      · exact hac h.symm
      · exact hbc h.symm
  refine ⟨Y, hYsub, hYcard, ?_⟩
  intro T hTY U hUY hT3 hU3 hTU r hTr hUr
  have extract (A : Finset ℝ²) (hAY : A ⊆ Y) (hA3 : A.card = 3) :
      ∃ i j l : Fin 5, i < j ∧ j < l ∧ A = {pts i, pts j, pts l} := by
    let I := (univ : Finset (Fin 5)).filter fun i => pts i ∈ A
    have hIimg : I.image pts = A := by
      ext p; simp only [mem_image, mem_filter, mem_univ, true_and, I]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hAY hp)
        exact ⟨i, hp, rfl⟩
    have hIcard : I.card = 3 := by
      rw [← card_image_of_injective I hpts_inj, hIimg, hA3]
    let LI := I.sort (· ≤ ·)
    have hLIlen : LI.length = 3 := by rw [length_sort, hIcard]
    have hLInodup : LI.Nodup := sort_nodup I (· ≤ ·)
    have hLIsorted : LI.Pairwise (· ≤ ·) := pairwise_sort I (· ≤ ·)
    let i := LI[0]'(by omega)
    let j := LI[1]'(by omega)
    let l := LI[2]'(by omega)
    have hij : i < j := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLIsorted 0 1 (by omega) (by omega) (by omega))
      (fun h => by have := (List.Nodup.getElem_inj_iff hLInodup).mp h; omega)
    have hjl : j < l := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLIsorted 1 2 (by omega) (by omega) (by omega))
      (fun h => by have := (List.Nodup.getElem_inj_iff hLInodup).mp h; omega)
    refine ⟨i, j, l, hij, hjl, ?_⟩
    have hIeq : I = {i, j, l} := by
      apply eq_of_subset_of_card_le
      · intro x hx
        have hxL : x ∈ LI := (mem_sort (r := (· ≤ ·))).mpr hx
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxL
        have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [i, j, l]
      · rw [hIcard, card_insert_of_notMem (by simp [ne_of_lt hij, ne_of_lt (hij.trans hjl)]),
          card_pair (ne_of_lt hjl)]
    rw [← hIimg, hIeq, image_insert, image_insert, image_singleton]
  obtain ⟨i1, j1, l1, hij1, hjl1, rfl⟩ := extract T hTY hT3
  obtain ⟨i2, j2, l2, hij2, hjl2, rfl⟩ := extract U hUY hU3
  have hr1 := rad_uniq hT3 hTr (hrad i1 j1 l1 hij1 hjl1)
  have hr2 := rad_uniq hU3 hUr (hrad i2 j2 l2 hij2 hjl2)
  have hsqrt_eq :
      Real.sqrt ((w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (4 * w i1 * w j1 * w l1)) =
      Real.sqrt ((w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (4 * w i2 * w j2 * w l2)) :=
    hr1.symm.trans hr2
  have hpos1 : 0 ≤ (w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (4 * w i1 * w j1 * w l1) := by
    have : 0 < w i1 := by linarith [hV1 (w i1) (hw_mem i1)]
    have : 0 < w j1 := by linarith [hV1 (w j1) (hw_mem j1)]
    have : 0 < w l1 := by linarith [hV1 (w l1) (hw_mem l1)]
    positivity
  have hpos2 : 0 ≤ (w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (4 * w i2 * w j2 * w l2) := by
    have : 0 < w i2 := by linarith [hV1 (w i2) (hw_mem i2)]
    have : 0 < w j2 := by linarith [hV1 (w j2) (hw_mem j2)]
    have : 0 < w l2 := by linarith [hV1 (w l2) (hw_mem l2)]
    positivity
  have hdiv4 := (Real.sqrt_inj hpos1 hpos2).mp hsqrt_eq
  have hFeq :
      (w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (w i1 * w j1 * w l1) =
      (w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (w i2 * w j2 * w l2) := by
    have hmul := congrArg (4 * ·) hdiv4
    have h41 : 4 * ((w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (4 * w i1 * w j1 * w l1)) =
        (w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (w i1 * w j1 * w l1) := by
      have : w i1 ≠ 0 := by linarith [hV1 (w i1) (hw_mem i1)]
      have : w j1 ≠ 0 := by linarith [hV1 (w j1) (hw_mem j1)]
      have : w l1 ≠ 0 := by linarith [hV1 (w l1) (hw_mem l1)]
      field_simp
    have h42 : 4 * ((w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (4 * w i2 * w j2 * w l2)) =
        (w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (w i2 * w j2 * w l2) := by
      have : w i2 ≠ 0 := by linarith [hV1 (w i2) (hw_mem i2)]
      have : w j2 ≠ 0 := by linarith [hV1 (w j2) (hw_mem j2)]
      have : w l2 ≠ 0 := by linarith [hV1 (w l2) (hw_mem l2)]
      field_simp
    rw [← h41, ← h42, hmul]
  obtain ⟨rfl, rfl, rfl⟩ := hk i1 j1 l1 i2 j2 l2 hij1 hjl1 hij2 hjl2 hFeq
  exact hTU rfl

lemma line_card_le_two (X : Finset ℝ²) (hNT : NonTrilinear (X : Set ℝ²))
    (p q r : ℝ) (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    (X.filter fun x => p * x 0 + q * x 1 = r).card ≤ 2 := by
  by_contra! hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hlt
  obtain ⟨haX, haL⟩ := mem_filter.mp ha
  obtain ⟨hbX, hbL⟩ := mem_filter.mp hb
  obtain ⟨hcX, hcL⟩ := mem_filter.mp hc
  apply hNT haX hbX hcX hab hbc hac
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, !₂[-q, p], fun x hx => ?_⟩
  have hxL : p * x 0 + q * x 1 = r := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hdiff : p * (x 0 - a 0) + q * (x 1 - a 1) = 0 := by linarith
  refine ⟨(-q * (x 0 - a 0) + p * (x 1 - a 1)) / (p ^ 2 + q ^ 2), ?_⟩
  apply ext2 <;> simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · field_simp; linear_combination p * hdiff
  · field_simp; linear_combination q * hdiff

theorem rect_hyperbola_rainbow_five (X : Finset ℝ²) (hgp : InGeneralPosition (X : Set ℝ²))
    (c : ℝ²) (α β γ : ℝ) (hab : α ^ 2 + β ^ 2 ≠ 0)
    (hbig : 33 ≤ (X.filter fun x =>
      α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
      2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let S := X.filter fun x =>
    α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ
  have hrho_pos : 0 < Real.sqrt (α ^ 2 + β ^ 2) := by
    apply Real.sqrt_pos.mpr
    have : 0 ≤ α ^ 2 + β ^ 2 := by positivity
    exact lt_of_le_of_ne this hab.symm
  let ρ := Real.sqrt (α ^ 2 + β ^ 2)
  have hrho0 : ρ ≠ 0 := ne_of_gt hrho_pos
  have hrho_sq : ρ ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hbeta_le : |β| ≤ ρ := by
    have h1 : |β| ^ 2 ≤ ρ ^ 2 := by rw [sq_abs, hrho_sq]; nlinarith
    exact le_of_sq_le_sq h1 (le_of_lt hrho_pos)
  have h1p : 0 ≤ (1 + β / ρ) / 2 := by
    have : -1 ≤ β / ρ := by
      rw [le_div_iff₀ hrho_pos]; linarith [(abs_le.mp hbeta_le).1]
    linarith
  have h1m : 0 ≤ (1 - β / ρ) / 2 := by
    have : β / ρ ≤ 1 := by
      rw [div_le_iff₀ hrho_pos]; linarith [(abs_le.mp hbeta_le).2]
    linarith
  let c0 : ℝ := Real.sqrt ((1 + β / ρ) / 2)
  let s0 : ℝ := (if 0 ≤ α then 1 else -1) * Real.sqrt ((1 - β / ρ) / 2)
  have hc0s0 : c0 ^ 2 + s0 ^ 2 = 1 := by
    have hsgn : (if 0 ≤ α then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    dsimp only [c0, s0]
    rw [mul_pow, hsgn, one_mul, Real.sq_sqrt h1p, Real.sq_sqrt h1m]
    ring
  have hc0m : c0 ^ 2 - s0 ^ 2 = β / ρ := by
    have hsgn : (if 0 ≤ α then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    dsimp only [c0, s0]
    rw [mul_pow, hsgn, one_mul, Real.sq_sqrt h1p, Real.sq_sqrt h1m]
    ring
  have h2cs : 2 * c0 * s0 = α / ρ := by
    have hsq : (2 * c0 * s0) ^ 2 = (α / ρ) ^ 2 := by
      have hsgn : (if 0 ≤ α then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      have hprod : (c0 * s0) ^ 2 = ((1 + β / ρ) / 2) * ((1 - β / ρ) / 2) := by
        dsimp only [c0, s0]
        rw [mul_pow, mul_pow, hsgn, one_mul, Real.sq_sqrt h1p, Real.sq_sqrt h1m]
      calc (2 * c0 * s0) ^ 2 = 4 * (c0 * s0) ^ 2 := by ring
        _ = 4 * (((1 + β / ρ) / 2) * ((1 - β / ρ) / 2)) := by rw [hprod]
        _ = 1 - (β / ρ) ^ 2 := by ring
        _ = (ρ ^ 2 - β ^ 2) / ρ ^ 2 := by field_simp
        _ = (α / ρ) ^ 2 := by field_simp; rw [hrho_sq]; ring
    have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hc0_nn : 0 ≤ c0 := Real.sqrt_nonneg _
    have hsqrt_nn : 0 ≤ Real.sqrt ((1 - β / ρ) / 2) := Real.sqrt_nonneg _
    by_cases ha : 0 ≤ α
    · have hs0_nn : 0 ≤ s0 := by dsimp only [s0]; rw [if_pos ha, one_mul]; exact hsqrt_nn
      have h1 : 0 ≤ 2 * c0 * s0 := by positivity
      have h2 : 0 ≤ α / ρ := by positivity
      rcases hcases with h | h
      · exact h
      · linarith
    · push Not at ha
      have hs0_np : s0 ≤ 0 := by dsimp only [s0]; rw [if_neg (not_le.mpr ha)]; linarith
      have h1 : 2 * c0 * s0 ≤ 0 := by nlinarith
      have h2 : α / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (le_of_lt hrho_pos)
      rcases hcases with h | h
      · exact h
      · linarith
  have hrot_id (x : ℝ²) :
      2 * ρ * ((c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) * (s0 * (x 0 - c 0) + c0 * (x 1 - c 1))) =
      α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) := by
    have hα : α = ρ * (2 * c0 * s0) := by rw [h2cs]; field_simp
    have hβ : β = ρ * (c0 ^ 2 - s0 ^ 2) := by rw [hc0m]; field_simp
    rw [hα, hβ]
    ring
  by_cases hγ : γ = 0
  · exfalso
    have hsub : S ⊆
        (X.filter fun x => c0 * x 0 + (-s0) * x 1 = c0 * c 0 - s0 * c 1) ∪
        (X.filter fun x => s0 * x 0 + c0 * x 1 = s0 * c 0 + c0 * c 1) := by
      intro x hx
      obtain ⟨hxX, hxEq⟩ := mem_filter.mp hx
      have hprod0 : (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) *
          (s0 * (x 0 - c 0) + c0 * (x 1 - c 1)) = 0 := by
        have h1 := hrot_id x
        rw [hxEq, hγ] at h1
        have h2ρ : 2 * ρ ≠ 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_left h2ρ
      rw [mem_union, mem_filter, mem_filter]
      rcases mul_eq_zero.mp hprod0 with hu | hv
      · exact Or.inl ⟨hxX, by linarith⟩
      · exact Or.inr ⟨hxX, by linarith⟩
    have hL1 := line_card_le_two X hgp.1 c0 (-s0) (c0 * c 0 - s0 * c 1) (by nlinarith)
    have hL2 := line_card_le_two X hgp.1 s0 c0 (s0 * c 0 + c0 * c 1) (by nlinarith)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    change 33 ≤ S.card at hbig
    omega
  let lam : ℝ := Real.sqrt (2 * ρ / |γ|)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = 2 * ρ / |γ| := Real.sq_sqrt (by positivity)
  let σ : ℝ := if 0 < γ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  let T : ℝ² → ℝ² := fun x =>
    !₂[lam * (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)),
       σ * lam * (s0 * (x 0 - c 0) + c0 * (x 1 - c 1))]
  have hT_dist (x y : ℝ²) : dist (T x) (T y) = lam * dist x y := by
    have hsq : dist (T x) (T y) ^ 2 = (lam * dist x y) ^ 2 := by
      rw [mul_pow, dist_sq, dist_sq]
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (lam * (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) -
              lam * (c0 * (y 0 - c 0) - s0 * (y 1 - c 1))) ^ 2 +
             (σ * lam * (s0 * (x 0 - c 0) + c0 * (x 1 - c 1)) -
              σ * lam * (s0 * (y 0 - c 0) + c0 * (y 1 - c 1))) ^ 2 =
             lam ^ 2 * ((c0 ^ 2 + σ ^ 2 * s0 ^ 2) * (x 0 - y 0) ^ 2 +
                        (s0 ^ 2 + σ ^ 2 * c0 ^ 2) * (x 1 - y 1) ^ 2 +
                        2 * c0 * s0 * (σ ^ 2 - 1) * (x 0 - y 0) * (x 1 - y 1)) := by ring
      rw [this, hσ_sq]
      linear_combination (lam ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) * hc0s0
    have h1 := Real.sqrt_sq (dist_nonneg (x := T x) (y := T y))
    have h2 := Real.sqrt_sq (mul_nonneg (le_of_lt hlam_pos) (dist_nonneg (x := x) (y := y)))
    rw [← h1, ← h2, hsq]
  have hT_inj : Function.Injective T := fun x y h => by
    have h0 : dist (T x) (T y) = 0 := by rw [h, dist_self]
    rw [hT_dist] at h0
    exact dist_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hlam_pos))
  have hT_xy (x : ℝ²) (hx : x ∈ S) : T x 0 * T x 1 = 1 := by
    have hxEq := (mem_filter.mp hx).2
    have hrot := hrot_id x
    rw [hxEq] at hrot
    simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod : (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) *
        (s0 * (x 0 - c 0) + c0 * (x 1 - c 1)) = γ / (2 * ρ) := by
      rw [eq_div_iff (by linarith : 2 * ρ ≠ 0)]
      linarith
    calc lam * (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) *
          (σ * lam * (s0 * (x 0 - c 0) + c0 * (x 1 - c 1)))
        = σ * lam ^ 2 * ((c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) *
            (s0 * (x 0 - c 0) + c0 * (x 1 - c 1))) := by ring
      _ = σ * (2 * ρ / |γ|) * (γ / (2 * ρ)) := by rw [hlam_sq, hprod]
      _ = σ * γ / |γ| := by
          have : |γ| ≠ 0 := abs_ne_zero.mpr hγ
          field_simp
      _ = 1 := by
          dsimp only [σ]
          split_ifs with hpos
          · rw [abs_of_pos hpos, one_mul, div_self (ne_of_gt hpos)]
          · have hneg : γ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hγ
            rw [abs_of_neg hneg]; field_simp
  let S' := S.image T
  have hS'card : 33 ≤ S'.card := by
    rw [card_image_of_injective S hT_inj]; exact hbig
  have hS'xy : ∀ p ∈ S', p 0 * p 1 = 1 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact hT_xy x hx
  obtain ⟨Y', hY'sub, hY'card, hY'dist⟩ := xy_one_rainbow_five S' hS'card hS'xy
  let Y := S.filter fun x => T x ∈ Y'
  have hYimg : Y.image T = Y' := by
    ext p; simp only [mem_image, mem_filter, Y]
    constructor
    · rintro ⟨x, ⟨_, hxY'⟩, rfl⟩; exact hxY'
    · intro hp
      obtain ⟨x, hxS, rfl⟩ := mem_image.mp (hY'sub hp)
      exact ⟨x, ⟨hxS, hp⟩, rfl⟩
  have hYsub : Y ⊆ X := (filter_subset _ _).trans (filter_subset _ _)
  have hYcard : Y.card = 5 := by
    rw [← card_image_of_injective Y hT_inj, hYimg, hY'card]
  refine ⟨Y, hYsub, hYcard, ?_⟩
  intro A hAY B hBY hA3 hB3 hAB r hAr hBr
  apply hAB
  have hA'sub : A.image T ⊆ Y' := by rw [← hYimg]; exact image_subset_image hAY
  have hB'sub : B.image T ⊆ Y' := by rw [← hYimg]; exact image_subset_image hBY
  have hA'3 : (A.image T).card = 3 := by rw [card_image_of_injective A hT_inj, hA3]
  have hB'3 : (B.image T).card = 3 := by rw [card_image_of_injective B hT_inj, hB3]
  have push_circ {C : Finset ℝ²} (hCr : OnCircleOfRadius C r) :
      OnCircleOfRadius (C.image T) (lam * r) := by
    obtain ⟨o, ho⟩ := hCr
    refine ⟨T o, fun p hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    rw [hT_dist, ho x hx]
  have hEqImg : A.image T = B.image T := by
    by_contra hne
    exact hY'dist (A.image T) hA'sub (B.image T) hB'sub hA'3 hB'3 hne (lam * r)
      (push_circ hAr) (push_circ hBr)
  ext x
  constructor <;> intro hx
  · have : T x ∈ B.image T := hEqImg ▸ mem_image_of_mem T hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp this
    exact hT_inj hyx ▸ hy
  · have : T x ∈ A.image T := hEqImg.symm ▸ mem_image_of_mem T hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp this
    exact hT_inj hyx ▸ hy


/- Section 2: Fan four-cycles, parallelograms, and rectangular hyperbolas -/

lemma reflected_dist (p q x : ℝ²) : dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1; abel

lemma chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso; apply hab; ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h; rw [h, add_comm]

lemma reflect_circle (p q : ℝ²) {S S' : Finset ℝ²} (hS : ∀ y ∈ S', p + q - y ∈ S) (s : ℝ) :
    OnCircleOfRadius S s → OnCircleOfRadius S' s := by
  rintro ⟨o, ho⟩
  refine ⟨p + q - o, fun y hy => ?_⟩
  have := ho _ (hS y hy)
  rw [← this, dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1; abel

lemma distinct4 {α : Type*} [DecidableEq α] {b₁ b₂ b₃ b₄ : α}
    (h : ({b₁, b₂, b₃, b₄} : Finset α).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : α) : ({x, y, z} : Finset α).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset α) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

lemma centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e; subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma complex_sq_eq {u1 v1 u2 v2 : ℝ}
    (h1 : u1 ^ 2 - v1 ^ 2 = u2 ^ 2 - v2 ^ 2) (h2 : 2 * u1 * v1 = 2 * u2 * v2) :
    (u1 = u2 ∧ v1 = v2) ∨ (u1 = -u2 ∧ v1 = -v2) := by
  have hsq_eq : (u1 ^ 2 + v1 ^ 2) ^ 2 = (u2 ^ 2 + v2 ^ 2) ^ 2 := by
    have e1 : (u1 ^ 2 - v1 ^ 2) ^ 2 + (2 * u1 * v1) ^ 2 = (u1 ^ 2 + v1 ^ 2) ^ 2 := by ring
    have e2 : (u2 ^ 2 - v2 ^ 2) ^ 2 + (2 * u2 * v2) ^ 2 = (u2 ^ 2 + v2 ^ 2) ^ 2 := by ring
    rw [← e1, ← e2, h1, h2]
  have hnorm : u1 ^ 2 + v1 ^ 2 = u2 ^ 2 + v2 ^ 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
    · exact h
    · nlinarith
  have hu_sq : u1 ^ 2 = u2 ^ 2 := by linarith
  have hv_sq : v1 ^ 2 = v2 ^ 2 := by linarith
  have hprod : u1 * v1 = u2 * v2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq with hu | hu <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq with hv | hv
  · exact Or.inl ⟨hu, hv⟩
  · by_cases hu0 : u2 = 0
    · rw [hu0] at hu; exact Or.inr ⟨by linarith, hv⟩
    · have hv0 : v2 = 0 := (mul_eq_zero.mp (by rw [hu, hv] at hprod; linarith)).resolve_left hu0
      rw [hv0] at hv; exact Or.inl ⟨hu, by linarith⟩
  · by_cases hv0 : v2 = 0
    · rw [hv0] at hv; exact Or.inr ⟨hu, by linarith⟩
    · have hu0 : u2 = 0 := (mul_eq_zero.mp (by rw [hu, hv] at hprod; linarith)).resolve_right hv0
      rw [hu0] at hu; exact Or.inl ⟨by linarith, hv⟩
  · exact Or.inr ⟨hu, hv⟩

lemma fan_core (a0 a1 p1 p2 p3 p4 q1 q2 q3 q4 r : ℝ)
    (h1 : (p1 - a0) ^ 2 + (q1 - a1) ^ 2 = r ^ 2)
    (h2 : (p2 - a0) ^ 2 + (q2 - a1) ^ 2 = r ^ 2)
    (h3 : (p3 - a0) ^ 2 + (q3 - a1) ^ 2 = r ^ 2)
    (h4 : (p4 - a0) ^ 2 + (q4 - a1) ^ 2 = r ^ 2) (M0 M1 : ℝ)
    (hM0 : M0 = (p1 + p2 - a0) + (p1 + p3 - a0) + (p3 + p4 - a0) + (p2 + p4 - a0))
    (hM1 : M1 = (q1 + q2 - a1) + (q1 + q3 - a1) + (q3 + q4 - a1) + (q2 + q4 - a1)) :
    (((4 * (p1 + p2 - a0) - M0) ^ 2 - (4 * (q1 + q2 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) *
      (2 * (4 * (p1 + p3 - a0) - M0) * (4 * (q1 + q3 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) -
    (2 * (4 * (p1 + p2 - a0) - M0) * (4 * (q1 + q2 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) *
      (((4 * (p1 + p3 - a0) - M0) ^ 2 - (4 * (q1 + q3 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) = 0 := by
  subst hM0 hM1
  linear_combination
    (-256 * (2*a0*q2 - 2*a0*q3 - 2*a1*p2 + 2*a1*p3 + p2*q3 + p2*q4 - p3*q2 - p3*q4
      - p4*q2 + p4*q3)) * h1
    + (-256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q3 + p1*q4 - p3*q1 + p3*q4
      - p4*q1 - p4*q3)) * h2
    + (256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q2 + p1*q4 - p2*q1 + p2*q4
      - p4*q1 - p4*q2)) * h3
    + (-256 * (-2*a0*q2 + 2*a0*q3 + 2*a1*p2 - 2*a1*p3 + p1*q2 - p1*q3 - p2*q1 - p2*q3
      + p3*q1 + p3*q2)) * h4

lemma apex_geom {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    let M := b₁ + b₂ + b₃ + b₄
    b₁ + b₃ = b₂ + b₄ ∧
    (((4 * b₁ 0 - M 0) ^ 2 - (4 * b₁ 1 - M 1) ^ 2) - ((4 * a 0 - M 0) ^ 2 - (4 * a 1 - M 1) ^ 2)) *
      (2 * (4 * b₂ 0 - M 0) * (4 * b₂ 1 - M 1) - 2 * (4 * a 0 - M 0) * (4 * a 1 - M 1)) -
    (2 * (4 * b₁ 0 - M 0) * (4 * b₁ 1 - M 1) - 2 * (4 * a 0 - M 0) * (4 * a 1 - M 1)) *
      (((4 * b₂ 0 - M 0) ^ 2 - (4 * b₂ 1 - M 1) ^ 2) - ((4 * a 0 - M 0) ^ 2 - (4 * a 1 - M 1) ^ 2)) = 0 := by
  intro M
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp)) (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp)) (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp)) (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp)) (k₄ b₃ (by simp))
  have hpara : b₁ + b₃ = b₂ + b₄ := by
    have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by rw [hb, hc, hd, he]; abel
    have k := congrArg (fun z => z - (a + a)) this
    have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
    have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
    change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
    rwa [l, m] at k
  refine ⟨hpara, ?_⟩
  have coord (x p q : ℝ²) (h : a + x = p + q) (i : Fin 2) : x i = p i + q i - a i := by
    have := congrArg (fun z : ℝ² => z i) h
    simp only [PiLp.add_apply] at this; linarith
  have hb0 := coord b₁ o₁ o₂ hb 0; have hb1 := coord b₁ o₁ o₂ hb 1
  have hc0 := coord b₂ o₁ o₃ hc 0; have hc1 := coord b₂ o₁ o₃ hc 1
  have he0 := coord b₃ o₃ o₄ he 0; have he1 := coord b₃ o₃ o₄ he 1
  have hd0 := coord b₄ o₂ o₄ hd 0; have hd1 := coord b₄ o₂ o₄ hd 1
  have sq (o : ℝ²) (h : dist a o = r) : (o 0 - a 0) ^ 2 + (o 1 - a 1) ^ 2 = r ^ 2 := by
    rw [← h, dist_comm, dist_sq]
  have hM0 : M 0 = (o₁ 0 + o₂ 0 - a 0) + (o₁ 0 + o₃ 0 - a 0) + (o₃ 0 + o₄ 0 - a 0) + (o₂ 0 + o₄ 0 - a 0) := by
    dsimp only [M]; simp only [PiLp.add_apply]; linarith
  have hM1 : M 1 = (o₁ 1 + o₂ 1 - a 1) + (o₁ 1 + o₃ 1 - a 1) + (o₃ 1 + o₄ 1 - a 1) + (o₂ 1 + o₄ 1 - a 1) := by
    dsimp only [M]; simp only [PiLp.add_apply]; linarith
  have K := fan_core (a 0) (a 1) (o₁ 0) (o₂ 0) (o₃ 0) (o₄ 0) (o₁ 1) (o₂ 1) (o₃ 1) (o₄ 1) r
    (sq o₁ (k₁ a (by simp))) (sq o₂ (k₂ a (by simp))) (sq o₃ (k₃ a (by simp))) (sq o₄ (k₄ a (by simp)))
    (M 0) (M 1) hM0 hM1
  rw [← hb0, ← hb1, ← hc0, ← hc1] at K
  exact K

lemma fan_le_M (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²)) :
    ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
    ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card := by
  obtain ⟨c, track, _⟩ := Erdos827RefinedGeo.radius_coloring X gp
  apply card_le_card
  intro Q hQ
  obtain ⟨hQ4, a, ha, haQ, r, b₁, b₂, b₃, b₄, hQe, c12, c23, c34, c41⟩ := mem_filter.mp hQ
  obtain ⟨hQX, hQc⟩ := mem_powersetCard.mp hQ4
  have h1 : b₁ ∈ X := hQX (hQe ▸ by simp)
  have h2 : b₂ ∈ X := hQX (hQe ▸ by simp)
  have h3 : b₃ ∈ X := hQX (hQe ▸ by simp)
  have h4 : b₄ ∈ X := hQX (hQe ▸ by simp)
  have a1 : a ≠ b₁ := fun e => haQ (hQe ▸ e ▸ by simp)
  have a2 : a ≠ b₂ := fun e => haQ (hQe ▸ e ▸ by simp)
  have a3 : a ≠ b₃ := fun e => haQ (hQe ▸ e ▸ by simp)
  have a4 : a ≠ b₄ := fun e => haQ (hQe ▸ e ▸ by simp)
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ hQc)
  have hpara := (apex_geom gp.2 ha h1 h2 h3 h4 a1 a2 a3 a4 ⟨d12, d13, d14, d23, d24, d34⟩ c12 c23 c34 c41).1
  refine mem_filter.mpr ⟨hQ4, ?_⟩
  let T1 : Finset ℝ² := {b₁, b₂, b₃}
  let T2 : Finset ℝ² := {b₃, b₄, b₁}
  let T3 : Finset ℝ² := {b₂, b₃, b₄}
  let T4 : Finset ℝ² := {b₄, b₁, b₂}
  have hT1c : T1.card = 3 := card_eq_three.mpr ⟨b₁, b₂, b₃, d12, d13, d23, rfl⟩
  have hT2c : T2.card = 3 := card_eq_three.mpr ⟨b₃, b₄, b₁, d34, d13.symm, d14.symm, rfl⟩
  have hT3c : T3.card = 3 := card_eq_three.mpr ⟨b₂, b₃, b₄, d23, d24, d34, rfl⟩
  have hT4c : T4.card = 3 := card_eq_three.mpr ⟨b₄, b₁, b₂, d14.symm, d24.symm, d12, rfl⟩
  have hT1Q : T1 ⊆ Q := by rw [hQe]; intro x hx; simp [T1] at hx ⊢; tauto
  have hT2Q : T2 ⊆ Q := by rw [hQe]; intro x hx; simp [T2] at hx ⊢; tauto
  have hT3Q : T3 ⊆ Q := by rw [hQe]; intro x hx; simp [T3] at hx ⊢; tauto
  have hT4Q : T4 ⊆ Q := by rw [hQe]; intro x hx; simp [T4] at hx ⊢; tauto
  have r12 : ∃ s, OnCircleOfRadius T1 s ∧ OnCircleOfRadius T2 s := by
    refine ⟨c T1, (track T1 (hT1Q.trans hQX) hT1c (c T1)).mp rfl,
      reflect_circle b₁ b₃ (fun y hy => ?_) (c T1) ((track T1 (hT1Q.trans hQX) hT1c (c T1)).mp rfl)⟩
    simp only [T1, T2, mem_insert, mem_singleton] at hy ⊢
    rcases hy with rfl | rfl | rfl
    · exact Or.inl (by abel)
    · exact Or.inr (Or.inl (by rw [hpara]; abel))
    · exact Or.inr (Or.inr (by abel))
  have r34 : ∃ s, OnCircleOfRadius T3 s ∧ OnCircleOfRadius T4 s := by
    refine ⟨c T3, (track T3 (hT3Q.trans hQX) hT3c (c T3)).mp rfl,
      reflect_circle b₁ b₃ (fun y hy => ?_) (c T3) ((track T3 (hT3Q.trans hQX) hT3c (c T3)).mp rfl)⟩
    simp only [T3, T4, mem_insert, mem_singleton] at hy ⊢
    rcases hy with rfl | rfl | rfl
    · exact Or.inl (by rw [hpara]; abel)
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (by rw [hpara]; abel))
  have n12 : T1 ≠ T2 := fun e => by
    have : b₂ ∈ T2 := e ▸ (by simp [T1] : b₂ ∈ T1)
    simp [T2, d12.symm, d23, d24] at this
  have n34 : T3 ≠ T4 := fun e => by
    have : b₃ ∈ T4 := e ▸ (by simp [T3] : b₃ ∈ T3)
    simp [T4, d13.symm, d23.symm, d34] at this
  have n13 : T1 ≠ T3 := fun e => by
    have : b₁ ∈ T3 := e ▸ (by simp [T1] : b₁ ∈ T1)
    simp [T3, d12, d13, d14] at this
  have n14 : T1 ≠ T4 := fun e => by
    have : b₃ ∈ T4 := e ▸ (by simp [T1] : b₃ ∈ T1)
    simp [T4, d13.symm, d23.symm, d34] at this
  have n23 : T2 ≠ T3 := fun e => by
    have : b₁ ∈ T3 := e ▸ (by simp [T2] : b₁ ∈ T2)
    simp [T3, d12, d13, d14] at this
  have n24 : T2 ≠ T4 := fun e => by
    have : b₃ ∈ T4 := e ▸ (by simp [T2] : b₃ ∈ T2)
    simp [T4, d13.symm, d23.symm, d34] at this
  have sub : ({(T1, T2), (T2, T1), (T3, T4), (T4, T3)} : Finset (Finset ℝ² × Finset ℝ²)) ⊆
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT1Q, hT1c⟩,
        mem_powersetCard.mpr ⟨hT2Q, hT2c⟩⟩, n12.symm, r12⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT2Q, hT2c⟩,
        mem_powersetCard.mpr ⟨hT1Q, hT1c⟩⟩, n12, let ⟨s, hs1, hs2⟩ := r12; ⟨s, hs2, hs1⟩⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT3Q, hT3c⟩,
        mem_powersetCard.mpr ⟨hT4Q, hT4c⟩⟩, n34.symm, r34⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT4Q, hT4c⟩,
        mem_powersetCard.mpr ⟨hT3Q, hT3c⟩⟩, n34, let ⟨s, hs1, hs2⟩ := r34; ⟨s, hs2, hs1⟩⟩
  have c4 : ({(T1, T2), (T2, T1), (T3, T4), (T4, T3)} : Finset (Finset ℝ² × Finset ℝ²)).card = 4 := by
    rw [card_insert_of_notMem (by simp [n12, n13, n14]),
      card_insert_of_notMem (by simp [n23, n24]),
      card_pair (fun e => n34 (Prod.mk.inj e).1)]
  rw [← c4]
  exact card_le_card sub

lemma fan_incidences_le_28P (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (hhyp : ∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
      (X.filter fun x => α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card ≤ 32) :
    ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
    28 * ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card := by
  let isFan (a : ℝ²) (Q : Finset ℝ²) : Prop :=
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
      OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r
  let Pset := (X.powersetCard 4).filter fun Q => ∃ a ∈ X, a ∉ Q ∧ isFan a Q
  have hlhs : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (isFan a)).card) =
      ∑ Q ∈ Pset, (X.filter fun a => a ∉ Q ∧ isFan a Q).card := by
    have step' (a : ℝ²) (ha : a ∈ X) : (((X.erase a).powersetCard 4).filter (isFan a)).card =
        (Pset.filter fun Q => a ∉ Q ∧ isFan a Q).card := by
      congr 1; ext Q
      simp only [mem_filter, mem_powersetCard, Pset]
      constructor
      · rintro ⟨⟨hsub, h4⟩, hf⟩
        have haQ : a ∉ Q := fun h => notMem_erase a X (hsub h)
        have hQX : Q ⊆ X := hsub.trans (erase_subset a X)
        exact ⟨⟨⟨hQX, h4⟩, ⟨a, ha, haQ, hf⟩⟩, haQ, hf⟩
      · rintro ⟨⟨⟨hQX, h4⟩, _⟩, haQ, hf⟩
        exact ⟨⟨fun x hx => mem_erase.mpr ⟨fun e => haQ (e ▸ hx), hQX hx⟩, h4⟩, hf⟩
    rw [sum_congr rfl step', exchange X Pset (fun a Q => a ∉ Q ∧ isFan a Q)]
  rw [hlhs]
  calc ∑ Q ∈ Pset, (X.filter fun a => a ∉ Q ∧ isFan a Q).card
      ≤ ∑ _Q ∈ Pset, 28 := sum_le_sum fun Q hQ => ?_
    _ = 28 * Pset.card := by rw [sum_const, smul_eq_mul, mul_comm]
  obtain ⟨hQ4, a₀, ha₀X, ha₀Q, r₀, b₁, b₂, b₃, b₄, hQe, c12, c23, c34, c41⟩ := mem_filter.mp hQ
  obtain ⟨hQX, hQc⟩ := mem_powersetCard.mp hQ4
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ hQc)
  have hb₁ : b₁ ∈ X := hQX (hQe ▸ by simp)
  have hb₂ : b₂ ∈ X := hQX (hQe ▸ by simp)
  have hb₃ : b₃ ∈ X := hQX (hQe ▸ by simp)
  have hb₄ : b₄ ∈ X := hQX (hQe ▸ by simp)
  have ha01 : a₀ ≠ b₁ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha02 : a₀ ≠ b₂ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha03 : a₀ ≠ b₃ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha04 : a₀ ≠ b₄ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have hpara0 := (apex_geom gp.2 ha₀X hb₁ hb₂ hb₃ hb₄ ha01 ha02 ha03 ha04
    ⟨d12, d13, d14, d23, d24, d34⟩ c12 c23 c34 c41).1
  let M : ℝ² := b₁ + b₂ + b₃ + b₄
  let c : ℝ² := (1 / 4 : ℝ) • M
  have hc0 : c 0 = M 0 / 4 := by simp [c]; ring
  have hc1 : c 1 = M 1 / 4 := by simp [c]; ring
  let sx (x : ℝ²) : ℝ := (4 * x 0 - M 0) ^ 2 - (4 * x 1 - M 1) ^ 2
  let sy (x : ℝ²) : ℝ := 2 * (4 * x 0 - M 0) * (4 * x 1 - M 1)
  let α : ℝ := sy b₂ - sy b₁
  let β : ℝ := -(sx b₂ - sx b₁)
  let γ : ℝ := α * ((b₁ 0 - c 0) ^ 2 - (b₁ 1 - c 1) ^ 2) + 2 * β * (b₁ 0 - c 0) * (b₁ 1 - c 1)
  have hab : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    have hα : α = 0 := by nlinarith only [h0]
    have hβ : β = 0 := by nlinarith only [h0]
    have hsx : sx b₁ = sx b₂ := by dsimp only [β] at hβ; linarith only [hβ]
    have hsy : sy b₁ = sy b₂ := by dsimp only [α] at hα; linarith only [hα]
    rcases complex_sq_eq hsx hsy with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact d12 (ext2 (by linarith only [hu]) (by linarith only [hv]))
    · have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
      have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
      simp only [PiLp.add_apply] at hp0 hp1
      have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
      have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
      exact d23 (ext2 (by linarith only [hu, hp0, hM0]) (by linarith only [hv, hp1, hM1]))
  let H := X.filter fun x =>
    α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ
  have hH_iff (x : ℝ²) :
      (α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ) ↔
      ((sx b₁ - sx x) * (sy b₂ - sy x) - (sy b₁ - sy x) * (sx b₂ - sx x) = 0) := by
    have heq : 16 * (α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) - γ) =
        -((sx b₁ - sx x) * (sy b₂ - sy x) - (sy b₁ - sy x) * (sx b₂ - sx x)) := by
      dsimp only [α, β, γ, sx, sy]
      rw [hc0, hc1]; ring
    constructor <;> intro h <;> linarith only [heq, h]
  have hsq13 : sx b₃ = sx b₁ ∧ sy b₃ = sy b₁ := by
    have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
    have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
    simp only [PiLp.add_apply] at hp0 hp1
    have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
    have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
    have e0 : 4 * b₃ 0 - M 0 = -(4 * b₁ 0 - M 0) := by linarith only [hp0, hM0]
    have e1 : 4 * b₃ 1 - M 1 = -(4 * b₁ 1 - M 1) := by linarith only [hp1, hM1]
    exact ⟨by dsimp only [sx]; rw [e0, e1]; ring, by dsimp only [sy]; rw [e0, e1]; ring⟩
  have hsq24 : sx b₄ = sx b₂ ∧ sy b₄ = sy b₂ := by
    have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
    have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
    simp only [PiLp.add_apply] at hp0 hp1
    have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
    have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
    have e0 : 4 * b₄ 0 - M 0 = -(4 * b₂ 0 - M 0) := by linarith only [hp0, hM0]
    have e1 : 4 * b₄ 1 - M 1 = -(4 * b₂ 1 - M 1) := by linarith only [hp1, hM1]
    exact ⟨by dsimp only [sx]; rw [e0, e1]; ring, by dsimp only [sy]; rw [e0, e1]; ring⟩
  have hQH : Q ⊆ H := by
    intro x hx
    refine mem_filter.mpr ⟨hQX hx, (hH_iff x).mpr ?_⟩
    rw [hQe] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · ring
    · ring
    · rw [hsq13.1, hsq13.2]; ring
    · rw [hsq24.1, hsq24.2]; ring
  have hAH : (X.filter fun a => a ∉ Q ∧ isFan a Q) ⊆ H := by
    intro a ha
    obtain ⟨haX, haQ, r, c₁, c₂, c₃, c₄, hQce, k12, k23, k34, k41⟩ := mem_filter.mp ha
    obtain ⟨e12, e13, e14, e23, e24, e34⟩ := distinct4 (hQce ▸ hQc)
    have hc1' : c₁ ∈ X := hQX (hQce ▸ by simp)
    have hc2' : c₂ ∈ X := hQX (hQce ▸ by simp)
    have hc3' : c₃ ∈ X := hQX (hQce ▸ by simp)
    have hc4' : c₄ ∈ X := hQX (hQce ▸ by simp)
    have ac1 : a ≠ c₁ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac2 : a ≠ c₂ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac3 : a ≠ c₃ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac4 : a ≠ c₄ := fun e => haQ (hQce ▸ e ▸ by simp)
    have hgeom := apex_geom gp.2 haX hc1' hc2' hc3' hc4' ac1 ac2 ac3 ac4
      ⟨e12, e13, e14, e23, e24, e34⟩ k12 k23 k34 k41
    have hMeq : c₁ + c₂ + c₃ + c₄ = M := by
      have hsumQ (x₁ x₂ x₃ x₄ : ℝ²) (h : Q = {x₁, x₂, x₃, x₄})
          (hd : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄) :
          ∑ x ∈ Q, x = x₁ + x₂ + x₃ + x₄ := by
        rw [h, sum_insert (by simp [hd.1, hd.2.1, hd.2.2.1]),
          sum_insert (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
          sum_pair hd.2.2.2.2.2]; abel
      rw [← hsumQ c₁ c₂ c₃ c₄ hQce ⟨e12, e13, e14, e23, e24, e34⟩,
        hsumQ b₁ b₂ b₃ b₄ hQe ⟨d12, d13, d14, d23, d24, d34⟩]
    have hcol_c : (sx c₁ - sx a) * (sy c₂ - sy a) - (sy c₁ - sy a) * (sx c₂ - sx a) = 0 := by
      dsimp only [sx, sy]; rw [← hMeq]; exact hgeom.2
    have hsq_mem (x : ℝ²) (hx : x ∈ Q) :
        (sx x = sx b₁ ∧ sy x = sy b₁) ∨ (sx x = sx b₂ ∧ sy x = sy b₂) := by
      rw [hQe] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl hsq13
      · exact Or.inr hsq24
    have hne_sq : ¬ (sx c₁ = sx c₂ ∧ sy c₁ = sy c₂) := by
      rintro ⟨hsx, hsy⟩
      rcases complex_sq_eq hsx hsy with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact e12 (ext2 (by linarith only [hu]) (by linarith only [hv]))
      · have hp0 := congrArg (fun z : ℝ² => z 0) hgeom.1
        have hp1 := congrArg (fun z : ℝ² => z 1) hgeom.1
        simp only [PiLp.add_apply] at hp0 hp1
        have hM0 : M 0 = c₁ 0 + c₂ 0 + c₃ 0 + c₄ 0 := by rw [← hMeq]; simp only [PiLp.add_apply]
        have hM1 : M 1 = c₁ 1 + c₂ 1 + c₃ 1 + c₄ 1 := by rw [← hMeq]; simp only [PiLp.add_apply]
        exact e23 (ext2 (by linarith only [hu, hp0, hM0]) (by linarith only [hv, hp1, hM1]))
    refine mem_filter.mpr ⟨haX, (hH_iff a).mpr ?_⟩
    rcases hsq_mem c₁ (hQce ▸ by simp) with ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ <;>
      rcases hsq_mem c₂ (hQce ▸ by simp) with ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩
    · exact (hne_sq ⟨h1x.trans h2x.symm, h1y.trans h2y.symm⟩).elim
    · rw [h1x, h1y, h2x, h2y] at hcol_c; exact hcol_c
    · rw [h1x, h1y, h2x, h2y] at hcol_c; linarith only [hcol_c]
    · exact (hne_sq ⟨h1x.trans h2x.symm, h1y.trans h2y.symm⟩).elim
  have hdisj : Disjoint Q (X.filter fun a => a ∉ Q ∧ isFan a Q) := by
    rw [disjoint_left]
    intro x hxQ hxF
    exact (mem_filter.mp hxF).2.1 hxQ
  have hunion : Q ∪ (X.filter fun a => a ∉ Q ∧ isFan a Q) ⊆ H := union_subset hQH hAH
  have hcard_le := card_le_card hunion
  rw [card_union_of_disjoint hdisj, hQc] at hcard_le
  have hH32 := hhyp c α β γ hab
  change H.card ≤ 32 at hH32
  omega

/- Section 3: Refined vertex budget + sharpened edge-pair inequality `f(m,k) ≤ 17m + 14k` -/

lemma nat_mk_bound1 {m a : ℕ} (hma : 4 * m ≤ 72 + a) (ham : a ≤ 2 * m) :
    m * (m - 1) ≤ 17 * m + 9 * a := by
  have hm : m ≤ 36 := by omega
  by_cases h : m ≤ 18
  · have : m * (m - 1) ≤ 17 * m := by
      cases m with
      | zero => simp
      | succ k =>
        have : k ≤ 17 := by omega
        calc (k + 1) * k = k * (k + 1) := mul_comm _ _
          _ ≤ 17 * (k + 1) := Nat.mul_le_mul_right _ this
    omega
  · have h1 : m * (m - 1) = 17 * m + m * (m - 18) := by
      have : m - 1 = 17 + (m - 18) := by omega
      rw [this, mul_add, mul_comm m 17]
    have h2 : m * (m - 18) ≤ 36 * (m - 18) := Nat.mul_le_mul_right _ hm
    have h3 : 4 * (m - 18) ≤ a := by omega
    have h4 : 36 * (m - 18) = 9 * (4 * (m - 18)) := by ring
    have h5 : 9 * (4 * (m - 18)) ≤ 9 * a := Nat.mul_le_mul_left 9 h3
    omega

lemma nat_mk_bound2 {m a : ℕ} (hma : 4 * m ≤ 72 + a) (ham : a ≤ 2 * m) :
    m * (m - 1) ≤ a + 2 * (a - m) + 17 * m + 7 * a := by
  have hm : m ≤ 36 := by omega
  by_cases hle : a ≤ m
  · have hm24 : m ≤ 24 := by omega
    have h0 : a - m = 0 := by omega
    rw [h0]
    by_cases h18 : m ≤ 18
    · have : m * (m - 1) ≤ 17 * m := by
        cases m with
        | zero => simp
        | succ k =>
          have : k ≤ 17 := by omega
          calc (k + 1) * k = k * (k + 1) := mul_comm _ _
            _ ≤ 17 * (k + 1) := Nat.mul_le_mul_right _ this
      omega
    · have h1 : m * (m - 1) = 17 * m + m * (m - 18) := by
        have : m - 1 = 17 + (m - 18) := by omega
        rw [this, mul_add, mul_comm m 17]
      have h2 : m * (m - 18) ≤ 24 * (m - 18) := Nat.mul_le_mul_right _ hm24
      have h3 : 4 * (m - 18) ≤ a := by omega
      have h4 : 24 * (m - 18) = 6 * (4 * (m - 18)) := by ring
      have h5 : 6 * (4 * (m - 18)) ≤ 6 * a := Nat.mul_le_mul_left 6 h3
      omega
  · have hsub : 2 * (a - m) + 2 * m = 2 * a := by omega
    by_cases h16 : m ≤ 16
    · have : m * (m - 1) ≤ 15 * m := by
        cases m with
        | zero => simp
        | succ k =>
          have : k ≤ 15 := by omega
          calc (k + 1) * k = k * (k + 1) := mul_comm _ _
            _ ≤ 15 * (k + 1) := Nat.mul_le_mul_right _ this
      omega
    · by_cases h26 : m ≤ 26
      · have h1 : m * (m - 1) + 2 * m = 17 * m + m * (m - 16) := by
          have : m - 1 + 2 = 17 + (m - 16) := by omega
          calc m * (m - 1) + 2 * m = m * (m - 1 + 2) := by ring
            _ = m * (17 + (m - 16)) := by rw [this]
            _ = 17 * m + m * (m - 16) := by ring
        have h2 : m * (m - 16) ≤ m * 10 := Nat.mul_le_mul_left m (by omega)
        omega
      · have h1 : m * (m - 1) + 2 * m = 17 * m + m * (m - 16) := by
          have : m - 1 + 2 = 17 + (m - 16) := by omega
          calc m * (m - 1) + 2 * m = m * (m - 1 + 2) := by ring
            _ = m * (17 + (m - 16)) := by rw [this]
            _ = 17 * m + m * (m - 16) := by ring
        have h2 : m * (m - 16) + 720 ≤ 40 * m := by
          interval_cases m <;> decide
        omega

lemma shadow_naive {α : Type*} [DecidableEq α] (X : Finset α) (D : Finset (Finset α))
    (hX : X.card = 37) (hd : D ⊆ X.powersetCard 4) :
    ((X.powersetCard 5).filter fun Y => ∃ d ∈ D, d ⊆ Y).card ≤ 33 * D.card := by
  let Z := X.powersetCard 5
  have kz : (∑ Y ∈ Z, (D.filter (· ⊆ Y)).card) = 33 * D.card := by
    rw [exchange Z D (fun Y d => d ⊆ Y)]
    have one (d) (h : d ∈ D) : (Z.filter (d ⊆ ·)).card = 33 := by
      obtain ⟨s, sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [Z]
      rw [card_filter_powersetCard_subset _ _ _ s (by omega), sz, hX]; decide
    simpa [mul_comm] using sum_congr rfl one
  rw [← kz, card_filter]
  apply sum_le_sum
  intro Y _
  by_cases h : ∃ d ∈ D, d ⊆ Y
  · simp only [h, ite_true]
    exact card_pos.mpr (filter_nonempty_iff.mpr h)
  · simp [h]

lemma class_le_four {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) (r : ℝ) :
    ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card ≤ 4 := by
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have dbl := exchange Q ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)) (fun u e => u ∈ e)
  have rhs : ∀ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r),
      (Q.filter (fun u => u ∈ e)).card = 2 := by
    intro e he
    obtain ⟨eQ, e2⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    have : Q.filter (fun u => u ∈ e) = e := by
      ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨eQ h, h⟩⟩
    rw [this, e2]
  have lhs : ∀ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 2 := by
    intro u hu
    have uX : u ∈ X := erase_subset a X (QX hu)
    have au : a ≠ u := fun h => by rw [← h] at hu; exact notMem_erase a X (QX hu)
    have B2 : ({a, u} : Finset α).card = 2 := card_pair au
    have BX : ({a, u} : Finset α) ⊆ X := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [mem_singleton.mp hx]; exact uX
    have fib := edge_fiber X {a, u} c r B2 (edges _ BX B2 r)
    refine le_trans (card_le_card_of_injOn (fun e => insert a e) ?_ ?_) fib
    · intro e he
      obtain ⟨he, ue⟩ := mem_filter.mp he
      obtain ⟨he, col⟩ := mem_filter.mp he
      obtain ⟨eQ, e2⟩ := mem_powersetCard.mp he
      have ae : a ∉ e := fun h => notMem_erase a X (QX (eQ h))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, col⟩
      · exact insert_subset ha (eQ.trans (QX.trans (erase_subset a X)))
      · rw [card_insert_of_notMem ae, e2]
      · intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · rw [mem_singleton.mp hx]; exact mem_insert_of_mem ue
    · intro e he e' he' h
      have ae : a ∉ e := fun k => notMem_erase a X
        (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).1).1).1 k))
      have ae' : a ∉ e' := fun k => notMem_erase a X
        (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he').1).1).1 k))
      have h' : insert a e = insert a e' := h
      rw [← erase_insert ae, h', erase_insert ae']
  have := sum_le_sum lhs
  rw [dbl, sum_congr rfl rhs, sum_const, smul_eq_mul, sum_const, smul_eq_mul, Q4] at this
  omega

lemma big_le_four {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)).card ≤ 4 := by
  have Q4 := (mem_powersetCard.mp hQ).2
  by_cases h : ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)) = ∅
  · rw [h, card_empty]; omega
  obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨-, h4₀⟩ := mem_filter.mp he₀
  have sub : ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)) ⊆
      (Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀)) := by
    intro e he
    obtain ⟨heQ, h4⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨heQ, ?_⟩
    by_contra hne
    have empty : ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))) ∩
        ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀))) = ∅ := by
      ext x; simp only [mem_inter, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩; exact hne (h1.symm.trans h2)
    have u := card_union_add_card_inter
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e)))
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀)))
    rw [empty, card_empty] at u
    have le := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))) ∪
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀))) ⊆ Q.powersetCard 2)
    rw [card_powersetCard, Q4] at le
    have : Nat.choose 4 2 = 6 := by decide
    omega
  exact (card_le_card sub).trans (class_le_four X c edges ha hQ _)

lemma recover {α : Type*} [DecidableEq α] {w q : Finset α} {a : α} (wq : w ∩ q = {a}) (aq : a ∈ q) :
    q = insert a (((w ∪ q).erase a) \ w) := by
  ext z; simp only [mem_insert, mem_sdiff, mem_erase, mem_union]
  constructor
  · intro hz
    by_cases za : z = a
    · exact Or.inl za
    · refine Or.inr ⟨⟨za, Or.inr hz⟩, fun zw => za ?_⟩
      have : z ∈ w ∩ q := mem_inter.mpr ⟨zw, hz⟩
      rw [wq] at this; exact mem_singleton.mp this
  · rintro (rfl | ⟨⟨-, zw | zq⟩, nw⟩)
    · exact aq
    · exact absurd zw nw
    · exact zq

lemma no_three_tri {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a u : α} (ua : u ≠ a) {t₁ t₂ t₃ : Finset α} (h1 : t₁ ∈ X.powersetCard 3)
    (h2 : t₂ ∈ X.powersetCard 3) (h3 : t₃ ∈ X.powersetCard 3)
    (a1 : a ∈ t₁) (u1 : u ∈ t₁) (a2 : a ∈ t₂) (u2 : u ∈ t₂) (a3 : a ∈ t₃) (u3 : u ∈ t₃)
    (c2 : c t₂ = c t₁) (c3 : c t₃ = c t₁) (n12 : t₁ ≠ t₂) (n13 : t₁ ≠ t₃) (n23 : t₂ ≠ t₃) :
    False := by
  have B2 : ({a, u} : Finset α).card = 2 := card_pair (Ne.symm ua)
  have psub (t : Finset α) (at_ : a ∈ t) (ut : u ∈ t) : ({a, u} : Finset α) ⊆ t := by
    intro z hz; rcases mem_insert.mp hz with rfl | hz
    · exact at_
    · rw [mem_singleton.mp hz]; exact ut
  have BX : ({a, u} : Finset α) ⊆ X := (psub t₁ a1 u1).trans (mem_powersetCard.mp h1).1
  have fib := edge_fiber X {a, u} c (c t₁) B2 (edges _ BX B2 _)
  have sub : ({t₁, t₂, t₃} : Finset (Finset α)) ⊆
      ((X.powersetCard 3).filter (({a, u} : Finset α) ⊆ ·)).filter (fun T => c T = c t₁) := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1, psub _ a1 u1⟩, rfl⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h2, psub _ a2 u2⟩, c2⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3, psub _ a3 u3⟩, c3⟩
  have := card_le_card sub
  rw [card_eq_three.mpr ⟨_, _, _, n12, n13, n23, rfl⟩] at this
  omega

lemma two_middles {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a : α} {w q h h' : Finset α}
    (w3 : w ∈ X.powersetCard 3) (q3 : q ∈ X.powersetCard 3) (h3 : h ∈ X.powersetCard 3)
    (h3' : h' ∈ X.powersetCard 3)
    (hw : a ∈ h ∧ a ∈ w ∧ h ≠ w ∧ c h = c w ∧ (h ∩ w).card = 2)
    (hq : a ∈ h ∧ a ∈ q ∧ h ≠ q ∧ c h = c q ∧ (h ∩ q).card = 2)
    (hw' : a ∈ h' ∧ a ∈ w ∧ h' ≠ w ∧ c h' = c w ∧ (h' ∩ w).card = 2)
    (hq' : a ∈ h' ∧ a ∈ q ∧ h' ≠ q ∧ c h' = c q ∧ (h' ∩ q).card = 2)
    (wq : w ≠ q) (iwq : (w ∩ q).card ≠ 2) (hh : h ≠ h') :
    w ∩ q = {a} ∧ (w ∪ q).erase a ∈ (X.erase a).powersetCard 4 ∧
    (∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α, (w ∪ q).erase a = {b₁, b₂, b₃, b₄} ∧
      c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧ c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r) ∧
    w.erase a ∈ ((((w ∪ q).erase a).powersetCard 2).filter (fun e => 4 ≤
      ((((w ∪ q).erase a).powersetCard 2).filter
        (fun e' => c (insert a e') = c (insert a e))).card)) := by
  obtain ⟨wX, wc⟩ := mem_powersetCard.mp w3
  obtain ⟨qX, qc⟩ := mem_powersetCard.mp q3
  obtain ⟨-, hc⟩ := mem_powersetCard.mp h3
  obtain ⟨-, hc'⟩ := mem_powersetCard.mp h3'
  have aw := hw.2.1; have aq := hq.2.1; have ah := hw.1; have ah' := hw'.1
  have wq1 : w ∩ q = {a} := by
    have le : (w ∩ q).card ≤ 3 := wc ▸ card_le_card inter_subset_left
    have ne3 : (w ∩ q).card ≠ 3 := fun k =>
      wq ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have pos : a ∈ w ∩ q := mem_inter.mpr ⟨aw, aq⟩
    have c1 : (w ∩ q).card = 1 := by have := card_pos.mpr ⟨a, pos⟩; omega
    obtain ⟨z, hz⟩ := card_eq_one.mp c1
    rw [hz] at pos ⊢; rw [mem_singleton.mp pos]
  have only (z : α) (zw : z ∈ w) (zq : z ∈ q) : z = a := by
    have : z ∈ w ∩ q := mem_inter.mpr ⟨zw, zq⟩
    rw [wq1] at this; exact mem_singleton.mp this
  have sub_union (t : Finset α) (tc : t.card = 3) (tw : (t ∩ w).card = 2)
      (tq : (t ∩ q).card = 2) : t ⊆ w ∪ q := by
    have i1 : (t ∩ w) ∩ (t ∩ q) ⊆ w ∩ q := fun z hz => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hz).1).2, (mem_inter.mp (mem_inter.mp hz).2).2⟩
    have i2 := card_le_card i1
    rw [wq1, card_singleton] at i2
    have uu := card_union_add_card_inter (t ∩ w) (t ∩ q)
    have e : (t ∩ w) ∪ (t ∩ q) = t :=
      eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) (by omega)
    intro z hz; rw [← e] at hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_union_left _ (mem_inter.mp hz).2
    · exact mem_union_right _ (mem_inter.mp hz).2
  have hs := sub_union h hc hw.2.2.2.2 hq.2.2.2.2
  have hs' := sub_union h' hc' hw'.2.2.2.2 hq'.2.2.2.2
  have hh1 : ∀ u ∈ h, u ∈ h' → u = a := by
    intro u uh uh'; by_contra ua
    rcases mem_union.mp (hs uh) with uw | uq
    · exact no_three_tri X c edges ua w3 h3 h3' aw uw ah uh ah' uh' hw.2.2.2.1 hw'.2.2.2.1
        hw.2.2.1.symm hw'.2.2.1.symm hh
    · exact no_three_tri X c edges ua q3 h3 h3' aq uq ah uh ah' uh' hq.2.2.2.1 hq'.2.2.2.1
        hq.2.2.1.symm hq'.2.2.1.symm hh
  have one (s : Finset α) (hs2 : s.card = 2) (as : a ∈ s) : ∃ b, s.erase a = {b} :=
    card_eq_one.mp (by rw [card_erase_of_mem as, hs2])
  obtain ⟨b, hb⟩ := one (h ∩ w) hw.2.2.2.2 (mem_inter.mpr ⟨ah, aw⟩)
  obtain ⟨k, hk⟩ := one (h ∩ q) hq.2.2.2.2 (mem_inter.mpr ⟨ah, aq⟩)
  obtain ⟨ba, bhw⟩ := mem_erase.mp (by rw [hb]; exact mem_singleton_self b : b ∈ (h ∩ w).erase a)
  obtain ⟨bh, bw⟩ := mem_inter.mp bhw
  obtain ⟨ka, khq⟩ := mem_erase.mp (by rw [hk]; exact mem_singleton_self k : k ∈ (h ∩ q).erase a)
  obtain ⟨kh, kq⟩ := mem_inter.mp khq
  have two (s : Finset α) (hs3 : s.card = 3) (as : a ∈ s) (v : α) (vs : v ∈ s) (va : v ≠ a) :
      ∃ x, (s.erase a).erase v = {x} :=
    card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨va, vs⟩), card_erase_of_mem as, hs3])
  obtain ⟨x, hx⟩ := two w wc aw b bw ba
  obtain ⟨y, hy⟩ := two q qc aq k kq ka
  obtain ⟨xb, xwa⟩ := mem_erase.mp (by rw [hx]; exact mem_singleton_self x : x ∈ (w.erase a).erase b)
  obtain ⟨xa, xw⟩ := mem_erase.mp xwa
  obtain ⟨yk, yqa⟩ := mem_erase.mp (by rw [hy]; exact mem_singleton_self y : y ∈ (q.erase a).erase k)
  obtain ⟨ya, yq⟩ := mem_erase.mp yqa
  have bk : b ≠ k := fun e => ba (only b bw (e ▸ kq))
  have xk : x ≠ k := fun e => xa (only x xw (e ▸ kq))
  have xy : x ≠ y := fun e => xa (only x xw (e ▸ yq))
  have by' : b ≠ y := fun e => ba (only b bw (e ▸ yq))
  have tri3 (s : Finset α) (sc : s.card = 3) (p₁ p₂ p₃ : α) (m1 : p₁ ∈ s) (m2 : p₂ ∈ s)
      (m3 : p₃ ∈ s) (n12 : p₁ ≠ p₂) (n13 : p₁ ≠ p₃) (n23 : p₂ ≠ p₃) : s = {p₁, p₂, p₃} := by
    symm; apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [sc, card_eq_three.mpr ⟨p₁, p₂, p₃, n12, n13, n23, rfl⟩]
  have wE : w = {a, x, b} := tri3 w wc a x b aw xw bw (Ne.symm xa) (Ne.symm ba) xb
  have hE : h = {a, b, k} := tri3 h hc a b k ah bh kh (Ne.symm ba) (Ne.symm ka) bk
  have qE : q = {a, k, y} := tri3 q qc a k y aq kq yq (Ne.symm ka) (Ne.symm ya) (Ne.symm yk)
  have avoid (z : α) (hz : z ∈ h') : z = a ∨ z = x ∨ z = y := by
    have zb : z ≠ b := fun e => ba (hh1 b bh (e ▸ hz))
    have zk : z ≠ k := fun e => ka (hh1 k kh (e ▸ hz))
    rcases mem_union.mp (hs' hz) with zw | zq
    · rw [wE] at zw; simp only [mem_insert, mem_singleton] at zw
      rcases zw with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd e zb
    · rw [qE] at zq; simp only [mem_insert, mem_singleton] at zq
      rcases zq with e | e | e
      · exact Or.inl e
      · exact absurd e zk
      · exact Or.inr (Or.inr e)
  have hE' : h' = {a, y, x} := by
    apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton]
      rcases avoid z hz with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)
    · rw [hc']; exact card_le_three
  have QE : (w ∪ q).erase a = {x, b, k, y} := by
    rw [wE, qE]; ext z; simp only [mem_erase, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨za, (e | e | e) | (e | e | e)⟩
      · exact absurd e za
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd e za
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    · rintro (e | e | e | e)
      · exact ⟨e ▸ xa, Or.inl (Or.inr (Or.inl e))⟩
      · exact ⟨e ▸ ba, Or.inl (Or.inr (Or.inr e))⟩
      · exact ⟨e ▸ ka, Or.inr (Or.inr (Or.inl e))⟩
      · exact ⟨e ▸ ya, Or.inr (Or.inr (Or.inr e))⟩
  have Q4 : ((w ∪ q).erase a).card = 4 := by
    rw [QE, card_insert_of_notMem (by simp [xb, xk, xy]),
      card_insert_of_notMem (by simp [bk, by']), card_pair yk.symm]
  have cwq : c q = c w := hq.2.2.2.1.symm.trans hw.2.2.2.1
  refine ⟨wq1, mem_powersetCard.mpr ⟨erase_subset_erase a (union_subset wX qX), Q4⟩, ?_, ?_⟩
  · refine ⟨c w, x, b, k, y, QE, ?_, ?_, ?_, ?_⟩
    · rw [← wE]
    · rw [← hE]; exact hw.2.2.2.1
    · rw [← qE]; exact cwq
    · rw [← hE']; exact hw'.2.2.2.1
  · have ew : (w.erase a).card = 2 := by rw [card_erase_of_mem aw, wc]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase a subset_union_left, ew⟩, ?_⟩
    have c4 : ({w, h, q, h'} : Finset (Finset α)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hw.2.2.1.symm, wq, hw'.2.2.1.symm]),
        card_insert_of_notMem (by simp [hq.2.2.1, hh]), card_pair hq'.2.2.1.symm]
    have facts : ∀ t ∈ ({w, h, q, h'} : Finset (Finset α)), a ∈ t ∧ t ⊆ w ∪ q ∧ t.card = 3 ∧
        c t = c w := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨aw, subset_union_left, wc, rfl⟩
      · exact ⟨ah, hs, hc, hw.2.2.2.1⟩
      · exact ⟨aq, subset_union_right, qc, cwq⟩
      · exact ⟨ah', hs', hc', hw'.2.2.2.1⟩
    rw [← c4]
    apply card_le_card_of_injOn (fun t => t.erase a)
    · intro t ht
      obtain ⟨at_, ts, tc, ct⟩ := facts t ht
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase a ts, ?_⟩, ?_⟩
      · rw [card_erase_of_mem at_, tc]
      · change c (insert a (t.erase a)) = c (insert a (w.erase a))
        rw [insert_erase at_, insert_erase aw, ct]
    · intro t ht t' ht' e
      have e' : t.erase a = t'.erase a := e
      rw [← insert_erase (facts t ht).1, e', insert_erase (facts t' ht').1]

/-- Combined refined vertex budget giving ALL THREE inequalities simultaneously:
(1) `2 E_a + 3 A_a ≤ S_a + 1260 + 2 tri_a + 4 I_a` (original `vb4`),
(2) `2 E_a ≤ 10710 + 8 A_a` (from `S_a ≤ 10710 + 9 A_a`),
(3) `2 E_a ≤ 10710 + 7 A_a + 2 tri_a + 4 I_a` (from `f(m,k) ≤ 17m + 14k`). -/
lemma vertex_bound_all {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (hE : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧ c (p Y) = c (q Y) ∧
       p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
       (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    let G := (X.powersetCard 3).filter (a ∈ ·)
    let Aa := ∑ g ∈ G, (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card
    let Sa := ∑ g ∈ G, ((G.filter (fun q => c q = c g)).card - 1)
    let tria := (G.filter (fun g => 2 ≤ (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
      ¬ (∃ w₁ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         ∃ w₂ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
    let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    2 * Ea.card + 3 * Aa ≤ Sa + 1260 + 2 * tria + 4 * Ia ∧
    2 * Ea.card ≤ 10710 + 8 * Aa ∧
    2 * Ea.card ≤ 10710 + 7 * Aa + 2 * tria + 4 * Ia := by
  intro G Aa Sa tria Ia
  have G3 : ∀ g ∈ G, g ∈ X.powersetCard 3 ∧ a ∈ g := fun g hg => mem_filter.mp hg
  have Gcard : G.card = 630 := Gv_card X hX ha
  have Ale : ∀ g ∈ G, (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ≤ 2 :=
    fun g hg => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (partner_le X c edges (G3 g hg).1 (G3 g hg).2)
  let N (g : Finset α) := (G.filter (fun q => c q = c g)).erase g
  let W (g : Finset α) := (N g).filter (fun q => (g ∩ q).card ≠ 2 ∧
    ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧
      (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
  let Eg (g : Finset α) := Ea.filter (fun Y => p Y = g ∨ q Y = g)
  have aE : ∀ Y ∈ Ea, a ∈ p Y ∧ a ∈ q Y := fun Y hY =>
    mem_inter.mp (by rw [(hE Y hY).2.2.2.1]; exact mem_singleton_self a)
  have step1 : ∀ g ∈ G, (Eg g).card + (W g).card +
      (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ≤ (N g).card := by
    intro g hg
    obtain ⟨g3, ag⟩ := G3 g hg
    have splitN := card_filter_add_card_filter_not (s := N g) (fun q => (g ∩ q).card = 2)
    have splitM := card_filter_add_card_filter_not
      (s := (N g).filter (fun q => ¬ (g ∩ q).card = 2))
      (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧
        (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
    have hA : (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ≤
        ((N g).filter (fun q => (g ∩ q).card = 2)).card := by
      apply card_le_card; intro q hq; obtain ⟨hqG, adj⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨adj.2.2.1.symm, mem_filter.mpr ⟨hqG, adj.2.2.2.1.symm⟩⟩, adj.2.2.2.2⟩
    have hW : W g = ((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧
          (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2)) := by simp only [W, filter_filter]
    let other (Y : Finset α) := if p Y = g then q Y else p Y
    have key : ∀ Y ∈ Eg g, other Y ∈ X.powersetCard 3 ∧ c (other Y) = c g ∧
        g ∩ other Y = {a} ∧ g ∪ other Y = Y := by
      intro Y hY; obtain ⟨hYE, hg'⟩ := mem_filter.mp hY; obtain ⟨p3, q3, col, int, un⟩ := hE Y hYE
      by_cases e : p Y = g
      · simp only [other, if_pos e]; refine ⟨q3, ?_, ?_, ?_⟩ <;> rw [← e]
        · exact col.symm
        · exact int
        · exact un
      · have e2 : q Y = g := hg'.resolve_left e
        simp only [other, if_neg e]; refine ⟨p3, ?_, ?_, ?_⟩ <;> rw [← e2]
        · exact col
        · rw [inter_comm]; exact int
        · rw [union_comm]; exact un
    have hEle : (Eg g).card ≤ (((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ¬ ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧
          (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))).card := by
      apply card_le_card_of_injOn other
      · intro Y hY; obtain ⟨o3, oc, oi, ou⟩ := key Y hY; have hYE := (mem_filter.mp hY).1
        have ao : a ∈ other Y := (mem_inter.mp (by rw [oi]; exact mem_singleton_self a)).2
        have ne : other Y ≠ g := fun h => by
          rw [h, inter_self] at oi; have := (mem_powersetCard.mp g3).2; rw [oi, card_singleton] at this; omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_filter.mpr
          ⟨mem_filter.mpr ⟨o3, ao⟩, oc⟩⟩, by rw [oi, card_singleton]; omega⟩, ?_⟩
        exact no_middle g3 oi ou (clean Y hYE)
      · intro Y hY Z hZ e; rw [← (key Y hY).2.2.2, ← (key Z hZ).2.2.2]; exact congrArg (g ∪ ·) e
    rw [hW]; omega
  have step2 : 2 * Ea.card ≤ ∑ g ∈ G, (Eg g).card := by
    rw [exchange G Ea (fun g Y => p Y = g ∨ q Y = g)]
    calc 2 * Ea.card = ∑ _Y ∈ Ea, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun Y hY => by
          obtain ⟨p3, q3, -, int, -⟩ := hE Y hY
          have ne : p Y ≠ q Y := fun h => by
            rw [h, inter_self] at int; have := (mem_powersetCard.mp q3).2; rw [int, card_singleton] at this; omega
          have sub : ({p Y, q Y} : Finset (Finset α)) ⊆ G.filter (fun g => p Y = g ∨ q Y = g) := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact mem_filter.mpr ⟨mem_filter.mpr ⟨p3, (aE Y hY).1⟩, Or.inl rfl⟩
            · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_filter.mpr ⟨q3, (aE Y hY).2⟩, Or.inr rfl⟩
          have := card_le_card sub; rw [card_pair ne] at this; exact this
  -- Distance-two / four-cycle bound `2 * good.card ≤ ∑ W + 4 * Ia`
  let adj (g w : Finset α) : Prop := a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2
  let isGood (h : Finset α) : Prop :=
    ∃ w₁ ∈ G.filter (adj h), ∃ w₂ ∈ G.filter (adj h), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2
  let good := G.filter isGood
  have pair2 : ∀ (s : Finset (Finset α)), s.card ≤ 2 → ∀ u ∈ s, ∀ v ∈ s, ∀ u' ∈ s, ∀ v' ∈ s,
      u ≠ v → u' ≠ v' → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
    intro s hs u hu v hv u' hu' v' hv' huv huv'
    have mem2 : ∀ z ∈ s, z = u' ∨ z = v' := by
      intro z hz; by_contra hne; push Not at hne
      have sub : ({z, u', v'} : Finset (Finset α)) ⊆ s := fun t ht => by
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
      have := card_le_card sub; rw [card_eq_three.mpr ⟨z, u', v', hne.1, hne.2, huv', rfl⟩] at this; omega
    rcases mem2 u hu with e1 | e1 <;> rcases mem2 v hv with e2 | e2
    · exact absurd (e1.trans e2.symm) huv
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · exact absurd (e1.trans e2.symm) huv
  have goodpair : ∀ h ∈ G, ∀ w ∈ G.filter (adj h), ∀ v ∈ G.filter (adj h), w ≠ v →
      isGood h → (w ∩ v).card ≠ 2 := by
    intro h hh w hw v hv wv ⟨w₁, h1, w₂, h2, n12, i12⟩
    rcases pair2 _ (Ale h hh) w hw v hv w₁ h1 w₂ h2 wv n12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact i12
    · rw [e1, e2, inter_comm]; exact i12
  have T1 : 2 * good.card ≤ ∑ h ∈ good, (G.filter (adj h)).offDiag.card := by
    calc 2 * good.card = ∑ _h ∈ good, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun h hh => by
          obtain ⟨-, w₁, h1, w₂, h2, ne, -⟩ := mem_filter.mp hh
          have sub : ({(w₁, w₂), (w₂, w₁)} : Finset (Finset α × Finset α)) ⊆ (G.filter (adj h)).offDiag := by
            intro y hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mem_offDiag.mpr ⟨h1, h2, ne⟩
            · exact mem_offDiag.mpr ⟨h2, h1, ne.symm⟩
          have := card_le_card sub; rw [card_pair (fun e => ne (Prod.mk.inj e).1)] at this; exact this
  have T2 : ∑ h ∈ good, (G.filter (adj h)).offDiag.card =
      ∑ y ∈ G ×ˢ G, (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card := by
    refine (sum_congr rfl fun h _ => ?_).trans (exchange good (G ×ˢ G) (fun h y => y ∈ (G.filter (adj h)).offDiag))
    congr 1; ext y; simp only [mem_filter]
    exact ⟨fun hy => ⟨mem_product.mpr ⟨(mem_filter.mp (mem_offDiag.mp hy).1).1,
      (mem_filter.mp (mem_offDiag.mp hy).2.1).1⟩, hy⟩, fun k => k.2⟩
  have fib_le : ∀ y ∈ G ×ˢ G, (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card ≤
      (if y.2 ∈ W y.1 then 1 else 0) +
      (if 2 ≤ (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card then 1 else 0) := by
    intro y hy; obtain ⟨y1G, -⟩ := mem_product.mp hy
    have le2 : (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card ≤ 2 := by
      refine (card_le_card ?_).trans (Ale y.1 y1G)
      intro h hh; obtain ⟨hgood, hy'⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨(mem_filter.mp hgood).1, adjR_symm (mem_filter.mp (mem_offDiag.mp hy').1).2⟩
    by_cases pos : (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card = 0
    · rw [pos]; exact Nat.zero_le _
    · obtain ⟨h, hh⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨hgood, hy'⟩ := mem_filter.mp hh
      obtain ⟨hG', gd⟩ := mem_filter.mp hgood
      obtain ⟨m1, m2, ne⟩ := mem_offDiag.mp hy'
      have a1 := (mem_filter.mp m1).2; have a2 := (mem_filter.mp m2).2
      have inW : y.2 ∈ W y.1 := mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm ne, mem_filter.mpr ⟨(mem_filter.mp m2).1,
        a2.2.2.2.1.symm.trans a1.2.2.2.1⟩⟩, goodpair h hG' y.1 m1 y.2 m2 ne gd, h,
        (G3 h hG').1, adjR_symm a1, adjR_symm a2⟩
      rw [if_pos inW]; split_ifs <;> omega
  have T3 := sum_le_sum fib_le
  rw [sum_add_distrib, ← card_filter, ← card_filter, card_filter_prod G G (fun g q => q ∈ W g)] at T3
  have Wsub : ∀ g ∈ G, G.filter (fun q => q ∈ W g) = W g := fun g _ => by
    ext q; simp only [mem_filter]
    exact ⟨fun k => k.2, fun k => ⟨(mem_filter.mp (mem_erase.mp (mem_filter.mp k).1).2).1, k⟩⟩
  rw [show (∑ g ∈ G, (G.filter (fun q => q ∈ W g)).card) = ∑ g ∈ G, (W g).card from
    sum_congr rfl fun g hg => by rw [Wsub g hg]] at T3
  have key : ∀ y ∈ (G ×ˢ G).filter (fun y => 2 ≤ (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card),
      a ∈ y.1 ∧ a ∈ y.2 ∧ y.1 ∩ y.2 = {a} ∧ (y.1 ∪ y.2).erase a ∈ (X.erase a).powersetCard 4 ∧
      (∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α, (y.1 ∪ y.2).erase a = {b₁, b₂, b₃, b₄} ∧
        c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧ c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r) ∧
      y.1.erase a ∈ ((((y.1 ∪ y.2).erase a).powersetCard 2).filter (fun e => 4 ≤
        ((((y.1 ∪ y.2).erase a).powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))).card)) := by
    intro y hy; obtain ⟨hy, two⟩ := mem_filter.mp hy; obtain ⟨y1G, y2G⟩ := mem_product.mp hy
    obtain ⟨h, hh, h', hh', hne⟩ := one_lt_card.mp (show 1 < (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card by omega)
    obtain ⟨hgood, hy1⟩ := mem_filter.mp hh; obtain ⟨hG1, gd⟩ := mem_filter.mp hgood
    obtain ⟨hgood', hy2⟩ := mem_filter.mp hh'; obtain ⟨hG2, -⟩ := mem_filter.mp hgood'
    obtain ⟨m1, m2, ne⟩ := mem_offDiag.mp hy1; obtain ⟨m1', m2', -⟩ := mem_offDiag.mp hy2
    exact ⟨(G3 y.1 y1G).2, (G3 y.2 y2G).2, two_middles X c edges (G3 y.1 y1G).1 (G3 y.2 y2G).1
      (G3 h hG1).1 (G3 h' hG2).1 (mem_filter.mp m1).2 (mem_filter.mp m2).2 (mem_filter.mp m1').2
      (mem_filter.mp m2').2 ne (goodpair h hG1 y.1 m1 y.2 m2 ne gd) hne⟩
  have T4 : ((G ×ˢ G).filter (fun y => 2 ≤ (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card)).card ≤ 4 * Ia := by
    apply card_le_mul_card_image_of_maps_to (f := fun y => (y.1 ∪ y.2).erase a)
    · intro y hy; obtain ⟨-, -, -, hQ, cyc, -⟩ := key y hy; exact mem_filter.mpr ⟨hQ, cyc⟩
    · intro Q hQ
      refine le_trans ?_ (big_le_four X c edges ha (mem_filter.mp hQ).1)
      apply card_le_card_of_injOn (fun y => y.1.erase a)
      · intro y hy; obtain ⟨hy, e⟩ := mem_filter.mp hy; obtain ⟨-, -, -, -, -, big⟩ := key y hy
        have e' : (y.1 ∪ y.2).erase a = Q := e; rw [e'] at big; exact big
      · intro y hy y' hy' e
        obtain ⟨hy, ey⟩ := mem_filter.mp hy; obtain ⟨hy', ey'⟩ := mem_filter.mp hy'
        obtain ⟨a1, a2, i12, -⟩ := key y hy; obtain ⟨a1', a2', i12', -⟩ := key y' hy'
        have e1 : y.1 = y'.1 := by
          have e0 : y.1.erase a = y'.1.erase a := e; rw [← insert_erase a1, e0, insert_erase a1']
        have ey0 : (y.1 ∪ y.2).erase a = Q := ey; have ey0' : (y'.1 ∪ y'.2).erase a = Q := ey'
        exact Prod.ext e1 (by rw [recover i12 a2, recover i12' a2', ey0, ey0', e1])
  have hgoodW : 2 * good.card ≤ (∑ g ∈ G, (W g).card) + 4 * Ia := by omega
  let tri := G.filter fun g => 2 ≤ (G.filter (adj g)).card ∧ ¬ isGood g
  have step5' : ∀ g ∈ G, (G.filter (adj g)).card ≤
      1 + (if g ∈ good then 1 else 0) + (if g ∈ tri then 1 else 0) := by
    intro g hg; have := Ale g hg
    by_cases hg2 : isGood g
    · rw [if_pos (mem_filter.mpr ⟨hg, hg2⟩), if_neg (fun h => (mem_filter.mp h).2.2 hg2)]; omega
    · rw [if_neg (fun h => hg2 (mem_filter.mp h).2)]
      by_cases h2 : 2 ≤ (G.filter (adj g)).card
      · rw [if_pos (mem_filter.mpr ⟨hg, h2, hg2⟩)]; omega
      · rw [if_neg (fun h => h2 (mem_filter.mp h).2.1)]; omega
  have s5 := sum_le_sum step5'
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, Gcard] at s5
  have hgood_sum : (∑ g ∈ G, if g ∈ good then 1 else 0) = good.card := by
    rw [← card_filter]; congr 1; ext g; simp only [mem_filter, good]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have htri_sum : (∑ g ∈ G, if g ∈ tri then 1 else 0) = tria := by
    rw [← card_filter]
    have h1 : G.filter (· ∈ tri) = tri := by
      ext g; simp only [mem_filter, tri]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    rw [h1]
  rw [hgood_sum, htri_sum] at s5
  have s1 := sum_le_sum step1
  simp only [sum_add_distrib] at s1
  have hN : ∀ g ∈ G, (N g).card = (G.filter (fun q => c q = c g)).card - 1 := fun g hg =>
    card_erase_of_mem (mem_filter.mpr ⟨hg, rfl⟩ : g ∈ G.filter (fun q => c q = c g))
  rw [sum_congr rfl hN] at s1
  have hvb4 : 2 * Ea.card + 3 * Aa ≤ Sa + 1260 + 2 * tria + 4 * Ia := by
    change (∑ g ∈ G, (Eg g).card) + (∑ g ∈ G, (W g).card) + Aa ≤ Sa at s1
    change Aa ≤ 630 * 1 + good.card + tria at s5
    omega
  -- Per-color decomposition for bounds (2) and (3)!
  let R := G.image c
  let Sr (r : ℝ) := G.filter fun T => c T = r
  let Ar (r : ℝ) := ∑ g ∈ Sr r, (G.filter (adj g)).card
  have hSa_eq : Sa = ∑ r ∈ R, (Sr r).card * ((Sr r).card - 1) := by
    dsimp only [Sa]
    rw [← sum_fiberwise_of_maps_to (g := c) (t := R) (fun T hT => mem_image_of_mem c hT)]
    apply sum_congr rfl; intro r _
    have hcongr : ∀ T ∈ Sr r, ((G.filter (fun q => c q = c T)).card - 1) = ((Sr r).card - 1) := by
      intro T hT; have hcT : c T = r := (mem_filter.mp hT).2; simp only [Sr, hcT]
    rw [sum_congr rfl hcongr, sum_const, smul_eq_mul]
  have hAa_eq : Aa = ∑ r ∈ R, Ar r :=
    (sum_fiberwise_of_maps_to (g := c) (t := R) (fun T hT => mem_image_of_mem c hT)
      (f := fun g => (G.filter (adj g)).card)).symm
  have hsum_m : (∑ r ∈ R, (Sr r).card) = 630 := by
    have hf := sum_card_fiberwise_eq_card_filter (s := G) (t := R) (g := c)
    rw [filter_eq_self.mpr fun T hT => mem_image_of_mem c hT, Gcard] at hf; exact hf
  have hAr_le (r : ℝ) : Ar r ≤ 2 * (Sr r).card := by
    calc Ar r ≤ ∑ _g ∈ Sr r, 2 := sum_le_sum fun g hg => Ale g (mem_filter.mp hg).1
      _ = 2 * (Sr r).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h4m_le (r : ℝ) : 4 * (Sr r).card ≤ 72 + Ar r := by
    have hdeg_le (b : α) (hb : b ∈ X.erase a) : ((Sr r).filter (b ∈ ·)).card ≤ 2 := by
      have hba : b ≠ a := (mem_erase.mp hb).1; have hbX : b ∈ X := (mem_erase.mp hb).2
      have hB2 : ({a, b} : Finset α).card = 2 := card_pair hba.symm
      have hBX : ({a, b} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hbX)
      refine (card_le_card ?_).trans (edge_fiber X {a, b} c r hB2 (edges _ hBX hB2 r))
      intro T hT; obtain ⟨hTr, hbT⟩ := mem_filter.mp hT; obtain ⟨hTG, hcT⟩ := mem_filter.mp hTr
      obtain ⟨hT3, haT⟩ := G3 T hTG
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hT3, ?_⟩, hcT⟩
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact haT
      · rw [mem_singleton.mp hz]; exact hbT
    have hsum_d : (∑ b ∈ X.erase a, ((Sr r).filter (b ∈ ·)).card) = 2 * (Sr r).card := by
      rw [exchange (X.erase a) (Sr r) (fun b T => b ∈ T)]
      have each (T : Finset α) (hT : T ∈ Sr r) : ((X.erase a).filter (· ∈ T)).card = 2 := by
        obtain ⟨hT3, haT⟩ := G3 T (mem_filter.mp hT).1
        obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
        have heq : (X.erase a).filter (· ∈ T) = T.erase a := by
          ext z; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hTX h.2⟩, h.2⟩⟩
        rw [heq, card_erase_of_mem haT, hTc]
      rw [sum_congr rfl each, sum_const, smul_eq_mul, mul_comm]
    have hstep (b : α) (hb : b ∈ X.erase a) :
        2 * ((Sr r).filter (b ∈ ·)).card ≤
        2 + ((Sr r).filter (b ∈ ·)).card * (((Sr r).filter (b ∈ ·)).card - 1) := by
      have hd := hdeg_le b hb
      generalize ((Sr r).filter (b ∈ ·)).card = d at hd
      interval_cases d <;> decide
    have hsum2 := sum_le_sum hstep
    rw [← mul_sum, hsum_d, sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem ha, hX] at hsum2
    have hquad_le : (∑ b ∈ X.erase a, ((Sr r).filter (b ∈ ·)).card * (((Sr r).filter (b ∈ ·)).card - 1)) ≤ Ar r := by
      have h1 : (∑ b ∈ X.erase a, ((Sr r).filter (b ∈ ·)).card * (((Sr r).filter (b ∈ ·)).card - 1)) =
          ∑ g ∈ Sr r, ∑ b ∈ (X.erase a).filter (· ∈ g), (((Sr r).filter (b ∈ ·)).erase g).card := by
        have step (b : α) : ((Sr r).filter (b ∈ ·)).card * (((Sr r).filter (b ∈ ·)).card - 1) =
            ∑ g ∈ Sr r, if b ∈ g then (((Sr r).filter (b ∈ ·)).erase g).card else 0 := by
          rw [← sum_filter]
          have hcongr : ∀ g ∈ (Sr r).filter (b ∈ ·),
              (((Sr r).filter (b ∈ ·)).erase g).card = (((Sr r).filter (b ∈ ·)).card - 1) := fun g hg =>
            card_erase_of_mem hg
          rw [sum_congr rfl hcongr, sum_const, smul_eq_mul]
        rw [sum_congr rfl fun b _ => step b, sum_comm]
        apply sum_congr rfl; intro g _; rw [sum_filter]
      rw [h1]
      apply sum_le_sum; intro g hg
      obtain ⟨hgG, hcg⟩ := mem_filter.mp hg
      obtain ⟨hg3, hag⟩ := G3 g hgG
      have hgc := (mem_powersetCard.mp hg3).2
      have hdisj : ((X.erase a).filter (· ∈ g) : Set α).PairwiseDisjoint
          (fun b => ((Sr r).filter (b ∈ ·)).erase g) := by
        intro b1 hb1 b2 hb2 hne
        rw [Function.onFun, disjoint_left]
        intro w hw1 hw2
        obtain ⟨hwg, hw1'⟩ := mem_erase.mp hw1; obtain ⟨hwS, hb1w⟩ := mem_filter.mp hw1'
        obtain ⟨_, hw2'⟩ := mem_erase.mp hw2; obtain ⟨_, hb2w⟩ := mem_filter.mp hw2'
        have hb1a : b1 ≠ a := (mem_erase.mp (mem_filter.mp hb1).1).1
        have hb2a : b2 ≠ a := (mem_erase.mp (mem_filter.mp hb2).1).1
        have hb1g : b1 ∈ g := (mem_filter.mp hb1).2
        have hb2g : b2 ∈ g := (mem_filter.mp hb2).2
        have haw : a ∈ w := (G3 w (mem_filter.mp hwS).1).2
        have hwc : w.card = 3 := (mem_powersetCard.mp (G3 w (mem_filter.mp hwS).1).1).2
        have hsub3 : ({a, b1, b2} : Finset α) ⊆ g ∩ w := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨hag, haw⟩
          · exact mem_inter.mpr ⟨hb1g, hb1w⟩
          · exact mem_inter.mpr ⟨hb2g, hb2w⟩
        have hc3 := card_le_card hsub3
        rw [card_eq_three.mpr ⟨a, b1, b2, hb1a.symm, hb2a.symm, hne, rfl⟩] at hc3
        have e1 := eq_of_subset_of_card_le inter_subset_left (by omega : g.card ≤ (g ∩ w).card)
        have e2 := eq_of_subset_of_card_le inter_subset_right (by omega : w.card ≤ (g ∩ w).card)
        exact hwg (e2.symm.trans e1)
      rw [← card_biUnion hdisj]
      apply card_le_card; intro w hw
      obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
      obtain ⟨hwg, hwb'⟩ := mem_erase.mp hwb; obtain ⟨hwS, hbw⟩ := mem_filter.mp hwb'
      obtain ⟨hwG, hcw⟩ := mem_filter.mp hwS; obtain ⟨hw3, haw⟩ := G3 w hwG
      have hba : b ≠ a := (mem_erase.mp (mem_filter.mp hb).1).1
      have hbg : b ∈ g := (mem_filter.mp hb).2
      have hsub2 : ({a, b} : Finset α) ⊆ g ∩ w := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨hag, haw⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hbg, hbw⟩
      have hge2 := card_le_card hsub2; rw [card_pair hba.symm] at hge2
      have hlt3 : (g ∩ w).card < 3 := by
        by_contra! hge3
        have hwc := (mem_powersetCard.mp hw3).2
        have e1 := eq_of_subset_of_card_le inter_subset_left (by omega : g.card ≤ (g ∩ w).card)
        have e2 := eq_of_subset_of_card_le inter_subset_right (by omega : w.card ≤ (g ∩ w).card)
        exact hwg (e2.symm.trans e1)
      exact mem_filter.mpr ⟨hwG, hag, haw, hwg.symm, hcg.trans hcw.symm, by omega⟩
    omega
  have hSa_le : Sa ≤ 10710 + 9 * Aa := by
    rw [hSa_eq, hAa_eq]
    calc ∑ r ∈ R, (Sr r).card * ((Sr r).card - 1)
        ≤ ∑ r ∈ R, (17 * (Sr r).card + 9 * Ar r) :=
          sum_le_sum fun r _ => nat_mk_bound1 (h4m_le r) (hAr_le r)
      _ = 17 * (∑ r ∈ R, (Sr r).card) + 9 * (∑ r ∈ R, Ar r) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 10710 + 9 * (∑ r ∈ R, Ar r) := by rw [hsum_m]
  have hAr_sub (r : ℝ) : Ar r - (Sr r).card ≤
      (∑ g ∈ Sr r, if g ∈ good then 1 else 0) + (∑ g ∈ Sr r, if g ∈ tri then 1 else 0) := by
    have hsum := sum_le_sum (s := Sr r) fun g hg => step5' g (mem_filter.mp hg).1
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
    change Ar r ≤ _ at hsum
    omega
  have hSa_le2 : Sa ≤ Aa + 2 * good.card + 2 * tria + 10710 + 7 * Aa := by
    have hsum_sub : (∑ r ∈ R, (Ar r - (Sr r).card)) ≤ good.card + tria := by
      calc ∑ r ∈ R, (Ar r - (Sr r).card)
          ≤ ∑ r ∈ R, ((∑ g ∈ Sr r, if g ∈ good then 1 else 0) +
              (∑ g ∈ Sr r, if g ∈ tri then 1 else 0)) := sum_le_sum fun r _ => hAr_sub r
        _ = (∑ r ∈ R, ∑ g ∈ Sr r, if g ∈ good then 1 else 0) +
            (∑ r ∈ R, ∑ g ∈ Sr r, if g ∈ tri then 1 else 0) := sum_add_distrib
        _ = (∑ g ∈ G, if g ∈ good then 1 else 0) + (∑ g ∈ G, if g ∈ tri then 1 else 0) := by
            rw [sum_fiberwise_of_maps_to (g := c) (t := R) (fun T hT => mem_image_of_mem c hT),
                sum_fiberwise_of_maps_to (g := c) (t := R) (fun T hT => mem_image_of_mem c hT)]
        _ = good.card + tria := by rw [hgood_sum, htri_sum]
    have hbound : Sa ≤ Aa + 2 * (∑ r ∈ R, (Ar r - (Sr r).card)) + 10710 + 7 * Aa := by
      rw [hSa_eq, hAa_eq]
      calc ∑ r ∈ R, (Sr r).card * ((Sr r).card - 1)
          ≤ ∑ r ∈ R, (Ar r + 2 * (Ar r - (Sr r).card) + 17 * (Sr r).card + 7 * Ar r) :=
            sum_le_sum fun r _ => nat_mk_bound2 (h4m_le r) (hAr_le r)
        _ = (∑ r ∈ R, Ar r) + 2 * (∑ r ∈ R, (Ar r - (Sr r).card)) +
            17 * (∑ r ∈ R, (Sr r).card) + 7 * (∑ r ∈ R, Ar r) := by
            simp only [sum_add_distrib, ← mul_sum]
        _ = (∑ r ∈ R, Ar r) + 2 * (∑ r ∈ R, (Ar r - (Sr r).card)) + 10710 + 7 * (∑ r ∈ R, Ar r) := by
            rw [hsum_m]
    omega
  refine ⟨hvb4, ?_, ?_⟩
  · change _ ≤ _ at s1; omega
  · change _ ≤ _ at s1; omega


/- Section 4: Global counting bounds (`Def ≤ 12700`, `112 S ≥ 32427540 + 2252 Def`, and `P ≤ 153`) -/

section GlobalCount
variable {α : Type*} [DecidableEq α]

lemma adj_lower4 (X : Finset α) (c : Finset α → ℝ) :
    2 * ((X.powersetCard 4).filter (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))).card
      + 2 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card
      + 2 * ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)).card ≤
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
  have maps : ∀ x ∈ (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2), x.1 ∪ x.2 ∈ X.powersetCard 4 := by
    intro x hx
    obtain ⟨hx, -, -, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    have u := card_union_add_card_inter x.1 x.2
    exact mem_powersetCard.mpr ⟨union_subset s1 s2, by omega⟩
  rw [card_eq_sum_card_fiberwise maps, card_filter, card_filter, card_filter, mul_sum, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨qx, q4⟩ := mem_powersetCard.mp hQ
  have fp : ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) ⊆
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter (fun x => x.1 ∪ x.2 = Q) := by
    intro x hx
    obtain ⟨hx, ne, col⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    obtain ⟨int, un⟩ := two_faces q4 s1 s2 c1 c2 (Ne.symm ne)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨s1.trans qx, c1⟩,
      mem_powersetCard.mpr ⟨s2.trans qx, c2⟩⟩, ne, col, int⟩, un⟩
  have fpc := card_le_card fp
  by_cases six : 6 ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter (fun x => x.1 ∪ x.2 = Q)).card
  · rw [if_pos six]; split_ifs <;> omega
  · rw [if_neg six]
    by_cases hM : 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
    · rw [if_pos hM]; split_ifs <;> omega
    rw [if_neg hM]
    by_cases bad : ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))
    · rw [if_pos bad]
      simp only [Set.InjOn, not_forall] at bad
      obtain ⟨p, hp, q, hq, col, ne⟩ := bad
      have hp' := mem_powersetCard.mp (mem_coe.mp hp)
      have hq' := mem_powersetCard.mp (mem_coe.mp hq)
      obtain ⟨int, un⟩ := two_faces q4 hp'.1 hq'.1 hp'.2 hq'.2 ne
      have p3 : p ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hp'.1.trans qx, hp'.2⟩
      have q3 : q ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hq'.1.trans qx, hq'.2⟩
      have sub : ({(p, q), (q, p)} : Finset (Finset α × Finset α)) ⊆
          ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter (fun x => x.1 ∪ x.2 = Q) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨p3, q3⟩, Ne.symm ne, col.symm, int⟩, un⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨q3, p3⟩, ne, col,
            by rw [inter_comm]; exact int⟩, by rw [union_comm]; exact un⟩
      have two : ({(p, q), (q, p)} : Finset (Finset α × Finset α)).card = 2 :=
        card_pair (fun h => ne (Prod.mk.inj h).1)
      have := card_le_card sub
      omega
    · rw [if_neg bad]; omega

theorem rainbow_core_bounds (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (P : ℕ)
    (hPM : P ≤ ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card)
    (hIP : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card) ≤ 28 * P) :
    let Def := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
    let S := ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1)
    (∃ Y ⊆ X, Y.card = 5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) ∨
    (32427540 + 2252 * Def ≤ 112 * S ∧ Def ≤ 12700 ∧
      (P ≤ 153 → Def ≤ 12676 ∧ 292212 + 19 * Def ≤ S)) := by
  intro Def S
  by_cases ex : ∃ Y ⊆ X, Y.card = 5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  · exact Or.inl ex
  right
  have no : ∀ Y ⊆ X, Y.card = 5 → ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) :=
    fun Y h1 h2 h3 => ex ⟨Y, h1, h2, h3⟩
  set D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) with hD
  set E := (X.powersetCard 5).filter fun Y => ¬ ∃ d ∈ D, d ⊆ Y with hEdef
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    refine ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩, mem_powersetCard.mpr ⟨qy.trans yx, sq⟩,
      col, by omega, eq_of_subset_of_card_le un (by omega)⟩
  choose! p q pair using pick
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have clean : ∀ Y ∈ E, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col c4 sub
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    apply nod
    refine ⟨g ∪ h, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (mem_powersetCard.mp hY5).1, c4⟩, ?_⟩, sub⟩
    intro inj
    exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hg).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hh).2⟩) col)
  have hEa_prop : ∀ a ∈ X, ∀ Y ∈ Ea a, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
      c (p Y) = c (q Y) ∧ p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y := by
    intro a _ Y hY
    obtain ⟨hYE, aI⟩ := mem_filter.mp hY
    obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
    obtain ⟨b, hb⟩ := card_eq_one.mp i1
    rw [hb, mem_singleton] at aI
    rw [← aI] at hb
    exact ⟨p3, q3, col, hb, un⟩
  have vb : ∀ a ∈ X, 2 * (Ea a).card + 2 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 630 +
      (((X.powersetCard 3).filter (a ∈ ·)).filter (fun g =>
        2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
        ¬ (∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
    intro a ha
    exact vertex_bound X c hX edges ha (Ea a) p q (hEa_prop a ha)
      (fun Y hY => clean Y (mem_filter.mp hY).1)
  have vba : ∀ a ∈ X,
      let G := (X.powersetCard 3).filter (a ∈ ·)
      let Aa := ∑ g ∈ G, (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card
      let Sa := ∑ g ∈ G, ((G.filter (fun q => c q = c g)).card - 1)
      let tria := (G.filter (fun g => 2 ≤ (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
        ¬ (∃ w₁ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           ∃ w₂ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
        Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
        c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
      2 * (Ea a).card + 3 * Aa ≤ Sa + 1260 + 2 * tria + 4 * Ia ∧
      2 * (Ea a).card ≤ 10710 + 8 * Aa ∧
      2 * (Ea a).card ≤ 10710 + 7 * Aa + 2 * tria + 4 * Ia := by
    intro a ha
    exact vertex_bound_all X c hX edges ha (Ea a) p q (hEa_prop a ha)
      (fun Y hY => clean Y (mem_filter.mp hY).1)
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = _
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y), card_eq_sum_ones E]
    apply sum_congr rfl; intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := pair Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z; simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have sumA_eq : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card =
      2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
    have step (a : α) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
          (fun x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
        (fun v2ₑ v3ₑ => a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter (fun v3ₑ => a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)).card = 0 := by
        apply sum_eq_zero; intro g hg
        apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl; intro g _
      congr 1; ext x; simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
    rw [← sum_filter_add_sum_filter_not (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)]
    have hz : ∑ x ∈ (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => ¬ (x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)),
        (X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card = 0 := by
      apply sum_eq_zero; intro x hx
      apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro a _ h
      exact (mem_filter.mp hx).2 ⟨Ne.symm h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2⟩
    rw [hz, add_zero, card_eq_sum_ones, mul_sum]
    apply sum_congr rfl; intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, -⟩ := mem_product.mp hx
    have hfx : X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2) = x.1 ∩ x.2 := by
      ext z; simp only [mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩⟩
    rw [hfx, int, mul_one]
  have sumT : ∑ a ∈ X, (((X.powersetCard 3).filter (a ∈ ·)).filter (fun g =>
      2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
      ¬ (∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤
      16 * ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter
        (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)).card := by
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
        ¬ (∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
    apply sum_congr rfl; intro a _; rw [filter_filter]
  have total := sum_le_sum vb
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hX] at total
  rw [sumE, sumA_eq] at total
  have total4 := sum_le_sum fun a ha => (vba a ha).1
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hX] at total4
  rw [sumE, sumA_eq] at total4
  have total_lin1 := sum_le_sum fun a ha => (vba a ha).2.1
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hX] at total_lin1
  rw [sumE, sumA_eq] at total_lin1
  have total_lin2 := sum_le_sum fun a ha => (vba a ha).2.2
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hX] at total_lin2
  rw [sumE, sumA_eq] at total_lin2
  have shadow := shadow_budget X D hX dX
  have naive := shadow_naive X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d ∈ D, d ⊆ Y)
  rw [← hEdef, card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower4 X c
  rw [← hD] at low
  have up := OMA.DenseManyDefH1.adj_upper_def X c hX edges
  refine ⟨?_, ?_, fun hP153 => ⟨?_, ?_⟩⟩ <;> omega

end GlobalCount

end OMA.DenseTwoRed

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R2
open Finset EuclideanGeometry Erdos827 OMA.DenseTwoRed
open scoped Classical

/-- Low fan-four-cycle regime (`P ≤ 153`): every rectangular hyperbola contains at most 32 points,
the doubled pair deficit satisfies `Def ≤ 12676`, and the raw equal-radius triangle-pair count
satisfies `S ≥ 292212 + 19 Def`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let Def := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  let S := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)
  let P := ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
    OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card
  Def ≤ 12676 →
  292212 + 19 * Def ≤ S →
  P ≤ 153 →
  (∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
    (X.filter fun x => α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
      2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card ≤ 32) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- High fan-four-cycle regime (`P ≥ 154`): every rectangular hyperbola contains at most 32 points,
the doubled pair deficit satisfies `Def ≤ 12700`, and the raw equal-radius triangle-pair count
satisfies `112 S ≥ 32427540 + 2252 Def`. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let Def := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  let S := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)
  let P := ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
    OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card
  Def ≤ 12700 →
  32427540 + 2252 * Def ≤ 112 * S →
  154 ≤ P →
  (∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
    (X.filter fun x => α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
      2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card ≤ 32) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1.H2 := by
  intro hlow hhigh X size gp _ex hull two
  by_cases hbig : ∃ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 ∧
      33 ≤ (X.filter fun x => α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card
  · obtain ⟨c₀, α, β, γ, hab, h33⟩ := hbig
    exact rect_hyperbola_rainbow_five X gp c₀ α β γ hab h33
  have hhyp : ∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
      (X.filter fun x => α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card ≤ 32 := by
    intro c₀ α β γ hab
    by_contra h
    exact hbig ⟨c₀, α, β, γ, hab, by omega⟩
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  let P := ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
    OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card
  have Meq : ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card =
      ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card := by
    congr 1; apply filter_congr; intro Q hQ
    have qx := (mem_powersetCard.mp hQ).1
    have e : ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) =
        ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) := by
      apply filter_congr; intro x hx
      obtain ⟨h1, h2⟩ := mem_product.mp hx
      obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
      obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
      rw [same x.1 (mem_powersetCard.mpr ⟨s1.trans qx, c1⟩) x.2 (mem_powersetCard.mpr ⟨s2.trans qx, c2⟩)]
    rw [e]
  have Ieq : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card) =
      ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card := by
    apply sum_congr rfl; intro a ha; congr 1; apply filter_congr; intro Q hQ
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
    have tri : ∀ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} → ∀ x y : ℝ²,
        x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²) → y ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²) → x ≠ y →
        ∀ r, (OnCircleOfRadius {a, x, y} r ↔ c {a, x, y} = r) := by
      intro b₁ b₂ b₃ b₄ hQe x y hx hy xy r
      rw [← hQe] at hx hy
      have ax : a ≠ x := fun e => notMem_erase a X (e ▸ QX hx)
      have ay : a ≠ y := fun e => notMem_erase a X (e ▸ QX hy)
      have T3 : ({a, x, y} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨a, x, y, ax, ay, xy, rfl⟩
      have TX : ({a, x, y} : Finset ℝ²) ⊆ X := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha
        · exact erase_subset a X (QX hx)
        · exact erase_subset a X (QX hy)
      exact (track _ TX T3 r).symm
    constructor
    · rintro ⟨r, b₁, b₂, b₃, b₄, hQe, h1, h2, h3, h4⟩
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ Q4)
      exact ⟨r, b₁, b₂, b₃, b₄, hQe, (tri _ _ _ _ hQe _ _ (by simp) (by simp) d12 r).mp h1,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d23 r).mp h2,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d34 r).mp h3,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d14.symm r).mp h4⟩
    · rintro ⟨r, b₁, b₂, b₃, b₄, hQe, h1, h2, h3, h4⟩
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ Q4)
      exact ⟨r, b₁, b₂, b₃, b₄, hQe, (tri _ _ _ _ hQe _ _ (by simp) (by simp) d12 r).mpr h1,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d23 r).mpr h2,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d34 r).mpr h3,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d14.symm r).mpr h4⟩
  have defeq : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) =
      ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) := by
    apply sum_congr rfl; intro B _; congr 2; apply filter_congr; intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [same x.1 (mem_filter.mp h1).1 x.2 (mem_filter.mp h2).1]
  have Seq : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) =
      ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) := by
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2; ext U; simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩; exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩; exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  have hPM : P ≤ ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card :=
    Meq ▸ fan_le_M X gp
  have hIP : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card) ≤ 28 * P :=
    Ieq ▸ fan_incidences_le_28P X gp hhyp
  rcases rainbow_core_bounds X c size cap P hPM hIP with
      ⟨Y, yx, sy, injective⟩ | ⟨hS, hDef, hPlow⟩
  · refine ⟨Y, yx, sy, ?_⟩
    intro T ty U uy st su ne s hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty, st⟩) (mem_powersetCard.mpr ⟨uy, su⟩)
      (((track T (Subset.trans ty yx) st s).mpr hr).trans
        ((track U (Subset.trans uy yx) su s).mpr hs).symm)
  · rw [← defeq] at hS hDef hPlow
    rw [← Seq] at hS hPlow
    by_cases hP : P ≤ 153
    · obtain ⟨hDef', hS'⟩ := hPlow hP
      exact hlow X size gp hDef' hS' hP hhyp hull two
    · exact hhigh X size gp hDef hS (by omega) hhyp hull two

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R2
