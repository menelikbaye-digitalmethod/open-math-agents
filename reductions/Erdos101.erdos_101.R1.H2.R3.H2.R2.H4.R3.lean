import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2

-- Reduction Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R3 of step Erdos101.erdos_101.R1.H2.R3.H2.R2.H4
-- Credit: @GodGMN

/-!
# Reduction to the Elekes–Szabó bound for collinear triples on algebraic curves

`H4` forbids a dense family of four-point lines, each meeting four irreducible curves
`G0, G1, G2, G3` of degree at most `d` in one point each.

The Elekes–Szabó theorem for collinear triples (Raz, Sharir, de Zeeuw, *Polynomials vanishing on
Cartesian products: the Elekes–Szabó theorem revisited*, Duke Math. J. 165 (2016), Theorem 6.1)
bounds the proper collinear triples of `S₁ × S₂ × S₃`, `Sᵢ` on an irreducible curve `Cᵢ` of
bounded degree, by `O(n ^ (11 / 6))`, unless `C₁ ∪ C₂ ∪ C₃` is a line or a cubic. Only the
`o(n ^ 2)` form is needed here, stated for the lines that carry such a triple:

* `H1`: three curves, two of which are different (not associated);
* `H2`: one curve of degree at least `4`.

The glue treats the case these two leave out: all four curves equal, of degree at most `3`.
There a line of the family carries four distinct zeros of a polynomial of degree at most `3`,
so the polynomial vanishes on the whole line (`vanish_line`), against the hypothesis that no
point of `U0` lies on a line contained in the curve.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Elekes–Szabó for three irreducible curves of bounded degree, the first two different:
the lines through a proper rainbow collinear triple number fewer than `η * n ^ 2`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
      ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 →
        G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d →
        ¬ Associated G0 G1 →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
        (∀ p ∈ U0, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G0 = 0) →
        (∀ p ∈ U1, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G1 = 0) →
        (∀ p ∈ U2, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G2 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          (B.card : ℝ) < η * (n : ℝ) ^ 2

/-- Elekes–Szabó on a single irreducible curve of degree between `4` and `d`: the lines through
a proper collinear triple of `U0 × U1 × U2` number fewer than `η * n ^ 2`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
      ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G → 4 ≤ G.totalDegree → G.totalDegree ≤ d →
        (∀ p ∈ U0, eval (fun i => p i) G = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          (B.card : ℝ) < η * (n : ℝ) ^ 2

lemma pts {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (U.filter (fun p => p ∈ L)).card = 1) : ∃ p ∈ U, p ∈ L := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  have hmem : p ∈ U.filter (fun p => p ∈ L) := by rw [hp]; exact Finset.mem_singleton_self p
  exact ⟨p, (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩

lemma line_eq {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : L = line[ℝ, p, q] := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne).symm

lemma zero_of_assoc {G H : MvPolynomial (Fin 2) ℝ} (h : Associated G H) {x : Fin 2 → ℝ}
    (hx : eval x H = 0) : eval x G = 0 := by
  obtain ⟨u, rfl⟩ := h.symm
  simp [hx]

/-- Restriction of a bivariate polynomial to the parametrized line `t ↦ a + t b`. -/
lemma eval_restrict (G : MvPolynomial (Fin 2) ℝ) (a b : Fin 2 → ℝ) (t : ℝ) :
    (MvPolynomial.aeval (fun i => Polynomial.C (b i) * Polynomial.X + Polynomial.C (a i)) G).eval t
      = eval (fun i => a i + b i * t) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hp]
    ring

/-- A polynomial of degree at most `3` with four distinct zeros on a line vanishes on the line. -/
lemma vanish_line (G : MvPolynomial (Fin 2) ℝ) (hdeg : G.totalDegree ≤ 3) {p0 p1 p2 p3 : ℝ²}
    (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3)
    (h23 : p2 ≠ p3) (m2 : p2 ∈ line[ℝ, p0, p1]) (m3 : p3 ∈ line[ℝ, p0, p1])
    (z0 : eval (fun i => p0 i) G = 0) (z1 : eval (fun i => p1 i) G = 0)
    (z2 : eval (fun i => p2 i) G = 0) (z3 : eval (fun i => p3 i) G = 0) :
    ∀ q : ℝ², q ∈ line[ℝ, p0, p1] → eval (fun i => q i) G = 0 := by
  have hev : ∀ t : ℝ, (MvPolynomial.aeval
      (fun i => Polynomial.C (p1 i - p0 i) * Polynomial.X + Polynomial.C (p0 i)) G).eval t
      = eval (fun i => (AffineMap.lineMap p0 p1 t : ℝ²) i) G := by
    intro t
    have hfun : (fun i => (AffineMap.lineMap p0 p1 t : ℝ²) i)
        = fun i => p0 i + (p1 i - p0 i) * t := by
      funext i
      simp [AffineMap.lineMap_apply]
      ring
    rw [eval_restrict, hfun]
  have hdegf : (MvPolynomial.aeval
      (fun i => Polynomial.C (p1 i - p0 i) * Polynomial.X + Polynomial.C (p0 i)) G).natDegree ≤ 3 := by
    have h := MvPolynomial.aeval_natDegree_le (m := 3) (n := 1) G hdeg
      (fun i => Polynomial.C (p1 i - p0 i) * Polynomial.X + Polynomial.C (p0 i))
      (fun i => Polynomial.natDegree_linear_le)
    simpa using h
  obtain ⟨t2, ht2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp m2
  obtain ⟨t3, ht3⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp m3
  have e0 : (0 : ℝ) ≠ t2 := by
    rintro rfl; apply h02; rw [← ht2]; simp
  have e1 : (1 : ℝ) ≠ t2 := by
    rintro rfl; apply h12; rw [← ht2]; simp
  have e0' : (0 : ℝ) ≠ t3 := by
    rintro rfl; apply h03; rw [← ht3]; simp
  have e1' : (1 : ℝ) ≠ t3 := by
    rintro rfl; apply h13; rw [← ht3]; simp
  have e23 : t2 ≠ t3 := by
    rintro rfl; exact h23 (ht2.symm.trans ht3)
  have hcard : ({0, 1, t2, t3} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [e0, e0']),
      Finset.card_insert_of_notMem (by simp [e1, e1']),
      Finset.card_insert_of_notMem (by simp [e23]), Finset.card_singleton]
  have hf := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    ({0, 1, t2, t3} : Finset ℝ) (fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [hev]
      rcases ht with rfl | rfl | rfl | rfl
      · simpa using z0
      · simpa using z1
      · rw [ht2]; exact z2
      · rw [ht3]; exact z3) (by rw [hcard]; omega)
  intro q hq
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  rw [← hev, hf]
  simp

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2.H4 := by
  intro h1 h2 d η hη
  obtain ⟨N1, hN1⟩ := h1 d η hη
  obtain ⟨N2, hN2⟩ := h2 d η hη
  refine ⟨max (max N1 N2) 1, ?_⟩
  intro n hn S U0 U1 U2 U3 hS _ hU0 hU1 hU2 hU3 d01 d02 d03 d12 d13 d23 G0 G1 G2 G3 i0 i1 i2 i3
    e0 e1 e2 e3 z0 z1 z2 z3 l0 l1 l2 l3 B hB hBL _
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn0 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have c0 : U0.card ≤ n := (Finset.card_le_card hU0).trans hS
  have c1 : U1.card ≤ n := (Finset.card_le_card hU1).trans hS
  have c2 : U2.card ≤ n := (Finset.card_le_card hU2).trans hS
  have c3 : U3.card ≤ n := (Finset.card_le_card hU3).trans hS
  have ne_of : ∀ {U V : Finset ℝ²}, Disjoint U V → ∀ {p q : ℝ²}, p ∈ U → q ∈ V → p ≠ q :=
    fun hd _ _ hp hq heq => Finset.disjoint_left.mp hd hp (heq ▸ hq)
  have key : ∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2, ∃ p3 ∈ U3,
      p0 ∈ L ∧ p1 ∈ L ∧ p2 ∈ L ∧ p3 ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L hL
    obtain ⟨hl, a0, a1, a2, a3⟩ := hBL L hL
    obtain ⟨p0, hp0, m0⟩ := pts a0
    obtain ⟨p1, hp1, m1⟩ := pts a1
    obtain ⟨p2, hp2, m2⟩ := pts a2
    obtain ⟨p3, hp3, m3⟩ := pts a3
    exact ⟨p0, hp0, p1, hp1, p2, hp2, p3, hp3, m0, m1, m2, m3, hl⟩
  by_cases a01 : Associated G0 G1
  swap
  · refine absurd hB (not_le.mpr (hN1 n hn1 U0 U1 U2 c0 c1 c2 G0 G1 G2 i0 i1 i2 e0 e1 e2 a01
      z0 z1 z2 l0 l1 l2 B fun L hL => ?_))
    obtain ⟨p0, hp0, p1, hp1, p2, hp2, p3, hp3, m0, m1, m2, m3, hl⟩ := key L hL
    exact ⟨p0, hp0, p1, hp1, p2, hp2, ne_of d01 hp0 hp1, ne_of d02 hp0 hp2, ne_of d12 hp1 hp2,
      line_eq hl m0 m1 (ne_of d01 hp0 hp1), m2⟩
  by_cases a02 : Associated G0 G2
  swap
  · refine absurd hB (not_le.mpr (hN1 n hn1 U0 U2 U1 c0 c2 c1 G0 G2 G1 i0 i2 i1 e0 e2 e1 a02
      z0 z2 z1 l0 l2 l1 B fun L hL => ?_))
    obtain ⟨p0, hp0, p1, hp1, p2, hp2, p3, hp3, m0, m1, m2, m3, hl⟩ := key L hL
    exact ⟨p0, hp0, p2, hp2, p1, hp1, ne_of d02 hp0 hp2, ne_of d01 hp0 hp1,
      (ne_of d12 hp1 hp2).symm, line_eq hl m0 m2 (ne_of d02 hp0 hp2), m1⟩
  by_cases a03 : Associated G0 G3
  swap
  · refine absurd hB (not_le.mpr (hN1 n hn1 U0 U3 U1 c0 c3 c1 G0 G3 G1 i0 i3 i1 e0 e3 e1 a03
      z0 z3 z1 l0 l3 l1 B fun L hL => ?_))
    obtain ⟨p0, hp0, p1, hp1, p2, hp2, p3, hp3, m0, m1, m2, m3, hl⟩ := key L hL
    exact ⟨p0, hp0, p3, hp3, p1, hp1, ne_of d03 hp0 hp3, ne_of d01 hp0 hp1,
      (ne_of d13 hp1 hp3).symm, line_eq hl m0 m3 (ne_of d03 hp0 hp3), m1⟩
  by_cases h4 : 4 ≤ G0.totalDegree
  · refine absurd hB (not_le.mpr (hN2 n hn2 U0 U1 U2 c0 c1 c2 G0 i0 h4 e0 z0
      (fun p hp => zero_of_assoc a01 (z1 p hp)) (fun p hp => zero_of_assoc a02 (z2 p hp))
      B fun L hL => ?_))
    obtain ⟨p0, hp0, p1, hp1, p2, hp2, p3, hp3, m0, m1, m2, m3, hl⟩ := key L hL
    exact ⟨p0, hp0, p1, hp1, p2, hp2, ne_of d01 hp0 hp1, ne_of d02 hp0 hp2, ne_of d12 hp1 hp2,
      line_eq hl m0 m1 (ne_of d01 hp0 hp1), m2⟩
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hpos : (0 : ℝ) < η * (n : ℝ) ^ 2 := by positivity
    have hBpos : 0 < B.card := by exact_mod_cast hpos.trans_le hB
    obtain ⟨L, hL⟩ := Finset.card_pos.mp hBpos
    obtain ⟨p0, hp0, p1, hp1, p2, hp2, p3, hp3, m0, m1, m2, m3, hl⟩ := key L hL
    have hLeq := line_eq hl m0 m1 (ne_of d01 hp0 hp1)
    refine l0 p0 hp0 ⟨p0, p1, ne_of d01 hp0 hp1, left_mem_affineSpan_pair ℝ p0 p1, ?_⟩
    exact vanish_line G0 (by omega) (ne_of d02 hp0 hp2) (ne_of d03 hp0 hp3) (ne_of d12 hp1 hp2)
      (ne_of d13 hp1 hp3) (ne_of d23 hp2 hp3) (hLeq ▸ m2) (hLeq ▸ m3) (z0 p0 hp0)
      (zero_of_assoc a01 (z1 p1 hp1)) (zero_of_assoc a02 (z2 p2 hp2))
      (zero_of_assoc a03 (z3 p3 hp3))

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3
