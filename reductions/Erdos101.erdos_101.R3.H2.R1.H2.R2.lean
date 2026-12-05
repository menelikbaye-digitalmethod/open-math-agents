import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R1.H2.R2 of Erdos101.erdos_101.R3.H2.R1.H2
-- Credit: @Progren

/-!
# Algebraic curve capture, Bezout cubic exclusion, and Raz-Sharir-de Zeeuw reduction

This reduction splits `Erdos101.erdos_101.R3.H2.R1.H2` into two independent statements via
algebraic geometry in `ℝ[X, Y]`:

1. `H1` (algebraic curve capture): any sufficiently large dense anchor-generated 4-partite
   rainbow configuration of four-point lines has a bounded-degree nonzero plane polynomial `F`
   whose zero locus captures quadratically many rainbow lines with all four points on `Z(F)`.
2. `H2` (Raz-Sharir-de Zeeuw 3-curve collinear-triple bound): three nonlinear irreducible
   plane curves of bounded degree that are not all associates of the same cubic support
   subquadratically many lines meeting three pairwise disjoint point sets on their zero loci.

Inside `main`, we unconditionally prove in Lean:
- Additivity of `totalDegree` on `MvPolynomial (Fin 2) ℝ` and UFD factorization degree bounds.
- Linear-factor elimination: every degree-1 factor has a collinear zero locus, hence meets `V`
  in at most 4 points by `NonCollinearFor 5`, and hits at most `4 * d * |V|` lines of `A`.
- 4-fold pigeonhole to a quadruple `(G0, G1, G2, G3)` of nonlinear irreducible factors.
- Bezout's theorem for lines vs. irreducible plane curves: a line cannot meet an irreducible
  curve of degree `2 ≤ deg ≤ 3` in 4 distinct points, ruling out the single-cubic case and
  routing the remaining cases to `H2` on either `(G0, G1, G2)` or `(G0, G1, G3)`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R1 hiding H1 H2 main

/-- Every sufficiently large anchor-generated 4-partite rainbow configuration of four-point lines
with quadratic line density admits a bounded-degree nonzero polynomial whose zero locus
captures quadratically many rainbow lines with all four points on the curve. -/
def H1 : Prop :=
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        η * (V.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (V.card : ℝ) ^ 2 ≤
            (A.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) F = 0)).card

/-- Raz-Sharir-de Zeeuw bound for collinear triples on nonlinear irreducible plane curves:
three irreducible polynomials of degree between 2 and d that are not all associates of the
same cubic curve support subquadratically many lines meeting three pairwise disjoint point sets
on their zero loci. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
      Irreducible G0 → Irreducible G1 → Irreducible G2 →
      2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
      2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
      2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
      ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
      ∀ S0 S1 S2 : Finset ℝ²,
        S0.card ≤ n → S1.card ≤ n → S2.card ≤ n →
        Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S1 S2 →
        (∀ p ∈ S0, MvPolynomial.eval (fun i => p i) G0 = 0) →
        (∀ p ∈ S1, MvPolynomial.eval (fun i => p i) G1 = 0) →
        (∀ p ∈ S2, MvPolynomial.eval (fun i => p i) G2 = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, ∃ p ∈ S0, ∃ q ∈ S1, ∃ r ∈ S2, L = line[ℝ, p, q] ∧ r ∈ L) →
          (A.card : ℝ) < c * (n : ℝ) ^ 2

/- Section 1: Degree additivity and UFD factorization in R[X, Y] -/

lemma fin2_finsupp_sum (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma totalDegree_eq_sup_fin2 (p : MvPolynomial (Fin 2) ℝ) :
    p.totalDegree = p.support.sup (fun d => d 0 + d 1) := by
  simp only [MvPolynomial.totalDegree, fin2_finsupp_sum]

lemma totalDegree_mul_eq {p q : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul p q)
  have hex_top : ∀ r : MvPolynomial (Fin 2) ℝ, r ≠ 0 →
      ∃ d ∈ r.support, d 0 + d 1 = r.totalDegree ∧
        ∀ e ∈ r.support, e 0 + e 1 = r.totalDegree → e 0 ≤ d 0 := by
    intro r hr
    let tops := r.support.filter (fun d => d 0 + d 1 = r.totalDegree)
    have htop_ne : tops.Nonempty := by
      have hrs : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr
      obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup r.support hrs (fun d => d 0 + d 1)
      refine ⟨d, Finset.mem_filter.mpr ⟨hd, ?_⟩⟩
      rw [totalDegree_eq_sup_fin2, ← hmax]
    obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image tops (fun e => e 0) htop_ne
    exact ⟨d, (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2,
      fun e he hedeg => hmax e (Finset.mem_filter.mpr ⟨he, hedeg⟩)⟩
  obtain ⟨dp, hdp_mem, hdp_deg, hdp_max⟩ := hex_top p hp
  obtain ⟨dq, hdq_mem, hdq_deg, hdq_max⟩ := hex_top q hq
  have hcoeff : (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (dp, dq)]
    · intro ab hab hne
      have hab_sum : ab.1 + ab.2 = dp + dq := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases ha : ab.1 ∈ p.support
      · by_cases hb : ab.2 ∈ q.support
        · exfalso
          have ha_le : ab.1 0 + ab.1 1 ≤ p.totalDegree := by
            rw [totalDegree_eq_sup_fin2]; exact Finset.le_sup (f := fun d => d 0 + d 1) ha
          have hb_le : ab.2 0 + ab.2 1 ≤ q.totalDegree := by
            rw [totalDegree_eq_sup_fin2]; exact Finset.le_sup (f := fun d => d 0 + d 1) hb
          have h0 : ab.1 0 + ab.2 0 = dp 0 + dq 0 := by
            simpa only [Finsupp.add_apply] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hab_sum
          have h1 : ab.1 1 + ab.2 1 = dp 1 + dq 1 := by
            simpa only [Finsupp.add_apply] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hab_sum
          have ha_eq : ab.1 0 + ab.1 1 = p.totalDegree := by omega
          have hb_eq : ab.2 0 + ab.2 1 = q.totalDegree := by omega
          have ha0 : ab.1 0 ≤ dp 0 := hdp_max ab.1 ha ha_eq
          have hb0 : ab.2 0 ≤ dq 0 := hdq_max ab.2 hb hb_eq
          have heq1 : ab.1 = dp := by
            ext i; fin_cases i
            · exact (by omega : ab.1 0 = dp 0)
            · exact (by omega : ab.1 1 = dp 1)
          have heq2 : ab.2 = dq := by
            ext i; fin_cases i
            · exact (by omega : ab.2 0 = dq 0)
            · exact (by omega : ab.2 1 = dq 1)
          exact hne (Prod.ext heq1 heq2)
        · have hb0 : coeff ab.2 q = 0 := MvPolynomial.notMem_support_iff.mp hb
          rw [hb0, mul_zero]
      · have ha0 : coeff ab.1 p = 0 := MvPolynomial.notMem_support_iff.mp ha
        rw [ha0, zero_mul]
    · intro hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot
      exact absurd rfl hnot
  have hmem : dp + dq ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hdp_mem) (MvPolynomial.mem_support_iff.mp hdq_mem)
  have hle := Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0 + d 1) hmem
  rw [totalDegree_eq_sup_fin2 (p * q)]
  simp only [Finsupp.add_apply] at hle
  omega

lemma totalDegree_eq_zero_of_isUnit {p : MvPolynomial (Fin 2) ℝ} (hp : IsUnit p) :
    p.totalDegree = 0 := by
  obtain ⟨u, rfl⟩ := hp
  have h1 : ((u : MvPolynomial (Fin 2) ℝ) * (↑(u⁻¹) : MvPolynomial (Fin 2) ℝ)).totalDegree = 0 := by
    simp
  rw [totalDegree_mul_eq (Units.ne_zero u) (Units.ne_zero u⁻¹)] at h1
  omega

lemma totalDegree_eq_of_associated {p q : MvPolynomial (Fin 2) ℝ} (h : Associated p q) :
    p.totalDegree = q.totalDegree := by
  obtain ⟨u, rfl⟩ := h
  by_cases hp : p = 0
  · simp [hp]
  · rw [totalDegree_mul_eq hp (Units.ne_zero u), totalDegree_eq_zero_of_isUnit u.isUnit, add_zero]

lemma totalDegree_pos_of_irreducible {p : MvPolynomial (Fin 2) ℝ} (hp : Irreducible p) :
    1 ≤ p.totalDegree := by
  by_contra h
  have h0 : p.totalDegree = 0 := by omega
  have hC : p = C (coeff 0 p) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc0 : coeff 0 p ≠ 0 := by
    intro hc
    apply hp.ne_zero
    rw [hC, hc, map_zero]
  apply hp.not_isUnit
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hc0).map C

lemma eval_eq_zero_of_associated {p q : MvPolynomial (Fin 2) ℝ} (h : Associated p q)
    {x : Fin 2 → ℝ} (hx : MvPolynomial.eval x p = 0) : MvPolynomial.eval x q = 0 := by
  obtain ⟨u, rfl⟩ := h
  rw [MvPolynomial.eval_mul, hx, zero_mul]

lemma eval_ne_zero_of_isUnit {u : MvPolynomial (Fin 2) ℝ} (hu : IsUnit u) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x u ≠ 0 := by
  have hC : u = C (coeff 0 u) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (totalDegree_eq_zero_of_isUnit hu)
  have hc0 : coeff 0 u ≠ 0 := by
    intro hc
    have hu0 : u = 0 := by rw [hC, hc, map_zero]
    exact hu.ne_zero hu0
  rw [hC, MvPolynomial.eval_C]
  exact hc0

lemma factors_totalDegree_sum {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    ((UniqueFactorizationMonoid.factors F).map MvPolynomial.totalDegree).sum = F.totalDegree := by
  have hprod := UniqueFactorizationMonoid.factors_prod hF
  rw [← totalDegree_eq_of_associated hprod]
  have hne : ∀ x ∈ UniqueFactorizationMonoid.factors F, x ≠ 0 :=
    fun x hx => (UniqueFactorizationMonoid.irreducible_of_factor x hx).ne_zero
  generalize UniqueFactorizationMonoid.factors F = s at hne ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, x ≠ 0 := fun x hx => hne x (Multiset.mem_cons_of_mem hx)
    have hsp : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => hs 0 h0 rfl)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, totalDegree_mul_eq ha hsp, ih hs]

lemma factors_card_le_totalDegree {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    (UniqueFactorizationMonoid.factors F).card ≤ F.totalDegree := by
  rw [← factors_totalDegree_sum hF]
  have hpos : ∀ x ∈ UniqueFactorizationMonoid.factors F, 1 ≤ x.totalDegree :=
    fun x hx => totalDegree_pos_of_irreducible (UniqueFactorizationMonoid.irreducible_of_factor x hx)
  generalize UniqueFactorizationMonoid.factors F = s at hpos ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hpos a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 1 ≤ x.totalDegree := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    have hih := ih hs
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega

lemma factor_totalDegree_le {F G : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    (hG : G ∈ UniqueFactorizationMonoid.factors F) : G.totalDegree ≤ F.totalDegree := by
  rw [← factors_totalDegree_sum hF]
  exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem MvPolynomial.totalDegree hG)

lemma exists_factor_eval_eq_zero {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) {x : Fin 2 → ℝ}
    (hx : MvPolynomial.eval x F = 0) :
    ∃ G ∈ UniqueFactorizationMonoid.factors F, MvPolynomial.eval x G = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF
  have hprod0 : MvPolynomial.eval x (UniqueFactorizationMonoid.factors F).prod = 0 := by
    have h0 : MvPolynomial.eval x ((UniqueFactorizationMonoid.factors F).prod * (u : MvPolynomial (Fin 2) ℝ)) = 0 := by
      rw [hu]; exact hx
    rw [MvPolynomial.eval_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right (eval_ne_zero_of_isUnit u.isUnit x)
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
  obtain ⟨G, hG, hGx⟩ := Multiset.mem_map.mp hprod0
  exact ⟨G, hG, hGx⟩

/- Section 2: Linear-factor zero set collinearity and four-point cap -/

lemma linear_zero_set_collinear {G : MvPolynomial (Fin 2) ℝ} (hdeg : G.totalDegree = 1) :
    Collinear ℝ {p : ℝ² | MvPolynomial.eval (fun i => p i) G = 0} := by
  let a : ℝ := G.coeff (Finsupp.single 0 1)
  let b : ℝ := G.coeff (Finsupp.single 1 1)
  let c : ℝ := G.coeff 0
  have hlin : ∀ p : ℝ², MvPolynomial.eval (fun i => p i) G = a * p 0 + b * p 1 + c := by
    intro p
    rw [MvPolynomial.eval_eq']
    have hsub : G.support ⊆ {0, Finsupp.single 0 1, Finsupp.single 1 1} := by
      intro d hd
      have hle_deg : d 0 + d 1 ≤ G.totalDegree := by
        rw [totalDegree_eq_sup_fin2]
        exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
      have hle : d 0 + d 1 ≤ 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hd0 : d 0 = 0 ∨ d 0 = 1 := by omega
      have hd1 : d 1 = 0 ∨ d 1 = 1 := by omega
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · omega
    rw [Finset.sum_subset hsub (fun d _ hd => by
      have hd0 : coeff d G = 0 := MvPolynomial.notMem_support_iff.mp hd
      rw [hd0, zero_mul])]
    have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
    have h12 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp only [a, b, c, Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one,
      Finsupp.single_eq_same, pow_one]
    have h01' : (Finsupp.single (0 : Fin 2) 1) 1 = 0 := by simp
    have h10' : (Finsupp.single (1 : Fin 2) 1) 0 = 0 := by simp
    rw [h01', h10']
    ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : G.totalDegree = 0 := by
      rw [totalDegree_eq_sup_fin2]
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro d hd
      have hle_deg : d 0 + d 1 ≤ G.totalDegree := by
        rw [totalDegree_eq_sup_fin2]
        exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
      have hle : d 0 + d 1 ≤ 1 := by omega
      have hne0 : G.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hd0 : d 0 = 0 ∨ d 0 = 1 := by omega
      have hd1 : d 1 = 0 ∨ d 1 = 1 := by omega
      rcases hd0 with h0' | h0' <;> rcases hd1 with h1' | h1'
      · omega
      · exfalso; apply hne0; convert h.2; ext i; fin_cases i <;> simp [h0', h1']
      · exfalso; apply hne0; convert h.1; ext i; fin_cases i <;> simp [h0', h1']
      · omega
    omega
  by_cases hne : ({p : ℝ² | MvPolynomial.eval (fun i => p i) G = 0}).Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    rw [collinear_iff_of_mem hp0]
    let v : ℝ² := WithLp.toLp 2 ![-b, a]
    refine ⟨v, fun p hp => ?_⟩
    have hp0' : a * p0 0 + b * p0 1 + c = 0 := by rwa [← hlin]
    have hp' : a * p 0 + b * p 1 + c = 0 := by rwa [← hlin]
    rcases hab with ha | hb
    · refine ⟨(p 1 - p0 1) / a, ?_⟩
      ext i; fin_cases i
      · change p 0 = (p 1 - p0 1) / a * (-b) + p0 0
        field_simp; linarith
      · change p 1 = (p 1 - p0 1) / a * a + p0 1
        field_simp; linarith
    · refine ⟨-(p 0 - p0 0) / b, ?_⟩
      ext i; fin_cases i
      · change p 0 = -(p 0 - p0 0) / b * (-b) + p0 0
        field_simp; linarith
      · change p 1 = -(p 0 - p0 0) / b * a + p0 1
        field_simp; linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact collinear_empty ℝ ℝ²

lemma linear_factor_card_le_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {G : MvPolynomial (Fin 2) ℝ} (hdeg : G.totalDegree = 1) :
    (V.filter (fun p => MvPolynomial.eval (fun i => p i) G = 0)).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (V.filter (fun p => MvPolynomial.eval (fun i => p i) G = 0)).card := by omega
  obtain ⟨W, hWsub, hW5⟩ := Finset.exists_subset_card_eq h5
  have hWV : (W : Set ℝ²) ⊆ (V : Set ℝ²) := by
    intro p hp
    exact (Finset.mem_filter.mp (hWsub hp)).1
  have hWcol : Collinear ℝ (W : Set ℝ²) := by
    refine (linear_zero_set_collinear hdeg).subset ?_
    intro p hp
    exact (Finset.mem_filter.mp (hWsub hp)).2
  exact hnc (W : Set ℝ²) hWV W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) hWcol

/- Section 3: Bezout theorem for lines vs. irreducible plane curves -/

lemma totalDegree_aeval_le {f : Fin 2 → MvPolynomial (Fin 2) ℝ}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h1 : ((algebraMap ℝ (MvPolynomial (Fin 2) ℝ)) (coeff d P) * d.prod fun i e => f i ^ e).totalDegree
      ≤ (d.prod fun i e => f i ^ e).totalDegree := by
    have hc : (algebraMap ℝ (MvPolynomial (Fin 2) ℝ) (coeff d P)).totalDegree = 0 := by
      simp [MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine h1.trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hp0 : (f 0 ^ d 0).totalDegree ≤ d 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 0) (hf 0)).trans_eq (Nat.mul_one _))
  have hp1 : (f 1 ^ d 1).totalDegree ≤ d 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 1) (hf 1)).trans_eq (Nat.mul_one _))
  have hmul := (MvPolynomial.totalDegree_mul (f 0 ^ d 0) (f 1 ^ d 1)).trans (add_le_add hp0 hp1)
  refine hmul.trans ?_
  rw [totalDegree_eq_sup_fin2]
  exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd

lemma bezout_nonvertical {G : MvPolynomial (Fin 2) ℝ} (hG : Irreducible G)
    (hdeg2 : 2 ≤ G.totalDegree) {α β : ℝ} {T : Finset ℝ²}
    (hcard : G.totalDegree < T.card)
    (hT_line : ∀ p ∈ T, p 1 = α * p 0 + β)
    (hT_zero : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) G = 0) : False := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0, X 1 + C α * X 0 + C β]
  let g : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0, X 1 - C α * X 0 - C β]
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval f
  let ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval g
  have hgf : ∀ P, ψ (φ P) = P := by
    intro P
    have hcomp : ψ.comp φ = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  have hfg : ∀ P, φ (ψ P) = P := by
    intro P
    have hcomp : φ.comp ψ = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  let e : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hfg) (AlgHom.ext hgf)
  let H : MvPolynomial (Fin 2) ℝ := φ G
  have hH_irr : Irreducible H := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hG
  have hf_deg : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X 1 + C α * X 0 + C β : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [g]
    · change (X 1 - C α * X 0 - C β : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hH_deg : H.totalDegree = G.totalDegree := by
    apply le_antisymm (totalDegree_aeval_le hf_deg G)
    have h1 := totalDegree_aeval_le hg_deg H
    rwa [show ψ H = G from hgf G] at h1
  let h : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℝ)] H
  have hh_deg : h.natDegree ≤ H.totalDegree := by
    change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℝ)] H).natDegree ≤ H.totalDegree
    conv_lhs => rw [H.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro d hd
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hd1 : d 1 = 0
    · rw [hd1, pow_zero, mul_one, Polynomial.algebraMap_eq]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      have hle : d 0 + d 1 ≤ H.totalDegree := by
        rw [totalDegree_eq_sup_fin2]; exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
      omega
    · rw [zero_pow hd1, mul_zero, mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hh_eval : ∀ x : ℝ, Polynomial.eval x h = MvPolynomial.eval ![x, α * x + β] G := by
    intro x
    have h1 : Polynomial.eval x h = MvPolynomial.eval ![x, 0] H := by
      have : (Polynomial.evalRingHom x).comp (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℝ)]).toRingHom =
          MvPolynomial.eval ![x, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun this H
    rw [h1]
    have h2 : (MvPolynomial.eval ![x, 0]).comp φ.toRingHom = MvPolynomial.eval ![x, α * x + β] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [φ, f]
    exact RingHom.congr_fun h2 G
  have hT_inj : Function.Injective (fun p : T => (p : ℝ²) 0) := by
    intro p q hpq
    dsimp only at hpq
    apply Subtype.ext
    ext i; fin_cases i
    · exact hpq
    · change (p : ℝ²) 1 = (q : ℝ²) 1
      rw [hT_line p.1 p.2, hT_line q.1 q.2, hpq]
  have hh_roots : ∀ p : T, Polynomial.eval ((p : ℝ²) 0) h = 0 := by
    intro p
    rw [hh_eval]
    have heq : ![(p : ℝ²) 0, α * (p : ℝ²) 0 + β] = (fun i => (p : ℝ²) i) := by
      ext i; fin_cases i
      · simp
      · change α * (p : ℝ²) 0 + β = (p : ℝ²) 1
        exact (hT_line p.1 p.2).symm
    rw [heq]
    exact hT_zero p.1 p.2
  have hh_zero : h = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h hT_inj hh_roots
    rw [Fintype.card_coe]
    omega
  have hcoeff_zero : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → H.coeff d = 0 := by
    intro d hd1
    have hcoeff_h : h.coeff (d 0) = H.coeff d := by
      change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℝ)] H).coeff (d 0) = H.coeff d
      conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℝ)]) (monomial d (coeff d H))).coeff (d 0) =
          coeff d H := by
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp [hd1, Polynomial.algebraMap_eq]
      rw [Finset.sum_eq_single d]
      · exact hterm
      · intro e _ hed
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases he1 : e 1 = 0
        · rw [he1, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
          split_ifs with he0
          · exfalso; apply hed
            ext i; fin_cases i
            · exact (by omega : e 0 = d 0)
            · exact (by omega : e 1 = d 1)
          · rfl
        · simp [zero_pow he1]
      · intro hd_not
        rw [hterm]
        exact MvPolynomial.notMem_support_iff.mp hd_not
    rw [← hcoeff_h, hh_zero, Polynomial.coeff_zero]
  have hdvd : X (1 : Fin 2) ∣ H := by
    refine ⟨∑ d ∈ H.support, MvPolynomial.monomial (d - Finsupp.single 1 1) (H.coeff d), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [H.as_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1_pos : 1 ≤ d 1 := by
      by_contra h0
      exact MvPolynomial.mem_support_iff.mp hd (hcoeff_zero d (by omega))
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hadd : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d := by
      ext i; fin_cases i
      · simp
      · simp; omega
    rw [hadd]
  have hX1_not_unit : ¬ IsUnit (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) := by
    intro hu
    have := totalDegree_eq_zero_of_isUnit hu
    simp at this
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_unit : IsUnit Q := (hH_irr.isUnit_or_isUnit hQ).resolve_left hX1_not_unit
  have h1 : H.totalDegree = 1 := by
    rw [hQ, totalDegree_mul_eq (MvPolynomial.X_ne_zero 1) hQ_unit.ne_zero,
      totalDegree_eq_zero_of_isUnit hQ_unit, MvPolynomial.totalDegree_X, add_zero]
  omega

lemma bezout_line_irreducible {G : MvPolynomial (Fin 2) ℝ} (hG : Irreducible G)
    (hdeg2 : 2 ≤ G.totalDegree) {p0 p1 : ℝ²} (hp01 : p0 ≠ p1) {T : Finset ℝ²}
    (hcard : G.totalDegree < T.card)
    (hT_line : ∀ p ∈ T, p ∈ line[ℝ, p0, p1])
    (hT_zero : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) G = 0) : False := by
  have hne : p1 0 - p0 0 ≠ 0 ∨ p1 1 - p0 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hp01
    ext i; fin_cases i
    · change p0 0 = p1 0; linarith [h.1]
    · change p0 1 = p1 1; linarith [h.2]
  rcases hne with hdx | hdy
  · let α := (p1 1 - p0 1) / (p1 0 - p0 0)
    let β := p0 1 - α * p0 0
    refine bezout_nonvertical hG hdeg2 hcard (α := α) (β := β) ?_ hT_zero
    intro p hp
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hT_line p hp)
    have hpx : p 0 = t * (p1 0 - p0 0) + p0 0 := by
      have := congrArg (fun q : ℝ² => q 0) ht.symm
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using this
    have hpy : p 1 = t * (p1 1 - p0 1) + p0 1 := by
      have := congrArg (fun q : ℝ² => q 1) ht.symm
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using this
    dsimp only [α, β]
    rw [hpx, hpy]
    field_simp
    ring
  · let sw : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 1, X 0]
    let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval sw
    have hinv : ∀ P, φ (φ P) = P := by
      intro P
      have hcomp : φ.comp φ = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [φ, sw]
      exact AlgHom.congr_fun hcomp P
    let e : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      AlgEquiv.ofAlgHom φ φ (AlgHom.ext hinv) (AlgHom.ext hinv)
    let G' : MvPolynomial (Fin 2) ℝ := φ G
    have hG'_irr : Irreducible G' := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hG
    have hsw_deg : ∀ i, (sw i).totalDegree ≤ 1 := by
      intro i; fin_cases i <;> simp [sw]
    have hG'_deg : G'.totalDegree = G.totalDegree := by
      apply le_antisymm (totalDegree_aeval_le hsw_deg G)
      have h1 := totalDegree_aeval_le hsw_deg G'
      rwa [show φ G' = G from hinv G] at h1
    let swapPt : ℝ² → ℝ² := fun p => WithLp.toLp 2 ![p 1, p 0]
    have hswap_inj : Function.Injective swapPt := by
      intro p q hpq
      ext i; fin_cases i
      · exact congrArg (fun r : ℝ² => r 1) hpq
      · exact congrArg (fun r : ℝ² => r 0) hpq
    let T' : Finset ℝ² := T.image swapPt
    have hT'_card : G'.totalDegree < T'.card := by
      rw [hG'_deg, Finset.card_image_of_injective T hswap_inj]
      exact hcard
    let α := (p1 0 - p0 0) / (p1 1 - p0 1)
    let β := p0 0 - α * p0 1
    refine bezout_nonvertical hG'_irr (by omega) hT'_card (α := α) (β := β) ?_ ?_
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hT_line p hp)
      have hpx : p 0 = t * (p1 0 - p0 0) + p0 0 := by
        have := congrArg (fun r : ℝ² => r 0) ht.symm
        simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using this
      have hpy : p 1 = t * (p1 1 - p0 1) + p0 1 := by
        have := congrArg (fun r : ℝ² => r 1) ht.symm
        simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using this
      change p 0 = α * p 1 + β
      dsimp only [α, β]
      rw [hpx, hpy]
      field_simp
      ring
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hev : (MvPolynomial.eval (fun i => (swapPt p) i)).comp φ.toRingHom =
          MvPolynomial.eval (fun i => p i) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp [φ, sw, swapPt]
      exact (RingHom.congr_fun hev G).trans (hT_zero p hp)

/- Section 4: Main reduction combining curve capture, Bezout exclusion, and H2 -/

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1.H2 := by
  intro hcap hrsz K η hη
  obtain ⟨d, c, hc, N1, hcap_spec⟩ := hcap K η hη
  let D : ℕ := max d 1
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hD_ge : d ≤ D := le_max_left d 1
  have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  let c' : ℝ := c / (2 * (D : ℝ) ^ 4)
  have hc' : 0 < c' := by positivity
  obtain ⟨N2, hrsz_spec⟩ := hrsz D c' hc'
  refine ⟨max (max N1 N2) (max 1 (Nat.ceil (8 * (D : ℝ) / c) + 1)), ?_⟩
  intro V B hVN hdisjVB hncVB hBsq hcapB hgenB V0 V1 V2 V3
    ⟨h0V, h1V, h2V, h3V⟩ ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ A hA_rain hA_deg
  by_contra hlt
  push Not at hlt
  have hVN1 : N1 ≤ V.card := (le_max_left N1 N2).trans ((le_max_left _ _).trans hVN)
  have hVN2 : N2 ≤ V.card := (le_max_right N1 N2).trans ((le_max_left _ _).trans hVN)
  have hVpos : 0 < V.card :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans ((le_max_right _ _).trans hVN))
  have hVposR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
  have hVbig : 8 * (D : ℝ) / c < (V.card : ℝ) := by
    have h1 : Nat.ceil (8 * (D : ℝ) / c) + 1 ≤ V.card :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hVN)
    have h2 : 8 * (D : ℝ) / c ≤ (Nat.ceil (8 * (D : ℝ) / c) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (8 * (D : ℝ) / c) : ℝ) + 1 ≤ (V.card : ℝ) := by exact_mod_cast h1
    linarith
  have hlin_small : 4 * (D : ℝ) * (V.card : ℝ) < (c / 2) * (V.card : ℝ) ^ 2 := by
    have hmul : 8 * (D : ℝ) < c * (V.card : ℝ) := by
      have := mul_lt_mul_of_pos_left hVbig hc
      have heq : c * (8 * (D : ℝ) / c) = 8 * (D : ℝ) := by field_simp
      linarith
    nlinarith
  -- Step 1: Apply H1 to capture quadratically many lines of A on Z(F)
  obtain ⟨F, hF0, hFdeg_d, hAF_card⟩ :=
    hcap_spec V B hVN1 hdisjVB hncVB hBsq hcapB hgenB V0 V1 V2 V3
      ⟨h0V, h1V, h2V, h3V⟩ ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ A hA_rain hA_deg hlt
  have hFdeg : F.totalDegree ≤ D := hFdeg_d.trans hD_ge
  let A_F := A.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) F = 0)
  -- Step 2: Factor F into irreducibles and separate linear vs nonlinear factors
  let fs_ms := UniqueFactorizationMonoid.factors F
  let fs : Finset (MvPolynomial (Fin 2) ℝ) := fs_ms.toFinset
  have hfs_card : fs.card ≤ D :=
    (Multiset.toFinset_card_le fs_ms).trans ((factors_card_le_totalDegree hF0).trans hFdeg)
  let fs_lin := fs.filter (fun G => G.totalDegree = 1)
  let fs_nl := fs.filter (fun G => 2 ≤ G.totalDegree)
  have hncV : NonCollinearFor 5 (V : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr Finset.subset_union_left) hncVB
  -- Step 3: Eliminate lines passing through any linear-factor zero in V
  let B_lin : Finset ℝ² := fs_lin.biUnion (fun G => V.filter (fun p => MvPolynomial.eval (fun i => p i) G = 0))
  have hB_lin_sub : B_lin ⊆ V := by
    intro p hp
    obtain ⟨G, _, hpG⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpG).1
  have hB_lin_card : B_lin.card ≤ 4 * D := by
    calc B_lin.card
        ≤ ∑ G ∈ fs_lin, (V.filter (fun p => MvPolynomial.eval (fun i => p i) G = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _G ∈ fs_lin, 4 := by
          apply Finset.sum_le_sum
          intro G hG
          exact linear_factor_card_le_four hncV (Finset.mem_filter.mp hG).2
      _ = fs_lin.card * 4 := by simp
      _ ≤ fs.card * 4 := Nat.mul_le_mul_right 4 (Finset.card_filter_le _ _)
      _ ≤ D * 4 := Nat.mul_le_mul_right 4 hfs_card
      _ = 4 * D := Nat.mul_comm _ _
  let A_lin := A_F.filter (fun L => ∃ p ∈ B_lin, p ∈ L)
  have hA_lin_sub : A_lin ⊆ B_lin.biUnion (fun p => A_F.filter (fun L => p ∈ L)) := by
    intro L hL
    obtain ⟨hLF, p, hpB, hpL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_filter.mpr ⟨hLF, hpL⟩⟩
  have hA_lin_card : A_lin.card ≤ 4 * D * V.card := by
    calc A_lin.card
        ≤ (B_lin.biUnion (fun p => A_F.filter (fun L => p ∈ L))).card := Finset.card_le_card hA_lin_sub
      _ ≤ ∑ p ∈ B_lin, (A_F.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ B_lin, V.card := by
          apply Finset.sum_le_sum
          intro p hp
          have hpb := pencil_bound (S := V) (A := A_F)
            (fun L hL => (hA_rain L (Finset.mem_filter.mp hL).1).1) (hB_lin_sub hp)
          omega
      _ = B_lin.card * V.card := by simp
      _ ≤ (4 * D) * V.card := Nat.mul_le_mul_right V.card hB_lin_card
  let A_nl := A_F \ A_lin
  have hA_nl_card : (c / 2) * (V.card : ℝ) ^ 2 < (A_nl.card : ℝ) := by
    have hsub : A_lin ⊆ A_F := Finset.filter_subset (fun L => ∃ p ∈ B_lin, p ∈ L) A_F
    have hadd : A_nl.card + A_lin.card = A_F.card := Finset.card_sdiff_add_card_eq_card hsub
    have haddR : (A_nl.card : ℝ) + (A_lin.card : ℝ) = (A_F.card : ℝ) := by exact_mod_cast hadd
    have hlinR : (A_lin.card : ℝ) ≤ 4 * (D : ℝ) * (V.card : ℝ) := by exact_mod_cast hA_lin_card
    linarith
  -- Step 4: Every line in A_nl has all four rainbow points on nonlinear irreducible factors
  let fiber := fun q : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ ×
      MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ =>
    A_nl.filter (fun L =>
      (∃ p ∈ V0, p ∈ L ∧ MvPolynomial.eval (fun i => p i) q.1 = 0) ∧
      (∃ p ∈ V1, p ∈ L ∧ MvPolynomial.eval (fun i => p i) q.2.1 = 0) ∧
      (∃ p ∈ V2, p ∈ L ∧ MvPolynomial.eval (fun i => p i) q.2.2.1 = 0) ∧
      (∃ p ∈ V3, p ∈ L ∧ MvPolynomial.eval (fun i => p i) q.2.2.2 = 0))
  let Qset := fs_nl ×ˢ (fs_nl ×ˢ (fs_nl ×ˢ fs_nl))
  have hA_nl_cover : A_nl ⊆ Qset.biUnion fiber := by
    intro L hL
    have hLF : L ∈ A_F := (Finset.mem_sdiff.mp hL).1
    have hLnotlin : L ∉ A_lin := (Finset.mem_sdiff.mp hL).2
    have hLA : L ∈ A := (Finset.mem_filter.mp hLF).1
    have hLzero : ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) F = 0 :=
      (Finset.mem_filter.mp hLF).2
    have hrainL := hA_rain L hLA
    have hex_nl : ∀ {U : Finset ℝ²}, U ⊆ V → (U.filter (fun p => p ∈ L)).card = 1 →
        ∃ G ∈ fs_nl, ∃ p ∈ U, p ∈ L ∧ MvPolynomial.eval (fun i => p i) G = 0 := by
      intro U hUV hU1
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hU1
      have hp_mem : p ∈ U.filter (fun q => q ∈ L) := by rw [hp]; exact Finset.mem_singleton_self p
      obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp_mem
      have hpV : p ∈ V := hUV hpU
      obtain ⟨G, hGms, hGp⟩ := exists_factor_eval_eq_zero hF0 (hLzero p hpV hpL)
      have hGfs : G ∈ fs := Multiset.mem_toFinset.mpr hGms
      have hGirr : Irreducible G := UniqueFactorizationMonoid.irreducible_of_factor G hGms
      have hGdeg1 : 1 ≤ G.totalDegree := totalDegree_pos_of_irreducible hGirr
      have hGdeg_ne1 : G.totalDegree ≠ 1 := by
        intro h1
        apply hLnotlin
        refine Finset.mem_filter.mpr ⟨hLF, p, ?_, hpL⟩
        exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGfs, h1⟩,
          Finset.mem_filter.mpr ⟨hpV, hGp⟩⟩
      exact ⟨G, Finset.mem_filter.mpr ⟨hGfs, by omega⟩, p, hpU, hpL, hGp⟩
    obtain ⟨G0, hG0, hp0⟩ := hex_nl h0V hrainL.2.1
    obtain ⟨G1, hG1, hp1⟩ := hex_nl h1V hrainL.2.2.1
    obtain ⟨G2, hG2, hp2⟩ := hex_nl h2V hrainL.2.2.2.1
    obtain ⟨G3, hG3, hp3⟩ := hex_nl h3V hrainL.2.2.2.2
    refine Finset.mem_biUnion.mpr ⟨(G0, G1, G2, G3), ?_, Finset.mem_filter.mpr ⟨hL, hp0, hp1, hp2, hp3⟩⟩
    exact Finset.mem_product.mpr ⟨hG0, Finset.mem_product.mpr ⟨hG1, Finset.mem_product.mpr ⟨hG2, hG3⟩⟩⟩
  have hQset_card : Qset.card ≤ D ^ 4 := by
    have hnl_le : fs_nl.card ≤ D := (Finset.card_filter_le _ _).trans hfs_card
    have hprod : Qset.card = fs_nl.card ^ 4 := by
      simp only [Qset, Finset.card_product]
      ring
    rw [hprod]
    exact Nat.pow_le_pow_left hnl_le 4
  have hex_quad : ∃ q ∈ Qset, c' * (V.card : ℝ) ^ 2 ≤ ((fiber q).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum : (A_nl.card : ℝ) ≤ ∑ q ∈ Qset, ((fiber q).card : ℝ) := by
      have hnat : A_nl.card ≤ ∑ q ∈ Qset, (fiber q).card :=
        (Finset.card_le_card hA_nl_cover).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hbound : ∑ q ∈ Qset, ((fiber q).card : ℝ) ≤ (Qset.card : ℝ) * (c' * (V.card : ℝ) ^ 2) := by
      calc ∑ q ∈ Qset, ((fiber q).card : ℝ)
          ≤ ∑ _q ∈ Qset, (c' * (V.card : ℝ) ^ 2) := Finset.sum_le_sum (fun q hq => le_of_lt (hall q hq))
        _ = (Qset.card : ℝ) * (c' * (V.card : ℝ) ^ 2) := by simp
    have hQR : (Qset.card : ℝ) ≤ (D : ℝ) ^ 4 := by exact_mod_cast hQset_card
    have hDc' : (D : ℝ) ^ 4 * (c' * (V.card : ℝ) ^ 2) = (c / 2) * (V.card : ℝ) ^ 2 := by
      dsimp only [c']
      field_simp
    have hle : (A_nl.card : ℝ) ≤ (c / 2) * (V.card : ℝ) ^ 2 := by
      calc (A_nl.card : ℝ) ≤ (Qset.card : ℝ) * (c' * (V.card : ℝ) ^ 2) := hsum.trans hbound
        _ ≤ (D : ℝ) ^ 4 * (c' * (V.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hQR (by positivity)
        _ = (c / 2) * (V.card : ℝ) ^ 2 := hDc'
    linarith
  obtain ⟨⟨G0, G1, G2, G3⟩, hqmem, hfib_card⟩ := hex_quad
  have hG0_nl : G0 ∈ fs_nl := (Finset.mem_product.mp hqmem).1
  have hG1_nl : G1 ∈ fs_nl := (Finset.mem_product.mp (Finset.mem_product.mp hqmem).2).1
  have hG2_nl : G2 ∈ fs_nl :=
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hqmem).2).2).1
  have hG3_nl : G3 ∈ fs_nl :=
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hqmem).2).2).2
  have hnl_props : ∀ G ∈ fs_nl, Irreducible G ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ D := by
    intro G hG
    obtain ⟨hGfs, hG2⟩ := Finset.mem_filter.mp hG
    have hGms : G ∈ fs_ms := Multiset.mem_toFinset.mp hGfs
    exact ⟨UniqueFactorizationMonoid.irreducible_of_factor G hGms, hG2,
      (factor_totalDegree_le hF0 hGms).trans hFdeg⟩
  obtain ⟨hG0_irr, hG0_2, hG0_D⟩ := hnl_props G0 hG0_nl
  obtain ⟨hG1_irr, hG1_2, hG1_D⟩ := hnl_props G1 hG1_nl
  obtain ⟨hG2_irr, hG2_2, hG2_D⟩ := hnl_props G2 hG2_nl
  obtain ⟨hG3_irr, hG3_2, hG3_D⟩ := hnl_props G3 hG3_nl
  let A' := fiber (G0, G1, G2, G3)
  -- Step 5: Exclude the all-same-cubic case via Bezout, else contradict H2 on a triple
  by_cases hcub : Associated G0 G1 ∧ Associated G0 G2 ∧ Associated G0 G3 ∧ G0.totalDegree = 3
  · have hA'_pos : 0 < A'.card := by
      have : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hfib_card
      exact_mod_cast this
    obtain ⟨L, hLA'⟩ := Finset.card_pos.mp hA'_pos
    obtain ⟨hLnl, ⟨p0, hp0V0, hp0L, hp0G⟩, ⟨p1, hp1V1, hp1L, hp1G⟩,
      ⟨p2, hp2V2, hp2L, hp2G⟩, ⟨p3, hp3V3, hp3L, hp3G⟩⟩ := Finset.mem_filter.mp hLA'
    have hLA : L ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hLnl).1).1
    have h01 : p0 ≠ p1 := fun h => Finset.disjoint_left.mp hd01 hp0V0 (h ▸ hp1V1)
    have h02 : p0 ≠ p2 := fun h => Finset.disjoint_left.mp hd02 hp0V0 (h ▸ hp2V2)
    have h03 : p0 ≠ p3 := fun h => Finset.disjoint_left.mp hd03 hp0V0 (h ▸ hp3V3)
    have h12 : p1 ≠ p2 := fun h => Finset.disjoint_left.mp hd12 hp1V1 (h ▸ hp2V2)
    have h13 : p1 ≠ p3 := fun h => Finset.disjoint_left.mp hd13 hp1V1 (h ▸ hp3V3)
    have h23 : p2 ≠ p3 := fun h => Finset.disjoint_left.mp hd23 hp2V2 (h ▸ hp3V3)
    have hLeq : line[ℝ, p0, p1] = L := line_through (hA_rain L hLA).1 hp0L hp1L h01
    let T4 : Finset ℝ² := {p0, p1, p2, p3}
    have hT4_card : T4.card = 4 := by
      simp [T4, h01, h02, h03, h12, h13, h23]
    refine bezout_line_irreducible hG0_irr hG0_2 h01 (T := T4) (by omega) ?_ ?_
    · intro p hp
      rw [hLeq]
      simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp0G
      · exact eval_eq_zero_of_associated hcub.1.symm hp1G
      · exact eval_eq_zero_of_associated hcub.2.1.symm hp2G
      · exact eval_eq_zero_of_associated hcub.2.2.1.symm hp3G
  · have htri : ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) ∨
        ¬ (Associated G0 G1 ∧ Associated G0 G3 ∧ G0.totalDegree = 3) := by
      by_contra hboth
      push Not at hboth
      exact hcub ⟨hboth.1.1, hboth.1.2.1, hboth.2.2.1, hboth.1.2.2⟩
    rcases htri with hnot012 | hnot013
    · let S0 := V0.filter (fun p => MvPolynomial.eval (fun i => p i) G0 = 0)
      let S1 := V1.filter (fun p => MvPolynomial.eval (fun i => p i) G1 = 0)
      let S2 := V2.filter (fun p => MvPolynomial.eval (fun i => p i) G2 = 0)
      have hcontra := hrsz_spec V.card hVN2 G0 G1 G2 hG0_irr hG1_irr hG2_irr
        hG0_2 hG0_D hG1_2 hG1_D hG2_2 hG2_D hnot012 S0 S1 S2
        ((Finset.card_filter_le _ _).trans (Finset.card_le_card h0V))
        ((Finset.card_filter_le _ _).trans (Finset.card_le_card h1V))
        ((Finset.card_filter_le _ _).trans (Finset.card_le_card h2V))
        (hd01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (hd02.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        A' (by
          intro L hLA'
          obtain ⟨hLnl, ⟨p0, hp0V, hp0L, hp0G⟩, ⟨p1, hp1V, hp1L, hp1G⟩,
            ⟨p2, hp2V, hp2L, hp2G⟩, _⟩ := Finset.mem_filter.mp hLA'
          have hLA : L ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hLnl).1).1
          have h01 : p0 ≠ p1 := fun h => Finset.disjoint_left.mp hd01 hp0V (h ▸ hp1V)
          exact ⟨p0, Finset.mem_filter.mpr ⟨hp0V, hp0G⟩,
            p1, Finset.mem_filter.mpr ⟨hp1V, hp1G⟩,
            p2, Finset.mem_filter.mpr ⟨hp2V, hp2G⟩,
            (line_through (hA_rain L hLA).1 hp0L hp1L h01).symm, hp2L⟩)
      exact not_lt_of_ge hfib_card hcontra
    · let S0 := V0.filter (fun p => MvPolynomial.eval (fun i => p i) G0 = 0)
      let S1 := V1.filter (fun p => MvPolynomial.eval (fun i => p i) G1 = 0)
      let S3 := V3.filter (fun p => MvPolynomial.eval (fun i => p i) G3 = 0)
      have hcontra := hrsz_spec V.card hVN2 G0 G1 G3 hG0_irr hG1_irr hG3_irr
        hG0_2 hG0_D hG1_2 hG1_D hG3_2 hG3_D hnot013 S0 S1 S3
        ((Finset.card_filter_le _ _).trans (Finset.card_le_card h0V))
        ((Finset.card_filter_le _ _).trans (Finset.card_le_card h1V))
        ((Finset.card_filter_le _ _).trans (Finset.card_le_card h3V))
        (hd01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (hd03.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (hd13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        A' (by
          intro L hLA'
          obtain ⟨hLnl, ⟨p0, hp0V, hp0L, hp0G⟩, ⟨p1, hp1V, hp1L, hp1G⟩,
            _, ⟨p3, hp3V, hp3L, hp3G⟩⟩ := Finset.mem_filter.mp hLA'
          have hLA : L ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hLnl).1).1
          have h01 : p0 ≠ p1 := fun h => Finset.disjoint_left.mp hd01 hp0V (h ▸ hp1V)
          exact ⟨p0, Finset.mem_filter.mpr ⟨hp0V, hp0G⟩,
            p1, Finset.mem_filter.mpr ⟨hp1V, hp1G⟩,
            p3, Finset.mem_filter.mpr ⟨hp3V, hp3G⟩,
            (line_through (hA_rain L hLA).1 hp0L hp1L h01).symm, hp3L⟩)
      exact not_lt_of_ge hfib_card hcontra

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2
