import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Irreducible Decomposition, Exceptional-Point Removal, and Smooth Absolutely-Irreducible Core

We reduce `OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3.H3` to four independent algebraic-geometric
statements:

1. `H1` (affine Bezout bound for non-associated irreducible curves): two non-associated irreducible
   polynomials `G1, G2 ∈ ℝ[X, Y]` share at most `deg G1 * deg G2` real zeros.
2. `H2` (singular-locus Bezout bound): an irreducible curve `G ∈ ℝ[X, Y]` of degree at least two
   has at most `deg G * (deg G - 1)` real singular points.
3. `H3` (complex-reducible real-zero bound): a real irreducible polynomial `G ∈ ℝ[X, Y]` that
   factors nontrivially over `ℂ` has at most `(deg G)^2` real zeros.
4. `H4` (smooth absolutely-irreducible Raz-Sharir-de Zeeuw core): three nonlinear plane curves
   remaining irreducible over `ℂ` that are not all associates of the same cubic support
   subquadratically many non-vertical lines meeting smooth, component-disjoint point sets in three
   distinct points.

Inside `main`, we unconditionally prove in Lean:
- Total-degree additivity and UFD factorization degree/count bounds in `ℝ[X, Y]`.
- Collinearity of linear-factor zero loci and the four-point cap from `NonCollinearFor 5`.
- Deduplication of nonlinear irreducible factors up to associates.
- Linear-cost elimination of all lines incident to linear-factor points, pairwise curve
  intersections (`H1`), singular points (`H2`), and complex-reducible curve points (`H3`) via
  the first premise of `H3`.
- Cubic-component Bezout exclusion for four-point off-curve lines via the second premise of `H3`.
- Pigeonhole over at most `d^3` valid triples of smooth absolutely irreducible components into `H4`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Affine Bezout bound for two non-associated irreducible plane curves over `ℝ`. -/
def H1 : Prop :=
  ∀ G1 G2 : MvPolynomial (Fin 2) ℝ,
    Irreducible G1 → Irreducible G2 → ¬ Associated G1 G2 →
    ∀ T : Finset ℝ²,
      (∀ p ∈ T, eval (fun i => p i) G1 = 0 ∧ eval (fun i => p i) G2 = 0) →
      T.card ≤ G1.totalDegree * G2.totalDegree

/-- Singular-locus bound for an irreducible nonlinear plane curve over `ℝ`. -/
def H2 : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℝ,
    Irreducible G → 2 ≤ G.totalDegree →
    ∀ T : Finset ℝ²,
      (∀ p ∈ T, eval (fun i => p i) G = 0 ∧
        eval (fun i => p i) (pderiv 0 G) = 0 ∧
        eval (fun i => p i) (pderiv 1 G) = 0) →
      T.card ≤ G.totalDegree * (G.totalDegree - 1)

/-- Real-zero bound for a real irreducible plane curve that splits over `ℂ`. -/
def H3 : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℝ,
    Irreducible G → ¬ Irreducible (G.map (algebraMap ℝ ℂ)) →
    ∀ T : Finset ℝ²,
      (∀ p ∈ T, eval (fun i => p i) G = 0) →
      T.card ≤ G.totalDegree ^ 2

/-- Smooth, absolutely-irreducible, component-disjoint, non-vertical collinear-triple bound. -/
def H4 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
    Irreducible (G0.map (algebraMap ℝ ℂ)) →
    Irreducible (G1.map (algebraMap ℝ ℂ)) →
    Irreducible (G2.map (algebraMap ℝ ℂ)) →
    2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
    2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
    2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
    ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
    ∀ S0 S1 S2 : Finset ℝ²,
      S0.card ≤ n → S1.card ≤ n → S2.card ≤ n →
      (¬ Associated G0 G1 → Disjoint S0 S1) →
      (¬ Associated G0 G2 → Disjoint S0 S2) →
      (¬ Associated G1 G2 → Disjoint S1 S2) →
      (∀ p ∈ S0, eval (fun i => p i) G0 = 0 ∧
        (eval (fun i => p i) (pderiv 0 G0) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 G0) ≠ 0)) →
      (∀ p ∈ S1, eval (fun i => p i) G1 = 0 ∧
        (eval (fun i => p i) (pderiv 0 G1) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 G1) ≠ 0)) →
      (∀ p ∈ S2, eval (fun i => p i) G2 = 0 ∧
        (eval (fun i => p i) (pderiv 0 G2) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 G2) ≠ 0)) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A,
          (∃ p ∈ S0, ∃ q ∈ S1, ∃ r ∈ S2,
            p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ L = line[ℝ, p, q] ∧ r ∈ L) ∧
          (∀ p ∈ S0 ∪ S1 ∪ S2, ∀ q ∈ S0 ∪ S1 ∪ S2, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)) →
        (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

/- ### Section 1: Degree additivity and UFD factorization in `ℝ[X, Y]` -/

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

lemma factor_dvd {F G : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    (hG : G ∈ UniqueFactorizationMonoid.factors F) : G ∣ F := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF
  exact dvd_trans (Multiset.dvd_prod hG) ⟨(u : MvPolynomial (Fin 2) ℝ), hu.symm⟩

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

/- ### Section 2: Linear-factor zero-set collinearity and four-point cap -/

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

lemma linear_factor_card_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {G : MvPolynomial (Fin 2) ℝ} (hdeg : G.totalDegree = 1) :
    (S.filter (fun p => MvPolynomial.eval (fun i => p i) G = 0)).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun p => MvPolynomial.eval (fun i => p i) G = 0)).card := by omega
  obtain ⟨W, hWsub, hW5⟩ := Finset.exists_subset_card_eq h5
  have hWS : (W : Set ℝ²) ⊆ (S : Set ℝ²) := fun p hp => (Finset.mem_filter.mp (hWsub hp)).1
  have hWcol : Collinear ℝ (W : Set ℝ²) :=
    (linear_zero_set_collinear hdeg).subset fun p hp => (Finset.mem_filter.mp (hWsub hp)).2
  exact hnc (W : Set ℝ²) hWS W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) hWcol

/- ### Section 3: Deduplicating factors up to associates and line-root exclusion -/

lemma dedup_associated (fs : Finset (MvPolynomial (Fin 2) ℝ)) :
    ∃ reps : Finset (MvPolynomial (Fin 2) ℝ),
      reps ⊆ fs ∧
      (∀ G1 ∈ reps, ∀ G2 ∈ reps, G1 ≠ G2 → ¬ Associated G1 G2) ∧
      (∀ G ∈ fs, ∃ G' ∈ reps, Associated G G') := by
  induction fs using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨reps, hsub, hna, hcov⟩ := ih
    by_cases hex : ∃ b ∈ reps, Associated a b
    · refine ⟨reps, hsub.trans (Finset.subset_insert a s), hna, ?_⟩
      intro G hG
      rcases Finset.mem_insert.mp hG with rfl | hGs
      · exact hex
      · exact hcov G hGs
    · push Not at hex
      refine ⟨insert a reps, Finset.insert_subset_insert a hsub, ?_, ?_⟩
      · intro G1 h1 G2 h2 hne
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
          rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact hex G2 h2'
        · exact fun h => hex G1 h1' h.symm
        · exact hna G1 h1' G2 h2' hne
      · intro G hG
        rcases Finset.mem_insert.mp hG with rfl | hGs
        · exact ⟨G, Finset.mem_insert_self G reps, Associated.refl G⟩
        · obtain ⟨b, hb, hab⟩ := hcov G hGs
          exact ⟨b, Finset.mem_insert_of_mem hb, hab⟩

lemma four_points_on_factor_deg_ge_four
    (h_root : ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
      ∀ (p₀ v : ℝ²) (t₀ : ℝ),
        MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
        ∀ R : Finset ℝ,
          (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d)
    {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {F G : MvPolynomial (Fin 2) ℝ}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hoff : ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0)
    (hdvd : G ∣ F)
    (hvan : ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0) :
    4 ≤ G.totalDegree := by
  let U : Finset ℝ² := S.filter (fun p => p ∈ L)
  have hU4 : U.card = 4 := OMA.R_Erdos101_erdos_101_R1.four_points hL
  obtain ⟨a, haU, b, hbU, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  have hL_eq : line[ℝ, a, b] = L :=
    OMA.R_Erdos101_erdos_101_R1.line_through hL
      (Finset.mem_filter.mp haU).2 (Finset.mem_filter.mp hbU).2 hab
  let v : ℝ² := b - a
  have hparam : ∀ q : ℝ², q ∈ L → ∃ t : ℝ, ∀ i : Fin 2, q i = a i + t * v i := by
    intro q hq
    rw [← hL_eq] at hq
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
    refine ⟨t, fun i => ?_⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      v, PiLp.sub_apply]
    ring
  obtain ⟨p_off, hp_offL, hF_off⟩ := hoff
  obtain ⟨t₀, ht₀⟩ := hparam p_off hp_offL
  have hG_off : eval (fun i => a i + t₀ * v i) G ≠ 0 := by
    have hfun : (fun i => a i + t₀ * v i) = fun i => p_off i := funext fun i => (ht₀ i).symm
    rw [hfun]
    intro hG0
    obtain ⟨Q, rfl⟩ := hdvd
    apply hF_off
    rw [MvPolynomial.eval_mul, hG0, zero_mul]
  have hU_param : ∀ q : U, ∃ t : ℝ, ∀ i : Fin 2, q.1 i = a i + t * v i :=
    fun q => hparam q.1 (Finset.mem_filter.mp q.2).2
  let t : U → ℝ := fun q => Classical.choose (hU_param q)
  have ht : ∀ q : U, ∀ i : Fin 2, q.1 i = a i + t q * v i :=
    fun q => Classical.choose_spec (hU_param q)
  have ht_inj : Function.Injective t := by
    intro q1 q2 heq
    apply Subtype.ext
    ext i
    rw [ht q1 i, ht q2 i, heq]
  let R : Finset ℝ := U.attach.image t
  have hR_card : R.card = 4 := by
    rw [Finset.card_image_of_injective _ ht_inj, Finset.card_attach, hU4]
  have hR_filt : R.filter (fun r : ℝ => MvPolynomial.eval (fun i => a i + r * v i) G = 0) = R := by
    apply Finset.filter_eq_self.mpr
    intro r hr
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
    have hfun : (fun i => a i + t q * v i) = fun i => q.1 i := funext fun i => (ht q i).symm
    rw [hfun]
    exact hvan q.1 (Finset.mem_filter.mp q.2).1 (Finset.mem_filter.mp q.2).2
  have hbound := h_root G.totalDegree G le_rfl a v t₀ hG_off R
  rw [hR_filt, hR_card] at hbound
  exact hbound

lemma card_erase_ge_sub_one (U : Finset ℝ²) (p : ℝ²) : U.card - 1 ≤ (U.erase p).card := by
  by_cases hp : p ∈ U
  · rw [Finset.card_erase_of_mem hp]
  · rw [Finset.erase_eq_of_notMem hp]; omega

lemma exists_third_mem {U : Finset ℝ²} (hcard : 3 ≤ U.card) (p q : ℝ²) :
    ∃ r ∈ U, r ≠ p ∧ r ≠ q := by
  have h1 := card_erase_ge_sub_one U p
  have h2 := card_erase_ge_sub_one (U.erase p) q
  have hpos : 0 < ((U.erase p).erase q).card := by omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  obtain ⟨hrq, hr1⟩ := Finset.mem_erase.mp hr
  obtain ⟨hrp, hrU⟩ := Finset.mem_erase.mp hr1
  exact ⟨r, hrU, hrp, hrq⟩

/- ### Section 4: Main reduction combining `H1`, `H2`, `H3`, and `H4` -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3.H3 := by
  intro hbez hsing hcreduc hrsz h_inc h_root d ε hε
  let D : ℕ := max d 1
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hD_ge : d ≤ D := le_max_left d 1
  have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  let ε' : ℝ := ε / (2 * (D : ℝ) ^ 3)
  have hε' : 0 < ε' := by positivity
  obtain ⟨N0, hN0⟩ := hrsz D ε' hε'
  let C_exc : ℕ := 4 * D + D ^ 4 + 2 * D ^ 3
  let N1 : ℕ := max 1 (Nat.ceil (2 * (C_exc : ℝ) / ε) + 1)
  refine ⟨max N0 N1, ?_⟩
  intro n hn S hSn hnc F hF0 _ hFd hSvan A hA
  have hn0 : N0 ≤ n := (le_max_left N0 N1).trans hn
  have hn1 : N1 ≤ n := (le_max_right N0 N1).trans hn
  have hFdegD : F.totalDegree ≤ D := hFd.trans hD_ge
  -- Factor F into irreducibles in ℝ[X, Y]
  let fs_ms := UniqueFactorizationMonoid.factors F
  let fs : Finset (MvPolynomial (Fin 2) ℝ) := fs_ms.toFinset
  have hfs_card : fs.card ≤ D :=
    (Multiset.toFinset_card_le fs_ms).trans ((factors_card_le_totalDegree hF0).trans hFdegD)
  let fs_lin := fs.filter (fun G => G.totalDegree = 1)
  let fs_nl := fs.filter (fun G => 2 ≤ G.totalDegree)
  -- Deduplicate nonlinear irreducible factors up to associates
  obtain ⟨reps, hreps_sub, hreps_na, hreps_cov⟩ := dedup_associated fs_nl
  have hreps_card : reps.card ≤ D :=
    (Finset.card_le_card hreps_sub).trans ((Finset.card_filter_le _ _).trans hfs_card)
  have hreps_prop : ∀ G ∈ reps,
      Irreducible G ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ D ∧ G ∣ F := by
    intro G hG
    obtain ⟨hGfs, hG2⟩ := Finset.mem_filter.mp (hreps_sub hG)
    have hGms : G ∈ fs_ms := Multiset.mem_toFinset.mp hGfs
    exact ⟨UniqueFactorizationMonoid.irreducible_of_factor G hGms, hG2,
      (factor_totalDegree_le hF0 hGms).trans hFdegD, factor_dvd hF0 hGms⟩
  -- Build the four exceptional point sets inside S
  let B_lin : Finset ℝ² :=
    fs_lin.biUnion (fun G => S.filter (fun p => eval (fun i => p i) G = 0))
  let B_int : Finset ℝ² :=
    ((reps ×ˢ reps).filter (fun pq => pq.1 ≠ pq.2)).biUnion
      (fun pq => S.filter (fun p => eval (fun i => p i) pq.1 = 0 ∧ eval (fun i => p i) pq.2 = 0))
  let B_sing : Finset ℝ² :=
    reps.biUnion (fun G => S.filter (fun p =>
      eval (fun i => p i) G = 0 ∧
      eval (fun i => p i) (pderiv 0 G) = 0 ∧
      eval (fun i => p i) (pderiv 1 G) = 0))
  let B_creduc : Finset ℝ² :=
    (reps.filter (fun G => ¬ Irreducible (G.map (algebraMap ℝ ℂ)))).biUnion
      (fun G => S.filter (fun p => eval (fun i => p i) G = 0))
  let B_exc : Finset ℝ² := B_lin ∪ B_int ∪ B_sing ∪ B_creduc
  -- Bound each exceptional point set
  have hB_lin_card : B_lin.card ≤ 4 * D := by
    calc B_lin.card
        ≤ ∑ G ∈ fs_lin, (S.filter (fun p => eval (fun i => p i) G = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _G ∈ fs_lin, 4 := Finset.sum_le_sum fun G hG =>
          linear_factor_card_le_four hnc (Finset.mem_filter.mp hG).2
      _ = fs_lin.card * 4 := by simp
      _ ≤ fs.card * 4 := Nat.mul_le_mul_right 4 (Finset.card_filter_le _ _)
      _ ≤ D * 4 := Nat.mul_le_mul_right 4 hfs_card
      _ = 4 * D := Nat.mul_comm _ _
  have hB_int_card : B_int.card ≤ D ^ 4 := by
    calc B_int.card
        ≤ ∑ pq ∈ (reps ×ˢ reps).filter (fun pq => pq.1 ≠ pq.2),
            (S.filter (fun p => eval (fun i => p i) pq.1 = 0 ∧ eval (fun i => p i) pq.2 = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _pq ∈ (reps ×ˢ reps).filter (fun pq => pq.1 ≠ pq.2), D ^ 2 := by
          apply Finset.sum_le_sum
          intro pq hpq
          obtain ⟨hpq_mem, hne⟩ := Finset.mem_filter.mp hpq
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpq_mem
          obtain ⟨hi1, _, hd1, _⟩ := hreps_prop pq.1 h1
          obtain ⟨hi2, _, hd2, _⟩ := hreps_prop pq.2 h2
          have hna := hreps_na pq.1 h1 pq.2 h2 hne
          have hbz := hbez pq.1 pq.2 hi1 hi2 hna
            (S.filter (fun p => eval (fun i => p i) pq.1 = 0 ∧ eval (fun i => p i) pq.2 = 0))
            (fun p hp => (Finset.mem_filter.mp hp).2)
          exact hbz.trans (by rw [sq]; exact Nat.mul_le_mul hd1 hd2)
      _ = ((reps ×ˢ reps).filter (fun pq => pq.1 ≠ pq.2)).card * D ^ 2 := by simp
      _ ≤ (reps ×ˢ reps).card * D ^ 2 := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = (reps.card * reps.card) * D ^ 2 := by rw [Finset.card_product]
      _ ≤ (D * D) * D ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hreps_card hreps_card)
      _ = D ^ 4 := by ring
  have hB_sing_card : B_sing.card ≤ D ^ 3 := by
    calc B_sing.card
        ≤ ∑ G ∈ reps, (S.filter (fun p =>
            eval (fun i => p i) G = 0 ∧
            eval (fun i => p i) (pderiv 0 G) = 0 ∧
            eval (fun i => p i) (pderiv 1 G) = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _G ∈ reps, D ^ 2 := by
          apply Finset.sum_le_sum
          intro G hG
          obtain ⟨hi, h2, hd, _⟩ := hreps_prop G hG
          have hs := hsing G hi h2
            (S.filter (fun p => eval (fun i => p i) G = 0 ∧
              eval (fun i => p i) (pderiv 0 G) = 0 ∧
              eval (fun i => p i) (pderiv 1 G) = 0))
            (fun p hp => (Finset.mem_filter.mp hp).2)
          have hle1 : G.totalDegree * (G.totalDegree - 1) ≤ G.totalDegree * G.totalDegree :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          exact (hs.trans hle1).trans (by rw [sq]; exact Nat.mul_le_mul hd hd)
      _ = reps.card * D ^ 2 := by simp
      _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ hreps_card
      _ = D ^ 3 := by ring
  have hB_creduc_card : B_creduc.card ≤ D ^ 3 := by
    calc B_creduc.card
        ≤ ∑ G ∈ reps.filter (fun G => ¬ Irreducible (G.map (algebraMap ℝ ℂ))),
            (S.filter (fun p => eval (fun i => p i) G = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _G ∈ reps.filter (fun G => ¬ Irreducible (G.map (algebraMap ℝ ℂ))), D ^ 2 := by
          apply Finset.sum_le_sum
          intro G hG
          obtain ⟨hGreps, hnotc⟩ := Finset.mem_filter.mp hG
          obtain ⟨hi, _, hd, _⟩ := hreps_prop G hGreps
          have hcr := hcreduc G hi hnotc
            (S.filter (fun p => eval (fun i => p i) G = 0))
            (fun p hp => (Finset.mem_filter.mp hp).2)
          exact hcr.trans (Nat.pow_le_pow_left hd 2)
      _ = (reps.filter (fun G => ¬ Irreducible (G.map (algebraMap ℝ ℂ)))).card * D ^ 2 := by simp
      _ ≤ reps.card * D ^ 2 := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ hreps_card
      _ = D ^ 3 := by ring
  have hB_exc_card : B_exc.card ≤ C_exc := by
    have h1 : B_exc.card ≤ B_lin.card + B_int.card + B_sing.card + B_creduc.card := by
      calc B_exc.card
          ≤ (B_lin ∪ B_int ∪ B_sing).card + B_creduc.card := Finset.card_union_le _ _
        _ ≤ ((B_lin ∪ B_int).card + B_sing.card) + B_creduc.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ ((B_lin.card + B_int.card) + B_sing.card) + B_creduc.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ = B_lin.card + B_int.card + B_sing.card + B_creduc.card := by omega
    dsimp only [C_exc]
    omega
  -- Split A into lines hitting B_exc and clean lines avoiding B_exc
  let A_exc := A.filter (fun L => ∃ b ∈ B_exc, b ∈ L)
  let A_good := A.filter (fun L => ¬ ∃ b ∈ B_exc, b ∈ L)
  have hA_split : A_exc.card + A_good.card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have hA_exc_nat : A_exc.card ≤ C_exc * n :=
    (h_inc S B_exc A (fun L hL => (hA L hL).1)).trans (Nat.mul_le_mul hB_exc_card hSn)
  have hA_exc_R : (A_exc.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    have h1 : (A_exc.card : ℝ) ≤ (C_exc : ℝ) * (n : ℝ) := by exact_mod_cast hA_exc_nat
    have hn_ge : 2 * (C_exc : ℝ) / ε ≤ (n : ℝ) := by
      have hc : 2 * (C_exc : ℝ) / ε ≤ (Nat.ceil (2 * (C_exc : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (2 * (C_exc : ℝ) / ε) ≤ n :=
        le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hn1)
      exact hc.trans (by exact_mod_cast hle)
    have hmul : 2 * (C_exc : ℝ) ≤ ε * (n : ℝ) := by
      have := (div_le_iff₀ hε).mp hn_ge
      linarith
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  -- Clean points on absolutely irreducible nonlinear components
  let reps_abs := reps.filter (fun G => Irreducible (G.map (algebraMap ℝ ℂ)))
  have hreps_abs_card : reps_abs.card ≤ D := (Finset.card_filter_le _ _).trans hreps_card
  let S_comp : MvPolynomial (Fin 2) ℝ → Finset ℝ² :=
    fun G => (S \ B_exc).filter (fun p => eval (fun i => p i) G = 0)
  have hS_comp_sub : ∀ G, S_comp G ⊆ S :=
    fun G => (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hS_comp_disj : ∀ G1 ∈ reps_abs, ∀ G2 ∈ reps_abs, ¬ Associated G1 G2 →
      Disjoint (S_comp G1) (S_comp G2) := by
    intro G1 h1 G2 h2 hna
    have h1r : G1 ∈ reps := (Finset.mem_filter.mp h1).1
    have h2r : G2 ∈ reps := (Finset.mem_filter.mp h2).1
    have hne : G1 ≠ G2 := fun heq => hna (heq ▸ Associated.refl G1)
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    obtain ⟨hpSdiff, hpG1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, hpG2⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hpS, hpnotB⟩ := Finset.mem_sdiff.mp hpSdiff
    apply hpnotB
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    exact Finset.mem_biUnion.mpr ⟨(G1, G2),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1r, h2r⟩, hne⟩,
      Finset.mem_filter.mpr ⟨hpS, hpG1, hpG2⟩⟩
  have hS_comp_smooth : ∀ G ∈ reps_abs, ∀ p ∈ S_comp G,
      eval (fun i => p i) G = 0 ∧
      (eval (fun i => p i) (pderiv 0 G) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 G) ≠ 0) := by
    intro G hG p hp
    have hGr : G ∈ reps := (Finset.mem_filter.mp hG).1
    obtain ⟨hpSdiff, hpG⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, hpnotB⟩ := Finset.mem_sdiff.mp hpSdiff
    refine ⟨hpG, ?_⟩
    by_contra hboth
    push Not at hboth
    apply hpnotB
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_biUnion.mpr ⟨G, hGr, Finset.mem_filter.mpr ⟨hpS, hpG, hboth.1, hboth.2⟩⟩
  have hpt_on_abs : ∀ p ∈ S \ B_exc, ∃ G ∈ reps_abs, p ∈ S_comp G := by
    intro p hp
    obtain ⟨hpS, hpnotB⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨G0, hG0ms, hG0p⟩ := exists_factor_eval_eq_zero hF0 (hSvan p hpS)
    have hG0fs : G0 ∈ fs := Multiset.mem_toFinset.mpr hG0ms
    have hG0irr : Irreducible G0 := UniqueFactorizationMonoid.irreducible_of_factor G0 hG0ms
    have hG0deg1 : 1 ≤ G0.totalDegree := totalDegree_pos_of_irreducible hG0irr
    have hG0ne1 : G0.totalDegree ≠ 1 := by
      intro h1
      apply hpnotB
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      exact Finset.mem_biUnion.mpr ⟨G0, Finset.mem_filter.mpr ⟨hG0fs, h1⟩,
        Finset.mem_filter.mpr ⟨hpS, hG0p⟩⟩
    have hG0nl : G0 ∈ fs_nl := Finset.mem_filter.mpr ⟨hG0fs, by omega⟩
    obtain ⟨G, hGreps, hass⟩ := hreps_cov G0 hG0nl
    have hGp : eval (fun i => p i) G = 0 := eval_eq_zero_of_associated hass hG0p
    have hGabs : Irreducible (G.map (algebraMap ℝ ℂ)) := by
      by_contra hnotc
      apply hpnotB
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGreps, hnotc⟩,
        Finset.mem_filter.mpr ⟨hpS, hGp⟩⟩
    exact ⟨G, Finset.mem_filter.mpr ⟨hGreps, hGabs⟩, Finset.mem_filter.mpr ⟨hp, hGp⟩⟩
  -- Cover A_good by valid triples of absolutely irreducible components
  let GoodTriples :=
    (reps_abs ×ˢ (reps_abs ×ˢ reps_abs)).filter
      (fun t => ¬ (Associated t.1 t.2.1 ∧ Associated t.1 t.2.2 ∧ t.1.totalDegree = 3))
  let A_triple : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ →
      Finset (AffineSubspace ℝ ℝ²) :=
    fun t => A_good.filter (fun L =>
      ∃ p ∈ S_comp t.1, ∃ q ∈ S_comp t.2.1, ∃ r ∈ S_comp t.2.2,
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ L = line[ℝ, p, q] ∧ r ∈ L)
  have hA_good_cover : A_good ⊆ GoodTriples.biUnion A_triple := by
    intro L hL
    obtain ⟨hLA, hLnoB⟩ := Finset.mem_filter.mp hL
    obtain ⟨hL4, hoff, _⟩ := hA L hLA
    let U := S.filter (fun p => p ∈ L)
    have hU4 : U.card = 4 := OMA.R_Erdos101_erdos_101_R1.four_points hL4
    have hU_clean : ∀ p ∈ U, p ∈ S \ B_exc := by
      intro p hp
      obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpS, fun hpB => hLnoB ⟨p, hpB, hpL⟩⟩
    by_cases hall : ∃ G ∈ reps_abs, ∀ p ∈ U, eval (fun i => p i) G = 0
    · obtain ⟨G, hGabs, hGvan⟩ := hall
      have hGr : G ∈ reps := (Finset.mem_filter.mp hGabs).1
      obtain ⟨_, _, _, hGdvd⟩ := hreps_prop G hGr
      have hGdeg4 : 4 ≤ G.totalDegree :=
        four_points_on_factor_deg_ge_four h_root hL4 hoff hGdvd
          (fun p hpS hpL => hGvan p (Finset.mem_filter.mpr ⟨hpS, hpL⟩))
      obtain ⟨p, hpU, q, hqU, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
      obtain ⟨r, hrU, hrp, hrq⟩ := exists_third_mem (by omega : 3 ≤ U.card) p q
      have hpL : p ∈ L := (Finset.mem_filter.mp hpU).2
      have hqL : q ∈ L := (Finset.mem_filter.mp hqU).2
      have hrL : r ∈ L := (Finset.mem_filter.mp hrU).2
      have hLeq : L = line[ℝ, p, q] :=
        (OMA.R_Erdos101_erdos_101_R1.line_through hL4 hpL hqL hpq).symm
      refine Finset.mem_biUnion.mpr ⟨(G, G, G), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hGabs, Finset.mem_product.mpr ⟨hGabs, hGabs⟩⟩, ?_⟩
        intro hc
        have h3 : G.totalDegree = 3 := hc.2.2
        omega
      · refine Finset.mem_filter.mpr ⟨hL,
          p, Finset.mem_filter.mpr ⟨hU_clean p hpU, hGvan p hpU⟩,
          q, Finset.mem_filter.mpr ⟨hU_clean q hqU, hGvan q hqU⟩,
          r, Finset.mem_filter.mpr ⟨hU_clean r hrU, hGvan r hrU⟩,
          hpq, hrp.symm, hrq.symm, hLeq, hrL⟩
    · push Not at hall
      obtain ⟨p, hpU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      obtain ⟨G0, hG0abs, hpS0⟩ := hpt_on_abs p (hU_clean p hpU)
      obtain ⟨q, hqU, hqG0⟩ := hall G0 hG0abs
      have hpq : p ≠ q := fun heq => hqG0 (heq ▸ (Finset.mem_filter.mp hpS0).2)
      obtain ⟨G1, hG1abs, hqS1⟩ := hpt_on_abs q (hU_clean q hqU)
      have hna01 : ¬ Associated G0 G1 := by
        intro hass
        exact hqG0 (eval_eq_zero_of_associated hass.symm (Finset.mem_filter.mp hqS1).2)
      obtain ⟨r, hrU, hrp, hrq⟩ := exists_third_mem (by omega : 3 ≤ U.card) p q
      obtain ⟨G2, hG2abs, hrS2⟩ := hpt_on_abs r (hU_clean r hrU)
      have hpL : p ∈ L := (Finset.mem_filter.mp hpU).2
      have hqL : q ∈ L := (Finset.mem_filter.mp hqU).2
      have hrL : r ∈ L := (Finset.mem_filter.mp hrU).2
      have hLeq : L = line[ℝ, p, q] :=
        (OMA.R_Erdos101_erdos_101_R1.line_through hL4 hpL hqL hpq).symm
      refine Finset.mem_biUnion.mpr ⟨(G0, G1, G2), ?_, ?_⟩
      · refine Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hG0abs, Finset.mem_product.mpr ⟨hG1abs, hG2abs⟩⟩, ?_⟩
        intro hc
        exact hna01 hc.1
      · exact Finset.mem_filter.mpr ⟨hL, p, hpS0, q, hqS1, r, hrS2,
          hpq, hrp.symm, hrq.symm, hLeq, hrL⟩
  -- Apply H4 to each triple in GoodTriples
  have htriple_bound : ∀ t ∈ GoodTriples, ((A_triple t).card : ℝ) ≤ ε' * (n : ℝ) ^ 2 := by
    intro t ht
    obtain ⟨ht_prod, hnotcub⟩ := Finset.mem_filter.mp ht
    obtain ⟨h0abs, ht2⟩ := Finset.mem_product.mp ht_prod
    obtain ⟨h1abs, h2abs⟩ := Finset.mem_product.mp ht2
    obtain ⟨h0r, h0c⟩ := Finset.mem_filter.mp h0abs
    obtain ⟨h1r, h1c⟩ := Finset.mem_filter.mp h1abs
    obtain ⟨h2r, h2c⟩ := Finset.mem_filter.mp h2abs
    obtain ⟨_, h0lo, h0hi, _⟩ := hreps_prop t.1 h0r
    obtain ⟨_, h1lo, h1hi, _⟩ := hreps_prop t.2.1 h1r
    obtain ⟨_, h2lo, h2hi, _⟩ := hreps_prop t.2.2 h2r
    refine hN0 n hn0 t.1 t.2.1 t.2.2 h0c h1c h2c h0lo h0hi h1lo h1hi h2lo h2hi hnotcub
      (S_comp t.1) (S_comp t.2.1) (S_comp t.2.2)
      ((Finset.card_le_card (hS_comp_sub t.1)).trans hSn)
      ((Finset.card_le_card (hS_comp_sub t.2.1)).trans hSn)
      ((Finset.card_le_card (hS_comp_sub t.2.2)).trans hSn)
      (hS_comp_disj t.1 h0abs t.2.1 h1abs)
      (hS_comp_disj t.1 h0abs t.2.2 h2abs)
      (hS_comp_disj t.2.1 h1abs t.2.2 h2abs)
      (hS_comp_smooth t.1 h0abs)
      (hS_comp_smooth t.2.1 h1abs)
      (hS_comp_smooth t.2.2 h2abs)
      (A_triple t) ?_
    intro L hL
    obtain ⟨hLgood, htri⟩ := Finset.mem_filter.mp hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hLgood).1
    refine ⟨htri, ?_⟩
    intro p hp q hq hpL hqL hpq
    have hsubU : S_comp t.1 ∪ S_comp t.2.1 ∪ S_comp t.2.2 ⊆ S :=
      Finset.union_subset (Finset.union_subset (hS_comp_sub t.1) (hS_comp_sub t.2.1)) (hS_comp_sub t.2.2)
    exact (hA L hLA).2.2 p (hsubU hp) q (hsubU hq) hpL hqL hpq
  have hGoodTriples_card : GoodTriples.card ≤ D ^ 3 := by
    calc GoodTriples.card
        ≤ (reps_abs ×ˢ (reps_abs ×ˢ reps_abs)).card := Finset.card_filter_le _ _
      _ = reps_abs.card ^ 3 := by simp only [Finset.card_product]; ring
      _ ≤ D ^ 3 := Nat.pow_le_pow_left hreps_abs_card 3
  have hA_good_R : (A_good.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    have hnat : A_good.card ≤ ∑ t ∈ GoodTriples, (A_triple t).card :=
      (Finset.card_le_card hA_good_cover).trans Finset.card_biUnion_le
    have hsumR : (A_good.card : ℝ) ≤ ∑ t ∈ GoodTriples, ((A_triple t).card : ℝ) := by
      exact_mod_cast hnat
    have hsum_le : ∑ t ∈ GoodTriples, ((A_triple t).card : ℝ) ≤
        (GoodTriples.card : ℝ) * (ε' * (n : ℝ) ^ 2) := by
      calc ∑ t ∈ GoodTriples, ((A_triple t).card : ℝ)
          ≤ ∑ _t ∈ GoodTriples, (ε' * (n : ℝ) ^ 2) := Finset.sum_le_sum htriple_bound
        _ = (GoodTriples.card : ℝ) * (ε' * (n : ℝ) ^ 2) := by simp
    have hGT_R : (GoodTriples.card : ℝ) ≤ (D : ℝ) ^ 3 := by exact_mod_cast hGoodTriples_card
    have hmul_eq : (D : ℝ) ^ 3 * (ε' * (n : ℝ) ^ 2) = (ε / 2) * (n : ℝ) ^ 2 := by
      dsimp only [ε']
      field_simp
    calc (A_good.card : ℝ)
        ≤ (GoodTriples.card : ℝ) * (ε' * (n : ℝ) ^ 2) := hsumR.trans hsum_le
      _ ≤ (D : ℝ) ^ 3 * (ε' * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hGT_R (by positivity)
      _ = (ε / 2) * (n : ℝ) ^ 2 := hmul_eq
  have hsplitR : (A_exc.card : ℝ) + (A_good.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast hA_split
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1
