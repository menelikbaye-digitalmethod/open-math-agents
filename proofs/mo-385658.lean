import OMAStatements.S_mo_385658
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MvPolynomial

namespace OMA.S_mo_385658_proof

/-- Tuple constructor for `Fin 3 →₀ ℕ`. -/
private noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private lemma exp3_apply_0 (a b c : ℕ) : exp3 a b c 0 = a := by
  simp [exp3, Finsupp.single_apply]

private lemma exp3_apply_1 (a b c : ℕ) : exp3 a b c 1 = b := by
  simp [exp3, Finsupp.single_apply]

private lemma exp3_apply_2 (a b c : ℕ) : exp3 a b c 2 = c := by
  simp [exp3, Finsupp.single_apply]

private lemma fin3_finsupp_eq_exp3 (m : Fin 3 →₀ ℕ) : m = exp3 (m 0) (m 1) (m 2) := by
  ext i
  fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2]

private lemma fin3_sum_deg (m : Fin 3 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 + m 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]

private lemma fin3_degree (m : Fin 3 →₀ ℕ) : m.degree = m 0 + m 1 + m 2 := by
  change (m.sum fun _ e => e) = m 0 + m 1 + m 2
  exact fin3_sum_deg m

private lemma fin3_weight_one (m : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) m = m 0 + m 1 + m 2 := by
  simp [Finsupp.weight_apply, fin3_sum_deg]

private lemma mv_support_nonempty {P : MvPolynomial (Fin 3) ℝ} (hP : P ≠ 0) :
    P.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hP
  ext m
  rw [coeff_zero]
  by_contra hne
  have hm : m ∈ P.support := mem_support_iff.mpr hne
  rw [h] at hm
  exact Finset.notMem_empty m hm

/-- If a sum of squares of real polynomials is zero, every summand is zero. -/
private lemma sum_sq_eq_zero_imp {r : ℕ} (g : Fin r → MvPolynomial (Fin 3) ℝ)
    (h : ∑ l : Fin r, (g l) ^ 2 = 0) : ∀ l : Fin r, g l = 0 := by
  intro l
  have heval : ∀ x : Fin 3 → ℝ, eval x (g l) = 0 := by
    intro x
    have h0 : eval x (∑ j : Fin r, (g j) ^ 2) = 0 := by rw [h, map_zero]
    rw [map_sum] at h0
    have hle : (eval x (g l)) ^ 2 ≤ ∑ j : Fin r, eval x ((g j) ^ 2) := by
      have := Finset.single_le_sum (f := fun j => eval x ((g j) ^ 2))
        (fun j _ => by simp [sq_nonneg]) (Finset.mem_univ l)
      simpa using this
    have hsq : (eval x (g l)) ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  exact MvPolynomial.funext (fun x => by simp [heval x])

/-- Over `ℝ`, a nonzero multivariate polynomial has a point where it evaluates to nonzero. -/
private lemma exists_eval_ne_zero {q : MvPolynomial (Fin 3) ℝ} (hq : q ≠ 0) :
    ∃ x : Fin 3 → ℝ, eval x q ≠ 0 := by
  by_contra h
  push Not at h
  exact hq (MvPolynomial.funext (fun x => by simp [h x]))

/-- The top homogeneous component of a nonzero polynomial is nonzero. -/
private lemma homogeneousComponent_totalDegree_ne_zero {p : MvPolynomial (Fin 3) ℝ} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  have hne : p.support.Nonempty := mv_support_nonempty hp
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup p.support hne (fun s => s.sum fun _ e => e)
  intro hzero
  have h1 : coeff m (homogeneousComponent p.totalDegree p) = 0 := by rw [hzero, coeff_zero]
  rw [coeff_homogeneousComponent] at h1
  have hdeg' : m.degree = p.totalDegree := by
    rw [fin3_degree, ← fin3_sum_deg, MvPolynomial.totalDegree, hdeg]
  rw [if_pos hdeg'] at h1
  exact (mem_support_iff.mp hm) h1

/-- Homogeneous component of a product when factors vanish below degrees `k₁, k₂`. -/
private lemma homogeneousComponent_mul_of_lt_zero (A B : MvPolynomial (Fin 3) ℝ) (k₁ k₂ : ℕ)
    (hA : ∀ i < k₁, homogeneousComponent i A = 0)
    (hB : ∀ j < k₂, homogeneousComponent j B = 0) :
    homogeneousComponent (k₁ + k₂) (A * B) =
      homogeneousComponent k₁ A * homogeneousComponent k₂ B := by
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases hm : m.degree = k₁ + k₂
  · rw [if_pos hm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hsum : x.1.degree + x.2.degree = k₁ + k₂ := by
      rw [← hm, ← hx, map_add]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = k₁
    · have h2 : x.2.degree = k₂ := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1, zero_mul]
      by_cases hlt : x.1.degree < k₁
      · have hc : coeff x.1 (homogeneousComponent x.1.degree A) = 0 := by
          rw [hA _ hlt, coeff_zero]
        rw [coeff_homogeneousComponent, if_pos rfl] at hc
        rw [hc, zero_mul]
      · have hlt2 : x.2.degree < k₂ := by omega
        have hc : coeff x.2 (homogeneousComponent x.2.degree B) = 0 := by
          rw [hB _ hlt2, coeff_zero]
        rw [coeff_homogeneousComponent, if_pos rfl] at hc
        rw [hc, mul_zero]
  · rw [if_neg hm]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = k₁
    · by_cases h2 : x.2.degree = k₂
      · exfalso; apply hm
        rw [← hx, map_add, h1, h2]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- Homogeneous component of a product vanishes below `k₁ + k₂` when factors vanish below `k₁, k₂`. -/
private lemma homogeneousComponent_mul_eq_zero_of_lt (A B : MvPolynomial (Fin 3) ℝ) (k₁ k₂ n : ℕ)
    (hn : n < k₁ + k₂)
    (hA : ∀ i < k₁, homogeneousComponent i A = 0)
    (hB : ∀ j < k₂, homogeneousComponent j B = 0) :
    homogeneousComponent n (A * B) = 0 := by
  ext m
  rw [coeff_zero, coeff_homogeneousComponent]
  split_ifs with hm
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hsum : x.1.degree + x.2.degree = n := by
      rw [← hm, ← hx, map_add]
    by_cases hlt1 : x.1.degree < k₁
    · have hc : coeff x.1 (homogeneousComponent x.1.degree A) = 0 := by
        rw [hA _ hlt1, coeff_zero]
      rw [coeff_homogeneousComponent, if_pos rfl] at hc
      rw [hc, zero_mul]
    · have hlt2 : x.2.degree < k₂ := by omega
      have hc : coeff x.2 (homogeneousComponent x.2.degree B) = 0 := by
        rw [hB _ hlt2, coeff_zero]
      rw [coeff_homogeneousComponent, if_pos rfl] at hc
      rw [hc, mul_zero]
  · rfl

/-- Homogeneous component of a product at the top degree equals product of top components. -/
private lemma homogeneousComponent_mul_top (A B : MvPolynomial (Fin 3) ℝ) (d₁ d₂ : ℕ)
    (hA : A.totalDegree ≤ d₁) (hB : B.totalDegree ≤ d₂) :
    homogeneousComponent (d₁ + d₂) (A * B) =
      homogeneousComponent d₁ A * homogeneousComponent d₂ B := by
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases hm : m.degree = d₁ + d₂
  · rw [if_pos hm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hsum : x.1.degree + x.2.degree = d₁ + d₂ := by
      rw [← hm, ← hx, map_add]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = d₁
    · have h2 : x.2.degree = d₂ := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1, zero_mul]
      by_cases hgt : d₁ < x.1.degree
      · have hzero : coeff x.1 A = 0 := by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hne)
          rw [fin3_sum_deg] at hle
          rw [fin3_degree] at hgt
          omega
        rw [hzero, zero_mul]
      · have hgt2 : d₂ < x.2.degree := by omega
        have hzero : coeff x.2 B = 0 := by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hne)
          rw [fin3_sum_deg] at hle
          rw [fin3_degree] at hgt2
          omega
        rw [hzero, mul_zero]
  · rw [if_neg hm]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = d₁
    · by_cases h2 : x.2.degree = d₂
      · exfalso; apply hm
        rw [← hx, map_add, h1, h2]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The homogenization-at-x=1 operator sending `x^a y^b w^e` to `z^(N-a-b-e) y^b w^e`. -/
private noncomputable def homSetX1 (N : ℕ) (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ m ∈ P.support, monomial (exp3 (N - (m 0 + m 1 + m 2)) (m 1) (m 2)) (coeff m P)

private lemma homSetX1_eq_sum_of_subset (N : ℕ) (P : MvPolynomial (Fin 3) ℝ)
    {s : Finset (Fin 3 →₀ ℕ)} (hs : P.support ⊆ s) :
    homSetX1 N P = ∑ m ∈ s, monomial (exp3 (N - (m 0 + m 1 + m 2)) (m 1) (m 2)) (coeff m P) := by
  unfold homSetX1
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, map_zero]

private lemma homSetX1_zero (N : ℕ) : homSetX1 N 0 = 0 := by
  simp [homSetX1]

private lemma homSetX1_monomial (N : ℕ) (m : Fin 3 →₀ ℕ) (c : ℝ) :
    homSetX1 N (monomial m c) = monomial (exp3 (N - (m 0 + m 1 + m 2)) (m 1) (m 2)) c := by
  have hsub : (monomial m c).support ⊆ {m} := by
    intro d hd
    rw [mem_support_iff, coeff_monomial] at hd
    split_ifs at hd with h
    · exact Finset.mem_singleton.mpr h.symm
    · exact absurd rfl hd
  rw [homSetX1_eq_sum_of_subset N (monomial m c) hsub, Finset.sum_singleton, coeff_monomial,
    if_pos rfl]

private lemma homSetX1_add (N : ℕ) (A B : MvPolynomial (Fin 3) ℝ) :
    homSetX1 N (A + B) = homSetX1 N A + homSetX1 N B := by
  classical
  let s := A.support ∪ B.support
  have hAB : (A + B).support ⊆ s := by
    intro m hm
    rw [Finset.mem_union, mem_support_iff, mem_support_iff]
    rw [mem_support_iff, coeff_add] at hm
    by_contra h
    push Not at h
    exact hm (by rw [h.1, h.2, add_zero])
  rw [homSetX1_eq_sum_of_subset N (A + B) hAB,
    homSetX1_eq_sum_of_subset N A Finset.subset_union_left,
    homSetX1_eq_sum_of_subset N B Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_add, map_add]

private lemma homSetX1_sum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → MvPolynomial (Fin 3) ℝ) :
    homSetX1 N (∑ i ∈ s, f i) = ∑ i ∈ s, homSetX1 N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homSetX1_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, homSetX1_add, ih, Finset.sum_insert ha]

private lemma homSetX1_mul (N₁ N₂ : ℕ) (A B : MvPolynomial (Fin 3) ℝ)
    (hA : A.totalDegree ≤ N₁) (hB : B.totalDegree ≤ N₂) :
    homSetX1 (N₁ + N₂) (A * B) = homSetX1 N₁ A * homSetX1 N₂ B := by
  have hA' : ∀ m ∈ A.support, m 0 + m 1 + m 2 ≤ N₁ := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rw [fin3_sum_deg] at this; omega
  have hB' : ∀ m ∈ B.support, m 0 + m 1 + m 2 ≤ N₂ := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rw [fin3_sum_deg] at this; omega
  conv_lhs => rw [A.as_sum, B.as_sum, Finset.sum_mul]
  rw [homSetX1_sum]
  conv_rhs => rw [A.as_sum, B.as_sum, homSetX1_sum, homSetX1_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, homSetX1_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
  rw [monomial_mul, homSetX1_monomial, homSetX1_monomial, homSetX1_monomial, monomial_mul]
  have d1 := hA' m₁ hm₁
  have d2 := hB' m₂ hm₂
  have hexp : exp3 (N₁ + N₂ - ((m₁ + m₂) 0 + (m₁ + m₂) 1 + (m₁ + m₂) 2)) ((m₁ + m₂) 1) ((m₁ + m₂) 2) =
      exp3 (N₁ - (m₁ 0 + m₁ 1 + m₁ 2)) (m₁ 1) (m₁ 2) +
      exp3 (N₂ - (m₂ 0 + m₂ 1 + m₂ 2)) (m₂ 1) (m₂ 2) := by
    ext i
    fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2, Finsupp.add_apply] <;> omega
  rw [hexp]

private lemma homSetX1_pow (N k : ℕ) (A : MvPolynomial (Fin 3) ℝ) (hA : A.totalDegree ≤ N) :
    homSetX1 (k * N) (A ^ k) = (homSetX1 N A) ^ k := by
  induction k with
  | zero =>
    simp only [zero_mul, pow_zero]
    rw [show (1 : MvPolynomial (Fin 3) ℝ) = monomial 0 1 from by rw [← C_1, C_apply],
      homSetX1_monomial]
    simp [exp3]
  | succ k ih =>
    rw [pow_succ, pow_succ, show (k + 1) * N = k * N + N by ring]
    have hpow : (A ^ k).totalDegree ≤ k * N := by
      calc (A ^ k).totalDegree ≤ k * A.totalDegree := totalDegree_pow A k
        _ ≤ k * N := Nat.mul_le_mul_left k hA
    rw [homSetX1_mul (k * N) N (A ^ k) A hpow hA, ih]

/-- Constant term of `homSetX1 d q` equals the coefficient of `X 0 ^ d` in `q`. -/
private lemma coeff_zero_homSetX1 (d : ℕ) (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ d) :
    coeff 0 (homSetX1 d q) = coeff (Finsupp.single 0 d) q := by
  unfold homSetX1
  rw [coeff_sum]
  have hterm : ∀ m ∈ q.support,
      coeff 0 (monomial (exp3 (d - (m 0 + m 1 + m 2)) (m 1) (m 2)) (coeff m q)) =
      if m = Finsupp.single 0 d then coeff m q else 0 := by
    intro m hm
    rw [coeff_monomial]
    have hd : m 0 + m 1 + m 2 ≤ d := by
      have := MvPolynomial.le_totalDegree hm
      rw [fin3_sum_deg] at this; omega
    have hiff : exp3 (d - (m 0 + m 1 + m 2)) (m 1) (m 2) = 0 ↔ m = Finsupp.single 0 d := by
      constructor
      · intro h
        have h0 : d - (m 0 + m 1 + m 2) = 0 := by
          have := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) h
          simpa [exp3_apply_0] using this
        have h1 : m 1 = 0 := by
          have := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h
          simpa [exp3_apply_1] using this
        have h2 : m 2 = 0 := by
          have := congr_arg (fun f : Fin 3 →₀ ℕ => f 2) h
          simpa [exp3_apply_2] using this
        ext i
        fin_cases i <;> simp [Finsupp.single_apply] <;> omega
      · intro h
        subst h
        ext i
        fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2, Finsupp.single_apply]
    simp only [hiff]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · push Not at h; exact h.symm

/-- The dehomogenized counterexample polynomial `f₀ = x²(y⁴w² + y²w⁴ + 1 - 3y²w²) + 1`. -/
private noncomputable def f0 : MvPolynomial (Fin 3) ℝ :=
  (X 0) ^ 2 * ((X 1) ^ 4 * (X 2) ^ 2 + (X 1) ^ 2 * (X 2) ^ 4 + 1 - 3 * (X 1) ^ 2 * (X 2) ^ 2) + 1

/-- The homogeneous Motzkin polynomial `M(z, y, w) = y⁴w² + y²w⁴ + z⁶ - 3 z²y²w²`. -/
private noncomputable def motzkin : MvPolynomial (Fin 3) ℝ :=
  (X 1) ^ 4 * (X 2) ^ 2 + (X 1) ^ 2 * (X 2) ^ 4 + (X 0) ^ 6 - 3 * (X 0) ^ 2 * (X 1) ^ 2 * (X 2) ^ 2

private lemma eval_f0_pos (x : Fin 3 → ℝ) : 0 < eval x f0 := by
  simp only [f0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, eval_X]
  have hM : 0 ≤ x 1 ^ 4 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 4 + 1 - 3 * x 1 ^ 2 * x 2 ^ 2 := by
    have h1 : 0 ≤ (|x 1| - |x 2|) ^ 2 * (x 1 ^ 2 * x 2 ^ 2) := by positivity
    have h2 : 0 ≤ (|x 1 * x 2| - 1) ^ 2 * (2 * |x 1 * x 2| + 1) := by positivity
    have hid : x 1 ^ 4 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 4 + 1 - 3 * x 1 ^ 2 * x 2 ^ 2 =
        (|x 1| - |x 2|) ^ 2 * (x 1 ^ 2 * x 2 ^ 2) +
        (|x 1 * x 2| - 1) ^ 2 * (2 * |x 1 * x 2| + 1) := by
      have ha1 : x 1 ^ 2 = |x 1| ^ 2 := (sq_abs (x 1)).symm
      have ha2 : x 2 ^ 2 = |x 2| ^ 2 := (sq_abs (x 2)).symm
      have ha14 : x 1 ^ 4 = |x 1| ^ 4 := by rw [show x 1 ^ 4 = (x 1 ^ 2) ^ 2 by ring, ha1]; ring
      have ha24 : x 2 ^ 4 = |x 2| ^ 4 := by rw [show x 2 ^ 4 = (x 2 ^ 2) ^ 2 by ring, ha2]; ring
      have ha12 : |x 1 * x 2| = |x 1| * |x 2| := abs_mul (x 1) (x 2)
      rw [ha14, ha24, ha1, ha2, ha12]
      ring
    linarith
  nlinarith [sq_nonneg (x 0)]

private lemma f0_expand :
    f0 = monomial (exp3 2 4 2) 1 + monomial (exp3 2 2 4) 1 + monomial (exp3 2 0 0) 1 +
      monomial (exp3 2 2 2) (-3) + monomial (exp3 0 0 0) 1 := by
  have hX0 : (X 0 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hX1 : (X 1 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 1 1) 1 := rfl
  have hX2 : (X 2 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 2 1) 1 := rfl
  have hmon : ∀ a b c (r : ℝ), monomial (exp3 a b c) r =
      C r * (X 0) ^ a * (X 1) ^ b * (X 2) ^ c := by
    intro a b c r
    rw [hX0, hX1, hX2, monomial_pow, monomial_pow, monomial_pow,
      C_mul_monomial, monomial_mul, monomial_mul]
    simp only [one_pow, mul_one]
    have hexp : exp3 a b c = a • Finsupp.single 0 1 + b • Finsupp.single 1 1 + c • Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2]
    rw [hexp]
  simp only [hmon, f0, map_one, map_neg, map_ofNat]
  ring

private lemma motzkin_expand :
    motzkin = monomial (exp3 0 4 2) 1 + monomial (exp3 0 2 4) 1 + monomial (exp3 6 0 0) 1 +
      monomial (exp3 2 2 2) (-3) := by
  have hX0 : (X 0 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hX1 : (X 1 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 1 1) 1 := rfl
  have hX2 : (X 2 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 2 1) 1 := rfl
  have hmon : ∀ a b c (r : ℝ), monomial (exp3 a b c) r =
      C r * (X 0) ^ a * (X 1) ^ b * (X 2) ^ c := by
    intro a b c r
    rw [hX0, hX1, hX2, monomial_pow, monomial_pow, monomial_pow,
      C_mul_monomial, monomial_mul, monomial_mul]
    simp only [one_pow, mul_one]
    have hexp : exp3 a b c = a • Finsupp.single 0 1 + b • Finsupp.single 1 1 + c • Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2]
    rw [hexp]
  simp only [hmon, motzkin, map_one, map_neg, map_ofNat]
  ring

private lemma f0_totalDegree : f0.totalDegree = 8 := by
  apply le_antisymm
  · rw [f0_expand]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
          · refine le_trans (totalDegree_monomial_le _ _) ?_
            simp [Finsupp.sum_fintype, Fin.sum_univ_three, exp3_apply_0, exp3_apply_1, exp3_apply_2]
          · refine le_trans (totalDegree_monomial_le _ _) ?_
            simp [Finsupp.sum_fintype, Fin.sum_univ_three, exp3_apply_0, exp3_apply_1, exp3_apply_2]
        · refine le_trans (totalDegree_monomial_le _ _) ?_
          simp [Finsupp.sum_fintype, Fin.sum_univ_three, exp3_apply_0, exp3_apply_1, exp3_apply_2]
      · refine le_trans (totalDegree_monomial_le _ _) ?_
        simp [Finsupp.sum_fintype, Fin.sum_univ_three, exp3_apply_0, exp3_apply_1, exp3_apply_2]
    · refine le_trans (totalDegree_monomial_le _ _) ?_
      simp [Finsupp.sum_fintype, Fin.sum_univ_three, exp3_apply_0, exp3_apply_1, exp3_apply_2]
  · have hmem : exp3 2 4 2 ∈ f0.support := by
      rw [mem_support_iff, f0_expand]
      simp only [coeff_add, coeff_monomial]
      have hne1 : exp3 2 2 4 ≠ exp3 2 4 2 := fun h => by
        have := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h
        simp [exp3_apply_1] at this
      have hne2 : exp3 2 0 0 ≠ exp3 2 4 2 := fun h => by
        have := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h
        simp [exp3_apply_1] at this
      have hne3 : exp3 2 2 2 ≠ exp3 2 4 2 := fun h => by
        have := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h
        simp [exp3_apply_1] at this
      have hne4 : exp3 0 0 0 ≠ exp3 2 4 2 := fun h => by
        have := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h
        simp [exp3_apply_1] at this
      simp [hne1, hne2, hne3, hne4]
    have hle := MvPolynomial.le_totalDegree hmem
    rw [fin3_sum_deg, exp3_apply_0, exp3_apply_1, exp3_apply_2] at hle
    exact hle

private lemma homSetX1_f0 : homSetX1 8 f0 = motzkin + (X 0) ^ 8 := by
  rw [f0_expand, motzkin_expand]
  simp only [homSetX1_add, homSetX1_monomial, exp3_apply_0, exp3_apply_1, exp3_apply_2]
  have hX08 : (X 0 : MvPolynomial (Fin 3) ℝ) ^ 8 = monomial (exp3 8 0 0) 1 := by
    have hX0 : (X 0 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
    rw [hX0, monomial_pow, one_pow]
    have hexp : 8 • Finsupp.single (0 : Fin 3) 1 = exp3 8 0 0 := by
      ext i; fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2]
    rw [hexp]
  rw [hX08]

private lemma motzkin_homogeneous : motzkin.IsHomogeneous 6 := by
  rw [motzkin_expand]
  refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) ?_ <;>
  · apply isHomogeneous_monomial
    rw [fin3_degree, exp3_apply_0, exp3_apply_1, exp3_apply_2]

private lemma motzkin_add_X08_lt_six (j : ℕ) (hj : j < 6) :
    homogeneousComponent j (motzkin + (X 0) ^ 8) = 0 := by
  rw [map_add, homogeneousComponent_of_mem motzkin_homogeneous, if_neg (by omega), zero_add]
  have h8 : ((X 0 : MvPolynomial (Fin 3) ℝ) ^ 8).IsHomogeneous 8 := by
    simpa using (isHomogeneous_X ℝ (0 : Fin 3)).pow 8
  rw [homogeneousComponent_of_mem h8, if_neg (by omega)]

private lemma motzkin_add_X08_deg_six :
    homogeneousComponent 6 (motzkin + (X 0) ^ 8) = motzkin := by
  rw [map_add, homogeneousComponent_eq_self motzkin_homogeneous]
  have h8 : ((X 0 : MvPolynomial (Fin 3) ℝ) ^ 8).IsHomogeneous 8 := by
    simpa using (isHomogeneous_X ℝ (0 : Fin 3)).pow 8
  rw [homogeneousComponent_of_mem h8, if_neg (by omega), add_zero]

/-- Helper to evaluate `coeff (exp3 a b c) motzkin`. -/
private lemma coeff_motzkin (a b c : ℕ) :
    coeff (exp3 a b c) motzkin =
      (if exp3 0 4 2 = exp3 a b c then (1 : ℝ) else 0) +
      (if exp3 0 2 4 = exp3 a b c then 1 else 0) +
      (if exp3 6 0 0 = exp3 a b c then 1 else 0) +
      (if exp3 2 2 2 = exp3 a b c then (-3 : ℝ) else 0) := by
  rw [motzkin_expand]
  simp only [coeff_add, coeff_monomial]

private lemma exp3_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    exp3 a₁ b₁ c₁ = exp3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [exp3_apply_0] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) h
    · simpa [exp3_apply_1] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h
    · simpa [exp3_apply_2] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- The homogeneous Motzkin polynomial scaled by a positive constant is not a sum of squares
of homogeneous degree-3 polynomials. -/
private lemma motzkin_not_sos {r : ℕ} {c : ℝ} (hc : 0 < c)
    (H : Fin r → MvPolynomial (Fin 3) ℝ)
    (hHdeg : ∀ l : Fin r, (H l).IsHomogeneous 3)
    (heq : C c * motzkin = ∑ l : Fin r, (H l) ^ 2) : False := by
  -- Helper: if `m` has degree ≠ 3 then `coeff m (H l) = 0`.
  have hdeg0 : ∀ (l : Fin r) (m : Fin 3 →₀ ℕ), m 0 + m 1 + m 2 ≠ 3 → coeff m (H l) = 0 := by
    intro l m hm
    by_contra hne
    have := hHdeg l hne
    rw [fin3_weight_one] at this
    exact hm this
  -- Helper: extract coefficient of `exp3 a b e` from `heq`.
  have hcoeff : ∀ a b e : ℕ,
      c * coeff (exp3 a b e) motzkin =
      ∑ l : Fin r, ∑ x ∈ Finset.antidiagonal (exp3 a b e), coeff x.1 (H l) * coeff x.2 (H l) := by
    intro a b e
    have := congr_arg (coeff (exp3 a b e)) heq
    rw [coeff_C_mul, coeff_sum] at this
    simpa only [sq, coeff_mul] using this
  -- Helper: if for every `l` and every antidiagonal pair `x` of `exp3 a b e`,
  -- the product equals `0` except when `x = (exp3 u v w, exp3 u v w)`, then
  -- `c * coeff (exp3 a b e) motzkin = ∑ l, (coeff (exp3 u v w) (H l))^2`.
  have hdiag : ∀ (a b e u v w : ℕ),
      (∀ (l : Fin r) (x : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)),
        x ∈ Finset.antidiagonal (exp3 a b e) →
        x ≠ (exp3 u v w, exp3 u v w) → coeff x.1 (H l) * coeff x.2 (H l) = 0) →
      (exp3 u v w, exp3 u v w) ∈ Finset.antidiagonal (exp3 a b e) →
      c * coeff (exp3 a b e) motzkin = ∑ l : Fin r, (coeff (exp3 u v w) (H l)) ^ 2 := by
    intro a b e u v w hvan hmem
    rw [hcoeff a b e]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single (exp3 u v w, exp3 u v w)]
    · ring
    · intro x hx hne; exact hvan l x hx hne
    · intro hnot; exact absurd hmem hnot
  have hpair_mem : ∀ u v w : ℕ,
      (exp3 u v w, exp3 u v w) ∈ Finset.antidiagonal (exp3 (2 * u) (2 * v) (2 * w)) := by
    intro u v w
    rw [Finset.mem_antidiagonal]
    ext i; fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2, Finsupp.add_apply] <;> omega
  have hsum_sq_zero : ∀ u v w : ℕ, (∑ l : Fin r, (coeff (exp3 u v w) (H l)) ^ 2 = 0) →
      ∀ l : Fin r, coeff (exp3 u v w) (H l) = 0 := by
    intro u v w hs l
    have hle : (coeff (exp3 u v w) (H l)) ^ 2 ≤ ∑ j : Fin r, (coeff (exp3 u v w) (H j)) ^ 2 :=
      Finset.single_le_sum (f := fun j => (coeff (exp3 u v w) (H j)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ l)
    exact sq_eq_zero_iff.mp (le_antisymm (hs ▸ hle) (sq_nonneg _))
  -- Step 1: `coeff (exp3 0 3 0) (H l) = 0`.
  have h030 : ∀ l, coeff (exp3 0 3 0) (H l) = 0 := by
    apply hsum_sq_zero
    rw [← hdiag 0 6 0 0 3 0 _ (hpair_mem 0 3 0)]
    · simp [coeff_motzkin, exp3_eq_iff]
    · intro l x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases d1 : x.1 0 + x.1 1 + x.1 2 = 3
      · by_cases d2 : x.2 0 + x.2 1 + x.2 2 = 3
        · exfalso; apply hne
          have h0 : x.1 0 + x.2 0 = 0 := by simpa [exp3_apply_0] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) hx
          have h1 : x.1 1 + x.2 1 = 6 := by simpa [exp3_apply_1] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) hx
          have h2 : x.1 2 + x.2 2 = 0 := by simpa [exp3_apply_2] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) hx
          ext i <;> fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2] <;> omega
        · rw [hdeg0 l x.2 d2, mul_zero]
      · rw [hdeg0 l x.1 d1, zero_mul]
  -- Step 2: `coeff (exp3 0 0 3) (H l) = 0`.
  have h003 : ∀ l, coeff (exp3 0 0 3) (H l) = 0 := by
    apply hsum_sq_zero
    rw [← hdiag 0 0 6 0 0 3 _ (hpair_mem 0 0 3)]
    · simp [coeff_motzkin, exp3_eq_iff]
    · intro l x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases d1 : x.1 0 + x.1 1 + x.1 2 = 3
      · by_cases d2 : x.2 0 + x.2 1 + x.2 2 = 3
        · exfalso; apply hne
          have h0 : x.1 0 + x.2 0 = 0 := by simpa [exp3_apply_0] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) hx
          have h1 : x.1 1 + x.2 1 = 0 := by simpa [exp3_apply_1] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) hx
          have h2 : x.1 2 + x.2 2 = 6 := by simpa [exp3_apply_2] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) hx
          ext i <;> fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2] <;> omega
        · rw [hdeg0 l x.2 d2, mul_zero]
      · rw [hdeg0 l x.1 d1, zero_mul]
  -- Step 3: `coeff (exp3 1 2 0) (H l) = 0`.
  have h120 : ∀ l, coeff (exp3 1 2 0) (H l) = 0 := by
    apply hsum_sq_zero
    rw [← hdiag 2 4 0 1 2 0 _ (hpair_mem 1 2 0)]
    · simp [coeff_motzkin, exp3_eq_iff]
    · intro l x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases d1 : x.1 0 + x.1 1 + x.1 2 = 3
      · by_cases d2 : x.2 0 + x.2 1 + x.2 2 = 3
        · have h0 : x.1 0 + x.2 0 = 2 := by simpa [exp3_apply_0] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) hx
          have h1 : x.1 1 + x.2 1 = 4 := by simpa [exp3_apply_1] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) hx
          have h2 : x.1 2 + x.2 2 = 0 := by simpa [exp3_apply_2] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) hx
          have hcases : x.1 0 = 0 ∨ x.1 0 = 1 ∨ x.1 0 = 2 := by omega
          rcases hcases with ha | ha | ha
          · have hx1 : x.1 = exp3 0 3 0 := by
              rw [fin3_finsupp_eq_exp3 x.1, exp3_eq_iff]; omega
            rw [hx1, h030 l, zero_mul]
          · exfalso; apply hne
            ext i <;> fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2] <;> omega
          · have hx2 : x.2 = exp3 0 3 0 := by
              rw [fin3_finsupp_eq_exp3 x.2, exp3_eq_iff]; omega
            rw [hx2, h030 l, mul_zero]
        · rw [hdeg0 l x.2 d2, mul_zero]
      · rw [hdeg0 l x.1 d1, zero_mul]
  -- Step 4: `coeff (exp3 1 0 2) (H l) = 0`.
  have h102 : ∀ l, coeff (exp3 1 0 2) (H l) = 0 := by
    apply hsum_sq_zero
    rw [← hdiag 2 0 4 1 0 2 _ (hpair_mem 1 0 2)]
    · simp [coeff_motzkin, exp3_eq_iff]
    · intro l x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases d1 : x.1 0 + x.1 1 + x.1 2 = 3
      · by_cases d2 : x.2 0 + x.2 1 + x.2 2 = 3
        · have h0 : x.1 0 + x.2 0 = 2 := by simpa [exp3_apply_0] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) hx
          have h1 : x.1 1 + x.2 1 = 0 := by simpa [exp3_apply_1] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) hx
          have h2 : x.1 2 + x.2 2 = 4 := by simpa [exp3_apply_2] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) hx
          have hcases : x.1 0 = 0 ∨ x.1 0 = 1 ∨ x.1 0 = 2 := by omega
          rcases hcases with ha | ha | ha
          · have hx1 : x.1 = exp3 0 0 3 := by
              rw [fin3_finsupp_eq_exp3 x.1, exp3_eq_iff]; omega
            rw [hx1, h003 l, zero_mul]
          · exfalso; apply hne
            ext i <;> fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2] <;> omega
          · have hx2 : x.2 = exp3 0 0 3 := by
              rw [fin3_finsupp_eq_exp3 x.2, exp3_eq_iff]; omega
            rw [hx2, h003 l, mul_zero]
        · rw [hdeg0 l x.2 d2, mul_zero]
      · rw [hdeg0 l x.1 d1, zero_mul]
  -- Step 5: `coeff (exp3 2 1 0) (H l) = 0`.
  have h210 : ∀ l, coeff (exp3 2 1 0) (H l) = 0 := by
    apply hsum_sq_zero
    rw [← hdiag 4 2 0 2 1 0 _ (hpair_mem 2 1 0)]
    · simp [coeff_motzkin, exp3_eq_iff]
    · intro l x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases d1 : x.1 0 + x.1 1 + x.1 2 = 3
      · by_cases d2 : x.2 0 + x.2 1 + x.2 2 = 3
        · have h0 : x.1 0 + x.2 0 = 4 := by simpa [exp3_apply_0] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) hx
          have h1 : x.1 1 + x.2 1 = 2 := by simpa [exp3_apply_1] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) hx
          have h2 : x.1 2 + x.2 2 = 0 := by simpa [exp3_apply_2] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) hx
          have hcases : x.1 0 = 1 ∨ x.1 0 = 2 ∨ x.1 0 = 3 := by omega
          rcases hcases with ha | ha | ha
          · have hx1 : x.1 = exp3 1 2 0 := by
              rw [fin3_finsupp_eq_exp3 x.1, exp3_eq_iff]; omega
            rw [hx1, h120 l, zero_mul]
          · exfalso; apply hne
            ext i <;> fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2] <;> omega
          · have hx2 : x.2 = exp3 1 2 0 := by
              rw [fin3_finsupp_eq_exp3 x.2, exp3_eq_iff]; omega
            rw [hx2, h120 l, mul_zero]
        · rw [hdeg0 l x.2 d2, mul_zero]
      · rw [hdeg0 l x.1 d1, zero_mul]
  -- Step 6: `coeff (exp3 2 0 1) (H l) = 0`.
  have h201 : ∀ l, coeff (exp3 2 0 1) (H l) = 0 := by
    apply hsum_sq_zero
    rw [← hdiag 4 0 2 2 0 1 _ (hpair_mem 2 0 1)]
    · simp [coeff_motzkin, exp3_eq_iff]
    · intro l x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases d1 : x.1 0 + x.1 1 + x.1 2 = 3
      · by_cases d2 : x.2 0 + x.2 1 + x.2 2 = 3
        · have h0 : x.1 0 + x.2 0 = 4 := by simpa [exp3_apply_0] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) hx
          have h1 : x.1 1 + x.2 1 = 0 := by simpa [exp3_apply_1] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) hx
          have h2 : x.1 2 + x.2 2 = 2 := by simpa [exp3_apply_2] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) hx
          have hcases : x.1 0 = 1 ∨ x.1 0 = 2 ∨ x.1 0 = 3 := by omega
          rcases hcases with ha | ha | ha
          · have hx1 : x.1 = exp3 1 0 2 := by
              rw [fin3_finsupp_eq_exp3 x.1, exp3_eq_iff]; omega
            rw [hx1, h102 l, zero_mul]
          · exfalso; apply hne
            ext i <;> fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2] <;> omega
          · have hx2 : x.2 = exp3 1 0 2 := by
              rw [fin3_finsupp_eq_exp3 x.2, exp3_eq_iff]; omega
            rw [hx2, h102 l, mul_zero]
        · rw [hdeg0 l x.2 d2, mul_zero]
      · rw [hdeg0 l x.1 d1, zero_mul]
  -- Step 7: Coefficient of `exp3 2 2 2` gives `-3 * c ≥ 0`, contradicting `0 < c`!
  have h222 : c * coeff (exp3 2 2 2) motzkin = ∑ l : Fin r, (coeff (exp3 1 1 1) (H l)) ^ 2 := by
    apply hdiag 2 2 2 1 1 1 _ (hpair_mem 1 1 1)
    intro l x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases d1 : x.1 0 + x.1 1 + x.1 2 = 3
    · by_cases d2 : x.2 0 + x.2 1 + x.2 2 = 3
      · have h0 : x.1 0 + x.2 0 = 2 := by simpa [exp3_apply_0] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) hx
        have h1 : x.1 1 + x.2 1 = 2 := by simpa [exp3_apply_1] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) hx
        have h2 : x.1 2 + x.2 2 = 2 := by simpa [exp3_apply_2] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) hx
        have hcases : x.1 0 = 0 ∨ x.1 0 = 1 ∨ x.1 0 = 2 := by omega
        rcases hcases with ha | ha | ha
        · have hb : x.1 1 = 1 ∨ x.1 1 = 2 := by omega
          rcases hb with hb | hb
          · have hx2 : x.2 = exp3 2 1 0 := by rw [fin3_finsupp_eq_exp3 x.2, exp3_eq_iff]; omega
            rw [hx2, h210 l, mul_zero]
          · have hx2 : x.2 = exp3 2 0 1 := by rw [fin3_finsupp_eq_exp3 x.2, exp3_eq_iff]; omega
            rw [hx2, h201 l, mul_zero]
        · have hb : x.1 1 = 0 ∨ x.1 1 = 1 ∨ x.1 1 = 2 := by omega
          rcases hb with hb | hb | hb
          · have hx1 : x.1 = exp3 1 0 2 := by rw [fin3_finsupp_eq_exp3 x.1, exp3_eq_iff]; omega
            rw [hx1, h102 l, zero_mul]
          · exfalso; apply hne
            ext i <;> fin_cases i <;> simp [exp3_apply_0, exp3_apply_1, exp3_apply_2] <;> omega
          · have hx1 : x.1 = exp3 1 2 0 := by rw [fin3_finsupp_eq_exp3 x.1, exp3_eq_iff]; omega
            rw [hx1, h120 l, zero_mul]
        · have hb : x.1 1 = 0 ∨ x.1 1 = 1 := by omega
          rcases hb with hb | hb
          · have hx1 : x.1 = exp3 2 0 1 := by rw [fin3_finsupp_eq_exp3 x.1, exp3_eq_iff]; omega
            rw [hx1, h201 l, zero_mul]
          · have hx1 : x.1 = exp3 2 1 0 := by rw [fin3_finsupp_eq_exp3 x.1, exp3_eq_iff]; omega
            rw [hx1, h210 l, zero_mul]
      · rw [hdeg0 l x.2 d2, mul_zero]
    · rw [hdeg0 l x.1 d1, zero_mul]
  have hval : coeff (exp3 2 2 2) motzkin = -3 := by
    simp [coeff_motzkin, exp3_eq_iff]
  rw [hval] at h222
  have hnonneg : 0 ≤ ∑ l : Fin r, (coeff (exp3 1 1 1) (H l)) ^ 2 :=
    Finset.sum_nonneg fun l _ => sq_nonneg _
  linarith

/-- Core obstruction: if `q` has degree `d` and nonzero `X 0 ^ d` coefficient,
then `q ^ k * f0` is never a sum of squares. -/
private lemma not_sos_of_leading_X0 {q : MvPolynomial (Fin 3) ℝ} {d k r : ℕ}
    (hdeg : q.totalDegree ≤ d)
    (hc0 : coeff (Finsupp.single 0 d) q ≠ 0)
    (g : Fin r → MvPolynomial (Fin 3) ℝ)
    (hsos : q ^ k * f0 = ∑ l : Fin r, (g l) ^ 2) : False := by
  -- Step 1: Determine `M = sup_l deg(g l)` and show `2 * M = k * d + 8`.
  let M := Finset.univ.sup (fun l : Fin r => (g l).totalDegree)
  have hgM : ∀ l : Fin r, (g l).totalDegree ≤ M := fun l =>
    Finset.le_sup (f := fun j : Fin r => (g j).totalDegree) (Finset.mem_univ l)
  -- Check `q ^ k * f0` has total degree `k * d + 8`.
  have hqtop : homogeneousComponent d q ≠ 0 := by
    intro h0
    have := congr_arg (coeff (Finsupp.single 0 d)) h0
    rw [coeff_homogeneousComponent, coeff_zero, if_pos (by simp)] at this
    exact hc0 this
  have hqpow_deg : (q ^ k).totalDegree ≤ k * d :=
    le_trans (totalDegree_pow q k) (Nat.mul_le_mul_left k hdeg)
  have hqpow_top : ∀ j : ℕ, homogeneousComponent (j * d) (q ^ j) = (homogeneousComponent d q) ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [zero_mul, pow_zero]
      exact homogeneousComponent_eq_self (isHomogeneous_one (Fin 3) ℝ)
    | succ m ih =>
      rw [pow_succ, pow_succ, show (m + 1) * d = m * d + d by ring]
      have hmdeg : (q ^ m).totalDegree ≤ m * d :=
        le_trans (totalDegree_pow q m) (Nat.mul_le_mul_left m hdeg)
      rw [homogeneousComponent_mul_top (q ^ m) q (m * d) d hmdeg hdeg, ih]
  have hf0_top : homogeneousComponent 8 f0 ≠ 0 := by
    rw [← f0_totalDegree]
    apply homogeneousComponent_totalDegree_ne_zero
    intro h0
    have := eval_f0_pos 0
    rw [h0, map_zero] at this
    linarith
  have hlhs_top : homogeneousComponent (k * d + 8) (q ^ k * f0) ≠ 0 := by
    rw [homogeneousComponent_mul_top (q ^ k) f0 (k * d) 8 hqpow_deg (le_of_eq f0_totalDegree),
      hqpow_top k]
    exact mul_ne_zero (pow_ne_zero k hqtop) hf0_top
  have hlhs_deg : (q ^ k * f0).totalDegree = k * d + 8 := by
    apply le_antisymm
    · calc (q ^ k * f0).totalDegree ≤ (q ^ k).totalDegree + f0.totalDegree := totalDegree_mul _ _
        _ ≤ k * d + 8 := by rw [f0_totalDegree]; omega
    · have hne : (homogeneousComponent (k * d + 8) (q ^ k * f0)).support.Nonempty :=
        mv_support_nonempty hlhs_top
      obtain ⟨m, hm⟩ := hne
      rw [mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with hdegm
      · have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hm)
        rw [fin3_sum_deg] at hle
        rw [fin3_degree] at hdegm
        omega
      · exact absurd rfl hm
  have hrhs_deg : (∑ l : Fin r, (g l) ^ 2).totalDegree = 2 * M := by
    by_cases hr0 : r = 0
    · subst hr0
      exfalso
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsos
      rw [hsos, totalDegree_zero] at hlhs_deg
      omega
    · have huniv : (Finset.univ : Finset (Fin r)).Nonempty := by
        exact ⟨⟨0, Nat.pos_of_ne_zero hr0⟩, Finset.mem_univ _⟩
      obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun l : Fin r => (g l).totalDegree)
      have hM_eq : (g l₀).totalDegree = M := hl₀.symm
      apply le_antisymm
      · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun l _ => ?_)
        calc ((g l) ^ 2).totalDegree ≤ 2 * (g l).totalDegree := totalDegree_pow (g l) 2
          _ ≤ 2 * M := Nat.mul_le_mul_left 2 (hgM l)
      · have htop_ne : homogeneousComponent (2 * M) (∑ l : Fin r, (g l) ^ 2) ≠ 0 := by
          intro hzero
          rw [map_sum] at hzero
          have hsq : ∀ l : Fin r,
              homogeneousComponent (2 * M) ((g l) ^ 2) = (homogeneousComponent M (g l)) ^ 2 := by
            intro l
            rw [sq, sq, two_mul]
            exact homogeneousComponent_mul_top (g l) (g l) M M (hgM l) (hgM l)
          simp only [hsq] at hzero
          have hgl0 := sum_sq_eq_zero_imp (fun l => homogeneousComponent M (g l)) hzero l₀
          rw [← hM_eq] at hgl0
          have hgne : g l₀ ≠ 0 := by
            intro h0
            rw [h0, totalDegree_zero] at hM_eq
            have hall : ∀ l : Fin r, (g l).totalDegree = 0 := fun l =>
              Nat.eq_zero_of_le_zero (hM_eq ▸ hgM l)
            have hdeg0 : (∑ l : Fin r, (g l) ^ 2).totalDegree ≤ 0 := by
              refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun l _ => ?_)
              calc ((g l) ^ 2).totalDegree ≤ 2 * (g l).totalDegree := totalDegree_pow (g l) 2
                _ = 0 := by rw [hall l]
            rw [← hsos, hlhs_deg] at hdeg0
            omega
          exact homogeneousComponent_totalDegree_ne_zero hgne hgl0
        obtain ⟨m, hm⟩ := mv_support_nonempty htop_ne
        rw [mem_support_iff, coeff_homogeneousComponent] at hm
        split_ifs at hm with hdegm
        · have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hm)
          rw [fin3_sum_deg] at hle
          rw [fin3_degree] at hdegm
          omega
        · exact absurd rfl hm
  have h2M : k * d + 8 = 2 * M := by rw [← hlhs_deg, hsos, hrhs_deg]
  -- Step 2: Apply `homSetX1 (2 * M)` to `hsos`.
  let Q := homSetX1 d q
  let R : Fin r → MvPolynomial (Fin 3) ℝ := fun l => homSetX1 M (g l)
  have hhom : Q ^ k * (motzkin + (X 0) ^ 8) = ∑ l : Fin r, (R l) ^ 2 := by
    have h1 := congr_arg (homSetX1 (2 * M)) hsos
    rw [← h2M, homSetX1_mul (k * d) 8 (q ^ k) f0 hqpow_deg (le_of_eq f0_totalDegree),
      homSetX1_pow d k q hdeg, homSetX1_f0] at h1
    rw [h2M, homSetX1_sum] at h1
    have hr : ∀ l : Fin r, homSetX1 (2 * M) ((g l) ^ 2) = (R l) ^ 2 := fun l => by
      rw [sq, sq, two_mul]
      exact homSetX1_mul M M (g l) (g l) (hgM l) (hgM l)
    simp only [hr] at h1
    exact h1
  -- Step 3: Show `homogeneousComponent t (R l) = 0` for `t = 0, 1, 2`.
  have hQlt : ∀ i < 0, homogeneousComponent i (Q ^ k) = 0 := fun i hi => absurd hi (Nat.not_lt_zero i)
  have hMlt : ∀ j < 6, homogeneousComponent j (motzkin + (X 0) ^ 8) = 0 := motzkin_add_X08_lt_six
  have hR0 : ∀ l : Fin r, homogeneousComponent 0 (R l) = 0 := by
    have h0 := congr_arg (homogeneousComponent 0) hhom
    rw [homogeneousComponent_mul_eq_zero_of_lt (Q ^ k) (motzkin + (X 0) ^ 8) 0 6 0 (by omega) hQlt hMlt,
      map_sum] at h0
    have hsq : ∀ l : Fin r, homogeneousComponent 0 ((R l) ^ 2) = (homogeneousComponent 0 (R l)) ^ 2 := by
      intro l
      rw [sq, sq, show (0 : ℕ) = 0 + 0 from rfl]
      exact homogeneousComponent_mul_of_lt_zero (R l) (R l) 0 0
        (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i hi => absurd hi (Nat.not_lt_zero i))
    simp only [hsq] at h0
    exact sum_sq_eq_zero_imp _ h0.symm
  have hR1 : ∀ l : Fin r, homogeneousComponent 1 (R l) = 0 := by
    have h2 := congr_arg (homogeneousComponent 2) hhom
    rw [homogeneousComponent_mul_eq_zero_of_lt (Q ^ k) (motzkin + (X 0) ^ 8) 0 6 2 (by omega) hQlt hMlt,
      map_sum] at h2
    have hlt1 : ∀ (l : Fin r) (i : ℕ), i < 1 → homogeneousComponent i (R l) = 0 := fun l i hi => by
      have : i = 0 := by omega
      subst this; exact hR0 l
    have hsq : ∀ l : Fin r, homogeneousComponent 2 ((R l) ^ 2) = (homogeneousComponent 1 (R l)) ^ 2 := by
      intro l
      rw [sq, sq, show (2 : ℕ) = 1 + 1 from rfl]
      exact homogeneousComponent_mul_of_lt_zero (R l) (R l) 1 1 (hlt1 l) (hlt1 l)
    simp only [hsq] at h2
    exact sum_sq_eq_zero_imp _ h2.symm
  have hR2 : ∀ l : Fin r, homogeneousComponent 2 (R l) = 0 := by
    have h4 := congr_arg (homogeneousComponent 4) hhom
    rw [homogeneousComponent_mul_eq_zero_of_lt (Q ^ k) (motzkin + (X 0) ^ 8) 0 6 4 (by omega) hQlt hMlt,
      map_sum] at h4
    have hlt2 : ∀ (l : Fin r) (i : ℕ), i < 2 → homogeneousComponent i (R l) = 0 := fun l i hi => by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hR0 l
      · exact hR1 l
    have hsq : ∀ l : Fin r, homogeneousComponent 4 ((R l) ^ 2) = (homogeneousComponent 2 (R l)) ^ 2 := by
      intro l
      rw [sq, sq, show (4 : ℕ) = 2 + 2 from rfl]
      exact homogeneousComponent_mul_of_lt_zero (R l) (R l) 2 2 (hlt2 l) (hlt2 l)
    simp only [hsq] at h4
    exact sum_sq_eq_zero_imp _ h4.symm
  -- Step 4: Take `homogeneousComponent 6` of `hhom`.
  have h6 := congr_arg (homogeneousComponent 6) hhom
  rw [show (6 : ℕ) = 0 + 6 from rfl,
    homogeneousComponent_mul_of_lt_zero (Q ^ k) (motzkin + (X 0) ^ 8) 0 6 hQlt hMlt,
    motzkin_add_X08_deg_six, show 0 + 6 = 6 from rfl, map_sum] at h6
  have hlt3 : ∀ (l : Fin r) (i : ℕ), i < 3 → homogeneousComponent i (R l) = 0 := fun l i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hR0 l
    · exact hR1 l
    · exact hR2 l
  have hsq6 : ∀ l : Fin r, homogeneousComponent 6 ((R l) ^ 2) = (homogeneousComponent 3 (R l)) ^ 2 := by
    intro l
    rw [sq, sq, show (6 : ℕ) = 3 + 3 from rfl]
    exact homogeneousComponent_mul_of_lt_zero (R l) (R l) 3 3 (hlt3 l) (hlt3 l)
  simp only [hsq6] at h6
  -- Evaluate `homogeneousComponent 0 (Q ^ k) = C ((coeff (single 0 d) q) ^ k)`.
  have hQ0 : homogeneousComponent 0 (Q ^ k) = C ((coeff (Finsupp.single 0 d) q) ^ k) := by
    have hc0_eq : ∀ P : MvPolynomial (Fin 3) ℝ, coeff 0 P = constantCoeff P := fun P =>
      (congr_fun MvPolynomial.constantCoeff_eq P).symm
    rw [homogeneousComponent_zero, hc0_eq, map_pow, ← hc0_eq, coeff_zero_homSetX1 d q hdeg]
  rw [hQ0] at h6
  -- Show `(coeff (single 0 d) q) ^ k > 0`.
  have hck_pos : 0 < (coeff (Finsupp.single 0 d) q) ^ k := by
    have hev := congr_arg (eval ![1, 0, 0]) h6
    have hm1 : eval ![1, 0, 0] motzkin = 1 := by
      simp [motzkin]
    simp only [map_mul, eval_C, hm1, mul_one, map_sum, map_pow] at hev
    have hnonneg : 0 ≤ (coeff (Finsupp.single 0 d) q) ^ k := by
      rw [hev]
      exact Finset.sum_nonneg fun l _ => sq_nonneg _
    exact lt_of_le_of_ne hnonneg (Ne.symm (pow_ne_zero k hc0))
  exact motzkin_not_sos hck_pos (fun l => homogeneousComponent 3 (R l))
    (fun l => homogeneousComponent_isHomogeneous 3 (R l)) h6

/-- Main disproof of the uniform matrix Positivstellensatz question (MO 385658) at `n = 3, s = 1`. -/
private lemma not_uniform_3_1 :
    ¬ ∃ p : MvPolynomial (Fin 3) ℝ, p ≠ 0 ∧
      ∀ M : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 3) ℝ),
        M.IsSymm → (∀ x : Fin 3 → ℝ, (OMA.S_mo_385658.evalMatrix M x).PosDef) →
        ∃ k : ℕ, OMA.S_mo_385658.IsMatrixSOS ((p ^ k) • M) := by
  rintro ⟨p, hp, hunif⟩
  let d := p.totalDegree
  -- Find a nonzero vector `v : Fin 3 → ℝ` where `homogeneousComponent d p` is nonzero.
  have htop_ne : homogeneousComponent d p ≠ 0 := homogeneousComponent_totalDegree_ne_zero hp
  have hv_exists : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ eval v (homogeneousComponent d p) ≠ 0 := by
    by_cases hd : d = 0
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · intro h
        have := congr_fun h 0
        norm_num at this
      · obtain ⟨v, hv⟩ := exists_eval_ne_zero htop_ne
        have hconst : homogeneousComponent d p = C (coeff 0 p) := by
          rw [hd, homogeneousComponent_zero]
        rw [hconst, eval_C] at hv ⊢
        exact hv
    · obtain ⟨v, hv⟩ := exists_eval_ne_zero htop_ne
      refine ⟨v, ?_, hv⟩
      intro hv0
      subst hv0
      have hzero : eval (0 : Fin 3 → ℝ) (homogeneousComponent d p) = 0 := by
        rw [RingHom.congr_fun MvPolynomial.eval_zero, congr_fun MvPolynomial.constantCoeff_eq,
          coeff_homogeneousComponent]
        simp [Ne.symm hd]
      exact hv hzero
  obtain ⟨v, hv0, hv_eval⟩ := hv_exists
  -- Find an index `i₀` with `v i₀ ≠ 0`.
  have hi0 : ∃ i₀ : Fin 3, v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  obtain ⟨i₀, hvi0⟩ := hi0
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  let w : Fin 3 → ℝ := v ∘ σ
  have hw0 : w 0 ≠ 0 := by simpa [w, σ] using hvi0
  -- Define linear change-of-variables ring homomorphisms `φ` and `ψ` with `φ ∘ ψ = id`.
  let Lpoly : Fin 3 → MvPolynomial (Fin 3) ℝ := fun j =>
    match σ.symm j with
    | 0 => C (w 0) * X 0
    | 1 => C (w 1) * X 0 + X 1
    | 2 => C (w 2) * X 0 + X 2
  let Linv : Fin 3 → MvPolynomial (Fin 3) ℝ := fun k =>
    match k with
    | 0 => C (w 0)⁻¹ * X (σ 0)
    | 1 => X (σ 1) - C (w 1 / w 0) * X (σ 0)
    | 2 => X (σ 2) - C (w 2 / w 0) * X (σ 0)
  let φ : MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 3) ℝ := eval₂Hom C Lpoly
  let ψ : MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 3) ℝ := eval₂Hom C Linv
  have hφ_Lpoly : ∀ k : Fin 3, φ (X (σ k)) = match k with
      | 0 => C (w 0) * X 0
      | 1 => C (w 1) * X 0 + X 1
      | 2 => C (w 2) * X 0 + X 2 := by
    intro k
    simp only [φ, eval₂Hom_X', Lpoly, Equiv.symm_apply_apply]
  have eval_eval₂Hom_C : ∀ (x : Fin 3 → ℝ) (L : Fin 3 → MvPolynomial (Fin 3) ℝ)
      (P : MvPolynomial (Fin 3) ℝ),
      eval x (eval₂Hom C L P) = eval (fun j => eval x (L j)) P := by
    intro x L P
    have h : (eval x).comp (eval₂Hom C L) = eval (fun j => eval x (L j)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro j; simp
    exact RingHom.congr_fun h P
  have hφψ : ∀ P : MvPolynomial (Fin 3) ℝ, φ (ψ P) = P := by
    intro P
    have hcomp : φ.comp ψ = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ, ψ]
      · intro k
        simp only [RingHom.comp_apply, RingHom.id_apply, ψ, eval₂Hom_X']
        fin_cases k
        · simp only [Linv, map_mul, eval₂Hom_C, φ]
          rw [show eval₂Hom C Lpoly (X (σ 0)) = C (w 0) * X 0 from hφ_Lpoly 0]
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hw0, map_one, one_mul]
          rfl
        · simp only [Linv, map_mul, map_sub, eval₂Hom_C, φ]
          rw [show eval₂Hom C Lpoly (X (σ 1)) = C (w 1) * X 0 + X 1 from hφ_Lpoly 1,
            show eval₂Hom C Lpoly (X (σ 0)) = C (w 0) * X 0 from hφ_Lpoly 0]
          rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hw0, add_sub_cancel_left]
          rfl
        · simp only [Linv, map_mul, map_sub, eval₂Hom_C, φ]
          rw [show eval₂Hom C Lpoly (X (σ 2)) = C (w 2) * X 0 + X 2 from hφ_Lpoly 2,
            show eval₂Hom C Lpoly (X (σ 0)) = C (w 0) * X 0 from hφ_Lpoly 0]
          rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hw0, add_sub_cancel_left]
          rfl
    exact RingHom.congr_fun hcomp P
  -- Define the `1 × 1` positive definite polynomial matrix `M` with entry `ψ f0`.
  let f := ψ f0
  let M : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 3) ℝ) := Matrix.of fun _ _ => f
  have hMsym : M.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hMpd : ∀ x : Fin 3 → ℝ, (OMA.S_mo_385658.evalMatrix M x).PosDef := by
    intro x
    have hdiag : OMA.S_mo_385658.evalMatrix M x = Matrix.diagonal (fun _ : Fin 1 => eval x f) := by
      ext i j; fin_cases i; fin_cases j; simp [OMA.S_mo_385658.evalMatrix, M]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ => by
      have hev : eval x (ψ f0) = eval (fun k => eval x (Linv k)) f0 := eval_eval₂Hom_C x Linv f0
      simpa [f, hev] using eval_f0_pos (fun k => eval x (Linv k))
  obtain ⟨k, r, A, hA⟩ := hunif M hMsym hMpd
  have h00 : p ^ k * f = ∑ l : Fin r, (A l 0) ^ 2 := by
    have := congr_fun (congr_fun hA 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, ← sq] at this
    exact this
  -- Apply `φ` to `h00`.
  have h00' : (φ p) ^ k * f0 = ∑ l : Fin r, (φ (A l 0)) ^ 2 := by
    have := congr_arg φ h00
    dsimp only [f] at this
    simp only [map_mul, map_pow, map_sum, hφψ] at this
    exact this
  -- Check that `φ` maps homogeneous degree-`m` polynomials to homogeneous degree-`m` polynomials.
  have hLpoly_hom : ∀ j : Fin 3, (Lpoly j).IsHomogeneous 1 := by
    intro j
    dsimp only [Lpoly]
    cases σ.symm j with
    | mk val hlt =>
      match val, hlt with
      | 0, _ =>
        simpa using (isHomogeneous_C (Fin 3) (w 0)).mul (isHomogeneous_X ℝ (0 : Fin 3))
      | 1, _ =>
        exact ((isHomogeneous_C (Fin 3) (w 1)).mul (isHomogeneous_X ℝ (0 : Fin 3))).add
          (isHomogeneous_X ℝ (1 : Fin 3))
      | 2, _ =>
        exact ((isHomogeneous_C (Fin 3) (w 2)).mul (isHomogeneous_X ℝ (0 : Fin 3))).add
          (isHomogeneous_X ℝ (2 : Fin 3))
  have hφ_hom : ∀ (m : ℕ) (P : MvPolynomial (Fin 3) ℝ), P.IsHomogeneous m → (φ P).IsHomogeneous m := by
    intro m P hP
    rw [P.as_sum, map_sum]
    apply IsHomogeneous.sum
    intro s hs
    have hdeg_s : s 0 + s 1 + s 2 = m := by
      have := hP (mem_support_iff.mp hs)
      rw [fin3_weight_one] at this
      exact this
    have hmon : monomial s (coeff s P) =
        C (coeff s P) * (X 0) ^ (s 0) * (X 1) ^ (s 1) * (X 2) ^ (s 2) := by
      have hX0 : (X 0 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
      have hX1 : (X 1 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 1 1) 1 := rfl
      have hX2 : (X 2 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 2 1) 1 := rfl
      rw [hX0, hX1, hX2, monomial_pow, monomial_pow, monomial_pow,
        C_mul_monomial, monomial_mul, monomial_mul]
      simp only [one_pow, mul_one]
      have hs_eq : s = s 0 • Finsupp.single 0 1 + s 1 • Finsupp.single 1 1 + s 2 • Finsupp.single 2 1 := by
        ext i; fin_cases i <;> simp
      rw [← hs_eq]
    rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    simp only [φ, eval₂Hom_C, eval₂Hom_X']
    have h0 : ((Lpoly 0) ^ (s 0)).IsHomogeneous (s 0) := by
      simpa using (hLpoly_hom 0).pow (s 0)
    have h1 : ((Lpoly 1) ^ (s 1)).IsHomogeneous (s 1) := by
      simpa using (hLpoly_hom 1).pow (s 1)
    have h2 : ((Lpoly 2) ^ (s 2)).IsHomogeneous (s 2) := by
      simpa using (hLpoly_hom 2).pow (s 2)
    have h012 : (C (coeff s P) * (Lpoly 0) ^ (s 0) * (Lpoly 1) ^ (s 1) * (Lpoly 2) ^ (s 2)).IsHomogeneous
        (0 + s 0 + s 1 + s 2) :=
      (((isHomogeneous_C (Fin 3) (coeff s P)).mul h0).mul h1).mul h2
    rwa [zero_add, hdeg_s] at h012
  -- Deduce `(φ p).totalDegree ≤ d`.
  have hφp_deg : (φ p).totalDegree ≤ d := by
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun m hm => ?_)
    have hle : m ≤ d := Finset.mem_range_succ_iff.mp hm
    have hhom : (φ (homogeneousComponent m p)).IsHomogeneous m :=
      hφ_hom m _ (homogeneousComponent_isHomogeneous m p)
    exact le_trans hhom.totalDegree_le hle
  -- Deduce `homogeneousComponent d (φ p) = φ (homogeneousComponent d p)`.
  have hφp_top : homogeneousComponent d (φ p) = φ (homogeneousComponent d p) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, map_sum, map_sum]
    rw [Finset.sum_eq_single d]
    · have hhom : (φ (homogeneousComponent d p)).IsHomogeneous d :=
        hφ_hom d _ (homogeneousComponent_isHomogeneous d p)
      exact homogeneousComponent_eq_self hhom
    · intro m _ hne
      have hhom : (φ (homogeneousComponent m p)).IsHomogeneous m :=
        hφ_hom m _ (homogeneousComponent_isHomogeneous m p)
      rw [homogeneousComponent_of_mem hhom, if_neg (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range_succ_iff.mpr le_rfl)
  -- Check `eval ![1, 0, 0] (homogeneousComponent d (φ p)) = coeff (single 0 d) (φ p)` and `= eval v (homogeneousComponent d p)`.
  have hcoeff_eval : eval ![1, 0, 0] (homogeneousComponent d (φ p)) =
      coeff (Finsupp.single 0 d) (φ p) := by
    rw [MvPolynomial.eval_eq']
    rw [Finset.sum_eq_single (Finsupp.single 0 d)]
    · rw [coeff_homogeneousComponent, if_pos (by simp)]
      simp [Fin.prod_univ_three]
    · intro m hm hne
      have hdegm : m 0 + m 1 + m 2 = d := by
        have := homogeneousComponent_isHomogeneous d (φ p) (mem_support_iff.mp hm)
        rw [fin3_weight_one] at this; exact this
      have h12 : m 1 ≠ 0 ∨ m 2 ≠ 0 := by
        by_contra h
        push Not at h
        apply hne; ext i; fin_cases i <;> simp <;> omega
      rw [Fin.prod_univ_three]
      rcases h12 with h1 | h2
      · simp [zero_pow h1]
      · simp [zero_pow h2]
    · intro hnot
      rw [mem_support_iff, not_not] at hnot
      rw [hnot, zero_mul]
  have heval_Lpoly : (fun j : Fin 3 => eval ![1, 0, 0] (Lpoly j)) = v := by
    ext j
    have hkey := Equiv.apply_symm_apply σ j
    dsimp only [Lpoly]
    generalize hidx : σ.symm j = k
    rw [hidx] at hkey
    fin_cases k
    · simp only [map_mul, eval_C, eval_X, Matrix.cons_val_zero, mul_one, w, Function.comp_apply]
      exact congr_arg v hkey
    · simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, add_zero, w, Function.comp_apply]
      exact congr_arg v hkey
    · simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_one, add_zero, w, Function.comp_apply]
      exact congr_arg v hkey
  have hc0 : coeff (Finsupp.single 0 d) (φ p) ≠ 0 := by
    rw [← hcoeff_eval, hφp_top]
    have hev : eval ![1, 0, 0] (φ (homogeneousComponent d p)) =
        eval (fun j => eval ![1, 0, 0] (Lpoly j)) (homogeneousComponent d p) :=
      eval_eval₂Hom_C ![1, 0, 0] Lpoly (homogeneousComponent d p)
    rw [hev, heval_Lpoly]
    exact hv_eval
  exact not_sos_of_leading_X0 hφp_deg hc0 (fun l => φ (A l 0)) h00'

end OMA.S_mo_385658_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385658.main) := by
  intro h
  exact OMA.S_mo_385658_proof.not_uniform_3_1 (h.2 3 1 (by decide) (by decide))
