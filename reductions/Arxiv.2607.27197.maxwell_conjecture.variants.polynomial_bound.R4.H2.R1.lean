import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4

/-!
A single-surface sample bound with quadratic dependence on degree yields a
uniform polynomial sample bound via cubic-dimensional interpolation. A
finite sample then admits a proper complete intersection by interpolation.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1

open Arxiv.«2607.27197»

private theorem sample_bound (hInterpolation : ∀ (T : Finset (EuclideanSpace ℝ (Fin 3))) (m : ℕ), T.card < m ^ 3 →
    ∃ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 * m ∧
      ∀ x ∈ T, MvPolynomial.eval (fun j => x j) P = 0) (A k : ℕ)
    (hSurface : ∀ n : ℕ, 0 < n →
      ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
        Function.Injective a → (∀ j, q j ≠ 0) →
        (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
        ∀ (T : Finset (EuclideanSpace ℝ (Fin 3))) (P : MvPolynomial (Fin 3) ℝ),
          (∀ x ∈ T, x ∈ equilibria q a) →
          P ≠ 0 → (∀ x ∈ T, MvPolynomial.eval (fun j => x j) P = 0) →
          T.card ≤ A * n ^ k * (1 + P.totalDegree) ^ 2)
    (n : ℕ) (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    (hmorse : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x)
    (T : Finset (EuclideanSpace ℝ (Fin 3))) (hT : ∀ x ∈ T, x ∈ equilibria q a) :
    T.card ≤ (32 * (A + 1)) ^ 3 * n ^ (k * 3) := by
  let m := 32 * (A + 1) * n ^ k
  have hpow : 1 ≤ n ^ k := Nat.one_le_pow k n hn
  have hm : 0 < m := by dsimp [m]; positivity
  have hgap : 16 * (A * n ^ k) < m - 1 := by
    dsimp [m]
    have he : 32 * (A + 1) * n ^ k = 32 * (A * n ^ k) + 32 * n ^ k := by ring
    rw [he]
    omega
  have hm2 : 0 < m ^ 2 := pow_pos hm _
  have hcard : T.card ≤ m ^ 3 := by
    by_contra! hlarge
    have hlt : (m - 1) * m ^ 2 < m ^ 3 := by
      rw [show m ^ 3 = m * m ^ 2 by ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hm2
    obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq (hlt.le.trans hlarge.le)
    obtain ⟨P, hP, hdeg, hvanish⟩ := hInterpolation S m (hS ▸ hlt)
    have hcount := hSurface n hn q a ha hq hmorse S P
      (fun x hx => hT x (hST hx)) hP hvanish
    have hside : 1 + P.totalDegree ≤ 4 * m := by omega
    have hcontr : A * n ^ k * (1 + P.totalDegree) ^ 2 < (m - 1) * m ^ 2 := by
      calc
        _ ≤ A * n ^ k * (4 * m) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hside _)
        _ = 16 * (A * n ^ k) * m ^ 2 := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right hgap hm2
    rw [hS] at hcount
    exact (not_lt_of_ge hcount) hcontr
  have hbound : m ^ 3 = (32 * (A + 1)) ^ 3 * n ^ (k * 3) := by
    simp [m, mul_pow, pow_mul]
  exact hbound ▸ hcard

/-- Interpolate a finite sample by one nonzero surface. -/
def H1 : Prop :=
  ∀ (T : Finset (EuclideanSpace ℝ (Fin 3))) (m : ℕ), T.card < m ^ 3 →
    ∃ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 * m ∧
      ∀ x ∈ T, MvPolynomial.eval (fun j => x j) P = 0

/-- Count a finite Morse sample lying on one surface, with quadratic degree dependence. -/
def H2 : Prop :=
  ∃ A k : ℕ, ∀ n : ℕ, 0 < n →
    ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
      Function.Injective a → (∀ j, q j ≠ 0) →
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
      ∀ (T : Finset (EuclideanSpace ℝ (Fin 3))) (P : MvPolynomial (Fin 3) ℝ),
        (∀ x ∈ T, x ∈ equilibria q a) →
        P ≠ 0 → (∀ x ∈ T, MvPolynomial.eval (fun j => x j) P = 0) →
        T.card ≤ A * n ^ k * (1 + P.totalDegree) ^ 2

/-- Interpolate a finite sample by relatively prime hypersurfaces. -/
def H3 : Prop :=
  ∀ T : Finset (EuclideanSpace ℝ (Fin 3)),
    ∃ P Q : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ Q ≠ 0 ∧ IsRelPrime P Q ∧
      P.totalDegree ≤ T.card ∧ Q.totalDegree ≤ T.card ∧
      ∀ x ∈ T, MvPolynomial.eval (fun j => x j) P = 0 ∧
        MvPolynomial.eval (fun j => x j) Q = 0

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4.H2 := by
  intro hInterpolation hSurface hComplete
  obtain ⟨A, k, hSurface⟩ := hSurface
  refine ⟨(32 * (A + 1)) ^ 3, k * 3, ?_⟩
  intro n hn q a ha hq hmorse T hT
  have hcard := sample_bound hInterpolation A k hSurface n hn q a ha hq hmorse T hT
  obtain ⟨P, Q, hP, hQ, hPQ, hdP, hdQ, hvanish⟩ := hComplete T
  exact ⟨P, Q, hP, hQ, hPQ, hdP.trans hcard, hdQ.trans hcard, hvanish⟩


theorem polynomial_bound_of_surface :
    H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  intro hInterpolation hSurface
  obtain ⟨A, k, hSurface⟩ := hSurface
  refine ⟨(32 * (A + 1)) ^ 3, k * 3, ?_⟩
  intro n hn q a ha hq hmorse
  let M : ℕ := (32 * (A + 1)) ^ 3 * n ^ (k * 3)
  by_contra! hlarge
  have hsample : ((M + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hScard⟩ := Set.exists_subset_encard_eq hsample
  let hf := Set.finite_of_encard_eq_coe hScard
  let T := hf.toFinset
  have hsize : T.card = M + 1 := by
    exact_mod_cast hf.encard_eq_coe_toFinset_card.symm.trans hScard
  have hT : ∀ x ∈ T, x ∈ equilibria q a :=
    fun x hx => hS (hf.mem_toFinset.mp hx)
  have hcount : T.card ≤ M :=
    sample_bound hInterpolation A k hSurface n hn q a ha hq hmorse T hT
  rw [hsize] at hcount
  exact (Nat.not_succ_le_self M) hcount
end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1
