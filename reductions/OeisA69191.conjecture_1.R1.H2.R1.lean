import OMAReductions.R_OeisA69191_conjecture_1_R1
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! We use the integer root test and interpolation of integer divisor pairs. -/

-- Reduction OeisA69191.conjecture_1.R1.H2.R1 of step OeisA69191.conjecture_1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA69191_conjecture_1_R1_H2_R1

open Polynomial

private noncomputable def intCharpoly (n : ℕ) : ℤ[X] :=
  (OeisA69191.primeMatrix ℤ n).charpoly

private noncomputable def interpolateValues {n : ℕ} (a : ℤ) (u : Fin (n + 1) → ℤ) : ℚ[X] :=
  Lagrange.interpolate Finset.univ
    (fun i : Fin (n + 1) => ((a + (i.val : ℤ) : ℤ) : ℚ))
    (fun i => (u i : ℚ))

/-- Every integer dividing the constant term fails the root test. -/
def H1 : Prop :=
  ∀ n : ℕ, 140 < n → ∀ z : ℤ,
    z ∣ (intCharpoly n).eval 0 → (intCharpoly n).eval z ≠ 0

/-- At a block of nonzero values, pointwise divisor pairs fail the
    interpolation test for complementary monic degrees. -/
def H2 : Prop :=
  ∀ n : ℕ, 140 < n → ∃ a : ℤ,
    (∀ i : Fin (n + 1), (intCharpoly n).eval (a + i.val) ≠ 0) ∧
    ∀ d : ℕ, 2 ≤ d → d ≤ n / 2 →
      ¬ ∃ u v : Fin (n + 1) → ℤ,
        (∀ i, u i * v i = (intCharpoly n).eval (a + i.val)) ∧
        IsMonicOfDegree (interpolateValues a u) d ∧
        IsMonicOfDegree (interpolateValues a v) (n - d)

private theorem interpolate_eval {n : ℕ} (a : ℤ) (q : ℤ[X])
    (hq : q.Monic) (hdeg : q.natDegree ≤ n) :
    interpolateValues a (fun i : Fin (n + 1) => q.eval (a + i.val)) =
      q.map (Int.castRingHom ℚ) := by
  let x (i : Fin (n + 1)) : ℚ := ((a + (i.val : ℤ) : ℤ) : ℚ)
  have hx : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    dsimp [x] at hij
    exact_mod_cast (add_left_cancel (Int.cast_injective hij))
  have hqdeg : (q.map (Int.castRingHom ℚ)).degree <
      (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [degree_eq_natDegree (hq.map (Int.castRingHom ℚ)).ne_zero,
      hq.natDegree_map, Finset.card_univ, Fintype.card_fin,
      Nat.cast_lt]
    omega
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ hx.injOn hqdeg
  intro i _
  exact eval_map_apply (Int.castRingHom ℚ) (a + i.val)

theorem main : H1 → H2 → OMA.R_OeisA69191_conjecture_1_R1.H2 := by
  intro hroots hinterp n hn
  let p := intCharpoly n
  have hp : p.Monic := Matrix.charpoly_monic _
  have hdeg : p.natDegree = n := by simp [p, intCharpoly]
  have hmap : p.map (algebraMap ℤ ℚ) = (OeisA69191.primeMatrix ℚ n).charpoly := by
    rw [show p = (OeisA69191.primeMatrix ℤ n).charpoly from rfl, ← Matrix.charpoly_map]
    congr 1
    ext i j
    by_cases h : Nat.Prime (i.val + j.val + 2) <;> simp [OeisA69191.primeMatrix, h]
  rw [← hmap, ← hp.irreducible_iff_irreducible_map_fraction_map]
  have hp1 : p ≠ 1 := by
    intro heq
    rw [heq, natDegree_one] at hdeg
    omega
  rw [hp.irreducible_iff_lt_natDegree_lt hp1]
  intro g hg hsmall
  rw [hdeg, Finset.mem_Ioc] at hsmall
  rintro ⟨k, hfac⟩
  have hk : k.Monic := hg.of_mul_monic_left (hfac ▸ hp)
  by_cases hlinear : g.natDegree = 1
  · let z := -g.coeff 0
    have hz : g.eval z = 0 := by
      rw [hg.eq_X_add_C hlinear]
      simp [z]
    have hzero : p.eval z = 0 := by rw [hfac, eval_mul, hz, zero_mul]
    have hdvd : z ∣ p.eval 0 := by
      refine ⟨-k.eval 0, ?_⟩
      rw [hfac, eval_mul, hg.eq_X_add_C hlinear]
      simp [z]
    exact hroots n hn z hdvd hzero
  · obtain ⟨a, _, ha⟩ := hinterp n hn
    have hsum := congrArg natDegree hfac
    rw [hdeg, hg.natDegree_mul hk] at hsum
    apply ha g.natDegree (by omega) hsmall.2
    refine ⟨fun i => g.eval (a + i.val), fun i => k.eval (a + i.val), ?_, ?_, ?_⟩
    · intro i
      rw [show intCharpoly n = g * k from hfac, eval_mul]
    · rw [interpolate_eval a g hg (by omega)]
      exact ⟨hg.natDegree_map _, hg.map _⟩
    · rw [interpolate_eval a k hk (by omega)]
      exact ⟨by rw [hk.natDegree_map]; omega, hk.map _⟩

end OMA.R_OeisA69191_conjecture_1_R1_H2_R1
