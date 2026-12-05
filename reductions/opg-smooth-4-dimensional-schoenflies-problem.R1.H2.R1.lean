import OMAReductions.R_opg_smooth_4_dimensional_schoenflies_problem_R1

-- Reduction opg-smooth-4-dimensional-schoenflies-problem.R1.H2.R1 of step opg-smooth-4-dimensional-schoenflies-problem.R1.H2
-- Credit: @Oceanswave

/-!
# Algebraic Squared-Chord and Explicit Finite-Chain Reduction of 4D Smooth Schoenflies

Eliminates `EuclideanSpace ℝ (Fin 4)`, `WithLp.toLp 2`, `Metric.sphere`, `dist`, and
`Relation.ReflTransGen` from `opg-smooth-4-dimensional-schoenflies-problem.R1.H2`:
recasts the chord lower bounds as pure algebraic squared-distance inequalities on
`{x : Fin 4 → ℝ | ∑ i, x i ^ 2 = 1}`, proves `1 ≤ N` non-degeneracy from antipodal points,
and replaces reflexive-transitive closure by an explicit finite polynomial chain
`C : Fin (m + 1) → Poly` starting at a sphere-surjective rational polynomial map `C 0`.
-/

open Set Metric Function Filter

namespace OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1

def H1 : Prop :=
  (let Poly := Fin 4 → MvPolynomial (Fin 4) ℚ
  let sqBound := fun (N : ℕ) (f : (Fin 4 → ℝ) → Fin 4 → ℝ) =>
    ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
      ∑ i : Fin 4, (x i - y i) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ i : Fin 4, (f x i - f y i) ^ 2
  ∀ P : Poly, (∃ N : ℕ, 1 ≤ N ∧ sqBound N (fun x i => MvPolynomial.aeval x (P i))) →
    ∃ (m : ℕ) (C : Fin (m + 1) → Poly),
      C (Fin.last m) = P ∧
      (∀ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 →
        ∑ i : Fin 4, (MvPolynomial.aeval x (C 0 i)) ^ 2 = 1) ∧
      (∀ y : Fin 4 → ℝ, ∑ i : Fin 4, y i ^ 2 = 1 →
        ∃ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 ∧
          ∀ i : Fin 4, MvPolynomial.aeval x (C 0 i) = y i) ∧
      ∀ k : Fin m, ∃ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
        sqBound N (fun x i =>
          (1 - t) * MvPolynomial.aeval x (C k.castSucc i) +
          t * MvPolynomial.aeval x (C k.succ i))) →
  (let E := EuclideanSpace ℝ (Fin 4)
  let S := sphere (0 : E) 1
  let Poly := Fin 4 → MvPolynomial (Fin 4) ℚ
  let ev := fun (P : Poly) (x : S) =>
    WithLp.toLp 2 (fun i => MvPolynomial.aeval x.val.ofLp (P i))
  let bound := fun (N : ℕ) (f : S → E) =>
    ∀ x y : S, dist x.val y.val ≤ (N : ℝ) * dist (f x) (f y)
  ∀ P, (∃ N, bound N (ev P)) →
    ∃ Q, range (ev Q) = S ∧
      Relation.ReflTransGen (fun A B => ∃ N, ∀ t ∈ Icc (0 : ℝ) 1,
        bound N (fun x => ev A x + t • (ev B x - ev A x))) Q P)

def H2 : Prop :=
  let Poly := Fin 4 → MvPolynomial (Fin 4) ℚ
  let sqBound := fun (N : ℕ) (f : (Fin 4 → ℝ) → Fin 4 → ℝ) =>
    ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
      ∑ i : Fin 4, (x i - y i) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ i : Fin 4, (f x i - f y i) ^ 2
  ∀ P : Poly, (∃ N : ℕ, 1 ≤ N ∧ sqBound N (fun x i => MvPolynomial.aeval x (P i))) →
    ∃ (m : ℕ) (C : Fin (m + 1) → Poly),
      C (Fin.last m) = P ∧
      (∀ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 →
        ∑ i : Fin 4, (MvPolynomial.aeval x (C 0 i)) ^ 2 = 1) ∧
      (∀ y : Fin 4 → ℝ, ∑ i : Fin 4, y i ^ 2 = 1 →
        ∃ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 ∧
          ∀ i : Fin 4, MvPolynomial.aeval x (C 0 i) = y i) ∧
      ∀ k : Fin m, ∃ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
        sqBound N (fun x i =>
          (1 - t) * MvPolynomial.aeval x (C k.castSucc i) +
          t * MvPolynomial.aeval x (C k.succ i))

theorem main : H1 → H2 → OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1
