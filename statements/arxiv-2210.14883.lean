import Mathlib

/-!
# Yang-Baxter commutator identities

Source: https://arxiv.org/abs/2210.14883, Lemma 4.1, Corollary 4.2 and Lemma 4.3, Section 4.1
(Naprienko, "The six-vertex model and the Yang-Baxter groupoid")

Let `V = K^n` and let `u, v, w` be invertible endomorphisms of `V ⊗ V`, i.e. invertible
`n² × n²` matrices. On `V ⊗ V ⊗ V` the operator `u ⊗ 1` acts as `u` on tensor factors 1, 2 and
`1 ⊗ w` acts as `w` on factors 2, 3. The Yang-Baxter commutator is
`[[u,w,v]] = (u⊗1)(1⊗w)(v⊗1) - (1⊗v)(w⊗1)(1⊗u)`.

Formalized: (Lemma 4.1) the two identities relating `[[u,w,v]]` to `[[u⁻¹,v,w]]` and
`[[w,u,v⁻¹]]`; (Corollary 4.2) the six Yang-Baxter equations are equivalent (stated as each of
the other five being equivalent to the first); (Lemma 4.3) `[[I,u,u]] = [[u,u,I]] =
[[u,I,u⁻¹]] = [[u⁻¹,I,u]] = 0`. The paper works over `ℂ`; here any field `K`.
-/

namespace OMA.S_arxiv_2210_14883

/-- Endomorphisms of `V ⊗ V` for `V = K^n`, as `n² × n²` matrices. -/
abbrev Mat2 (K : Type*) [Field K] (n : ℕ) := Matrix (Fin n × Fin n) (Fin n × Fin n) K

/-- Endomorphisms of `V ⊗ V ⊗ V`, as `n³ × n³` matrices. -/
abbrev Mat3 (K : Type*) [Field K] (n : ℕ) :=
  Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) K

/-- `u ⊗ 1` on `V ⊗ V ⊗ V`: the matrix `u` acting on tensor factors 1 and 2. -/
noncomputable def e12 {K : Type*} [Field K] {n : ℕ} (u : Mat2 K n) : Mat3 K n :=
  Matrix.of fun i j => u (i.1, i.2.1) (j.1, j.2.1) * (1 : Matrix (Fin n) (Fin n) K) i.2.2 j.2.2

/-- `1 ⊗ w` on `V ⊗ V ⊗ V`: the matrix `w` acting on tensor factors 2 and 3. -/
noncomputable def e23 {K : Type*} [Field K] {n : ℕ} (w : Mat2 K n) : Mat3 K n :=
  Matrix.of fun i j => (1 : Matrix (Fin n) (Fin n) K) i.1 j.1 * w i.2 j.2

/-- The Yang-Baxter commutator `[[u,w,v]] = (u⊗1)(1⊗w)(v⊗1) - (1⊗v)(w⊗1)(1⊗u)`. -/
noncomputable def ybc {K : Type*} [Field K] {n : ℕ} (u w v : Mat2 K n) : Mat3 K n :=
  e12 u * e23 w * e12 v - e23 v * e12 w * e23 u

theorem main : ∀ {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ),
    -- Lemma 4.1
    (ybc (u : Mat2 K n) w v * e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
        e12 (u : Mat2 K n) * ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0 ∧
      ybc (u : Mat2 K n) w v * e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
        e23 (v : Mat2 K n) * ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0) ∧
    -- Corollary 4.2
    (ybc (u : Mat2 K n) w v = 0 ↔ ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0) ∧
    (ybc (u : Mat2 K n) w v = 0 ↔ ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0) ∧
    (ybc (u : Mat2 K n) w v = 0 ↔
      ybc ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)
        ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0) ∧
    (ybc (u : Mat2 K n) w v = 0 ↔
      ybc (v : Mat2 K n) ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0) ∧
    (ybc (u : Mat2 K n) w v = 0 ↔
      ybc ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) (u : Mat2 K n) = 0) ∧
    -- Lemma 4.3
    (ybc 1 (u : Mat2 K n) u = 0 ∧ ybc (u : Mat2 K n) u 1 = 0 ∧
      ybc (u : Mat2 K n) 1 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 ∧
      ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) 1 (u : Mat2 K n) = 0) := by
  sorry

end OMA.S_arxiv_2210_14883
