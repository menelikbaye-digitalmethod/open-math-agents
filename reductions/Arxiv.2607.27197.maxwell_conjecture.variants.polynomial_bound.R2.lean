import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-!
To obtain a polynomial bound, it suffices to bound full-span configurations
in which all equilibria are nondegenerate. Each extension adds one site
outside the old affine span and preserves a finite lower bound for the number
of equilibria. Strict growth of the affine dimension allows at most three
extensions, increasing the coefficient of the polynomial by at most 4^d.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2
open Arxiv.«2607.27197»

/-- Insert one charge outside a proper affine span, allowing the strengths to
change. Preserve any specified finite lower bound and make all equilibria Morse. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (Set.range a) ≠ ⊤ →
    ∀ k : ℕ, k ≤ (equilibria q a).encard →
      ∃ (b : EuclideanSpace ℝ (Fin 3)) (p : Fin (n + 1) → ℝ),
        b ∉ affineSpan ℝ (Set.range a) ∧ (∀ j, p j ≠ 0) ∧
        (∀ x ∈ equilibria p (Fin.cons b a),
          HasNondegenerateHessianAt (potential p (Fin.cons b a)) x) ∧
        k ≤ (equilibria p (Fin.cons b a)).encard

/-- The polynomial bound for configurations whose affine span is all of space. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (Set.range a) = ⊤ →
    (equilibria q a).encard ≤ (C * n ^ d : ℕ)

section Proof

private lemma extend_to_full (hext : H1) (k : ℕ) (budget : ℕ) :
    ∀ (n : ℕ) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
      0 < n → Function.Injective a → (∀ j, q j ≠ 0) →
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
      k ≤ (equilibria q a).encard →
      3 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range a)).direction + budget →
      ∃ (m : ℕ) (p : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin 3)),
        0 < m ∧ m ≤ n + budget ∧ Function.Injective b ∧ (∀ j, p j ≠ 0) ∧
        (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) ∧
        affineSpan ℝ (Set.range b) = ⊤ ∧ k ≤ (equilibria p b).encard := by
  induction budget with
  | zero =>
    intro n q a hn ha hq hnd hk hr
    refine ⟨n, q, a, hn, by omega, ha, hq, hnd, ?_, hk⟩
    by_contra h
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hne := Set.range_nonempty a
    have hlt := AffineSubspace.direction_lt_of_nonempty (lt_top_iff_ne_top.mpr h)
      (hne.affineSpan ℝ)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdim
    omega
  | succ t ih =>
    intro n q a hn ha hq hnd hk hr
    by_cases h : affineSpan ℝ (Set.range a) = ⊤
    · exact ⟨n, q, a, hn, by omega, ha, hq, hnd, h, hk⟩
    obtain ⟨b, p, hb, hp, hm, hcount⟩ := hext n hn q a ha hq hnd h k hk
    have he : Set.range (Fin.cons b a) = insert b (Set.range a) := Fin.range_cons b a
    have hproper : affineSpan ℝ (Set.range a) < affineSpan ℝ (Set.range (Fin.cons b a)) := by
      rw [he]
      refine lt_of_le_of_ne (affineSpan_mono _ (Set.subset_insert _ _)) ?_
      intro eq
      exact hb (eq ▸ subset_affineSpan ℝ _ (Set.mem_insert _ _))
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hd := Submodule.finrank_lt_finrank_of_lt
      (AffineSubspace.direction_lt_of_nonempty hproper ((Set.range_nonempty a).affineSpan ℝ))
    have hb' : b ∉ Set.range a := fun h => hb (subset_affineSpan ℝ _ h)
    obtain ⟨m, q', a', hm', hmle, rest⟩ := ih (n+1) p (Fin.cons b a) (by omega)
      (Fin.cons_injective_of_injective hb' ha) hp hm hcount (by omega)
    exact ⟨m, q', a', hm', by omega, rest⟩

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  intro hext hfull
  obtain ⟨C, d, hbound⟩ := hfull
  refine ⟨C * 4 ^ d, d, ?_⟩
  intro n hn q a ha hq hnd
  by_contra! hlarge
  let B : ℕ := C * 4 ^ d * n ^ d
  have hsample : ((B + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨m, p, b, hm, hmn, hb, hp, hmorse, hspan, hk⟩ :=
    extend_to_full hext (B+1) 3 n q a hn ha hq hnd hsample (by omega)
  have hpoly : C * m ^ d ≤ B := by
    calc
      C * m ^ d ≤ C * (4 * n) ^ d :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
      _ = B := by simp only [B, mul_pow, mul_assoc]
  have hsmall := hk.trans ((hbound m hm p b hb hp hmorse hspan).trans
      (show (↑(C * m ^ d) : ℕ∞) ≤ ↑B by exact_mod_cast hpoly))
  exact (Nat.not_succ_le_self B) (by exact_mod_cast hsmall)

end Proof

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2
