import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2

/-!
# Reduction of the four-rich-line bound on a curve to the Elekes-Szabo theorem

`H1` is the Elekes-Szabo theorem for collinear triples on irreducible components of a plane
curve (Raz, Sharir, de Zeeuw, Polynomials vanishing on Cartesian products: the Elekes-Szabo
theorem revisited, Duke Math. J. 165 (2016), Theorem 1.3), summed over the triples of irreducible
factors of `F`: lines carrying three distinct points of `S` on three irreducible factors of `F`
of degree at least two, which are not one and the same cubic, number `o(n^2)`.

`H2`: an irreducible polynomial of degree at most one vanishes on a line through each of its zeros.

`H3`: a polynomial of degree at most three with four distinct zeros on a line vanishes on the line.

`main` factors `F` into irreducibles and picks a suitable triple among the four points of each
line. The generic-direction, `NonCollinearFor 5` and pair-counting premises are not used.
-/

-- Reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R2.H2.R1 of step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R2.H2
-- Credit: @survexman

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Elekes-Szabo for the irreducible factors of `F`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, ∃ f₁ f₂ f₃ : MvPolynomial (Fin 2) ℝ,
            (Irreducible f₁ ∧ f₁ ∣ F ∧ 2 ≤ f₁.totalDegree) ∧
            (Irreducible f₂ ∧ f₂ ∣ F ∧ 2 ≤ f₂.totalDegree) ∧
            (Irreducible f₃ ∧ f₃ ∣ F ∧ 2 ≤ f₃.totalDegree) ∧
            ¬ (Associated f₁ f₂ ∧ Associated f₁ f₃ ∧ f₁.totalDegree = 3) ∧
            ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧
              p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
              eval (fun i => p₁ i) f₁ = 0 ∧ eval (fun i => p₂ i) f₂ = 0 ∧
              eval (fun i => p₃ i) f₃ = 0) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

/-- An irreducible polynomial of degree at most one vanishes on a line through each zero. -/
def H2 : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℝ, Irreducible f → f.totalDegree ≤ 1 →
    ∀ p : ℝ², eval (fun i => p i) f = 0 →
      ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) f = 0

/-- A polynomial of degree at most three with four distinct zeros on a line vanishes on it. -/
def H3 : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℝ, f.totalDegree ≤ 3 →
    ∀ x y : ℝ², x ≠ y →
      ∀ p₁ p₂ p₃ p₄ : ℝ², p₁ ∈ line[ℝ, x, y] → p₂ ∈ line[ℝ, x, y] →
        p₃ ∈ line[ℝ, x, y] → p₄ ∈ line[ℝ, x, y] →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₁ ≠ p₄ → p₂ ≠ p₃ → p₂ ≠ p₄ → p₃ ≠ p₄ →
        eval (fun i => p₁ i) f = 0 → eval (fun i => p₂ i) f = 0 →
        eval (fun i => p₃ i) f = 0 → eval (fun i => p₄ i) f = 0 →
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) f = 0

lemma eval_zero_of_dvd {f g : MvPolynomial (Fin 2) ℝ} (h : f ∣ g) {v : Fin 2 → ℝ}
    (hf : eval v f = 0) : eval v g = 0 := by
  obtain ⟨c, rfl⟩ := h
  simp [hf]

lemma exists_irreducible_factor_zero (v : Fin 2 → ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    F ≠ 0 → eval v F = 0 → ∃ f, Irreducible f ∧ f ∣ F ∧ eval v f = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => intro h; exact absurd rfl h
  | unit u hu =>
    intro _ h0
    have := hu.map (eval v)
    rw [h0] at this
    exact absurd this not_isUnit_zero
  | mul a i ha hi ih =>
    intro _ h0
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact ⟨i, hi, dvd_mul_right i a, h⟩
    · obtain ⟨f, hf, hfa, hf0⟩ := ih ha h
      exact ⟨f, hf, hfa.mul_left i, hf0⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2.H2
  intro d ε hε
  obtain ⟨N, hN⟩ := h1 d ε hε
  refine ⟨N, fun n hn S hSn _ F hF0 _ hFd hFS hnl A hA _ => hN n hn S hSn F hF0 hFd A ?_⟩
  intro L hL
  obtain ⟨⟨x, hx, y, hy, hxy, rfl⟩, hcard⟩ := (hA L hL).1
  -- every point of S has an irreducible factor of degree ≥ 2 vanishing at it
  have key : ∀ p ∈ S, ∃ f : MvPolynomial (Fin 2) ℝ,
      (Irreducible f ∧ f ∣ F ∧ 2 ≤ f.totalDegree) ∧ eval (fun i => p i) f = 0 := by
    intro p hp
    obtain ⟨f, hf, hfF, hf0⟩ := exists_irreducible_factor_zero (fun i => p i) F hF0 (hFS p hp)
    refine ⟨f, ⟨hf, hfF, ?_⟩, hf0⟩
    by_contra hlt
    obtain ⟨a, b, hab, hpa, hq⟩ := h2 f hf (by omega) p hf0
    exact hnl p hp ⟨a, b, hab, hpa, fun q hq' => eval_zero_of_dvd hfF (hq q hq')⟩
  -- four distinct points of S on the line
  set T : Set ℝ² := (↑(affineSpan ℝ {x, y}) ∩ (S : Set ℝ²)) with hT
  have hTfin : T.Finite := S.finite_toSet.subset Set.inter_subset_right
  have hne : T.Nonempty := by
    rw [← Set.ncard_pos hTfin]; omega
  obtain ⟨p₁, hp₁⟩ := hne
  have h3c : (T \ {p₁}).ncard = 3 := by
    rw [Set.ncard_sdiff_singleton_of_mem hp₁]; omega
  obtain ⟨p₂, p₃, p₄, h23, h24, h34, hEq⟩ := Set.ncard_eq_three.mp h3c
  have m₂ : p₂ ∈ T \ {p₁} := by rw [hEq]; simp
  have m₃ : p₃ ∈ T \ {p₁} := by rw [hEq]; simp
  have m₄ : p₄ ∈ T \ {p₁} := by rw [hEq]; simp
  have h12 : p₁ ≠ p₂ := fun h => m₂.2 (by simp [h])
  have h13 : p₁ ≠ p₃ := fun h => m₃.2 (by simp [h])
  have h14 : p₁ ≠ p₄ := fun h => m₄.2 (by simp [h])
  obtain ⟨f₁, hf₁, e₁⟩ := key p₁ hp₁.2
  obtain ⟨f₂, hf₂, e₂⟩ := key p₂ m₂.1.2
  obtain ⟨f₃, hf₃, e₃⟩ := key p₃ m₃.1.2
  obtain ⟨f₄, hf₄, e₄⟩ := key p₄ m₄.1.2
  by_cases hb : Associated f₁ f₂ ∧ Associated f₁ f₃ ∧ f₁.totalDegree = 3
  · by_cases hb' : Associated f₁ f₂ ∧ Associated f₁ f₄ ∧ f₁.totalDegree = 3
    · exfalso
      have z₂ : eval (fun i => p₂ i) f₁ = 0 := eval_zero_of_dvd hb.1.symm.dvd e₂
      have z₃ : eval (fun i => p₃ i) f₁ = 0 := eval_zero_of_dvd hb.2.1.symm.dvd e₃
      have z₄ : eval (fun i => p₄ i) f₁ = 0 := eval_zero_of_dvd hb'.2.1.symm.dvd e₄
      have hline := h3 f₁ (le_of_eq hb.2.2) x y hxy p₁ p₂ p₃ p₄ hp₁.1 m₂.1.1 m₃.1.1 m₄.1.1
        h12 h13 h14 h23 h24 h34 e₁ z₂ z₃ z₄
      exact hnl p₁ hp₁.2 ⟨x, y, hxy, hp₁.1, fun q hq => eval_zero_of_dvd hf₁.2.1 (hline q hq)⟩
    · exact ⟨f₁, f₂, f₄, hf₁, hf₂, hf₄, hb', p₁, hp₁.2, p₂, m₂.1.2, p₄, m₄.1.2,
        hp₁.1, m₂.1.1, m₄.1.1, h12, h14, h24, e₁, e₂, e₄⟩
  · exact ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, hb, p₁, hp₁.2, p₂, m₂.1.2, p₃, m₃.1.2,
      hp₁.1, m₂.1.1, m₃.1.1, h12, h13, h23, e₁, e₂, e₃⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1
