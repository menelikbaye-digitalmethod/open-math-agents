import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R3

/-!
# Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H2.R3.H1 (two first coordinates with many common neighbours)

`ExplicitDisjoint` makes `(x, y, w) ↦ (x, y)` injective on `T₁`, so the bipartite graph
`x ∼ y ⇔ ∃ w, (x, y, w) ∈ T₁` has at least `|T₁| ≥ a n²` edges, `a = η₀ / 54`, `n = |S|`.
Double counting gives `∑_{x₁, x₂} codeg(x₁, x₂) = ∑_y deg(y)²`, and Cauchy–Schwarz gives
`∑_y deg(y)² ≥ (a n²)² / n = a² n³`. The `n` diagonal terms contribute at most `n` each, so if every
off-diagonal codegree were below `c n` (`c = η₀² / 6000`) we would get `a² n³ ≤ n² + c n³`, i.e.
`(a² - c) n ≤ 1`. Since `a² = η₀² / 2916 > c`, this fails once `n > 1 / (a² - c)`.
-/

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H2.R3
-- Credit: @SulkBash

open SimpleGraph.TripartiteFromTriangles
open scoped Classical

namespace Erdos101Codeg

/-- A dense set of triples whose first two coordinates determine the third has two distinct
first coordinates with many common second-coordinate neighbours (Cauchy–Schwarz). -/
theorem codeg {α : Type*} (η₀ : ℝ) (hη : 0 < η₀) : ∃ N₁ : ℕ,
    ∀ (S : Finset α) (T₁ : Finset (S × S × S)),
      N₁ ≤ S.card → ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      ∃ x₁ x₂ : S, x₁ ≠ x₂ ∧
        (η₀ ^ 2 / 6000) * (S.card : ℝ) ≤
          (S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card := by
  set a : ℝ := η₀ / 54 with ha
  set c : ℝ := η₀ ^ 2 / 6000 with hc
  have hgap : 0 < a ^ 2 - c := by
    rw [ha, hc]
    have : 0 < η₀ ^ 2 := by positivity
    nlinarith
  refine ⟨⌈1 / (a ^ 2 - c)⌉₊ + 1, ?_⟩
  intro S T₁ hN hED hdense _
  by_contra hcon
  push Not at hcon
  -- notation
  set n : ℝ := (S.card : ℝ) with hn
  have hn1 : 1 / (a ^ 2 - c) < n := by
    have h1 := Nat.le_ceil (1 / (a ^ 2 - c))
    have h2 : ((⌈1 / (a ^ 2 - c)⌉₊ : ℕ) : ℝ) + 1 ≤ n := by
      rw [hn]
      exact_mod_cast hN
    linarith
  have hnpos : 0 < n := lt_trans (by positivity) hn1
  let A : S → S → Prop := fun x y => ∃ w, (x, y, w) ∈ T₁
  let ind : S → S → ℝ := fun x y => if A x y then 1 else 0
  let d : S → ℝ := fun y => ∑ x ∈ S.attach, ind x y
  let cod : S → S → ℝ := fun x₁ x₂ =>
    ((S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card : ℝ)
  have hatt : (S.attach.card : ℝ) = n := by rw [Finset.card_attach]
  -- codegree as a sum of products of indicators
  have hcod : ∀ x₁ x₂, cod x₁ x₂ = ∑ y ∈ S.attach, ind x₁ y * ind x₂ y := by
    intro x₁ x₂
    simp only [cod, ind, A]
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h1 : ∃ w, (x₁, y, w) ∈ T₁ <;> by_cases h2 : ∃ w, (x₂, y, w) ∈ T₁ <;> simp [h1, h2]
  -- double counting: the codegree sum equals the sum of squared degrees
  have hdouble : ∑ x₁ ∈ S.attach, ∑ x₂ ∈ S.attach, cod x₁ x₂ = ∑ y ∈ S.attach, d y ^ 2 := by
    simp_rw [hcod]
    rw [Finset.sum_congr rfl (fun x₁ _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [d, sq, Finset.sum_mul_sum]
  -- upper bound from the assumption (diagonal terms are at most `n`)
  have hcodle : ∀ x₁ x₂, cod x₁ x₂ ≤ (if x₁ = x₂ then n else 0) + c * n := by
    intro x₁ x₂
    by_cases h : x₁ = x₂
    · have : cod x₁ x₂ ≤ n := by
        simp only [cod]
        rw [← hatt]
        exact_mod_cast Finset.card_filter_le _ _
      simp only [h, if_true]
      have : 0 ≤ c * n := by positivity
      subst h
      linarith
    · simp only [h, if_false, zero_add]
      exact (hcon x₁ x₂ h).le
  have hupper : ∑ y ∈ S.attach, d y ^ 2 ≤ n * n + n * (n * (c * n)) := by
    rw [← hdouble]
    calc ∑ x₁ ∈ S.attach, ∑ x₂ ∈ S.attach, cod x₁ x₂
        ≤ ∑ x₁ ∈ S.attach, ∑ x₂ ∈ S.attach, ((if x₁ = x₂ then n else 0) + c * n) :=
          Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => hcodle x₁ x₂))
      _ = ∑ x₁ ∈ S.attach, (n + n * (c * n)) := by
          refine Finset.sum_congr rfl (fun x₁ hx₁ => ?_)
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hx₁, Finset.sum_const, nsmul_eq_mul,
            hatt]
      _ = n * n + n * (n * (c * n)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hatt]
          ring
  -- lower bound: the degrees sum to at least `|T₁|`
  have hsumd : (T₁.card : ℝ) ≤ ∑ y ∈ S.attach, d y := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.2.1)
      (s := T₁) (t := S.attach) (fun e _ => Finset.mem_attach _ _)
    have hle : ∀ y ∈ S.attach, (T₁.filter (fun e => e.2.1 = y)).card ≤
        (S.attach.filter (fun x => A x y)).card := by
      intro y _
      apply Finset.card_le_card_of_injOn (fun e => e.1)
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_attach _ _, e.2.2, ?_⟩
        have : e = (e.1, y, e.2.2) := by
          rw [← he.2]
        rw [← this]
        exact he.1
      · intro e he e' he' hee'
        rw [Finset.mem_coe, Finset.mem_filter] at he he'
        have h1 : (e.1, y, e.2.2) ∈ T₁ := by rw [← he.2]; exact he.1
        have h2 : (e.1, y, e'.2.2) ∈ T₁ := by
          have : (e'.1, y, e'.2.2) ∈ T₁ := by rw [← he'.2]; exact he'.1
          simpa [hee'] using this
        have h3 := hED.inj₂ h1 h2
        exact Prod.ext hee' (Prod.ext (he.2.trans he'.2.symm) h3)
    have hd : ∀ y, d y = ((S.attach.filter (fun x => A x y)).card : ℝ) := by
      intro y
      simp only [d, ind]
      rw [Finset.card_filter]
      push_cast
      rfl
    calc (T₁.card : ℝ) = ∑ y ∈ S.attach, ((T₁.filter (fun e => e.2.1 = y)).card : ℝ) := by
          exact_mod_cast hfib
      _ ≤ ∑ y ∈ S.attach, d y := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          rw [hd y]
          exact_mod_cast hle y hy
  -- Cauchy–Schwarz
  have hcs : (∑ y ∈ S.attach, d y) ^ 2 ≤ n * ∑ y ∈ S.attach, d y ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := S.attach) (f := d)
    rwa [hatt] at this
  have hE : a * n ^ 2 ≤ ∑ y ∈ S.attach, d y := le_trans hdense hsumd
  have hE0 : 0 ≤ a * n ^ 2 := by positivity
  have hsq : (a * n ^ 2) ^ 2 ≤ n * (n * n + n * (n * (c * n))) := by
    calc (a * n ^ 2) ^ 2 ≤ (∑ y ∈ S.attach, d y) ^ 2 := pow_le_pow_left₀ hE0 hE 2
      _ ≤ n * ∑ y ∈ S.attach, d y ^ 2 := hcs
      _ ≤ n * (n * n + n * (n * (c * n))) := mul_le_mul_of_nonneg_left hupper hnpos.le
  -- `(a² - c) n ≤ 1`, contradicting `n > 1 / (a² - c)`
  have hkey : (a ^ 2 - c) * n ≤ 1 := by
    have hn3 : 0 < n ^ 3 := by positivity
    have : n ^ 3 * ((a ^ 2 - c) * n) ≤ n ^ 3 * 1 := by nlinarith
    exact le_of_mul_le_mul_left this hn3
  have : 1 < (a ^ 2 - c) * n := by
    rw [div_lt_iff₀ hgap] at hn1
    linarith
  linarith

end Erdos101Codeg

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R3.H1 := by
  intro η₀ hη
  obtain ⟨N₁, h⟩ := Erdos101Codeg.codeg (α := EuclideanSpace ℝ (Fin 2)) η₀ hη
  refine ⟨N₁, fun S T₁ hN hED hd hc => ?_⟩
  obtain ⟨x₁, x₂, hne, hge⟩ := h S T₁ hN hED hd hc
  refine ⟨x₁, x₂, hne, ?_⟩
  convert hge using 3
  all_goals (ext y; simp only [Finset.mem_filter])
