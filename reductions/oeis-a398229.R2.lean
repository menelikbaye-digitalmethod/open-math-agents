import OMAStatements.S_oeis_a398229

/-!
# Folding binary polynomial continuants

Write a nonzero binary polynomial as a square times its squarefree part.
Folding a continuant word handles squarefree parts of degree at most two by induction
on the degree of the polynomial. For a larger squarefree part, the two hypotheses
supply its initial representation and the operation of adjoining an irreducible square.

Credit to @thehalvo.
-/

namespace OMA.R_oeis_a398229_R2

open Polynomial OMA.S_oeis_a398229

/-- A representation for each squarefree polynomial whose degree is at least three. -/
def H1 : Prop :=
  ∀ s : (ZMod 2)[X], s.Monic → Squarefree s → 3 ≤ s.natDegree →
    ∃ u : List (ZMod 2)[X], (∀ q ∈ u, q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont u = s

/-- Adjoin one irreducible square to a represented polynomial with squarefree part of degree at
least three. -/
def H2 : Prop :=
  ∀ s h p : (ZMod 2)[X], s.Monic → Squarefree s → 3 ≤ s.natDegree → h.Monic → Irreducible p →
    (∃ u : List (ZMod 2)[X], (∀ q ∈ u, q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont u = s * h ^ 2) →
    ∃ v : List (ZMod 2)[X], (∀ q ∈ v, q.natDegree = 1 ∨ q.natDegree = 2) ∧
      cont v = s * (h * p) ^ 2

/-- Reversing a word transposes its continuant matrix. Taking the first entry of the product gives
this bilinear identity. -/
lemma continuant_join (u v : List (ZMod 2)[X]) :
    cont (u.reverse ++ v) = (aux u).1 * (aux v).1 + (aux u).2 * (aux v).2 := by
  induction u generalizing v with
  | nil => simp [cont, aux]
  | cons a u ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih]
    simp only [aux]
    ring

/-- In characteristic two the two mixed terms of the folded continuant cancel. -/
lemma fold_middle (u : List (ZMod 2)[X]) (c : (ZMod 2)[X]) :
    cont (u.reverse ++ c :: u) = c * (cont u) ^ 2 := by
  rw [continuant_join]
  simp only [aux, cont]
  have hz := CharTwo.add_self_eq_zero ((aux u).1 * (aux u).2)
  linear_combination hz

/-- Changing the first quotient from a to a + 1 changes the first continuant from P to P + Q and
preserves the second continuant Q. Joining the changed word to its reversal gives (P + Q)² + Q² = P². -/
lemma fold_square (u : List (ZMod 2)[X])
    (hu : ∀ q ∈ u, q.natDegree = 1 ∨ q.natDegree = 2) :
    ∃ v : List (ZMod 2)[X], (∀ q ∈ v, q.natDegree = 1 ∨ q.natDegree = 2) ∧
      cont v = (cont u) ^ 2 := by
  cases u with
  | nil => exact ⟨[], by simp, by simp [cont, aux]⟩
  | cons a u =>
    have ha := hu a (List.mem_cons_self ..)
    have ha' : (a + 1).natDegree = a.natDegree :=
      natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one]; omega)
    let v := (a + 1) :: u
    have hv : ∀ q ∈ v, q.natDegree = 1 ∨ q.natDegree = 2 := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rwa [ha']
      · exact hu q (List.mem_cons_of_mem _ hq)
    refine ⟨v.reverse ++ v, ?_, ?_⟩
    · simpa [List.mem_append, or_self] using hv
    · rw [continuant_join]
      simp only [v, aux, cont]
      have hz := CharTwo.two_eq_zero (R := (ZMod 2)[X])
      linear_combination ((aux u).1 ^ 2 + (aux u).1 * (a * (aux u).1 + (aux u).2)) * hz

/-- A central quotient represents c times the square. The constant monic factor uses the doubled
word to keep every quotient of positive degree. -/
lemma fold_small_factor (u : List (ZMod 2)[X])
    (hu : ∀ q ∈ u, q.natDegree = 1 ∨ q.natDegree = 2)
    (c : (ZMod 2)[X]) (hc : c.Monic) (hd : c.natDegree ≤ 2) :
    ∃ v : List (ZMod 2)[X], (∀ q ∈ v, q.natDegree = 1 ∨ q.natDegree = 2) ∧
      cont v = c * (cont u) ^ 2 := by
  by_cases h0 : c.natDegree = 0
  · have h1 : c = 1 := hc.natDegree_eq_zero.mp h0
    simpa [h1] using fold_square u hu
  · refine ⟨u.reverse ++ c :: u, ?_, fold_middle u c⟩
    intro q hq
    simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · exact hu q hq
    · omega
    · exact hu q hq

lemma binary_monic {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic := by
  have binary : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact binary f.leadingCoeff (leadingCoeff_ne_zero.mpr hf)

lemma remove_irreducible_square (g : (ZMod 2)[X]) (hg : g.Monic) (hs : ¬ Squarefree g) :
    ∃ p b : (ZMod 2)[X], p.Monic ∧ Irreducible p ∧ b.Monic ∧
      g = b * p ^ 2 ∧ b.natDegree < g.natDegree := by
  rw [squarefree_iff_no_irreducibles hg.ne_zero] at hs
  push Not at hs
  obtain ⟨p, hp, b, h⟩ := hs
  have hpm := binary_monic hp.ne_zero
  have hb := (hpm.mul hpm).of_mul_monic_left (h ▸ hg)
  refine ⟨p, b, hpm, hp, hb, ?_, ?_⟩
  · rw [h]
    ring
  · rw [h, (hpm.mul hpm).natDegree_mul hb, hpm.natDegree_mul hpm]
    have := Irreducible.natDegree_pos hp
    omega

lemma squarefree_decomposition (g : (ZMod 2)[X]) (hg : g.Monic) :
    ∃ s u : (ZMod 2)[X], s.Monic ∧ Squarefree s ∧ u.Monic ∧ g = s * u ^ 2 := by
  induction hdegree : g.natDegree using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases hs : Squarefree g
    · exact ⟨g, 1, hg, hs, monic_one, by simp⟩
    · obtain ⟨p, b, hp, _, hb, heq, hlt⟩ := remove_irreducible_square g hg hs
      obtain ⟨s, u, hsm, hsf, hum, hu⟩ := ih b.natDegree (by omega) b hb rfl
      refine ⟨s, u * p, hsm, hsf, hum.mul hp, ?_⟩
      rw [heq, hu]
      ring

/-- For a fixed squarefree part, remove one irreducible factor of the square root at each
induction step. -/
lemma represent_large_squarefree_part (h₁ : H1) (h₂ : H2) (s : (ZMod 2)[X]) (hs : s.Monic)
    (hf : Squarefree s) (hd : 3 ≤ s.natDegree) (u : (ZMod 2)[X]) (hu : u.Monic) :
    ∃ v : List (ZMod 2)[X], (∀ q ∈ v, q.natDegree = 1 ∨ q.natDegree = 2) ∧
      cont v = s * u ^ 2 := by
  induction hdegree : u.natDegree using Nat.strong_induction_on generalizing u with
  | h n ih =>
    by_cases hunit : IsUnit u
    · simpa [hu.eq_one_of_isUnit hunit] using h₁ s hs hf hd
    · obtain ⟨p, hp, hpi, b, heq⟩ := exists_monic_irreducible_factor u hunit
      have hb := hp.of_mul_monic_left (heq ▸ hu)
      have hlt : b.natDegree < n := by
        rw [← hdegree, heq, hp.natDegree_mul hb]
        have := Irreducible.natDegree_pos hpi
        omega
      have hprev := ih b.natDegree hlt b hb rfl
      simpa only [heq, mul_comm b p] using h₂ s b p hs hf hd hb hpi hprev

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398229.main := by
  intro h₁ h₂ g hg
  induction hdegree : g.natDegree using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases hz : g.natDegree = 0
    · exact ⟨[], by simp, by simp [cont, aux, hg.natDegree_eq_zero.mp hz]⟩
    obtain ⟨s, u, hs, hf, hu, heq⟩ := squarefree_decomposition g hg
    by_cases hd : 3 ≤ s.natDegree
    · rw [heq]
      exact represent_large_squarefree_part h₁ h₂ s hs hf hd u hu
    · have hn : g.natDegree = s.natDegree + 2 * u.natDegree := by
        rw [heq, hs.natDegree_mul (hu.pow 2), natDegree_pow]
      obtain ⟨v, hv, hvu⟩ := ih u.natDegree (by omega) u hu rfl
      rw [heq, ← hvu]
      exact fold_small_factor v hv s hs (by omega)

end OMA.R_oeis_a398229_R2
