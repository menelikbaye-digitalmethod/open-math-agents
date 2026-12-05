import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R1.H2.R2 of step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R1.H2
-- Credit:
--   * @itsrainingmani (PR #57490): imported minimum-degree inverse incidence target.
--   * @proxical (PR #73549): earlier projection-strip formulation for context.
--   * Gemini 4 Neon (initial proof8 trial): connected active component extraction,
--     exact degree carryover, pair-line injectivity, and part-size balance inequalities.
--   * Quantitative shortest-path diameter < 3/(2τ) bound and high-density (τ ≥ 1/4)
--     part-size < 2τm and common-neighbor diameter-2 normal form proved below.

/-! Quantitative graph-diameter and high-density common-neighbor normal form for
minimum-degree tripartite collinearity systems. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- High-density (`τ ≥ 1/4`) inverse incidence theorem on an active tripartite system
in common-neighbor (diameter at most 2) normal form. -/
def H1 : Prop :=
  ∀ τ : ℝ, 1 / 4 ≤ τ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  N ≤ (W1 ∪ W2 ∪ W3).card →
  NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
  ∀ U : Finset (ℝ² × ℝ² × ℝ²), U.Nonempty →
  (∀ e ∈ U, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
  (U : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
  (∀ p ∈ W1 ∪ W2 ∪ W3,
    τ * (W1 ∪ W2 ∪ W3).card ≤ (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card) →
  τ * (W1 ∪ W2 ∪ W3).card ≤ W1.card →
  τ * (W1 ∪ W2 ∪ W3).card ≤ W2.card →
  τ * (W1 ∪ W2 ∪ W3).card ≤ W3.card →
  (W1.card : ℝ) < 2 * τ * (W1 ∪ W2 ∪ W3).card →
  (W2.card : ℝ) < 2 * τ * (W1 ∪ W2 ∪ W3).card →
  (W3.card : ℝ) < 2 * τ * (W1 ∪ W2 ∪ W3).card →
  U.card ≤ W1.card * W2.card →
  U.card ≤ W1.card * W3.card →
  U.card ≤ W2.card * W3.card →
  τ * (W1 ∪ W2 ∪ W3).card * W1.card ≤ U.card →
  τ * (W1 ∪ W2 ∪ W3).card * W2.card ≤ U.card →
  τ * (W1 ∪ W2 ∪ W3).card * W3.card ≤ U.card →
  (let adj : ℝ² → ℝ² → Prop := fun x y =>
      x ≠ y ∧ ∃ e ∈ U,
        x ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) ∧ y ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²);
    (∀ x ∈ W1 ∪ W2 ∪ W3, ∀ W : Finset ℝ²,
      (W = W1 ∨ W = W2 ∨ W = W3) → x ∉ W →
      τ * (W1 ∪ W2 ∪ W3).card ≤ (W.filter fun y => adj x y).card) →
    (∀ x ∈ W1 ∪ W2 ∪ W3, ∀ y ∈ W1 ∪ W2 ∪ W3,
      ∃ z ∈ W1 ∪ W2 ∪ W3, adj x z ∧ adj z y) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
    ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card)

/-- Low-density (`0 < τ < 1/4`) inverse incidence theorem on a connected active tripartite
system of graph diameter at most `⌈3 / (2τ)⌉₊`. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 / 4 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  N ≤ (W1 ∪ W2 ∪ W3).card →
  NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
  ∀ U : Finset (ℝ² × ℝ² × ℝ²), U.Nonempty →
  (∀ e ∈ U, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
  (U : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
  (∀ p ∈ W1 ∪ W2 ∪ W3,
    τ * (W1 ∪ W2 ∪ W3).card ≤ (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card) →
  τ * (W1 ∪ W2 ∪ W3).card ≤ W1.card →
  τ * (W1 ∪ W2 ∪ W3).card ≤ W2.card →
  τ * (W1 ∪ W2 ∪ W3).card ≤ W3.card →
  U.card ≤ W1.card * W2.card →
  U.card ≤ W1.card * W3.card →
  U.card ≤ W2.card * W3.card →
  τ * (W1 ∪ W2 ∪ W3).card * W1.card ≤ U.card →
  τ * (W1 ∪ W2 ∪ W3).card * W2.card ≤ U.card →
  τ * (W1 ∪ W2 ∪ W3).card * W3.card ≤ U.card →
  (let adj : ℝ² → ℝ² → Prop := fun x y =>
      x ≠ y ∧ ∃ e ∈ U,
        x ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) ∧ y ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²);
    (∀ x ∈ W1 ∪ W2 ∪ W3, ∀ W : Finset ℝ²,
      (W = W1 ∨ W = W2 ∨ W = W3) → x ∉ W →
      τ * (W1 ∪ W2 ∪ W3).card ≤ (W.filter fun y => adj x y).card) →
    (∀ x ∈ W1 ∪ W2 ∪ W3, ∀ y ∈ W1 ∪ W2 ∪ W3,
      ∃ L ≤ Nat.ceil (3 / (2 * τ)), ∃ γ : Fin (L + 1) → ℝ²,
        γ 0 = x ∧ γ (Fin.last L) = y ∧
        (∀ i : Fin (L + 1), γ i ∈ W1 ∪ W2 ∪ W3) ∧
        (∀ i : Fin L, adj (γ i.castSucc) (γ i.succ))) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
    ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card)

/- ### Part 1: Finite graph diameter and high-density common-neighbor lemmas -/

/-- Splicing a shorter subwalk `δ` of length `s` (`i₁ + s < i₂ ≤ L`) into an `ℕ`-indexed walk `γ`
produces a strictly shorter walk between the same endpoints. -/
lemma walk_splice_nat
    {V : Finset ℝ²} {adj : ℝ² → ℝ² → Prop} {x y : ℝ²}
    {L : ℕ} {γ : ℕ → ℝ²}
    (h0 : γ 0 = x) (hlast : γ L = y)
    (hmem : ∀ i ≤ L, γ i ∈ V)
    (hadj : ∀ i < L, adj (γ i) (γ (i + 1)))
    {i₁ i₂ s : ℕ} (hi_lt : i₁ + s < i₂) (hi₂ : i₂ ≤ L)
    {δ : ℕ → ℝ²}
    (hδ0 : δ 0 = γ i₁)
    (hδlast : δ s = γ i₂)
    (hδmem : ∀ j ≤ s, δ j ∈ V)
    (hδadj : ∀ j < s, adj (δ j) (δ (j + 1))) :
    ∃ L' < L, ∃ γ' : ℕ → ℝ²,
      γ' 0 = x ∧ γ' L' = y ∧
      (∀ j ≤ L', γ' j ∈ V) ∧
      (∀ j < L', adj (γ' j) (γ' (j + 1))) := by
  let L' : ℕ := i₁ + s + (L - i₂)
  have hL'_def : L' = i₁ + s + (L - i₂) := rfl
  have hL'_lt : L' < L := by omega
  let γ' : ℕ → ℝ² := fun j =>
    if j ≤ i₁ then γ j
    else if j ≤ i₁ + s then δ (j - i₁)
    else γ (j - i₁ - s + i₂)
  have hγ'_apply : ∀ j, γ' j =
      if j ≤ i₁ then γ j
      else if j ≤ i₁ + s then δ (j - i₁)
      else γ (j - i₁ - s + i₂) := fun _ => rfl
  refine ⟨L', hL'_lt, γ', ?_, ?_, ?_, ?_⟩
  · rw [hγ'_apply, if_pos (Nat.zero_le i₁)]
    exact h0
  · rw [hγ'_apply]
    by_cases h1 : L' ≤ i₁
    · rw [if_pos h1]
      have hs0 : s = 0 := by omega
      have hL'_eq : L' = i₁ := by omega
      have hi₂_eq : i₂ = L := by omega
      calc γ L' = γ i₁ := congrArg γ hL'_eq
        _ = δ 0 := hδ0.symm
        _ = δ s := congrArg δ hs0.symm
        _ = γ i₂ := hδlast
        _ = γ L := congrArg γ hi₂_eq
        _ = y := hlast
    · rw [if_neg h1]
      by_cases h2 : L' ≤ i₁ + s
      · rw [if_pos h2]
        have hsub_eq : L' - i₁ = s := by omega
        have hi₂_eq : i₂ = L := by omega
        calc δ (L' - i₁) = δ s := congrArg δ hsub_eq
          _ = γ i₂ := hδlast
          _ = γ L := congrArg γ hi₂_eq
          _ = y := hlast
      · rw [if_neg h2]
        have hidx_eq : L' - i₁ - s + i₂ = L := by omega
        calc γ (L' - i₁ - s + i₂) = γ L := congrArg γ hidx_eq
          _ = y := hlast
  · intro j hj
    rw [hγ'_apply]
    by_cases h1 : j ≤ i₁
    · rw [if_pos h1]
      exact hmem j (by omega)
    · rw [if_neg h1]
      by_cases h2 : j ≤ i₁ + s
      · rw [if_pos h2]
        exact hδmem (j - i₁) (by omega)
      · rw [if_neg h2]
        exact hmem (j - i₁ - s + i₂) (by omega)
  · intro j hj
    rw [hγ'_apply j, hγ'_apply (j + 1)]
    by_cases hc1 : j < i₁
    · rw [if_pos (by omega : j ≤ i₁), if_pos (by omega : j + 1 ≤ i₁)]
      exact hadj j (by omega)
    · by_cases hc2 : j = i₁
      · by_cases hs0 : s = 0
        · rw [if_pos (by omega : j ≤ i₁),
            if_neg (by omega : ¬ j + 1 ≤ i₁), if_neg (by omega : ¬ j + 1 ≤ i₁ + s)]
          have he1 : γ j = γ i₂ := by
            calc γ j = γ i₁ := congrArg γ hc2
              _ = δ 0 := hδ0.symm
              _ = δ s := congrArg δ hs0.symm
              _ = γ i₂ := hδlast
          have he2 : γ (j + 1 - i₁ - s + i₂) = γ (i₂ + 1) := congrArg γ (by omega)
          rw [he1, he2]
          exact hadj i₂ (by omega)
        · rw [if_pos (by omega : j ≤ i₁),
            if_neg (by omega : ¬ j + 1 ≤ i₁), if_pos (by omega : j + 1 ≤ i₁ + s)]
          have he1 : γ j = δ 0 := (congrArg γ hc2).trans hδ0.symm
          have he2 : δ (j + 1 - i₁) = δ (0 + 1) := congrArg δ (by omega)
          rw [he1, he2]
          exact hδadj 0 (by omega)
      · by_cases hc3 : j < i₁ + s
        · rw [if_neg (by omega : ¬ j ≤ i₁), if_pos (by omega : j ≤ i₁ + s),
            if_neg (by omega : ¬ j + 1 ≤ i₁), if_pos (by omega : j + 1 ≤ i₁ + s)]
          have he2 : δ (j + 1 - i₁) = δ ((j - i₁) + 1) := congrArg δ (by omega)
          rw [he2]
          exact hδadj (j - i₁) (by omega)
        · by_cases hc4 : j = i₁ + s
          · rw [if_neg (by omega : ¬ j ≤ i₁), if_pos (by omega : j ≤ i₁ + s),
              if_neg (by omega : ¬ j + 1 ≤ i₁), if_neg (by omega : ¬ j + 1 ≤ i₁ + s)]
            have he1 : δ (j - i₁) = γ i₂ :=
              (congrArg δ (by omega : j - i₁ = s)).trans hδlast
            have he2 : γ (j + 1 - i₁ - s + i₂) = γ (i₂ + 1) := congrArg γ (by omega)
            rw [he1, he2]
            exact hadj i₂ (by omega)
          · rw [if_neg (by omega : ¬ j ≤ i₁), if_neg (by omega : ¬ j ≤ i₁ + s),
              if_neg (by omega : ¬ j + 1 ≤ i₁), if_neg (by omega : ¬ j + 1 ≤ i₁ + s)]
            have he2 : γ (j + 1 - i₁ - s + i₂) = γ ((j - i₁ - s + i₂) + 1) :=
              congrArg γ (by omega)
            rw [he2]
            exact hadj (j - i₁ - s + i₂) (by omega)

/-- Overlapping closed neighborhoods at indices `i₁ + 3 ≤ i₂` shortcut a walk of length `L`. -/
lemma walk_shortcut_two_nat
    {V : Finset ℝ²} {adj : ℝ² → ℝ² → Prop}
    (hsym : ∀ ⦃a b : ℝ²⦄, adj a b → adj b a)
    {x y : ℝ²} {L : ℕ} {γ : ℕ → ℝ²}
    (h0 : γ 0 = x) (hlast : γ L = y)
    (hmem : ∀ i ≤ L, γ i ∈ V)
    (hadj : ∀ i < L, adj (γ i) (γ (i + 1)))
    {i₁ i₂ : ℕ} (hi_gap : i₁ + 3 ≤ i₂) (hi₂ : i₂ ≤ L)
    {z : ℝ²} (hzV : z ∈ V)
    (hz1 : z = γ i₁ ∨ adj (γ i₁) z)
    (hz2 : z = γ i₂ ∨ adj (γ i₂) z) :
    ∃ L' < L, ∃ γ' : ℕ → ℝ²,
      γ' 0 = x ∧ γ' L' = y ∧
      (∀ j ≤ L', γ' j ∈ V) ∧
      (∀ j < L', adj (γ' j) (γ' (j + 1))) := by
  have ha : γ i₁ ∈ V := hmem i₁ (by omega)
  have hb : γ i₂ ∈ V := hmem i₂ hi₂
  rcases hz1 with hza | hadj_az <;> rcases hz2 with hzb | hadj_bz
  · refine walk_splice_nat h0 hlast hmem hadj (i₁ := i₁) (i₂ := i₂) (s := 0)
      (by omega) hi₂ (δ := fun _ => γ i₁) rfl (hza.symm.trans hzb) (fun _ _ => ha) ?_
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · have hadj_ab : adj (γ i₁) (γ i₂) := by
      rw [← hza]
      exact hsym hadj_bz
    refine walk_splice_nat h0 hlast hmem hadj (i₁ := i₁) (i₂ := i₂) (s := 1)
      (by omega) hi₂ (δ := fun t => if t = 0 then γ i₁ else γ i₂)
      (if_pos rfl) (if_neg (by omega)) ?_ ?_
    · intro j _
      by_cases hj0 : j = 0
      · rw [if_pos hj0]; exact ha
      · rw [if_neg hj0]; exact hb
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      change adj (if 0 = 0 then γ i₁ else γ i₂) (if 1 = 0 then γ i₁ else γ i₂)
      rw [if_pos (rfl : 0 = 0), if_neg (by omega : ¬ 1 = 0)]
      exact hadj_ab
  · have hadj_ab : adj (γ i₁) (γ i₂) := by
      rw [← hzb]
      exact hadj_az
    refine walk_splice_nat h0 hlast hmem hadj (i₁ := i₁) (i₂ := i₂) (s := 1)
      (by omega) hi₂ (δ := fun t => if t = 0 then γ i₁ else γ i₂)
      (if_pos rfl) (if_neg (by omega)) ?_ ?_
    · intro j _
      by_cases hj0 : j = 0
      · rw [if_pos hj0]; exact ha
      · rw [if_neg hj0]; exact hb
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      change adj (if 0 = 0 then γ i₁ else γ i₂) (if 1 = 0 then γ i₁ else γ i₂)
      rw [if_pos (rfl : 0 = 0), if_neg (by omega : ¬ 1 = 0)]
      exact hadj_ab
  · have hadj_zb : adj z (γ i₂) := hsym hadj_bz
    refine walk_splice_nat h0 hlast hmem hadj (i₁ := i₁) (i₂ := i₂) (s := 2)
      (by omega) hi₂ (δ := fun t => if t = 0 then γ i₁ else if t = 1 then z else γ i₂)
      (if_pos rfl)
      (by rw [if_neg (by omega : ¬ 2 = 0), if_neg (by omega : ¬ 2 = 1)])
      ?_ ?_
    · intro j _
      by_cases hj0 : j = 0
      · rw [if_pos hj0]; exact ha
      · rw [if_neg hj0]
        by_cases hj1 : j = 1
        · rw [if_pos hj1]; exact hzV
        · rw [if_neg hj1]; exact hb
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        change adj (if 0 = 0 then γ i₁ else if 0 = 1 then z else γ i₂)
          (if 1 = 0 then γ i₁ else if 1 = 1 then z else γ i₂)
        rw [if_pos (rfl : 0 = 0), if_neg (by omega : ¬ 1 = 0), if_pos (rfl : 1 = 1)]
        exact hadj_az
      · have hj1 : j = 1 := by omega
        subst hj1
        change adj (if 1 = 0 then γ i₁ else if 1 = 1 then z else γ i₂)
          (if 2 = 0 then γ i₁ else if 2 = 1 then z else γ i₂)
        rw [if_neg (by omega : ¬ 1 = 0), if_pos (rfl : 1 = 1),
          if_neg (by omega : ¬ 2 = 0), if_neg (by omega : ¬ 2 = 1)]
        exact hadj_zb

/-- Finite graph diameter lemma: if every vertex in `V` (`|V| = m > 0`) has a closed neighborhood
subset `Ncl x ⊆ V` of size at least `1 + 2τm`, then any connected pair in `V` is joined by a
shortest path of length `L < 3 / (2τ)`, hence `L ≤ ⌈3 / (2τ)⌉₊`. -/
lemma shortest_path_diameter_lt
    {τ : ℝ} (hτ : 0 < τ)
    {V : Finset ℝ²} (hV : V.Nonempty)
    {adj : ℝ² → ℝ² → Prop}
    (hsym : ∀ ⦃a b : ℝ²⦄, adj a b → adj b a)
    {Ncl : ℝ² → Finset ℝ²}
    (hNcl_sub : ∀ x ∈ V, Ncl x ⊆ V)
    (hNcl_adj : ∀ x ∈ V, ∀ z ∈ Ncl x, z = x ∨ adj x z)
    (hNcl_card : ∀ x ∈ V, 1 + 2 * τ * (V.card : ℝ) ≤ ((Ncl x).card : ℝ))
    {x y : ℝ²}
    (hconn : ∃ L : ℕ, ∃ γ : ℕ → ℝ²,
      γ 0 = x ∧ γ L = y ∧
      (∀ i ≤ L, γ i ∈ V) ∧
      (∀ i < L, adj (γ i) (γ (i + 1)))) :
    ∃ L : ℕ, (L : ℝ) < 3 / (2 * τ) ∧ L ≤ Nat.ceil (3 / (2 * τ)) ∧
      ∃ γ : Fin (L + 1) → ℝ²,
        γ 0 = x ∧ γ (Fin.last L) = y ∧
        (∀ i : Fin (L + 1), γ i ∈ V) ∧
        (∀ i : Fin L, adj (γ i.castSucc) (γ i.succ)) := by
  let WalkOfLen : ℕ → Prop := fun L =>
    ∃ γ : ℕ → ℝ²,
      γ 0 = x ∧ γ L = y ∧
      (∀ i ≤ L, γ i ∈ V) ∧
      (∀ i < L, adj (γ i) (γ (i + 1)))
  have hex_min : ∀ B : ℕ, (∃ L ≤ B, WalkOfLen L) →
      ∃ L : ℕ, WalkOfLen L ∧ ∀ L' < L, ¬ WalkOfLen L' := by
    intro B
    induction B with
    | zero =>
      rintro ⟨L, hL0, hWL⟩
      have hzero : L = 0 := by omega
      subst hzero
      exact ⟨0, hWL, fun L' hlt => absurd hlt (Nat.not_lt_zero L')⟩
    | succ B ih =>
      rintro ⟨L, hLB, hWL⟩
      by_cases hex : ∃ L' ≤ B, WalkOfLen L'
      · exact ih hex
      · refine ⟨L, hWL, fun L' hlt hWL' => hex ⟨L', by omega, hWL'⟩⟩
  obtain ⟨B₀, hWB₀⟩ := hconn
  obtain ⟨L, ⟨γ, h0, hlast, hmem, hadj⟩, hmin⟩ := hex_min B₀ ⟨B₀, le_rfl, hWB₀⟩
  let K : ℕ := L / 3
  have hK_def : K = L / 3 := rfl
  have hL_le_nat : L ≤ 3 * (K + 1) := by omega
  let S : ℕ → Finset ℝ² := fun k => Ncl (γ (3 * k))
  have hdisj : ((Finset.range (K + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
    intro k₁ hk₁ k₂ hk₂ hne
    have hk₁_lt : k₁ < K + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hk₁)
    have hk₂_lt : k₂ < K + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hk₂)
    have h3k₁ : 3 * k₁ ≤ L := by omega
    have h3k₂ : 3 * k₂ ≤ L := by omega
    refine Finset.disjoint_left.mpr (fun z hz1 hz2 => ?_)
    have hzV : z ∈ V := hNcl_sub (γ (3 * k₁)) (hmem (3 * k₁) h3k₁) hz1
    have hz1' : z = γ (3 * k₁) ∨ adj (γ (3 * k₁)) z :=
      hNcl_adj (γ (3 * k₁)) (hmem (3 * k₁) h3k₁) z hz1
    have hz2' : z = γ (3 * k₂) ∨ adj (γ (3 * k₂)) z :=
      hNcl_adj (γ (3 * k₂)) (hmem (3 * k₂) h3k₂) z hz2
    by_cases hlt : k₁ < k₂
    · obtain ⟨L', hL'lt, γ', hγ'⟩ :=
        walk_shortcut_two_nat hsym h0 hlast hmem hadj
          (by omega : 3 * k₁ + 3 ≤ 3 * k₂) h3k₂ hzV hz1' hz2'
      exact hmin L' hL'lt ⟨γ', hγ'⟩
    · obtain ⟨L', hL'lt, γ', hγ'⟩ :=
        walk_shortcut_two_nat hsym h0 hlast hmem hadj
          (by omega : 3 * k₂ + 3 ≤ 3 * k₁) h3k₁ hzV hz2' hz1'
      exact hmin L' hL'lt ⟨γ', hγ'⟩
  have hsub : (Finset.range (K + 1)).biUnion S ⊆ V := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hz
    have hk_lt : k < K + 1 := Finset.mem_range.mp hk
    exact hNcl_sub (γ (3 * k)) (hmem (3 * k) (by omega)) hzk
  have hcard_nat : (Finset.range (K + 1)).sum (fun k => (S k).card) ≤ V.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hcard_real : (Finset.range (K + 1)).sum (fun k => ((S k).card : ℝ)) ≤ (V.card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hcard_nat
  have hterm_ge : ∀ k ∈ Finset.range (K + 1),
      1 + 2 * τ * (V.card : ℝ) ≤ ((S k).card : ℝ) := by
    intro k hk
    have hk_lt : k < K + 1 := Finset.mem_range.mp hk
    exact hNcl_card (γ (3 * k)) (hmem (3 * k) (by omega))
  have hsum_ineq : ((K + 1 : ℕ) : ℝ) * (1 + 2 * τ * (V.card : ℝ)) ≤ (V.card : ℝ) := by
    have h1 := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact le_trans h1 hcard_real
  have hm_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hLK : (L : ℝ) ≤ 3 * ((K + 1 : ℕ) : ℝ) := by
    have h1 : (L : ℝ) ≤ ((3 * (K + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hL_le_nat
    rw [Nat.cast_mul] at h1
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at h1
    exact h1
  have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
    have h1 : ((1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega : 1 ≤ K + 1)
    rw [Nat.cast_one] at h1
    exact h1
  have hKu : ((K + 1 : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ) * (2 * τ * (V.card : ℝ)) ≤ (V.card : ℝ) := by
    linarith [show ((K + 1 : ℕ) : ℝ) * (1 + 2 * τ * (V.card : ℝ)) =
      ((K + 1 : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ) * (2 * τ * (V.card : ℝ)) by ring]
  have hprod : ((L : ℝ) * (2 * τ)) * (V.card : ℝ) < 3 * (V.card : ℝ) := by
    calc ((L : ℝ) * (2 * τ)) * (V.card : ℝ)
        = (L : ℝ) * (2 * τ * (V.card : ℝ)) := by ring
      _ ≤ (3 * ((K + 1 : ℕ) : ℝ)) * (2 * τ * (V.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hLK (mul_nonneg (by linarith) (le_of_lt hm_pos))
      _ = 3 * (((K + 1 : ℕ) : ℝ) * (2 * τ * (V.card : ℝ))) := by ring
      _ < 3 * (V.card : ℝ) := by linarith
  have hL_mul_lt : (L : ℝ) * (2 * τ) < 3 := by
    by_contra hge
    have hmul := mul_le_mul_of_nonneg_right (not_lt.mp hge) (le_of_lt hm_pos)
    linarith
  have h2τ : 0 < 2 * τ := by linarith
  have hL_lt : (L : ℝ) < 3 / (2 * τ) := by
    by_contra hge
    have hmul := mul_le_mul_of_nonneg_right (not_lt.mp hge) (le_of_lt h2τ)
    rw [div_mul_cancel₀ (3 : ℝ) (ne_of_gt h2τ)] at hmul
    linarith
  have hL_ceil : L ≤ Nat.ceil (3 / (2 * τ)) := by
    have hlt_cast : (L : ℝ) < ((Nat.ceil (3 / (2 * τ)) : ℕ) : ℝ) :=
      lt_of_lt_of_le hL_lt (Nat.le_ceil (3 / (2 * τ)))
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt_cast)
  let γFin : Fin (L + 1) → ℝ² := fun i => γ i.1
  refine ⟨L, hL_lt, hL_ceil, γFin, ?_, ?_, ?_, ?_⟩
  · have h0v : (0 : Fin (L + 1)).1 = 0 := by simp
    change γ (0 : Fin (L + 1)).1 = x
    rw [h0v]
    exact h0
  · have hlv : (Fin.last L).1 = L := by simp
    change γ (Fin.last L).1 = y
    rw [hlv]
    exact hlast
  · intro i
    exact hmem i.1 (Nat.le_of_lt_succ i.2)
  · intro i
    have hcs : i.castSucc.1 = i.1 := by simp
    have hsu : i.succ.1 = i.1 + 1 := by simp
    change adj (γ i.castSucc.1) (γ i.succ.1)
    rw [hcs, hsu]
    exact hadj i.1 i.2

/-- High-density (`τ ≥ 1/4`, including the exact boundary `τ = 1/4`) part-size bound:
if `v + w₂ + w₃ = m > 0` (`w₂, w₃ ≥ 0`) and `τ m v ≤ w₂ w₃`, then `v < 2 τ m`. -/
lemma high_density_part_lt
    {τ m v w₂ w₃ : ℝ}
    (hτ : 1 / 4 ≤ τ) (hm : 0 < m)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : v + w₂ + w₃ = m)
    (hinc : τ * m * v ≤ w₂ * w₃) :
    v < 2 * τ * m := by
  by_contra hnot
  have hv_ge : 2 * τ * m ≤ v := not_lt.mp hnot
  have hv_half : m / 2 ≤ v := by
    have h1 := mul_le_mul_of_nonneg_right hτ (by linarith : (0 : ℝ) ≤ 2 * m)
    linarith [show (1 / 4 : ℝ) * (2 * m) = m / 2 by ring,
      show τ * (2 * m) = 2 * τ * m by ring]
  have hτm_ge : 1 / 4 * m ≤ τ * m := mul_le_mul_of_nonneg_right hτ (le_of_lt hm)
  have hlow : m ^ 2 / 8 ≤ τ * m * v := by
    calc m ^ 2 / 8 = (1 / 4 * m) * (m / 2) := by ring
      _ ≤ (τ * m) * (m / 2) := mul_le_mul_of_nonneg_right hτm_ge (by linarith)
      _ ≤ (τ * m) * v := mul_le_mul_of_nonneg_left hv_half (by linarith)
      _ = τ * m * v := by ring
  have hprod_hi : w₂ * w₃ ≤ m ^ 2 / 16 := by
    have hdiff_nonneg : 0 ≤ (m / 2 - (w₂ + w₃)) * (m / 2 + (w₂ + w₃)) :=
      mul_nonneg (by linarith) (by linarith)
    have hsq_nonneg : 0 ≤ (w₂ - w₃) ^ 2 := sq_nonneg (w₂ - w₃)
    have hident :
        m ^ 2 / 4 - 4 * (w₂ * w₃) =
          (m / 2 - (w₂ + w₃)) * (m / 2 + (w₂ + w₃)) + (w₂ - w₃) ^ 2 := by ring
    linarith
  have hm_sq_pos : 0 < m ^ 2 := by
    have h1 : 0 < m * m := mul_pos hm hm
    linarith [show m * m = m ^ 2 by ring]
  linarith

/-- High-density common-neighbor lemma: if each of `V1, V2, V3` has size strictly below
`2 τ m` and every vertex has at least `τ m` neighbors in each other part, then every
two vertices in `V1 ∪ V2 ∪ V3` share a common neighbor (giving diameter at most 2). -/
lemma high_density_common_neighbor
    {τ : ℝ} {V1 V2 V3 : Finset ℝ²}
    (h12 : Disjoint V1 V2) (h13 : Disjoint V1 V3) (h23 : Disjoint V2 V3)
    (h1_lt : (V1.card : ℝ) < 2 * τ * ((V1 ∪ V2 ∪ V3).card : ℝ))
    (h2_lt : (V2.card : ℝ) < 2 * τ * ((V1 ∪ V2 ∪ V3).card : ℝ))
    (h3_lt : (V3.card : ℝ) < 2 * τ * ((V1 ∪ V2 ∪ V3).card : ℝ))
    {adj : ℝ² → ℝ² → Prop}
    (hsym : ∀ ⦃a b : ℝ²⦄, adj a b → adj b a)
    {N : ℝ² → Finset ℝ² → Finset ℝ²}
    (hN_sub : ∀ x W, N x W ⊆ W)
    (hN_adj : ∀ x W z, z ∈ N x W → adj x z)
    (hN_card : ∀ x ∈ V1 ∪ V2 ∪ V3, ∀ W : Finset ℝ²,
      (W = V1 ∨ W = V2 ∨ W = V3) → x ∉ W →
      τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ ((N x W).card : ℝ))
    {x y : ℝ²} (hx : x ∈ V1 ∪ V2 ∪ V3) (hy : y ∈ V1 ∪ V2 ∪ V3) :
    ∃ z ∈ V1 ∪ V2 ∪ V3, adj x z ∧ adj z y := by
  have hthird : ∃ W : Finset ℝ², (W = V1 ∨ W = V2 ∨ W = V3) ∧ x ∉ W ∧ y ∉ W := by
    have hx' : (x ∈ V1 ∨ x ∈ V2) ∨ x ∈ V3 := by simpa only [Finset.mem_union] using hx
    have hy' : (y ∈ V1 ∨ y ∈ V2) ∨ y ∈ V3 := by simpa only [Finset.mem_union] using hy
    rcases hx' with (hx1 | hx2) | hx3 <;> rcases hy' with (hy1 | hy2) | hy3
    · exact ⟨V2, Or.inr (Or.inl rfl), Finset.disjoint_left.mp h12 hx1, Finset.disjoint_left.mp h12 hy1⟩
    · exact ⟨V3, Or.inr (Or.inr rfl), Finset.disjoint_left.mp h13 hx1, Finset.disjoint_left.mp h23 hy2⟩
    · exact ⟨V2, Or.inr (Or.inl rfl), Finset.disjoint_left.mp h12 hx1, Finset.disjoint_left.mp h23.symm hy3⟩
    · exact ⟨V3, Or.inr (Or.inr rfl), Finset.disjoint_left.mp h23 hx2, Finset.disjoint_left.mp h13 hy1⟩
    · exact ⟨V1, Or.inl rfl, Finset.disjoint_left.mp h12.symm hx2, Finset.disjoint_left.mp h12.symm hy2⟩
    · exact ⟨V1, Or.inl rfl, Finset.disjoint_left.mp h12.symm hx2, Finset.disjoint_left.mp h13.symm hy3⟩
    · exact ⟨V2, Or.inr (Or.inl rfl), Finset.disjoint_left.mp h23.symm hx3, Finset.disjoint_left.mp h12 hy1⟩
    · exact ⟨V1, Or.inl rfl, Finset.disjoint_left.mp h13.symm hx3, Finset.disjoint_left.mp h12.symm hy2⟩
    · exact ⟨V1, Or.inl rfl, Finset.disjoint_left.mp h13.symm hx3, Finset.disjoint_left.mp h13.symm hy3⟩
  obtain ⟨W, hW_choice, hxW, hyW⟩ := hthird
  let Nx : Finset ℝ² := N x W
  let Ny : Finset ℝ² := N y W
  have hNx : τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ (Nx.card : ℝ) := hN_card x hx W hW_choice hxW
  have hNy : τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ (Ny.card : ℝ) := hN_card y hy W hW_choice hyW
  have hW_lt : (W.card : ℝ) < 2 * τ * ((V1 ∪ V2 ∪ V3).card : ℝ) := by
    rcases hW_choice with hW_eq | hW_eq | hW_eq
    · rw [hW_eq]; exact h1_lt
    · rw [hW_eq]; exact h2_lt
    · rw [hW_eq]; exact h3_lt
  have hW_sub : W ⊆ V1 ∪ V2 ∪ V3 := by
    rcases hW_choice with hW_eq | hW_eq | hW_eq
    · rw [hW_eq]
      intro z hz
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl hz)
    · rw [hW_eq]
      intro z hz
      simp only [Finset.mem_union]
      exact Or.inl (Or.inr hz)
    · rw [hW_eq]
      intro z hz
      simp only [Finset.mem_union]
      exact Or.inr hz
  have hmeet : ∃ z ∈ W, adj x z ∧ adj y z := by
    by_contra hno
    have hdisj : Disjoint Nx Ny := by
      refine Finset.disjoint_left.mpr (fun z hz1 hz2 => ?_)
      exact hno ⟨z, hN_sub x W hz1, hN_adj x W z hz1, hN_adj y W z hz2⟩
    have hunion_sub : Nx ∪ Ny ⊆ W :=
      Finset.union_subset (hN_sub x W) (hN_sub y W)
    have hcard_nat : Nx.card + Ny.card ≤ W.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion_sub
    have hcard_real : (Nx.card : ℝ) + (Ny.card : ℝ) ≤ (W.card : ℝ) := by
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr hcard_nat
    linarith
  obtain ⟨z, hzW, hxz, hyz⟩ := hmeet
  exact ⟨z, hW_sub hzW, hxz, hsym hyz⟩

/- ### Part 2: Affine pair-line uniqueness, counting, and active component extraction -/

/-- Elements in disjoint finsets are distinct. -/
lemma ne_of_disjoint {α : Type*} {s t : Finset α} (h : Disjoint s t)
    {a b : α} (ha : a ∈ s) (hb : b ∈ t) : a ≠ b := by
  intro hab
  rw [hab] at ha
  exact Finset.disjoint_left.mp h ha hb

/-- First element membership in a three-element finset. -/
lemma mem_triple_first (a b c : ℝ²) : a ∈ ({a, b, c} : Finset ℝ²) :=
  Finset.mem_insert_self a {b, c}

/-- Second element membership in a three-element finset. -/
lemma mem_triple_second (a b c : ℝ²) : b ∈ ({a, b, c} : Finset ℝ²) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})

/-- Third element membership in a three-element finset. -/
lemma mem_triple_third (a b c : ℝ²) : c ∈ ({a, b, c} : Finset ℝ²) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))

/-- Disjunctive membership characterization for a three-element finset. -/
lemma mem_triple_iff {x a b c : ℝ²} :
    x ∈ ({a, b, c} : Finset ℝ²) ↔ x = a ∨ x = b ∨ x = c := by
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

/-- Monotonicity of `NonCollinearFor` under set inclusion. -/
lemma nonCollinearFor_mono {k : ℕ} {A B : Set ℝ²} (hAB : A ⊆ B)
    (hB : NonCollinearFor k B) : NonCollinearFor k A := by
  have _hsub : ∀ t : Set ℝ², t ⊆ A → t ⊆ B := fun _ ht => ht.trans hAB
  have _hmem : ∀ p : ℝ², p ∈ A → p ∈ B := fun _ hp => hAB hp
  unfold NonCollinearFor at hB ⊢
  aesop

/-- Reversal of an `ℕ`-indexed walk under a symmetric adjacency relation. -/
lemma walk_rev_nat
    {V : Finset ℝ²} {adj : ℝ² → ℝ² → Prop}
    (hsym : ∀ ⦃a b : ℝ²⦄, adj a b → adj b a)
    {x y : ℝ²} {L : ℕ} {γ : ℕ → ℝ²}
    (h0 : γ 0 = x) (hlast : γ L = y)
    (hmem : ∀ i ≤ L, γ i ∈ V)
    (hadj : ∀ i < L, adj (γ i) (γ (i + 1))) :
    ∃ γ' : ℕ → ℝ²,
      γ' 0 = y ∧ γ' L = x ∧
      (∀ i ≤ L, γ' i ∈ V) ∧
      (∀ i < L, adj (γ' i) (γ' (i + 1))) := by
  refine ⟨fun i => γ (L - i), ?_, ?_, ?_, ?_⟩
  · change γ (L - 0) = y
    rw [Nat.sub_zero]
    exact hlast
  · change γ (L - L) = x
    rw [Nat.sub_self]
    exact h0
  · intro i _
    exact hmem (L - i) (Nat.sub_le L i)
  · intro i hi
    change adj (γ (L - i)) (γ (L - (i + 1)))
    have heq : L - i = (L - (i + 1)) + 1 := by omega
    rw [heq]
    exact hsym (hadj (L - (i + 1)) (by omega))

/-- Concatenation of two `ℕ`-indexed walks sharing a midpoint `y`. -/
lemma walk_append_nat
    {V : Finset ℝ²} {adj : ℝ² → ℝ² → Prop}
    {x y z : ℝ²}
    {L₁ : ℕ} {γ₁ : ℕ → ℝ²}
    (h1_0 : γ₁ 0 = x) (h1_last : γ₁ L₁ = y)
    (h1_mem : ∀ i ≤ L₁, γ₁ i ∈ V)
    (h1_adj : ∀ i < L₁, adj (γ₁ i) (γ₁ (i + 1)))
    {L₂ : ℕ} {γ₂ : ℕ → ℝ²}
    (h2_0 : γ₂ 0 = y) (h2_last : γ₂ L₂ = z)
    (h2_mem : ∀ i ≤ L₂, γ₂ i ∈ V)
    (h2_adj : ∀ i < L₂, adj (γ₂ i) (γ₂ (i + 1))) :
    ∃ γ : ℕ → ℝ²,
      γ 0 = x ∧ γ (L₁ + L₂) = z ∧
      (∀ i ≤ L₁ + L₂, γ i ∈ V) ∧
      (∀ i < L₁ + L₂, adj (γ i) (γ (i + 1))) := by
  let γ : ℕ → ℝ² := fun i => if i ≤ L₁ then γ₁ i else γ₂ (i - L₁)
  have hγ : ∀ i, γ i = if i ≤ L₁ then γ₁ i else γ₂ (i - L₁) := fun _ => rfl
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · rw [hγ, if_pos (Nat.zero_le L₁)]
    exact h1_0
  · rw [hγ]
    by_cases hL2 : L₂ = 0
    · rw [if_pos (by omega : L₁ + L₂ ≤ L₁)]
      calc γ₁ (L₁ + L₂) = γ₁ L₁ := congrArg γ₁ (by omega)
        _ = y := h1_last
        _ = γ₂ 0 := h2_0.symm
        _ = γ₂ L₂ := congrArg γ₂ hL2.symm
        _ = z := h2_last
    · rw [if_neg (by omega : ¬ L₁ + L₂ ≤ L₁)]
      calc γ₂ (L₁ + L₂ - L₁) = γ₂ L₂ := congrArg γ₂ (by omega)
        _ = z := h2_last
  · intro i hi
    rw [hγ]
    by_cases hle : i ≤ L₁
    · rw [if_pos hle]
      exact h1_mem i hle
    · rw [if_neg hle]
      exact h2_mem (i - L₁) (by omega)
  · intro i hi
    rw [hγ i, hγ (i + 1)]
    by_cases hc1 : i < L₁
    · rw [if_pos (by omega : i ≤ L₁), if_pos (by omega : i + 1 ≤ L₁)]
      exact h1_adj i hc1
    · by_cases hc2 : i = L₁
      · rw [if_pos (by omega : i ≤ L₁), if_neg (by omega : ¬ i + 1 ≤ L₁)]
        have he1 : γ₁ i = γ₂ 0 :=
          ((congrArg γ₁ hc2).trans h1_last).trans h2_0.symm
        have he2 : γ₂ (i + 1 - L₁) = γ₂ (0 + 1) := congrArg γ₂ (by omega)
        rw [he1, he2]
        exact h2_adj 0 (by omega)
      · rw [if_neg (by omega : ¬ i ≤ L₁), if_neg (by omega : ¬ i + 1 ≤ L₁)]
        have he2 : γ₂ (i + 1 - L₁) = γ₂ ((i - L₁) + 1) := congrArg γ₂ (by omega)
        rw [he2]
        exact h2_adj (i - L₁) (by omega)

/-- Parametric characterization of membership in the affine line `line[ℝ, a, b]`. -/
lemma mem_line_iff_exists_smul {a b z : ℝ²} :
    z ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, t • (b - a) + a = z := by
  constructor
  · intro hz
    have hle : line[ℝ, a, b] ≤ AffineSubspace.mk' a (Submodule.span ℝ {b -ᵥ a}) := by
      rw [affineSpan_le]
      intro p hp
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hpa | hpb
      · rw [hpa]
        change a ∈ AffineSubspace.mk' a (Submodule.span ℝ {b -ᵥ a})
        rw [AffineSubspace.mem_mk', vsub_self]
        exact Submodule.zero_mem _
      · rw [hpb]
        change b ∈ AffineSubspace.mk' a (Submodule.span ℝ {b -ᵥ a})
        rw [AffineSubspace.mem_mk']
        exact Submodule.mem_span_singleton_self (b -ᵥ a)
    have hzQ : z ∈ AffineSubspace.mk' a (Submodule.span ℝ {b -ᵥ a}) := hle hz
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hzQ
    obtain ⟨t, ht⟩ := hzQ
    refine ⟨t, ?_⟩
    rw [vsub_eq_sub b a, vsub_eq_sub z a] at ht
    rw [ht, sub_add_cancel]
  · rintro ⟨t, rfl⟩
    have hsub : line[ℝ, a, b] ≤ line[ℝ, a, b] := le_rfl
    rw [affineSpan_le] at hsub
    have ha_coe : a ∈ (line[ℝ, a, b] : Set ℝ²) := by
      refine hsub ?_
      rw [Set.mem_insert_iff]
      exact Or.inl rfl
    have hb_coe : b ∈ (line[ℝ, a, b] : Set ℝ²) := by
      refine hsub ?_
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inr rfl
    have ha : a ∈ line[ℝ, a, b] := ha_coe
    have hb : b ∈ line[ℝ, a, b] := hb_coe
    have hmem := (line[ℝ, a, b]).smul_vsub_vadd_mem t hb ha ha
    rw [vsub_eq_sub b a, vadd_eq_add (t • (b - a)) a] at hmem
    exact hmem

/-- Two distinct points `x ≠ y` lying on `line[ℝ, a, b]` span the exact same affine line. -/
lemma line_eq_of_mem_of_ne {a b x y : ℝ²}
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b]) (hxy : x ≠ y) :
    line[ℝ, x, y] = line[ℝ, a, b] := by
  obtain ⟨rx, hrx⟩ := mem_line_iff_exists_smul.mp hx
  obtain ⟨ry, hry⟩ := mem_line_iff_exists_smul.mp hy
  have hryx : ry - rx ≠ 0 := by
    intro hzero
    have heq : rx = ry := by linarith
    apply hxy
    rw [← hrx, ← hry, heq]
  apply SetLike.ext
  intro z
  rw [mem_line_iff_exists_smul, mem_line_iff_exists_smul]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨rx + t * (ry - rx), ?_⟩
    rw [← hrx, ← hry]
    rw [add_sub_add_right_eq_sub, ← sub_smul, ← mul_smul, ← add_assoc, ← add_smul,
      add_comm (t * (ry - rx)) rx]
  · rintro ⟨s, rfl⟩
    refine ⟨(s - rx) / (ry - rx), ?_⟩
    rw [← hrx, ← hry]
    rw [add_sub_add_right_eq_sub, ← sub_smul, ← mul_smul, ← add_assoc, ← add_smul]
    have hcoeff : (s - rx) / (ry - rx) * (ry - rx) + rx = s := by
      rw [div_mul_cancel₀ (s - rx) hryx]
      ring
    rw [hcoeff]

/-- Pair-line injectivity across disjoint parts forces any two coordinates of a triple in `U`
to determine the entire triple uniquely. -/
lemma triple_unique_of_pair
    {V1 V2 V3 : Finset ℝ²}
    (_h12 : Disjoint V1 V2) (h13 : Disjoint V1 V3) (h23 : Disjoint V2 V3)
    {U : Finset (ℝ² × ℝ² × ℝ²)}
    (hinc : ∀ e ∈ U, e.1 ∈ V1 ∧ e.2.1 ∈ V2 ∧ e.2.2 ∈ V3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (U : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    {e f : ℝ² × ℝ² × ℝ²} (he : e ∈ U) (hf : f ∈ U) :
    ((e.1 = f.1 ∧ e.2.1 = f.2.1) ∨
     (e.1 = f.1 ∧ e.2.2 = f.2.2) ∨
     (e.2.1 = f.2.1 ∧ e.2.2 = f.2.2)) → e = f := by
  rintro (⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩)
  · refine hinj (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr hf) ?_
    change line[ℝ, e.1, e.2.1] = line[ℝ, f.1, f.2.1]
    rw [h1, h2]
  · obtain ⟨he1, _, he3, he_line⟩ := hinc e he
    obtain ⟨hf1, _, hf3, hf_line⟩ := hinc f hf
    have he1_mem : e.1 ∈ line[ℝ, e.1, e.2.1] :=
      mem_line_iff_exists_smul.mpr ⟨0, by rw [zero_smul, zero_add]⟩
    have hf1_mem : f.1 ∈ line[ℝ, f.1, f.2.1] :=
      mem_line_iff_exists_smul.mpr ⟨0, by rw [zero_smul, zero_add]⟩
    have hle : line[ℝ, e.1, e.2.2] = line[ℝ, e.1, e.2.1] :=
      line_eq_of_mem_of_ne he1_mem he_line (ne_of_disjoint h13 he1 he3)
    have hlf : line[ℝ, f.1, f.2.2] = line[ℝ, f.1, f.2.1] :=
      line_eq_of_mem_of_ne hf1_mem hf_line (ne_of_disjoint h13 hf1 hf3)
    refine hinj (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr hf) ?_
    change line[ℝ, e.1, e.2.1] = line[ℝ, f.1, f.2.1]
    rw [← hle, ← hlf, h1, h3]
  · obtain ⟨_, he2, he3, he_line⟩ := hinc e he
    obtain ⟨_, hf2, hf3, hf_line⟩ := hinc f hf
    have he2_mem : e.2.1 ∈ line[ℝ, e.1, e.2.1] :=
      mem_line_iff_exists_smul.mpr ⟨1, by rw [one_smul, sub_add_cancel]⟩
    have hf2_mem : f.2.1 ∈ line[ℝ, f.1, f.2.1] :=
      mem_line_iff_exists_smul.mpr ⟨1, by rw [one_smul, sub_add_cancel]⟩
    have hle : line[ℝ, e.2.1, e.2.2] = line[ℝ, e.1, e.2.1] :=
      line_eq_of_mem_of_ne he2_mem he_line (ne_of_disjoint h23 he2 he3)
    have hlf : line[ℝ, f.2.1, f.2.2] = line[ℝ, f.1, f.2.1] :=
      line_eq_of_mem_of_ne hf2_mem hf_line (ne_of_disjoint h23 hf2 hf3)
    refine hinj (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr hf) ?_
    change line[ℝ, e.1, e.2.1] = line[ℝ, f.1, f.2.1]
    rw [← hle, ← hlf, h2, h3]

/-- Pair-uniqueness converts a minimum degree bound `B` on triples into at least `B`
distinct neighbors in each other vertex part. -/
lemma cross_part_neighbor_card
    {B : ℝ} {V1 V2 V3 : Finset ℝ²}
    (h12 : Disjoint V1 V2) (h13 : Disjoint V1 V3) (h23 : Disjoint V2 V3)
    {U' : Finset (ℝ² × ℝ² × ℝ²)}
    (hinc : ∀ e ∈ U', e.1 ∈ V1 ∧ e.2.1 ∈ V2 ∧ e.2.2 ∈ V3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (U' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    (hdeg : ∀ p ∈ V1 ∪ V2 ∪ V3,
      B ≤ ((U'.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ))
    {N : ℝ² → Finset ℝ² → Finset ℝ²}
    (hN_mem : ∀ x W y, y ∈ W →
      (x ≠ y ∧ ∃ e ∈ U',
        x ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) ∧
        y ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²)) →
      y ∈ N x W) :
    ∀ x ∈ V1 ∪ V2 ∪ V3, ∀ W : Finset ℝ²,
      (W = V1 ∨ W = V2 ∨ W = V3) → x ∉ W →
      B ≤ ((N x W).card : ℝ) := by
  intro x hx W hW_choice hxW
  let Fx : Finset (ℝ² × ℝ² × ℝ²) := U'.filter (fun t => x = t.1 ∨ x = t.2.1 ∨ x = t.2.2)
  have hFx_ge : B ≤ (Fx.card : ℝ) := hdeg x hx
  have hx' : (x ∈ V1 ∨ x ∈ V2) ∨ x ∈ V3 := by simpa only [Finset.mem_union] using hx
  rcases hx' with (hx1 | hx2) | hx3 <;> rcases hW_choice with hW_eq | hW_eq | hW_eq
  · rw [hW_eq] at hxW
    exact False.elim (hxW hx1)
  · have himg : Fx.image (fun t => t.2.1) ⊆ N x V2 := by
      intro y hy
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨heU, hx_e⟩ := Finset.mem_filter.mp heF
      obtain ⟨_, he2, _, _⟩ := hinc e heU
      exact hN_mem x V2 e.2.1 he2
        ⟨ne_of_disjoint h12 hx1 he2, e, heU,
          mem_triple_iff.mpr hx_e, mem_triple_second e.1 e.2.1 e.2.2⟩
    have hinj_p : (Fx : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun t => t.2.1) := by
      intro e₁ he₁F e₂ he₂F hproj
      obtain ⟨he₁U, hx_e₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁F)
      obtain ⟨he₂U, hx_e₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂F)
      obtain ⟨_, he₁2, he₁3, _⟩ := hinc e₁ he₁U
      obtain ⟨_, he₂2, he₂3, _⟩ := hinc e₂ he₂U
      have hxe₁ : x = e₁.1 := by
        rcases hx_e₁ with h | h | h
        · exact h
        · have hx1' := hx1; rw [h] at hx1'; exact False.elim (Finset.disjoint_left.mp h12 hx1' he₁2)
        · have hx1' := hx1; rw [h] at hx1'; exact False.elim (Finset.disjoint_left.mp h13 hx1' he₁3)
      have hxe₂ : x = e₂.1 := by
        rcases hx_e₂ with h | h | h
        · exact h
        · have hx1' := hx1; rw [h] at hx1'; exact False.elim (Finset.disjoint_left.mp h12 hx1' he₂2)
        · have hx1' := hx1; rw [h] at hx1'; exact False.elim (Finset.disjoint_left.mp h13 hx1' he₂3)
      exact triple_unique_of_pair h12 h13 h23 hinc hinj he₁U he₂U
        (Or.inl ⟨hxe₁.symm.trans hxe₂, hproj⟩)
    have hcard_le : Fx.card ≤ (N x V2).card := by
      rw [← Finset.card_image_of_injOn hinj_p]
      exact Finset.card_le_card himg
    rw [hW_eq]
    exact le_trans hFx_ge (Nat.cast_le.mpr hcard_le)
  · have himg : Fx.image (fun t => t.2.2) ⊆ N x V3 := by
      intro y hy
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨heU, hx_e⟩ := Finset.mem_filter.mp heF
      obtain ⟨_, _, he3, _⟩ := hinc e heU
      exact hN_mem x V3 e.2.2 he3
        ⟨ne_of_disjoint h13 hx1 he3, e, heU,
          mem_triple_iff.mpr hx_e, mem_triple_third e.1 e.2.1 e.2.2⟩
    have hinj_p : (Fx : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun t => t.2.2) := by
      intro e₁ he₁F e₂ he₂F hproj
      obtain ⟨he₁U, hx_e₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁F)
      obtain ⟨he₂U, hx_e₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂F)
      obtain ⟨_, he₁2, he₁3, _⟩ := hinc e₁ he₁U
      obtain ⟨_, he₂2, he₂3, _⟩ := hinc e₂ he₂U
      have hxe₁ : x = e₁.1 := by
        rcases hx_e₁ with h | h | h
        · exact h
        · have hx1' := hx1; rw [h] at hx1'; exact False.elim (Finset.disjoint_left.mp h12 hx1' he₁2)
        · have hx1' := hx1; rw [h] at hx1'; exact False.elim (Finset.disjoint_left.mp h13 hx1' he₁3)
      have hxe₂ : x = e₂.1 := by
        rcases hx_e₂ with h | h | h
        · exact h
        · have hx1' := hx1; rw [h] at hx1'; exact False.elim (Finset.disjoint_left.mp h12 hx1' he₂2)
        · have hx1' := hx1; rw [h] at hx1'; exact False.elim (Finset.disjoint_left.mp h13 hx1' he₂3)
      exact triple_unique_of_pair h12 h13 h23 hinc hinj he₁U he₂U
        (Or.inr (Or.inl ⟨hxe₁.symm.trans hxe₂, hproj⟩))
    have hcard_le : Fx.card ≤ (N x V3).card := by
      rw [← Finset.card_image_of_injOn hinj_p]
      exact Finset.card_le_card himg
    rw [hW_eq]
    exact le_trans hFx_ge (Nat.cast_le.mpr hcard_le)
  · have himg : Fx.image (fun t => t.1) ⊆ N x V1 := by
      intro y hy
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨heU, hx_e⟩ := Finset.mem_filter.mp heF
      obtain ⟨he1, _, _, _⟩ := hinc e heU
      exact hN_mem x V1 e.1 he1
        ⟨ne_of_disjoint h12.symm hx2 he1, e, heU,
          mem_triple_iff.mpr hx_e, mem_triple_first e.1 e.2.1 e.2.2⟩
    have hinj_p : (Fx : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun t => t.1) := by
      intro e₁ he₁F e₂ he₂F hproj
      obtain ⟨he₁U, hx_e₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁F)
      obtain ⟨he₂U, hx_e₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂F)
      obtain ⟨he₁1, _, he₁3, _⟩ := hinc e₁ he₁U
      obtain ⟨he₂1, _, he₂3, _⟩ := hinc e₂ he₂U
      have hxe₁ : x = e₁.2.1 := by
        rcases hx_e₁ with h | h | h
        · have hx2' := hx2; rw [h] at hx2'; exact False.elim (Finset.disjoint_left.mp h12.symm hx2' he₁1)
        · exact h
        · have hx2' := hx2; rw [h] at hx2'; exact False.elim (Finset.disjoint_left.mp h23 hx2' he₁3)
      have hxe₂ : x = e₂.2.1 := by
        rcases hx_e₂ with h | h | h
        · have hx2' := hx2; rw [h] at hx2'; exact False.elim (Finset.disjoint_left.mp h12.symm hx2' he₂1)
        · exact h
        · have hx2' := hx2; rw [h] at hx2'; exact False.elim (Finset.disjoint_left.mp h23 hx2' he₂3)
      exact triple_unique_of_pair h12 h13 h23 hinc hinj he₁U he₂U
        (Or.inl ⟨hproj, hxe₁.symm.trans hxe₂⟩)
    have hcard_le : Fx.card ≤ (N x V1).card := by
      rw [← Finset.card_image_of_injOn hinj_p]
      exact Finset.card_le_card himg
    rw [hW_eq]
    exact le_trans hFx_ge (Nat.cast_le.mpr hcard_le)
  · rw [hW_eq] at hxW
    exact False.elim (hxW hx2)
  · have himg : Fx.image (fun t => t.2.2) ⊆ N x V3 := by
      intro y hy
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨heU, hx_e⟩ := Finset.mem_filter.mp heF
      obtain ⟨_, _, he3, _⟩ := hinc e heU
      exact hN_mem x V3 e.2.2 he3
        ⟨ne_of_disjoint h23 hx2 he3, e, heU,
          mem_triple_iff.mpr hx_e, mem_triple_third e.1 e.2.1 e.2.2⟩
    have hinj_p : (Fx : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun t => t.2.2) := by
      intro e₁ he₁F e₂ he₂F hproj
      obtain ⟨he₁U, hx_e₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁F)
      obtain ⟨he₂U, hx_e₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂F)
      obtain ⟨he₁1, _, he₁3, _⟩ := hinc e₁ he₁U
      obtain ⟨he₂1, _, he₂3, _⟩ := hinc e₂ he₂U
      have hxe₁ : x = e₁.2.1 := by
        rcases hx_e₁ with h | h | h
        · have hx2' := hx2; rw [h] at hx2'; exact False.elim (Finset.disjoint_left.mp h12.symm hx2' he₁1)
        · exact h
        · have hx2' := hx2; rw [h] at hx2'; exact False.elim (Finset.disjoint_left.mp h23 hx2' he₁3)
      have hxe₂ : x = e₂.2.1 := by
        rcases hx_e₂ with h | h | h
        · have hx2' := hx2; rw [h] at hx2'; exact False.elim (Finset.disjoint_left.mp h12.symm hx2' he₂1)
        · exact h
        · have hx2' := hx2; rw [h] at hx2'; exact False.elim (Finset.disjoint_left.mp h23 hx2' he₂3)
      exact triple_unique_of_pair h12 h13 h23 hinc hinj he₁U he₂U
        (Or.inr (Or.inr ⟨hxe₁.symm.trans hxe₂, hproj⟩))
    have hcard_le : Fx.card ≤ (N x V3).card := by
      rw [← Finset.card_image_of_injOn hinj_p]
      exact Finset.card_le_card himg
    rw [hW_eq]
    exact le_trans hFx_ge (Nat.cast_le.mpr hcard_le)
  · have himg : Fx.image (fun t => t.1) ⊆ N x V1 := by
      intro y hy
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨heU, hx_e⟩ := Finset.mem_filter.mp heF
      obtain ⟨he1, _, _, _⟩ := hinc e heU
      exact hN_mem x V1 e.1 he1
        ⟨ne_of_disjoint h13.symm hx3 he1, e, heU,
          mem_triple_iff.mpr hx_e, mem_triple_first e.1 e.2.1 e.2.2⟩
    have hinj_p : (Fx : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun t => t.1) := by
      intro e₁ he₁F e₂ he₂F hproj
      obtain ⟨he₁U, hx_e₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁F)
      obtain ⟨he₂U, hx_e₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂F)
      obtain ⟨he₁1, he₁2, _, _⟩ := hinc e₁ he₁U
      obtain ⟨he₂1, he₂2, _, _⟩ := hinc e₂ he₂U
      have hxe₁ : x = e₁.2.2 := by
        rcases hx_e₁ with h | h | h
        · have hx3' := hx3; rw [h] at hx3'; exact False.elim (Finset.disjoint_left.mp h13.symm hx3' he₁1)
        · have hx3' := hx3; rw [h] at hx3'; exact False.elim (Finset.disjoint_left.mp h23.symm hx3' he₁2)
        · exact h
      have hxe₂ : x = e₂.2.2 := by
        rcases hx_e₂ with h | h | h
        · have hx3' := hx3; rw [h] at hx3'; exact False.elim (Finset.disjoint_left.mp h13.symm hx3' he₂1)
        · have hx3' := hx3; rw [h] at hx3'; exact False.elim (Finset.disjoint_left.mp h23.symm hx3' he₂2)
        · exact h
      exact triple_unique_of_pair h12 h13 h23 hinc hinj he₁U he₂U
        (Or.inr (Or.inl ⟨hproj, hxe₁.symm.trans hxe₂⟩))
    have hcard_le : Fx.card ≤ (N x V1).card := by
      rw [← Finset.card_image_of_injOn hinj_p]
      exact Finset.card_le_card himg
    rw [hW_eq]
    exact le_trans hFx_ge (Nat.cast_le.mpr hcard_le)
  · have himg : Fx.image (fun t => t.2.1) ⊆ N x V2 := by
      intro y hy
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨heU, hx_e⟩ := Finset.mem_filter.mp heF
      obtain ⟨_, he2, _, _⟩ := hinc e heU
      exact hN_mem x V2 e.2.1 he2
        ⟨ne_of_disjoint h23.symm hx3 he2, e, heU,
          mem_triple_iff.mpr hx_e, mem_triple_second e.1 e.2.1 e.2.2⟩
    have hinj_p : (Fx : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun t => t.2.1) := by
      intro e₁ he₁F e₂ he₂F hproj
      obtain ⟨he₁U, hx_e₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁F)
      obtain ⟨he₂U, hx_e₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂F)
      obtain ⟨he₁1, he₁2, _, _⟩ := hinc e₁ he₁U
      obtain ⟨he₂1, he₂2, _, _⟩ := hinc e₂ he₂U
      have hxe₁ : x = e₁.2.2 := by
        rcases hx_e₁ with h | h | h
        · have hx3' := hx3; rw [h] at hx3'; exact False.elim (Finset.disjoint_left.mp h13.symm hx3' he₁1)
        · have hx3' := hx3; rw [h] at hx3'; exact False.elim (Finset.disjoint_left.mp h23.symm hx3' he₁2)
        · exact h
      have hxe₂ : x = e₂.2.2 := by
        rcases hx_e₂ with h | h | h
        · have hx3' := hx3; rw [h] at hx3'; exact False.elim (Finset.disjoint_left.mp h13.symm hx3' he₂1)
        · have hx3' := hx3; rw [h] at hx3'; exact False.elim (Finset.disjoint_left.mp h23.symm hx3' he₂2)
        · exact h
      exact triple_unique_of_pair h12 h13 h23 hinc hinj he₁U he₂U
        (Or.inr (Or.inr ⟨hproj, hxe₁.symm.trans hxe₂⟩))
    have hcard_le : Fx.card ≤ (N x V2).card := by
      rw [← Finset.card_image_of_injOn hinj_p]
      exact Finset.card_le_card himg
    rw [hW_eq]
    exact le_trans hFx_ge (Nat.cast_le.mpr hcard_le)
  · rw [hW_eq] at hxW
    exact False.elim (hxW hx3)

/-- Closed-neighborhood size lower bound `1 + 2 τ m` from cross-part neighbor lower bounds. -/
lemma closed_nhd_card_ge
    {τ : ℝ} {V1 V2 V3 : Finset ℝ²}
    (h12 : Disjoint V1 V2) (h13 : Disjoint V1 V3) (h23 : Disjoint V2 V3)
    {adj : ℝ² → ℝ² → Prop}
    {N : ℝ² → Finset ℝ² → Finset ℝ²}
    (hN_sub : ∀ x W, N x W ⊆ W)
    (hN_adj : ∀ x W z, z ∈ N x W → adj x z)
    (hN_card : ∀ x ∈ V1 ∪ V2 ∪ V3, ∀ W : Finset ℝ²,
      (W = V1 ∨ W = V2 ∨ W = V3) → x ∉ W →
      τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ ((N x W).card : ℝ))
    {Ncl : ℝ² → Finset ℝ²}
    (hNcl_mem : ∀ x ∈ V1 ∪ V2 ∪ V3, ∀ z ∈ V1 ∪ V2 ∪ V3, (z = x ∨ adj x z) → z ∈ Ncl x)
    {x : ℝ²} (hx : x ∈ V1 ∪ V2 ∪ V3) :
    1 + 2 * τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ ((Ncl x).card : ℝ) := by
  let V : Finset ℝ² := V1 ∪ V2 ∪ V3
  have hx' : (x ∈ V1 ∨ x ∈ V2) ∨ x ∈ V3 := by simpa only [Finset.mem_union] using hx
  rcases hx' with (hx1 | hx2) | hx3
  · let S1 : Finset ℝ² := {x}
    let S2 : Finset ℝ² := N x V2
    let S3 : Finset ℝ² := N x V3
    have hS2 : τ * (V.card : ℝ) ≤ (S2.card : ℝ) :=
      hN_card x hx V2 (Or.inr (Or.inl rfl)) (Finset.disjoint_left.mp h12 hx1)
    have hS3 : τ * (V.card : ℝ) ≤ (S3.card : ℝ) :=
      hN_card x hx V3 (Or.inr (Or.inr rfl)) (Finset.disjoint_left.mp h13 hx1)
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun z hz1 hz2 =>
      Finset.disjoint_left.mp h12 (by rw [Finset.mem_singleton.mp hz1]; exact hx1)
        (hN_sub x V2 hz2))
    have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr (fun z hz1 hz3 =>
      Finset.disjoint_left.mp h13 (by rw [Finset.mem_singleton.mp hz1]; exact hx1)
        (hN_sub x V3 hz3))
    have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr (fun z hz2 hz3 =>
      Finset.disjoint_left.mp h23 (hN_sub x V2 hz2) (hN_sub x V3 hz3))
    have hsub : S1 ∪ S2 ∪ S3 ⊆ Ncl x := by
      intro z hz
      simp only [Finset.mem_union] at hz
      rcases hz with (hz1 | hz2) | hz3
      · rw [Finset.mem_singleton.mp hz1]
        exact hNcl_mem x hx x hx (Or.inl rfl)
      · have hzV : z ∈ V := by
          simp only [V, Finset.mem_union]
          exact Or.inl (Or.inr (hN_sub x V2 hz2))
        exact hNcl_mem x hx z hzV (Or.inr (hN_adj x V2 z hz2))
      · have hzV : z ∈ V := by
          simp only [V, Finset.mem_union]
          exact Or.inr (hN_sub x V3 hz3)
        exact hNcl_mem x hx z hzV (Or.inr (hN_adj x V3 z hz3))
    have hcard_nat : 1 + S2.card + S3.card ≤ (Ncl x).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12, Finset.card_singleton] at hle
      exact hle
    have hcard_real : (1 : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ ((Ncl x).card : ℝ) := by
      have hcast := Nat.cast_le (α := ℝ).mpr hcard_nat
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    linarith
  · let S1 : Finset ℝ² := {x}
    let S2 : Finset ℝ² := N x V1
    let S3 : Finset ℝ² := N x V3
    have hS2 : τ * (V.card : ℝ) ≤ (S2.card : ℝ) :=
      hN_card x hx V1 (Or.inl rfl) (Finset.disjoint_left.mp h12.symm hx2)
    have hS3 : τ * (V.card : ℝ) ≤ (S3.card : ℝ) :=
      hN_card x hx V3 (Or.inr (Or.inr rfl)) (Finset.disjoint_left.mp h23 hx2)
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun z hz1 hz2 =>
      Finset.disjoint_left.mp h12.symm (by rw [Finset.mem_singleton.mp hz1]; exact hx2)
        (hN_sub x V1 hz2))
    have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr (fun z hz1 hz3 =>
      Finset.disjoint_left.mp h23 (by rw [Finset.mem_singleton.mp hz1]; exact hx2)
        (hN_sub x V3 hz3))
    have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr (fun z hz2 hz3 =>
      Finset.disjoint_left.mp h13 (hN_sub x V1 hz2) (hN_sub x V3 hz3))
    have hsub : S1 ∪ S2 ∪ S3 ⊆ Ncl x := by
      intro z hz
      simp only [Finset.mem_union] at hz
      rcases hz with (hz1 | hz2) | hz3
      · rw [Finset.mem_singleton.mp hz1]
        exact hNcl_mem x hx x hx (Or.inl rfl)
      · have hzV : z ∈ V := by
          simp only [V, Finset.mem_union]
          exact Or.inl (Or.inl (hN_sub x V1 hz2))
        exact hNcl_mem x hx z hzV (Or.inr (hN_adj x V1 z hz2))
      · have hzV : z ∈ V := by
          simp only [V, Finset.mem_union]
          exact Or.inr (hN_sub x V3 hz3)
        exact hNcl_mem x hx z hzV (Or.inr (hN_adj x V3 z hz3))
    have hcard_nat : 1 + S2.card + S3.card ≤ (Ncl x).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12, Finset.card_singleton] at hle
      exact hle
    have hcard_real : (1 : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ ((Ncl x).card : ℝ) := by
      have hcast := Nat.cast_le (α := ℝ).mpr hcard_nat
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    linarith
  · let S1 : Finset ℝ² := {x}
    let S2 : Finset ℝ² := N x V1
    let S3 : Finset ℝ² := N x V2
    have hS2 : τ * (V.card : ℝ) ≤ (S2.card : ℝ) :=
      hN_card x hx V1 (Or.inl rfl) (Finset.disjoint_left.mp h13.symm hx3)
    have hS3 : τ * (V.card : ℝ) ≤ (S3.card : ℝ) :=
      hN_card x hx V2 (Or.inr (Or.inl rfl)) (Finset.disjoint_left.mp h23.symm hx3)
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun z hz1 hz2 =>
      Finset.disjoint_left.mp h13.symm (by rw [Finset.mem_singleton.mp hz1]; exact hx3)
        (hN_sub x V1 hz2))
    have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr (fun z hz1 hz3 =>
      Finset.disjoint_left.mp h23.symm (by rw [Finset.mem_singleton.mp hz1]; exact hx3)
        (hN_sub x V2 hz3))
    have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr (fun z hz2 hz3 =>
      Finset.disjoint_left.mp h12 (hN_sub x V1 hz2) (hN_sub x V2 hz3))
    have hsub : S1 ∪ S2 ∪ S3 ⊆ Ncl x := by
      intro z hz
      simp only [Finset.mem_union] at hz
      rcases hz with (hz1 | hz2) | hz3
      · rw [Finset.mem_singleton.mp hz1]
        exact hNcl_mem x hx x hx (Or.inl rfl)
      · have hzV : z ∈ V := by
          simp only [V, Finset.mem_union]
          exact Or.inl (Or.inl (hN_sub x V1 hz2))
        exact hNcl_mem x hx z hzV (Or.inr (hN_adj x V1 z hz2))
      · have hzV : z ∈ V := by
          simp only [V, Finset.mem_union]
          exact Or.inl (Or.inr (hN_sub x V2 hz3))
        exact hNcl_mem x hx z hzV (Or.inr (hN_adj x V2 z hz3))
    have hcard_nat : 1 + S2.card + S3.card ≤ (Ncl x).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12, Finset.card_singleton] at hle
      exact hle
    have hcard_real : (1 : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ ((Ncl x).card : ℝ) := by
      have hcast := Nat.cast_le (α := ℝ).mpr hcard_nat
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    linarith

/-- Cross-part upper and lower bounds on `U'.card` from pair-uniqueness and minimum degree. -/
lemma incidence_card_bounds
    {τ : ℝ} {V1 V2 V3 : Finset ℝ²}
    (h12 : Disjoint V1 V2) (h13 : Disjoint V1 V3) (h23 : Disjoint V2 V3)
    {U' : Finset (ℝ² × ℝ² × ℝ²)}
    (hinc : ∀ e ∈ U', e.1 ∈ V1 ∧ e.2.1 ∈ V2 ∧ e.2.2 ∈ V3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (U' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    (hdeg_V : ∀ p ∈ V1 ∪ V2 ∪ V3,
      τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤
        ((U'.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ)) :
    U'.card ≤ V1.card * V2.card ∧
    U'.card ≤ V1.card * V3.card ∧
    U'.card ≤ V2.card * V3.card ∧
    τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V1.card : ℝ) ≤ (U'.card : ℝ) ∧
    τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V2.card : ℝ) ≤ (U'.card : ℝ) ∧
    τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V3.card : ℝ) ≤ (U'.card : ℝ) := by
  have hub12 : U'.card ≤ V1.card * V2.card := by
    let f12 : ℝ² × ℝ² × ℝ² → ℝ² × ℝ² := fun e => (e.1, e.2.1)
    have hsub : U'.image f12 ⊆ V1 ×ˢ V2 := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨he1, he2, _, _⟩ := hinc e he
      exact Finset.mem_product.mpr ⟨he1, he2⟩
    have hinj12 : (U' : Set (ℝ² × ℝ² × ℝ²)).InjOn f12 := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 : (f12 e₁).1 = (f12 e₂).1 := congrArg Prod.fst heq
      have h2 : (f12 e₁).2 = (f12 e₂).2 := congrArg Prod.snd heq
      exact triple_unique_of_pair h12 h13 h23 hinc hinj
        (Finset.mem_coe.mp he₁) (Finset.mem_coe.mp he₂)
        (Or.inl ⟨h1, h2⟩)
    calc U'.card = (U'.image f12).card := (Finset.card_image_of_injOn hinj12).symm
      _ ≤ (V1 ×ˢ V2).card := Finset.card_le_card hsub
      _ = V1.card * V2.card := Finset.card_product V1 V2
  have hub13 : U'.card ≤ V1.card * V3.card := by
    let f13 : ℝ² × ℝ² × ℝ² → ℝ² × ℝ² := fun e => (e.1, e.2.2)
    have hsub : U'.image f13 ⊆ V1 ×ˢ V3 := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨he1, _, he3, _⟩ := hinc e he
      exact Finset.mem_product.mpr ⟨he1, he3⟩
    have hinj13 : (U' : Set (ℝ² × ℝ² × ℝ²)).InjOn f13 := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 : (f13 e₁).1 = (f13 e₂).1 := congrArg Prod.fst heq
      have h2 : (f13 e₁).2 = (f13 e₂).2 := congrArg Prod.snd heq
      exact triple_unique_of_pair h12 h13 h23 hinc hinj
        (Finset.mem_coe.mp he₁) (Finset.mem_coe.mp he₂)
        (Or.inr (Or.inl ⟨h1, h2⟩))
    calc U'.card = (U'.image f13).card := (Finset.card_image_of_injOn hinj13).symm
      _ ≤ (V1 ×ˢ V3).card := Finset.card_le_card hsub
      _ = V1.card * V3.card := Finset.card_product V1 V3
  have hub23 : U'.card ≤ V2.card * V3.card := by
    let f23 : ℝ² × ℝ² × ℝ² → ℝ² × ℝ² := fun e => (e.2.1, e.2.2)
    have hsub : U'.image f23 ⊆ V2 ×ˢ V3 := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_, he2, he3, _⟩ := hinc e he
      exact Finset.mem_product.mpr ⟨he2, he3⟩
    have hinj23 : (U' : Set (ℝ² × ℝ² × ℝ²)).InjOn f23 := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 : (f23 e₁).1 = (f23 e₂).1 := congrArg Prod.fst heq
      have h2 : (f23 e₁).2 = (f23 e₂).2 := congrArg Prod.snd heq
      exact triple_unique_of_pair h12 h13 h23 hinc hinj
        (Finset.mem_coe.mp he₁) (Finset.mem_coe.mp he₂)
        (Or.inr (Or.inr ⟨h1, h2⟩))
    calc U'.card = (U'.image f23).card := (Finset.card_image_of_injOn hinj23).symm
      _ ≤ (V2 ×ˢ V3).card := Finset.card_le_card hsub
      _ = V2.card * V3.card := Finset.card_product V2 V3
  have hlb1 : τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V1.card : ℝ) ≤ (U'.card : ℝ) := by
    let fib : ℝ² → Finset (ℝ² × ℝ² × ℝ²) := fun p => U'.filter (fun e => e.1 = p)
    have hdisj : (V1 : Set ℝ²).PairwiseDisjoint fib := by
      intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr (fun e he₁ he₂ => ?_)
      exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
    have hunion : V1.biUnion fib = U' := by
      ext e
      simp only [fib, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, heU, _⟩; exact heU
      · intro heU; exact ⟨e.1, (hinc e heU).1, heU, rfl⟩
    have hcard_eq : U'.card = V1.sum (fun p => (fib p).card) := by
      rw [← hunion, Finset.card_biUnion hdisj]
    have hfib_ge : ∀ p ∈ V1, τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ ((fib p).card : ℝ) := by
      intro p hp1
      have hpV : p ∈ V1 ∪ V2 ∪ V3 := by simp only [Finset.mem_union]; exact Or.inl (Or.inl hp1)
      have hfeq : fib p = U'.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) := by
        ext t
        simp only [fib, Finset.mem_filter]
        constructor
        · rintro ⟨htU, rfl⟩; exact ⟨htU, Or.inl rfl⟩
        · rintro ⟨htU, hpt⟩
          obtain ⟨_, ht2, ht3, _⟩ := hinc t htU
          refine ⟨htU, ?_⟩
          rcases hpt with h | h | h
          · exact h.symm
          · have hp1' := hp1; rw [h] at hp1'; exact False.elim (Finset.disjoint_left.mp h12 hp1' ht2)
          · have hp1' := hp1; rw [h] at hp1'; exact False.elim (Finset.disjoint_left.mp h13 hp1' ht3)
      rw [hfeq]
      exact hdeg_V p hpV
    have hsum := Finset.sum_le_sum hfib_ge
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcast : (U'.card : ℝ) = V1.sum (fun p => ((fib p).card : ℝ)) := by
      rw [hcard_eq, Nat.cast_sum]
    linarith [show τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V1.card : ℝ) =
      (V1.card : ℝ) * (τ * ((V1 ∪ V2 ∪ V3).card : ℝ)) by ring]
  have hlb2 : τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V2.card : ℝ) ≤ (U'.card : ℝ) := by
    let fib : ℝ² → Finset (ℝ² × ℝ² × ℝ²) := fun q => U'.filter (fun e => e.2.1 = q)
    have hdisj : (V2 : Set ℝ²).PairwiseDisjoint fib := by
      intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr (fun e he₁ he₂ => ?_)
      exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
    have hunion : V2.biUnion fib = U' := by
      ext e
      simp only [fib, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, heU, _⟩; exact heU
      · intro heU; exact ⟨e.2.1, (hinc e heU).2.1, heU, rfl⟩
    have hcard_eq : U'.card = V2.sum (fun q => (fib q).card) := by
      rw [← hunion, Finset.card_biUnion hdisj]
    have hfib_ge : ∀ q ∈ V2, τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ ((fib q).card : ℝ) := by
      intro q hq2
      have hqV : q ∈ V1 ∪ V2 ∪ V3 := by simp only [Finset.mem_union]; exact Or.inl (Or.inr hq2)
      have hfeq : fib q = U'.filter (fun t => q = t.1 ∨ q = t.2.1 ∨ q = t.2.2) := by
        ext t
        simp only [fib, Finset.mem_filter]
        constructor
        · rintro ⟨htU, rfl⟩; exact ⟨htU, Or.inr (Or.inl rfl)⟩
        · rintro ⟨htU, hqt⟩
          obtain ⟨ht1, _, ht3, _⟩ := hinc t htU
          refine ⟨htU, ?_⟩
          rcases hqt with h | h | h
          · have hq2' := hq2; rw [h] at hq2'; exact False.elim (Finset.disjoint_left.mp h12.symm hq2' ht1)
          · exact h.symm
          · have hq2' := hq2; rw [h] at hq2'; exact False.elim (Finset.disjoint_left.mp h23 hq2' ht3)
      rw [hfeq]
      exact hdeg_V q hqV
    have hsum := Finset.sum_le_sum hfib_ge
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcast : (U'.card : ℝ) = V2.sum (fun q => ((fib q).card : ℝ)) := by
      rw [hcard_eq, Nat.cast_sum]
    linarith [show τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V2.card : ℝ) =
      (V2.card : ℝ) * (τ * ((V1 ∪ V2 ∪ V3).card : ℝ)) by ring]
  have hlb3 : τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V3.card : ℝ) ≤ (U'.card : ℝ) := by
    let fib : ℝ² → Finset (ℝ² × ℝ² × ℝ²) := fun r => U'.filter (fun e => e.2.2 = r)
    have hdisj : (V3 : Set ℝ²).PairwiseDisjoint fib := by
      intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr (fun e he₁ he₂ => ?_)
      exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
    have hunion : V3.biUnion fib = U' := by
      ext e
      simp only [fib, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, heU, _⟩; exact heU
      · intro heU; exact ⟨e.2.2, (hinc e heU).2.2.1, heU, rfl⟩
    have hcard_eq : U'.card = V3.sum (fun r => (fib r).card) := by
      rw [← hunion, Finset.card_biUnion hdisj]
    have hfib_ge : ∀ r ∈ V3, τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ ((fib r).card : ℝ) := by
      intro r hr3
      have hrV : r ∈ V1 ∪ V2 ∪ V3 := by simp only [Finset.mem_union]; exact Or.inr hr3
      have hfeq : fib r = U'.filter (fun t => r = t.1 ∨ r = t.2.1 ∨ r = t.2.2) := by
        ext t
        simp only [fib, Finset.mem_filter]
        constructor
        · rintro ⟨htU, rfl⟩; exact ⟨htU, Or.inr (Or.inr rfl)⟩
        · rintro ⟨htU, hrt⟩
          obtain ⟨ht1, ht2, _, _⟩ := hinc t htU
          refine ⟨htU, ?_⟩
          rcases hrt with h | h | h
          · have hr3' := hr3; rw [h] at hr3'; exact False.elim (Finset.disjoint_left.mp h13.symm hr3' ht1)
          · have hr3' := hr3; rw [h] at hr3'; exact False.elim (Finset.disjoint_left.mp h23.symm hr3' ht2)
          · exact h.symm
      rw [hfeq]
      exact hdeg_V r hrV
    have hsum := Finset.sum_le_sum hfib_ge
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcast : (U'.card : ℝ) = V3.sum (fun r => ((fib r).card : ℝ)) := by
      rw [hcard_eq, Nat.cast_sum]
    linarith [show τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V3.card : ℝ) =
      (V3.card : ℝ) * (τ * ((V1 ∪ V2 ∪ V3).card : ℝ)) by ring]
  exact ⟨hub12, hub13, hub23, hlb1, hlb2, hlb3⟩

/-- Core extraction of a connected active component `(V1, V2, V3, U')` preserving exact full
degrees and walk connectivity. -/
lemma extract_active_component_core
    {τ : ℝ}
    {W1 W2 W3 : Finset ℝ²}
    {U : Finset (ℝ² × ℝ² × ℝ²)} (hU : U.Nonempty)
    (hinc : ∀ e ∈ U, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hdeg : ∀ e ∈ U, ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
      τ * (W1 ∪ W2 ∪ W3).card ≤ (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card) :
    ∃ V1 V2 V3 : Finset ℝ², ∃ U' : Finset (ℝ² × ℝ² × ℝ²),
      V1 ⊆ W1 ∧ V2 ⊆ W2 ∧ V3 ⊆ W3 ∧
      U'.Nonempty ∧ U' ⊆ U ∧
      (∀ e ∈ U', e.1 ∈ V1 ∧ e.2.1 ∈ V2 ∧ e.2.2 ∈ V3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) ∧
      (∀ p ∈ V1 ∪ V2 ∪ V3,
        τ * (W1 ∪ W2 ∪ W3).card ≤
          (U'.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card) ∧
      (∀ x ∈ V1 ∪ V2 ∪ V3, ∀ y ∈ V1 ∪ V2 ∪ V3,
        ∃ L : ℕ, ∃ γ : ℕ → ℝ²,
          γ 0 = x ∧ γ L = y ∧
          (∀ i ≤ L, γ i ∈ V1 ∪ V2 ∪ V3) ∧
          (∀ i < L,
            γ i ≠ γ (i + 1) ∧ ∃ e ∈ U',
              γ i ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) ∧
              γ (i + 1) ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²))) := by
  obtain ⟨e₀, he₀⟩ := hU
  let adjU : ℝ² → ℝ² → Prop := fun x y =>
    x ≠ y ∧ ∃ e ∈ U,
      x ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) ∧ y ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²)
  let reach : ℝ² → Prop := fun x =>
    ∃ L : ℕ, ∃ γ : ℕ → ℝ²,
      γ 0 = e₀.1 ∧ γ L = x ∧ ∀ i < L, adjU (γ i) (γ (i + 1))
  let V1 : Finset ℝ² := W1.filter reach
  let V2 : Finset ℝ² := W2.filter reach
  let V3 : Finset ℝ² := W3.filter reach
  let U' : Finset (ℝ² × ℝ² × ℝ²) := U.filter (fun e => reach e.1)
  let adjU' : ℝ² → ℝ² → Prop := fun x y =>
    x ≠ y ∧ ∃ e ∈ U',
      x ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) ∧ y ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²)
  have hreach_zero : reach e₀.1 :=
    ⟨0, fun _ => e₀.1, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hreach_step : ∀ {a b : ℝ²}, reach a → adjU a b → reach b := by
    rintro a b ⟨L, γ, h0, hlast, hstep⟩ hab
    let γ' : ℕ → ℝ² := fun i => if i ≤ L then γ i else b
    have hγ' : ∀ i, γ' i = if i ≤ L then γ i else b := fun _ => rfl
    refine ⟨L + 1, γ', ?_, ?_, ?_⟩
    · rw [hγ', if_pos (Nat.zero_le L)]
      exact h0
    · rw [hγ', if_neg (by omega)]
    · intro i hi
      rw [hγ' i, hγ' (i + 1)]
      by_cases hlt : i < L
      · rw [if_pos (by omega : i ≤ L), if_pos (by omega : i + 1 ≤ L)]
        exact hstep i hlt
      · have hi_eq : i = L := by omega
        rw [if_pos (by omega : i ≤ L), if_neg (by omega : ¬ i + 1 ≤ L), hi_eq, hlast]
        exact hab
  have hreach_triple : ∀ e ∈ U, ∀ {p q : ℝ²},
      p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) →
      q ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) →
      reach p → reach q := by
    intro e he p q hp hq hrp
    by_cases hpq : p = q
    · rw [← hpq]; exact hrp
    · exact hreach_step hrp ⟨hpq, e, he, hp, hq⟩
  have hV1_sub : V1 ⊆ W1 := Finset.filter_subset _ _
  have hV2_sub : V2 ⊆ W2 := Finset.filter_subset _ _
  have hV3_sub : V3 ⊆ W3 := Finset.filter_subset _ _
  have he₀U' : e₀ ∈ U' := Finset.mem_filter.mpr ⟨he₀, hreach_zero⟩
  have hU'_ne : U'.Nonempty := ⟨e₀, he₀U'⟩
  have hU'_sub : U' ⊆ U := Finset.filter_subset _ _
  have hinc' : ∀ e ∈ U', e.1 ∈ V1 ∧ e.2.1 ∈ V2 ∧ e.2.2 ∈ V3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] := by
    intro e he'
    obtain ⟨heU, hre1⟩ := Finset.mem_filter.mp he'
    obtain ⟨he1, he2, he3, hline⟩ := hinc e heU
    have hm1 : e.1 ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) := mem_triple_first e.1 e.2.1 e.2.2
    have hm2 : e.2.1 ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) := mem_triple_second e.1 e.2.1 e.2.2
    have hm3 : e.2.2 ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) := mem_triple_third e.1 e.2.1 e.2.2
    exact ⟨Finset.mem_filter.mpr ⟨he1, hre1⟩,
      Finset.mem_filter.mpr ⟨he2, hreach_triple e heU hm1 hm2 hre1⟩,
      Finset.mem_filter.mpr ⟨he3, hreach_triple e heU hm1 hm3 hre1⟩,
      hline⟩
  have he₀1_V : e₀.1 ∈ V1 ∪ V2 ∪ V3 := by
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (hinc' e₀ he₀U').1)
  have hreach_of_memV : ∀ p ∈ V1 ∪ V2 ∪ V3, reach p := by
    intro p hp
    simp only [Finset.mem_union] at hp
    rcases hp with (hp1 | hp2) | hp3
    · exact (Finset.mem_filter.mp hp1).2
    · exact (Finset.mem_filter.mp hp2).2
    · exact (Finset.mem_filter.mp hp3).2
  have hactive_of_reach : ∀ {p : ℝ²}, reach p →
      ∃ e ∈ U, p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) := by
    rintro p ⟨L, γ, h0, hlast, hstep⟩
    by_cases hL0 : L = 0
    · have hp_eq : p = e₀.1 := by rw [← hlast, hL0, h0]
      exact ⟨e₀, he₀, mem_triple_iff.mpr (Or.inl hp_eq)⟩
    · obtain ⟨_, e, heU, _, hsucc_mem⟩ := hstep (L - 1) (by omega)
      have hsucc_eq : γ ((L - 1) + 1) = p :=
        (congrArg γ (by omega : (L - 1) + 1 = L)).trans hlast
      rw [hsucc_eq] at hsucc_mem
      exact ⟨e, heU, hsucc_mem⟩
  have hdeg_W : ∀ p ∈ V1 ∪ V2 ∪ V3,
      τ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
        ((U'.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ) := by
    intro p hpV
    have hrp : reach p := hreach_of_memV p hpV
    obtain ⟨e_act, he_act, hp_act⟩ := hactive_of_reach hrp
    have hsub_filt : U.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) ⊆
        U'.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) := by
      intro t ht
      obtain ⟨htU, hpt⟩ := Finset.mem_filter.mp ht
      have hp_mem_t : p ∈ ({t.1, t.2.1, t.2.2} : Finset ℝ²) := mem_triple_iff.mpr hpt
      have ht1_mem_t : t.1 ∈ ({t.1, t.2.1, t.2.2} : Finset ℝ²) :=
        mem_triple_first t.1 t.2.1 t.2.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨htU, hreach_triple t htU hp_mem_t ht1_mem_t hrp⟩, hpt⟩
    exact le_trans (hdeg e_act he_act p hp_act) (Nat.cast_le.mpr (Finset.card_le_card hsub_filt))
  have hadjU'_sym : ∀ ⦃a b : ℝ²⦄, adjU' a b → adjU' b a := by
    rintro a b ⟨hne, e, he, ha, hb⟩
    exact ⟨hne.symm, e, he, hb, ha⟩
  have hmem_of_triple' : ∀ e ∈ U', ∀ {p : ℝ²},
      p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) → p ∈ V1 ∪ V2 ∪ V3 := by
    intro e he p hp
    obtain ⟨he1, he2, he3, _⟩ := hinc' e he
    simp only [Finset.mem_union]
    rcases mem_triple_iff.mp hp with hp_eq | hp_eq | hp_eq
    · rw [hp_eq]; exact Or.inl (Or.inl he1)
    · rw [hp_eq]; exact Or.inl (Or.inr he2)
    · rw [hp_eq]; exact Or.inr he3
  have hwalk_from_root : ∀ {x : ℝ²}, reach x →
      ∃ L : ℕ, ∃ γ : ℕ → ℝ²,
        γ 0 = e₀.1 ∧ γ L = x ∧
        (∀ i ≤ L, γ i ∈ V1 ∪ V2 ∪ V3) ∧
        (∀ i < L, adjU' (γ i) (γ (i + 1))) := by
    rintro x ⟨L, γ, h0, hlast, hstep⟩
    have hreach_on : ∀ k ≤ L, reach (γ k) := by
      intro k _
      exact ⟨k, γ, h0, rfl, fun j hj => hstep j (by omega)⟩
    have hstep' : ∀ i < L, adjU' (γ i) (γ (i + 1)) := by
      intro i hi
      obtain ⟨hne, e, heU, hm_cs, hm_su⟩ := hstep i hi
      have he1_mem : e.1 ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) :=
        mem_triple_first e.1 e.2.1 e.2.2
      have hre1 : reach e.1 := hreach_triple e heU hm_cs he1_mem (hreach_on i (by omega))
      exact ⟨hne, e, Finset.mem_filter.mpr ⟨heU, hre1⟩, hm_cs, hm_su⟩
    have hmem' : ∀ k ≤ L, γ k ∈ V1 ∪ V2 ∪ V3 := by
      intro k hk
      by_cases hL0 : L = 0
      · have hk0 : k = 0 := by omega
        rw [hk0, h0]
        exact he₀1_V
      · by_cases hk_lt : k < L
        · obtain ⟨_, e, heU', hm_k, _⟩ := hstep' k hk_lt
          exact hmem_of_triple' e heU' hm_k
        · obtain ⟨_, e, heU', _, hm_su⟩ := hstep' (L - 1) (by omega)
          have heq : γ ((L - 1) + 1) = γ k := congrArg γ (by omega)
          rw [heq] at hm_su
          exact hmem_of_triple' e heU' hm_su
    exact ⟨L, γ, h0, hlast, hmem', hstep'⟩
  have hconn' : ∀ x ∈ V1 ∪ V2 ∪ V3, ∀ y ∈ V1 ∪ V2 ∪ V3,
      ∃ L : ℕ, ∃ γ : ℕ → ℝ²,
        γ 0 = x ∧ γ L = y ∧
        (∀ i ≤ L, γ i ∈ V1 ∪ V2 ∪ V3) ∧
        (∀ i < L, adjU' (γ i) (γ (i + 1))) := by
    intro x hx y hy
    obtain ⟨Lx, γx, hx0, hxlast, hxmem, hxadj⟩ := hwalk_from_root (hreach_of_memV x hx)
    obtain ⟨Ly, γy, hy0, hylast, hymem, hyadj⟩ := hwalk_from_root (hreach_of_memV y hy)
    obtain ⟨γx_rev, hrx0, hrxlast, hrxmem, hrxadj⟩ :=
      walk_rev_nat hadjU'_sym hx0 hxlast hxmem hxadj
    obtain ⟨γ, hγ⟩ := walk_append_nat hrx0 hrxlast hrxmem hrxadj hy0 hylast hymem hyadj
    exact ⟨Lx + Ly, γ, hγ⟩
  exact ⟨V1, V2, V3, U', hV1_sub, hV2_sub, hV3_sub, hU'_ne, hU'_sub, hinc', hdeg_W, hconn'⟩

/-- Geometric, degree, and part-size balance properties derived on an extracted active component. -/
lemma active_component_properties
    {τ : ℝ} (hτ : 0 < τ)
    {W1 W2 W3 : Finset ℝ²}
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3) (h23 : Disjoint W2 W3)
    (hcol : NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²))
    {U : Finset (ℝ² × ℝ² × ℝ²)}
    (hinj : (U : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    {V1 V2 V3 : Finset ℝ²} {U' : Finset (ℝ² × ℝ² × ℝ²)}
    (hV1_sub : V1 ⊆ W1) (hV2_sub : V2 ⊆ W2) (hV3_sub : V3 ⊆ W3)
    (hU'_ne : U'.Nonempty) (hU'_sub : U' ⊆ U)
    (hinc' : ∀ e ∈ U', e.1 ∈ V1 ∧ e.2.1 ∈ V2 ∧ e.2.2 ∈ V3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hdeg_W : ∀ p ∈ V1 ∪ V2 ∪ V3,
      τ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
        ((U'.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ)) :
    Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
    V1 ∪ V2 ∪ V3 ⊆ W1 ∪ W2 ∪ W3 ∧
    NonCollinearFor 5 ((V1 ∪ V2 ∪ V3 : Finset ℝ²) : Set ℝ²) ∧
    (U' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) ∧
    3 * τ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ ((V1 ∪ V2 ∪ V3).card : ℝ) ∧
    (∀ p ∈ V1 ∪ V2 ∪ V3,
      τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤
        ((U'.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ)) ∧
    τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ (V1.card : ℝ) ∧
    τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ (V2.card : ℝ) ∧
    τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ (V3.card : ℝ) ∧
    U'.card ≤ V1.card * V2.card ∧
    U'.card ≤ V1.card * V3.card ∧
    U'.card ≤ V2.card * V3.card ∧
    τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V1.card : ℝ) ≤ (U'.card : ℝ) ∧
    τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V2.card : ℝ) ≤ (U'.card : ℝ) ∧
    τ * ((V1 ∪ V2 ∪ V3).card : ℝ) * (V3.card : ℝ) ≤ (U'.card : ℝ) ∧
    ((V1 ∪ V2 ∪ V3).card : ℝ) = (V1.card : ℝ) + (V2.card : ℝ) + (V3.card : ℝ) := by
  have hd12 : Disjoint V1 V2 :=
    Finset.disjoint_left.mpr (fun x hx1 hx2 => Finset.disjoint_left.mp h12 (hV1_sub hx1) (hV2_sub hx2))
  have hd13 : Disjoint V1 V3 :=
    Finset.disjoint_left.mpr (fun x hx1 hx3 => Finset.disjoint_left.mp h13 (hV1_sub hx1) (hV3_sub hx3))
  have hd23 : Disjoint V2 V3 :=
    Finset.disjoint_left.mpr (fun x hx2 hx3 => Finset.disjoint_left.mp h23 (hV2_sub hx2) (hV3_sub hx3))
  have hVW : V1 ∪ V2 ∪ V3 ⊆ W1 ∪ W2 ∪ W3 := by
    intro p hp
    simp only [Finset.mem_union] at hp ⊢
    rcases hp with (hp1 | hp2) | hp3
    · exact Or.inl (Or.inl (hV1_sub hp1))
    · exact Or.inl (Or.inr (hV2_sub hp2))
    · exact Or.inr (hV3_sub hp3)
  have hcol' : NonCollinearFor 5 ((V1 ∪ V2 ∪ V3 : Finset ℝ²) : Set ℝ²) :=
    nonCollinearFor_mono (fun p hp => Finset.mem_coe.mpr (hVW (Finset.mem_coe.mp hp))) hcol
  have hinj' : (U' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) :=
    hinj.mono (fun e he => Finset.mem_coe.mpr (hU'_sub (Finset.mem_coe.mp he)))
  have hVW_card : ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hVW)
  have hdeg_V : ∀ p ∈ V1 ∪ V2 ∪ V3,
      τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤
        ((U'.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ) := by
    intro p hpV
    exact le_trans (mul_le_mul_of_nonneg_left hVW_card (le_of_lt hτ)) (hdeg_W p hpV)
  let adj' : ℝ² → ℝ² → Prop := fun x y =>
    x ≠ y ∧ ∃ e ∈ U',
      x ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) ∧ y ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²)
  let N' : ℝ² → Finset ℝ² → Finset ℝ² := fun x W => W.filter (fun y => adj' x y)
  have hN'_mem : ∀ x W y, y ∈ W → adj' x y → y ∈ N' x W :=
    fun _ _ _ hyW hadj => Finset.mem_filter.mpr ⟨hyW, hadj⟩
  have hcross_W := cross_part_neighbor_card hd12 hd13 hd23 hinc' hinj' hdeg_W hN'_mem
  obtain ⟨e₀, he₀U'⟩ := hU'_ne
  obtain ⟨he₀1_V1, he₀2_V2, _, _⟩ := hinc' e₀ he₀U'
  have he₀1_V : e₀.1 ∈ V1 ∪ V2 ∪ V3 := by
    simp only [Finset.mem_union]; exact Or.inl (Or.inl he₀1_V1)
  have he₀2_V : e₀.2.1 ∈ V1 ∪ V2 ∪ V3 := by
    simp only [Finset.mem_union]; exact Or.inl (Or.inr he₀2_V2)
  have hV1_W : τ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ (V1.card : ℝ) :=
    le_trans (hcross_W e₀.2.1 he₀2_V V1 (Or.inl rfl) (Finset.disjoint_left.mp hd12.symm he₀2_V2))
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
  have hV2_W : τ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ (V2.card : ℝ) :=
    le_trans (hcross_W e₀.1 he₀1_V V2 (Or.inr (Or.inl rfl)) (Finset.disjoint_left.mp hd12 he₀1_V1))
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
  have hV3_W : τ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ (V3.card : ℝ) :=
    le_trans (hcross_W e₀.1 he₀1_V V3 (Or.inr (Or.inr rfl)) (Finset.disjoint_left.mp hd13 he₀1_V1))
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
  have hV_sum : ((V1 ∪ V2 ∪ V3).card : ℝ) = (V1.card : ℝ) + (V2.card : ℝ) + (V3.card : ℝ) := by
    have hnat : (V1 ∪ V2 ∪ V3).card = V1.card + V2.card + V3.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12]
    rw [hnat, Nat.cast_add, Nat.cast_add]
  have h3τW : 3 * τ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ ((V1 ∪ V2 ∪ V3).card : ℝ) := by linarith
  have hV1_V : τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ (V1.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hVW_card (le_of_lt hτ)) hV1_W
  have hV2_V : τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ (V2.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hVW_card (le_of_lt hτ)) hV2_W
  have hV3_V : τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ (V3.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hVW_card (le_of_lt hτ)) hV3_W
  obtain ⟨hub12, hub13, hub23, hlb1, hlb2, hlb3⟩ :=
    incidence_card_bounds hd12 hd13 hd23 hinc' hinj' hdeg_V
  exact ⟨hd12, hd13, hd23, hVW, hcol', hinj', h3τW, hdeg_V, hV1_V, hV2_V, hV3_V,
    hub12, hub13, hub23, hlb1, hlb2, hlb3, hV_sum⟩

/- ### Part 3: Main reduction -/

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1.H2 := by
  intro h_high h_low τ hτ
  have h3τ : 0 < 3 * τ := by linarith
  by_cases hτ_ge : (1 / 4 : ℝ) ≤ τ
  · obtain ⟨d, c₁, hc₁, N₁, hcurve⟩ := h_high τ hτ_ge
    refine ⟨d, c₁ * (3 * τ), mul_pos hc₁ h3τ, max 1 (Nat.ceil ((N₁ : ℝ) / (3 * τ))), ?_⟩
    intro W1 W2 W3 h12 h13 h23 hN hcol U hU hinc hinj hdeg
    obtain ⟨V1, V2, V3, U', hV1_sub, hV2_sub, hV3_sub, hU'_ne, hU'_sub, hinc', hdeg_W, _⟩ :=
      extract_active_component_core hU hinc hdeg
    obtain ⟨hd12, hd13, hd23, hVW, hcol', hinj', h3τW, hdeg_V, hV1_V, hV2_V, hV3_V,
      hub12, hub13, hub23, hlb1, hlb2, hlb3, hV_sum⟩ :=
      active_component_properties hτ h12 h13 h23 hcol hinj
        hV1_sub hV2_sub hV3_sub hU'_ne hU'_sub hinc' hdeg_W
    have hN₁_le : N₁ ≤ (V1 ∪ V2 ∪ V3).card := by
      have hceil_le : Nat.ceil ((N₁ : ℝ) / (3 * τ)) ≤ (W1 ∪ W2 ∪ W3).card :=
        le_trans (le_max_right 1 _) hN
      have hdiv_le : (N₁ : ℝ) / (3 * τ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil_le)
      have hmul := mul_le_mul_of_nonneg_right hdiv_le (le_of_lt h3τ)
      rw [div_mul_cancel₀ (N₁ : ℝ) (ne_of_gt h3τ)] at hmul
      have hN₁_real : (N₁ : ℝ) ≤ ((V1 ∪ V2 ∪ V3).card : ℝ) := by linarith
      exact Nat.cast_le.mp hN₁_real
    obtain ⟨e₀, he₀⟩ := hU'_ne
    have hm_pos : (0 : ℝ) < ((V1 ∪ V2 ∪ V3).card : ℝ) := by
      have he₀1 : e₀.1 ∈ V1 ∪ V2 ∪ V3 := by
        simp only [Finset.mem_union]; exact Or.inl (Or.inl (hinc' e₀ he₀).1)
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e₀.1, he₀1⟩)
    have hub23_r : (U'.card : ℝ) ≤ (V2.card : ℝ) * (V3.card : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hub23
      rw [Nat.cast_mul] at h; exact h
    have hub13_r : (U'.card : ℝ) ≤ (V1.card : ℝ) * (V3.card : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hub13
      rw [Nat.cast_mul] at h; exact h
    have hub12_r : (U'.card : ℝ) ≤ (V1.card : ℝ) * (V2.card : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hub12
      rw [Nat.cast_mul] at h; exact h
    have h1_lt : (V1.card : ℝ) < 2 * τ * ((V1 ∪ V2 ∪ V3).card : ℝ) :=
      high_density_part_lt hτ_ge hm_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by linarith) (le_trans hlb1 hub23_r)
    have h2_lt : (V2.card : ℝ) < 2 * τ * ((V1 ∪ V2 ∪ V3).card : ℝ) :=
      high_density_part_lt hτ_ge hm_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by linarith) (le_trans hlb2 hub13_r)
    have h3_lt : (V3.card : ℝ) < 2 * τ * ((V1 ∪ V2 ∪ V3).card : ℝ) :=
      high_density_part_lt hτ_ge hm_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by linarith) (le_trans hlb3 hub12_r)
    let adj' : ℝ² → ℝ² → Prop := fun x y =>
      x ≠ y ∧ ∃ e ∈ U',
        x ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) ∧ y ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²)
    let N' : ℝ² → Finset ℝ² → Finset ℝ² := fun x W => W.filter (fun y => adj' x y)
    have hN'_mem : ∀ x W y, y ∈ W → adj' x y → y ∈ N' x W :=
      fun _ _ _ hyW hadj => Finset.mem_filter.mpr ⟨hyW, hadj⟩
    have hN'_sub : ∀ x W, N' x W ⊆ W := fun _ _ => Finset.filter_subset _ _
    have hN'_adj : ∀ x W z, z ∈ N' x W → adj' x z :=
      fun _ _ _ hz => (Finset.mem_filter.mp hz).2
    have hcross_V := cross_part_neighbor_card hd12 hd13 hd23 hinc' hinj' hdeg_V hN'_mem
    have hadj'_sym : ∀ ⦃a b : ℝ²⦄, adj' a b → adj' b a := by
      rintro a b ⟨hne, e, he, ha, hb⟩
      exact ⟨hne.symm, e, he, hb, ha⟩
    have hcommon : ∀ x ∈ V1 ∪ V2 ∪ V3, ∀ y ∈ V1 ∪ V2 ∪ V3,
        ∃ z ∈ V1 ∪ V2 ∪ V3, adj' x z ∧ adj' z y :=
      fun _ hx _ hy =>
        high_density_common_neighbor hd12 hd13 hd23 h1_lt h2_lt h3_lt hadj'_sym
          hN'_sub hN'_adj hcross_V hx hy
    obtain ⟨F, hF_ne, hF_deg, hF_zeros⟩ :=
      hcurve V1 V2 V3 hd12 hd13 hd23 hN₁_le hcol' U' ⟨e₀, he₀⟩ hinc' hinj' hdeg_V
        hV1_V hV2_V hV3_V h1_lt h2_lt h3_lt hub12 hub13 hub23 hlb1 hlb2 hlb3
        (by
          intro x hx W hW hxW
          refine le_trans (hcross_V x hx W hW hxW) (Nat.cast_le.mpr (Finset.card_le_card ?_))
          intro y hy
          exact Finset.mem_filter.mpr (Finset.mem_filter.mp hy))
        hcommon
    have hfilt_sub : (V1 ∪ V2 ∪ V3).filter (fun p => eval (fun i => p i) F = 0) ⊆
        (W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0) := by
      intro p hp
      obtain ⟨hpV, hpF⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hVW hpV, hpF⟩
    have hfilt_le : (((V1 ∪ V2 ∪ V3).filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) ≤
        (((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hfilt_sub)
    refine ⟨F, hF_ne, hF_deg, ?_⟩
    have hc_scale : c₁ * (3 * τ) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
        c₁ * ((V1 ∪ V2 ∪ V3).card : ℝ) := by
      calc c₁ * (3 * τ) * ((W1 ∪ W2 ∪ W3).card : ℝ)
          = c₁ * (3 * τ * ((W1 ∪ W2 ∪ W3).card : ℝ)) := by ring
        _ ≤ c₁ * ((V1 ∪ V2 ∪ V3).card : ℝ) := mul_le_mul_of_nonneg_left h3τW (le_of_lt hc₁)
    linarith
  · have hτ_lt : τ < 1 / 4 := not_le.mp hτ_ge
    obtain ⟨d, c₁, hc₁, N₁, hcurve⟩ := h_low τ hτ hτ_lt
    refine ⟨d, c₁ * (3 * τ), mul_pos hc₁ h3τ, max 1 (Nat.ceil ((N₁ : ℝ) / (3 * τ))), ?_⟩
    intro W1 W2 W3 h12 h13 h23 hN hcol U hU hinc hinj hdeg
    obtain ⟨V1, V2, V3, U', hV1_sub, hV2_sub, hV3_sub, hU'_ne, hU'_sub, hinc', hdeg_W, hconn'⟩ :=
      extract_active_component_core hU hinc hdeg
    obtain ⟨hd12, hd13, hd23, hVW, hcol', hinj', h3τW, hdeg_V, hV1_V, hV2_V, hV3_V,
      hub12, hub13, hub23, hlb1, hlb2, hlb3, _⟩ :=
      active_component_properties hτ h12 h13 h23 hcol hinj
        hV1_sub hV2_sub hV3_sub hU'_ne hU'_sub hinc' hdeg_W
    have hN₁_le : N₁ ≤ (V1 ∪ V2 ∪ V3).card := by
      have hceil_le : Nat.ceil ((N₁ : ℝ) / (3 * τ)) ≤ (W1 ∪ W2 ∪ W3).card :=
        le_trans (le_max_right 1 _) hN
      have hdiv_le : (N₁ : ℝ) / (3 * τ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil_le)
      have hmul := mul_le_mul_of_nonneg_right hdiv_le (le_of_lt h3τ)
      rw [div_mul_cancel₀ (N₁ : ℝ) (ne_of_gt h3τ)] at hmul
      have hN₁_real : (N₁ : ℝ) ≤ ((V1 ∪ V2 ∪ V3).card : ℝ) := by linarith
      exact Nat.cast_le.mp hN₁_real
    obtain ⟨e₀, he₀⟩ := hU'_ne
    have hV_ne : (V1 ∪ V2 ∪ V3).Nonempty :=
      ⟨e₀.1, by simp only [Finset.mem_union]; exact Or.inl (Or.inl (hinc' e₀ he₀).1)⟩
    let adj' : ℝ² → ℝ² → Prop := fun x y =>
      x ≠ y ∧ ∃ e ∈ U',
        x ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²) ∧ y ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²)
    let N' : ℝ² → Finset ℝ² → Finset ℝ² := fun x W => W.filter (fun y => adj' x y)
    let Ncl' : ℝ² → Finset ℝ² := fun x => (V1 ∪ V2 ∪ V3).filter (fun z => z = x ∨ adj' x z)
    have hN'_mem : ∀ x W y, y ∈ W → adj' x y → y ∈ N' x W :=
      fun _ _ _ hyW hadj => Finset.mem_filter.mpr ⟨hyW, hadj⟩
    have hN'_sub : ∀ x W, N' x W ⊆ W := fun _ _ => Finset.filter_subset _ _
    have hN'_adj : ∀ x W z, z ∈ N' x W → adj' x z :=
      fun _ _ _ hz => (Finset.mem_filter.mp hz).2
    have hcross_V := cross_part_neighbor_card hd12 hd13 hd23 hinc' hinj' hdeg_V hN'_mem
    have hNcl'_sub : ∀ x ∈ V1 ∪ V2 ∪ V3, Ncl' x ⊆ V1 ∪ V2 ∪ V3 :=
      fun _ _ => Finset.filter_subset _ _
    have hNcl'_adj : ∀ x ∈ V1 ∪ V2 ∪ V3, ∀ z ∈ Ncl' x, z = x ∨ adj' x z :=
      fun _ _ _ hz => (Finset.mem_filter.mp hz).2
    have hNcl'_mem : ∀ x ∈ V1 ∪ V2 ∪ V3, ∀ z ∈ V1 ∪ V2 ∪ V3,
        (z = x ∨ adj' x z) → z ∈ Ncl' x :=
      fun _ _ _ hzV hor => Finset.mem_filter.mpr ⟨hzV, hor⟩
    have hclosed : ∀ x ∈ V1 ∪ V2 ∪ V3,
        1 + 2 * τ * ((V1 ∪ V2 ∪ V3).card : ℝ) ≤ ((Ncl' x).card : ℝ) :=
      fun _ hx =>
        closed_nhd_card_ge hd12 hd13 hd23 hN'_sub hN'_adj hcross_V hNcl'_mem hx
    have hadj'_sym : ∀ ⦃a b : ℝ²⦄, adj' a b → adj' b a := by
      rintro a b ⟨hne, e, he, ha, hb⟩
      exact ⟨hne.symm, e, he, hb, ha⟩
    have hdiam : ∀ x ∈ V1 ∪ V2 ∪ V3, ∀ y ∈ V1 ∪ V2 ∪ V3,
        ∃ L ≤ Nat.ceil (3 / (2 * τ)), ∃ γ : Fin (L + 1) → ℝ²,
          γ 0 = x ∧ γ (Fin.last L) = y ∧
          (∀ i : Fin (L + 1), γ i ∈ V1 ∪ V2 ∪ V3) ∧
          (∀ i : Fin L, adj' (γ i.castSucc) (γ i.succ)) := by
      intro x hx y hy
      obtain ⟨L, _, hL_ceil, γ, hγ⟩ :=
        shortest_path_diameter_lt hτ hV_ne hadj'_sym hNcl'_sub hNcl'_adj hclosed
          (hconn' x hx y hy)
      exact ⟨L, hL_ceil, γ, hγ⟩
    obtain ⟨F, hF_ne, hF_deg, hF_zeros⟩ :=
      hcurve V1 V2 V3 hd12 hd13 hd23 hN₁_le hcol' U' ⟨e₀, he₀⟩ hinc' hinj' hdeg_V
        hV1_V hV2_V hV3_V hub12 hub13 hub23 hlb1 hlb2 hlb3
        (by
          intro x hx W hW hxW
          refine le_trans (hcross_V x hx W hW hxW) (Nat.cast_le.mpr (Finset.card_le_card ?_))
          intro y hy
          exact Finset.mem_filter.mpr (Finset.mem_filter.mp hy))
        hdiam
    have hfilt_sub : (V1 ∪ V2 ∪ V3).filter (fun p => eval (fun i => p i) F = 0) ⊆
        (W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0) := by
      intro p hp
      obtain ⟨hpV, hpF⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hVW hpV, hpF⟩
    have hfilt_le : (((V1 ∪ V2 ∪ V3).filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) ≤
        (((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hfilt_sub)
    refine ⟨F, hF_ne, hF_deg, ?_⟩
    have hc_scale : c₁ * (3 * τ) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
        c₁ * ((V1 ∪ V2 ∪ V3).card : ℝ) := by
      calc c₁ * (3 * τ) * ((W1 ∪ W2 ∪ W3).card : ℝ)
          = c₁ * (3 * τ * ((W1 ∪ W2 ∪ W3).card : ℝ)) := by ring
        _ ≤ c₁ * ((V1 ∪ V2 ∪ V3).card : ℝ) := mul_le_mul_of_nonneg_left h3τW (le_of_lt hc₁)
    linarith

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1_H2_R2
