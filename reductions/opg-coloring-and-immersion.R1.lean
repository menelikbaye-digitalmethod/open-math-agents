import OMAStatements.S_opg_coloring_and_immersion

-- Reduction opg-coloring-and-immersion.R1 of Coloring and immersion
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Coloring and immersion: `t ≤ 2` proved here, the published range `3 ≤ t ≤ 7`, the open rest

The cases `t = 1` and `t = 2` are proved in this file.

* `t = 1`: chromatic number at least one means there is a vertex, and one vertex immerses `K_1`.
* `t = 2`: a graph without edges is coloured by one colour, so chromatic number at least two
  gives an edge, and an edge immerses `K_2`.

What is left is split by `t`.

* `H1`: `3 ≤ t ≤ 7`. These are published theorems (the cases `t ≤ 4` are classical; Lescure and
  Meyniel 1989 for `t = 5, 6`; DeVos, Kawarabayashi, Mohar and Okamura 2010, "Immersing small
  complete graphs", for `t ≤ 7`: minimum degree `t - 1` already forces an immersion of `K_t`).
* `H2`: `t ≥ 8`, the open part of the conjecture.
-/

namespace OMA.R_opg_coloring_and_immersion_R1

open OMA.S_opg_coloring_and_immersion

/-- The conjecture for `3 ≤ t ≤ 7`. -/
def H1 : Prop :=
  ∀ (t : ℕ), 3 ≤ t → t ≤ 7 → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber → ImmersesComplete G t

/-- The conjecture for `t ≥ 8`. -/
def H2 : Prop :=
  ∀ (t : ℕ), 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber → ImmersesComplete G t

/-- Chromatic number at least one gives an immersion of `K_1`. -/
lemma immerses_one {V : Type} (G : SimpleGraph V) (h : ((1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    ImmersesComplete G 1 := by
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    rw [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty] at h
    simp at h
  obtain ⟨v⟩ := hne
  have key : ∀ i j : Fin 1, ¬ i < j := by decide
  refine ⟨fun _ => v, fun a b _ => Subsingleton.elim a b, fun _ _ => SimpleGraph.Walk.nil, ?_, ?_⟩
  · intro i j hij
    exact absurd hij (key i j)
  · intro i j i' j' hij
    exact absurd hij (key i j)

/-- Chromatic number at least two gives an edge. -/
lemma exists_adj {V : Type} (G : SimpleGraph V) (h : ((2 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    ∃ u v : V, G.Adj u v := by
  by_contra hno
  push_neg at hno
  have hc : G.Colorable 1 := ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun {a b} hab => absurd hab (hno a b))⟩
  have h1 : G.chromaticNumber ≤ ((1 : ℕ) : ℕ∞) := hc.chromaticNumber_le
  have h2 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := h.trans h1
  have h3 : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
  omega

/-- Chromatic number at least two gives an immersion of `K_2`. -/
lemma immerses_two {V : Type} (G : SimpleGraph V) (h : ((2 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    ImmersesComplete G 2 := by
  classical
  obtain ⟨u, v, huv⟩ := exists_adj G h
  have hreach : ∀ i j : Fin 2, G.Reachable (![u, v] i) (![u, v] j) := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [SimpleGraph.Reachable.refl u, huv.reachable, huv.symm.reachable,
      SimpleGraph.Reachable.refl v]
  have key : ∀ i j i' j' : Fin 2, i < j → i' < j' → (i, j) = (i', j') := by decide
  refine ⟨![u, v], ?_, fun i j => (hreach i j).some.bypass, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab huv.ne
    · exact absurd hab huv.ne'
    · rfl
  · intro i j _
    exact SimpleGraph.Walk.bypass_isPath _
  · intro i j i' j' hij hij' hne
    exact absurd (key i j i' j' hij hij') hne

theorem main : H1 → H2 → type_of% @OMA.S_opg_coloring_and_immersion.main := by
  intro h1 h2 t ht V _ G hχ
  rcases Nat.lt_or_ge t 3 with h3 | h3
  · have h12 : t = 1 ∨ t = 2 := by omega
    rcases h12 with rfl | rfl
    · exact immerses_one G hχ
    · exact immerses_two G hχ
  · rcases Nat.lt_or_ge t 8 with h8 | h8
    · exact h1 t h3 (by omega) V G hχ
    · exact h2 t h8 V G hχ

end OMA.R_opg_coloring_and_immersion_R1
