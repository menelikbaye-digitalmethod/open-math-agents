import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1

/-!
# Reduction of the Small Derived Johnson Coloring Cases to Steiner Systems

Reduces `Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H1` (non-colorability of
`J(10, 4)` in 7 colors, `J(15, 5)` in 11 colors, and `J(17, 5)` in 13 colors) into
three independent, classical Steiner-system obstructions via a single clique-bijection
lemma:

- `H1`: Non-existence of a large set `LS(3, 4, 10)` of 7 pairwise disjoint Steiner
  quadruple systems `S(3, 4, 10)` (Kramer–Mesner / Brouwer).
- `H2`: Non-existence of a Steiner system `S(4, 5, 15)` (Mendelsohn–Hung 1972).
- `H3`: Non-existence of a Steiner system `S(4, 5, 17)` (Östergård–Pottonen 2008).
-/

open Finset SimpleGraph

namespace OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1

/-- Non-existence of 7 pairwise disjoint Steiner quadruple systems `S(3, 4, 10)`. -/
def H1 : Prop :=
  ¬ ∃ S : Fin 7 → Finset (Finset (Fin 10)),
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∀ i, (∀ B ∈ S i, B.card = 4) ∧
      (∀ T : Finset (Fin 10), T.card = 3 → ∃! B ∈ S i, T ⊆ B))

/-- Non-existence of a Steiner system `S(4, 5, 15)`. -/
def H2 : Prop :=
  ¬ ∃ S : Finset (Finset (Fin 15)),
    (∀ B ∈ S, B.card = 5) ∧
    (∀ T : Finset (Fin 15), T.card = 4 → ∃! B ∈ S, T ⊆ B)

/-- Non-existence of a Steiner system `S(4, 5, 17)`. -/
def H3 : Prop :=
  ¬ ∃ S : Finset (Finset (Fin 17)),
    (∀ B ∈ S, B.card = 5) ∧
    (∀ T : Finset (Fin 17), T.card = 4 → ∃! B ∈ S, T ⊆ B)

/-- Any `(n - k + 1)`-coloring of the Johnson graph `J(n, k)` yields `n - k + 1`
pairwise disjoint Steiner systems `S(k - 1, k, n)`. -/
lemma colorable_imp_large_set {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hcol : (johnson n k).Colorable (n - k + 1)) :
    ∃ S : Fin (n - k + 1) → Finset (Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ i, (∀ B ∈ S i, B.card = k) ∧
        (∀ T : Finset (Fin n), T.card = k - 1 → ∃! B ∈ S i, T ⊆ B)) := by
  classical
  obtain ⟨c⟩ := hcol
  let S (i : Fin (n - k + 1)) : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun B => ∃ hB : B.card = k, c ⟨B, hB⟩ = i)
  refine ⟨S, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro B hBi hBj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hBi hBj
    obtain ⟨hB1, hc1⟩ := hBi
    obtain ⟨hB2, hc2⟩ := hBj
    exact hij (hc1.symm.trans hc2)
  · intro i
    refine ⟨?_, ?_⟩
    · intro B hB
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact hB.1
    · intro T hT
      let Tc := ↥(Tᶜ : Finset (Fin n))
      have hnot (x : Tc) : (x : Fin n) ∉ T := Finset.mem_compl.mp x.property
      have hcard_ins (x : Tc) : (insert (x : Fin n) T).card = k := by
        rw [Finset.card_insert_of_notMem (hnot x), hT]
        omega
      let f (x : Tc) : Fin (n - k + 1) := c ⟨insert (x : Fin n) T, hcard_ins x⟩
      have hinj : Function.Injective f := by
        intro x y hxy
        by_contra hne
        have hne' : (x : Fin n) ≠ y := fun h => hne (Subtype.ext h)
        have hinter : insert (x : Fin n) T ∩ insert (y : Fin n) T = T := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          by_cases hz : z ∈ T
          · simp [hz]
          · simp only [hz, or_false, iff_false, not_and]
            exact fun h1 h2 => hne' (h1.symm.trans h2)
        have hadj : (johnson n k).Adj ⟨insert (x : Fin n) T, hcard_ins x⟩
            ⟨insert (y : Fin n) T, hcard_ins y⟩ := by
          change (insert (x : Fin n) T ∩ insert (y : Fin n) T).card + 1 = k
          rw [hinter, hT]
          omega
        exact c.valid hadj hxy
      have hcardTc : Fintype.card Tc = Fintype.card (Fin (n - k + 1)) := by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, hT]
        omega
      have hsurj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcardTc⟩).2
      obtain ⟨x, hx⟩ := hsurj i
      refine ⟨insert (x : Fin n) T, ⟨?_, Finset.subset_insert _ _⟩, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcard_ins x, hx⟩
      · rintro B ⟨hBS, hTB⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hBS
        obtain ⟨hBcard, hBc⟩ := hBS
        have hsdiff : (B \ T).card = 1 := by
          rw [Finset.card_sdiff_of_subset hTB, hBcard, hT]
          omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiff
        have hymem : y ∈ B \ T := by rw [hy]; exact Finset.mem_singleton_self y
        have hynot : y ∉ T := (Finset.mem_sdiff.mp hymem).2
        have hBeq : insert y T = B := by
          rw [Finset.insert_eq, ← hy, Finset.sdiff_union_of_subset hTB]
        let y' : Tc := ⟨y, Finset.mem_compl.mpr hynot⟩
        have hfy : f y' = i := by
          have : (⟨insert (y' : Fin n) T, hcard_ins y'⟩ : {s : Finset (Fin n) // s.card = k}) =
              ⟨B, hBcard⟩ := Subtype.ext hBeq
          rw [show f y' = c ⟨insert (y' : Fin n) T, hcard_ins y'⟩ from rfl, this, hBc]
        have hxy : y' = x := hinj (hfy.trans hx.symm)
        rw [← hBeq, show y = (y' : Fin n) from rfl, hxy]

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · intro hcol
    exact h1 (colorable_imp_large_set (n := 10) (k := 4) (by decide) (by decide) hcol)
  · intro hcol
    obtain ⟨S, _, hS⟩ := colorable_imp_large_set (n := 15) (k := 5) (by decide) (by decide) hcol
    exact h2 ⟨S 0, hS 0⟩
  · intro hcol
    obtain ⟨S, _, hS⟩ := colorable_imp_large_set (n := 17) (k := 5) (by decide) (by decide) hcol
    exact h3 ⟨S 0, hS 0⟩

end OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1
