import OMAStatements.S_mo_290906

/-!
Disproof of MathOverflow 290906 (abundance of "full" couples).

For any `k ≥ 2`, take the ground set `G = Fin k × Fin k`. For each row `i : Fin k`, let `bottom k i`
be the complement of row `i`, and for each `(i, j) : Fin k × Fin k`, let `top k i j` be `bottom k i`
with `(i, j)` added. Let `family k` consist of `∅`, all `k` sets `bottom k i`, and all `k^2` sets
`top k i j`. Then `|family k| ≤ k^2 + k + 1`, and for every `i, j : Fin k` the unique maximal proper
subset of `top k i j` in `family k` is `bottom k i`. Consequently, every `a = (r, c) : Fin k × Fin k`
is full in all `(k - 1) * k` distinct sets `top k i j` with `i ≠ r`, so
`|fullSet (family k) a| / |family k| ≥ (k - 1) * k / (k^2 + k + 1) → 1` as `k → ∞`.
-/

namespace MO290906Disproof

open OMA.S_mo_290906

/-- The complement of row `i` in `Fin k × Fin k`. -/
def bottom (k : ℕ) (i : Fin k) : Finset (Fin k × Fin k) :=
  (Finset.univ.erase i) ×ˢ (Finset.univ : Finset (Fin k))

/-- The complement of row `i` together with the single entry `(i, j)`. -/
def top (k : ℕ) (i j : Fin k) : Finset (Fin k × Fin k) :=
  insert (i, j) (bottom k i)

/-- The family of all `bottom k i` for `i : Fin k`. -/
def bottoms (k : ℕ) : Finset (Finset (Fin k × Fin k)) :=
  Finset.univ.image (bottom k)

/-- The family of all `top k i j` for `(i, j) : Fin k × Fin k`. -/
def tops (k : ℕ) : Finset (Finset (Fin k × Fin k)) :=
  Finset.univ.image fun p : Fin k × Fin k => top k p.1 p.2

/-- The counterexample family `{∅} ∪ {bottom k i} ∪ {top k i j}` on `Fin k × Fin k`. -/
def family (k : ℕ) : Finset (Finset (Fin k × Fin k)) :=
  insert ∅ (bottoms k ∪ tops k)

private lemma mem_bottom {k : ℕ} {i : Fin k} {p : Fin k × Fin k} :
    p ∈ bottom k i ↔ p.1 ≠ i := by
  simp [bottom]

private lemma not_mem_bottom_self (k : ℕ) (i j : Fin k) :
    (i, j) ∉ bottom k i := by
  simp [bottom]

private lemma mem_top {k : ℕ} {i j : Fin k} {p : Fin k × Fin k} :
    p ∈ top k i j ↔ p = (i, j) ∨ p.1 ≠ i := by
  simp [top, bottom]

private lemma card_bottom (k : ℕ) (i : Fin k) :
    (bottom k i).card = (k - 1) * k := by
  simp [bottom, Finset.card_product, Finset.card_erase_of_mem]

private lemma card_top (k : ℕ) (i j : Fin k) :
    (top k i j).card = (k - 1) * k + 1 := by
  rw [top, Finset.card_insert_of_notMem (not_mem_bottom_self k i j), card_bottom]

private lemma exists_ne_fin {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ i' : Fin k, i' ≠ i := by
  by_cases h : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro heq
    have : (1 : ℕ) = i.val := congrArg Fin.val heq
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro heq
    have : (0 : ℕ) = i.val := congrArg Fin.val heq
    omega

private lemma bottom_nonempty {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : (bottom k i).Nonempty := by
  obtain ⟨i', hi'⟩ := exists_ne_fin hk i
  exact ⟨(i', i), mem_bottom.mpr hi'⟩

private lemma family_nonempty (k : ℕ) : (family k).Nonempty :=
  ⟨∅, Finset.mem_insert_self _ _⟩

private lemma bottom_mem_family (k : ℕ) (i : Fin k) : bottom k i ∈ family k := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma top_mem_family (k : ℕ) (i j : Fin k) : top k i j ∈ family k := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
  exact Finset.mem_image_of_mem (fun p : Fin k × Fin k => top k p.1 p.2) (Finset.mem_univ (i, j))

private lemma top_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (fun p : Fin k × Fin k => top k p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  dsimp only at h
  have hi : i₁ = i₂ := by
    by_contra hne
    obtain ⟨j₁', hj₁'⟩ := exists_ne_fin hk j₁
    have hmem2 : (i₁, j₁') ∈ top k i₂ j₂ := mem_top.mpr (Or.inr hne)
    have hmem1 : (i₁, j₁') ∈ top k i₁ j₁ := h ▸ hmem2
    rcases mem_top.mp hmem1 with heq | hcontra
    · exact hj₁' (congrArg Prod.snd heq)
    · exact hcontra rfl
  subst hi
  have hmem : (i₁, j₁) ∈ top k i₁ j₂ := h ▸ mem_top.mpr (Or.inl rfl)
  rcases mem_top.mp hmem with heq | hcontra
  · exact heq
  · exact False.elim (hcontra rfl)

private lemma bottom_mem_lowerFamily (k : ℕ) (i j : Fin k) :
    bottom k i ∈ lowerFamily (family k) (top k i j) := by
  simp only [lowerFamily, Finset.mem_filter]
  exact ⟨bottom_mem_family k i, Finset.ssubset_insert (not_mem_bottom_self k i j)⟩

private lemma bottom_mem_maxSets (k : ℕ) (i j : Fin k) :
    bottom k i ∈ maxSets (lowerFamily (family k) (top k i j)) := by
  simp only [maxSets, Finset.mem_filter]
  refine ⟨bottom_mem_lowerFamily k i j, ?_⟩
  intro Z hZ hlt
  simp only [lowerFamily, Finset.mem_filter] at hZ
  have h1 : (bottom k i).card < Z.card := Finset.card_lt_card hlt
  have h2 : Z.card < (top k i j).card := Finset.card_lt_card hZ.2
  rw [card_bottom] at h1
  rw [card_top] at h2
  omega

private lemma eq_bottom_of_mem_maxSets {k : ℕ} (hk : 2 ≤ k) (i j : Fin k)
    {X : Finset (Fin k × Fin k)} (hX : X ∈ maxSets (lowerFamily (family k) (top k i j))) :
    X = bottom k i := by
  simp only [maxSets, Finset.mem_filter] at hX
  rcases hX with ⟨hXlow, hXmax⟩
  simp only [lowerFamily, Finset.mem_filter] at hXlow
  rcases hXlow with ⟨hXfam, hXsub⟩
  rw [family, Finset.mem_insert, Finset.mem_union] at hXfam
  rcases hXfam with rfl | hbot | htop
  · exfalso
    exact hXmax (bottom k i) (bottom_mem_lowerFamily k i j)
      (Finset.empty_ssubset.mpr (bottom_nonempty hk i))
  · rw [bottoms, Finset.mem_image] at hbot
    rcases hbot with ⟨i', -, rfl⟩
    by_cases hi : i' = i
    · exact congrArg (bottom k) hi
    · exfalso
      obtain ⟨j', hj'⟩ := exists_ne_fin hk j
      have hmem1 : (i, j') ∈ bottom k i' := mem_bottom.mpr (Ne.symm hi)
      have hmem2 : (i, j') ∈ top k i j := hXsub.1 hmem1
      rcases mem_top.mp hmem2 with heq | hcontra
      · exact hj' (congrArg Prod.snd heq)
      · exact hcontra rfl
  · rw [tops, Finset.mem_image] at htop
    rcases htop with ⟨⟨i', j'⟩, -, rfl⟩
    have hlt : (top k i' j').card < (top k i j).card := Finset.card_lt_card hXsub
    rw [card_top, card_top] at hlt
    omega

private lemma isFull_top {k : ℕ} (hk : 2 ≤ k) (a : Fin k × Fin k) (i j : Fin k) (ha : a.1 ≠ i) :
    IsFull (family k) a (top k i j) := by
  refine ⟨⟨bottom k i, bottom_mem_maxSets k i j⟩, ?_⟩
  intro X hX
  rw [eq_bottom_of_mem_maxSets hk i j hX]
  exact mem_bottom.mpr ha

private lemma card_family_le (k : ℕ) : (family k).card ≤ k + k * k + 1 := by
  have h1 : (family k).card ≤ (bottoms k ∪ tops k).card + 1 := Finset.card_insert_le _ _
  have h2 : (bottoms k ∪ tops k).card ≤ (bottoms k).card + (tops k).card :=
    Finset.card_union_le _ _
  have h3 : (bottoms k).card ≤ k := by
    calc (bottoms k).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp
  have h4 : (tops k).card ≤ k * k := by
    calc (tops k).card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_image_le
    _ = k * k := by simp
  omega

private lemma card_fullSet_ge {k : ℕ} (hk : 2 ≤ k) (a : Fin k × Fin k) :
    (k - 1) * k ≤ (fullSet (family k) a).card := by
  let S : Finset (Finset (Fin k × Fin k)) :=
    ((Finset.univ.erase a.1) ×ˢ (Finset.univ : Finset (Fin k))).image
      (fun p : Fin k × Fin k => top k p.1 p.2)
  have hS_sub : S ⊆ fullSet (family k) a := by
    intro Y hY
    rw [Finset.mem_image] at hY
    rcases hY with ⟨⟨i, j⟩, hij, rfl⟩
    rw [Finset.mem_product, Finset.mem_erase] at hij
    simp only [fullSet, Finset.mem_filter]
    exact ⟨top_mem_family k i j, isFull_top hk a i j (Ne.symm hij.1.1)⟩
  have hS_card : S.card = (k - 1) * k := by
    rw [Finset.card_image_of_injective _ (top_injective hk)]
    simp [Finset.card_product, Finset.card_erase_of_mem]
  calc (k - 1) * k = S.card := hS_card.symm
    _ ≤ (fullSet (family k) a).card := Finset.card_le_card hS_sub

end MO290906Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290906.main) := by
  rintro ⟨C, hC, hmain⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / (1 - C))
  let k : ℕ := max 2 n
  have hk : 2 ≤ k := le_max_left 2 n
  have hkn : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right 2 n)
  have h1C : (0 : ℝ) < 1 - C := by linarith
  have hk_gt : 3 / (1 - C) < (k : ℝ) := lt_of_lt_of_le hn hkn
  have hk_mul : 3 < (1 - C) * (k : ℝ) := by
    have := (div_lt_iff₀ h1C).mp hk_gt
    linarith
  have : Nonempty (Fin k × Fin k) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨a, ha⟩ := hmain (Fin k × Fin k) (MO290906Disproof.family k)
    (MO290906Disproof.family_nonempty k)
  have hnum_nat : (k - 1) * k ≤ (OMA.S_mo_290906.fullSet (MO290906Disproof.family k) a).card :=
    MO290906Disproof.card_fullSet_ge hk a
  have hden_nat : (MO290906Disproof.family k).card ≤ k + k * k + 1 :=
    MO290906Disproof.card_family_le k
  have hden_pos_nat : 0 < (MO290906Disproof.family k).card :=
    Finset.card_pos.mpr (MO290906Disproof.family_nonempty k)
  have hden_pos : (0 : ℝ) < ((MO290906Disproof.family k).card : ℝ) :=
    Nat.cast_pos.mpr hden_pos_nat
  have hnum_real : ((k : ℝ) - 1) * (k : ℝ) ≤
      ((OMA.S_mo_290906.fullSet (MO290906Disproof.family k) a).card : ℝ) := by
    have hcast : (((k - 1) * k : ℕ) : ℝ) ≤
        ((OMA.S_mo_290906.fullSet (MO290906Disproof.family k) a).card : ℝ) :=
      Nat.cast_le.mpr hnum_nat
    have hk1 : 1 ≤ k := by omega
    simpa [Nat.cast_mul, Nat.cast_sub hk1] using hcast
  have hden_real : ((MO290906Disproof.family k).card : ℝ) ≤ (k : ℝ) + (k : ℝ) * (k : ℝ) + 1 := by
    have hcast : ((MO290906Disproof.family k).card : ℝ) ≤ ((k + k * k + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hden_nat
    simpa [Nat.cast_add, Nat.cast_mul] using hcast
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hC0 : C ≤ 0
  · have hnum_pos : (0 : ℝ) < ((OMA.S_mo_290906.fullSet (MO290906Disproof.family k) a).card : ℝ) := by
      nlinarith
    have hdiv_pos : (0 : ℝ) <
        ((OMA.S_mo_290906.fullSet (MO290906Disproof.family k) a).card : ℝ) /
          ((MO290906Disproof.family k).card : ℝ) :=
      div_pos hnum_pos hden_pos
    linarith
  · have hCpos : 0 < C := lt_of_not_ge hC0
    have hmul : ((OMA.S_mo_290906.fullSet (MO290906Disproof.family k) a).card : ℝ) ≤
        C * ((MO290906Disproof.family k).card : ℝ) :=
      (div_le_iff₀ hden_pos).mp ha
    nlinarith
