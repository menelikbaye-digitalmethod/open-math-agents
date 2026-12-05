import OMAReductions.R_Erdos120_erdos_120_R2

/-!
# Proof of `Erdos120.erdos_120.R2.H1` (Jiang--Xi 2026, bounded-below adjacent ratios)

Given a strictly decreasing positive null sequence `a : ℕ → ℝ` with adjacent ratios
eventually bounded below (`∃ c > 0, ∀ᶠ n, c ≤ a (n + 1) / a n`), we prove
`Erdos120For (Set.range a)`, i.e., there exists a measurable set `E ⊆ [0, 1]` of
positive Lebesgue measure containing no nontrivial affine copy `{s * a n + d | n : ℕ}`
with `s ≠ 0`.

## Proof Outline
1. Extract a subsequence `b` of `a` with two-sided ratio bounds
   `α * b n ≤ b (n + 1) ≤ (1 / 2) * b n` (`α = c / 2 > 0`). By `good_mono`, it suffices
   to construct a positive-measure set avoiding `Set.range b`.
2. For each dyadic scale window `[s₀, 2 * s₀]` and budget `ε > 0`, shift `b` so
   `2 * s₀ * b 0 < 1 / 2` and build a finite probabilistic routing tree of branching
   factor `m + 1` and height `d` on nested dyadic grids of sizes `N_j = 2 ^ k_j`:
   - Each non-default edge carries an independent fair-bit table indexed by its grid,
     and the last child is the default edge taken with probability `2 ^ (-m)`.
   - Each leaf carries an independent uniform `Fin q` table (`1 / q ≤ ε / 4`), removing
     points routed to cells labeled `0`.
   - Preorder index windows `W_e` of length `r_h` (with gaps `g` between consecutive
     windows and `r_h ≥ g + span (h - 1)`) ensure that for every stable center `x`,
     at the first default node `U` along `x`'s path, all `m * r_h` local tests
     `Q_i(x + t * b n)` are mutually independent for any fixed `t ∈ [1, 2]` and change
     at most `O(m * r_h * α ^ (-2 * r_h))` times across `t ∈ [1, 2]`.
   - Choosing `m` so `(1 - 1 / (2 * q)) ^ m ≤ α ^ 2 / 2`, then `d` so
     `(1 - 2 ^ (-m)) ^ d ≤ ε / 16`, then `g` so the unstable margin has measure `≤ ε / 16`,
     and then bottom-up window lengths `r_1 ≤ ... ≤ r_d`, averaging over the finite
     product space yields a deterministic sample whose thickened open removal set and
     open neighborhood of the compact bad-center set have total measure `< ε` in `[0, 1]`
     and hit every `x + s * b n` for `x ∈ [0, 1]` and `s ∈ [s₀, 2 * s₀]`.
3. Taking a countable union of open hitting sets across all dyadic scale windows
   `[(1 / b 0) * 2 ^ (-(k + 1)), (1 / b 0) * 2 ^ (-k)]`, symmetrizing under `y ↦ 1 - y`,
   and subtracting from `[0, 1]` produces a compact set `E` of measure `≥ 3 / 4 > 0`
   avoiding every nontrivial affine copy of `Set.range b`.
-/

-- Credit: @carterleffen

namespace OMA.P_Erdos120_R2_H1

open Filter Topology MeasureTheory Set Erdos120

/- ### Section 1: Two-sided ratio subsequence extraction -/

private lemma exists_two_sided_subseq {a : ℕ → ℝ} (ha : StrictAnti a)
    (hpos : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) {N0 : ℕ} (hN0 : ∀ n ≥ N0, c ≤ a (n + 1) / a n) :
    ∃ b : ℕ → ℝ, Set.range b ⊆ Set.range a ∧ StrictAnti b ∧ (∀ n, 0 < b n) ∧
      Tendsto b atTop (𝓝 0) ∧
      (∀ n, (c / 2) * b n ≤ b (n + 1)) ∧ (∀ n, b (n + 1) ≤ (1 / 2) * b n) := by
  have hex : ∀ k : ℕ, ∃ j : ℕ, a (k + 1 + j) ≤ (1 / 2 : ℝ) * a k := by
    intro k
    have hhalf : 0 < (1 / 2 : ℝ) * a k := by linarith [hpos k]
    have hev : ∀ᶠ m in atTop, a m < (1 / 2 : ℝ) * a k := hlim.eventually (Iio_mem_nhds hhalf)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    exact ⟨M, le_of_lt (hM (k + 1 + M) (by omega))⟩
  classical
  let step : ℕ → ℕ := fun k => Nat.find (hex k)
  let idx : ℕ → ℕ := fun n => Nat.rec N0 (fun _ prev => prev + 1 + step prev) n
  have hidx_succ : ∀ n, idx (n + 1) = idx n + 1 + step (idx n) := fun _ => rfl
  have hidx_ge : ∀ n, N0 ≤ idx n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hidx_succ]; omega
  have hidx_mono : StrictMono idx :=
    strictMono_nat_of_lt_succ fun n => by rw [hidx_succ]; omega
  refine ⟨fun n => a (idx n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨idx n, rfl⟩
  · exact fun m n hmn => ha (hidx_mono hmn)
  · exact fun n => hpos (idx n)
  · exact hlim.comp hidx_mono.tendsto_atTop
  · intro n
    dsimp only
    rw [hidx_succ]
    set k := idx n
    have hk : N0 ≤ k := hidx_ge n
    cases hs : step k with
    | zero =>
      have hrat := hN0 k hk
      have hak : 0 < a k := hpos k
      have h1 : c * a k ≤ a (k + 1) := (le_div_iff₀ hak).mp hrat
      have h2 : (c / 2) * a k ≤ c * a k := by nlinarith
      simpa using le_trans h2 h1
    | succ j =>
      have hlt : j < step k := by rw [hs]; omega
      have hnot : ¬ a (k + 1 + j) ≤ (1 / 2 : ℝ) * a k := Nat.find_min (hex k) hlt
      have hgt : (1 / 2 : ℝ) * a k < a (k + 1 + j) := not_le.mp hnot
      have hrat := hN0 (k + 1 + j) (by omega)
      have hpos_j : 0 < a (k + 1 + j) := hpos (k + 1 + j)
      have h1 : c * a (k + 1 + j) ≤ a (k + 1 + j + 1) := (le_div_iff₀ hpos_j).mp hrat
      have h2 : (c / 2) * a k ≤ c * a (k + 1 + j) := by nlinarith
      have heq : k + 1 + (j + 1) = k + 1 + j + 1 := by omega
      rw [heq]
      exact le_trans h2 h1
  · intro n
    dsimp only
    rw [hidx_succ]
    exact Nat.find_spec (hex (idx n))

/- ### Section 2: Finite product-space counting and independence -/

private noncomputable def finCard {Ω : Type*} [Fintype Ω] (A : Set Ω) : ℕ :=
  @Finset.card Ω (@Finset.filter Ω (· ∈ A) (Classical.decPred _) Finset.univ)

private lemma finCard_eq_card_filter {Ω : Type*} [Fintype Ω] (A : Set Ω)
    [DecidablePred (· ∈ A)] :
    finCard A = (Finset.univ.filter (· ∈ A)).card := by
  unfold finCard
  congr 1
  ext ω
  simp

private noncomputable def finProb {Ω : Type*} [Fintype Ω] (A : Set Ω) : ℝ :=
  (finCard A : ℝ) / (Fintype.card Ω : ℝ)

private lemma finProb_nonneg {Ω : Type*} [Fintype Ω] (A : Set Ω) : 0 ≤ finProb A := by
  unfold finProb
  positivity

private lemma finProb_le_one {Ω : Type*} [Fintype Ω] (A : Set Ω) : finProb A ≤ 1 := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter]
  by_cases h0 : Fintype.card Ω = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le Finset.univ (· ∈ A)

private lemma finProb_mono {Ω : Type*} [Fintype Ω] {A B : Set Ω} (h : A ⊆ B) :
    finProb A ≤ finProb B := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter A, finCard_eq_card_filter B]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter (· ∈ A) ⊆ Finset.univ.filter (· ∈ B) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h hω
  exact_mod_cast Finset.card_le_card hsub

private lemma finProb_univ {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    finProb (Set.univ : Set Ω) = 1 := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter]
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hpos]

private lemma finProb_empty {Ω : Type*} [Fintype Ω] :
    finProb (∅ : Set Ω) = 0 := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter]
  simp

private lemma finProb_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Set Ω) :
    finProb Aᶜ = 1 - finProb A := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter A, finCard_eq_card_filter Aᶜ]
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hunion : Finset.univ.filter (· ∈ A) ∪ Finset.univ.filter (· ∈ Aᶜ) = Finset.univ := by
    ext ω
    simp [Set.mem_compl_iff, em]
  have hdisj : Disjoint (Finset.univ.filter (· ∈ A)) (Finset.univ.filter (· ∈ Aᶜ)) := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at h1 h2
    exact h2 h1
  have hadd : (Finset.univ.filter (· ∈ A)).card + (Finset.univ.filter (· ∈ Aᶜ)).card =
      Fintype.card Ω := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have haddR : ((Finset.univ.filter (· ∈ A)).card : ℝ) +
      ((Finset.univ.filter (· ∈ Aᶜ)).card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast hadd
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, haddR, div_self hpos]

private lemma finProb_union_le {Ω : Type*} [Fintype Ω] (A B : Set Ω) :
    finProb (A ∪ B) ≤ finProb A + finProb B := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter (A ∪ B), finCard_eq_card_filter A, finCard_eq_card_filter B,
    ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter (· ∈ A ∪ B) ⊆
      Finset.univ.filter (· ∈ A) ∪ Finset.univ.filter (· ∈ B) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Set.mem_union] at hω ⊢
    exact hω
  have hcard : (Finset.univ.filter (· ∈ A ∪ B)).card ≤
      (Finset.univ.filter (· ∈ A)).card + (Finset.univ.filter (· ∈ B)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  exact_mod_cast hcard

private lemma finProb_biUnion_le {Ω κ : Type*} [Fintype Ω] (K : Finset κ) (E : κ → Set Ω) :
    finProb (⋃ k ∈ K, E k) ≤ ∑ k ∈ K, finProb (E k) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [finProb_empty]
  | insert k s hk ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
    exact le_trans (finProb_union_le _ _) (add_le_add_right ih (finProb (E k)))

private lemma finProb_biUnion_disjoint {Ω κ : Type*} [Fintype Ω] (K : Finset κ) (E : κ → Set Ω)
    (hdisj : (K : Set κ).PairwiseDisjoint E) :
    finProb (⋃ k ∈ K, E k) = ∑ k ∈ K, finProb (E k) := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter]
  simp_rw [finCard_eq_card_filter]
  rw [← Finset.sum_div]
  congr 1
  have heq : Finset.univ.filter (· ∈ ⋃ k ∈ K, E k) =
      K.biUnion (fun k => Finset.univ.filter (· ∈ E k)) := by
    ext ω
    simp
  rw [heq, Finset.card_biUnion]
  · simp
  · intro i hi j hj hij
    change Disjoint (Finset.univ.filter (· ∈ E i)) (Finset.univ.filter (· ∈ E j))
    rw [Finset.disjoint_left]
    intro ω hωi hωj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hωi hωj
    exact Set.disjoint_left.mp (hdisj hi hj hij) hωi hωj

private def DependsOn {ι : Type*} {α : ι → Type*} (S : Finset ι)
    (A : Set ((i : ι) → α i)) : Prop :=
  ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

private lemma DependsOn.mono {ι : Type*} {α : ι → Type*} {S T : Finset ι}
    {A : Set ((i : ι) → α i)} (hST : S ⊆ T) (hA : DependsOn S A) : DependsOn T A :=
  fun ω ω' h => hA ω ω' fun i hi => h i (hST hi)

private lemma DependsOn.compl {ι : Type*} {α : ι → Type*} {S : Finset ι}
    {A : Set ((i : ι) → α i)} (hA : DependsOn S A) : DependsOn S Aᶜ :=
  fun ω ω' h => not_congr (hA ω ω' h)

private lemma DependsOn.inter {ι : Type*} [DecidableEq ι] {α : ι → Type*} {S T : Finset ι}
    {A B : Set ((i : ι) → α i)} (hA : DependsOn S A) (hB : DependsOn T B) :
    DependsOn (S ∪ T) (A ∩ B) := by
  intro ω ω' h
  have h1 := hA ω ω' fun i hi => h i (Finset.mem_union_left T hi)
  have h2 := hB ω ω' fun i hi => h i (Finset.mem_union_right S hi)
  exact and_congr h1 h2

private lemma DependsOn.biInter {ι κ : Type*} [DecidableEq ι] {α : ι → Type*}
    (K : Finset κ) (S : κ → Finset ι) (E : κ → Set ((i : ι) → α i))
    (hE : ∀ k ∈ K, DependsOn (S k) (E k)) :
    DependsOn (K.biUnion S) (⋂ k ∈ K, E k) := by
  intro ω ω' h
  simp only [Set.mem_iInter]
  exact forall₂_congr fun k hk => hE k hk ω ω' fun i hi => h i (Finset.mem_biUnion.mpr ⟨k, hk, hi⟩)

private lemma finProb_inter_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {S T : Finset ι} (hST : Disjoint S T)
    {A B : Set ((i : ι) → α i)} (hA : DependsOn S A) (hB : DependsOn T B) :
    finProb (A ∩ B) = finProb A * finProb B := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (p := fun i : ι => i ∈ S) α
  let Ω₁ := (i : {i : ι // i ∈ S}) → α i.1
  let Ω₂ := (i : {i : ι // i ∉ S}) → α i.1
  obtain ⟨ω₀⟩ : Nonempty ((i : ι) → α i) := inferInstance
  let p₁ : Ω₁ → Prop := fun x => e.symm (x, (e ω₀).2) ∈ A
  let p₂ : Ω₂ → Prop := fun y => e.symm ((e ω₀).1, y) ∈ B
  have he_symm_pos : ∀ (x : Ω₁) (y : Ω₂) (i : ι) (hi : i ∈ S),
      e.symm (x, y) i = x ⟨i, hi⟩ := by
    intro x y i hi
    have h1 : (e (e.symm (x, y))).1 ⟨i, hi⟩ = x ⟨i, hi⟩ := by rw [Equiv.apply_symm_apply]
    exact h1
  have he_symm_neg : ∀ (x : Ω₁) (y : Ω₂) (i : ι) (hi : i ∉ S),
      e.symm (x, y) i = y ⟨i, hi⟩ := by
    intro x y i hi
    have h1 : (e (e.symm (x, y))).2 ⟨i, hi⟩ = y ⟨i, hi⟩ := by rw [Equiv.apply_symm_apply]
    exact h1
  have hA_iff : ∀ ω, ω ∈ A ↔ p₁ (e ω).1 := by
    intro ω
    apply hA ω (e.symm ((e ω).1, (e ω₀).2))
    intro i hi
    rw [he_symm_pos _ _ i hi]
    rfl
  have hB_iff : ∀ ω, ω ∈ B ↔ p₂ (e ω).2 := by
    intro ω
    apply hB ω (e.symm ((e ω₀).1, (e ω).2))
    intro i hi
    have hiS : i ∉ S := Finset.disjoint_right.mp hST hi
    rw [he_symm_neg _ _ i hiS]
    rfl
  have hcard_prod : ∀ (q₁ : Ω₁ → Prop) (q₂ : Ω₂ → Prop),
      (Finset.univ.filter (fun ω : (i : ι) → α i => q₁ (e ω).1 ∧ q₂ (e ω).2)).card =
      (Finset.univ.filter q₁).card * (Finset.univ.filter q₂).card := by
    intro q₁ q₂
    have hbi : (Finset.univ.filter (fun ω : (i : ι) → α i => q₁ (e ω).1 ∧ q₂ (e ω).2)).card =
        (Finset.univ.filter (fun z : Ω₁ × Ω₂ => q₁ z.1 ∧ q₂ z.2)).card := by
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact hω
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ⟨e.symm z, by simp [hz], by simp⟩
    rw [hbi]
    have hfilt : Finset.univ.filter (fun z : Ω₁ × Ω₂ => q₁ z.1 ∧ q₂ z.2) =
        (Finset.univ.filter q₁) ×ˢ (Finset.univ.filter q₂) := by
      ext z
      simp
    rw [hfilt, Finset.card_product]
  have hAB : (Finset.univ.filter (· ∈ A ∩ B)).card =
      (Finset.univ.filter p₁).card * (Finset.univ.filter p₂).card := by
    have heq : Finset.univ.filter (· ∈ A ∩ B) =
        Finset.univ.filter (fun ω => p₁ (e ω).1 ∧ p₂ (e ω).2) := by
      ext ω; simp [Set.mem_inter_iff, hA_iff, hB_iff]
    rw [heq]
    exact hcard_prod p₁ p₂
  have hAc : (Finset.univ.filter (· ∈ A)).card =
      (Finset.univ.filter p₁).card * Fintype.card Ω₂ := by
    have heq : Finset.univ.filter (· ∈ A) =
        Finset.univ.filter (fun ω => p₁ (e ω).1 ∧ True) := by
      ext ω; simp [hA_iff]
    rw [heq]
    simpa using hcard_prod p₁ (fun _ : Ω₂ => True)
  have hBc : (Finset.univ.filter (· ∈ B)).card =
      Fintype.card Ω₁ * (Finset.univ.filter p₂).card := by
    have heq : Finset.univ.filter (· ∈ B) =
        Finset.univ.filter (fun ω => True ∧ p₂ (e ω).2) := by
      ext ω; simp [hB_iff]
    rw [heq]
    simpa using hcard_prod (fun _ : Ω₁ => True) p₂
  have hΩ : Fintype.card ((i : ι) → α i) = Fintype.card Ω₁ * Fintype.card Ω₂ := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hΩ₁ : (Fintype.card Ω₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hΩ₂ : (Fintype.card Ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold finProb
  rw [finCard_eq_card_filter (A ∩ B), finCard_eq_card_filter A, finCard_eq_card_filter B,
    hAB, hAc, hBc, hΩ]
  push_cast
  have h1 : ((Finset.univ.filter p₁).card : ℝ) * (Fintype.card Ω₂ : ℝ) /
      ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ)) =
      ((Finset.univ.filter p₁).card : ℝ) / (Fintype.card Ω₁ : ℝ) :=
    mul_div_mul_right _ _ hΩ₂
  have h2 : (Fintype.card Ω₁ : ℝ) * ((Finset.univ.filter p₂).card : ℝ) /
      ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ)) =
      ((Finset.univ.filter p₂).card : ℝ) / (Fintype.card Ω₂ : ℝ) :=
    mul_div_mul_left _ _ hΩ₁
  rw [h1, h2, mul_div_mul_comm]

private lemma finProb_inter_biInter_of_disjoint {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (K : Finset κ) (S₀ : Finset ι) (S : κ → Finset ι)
    (hdisj0 : ∀ k ∈ K, Disjoint S₀ (S k))
    (hdisj : (K : Set κ).PairwiseDisjoint S)
    {A : Set ((i : ι) → α i)} {E : κ → Set ((i : ι) → α i)}
    (hA : DependsOn S₀ A) (hE : ∀ k ∈ K, DependsOn (S k) (E k)) :
    finProb (A ∩ ⋂ k ∈ K, E k) = finProb A * ∏ k ∈ K, finProb (E k) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hdisj0' : ∀ j ∈ s, Disjoint S₀ (S j) := fun j hj =>
      hdisj0 j (Finset.mem_insert_of_mem hj)
    have hdisj' : (s : Set κ).PairwiseDisjoint S :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert k s))
    have hE' : ∀ j ∈ s, DependsOn (S j) (E j) := fun j hj =>
      hE j (Finset.mem_insert_of_mem hj)
    have hset : A ∩ ⋂ j ∈ insert k s, E j = (A ∩ ⋂ j ∈ s, E j) ∩ E k := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun j hj => h2 j (Or.inr hj)⟩, h2 k (Or.inl rfl)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun j hj => ?_⟩
        rcases hj with rfl | hj
        · exact h3
        · exact h2 j hj
    rw [hset, Finset.prod_insert hk]
    have hdep_lhs : DependsOn (S₀ ∪ s.biUnion S) (A ∩ ⋂ j ∈ s, E j) :=
      hA.inter (DependsOn.biInter s S E hE')
    have hdisj_k : Disjoint (S₀ ∪ s.biUnion S) (S k) := by
      rw [Finset.disjoint_union_left]
      refine ⟨hdisj0 k (Finset.mem_insert_self k s), ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro j hj
      exact hdisj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self k s) (fun h => hk (h ▸ hj))
    rw [finProb_inter_of_disjoint hdisj_k hdep_lhs (hE k (Finset.mem_insert_self k s)),
      ih hdisj0' hdisj' hE']
    ring

private lemma finProb_coord_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (i₀ : ι) (v₀ : α i₀) :
    finProb {ω : (i : ι) → α i | ω i₀ = v₀} = 1 / (Fintype.card (α i₀) : ℝ) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (p := fun i : ι => i = i₀) α
  let Ω₁ := (i : {i : ι // i = i₀}) → α i.1
  let Ω₂ := (i : {i : ι // i ≠ i₀}) → α i.1
  let he1 : Ω₁ ≃ α i₀ :=
    { toFun := fun f => f ⟨i₀, rfl⟩
      invFun := fun v j => j.2.symm ▸ v
      left_inv := fun f => by
        funext ⟨j, hj⟩
        subst hj
        rfl
      right_inv := fun v => rfl }
  have hcard1 : Fintype.card Ω₁ = Fintype.card (α i₀) := Fintype.card_congr he1
  have hcard_filt : (Finset.univ.filter (fun ω : (i : ι) → α i => ω i₀ = v₀)).card =
      Fintype.card Ω₂ := by
    refine Finset.card_bij (fun ω _ => (e ω).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ω₁ h₁ ω₂ h₂ h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      funext i
      by_cases hi : i = i₀
      · subst hi; exact h₁.trans h₂.symm
      · exact congrFun h2 ⟨i, hi⟩
    · intro y _
      refine ⟨e.symm (he1.symm v₀, y), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h : (e (e.symm (he1.symm v₀, y))).1 ⟨i₀, rfl⟩ = he1.symm v₀ ⟨i₀, rfl⟩ := by
          rw [Equiv.apply_symm_apply]
        exact h
      · simp
  have hΩ : Fintype.card ((i : ι) → α i) = Fintype.card (α i₀) * Fintype.card Ω₂ := by
    rw [Fintype.card_congr e, Fintype.card_prod, hcard1]
  have hΩ₂ : (Fintype.card Ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold finProb
  rw [finCard_eq_card_filter]
  simp only [Set.mem_ofPred_eq]
  rw [hcard_filt, hΩ]
  push_cast
  field_simp [hΩ₂]

private lemma finProb_split_const_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (p : ι → Prop) [DecidablePred p]
    (A : Set ((i : ι) → α i)) (P : ((i : {i // p i}) → α i.1) → Prop) (c : ℝ)
    (hzero : ∀ x y, ¬ P x →
      (Equiv.piEquivPiSubtypeProd p α).symm (x, y) ∉ A)
    (hconst : ∀ x, P x →
      finProb {y : (i : {i // ¬ p i}) → α i.1 |
        (Equiv.piEquivPiSubtypeProd p α).symm (x, y) ∈ A} = c) :
    finProb A = finProb {ω : (i : ι) → α i | P ((Equiv.piEquivPiSubtypeProd p α) ω).1} * c := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p α
  let Ω₁ := (i : {i // p i}) → α i.1
  let Ω₂ := (i : {i // ¬ p i}) → α i.1
  have hΩ : Fintype.card ((i : ι) → α i) = Fintype.card Ω₁ * Fintype.card Ω₂ := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcardA : (Finset.univ.filter (· ∈ A)).card =
      ∑ x : Ω₁, (Finset.univ.filter (fun y : Ω₂ => e.symm (x, y) ∈ A)).card := by
    have hbi : (Finset.univ.filter (· ∈ A)).card =
        (Finset.univ.filter (fun z : Ω₁ × Ω₂ => e.symm z ∈ A)).card := by
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; simpa using hω
      · intro _ _ _ _ h; exact e.injective h
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ⟨e.symm z, by simp [hz], by simp⟩
    rw [hbi]
    let emb : Ω₁ → Ω₂ ↪ Ω₁ × Ω₂ := fun x => ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩
    have hpart : Finset.univ.filter (fun z : Ω₁ × Ω₂ => e.symm z ∈ A) =
        (Finset.univ : Finset Ω₁).biUnion
          (fun x => (Finset.univ.filter (fun y : Ω₂ => e.symm (x, y) ∈ A)).map (emb x)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, emb]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨x', y', h, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact h
    rw [hpart, Finset.card_biUnion]
    · simp
    · intro x₁ _ x₂ _ hne
      change Disjoint
        ((Finset.univ.filter (fun y : Ω₂ => e.symm (x₁, y) ∈ A)).map (emb x₁))
        ((Finset.univ.filter (fun y : Ω₂ => e.symm (x₂, y) ∈ A)).map (emb x₂))
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_map, emb] at hz₁ hz₂
      obtain ⟨_, _, rfl⟩ := hz₁
      obtain ⟨_, _, h2⟩ := hz₂
      exact hne (Prod.mk.inj h2).1.symm
  have hcardP : (Finset.univ.filter (fun ω : (i : ι) → α i => P (e ω).1)).card =
      (Finset.univ.filter P).card * Fintype.card Ω₂ := by
    have hbi : (Finset.univ.filter (fun ω : (i : ι) → α i => P (e ω).1)).card =
        ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset Ω₂)).card := by
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        simp [hω]
      · intro _ _ _ _ h; exact e.injective h
      · intro z hz; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true] at hz
        exact ⟨e.symm z, by simp [hz], by simp⟩
    rw [hbi, Finset.card_product, Finset.card_univ]
  have hΩ₁ : (Fintype.card Ω₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hΩ₂ : (Fintype.card Ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ x : Ω₁,
      ((Finset.univ.filter (fun y : Ω₂ => e.symm (x, y) ∈ A)).card : ℝ)) =
      ((Finset.univ.filter P).card : ℝ) * (c * (Fintype.card Ω₂ : ℝ)) := by
    have hterm : ∀ x : Ω₁,
        ((Finset.univ.filter (fun y : Ω₂ => e.symm (x, y) ∈ A)).card : ℝ) =
        if P x then c * (Fintype.card Ω₂ : ℝ) else 0 := by
      intro x
      split_ifs with hx
      · have hc := hconst x hx
        unfold finProb at hc
        rw [finCard_eq_card_filter] at hc
        simp only [Set.mem_ofPred_eq] at hc
        rw [← hc, div_mul_cancel₀ _ hΩ₂]
      · have hempty : Finset.univ.filter (fun y : Ω₂ => e.symm (x, y) ∈ A) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact hzero x y hx
        simp [hempty]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  unfold finProb
  rw [finCard_eq_card_filter A, finCard_eq_card_filter]
  simp only [Set.mem_ofPred_eq]
  rw [hcardA, hcardP, hΩ]
  push_cast
  rw [hsum]
  field_simp [hΩ₁, hΩ₂]

/- ### Section 3: Nested dyadic grids, cell indices, and crossing counts -/

private lemma exists_two_pow_ge (x : ℝ) : ∃ k : ℕ, x ≤ (2 : ℝ) ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_ge x
  refine ⟨n, le_trans hn ?_⟩
  exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))

private noncomputable def gridExp (b : ℕ → ℝ) (j : ℕ) : ℕ := by
  classical exact Nat.find (exists_two_pow_ge (1 / b j))

private noncomputable def gridSize (b : ℕ → ℝ) (j : ℕ) : ℕ :=
  2 ^ gridExp b j

private lemma gridSize_pos (b : ℕ → ℝ) (j : ℕ) : 0 < gridSize b j := by
  unfold gridSize
  positivity

private lemma inv_le_gridSize (b : ℕ → ℝ) (j : ℕ) :
    1 / b j ≤ (gridSize b j : ℝ) := by
  classical
  unfold gridSize gridExp
  simpa using Nat.find_spec (exists_two_pow_ge (1 / b j))

private lemma four_le_gridSize {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hb0 : 2 * b 0 < 1 / 2) (j : ℕ) : 4 ≤ gridSize b j := by
  have hbj : b j ≤ b 0 := hb.antitone (Nat.zero_le j)
  have h4 : (4 : ℝ) < 1 / b j := by
    rw [lt_div_iff₀ (hpos j)]
    linarith
  have hle : (4 : ℝ) ≤ (gridSize b j : ℝ) := le_trans (le_of_lt h4) (inv_le_gridSize b j)
  exact_mod_cast hle

private lemma gridSize_lt_two_div {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hb0 : 2 * b 0 < 1 / 2) (j : ℕ) : (gridSize b j : ℝ) < 2 / b j := by
  classical
  have hbj : b j ≤ b 0 := hb.antitone (Nat.zero_le j)
  have hgt1 : (1 : ℝ) < 1 / b j := by
    rw [lt_div_iff₀ (hpos j)]
    linarith
  have hk_ne : gridExp b j ≠ 0 := by
    intro h0
    have hle := inv_le_gridSize b j
    rw [gridSize, h0, pow_zero] at hle
    norm_num at hle
    have : 1 / b j = (b j)⁻¹ := one_div (b j)
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hmin : ¬ (1 / b j ≤ (2 : ℝ) ^ k) :=
    Nat.find_min (exists_two_pow_ge (1 / b j)) (by rw [← gridExp, hk]; omega)
  have hlt : (2 : ℝ) ^ k < 1 / b j := not_le.mp hmin
  unfold gridSize
  rw [hk, pow_succ]
  push_cast
  have h2 : 2 * (1 / b j) = 2 / b j := by ring
  linarith

private lemma gridExp_mono {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n) :
    Monotone (gridExp b) := by
  classical
  intro i j hij
  unfold gridExp
  apply Nat.find_le
  have h1 : b j ≤ b i := hb.antitone hij
  have h2 : 1 / b i ≤ 1 / b j := one_div_le_one_div_of_le (hpos j) h1
  exact le_trans h2 (Nat.find_spec (exists_two_pow_ge (1 / b j)))

private lemma gridSize_dvd {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    {i j : ℕ} (hij : i ≤ j) : gridSize b i ∣ gridSize b j :=
  pow_dvd_pow 2 (gridExp_mono hb hpos hij)

private noncomputable def cellIdx (N : ℕ) (hN : 0 < N) (z : ℝ) : Fin N :=
  ⟨(Int.floor ((N : ℝ) * z) % (N : ℤ)).toNat, by
    have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    have hnn : 0 ≤ Int.floor ((N : ℝ) * z) % (N : ℤ) := Int.emod_nonneg _ (ne_of_gt hN0)
    have hlt : Int.floor ((N : ℝ) * z) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hN0
    omega⟩

private lemma cellIdx_eq_of_floor_eq {N : ℕ} (hN : 0 < N) {z₁ z₂ : ℝ}
    (h : Int.floor ((N : ℝ) * z₁) = Int.floor ((N : ℝ) * z₂)) :
    cellIdx N hN z₁ = cellIdx N hN z₂ := by
  ext
  simp [cellIdx, h]

private lemma floor_mul_eq_ediv {N q : ℕ} (hq : 0 < q) (z : ℝ) :
    Int.floor ((N : ℝ) * z) = Int.floor (((N * q : ℕ) : ℝ) * z) / (q : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set k : ℤ := Int.floor (((N * q : ℕ) : ℝ) * z)
  set m : ℤ := k / (q : ℤ)
  have hrem_nn : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (ne_of_gt hqZ)
  have hrem_lt : k % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos k hqZ
  have hdiv : (q : ℤ) * m + k % (q : ℤ) = k := by
    have := Int.emod_add_mul_ediv k (q : ℤ)
    linarith
  have h1 : (m : ℝ) * (q : ℝ) ≤ (k : ℝ) := by
    have : m * (q : ℤ) ≤ k := by linarith
    exact_mod_cast this
  have h2 : (k : ℝ) + 1 ≤ ((m : ℝ) + 1) * (q : ℝ) := by
    have : k + 1 ≤ (m + 1) * (q : ℤ) := by linarith
    exact_mod_cast this
  have hfl_le : (k : ℝ) ≤ ((N * q : ℕ) : ℝ) * z := Int.floor_le _
  have hfl_lt : ((N * q : ℕ) : ℝ) * z < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul : ((N * q : ℕ) : ℝ) * z = ((N : ℝ) * z) * (q : ℝ) := by push_cast; ring
  rw [hmul] at hfl_le hfl_lt
  have hlo : (m : ℝ) ≤ (N : ℝ) * z := le_of_mul_le_mul_right (le_trans h1 hfl_le) hqR
  have hhi : (N : ℝ) * z < (m : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_lt_of_le hfl_lt h2) hqR.le
  exact Int.floor_eq_iff.mpr ⟨hlo, hhi⟩

private lemma cellIdx_eq_of_dvd {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (hdvd : N ∣ N')
    {z₁ z₂ : ℝ} (h : cellIdx N' hN' z₁ = cellIdx N' hN' z₂) :
    cellIdx N hN z₁ = cellIdx N hN z₂ := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    subst hqeq
    omega
  have hval : (Int.floor (((N * q : ℕ) : ℝ) * z₁) % ((N * q : ℕ) : ℤ)).toNat =
      (Int.floor (((N * q : ℕ) : ℝ) * z₂) % ((N * q : ℕ) : ℤ)).toNat :=
    congrArg Fin.val h
  have hN'Z : (0 : ℤ) < ((N * q : ℕ) : ℤ) := by exact_mod_cast hN'
  have hmod : Int.floor (((N * q : ℕ) : ℝ) * z₁) % ((N * q : ℕ) : ℤ) =
      Int.floor (((N * q : ℕ) : ℝ) * z₂) % ((N * q : ℕ) : ℤ) := by
    have hnn1 := Int.emod_nonneg (Int.floor (((N * q : ℕ) : ℝ) * z₁)) (ne_of_gt hN'Z)
    have hnn2 := Int.emod_nonneg (Int.floor (((N * q : ℕ) : ℝ) * z₂)) (ne_of_gt hN'Z)
    omega
  set k₁ := Int.floor (((N * q : ℕ) : ℝ) * z₁)
  set k₂ := Int.floor (((N * q : ℕ) : ℝ) * z₂)
  have hdvdZ : ((N * q : ℕ) : ℤ) ∣ (k₂ - k₁) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
  obtain ⟨c, hc⟩ := hdvdZ
  have hk2 : k₂ = k₁ + (q : ℤ) * ((N : ℤ) * c) := by push_cast at hc; linarith
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hediv : k₂ / (q : ℤ) = k₁ / (q : ℤ) + (N : ℤ) * c := by
    rw [hk2, Int.add_mul_ediv_left _ _ hqZ]
  have hmodN : (k₂ / (q : ℤ)) % (N : ℤ) = (k₁ / (q : ℤ)) % (N : ℤ) := by
    rw [hediv, Int.add_mul_emod_self_left]
  ext
  simp only [cellIdx]
  rw [floor_mul_eq_ediv hq z₁, floor_mul_eq_ediv hq z₂]
  exact congrArg Int.toNat hmodN.symm

private lemma cellIdx_ne_of_sep {N : ℕ} (hN4 : 4 ≤ N) {y₁ y₂ : ℝ}
    (hlo : 1 / (N : ℝ) ≤ y₂ - y₁) (hhi : y₂ - y₁ < 1 / 2) :
    cellIdx N (by omega) y₁ ≠ cellIdx N (by omega) y₂ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set k₁ := Int.floor ((N : ℝ) * y₁)
  set k₂ := Int.floor ((N : ℝ) * y₂)
  have h1 : (k₁ : ℝ) + 1 ≤ (N : ℝ) * y₂ := by
    have hfl := Int.floor_le ((N : ℝ) * y₁)
    have hmul : 1 ≤ (N : ℝ) * (y₂ - y₁) := by
      have := mul_le_mul_of_nonneg_left hlo (le_of_lt hNpos)
      rwa [mul_one_div_cancel (ne_of_gt hNpos)] at this
    linarith
  have hk12 : k₁ + 1 ≤ k₂ := by
    have hle : ((k₁ + 1 : ℤ) : ℝ) ≤ (N : ℝ) * y₂ := by push_cast; linarith
    exact Int.le_floor.mpr hle
  have h2 : (k₂ : ℝ) < (k₁ : ℝ) + (N : ℝ) := by
    have hfl1 := Int.lt_floor_add_one ((N : ℝ) * y₁)
    have hfl2 := Int.floor_le ((N : ℝ) * y₂)
    have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    nlinarith
  have hkdiff : k₂ - k₁ < (N : ℤ) := by
    have : (k₂ : ℝ) - (k₁ : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  intro heq
  have hval : (k₁ % (N : ℤ)).toNat = (k₂ % (N : ℤ)).toNat := congrArg Fin.val heq
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
  have hnn1 := Int.emod_nonneg k₁ (ne_of_gt hNZ)
  have hnn2 := Int.emod_nonneg k₂ (ne_of_gt hNZ)
  have hmod : k₁ % (N : ℤ) = k₂ % (N : ℤ) := by omega
  have hdvd : (N : ℤ) ∣ (k₂ - k₁) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
  have hpos_diff : 0 < k₂ - k₁ := by omega
  have hle_diff : (N : ℤ) ≤ k₂ - k₁ := Int.le_of_dvd hpos_diff hdvd
  omega

private lemma window_cells_distinct {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hb0 : 2 * b 0 < 1 / 2) (hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n)
    {u v j : ℕ} (hvj : v ≤ j) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    (∀ n ∈ Icc u v, cellIdx (gridSize b j) (gridSize_pos b j) (x + t * b n) ≠
        cellIdx (gridSize b j) (gridSize_pos b j) x) ∧
    (∀ n₁ ∈ Icc u v, ∀ n₂ ∈ Icc u v, n₁ ≠ n₂ →
        cellIdx (gridSize b j) (gridSize_pos b j) (x + t * b n₁) ≠
        cellIdx (gridSize b j) (gridSize_pos b j) (x + t * b n₂)) := by
  have hN4 : 4 ≤ gridSize b v := four_le_gridSize hb hpos hb0 v
  have hdvd : gridSize b v ∣ gridSize b j := gridSize_dvd hb hpos hvj
  have hinv : 1 / (gridSize b v : ℝ) ≤ b v := by
    have h1 := inv_le_gridSize b v
    have hNpos : (0 : ℝ) < (gridSize b v : ℝ) := by exact_mod_cast gridSize_pos b v
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ (hpos v)] at h1
    linarith
  constructor
  · intro n hn heq
    have heqv := cellIdx_eq_of_dvd (gridSize_pos b v) (gridSize_pos b j) hdvd heq
    have hlo : 1 / (gridSize b v : ℝ) ≤ (x + t * b n) - x := by
      have hbn : b v ≤ b n := hb.antitone hn.2
      nlinarith [ht.1, hpos v]
    have hhi : (x + t * b n) - x < 1 / 2 := by
      have hbn : b n ≤ b 0 := hb.antitone (Nat.zero_le n)
      nlinarith [ht.2, hpos n]
    exact cellIdx_ne_of_sep hN4 hlo hhi heqv.symm
  · intro n₁ hn₁ n₂ hn₂ hne heq
    have heqv := cellIdx_eq_of_dvd (gridSize_pos b v) (gridSize_pos b j) hdvd heq
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ hn₂ n₁ hn₁ hne.symm heq.symm heqv.symm (by omega)
    have hstep : b n₂ ≤ (1 / 2) * b n₁ := by
      have h1 : b n₂ ≤ b (n₁ + 1) := hb.antitone (by omega)
      exact le_trans h1 (hup n₁)
    have hbn1 : b v ≤ (1 / 2) * b n₁ := by
      have hv_ge : n₁ + 1 ≤ v := Nat.succ_le_of_lt (lt_of_lt_of_le hlt hn₂.2)
      have h1 : b v ≤ b (n₁ + 1) := hb.antitone hv_ge
      exact le_trans h1 (hup n₁)
    have hlo : 1 / (gridSize b v : ℝ) ≤ (x + t * b n₁) - (x + t * b n₂) := by
      nlinarith [ht.1, hpos n₁]
    have hhi : (x + t * b n₁) - (x + t * b n₂) < 1 / 2 := by
      have hbn : b n₁ ≤ b 0 := hb.antitone (Nat.zero_le n₁)
      nlinarith [ht.1, ht.2, hpos n₂]
    exact cellIdx_ne_of_sep hN4 hlo hhi heqv.symm

private noncomputable def crossingFinset (N : ℕ) (x δ : ℝ) : Finset ℝ := by
  classical
  exact (Finset.Icc (Int.floor ((N : ℝ) * (x + δ)) + 1)
    (Int.floor ((N : ℝ) * (x + 2 * δ)))).image (fun k : ℤ => ((k : ℝ) / (N : ℝ) - x) / δ)

private lemma crossingFinset_subset_Ioc {N : ℕ} (hN : 0 < N) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ s ∈ crossingFinset N x δ, s ∈ Ioc (1 : ℝ) 2 := by
  classical
  intro s hs
  unfold crossingFinset at hs
  rw [Finset.mem_image] at hs
  obtain ⟨k, hk, rfl⟩ := hs
  rw [Finset.mem_Icc] at hk
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlo : (N : ℝ) * (x + δ) < (k : ℝ) := by
    have h1 : (Int.floor ((N : ℝ) * (x + δ)) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
    linarith [Int.lt_floor_add_one ((N : ℝ) * (x + δ))]
  have hhi : (k : ℝ) ≤ (N : ℝ) * (x + 2 * δ) :=
    le_trans (by exact_mod_cast hk.2) (Int.floor_le _)
  constructor
  · rw [lt_div_iff₀ hδ]
    have hdiv : x + δ < (k : ℝ) / (N : ℝ) := (lt_div_iff₀ hNpos).mpr (by linarith)
    linarith
  · rw [div_le_iff₀ hδ]
    have hdiv : (k : ℝ) / (N : ℝ) ≤ x + 2 * δ := (div_le_iff₀ hNpos).mpr (by linarith)
    linarith

private lemma card_crossingFinset_le {N : ℕ} (hN : 0 < N) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ((crossingFinset N x δ).card : ℝ) ≤ (N : ℝ) * δ + 1 := by
  classical
  unfold crossingFinset
  have hle : ((Finset.Icc (Int.floor ((N : ℝ) * (x + δ)) + 1)
      (Int.floor ((N : ℝ) * (x + 2 * δ)))).image
      (fun k : ℤ => ((k : ℝ) / (N : ℝ) - x) / δ)).card ≤
      (Finset.Icc (Int.floor ((N : ℝ) * (x + δ)) + 1)
      (Int.floor ((N : ℝ) * (x + 2 * δ)))).card := Finset.card_image_le
  refine le_trans (Nat.cast_le.mpr hle) ?_
  rw [Int.card_Icc]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set a := Int.floor ((N : ℝ) * (x + δ))
  set c := Int.floor ((N : ℝ) * (x + 2 * δ))
  by_cases h : c + 1 - (a + 1) ≤ 0
  · have hz : (c + 1 - (a + 1)).toNat = 0 := Int.toNat_of_nonpos h
    rw [hz]
    simp only [Nat.cast_zero]
    positivity
  · push Not at h
    have hto : ((c + 1 - (a + 1)).toNat : ℝ) = (c : ℝ) - (a : ℝ) := by
      have h1 : ((c + 1 - (a + 1)).toNat : ℤ) = c - a := by omega
      exact_mod_cast h1
    rw [hto]
    have hfa := Int.lt_floor_add_one ((N : ℝ) * (x + δ))
    have hfc := Int.floor_le ((N : ℝ) * (x + 2 * δ))
    linarith

private lemma floor_eq_of_no_crossing {N : ℕ} (hN : 0 < N) (x : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {t₀ t : ℝ} (ht₀ : 1 ≤ t₀) (hle : t₀ ≤ t) (ht : t ≤ 2)
    (hno : ∀ s ∈ crossingFinset N x δ, ¬ (t₀ < s ∧ s ≤ t)) :
    Int.floor ((N : ℝ) * (x + t * δ)) = Int.floor ((N : ℝ) * (x + t₀ * δ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNδ : 0 < (N : ℝ) * δ := mul_pos hNpos hδ
  set m : ℤ := Int.floor ((N : ℝ) * (x + t₀ * δ))
  apply Int.floor_eq_iff.mpr
  constructor
  · have h1 : (m : ℝ) ≤ (N : ℝ) * (x + t₀ * δ) := Int.floor_le _
    have h2 : (N : ℝ) * (x + t₀ * δ) ≤ (N : ℝ) * (x + t * δ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hNpos.le
    exact le_trans h1 h2
  · by_contra hge
    push Not at hge
    set s : ℝ := (((m + 1 : ℤ) : ℝ) / (N : ℝ) - x) / δ
    have hm_gt : (N : ℝ) * (x + t₀ * δ) < ((m + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    have hs_gt : t₀ < s := by
      rw [lt_div_iff₀ hδ]
      have : x + t₀ * δ < ((m + 1 : ℤ) : ℝ) / (N : ℝ) := (lt_div_iff₀ hNpos).mpr (by linarith)
      linarith
    have hs_le : s ≤ t := by
      rw [div_le_iff₀ hδ]
      have : ((m + 1 : ℤ) : ℝ) / (N : ℝ) ≤ x + t * δ := (div_le_iff₀ hNpos).mpr (by push_cast; linarith)
      linarith
    have hmem : s ∈ crossingFinset N x δ := by
      unfold crossingFinset
      rw [Finset.mem_image]
      refine ⟨m + 1, ?_, rfl⟩
      rw [Finset.mem_Icc]
      constructor
      · have h1 : (N : ℝ) * (x + δ) ≤ (N : ℝ) * (x + t₀ * δ) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hNpos.le
        have h2 : Int.floor ((N : ℝ) * (x + δ)) ≤ m := Int.floor_mono h1
        omega
      · have h1 : (N : ℝ) * (x + t * δ) ≤ (N : ℝ) * (x + 2 * δ) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hNpos.le
        have h2 : ((m + 1 : ℤ) : ℝ) ≤ (N : ℝ) * (x + 2 * δ) := by push_cast; linarith
        exact Int.le_floor.mpr h2
    exact hno s hmem ⟨hs_gt, hs_le⟩

/- ### Section 4: Complete (m + 1)-ary routing tree, preorder windows, and local tests -/

private abbrev InternalNode (m d : ℕ) := Σ k : Fin d, (Fin k.1 → Fin (m + 1))

private abbrev Edge (m d : ℕ) := InternalNode m d × Fin m

private abbrev Leaf (m d : ℕ) := Fin d → Fin (m + 1)

private def treeSpan (m g : ℕ) (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => m * (r (h + 1) + g + treeSpan m g r h + g) + treeSpan m g r h

private def startPath (m d g : ℕ) (r : ℕ → ℕ) : (k : ℕ) → (Fin k → Fin (m + 1)) → ℕ
  | 0, _ => 0
  | k + 1, p =>
    let prev : Fin k → Fin (m + 1) := fun i => p i.castSucc
    let c := p (Fin.last k)
    let h := d - (k + 1)
    startPath m d g r k prev +
      c.1 * (r (h + 1) + g + treeSpan m g r h + g) +
      (if c.1 < m then r (h + 1) + g else 0)

private lemma startPath_snoc (m d g : ℕ) (r : ℕ → ℕ) {k : ℕ}
    (p : Fin k → Fin (m + 1)) (c : Fin (m + 1)) :
    startPath m d g r (k + 1) (Fin.snoc p c) =
      startPath m d g r k p +
      c.1 * (r (d - (k + 1) + 1) + g + treeSpan m g r (d - (k + 1)) + g) +
      (if c.1 < m then r (d - (k + 1) + 1) + g else 0) := by
  simp only [startPath, Fin.snoc_castSucc, Fin.snoc_last]

private lemma startPath_step_bounds (m d g : ℕ) (r : ℕ → ℕ) {k : ℕ} (hk : k < d)
    (p : Fin (k + 1) → Fin (m + 1)) :
    startPath m d g r k (fun i => p i.castSucc) ≤ startPath m d g r (k + 1) p ∧
    startPath m d g r (k + 1) p + treeSpan m g r (d - (k + 1)) ≤
      startPath m d g r k (fun i => p i.castSucc) + treeSpan m g r (d - k) := by
  have hd_eq : d - k = d - (k + 1) + 1 := by omega
  set h := d - (k + 1)
  set c := p (Fin.last k)
  set blk := r (h + 1) + g + treeSpan m g r h + g
  simp only [startPath]
  constructor
  · omega
  · rw [hd_eq, treeSpan]
    by_cases hcm : c.1 < m
    · rw [if_pos hcm]
      have h1 : (c.1 + 1) * blk ≤ m * blk := Nat.mul_le_mul_right blk hcm
      have h2 : c.1 * blk + (r (h + 1) + g) + treeSpan m g r h ≤ (c.1 + 1) * blk := by
        rw [Nat.add_mul, one_mul]; omega
      change startPath m d g r k (fun i => p i.castSucc) + c.1 * blk + (r (h + 1) + g) +
        treeSpan m g r h ≤
        startPath m d g r k (fun i => p i.castSucc) + (m * blk + treeSpan m g r h)
      omega
    · have hceq : c.1 = m := by omega
      rw [if_neg hcm]
      change startPath m d g r k (fun i => p i.castSucc) + c.1 * blk + 0 + treeSpan m g r h ≤
        startPath m d g r k (fun i => p i.castSucc) + (m * blk + treeSpan m g r h)
      rw [hceq]
      omega

private lemma startPath_prefix_bounds (m d g : ℕ) (r : ℕ → ℕ) :
    ∀ {k₂ : ℕ}, k₂ ≤ d → ∀ {k₁ : ℕ} (hk₁ : k₁ ≤ k₂) (p : Fin k₂ → Fin (m + 1)),
      startPath m d g r k₁ (fun i => p ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩) ≤ startPath m d g r k₂ p ∧
      startPath m d g r k₂ p + treeSpan m g r (d - k₂) ≤
        startPath m d g r k₁ (fun i => p ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩) + treeSpan m g r (d - k₁) := by
  intro k₂
  induction k₂ with
  | zero =>
    intro _ k₁ hk₁ p
    have hk10 : k₁ = 0 := by omega
    subst hk10
    simp [startPath]
  | succ k₂ ih =>
    intro hk₂ k₁ hk₁ p
    by_cases heq : k₁ = k₂ + 1
    · subst heq
      have hp : (fun i : Fin (k₂ + 1) => p ⟨i.1, i.2⟩) = p := by funext i; rfl
      rw [hp]
      exact ⟨le_rfl, le_rfl⟩
    · have hk₁' : k₁ ≤ k₂ := by omega
      have hprev := ih (by omega) hk₁' (fun i : Fin k₂ => p i.castSucc)
      have hstep := startPath_step_bounds m d g r (by omega : k₂ < d) p
      have hpeq : (fun i : Fin k₁ => (fun j : Fin k₂ => p j.castSucc) ⟨i.1, lt_of_lt_of_le i.2 hk₁'⟩) =
          (fun i : Fin k₁ => p ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩) := by
        funext i; rfl
      rw [hpeq] at hprev
      exact ⟨le_trans hprev.1 hstep.1, by omega⟩

private def uStart (m d g : ℕ) (r : ℕ → ℕ) (e : Edge m d) : ℕ :=
  startPath m d g r e.1.1.1 e.1.2 +
    e.2.1 * (r (d - e.1.1.1) + g + treeSpan m g r (d - e.1.1.1 - 1) + g)

private def vEnd (m d g : ℕ) (r : ℕ → ℕ) (e : Edge m d) : ℕ :=
  uStart m d g r e + r (d - e.1.1.1) - 1

private def vStar (m d g : ℕ) (r : ℕ → ℕ) (e : Edge m d) : ℕ :=
  uStart m d g r e + 2 * r (d - e.1.1.1) - 1

private def leafParent (m d : ℕ) (hd : 1 ≤ d) (ℓ : Leaf m d) : InternalNode m d :=
  ⟨⟨d - 1, by omega⟩, fun i => ℓ ⟨i.1, by omega⟩⟩

private def leafIdx (m d g : ℕ) (r : ℕ → ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (ℓ : Leaf m d) : ℕ :=
  let c := ℓ ⟨d - 1, by omega⟩
  if hc : c.1 < m then
    vEnd m d g r (leafParent m d hd ℓ, ⟨c.1, hc⟩)
  else
    vEnd m d g r (leafParent m d hd ℓ, ⟨m - 1, by omega⟩)

private structure Cfg where
  b : ℕ → ℝ
  hb : StrictAnti b
  hpos : ∀ n, 0 < b n
  hb0 : 2 * b 0 < 1 / 2
  hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n
  α : ℝ
  hα_pos : 0 < α
  hlow : ∀ n, α * b n ≤ b (n + 1)
  m : ℕ
  hm : 1 ≤ m
  d : ℕ
  hd : 1 ≤ d
  g : ℕ
  q : ℕ
  hq : 1 ≤ q
  r : ℕ → ℕ
  hr : ∀ h, 1 ≤ h → 1 ≤ r h ∧ g + treeSpan m g r (h - 1) ≤ r h

private lemma Cfg.r_pos (C : Cfg) {h : ℕ} (hh : 1 ≤ h) : 1 ≤ C.r h :=
  (C.hr h hh).1

private lemma Cfg.r_ge_span (C : Cfg) {h : ℕ} (hh : 1 ≤ h) :
    C.g + treeSpan C.m C.g C.r (h - 1) ≤ C.r h :=
  (C.hr h hh).2

private lemma Cfg.uStart_le_vEnd (C : Cfg) (e : Edge C.m C.d) :
    uStart C.m C.d C.g C.r e ≤ vEnd C.m C.d C.g C.r e := by
  have hr1 : 1 ≤ C.r (C.d - e.1.1.1) := C.r_pos (by have := e.1.1.2; omega)
  unfold vEnd
  omega

private lemma Cfg.vEnd_add_one (C : Cfg) (e : Edge C.m C.d) :
    vEnd C.m C.d C.g C.r e + 1 = uStart C.m C.d C.g C.r e + C.r (C.d - e.1.1.1) := by
  have hr1 : 1 ≤ C.r (C.d - e.1.1.1) := C.r_pos (by have := e.1.1.2; omega)
  unfold vEnd
  omega

private lemma Cfg.vEnd_le_vStar (C : Cfg) (e : Edge C.m C.d) :
    vEnd C.m C.d C.g C.r e ≤ vStar C.m C.d C.g C.r e := by
  unfold vEnd vStar
  omega

private lemma Cfg.vStar_sub_uStart (C : Cfg) (e : Edge C.m C.d) :
    vStar C.m C.d C.g C.r e - uStart C.m C.d C.g C.r e ≤ 2 * C.r (C.d - e.1.1.1) := by
  unfold vStar
  omega

private lemma Cfg.vEnd_lt_start_add_span (C : Cfg) (e : Edge C.m C.d) :
    vEnd C.m C.d C.g C.r e <
      startPath C.m C.d C.g C.r e.1.1.1 e.1.2 + treeSpan C.m C.g C.r (C.d - e.1.1.1) := by
  have hk : e.1.1.1 < C.d := e.1.1.2
  have hd_eq : C.d - e.1.1.1 = (C.d - e.1.1.1 - 1) + 1 := by omega
  set h := C.d - e.1.1.1 - 1
  set blk := C.r (h + 1) + C.g + treeSpan C.m C.g C.r h + C.g
  have h1 : (e.2.1 + 1) * blk ≤ C.m * blk := Nat.mul_le_mul_right blk e.2.2
  have hr1 : 1 ≤ C.r (h + 1) := C.r_pos (by omega)
  have hsub_eq : h + 1 - 1 = h := Nat.add_sub_cancel h 1
  have hv : vEnd C.m C.d C.g C.r e + 1 =
      startPath C.m C.d C.g C.r e.1.1.1 e.1.2 + e.2.1 * blk + C.r (h + 1) := by
    rw [C.vEnd_add_one, uStart, hd_eq, hsub_eq]
  rw [hd_eq, treeSpan]
  have h2 : e.2.1 * blk + C.r (h + 1) ≤ (e.2.1 + 1) * blk := by
    rw [Nat.add_mul, one_mul]; omega
  change vEnd C.m C.d C.g C.r e <
    startPath C.m C.d C.g C.r e.1.1.1 e.1.2 + (C.m * blk + treeSpan C.m C.g C.r h)
  omega

private lemma Cfg.vEnd_lt_treeSpan (C : Cfg) (e : Edge C.m C.d) :
    vEnd C.m C.d C.g C.r e < treeSpan C.m C.g C.r C.d := by
  have h1 := C.vEnd_lt_start_add_span e
  have h2 := (startPath_prefix_bounds C.m C.d C.g C.r (le_of_lt e.1.1.2)
    (Nat.zero_le e.1.1.1) e.1.2).2
  simp only [startPath, Nat.sub_zero, zero_add] at h2
  omega

private lemma Cfg.leafIdx_lt_treeSpan (C : Cfg) (ℓ : Leaf C.m C.d) :
    leafIdx C.m C.d C.g C.r C.hm C.hd ℓ < treeSpan C.m C.g C.r C.d := by
  unfold leafIdx
  dsimp only
  split_ifs
  · exact C.vEnd_lt_treeSpan _
  · exact C.vEnd_lt_treeSpan _

private lemma Cfg.edge_inSubtree_bounds (C : Cfg) (P : InternalNode C.m C.d) (i : Fin C.m)
    (e' : Edge C.m C.d) (hgt : P.1.1 < e'.1.1.1)
    (hpref : ∀ a : Fin P.1.1, e'.1.2 ⟨a.1, lt_trans a.2 hgt⟩ = P.2 a)
    (hstep : e'.1.2 ⟨P.1.1, hgt⟩ = i.castSucc) :
    vEnd C.m C.d C.g C.r (P, i) + C.g + 1 ≤ uStart C.m C.d C.g C.r e' ∧
    vEnd C.m C.d C.g C.r e' ≤ vStar C.m C.d C.g C.r (P, i) := by
  set k := P.1.1
  have hk : k < C.d := P.1.2
  have hk1 : k + 1 ≤ e'.1.1.1 := by omega
  have hb := startPath_prefix_bounds C.m C.d C.g C.r (le_of_lt e'.1.1.2) hk1 e'.1.2
  have hpeq : (fun a : Fin (k + 1) => e'.1.2 ⟨a.1, lt_of_lt_of_le a.2 hk1⟩) =
      Fin.snoc P.2 i.castSucc := by
    funext ⟨a, ha⟩
    by_cases hlt : a < k
    · have h1 : (⟨a, ha⟩ : Fin (k + 1)) = (⟨a, hlt⟩ : Fin k).castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
      exact hpref ⟨a, hlt⟩
    · have heq : a = k := by omega
      subst heq
      have h1 : (⟨k, ha⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [h1, Fin.snoc_last]
      exact hstep
  rw [hpeq, startPath_snoc] at hb
  have hd_eq : C.d - (k + 1) + 1 = C.d - k := by omega
  have hd_eq2 : C.d - (k + 1) = C.d - k - 1 := by omega
  rw [hd_eq, hd_eq2, Fin.val_castSucc, if_pos i.2] at hb
  have hstart_eq : startPath C.m C.d C.g C.r k P.2 +
      i.1 * (C.r (C.d - k) + C.g + treeSpan C.m C.g C.r (C.d - k - 1) + C.g) +
      (C.r (C.d - k) + C.g) = vEnd C.m C.d C.g C.r (P, i) + C.g + 1 := by
    have hv := C.vEnd_add_one (P, i)
    unfold uStart at hv
    change vEnd C.m C.d C.g C.r (P, i) + 1 =
      startPath C.m C.d C.g C.r k P.2 +
      i.1 * (C.r (C.d - k) + C.g + treeSpan C.m C.g C.r (C.d - k - 1) + C.g) + C.r (C.d - k) at hv
    omega
  rw [hstart_eq] at hb
  constructor
  · have hu : startPath C.m C.d C.g C.r e'.1.1.1 e'.1.2 ≤ uStart C.m C.d C.g C.r e' := by
      unfold uStart; omega
    exact le_trans hb.1 hu
  · have hlt_span := C.vEnd_lt_start_add_span e'
    have hr_span := C.r_ge_span (h := C.d - k) (by omega)
    have hv1 := C.vEnd_add_one (P, i)
    change vEnd C.m C.d C.g C.r (P, i) + 1 = uStart C.m C.d C.g C.r (P, i) + C.r (C.d - k) at hv1
    unfold vStar
    change vEnd C.m C.d C.g C.r e' ≤ uStart C.m C.d C.g C.r (P, i) + 2 * C.r (C.d - k) - 1
    omega

private lemma Cfg.leaf_inSubtree_bounds (C : Cfg) (P : InternalNode C.m C.d) (i : Fin C.m)
    (ℓ : Leaf C.m C.d)
    (hpref : ∀ a : Fin P.1.1, ℓ ⟨a.1, lt_trans a.2 P.1.2⟩ = P.2 a)
    (hstep : ℓ ⟨P.1.1, P.1.2⟩ = i.castSucc) :
    vEnd C.m C.d C.g C.r (P, i) ≤ leafIdx C.m C.d C.g C.r C.hm C.hd ℓ ∧
    leafIdx C.m C.d C.g C.r C.hm C.hd ℓ ≤ vStar C.m C.d C.g C.r (P, i) := by
  by_cases hlast : P.1.1 = C.d - 1
  · have hpar : leafParent C.m C.d C.hd ℓ = P := by
      rcases P with ⟨⟨k, hk⟩, p⟩
      dsimp only at hlast hpref hstep
      subst hlast
      unfold leafParent
      congr 1
      funext a
      exact hpref a
    have hlc : ℓ ⟨C.d - 1, by omega⟩ = i.castSucc := by
      simpa [hlast] using hstep
    unfold leafIdx
    have hlt : (ℓ ⟨C.d - 1, by omega⟩).1 < C.m := by rw [hlc]; exact i.2
    rw [dif_pos hlt]
    have hfeq : (⟨(ℓ ⟨C.d - 1, by omega⟩).1, hlt⟩ : Fin C.m) = i := by
      ext; simp [hlc]
    rw [hpar, hfeq]
    exact ⟨le_rfl, C.vEnd_le_vStar (P, i)⟩
  · have hgt : P.1.1 < (leafParent C.m C.d C.hd ℓ).1.1 := by
      simp only [leafParent]
      have := P.1.2
      omega
    have hpref' : ∀ a : Fin P.1.1,
        (leafParent C.m C.d C.hd ℓ).2 ⟨a.1, lt_trans a.2 hgt⟩ = P.2 a := fun a => hpref a
    have hstep' : (leafParent C.m C.d C.hd ℓ).2 ⟨P.1.1, hgt⟩ = i.castSucc := hstep
    unfold leafIdx
    dsimp only
    split_ifs with hc
    · have hb := C.edge_inSubtree_bounds P i (leafParent C.m C.d C.hd ℓ, ⟨_, hc⟩) hgt hpref' hstep'
      have hu := C.uStart_le_vEnd (leafParent C.m C.d C.hd ℓ, ⟨_, hc⟩)
      exact ⟨by omega, hb.2⟩
    · have hb := C.edge_inSubtree_bounds P i (leafParent C.m C.d C.hd ℓ, ⟨C.m - 1, by have := C.hm; omega⟩)
        hgt hpref' hstep'
      have hu := C.uStart_le_vEnd (leafParent C.m C.d C.hd ℓ, ⟨C.m - 1, by have := C.hm; omega⟩)
      exact ⟨by omega, hb.2⟩

private lemma Cfg.preorder_gap_ancestor (C : Cfg) (P U : InternalNode C.m C.d)
    (hgt : P.1.1 < U.1.1)
    (hpref : ∀ a : Fin P.1.1, U.2 ⟨a.1, lt_trans a.2 hgt⟩ = P.2 a)
    (j : Fin C.m) (hjc : j.1 ≤ (U.2 ⟨P.1.1, hgt⟩).1) (i : Fin C.m) :
    vEnd C.m C.d C.g C.r (P, j) + C.g + 1 ≤ uStart C.m C.d C.g C.r (U, i) := by
  set k := P.1.1
  set c := U.2 ⟨k, hgt⟩
  have hk : k < C.d := P.1.2
  have hk1 : k + 1 ≤ U.1.1 := by omega
  have hb := (startPath_prefix_bounds C.m C.d C.g C.r (le_of_lt U.1.2) hk1 U.2).1
  have hpeq : (fun a : Fin (k + 1) => U.2 ⟨a.1, lt_of_lt_of_le a.2 hk1⟩) =
      Fin.snoc P.2 c := by
    funext ⟨a, ha⟩
    by_cases hlt : a < k
    · have h1 : (⟨a, ha⟩ : Fin (k + 1)) = (⟨a, hlt⟩ : Fin k).castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
      exact hpref ⟨a, hlt⟩
    · have heq : a = k := by omega
      subst heq
      have h1 : (⟨k, ha⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [h1, Fin.snoc_last]
      rfl
  rw [hpeq, startPath_snoc] at hb
  have hd_eq : C.d - (k + 1) + 1 = C.d - k := by omega
  have hd_eq2 : C.d - (k + 1) = C.d - k - 1 := by omega
  rw [hd_eq, hd_eq2] at hb
  set blk := C.r (C.d - k) + C.g + treeSpan C.m C.g C.r (C.d - k - 1) + C.g
  have hv : vEnd C.m C.d C.g C.r (P, j) + C.g + 1 =
      startPath C.m C.d C.g C.r k P.2 + j.1 * blk + (C.r (C.d - k) + C.g) := by
    have h1 := C.vEnd_add_one (P, j)
    unfold uStart at h1
    dsimp only at h1
    change vEnd C.m C.d C.g C.r (P, j) + 1 =
      startPath C.m C.d C.g C.r k P.2 + j.1 * blk + C.r (C.d - k) at h1
    omega
  have hu : startPath C.m C.d C.g C.r U.1.1 U.2 ≤ uStart C.m C.d C.g C.r (U, i) := by
    unfold uStart; dsimp only; omega
  have hle_mid : vEnd C.m C.d C.g C.r (P, j) + C.g + 1 ≤
      startPath C.m C.d C.g C.r k P.2 + c.1 * blk +
      (if c.1 < C.m then C.r (C.d - k) + C.g else 0) := by
    rw [hv]
    by_cases heq : j.1 = c.1
    · have hcm : c.1 < C.m := by omega
      rw [if_pos hcm, heq]
    · have hlt : j.1 + 1 ≤ c.1 := by omega
      have h1 : (j.1 + 1) * blk ≤ c.1 * blk := Nat.mul_le_mul_right blk hlt
      have h2 : j.1 * blk + (C.r (C.d - k) + C.g) ≤ (j.1 + 1) * blk := by
        rw [Nat.add_mul, one_mul]; omega
      omega
  exact le_trans hle_mid (le_trans hb hu)

private lemma Cfg.preorder_gap_sibling (C : Cfg) (U : InternalNode C.m C.d)
    (j i : Fin C.m) (hji : j.1 < i.1) :
    vEnd C.m C.d C.g C.r (U, j) + C.g + 1 ≤ uStart C.m C.d C.g C.r (U, i) := by
  set blk := C.r (C.d - U.1.1) + C.g + treeSpan C.m C.g C.r (C.d - U.1.1 - 1) + C.g
  have hv := C.vEnd_add_one (U, j)
  unfold uStart at hv ⊢
  dsimp only at hv ⊢
  change vEnd C.m C.d C.g C.r (U, j) + 1 =
    startPath C.m C.d C.g C.r U.1.1 U.2 + j.1 * blk + C.r (C.d - U.1.1) at hv
  change vEnd C.m C.d C.g C.r (U, j) + C.g + 1 ≤
    startPath C.m C.d C.g C.r U.1.1 U.2 + i.1 * blk
  have h1 : (j.1 + 1) * blk ≤ i.1 * blk := Nat.mul_le_mul_right blk hji
  have h2 : j.1 * blk + C.r (C.d - U.1.1) + C.g ≤ (j.1 + 1) * blk := by
    rw [Nat.add_mul, one_mul]; omega
  omega

/- Coordinates and sample space for a tree configuration `C` -/

private abbrev RouteCoord (C : Cfg) :=
  Σ e : Edge C.m C.d, Fin (gridSize C.b (vEnd C.m C.d C.g C.r e))

private abbrev LeafCoord (C : Cfg) :=
  Σ ℓ : Leaf C.m C.d, Fin (gridSize C.b (leafIdx C.m C.d C.g C.r C.hm C.hd ℓ))

private abbrev Coord (C : Cfg) := RouteCoord C ⊕ LeafCoord C

private def CoordVal (C : Cfg) : Coord C → Type
  | Sum.inl _ => Bool
  | Sum.inr _ => Fin C.q

private instance (C : Cfg) (a : Coord C) : Fintype (CoordVal C a) := by
  cases a with
  | inl _ => exact inferInstanceAs (Fintype Bool)
  | inr _ => exact inferInstanceAs (Fintype (Fin C.q))

private instance (C : Cfg) (a : Coord C) : Nonempty (CoordVal C a) := by
  cases a with
  | inl _ => exact ⟨false⟩
  | inr _ => exact ⟨⟨0, C.hq⟩⟩

private abbrev Sample (C : Cfg) := (a : Coord C) → CoordVal C a

private noncomputable def edgeCell (C : Cfg) (e : Edge C.m C.d) (z : ℝ) :
    Fin (gridSize C.b (vEnd C.m C.d C.g C.r e)) :=
  cellIdx (gridSize C.b (vEnd C.m C.d C.g C.r e)) (gridSize_pos C.b _) z

private noncomputable def leafCell (C : Cfg) (ℓ : Leaf C.m C.d) (z : ℝ) :
    Fin (gridSize C.b (leafIdx C.m C.d C.g C.r C.hm C.hd ℓ)) :=
  cellIdx (gridSize C.b (leafIdx C.m C.d C.g C.r C.hm C.hd ℓ)) (gridSize_pos C.b _) z

private noncomputable def routeVal {C : Cfg} (ω : Sample C) (e : Edge C.m C.d) (z : ℝ) : Bool :=
  ω (Sum.inl ⟨e, edgeCell C e z⟩)

private noncomputable def leafVal {C : Cfg} (ω : Sample C) (ℓ : Leaf C.m C.d) (z : ℝ) : Fin C.q :=
  ω (Sum.inr ⟨ℓ, leafCell C ℓ z⟩)

private noncomputable def routeStep {C : Cfg} (ω : Sample C) (z : ℝ)
    (P : InternalNode C.m C.d) : Fin (C.m + 1) := by
  classical
  exact if h : ∃ i : ℕ, ∃ hi : i < C.m, routeVal ω (P, ⟨i, hi⟩) z = true then
    ⟨Nat.find h, by have := (Nat.find_spec h).1; omega⟩
  else
    Fin.last C.m

private lemma routeStep_eq_last_iff {C : Cfg} (ω : Sample C) (z : ℝ)
    (P : InternalNode C.m C.d) :
    routeStep ω z P = Fin.last C.m ↔ ∀ j : Fin C.m, routeVal ω (P, j) z = false := by
  classical
  unfold routeStep
  split_ifs with h
  · constructor
    · intro heq
      have hv : Nat.find h = C.m := congrArg Fin.val heq
      have hlt : Nat.find h < C.m := (Nat.find_spec h).1
      omega
    · intro hall
      obtain ⟨i, hi, htrue⟩ := h
      have := hall ⟨i, hi⟩
      rw [htrue] at this
      exact Bool.noConfusion this
  · constructor
    · intro _ j
      cases hval : routeVal ω (P, j) z with
      | false => rfl
      | true => exact False.elim (h ⟨j.1, j.2, hval⟩)
    · intro _; rfl

private lemma routeStep_eq_castSucc_iff {C : Cfg} (ω : Sample C) (z : ℝ)
    (P : InternalNode C.m C.d) (i : Fin C.m) :
    routeStep ω z P = i.castSucc ↔
      (∀ j : Fin C.m, j.1 < i.1 → routeVal ω (P, j) z = false) ∧
      routeVal ω (P, i) z = true := by
  classical
  unfold routeStep
  split_ifs with h
  · constructor
    · intro heq
      have hv : Nat.find h = i.1 := congrArg Fin.val heq
      refine ⟨fun j hj => ?_, ?_⟩
      · cases hval : routeVal ω (P, j) z with
        | false => rfl
        | true =>
          have hmin := Nat.find_min h (by omega : j.1 < Nat.find h)
          exact False.elim (hmin ⟨j.2, hval⟩)
      · have hspec := (Nat.find_spec h).2
        have hfeq : (⟨Nat.find h, (Nat.find_spec h).1⟩ : Fin C.m) = i := Fin.ext hv
        simpa [hfeq] using hspec
    · rintro ⟨hprev, htrue⟩
      ext
      dsimp only [Fin.val_castSucc]
      apply le_antisymm
      · exact Nat.find_le ⟨i.2, htrue⟩
      · by_contra hlt
        push Not at hlt
        have hspec := Nat.find_spec h
        have hf := hprev ⟨Nat.find h, hspec.1⟩ hlt
        rw [hspec.2] at hf
        exact Bool.noConfusion hf
  · constructor
    · intro heq
      have hv : C.m = i.1 := congrArg Fin.val heq
      omega
    · rintro ⟨_, htrue⟩
      exact False.elim (h ⟨i.1, i.2, htrue⟩)

private noncomputable def routePrefix {C : Cfg} (ω : Sample C) (z : ℝ) :
    (k : ℕ) → k ≤ C.d → (Fin k → Fin (C.m + 1))
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := routePrefix ω z k (by omega)
    Fin.snoc prev (routeStep ω z ⟨⟨k, by omega⟩, prev⟩)

private lemma routePrefix_prefix {C : Cfg} (ω : Sample C) (z : ℝ) :
    ∀ {k₂ : ℕ} (hk₂ : k₂ ≤ C.d) {k₁ : ℕ} (hk₁ : k₁ ≤ k₂) (a : Fin k₁),
      routePrefix ω z k₂ hk₂ ⟨a.1, lt_of_lt_of_le a.2 hk₁⟩ =
      routePrefix ω z k₁ (le_trans hk₁ hk₂) a := by
  intro k₂
  induction k₂ with
  | zero =>
    intro _ k₁ hk₁ a
    have hk10 : k₁ = 0 := by omega
    subst hk10
    exact Fin.elim0 a
  | succ k₂ ih =>
    intro hk₂ k₁ hk₁ a
    by_cases heq : k₁ = k₂ + 1
    · subst heq; rfl
    · have hk₁' : k₁ ≤ k₂ := by omega
      have h1 : (⟨a.1, lt_of_lt_of_le a.2 hk₁⟩ : Fin (k₂ + 1)) =
          (⟨a.1, lt_of_lt_of_le a.2 hk₁'⟩ : Fin k₂).castSucc := rfl
      rw [routePrefix, h1, Fin.snoc_castSucc]
      exact ih (by omega) hk₁' a

private noncomputable def routeLeaf {C : Cfg} (ω : Sample C) (z : ℝ) : Leaf C.m C.d :=
  routePrefix ω z C.d le_rfl

private def inB {C : Cfg} (ω : Sample C) (z : ℝ) : Prop :=
  leafVal ω (routeLeaf ω z) z = ⟨0, C.hq⟩

private noncomputable def routeFrom {C : Cfg} (ω : Sample C) (z : ℝ) :
    (s : ℕ) → (k : ℕ) → k + s = C.d → (Fin k → Fin (C.m + 1)) → Leaf C.m C.d
  | 0, k, h, p => fun i => p ⟨i.1, by omega⟩
  | s + 1, k, h, p =>
    routeFrom ω z s (k + 1) (by omega) (Fin.snoc p (routeStep ω z ⟨⟨k, by omega⟩, p⟩))

private lemma routeFrom_eq_routeLeaf {C : Cfg} (ω : Sample C) (z : ℝ) :
    ∀ (s k : ℕ) (h : k + s = C.d),
      routeFrom ω z s k h (routePrefix ω z k (by omega)) = routeLeaf ω z := by
  intro s
  induction s with
  | zero =>
    intro k h
    have hkd : k = C.d := by omega
    subst hkd
    funext i
    rfl
  | succ s ih =>
    intro k h
    simp only [routeFrom]
    have hstep : Fin.snoc (routePrefix ω z k (by omega))
        (routeStep ω z ⟨⟨k, by omega⟩, routePrefix ω z k (by omega)⟩) =
        routePrefix ω z (k + 1) (by omega) := rfl
    rw [hstep]
    exact ih (k + 1) (by omega)

private lemma routeFrom_preserves_prefix {C : Cfg} (ω : Sample C) (z : ℝ) :
    ∀ (s k : ℕ) (h : k + s = C.d) (p : Fin k → Fin (C.m + 1)) (a : Fin k),
      routeFrom ω z s k h p ⟨a.1, by omega⟩ = p a := by
  intro s
  induction s with
  | zero =>
    intro k h p a
    rfl
  | succ s ih =>
    intro k h p a
    simp only [routeFrom]
    have h1 := ih (k + 1) (by omega) (Fin.snoc p (routeStep ω z ⟨⟨k, by omega⟩, p⟩)) a.castSucc
    simpa [Fin.snoc_castSucc] using h1

private noncomputable def subtreeLeaf {C : Cfg} (ω : Sample C) (U : InternalNode C.m C.d)
    (i : Fin C.m) (z : ℝ) : Leaf C.m C.d :=
  routeFrom ω z (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega) (Fin.snoc U.2 i.castSucc)

private lemma subtreeLeaf_prefix {C : Cfg} (ω : Sample C) (U : InternalNode C.m C.d)
    (i : Fin C.m) (z : ℝ) :
    (∀ a : Fin U.1.1, subtreeLeaf ω U i z ⟨a.1, lt_trans a.2 U.1.2⟩ = U.2 a) ∧
    subtreeLeaf ω U i z ⟨U.1.1, U.1.2⟩ = i.castSucc := by
  constructor
  · intro a
    have h := routeFrom_preserves_prefix ω z (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega)
      (Fin.snoc U.2 i.castSucc) a.castSucc
    simpa [subtreeLeaf, Fin.snoc_castSucc] using h
  · have h := routeFrom_preserves_prefix ω z (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega)
      (Fin.snoc U.2 i.castSucc) (Fin.last U.1.1)
    simpa [subtreeLeaf, Fin.snoc_last] using h

private def localTestQ {C : Cfg} (ω : Sample C) (U : InternalNode C.m C.d)
    (i : Fin C.m) (z : ℝ) : Prop :=
  routeVal ω (U, i) z = true ∧ leafVal ω (subtreeLeaf ω U i z) z = ⟨0, C.hq⟩

private def NoDefault {C : Cfg} (ω : Sample C) (z : ℝ) : Prop :=
  ∀ k (hk : k < C.d),
    routeStep ω z ⟨⟨k, hk⟩, routePrefix ω z k (le_of_lt hk)⟩ ≠ Fin.last C.m

private def FirstDefaultAt {C : Cfg} (ω : Sample C) (z : ℝ) (U : InternalNode C.m C.d) : Prop :=
  routePrefix ω z U.1.1 (le_of_lt U.1.2) = U.2 ∧
  (∀ j (hj : j < U.1.1),
    routeStep ω z ⟨⟨j, lt_trans hj U.1.2⟩, routePrefix ω z j (le_of_lt (lt_trans hj U.1.2))⟩ ≠
      Fin.last C.m) ∧
  routeStep ω z U = Fin.last C.m

private lemma noDefault_or_exists_firstDefault {C : Cfg} (ω : Sample C) (z : ℝ) :
    NoDefault ω z ∨ ∃ U : InternalNode C.m C.d, FirstDefaultAt ω z U := by
  classical
  by_cases h : NoDefault ω z
  · exact Or.inl h
  · right
    have hex : ∃ k : ℕ, ∃ hk : k < C.d,
        routeStep ω z ⟨⟨k, hk⟩, routePrefix ω z k (le_of_lt hk)⟩ = Fin.last C.m := by
      unfold NoDefault at h
      push Not at h
      exact h
    set k0 := Nat.find hex
    have hspec := Nat.find_spec hex
    refine ⟨⟨⟨k0, hspec.1⟩, routePrefix ω z k0 (le_of_lt hspec.1)⟩, rfl, ?_, hspec.2⟩
    intro j hj heq
    exact Nat.find_min hex hj ⟨lt_trans hj hspec.1, heq⟩

private lemma firstDefaultAt_pairwiseDisjoint (C : Cfg) (z : ℝ) :
    (Set.univ : Set (InternalNode C.m C.d)).PairwiseDisjoint
      (fun U => {ω : Sample C | FirstDefaultAt ω z U}) := by
  intro U₁ _ U₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro ω h1 h2
  have hk : U₁.1.1 = U₂.1.1 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hnd := h2.2.1 U₁.1.1 hlt
      rw [h1.1] at hnd
      exact hnd h1.2.2
    · have hnd := h1.2.1 U₂.1.1 hgt
      rw [h2.1] at hnd
      exact hnd h2.2.2
  apply hne
  rcases U₁ with ⟨⟨k₁, hk₁⟩, p₁⟩
  rcases U₂ with ⟨⟨k₂, hk₂⟩, p₂⟩
  dsimp only at hk
  subst hk
  congr 1
  exact h1.1.symm.trans h2.1

/- Stability of a center `x` and Lemma 4.1 (`localTestQ_imp_inB`) -/

private def IsStable (C : Cfg) (x : ℝ) : Prop :=
  ∀ (e : Edge C.m C.d) (n : ℕ), vEnd C.m C.d C.g C.r e + C.g + 1 ≤ n →
    ∀ t ∈ Icc (1 : ℝ) 2, edgeCell C e (x + t * C.b n) = edgeCell C e x

private lemma localTestQ_imp_inB {C : Cfg} (ω : Sample C) {x : ℝ} (hstab : IsStable C x)
    {U : InternalNode C.m C.d} (hdef : FirstDefaultAt ω x U)
    {i : Fin C.m} {n : ℕ}
    (hn : n ∈ Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)))
    {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2)
    (hQ : localTestQ ω U i (x + t * C.b n)) :
    inB ω (x + t * C.b n) := by
  set y := x + t * C.b n
  have hpref_eq : ∀ (k : ℕ) (hk : k ≤ U.1.1),
      routePrefix ω y k (le_trans hk (le_of_lt U.1.2)) =
      routePrefix ω x k (le_trans hk (le_of_lt U.1.2)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < U.1.1 := by omega
      have hprev := ih (le_of_lt hk')
      simp only [routePrefix]
      rw [hprev]
      congr 1
      set P : InternalNode C.m C.d :=
        ⟨⟨k, lt_trans hk' U.1.2⟩, routePrefix ω x k (le_of_lt (lt_trans hk' U.1.2))⟩
      have hnd := hdef.2.1 k hk'
      set c := routeStep ω x P
      have hcm : c.1 < C.m := by
        have hlt := c.2
        have hne : c.1 ≠ C.m := fun h => hnd (Fin.ext h)
        omega
      let ci : Fin C.m := ⟨c.1, hcm⟩
      have hceq : routeStep ω x P = ci.castSucc := Fin.ext rfl
      have hchar := (routeStep_eq_castSucc_iff ω x P ci).mp hceq
      have hU_pref : ∀ a : Fin P.1.1, U.2 ⟨a.1, lt_trans a.2 hk'⟩ = P.2 a := by
        intro a
        rw [← hdef.1]
        exact routePrefix_prefix ω x (le_of_lt U.1.2) (le_of_lt hk') a
      have hU_step : U.2 ⟨P.1.1, hk'⟩ = ci.castSucc := by
        rw [← hdef.1]
        have h1 := routePrefix_prefix ω x (le_of_lt U.1.2) hk (Fin.last k)
        have h2 : routePrefix ω x (k + 1) (le_trans hk (le_of_lt U.1.2)) (Fin.last k) =
            routeStep ω x P := by
          simp only [routePrefix, Fin.snoc_last]
          rfl
        exact h1.trans (h2.trans hceq)
      have hval_eq : ∀ j : Fin C.m, j.1 ≤ ci.1 → routeVal ω (P, j) y = routeVal ω (P, j) x := by
        intro j hj
        have hgap := C.preorder_gap_ancestor P U hk' hU_pref j (by rw [hU_step]; exact hj) i
        have hcell := hstab (P, j) n (le_trans hgap hn.1) t ht
        unfold routeVal
        rw [hcell]
      change routeStep ω y P = routeStep ω x P
      rw [hceq, routeStep_eq_castSucc_iff]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hval_eq j (le_of_lt hj)]; exact hchar.1 j hj
      · rw [hval_eq ci le_rfl]; exact hchar.2
  have hreach_U : routePrefix ω y U.1.1 (le_of_lt U.1.2) = U.2 :=
    (hpref_eq U.1.1 le_rfl).trans hdef.1
  have hstep_U : routeStep ω y U = i.castSucc := by
    rw [routeStep_eq_castSucc_iff]
    refine ⟨fun j hj => ?_, hQ.1⟩
    have hgap := C.preorder_gap_sibling U j i hj
    have hcell := hstab (U, j) n (le_trans hgap hn.1) t ht
    have hfx := (routeStep_eq_last_iff ω x U).mp hdef.2.2 j
    unfold routeVal at hfx ⊢
    rw [hcell]
    exact hfx
  have hpref_U1 : routePrefix ω y (U.1.1 + 1) U.1.2 = Fin.snoc U.2 i.castSucc := by
    simp only [routePrefix, hreach_U, hstep_U]
  have hleaf : routeLeaf ω y = subtreeLeaf ω U i y := by
    unfold subtreeLeaf
    rw [← hpref_U1]
    exact (routeFrom_eq_routeLeaf ω y (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega)).symm
  unfold inB
  rw [hleaf]
  exact hQ.2

/- Coordinate-dependence and exact finite probabilities -/

private lemma routeStep_congr {C : Cfg} {ω ω' : Sample C} {z : ℝ} {P : InternalNode C.m C.d}
    (h : ∀ j : Fin C.m, ω (Sum.inl ⟨(P, j), edgeCell C (P, j) z⟩) =
      ω' (Sum.inl ⟨(P, j), edgeCell C (P, j) z⟩)) :
    routeStep ω z P = routeStep ω' z P := by
  classical
  have hrv : ∀ j : Fin C.m, routeVal ω (P, j) z = routeVal ω' (P, j) z := h
  unfold routeStep
  simp_rw [hrv]

private lemma routePrefix_congr_route {C : Cfg} {ω ω' : Sample C} {z : ℝ}
    (h : ∀ a : RouteCoord C, ω (Sum.inl a) = ω' (Sum.inl a)) :
    ∀ (k : ℕ) (hk : k ≤ C.d), routePrefix ω z k hk = routePrefix ω' z k hk := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [routePrefix]
    rw [ih (by omega), routeStep_congr (fun j => h _)]

private lemma routeFrom_congr_route {C : Cfg} {ω ω' : Sample C} {z : ℝ}
    (h : ∀ a : RouteCoord C, ω (Sum.inl a) = ω' (Sum.inl a)) :
    ∀ (s k : ℕ) (hk : k + s = C.d) (p : Fin k → Fin (C.m + 1)),
      routeFrom ω z s k hk p = routeFrom ω' z s k hk p := by
  intro s
  induction s with
  | zero => intro _ _ _; rfl
  | succ s ih =>
    intro k hk p
    simp only [routeFrom]
    rw [routeStep_congr (fun j => h _)]
    exact ih (k + 1) (by omega) _

private lemma routeFrom_congr_subtree {C : Cfg} {ω ω' : Sample C} {z : ℝ}
    (U : InternalNode C.m C.d) (i : Fin C.m) :
    ∀ (s k : ℕ) (hk : k + s = C.d) (p : Fin k → Fin (C.m + 1))
      (hge : U.1.1 + 1 ≤ k)
      (_hpref : ∀ a : Fin U.1.1, p ⟨a.1, lt_of_lt_of_le (lt_trans a.2 (Nat.lt_succ_self _)) hge⟩ = U.2 a)
      (_hstep : p ⟨U.1.1, lt_of_lt_of_le (Nat.lt_succ_self _) hge⟩ = i.castSucc),
      (∀ (e' : Edge C.m C.d) (hgt : U.1.1 < e'.1.1.1),
        (∀ a : Fin U.1.1, e'.1.2 ⟨a.1, lt_trans a.2 hgt⟩ = U.2 a) →
        e'.1.2 ⟨U.1.1, hgt⟩ = i.castSucc →
        ω (Sum.inl ⟨e', edgeCell C e' z⟩) = ω' (Sum.inl ⟨e', edgeCell C e' z⟩)) →
      routeFrom ω z s k hk p = routeFrom ω' z s k hk p := by
  intro s
  induction s with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ s ih =>
    intro k hk p hge hpref hstep hagree
    simp only [routeFrom]
    have hgt : U.1.1 < k := by omega
    have hrs : routeStep ω z ⟨⟨k, by omega⟩, p⟩ = routeStep ω' z ⟨⟨k, by omega⟩, p⟩ :=
      routeStep_congr fun j => hagree (⟨⟨k, by omega⟩, p⟩, j) hgt hpref hstep
    rw [hrs]
    refine ih (k + 1) (by omega) (Fin.snoc p (routeStep ω' z ⟨⟨k, by omega⟩, p⟩)) (by omega)
      ?_ ?_ hagree
    · intro a
      have h1 : (⟨a.1, by omega⟩ : Fin (k + 1)) = (⟨a.1, by omega⟩ : Fin k).castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
      exact hpref a
    · have h1 : (⟨U.1.1, by omega⟩ : Fin (k + 1)) = (⟨U.1.1, by omega⟩ : Fin k).castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
      exact hstep

private lemma finProb_inB (C : Cfg) (z : ℝ) :
    finProb {ω : Sample C | inB ω z} = 1 / (C.q : ℝ) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (p := fun a : Coord C => Sum.isLeft a = true) (CoordVal C)
  have hsplit := finProb_split_const_fiber (p := fun a : Coord C => Sum.isLeft a = true)
    (α := CoordVal C) (A := {ω : Sample C | inB ω z}) (P := fun _ => True)
    (c := 1 / (C.q : ℝ)) (by intro _ _ h; exact False.elim (h trivial)) ?_
  · have huniv : {ω : Sample C | True} = Set.univ := rfl
    rw [hsplit, huniv, finProb_univ, one_mul]
  · intro x _
    obtain ⟨y₀⟩ : Nonempty ((a : {a : Coord C // ¬ (Sum.isLeft a = true)}) → CoordVal C a.1) :=
      inferInstance
    set ω₀ : Sample C := e.symm (x, y₀)
    set ℓ₀ : Leaf C.m C.d := routeLeaf ω₀ z
    have hleaf_eq : ∀ y, routeLeaf (e.symm (x, y)) z = ℓ₀ := by
      intro y
      apply routePrefix_congr_route
      intro a
      have h1 : (e (e.symm (x, y))).1 ⟨Sum.inl a, rfl⟩ = x ⟨Sum.inl a, rfl⟩ := by
        rw [Equiv.apply_symm_apply]
      have h2 : (e (e.symm (x, y₀))).1 ⟨Sum.inl a, rfl⟩ = x ⟨Sum.inl a, rfl⟩ := by
        rw [Equiv.apply_symm_apply]
      exact h1.trans h2.symm
    let coord₀ : {a : Coord C // ¬ (Sum.isLeft a = true)} :=
      ⟨Sum.inr ⟨ℓ₀, leafCell C ℓ₀ z⟩, by simp⟩
    have hset : {y : (a : {a : Coord C // ¬ (Sum.isLeft a = true)}) → CoordVal C a.1 |
        e.symm (x, y) ∈ {ω : Sample C | inB ω z}} =
        {y | y coord₀ = ⟨0, C.hq⟩} := by
      ext y
      simp only [Set.mem_ofPred_eq, inB, leafVal]
      rw [hleaf_eq y]
      have h1 : (e (e.symm (x, y))).2 coord₀ = y coord₀ := by rw [Equiv.apply_symm_apply]
      change e.symm (x, y) coord₀.1 = (⟨0, C.hq⟩ : Fin C.q) ↔ y coord₀ = (⟨0, C.hq⟩ : Fin C.q)
      have h2 : e.symm (x, y) coord₀.1 = y coord₀ := h1
      rw [h2]
    rw [hset]
    have hprob := finProb_coord_eq (α := fun a : {a : Coord C // ¬ (Sum.isLeft a = true)} =>
      CoordVal C a.1) coord₀ (⟨0, C.hq⟩ : Fin C.q)
    have hcard_q : Fintype.card (CoordVal C coord₀.1) = C.q := by
      change Fintype.card (Fin C.q) = C.q
      exact Fintype.card_fin C.q
    rw [hprob, hcard_q]

private lemma finProb_localTestQ (C : Cfg) (U : InternalNode C.m C.d) (i : Fin C.m) (z : ℝ) :
    finProb {ω : Sample C | localTestQ ω U i z} = 1 / (2 * (C.q : ℝ)) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (p := fun a : Coord C => Sum.isLeft a = true) (CoordVal C)
  let c₀ : {a : Coord C // Sum.isLeft a = true} := ⟨Sum.inl ⟨(U, i), edgeCell C (U, i) z⟩, rfl⟩
  let P : ((a : {a : Coord C // Sum.isLeft a = true}) → CoordVal C a.1) → Prop :=
    fun x => x c₀ = true
  have hsplit := finProb_split_const_fiber (p := fun a : Coord C => Sum.isLeft a = true)
    (α := CoordVal C) (A := {ω : Sample C | localTestQ ω U i z}) (P := P)
    (c := 1 / (C.q : ℝ)) ?_ ?_
  · rw [hsplit]
    let a₀ : Coord C := Sum.inl ⟨(U, i), edgeCell C (U, i) z⟩
    have hsetP : {ω : Sample C | P (e ω).1} = {ω : Sample C | ω a₀ = true} := by
      ext ω
      rfl
    rw [hsetP]
    have hprob := finProb_coord_eq (α := CoordVal C) a₀ (true : Bool)
    have hcard_b : Fintype.card (CoordVal C a₀) = 2 := by
      change Fintype.card Bool = 2
      exact Fintype.card_bool
    rw [hprob, hcard_b]
    push_cast
    ring
  · intro x y hP hmem
    apply hP
    have h1 : (e (e.symm (x, y))).1 c₀ = x c₀ := by rw [Equiv.apply_symm_apply]
    exact h1.symm.trans hmem.1
  · intro x hP
    obtain ⟨y₀⟩ : Nonempty ((a : {a : Coord C // ¬ (Sum.isLeft a = true)}) → CoordVal C a.1) :=
      inferInstance
    set ω₀ : Sample C := e.symm (x, y₀)
    set ℓ₀ : Leaf C.m C.d := subtreeLeaf ω₀ U i z
    have hleaf_eq : ∀ y, subtreeLeaf (e.symm (x, y)) U i z = ℓ₀ := by
      intro y
      apply routeFrom_congr_route
      intro a
      have h1 : (e (e.symm (x, y))).1 ⟨Sum.inl a, rfl⟩ = x ⟨Sum.inl a, rfl⟩ := by
        rw [Equiv.apply_symm_apply]
      have h2 : (e (e.symm (x, y₀))).1 ⟨Sum.inl a, rfl⟩ = x ⟨Sum.inl a, rfl⟩ := by
        rw [Equiv.apply_symm_apply]
      exact h1.trans h2.symm
    let coord₀ : {a : Coord C // ¬ (Sum.isLeft a = true)} :=
      ⟨Sum.inr ⟨ℓ₀, leafCell C ℓ₀ z⟩, by simp⟩
    have hset : {y : (a : {a : Coord C // ¬ (Sum.isLeft a = true)}) → CoordVal C a.1 |
        e.symm (x, y) ∈ {ω : Sample C | localTestQ ω U i z}} =
        {y | y coord₀ = ⟨0, C.hq⟩} := by
      ext y
      have hrt : routeVal (e.symm (x, y)) (U, i) z = true := by
        have h1 : (e (e.symm (x, y))).1 c₀ = x c₀ := by rw [Equiv.apply_symm_apply]
        exact h1.trans hP
      simp only [Set.mem_ofPred_eq, localTestQ, hrt, true_and, leafVal]
      rw [hleaf_eq y]
      have h1 : (e (e.symm (x, y))).2 coord₀ = y coord₀ := by rw [Equiv.apply_symm_apply]
      change e.symm (x, y) coord₀.1 = (⟨0, C.hq⟩ : Fin C.q) ↔ y coord₀ = (⟨0, C.hq⟩ : Fin C.q)
      have h2 : e.symm (x, y) coord₀.1 = y coord₀ := h1
      rw [h2]
    rw [hset]
    have hprob := finProb_coord_eq (α := fun a : {a : Coord C // ¬ (Sum.isLeft a = true)} =>
      CoordVal C a.1) coord₀ (⟨0, C.hq⟩ : Fin C.q)
    have hcard_q : Fintype.card (CoordVal C coord₀.1) = C.q := by
      change Fintype.card (Fin C.q) = C.q
      exact Fintype.card_fin C.q
    rw [hprob, hcard_q]

private lemma finProb_routeStep_eq_last (C : Cfg) (P : InternalNode C.m C.d) (z : ℝ) :
    finProb {ω : Sample C | routeStep ω z P = Fin.last C.m} = (1 / 2 : ℝ) ^ C.m := by
  classical
  let edgeA : Fin C.m → Coord C := fun j => Sum.inl ⟨(P, j), edgeCell C (P, j) z⟩
  have hset : {ω : Sample C | routeStep ω z P = Fin.last C.m} =
      Set.univ ∩ ⋂ j ∈ (Finset.univ : Finset (Fin C.m)),
        {ω : Sample C | ω (edgeA j) = (false : Bool)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, routeStep_eq_last_iff, routeVal, Set.univ_inter,
      Set.mem_iInter, Finset.mem_univ, forall_true_left, edgeA]
    exact Iff.rfl
  rw [hset]
  let S : Fin C.m → Finset (Coord C) := fun j => {edgeA j}
  have hdisj0 : ∀ j ∈ (Finset.univ : Finset (Fin C.m)), Disjoint (∅ : Finset (Coord C)) (S j) :=
    fun _ _ => Finset.disjoint_empty_left _
  have hdisj : ((Finset.univ : Finset (Fin C.m)) : Set (Fin C.m)).PairwiseDisjoint S := by
    intro j₁ _ j₂ _ hne
    change Disjoint (S j₁) (S j₂)
    simp only [S, Finset.disjoint_singleton]
    intro heq
    have h1 := Sum.inl.inj heq
    have h2 : (P, j₁) = (P, j₂) := congrArg Sigma.fst h1
    exact hne (Prod.mk.inj h2).2
  have hdep0 : DependsOn (∅ : Finset (Coord C)) (Set.univ : Set (Sample C)) := fun _ _ _ => Iff.rfl
  have hdep : ∀ j ∈ (Finset.univ : Finset (Fin C.m)),
      DependsOn (S j) {ω : Sample C | ω (edgeA j) = (false : Bool)} := by
    intro j _ ω ω' h
    have h1 := h (edgeA j) (Finset.mem_singleton_self _)
    simp [h1]
  rw [finProb_inter_biInter_of_disjoint Finset.univ ∅ S hdisj0 hdisj hdep0 hdep,
    finProb_univ, one_mul]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin C.m)),
      finProb {ω : Sample C | ω (edgeA j) = (false : Bool)} = (1 / 2 : ℝ) := by
    intro j _
    have h := finProb_coord_eq (α := CoordVal C) (edgeA j) (false : Bool)
    have hcard_b : Fintype.card (CoordVal C (edgeA j)) = 2 := by
      change Fintype.card Bool = 2
      exact Fintype.card_bool
    rw [h, hcard_b]
    norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma finProb_noDefault (C : Cfg) (x : ℝ) :
    finProb {ω : Sample C | NoDefault ω x} = (1 - (1 / 2 : ℝ) ^ C.m) ^ C.d := by
  classical
  let NoDefUpTo (k : ℕ) (hk : k ≤ C.d) : Set (Sample C) :=
    {ω : Sample C | ∀ j (hj : j < k),
      routeStep ω x ⟨⟨j, lt_of_lt_of_le hj hk⟩, routePrefix ω x j (le_of_lt (lt_of_lt_of_le hj hk))⟩ ≠
        Fin.last C.m}
  have hind : ∀ (k : ℕ) (hk : k ≤ C.d),
      finProb (NoDefUpTo k hk) = (1 - (1 / 2 : ℝ) ^ C.m) ^ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h : NoDefUpTo 0 hk = Set.univ := by ext ω; simp [NoDefUpTo]
      rw [h, finProb_univ, pow_zero]
    | succ k ih =>
      intro hk
      let Reach (p : Fin k → Fin (C.m + 1)) : Set (Sample C) :=
        NoDefUpTo k (by omega) ∩ {ω : Sample C | routePrefix ω x k (by omega) = p}
      let NonDefAt (p : Fin k → Fin (C.m + 1)) : Set (Sample C) :=
        {ω : Sample C | routeStep ω x ⟨⟨k, by omega⟩, p⟩ ≠ Fin.last C.m}
      have hpart_k : NoDefUpTo k (by omega) =
          ⋃ p ∈ (Finset.univ : Finset (Fin k → Fin (C.m + 1))), Reach p := by
        ext ω
        simp [Reach]
      have hpart_k1 : NoDefUpTo (k + 1) hk =
          ⋃ p ∈ (Finset.univ : Finset (Fin k → Fin (C.m + 1))), (Reach p ∩ NonDefAt p) := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff,
          Reach, NonDefAt, NoDefUpTo, Set.mem_ofPred_eq]
        constructor
        · intro hall
          refine ⟨routePrefix ω x k (by omega), ⟨fun j hj => hall j (by omega), rfl⟩,
            hall k (Nat.lt_succ_self k)⟩
        · rintro ⟨p, ⟨hprev, rfl⟩, hcur⟩ j hj
          by_cases hjk : j < k
          · exact hprev j hjk
          · have heq : j = k := by omega
            subst heq
            exact hcur
      have hdisj_k : ((Finset.univ : Finset (Fin k → Fin (C.m + 1))) :
          Set (Fin k → Fin (C.m + 1))).PairwiseDisjoint Reach := by
        intro p₁ _ p₂ _ hne
        change Disjoint (Reach p₁) (Reach p₂)
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.2.symm.trans h2.2)
      have hdisj_k1 : ((Finset.univ : Finset (Fin k → Fin (C.m + 1))) :
          Set (Fin k → Fin (C.m + 1))).PairwiseDisjoint (fun p => Reach p ∩ NonDefAt p) :=
        hdisj_k.mono fun _ _ h => h.1
      let S_lt : Finset (Coord C) :=
        Finset.univ.filter fun a => match a with
          | Sum.inl ⟨e, _⟩ => e.1.1.1 < k
          | Sum.inr _ => False
      let S_eq (p : Fin k → Fin (C.m + 1)) : Finset (Coord C) :=
        Finset.univ.image fun j : Fin C.m =>
          Sum.inl ⟨(⟨⟨k, by omega⟩, p⟩, j), edgeCell C (⟨⟨k, by omega⟩, p⟩, j) x⟩
      have hdisj_S : ∀ p, Disjoint S_lt (S_eq p) := by
        intro p
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at ha1
        simp only [S_eq, Finset.mem_image, Finset.mem_univ, true_and] at ha2
        obtain ⟨j, rfl⟩ := ha2
        dsimp only at ha1
        omega
      have hpref_dep : ∀ {j : ℕ} (hj : j ≤ k) (ω ω' : Sample C),
          (∀ a ∈ S_lt, ω a = ω' a) →
          routePrefix ω x j (le_trans hj (by omega)) =
          routePrefix ω' x j (le_trans hj (by omega)) := by
        intro j
        induction j with
        | zero => intro _ _ _ _; rfl
        | succ j ihj =>
          intro hj ω ω' h
          simp only [routePrefix]
          rw [ihj (by omega) ω ω' h]
          congr 1
          apply routeStep_congr
          intro r
          exact h _ (by simp [S_lt]; omega)
      have hdep_reach : ∀ p, DependsOn S_lt (Reach p) := by
        intro p ω ω' h
        have hp : routePrefix ω x k (by omega) = routePrefix ω' x k (by omega) :=
          hpref_dep le_rfl ω ω' h
        have hstep : ∀ j (hj : j < k),
            routeStep ω x ⟨⟨j, lt_of_lt_of_le hj (by omega)⟩, routePrefix ω x j (by omega)⟩ =
            routeStep ω' x ⟨⟨j, lt_of_lt_of_le hj (by omega)⟩, routePrefix ω' x j (by omega)⟩ := by
          intro j hj
          rw [hpref_dep (le_of_lt hj) ω ω' h]
          apply routeStep_congr
          intro r
          exact h _ (by simp [S_lt]; exact hj)
        simp only [Reach, NoDefUpTo, Set.mem_inter_iff, Set.mem_ofPred_eq, hp]
        exact and_congr (forall₂_congr fun j hj => by rw [hstep j hj]) Iff.rfl
      have hdep_nondef : ∀ p, DependsOn (S_eq p) (NonDefAt p) := by
        intro p ω ω' h
        have hrs : routeStep ω x ⟨⟨k, by omega⟩, p⟩ = routeStep ω' x ⟨⟨k, by omega⟩, p⟩ :=
          routeStep_congr fun j => h _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        simp only [NonDefAt, Set.mem_ofPred_eq, hrs]
      have hprob_nondef : ∀ p, finProb (NonDefAt p) = 1 - (1 / 2 : ℝ) ^ C.m := by
        intro p
        have hc : NonDefAt p = ({ω : Sample C | routeStep ω x ⟨⟨k, by omega⟩, p⟩ = Fin.last C.m})ᶜ := rfl
        rw [hc, finProb_compl, finProb_routeStep_eq_last]
      rw [hpart_k1, finProb_biUnion_disjoint _ _ hdisj_k1]
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin k → Fin (C.m + 1))),
          finProb (Reach p ∩ NonDefAt p) = finProb (Reach p) * (1 - (1 / 2 : ℝ) ^ C.m) := by
        intro p _
        rw [finProb_inter_of_disjoint (hdisj_S p) (hdep_reach p) (hdep_nondef p), hprob_nondef p]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        ← finProb_biUnion_disjoint _ _ hdisj_k, ← hpart_k, ih (by omega), pow_succ]
  simpa [NoDefUpTo, NoDefault] using hind C.d le_rfl

private lemma finProb_firstDefault_and_all_fail (C : Cfg) (x : ℝ) (U : InternalNode C.m C.d)
    {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    finProb ({ω : Sample C | FirstDefaultAt ω x U} ∩
      ⋂ p ∈ (Finset.univ.biUnion fun i : Fin C.m =>
        (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).image
          (fun n => (i, n))),
      {ω : Sample C | ¬ localTestQ ω U p.1 (x + t * C.b p.2)}) =
    finProb {ω : Sample C | FirstDefaultAt ω x U} *
      (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)) := by
  classical
  let K : Finset (Fin C.m × ℕ) :=
    Finset.univ.biUnion fun i : Fin C.m =>
      (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).image
        (fun n => (i, n))
  let S₀ : Finset (Coord C) :=
    Finset.univ.filter fun a => match a with
      | Sum.inl ⟨e, c⟩ =>
        (e.1.1.1 < U.1.1) ∨ (e.1 = U ∧ c = edgeCell C e x)
      | Sum.inr _ => False
  let S (p : Fin C.m × ℕ) : Finset (Coord C) :=
    let z := x + t * C.b p.2
    Finset.univ.filter fun a => match a with
      | Sum.inl ⟨e, c⟩ =>
        c = edgeCell C e z ∧
        (e = (U, p.1) ∨
          (∃ hgt : U.1.1 < e.1.1.1,
            (∀ a : Fin U.1.1, e.1.2 ⟨a.1, lt_trans a.2 hgt⟩ = U.2 a) ∧
            e.1.2 ⟨U.1.1, hgt⟩ = p.1.castSucc))
      | Sum.inr ⟨ℓ, c⟩ =>
        c = leafCell C ℓ z ∧
        (∀ a : Fin U.1.1, ℓ ⟨a.1, lt_trans a.2 U.1.2⟩ = U.2 a) ∧
        ℓ ⟨U.1.1, U.1.2⟩ = p.1.castSucc
  have hK_mem : ∀ p ∈ K, p.2 ∈ Icc (uStart C.m C.d C.g C.r (U, p.1))
      (vEnd C.m C.d C.g C.r (U, p.1)) := by
    intro p hp
    simp only [K, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_Icc] at hp
    obtain ⟨i, n, hn, rfl⟩ := hp
    exact hn
  have hdisj0 : ∀ p ∈ K, Disjoint S₀ (S p) := by
    intro p hp
    have hnp := hK_mem p hp
    rw [Finset.disjoint_left]
    intro a ha0 hap
    cases a with
    | inr b => simp [S₀] at ha0
    | inl b =>
      rcases b with ⟨e, c⟩
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha0
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hap
      rcases hap with ⟨rfl, rfl | ⟨hgt, _, _⟩⟩
      · rcases ha0 with hlt | ⟨_, hceq⟩
        · exact lt_irrefl _ hlt
        · exact (window_cells_distinct C.hb C.hpos C.hb0 C.hup le_rfl x ht).1 p.2 hnp hceq
      · rcases ha0 with hlt | ⟨heq, _⟩
        · omega
        · rw [heq] at hgt; exact lt_irrefl _ hgt
  have hdisj : (K : Set (Fin C.m × ℕ)).PairwiseDisjoint S := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hn₁ := hK_mem p₁ hp₁
    have hn₂ := hK_mem p₂ hp₂
    change Disjoint (S p₁) (S p₂)
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    cases a with
    | inl b =>
      rcases b with ⟨e, c⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      rcases ha1 with ⟨rfl, rfl | ⟨hgt1, hpr1, hst1⟩⟩
      · rcases ha2 with ⟨hceq, he2 | ⟨hgt2, _, _⟩⟩
        · have hi : p₁.1 = p₂.1 := (Prod.mk.inj he2).2
          have hn_ne : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext hi h)
          rw [← hi] at hn₂
          exact (window_cells_distinct C.hb C.hpos C.hb0 C.hup le_rfl x ht).2
            p₁.2 hn₁ p₂.2 hn₂ hn_ne hceq
        · exact lt_irrefl _ hgt2
      · rcases ha2 with ⟨hceq, rfl | ⟨hgt2, _, hst2⟩⟩
        · exact lt_irrefl _ hgt1
        · have hi : p₁.1 = p₂.1 := Fin.castSucc_inj.mp (hst1.symm.trans hst2)
          have hn_ne : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext hi h)
          rw [← hi] at hn₂
          have hbnd := C.edge_inSubtree_bounds U p₁.1 e hgt1 hpr1 hst1
          have hvle : vEnd C.m C.d C.g C.r (U, p₁.1) ≤ vEnd C.m C.d C.g C.r e := by
            have := C.uStart_le_vEnd e; omega
          exact (window_cells_distinct C.hb C.hpos C.hb0 C.hup hvle x ht).2
            p₁.2 hn₁ p₂.2 hn₂ hn_ne hceq
    | inr b =>
      rcases b with ⟨ℓ, c⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      rcases ha1 with ⟨rfl, hpr1, hst1⟩
      rcases ha2 with ⟨hceq, _, hst2⟩
      have hi : p₁.1 = p₂.1 := Fin.castSucc_inj.mp (hst1.symm.trans hst2)
      have hn_ne : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext hi h)
      rw [← hi] at hn₂
      have hvle := (C.leaf_inSubtree_bounds U p₁.1 ℓ hpr1 hst1).1
      exact (window_cells_distinct C.hb C.hpos C.hb0 C.hup hvle x ht).2
        p₁.2 hn₁ p₂.2 hn₂ hn_ne hceq
  have hdep0 : DependsOn S₀ {ω : Sample C | FirstDefaultAt ω x U} := by
    intro ω ω' h
    have hpref : ∀ (j : ℕ) (hj : j ≤ U.1.1),
        routePrefix ω x j (le_trans hj (le_of_lt U.1.2)) =
        routePrefix ω' x j (le_trans hj (le_of_lt U.1.2)) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        simp only [routePrefix]
        rw [ihj (by omega)]
        congr 1
        apply routeStep_congr
        intro r
        exact h _ (by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          left
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj)
    have hstep_lt : ∀ j (hj : j < U.1.1),
        routeStep ω x ⟨⟨j, lt_trans hj U.1.2⟩, routePrefix ω x j (le_of_lt (lt_trans hj U.1.2))⟩ =
        routeStep ω' x ⟨⟨j, lt_trans hj U.1.2⟩, routePrefix ω' x j (le_of_lt (lt_trans hj U.1.2))⟩ := by
      intro j hj
      rw [hpref j (le_of_lt hj)]
      apply routeStep_congr
      intro r
      exact h _ (by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        left
        exact hj)
    have hstep_U : routeStep ω x U = routeStep ω' x U :=
      routeStep_congr fun r => h _ (by simp [S₀])
    simp only [Set.mem_ofPred_eq, FirstDefaultAt, hpref U.1.1 le_rfl, hstep_U]
    exact and_congr Iff.rfl (and_congr (forall₂_congr fun j hj => by rw [hstep_lt j hj]) Iff.rfl)
  have hdepS : ∀ p ∈ K, DependsOn (S p) {ω : Sample C | ¬ localTestQ ω U p.1 (x + t * C.b p.2)} := by
    intro p _ ω ω' h
    set z := x + t * C.b p.2
    have hrt : routeVal ω (U, p.1) z = routeVal ω' (U, p.1) z :=
      h _ (by simp [S, z])
    have hleaf : subtreeLeaf ω U p.1 z = subtreeLeaf ω' U p.1 z := by
      unfold subtreeLeaf
      refine routeFrom_congr_subtree U p.1 (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega)
        (Fin.snoc U.2 p.1.castSucc) le_rfl ?_ ?_ ?_
      · intro a
        have h1 : (⟨a.1, by omega⟩ : Fin (U.1.1 + 1)) = a.castSucc := rfl
        rw [h1, Fin.snoc_castSucc]
      · have h1 : (⟨U.1.1, Nat.lt_succ_self _⟩ : Fin (U.1.1 + 1)) = Fin.last U.1.1 := rfl
        rw [h1, Fin.snoc_last]
      · intro e' hgt hpr hst
        refine h _ ?_
        simp only [S, z, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨hgt, hpr, hst⟩
    have hlv : leafVal ω (subtreeLeaf ω U p.1 z) z = leafVal ω' (subtreeLeaf ω' U p.1 z) z := by
      rw [hleaf]
      have hpr := subtreeLeaf_prefix ω' U p.1 z
      refine h _ ?_
      simp only [S, z, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpr.1, hpr.2⟩
    simp only [Set.mem_ofPred_eq, localTestQ, hrt, hlv]
  rw [finProb_inter_biInter_of_disjoint K S₀ S hdisj0 hdisj hdep0 hdepS]
  have hterm : ∀ p ∈ K,
      finProb {ω : Sample C | ¬ localTestQ ω U p.1 (x + t * C.b p.2)} =
      1 - 1 / (2 * (C.q : ℝ)) := by
    intro p _
    have hc : {ω : Sample C | ¬ localTestQ ω U p.1 (x + t * C.b p.2)} =
        ({ω : Sample C | localTestQ ω U p.1 (x + t * C.b p.2)})ᶜ := rfl
    rw [hc, finProb_compl, finProb_localTestQ]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  congr 1
  have hcardK : K.card = C.m * C.r (C.d - U.1.1) := by
    unfold K
    rw [Finset.card_biUnion]
    · have hc : ∀ i : Fin C.m,
          ((Finset.Icc (uStart C.m C.d C.g C.r (U, i))
            (vEnd C.m C.d C.g C.r (U, i))).image (fun n => (i, n))).card =
          C.r (C.d - U.1.1) := by
        intro i
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Icc]
        have hv1 := C.vEnd_add_one (U, i)
        dsimp only at hv1
        omega
      simp [hc]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  rw [hcardK]

/- Representative dilations and union bound at a fixed center `x` -/

private noncomputable def repDilations (C : Cfg) (x : ℝ) (U : InternalNode C.m C.d) : Finset ℝ := by
  classical
  exact insert (1 : ℝ) (Finset.univ.biUnion fun i : Fin C.m =>
    (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
      fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n))

private lemma repDilations_subset_Icc (C : Cfg) (x : ℝ) (U : InternalNode C.m C.d) :
    ∀ t ∈ repDilations C x U, t ∈ Icc (1 : ℝ) 2 := by
  classical
  intro t ht
  unfold repDilations at ht
  rw [Finset.mem_insert] at ht
  rcases ht with rfl | ht
  · exact ⟨le_rfl, by norm_num⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    obtain ⟨i, n, _, hmem⟩ := ht
    have hIoc := crossingFinset_subset_Ioc (gridSize_pos C.b _) x (C.hpos n) t hmem
    exact ⟨le_of_lt hIoc.1, hIoc.2⟩

private lemma b_ratio_lower_pow (C : Cfg) :
    ∀ u k : ℕ, C.α ^ k * C.b u ≤ C.b (u + k) := by
  intro u k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have h1 := C.hlow (u + k)
    have h2 : C.α * (C.α ^ k * C.b u) ≤ C.α * C.b (u + k) :=
      mul_le_mul_of_nonneg_left ih C.hα_pos.le
    exact le_trans h2 (by simpa [Nat.add_assoc] using h1)

private lemma card_repDilations_le (C : Cfg) (x : ℝ) (U : InternalNode C.m C.d) :
    ((repDilations C x U).card : ℝ) ≤
      1 + 3 * (C.m : ℝ) * (C.r (C.d - U.1.1) : ℝ) * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by
  classical
  unfold repDilations
  have h1 : (insert (1 : ℝ) (Finset.univ.biUnion fun i : Fin C.m =>
      (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
        fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n))).card ≤
      1 + (Finset.univ.biUnion fun i : Fin C.m =>
        (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
          fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card := by
    have := Finset.card_insert_le (1 : ℝ) (Finset.univ.biUnion fun i : Fin C.m =>
      (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
        fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n))
    omega
  refine le_trans (Nat.cast_le.mpr h1) ?_
  push_cast
  have hα_le1 : C.α ≤ 1 := by
    have h1 := C.hlow 0
    have h2 := C.hup 0
    nlinarith [C.hpos 0]
  have hαinv_ge1 : 1 ≤ C.α⁻¹ := (one_le_inv₀ C.hα_pos).mpr hα_le1
  have hpow_ge1 : (1 : ℝ) ≤ (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := one_le_pow₀ hαinv_ge1
  have hterm : ∀ (i : Fin C.m) (n : ℕ),
      n ∈ Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)) →
      ((crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ) ≤
      3 * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by
    intro i n hn
    have hcc := card_crossingFinset_le (gridSize_pos C.b (vStar C.m C.d C.g C.r (U, i))) x (C.hpos n)
    have hgs := gridSize_lt_two_div C.hb C.hpos C.hb0 (vStar C.m C.d C.g C.r (U, i))
    have hbn : C.b n ≤ C.b (uStart C.m C.d C.g C.r (U, i)) := C.hb.antitone (Finset.mem_Icc.mp hn).1
    have hvs : vStar C.m C.d C.g C.r (U, i) ≤ uStart C.m C.d C.g C.r (U, i) + 2 * C.r (C.d - U.1.1) := by
      unfold vStar; dsimp only; omega
    have hbv : C.α ^ (2 * C.r (C.d - U.1.1)) * C.b (uStart C.m C.d C.g C.r (U, i)) ≤
        C.b (vStar C.m C.d C.g C.r (U, i)) :=
      le_trans (b_ratio_lower_pow C _ _) (C.hb.antitone hvs)
    have hdiv : C.b (uStart C.m C.d C.g C.r (U, i)) / C.b (vStar C.m C.d C.g C.r (U, i)) ≤
        (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by
      rw [div_le_iff₀ (C.hpos _), inv_pow]
      have hαpow : 0 < C.α ^ (2 * C.r (C.d - U.1.1)) := pow_pos C.hα_pos _
      rw [← div_eq_inv_mul, le_div_iff₀' hαpow]
      linarith
    have hmul : (gridSize C.b (vStar C.m C.d C.g C.r (U, i)) : ℝ) * C.b n ≤
        2 * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by
      have h2div_nn : 0 ≤ 2 / C.b (vStar C.m C.d C.g C.r (U, i)) :=
        div_nonneg (by norm_num) (C.hpos _).le
      calc (gridSize C.b (vStar C.m C.d C.g C.r (U, i)) : ℝ) * C.b n
          ≤ (2 / C.b (vStar C.m C.d C.g C.r (U, i))) * C.b (uStart C.m C.d C.g C.r (U, i)) := by
            exact mul_le_mul hgs.le hbn (C.hpos n).le h2div_nn
        _ = 2 * (C.b (uStart C.m C.d C.g C.r (U, i)) / C.b (vStar C.m C.d C.g C.r (U, i))) := by ring
        _ ≤ 2 * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by linarith
    linarith
  have hbi1 : ((Finset.univ.biUnion fun i : Fin C.m =>
      (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
        fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ) ≤
      ∑ i : Fin C.m, ∑ n ∈ Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)),
        ((crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ) := by
    have hnat : (Finset.univ.biUnion fun i : Fin C.m =>
        (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
          fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card ≤
        ∑ i : Fin C.m, ∑ n ∈ Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)),
          (crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card := by
      refine le_trans Finset.card_biUnion_le ?_
      exact Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_le : (∑ i : Fin C.m,
      ∑ n ∈ Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)),
        ((crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ)) ≤
      3 * (C.m : ℝ) * (C.r (C.d - U.1.1) : ℝ) * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by
    have hinner : ∀ i : Fin C.m,
        (∑ n ∈ Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)),
          ((crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ)) ≤
        (C.r (C.d - U.1.1) : ℝ) * (3 * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1))) := by
      intro i
      refine le_trans (Finset.sum_le_sum fun n hn => hterm i n hn) ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      have hv1 := C.vEnd_add_one (U, i)
      dsimp only at hv1
      have hcard : vEnd C.m C.d C.g C.r (U, i) + 1 - uStart C.m C.d C.g C.r (U, i) =
          C.r (C.d - U.1.1) := by omega
      rw [hcard]
    refine le_trans (Finset.sum_le_sum fun i _ => hinner i) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  linarith

private lemma exists_repDilation_localTestQ_eq (C : Cfg) (ω : Sample C) (x : ℝ)
    (U : InternalNode C.m C.d) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    ∃ t₀ ∈ repDilations C x U, ∀ (i : Fin C.m) (n : ℕ),
      n ∈ Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)) →
      (localTestQ ω U i (x + t * C.b n) ↔ localTestQ ω U i (x + t₀ * C.b n)) := by
  classical
  let Rle : Finset ℝ := (repDilations C x U).filter (· ≤ t)
  have h1mem : (1 : ℝ) ∈ Rle := by
    simp only [Rle, Finset.mem_filter, repDilations, Finset.mem_insert, true_or, true_and]
    exact ht.1
  have hne : Rle.Nonempty := ⟨1, h1mem⟩
  set t₀ := Rle.max' hne
  have ht₀_mem : t₀ ∈ Rle := Finset.max'_mem Rle hne
  have ht₀_rep : t₀ ∈ repDilations C x U := (Finset.mem_filter.mp ht₀_mem).1
  have ht₀_le : t₀ ≤ t := (Finset.mem_filter.mp ht₀_mem).2
  have ht₀_ge1 : 1 ≤ t₀ := (repDilations_subset_Icc C x U t₀ ht₀_rep).1
  refine ⟨t₀, ht₀_rep, fun i n hn => ?_⟩
  have hno : ∀ s ∈ crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n),
      ¬ (t₀ < s ∧ s ≤ t) := by
    intro s hs ⟨hlt, hle⟩
    have hs_rep : s ∈ repDilations C x U := by
      unfold repDilations
      rw [Finset.mem_insert]
      right
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
      exact ⟨i, n, hn, hs⟩
    have hs_Rle : s ∈ Rle := Finset.mem_filter.mpr ⟨hs_rep, hle⟩
    exact not_le_of_gt hlt (Finset.le_max' Rle s hs_Rle)
  have hfl := floor_eq_of_no_crossing (gridSize_pos C.b (vStar C.m C.d C.g C.r (U, i)))
    x (C.hpos n) ht₀_ge1 ht₀_le ht.2 hno
  have hcell_star := cellIdx_eq_of_floor_eq (gridSize_pos C.b (vStar C.m C.d C.g C.r (U, i))) hfl
  have hcell_le : ∀ {j : ℕ}, j ≤ vStar C.m C.d C.g C.r (U, i) →
      cellIdx (gridSize C.b j) (gridSize_pos C.b j) (x + t * C.b n) =
      cellIdx (gridSize C.b j) (gridSize_pos C.b j) (x + t₀ * C.b n) := by
    intro j hj
    exact cellIdx_eq_of_dvd (gridSize_pos C.b j) (gridSize_pos C.b _)
      (gridSize_dvd C.hb C.hpos hj) hcell_star
  have hrt : routeVal ω (U, i) (x + t * C.b n) = routeVal ω (U, i) (x + t₀ * C.b n) := by
    unfold routeVal edgeCell
    rw [hcell_le (C.vEnd_le_vStar (U, i))]
  have hleaf : subtreeLeaf ω U i (x + t * C.b n) = subtreeLeaf ω U i (x + t₀ * C.b n) := by
    have hrec : ∀ (s k : ℕ) (hk : k + s = C.d) (p : Fin k → Fin (C.m + 1))
        (hge : U.1.1 + 1 ≤ k)
        (hpref : ∀ a : Fin U.1.1, p ⟨a.1, lt_of_lt_of_le (lt_trans a.2 (Nat.lt_succ_self _)) hge⟩ = U.2 a)
        (hstep : p ⟨U.1.1, lt_of_lt_of_le (Nat.lt_succ_self _) hge⟩ = i.castSucc),
        routeFrom ω (x + t * C.b n) s k hk p = routeFrom ω (x + t₀ * C.b n) s k hk p := by
      intro s
      induction s with
      | zero => intro _ _ _ _ _ _; rfl
      | succ s ih =>
        intro k hk p hge hpref hstep
        simp only [routeFrom]
        have hgt : U.1.1 < k := by omega
        have hrs : routeStep ω (x + t * C.b n) ⟨⟨k, by omega⟩, p⟩ =
            routeStep ω (x + t₀ * C.b n) ⟨⟨k, by omega⟩, p⟩ := by
          have hrv : ∀ j : Fin C.m,
              routeVal ω (⟨⟨k, by omega⟩, p⟩, j) (x + t * C.b n) =
              routeVal ω (⟨⟨k, by omega⟩, p⟩, j) (x + t₀ * C.b n) := by
            intro j
            have hbnd := (C.edge_inSubtree_bounds U i (⟨⟨k, by omega⟩, p⟩, j) hgt hpref hstep).2
            unfold routeVal edgeCell
            rw [hcell_le hbnd]
          unfold routeStep
          simp_rw [hrv]
        rw [hrs]
        refine ih (k + 1) (by omega) _ (by omega) ?_ ?_
        · intro a
          have h1 : (⟨a.1, by omega⟩ : Fin (k + 1)) = (⟨a.1, by omega⟩ : Fin k).castSucc := rfl
          rw [h1, Fin.snoc_castSucc]; exact hpref a
        · have h1 : (⟨U.1.1, by omega⟩ : Fin (k + 1)) = (⟨U.1.1, by omega⟩ : Fin k).castSucc := rfl
          rw [h1, Fin.snoc_castSucc]; exact hstep
    unfold subtreeLeaf
    refine hrec (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega) (Fin.snoc U.2 i.castSucc) le_rfl ?_ ?_
    · intro a
      have h1 : (⟨a.1, by omega⟩ : Fin (U.1.1 + 1)) = a.castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
    · have h1 : (⟨U.1.1, Nat.lt_succ_self _⟩ : Fin (U.1.1 + 1)) = Fin.last U.1.1 := rfl
      rw [h1, Fin.snoc_last]
  have hlv : leafVal ω (subtreeLeaf ω U i (x + t * C.b n)) (x + t * C.b n) =
      leafVal ω (subtreeLeaf ω U i (x + t₀ * C.b n)) (x + t₀ * C.b n) := by
    rw [hleaf]
    have hpr := subtreeLeaf_prefix ω U i (x + t₀ * C.b n)
    have hbnd := (C.leaf_inSubtree_bounds U i (subtreeLeaf ω U i (x + t₀ * C.b n)) hpr.1 hpr.2).2
    unfold leafVal leafCell
    rw [hcell_le hbnd]
  simp only [localTestQ, hrt, hlv]

private lemma finProb_bad_at_stable_center (C : Cfg) {x : ℝ} (hstab : IsStable C x)
    {δ₁ δ₂ : ℝ} (hδ₁ : (1 - (1 / 2 : ℝ) ^ C.m) ^ C.d ≤ δ₁)
    (hδ₂ : ∀ h : ℕ, 1 ≤ h → h ≤ C.d →
      (1 + 3 * (C.m : ℝ) * (C.r h : ℝ) * (C.α⁻¹) ^ (2 * C.r h)) *
        (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r h) ≤ δ₂) :
    finProb {ω : Sample C | ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d,
      ¬ inB ω (x + t * C.b n)} ≤ δ₁ + δ₂ := by
  classical
  let Bad := {ω : Sample C | ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d,
    ¬ inB ω (x + t * C.b n)}
  let FailU (U : InternalNode C.m C.d) : Set (Sample C) :=
    ⋃ t₀ ∈ repDilations C x U,
      ({ω : Sample C | FirstDefaultAt ω x U} ∩
        ⋂ p ∈ (Finset.univ.biUnion fun i : Fin C.m =>
          (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).image
            (fun n => (i, n))),
        {ω : Sample C | ¬ localTestQ ω U p.1 (x + t₀ * C.b p.2)})
  have hsub : Bad ⊆ {ω : Sample C | NoDefault ω x} ∪
      ⋃ U ∈ (Finset.univ : Finset (InternalNode C.m C.d)), FailU U := by
    intro ω hω
    rcases noDefault_or_exists_firstDefault ω x with hnd | ⟨U, hdef⟩
    · exact Or.inl hnd
    · right
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      refine ⟨U, ?_⟩
      obtain ⟨t, ht, hno⟩ := hω
      obtain ⟨t₀, ht₀, hiff⟩ := exists_repDilation_localTestQ_eq C ω x U ht
      simp only [FailU, Set.mem_iUnion, exists_prop]
      refine ⟨t₀, ht₀, hdef, ?_⟩
      simp only [Set.mem_iInter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_Icc, Set.mem_ofPred_eq]
      rintro p ⟨i, n, hn, rfl⟩ hQ0
      have hQ : localTestQ ω U i (x + t * C.b n) := (hiff i n hn).mpr hQ0
      have hin := localTestQ_imp_inB ω hstab hdef hn ht hQ
      have hn_lt : n < treeSpan C.m C.g C.r C.d :=
        lt_of_le_of_lt hn.2 (C.vEnd_lt_treeSpan (U, i))
      exact hno n hn_lt hin
  have hFailU : ∀ U : InternalNode C.m C.d,
      finProb (FailU U) ≤ finProb {ω : Sample C | FirstDefaultAt ω x U} * δ₂ := by
    intro U
    refine le_trans (finProb_biUnion_le (repDilations C x U) _) ?_
    have hterm : ∀ t₀ ∈ repDilations C x U,
        finProb ({ω : Sample C | FirstDefaultAt ω x U} ∩
          ⋂ p ∈ (Finset.univ.biUnion fun i : Fin C.m =>
            (Finset.Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).image
              (fun n => (i, n))),
          {ω : Sample C | ¬ localTestQ ω U p.1 (x + t₀ * C.b p.2)}) =
        finProb {ω : Sample C | FirstDefaultAt ω x U} *
          (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)) :=
      fun t₀ ht₀ => finProb_firstDefault_and_all_fail C x U (repDilations_subset_Icc C x U t₀ ht₀)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_repDilations_le C x U
    have hbase : 0 ≤ (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)) := by
      apply pow_nonneg
      have hq1 : (1 : ℝ) ≤ (C.q : ℝ) := by exact_mod_cast C.hq
      have : 1 / (2 * (C.q : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hprod : ((repDilations C x U).card : ℝ) *
        (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)) ≤ δ₂ :=
      le_trans (mul_le_mul_of_nonneg_right hcard hbase)
        (hδ₂ (C.d - U.1.1) (by have := U.1.2; omega) (by omega))
    have hnn := finProb_nonneg {ω : Sample C | FirstDefaultAt ω x U}
    calc ((repDilations C x U).card : ℝ) *
          (finProb {ω : Sample C | FirstDefaultAt ω x U} *
            (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)))
        = finProb {ω : Sample C | FirstDefaultAt ω x U} *
          (((repDilations C x U).card : ℝ) *
            (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1))) := by ring
      _ ≤ finProb {ω : Sample C | FirstDefaultAt ω x U} * δ₂ :=
          mul_le_mul_of_nonneg_left hprod hnn
  have hsum_U : ∑ U : InternalNode C.m C.d, finProb {ω : Sample C | FirstDefaultAt ω x U} ≤ 1 := by
    rw [← finProb_biUnion_disjoint Finset.univ _
      ((firstDefaultAt_pairwiseDisjoint C x).subset (Set.subset_univ _))]
    exact finProb_le_one _
  have hδ₂_nn : 0 ≤ δ₂ := by
    have h0 := hδ₂ 1 le_rfl C.hd
    have hq1 : (1 : ℝ) ≤ (C.q : ℝ) := by exact_mod_cast C.hq
    have h1 : 0 ≤ 1 - 1 / (2 * (C.q : ℝ)) := by
      have : 1 / (2 * (C.q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have h2 : 0 ≤ (1 + 3 * (C.m : ℝ) * (C.r 1 : ℝ) * (C.α⁻¹) ^ (2 * C.r 1)) *
        (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r 1) := by
      have hαp := C.hα_pos
      positivity
    exact le_trans h2 h0
  calc finProb Bad
      ≤ finProb ({ω : Sample C | NoDefault ω x} ∪
          ⋃ U ∈ (Finset.univ : Finset (InternalNode C.m C.d)), FailU U) := finProb_mono hsub
    _ ≤ finProb {ω : Sample C | NoDefault ω x} +
          finProb (⋃ U ∈ (Finset.univ : Finset (InternalNode C.m C.d)), FailU U) :=
        finProb_union_le _ _
    _ ≤ δ₁ + ∑ U : InternalNode C.m C.d, finProb (FailU U) := by
        have h1 : finProb {ω : Sample C | NoDefault ω x} ≤ δ₁ := by
          rw [finProb_noDefault]; exact hδ₁
        exact add_le_add h1 (finProb_biUnion_le Finset.univ FailU)
    _ ≤ δ₁ + ∑ U : InternalNode C.m C.d, finProb {ω : Sample C | FirstDefaultAt ω x U} * δ₂ :=
        add_le_add_right (Finset.sum_le_sum fun U _ => hFailU U) δ₁
    _ = δ₁ + (∑ U : InternalNode C.m C.d, finProb {ω : Sample C | FirstDefaultAt ω x U}) * δ₂ := by
        rw [Finset.sum_mul]
    _ ≤ δ₁ + 1 * δ₂ := add_le_add_right (mul_le_mul_of_nonneg_right hsum_U hδ₂_nn) δ₁
    _ = δ₁ + δ₂ := by ring

/- ### Section 5: Single-scale open hitting set via finite-sample averaging -/

private noncomputable def Nstar (C : Cfg) : ℕ :=
  gridSize C.b (treeSpan C.m C.g C.r C.d)

private lemma Nstar_pos (C : Cfg) : 0 < Nstar C :=
  gridSize_pos C.b _

private lemma inB_iff_of_Nstar_cell_eq (C : Cfg) (ω : Sample C) {z₁ z₂ : ℝ}
    (h : cellIdx (Nstar C) (Nstar_pos C) z₁ = cellIdx (Nstar C) (Nstar_pos C) z₂) :
    inB ω z₁ ↔ inB ω z₂ := by
  have hedge : ∀ e : Edge C.m C.d, edgeCell C e z₁ = edgeCell C e z₂ := by
    intro e
    exact cellIdx_eq_of_dvd (gridSize_pos C.b _) (Nstar_pos C)
      (gridSize_dvd C.hb C.hpos (le_of_lt (C.vEnd_lt_treeSpan e))) h
  have hleaf_cell : ∀ ℓ : Leaf C.m C.d, leafCell C ℓ z₁ = leafCell C ℓ z₂ := by
    intro ℓ
    exact cellIdx_eq_of_dvd (gridSize_pos C.b _) (Nstar_pos C)
      (gridSize_dvd C.hb C.hpos (le_of_lt (C.leafIdx_lt_treeSpan ℓ))) h
  have hstep : ∀ P : InternalNode C.m C.d, routeStep ω z₁ P = routeStep ω z₂ P := by
    intro P
    have hrv : ∀ j : Fin C.m, routeVal ω (P, j) z₁ = routeVal ω (P, j) z₂ := by
      intro j; unfold routeVal; rw [hedge (P, j)]
    unfold routeStep
    simp_rw [hrv]
  have hpref : ∀ (k : ℕ) (hk : k ≤ C.d), routePrefix ω z₁ k hk = routePrefix ω z₂ k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [routePrefix]
      rw [ih (by omega), hstep]
  have hrl : routeLeaf ω z₁ = routeLeaf ω z₂ := hpref C.d le_rfl
  unfold inB leafVal
  rw [hrl, hleaf_cell]

private noncomputable def cellCenter (C : Cfg) (k : Fin (Nstar C)) : ℝ :=
  (k.1 : ℝ) / (Nstar C : ℝ) + 1 / (2 * (Nstar C : ℝ))

private lemma cellIdx_cellCenter (C : Cfg) (k : Fin (Nstar C)) :
    cellIdx (Nstar C) (Nstar_pos C) (cellCenter C k) = k := by
  have hNpos : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
  have hmul : (Nstar C : ℝ) * cellCenter C k = (k.1 : ℝ) + 1 / 2 := by
    unfold cellCenter
    field_simp [ne_of_gt hNpos]
  have hfl : Int.floor ((Nstar C : ℝ) * cellCenter C k) = (k.1 : ℤ) := by
    rw [hmul]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  ext
  simp only [cellIdx, hfl]
  have hmod : (k.1 : ℤ) % (Nstar C : ℤ) = (k.1 : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.2)
  rw [hmod]
  exact Int.toNat_natCast k.1

private def cellSelected (C : Cfg) (ω : Sample C) (k : Fin (Nstar C)) : Prop :=
  inB ω (cellCenter C k)

private noncomputable def gridLinesOpen (C : Cfg) (δ : ℝ) : Set ℝ :=
  ⋃ k : Fin (2 * Nstar C + 2),
    Ioo ((k.1 : ℝ) / (Nstar C : ℝ) - δ) ((k.1 : ℝ) / (Nstar C : ℝ) + δ)

private noncomputable def B_open (C : Cfg) (ω : Sample C) : Set ℝ :=
  ⋃ k : Fin (2 * Nstar C + 1),
    ⋃ (_ : cellSelected C ω ⟨k.1 % Nstar C, Nat.mod_lt _ (Nstar_pos C)⟩),
      Ioo ((k.1 : ℝ) / (Nstar C : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (Nstar C : ℝ))

private noncomputable def B_open_plus (C : Cfg) (δ : ℝ) (ω : Sample C) : Set ℝ :=
  B_open C ω ∪ gridLinesOpen C δ

private lemma isOpen_B_open_plus (C : Cfg) (δ : ℝ) (ω : Sample C) :
    IsOpen (B_open_plus C δ ω) :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo).union
    (isOpen_iUnion fun _ => isOpen_Ioo)

private lemma inB_imp_mem_B_open_plus (C : Cfg) {δ : ℝ} (hδ : 0 < δ) (ω : Sample C)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hin : inB ω z) :
    z ∈ B_open_plus C δ ω := by
  have hNpos : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
  set mZ : ℤ := Int.floor ((Nstar C : ℝ) * z)
  have hm_nn : 0 ≤ mZ := Int.floor_nonneg.mpr (mul_nonneg hNpos.le hz.1)
  have hm_le : mZ ≤ (2 * Nstar C : ℕ) := by
    have h1 : (Nstar C : ℝ) * z ≤ ((2 * Nstar C : ℕ) : ℝ) := by push_cast; nlinarith [hz.2]
    exact Int.floor_le_iff.mpr (by exact_mod_cast (by linarith : (Nstar C : ℝ) * z < ((2 * Nstar C : ℕ) : ℝ) + 1))
  set m : ℕ := mZ.toNat
  have hm_eq : (m : ℤ) = mZ := Int.toNat_of_nonneg hm_nn
  have hm_lt : m < 2 * Nstar C + 1 := by omega
  have hlo : (m : ℝ) / (Nstar C : ℝ) ≤ z := by
    rw [div_le_iff₀ hNpos]
    have hfl := Int.floor_le ((Nstar C : ℝ) * z)
    have hmr : (m : ℝ) = (mZ : ℝ) := by exact_mod_cast hm_eq
    linarith
  have hhi : z < ((m + 1 : ℕ) : ℝ) / (Nstar C : ℝ) := by
    rw [lt_div_iff₀ hNpos]
    have hfl := Int.lt_floor_add_one ((Nstar C : ℝ) * z)
    have hmr : ((m + 1 : ℕ) : ℝ) = (mZ : ℝ) + 1 := by
      have : ((m + 1 : ℕ) : ℤ) = mZ + 1 := by omega
      exact_mod_cast this
    linarith
  by_cases heq : z = (m : ℝ) / (Nstar C : ℝ)
  · right
    rw [gridLinesOpen, mem_iUnion]
    refine ⟨⟨m, by omega⟩, ?_⟩
    exact ⟨by dsimp only; linarith [heq], by dsimp only; linarith [heq]⟩
  · left
    have hlt : (m : ℝ) / (Nstar C : ℝ) < z := lt_of_le_of_ne hlo (Ne.symm heq)
    let kmod : Fin (Nstar C) := ⟨m % Nstar C, Nat.mod_lt _ (Nstar_pos C)⟩
    have hcell_eq : cellIdx (Nstar C) (Nstar_pos C) z =
        cellIdx (Nstar C) (Nstar_pos C) (cellCenter C kmod) := by
      rw [cellIdx_cellCenter]
      ext
      simp only [cellIdx, kmod]
      change (mZ % (Nstar C : ℤ)).toNat = m % Nstar C
      rw [← hm_eq]
      norm_cast
    have hsel : cellSelected C ω kmod :=
      (inB_iff_of_Nstar_cell_eq C ω hcell_eq).mp hin
    rw [B_open, mem_iUnion]
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    rw [mem_iUnion]
    exact ⟨hsel, hlt, hhi⟩

private lemma volume_gridLinesOpen_le (C : Cfg) (δ : ℝ) :
    volume (gridLinesOpen C δ) ≤ ENNReal.ofReal ((2 * (Nstar C : ℝ) + 2) * (2 * δ)) := by
  have h1 : volume (gridLinesOpen C δ) ≤
      ∑ k : Fin (2 * Nstar C + 2),
        volume (Ioo ((k.1 : ℝ) / (Nstar C : ℝ) - δ) ((k.1 : ℝ) / (Nstar C : ℝ) + δ)) :=
    measure_iUnion_fintype_le volume _
  have hterm : ∀ k : Fin (2 * Nstar C + 2),
      volume (Ioo ((k.1 : ℝ) / (Nstar C : ℝ) - δ) ((k.1 : ℝ) / (Nstar C : ℝ) + δ)) =
      ENNReal.ofReal (2 * δ) := by
    intro k
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)] at h1
  convert h1 using 2
  push_cast
  ring

private lemma volume_B_open_inter_Icc_le (C : Cfg) (ω : Sample C) :
    volume (B_open C ω ∩ Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal
        ((∑ k : Fin (Nstar C), by classical exact if cellSelected C ω k then (1 : ℝ) else 0) /
          (Nstar C : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
  have hsub : B_open C ω ∩ Icc (0 : ℝ) 1 ⊆
      ⋃ k : Fin (Nstar C),
        if cellSelected C ω k then
          Ioo ((k.1 : ℝ) / (Nstar C : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (Nstar C : ℝ))
        else ∅ := by
    intro z ⟨hzB, hzI⟩
    rw [B_open, mem_iUnion] at hzB
    obtain ⟨k, hk⟩ := hzB
    rw [mem_iUnion] at hk
    obtain ⟨hsel, hlo, hhi⟩ := hk
    have hk_lt : k.1 < Nstar C := by
      by_contra hge
      push Not at hge
      have h1 : (1 : ℝ) ≤ (k.1 : ℝ) / (Nstar C : ℝ) := by
        rw [one_le_div hNpos]
        exact_mod_cast hge
      linarith [hzI.2]
    rw [mem_iUnion]
    refine ⟨⟨k.1, hk_lt⟩, ?_⟩
    have hmod : (⟨k.1 % Nstar C, Nat.mod_lt _ (Nstar_pos C)⟩ : Fin (Nstar C)) = ⟨k.1, hk_lt⟩ := by
      ext; exact Nat.mod_eq_of_lt hk_lt
    rw [hmod] at hsel
    rw [if_pos hsel]
    exact ⟨hlo, hhi⟩
  refine le_trans (measure_mono hsub) (le_trans (measure_iUnion_fintype_le volume _) ?_)
  have hterm : ∀ k : Fin (Nstar C),
      volume (if cellSelected C ω k then
        Ioo ((k.1 : ℝ) / (Nstar C : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (Nstar C : ℝ)) else ∅) =
      ENNReal.ofReal ((if cellSelected C ω k then (1 : ℝ) else 0) / (Nstar C : ℝ)) := by
    intro k
    split_ifs with h
    · rw [Real.volume_Ioo]
      congr 1
      push_cast
      field_simp [ne_of_gt hNpos]
      ring
    · simp
  rw [Finset.sum_congr rfl fun k _ => hterm k,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs <;> positivity),
    ← Finset.sum_div]

private def K_bad (C : Cfg) (δ : ℝ) (ω : Sample C) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 1 | ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d,
    x + t * C.b n ∉ B_open_plus C δ ω}

private lemma isCompact_K_bad (C : Cfg) (δ : ℝ) (ω : Sample C) :
    IsCompact (K_bad C δ ω) := by
  let F : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) ∩
      ⋂ n ∈ Finset.range (treeSpan C.m C.g C.r C.d),
        {p : ℝ × ℝ | p.1 + p.2 * C.b n ∉ B_open_plus C δ ω}
  have hclosed : IsClosed (⋂ n ∈ Finset.range (treeSpan C.m C.g C.r C.d),
      {p : ℝ × ℝ | p.1 + p.2 * C.b n ∉ B_open_plus C δ ω}) := by
    refine isClosed_biInter fun n _ => ?_
    have hcont : Continuous (fun p : ℝ × ℝ => p.1 + p.2 * C.b n) := by fun_prop
    exact (isOpen_B_open_plus C δ ω).isClosed_compl.preimage hcont
  have hcompF : IsCompact F := (isCompact_Icc.prod isCompact_Icc).inter_right hclosed
  have hproj : Prod.fst '' F = K_bad C δ ω := by
    ext x
    simp only [Set.mem_image, Prod.exists, F, K_bad, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, t, ⟨⟨ha, ht⟩, hall⟩, rfl⟩
      exact ⟨ha, t, ht, hall⟩
    · rintro ⟨hx, t, ht, hall⟩
      exact ⟨x, t, ⟨⟨hx, ht⟩, hall⟩, rfl⟩
  rw [← hproj]
  exact hcompF.image continuous_fst

private lemma K_bad_subset_Icc (C : Cfg) (δ : ℝ) (ω : Sample C) :
    K_bad C δ ω ⊆ Icc (0 : ℝ) 1 :=
  fun _ hx => hx.1

private lemma K_bad_subset_not_inB (C : Cfg) {δ : ℝ} (hδ : 0 < δ) (ω : Sample C) {x : ℝ}
    (hx : x ∈ K_bad C δ ω) :
    ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d, ¬ inB ω (x + t * C.b n) := by
  obtain ⟨hxI, t, ht, hno⟩ := hx
  refine ⟨t, ht, fun n hn hin => hno n hn ?_⟩
  apply inB_imp_mem_B_open_plus C hδ ω _ hin
  have hbn_le : C.b n ≤ C.b 0 := C.hb.antitone (Nat.zero_le n)
  exact ⟨by nlinarith [hxI.1, ht.1, C.hpos n], by nlinarith [hxI.2, ht.1, ht.2, C.hb0, hbn_le]⟩

private noncomputable def badEdge (C : Cfg) (e : Edge C.m C.d) : Set ℝ :=
  let N := gridSize C.b (vEnd C.m C.d C.g C.r e)
  let ρ := 2 * C.b (vEnd C.m C.d C.g C.r e + C.g + 1)
  ⋃ k : Fin (N + 1), Icc ((k.1 : ℝ) / (N : ℝ) - ρ) ((k.1 : ℝ) / (N : ℝ))

private noncomputable def X_unstab (C : Cfg) : Set ℝ :=
  ⋃ e : Edge C.m C.d, badEdge C e

private lemma measurableSet_X_unstab (C : Cfg) : MeasurableSet (X_unstab C) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc

private lemma isStable_of_not_mem_X_unstab (C : Cfg) {x : ℝ} (hxI : x ∈ Icc (0 : ℝ) 1)
    (hx : x ∉ X_unstab C) : IsStable C x := by
  intro e n hn t ht
  set N := gridSize C.b (vEnd C.m C.d C.g C.r e)
  have hNpos : 0 < N := gridSize_pos C.b _
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  set ρ := 2 * C.b (vEnd C.m C.d C.g C.r e + C.g + 1)
  have hρpos : 0 < ρ := by linarith [C.hpos (vEnd C.m C.d C.g C.r e + C.g + 1)]
  have hx_ne : x ∉ badEdge C e := fun h => hx (mem_iUnion.mpr ⟨e, h⟩)
  have hx_lt1 : x < 1 := by
    apply lt_of_le_of_ne hxI.2
    intro h1
    apply hx_ne
    rw [badEdge, mem_iUnion]
    refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_⟩
    rw [h1, div_self (ne_of_gt hNposR)]
    exact ⟨by linarith, le_rfl⟩
  set mZ : ℤ := Int.floor ((N : ℝ) * x)
  have hm_nn : 0 ≤ mZ := Int.floor_nonneg.mpr (mul_nonneg hNposR.le hxI.1)
  have hm_ltN : mZ < (N : ℤ) := by
    have : (N : ℝ) * x < (N : ℝ) := by nlinarith
    exact Int.floor_lt.mpr (by exact_mod_cast this)
  set k : ℕ := (mZ + 1).toNat
  have hk_eq : (k : ℤ) = mZ + 1 := Int.toNat_of_nonneg (by omega)
  have hk_lt : k < N + 1 := by omega
  have hx_lt_k : x < (k : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hNposR]
    have hfl := Int.lt_floor_add_one ((N : ℝ) * x)
    have hkr : (k : ℝ) = (mZ : ℝ) + 1 := by exact_mod_cast hk_eq
    linarith
  have hx_lt_kρ : x < (k : ℝ) / (N : ℝ) - ρ := by
    by_contra hge
    push Not at hge
    apply hx_ne
    rw [badEdge, mem_iUnion]
    exact ⟨⟨k, hk_lt⟩, hge, le_of_lt hx_lt_k⟩
  have hfl_eq : Int.floor ((N : ℝ) * (x + t * C.b n)) = mZ := by
    apply Int.floor_eq_iff.mpr
    constructor
    · have hfl := Int.floor_le ((N : ℝ) * x)
      have htb : 0 ≤ t * C.b n := mul_nonneg (by linarith [ht.1]) (C.hpos n).le
      nlinarith
    · have hbn : C.b n ≤ C.b (vEnd C.m C.d C.g C.r e + C.g + 1) := C.hb.antitone hn
      have htb : t * C.b n ≤ ρ := by nlinarith [ht.2, C.hpos n]
      have hsum : x + t * C.b n < (k : ℝ) / (N : ℝ) := by linarith
      have hmul : (N : ℝ) * (x + t * C.b n) < (k : ℝ) := by
        have := (lt_div_iff₀ hNposR).mp hsum
        linarith
      have hkr : (k : ℝ) = (mZ : ℝ) + 1 := by exact_mod_cast hk_eq
      linarith
  unfold edgeCell
  exact cellIdx_eq_of_floor_eq hNpos hfl_eq

private lemma b_ratio_upper_pow (C : Cfg) :
    ∀ u k : ℕ, C.b (u + k) ≤ (1 / 2 : ℝ) ^ k * C.b u := by
  intro u k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have h1 := C.hup (u + k)
    have h2 : (1 / 2 : ℝ) * C.b (u + k) ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * C.b u) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    exact le_trans (by simpa [Nat.add_assoc] using h1) h2

private lemma volume_X_unstab_le (C : Cfg) :
    volume (X_unstab C) ≤
      ENNReal.ofReal ((Fintype.card (Edge C.m C.d) : ℝ) * 4 * (1 / 2 : ℝ) ^ C.g) := by
  have hedge : ∀ e : Edge C.m C.d,
      volume (badEdge C e) ≤ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ C.g) := by
    intro e
    set N := gridSize C.b (vEnd C.m C.d C.g C.r e)
    set ρ := 2 * C.b (vEnd C.m C.d C.g C.r e + C.g + 1)
    have hN1 : 1 ≤ N := gridSize_pos C.b _
    have h1 : volume (badEdge C e) ≤
        ∑ k : Fin (N + 1), volume (Icc ((k.1 : ℝ) / (N : ℝ) - ρ) ((k.1 : ℝ) / (N : ℝ))) :=
      measure_iUnion_fintype_le volume _
    have hterm : ∀ k : Fin (N + 1),
        volume (Icc ((k.1 : ℝ) / (N : ℝ) - ρ) ((k.1 : ℝ) / (N : ℝ))) = ENNReal.ofReal ρ := by
      intro k
      rw [Real.volume_Icc]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)] at h1
    refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
    have hN_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      push_cast; linarith
    have hgs := gridSize_lt_two_div C.hb C.hpos C.hb0 (vEnd C.m C.d C.g C.r e)
    have hbu := b_ratio_upper_pow C (vEnd C.m C.d C.g C.r e) (C.g + 1)
    have hρ_le : ρ ≤ (1 / 2 : ℝ) ^ C.g * C.b (vEnd C.m C.d C.g C.r e) := by
      have hpow : (1 / 2 : ℝ) ^ (C.g + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ C.g := by
        rw [pow_succ']
      have hadd : vEnd C.m C.d C.g C.r e + (C.g + 1) = vEnd C.m C.d C.g C.r e + C.g + 1 := by omega
      rw [hadd, hpow] at hbu
      unfold ρ
      linarith
    have hρ_nn : 0 ≤ ρ := by linarith [C.hpos (vEnd C.m C.d C.g C.r e + C.g + 1)]
    have hN_nn : 0 ≤ (N : ℝ) := by positivity
    have hbv_pos : 0 < C.b (vEnd C.m C.d C.g C.r e) := C.hpos _
    calc ((N + 1 : ℕ) : ℝ) * ρ
        ≤ (2 * (N : ℝ)) * ρ := mul_le_mul_of_nonneg_right hN_le hρ_nn
      _ ≤ (2 * (2 / C.b (vEnd C.m C.d C.g C.r e))) *
          ((1 / 2 : ℝ) ^ C.g * C.b (vEnd C.m C.d C.g C.r e)) := by
          apply mul_le_mul (by linarith) hρ_le hρ_nn (by positivity)
      _ = 4 * (1 / 2 : ℝ) ^ C.g := by
          field_simp [ne_of_gt hbv_pos]
          ring
  refine le_trans (measure_iUnion_fintype_le volume _) ?_
  refine le_trans (Finset.sum_le_sum fun e _ => hedge e) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

private lemma exists_good_sample (C : Cfg) {ε : ℝ} (hε : 0 < ε)
    (hq_bound : 1 / (C.q : ℝ) ≤ ε / 4)
    (hd_bound : (1 - (1 / 2 : ℝ) ^ C.m) ^ C.d ≤ ε / 16)
    (hg_bound : (Fintype.card (Edge C.m C.d) : ℝ) * 4 * (1 / 2 : ℝ) ^ C.g ≤ ε / 16)
    (hr_bound : ∀ h, 1 ≤ h → h ≤ C.d →
      (1 + 3 * (C.m : ℝ) * (C.r h : ℝ) * (C.α⁻¹) ^ (2 * C.r h)) *
        (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r h) ≤ ε / 16) :
    let δ := ε / (64 * (2 * (Nstar C : ℝ) + 2))
    ∃ ω : Sample C,
      (volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal ≤
        7 * ε / 16 := by
  classical
  intro δ
  have hδ_pos : 0 < δ := by
    have hN : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
    positivity
  have hcardΩ_pos : (0 : ℝ) < (Fintype.card (Sample C) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Sample C)
  have hNstar_posR : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
  have hsumB : (∑ ω : Sample C, (volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal) ≤
      (Fintype.card (Sample C) : ℝ) * (ε / 4) := by
    have h1 : ∀ ω : Sample C,
        (volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal ≤
        (∑ k : Fin (Nstar C), if cellSelected C ω k then (1 : ℝ) else 0) / (Nstar C : ℝ) := by
      intro ω
      have hle := volume_B_open_inter_Icc_le C ω
      have hnn : 0 ≤ (∑ k : Fin (Nstar C), if cellSelected C ω k then (1 : ℝ) else 0) / (Nstar C : ℝ) := by
        apply div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hNstar_posR.le
      have hfin : volume (B_open C ω ∩ Icc (0 : ℝ) 1) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
      rw [← ENNReal.toReal_ofReal hnn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    refine le_trans (Finset.sum_le_sum fun ω _ => h1 ω) ?_
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ k : Fin (Nstar C),
        (∑ ω : Sample C, if cellSelected C ω k then (1 : ℝ) else 0) =
        (Fintype.card (Sample C) : ℝ) * (1 / (C.q : ℝ)) := by
      intro k
      have hite : (∑ ω : Sample C, if cellSelected C ω k then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun ω : Sample C => cellSelected C ω k)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      rw [hite]
      have hp := finProb_inB C (cellCenter C k)
      unfold finProb at hp
      rw [finCard_eq_card_filter] at hp
      have heq_f : Finset.univ.filter (fun ω : Sample C => cellSelected C ω k) =
          Finset.univ.filter (· ∈ {ω : Sample C | inB ω (cellCenter C k)}) := by
        ext ω; rfl
      rw [heq_f, ← hp, mul_div_cancel₀ _ (ne_of_gt hcardΩ_pos)]
    rw [Finset.sum_congr rfl fun k _ => hinner k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hNstar_posR)]
    exact mul_le_mul_of_nonneg_left hq_bound hcardΩ_pos.le
  have hsumK : (∑ ω : Sample C, (volume (K_bad C δ ω)).toReal) ≤
      (Fintype.card (Sample C) : ℝ) * (3 * ε / 16) := by
    let μI : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    have hμI_univ : μI Set.univ = 1 := by
      simp [μI, Real.volume_Icc]
    have hK_eq_int : ∀ ω : Sample C,
        (volume (K_bad C δ ω)).toReal =
        ∫ x, (K_bad C δ ω).indicator (1 : ℝ → ℝ) x ∂μI := by
      intro ω
      have hmeas : MeasurableSet (K_bad C δ ω) := (isCompact_K_bad C δ ω).measurableSet
      rw [integral_indicator_one hmeas]
      have hres : μI (K_bad C δ ω) = volume (K_bad C δ ω) := by
        rw [Measure.restrict_apply hmeas, Set.inter_eq_left.mpr (K_bad_subset_Icc C δ ω)]
      rw [Measure.real, hres]
    have hint_K : ∀ ω : Sample C,
        Integrable (fun x => (K_bad C δ ω).indicator (1 : ℝ → ℝ) x) μI := by
      intro ω
      have hmeas : MeasurableSet (K_bad C δ ω) := (isCompact_K_bad C δ ω).measurableSet
      exact (integrable_const (1 : ℝ)).indicator hmeas
    rw [Finset.sum_congr rfl fun ω _ => hK_eq_int ω,
      ← integral_finsetSum Finset.univ (fun ω _ => hint_K ω)]
    let gdom : ℝ → ℝ := fun x =>
      (Fintype.card (Sample C) : ℝ) * (ε / 8) +
      (Fintype.card (Sample C) : ℝ) * (X_unstab C).indicator (1 : ℝ → ℝ) x
    have hint_g : Integrable gdom μI := by
      have h1 : Integrable (fun _ : ℝ => (Fintype.card (Sample C) : ℝ) * (ε / 8)) μI :=
        integrable_const _
      have h2 : Integrable (fun x => (X_unstab C).indicator (1 : ℝ → ℝ) x) μI :=
        (integrable_const (1 : ℝ)).indicator (measurableSet_X_unstab C)
      exact h1.add (h2.const_mul _)
    have hpw : ∀ᵐ x ∂μI,
        (∑ ω : Sample C, (K_bad C δ ω).indicator (1 : ℝ → ℝ) x) ≤ gdom x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hxI
      have hsum_eq : (∑ ω : Sample C, (K_bad C δ ω).indicator (1 : ℝ → ℝ) x) =
          (Fintype.card (Sample C) : ℝ) * finProb {ω : Sample C | x ∈ K_bad C δ ω} := by
        have h1 : ∀ ω : Sample C,
            (K_bad C δ ω).indicator (1 : ℝ → ℝ) x =
            if x ∈ K_bad C δ ω then (1 : ℝ) else 0 := by
          intro ω; simp [Set.indicator]
        rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        unfold finProb
        rw [finCard_eq_card_filter, mul_div_cancel₀ _ (ne_of_gt hcardΩ_pos)]
        congr 2
      rw [hsum_eq]
      dsimp only [gdom]
      by_cases hxU : x ∈ X_unstab C
      · rw [Set.indicator_of_mem hxU, Pi.one_apply, mul_one]
        have hle1 := finProb_le_one {ω : Sample C | x ∈ K_bad C δ ω}
        nlinarith [hcardΩ_pos, hε]
      · rw [Set.indicator_of_notMem hxU, mul_zero, add_zero]
        have hstab : IsStable C x := isStable_of_not_mem_X_unstab C hxI hxU
        have hsub_ev : {ω : Sample C | x ∈ K_bad C δ ω} ⊆
            {ω : Sample C | ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d,
              ¬ inB ω (x + t * C.b n)} := fun ω hω => K_bad_subset_not_inB C hδ_pos ω hω
        have hpb := le_trans (finProb_mono hsub_ev)
          (finProb_bad_at_stable_center C hstab hd_bound hr_bound)
        have hpb2 : finProb {ω : Sample C | x ∈ K_bad C δ ω} ≤ ε / 8 := by linarith
        exact mul_le_mul_of_nonneg_left hpb2 hcardΩ_pos.le
    refine le_trans (integral_mono_ae (integrable_finsetSum Finset.univ fun ω _ => hint_K ω)
      hint_g hpw) ?_
    have hint1 : Integrable (fun _ : ℝ => (Fintype.card (Sample C) : ℝ) * (ε / 8)) μI :=
      integrable_const _
    have hint2 : Integrable (fun x => (Fintype.card (Sample C) : ℝ) *
        (X_unstab C).indicator (1 : ℝ → ℝ) x) μI :=
      ((integrable_const (1 : ℝ)).indicator (measurableSet_X_unstab C)).const_mul _
    rw [integral_add hint1 hint2, integral_const, integral_const_mul,
      integral_indicator_one (measurableSet_X_unstab C), smul_eq_mul]
    have hμ_univ_real : μI.real Set.univ = 1 := by
      simp [Measure.real, hμI_univ]
    have hμ_unstab : μI.real (X_unstab C) ≤ ε / 16 := by
      have h1 : μI (X_unstab C) ≤ volume (X_unstab C) := Measure.restrict_le_self _
      have h2 := le_trans h1 (le_trans (volume_X_unstab_le C) (ENNReal.ofReal_le_ofReal hg_bound))
      rw [Measure.real, ← ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 16)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [hμ_univ_real, one_mul]
    nlinarith [hcardΩ_pos]
  have htot : (∑ ω : Sample C,
      ((volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal)) ≤
      (Fintype.card (Sample C) : ℝ) * (7 * ε / 16) := by
    rw [Finset.sum_add_distrib]
    linarith
  by_contra hno
  push Not at hno
  have hgt : (Fintype.card (Sample C) : ℝ) * (7 * ε / 16) <
      ∑ ω : Sample C,
        ((volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal) := by
    calc (Fintype.card (Sample C) : ℝ) * (7 * ε / 16)
        = ∑ _ω : Sample C, (7 * ε / 16) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ ω : Sample C,
            ((volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ => hno ω)
  linarith

/- Parameter construction and single-scale hitting set theorem -/

private def mkRS (m g r₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (r₀, 0)
  | h + 1 =>
    let s := (mkRS m g r₀ h).2
    let rh := max r₀ (g + s)
    (rh, m * (rh + g + s + g) + s)

private lemma treeSpan_mkRS (m g r₀ : ℕ) :
    ∀ h : ℕ, treeSpan m g (fun k => (mkRS m g r₀ k).1) h = (mkRS m g r₀ h).2 := by
  intro h
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [treeSpan, mkRS]
    rw [ih]

private lemma sq_le_two_pow : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk4 : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3
      norm_num
    · have hih := ih (by omega)
      have h2k : 2 * k + 1 ≤ k * k := by nlinarith
      have hmul : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
      rw [pow_succ']
      omega

private lemma exists_cfg {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hb0 : 2 * b 0 < 1 / 2) (hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n)
    {α : ℝ} (hα_pos : 0 < α) (hlow : ∀ n, α * b n ≤ b (n + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Cfg, C.b = b ∧
      1 / (C.q : ℝ) ≤ ε / 4 ∧
      (1 - (1 / 2 : ℝ) ^ C.m) ^ C.d ≤ ε / 16 ∧
      (Fintype.card (Edge C.m C.d) : ℝ) * 4 * (1 / 2 : ℝ) ^ C.g ≤ ε / 16 ∧
      (∀ h, 1 ≤ h → h ≤ C.d →
        (1 + 3 * (C.m : ℝ) * (C.r h : ℝ) * (C.α⁻¹) ^ (2 * C.r h)) *
          (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r h) ≤ ε / 16) := by
  set q : ℕ := max 1 (Nat.ceil (4 / ε))
  have hq : 1 ≤ q := le_max_left _ _
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_bound : 1 / (q : ℝ) ≤ ε / 4 := by
    have hceil : 4 / ε ≤ (q : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ hq_pos]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  have hα_le_half : α ≤ 1 / 2 := by
    have h1 := hlow 0
    have h2 := hup 0
    nlinarith [hpos 0]
  have hp_pos : 0 < 1 / (2 * (q : ℝ)) := by positivity
  have hp_lt1 : 1 / (2 * (q : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlim_m : Tendsto (fun m : ℕ => (1 - 1 / (2 * (q : ℝ))) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp
    (hlim_m.eventually (Iio_mem_nhds (by positivity : 0 < α ^ 2 / 2)))
  set m : ℕ := max 1 m0
  have hm : 1 ≤ m := le_max_left _ _
  have hm_bound : (1 - 1 / (2 * (q : ℝ))) ^ m ≤ α ^ 2 / 2 :=
    le_of_lt (hm0 m (le_max_right _ _))
  have h2m_pos : 0 < (1 / 2 : ℝ) ^ m := by positivity
  have h2m_lt1 : (1 / 2 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hlim_d : Tendsto (fun d : ℕ => (1 - (1 / 2 : ℝ) ^ m) ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨d0, hd0⟩ := eventually_atTop.mp
    (hlim_d.eventually (Iio_mem_nhds (by linarith : 0 < ε / 16)))
  set d : ℕ := max 1 d0
  have hd : 1 ≤ d := le_max_left _ _
  have hd_bound : (1 - (1 / 2 : ℝ) ^ m) ^ d ≤ ε / 16 :=
    le_of_lt (hd0 d (le_max_right _ _))
  have hlim_g : Tendsto (fun g : ℕ => ((Fintype.card (Edge m d) : ℝ) * 4) * (1 / 2 : ℝ) ^ g)
      atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa using h1.const_mul ((Fintype.card (Edge m d) : ℝ) * 4)
  obtain ⟨g, hg⟩ := (hlim_g.eventually (Iio_mem_nhds (by linarith : 0 < ε / 16))).exists
  have hg_bound : (Fintype.card (Edge m d) : ℝ) * 4 * (1 / 2 : ℝ) ^ g ≤ ε / 16 := le_of_lt hg
  set r₀ : ℕ := max 4 (Nat.ceil (16 * (1 + 3 * (m : ℝ)) / ε))
  have hr0_ge4 : 4 ≤ r₀ := le_max_left _ _
  have hr0_ge : 16 * (1 + 3 * (m : ℝ)) / ε ≤ (r₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  let r : ℕ → ℕ := fun h => (mkRS m g r₀ h).1
  have hr_spec : ∀ h, 1 ≤ h → 1 ≤ r h ∧ g + treeSpan m g r (h - 1) ≤ r h := by
    intro h hh
    obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    have hts := treeSpan_mkRS m g r₀ h'
    dsimp only [r, mkRS] at hts ⊢
    rw [Nat.succ_sub_one, hts]
    exact ⟨le_trans (by omega : 1 ≤ r₀) (le_max_left _ _), le_max_right _ _⟩
  have hr_ge_r0 : ∀ h, 1 ≤ h → r₀ ≤ r h := by
    intro h hh
    obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    exact le_max_left _ _
  let C : Cfg :=
    { b := b, hb := hb, hpos := hpos, hb0 := hb0, hup := hup,
      α := α, hα_pos := hα_pos, hlow := hlow,
      m := m, hm := hm, d := d, hd := hd, g := g, q := q, hq := hq, r := r, hr := hr_spec }
  refine ⟨C, rfl, hq_bound, hd_bound, hg_bound, fun h hh _ => ?_⟩
  set k := C.r h
  have hk_ge_r0 : r₀ ≤ k := hr_ge_r0 h hh
  have hk4 : 4 ≤ k := le_trans hr0_ge4 hk_ge_r0
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsq : (k : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast sq_le_two_pow k hk4
  have hk_pow : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 / (k : ℝ) := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) hk_pos]
    linarith
  have h1_pow : (1 / 2 : ℝ) ^ k ≤ 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have : (1 / 2 : ℝ) ^ k ≤ (k : ℝ) * (1 / 2 : ℝ) ^ k := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
    exact le_trans this hk_pow
  have hbase : (1 - 1 / (2 * (q : ℝ))) ^ (m * k) ≤ (α ^ 2 / 2) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) m) hm_bound k
  have hα2_le : α ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have hα2_pow : (α ^ 2 / 2) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hα2_le k
  have hcancel : (α⁻¹) ^ (2 * k) * (α ^ 2 / 2) ^ k = (1 / 2 : ℝ) ^ k := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp [ne_of_gt hα_pos]
  have hleft_nn : 0 ≤ 1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k) := by positivity
  have hstep1 : (1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k)) *
      (1 - 1 / (2 * (q : ℝ))) ^ (m * k) ≤
      (1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k)) * (α ^ 2 / 2) ^ k :=
    mul_le_mul_of_nonneg_left hbase hleft_nn
  have hstep2 : (1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k)) * (α ^ 2 / 2) ^ k =
      (α ^ 2 / 2) ^ k + 3 * (m : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    calc (1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k)) * (α ^ 2 / 2) ^ k
        = (α ^ 2 / 2) ^ k + 3 * (m : ℝ) * (k : ℝ) * ((α⁻¹) ^ (2 * k) * (α ^ 2 / 2) ^ k) := by ring
      _ = (α ^ 2 / 2) ^ k + 3 * (m : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by rw [hcancel]; ring
  have hstep3 : (α ^ 2 / 2) ^ k + 3 * (m : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) ≤
      (1 + 3 * (m : ℝ)) / (k : ℝ) := by
    have h1 : (α ^ 2 / 2) ^ k ≤ 1 / (k : ℝ) := le_trans hα2_pow h1_pow
    have h2 : 3 * (m : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) ≤ 3 * (m : ℝ) * (1 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hk_pow (by positivity)
    have h3 : 1 / (k : ℝ) + 3 * (m : ℝ) * (1 / (k : ℝ)) = (1 + 3 * (m : ℝ)) / (k : ℝ) := by ring
    linarith
  have hstep4 : (1 + 3 * (m : ℝ)) / (k : ℝ) ≤ ε / 16 := by
    have hk_ge : 16 * (1 + 3 * (m : ℝ)) / ε ≤ (k : ℝ) :=
      le_trans hr0_ge (Nat.cast_le.mpr hk_ge_r0)
    rw [div_le_iff₀ hk_pos]
    have h1 := (div_le_iff₀ hε).mp hk_ge
    linarith
  exact le_trans hstep1 (by rw [hstep2]; exact le_trans hstep3 hstep4)

private lemma exists_open_hitting_scale {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hlim : Tendsto b atTop (𝓝 0))
    {α : ℝ} (hα_pos : 0 < α) (hlow : ∀ n, α * b n ≤ b (n + 1))
    (hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n)
    {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε) :
    ∃ U : Set ℝ, IsOpen U ∧ volume (U ∩ Icc (0 : ℝ) 1) < ENNReal.ofReal ε ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₀ (2 * s₀), ∃ n : ℕ, x + s * b n ∈ U := by
  have hev : ∀ᶠ n in atTop, b n < 1 / (4 * s₀) :=
    hlim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨k0, hk0⟩ := hev.exists
  let b' : ℕ → ℝ := fun n => s₀ * b (n + k0)
  have hb' : StrictAnti b' := fun i j hij =>
    mul_lt_mul_of_pos_left (hb (by omega)) hs₀
  have hb'_pos : ∀ n, 0 < b' n := fun n => mul_pos hs₀ (hpos (n + k0))
  have hb'_lim : Tendsto b' atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => b (n + k0)) atTop (𝓝 0) :=
      hlim.comp (tendsto_add_atTop_nat k0)
    simpa [b'] using h1.const_mul s₀
  have hb'0 : 2 * b' 0 < 1 / 2 := by
    dsimp only [b']
    rw [zero_add]
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * s₀)).mp hk0
    linarith
  have hb'_up : ∀ n, b' (n + 1) ≤ (1 / 2) * b' n := by
    intro n
    dsimp only [b']
    have h1 := hup (n + k0)
    have heq : n + 1 + k0 = n + k0 + 1 := by omega
    rw [heq]
    nlinarith
  have hb'_low : ∀ n, α * b' n ≤ b' (n + 1) := by
    intro n
    dsimp only [b']
    have h1 := hlow (n + k0)
    have heq : n + 1 + k0 = n + k0 + 1 := by omega
    rw [heq]
    nlinarith
  obtain ⟨C, hCb, hq_b, hd_b, hg_b, hr_b⟩ :=
    exists_cfg hb' hb'_pos hb'0 hb'_up hα_pos hb'_low hε
  set δ := ε / (64 * (2 * (Nstar C : ℝ) + 2))
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
    positivity
  obtain ⟨ω, hω⟩ := exists_good_sample C hε hq_b hd_b hg_b hr_b
  have hK_fin : volume (K_bad C δ ω) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (K_bad_subset_Icc C δ ω)) (by simp [Real.volume_Icc]))
  obtain ⟨V, hKV, hVopen, hVlt⟩ :=
    (K_bad C δ ω).exists_isOpen_lt_add (μ := volume) hK_fin (ε := ENNReal.ofReal (ε / 16))
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
  refine ⟨B_open_plus C δ ω ∪ V, (isOpen_B_open_plus C δ ω).union hVopen, ?_, ?_⟩
  · have hsubU : (B_open_plus C δ ω ∪ V) ∩ Icc (0 : ℝ) 1 ⊆
        (B_open C ω ∩ Icc (0 : ℝ) 1) ∪ gridLinesOpen C δ ∪ V := by
      intro y ⟨hy, hyI⟩
      rcases hy with (hB | hG) | hV
      · exact Or.inl (Or.inl ⟨hB, hyI⟩)
      · exact Or.inl (Or.inr hG)
      · exact Or.inr hV
    have hgrid : volume (gridLinesOpen C δ) ≤ ENNReal.ofReal (ε / 16) := by
      refine le_trans (volume_gridLinesOpen_le C δ) (ENNReal.ofReal_le_ofReal ?_)
      have hpos_d : (0 : ℝ) < 2 * (Nstar C : ℝ) + 2 := by
        have : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
        positivity
      unfold δ
      field_simp [ne_of_gt hpos_d]
      linarith
    have hB_fin : volume (B_open C ω ∩ Icc (0 : ℝ) 1) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp [Real.volume_Icc]))
    have hBK_eq : volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (K_bad C δ ω) =
        ENNReal.ofReal ((volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hB_fin, ENNReal.ofReal_toReal hK_fin]
    have hmeas_lt : volume ((B_open_plus C δ ω ∪ V) ∩ Icc (0 : ℝ) 1) <
        ENNReal.ofReal (9 * ε / 16) := by
      calc volume ((B_open_plus C δ ω ∪ V) ∩ Icc (0 : ℝ) 1)
          ≤ volume ((B_open C ω ∩ Icc (0 : ℝ) 1) ∪ gridLinesOpen C δ ∪ V) := measure_mono hsubU
        _ ≤ volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (gridLinesOpen C δ) + volume V :=
            le_trans (measure_union_le _ _) (add_le_add_left (measure_union_le _ _) _)
        _ < volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (gridLinesOpen C δ) +
              (volume (K_bad C δ ω) + ENNReal.ofReal (ε / 16)) := by
            have hfin1 : volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (gridLinesOpen C δ) ≠ ⊤ :=
              ENNReal.add_ne_top.mpr ⟨hB_fin, ne_of_lt (lt_of_le_of_lt hgrid ENNReal.ofReal_lt_top)⟩
            exact ENNReal.add_lt_add_left hfin1 hVlt
        _ = (volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (K_bad C δ ω)) +
              (volume (gridLinesOpen C δ) + ENNReal.ofReal (ε / 16)) := by ac_rfl
        _ ≤ ENNReal.ofReal (7 * ε / 16) + (ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16)) := by
            rw [hBK_eq]
            exact add_le_add (ENNReal.ofReal_le_ofReal hω) (add_le_add_left hgrid _)
        _ = ENNReal.ofReal (9 * ε / 16) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1
            ring
    exact lt_trans hmeas_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))
  · intro x hxI s hs
    by_cases hxK : x ∈ K_bad C δ ω
    · have hxV : x ∈ V := hKV hxK
      have hlim_s : Tendsto (fun n => x + s * b n) atTop (𝓝 x) := by
        have h1 : Tendsto (fun n => s * b n) atTop (𝓝 (s * 0)) := hlim.const_mul s
        simpa using h1.const_add x
      obtain ⟨n, hn⟩ := (hlim_s.eventually (hVopen.mem_nhds hxV)).exists
      exact ⟨n, Or.inr hn⟩
    · set t := s / s₀
      have ht : t ∈ Icc (1 : ℝ) 2 := by
        constructor
        · rw [le_div_iff₀ hs₀]; linarith [hs.1]
        · rw [div_le_iff₀ hs₀]; linarith [hs.2]
      have hex : ∃ n < treeSpan C.m C.g C.r C.d, x + t * C.b n ∈ B_open_plus C δ ω := by
        by_contra hno
        push Not at hno
        exact hxK ⟨hxI, t, ht, hno⟩
      obtain ⟨n, _, hn⟩ := hex
      refine ⟨n + k0, Or.inl ?_⟩
      have heq : x + s * b (n + k0) = x + t * C.b n := by
        rw [hCb]
        dsimp only [b', t]
        field_simp [ne_of_gt hs₀]
      rw [heq]
      exact hn

/- ### Section 6: Combining all dyadic scale windows and proving `H1` -/

private lemma tsum_half_shift4 :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 4)) = 1 / 8 := by
  have h1 : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 4)) = fun j : ℕ => (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := by
    funext j
    rw [pow_add]
    ring
  rw [h1, tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma summable_half_shift4 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 4)) := by
  have h1 : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 4)) = fun j : ℕ => (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := by
    funext j
    rw [pow_add]
    ring
  rw [h1]
  exact summable_geometric_two.mul_left (1 / 16 : ℝ)

private lemma volume_one_sub_image (S : Set ℝ) :
    volume ((fun y : ℝ => 1 - y) '' S) = volume S := by
  have himg : (fun y : ℝ => 1 - y) '' S = (fun y : ℝ => 1 - y) ⁻¹' S := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨1 - y, hy, by ring⟩
  rw [himg]
  have heq : (fun y : ℝ => 1 - y) = (fun y : ℝ => (-1 : ℝ) * y + 1) := by
    funext y; ring
  rw [heq]
  have h1 : (fun y : ℝ => (-1 : ℝ) * y + 1) ⁻¹' S =
      (fun y : ℝ => (-1 : ℝ) * y) ⁻¹' ((fun y : ℝ => y + 1) ⁻¹' S) := rfl
  rw [h1, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  simp [measure_preimage_add_right]

private lemma erdos120For_two_sided {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hlim : Tendsto b atTop (𝓝 0))
    {α : ℝ} (hα_pos : 0 < α) (hlow : ∀ n, α * b n ≤ b (n + 1))
    (hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n) :
    Erdos120For (Set.range b) := by
  have hex : ∀ j : ℕ, ∃ U : Set ℝ, IsOpen U ∧
      volume (U ∩ Icc (0 : ℝ) 1) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 4)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        ∀ s ∈ Icc ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1)) (2 * ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1))),
          ∃ n : ℕ, x + s * b n ∈ U := by
    intro j
    exact exists_open_hitting_scale hb hpos hlim hα_pos hlow hup
      (by have := hpos 0; positivity) (by positivity)
  choose U hUopen hUvol hUhit using hex
  let Uall : Set ℝ := ⋃ j : ℕ, U j
  let Usym : Set ℝ := (fun y : ℝ => 1 - y) '' Uall
  let W : Set ℝ := Uall ∪ Usym
  let E : Set ℝ := Icc (0 : ℝ) 1 \ W
  have hUall_open : IsOpen Uall := isOpen_iUnion hUopen
  have hUsym_open : IsOpen Usym := by
    have himg : Usym = (fun y : ℝ => 1 - y) ⁻¹' Uall := by
      ext y
      simp only [Usym, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨1 - y, hy, by ring⟩
    rw [himg]
    exact hUall_open.preimage (by fun_prop)
  have hW_meas : MeasurableSet W := (hUall_open.union hUsym_open).measurableSet
  refine ⟨E, measurableSet_Icc.diff hW_meas, ?_, ?_⟩
  · have hUall_vol : volume (Uall ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / 8) := by
      have heq : Uall ∩ Icc (0 : ℝ) 1 = ⋃ j : ℕ, (U j ∩ Icc (0 : ℝ) 1) := by
        ext y; simp [Uall]
      rw [heq]
      calc volume (⋃ j : ℕ, (U j ∩ Icc (0 : ℝ) 1))
          ≤ ∑' j : ℕ, volume (U j ∩ Icc (0 : ℝ) 1) := measure_iUnion_le _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 4)) :=
            ENNReal.tsum_le_tsum fun j => le_of_lt (hUvol j)
        _ = ENNReal.ofReal (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 4)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_half_shift4).symm
        _ = ENNReal.ofReal (1 / 8) := by rw [tsum_half_shift4]
    have hUsym_vol : volume (Usym ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / 8) := by
      have heq : Usym ∩ Icc (0 : ℝ) 1 = (fun y : ℝ => 1 - y) '' (Uall ∩ Icc (0 : ℝ) 1) := by
        ext y
        simp only [Usym, Set.mem_inter_iff, Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, h0, h1⟩
          exact ⟨x, ⟨hx, by linarith, by linarith⟩, rfl⟩
        · rintro ⟨x, ⟨hx, h0, h1⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by linarith, by linarith⟩
      rw [heq, volume_one_sub_image]
      exact hUall_vol
    have hW_vol : volume (W ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / 4) := by
      have heq : W ∩ Icc (0 : ℝ) 1 = (Uall ∩ Icc (0 : ℝ) 1) ∪ (Usym ∩ Icc (0 : ℝ) 1) :=
        Set.union_inter_distrib_right Uall Usym (Icc (0 : ℝ) 1)
      rw [heq]
      calc volume ((Uall ∩ Icc (0 : ℝ) 1) ∪ (Usym ∩ Icc (0 : ℝ) 1))
          ≤ volume (Uall ∩ Icc (0 : ℝ) 1) + volume (Usym ∩ Icc (0 : ℝ) 1) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := add_le_add hUall_vol hUsym_vol
        _ = ENNReal.ofReal (1 / 4) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hcov : Icc (0 : ℝ) 1 ⊆ E ∪ (W ∩ Icc (0 : ℝ) 1) := by
      intro y hy
      by_cases hyW : y ∈ W
      · exact Or.inr ⟨hyW, hy⟩
      · exact Or.inl ⟨hy, hyW⟩
    have hone : (1 : ENNReal) ≤ volume E + ENNReal.ofReal (1 / 4) := by
      calc (1 : ENNReal)
          = volume (Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ ≤ volume (E ∪ (W ∩ Icc (0 : ℝ) 1)) := measure_mono hcov
        _ ≤ volume E + volume (W ∩ Icc (0 : ℝ) 1) := measure_union_le _ _
        _ ≤ volume E + ENNReal.ofReal (1 / 4) := add_le_add_right hW_vol _
    by_contra hE0
    have hEeq : volume E = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hE0)
    rw [hEeq, zero_add] at hone
    have hlt : ENNReal.ofReal (1 / 4) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    rw [ENNReal.ofReal_one] at hlt
    exact not_le_of_gt hlt hone
  · have hno_pos : ∀ {s d : ℝ}, 0 < s → (∀ n : ℕ, s * b n + d ∈ E) → False := by
      intro s d hs hmem
      have hlim_seq : Tendsto (fun n => s * b n + d) atTop (𝓝 d) := by
        have h1 : Tendsto (fun n => s * b n) atTop (𝓝 (s * 0)) := hlim.const_mul s
        simpa using h1.add_const d
      have hd0 : 0 ≤ d := ge_of_tendsto hlim_seq (Eventually.of_forall fun n => (hmem n).1.1)
      have hd1 : d ≤ 1 := le_of_tendsto hlim_seq (Eventually.of_forall fun n => (hmem n).1.2)
      have hsb0_le : s * b 0 ≤ 1 := by linarith [(hmem 0).1.2]
      have hsb0_pos : 0 < s * b 0 := mul_pos hs (hpos 0)
      have hex_j : ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) ≤ s * b 0 := by
        have h1 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        obtain ⟨j, hj⟩ := (h1.eventually (Iio_mem_nhds hsb0_pos)).exists
        exact ⟨j, le_of_lt hj⟩
      classical
      set j := Nat.find hex_j
      have hj_lo : (1 / 2 : ℝ) ^ (j + 1) ≤ s * b 0 := Nat.find_spec hex_j
      have hj_hi : s * b 0 ≤ 2 * (1 / 2 : ℝ) ^ (j + 1) := by
        cases hj_eq : j with
        | zero => norm_num; exact hsb0_le
        | succ k =>
          have hnot : ¬ (1 / 2 : ℝ) ^ (k + 1) ≤ s * b 0 :=
            Nat.find_min hex_j (show k < j by rw [hj_eq]; exact Nat.lt_succ_self k)
          have hlt : s * b 0 < (1 / 2 : ℝ) ^ (k + 1) := not_le.mp hnot
          have heq : 2 * (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
          linarith
      have hs_mem : s ∈ Icc ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1))
          (2 * ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1))) := by
        constructor
        · rw [one_div_mul_eq_div, div_le_iff₀ (hpos 0)]; linarith
        · have heq : 2 * ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1)) =
              (2 * (1 / 2 : ℝ) ^ (j + 1)) / b 0 := by ring
          rw [heq, le_div_iff₀ (hpos 0)]; linarith
      obtain ⟨n, hn⟩ := hUhit j d ⟨hd0, hd1⟩ s hs_mem
      have hW : s * b n + d ∈ W := by
        left
        rw [add_comm]
        exact mem_iUnion.mpr ⟨j, hn⟩
      exact (hmem n).2 hW
    intro s d hs hsub
    have hmem : ∀ n : ℕ, s * b n + d ∈ E := fun n => hsub ⟨b n, ⟨n, rfl⟩, rfl⟩
    rcases lt_or_gt_of_ne hs with hsneg | hspos
    · refine hno_pos (neg_pos.mpr hsneg) (d := 1 - d) fun n => ?_
      have hn := hmem n
      have heq : -s * b n + (1 - d) = 1 - (s * b n + d) := by ring
      rw [heq]
      refine ⟨⟨by linarith [hn.1.2], by linarith [hn.1.1]⟩, ?_⟩
      rintro (hU | ⟨y, hy, heqy⟩)
      · exact hn.2 (Or.inr ⟨1 - (s * b n + d), hU, by ring⟩)
      · have hyeq : y = s * b n + d := by linarith
        rw [hyeq] at hy
        exact hn.2 (Or.inl hy)
    · exact hno_pos hspos hmem

theorem h1_proof : OMA.R_Erdos120_erdos_120_R2.H1 := by
  intro a ha hpos hlim ⟨c, hc, hev⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨b, hsub, hb, hbpos, hblim, hlow, hup⟩ :=
    exists_two_sided_subseq ha hpos hlim hc hN0
  exact OMA.R_Erdos120_erdos_120_R2.good_mono hsub
    (erdos120For_two_sided hb hbpos hblim (by linarith) hlow hup)

end OMA.P_Erdos120_R2_H1

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R2.H1 :=
  OMA.P_Erdos120_R2_H1.h1_proof
