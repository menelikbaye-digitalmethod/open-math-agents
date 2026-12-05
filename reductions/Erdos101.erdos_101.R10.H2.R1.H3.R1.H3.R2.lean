import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1

/-!
# Pair-Packing Closure and Horizontal Four-Block Quantile Decomposition for `Erdos101.R10.H2.R1.H3.R1.H3`

We unconditionally prove two structural results for sparse-grid four-point line families `L` on
`P ⊆ ℝ × ℝ` with fiber cap `≤ 3` and two 3×3 grid witnesses per line:

1. **Sharp `1/12` pair-packing closure (`pair_packing`)**: any two distinct points on a line
   `y = a * x + b` have distinct first coordinates and uniquely determine `(a, b)`, giving
   `12 * |L| ≤ |P| * (|P| - 1)`. This unconditionally closes every density `1/12 ≤ δ`.
2. **Horizontal four-block quantile extraction (`quantile_four_blocks`)**: for `0 < δ < 1/12`
   and `δ * |P|^2 ≤ |L|`, sorting `P` by first coordinate and partitioning into `m` quantile
   blocks drops at most `3 * m` tied points (at most `3 * m * |P|` lines) and at most
   `m * (|P|/m + m)^2` lines visiting a block twice. Pigeonholing the surviving lines extracts
   four strictly horizontally ordered blocks `Q 0 < Q 1 < Q 2 < Q 3`, two distinct witness
   blocks `Q j₁, Q j₂` consisting entirely of full 3×3 grid points, and a dense subfamily
   `D ⊆ L` (`η * |P|^2 ≤ |D|`) of lines crossing all four blocks.

This reduces `OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H3` to:
- `H1`: Iterative minimum-degree core peeling on strictly ordered four-block transversal
  families (`η ↦ η / 2` lines, minimum transversal degree `≥ (η / 8) * |P|`).
- `H2`: Sparsity of strictly ordered, minimum-degree four-block transversal families with two
  full 3×3 grid-witness blocks.
-/

-- Credit: @remik354

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R2

open Finset
open scoped Classical BigOperators

/-- Iterative minimum-degree core peeling on strictly ordered four-block transversal line
families: from `η * |P|^2 ≤ |D|`, prune vertices with fewer than `(η / 8) * |P|` incident
lines of `D` to retain at least `(η / 2) * |P|^2` transversal lines. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ (P : Finset (ℝ × ℝ)) (Q : Fin 4 → Finset (ℝ × ℝ)) (D : Finset (ℝ × ℝ)),
      (∀ i, Q i ⊆ P) →
      (∀ i k, i < k → ∀ u ∈ Q i, ∀ v ∈ Q k, u.1 < v.1) →
      η * (P.card : ℝ) ^ 2 ≤ (D.card : ℝ) →
      (∀ l ∈ D, ∀ i : Fin 4, ∃ v ∈ Q i, v.2 = l.1 * v.1 + l.2) →
      ∃ (Q' : Fin 4 → Finset (ℝ × ℝ)) (D' : Finset (ℝ × ℝ)),
        (∀ i, Q' i ⊆ Q i) ∧ D' ⊆ D ∧
        (η / 2) * (P.card : ℝ) ^ 2 ≤ (D'.card : ℝ) ∧
        (∀ l ∈ D', ∀ i : Fin 4, ∃ v ∈ Q' i, v.2 = l.1 * v.1 + l.2) ∧
        (∀ i : Fin 4, ∀ v ∈ Q' i,
          (η / 8) * (P.card : ℝ) ≤ ((D'.filter (fun l => v.2 = l.1 * v.1 + l.2)).card : ℝ))

/-- Sparsity of strictly ordered, minimum-degree four-block transversal four-point line
families with two full 3×3 grid-witness blocks. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (P : Finset (ℝ × ℝ)) (Q : Fin 4 → Finset (ℝ × ℝ)) (D : Finset (ℝ × ℝ)),
      N ≤ P.card →
      (∀ a : ℝ, (P.filter (fun v => v.1 = a)).card ≤ 3 ∧
        (P.filter (fun v => v.2 = a)).card ≤ 3) →
      (∀ a b : ℝ, (P.filter (fun v => v.2 = a * v.1 + b)).card ≤ 4) →
      (∀ i, Q i ⊆ P) →
      (∀ i k, i < k → ∀ u ∈ Q i, ∀ v ∈ Q k, u.1 < v.1) →
      (∃ j₁ j₂ : Fin 4, j₁ < j₂ ∧
        ∀ v ∈ Q j₁ ∪ Q j₂,
          (P.filter (fun w => w.1 = v.1)).card = 3 ∧
          (P.filter (fun w => w.2 = v.2)).card = 3) →
      (∀ l ∈ D, (P.filter (fun v => v.2 = l.1 * v.1 + l.2)).card = 4 ∧
        ∀ i : Fin 4, ∃ v ∈ Q i, v.2 = l.1 * v.1 + l.2) →
      (∀ i : Fin 4, ∀ v ∈ Q i,
        (η / 8) * (P.card : ℝ) ≤ ((D.filter (fun l => v.2 = l.1 * v.1 + l.2)).card : ℝ)) →
      (D.card : ℝ) < (η / 2) * (P.card : ℝ) ^ 2

/-- Two distinct points on a non-vertical line have distinct x-coordinates and determine the line. -/
lemma line_eq_of_two_pts {u v l₁ l₂ : ℝ × ℝ} (huv : u ≠ v)
    (hu1 : u.2 = l₁.1 * u.1 + l₁.2) (hv1 : v.2 = l₁.1 * v.1 + l₁.2)
    (hu2 : u.2 = l₂.1 * u.1 + l₂.2) (hv2 : v.2 = l₂.1 * v.1 + l₂.2) : l₁ = l₂ := by
  have hx : u.1 ≠ v.1 := by
    intro hxeq
    apply huv
    apply Prod.ext hxeq
    rw [hu1, hv1, hxeq]
  have hsub : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr hx
  have ha : l₁.1 = l₂.1 := by
    have hmul : (l₁.1 - l₂.1) * (u.1 - v.1) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hmul).resolve_right hsub
    linarith
  have hb : l₁.2 = l₂.2 := by linarith [show l₁.1 * u.1 = l₂.1 * u.1 by rw [ha]]
  exact Prod.ext ha hb

/-- Two distinct points on a line `l` determine `l` via the explicit slope-intercept formula. -/
lemma line_formula_of_two_pts {u v l : ℝ × ℝ} (huv : u ≠ v)
    (hu : u.2 = l.1 * u.1 + l.2) (hv : v.2 = l.1 * v.1 + l.2) :
    l = ((v.2 - u.2) / (v.1 - u.1), u.2 - ((v.2 - u.2) / (v.1 - u.1)) * u.1) := by
  have hx : v.1 - u.1 ≠ 0 := by
    intro h0
    have hxeq : u.1 = v.1 := by linarith
    apply huv
    exact Prod.ext hxeq (by rw [hu, hv, hxeq])
  have ha : l.1 = (v.2 - u.2) / (v.1 - u.1) := by
    rw [eq_div_iff hx]
    linarith
  apply Prod.ext ha
  rw [← ha]
  linarith

/-- Sharp `1/12` pair-packing bound: `12 * |L| ≤ |P| * (|P| - 1)`. -/
theorem pair_packing {P L : Finset (ℝ × ℝ)}
    (hL : ∀ l ∈ L, (P.filter (fun v => v.2 = l.1 * v.1 + l.2)).card = 4) :
    12 * L.card ≤ P.card * (P.card - 1) := by
  let pairs : (ℝ × ℝ) → Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun l => (P.filter (fun v => v.2 = l.1 * v.1 + l.2)).offDiag
  have hdisj : (L : Set (ℝ × ℝ)).PairwiseDisjoint pairs := by
    intro l₁ hl₁ l₂ hl₂ hne
    refine Finset.disjoint_left.mpr fun uv h1 h2 => ?_
    obtain ⟨hu1, hv1, huv⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hu2, hv2, _⟩ := Finset.mem_offDiag.mp h2
    exact hne (line_eq_of_two_pts huv
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2
      (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2)
  have hsub : L.biUnion pairs ⊆ P.offDiag := by
    intro uv huv
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp hl
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, hne⟩
  have hcardP : ∀ l ∈ L, (pairs l).card = 12 := by
    intro l hl
    simp only [pairs, Finset.offDiag_card, hL l hl]
  have hoff : P.offDiag.card = P.card * (P.card - 1) := by
    rw [Finset.offDiag_card]
    cases hP : P.card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  calc 12 * L.card
      = ∑ _l ∈ L, 12 := by simp [mul_comm]
    _ = ∑ l ∈ L, (pairs l).card := Finset.sum_congr rfl fun l hl => (hcardP l hl).symm
    _ = (L.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ P.offDiag.card := Finset.card_le_card hsub
    _ = P.card * (P.card - 1) := hoff

private lemma pairwise_getElem {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    R l[i] l[j] :=
  (List.pairwise_iff_getElem.mp hp) i j hi hj hij

/-- Horizontal four-block quantile extraction with two full 3×3 grid-witness blocks. -/
theorem quantile_four_blocks (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
      ∀ P L : Finset (ℝ × ℝ), M ≤ P.card →
        (∀ a : ℝ, (P.filter (fun v => v.1 = a)).card ≤ 3 ∧
          (P.filter (fun v => v.2 = a)).card ≤ 3) →
        (∀ l ∈ L,
          let F := P.filter (fun v => v.2 = l.1 * v.1 + l.2)
          F.card = 4 ∧ 2 ≤ (F.filter (fun v =>
            (P.filter (fun w => w.1 = v.1)).card = 3 ∧
            (P.filter (fun w => w.2 = v.2)).card = 3)).card) →
        δ * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) →
        ∃ (Q : Fin 4 → Finset (ℝ × ℝ)) (j₁ j₂ : Fin 4) (D : Finset (ℝ × ℝ)),
          j₁ < j₂ ∧
          (∀ i, Q i ⊆ P) ∧
          (∀ i k, i < k → ∀ u ∈ Q i, ∀ v ∈ Q k, u.1 < v.1) ∧
          (∀ v ∈ Q j₁ ∪ Q j₂,
            (P.filter (fun w => w.1 = v.1)).card = 3 ∧
            (P.filter (fun w => w.2 = v.2)).card = 3) ∧
          D ⊆ L ∧
          η * (P.card : ℝ) ^ 2 ≤ (D.card : ℝ) ∧
          (∀ l ∈ D, ∀ i : Fin 4, ∃ v ∈ Q i, v.2 = l.1 * v.1 + l.2) := by
  let m : ℕ := max 4 (Nat.ceil (16 / δ) + 1)
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmpos : 0 < m := by omega
  have hm_bound : 16 / δ ≤ (m : ℝ) := by
    have h1 : (Nat.ceil (16 / δ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans (le_max_right 4 _)
    exact (Nat.le_ceil _).trans h1
  let η : ℝ := δ / (32 * (m : ℝ) ^ 4)
  have hη : 0 < η := by positivity
  refine ⟨η, hη, m ^ 2, ?_⟩
  intro P L hM hfib hL hdense
  set N := P.card
  have hN_ge : m ^ 2 ≤ N := hM
  have hN_pos : 0 < N := by nlinarith
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  -- Lexicographic sort of P by (v.1, v.2)
  let leLex : (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)
  haveI : IsTrans (ℝ × ℝ) leLex := ⟨fun p q r hpq hqr => by
    rcases hpq with h1 | ⟨h1, h2⟩
    · rcases hqr with h3 | ⟨h3, _⟩
      · exact Or.inl (h1.trans h3)
      · exact Or.inl (h3 ▸ h1)
    · rcases hqr with h3 | ⟨h3, h4⟩
      · exact Or.inl (h1.symm ▸ h3)
      · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩⟩
  haveI : IsAntisymm (ℝ × ℝ) leLex := ⟨fun p q hpq hqp => by
    have h1 : p.1 = q.1 := by
      rcases hpq with h | ⟨h, _⟩ <;> rcases hqp with h' | ⟨h', _⟩ <;> linarith
    have h2 : p.2 = q.2 := by
      rcases hpq with h | ⟨_, h'⟩
      · linarith
      · rcases hqp with h3 | ⟨_, h4⟩
        · linarith
        · exact le_antisymm h' h4
    exact Prod.ext h1 h2⟩
  haveI : IsTotal (ℝ × ℝ) leLex := ⟨fun p q => by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total p.2 q.2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
    · exact Or.inr (Or.inl h)⟩
  let xs : List (ℝ × ℝ) := P.sort leLex
  have hxs_len : xs.length = N := Finset.length_sort leLex
  have hxs_mem : ∀ p : ℝ × ℝ, p ∈ xs ↔ p ∈ P := fun p => Finset.mem_sort leLex
  have hxs_pw : xs.Pairwise leLex := Finset.pairwise_sort P leLex
  have hxs_mono : ∀ i j : ℕ, (hi : i < xs.length) → (hj : j < xs.length) → i ≤ j →
      (xs[i]'hi).1 ≤ (xs[j]'hj).1 := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · rcases pairwise_getElem hxs_pw hi hj hlt with h | ⟨h, _⟩ <;> linarith
  let step : ℕ := N / m
  have hstep_pos : 0 < step := Nat.div_pos (by nlinarith) hmpos
  have hk_lt : ∀ k : Fin m, k.1 * step < xs.length := by
    intro k
    rw [hxs_len]
    have h1 : k.1 * step < m * step := Nat.mul_lt_mul_of_pos_right k.isLt hstep_pos
    have h2 : m * step ≤ N := Nat.mul_div_le N m
    omega
  let cut : Fin m → ℝ := fun k => (xs[k.1 * step]'(hk_lt k)).1
  have hcut_mono : ∀ i k : Fin m, i ≤ k → cut i ≤ cut k := fun i k hik =>
    hxs_mono (i.1 * step) (k.1 * step) (hk_lt i) (hk_lt k) (Nat.mul_le_mul_right step hik)
  let B : Fin m → Finset (ℝ × ℝ) := fun k =>
    if hk : k.1 + 1 < m then P.filter (fun p => cut k < p.1 ∧ p.1 < cut ⟨k.1 + 1, hk⟩)
    else P.filter (fun p => cut k < p.1)
  have hB_sub : ∀ k : Fin m, B k ⊆ P := by
    intro k; dsimp [B]; split_ifs <;> exact filter_subset _ _
  have hB_ord : ∀ i k : Fin m, i < k → ∀ u ∈ B i, ∀ v ∈ B k, u.1 < v.1 := by
    intro i k hik u hu v hv
    have hi1 : i.1 + 1 < m := by omega
    have hu' : u.1 < cut ⟨i.1 + 1, hi1⟩ := by
      simp only [B, dif_pos hi1, mem_filter] at hu
      exact hu.2.2
    have hv' : cut k < v.1 := by
      dsimp [B] at hv
      split_ifs at hv with hk1
      · exact (mem_filter.mp hv).2.1
      · exact (mem_filter.mp hv).2
    have hle : cut ⟨i.1 + 1, hi1⟩ ≤ cut k :=
      hcut_mono ⟨i.1 + 1, hi1⟩ k (by show i.1 + 1 ≤ k.1; omega)
    linarith
  have hB_card : ∀ k : Fin m, (B k).card ≤ step + m := by
    intro k
    by_cases hk : k.1 + 1 < m
    · let idxSet := Ico (k.1 * step) ((k.1 + 1) * step)
      have hsub : B k ⊆ idxSet.image (fun i => if hi : i < xs.length then xs[i]'hi else (0, 0)) := by
        intro p hp
        simp only [B, dif_pos hk, mem_filter] at hp
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hxs_mem p).mpr hp.1)
        refine mem_image.mpr ⟨idx, mem_Ico.mpr ⟨?_, ?_⟩, by rw [dif_pos hidx]⟩
        · by_contra hle
          have := hxs_mono idx (k.1 * step) hidx (hk_lt k) (by omega)
          linarith [hp.2.1]
        · by_contra hge
          have := hxs_mono ((k.1 + 1) * step) idx (hk_lt ⟨k.1 + 1, hk⟩) hidx (by omega)
          linarith [hp.2.2]
      calc (B k).card
          ≤ (idxSet.image (fun i => if hi : i < xs.length then xs[i]'hi else (0, 0))).card :=
            card_le_card hsub
        _ ≤ idxSet.card := card_image_le
        _ = (k.1 + 1) * step - k.1 * step := Nat.card_Ico _ _
        _ ≤ step + m := by rw [Nat.add_mul, Nat.one_mul]; omega
    · let idxSet := Ico (k.1 * step) N
      have hsub : B k ⊆ idxSet.image (fun i => if hi : i < xs.length then xs[i]'hi else (0, 0)) := by
        intro p hp
        simp only [B, dif_neg hk, mem_filter] at hp
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hxs_mem p).mpr hp.1)
        refine mem_image.mpr ⟨idx, mem_Ico.mpr ⟨?_, hxs_len ▸ hidx⟩, by rw [dif_pos hidx]⟩
        by_contra hle
        have := hxs_mono idx (k.1 * step) hidx (hk_lt k) (by omega)
        linarith [hp.2]
      have hk_eq : k.1 + 1 = m := by omega
      have hdiv_mod := Nat.div_add_mod N m
      have hmod_lt := Nat.mod_lt N hmpos
      have hm_step : N < m * step + m := by
        change N < m * (N / m) + m
        omega
      have hkm : k.1 * step + step = m * step := by
        calc k.1 * step + step = (k.1 + 1) * step := by ring
          _ = m * step := by rw [hk_eq]
      calc (B k).card
          ≤ (idxSet.image (fun i => if hi : i < xs.length then xs[i]'hi else (0, 0))).card :=
            card_le_card hsub
        _ ≤ idxSet.card := card_image_le
        _ = N - k.1 * step := Nat.card_Ico _ _
        _ ≤ step + m := by omega
  let Ptie : Finset (ℝ × ℝ) := P \ (univ.biUnion B)
  have hPtie_card : Ptie.card ≤ 3 * m := by
    have hsub : Ptie ⊆ (univ : Finset (Fin m)).biUnion (fun k => P.filter (fun p => p.1 = cut k)) := by
      intro p hp
      obtain ⟨hpP, hpnot⟩ := mem_sdiff.mp hp
      by_contra hno
      have hne_cut : ∀ k : Fin m, p.1 ≠ cut k := by
        intro k heq
        apply hno
        exact mem_biUnion.mpr ⟨k, mem_univ k, mem_filter.mpr ⟨hpP, heq⟩⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hxs_mem p).mpr hpP)
      have hge0 : cut ⟨0, hmpos⟩ ≤ (xs[idx]'hidx).1 :=
        hxs_mono ((⟨0, hmpos⟩ : Fin m).1 * step) idx (hk_lt ⟨0, hmpos⟩) hidx (by simp)
      have hgt0 : cut ⟨0, hmpos⟩ < (xs[idx]'hidx).1 :=
        lt_of_le_of_ne hge0 (hne_cut ⟨0, hmpos⟩).symm
      let K : Finset (Fin m) := univ.filter (fun k => cut k < (xs[idx]'hidx).1)
      have hKne : K.Nonempty := ⟨⟨0, hmpos⟩, mem_filter.mpr ⟨mem_univ _, hgt0⟩⟩
      let kmax := K.max' hKne
      have hlt_kmax : cut kmax < (xs[idx]'hidx).1 := (mem_filter.mp (max'_mem K hKne)).2
      apply hpnot
      refine mem_biUnion.mpr ⟨kmax, mem_univ kmax, ?_⟩
      dsimp [B]
      split_ifs with hnext
      · refine mem_filter.mpr ⟨hpP, hlt_kmax, ?_⟩
        have hnotK : ⟨kmax.1 + 1, hnext⟩ ∉ K := by
          intro hmem
          have hle := le_max' K ⟨kmax.1 + 1, hnext⟩ hmem
          have : kmax.1 + 1 ≤ kmax.1 := hle
          omega
        have hle_cut : (xs[idx]'hidx).1 ≤ cut ⟨kmax.1 + 1, hnext⟩ := by
          by_contra hgt
          exact hnotK (mem_filter.mpr ⟨mem_univ _, not_le.mp hgt⟩)
        exact lt_of_le_of_ne hle_cut (hne_cut ⟨kmax.1 + 1, hnext⟩)
      · exact mem_filter.mpr ⟨hpP, hlt_kmax⟩
    calc Ptie.card
        ≤ ((univ : Finset (Fin m)).biUnion (fun k => P.filter (fun p => p.1 = cut k))).card :=
          card_le_card hsub
      _ ≤ ∑ k : Fin m, (P.filter (fun p => p.1 = cut k)).card := card_biUnion_le
      _ ≤ ∑ _k : Fin m, 3 := sum_le_sum (fun k _ => (hfib (cut k)).1)
      _ = 3 * m := by simp [mul_comm]
  let lineOf : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) := fun u v =>
    ((v.2 - u.2) / (v.1 - u.1), u.2 - ((v.2 - u.2) / (v.1 - u.1)) * u.1)
  let Ltie : Finset (ℝ × ℝ) := Ptie.biUnion (fun u => P.image (fun v => lineOf u v))
  have hLtie_card : Ltie.card ≤ 3 * m * N := by
    calc Ltie.card
        ≤ ∑ u ∈ Ptie, (P.image (fun v => lineOf u v)).card := card_biUnion_le
      _ ≤ ∑ _u ∈ Ptie, N := sum_le_sum (fun _ _ => card_image_le)
      _ = Ptie.card * N := by simp
      _ ≤ (3 * m) * N := Nat.mul_le_mul_right N hPtie_card
  let Ldup : Finset (ℝ × ℝ) :=
    (univ : Finset (Fin m)).biUnion (fun k => (B k).biUnion (fun u => (B k).image (fun v => lineOf u v)))
  have hLdup_card : Ldup.card ≤ m * (step + m) ^ 2 := by
    calc Ldup.card
        ≤ ∑ k : Fin m, ((B k).biUnion (fun u => (B k).image (fun v => lineOf u v))).card :=
          card_biUnion_le
      _ ≤ ∑ k : Fin m, (step + m) ^ 2 := by
          apply sum_le_sum
          intro k _
          calc ((B k).biUnion (fun u => (B k).image (fun v => lineOf u v))).card
              ≤ ∑ u ∈ B k, ((B k).image (fun v => lineOf u v)).card := card_biUnion_le
            _ ≤ ∑ _u ∈ B k, (B k).card := sum_le_sum (fun _ _ => card_image_le)
            _ = (B k).card * (B k).card := by simp
            _ = (B k).card ^ 2 := (sq _).symm
            _ ≤ (step + m) ^ 2 := Nat.pow_le_pow_left (hB_card k) 2
      _ = m * (step + m) ^ 2 := by simp
  let Lgood : Finset (ℝ × ℝ) := (L \ Ltie) \ Ldup
  have hLgood_split : L.card ≤ Lgood.card + Ltie.card + Ldup.card := by
    have h1 := card_le_card_sdiff_add_card (s := L) (t := Ltie)
    have h2 := card_le_card_sdiff_add_card (s := L \ Ltie) (t := Ldup)
    change L.card ≤ ((L \ Ltie) \ Ldup).card + Ltie.card + Ldup.card
    omega
  have hLgood_card : (δ / 2) * (N : ℝ) ^ 2 ≤ (Lgood.card : ℝ) := by
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hstep_le : ((step + m : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := by
      have h1 : (step : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_real_pos]
        exact_mod_cast Nat.div_mul_le_self N m
      have h2 : (m : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_real_pos]
        have : (m : ℝ) * (m : ℝ) = ((m ^ 2 : ℕ) : ℝ) := by push_cast; ring
        rw [this]
        exact_mod_cast hN_ge
      have h2N : (N : ℝ) / (m : ℝ) + (N : ℝ) / (m : ℝ) = 2 * (N : ℝ) / (m : ℝ) := by ring
      push_cast
      linarith
    have hdup_real : (Ldup.card : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (m : ℝ) := by
      have h0 : (Ldup.card : ℝ) ≤ (m : ℝ) * ((step + m : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hLdup_card
      have hsq : ((step + m : ℕ) : ℝ) ^ 2 ≤ (2 * (N : ℝ) / (m : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (step + m)]
      have hcalc : (m : ℝ) * (2 * (N : ℝ) / (m : ℝ)) ^ 2 = 4 * (N : ℝ) ^ 2 / (m : ℝ) := by
        field_simp
        ring
      nlinarith
    have htie_real : (Ltie.card : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (m : ℝ) := by
      have h0 : (Ltie.card : ℝ) ≤ 3 * (m : ℝ) * (N : ℝ) := by
        exact_mod_cast hLtie_card
      have hm2 : (m : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
        have : (m : ℝ) * (m : ℝ) = ((m ^ 2 : ℕ) : ℝ) := by push_cast; ring
        rw [this]
        exact_mod_cast hN_ge
      have h1 : 3 * (m : ℝ) * (N : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (m : ℝ) := by
        rw [le_div_iff₀ hm_real_pos]
        nlinarith
      exact h0.trans h1
    have hsum_bad : (Ltie.card : ℝ) + (Ldup.card : ℝ) ≤ 8 * (N : ℝ) ^ 2 / (m : ℝ) := by
      have : 4 * (N : ℝ) ^ 2 / (m : ℝ) + 4 * (N : ℝ) ^ 2 / (m : ℝ) = 8 * (N : ℝ) ^ 2 / (m : ℝ) := by ring
      linarith
    have h8m : 8 * (N : ℝ) ^ 2 / (m : ℝ) ≤ (δ / 2) * (N : ℝ) ^ 2 := by
      have hdiv : 8 / (m : ℝ) ≤ δ / 2 := by
        rw [div_le_div_iff₀ hm_real_pos (by norm_num)]
        have := (div_le_iff₀ hδ).mp hm_bound
        linarith
      have : 8 * (N : ℝ) ^ 2 / (m : ℝ) = (8 / (m : ℝ)) * (N : ℝ) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    have hsplit_real : (L.card : ℝ) ≤ (Lgood.card : ℝ) + (Ltie.card : ℝ) + (Ldup.card : ℝ) := by
      exact_mod_cast hLgood_split
    linarith
  -- Pigeonhole Lgood by (k : Fin 4 -> Fin m, j1 : Fin 4, j2 : Fin 4)
  let isGrid : (ℝ × ℝ) → Prop := fun v =>
    (P.filter (fun w => w.1 = v.1)).card = 3 ∧ (P.filter (fun w => w.2 = v.2)).card = 3
  let Qof : (Fin 4 → Fin m) × (Fin 4 × Fin 4) → Fin 4 → Finset (ℝ × ℝ) := fun idx i =>
    if i = idx.2.1 ∨ i = idx.2.2 then (B (idx.1 i)).filter isGrid else B (idx.1 i)
  let bucket : (Fin 4 → Fin m) × (Fin 4 × Fin 4) → Finset (ℝ × ℝ) := fun idx =>
    Lgood.filter (fun l => StrictMono idx.1 ∧ idx.2.1 < idx.2.2 ∧
      ∀ i : Fin 4, ∃ v ∈ Qof idx i, v.2 = l.1 * v.1 + l.2)
  have hcover : Lgood ⊆ (univ : Finset ((Fin 4 → Fin m) × (Fin 4 × Fin 4))).biUnion bucket := by
    intro l hlg
    have hl_not_dup : l ∉ Ldup := (mem_sdiff.mp hlg).2
    have hl_ft : l ∈ L \ Ltie := (mem_sdiff.mp hlg).1
    have hlL : l ∈ L := (mem_sdiff.mp hl_ft).1
    have hl_not_tie : l ∉ Ltie := (mem_sdiff.mp hl_ft).2
    let PL : Finset (ℝ × ℝ) := P.filter (fun v => v.2 = l.1 * v.1 + l.2)
    have hPL_card : PL.card = 4 := (hL l hlL).1
    have hPL_grid : 2 ≤ (PL.filter isGrid).card := (hL l hlL).2
    have hPL_not_tie : ∀ u ∈ PL, u ∈ univ.biUnion B := by
      intro u hu
      have huP := (mem_filter.mp hu).1
      have hul := (mem_filter.mp hu).2
      by_contra hnotB
      have huTie : u ∈ Ptie := mem_sdiff.mpr ⟨huP, hnotB⟩
      have hlt : 1 < PL.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
      obtain ⟨v, hv, huv⟩ : ∃ v ∈ PL, v ≠ u :=
        if hxu : x = u then ⟨y, hy, hxu ▸ hxy.symm⟩ else ⟨x, hx, hxu⟩
      apply hl_not_tie
      refine mem_biUnion.mpr ⟨u, huTie, mem_image.mpr ⟨v, (mem_filter.mp hv).1, ?_⟩⟩
      exact (line_formula_of_two_pts huv.symm hul (mem_filter.mp hv).2).symm
    let blk : (ℝ × ℝ) → Fin m := fun u =>
      if h : u ∈ univ.biUnion B then Classical.choose (mem_biUnion.mp h) else ⟨0, hmpos⟩
    have hblk_mem : ∀ u ∈ PL, u ∈ B (blk u) := by
      intro u hu
      have hU := hPL_not_tie u hu
      simp only [blk, dif_pos hU]
      exact (Classical.choose_spec (mem_biUnion.mp hU)).2
    have hblk_inj : Set.InjOn blk (PL : Set (ℝ × ℝ)) := by
      intro u hu v hv hEq
      by_contra hne
      have hul := (mem_filter.mp hu).2
      have hvl := (mem_filter.mp hv).2
      have huB := hblk_mem u hu
      have hvB := hblk_mem v hv
      rw [← hEq] at hvB
      apply hl_not_dup
      refine mem_biUnion.mpr ⟨blk u, mem_univ _, mem_biUnion.mpr ⟨u, huB, mem_image.mpr ⟨v, hvB, ?_⟩⟩⟩
      exact (line_formula_of_two_pts hne hul hvl).symm
    let IL : Finset (Fin m) := PL.image blk
    have hIL_card : IL.card = 4 := by
      rw [card_image_of_injOn hblk_inj, hPL_card]
    let e : Fin 4 ↪o Fin m := IL.orderEmbOfFin hIL_card
    have hrange_e : Set.range e = (IL : Set (Fin m)) := Finset.range_orderEmbOfFin IL hIL_card
    obtain ⟨g1, hg1, g2, hg2, hg12⟩ := Finset.one_lt_card.mp (show 1 < (PL.filter isGrid).card by omega)
    have hg1_PL : g1 ∈ PL := (mem_filter.mp hg1).1
    have hg2_PL : g2 ∈ PL := (mem_filter.mp hg2).1
    obtain ⟨i1, hi1⟩ : ∃ i : Fin 4, e i = blk g1 := by
      have : blk g1 ∈ Set.range e := hrange_e.symm ▸ Finset.mem_coe.mpr (mem_image.mpr ⟨g1, hg1_PL, rfl⟩)
      exact this
    obtain ⟨i2, hi2⟩ : ∃ i : Fin 4, e i = blk g2 := by
      have : blk g2 ∈ Set.range e := hrange_e.symm ▸ Finset.mem_coe.mpr (mem_image.mpr ⟨g2, hg2_PL, rfl⟩)
      exact this
    have hi12 : i1 ≠ i2 := by
      intro heq
      apply hg12
      apply hblk_inj hg1_PL hg2_PL
      rw [← hi1, ← hi2, heq]
    let j₁ : Fin 4 := if i1 < i2 then i1 else i2
    let j₂ : Fin 4 := if i1 < i2 then i2 else i1
    have hjlt : j₁ < j₂ := by
      dsimp [j₁, j₂]
      split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.mp h) hi12.symm
    have hgrid_j : ∀ j : Fin 4, j = j₁ ∨ j = j₂ →
        ∃ v ∈ (B (e j)).filter isGrid, v.2 = l.1 * v.1 + l.2 := by
      intro j hj
      have hcases : j = i1 ∨ j = i2 := by
        dsimp [j₁, j₂] at hj
        split_ifs at hj
        · exact hj
        · exact hj.symm
      rcases hcases with rfl | rfl
      · refine ⟨g1, mem_filter.mpr ⟨?_, (mem_filter.mp hg1).2⟩, (mem_filter.mp hg1_PL).2⟩
        rw [hi1]; exact hblk_mem g1 hg1_PL
      · refine ⟨g2, mem_filter.mpr ⟨?_, (mem_filter.mp hg2).2⟩, (mem_filter.mp hg2_PL).2⟩
        rw [hi2]; exact hblk_mem g2 hg2_PL
    refine mem_biUnion.mpr ⟨(fun i => e i, (j₁, j₂)), mem_univ _, mem_filter.mpr ⟨hlg, e.strictMono, hjlt, ?_⟩⟩
    intro i
    dsimp only [Qof]
    split_ifs with hij
    · exact hgrid_j i hij
    · have hei : e i ∈ IL := by
        have h1 : e i ∈ Set.range e := ⟨i, rfl⟩
        rw [hrange_e] at h1
        exact Finset.mem_coe.mp h1
      obtain ⟨v, hvPL, hvblk⟩ := mem_image.mp hei
      refine ⟨v, ?_, (mem_filter.mp hvPL).2⟩
      rw [← hvblk]
      exact hblk_mem v hvPL
  have hpigeon : ∃ idx : (Fin 4 → Fin m) × (Fin 4 × Fin 4),
      Lgood.card ≤ 16 * m ^ 4 * (bucket idx).card := by
    have hsum_le : Lgood.card ≤ ∑ idx : (Fin 4 → Fin m) × (Fin 4 × Fin 4), (bucket idx).card :=
      (card_le_card hcover).trans card_biUnion_le
    by_contra hno
    push Not at hno
    have hne : (univ : Finset ((Fin 4 → Fin m) × (Fin 4 × Fin 4))).Nonempty :=
      ⟨(fun _ => ⟨0, hmpos⟩, (0, 0)), mem_univ _⟩
    have hlt : (∑ idx : (Fin 4 → Fin m) × (Fin 4 × Fin 4), 16 * m ^ 4 * (bucket idx).card) <
        ∑ _idx : (Fin 4 → Fin m) × (Fin 4 × Fin 4), Lgood.card :=
      sum_lt_sum_of_nonempty hne (fun idx _ => hno idx)
    rw [← mul_sum] at hlt
    have hcard_idx : (univ : Finset ((Fin 4 → Fin m) × (Fin 4 × Fin 4))).card = 16 * m ^ 4 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
      ring
    simp only [sum_const, hcard_idx, smul_eq_mul] at hlt
    have hmul := Nat.mul_le_mul_left (16 * m ^ 4) hsum_le
    omega
  obtain ⟨⟨k, j₁, j₂⟩, hidx⟩ := hpigeon
  have hD_real : η * (N : ℝ) ^ 2 ≤ ((bucket (k, (j₁, j₂))).card : ℝ) := by
    have h1 : (Lgood.card : ℝ) ≤ (16 * (m : ℝ) ^ 4) * ((bucket (k, (j₁, j₂))).card : ℝ) := by
      exact_mod_cast hidx
    have hm4pos : (0 : ℝ) < 16 * (m : ℝ) ^ 4 := by positivity
    dsimp [η]
    have h2 : (δ / 2) * (N : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ 4 * ((bucket (k, (j₁, j₂))).card : ℝ) :=
      hLgood_card.trans h1
    have h3 : δ / (32 * (m : ℝ) ^ 4) * (N : ℝ) ^ 2 * (16 * (m : ℝ) ^ 4) =
        (δ / 2) * (N : ℝ) ^ 2 := by
      field_simp
      ring
    nlinarith
  have hD_pos : 0 < (bucket (k, (j₁, j₂))).card := by
    have : (0 : ℝ) < ((bucket (k, (j₁, j₂))).card : ℝ) := lt_of_lt_of_le (by positivity) hD_real
    exact_mod_cast this
  obtain ⟨l0, hl0⟩ := card_pos.mp hD_pos
  have hk_strict : StrictMono k := (mem_filter.mp hl0).2.1
  have hj_lt : j₁ < j₂ := (mem_filter.mp hl0).2.2.1
  refine ⟨Qof (k, (j₁, j₂)), j₁, j₂, bucket (k, (j₁, j₂)), hj_lt, ?_, ?_, ?_, ?_, hD_real, ?_⟩
  · intro i
    dsimp [Qof]
    split_ifs
    · exact (filter_subset _ _).trans (hB_sub (k i))
    · exact hB_sub (k i)
  · intro i r hir u hu v hv
    have huB : u ∈ B (k i) := by
      dsimp [Qof] at hu; split_ifs at hu
      · exact (mem_filter.mp hu).1
      · exact hu
    have hvB : v ∈ B (k r) := by
      dsimp [Qof] at hv; split_ifs at hv
      · exact (mem_filter.mp hv).1
      · exact hv
    exact hB_ord (k i) (k r) (hk_strict hir) u huB v hvB
  · intro v hv
    rcases mem_union.mp hv with hv1 | hv2
    · dsimp [Qof] at hv1
      rw [if_pos (Or.inl rfl)] at hv1
      exact (mem_filter.mp hv1).2
    · dsimp [Qof] at hv2
      rw [if_pos (Or.inr rfl)] at hv2
      exact (mem_filter.mp hv2).2
  · exact (filter_subset _ _).trans ((sdiff_subset).trans sdiff_subset)
  · intro l hl
    exact (mem_filter.mp hl).2.2.2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H3 := by
  intro peel sparse δ hδ
  by_cases hbig : (1 : ℝ) / 12 ≤ δ
  · refine ⟨1, fun P L hP _ _ hL => ?_⟩
    have hpack : 12 * L.card ≤ P.card * (P.card - 1) := pair_packing (fun l hl => (hL l hl).1)
    have hPpos : 0 < P.card := by omega
    have hlt_nat : P.card * (P.card - 1) < P.card * P.card :=
      Nat.mul_lt_mul_of_pos_left (by omega) hPpos
    have hlt_real : (12 : ℝ) * (L.card : ℝ) < (P.card : ℝ) ^ 2 := by
      have : (12 * L.card : ℕ) < P.card * P.card := lt_of_le_of_lt hpack hlt_nat
      have hcast : ((12 * L.card : ℕ) : ℝ) < ((P.card * P.card : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      nlinarith
    nlinarith [sq_nonneg (P.card : ℝ)]
  · obtain ⟨η, hη, M, hquant⟩ := quantile_four_blocks δ hδ
    obtain ⟨N, hsparse⟩ := sparse η hη
    refine ⟨max M N, fun P L hPN hfib hcap hL => ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨Q, j₁, j₂, D, hjlt, hQP, hQord, hQgrid, hDL, hDcard, hDcross⟩ :=
      hquant P L ((le_max_left _ _).trans hPN) hfib hL hge
    obtain ⟨Q', D', hQ'sub, hD'sub, hD'card, hD'cross, hD'deg⟩ :=
      peel η hη P Q D hQP hQord hDcard hDcross
    have hQ'P : ∀ i, Q' i ⊆ P := fun i => (hQ'sub i).trans (hQP i)
    have hQ'ord : ∀ i r, i < r → ∀ u ∈ Q' i, ∀ v ∈ Q' r, u.1 < v.1 :=
      fun i r hir u hu v hv => hQord i r hir u (hQ'sub i hu) v (hQ'sub r hv)
    have hQ'grid : ∃ j₁ j₂ : Fin 4, j₁ < j₂ ∧
        ∀ v ∈ Q' j₁ ∪ Q' j₂,
          (P.filter (fun w => w.1 = v.1)).card = 3 ∧
          (P.filter (fun w => w.2 = v.2)).card = 3 := by
      refine ⟨j₁, j₂, hjlt, fun v hv => hQgrid v ?_⟩
      rcases mem_union.mp hv with hv1 | hv2
      · exact mem_union_left _ (hQ'sub j₁ hv1)
      · exact mem_union_right _ (hQ'sub j₂ hv2)
    have hD'prop : ∀ l ∈ D', (P.filter (fun v => v.2 = l.1 * v.1 + l.2)).card = 4 ∧
        ∀ i : Fin 4, ∃ v ∈ Q' i, v.2 = l.1 * v.1 + l.2 :=
      fun l hl => ⟨(hL l (hDL (hD'sub hl))).1, hD'cross l hl⟩
    have hlt := hsparse P Q' D' ((le_max_right _ _).trans hPN) hfib hcap hQ'P hQ'ord hQ'grid hD'prop hD'deg
    linarith

end OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R2
