import OMAStatements.S_oeis_a295622
import Mathlib

/-!
# Proof of OEIS A295622

We evaluate `count n` (for `n > 4`) via Burnside's lemma for the cyclic rotation action of
`Fin n` (`range n`) on `configs n`:
1. `2 * (diagonals n).card = n * (n - 3)`.
2. Crossing unordered pairs of diagonals biject with 4-element subsets of `range n` via
   `{x₀ < x₁ < x₂ < x₃} ↦ {(x₀, x₂), (x₁, x₃)}`, so there are `n.choose 4` crossing pairs.
   Hence `12 * (ncPairs n).card = n * (n - 3) * (n - 4) * (n + 1)`, and since each noncrossing
   pair contributes 3 marked configurations, `4 * (configs n).card = n * (n - 3) * (n - 4) * (n + 1)`.
3. For the rotation action `act n j c`:
   - `j = 0` fixes all `(configs n).card` configurations.
   - If `n` is even and `j = n / 2`, a configuration `(ds, m)` is fixed iff `m = none` and
     `ds = {d, rotate n (n/2) d}` for a non-diameter diagonal `d`; there are `n * (n - 4) / 4`
     such configurations (`4 * fix(n/2) = n * (n - 4)`).
   - For every other `j ∈ range n`, there are `0` fixed configurations.
4. Double counting `{(c, j) ∈ configs n ×ˢ range n | act n j c = c}` gives
   `n * count n = ∑ j ∈ range n, fix(j)`, yielding
   `8 * count n = (n - 4) * (2 * n ^ 2 - 4 * n - 5 + (-1) ^ n)`.
-/

open OMA.S_oeis_a295622

namespace OMA.Proof_oeis_a295622

noncomputable section
open Classical

/-! ### Part 1: Basic properties of diagonals and rotation -/

private lemma mem_diagonals_iff {n : ℕ} {d : Diag} :
    d ∈ diagonals n ↔ d.1 < n ∧ d.2 < n ∧ d.1 + 1 < d.2 ∧ d.2 + 1 < n + d.1 := by
  simp only [diagonals, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  tauto

private lemma rotate_mem_diagonals {n j : ℕ} {d : Diag} (hd : d ∈ diagonals n) :
    rotate n j d ∈ diagonals n := by
  rw [mem_diagonals_iff] at hd ⊢
  rcases hd with ⟨h1, h2, h3, h4⟩
  have hn : 0 < n := by omega
  unfold rotate
  set a := (d.1 + j) % n
  set b := (d.2 + j) % n
  have ha : a < n := Nat.mod_lt _ hn
  have hb : b < n := Nat.mod_lt _ hn
  have hneq : a ≠ b := by
    intro heq
    have hdiff : (d.2 - d.1) % n = 0 := by
      have hmod : (d.1 + j) % n = (d.2 + j) % n := heq
      have h1' : (d.1 + j + (d.2 - d.1)) % n = (d.2 + j) % n := by
        congr 1; omega
      rw [Nat.add_mod, hmod, ← Nat.add_mod] at h1'
      have h2' : ((d.2 + j) + (d.2 - d.1)) % n = ((d.2 + j) + 0) % n := by simpa using h1'
      have h3' := Nat.ModEq.add_left_cancel' (d.2 + j) h2'
      simpa [Nat.ModEq] using h3'
    have hdlt : d.2 - d.1 < n := by omega
    rw [Nat.mod_eq_of_lt hdlt] at hdiff
    omega
  have hnot_adj1 : (a + 1) % n ≠ b := by
    intro heq
    have hmod : (d.1 + 1 + j) % n = (d.2 + j) % n := by
      calc (d.1 + 1 + j) % n = ((d.1 + j) + 1) % n := by congr 1; ring
        _ = ((d.1 + j) % n + 1) % n := by
          symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = b := heq
    have h1' : (d.1 + 1 + j + (d.2 - (d.1 + 1))) % n = (d.2 + j) % n := by congr 1; omega
    rw [Nat.add_mod, hmod, ← Nat.add_mod] at h1'
    have h2' : ((d.2 + j) + (d.2 - (d.1 + 1))) % n = ((d.2 + j) + 0) % n := by simpa using h1'
    have h3' := Nat.ModEq.add_left_cancel' (d.2 + j) h2'
    have hdlt : d.2 - (d.1 + 1) < n := by omega
    simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hdlt] at h3'
    omega
  have hnot_adj2 : (b + 1) % n ≠ a := by
    intro heq
    have hmod : (d.2 + 1 + j) % n = (d.1 + j) % n := by
      calc (d.2 + 1 + j) % n = ((d.2 + j) + 1) % n := by congr 1; ring
        _ = ((d.2 + j) % n + 1) % n := by
          symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = a := heq
    have h1' : (d.2 + 1 + j + (n + d.1 - (d.2 + 1))) % n = (d.1 + j) % n := by
      rw [show d.2 + 1 + j + (n + d.1 - (d.2 + 1)) = (d.1 + j) + n by omega, Nat.add_mod_right]
    rw [Nat.add_mod, hmod, ← Nat.add_mod] at h1'
    have h2' : ((d.1 + j) + (n + d.1 - (d.2 + 1))) % n = ((d.1 + j) + 0) % n := by simpa using h1'
    have h3' := Nat.ModEq.add_left_cancel' (d.1 + j) h2'
    have hdlt : n + d.1 - (d.2 + 1) < n := by omega
    simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hdlt] at h3'
    omega
  dsimp only
  rcases lt_or_gt_of_ne hneq with hab | hba
  · rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    refine ⟨ha, hb, ?_, ?_⟩
    · by_contra hle
      have hbe : a + 1 = b := by omega
      apply hnot_adj1; rw [hbe, Nat.mod_eq_of_lt hb]
    · by_contra hle
      have hbe : b + 1 = n + a := by omega
      apply hnot_adj2; rw [hbe, show n + a = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [min_eq_right (le_of_lt hba), max_eq_left (le_of_lt hba)]
    refine ⟨hb, ha, ?_, ?_⟩
    · by_contra hle
      have hbe : b + 1 = a := by omega
      apply hnot_adj2; rw [hbe, Nat.mod_eq_of_lt ha]
    · by_contra hle
      have hbe : a + 1 = n + b := by omega
      apply hnot_adj1; rw [hbe, show n + b = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma rotate_zero {n : ℕ} {d : Diag} (hd : d ∈ diagonals n) :
    rotate n 0 d = d := by
  rw [mem_diagonals_iff] at hd
  rcases d with ⟨x, y⟩
  dsimp only at hd
  unfold rotate
  simp only [add_zero, Nat.mod_eq_of_lt hd.1, Nat.mod_eq_of_lt hd.2.1]
  rw [min_eq_left (by omega), max_eq_right (by omega)]

private lemma rotate_add {n j1 j2 : ℕ} {d : Diag} :
    rotate n j1 (rotate n j2 d) = rotate n (j1 + j2) d := by
  unfold rotate
  dsimp only
  by_cases h : (d.1 + j2) % n ≤ (d.2 + j2) % n
  · rw [min_eq_left h, max_eq_right h]
    have h1 : ((d.1 + j2) % n + j1) % n = (d.1 + (j1 + j2)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
    have h2 : ((d.2 + j2) % n + j1) % n = (d.2 + (j1 + j2)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
    rw [h1, h2]
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    have h1 : ((d.1 + j2) % n + j1) % n = (d.1 + (j1 + j2)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
    have h2 : ((d.2 + j2) % n + j1) % n = (d.2 + (j1 + j2)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
    rw [h1, h2, min_comm, max_comm]

private lemma rotate_mod {n j : ℕ} {d : Diag} :
    rotate n (j % n) d = rotate n j d := by
  unfold rotate
  have h1 : (d.1 + j % n) % n = (d.1 + j) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (d.2 + j % n) % n = (d.2 + j) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2]

private lemma rotate_inj {n j : ℕ} {d1 d2 : Diag}
    (h1 : d1 ∈ diagonals n) (h2 : d2 ∈ diagonals n)
    (heq : rotate n j d1 = rotate n j d2) : d1 = d2 := by
  have hn : 0 < n := by rw [mem_diagonals_iff] at h1; omega
  let k := (n - j % n) % n
  have hadd : (k + j) % n = 0 := by
    have hjlt : j % n < n := Nat.mod_lt j hn
    have hme : k + j ≡ (n - j % n) + j % n [MOD n] :=
      (Nat.mod_modEq (n - j % n) n).add (Nat.mod_modEq j n).symm
    change (k + j) % n = 0
    rw [hme, show n - j % n + j % n = n by omega, Nat.mod_self]
  have h := congrArg (rotate n k) heq
  rw [rotate_add, rotate_add, ← rotate_mod, ← rotate_mod (j := k + j), hadd,
    rotate_zero h1, rotate_zero h2] at h
  exact h

private lemma rotate_one_preserves_crosses {n : ℕ} {a b : Diag}
    (ha : a ∈ diagonals n) (hb : b ∈ diagonals n) :
    crosses (rotate n 1 a) (rotate n 1 b) ↔ crosses a b := by
  rw [mem_diagonals_iff] at ha hb
  -- Check how (x + 1) % n behaves: it shifts every x < n - 1 up by 1, and wraps n - 1 to 0!
  have hshift : ∀ x < n, (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
    intro x hx
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold rotate crosses
  rw [hshift a.1 ha.1, hshift a.2 ha.2.1, hshift b.1 hb.1, hshift b.2 hb.2.1]
  have ha1_ne : a.1 + 1 ≠ n := by omega
  have hb1_ne : b.1 + 1 ≠ n := by omega
  simp only [ha1_ne, hb1_ne, ↓reduceIte]
  split_ifs with ha2 hb2
  · rw [min_eq_right (by omega), max_eq_left (by omega),
      min_eq_right (by omega), max_eq_left (by omega)]
    omega
  · rw [min_eq_right (by omega), max_eq_left (by omega),
      min_eq_left (by omega), max_eq_right (by omega)]
    omega
  · rw [min_eq_left (by omega), max_eq_right (by omega),
      min_eq_right (by omega), max_eq_left (by omega)]
    omega
  · rw [min_eq_left (by omega), max_eq_right (by omega),
      min_eq_left (by omega), max_eq_right (by omega)]
    omega

private lemma rotate_preserves_crosses {n j : ℕ} {a b : Diag}
    (ha : a ∈ diagonals n) (hb : b ∈ diagonals n) :
    crosses (rotate n j a) (rotate n j b) ↔ crosses a b := by
  induction j with
  | zero => rw [rotate_zero ha, rotate_zero hb]
  | succ j ih =>
    rw [show j + 1 = 1 + j by omega, ← rotate_add, ← rotate_add,
      rotate_one_preserves_crosses (rotate_mem_diagonals ha) (rotate_mem_diagonals hb), ih]

/-! ### Part 2: Counting diagonals, noncrossing pairs, and configs -/

private lemma two_mul_card_diagonals {n : ℕ} (hn : 4 < n) :
    2 * (diagonals n).card = n * (n - 3) := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter fun p =>
      p.1 ≠ p.2 ∧ (p.1 + 1) % n ≠ p.2 ∧ (p.2 + 1) % n ≠ p.1
  have hS_card : S.card = n * (n - 3) := by
    have hsplit : S = (Finset.range n).biUnion fun a =>
        ((Finset.range n).filter fun b => a ≠ b ∧ (a + 1) % n ≠ b ∧ (b + 1) % n ≠ a).image
          fun b => (a, b) := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, h1, h2, h3⟩
        exact ⟨a, ha, b, ⟨hb, h1, h2, h3⟩, rfl, rfl⟩
      · rintro ⟨a', ha', b', ⟨hb', h1, h2, h3⟩, rfl, rfl⟩
        exact ⟨⟨ha', hb'⟩, h1, h2, h3⟩
    rw [hsplit, Finset.card_biUnion]
    · have heach : ∀ a ∈ Finset.range n,
          (((Finset.range n).filter fun b => a ≠ b ∧ (a + 1) % n ≠ b ∧ (b + 1) % n ≠ a).image
            fun b => (a, b)).card = n - 3 := by
        intro a ha
        have ha_lt : a < n := Finset.mem_range.mp ha
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        let bad : Finset ℕ := {a, (a + 1) % n, (a + n - 1) % n}
        have hfilt_eq :
            ((Finset.range n).filter fun b => a ≠ b ∧ (a + 1) % n ≠ b ∧ (b + 1) % n ≠ a) =
              Finset.range n \ bad := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, bad,
            Finset.mem_insert, Finset.mem_singleton, not_or]
          refine and_congr_right fun hb => ?_
          have hbad3 : (b + 1) % n = a ↔ b = (a + n - 1) % n := by
            by_cases ha0 : a = 0
            · subst ha0
              have : (0 + n - 1) % n = n - 1 := by
                simp only [zero_add]
                exact Nat.mod_eq_of_lt (by omega)
              rw [this]
              by_cases hb1 : b + 1 = n
              · simp [hb1]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have : (a + n - 1) % n = a - 1 := by
                rw [show a + n - 1 = (a - 1) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [this]
              by_cases hb1 : b + 1 = n
              · rw [hb1, Nat.mod_self]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
          tauto
        rw [hfilt_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr, Finset.card_range]
        · have hbad_card : bad.card = 3 := by
            have h12 : a ≠ (a + 1) % n := by
              by_cases h : a + 1 = n
              · rw [h, Nat.mod_self]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
            have h13 : a ≠ (a + n - 1) % n := by
              by_cases h : a = 0
              · subst h; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · rw [show a + n - 1 = (a - 1) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]; omega
            have h23 : (a + 1) % n ≠ (a + n - 1) % n := by
              by_cases h1 : a + 1 = n
              · rw [h1, Nat.mod_self, show a + n - 1 = (a - 1) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]
                by_cases h2 : a = 0
                · subst h2; rw [Nat.mod_eq_of_lt (by omega)]; omega
                · rw [show a + n - 1 = (a - 1) + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]; omega
            simp [bad, h12, h13, h23]
          rw [hbad_card]
        · intro x hx
          simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;>
            exact Finset.mem_range.mpr (by first | exact ha_lt | exact Nat.mod_lt _ (by omega))
      rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro a1 _ a2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Partition S into {p.1 < p.2} (= diagonals n) and {p.2 < p.1} (= swap of diagonals n)
  have hS_split : S = diagonals n ∪ (diagonals n).image Prod.swap := by
    ext ⟨a, b⟩
    simp only [S, Finset.mem_union, mem_diagonals_iff, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨ha, hb⟩, hne, h1, h2⟩
      rcases lt_or_gt_of_ne hne with hab | hba
      · left
        refine ⟨ha, hb, ?_, ?_⟩
        · by_contra hle; apply h1; rw [show a + 1 = b by omega, Nat.mod_eq_of_lt hb]
        · by_contra hle; apply h2
          rw [show b + 1 = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      · right
        refine ⟨(b, a), ⟨hb, ha, ?_, ?_⟩, rfl⟩
        · by_contra hle; apply h2; rw [show b + 1 = a by omega, Nat.mod_eq_of_lt ha]
        · by_contra hle; apply h1
          rw [show a + 1 = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    · rintro (⟨ha, hb, h1, h2⟩ | ⟨⟨b', a'⟩, ⟨hb', ha', h1, h2⟩, heq⟩)
      · refine ⟨⟨ha, hb⟩, by omega, ?_, ?_⟩
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hbn : b + 1 = n
          · rw [hbn, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨⟨ha', hb'⟩, by omega, ?_, ?_⟩
        · by_cases han : a' + 1 = n
          · rw [han, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hdisj : Disjoint (diagonals n) ((diagonals n).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
    rw [mem_diagonals_iff] at hp1 hq
    dsimp at hp1; omega
  rw [hS_split, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective] at hS_card
  omega

private def ncPairs (n : ℕ) : Finset (Finset Diag) :=
  ((diagonals n).powersetCard 2).filter fun ds => ∀ a ∈ ds, ∀ b ∈ ds, ¬ crosses a b

private lemma card_crossing_pairs {n : ℕ} (_hn : 4 < n) :
    (((diagonals n).powersetCard 2).filter fun ds =>
      ¬ ∀ a ∈ ds, ∀ b ∈ ds, ¬ crosses a b).card = n.choose 4 := by
  conv_rhs => rw [← Finset.card_range n, ← Finset.card_powersetCard 4 (Finset.range n)]
  refine Finset.card_bij
    (fun ds _ => ds.biUnion fun d => ({d.1, d.2} : Finset ℕ)) ?_ ?_ ?_
  · intro ds hds
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hds
    rcases hds with ⟨⟨hsub, hcard2⟩, hcr⟩
    obtain ⟨d1, d2, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
    have hd1 : d1 ∈ diagonals n := hsub (by simp)
    have hd2 : d2 ∈ diagonals n := hsub (by simp)
    rw [mem_diagonals_iff] at hd1 hd2
    have hcr12 : crosses d1 d2 := by
      push Not at hcr
      rcases hcr with ⟨a, ha, b, hb, hab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · unfold crosses at hab; omega
      · exact hab
      · unfold crosses at hab ⊢; tauto
      · unfold crosses at hab; omega
    rw [Finset.mem_powersetCard]
    have hunion : ({d1, d2} : Finset Diag).biUnion (fun d => ({d.1, d.2} : Finset ℕ)) =
        {d1.1, d1.2, d2.1, d2.2} := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left]
      tauto
    rw [hunion]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_range.mpr (by first | exact hd1.1 | exact hd1.2.1 | exact hd2.1 | exact hd2.2.1)
    · unfold crosses at hcr12
      rcases hcr12 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        simp [show d1.1 ≠ d1.2 by omega, show d1.1 ≠ d2.1 by omega, show d1.1 ≠ d2.2 by omega,
          show d1.2 ≠ d2.1 by omega, show d1.2 ≠ d2.2 by omega, show d2.1 ≠ d2.2 by omega]
  · -- Injective: from 4 sorted vertices x0 < x1 < x2 < x3, the unique crossing pair is {(x0,x2), (x1,x3)}!
    intro ds1 hds1 ds2 hds2 heq
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hds1 hds2
    obtain ⟨a1, b1, hne1, rfl⟩ := Finset.card_eq_two.mp hds1.1.2
    obtain ⟨a2, b2, hne2, rfl⟩ := Finset.card_eq_two.mp hds2.1.2
    have hcr1 : crosses a1 b1 := by
      have h := hds1.2; push Not at h
      rcases h with ⟨x, hx, y, hy, hxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · unfold crosses at hxy; omega
      · exact hxy
      · unfold crosses at hxy ⊢; tauto
      · unfold crosses at hxy; omega
    have hcr2 : crosses a2 b2 := by
      have h := hds2.2; push Not at h
      rcases h with ⟨x, hx, y, hy, hxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · unfold crosses at hxy; omega
      · exact hxy
      · unfold crosses at hxy ⊢; tauto
      · unfold crosses at hxy; omega
    -- Helper: if {x0,x1,x2,x3} = {y0,y1,y2,y3} with x0<x1<x2<x3 and y0<y1<y2<y3 then x_i = y_i!
    have hsort4 : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : ℕ,
        x0 < x1 → x1 < x2 → x2 < x3 → y0 < y1 → y1 < y2 → y2 < y3 →
        ({x0, x1, x2, x3} : Finset ℕ) = {y0, y1, y2, y3} →
        x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 := by
      intro x0 x1 x2 x3 y0 y1 y2 y3 hx01 hx12 hx23 hy01 hy12 hy23 hset
      have hmem : ∀ z, (z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3) ↔ (z = y0 ∨ z = y1 ∨ z = y2 ∨ z = y3) := by
        intro z; simpa [Finset.ext_iff] using congrArg (fun S : Finset ℕ => z ∈ S) hset
      have h0 : x0 = y0 := by
        have hx := (hmem x0).mp (Or.inl rfl)
        have hy := (hmem y0).mpr (Or.inl rfl)
        omega
      have h3 : x3 = y3 := by
        have hx := (hmem x3).mp (Or.inr (Or.inr (Or.inr rfl)))
        have hy := (hmem y3).mpr (Or.inr (Or.inr (Or.inr rfl)))
        omega
      have h1 : x1 = y1 := by
        have hx := (hmem x1).mp (Or.inr (Or.inl rfl))
        have hy := (hmem y1).mpr (Or.inr (Or.inl rfl))
        omega
      have h2 : x2 = y2 := by
        have hx := (hmem x2).mp (Or.inr (Or.inr (Or.inl rfl)))
        have hy := (hmem y2).mpr (Or.inr (Or.inr (Or.inl rfl)))
        omega
      exact ⟨h0, h1, h2, h3⟩
    have hset1 : ({a1, b1} : Finset Diag).biUnion (fun d => ({d.1, d.2} : Finset ℕ)) =
        {a1.1, a1.2, b1.1, b1.2} := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left]
      tauto
    have hset2 : ({a2, b2} : Finset Diag).biUnion (fun d => ({d.1, d.2} : Finset ℕ)) =
        {a2.1, a2.2, b2.1, b2.2} := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left]
      tauto
    have hset : ({a1.1, a1.2, b1.1, b1.2} : Finset ℕ) = {a2.1, a2.2, b2.1, b2.2} := by
      rw [← hset1, ← hset2, heq]
    have hpermA : ∀ w x y z : ℕ, ({w, x, y, z} : Finset ℕ) = {w, y, x, z} := by
      intro w x y z; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hpermB : ∀ w x y z : ℕ, ({w, x, y, z} : Finset ℕ) = {y, w, z, x} := by
      intro w x y z; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    unfold crosses at hcr1 hcr2
    rcases hcr1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases hcr2 with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · have hs : ({a1.1, b1.1, a1.2, b1.2} : Finset ℕ) = {a2.1, b2.1, a2.2, b2.2} := by
        rw [← hpermA, hset, hpermA]
      obtain ⟨e0, e1, e2, e3⟩ := hsort4 _ _ _ _ _ _ _ _ h1 h2 h3 g1 g2 g3 hs
      have ha : a1 = a2 := Prod.ext e0 e2
      have hb : b1 = b2 := Prod.ext e1 e3
      rw [ha, hb]
    · have hs : ({a1.1, b1.1, a1.2, b1.2} : Finset ℕ) = {b2.1, a2.1, b2.2, a2.2} := by
        rw [← hpermA, hset, hpermB]
      obtain ⟨e0, e1, e2, e3⟩ := hsort4 _ _ _ _ _ _ _ _ h1 h2 h3 g1 g2 g3 hs
      have ha : a1 = b2 := Prod.ext e0 e2
      have hb : b1 = a2 := Prod.ext e1 e3
      rw [ha, hb, Finset.pair_comm]
    · have hs : ({b1.1, a1.1, b1.2, a1.2} : Finset ℕ) = {a2.1, b2.1, a2.2, b2.2} := by
        rw [← hpermB, hset, hpermA]
      obtain ⟨e0, e1, e2, e3⟩ := hsort4 _ _ _ _ _ _ _ _ h1 h2 h3 g1 g2 g3 hs
      have hb : b1 = a2 := Prod.ext e0 e2
      have ha : a1 = b2 := Prod.ext e1 e3
      rw [ha, hb, Finset.pair_comm]
    · have hs : ({b1.1, a1.1, b1.2, a1.2} : Finset ℕ) = {b2.1, a2.1, b2.2, a2.2} := by
        rw [← hpermB, hset, hpermB]
      obtain ⟨e0, e1, e2, e3⟩ := hsort4 _ _ _ _ _ _ _ _ h1 h2 h3 g1 g2 g3 hs
      have hb : b1 = b2 := Prod.ext e0 e2
      have ha : a1 = a2 := Prod.ext e1 e3
      rw [ha, hb]
  · -- Surjective: given S ⊆ range n of card 4, sort it x0 < x1 < x2 < x3 and take {(x0,x2),(x1,x3)}
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rcases hS with ⟨hSsub, hScard⟩
    let e := S.orderEmbOfFin hScard
    let x0 := e 0; let x1 := e 1; let x2 := e 2; let x3 := e 3
    have hx01 : x0 < x1 := e.strictMono (by decide)
    have hx12 : x1 < x2 := e.strictMono (by decide)
    have hx23 : x2 < x3 := e.strictMono (by decide)
    have hx3_lt : x3 < n := Finset.mem_range.mp (hSsub (Finset.orderEmbOfFin_mem S hScard 3))
    let d1 : Diag := (x0, x2)
    let d2 : Diag := (x1, x3)
    have hd1 : d1 ∈ diagonals n := by
      rw [mem_diagonals_iff]; dsimp [d1]; omega
    have hd2 : d2 ∈ diagonals n := by
      rw [mem_diagonals_iff]; dsimp [d2]; omega
    have hne : d1 ≠ d2 := by intro h; have := (Prod.mk.inj h).1; omega
    refine ⟨{d1, d2}, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, Finset.card_pair hne⟩, ?_⟩
      · intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> assumption
      · intro hall
        exact hall d1 (by simp) d2 (by simp) (Or.inl ⟨hx01, hx12, hx23⟩)
    · ext y
      have hmemS : y ∈ S ↔ ∃ i : Fin 4, e i = y := by
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hScard, Set.mem_range]
      rw [hmemS]
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, d1, d2]
      constructor
      · rintro ⟨d, (rfl | rfl), (rfl | rfl)⟩
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨(x0, x2), Or.inl rfl, Or.inl rfl⟩
        · exact ⟨(x1, x3), Or.inr rfl, Or.inl rfl⟩
        · exact ⟨(x0, x2), Or.inl rfl, Or.inr rfl⟩
        · exact ⟨(x1, x3), Or.inr rfl, Or.inr rfl⟩

private lemma four_mul_card_configs {n : ℕ} (hn : 4 < n) :
    4 * (configs n).card = n * (n - 3) * (n - 4) * (n + 1) := by
  have hnc_sum :
      (ncPairs n).card +
        (((diagonals n).powersetCard 2).filter fun ds =>
          ¬ ∀ a ∈ ds, ∀ b ∈ ds, ¬ crosses a b).card =
        (diagonals n).card.choose 2 := by
    unfold ncPairs
    rw [Finset.card_filter_add_card_filter_not, Finset.card_powersetCard]
  rw [card_crossing_pairs hn] at hnc_sum
  have hcfg : (configs n).card = 3 * (ncPairs n).card := by
    have hbi :
        configs n =
          (ncPairs n).biUnion
            (fun ds => insert (ds, none) (ds.image fun d => (ds, some d))) := by
      ext c
      unfold configs ncPairs
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨ds, hds, hc⟩
        split_ifs at hc with h
        · exact ⟨ds, ⟨hds, h⟩, hc⟩
        · exact absurd hc (Finset.notMem_empty _)
      · rintro ⟨ds, ⟨hds, h⟩, hc⟩
        refine ⟨ds, hds, ?_⟩
        rw [if_pos h]
        exact hc
    rw [hbi, Finset.card_biUnion]
    · have heach : ∀ ds ∈ ncPairs n,
          (insert (ds, (none : Option Diag)) (ds.image fun d => (ds, some d))).card = 3 := by
        intro ds hds
        have hcard2 : ds.card = 2 := by
          unfold ncPairs at hds
          exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hds).1).2
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj (Prod.mk.inj h).2), hcard2]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro ds1 _ ds2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_insert, Finset.mem_image] at hc1 hc2
      rcases hc1 with rfl | ⟨_, _, rfl⟩ <;> rcases hc2 with h | ⟨_, _, h⟩
      · exact hne (Prod.mk.inj h).1
      · exact hne (Prod.mk.inj h).1.symm
      · exact hne (Prod.mk.inj h).1
      · exact hne (Prod.mk.inj h).1.symm
  set D := (diagonals n).card
  have h2D : 2 * D = n * (n - 3) := two_mul_card_diagonals hn
  have hch2 : 2 * D.choose 2 = D * (D - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self D).two_dvd
  have hch4 : 24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n 4
    have h2 : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    rw [h2, show Nat.factorial 4 = 24 by decide] at h1
    exact h1.symm
  have hDpos : 1 ≤ D := by
    have : 2 ≤ n - 3 := by omega
    nlinarith
  have h8 : 8 * D.choose 2 = n * (n - 3) * (n * (n - 3) - 2) := by
    have h1 : 4 * (2 * D.choose 2) = 2 * D * (2 * D - 2) := by
      rw [hch2]; zify [hDpos, show 2 ≤ 2 * D by omega]; ring
    rw [h2D] at h1
    linarith
  have h24 : 24 * (ncPairs n).card = 2 * n * (n - 3) * (n - 4) * (n + 1) := by
    have h1 : 24 * (ncPairs n).card + 24 * n.choose 4 = 3 * (8 * D.choose 2) := by linarith
    rw [hch4, h8] at h1
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn3 : 3 ≤ n := by omega
    have hn4 : 4 ≤ n := by omega
    have h2le : 2 ≤ n * (n - 3) := by nlinarith
    zify [hn1, hn2, hn3, hn4, h2le] at h1 ⊢
    linarith
  have h4cfg : 2 * (4 * (configs n).card) = 24 * (ncPairs n).card := by rw [hcfg]; ring
  linarith

/-! ### Part 3: Rotation action on `configs n`, fixed points, and Burnside double counting -/

private def act (n j : ℕ) (c : Config) : Config :=
  (c.1.image (rotate n j), c.2.map (rotate n j))

private lemma act_mem_configs {n j : ℕ} {c : Config} (hc : c ∈ configs n) :
    act n j c ∈ configs n := by
  unfold configs at hc ⊢
  rcases Finset.mem_biUnion.mp hc with ⟨ds, hds, hc_in⟩
  split_ifs at hc_in with hnc
  · have hds_sub : ds ⊆ diagonals n := (Finset.mem_powersetCard.mp hds).1
    have hds_card : ds.card = 2 := (Finset.mem_powersetCard.mp hds).2
    let ds' := ds.image (rotate n j)
    have hds'_mem : ds' ∈ (diagonals n).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro d' hd'
        rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
        exact rotate_mem_diagonals (hds_sub hd)
      · rw [Finset.card_image_of_injOn (fun d1 hd1 d2 hd2 h =>
          rotate_inj (hds_sub hd1) (hds_sub hd2) h), hds_card]
    have hnc' : ∀ a ∈ ds', ∀ b ∈ ds', ¬ crosses a b := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨a0, ha0, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b0, hb0, rfl⟩
      rw [rotate_preserves_crosses (hds_sub ha0) (hds_sub hb0)]
      exact hnc a0 ha0 b0 hb0
    refine Finset.mem_biUnion.mpr ⟨ds', hds'_mem, ?_⟩
    rw [if_pos hnc']
    simp only [Finset.mem_insert, Finset.mem_image] at hc_in ⊢
    rcases hc_in with rfl | ⟨d, hd, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rotate n j d, Finset.mem_image_of_mem _ hd, rfl⟩
  · exact absurd hc_in (Finset.notMem_empty _)

private lemma act_zero {n : ℕ} {c : Config} (hc : c ∈ configs n) :
    act n 0 c = c := by
  unfold configs at hc
  rcases Finset.mem_biUnion.mp hc with ⟨ds, hds, hc_in⟩
  split_ifs at hc_in with hnc
  · have hds_sub : ds ⊆ diagonals n := (Finset.mem_powersetCard.mp hds).1
    simp only [Finset.mem_insert, Finset.mem_image] at hc_in
    have hds0 : ds.image (rotate n 0) = ds := by
      ext d; simp only [Finset.mem_image]
      constructor
      · rintro ⟨d0, hd0, rfl⟩; rwa [rotate_zero (hds_sub hd0)]
      · intro hd; exact ⟨d, hd, rotate_zero (hds_sub hd)⟩
    rcases hc_in with rfl | ⟨d, hd, rfl⟩
    · simp [act, hds0]
    · simp [act, hds0, rotate_zero (hds_sub hd)]
  · exact absurd hc_in (Finset.notMem_empty _)

private lemma act_add {n j1 j2 : ℕ} {c : Config} :
    act n j1 (act n j2 c) = act n (j1 + j2) c := by
  rcases c with ⟨ds, m⟩
  unfold act
  ext1
  · dsimp only
    rw [Finset.image_image]
    refine Finset.image_congr fun d _ => rotate_add
  · dsimp only
    cases m with
    | none => rfl
    | some d => simp [rotate_add]

private lemma act_mod {n j : ℕ} {c : Config} :
    act n (j % n) c = act n j c := by
  rcases c with ⟨ds, m⟩
  unfold act
  ext1
  · dsimp only; refine Finset.image_congr fun d _ => rotate_mod
  · dsimp only; cases m with | none => rfl | some d => simp [rotate_mod]

private lemma rotate_fix_diag_iff {n j : ℕ} (hn : 4 < n) (hj : j < n)
    {d : Diag} (hd : d ∈ diagonals n) :
    rotate n j d = d ↔ j = 0 ∨ (2 * j = n ∧ d.2 = d.1 + j) := by
  rw [mem_diagonals_iff] at hd
  rcases d with ⟨a, b⟩
  dsimp only at hd ⊢
  constructor
  · intro heq
    unfold rotate at heq
    dsimp only at heq
    have hpair : ({(a + j) % n, (b + j) % n} : Finset ℕ) = {a, b} := by
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hle : (a + j) % n ≤ (b + j) % n
      · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
        rw [h1, h2]
      · rw [min_eq_right (le_of_not_ge hle)] at h1; rw [max_eq_left (le_of_not_ge hle)] at h2
        rw [h1, h2, or_comm]
    have ha_in : (a + j) % n ∈ ({a, b} : Finset ℕ) := by rw [← hpair]; simp
    have hb_in : (b + j) % n ∈ ({a, b} : Finset ℕ) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
    rcases ha_in with haa | hab
    · left
      by_cases hlt : a + j < n
      · rw [Nat.mod_eq_of_lt hlt] at haa; omega
      · rw [show (a + j) % n = a + j - n by
              have : a + j = (a + j - n) + n := by omega
              conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at haa
        omega
    · right
      rcases hb_in with hba | hbb
      · have h1 : (a + j) % n = b := hab
        have h2 : (b + j) % n = a := hba
        have ha_j : a + j = b := by
          by_cases hlt : a + j < n
          · rw [Nat.mod_eq_of_lt hlt] at h1; exact h1
          · rw [show (a + j) % n = a + j - n by
                  have : a + j = (a + j - n) + n := by omega
                  conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at h1
            omega
        have hb_j : b + j = a + n := by
          by_cases hlt : b + j < n
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [show (b + j) % n = b + j - n by
                  have : b + j = (b + j - n) + n := by omega
                  conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at h2
            omega
        omega
      · exfalso
        by_cases hlt : b + j < n
        · rw [Nat.mod_eq_of_lt hlt] at hbb
          have hj0 : j = 0 := by omega
          subst hj0
          rw [add_zero, Nat.mod_eq_of_lt hd.1] at hab
          omega
        · rw [show (b + j) % n = b + j - n by
                have : b + j = (b + j - n) + n := by omega
                conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hbb
          omega
  · rintro (rfl | ⟨h2j, hba⟩)
    · exact rotate_zero (mem_diagonals_iff.mpr hd)
    · unfold rotate
      dsimp only
      have h1 : (a + j) % n = b := by rw [← hba, Nat.mod_eq_of_lt hd.2.1]
      have h2 : (b + j) % n = a := by
        rw [show b + j = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd.1]
      rw [h1, h2, min_eq_right (by omega), max_eq_left (by omega)]

private lemma fix_eq_zero_of_ne {n j : ℕ} (hn : 4 < n) (hj : j < n)
    (hj0 : j ≠ 0) (hjhalf : 2 * j ≠ n) :
    ((configs n).filter fun c => act n j c = c).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hfix
  unfold configs at hc
  rcases Finset.mem_biUnion.mp hc with ⟨ds, hds, hc_in⟩
  split_ifs at hc_in with hnc
  · have hds_sub : ds ⊆ diagonals n := (Finset.mem_powersetCard.mp hds).1
    have hds_card : ds.card = 2 := (Finset.mem_powersetCard.mp hds).2
    have hds_eq : c.1 = ds := by
      simp only [Finset.mem_insert, Finset.mem_image] at hc_in
      rcases hc_in with rfl | ⟨_, _, rfl⟩ <;> rfl
    have hds_fix : ds.image (rotate n j) = ds := by
      have := congrArg Prod.fst hfix
      simpa [act, hds_eq] using this
    obtain ⟨d1, d2, hne, rfl⟩ := Finset.card_eq_two.mp hds_card
    have hd1 : d1 ∈ diagonals n := hds_sub (by simp)
    have hd2 : d2 ∈ diagonals n := hds_sub (by simp)
    have hr1 : rotate n j d1 ∈ ({d1, d2} : Finset Diag) := by
      rw [← hds_fix]; exact Finset.mem_image_of_mem _ (by simp)
    have hr2 : rotate n j d2 ∈ ({d1, d2} : Finset Diag) := by
      rw [← hds_fix]; exact Finset.mem_image_of_mem _ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
    rcases hr1 with h11 | h12
    · have := (rotate_fix_diag_iff hn hj hd1).mp h11
      omega
    · rcases hr2 with h21 | h22
      · -- rotate n j swaps d1 ↔ d2, so rotate n ((2 * j) % n) fixes d1!
        have h2fix : rotate n ((2 * j) % n) d1 = d1 := by
          rw [rotate_mod, show 2 * j = j + j by omega, ← rotate_add, h12, h21]
        have h2mod_lt : (2 * j) % n < n := Nat.mod_lt _ (by omega)
        have h2case := (rotate_fix_diag_iff hn h2mod_lt hd1).mp h2fix
        rcases h2case with h0 | ⟨h4j, hdiam⟩
        · have : 2 * j = n := by
            by_cases hlt : 2 * j < n
            · rw [Nat.mod_eq_of_lt hlt] at h0; omega
            · rw [show (2 * j) % n = 2 * j - n by
                    have : 2 * j = (2 * j - n) + n := by omega
                    conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at h0
              omega
          exact hjhalf this
        · -- Then 2 * ((2*j) % n) = n, so n = 4k and j = k or 3k; d1 and d2 = rotate n j d1 CROSS!
          have hcross : crosses d1 d2 := by
            rw [← h12]
            rw [mem_diagonals_iff] at hd1
            set r := (2 * j) % n
            have hr_eq : d1.2 = d1.1 + r := hdiam
            have hn4r : n = 2 * r := by omega
            -- Either j = r / 2 or j = 3 * (r / 2) (so j + r/2 = n)
            have hj_cases : 2 * j = r ∨ 2 * j = 3 * r := by
              by_cases hlt : 2 * j < n
              · left
                have : r = 2 * j := Nat.mod_eq_of_lt hlt
                omega
              · right
                have : r = 2 * j - n := by
                  dsimp [r]
                  have : 2 * j = (2 * j - n) + n := by omega
                  conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
            unfold rotate crosses
            dsimp only
            rcases hj_cases with hj1 | hj3
            · -- j = r / 2, n = 4 * j, d1.2 = d1.1 + 2 * j
              have h1mod : (d1.1 + j) % n = d1.1 + j := Nat.mod_eq_of_lt (by omega)
              by_cases hwrap : d1.2 + j < n
              · have h2mod : (d1.2 + j) % n = d1.2 + j := Nat.mod_eq_of_lt hwrap
                rw [h1mod, h2mod, min_eq_left (by omega), max_eq_right (by omega)]
                left; omega
              · have h2mod : (d1.2 + j) % n = d1.2 + j - n := by
                  have : d1.2 + j = (d1.2 + j - n) + n := by omega
                  conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1mod, h2mod, min_eq_right (by omega), max_eq_left (by omega)]
                right; omega
            · -- 2 * j = 3 * r, n = 2 * r, so j = n - r/2; d1.1 + j = d1.1 + 3k, d1.2 + j = d1.1 + 5k
              set k := n - j
              have hjk : 4 * k = n := by omega
              have h2mod : (d1.2 + j) % n = d1.2 - k := by
                have : d1.2 + j = (d1.2 - k) + n := by omega
                conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              by_cases hwrap : k ≤ d1.1
              · have h1mod : (d1.1 + j) % n = d1.1 - k := by
                  have : d1.1 + j = (d1.1 - k) + n := by omega
                  conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1mod, h2mod, min_eq_left (by omega), max_eq_right (by omega)]
                right; omega
              · have h1mod : (d1.1 + j) % n = d1.1 + j := Nat.mod_eq_of_lt (by omega)
                rw [h1mod, h2mod, min_eq_right (by omega), max_eq_left (by omega)]
                left; omega
          exact hnc d1 (by simp) d2 (by simp) hcross
      · have := (rotate_fix_diag_iff hn hj hd2).mp h22
        omega
  · exact absurd hc_in (Finset.notMem_empty _)

private lemma four_mul_fix_half {n : ℕ} (hn : 4 < n) (heven : Even n) :
    4 * ((configs n).filter fun c => act n (n / 2) c = c).card = n * (n - 4) := by
  set h := n / 2
  have h2h : 2 * h = n := by rcases heven with ⟨k, rfl⟩; omega
  let nonDiam : Finset Diag := (diagonals n).filter fun d => d.2 ≠ d.1 + h
  have hnonDiam_card : 2 * nonDiam.card = n * (n - 4) := by
    let diams : Finset Diag := (diagonals n).filter fun d => d.2 = d.1 + h
    have hsum : nonDiam.card + diams.card = (diagonals n).card := by
      simpa [nonDiam, diams] using
        Finset.card_filter_add_card_filter_not (s := diagonals n) (p := fun d => d.2 ≠ d.1 + h)
    have hdiams_card : diams.card = h := by
      rw [← Finset.card_range h]
      refine Finset.card_bij (fun d _ => d.1) ?_ ?_ ?_
      · intro d hd
        simp only [diams, Finset.mem_filter, mem_diagonals_iff, Finset.mem_range] at hd ⊢
        omega
      · intro d1 hd1 d2 hd2 heq
        simp only [diams, Finset.mem_filter] at hd1 hd2
        exact Prod.ext heq (by omega)
      · intro a ha
        have halt : a < h := Finset.mem_range.mp ha
        refine ⟨(a, a + h), ?_, rfl⟩
        simp only [diams, Finset.mem_filter, mem_diagonals_iff]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, trivial⟩
    have h2D := two_mul_card_diagonals hn
    have hsum2 : 2 * nonDiam.card + 2 * h = n * (n - 3) := by
      have : 2 * nonDiam.card + 2 * diams.card = 2 * (diagonals n).card := by omega
      rw [hdiams_card, h2D] at this
      exact this
    have hn3 : 3 ≤ n := by omega
    have hn4 : 4 ≤ n := by omega
    zify [hn3, hn4] at hsum2 h2h ⊢
    linarith
  -- Every fixed config c has c = ({d, rotate n h d}, none) for a unique 2-element orbit {d, rotate n h d} in nonDiam!
  have h2fix : 2 * ((configs n).filter fun c => act n h c = c).card = nonDiam.card := by
    let F := (configs n).filter fun c => act n h c = c
    let toF (d : Diag) : Config := ({d, rotate n h d}, none)
    have htoF_mem : ∀ d ∈ nonDiam, toF d ∈ F := by
      intro d hd
      simp only [nonDiam, Finset.mem_filter] at hd
      rcases hd with ⟨hd_diag, hnd⟩
      have hd_rot : rotate n h d ∈ diagonals n := rotate_mem_diagonals hd_diag
      have hne : d ≠ rotate n h d := by
        intro heq
        have := (rotate_fix_diag_iff hn (by omega) hd_diag).mp heq.symm
        omega
      have hrot_inv : rotate n h (rotate n h d) = d := by
        rw [rotate_add, show h + h = n by omega, ← rotate_mod, Nat.mod_self, rotate_zero hd_diag]
      have hnc_d : ¬ crosses d (rotate n h d) := by
        rw [mem_diagonals_iff] at hd_diag
        unfold rotate crosses
        dsimp only
        by_cases h1 : d.1 < h <;> by_cases h2 : d.2 < h
        · have m1 : (d.1 + h) % n = d.1 + h := Nat.mod_eq_of_lt (by omega)
          have m2 : (d.2 + h) % n = d.2 + h := Nat.mod_eq_of_lt (by omega)
          rw [m1, m2, min_eq_left (by omega), max_eq_right (by omega)]; omega
        · have m1 : (d.1 + h) % n = d.1 + h := Nat.mod_eq_of_lt (by omega)
          have m2 : (d.2 + h) % n = d.2 - h := by
            have : d.2 + h = (d.2 - h) + n := by omega
            conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [m1, m2, min_eq_right (by omega), max_eq_left (by omega)]; omega
        · omega
        · have m1 : (d.1 + h) % n = d.1 - h := by
            have : d.1 + h = (d.1 - h) + n := by omega
            conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have m2 : (d.2 + h) % n = d.2 - h := by
            have : d.2 + h = (d.2 - h) + n := by omega
            conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [m1, m2, min_eq_left (by omega), max_eq_right (by omega)]; omega
      simp only [F, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold configs
        refine Finset.mem_biUnion.mpr ⟨{d, rotate n h d}, ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption, Finset.card_pair hne⟩
        · have hnc_all : ∀ a ∈ ({d, rotate n h d} : Finset Diag),
              ∀ b ∈ ({d, rotate n h d} : Finset Diag), ¬ crosses a b := by
            intro a ha b hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · unfold crosses; omega
            · exact hnc_d
            · intro hcr; exact hnc_d (by unfold crosses at hcr ⊢; tauto)
            · unfold crosses; omega
          rw [if_pos hnc_all]
          exact Finset.mem_insert_self _ _
      · unfold act toF
        ext1
        · dsimp only
          ext x
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨y, rfl | rfl, rfl⟩
            · exact Or.inr rfl
            · exact Or.inl hrot_inv
          · rintro (hx | hx)
            · exact ⟨rotate n h d, Or.inr rfl, hrot_inv.trans hx.symm⟩
            · exact ⟨d, Or.inl rfl, hx.symm⟩
        · rfl
    -- Each fiber of toF over F has card exactly 2!
    rw [Finset.card_eq_sum_card_fiberwise htoF_mem]
    have heach : ∀ c ∈ F, (nonDiam.filter fun d => toF d = c).card = 2 := by
      intro c hc
      simp only [F, Finset.mem_filter] at hc
      rcases hc with ⟨hc_cfg, hfix⟩
      unfold configs at hc_cfg
      rcases Finset.mem_biUnion.mp hc_cfg with ⟨ds, hds, hc_in⟩
      split_ifs at hc_in with hnc
      · have hds_sub : ds ⊆ diagonals n := (Finset.mem_powersetCard.mp hds).1
        have hds_card : ds.card = 2 := (Finset.mem_powersetCard.mp hds).2
        obtain ⟨d1, d2, hne, rfl⟩ := Finset.card_eq_two.mp hds_card
        have hd1 : d1 ∈ diagonals n := hds_sub (by simp)
        have hd2 : d2 ∈ diagonals n := hds_sub (by simp)
        have hc1_eq : c.1 = {d1, d2} := by
          simp only [Finset.mem_insert, Finset.mem_image] at hc_in
          rcases hc_in with rfl | ⟨_, _, rfl⟩ <;> rfl
        have hds_fix : ({d1, d2} : Finset Diag).image (rotate n h) = {d1, d2} := by
          have := congrArg Prod.fst hfix
          simpa [act, hc1_eq] using this
        have hno_fix : rotate n h d1 ≠ d1 := by
          intro h11
          have h22 : rotate n h d2 = d2 := by
            have hr2 : rotate n h d2 ∈ ({d1, d2} : Finset Diag) := by
              rw [← hds_fix]; exact Finset.mem_image_of_mem _ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr2
            rcases hr2 with h21 | h22
            · exfalso; exact hne (rotate_inj hd1 hd2 (h11.trans h21.symm))
            · exact h22
          -- Both d1 and d2 are diameters, so they cross!
          have hd1_diam := (rotate_fix_diag_iff hn (by omega) hd1).mp h11
          have hd2_diam := (rotate_fix_diag_iff hn (by omega) hd2).mp h22
          have h1d : d1.2 = d1.1 + h := by omega
          have h2d : d2.2 = d2.1 + h := by omega
          have hcr : crosses d1 d2 := by
            rw [mem_diagonals_iff] at hd1 hd2
            unfold crosses
            have hne1 : d1.1 ≠ d2.1 := fun h => hne (Prod.ext h (by omega))
            rcases lt_or_gt_of_ne hne1 with hlt | hgt
            · left; omega
            · right; omega
          exact hnc d1 (by simp) d2 (by simp) hcr
        have h12 : rotate n h d1 = d2 := by
          have hr1 : rotate n h d1 ∈ ({d1, d2} : Finset Diag) := by
            rw [← hds_fix]; exact Finset.mem_image_of_mem _ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr1
          rcases hr1 with h11 | h12
          · exact absurd h11 hno_fix
          · exact h12
        have h21 : rotate n h d2 = d1 := by
          rw [← h12, rotate_add, show h + h = n by omega, ← rotate_mod, Nat.mod_self,
            rotate_zero hd1]
        have hc2_none : c.2 = none := by
          simp only [Finset.mem_insert, Finset.mem_image] at hc_in
          rcases hc_in with rfl | ⟨d, hd, rfl⟩
          · rfl
          · exfalso
            have hm := congrArg Prod.snd hfix
            simp only [act, Option.map_some, Option.some.injEq] at hm
            simp only [Finset.mem_singleton] at hd
            rcases hd with rfl | rfl
            · exact hno_fix hm
            · exact hne (h21.symm.trans hm)
        have hc_eq : c = ({d1, d2}, none) := Prod.ext hc1_eq hc2_none
        have hd1_nd : d1 ∈ nonDiam := by
          simp only [nonDiam, Finset.mem_filter]
          refine ⟨hd1, fun hdiam => hno_fix ((rotate_fix_diag_iff hn (by omega) hd1).mpr (Or.inr ⟨h2h, hdiam⟩))⟩
        have hd2_nd : d2 ∈ nonDiam := by
          simp only [nonDiam, Finset.mem_filter]
          refine ⟨hd2, fun hdiam => ?_⟩
          have h22 := (rotate_fix_diag_iff hn (by omega) hd2).mpr (Or.inr ⟨h2h, hdiam⟩)
          exact hne (h21.symm.trans h22)
        have hfilt_eq : nonDiam.filter (fun d => toF d = c) = {d1, d2} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hc_eq, toF,
            Prod.mk.injEq, and_true]
          constructor
          · rintro ⟨_, hpair⟩
            have hd_in : d ∈ ({d1, d2} : Finset Diag) := by rw [← hpair]; simp
            simpa using hd_in
          · rintro (rfl | rfl)
            · exact ⟨hd1_nd, by rw [h12]⟩
            · exact ⟨hd2_nd, by rw [h21, Finset.pair_comm]⟩
        rw [hfilt_eq, Finset.card_pair hne]
      · exact absurd hc_in (Finset.notMem_empty _)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma burnside_configs {n : ℕ} (hn : 4 < n) :
    n * ((configs n).image (fun c => (Finset.range n).image (fun j => act n j c))).card =
      ∑ j ∈ Finset.range n, ((configs n).filter fun c => act n j c = c).card := by
  let orb (c : Config) : Finset Config := (Finset.range n).image (fun j => act n j c)
  let stab (c : Config) : Finset ℕ := (Finset.range n).filter (fun j => act n j c = c)
  -- Key property: for c ∈ configs n and c' ∈ orb c, orb c' = orb c and (stab c').card * (orb c).card = n!
  have horb_eq : ∀ c ∈ configs n, ∀ c' ∈ orb c, orb c' = orb c := by
    intro c hc c' hc'
    rcases Finset.mem_image.mp hc' with ⟨j0, hj0, rfl⟩
    ext x
    simp only [orb, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [act_add, ← act_mod]
      exact ⟨(j + j0) % n, Nat.mod_lt _ (by omega), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      let k := (j + n - j0 % n) % n
      refine ⟨k, Nat.mod_lt _ (by omega), ?_⟩
      rw [act_add, ← act_mod]
      have hmod : (k + j0) % n = j := by
        have hj0lt : j0 % n < n := Nat.mod_lt _ (by omega)
        have hme : k + j0 ≡ (j + n - j0 % n) + j0 % n [MOD n] :=
          (Nat.mod_modEq (j + n - j0 % n) n).add (Nat.mod_modEq j0 n).symm
        change (k + j0) % n = j
        rw [hme, show j + n - j0 % n + j0 % n = j + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      rw [hmod]
  have hstab_mul_orb : ∀ c ∈ configs n, (stab c).card * (orb c).card = n := by
    intro c hc
    have hfib : (Finset.range n).card = ∑ x ∈ orb c, ((Finset.range n).filter fun j => act n j c = x).card :=
      Finset.card_eq_sum_card_fiberwise (fun j hj => Finset.mem_image_of_mem _ hj)
    have heach : ∀ x ∈ orb c, ((Finset.range n).filter fun j => act n j c = x).card = (stab c).card := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j0, hj0, rfl⟩
      have hj0_lt : j0 < n := Finset.mem_range.mp hj0
      refine Finset.card_bij (fun j _ => (j + n - j0) % n) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, stab] at hj ⊢
        refine ⟨Nat.mod_lt _ (by omega), ?_⟩
        have h2 := congrArg (act n (n - j0)) hj.2
        rw [act_add, act_add, ← act_mod (j := n - j0 + j), ← act_mod (j := n - j0 + j0),
          show n - j0 + j0 = n by omega, Nat.mod_self, act_zero hc,
          show n - j0 + j = j + n - j0 by omega] at h2
        exact h2
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
        have h1 : (j1 + n - j0) % n = if j0 ≤ j1 then j1 - j0 else j1 + n - j0 := by
          split_ifs with h
          · rw [show j1 + n - j0 = (j1 - j0) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        have h2 : (j2 + n - j0) % n = if j0 ≤ j2 then j2 - j0 else j2 + n - j0 := by
          split_ifs with h
          · rw [show j2 + n - j0 = (j2 - j0) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at heq
        split_ifs at heq <;> omega
      · intro s hs
        simp only [stab, Finset.mem_filter, Finset.mem_range] at hs
        refine ⟨(s + j0) % n, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨Nat.mod_lt _ (by omega), ?_⟩
          rw [act_mod, show s + j0 = j0 + s by omega, ← act_add, hs.2]
        · by_cases hlt : s + j0 < n
          · rw [Nat.mod_eq_of_lt hlt, show s + j0 + n - j0 = s + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hs.1]
          · have hmod : (s + j0) % n = s + j0 - n := by
              have : s + j0 = (s + j0 - n) + n := by omega
              conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show s + j0 - n + n - j0 = s by omega, Nat.mod_eq_of_lt hs.1]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, Finset.card_range] at hfib
    linarith
  -- Double count {(c, j) ∈ configs n ×ˢ range n | act n j c = c}
  have hdouble :
      ∑ j ∈ Finset.range n, ((configs n).filter fun c => act n j c = c).card =
        ∑ c ∈ configs n, (stab c).card := by
    have hL :
        ∑ j ∈ Finset.range n, ((configs n).filter fun c => act n j c = c).card =
          ((configs n ×ˢ Finset.range n).filter fun p => act n p.2 p.1 = p.1).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range n)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      refine Finset.card_bij (fun c _ => (c, j)) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_product] at hc ⊢
        exact ⟨⟨⟨hc.1, hj⟩, hc.2⟩, trivial⟩
      · intro c1 _ c2 _ h; exact (Prod.mk.inj h).1
      · rintro ⟨c, j'⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨⟨hc, _⟩, hact⟩, rfl⟩
        exact ⟨c, Finset.mem_filter.mpr ⟨hc, hact⟩, rfl⟩
    have hR :
        ∑ c ∈ configs n, (stab c).card =
          ((configs n ×ˢ Finset.range n).filter fun p => act n p.2 p.1 = p.1).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := configs n)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
      refine Finset.sum_congr rfl fun c hc => ?_
      refine Finset.card_bij (fun j _ => (c, j)) ?_ ?_ ?_
      · intro j hj
        simp only [stab, Finset.mem_filter, Finset.mem_product] at hj ⊢
        exact ⟨⟨⟨hc, hj.1⟩, hj.2⟩, trivial⟩
      · intro j1 _ j2 _ h; exact (Prod.mk.inj h).2
      · rintro ⟨c', j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨⟨_, hj⟩, hact⟩, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hact⟩, rfl⟩
    rw [hL, hR]
  rw [hdouble]
  -- Group ∑ c ∈ configs n, (stab c).card by O = orb c ∈ (configs n).image orb
  rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (t := (configs n).image orb)
    (fun c hc => Finset.mem_image_of_mem orb hc)]
  have heach_orb : ∀ O ∈ (configs n).image orb,
      ∑ c ∈ (configs n).filter (fun c => orb c = O), (stab c).card = n := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨c0, hc0, rfl⟩
    have hfilt : (configs n).filter (fun c => orb c = orb c0) = orb c0 := by
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hc, heq⟩
        rw [← heq]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), act_zero hc⟩
      · intro hc_orb
        refine ⟨?_, horb_eq c0 hc0 c hc_orb⟩
        rcases Finset.mem_image.mp hc_orb with ⟨j, _, rfl⟩
        exact act_mem_configs hc0
    rw [hfilt]
    have hconst : ∀ c ∈ orb c0, (stab c).card = (stab c0).card := by
      intro c hc
      have hc_cfg : c ∈ configs n := by
        rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
        exact act_mem_configs hc0
      have h1 := hstab_mul_orb c hc_cfg
      have h2 := hstab_mul_orb c0 hc0
      rw [horb_eq c0 hc0 c hc] at h1
      have horb_pos : 0 < (orb c0).card :=
        Finset.card_pos.mpr ⟨c0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), act_zero hc0⟩⟩
      exact Nat.eq_of_mul_eq_mul_right horb_pos (h1.trans h2.symm)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
      hstab_mul_orb c0 hc0]
  rw [Finset.sum_congr rfl heach_orb, Finset.sum_const, smul_eq_mul, mul_comm]

end

end OMA.Proof_oeis_a295622

theorem OMA.solution : type_of% @OMA.S_oeis_a295622.main := by
  intro n hn
  have hburn := OMA.Proof_oeis_a295622.burnside_configs hn
  have hcnt_eq : count n = (((configs n).image (fun c => (Finset.range n).image
      (fun j => OMA.Proof_oeis_a295622.act n j c))).card : ℤ) := rfl
  have hfix0 : ((configs n).filter fun c => OMA.Proof_oeis_a295622.act n 0 c = c).card =
      (configs n).card := by
    congr 1
    rw [Finset.filter_eq_self]
    intro c hc
    exact OMA.Proof_oeis_a295622.act_zero hc
  have h4cfg := OMA.Proof_oeis_a295622.four_mul_card_configs hn
  rcases Nat.even_or_odd n with heven | hodd
  · -- Even n: j = 0 and j = n / 2 survive
    set h := n / 2
    have h2h : 2 * h = n := by rcases heven with ⟨k, rfl⟩; omega
    have hsum :
        ∑ j ∈ Finset.range n,
            ((configs n).filter fun c => OMA.Proof_oeis_a295622.act n j c = c).card =
          (configs n).card +
            ((configs n).filter fun c => OMA.Proof_oeis_a295622.act n h c = c).card := by
      have hmem0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hmemh : h ∈ (Finset.range n).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmemh, hfix0]
      have hzero :
          ∑ j ∈ ((Finset.range n).erase 0).erase h,
              ((configs n).filter fun c => OMA.Proof_oeis_a295622.act n j c = c).card = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hj
        exact OMA.Proof_oeis_a295622.fix_eq_zero_of_ne hn hj.2.2 hj.2.1 (by omega)
      rw [hzero, add_zero]
    rw [hsum] at hburn
    have h4half := OMA.Proof_oeis_a295622.four_mul_fix_half hn heven
    have h4burn : 4 * (n * ((configs n).image (fun c => (Finset.range n).image
        (fun j => OMA.Proof_oeis_a295622.act n j c))).card) =
        n * (n - 3) * (n - 4) * (n + 1) + n * (n - 4) := by
      linarith
    have h8nat : 8 * ((configs n).image (fun c => (Finset.range n).image
        (fun j => OMA.Proof_oeis_a295622.act n j c))).card =
        2 * ((n - 3) * (n - 4) * (n + 1) + (n - 4)) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
      linarith
    rw [hcnt_eq, heven.neg_one_pow]
    have h8int : (8 : ℤ) * (((configs n).image (fun c => (Finset.range n).image
        (fun j => OMA.Proof_oeis_a295622.act n j c))).card : ℤ) =
        2 * (((n - 3 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) * ((n : ℤ) + 1) + ((n - 4 : ℕ) : ℤ)) := by
      exact_mod_cast h8nat
    rw [h8int, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]
    push_cast
    ring
  · -- Odd n: only j = 0 survives
    have hsum :
        ∑ j ∈ Finset.range n,
            ((configs n).filter fun c => OMA.Proof_oeis_a295622.act n j c = c).card =
          (configs n).card := by
      have hmem0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem0, hfix0]
      have hzero :
          ∑ j ∈ (Finset.range n).erase 0,
              ((configs n).filter fun c => OMA.Proof_oeis_a295622.act n j c = c).card = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hj
        have h2ne : 2 * j ≠ n := by rcases hodd with ⟨k, rfl⟩; omega
        exact OMA.Proof_oeis_a295622.fix_eq_zero_of_ne hn hj.2 hj.1 h2ne
      rw [hzero, add_zero]
    rw [hsum] at hburn
    have h8nat : 8 * ((configs n).image (fun c => (Finset.range n).image
        (fun j => OMA.Proof_oeis_a295622.act n j c))).card =
        2 * ((n - 3) * (n - 4) * (n + 1)) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
      linarith
    rw [hcnt_eq, hodd.neg_one_pow]
    have h8int : (8 : ℤ) * (((configs n).image (fun c => (Finset.range n).image
        (fun j => OMA.Proof_oeis_a295622.act n j c))).card : ℤ) =
        2 * (((n - 3 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) * ((n : ℤ) + 1)) := by
      exact_mod_cast h8nat
    rw [h8int, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]
    push_cast
    ring
