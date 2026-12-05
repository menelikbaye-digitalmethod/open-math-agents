import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1
import Mathlib

/-!
# Finite affine sampling (step `H2`)

Write `N = 2 ^ n`, `M = 2 ^ m`, `T_j(B)` for the number of pairs `(x, d)`, `d ∈ [1, N]`, with
`x, x + d, …, x + (j - 1) d ∈ B` and `L(B)` for those with `x + j d ∈ B` as well. Suppose `T_j(B) ≤ N² A` for
every `B ⊆ [1, N]` without a progression of `j + 1` terms. Then every `S ⊆ [1, M]` has
`T_j(S) ≤ 64 j³ (M² A + N² L(S))`.

Proof. *Deletion.* Removing the first term of every long progression of `B ⊆ [1, N]` leaves a set without
long progressions, and every removed point lies in at most `j N` short progressions, so
`T_j(B) ≤ N² A + j N L(B)` (`deletion`).

*Sampling.* Take a prime `2 M < p ≤ 4 M` and, for `u = (a, b)` with `b ≠ 0` in `ZMod p`,
`B_u = {y ∈ [1, N] : a + y b ∈ S mod p}`. With `q = N / j`, every `(x, d) ∈ [1, q]²` and every short
progression `(x', d')` of `S` give `u = (x' - x b, b)`, `b = d' / d`, such that `(x, d)` is a short
progression of `B_u`; this is injective, so `q² T_j(S) ≤ ∑_u T_j(B_u)` (`lower`). Conversely a long
progression `(x, d)` of `B_u` gives `s_0, …, s_j ∈ S` with `s_i ≡ a + (x + i d) b`; the second differences
vanish mod `p` and are smaller than `p`, so the `s_i` form an integer progression, increasing or
decreasing, and `u` is determined by `(x, d)`, that progression and its direction:
`∑_u L(B_u) ≤ 2 N² L(S)` (`upper`). Summing the deletion bound over the at most `p² ≤ 16 M²` values of `u`
gives `q² T_j(S) ≤ 16 M² N² A + 2 j N³ L(S)`, and `N ≤ 2 j q`.
-/

namespace E142Sample

open Finset

/-- Progressions `(x, d)` of `j` terms in `B` with `d ∈ [1, N]`. -/
def starts (j N : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ Icc 1 N).filter fun p => ∀ i ∈ range j, p.1 + i * p.2 ∈ B

/-- Those that extend by one more term. -/
def longs (j N : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (starts j N B).filter fun p => p.1 + j * p.2 ∈ B

lemma mem_starts {j N : ℕ} {B : Finset ℕ} {x d : ℕ} :
    (x, d) ∈ starts j N B ↔ (x ∈ B ∧ 1 ≤ d ∧ d ≤ N) ∧ ∀ i, i < j → x + i * d ∈ B := by
  simp only [starts, mem_filter, mem_product, mem_Icc, mem_range]

lemma mem_longs {j N : ℕ} {B : Finset ℕ} {x d : ℕ} :
    (x, d) ∈ longs j N B ↔
      ((x ∈ B ∧ 1 ≤ d ∧ d ≤ N) ∧ ∀ i, i < j → x + i * d ∈ B) ∧ x + j * d ∈ B := by
  simp only [longs, mem_filter, mem_starts]

/-- Deleting the first term of every long progression. -/
lemma deletion (j N : ℕ) (hj : 1 ≤ j) (A : ℝ)
    (hyp : ∀ B : Finset ℕ, B ⊆ Icc 1 N → (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      ((starts j N B).card : ℝ) ≤ (N : ℝ) ^ 2 * A)
    (B : Finset ℕ) (hB : B ⊆ Icc 1 N) :
    ((starts j N B).card : ℝ) ≤
      (N : ℝ) ^ 2 * A + (j : ℝ) * (N : ℝ) * ((longs j N B).card : ℝ) := by
  classical
  have hDcard : ((longs j N B).image Prod.fst).card ≤ (longs j N B).card := card_image_le
  generalize hD : (longs j N B).image Prod.fst = D at hDcard
  have hfree : ∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B \ D := by
    intro a d hd hall
    have h0 := hall 0 (Nat.zero_le _)
    simp only [zero_mul, add_zero] at h0
    have ha : a ∈ B := (mem_sdiff.mp h0).1
    have ha1 : a + 1 * d ∈ B := (mem_sdiff.mp (hall 1 hj)).1
    have hale := mem_Icc.mp (hB ha)
    have ha1le := mem_Icc.mp (hB ha1)
    have hmem : (a, d) ∈ longs j N B := by
      rw [mem_longs]
      exact ⟨⟨⟨ha, by omega, by omega⟩, fun i hi => (mem_sdiff.mp (hall i hi.le)).1⟩,
        (mem_sdiff.mp (hall j le_rfl)).1⟩
    have haD : a ∈ D := by
      rw [← hD]
      exact mem_image.mpr ⟨(a, d), hmem, rfl⟩
    exact (mem_sdiff.mp h0).2 haD
  have h1 := hyp (B \ D) (sdiff_subset.trans hB) hfree
  have hsub : starts j N B ⊆ starts j N (B \ D) ∪
      ((D ×ˢ range j) ×ˢ Icc 1 N).image
        (fun t : (ℕ × ℕ) × ℕ => (t.1.1 - t.1.2 * t.2, t.2)) := by
    rintro ⟨x, d⟩ hxd
    rw [mem_starts] at hxd
    by_cases hex : ∃ i, i < j ∧ x + i * d ∈ D
    · obtain ⟨i, hi, hiD⟩ := hex
      refine mem_union_right _ (mem_image.mpr ⟨((x + i * d, i), d), ?_, ?_⟩)
      · simp only [mem_product, mem_range, mem_Icc]
        exact ⟨⟨hiD, hi⟩, hxd.1.2⟩
      · simp
    · push Not at hex
      refine mem_union_left _ ?_
      rw [mem_starts]
      have hx0 := hex 0 (by omega)
      simp only [zero_mul, add_zero] at hx0
      exact ⟨⟨mem_sdiff.mpr ⟨hxd.1.1, hx0⟩, hxd.1.2⟩,
        fun i hi => mem_sdiff.mpr ⟨hxd.2 i hi, hex i hi⟩⟩
  have hXcard : (((D ×ˢ range j) ×ˢ Icc 1 N).image
        (fun t : (ℕ × ℕ) × ℕ => (t.1.1 - t.1.2 * t.2, t.2))).card ≤ D.card * j * N := by
    refine le_trans card_image_le ?_
    simp [card_product]
  have hcard : (starts j N B).card ≤ (starts j N (B \ D)).card + j * N * (longs j N B).card := by
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    have h3 : D.card * j * N ≤ j * N * (longs j N B).card := by
      calc D.card * j * N = j * N * D.card := by ring
        _ ≤ j * N * (longs j N B).card := Nat.mul_le_mul_left _ hDcard
    omega
  have hcardR : ((starts j N B).card : ℝ) ≤
      ((starts j N (B \ D)).card : ℝ) + (j : ℝ) * (N : ℝ) * ((longs j N B).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- The preimage of `S` under `y ↦ a + y b` in `ZMod p`, inside `[1, N]`. -/
def pull (p N : ℕ) (S : Finset ℕ) (u : ZMod p × ZMod p) : Finset ℕ :=
  (Icc 1 N).filter fun y => ∃ s ∈ S, u.1 + (y : ZMod p) * u.2 = (s : ZMod p)

lemma mem_pull {p N : ℕ} {S : Finset ℕ} {u : ZMod p × ZMod p} {y : ℕ} :
    y ∈ pull p N S u ↔
      (1 ≤ y ∧ y ≤ N) ∧ ∃ s, s ∈ S ∧ u.1 + (y : ZMod p) * u.2 = (s : ZMod p) := by
  simp only [pull, mem_filter, mem_Icc]

lemma pull_subset (p N : ℕ) (S : Finset ℕ) (u : ZMod p × ZMod p) : pull p N S u ⊆ Icc 1 N :=
  filter_subset _ _

lemma cast_inj_lt {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have h2 := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2

lemma cast_ne_zero {p d : ℕ} (h1 : 1 ≤ d) (h2 : d < p) : (d : ZMod p) ≠ 0 := by
  intro h
  have h3 : (d : ZMod p) = ((0 : ℕ) : ZMod p) := by rw [h, Nat.cast_zero]
  have h4 := cast_inj_lt h2 (by omega) h3
  omega

/-- The dilations: pairs `(a, b)` with `b ≠ 0`. -/
def dil (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  univ.filter fun u => u.2 ≠ 0

/-- The sampling map of the lower bound. -/
def emb (p : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) : Σ _ : ZMod p × ZMod p, ℕ × ℕ :=
  ⟨((t.2.1 : ZMod p) - (t.1.1 : ZMod p) * ((t.2.2 : ZMod p) * ((t.1.2 : ZMod p))⁻¹),
    (t.2.2 : ZMod p) * ((t.1.2 : ZMod p))⁻¹), t.1⟩

lemma lower (p : ℕ) [Fact p.Prime] (j N M q : ℕ) (hj : 1 ≤ j) (hq : j * q ≤ N) (hNp : N < p)
    (hMp : M < p) (S : Finset ℕ) (hS : S ⊆ Icc 1 M) :
    q ^ 2 * (starts j M S).card ≤ ∑ u ∈ dil p, (starts j N (pull p N S u)).card := by
  classical
  rw [← card_sigma]
  have hl : q ^ 2 * (starts j M S).card = ((Icc 1 q ×ˢ Icc 1 q) ×ˢ starts j M S).card := by
    simp [card_product, sq]
  rw [hl]
  have hqN : q ≤ N := le_trans (Nat.le_mul_of_pos_left q hj) hq
  refine card_le_card_of_injOn (emb p) ?_ ?_
  · rintro ⟨⟨x, d⟩, ⟨x', d'⟩⟩ ht
    simp only [mem_coe, mem_product, mem_Icc, mem_starts] at ht
    obtain ⟨⟨⟨hx1, hxq⟩, hd1, hdq⟩, ⟨hx'S, hd'1, hd'M⟩, hall⟩ := ht
    have hd0 : (d : ZMod p) ≠ 0 := cast_ne_zero hd1 (by omega)
    have hd'0 : (d' : ZMod p) ≠ 0 := cast_ne_zero hd'1 (by omega)
    have hdd : (d : ZMod p) * (d : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hd0
    have key : ∀ i, i < j → x + i * d ∈ pull p N S
        ((x' : ZMod p) - (x : ZMod p) * ((d' : ZMod p) * (d : ZMod p)⁻¹),
          (d' : ZMod p) * (d : ZMod p)⁻¹) := by
      intro i hi
      rw [mem_pull]
      have h1 := Nat.mul_le_mul_left i hdq
      have h2 := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at h2
      refine ⟨⟨by omega, by omega⟩, x' + i * d', hall i hi, ?_⟩
      push_cast
      linear_combination (i : ZMod p) * (d' : ZMod p) * hdd
    rw [mem_coe, mem_sigma]
    refine ⟨?_, ?_⟩
    · simp only [emb, dil, mem_filter, mem_univ, true_and]
      exact mul_ne_zero hd'0 (inv_ne_zero hd0)
    · show (x, d) ∈ starts j N (pull p N S _)
      rw [mem_starts]
      have hx0 := key 0 (by omega)
      simp only [zero_mul, add_zero] at hx0
      exact ⟨⟨hx0, hd1, by omega⟩, key⟩
  · rintro ⟨⟨x, d⟩, ⟨x', d'⟩⟩ ht ⟨⟨y, e⟩, ⟨y', e'⟩⟩ ht2 heq
    simp only [mem_coe, mem_product, mem_Icc, mem_starts] at ht ht2
    obtain ⟨⟨⟨hx1, hxq⟩, hd1, hdq⟩, ⟨hx'S, hd'1, hd'M⟩, -⟩ := ht
    obtain ⟨-, ⟨hy'S, he'1, he'M⟩, -⟩ := ht2
    simp only [emb, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨⟨ha, hb⟩, hx, hd⟩ := heq
    subst hx
    subst hd
    have hd0 : (d : ZMod p) ≠ 0 := cast_ne_zero hd1 (by omega)
    have hde : (d' : ZMod p) = (e' : ZMod p) := mul_right_cancel₀ (inv_ne_zero hd0) hb
    have hd'e' : d' = e' := cast_inj_lt (by omega) (by omega) hde
    subst hd'e'
    have hxy : (x' : ZMod p) = (y' : ZMod p) := by linear_combination ha
    have hx'M := (mem_Icc.mp (hS hx'S)).2
    have hy'M := (mem_Icc.mp (hS hy'S)).2
    have hx'y' : x' = y' := cast_inj_lt (by omega) (by omega) hxy
    subst hx'y'
    rfl

/-- The covering map of the upper bound: a pair `(x, d)`, a long progression of `S` and a direction. -/
def cov (p j : ℕ) (t : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool) : Σ _ : ZMod p × ZMod p, ℕ × ℕ :=
  if t.2 = true then
    ⟨((t.1.2.1 : ZMod p) - (t.1.1.1 : ZMod p) * ((t.1.2.2 : ZMod p) * ((t.1.1.2 : ZMod p))⁻¹),
      (t.1.2.2 : ZMod p) * ((t.1.1.2 : ZMod p))⁻¹), t.1.1⟩
  else
    ⟨(((t.1.2.1 : ZMod p) + (j : ZMod p) * (t.1.2.2 : ZMod p)) -
        (t.1.1.1 : ZMod p) * (-(t.1.2.2 : ZMod p) * ((t.1.1.2 : ZMod p))⁻¹),
      -(t.1.2.2 : ZMod p) * ((t.1.1.2 : ZMod p))⁻¹), t.1.1⟩

lemma upper (p : ℕ) [Fact p.Prime] (j N M : ℕ) (hj : 1 ≤ j) (hNp : N < p) (hMp : 2 * M < p)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 M) :
    ∑ u ∈ dil p, (longs j N (pull p N S u)).card ≤ 2 * N ^ 2 * (longs j M S).card := by
  classical
  rw [← card_sigma]
  have hr : 2 * N ^ 2 * (longs j M S).card =
      (((Icc 1 N ×ˢ Icc 1 N) ×ˢ longs j M S) ×ˢ (univ : Finset Bool)).card := by
    simp [card_product, sq]
    ring
  rw [hr]
  refine le_trans (card_le_card ?_) (card_image_le (f := cov p j))
  rintro ⟨⟨a, b⟩, ⟨x, d⟩⟩ hmem
  rw [mem_sigma] at hmem
  obtain ⟨hu, hl⟩ := hmem
  have hb : b ≠ 0 := by simpa [dil] using hu
  rw [mem_longs] at hl
  obtain ⟨⟨⟨hx, hd1, hdN⟩, hlt⟩, hjd⟩ := hl
  have hxN := (mem_pull.mp hx).1
  have hall : ∀ i, i ≤ j → ∃ s, s ∈ S ∧ a + ((x + i * d : ℕ) : ZMod p) * b = (s : ZMod p) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h | h
    · exact (mem_pull.mp (hlt i h)).2
    · subst h
      exact (mem_pull.mp hjd).2
  choose! σ hσS hσ using hall
  have hd0 : (d : ZMod p) ≠ 0 := cast_ne_zero hd1 (by omega)
  have hσM : ∀ i, i ≤ j → 1 ≤ σ i ∧ σ i ≤ M := fun i hi => mem_Icc.mp (hS (hσS i hi))
  have hmid : ∀ i, i + 1 + 1 ≤ j → σ (i + 1 + 1) + σ i = 2 * σ (i + 1) := by
    intro i hi
    have e0 := hσ i (by omega)
    have e1 := hσ (i + 1) (by omega)
    have e2 := hσ (i + 1 + 1) hi
    have b0 := hσM i (by omega)
    have b1 := hσM (i + 1) (by omega)
    have b2 := hσM (i + 1 + 1) hi
    apply cast_inj_lt (p := p) (by omega) (by omega)
    push_cast at e0 e1 e2 ⊢
    linear_combination 2 * e1 - e2 - e0
  have e0 := hσ 0 (Nat.zero_le _)
  have e1 := hσ 1 hj
  push_cast at e0 e1
  have hne : σ 0 ≠ σ 1 := by
    intro h
    rw [h] at e0
    have h3 : (d : ZMod p) * b = 0 := by linear_combination e1 - e0
    exact (mul_ne_zero hd0 hb) h3
  have hM0 := hσM 0 (Nat.zero_le _)
  have hM1 := hσM 1 hj
  rcases Nat.lt_or_gt_of_ne hne with h01 | h01
  · obtain ⟨δ, hδ⟩ : ∃ δ, σ 1 = σ 0 + δ := ⟨σ 1 - σ 0, by omega⟩
    have hstep : ∀ i, i + 1 ≤ j → σ (i + 1) = σ i + δ := by
      intro i
      induction i with
      | zero =>
        intro _
        show σ 1 = σ 0 + δ
        exact hδ
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hmid k hk
        omega
    have hform : ∀ i, i ≤ j → σ i = σ 0 + i * δ := by
      intro i
      induction i with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        rw [hstep k hk, ih (by omega), Nat.succ_mul, add_assoc]
    have hb' : (δ : ZMod p) * (d : ZMod p)⁻¹ = b := by
      rw [mul_inv_eq_iff_eq_mul₀ hd0]
      rw [hδ] at e1
      push_cast at e1
      linear_combination e0 - e1
    have ha' : (σ 0 : ZMod p) - (x : ZMod p) * b = a := by linear_combination -e0
    refine mem_image.mpr ⟨(((x, d), (σ 0, δ)), true), ?_, ?_⟩
    · simp only [mem_product, mem_Icc, mem_univ, and_true, mem_longs]
      refine ⟨⟨hxN, hd1, hdN⟩, ⟨⟨hσS 0 (Nat.zero_le _), by omega, by omega⟩, ?_⟩, ?_⟩
      · intro i hi
        rw [← hform i hi.le]
        exact hσS i hi.le
      · rw [← hform j le_rfl]
        exact hσS j le_rfl
    · simp only [cov, ↓reduceIte, hb', ha']
  · obtain ⟨δ, hδ⟩ : ∃ δ, σ 0 = σ 1 + δ := ⟨σ 0 - σ 1, by omega⟩
    have hstep : ∀ i, i + 1 ≤ j → σ i = σ (i + 1) + δ := by
      intro i
      induction i with
      | zero =>
        intro _
        show σ 0 = σ 1 + δ
        exact hδ
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hmid k hk
        omega
    have hform : ∀ k, k ≤ j → σ (j - k) = σ j + k * δ := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have h1 := hstep (j - (k + 1)) (by omega)
        have h2 : j - (k + 1) + 1 = j - k := by omega
        rw [h2] at h1
        rw [h1, ih (by omega), Nat.succ_mul, add_assoc]
    have h0j := hform j le_rfl
    rw [Nat.sub_self] at h0j
    have hb' : -(δ : ZMod p) * (d : ZMod p)⁻¹ = b := by
      rw [mul_inv_eq_iff_eq_mul₀ hd0]
      rw [hδ] at e0
      push_cast at e0
      linear_combination e0 - e1
    have ha' : ((σ j : ZMod p) + (j : ZMod p) * (δ : ZMod p)) - (x : ZMod p) * b = a := by
      have h3 : (σ 0 : ZMod p) = (σ j : ZMod p) + (j : ZMod p) * (δ : ZMod p) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) h0j
      rw [← h3]
      linear_combination -e0
    refine mem_image.mpr ⟨(((x, d), (σ j, δ)), false), ?_, ?_⟩
    · simp only [mem_product, mem_Icc, mem_univ, and_true, mem_longs]
      refine ⟨⟨hxN, hd1, hdN⟩, ⟨⟨hσS j le_rfl, by omega, by omega⟩, ?_⟩, ?_⟩
      · intro i hi
        rw [← hform i hi.le]
        exact hσS _ (Nat.sub_le _ _)
      · rw [← hform j le_rfl]
        exact hσS _ (Nat.sub_le _ _)
    · simp only [cov, Bool.false_eq_true, ↓reduceIte, hb', ha']

/-- The closing arithmetic. -/
lemma arith (j N M p q T L A : ℝ) (hj : 1 ≤ j) (hN : 1 ≤ N) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hp0 : 0 ≤ p) (hq : 0 ≤ q) (hNq : N ≤ 2 * (j * q))
    (hp : p ≤ 4 * M)
    (h : q ^ 2 * T ≤ p ^ 2 * (N ^ 2 * A) + j * N * (2 * N ^ 2 * L)) :
    T ≤ 64 * j ^ 3 * (M ^ 2 * A + N ^ 2 * L) := by
  have hj0 : 0 ≤ j := by linarith
  have hN0 : 0 < N := by linarith
  have hN2 : 0 < N ^ 2 := pow_pos hN0 2
  have hNA : 0 ≤ N ^ 2 * A := mul_nonneg hN2.le hA
  have s1 : N ^ 2 * T ≤ 4 * j ^ 2 * (q ^ 2 * T) := by
    have h1 : N ^ 2 ≤ (2 * (j * q)) ^ 2 := pow_le_pow_left₀ hN0.le hNq 2
    have h2 := mul_le_mul_of_nonneg_right h1 hT
    calc N ^ 2 * T ≤ (2 * (j * q)) ^ 2 * T := h2
      _ = 4 * j ^ 2 * (q ^ 2 * T) := by ring
  have s2 : p ^ 2 ≤ 16 * M ^ 2 := by
    have h1 : p ^ 2 ≤ (4 * M) ^ 2 := pow_le_pow_left₀ hp0 hp 2
    calc p ^ 2 ≤ (4 * M) ^ 2 := h1
      _ = 16 * M ^ 2 := by ring
  have s3 : N ^ 2 * T ≤ N ^ 2 * (64 * j ^ 2 * M ^ 2 * A + 8 * j ^ 3 * N * L) := by
    have h4 : q ^ 2 * T ≤ 16 * M ^ 2 * (N ^ 2 * A) + j * N * (2 * N ^ 2 * L) := by
      have h5 := mul_le_mul_of_nonneg_right s2 hNA
      linarith
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * j ^ 2)
    calc N ^ 2 * T ≤ 4 * j ^ 2 * (q ^ 2 * T) := s1
      _ ≤ 4 * j ^ 2 * (16 * M ^ 2 * (N ^ 2 * A) + j * N * (2 * N ^ 2 * L)) := h6
      _ = N ^ 2 * (64 * j ^ 2 * M ^ 2 * A + 8 * j ^ 3 * N * L) := by ring
  have s4 : T ≤ 64 * j ^ 2 * M ^ 2 * A + 8 * j ^ 3 * N * L := le_of_mul_le_mul_left s3 hN2
  have hj23 : j ^ 2 ≤ j ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hj (pow_nonneg hj0 2)
    calc j ^ 2 = j ^ 2 * 1 := by ring
      _ ≤ j ^ 2 * j := h1
      _ = j ^ 3 := by ring
  have hMA : 0 ≤ M ^ 2 * A := mul_nonneg (pow_nonneg hM 2) hA
  have t1 : 64 * j ^ 2 * M ^ 2 * A ≤ 64 * j ^ 3 * (M ^ 2 * A) := by
    have h1 := mul_le_mul_of_nonneg_right hj23 hMA
    linarith
  have hj3L : 0 ≤ j ^ 3 * L := mul_nonneg (pow_nonneg hj0 3) hL
  have t2 : 8 * j ^ 3 * N * L ≤ 64 * j ^ 3 * (N ^ 2 * L) := by
    have h1 : N ≤ N ^ 2 := by
      calc N = N * 1 := by ring
        _ ≤ N * N := mul_le_mul_of_nonneg_left hN hN0.le
        _ = N ^ 2 := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 hj3L
    have h3 : 0 ≤ j ^ 3 * L * N ^ 2 := mul_nonneg hj3L hN2.le
    linarith
  calc T ≤ 64 * j ^ 2 * M ^ 2 * A + 8 * j ^ 3 * N * L := s4
    _ ≤ 64 * j ^ 3 * (M ^ 2 * A) + 64 * j ^ 3 * (N ^ 2 * L) := add_le_add t1 t2
    _ = 64 * j ^ 3 * (M ^ 2 * A + N ^ 2 * L) := by ring

lemma core (j N M p : ℕ) [Fact p.Prime] (hj : 3 ≤ j) (hjN : j ≤ N) (hNM : N ≤ M)
    (hlo : 2 * M < p) (hhi : p ≤ 4 * M) (A : ℝ) (hA : 0 ≤ A)
    (hyp : ∀ B : Finset ℕ, B ⊆ Icc 1 N → (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      ((starts j N B).card : ℝ) ≤ (N : ℝ) ^ 2 * A)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 M) :
    ((starts j M S).card : ℝ) ≤
      64 * (j : ℝ) ^ 3 * ((M : ℝ) ^ 2 * A + (N : ℝ) ^ 2 * ((longs j M S).card : ℝ)) := by
  classical
  have hjq : j * (N / j) ≤ N := Nat.mul_div_le N j
  have hq1 : 1 ≤ N / j := (Nat.one_le_div_iff (by omega)).mpr hjN
  have hN2 : N ≤ 2 * (j * (N / j)) := by
    have h1 := Nat.lt_mul_div_succ N (by omega : 0 < j)
    rw [mul_add, mul_one] at h1
    have h2 : j ≤ j * (N / j) := Nat.le_mul_of_pos_right j hq1
    omega
  have hL := lower p j N M (N / j) (by omega) hjq (by omega) (by omega) S hS
  have hU := upper p j N M (by omega) (by omega) hlo S hS
  have hcardU : ((dil p).card : ℝ) ≤ (p : ℝ) ^ 2 := by
    have h1 : (dil p).card ≤ p ^ 2 := by
      calc (dil p).card ≤ (univ : Finset (ZMod p × ZMod p)).card :=
            card_le_card (filter_subset _ _)
        _ = p ^ 2 := by simp [ZMod.card, sq]
    exact_mod_cast h1
  have hLr : ((N / j : ℕ) : ℝ) ^ 2 * ((starts j M S).card : ℝ) ≤
      ∑ u ∈ dil p, ((starts j N (pull p N S u)).card : ℝ) := by
    exact_mod_cast hL
  have hUr : ∑ u ∈ dil p, ((longs j N (pull p N S u)).card : ℝ) ≤
      2 * (N : ℝ) ^ 2 * ((longs j M S).card : ℝ) := by
    exact_mod_cast hU
  have hNA : 0 ≤ (N : ℝ) ^ 2 * A := mul_nonneg (by positivity) hA
  have hsum : ∑ u ∈ dil p, ((starts j N (pull p N S u)).card : ℝ) ≤
      (p : ℝ) ^ 2 * ((N : ℝ) ^ 2 * A) +
        (j : ℝ) * (N : ℝ) * (2 * (N : ℝ) ^ 2 * ((longs j M S).card : ℝ)) := by
    calc ∑ u ∈ dil p, ((starts j N (pull p N S u)).card : ℝ)
        ≤ ∑ u ∈ dil p, ((N : ℝ) ^ 2 * A +
            (j : ℝ) * (N : ℝ) * ((longs j N (pull p N S u)).card : ℝ)) :=
          sum_le_sum fun u _ => deletion j N (by omega) A hyp _ (pull_subset p N S u)
      _ = ((dil p).card : ℝ) * ((N : ℝ) ^ 2 * A) +
            (j : ℝ) * (N : ℝ) * ∑ u ∈ dil p, ((longs j N (pull p N S u)).card : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcardU hNA)
            (mul_le_mul_of_nonneg_left hUr (by positivity))
  refine arith (j : ℝ) (N : ℝ) (M : ℝ) (p : ℝ) ((N / j : ℕ) : ℝ) _ _ A ?_ ?_
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) ?_ ?_ (hLr.trans hsum)
  · exact_mod_cast (by omega : 1 ≤ j)
  · exact_mod_cast (by omega : 1 ≤ N)
  · exact_mod_cast hN2
  · exact_mod_cast hhi

theorem h2_main : ∀ j : ℕ, 3 ≤ j → ∃ C : ℝ, 1 ≤ C ∧
    ∀ n m : ℕ, j ≤ n → n ≤ m → ∀ A : ℝ, 0 ≤ A →
    (∀ B : Finset ℕ, B ⊆ Icc 1 (2 ^ n) →
      (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      (((B ×ˢ Icc 1 (2 ^ n)).filter fun p =>
        ∀ i ∈ range j, p.1 + i * p.2 ∈ B).card : ℝ) ≤ (2 : ℝ) ^ (2 * n) * A) →
    ∀ S : Finset ℕ, S ⊆ Icc 1 (2 ^ m) →
      let starts := (S ×ˢ Icc 1 (2 ^ m)).filter fun p =>
        ∀ i ∈ range j, p.1 + i * p.2 ∈ S
      (starts.card : ℝ) ≤ C * ((2 : ℝ) ^ (2 * m) * A +
        (2 : ℝ) ^ (2 * n) * ((starts.filter fun p => p.1 + j * p.2 ∈ S).card : ℝ)) := by
  intro j hj
  refine ⟨64 * (j : ℝ) ^ 3, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have h2 : (1 : ℝ) ≤ (j : ℝ) ^ 3 := one_le_pow₀ h1
    linarith
  intro n m hjn hnm A hA hyp S hS
  show ((E142Sample.starts j (2 ^ m) S).card : ℝ) ≤ 64 * (j : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * m) * A +
      (2 : ℝ) ^ (2 * n) * ((longs j (2 ^ m) S).card : ℝ))
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (m + 1)) (by positivity)
  haveI : Fact p.Prime := ⟨hp⟩
  have hNM : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hnm
  have hjN : j ≤ 2 ^ n := le_trans hjn (Nat.lt_two_pow_self).le
  have hNr : ((2 ^ n : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * n) := by
    push_cast
    rw [← pow_mul, mul_comm]
  have hMr : ((2 ^ m : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * m) := by
    push_cast
    rw [← pow_mul, mul_comm]
  have hlo' : 2 * 2 ^ m < p := by
    rw [pow_succ] at hlo
    omega
  have hhi' : p ≤ 4 * 2 ^ m := by
    rw [pow_succ] at hhi
    omega
  have hyp' : ∀ B : Finset ℕ, B ⊆ Icc 1 (2 ^ n) →
      (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      ((E142Sample.starts j (2 ^ n) B).card : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ 2 * A := by
    intro B hB hfree
    rw [hNr]
    exact hyp B hB hfree
  rw [← hNr, ← hMr]
  exact core j (2 ^ n) (2 ^ m) p hj hjN hNM hlo' hhi' A hA hyp' S hS

end E142Sample

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1.H2 :=
  E142Sample.h2_main
