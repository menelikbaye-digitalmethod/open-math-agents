import FormalConjectures.ErdosProblems.«35»
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Schnirelmann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 35

The finite estimate uses Petridis's translate argument with an upper cutoff.
An old translate or an overflow blocks new sums after adding another
nonnegative summand. We apply the estimate to the minimum-density prefixes
in Jin's interval proof.

* G. Petridis, New Proofs of Plünnecke-Type Estimates for Product Sets in Groups.
  https://arxiv.org/abs/1101.3507
* R. Jin, Density Versions of Plünnecke Inequality, Section 4.
  https://jinr.people.charleston.edu/research/plunnecke2-revised.pdf

The previous formalization adapted the Apache 2.0 proof by Codex and GPT-5.6 Sol.
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos35.lean
https://www.apache.org/licenses/LICENSE-2.0
-/

open scoped Pointwise Classical
open Finset

namespace OMA.SchnirelmannExpansion

private abbrev cardR (S : Finset ℕ) : ℝ := S.card

private lemma cardR_mono {S T : Finset ℕ} (h : S ⊆ T) : cardR S ≤ cardR T :=
  Nat.cast_le.mpr (card_le_card h)

private lemma cardR_sdiff {S T : Finset ℕ} (h : S ⊆ T) :
    cardR (T \ S) + cardR S = cardR T := by
  simpa only [cardR, Nat.cast_add] using
    congrArg (fun m : ℕ => (m : ℝ)) (card_sdiff_add_card_eq_card h)

private def clip (n : ℕ) (Y : Finset ℕ) : Finset ℕ := Y.filter (· ≤ n)

private lemma mem_clip_add {n z : ℕ} {Y S : Finset ℕ} :
    z ∈ clip n (Y + S) ↔ z ≤ n ∧ ∃ y ∈ Y, ∃ s ∈ S, y + s = z := by
  rw [clip, mem_filter, Finset.mem_add, and_comm]

/-- Points of the base whose translate gives a new point under the cutoff. -/
private def fresh (n c : ℕ) (Y V : Finset ℕ) : Finset ℕ :=
  Y.filter fun y => y + c ≤ n ∧ y + c ∉ V

private lemma card_clip_insert (n c : ℕ) (Y S : Finset ℕ) :
    cardR (clip n (Y + insert c S)) =
      cardR (clip n (Y + S)) + cardR (fresh n c Y (clip n (Y + S))) := by
  have union_eq : clip n (Y + insert c S) = clip n (Y + {c}) ∪ clip n (Y + S) := by
    simp only [insert_eq, Finset.add_union, clip, filter_union]
  have new_eq (V : Finset ℕ) : clip n (Y + {c}) \ V = fresh n c Y V + {c} := by
    ext z
    simp only [mem_sdiff, mem_clip_add, Finset.mem_add, mem_singleton, exists_eq_left,
      fresh, mem_filter]
    constructor
    · rintro ⟨⟨hz, y, hy, rfl⟩, hv⟩
      exact ⟨y, ⟨hy, hz, hv⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hz, hv⟩, rfl⟩
      exact ⟨⟨hz, y, hy, rfl⟩, hv⟩
  unfold cardR
  rw [union_eq, ← card_sdiff_add_card, new_eq, card_add_singleton, Nat.cast_add, add_comm]

/-- A base minimizing the one-step deficit has nonpositive deficit after
taking any union of its translates and clipping at the same cutoff. -/
private lemma translate_bound {n : ℕ} {X B : Finset ℕ} {C : ℝ}
    (hmin : ∀ U ⊆ X, cardR (clip n (X + B)) - C * cardR X ≤
      cardR (clip n (U + B)) - C * cardR U) (S : Finset ℕ) :
    cardR (clip n (X + B + S)) ≤ C * cardR (clip n (X + S)) := by
  induction S using Finset.induction_on with
  | empty => simp [clip, cardR]
  | insert c S _ ih =>
    rw [card_clip_insert, card_clip_insert]
    let D := fresh n c X (clip n (X + S))
    let E := fresh n c (X + B) (clip n (X + B + S))
    change cardR (clip n (X + B + S)) + cardR E ≤
      C * (cardR (clip n (X + S)) + cardR D)
    have hD : D ⊆ X := filter_subset _ _
    have hE : E ⊆ clip n (X + B) := by
      intro z hz
      obtain ⟨hz, hn, _⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨hz, by omega⟩
    -- A sum from an old or overflowing base point cannot give a fresh sum.
    have blocked : clip n ((X \ D) + B) ⊆ clip n (X + B) \ E := by
      intro z hz
      obtain ⟨hzn, x, hx, b, hb, rfl⟩ := mem_clip_add.1 hz
      obtain ⟨hxX, hxD⟩ := mem_sdiff.1 hx
      refine mem_sdiff.2 ⟨mem_clip_add.2 ⟨hzn, x, hxX, b, hb, rfl⟩, ?_⟩
      intro hzE
      obtain ⟨_, hn, hnew⟩ := mem_filter.1 hzE
      have hxOld : x + c ∈ clip n (X + S) := by
        by_contra h
        exact hxD (mem_filter.2 ⟨hxX, by omega, h⟩)
      obtain ⟨_, a, ha, s, hs, he⟩ := mem_clip_add.1 hxOld
      exact hnew (mem_clip_add.2 ⟨hn, a + b, add_mem_add ha hb, s, hs, by omega⟩)
    have hdeficit := hmin (X \ D) sdiff_subset
    rw [← cardR_sdiff hD] at hdeficit
    have hcount := cardR_mono blocked
    have hsplit := cardR_sdiff hE
    linarith

private lemma truncated_plunnecke {n k : ℕ} {X B : Finset ℕ} {C : ℝ}
    (hk : k ≠ 0) (hC : 0 < C)
    (htop : ∀ U ⊆ X, C ^ k * cardR U ≤ cardR (clip n (U + k • B))) :
    C * cardR X ≤ cardR (clip n (X + B)) := by
  by_contra! h
  let deficit (U : Finset ℕ) := cardR (clip n (U + B)) - C * cardR U
  obtain ⟨Y, hY, hmin⟩ := exists_min_image X.powerset deficit ⟨X, mem_powerset_self _⟩
  have hYX := mem_powerset.1 hY
  have hfirst : cardR (clip n (Y + B)) < C * cardR Y := by
    have hle := hmin X (mem_powerset_self _)
    dsimp [deficit] at hle
    linarith
  have htranslate := translate_bound (B := B) (C := C) (X := Y) (n := n)
    (fun U hU => hmin U (mem_powerset.2 (hU.trans hYX)))
  have hpow (j : ℕ) : cardR (clip n (Y + (j + 1) • B)) < C ^ (j + 1) * cardR Y := by
    induction j with
    | zero => simpa using hfirst
    | succ j ih =>
      calc
        _ ≤ C * cardR (clip n (Y + (j + 1) • B)) := by
          rw [show j.succ + 1 = 1 + (j + 1) by omega, add_nsmul, one_nsmul, ← add_assoc]
          exact htranslate ((j + 1) • B)
        _ < _ := by
          rw [pow_succ', mul_assoc]
          exact mul_lt_mul_of_pos_left ih hC
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact (htop Y hYX).not_gt (hpow j)

private noncomputable def basisPart (B : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (· ∈ B)

private lemma mem_basisPart {B : Set ℕ} {n x : ℕ} :
    x ∈ basisPart B n ↔ x ∈ B ∧ x ≤ n := by
  simp [basisPart, and_comm]

private lemma mem_bounded_nsmul {B : Set ℕ} {n k x : ℕ}
    (hx : x ∈ k • B) (hxn : x ≤ n) : x ∈ k • basisPart B n := by
  induction k generalizing x with
  | zero => simpa only [zero_nsmul, Finset.mem_zero, Set.mem_zero] using hx
  | succ k ih =>
    rw [succ_nsmul] at hx ⊢
    obtain ⟨d, hd, b, hb, rfl⟩ := Set.mem_add.1 hx
    exact add_mem_add (ih hd (by omega)) (mem_basisPart.2 ⟨hb, by omega⟩)

private noncomputable def intervalPart (A : Set ℕ) (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter (· ∈ A)

private lemma mem_intervalPart {A : Set ℕ} {a b x : ℕ} :
    x ∈ intervalPart A a b ↔ a < x ∧ x ≤ b ∧ x ∈ A := by
  simp [intervalPart, and_assoc]

private lemma card_intervalPart_split (A : Set ℕ) {a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    cardR (intervalPart A a b) = cardR (intervalPart A a c) + cardR (intervalPart A c b) := by
  have hdis : Disjoint (intervalPart A a c) (intervalPart A c b) :=
    (Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono (filter_subset _ _) (filter_subset _ _)
  unfold cardR
  rw [← Nat.cast_add, ← card_union_of_disjoint hdis]
  simp only [intervalPart, ← filter_union, Finset.Ioc_union_Ioc_eq_Ioc hac hcb]

/-- Apply the truncated estimate when the whole block has no denser suffix. -/
private lemma block_growth {A B : Set ℕ} {k a b : ℕ} (hB : ∀ d, d ∈ k • B)
    (hk : k ≠ 0) {p : ℝ} (hp : 0 < p)
    (hdens : cardR (intervalPart A a b) = p * ((b : ℝ) - a))
    (hprefix : ∀ d, a ≤ d → d ≤ b → p * ((d : ℝ) - a) ≤ cardR (intervalPart A a d)) :
    p ^ (1 - (k : ℝ)⁻¹) * ((b : ℝ) - a) ≤ cardR (intervalPart (A + B) a b) := by
  let C := p ^ (-(k : ℝ)⁻¹)
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hpower : C ^ k = p⁻¹ := by
    dsimp only [C]
    rw [← Real.rpow_mul_natCast hp.le, neg_mul, inv_mul_cancel₀ hkR, Real.rpow_neg_one]
  have htop : ∀ Z ⊆ intervalPart A a b, C ^ k * cardR Z ≤
      cardR (clip b (Z + k • basisPart B b)) := by
    intro Z hZ
    obtain rfl | hne := Z.eq_empty_or_nonempty
    · simp [cardR, clip]
    let m := Z.min' hne
    let d := m - 1
    have hm : a < m ∧ m ≤ b ∧ m ∈ A := mem_intervalPart.1 (hZ (min'_mem Z hne))
    have had : a ≤ d := by dsimp [d]; omega
    have hdb : d ≤ b := by dsimp [d]; omega
    have hsub : Z ⊆ intervalPart A d b := by
      intro z hz
      have hmz : m ≤ z := min'_le Z z hz
      obtain ⟨_, hzb, hzA⟩ := mem_intervalPart.1 (hZ hz)
      exact mem_intervalPart.2 ⟨by dsimp [d]; omega, hzb, hzA⟩
    have hcount : cardR Z ≤ p * ((b : ℝ) - d) := by
      linarith [cardR_mono hsub, card_intervalPart_split A had hdb, hprefix d had hdb]
    have hcover : Ioc d b ⊆ clip b (Z + k • basisPart B b) := by
      intro y hy
      obtain ⟨hdy, hyb⟩ := Finset.mem_Ioc.1 hy
      exact mem_clip_add.2
        ⟨hyb, m, min'_mem Z hne, y - m, mem_bounded_nsmul (hB _) (by omega),
          by dsimp [d] at hdy; omega⟩
    have hcoverCount : (b : ℝ) - d ≤ cardR (clip b (Z + k • basisPart B b)) := by
      simpa only [cardR, Nat.card_Ioc, Nat.cast_sub hdb] using cardR_mono hcover
    rw [hpower, inv_mul_le_iff₀ hp]
    exact hcount.trans (mul_le_mul_of_nonneg_left hcoverCount hp.le)
  have hstep := truncated_plunnecke hk (Real.rpow_pos_of_pos hp _) htop
  have hsub : clip b (intervalPart A a b + basisPart B b) ⊆ intervalPart (A + B) a b := by
    intro y hy
    obtain ⟨hyb, x, hx, z, hz, rfl⟩ := mem_clip_add.1 hy
    obtain ⟨hax, _, hxA⟩ := mem_intervalPart.1 hx
    exact mem_intervalPart.2 ⟨by omega, hyb, Set.add_mem_add hxA (mem_basisPart.1 hz).1⟩
  rw [hdens] at hstep
  rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one, mul_comm p, mul_assoc]
  exact hstep.trans (cardR_mono hsub)

private lemma interval_growth {A B : Set ℕ} {k : ℕ}
    (hB : ∀ d, d ∈ k • B) (hk : k ≠ 0) :
    ∀ (w a b : ℕ) (p : ℝ), b - a = w → a ≤ b → 0 < p →
      (∀ d, a ≤ d → d ≤ b → p * ((d : ℝ) - a) ≤ cardR (intervalPart A a d)) →
      p ^ (1 - (k : ℝ)⁻¹) * ((b : ℝ) - a) ≤ cardR (intervalPart (A + B) a b) := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro a b p hw hab hp hpref
    obtain rfl | hab := hab.eq_or_lt
    · simp [cardR, intervalPart]
    let ratio (d : ℕ) := cardR (intervalPart A a d) / ((d : ℝ) - a)
    obtain ⟨c, hc, hmin⟩ := exists_min_image (Ioc a b) ratio ⟨b, mem_Ioc.2 ⟨hab, le_rfl⟩⟩
    obtain ⟨hac, hcb⟩ := mem_Ioc.1 hc
    let q := ratio c
    have hlen {d : ℕ} (hd : a < d) : 0 < (d : ℝ) - a :=
      sub_pos.2 (Nat.cast_lt.mpr hd)
    have hqc : cardR (intervalPart A a c) = q * ((c : ℝ) - a) :=
      (div_mul_cancel₀ _ (hlen hac).ne').symm
    have hpq : p ≤ q := (le_div_iff₀ (hlen hac)).2 (hpref c hac.le hcb)
    have hq := hp.trans_le hpq
    have hprefix (d : ℕ) (had : a ≤ d) (hdb : d ≤ b) :
        q * ((d : ℝ) - a) ≤ cardR (intervalPart A a d) := by
      obtain rfl | had := had.eq_or_lt
      · simp [intervalPart, cardR]
      exact (le_div_iff₀ (hlen had)).1 (hmin d (mem_Ioc.2 ⟨had, hdb⟩))
    have hfirst := block_growth hB hk hq hqc (fun d had hdc => hprefix d had (hdc.trans hcb))
    have hrest := ih (b - c) (by omega) c b q rfl hcb hq (by
      intro d hcd hdb
      have hd := hprefix d (hac.le.trans hcd) hdb
      rw [card_intervalPart_split A hac.le hcd, hqc] at hd
      linarith)
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast_iff_ne_zero.mpr hk
    have hexp : 0 ≤ 1 - (k : ℝ)⁻¹ := sub_nonneg.mpr ((inv_le_one₀ (by positivity)).2 hk1)
    calc
      _ ≤ q ^ (1 - (k : ℝ)⁻¹) * ((b : ℝ) - a) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hpq hexp)
          (sub_nonneg.mpr (Nat.cast_le.mpr hab.le))
      _ = q ^ (1 - (k : ℝ)⁻¹) * ((c : ℝ) - a) +
          q ^ (1 - (k : ℝ)⁻¹) * ((b : ℝ) - c) := by ring
      _ ≤ _ := by rw [card_intervalPart_split (A + B) hac.le hcb]; exact add_le_add hfirst hrest

end OMA.SchnirelmannExpansion

open OMA.SchnirelmannExpansion in
theorem OMA.solution : type_of% @Erdos35.erdos_35.variants.plunnecke := by
  intro B k _ hB A hA
  have hk : k ≠ 0 := by
    rintro rfl
    simpa [zero_nsmul] using hB 1
  rw [le_schnirelmannDensity_iff]
  intro n hn
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).2
  simpa [intervalPart, cardR] using
    interval_growth hB hk n 0 n (schnirelmannDensity A) (Nat.sub_zero _) (Nat.zero_le _) hA
      (fun d _ _ => by
        simpa [intervalPart, cardR] using (schnirelmannDensity_mul_le_card_filter (A := A) (n := d)))
