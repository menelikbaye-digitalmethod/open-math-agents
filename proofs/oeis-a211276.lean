import OMAStatements.S_oeis_a211276
import Mathlib

namespace OMA.A211276Proof

open OMA.S_oeis_a211276
open PowerSeries

/-! ### Part 1: Combinatorial recurrence for words classified by last letter and `#(11) - #(12)` -/

private def diffSub {n : ℕ} (w : Fin n → Fin 3) : ℤ :=
  (countSub w 0 0 : ℤ) - (countSub w 0 1 : ℤ)

private def cntEnd (n : ℕ) (c : Fin 3) (k : ℤ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 3 =>
    ∃ h : 0 < n, w ⟨n - 1, Nat.sub_lt h one_pos⟩ = c ∧ diffSub w = k)).card

private def cntA (n : ℕ) (k : ℤ) : ℕ := cntEnd n 0 k
private def cntB (n : ℕ) (k : ℤ) : ℕ := cntEnd n 1 k + cntEnd n 2 k

private lemma cntEnd_zero (c : Fin 3) (k : ℤ) : cntEnd 0 c k = 0 := by
  unfold cntEnd
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro w _ ⟨h, _, _⟩
  omega

private lemma cntA_zero (k : ℤ) : cntA 0 k = 0 := cntEnd_zero 0 k
private lemma cntB_zero (k : ℤ) : cntB 0 k = 0 := by simp [cntB, cntEnd_zero]

private lemma a211276_zero : a211276 0 = 1 := by
  unfold a211276 countSub
  decide

private lemma countSub_one (w : Fin 1 → Fin 3) (a b : Fin 3) : countSub w a b = 0 := by
  unfold countSub; simp

private lemma diffSub_one (w : Fin 1 → Fin 3) : diffSub w = 0 := by
  simp [diffSub, countSub_one]

private lemma cntEnd_one (c : Fin 3) (k : ℤ) : cntEnd 1 c k = if k = 0 then 1 else 0 := by
  unfold cntEnd
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have heq : Finset.univ.filter (fun w : Fin 1 → Fin 3 =>
        ∃ h : 0 < 1, w ⟨1 - 1, Nat.sub_lt h one_pos⟩ = c ∧ diffSub w = 0) = {fun _ => c} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, diffSub_one]
      constructor
      · rintro ⟨_, hw, _⟩; funext i; fin_cases i; exact hw
      · rintro rfl; exact ⟨by omega, rfl, trivial⟩
    rw [heq, Finset.card_singleton]
  · rw [if_neg hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro w _ ⟨_, _, h⟩
    rw [diffSub_one] at h; exact hk h.symm

private lemma cntA_one (k : ℤ) : cntA 1 k = if k = 0 then 1 else 0 := cntEnd_one 0 k

private lemma cntB_one (k : ℤ) : cntB 1 k = if k = 0 then 2 else 0 := by
  unfold cntB
  rw [cntEnd_one, cntEnd_one]
  split_ifs <;> rfl

private lemma a211276_succ (n : ℕ) : a211276 (n + 1) = cntA (n + 1) 0 + cntB (n + 1) 0 := by
  unfold a211276 cntA cntB cntEnd
  have hdiff0 : ∀ w : Fin (n + 1) → Fin 3, (countSub w 0 0 = countSub w 0 1) ↔ diffSub w = 0 := by
    intro w; unfold diffSub; omega
  have hdisj01 : Disjoint
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∃ h : 0 < n + 1, w ⟨n + 1 - 1, Nat.sub_lt h one_pos⟩ = 0 ∧ diffSub w = 0))
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∃ h : 0 < n + 1, w ⟨n + 1 - 1, Nat.sub_lt h one_pos⟩ = 1 ∧ diffSub w = 0)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rcases h1.2 with ⟨_, hw1, _⟩; rcases h2.2 with ⟨_, hw2, _⟩
    rw [hw1] at hw2; exact absurd hw2 (by decide)
  have hdisj01_2 : Disjoint
      ((Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∃ h : 0 < n + 1, w ⟨n + 1 - 1, Nat.sub_lt h one_pos⟩ = 0 ∧ diffSub w = 0)) ∪
       (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∃ h : 0 < n + 1, w ⟨n + 1 - 1, Nat.sub_lt h one_pos⟩ = 1 ∧ diffSub w = 0)))
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∃ h : 0 < n + 1, w ⟨n + 1 - 1, Nat.sub_lt h one_pos⟩ = 2 ∧ diffSub w = 0)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2.2 with ⟨_, hw2, _⟩
    rcases h1 with h1 | h1
    · rcases h1.2 with ⟨_, hw1, _⟩; rw [hw1] at hw2; exact absurd hw2 (by decide)
    · rcases h1.2 with ⟨_, hw1, _⟩; rw [hw1] at hw2; exact absurd hw2 (by decide)
  have hunion :
      ((Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∃ h : 0 < n + 1, w ⟨n + 1 - 1, Nat.sub_lt h one_pos⟩ = 0 ∧ diffSub w = 0)) ∪
       (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∃ h : 0 < n + 1, w ⟨n + 1 - 1, Nat.sub_lt h one_pos⟩ = 1 ∧ diffSub w = 0))) ∪
       (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∃ h : 0 < n + 1, w ⟨n + 1 - 1, Nat.sub_lt h one_pos⟩ = 2 ∧ diffSub w = 0)) =
      Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => countSub w 0 0 = countSub w 0 1) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hdiff0]
    constructor
    · rintro ((⟨_, _, hd⟩ | ⟨_, _, hd⟩) | ⟨_, _, hd⟩) <;> exact hd
    · intro hd
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hfin3 (w ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) one_pos⟩) with h | h | h
      · exact Or.inl (Or.inl ⟨Nat.succ_pos n, h, hd⟩)
      · exact Or.inl (Or.inr ⟨Nat.succ_pos n, h, hd⟩)
      · exact Or.inr ⟨Nat.succ_pos n, h, hd⟩
  have hcard := Finset.card_union_of_disjoint hdisj01_2
  rw [Finset.card_union_of_disjoint hdisj01, hunion] at hcard
  omega

/-- Extend a word `w : Fin (n + 1) → Fin 3` by appending `c : Fin 3` at the end. -/
private def snocWord {n : ℕ} (w : Fin (n + 1) → Fin 3) (c : Fin 3) : Fin (n + 2) → Fin 3 :=
  fun i => if h : i.1 < n + 1 then w ⟨i.1, h⟩ else c

private def initWord {n : ℕ} (w : Fin (n + 2) → Fin 3) : Fin (n + 1) → Fin 3 :=
  fun i => w ⟨i.1, by omega⟩

private lemma initWord_snocWord {n : ℕ} (w : Fin (n + 1) → Fin 3) (c : Fin 3) :
    initWord (snocWord w c) = w := by
  funext i; simp [initWord, snocWord, i.2]

private lemma snocWord_initWord {n : ℕ} (w : Fin (n + 2) → Fin 3) :
    snocWord (initWord w) (w ⟨n + 1, by omega⟩) = w := by
  funext i
  unfold snocWord initWord
  split_ifs with h
  · rfl
  · congr 1; exact Fin.ext (by have := i.2; dsimp; omega)

private lemma countSub_snocWord {n : ℕ} (w : Fin (n + 1) → Fin 3) (c a b : Fin 3) :
    countSub (snocWord w c) a b =
      countSub w a b + if w ⟨n, by omega⟩ = a ∧ c = b then 1 else 0 := by
  unfold countSub
  change (Finset.univ.filter (fun i : Fin (n + 1) =>
      snocWord w c ⟨i.1, by omega⟩ = a ∧ snocWord w c ⟨i.1 + 1, by omega⟩ = b)).card =
    (Finset.univ.filter (fun i : Fin n =>
      w ⟨i.1, by omega⟩ = a ∧ w ⟨i.1 + 1, by omega⟩ = b)).card +
    if w ⟨n, by omega⟩ = a ∧ c = b then 1 else 0
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert ⟨n, by omega⟩
        ((Finset.univ : Finset (Fin n)).image (fun i : Fin n => ⟨i.1, by omega⟩)) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases hi : i.1 < n
    · exact Or.inr ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · exact Or.inl (Fin.ext (by have := i.2; dsimp; omega))
  rw [huniv, Finset.filter_insert]
  have hnotmem : (⟨n, by omega⟩ : Fin (n + 1)) ∉
      ((Finset.univ : Finset (Fin n)).image (fun i : Fin n => (⟨i.1, by omega⟩ : Fin (n + 1)))).filter
        (fun i => snocWord w c ⟨i.1, by omega⟩ = a ∧ snocWord w c ⟨i.1 + 1, by omega⟩ = b) := by
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
    rintro ⟨i, hi⟩ _; have := congrArg Fin.val hi; dsimp at this; omega
  have hinj : Function.Injective (fun i : Fin n => (⟨i.1, by omega⟩ : Fin (n + 1))) :=
    fun x y h => Fin.ext (by simpa using congrArg Fin.val h)
  have himg : (((Finset.univ : Finset (Fin n)).image (fun i : Fin n => (⟨i.1, by omega⟩ : Fin (n + 1)))).filter
        (fun i => snocWord w c ⟨i.1, by omega⟩ = a ∧ snocWord w c ⟨i.1 + 1, by omega⟩ = b)).card =
      (Finset.univ.filter (fun i : Fin n => w ⟨i.1, by omega⟩ = a ∧ w ⟨i.1 + 1, by omega⟩ = b)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, snocWord]
    rw [dif_pos (by have := i.2; omega), dif_pos (by have := i.2; omega)]
  have hlast : (snocWord w c ⟨n, by omega⟩ = a ∧ snocWord w c ⟨n + 1, by omega⟩ = b) ↔
      (w ⟨n, by omega⟩ = a ∧ c = b) := by
    simp [snocWord]
  by_cases h : w ⟨n, by omega⟩ = a ∧ c = b
  · rw [if_pos (hlast.mpr h), if_pos h, Finset.card_insert_of_notMem hnotmem, himg]
  · rw [if_neg (fun h' => h (hlast.mp h')), if_neg h, himg, add_zero]

private lemma diffSub_snocWord {n : ℕ} (w : Fin (n + 1) → Fin 3) (c : Fin 3) :
    diffSub (snocWord w c) = diffSub w +
      if w ⟨n, by omega⟩ = 0 then (if c = 0 then 1 else if c = 1 then -1 else 0) else 0 := by
  unfold diffSub
  rw [countSub_snocWord w c 0 0, countSub_snocWord w c 0 1]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hfin3 (w ⟨n, by omega⟩) with h | h | h <;> rcases hfin3 c with rfl | rfl | rfl <;>
    simp [h] <;> omega

private lemma cntEnd_succ_succ (n : ℕ) (c : Fin 3) (k : ℤ) :
    cntEnd (n + 2) c k =
      cntEnd (n + 1) 0 (k - (if c = 0 then 1 else if c = 1 then -1 else 0)) +
      cntEnd (n + 1) 1 k + cntEnd (n + 1) 2 k := by
  let δ : ℤ := if c = 0 then 1 else if c = 1 then -1 else 0
  have hbij : cntEnd (n + 2) c k =
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 =>
        (w ⟨n, by omega⟩ = 0 ∧ diffSub w = k - δ) ∨
        (w ⟨n, by omega⟩ = 1 ∧ diffSub w = k) ∨
        (w ⟨n, by omega⟩ = 2 ∧ diffSub w = k))).card := by
    unfold cntEnd
    refine Finset.card_bij (fun w _ => initWord w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨_, hw_last, hdiff⟩
      have hsnoc : snocWord (initWord w) c = w := by
        rw [← hw_last]; exact snocWord_initWord w
      have hd := diffSub_snocWord (initWord w) c
      rw [hsnoc, hdiff] at hd
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hfin3 (initWord w ⟨n, by omega⟩) with h0 | h0 | h0
      · left; exact ⟨h0, by simp only [h0, ↓reduceIte] at hd; dsimp only [δ]; omega⟩
      · right; left; exact ⟨h0, by simp only [h0, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero] at hd; exact hd.symm⟩
      · right; right; exact ⟨h0, by simp only [h0, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero] at hd; exact hd.symm⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      rcases hw₁ with ⟨_, h1, _⟩; rcases hw₂ with ⟨_, h2, _⟩
      have h1' : w₁ ⟨n + 1, by omega⟩ = c := by simpa using h1
      have h2' : w₂ ⟨n + 1, by omega⟩ = c := by simpa using h2
      rw [← snocWord_initWord w₁, ← snocWord_initWord w₂, heq, h1', h2']
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨snocWord u c, ?_, initWord_snocWord u c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, by simp [snocWord], ?_⟩
      rw [diffSub_snocWord]
      rcases hu with ⟨h0, hd⟩ | ⟨h1, hd⟩ | ⟨h2, hd⟩
      · simp only [h0, ↓reduceIte]; dsimp only [δ] at hd; omega
      · simp only [h1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero]; exact hd
      · simp only [h2, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero]; exact hd
  rw [hbij]
  unfold cntEnd
  simp only [Nat.add_sub_cancel]
  have h1 : Disjoint
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => w ⟨n, by omega⟩ = 0 ∧ diffSub w = k - δ))
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => w ⟨n, by omega⟩ = 1 ∧ diffSub w = k)) := by
    rw [Finset.disjoint_left]; intro w ha hb
    simp only [Finset.mem_filter] at ha hb; rw [ha.2.1] at hb; exact absurd hb.2.1 (by decide)
  have h2 : Disjoint
      ((Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => w ⟨n, by omega⟩ = 0 ∧ diffSub w = k - δ)) ∪
       (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => w ⟨n, by omega⟩ = 1 ∧ diffSub w = k)))
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => w ⟨n, by omega⟩ = 2 ∧ diffSub w = k)) := by
    rw [Finset.disjoint_left]; intro w ha hb
    simp only [Finset.mem_union, Finset.mem_filter] at ha hb
    rcases ha with ha | ha
    · rw [ha.2.1] at hb; exact absurd hb.2.1 (by decide)
    · rw [ha.2.1] at hb; exact absurd hb.2.1 (by decide)
  have hu :
      Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 =>
        (w ⟨n, by omega⟩ = 0 ∧ diffSub w = k - δ) ∨
        (w ⟨n, by omega⟩ = 1 ∧ diffSub w = k) ∨
        (w ⟨n, by omega⟩ = 2 ∧ diffSub w = k)) =
      ((Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => w ⟨n, by omega⟩ = 0 ∧ diffSub w = k - δ)) ∪
       (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => w ⟨n, by omega⟩ = 1 ∧ diffSub w = k))) ∪
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => w ⟨n, by omega⟩ = 2 ∧ diffSub w = k)) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  rw [hu, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]
  have hsimp : ∀ (d : Fin 3) (m : ℤ),
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => w ⟨n, by omega⟩ = d ∧ diffSub w = m)).card =
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∃ h : 0 < n + 1, w ⟨n, Nat.sub_lt h one_pos⟩ = d ∧ diffSub w = m)).card := by
    intro d m; congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩
  rw [hsimp 0 (k - δ), hsimp 1 k, hsimp 2 k]

private lemma cntA_succ_succ (n : ℕ) (k : ℤ) :
    cntA (n + 2) k = cntA (n + 1) (k - 1) + cntB (n + 1) k := by
  unfold cntA cntB
  rw [cntEnd_succ_succ n 0 k]
  simp [add_assoc]

private lemma cntB_succ_succ (n : ℕ) (k : ℤ) :
    cntB (n + 2) k = cntA (n + 1) (k + 1) + cntA (n + 1) k + 2 * cntB (n + 1) k := by
  unfold cntA cntB
  rw [cntEnd_succ_succ n 1 k, cntEnd_succ_succ n 2 k]
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, sub_neg_eq_add, sub_zero]
  ring

/-! ### Part 2: Formal power series equations and algebraic closed form -/

private def FA (k : ℤ) : PowerSeries ℚ := PowerSeries.mk fun n => (cntA n k : ℚ)
private def FB (k : ℤ) : PowerSeries ℚ := PowerSeries.mk fun n => (cntB n k : ℚ)
private def F0 : PowerSeries ℚ := PowerSeries.mk fun n => (a211276 n : ℚ)

private noncomputable def U : PowerSeries ℚ := 1 - 2 * X - X ^ 2
private noncomputable def V : PowerSeries ℚ := X * (1 - 2 * X)
private noncomputable def W : PowerSeries ℚ := X ^ 2
private noncomputable def Q : PowerSeries ℚ := 1 - 4 * X + 2 * X ^ 2 + 9 * X ^ 4

private lemma Q_eq : Q = U ^ 2 - 4 * V * W := by
  unfold Q U V W; ring

private lemma coeff_X_mul_eq (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  cases n with
  | zero => simp
  | succ m => simp [PowerSeries.coeff_succ_X_mul]

private lemma coeff_X_sq_mul_eq (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X ^ 2 * f) = if n < 2 then 0 else coeff (n - 2) f := by
  rw [pow_two, mul_assoc, coeff_X_mul_eq]
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ k => simp [PowerSeries.coeff_succ_X_mul]

private lemma F0_eq : F0 = 1 + FA 0 + FB 0 := by
  ext n
  cases n with
  | zero =>
    simp [F0, FA, FB, a211276_zero, cntA_zero, cntB_zero]
  | succ m =>
    simp [F0, FA, FB, a211276_succ]

private lemma FA_eq (k : ℤ) :
    FA k = (if k = 0 then X else 0) + X * FA (k - 1) + X * FB k := by
  ext n
  cases n with
  | zero =>
    simp only [map_add, FA, coeff_mk, cntA_zero, Nat.cast_zero, coeff_zero_X_mul, add_zero]
    split_ifs <;> simp
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, map_add, FA, FB, coeff_mk, cntA_one, PowerSeries.coeff_succ_X_mul,
        cntA_zero, cntB_zero, Nat.cast_zero, add_zero]
      split_ifs <;> simp
    | succ r =>
      simp only [map_add, FA, FB, coeff_mk, PowerSeries.coeff_succ_X_mul, cntA_succ_succ, Nat.cast_add]
      have hX : coeff (r + 2) (if k = 0 then (X : PowerSeries ℚ) else 0) = 0 := by
        split_ifs <;> simp [PowerSeries.coeff_X]
      rw [hX, zero_add]

private lemma FB_eq (k : ℤ) :
    (1 - 2 * X) * FB k = (if k = 0 then 2 * X else 0) + X * FA (k + 1) + X * FA k := by
  ext n
  have h1m2 : coeff n ((1 - 2 * X) * FB k) = coeff n (FB k) - 2 * coeff n (X * FB k) := by
    rw [sub_mul, one_mul, mul_assoc, map_sub, show (2 : PowerSeries ℚ) = C 2 from rfl, coeff_C_mul]
  rw [h1m2]
  cases n with
  | zero =>
    simp only [map_add, FA, FB, coeff_mk, cntB_zero, Nat.cast_zero, coeff_zero_X_mul, mul_zero,
      sub_zero, add_zero]
    split_ifs <;> simp
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, map_add, FA, FB, coeff_mk, cntB_one, PowerSeries.coeff_succ_X_mul,
        cntA_zero, cntB_zero, Nat.cast_zero, mul_zero, sub_zero, add_zero]
      split_ifs with hk
      · simp [show (2 * X : PowerSeries ℚ) = C 2 * X from rfl]
      · simp
    | succ r =>
      simp only [map_add, FA, FB, coeff_mk, PowerSeries.coeff_succ_X_mul, cntB_succ_succ,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hX : coeff (r + 2) (if k = 0 then (2 * X : PowerSeries ℚ) else 0) = 0 := by
        split_ifs
        · rw [show (2 * X : PowerSeries ℚ) = C 2 * X from rfl, coeff_C_mul, PowerSeries.coeff_X]
          simp
        · simp
      rw [hX, zero_add]
      ring

private lemma FA_rec (k : ℤ) :
    U * FA k - V * FA (k - 1) - W * FA (k + 1) = if k = 0 then X else 0 := by
  have hA := FA_eq k
  have hB := FB_eq k
  have hmul : (1 - 2 * X) * FA k =
      (1 - 2 * X) * (if k = 0 then X else 0) + (1 - 2 * X) * (X * FA (k - 1)) + X * ((1 - 2 * X) * FB k) := by
    calc (1 - 2 * X) * FA k
        = (1 - 2 * X) * ((if k = 0 then X else 0) + X * FA (k - 1) + X * FB k) := by rw [← hA]
      _ = (1 - 2 * X) * (if k = 0 then X else 0) + (1 - 2 * X) * (X * FA (k - 1)) +
          X * ((1 - 2 * X) * FB k) := by ring
  rw [hB] at hmul
  unfold U V W
  split_ifs at hmul ⊢ <;> linear_combination hmul

/-! ### Part 3: Explicit square root `S` of `Q = 1 - 4*X + 2*X^2 + 9*X^4` and uniqueness -/

/-- Coefficients of the unique formal power series `S` with `S(0) = 1` and `S^2 = Q`. -/
private noncomputable def sCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (coeff (n + 1) Q -
      ∑ i ∈ (Finset.Ioo 0 (n + 1)).attach, sCoeff i.1 * sCoeff (n + 1 - i.1)) / 2
termination_by n => n
decreasing_by
  all_goals
    have hi := Finset.mem_Ioo.mp i.2
    omega

private noncomputable def S_ps : PowerSeries ℚ := PowerSeries.mk sCoeff

private lemma sCoeff_zero : sCoeff 0 = 1 := by simp [sCoeff]

private lemma sCoeff_succ (n : ℕ) :
    sCoeff (n + 1) = (coeff (n + 1) Q - ∑ i ∈ Finset.Ioo 0 (n + 1), sCoeff i * sCoeff (n + 1 - i)) / 2 := by
  conv_lhs => rw [sCoeff]
  congr 2
  exact Finset.sum_attach (Finset.Ioo 0 (n + 1)) (fun i => sCoeff i * sCoeff (n + 1 - i))

private lemma S_ps_sq : S_ps * S_ps = Q := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S_ps * coeff j S_ps)]
  simp only [S_ps, coeff_mk]
  cases n with
  | zero =>
    simp [sCoeff_zero, Q]
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_zero, Nat.sub_self,
      sCoeff_zero, one_mul, mul_one]
    have hIoo : ∑ k ∈ Finset.range m, sCoeff (k + 1) * sCoeff (m + 1 - (k + 1)) =
        ∑ i ∈ Finset.Ioo 0 (m + 1), sCoeff i * sCoeff (m + 1 - i) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Ioo.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro a _ b _ h; omega
      · intro i hi; refine ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hi; omega),
          by have := Finset.mem_Ioo.mp hi; omega⟩
      · intro k _; rfl
    rw [hIoo, sCoeff_succ m]
    ring

private lemma coeff_S_0 : coeff 0 S_ps = 1 := by simp [S_ps, sCoeff_zero]

private lemma coeff_S_1 : coeff 1 S_ps = -2 := by
  have h : coeff 1 S_ps = sCoeff 1 := by simp [S_ps]
  rw [h, sCoeff_succ 0]
  have hQ1 : coeff 1 Q = -4 := by
    unfold Q
    have : (1 - 4 * X + 2 * X ^ 2 + 9 * X ^ 4 : PowerSeries ℚ) =
        1 - C 4 * X + C 2 * X ^ 2 + C 9 * X ^ 4 := by
      simp only [show (C 4 : PowerSeries ℚ) = 4 from rfl, show (C 2 : PowerSeries ℚ) = 2 from rfl,
        show (C 9 : PowerSeries ℚ) = 9 from rfl]
    rw [this, map_add, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul]
    simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rw [hQ1, show Finset.Ioo 0 1 = ∅ by decide]
  norm_num

private lemma coeff_S_2 : coeff 2 S_ps = -1 := by
  have h : coeff 2 S_ps = sCoeff 2 := by simp [S_ps]
  rw [h, sCoeff_succ 1]
  have hQ2 : coeff 2 Q = 2 := by
    unfold Q
    have : (1 - 4 * X + 2 * X ^ 2 + 9 * X ^ 4 : PowerSeries ℚ) =
        1 - C 4 * X + C 2 * X ^ 2 + C 9 * X ^ 4 := by
      simp only [show (C 4 : PowerSeries ℚ) = 4 from rfl, show (C 2 : PowerSeries ℚ) = 2 from rfl,
        show (C 9 : PowerSeries ℚ) = 9 from rfl]
    rw [this, map_add, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul]
    simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hs1 : sCoeff 1 = -2 := by simpa [S_ps] using coeff_S_1
  rw [hQ2, show Finset.Ioo 0 2 = {1} by decide, Finset.sum_singleton, hs1]
  norm_num

private noncomputable def divX (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + 1) f

private lemma X_mul_divX {f : PowerSeries ℚ} (h0 : coeff 0 f = 0) : X * divX f = f := by
  ext n
  cases n with
  | zero => simpa using h0.symm
  | succ m => simp [divX, PowerSeries.coeff_succ_X_mul]

private lemma U_sub_S_val3 :
    ∃ D3 : PowerSeries ℚ, X ^ 3 * D3 = U - S_ps := by
  have hUrew : U = 1 - C 2 * X - X ^ 2 := by
    unfold U; simp only [show (C 2 : PowerSeries ℚ) = 2 from rfl]
  have h0 : coeff 0 (U - S_ps) = 0 := by
    rw [map_sub, coeff_S_0, hUrew, map_sub, map_sub, coeff_C_mul]
    simp [PowerSeries.coeff_X_pow]
  have h1 : coeff 1 (U - S_ps) = 0 := by
    rw [map_sub, coeff_S_1, hUrew, map_sub, map_sub, coeff_C_mul]
    simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have h2 : coeff 2 (U - S_ps) = 0 := by
    rw [map_sub, coeff_S_2, hUrew, map_sub, map_sub, coeff_C_mul]
    simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  let D1 := divX (U - S_ps)
  have hD1 : X * D1 = U - S_ps := X_mul_divX h0
  have hD1_0 : coeff 0 D1 = 0 := by simpa [D1, divX] using h1
  let D2 := divX D1
  have hD2 : X * D2 = D1 := X_mul_divX hD1_0
  have hD2_0 : coeff 0 D2 = 0 := by simpa [D2, D1, divX] using h2
  let D3 := divX D2
  have hD3 : X * D3 = D2 := X_mul_divX hD2_0
  refine ⟨D3, ?_⟩
  calc X ^ 3 * D3 = X * (X * (X * D3)) := by ring
    _ = U - S_ps := by rw [hD3, hD2, hD1]

/-- Uniqueness of the bi-infinite formal power series recurrence `U * H k - V * H (k-1) - W * H (k+1) = 0`. -/
private lemma rec_unique (H : ℤ → PowerSeries ℚ)
    (hrec : ∀ k : ℤ, U * H k - V * H (k - 1) - W * H (k + 1) = 0) :
    ∀ k : ℤ, H k = 0 := by
  have hcoeff : ∀ n : ℕ, ∀ k : ℤ, coeff n (H k) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k
      have h0 := congrArg (coeff n) (hrec k)
      simp only [map_zero, map_sub] at h0
      have hU : coeff n (U * H k) =
          coeff n (H k) - 2 * (if n = 0 then 0 else coeff (n - 1) (H k)) -
            (if n < 2 then 0 else coeff (n - 2) (H k)) := by
        unfold U
        have : (1 - 2 * X - X ^ 2) * H k = H k - C 2 * (X * H k) - X ^ 2 * H k := by
          simp only [show (C 2 : PowerSeries ℚ) = 2 from rfl]; ring
        rw [this, map_sub, map_sub, coeff_C_mul, coeff_X_mul_eq, coeff_X_sq_mul_eq]
      have hV : coeff n (V * H (k - 1)) =
          (if n = 0 then 0 else coeff (n - 1) (H (k - 1))) -
          2 * (if n < 2 then 0 else coeff (n - 2) (H (k - 1))) := by
        unfold V
        have : X * (1 - 2 * X) * H (k - 1) = X * H (k - 1) - C 2 * (X ^ 2 * H (k - 1)) := by
          simp only [show (C 2 : PowerSeries ℚ) = 2 from rfl]; ring
        rw [this, map_sub, coeff_C_mul, coeff_X_mul_eq, coeff_X_sq_mul_eq]
      have hW : coeff n (W * H (k + 1)) = if n < 2 then 0 else coeff (n - 2) (H (k + 1)) := by
        unfold W; exact coeff_X_sq_mul_eq _ n
      rw [hU, hV, hW] at h0
      have h1 : ∀ m : ℤ, (if n = 0 then 0 else coeff (n - 1) (H m)) = 0 := fun m => by
        split_ifs with hn
        · rfl
        · exact ih (n - 1) (by omega) m
      have h2 : ∀ m : ℤ, (if n < 2 then 0 else coeff (n - 2) (H m)) = 0 := fun m => by
        split_ifs with hn
        · rfl
        · exact ih (n - 2) (by omega) m
      rw [h1 k, h2 k, h1 (k - 1), h2 (k - 1), h2 (k + 1)] at h0
      linarith
  intro k
  ext n
  simpa using hcoeff n k

/-- Key algebraic equation for `F0 = ∑ a211276(n) X^n`:
`2 * (1 - 2 * X) * F0 - 1 = (1 - 3 * X ^ 2) * G` where `Q * G^2 = 1`. -/
private lemma F0_algebraic :
    ∃ G : PowerSeries ℚ, Q * G ^ 2 = 1 ∧ 2 * (1 - 2 * X) * F0 - 1 = (1 - 3 * X ^ 2) * G := by
  have hS_unit : IsUnit S_ps := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_S_0]; exact isUnit_one)
  rcases hS_unit with ⟨uS, huS⟩
  let G : PowerSeries ℚ := (uS⁻¹ : (PowerSeries ℚ)ˣ)
  have hSG : S_ps * G = 1 := by rw [← huS]; exact Units.mul_inv uS
  have hQG2 : Q * G ^ 2 = 1 := by
    calc Q * G ^ 2 = (S_ps * S_ps) * (G * G) := by rw [S_ps_sq, pow_two]
      _ = (S_ps * G) * (S_ps * G) := by ring
      _ = 1 := by rw [hSG, one_mul]
  have h1m2_unit : IsUnit (1 - 2 * X : PowerSeries ℚ) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [isUnit_one])
  rcases h1m2_unit with ⟨u12, hu12⟩
  let inv12 : PowerSeries ℚ := (u12⁻¹ : (PowerSeries ℚ)ˣ)
  have h12_inv : (1 - 2 * X) * inv12 = 1 := by rw [← hu12]; exact Units.mul_inv u12
  obtain ⟨D3, hD3⟩ := U_sub_S_val3
  let α : PowerSeries ℚ := C (1 / 2 : ℚ) * X ^ 2 * inv12 * D3
  let β : PowerSeries ℚ := C (1 / 2 : ℚ) * X * D3
  have h2Va : 2 * V * α = U - S_ps := by
    unfold V; dsimp only [α]
    have h2half : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
      rw [show (2 : PowerSeries ℚ) = C 2 from rfl, ← map_mul]; norm_num
    calc 2 * (X * (1 - 2 * X)) * (C (1 / 2 : ℚ) * X ^ 2 * inv12 * D3)
        = (2 * C (1 / 2 : ℚ)) * ((1 - 2 * X) * inv12) * (X ^ 3 * D3) := by ring
      _ = U - S_ps := by rw [h2half, h12_inv, one_mul, one_mul, hD3]
  have h2Wb : 2 * W * β = U - S_ps := by
    unfold W; dsimp only [β]
    have h2half : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
      rw [show (2 : PowerSeries ℚ) = C 2 from rfl, ← map_mul]; norm_num
    calc 2 * X ^ 2 * (C (1 / 2 : ℚ) * X * D3)
        = (2 * C (1 / 2 : ℚ)) * (X ^ 3 * D3) := by ring
      _ = U - S_ps := by rw [h2half, one_mul, hD3]
  have hX_ne : (X : PowerSeries ℚ) ≠ 0 := by
    intro h; have := congrArg (coeff 1) h; simp at this
  have hV_ne : V ≠ 0 := by
    unfold V
    exact mul_ne_zero hX_ne (fun h => by rw [h, zero_mul] at h12_inv; exact zero_ne_one h12_inv)
  have hW_ne : W ≠ 0 := by unfold W; exact pow_ne_zero 2 hX_ne
  have h4_ne : (4 : PowerSeries ℚ) ≠ 0 := fun h => by
    have := congrArg (coeff 0) h
    rw [show (4 : PowerSeries ℚ) = C 4 from rfl, coeff_zero_C] at this
    norm_num at this
  have hquad_b : U * β - V - W * β ^ 2 = 0 := by
    have h4W_ne : (4 : PowerSeries ℚ) * W ≠ 0 := mul_ne_zero h4_ne hW_ne
    apply (mul_eq_zero.mp ?_).resolve_left h4W_ne
    calc 4 * W * (U * β - V - W * β ^ 2)
        = 2 * U * (2 * W * β) - 4 * V * W - (2 * W * β) ^ 2 := by ring
      _ = 2 * U * (U - S_ps) - 4 * V * W - (U - S_ps) ^ 2 := by rw [h2Wb]
      _ = (U ^ 2 - 4 * V * W) - S_ps * S_ps := by ring
      _ = 0 := by rw [← Q_eq, S_ps_sq, sub_self]
  have hquad_a : U * α - W - V * α ^ 2 = 0 := by
    have h4V_ne : (4 : PowerSeries ℚ) * V ≠ 0 := mul_ne_zero h4_ne hV_ne
    apply (mul_eq_zero.mp ?_).resolve_left h4V_ne
    calc 4 * V * (U * α - W - V * α ^ 2)
        = 2 * U * (2 * V * α) - 4 * V * W - (2 * V * α) ^ 2 := by ring
      _ = 2 * U * (U - S_ps) - 4 * V * W - (U - S_ps) ^ 2 := by rw [h2Va]
      _ = (U ^ 2 - 4 * V * W) - S_ps * S_ps := by ring
      _ = 0 := by rw [← Q_eq, S_ps_sq, sub_self]
  let g : ℤ → PowerSeries ℚ := fun k =>
    if 0 ≤ k then G * β ^ k.toNat else G * α ^ (-k).toNat
  have hg_rec : ∀ k : ℤ, U * g k - V * g (k - 1) - W * g (k + 1) = if k = 0 then 1 else 0 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have hg0 : g 0 = G := by simp [g]
      have hgm1 : g (-1) = G * α := by
        dsimp only [g]; rw [if_neg (by omega : ¬(0 : ℤ) ≤ -1)]
        change G * α ^ 1 = G * α; ring
      have hgp1 : g 1 = G * β := by
        dsimp only [g]; rw [if_pos (by omega : (0 : ℤ) ≤ 1)]
        change G * β ^ 1 = G * β; ring
      rw [if_pos rfl, zero_sub, zero_add, hg0, hgm1, hgp1]
      have h2_ne : (2 : PowerSeries ℚ) ≠ 0 := fun h => by
        have := congrArg (coeff 0) h
        rw [show (2 : PowerSeries ℚ) = C 2 from rfl, coeff_zero_C] at this
        norm_num at this
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_left h2_ne
      calc 2 * (U * G - V * (G * α) - W * (G * β) - 1)
          = (2 * U - 2 * V * α - 2 * W * β) * G - 2 := by ring
        _ = (2 * U - (U - S_ps) - (U - S_ps)) * G - 2 := by rw [h2Va, h2Wb]
        _ = 2 * (S_ps * G) - 2 := by ring
        _ = 0 := by rw [hSG]; ring
    · rw [if_neg hk0]
      by_cases hpos : 0 < k
      · have hk1 : 0 ≤ k := by omega
        have hkm1 : 0 ≤ k - 1 := by omega
        have hkp1 : 0 ≤ k + 1 := by omega
        simp only [g, hk1, hkm1, hkp1, ↓reduceIte]
        have hm1 : k.toNat = (k - 1).toNat + 1 := by omega
        have hm2 : (k + 1).toNat = (k - 1).toNat + 2 := by omega
        rw [hm1, hm2]
        calc U * (G * β ^ ((k - 1).toNat + 1)) - V * (G * β ^ (k - 1).toNat) - W * (G * β ^ ((k - 1).toNat + 2))
            = G * β ^ (k - 1).toNat * (U * β - V - W * β ^ 2) := by ring
          _ = 0 := by rw [hquad_b, mul_zero]
      · have hneg : k < 0 := by omega
        have hk_n : ¬(0 ≤ k) := by omega
        have hkm1_n : ¬(0 ≤ k - 1) := by omega
        by_cases hkm : k = -1
        · subst hkm
          simp only [g, hk_n, hkm1_n, ↓reduceIte, show (-(-1 : ℤ)).toNat = 1 by rfl,
            show (-((-1 : ℤ) - 1)).toNat = 2 by rfl, show (-1 : ℤ) + 1 = 0 by omega,
            le_refl, Int.toNat_zero, pow_zero, pow_one, mul_one]
          calc U * (G * α) - V * (G * α ^ 2) - W * G
              = G * (U * α - W - V * α ^ 2) := by ring
            _ = 0 := by rw [hquad_a, mul_zero]
        · have hkp1_n : ¬(0 ≤ k + 1) := by omega
          simp only [g, hk_n, hkm1_n, hkp1_n, ↓reduceIte]
          have hm1 : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
          have hm2 : (-(k - 1)).toNat = (-(k + 1)).toNat + 2 := by omega
          rw [hm1, hm2]
          calc U * (G * α ^ ((-(k + 1)).toNat + 1)) - V * (G * α ^ ((-(k + 1)).toNat + 2)) - W * (G * α ^ (-(k + 1)).toNat)
              = G * α ^ (-(k + 1)).toNat * (U * α - W - V * α ^ 2) := by ring
            _ = 0 := by rw [hquad_a, mul_zero]
  have hFA_eq : ∀ k : ℤ, FA k = X * g k := by
    intro k
    have hdiff : ∀ j : ℤ, U * (FA j - X * g j) - V * (FA (j - 1) - X * g (j - 1)) -
        W * (FA (j + 1) - X * g (j + 1)) = 0 := by
      intro j
      have h1 := FA_rec j
      have h2 := hg_rec j
      calc U * (FA j - X * g j) - V * (FA (j - 1) - X * g (j - 1)) - W * (FA (j + 1) - X * g (j + 1))
          = (U * FA j - V * FA (j - 1) - W * FA (j + 1)) - X * (U * g j - V * g (j - 1) - W * g (j + 1)) := by ring
        _ = (if j = 0 then X else 0) - X * (if j = 0 then 1 else 0) := by rw [h1, h2]
        _ = 0 := by split_ifs <;> ring
    exact sub_eq_zero.mp (rec_unique (fun j => FA j - X * g j) hdiff k)
  have hFA0 : FA 0 = X * G := by
    rw [hFA_eq 0]; simp [g]
  have h2X_FA1 : 2 * X * FA 1 = U * G - 1 := by
    have h1 : FA 1 = X * G * β := by
      rw [hFA_eq 1]; dsimp only [g]; rw [if_pos (by omega : (0 : ℤ) ≤ 1)]
      change X * (G * β ^ 1) = X * G * β; ring
    have hXmul : X * (2 * X * FA 1 - (U * G - 1)) = 0 := by
      calc X * (2 * X * FA 1 - (U * G - 1))
          = X * (2 * X * (X * G * β) - U * G + 1) := by rw [h1]; ring
        _ = X * ((2 * W * β) * G - U * G + 1) := by unfold W; ring
        _ = X * ((U - S_ps) * G - U * G + 1) := by rw [h2Wb]
        _ = X * (1 - S_ps * G) := by ring
        _ = 0 := by rw [hSG]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hXmul).resolve_left hX_ne)
  refine ⟨G, hQG2, ?_⟩
  have hFB0 := FB_eq 0
  simp only [↓reduceIte, zero_add] at hFB0
  calc 2 * (1 - 2 * X) * F0 - 1
      = 2 * (1 - 2 * X) * (1 + FA 0 + FB 0) - 1 := by rw [F0_eq]
    _ = 2 * (1 - 2 * X) + 2 * (1 - 2 * X) * FA 0 + 2 * ((1 - 2 * X) * FB 0) - 1 := by ring
    _ = 2 * (1 - 2 * X) + 2 * (1 - 2 * X) * FA 0 + 2 * (2 * X + X * FA 1 + X * FA 0) - 1 := by rw [hFB0]
    _ = 1 + 2 * (1 - X) * FA 0 + (2 * X * FA 1) := by ring
    _ = 1 + 2 * (1 - X) * (X * G) + (U * G - 1) := by rw [hFA0, h2X_FA1]
    _ = (1 - 3 * X ^ 2) * G := by unfold U; ring

/-! ### Part 4: Differentiating the algebraic equation to get R. J. Mathar's recurrence -/

private lemma deriv_X_pow_nat (m : ℕ) :
    derivative ℚ ((X : PowerSeries ℚ) ^ (m + 1)) = C ((m + 1 : ℕ) : ℚ) * X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, derivative_X]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma F0_ode :
    (1 - 6 * X + 7 * X ^ 2 + 14 * X ^ 3 - 21 * X ^ 4 - 6 * X ^ 5 - 27 * X ^ 6 + 54 * X ^ 7) *
      derivative ℚ F0 +
    (-4 + 20 * X - 32 * X ^ 2 + 36 * X ^ 3 - 54 * X ^ 4 + 54 * X ^ 6) * F0 +
    (1 - 4 * X + 9 * X ^ 2 - 12 * X ^ 3) = 0 := by
  obtain ⟨G, hQG2, halg⟩ := F0_algebraic
  let A : PowerSeries ℚ := 1 - 3 * X ^ 2
  let B : PowerSeries ℚ := 2 * (1 - 2 * X)
  have hconst : ∀ (c : ℚ) (f : PowerSeries ℚ), derivative ℚ (C c * f) = C c * derivative ℚ f := by
    intro c f
    rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have hQ' : derivative ℚ Q = -4 + 4 * X + 36 * X ^ 3 := by
    unfold Q
    have dX2 : derivative ℚ ((X : PowerSeries ℚ) ^ 2) = 2 * X := by
      simpa [show (C 2 : PowerSeries ℚ) = 2 from rfl] using deriv_X_pow_nat 1
    have dX4 : derivative ℚ ((X : PowerSeries ℚ) ^ 4) = 4 * X ^ 3 := by
      simpa [show (C 4 : PowerSeries ℚ) = 4 from rfl] using deriv_X_pow_nat 3
    have hQrew : (1 - 4 * X + 2 * X ^ 2 + 9 * X ^ 4 : PowerSeries ℚ) =
        1 - C 4 * X + C 2 * X ^ 2 + C 9 * X ^ 4 := by
      simp only [show (C 4 : PowerSeries ℚ) = 4 from rfl, show (C 2 : PowerSeries ℚ) = 2 from rfl,
        show (C 9 : PowerSeries ℚ) = 9 from rfl]
    rw [hQrew, map_add, map_add, map_sub, derivative_one, hconst, hconst, hconst, derivative_X, dX2, dX4]
    simp only [show (C 4 : PowerSeries ℚ) = 4 from rfl, show (C 2 : PowerSeries ℚ) = 2 from rfl,
      show (C 9 : PowerSeries ℚ) = 9 from rfl]
    ring
  have hA' : derivative ℚ A = -6 * X := by
    dsimp only [A]
    have dX2 : derivative ℚ ((X : PowerSeries ℚ) ^ 2) = 2 * X := by
      simpa [show (C 2 : PowerSeries ℚ) = 2 from rfl] using deriv_X_pow_nat 1
    have : (1 - 3 * X ^ 2 : PowerSeries ℚ) = 1 - C 3 * X ^ 2 := by
      simp only [show (C 3 : PowerSeries ℚ) = 3 from rfl]
    rw [this, map_sub, derivative_one, hconst, dX2]
    simp only [show (C 3 : PowerSeries ℚ) = 3 from rfl]; ring
  have hB' : derivative ℚ B = -4 := by
    dsimp only [B]
    have : (2 * (1 - 2 * X) : PowerSeries ℚ) = C 2 - C 4 * X := by
      simp only [show (C 2 : PowerSeries ℚ) = 2 from rfl, show (C 4 : PowerSeries ℚ) = 4 from rfl]; ring
    rw [this, map_sub, derivative_C, hconst, derivative_X]
    simp only [show (C 4 : PowerSeries ℚ) = 4 from rfl]; ring
  -- Differentiate Q * G^2 = 1 -> G * (2 * Q * G' + Q' * G) = 0
  have hdQG2 := congrArg (derivative ℚ) hQG2
  rw [Derivation.leibniz, pow_two, Derivation.leibniz, derivative_one] at hdQG2
  simp only [smul_eq_mul] at hdQG2
  have hG_ode : 2 * Q * derivative ℚ G + derivative ℚ Q * G = 0 := by
    have hGnz : G ≠ 0 := fun h => by rw [h] at hQG2; simp at hQG2
    apply (mul_eq_zero.mp ?_).resolve_left hGnz
    linear_combination hdQG2
  -- Differentiate A * G = B * F0 - 1
  have halg' : A * G = B * F0 - 1 := halg.symm
  have hdAB : A * derivative ℚ G + derivative ℚ A * G = B * derivative ℚ F0 + derivative ℚ B * F0 := by
    have h1 := congrArg (derivative ℚ) halg'
    conv at h1 => lhs; rw [Derivation.leibniz]
    conv at h1 => rhs; rw [map_sub, Derivation.leibniz, derivative_one, sub_zero]
    simp only [smul_eq_mul] at h1
    linear_combination h1
  -- Eliminate G and derivative ℚ G:
  have hcomb : 4 * ((1 - 6 * X + 7 * X ^ 2 + 14 * X ^ 3 - 21 * X ^ 4 - 6 * X ^ 5 - 27 * X ^ 6 + 54 * X ^ 7) *
        derivative ℚ F0 +
      (-4 + 20 * X - 32 * X ^ 2 + 36 * X ^ 3 - 54 * X ^ 4 + 54 * X ^ 6) * F0 +
      (1 - 4 * X + 9 * X ^ 2 - 12 * X ^ 3)) = 0 := by
    have hzero : 2 * Q * A * (B * derivative ℚ F0 + derivative ℚ B * F0) +
        (A * derivative ℚ Q - 2 * Q * derivative ℚ A) * (B * F0 - 1) = 0 := by
      calc 2 * Q * A * (B * derivative ℚ F0 + derivative ℚ B * F0) +
            (A * derivative ℚ Q - 2 * Q * derivative ℚ A) * (B * F0 - 1)
          = 2 * Q * A * (A * derivative ℚ G + derivative ℚ A * G) +
            (A * derivative ℚ Q - 2 * Q * derivative ℚ A) * (A * G) := by rw [← hdAB, ← halg']
        _ = A ^ 2 * (2 * Q * derivative ℚ G + derivative ℚ Q * G) := by ring
        _ = 0 := by rw [hG_ode, mul_zero]
    rw [hQ', hA', hB'] at hzero
    dsimp only [Q, A, B] at hzero
    linear_combination hzero
  have h4_ne : (4 : PowerSeries ℚ) ≠ 0 := fun h => by
    have := congrArg (coeff 0) h
    rw [show (4 : PowerSeries ℚ) = C 4 from rfl, coeff_zero_C] at this
    norm_num at this
  exact (mul_eq_zero.mp hcomb).resolve_left h4_ne

private lemma coeff_X_pow_mul_eq (k n : ℕ) (f : PowerSeries ℚ) :
    coeff n (X ^ k * f) = if k ≤ n then coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, coeff_X_mul_eq]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih m]
      by_cases h : k ≤ m
      · rw [if_pos h, if_pos (by omega), show m + 1 - (k + 1) = m - k by omega]
      · rw [if_neg h, if_neg (by omega)]

private lemma coeff_X_pow_mul_deriv (k n : ℕ) (hk : k ≤ n) (hn : 1 ≤ n) :
    coeff (n - 1) (X ^ k * derivative ℚ F0) = ((n - k : ℕ) : ℚ) * (a211276 (n - k) : ℚ) := by
  by_cases hkn : k = n
  · subst hkn
    rw [coeff_X_pow_mul_eq, if_neg (by omega), Nat.sub_self, Nat.cast_zero, zero_mul]
  · rw [coeff_X_pow_mul_eq, if_pos (by omega)]
    rw [PowerSeries.coeff_derivative]
    simp only [F0, coeff_mk]
    have hidx : n - 1 - k + 1 = n - k := by omega
    rw [hidx]
    have hcast : ((n - 1 - k : ℕ) : ℚ) + 1 = ((n - k : ℕ) : ℚ) := by exact_mod_cast hidx
    rw [hcast, mul_comm]

private lemma coeff_X_pow_mul_F0 (k n : ℕ) (hk : k + 1 ≤ n) :
    coeff (n - 1) (X ^ k * F0) = (a211276 (n - (k + 1)) : ℚ) := by
  rw [coeff_X_pow_mul_eq, if_pos (by omega)]
  simp only [F0, coeff_mk]
  congr 2; omega

theorem solve :
    ∀ n : ℕ, 7 ≤ n →
      (n : ℤ) * (a211276 n : ℤ) +
      2 * (-3 * (n : ℤ) + 1) * (a211276 (n - 1) : ℤ) +
      (7 * (n : ℤ) + 6) * (a211276 (n - 2) : ℤ) +
      2 * (7 * (n : ℤ) - 37) * (a211276 (n - 3) : ℤ) +
      3 * (-7 * (n : ℤ) + 40) * (a211276 (n - 4) : ℤ) +
      6 * (-(n : ℤ) - 4) * (a211276 (n - 5) : ℤ) +
      27 * (-(n : ℤ) + 6) * (a211276 (n - 6) : ℤ) +
      54 * ((n : ℤ) - 6) * (a211276 (n - 7) : ℤ) = 0 := by
  intro n hn
  have hq : ((n : ℚ) * (a211276 n : ℚ) +
      2 * (-3 * (n : ℚ) + 1) * (a211276 (n - 1) : ℚ) +
      (7 * (n : ℚ) + 6) * (a211276 (n - 2) : ℚ) +
      2 * (7 * (n : ℚ) - 37) * (a211276 (n - 3) : ℚ) +
      3 * (-7 * (n : ℚ) + 40) * (a211276 (n - 4) : ℚ) +
      6 * (-(n : ℚ) - 4) * (a211276 (n - 5) : ℚ) +
      27 * (-(n : ℚ) + 6) * (a211276 (n - 6) : ℚ) +
      54 * ((n : ℚ) - 6) * (a211276 (n - 7) : ℚ)) = 0 := by
    have h0 := congrArg (coeff (n - 1)) F0_ode
    rw [map_zero] at h0
    -- Rewrite F0_ode explicitly as linear combination of X^k * derivative ℚ F0 and X^k * F0
    have hexp :
        (1 - 6 * X + 7 * X ^ 2 + 14 * X ^ 3 - 21 * X ^ 4 - 6 * X ^ 5 - 27 * X ^ 6 + 54 * X ^ 7) *
          derivative ℚ F0 +
        (-4 + 20 * X - 32 * X ^ 2 + 36 * X ^ 3 - 54 * X ^ 4 + 54 * X ^ 6) * F0 +
        (1 - 4 * X + 9 * X ^ 2 - 12 * X ^ 3) =
        (X ^ 0 * derivative ℚ F0 + C (-6) * (X ^ 1 * derivative ℚ F0) + C 7 * (X ^ 2 * derivative ℚ F0) +
         C 14 * (X ^ 3 * derivative ℚ F0) + C (-21) * (X ^ 4 * derivative ℚ F0) +
         C (-6) * (X ^ 5 * derivative ℚ F0) + C (-27) * (X ^ 6 * derivative ℚ F0) +
         C 54 * (X ^ 7 * derivative ℚ F0)) +
        (C (-4) * (X ^ 0 * F0) + C 20 * (X ^ 1 * F0) + C (-32) * (X ^ 2 * F0) +
         C 36 * (X ^ 3 * F0) + C (-54) * (X ^ 4 * F0) + C 54 * (X ^ 6 * F0)) +
        (1 - C 4 * X + C 9 * X ^ 2 - C 12 * X ^ 3) := by
      simp only [map_neg, show (C 6 : PowerSeries ℚ) = 6 from rfl,
        show (C 7 : PowerSeries ℚ) = 7 from rfl, show (C 14 : PowerSeries ℚ) = 14 from rfl,
        show (C 21 : PowerSeries ℚ) = 21 from rfl, show (C 27 : PowerSeries ℚ) = 27 from rfl,
        show (C 54 : PowerSeries ℚ) = 54 from rfl, show (C 4 : PowerSeries ℚ) = 4 from rfl,
        show (C 20 : PowerSeries ℚ) = 20 from rfl, show (C 32 : PowerSeries ℚ) = 32 from rfl,
        show (C 36 : PowerSeries ℚ) = 36 from rfl, show (C 9 : PowerSeries ℚ) = 9 from rfl,
        show (C 12 : PowerSeries ℚ) = 12 from rfl]
      ring
    rw [hexp] at h0
    simp only [map_add, map_sub, coeff_C_mul] at h0
    have hpoly0 : coeff (n - 1) (1 : PowerSeries ℚ) -
        4 * coeff (n - 1) (X : PowerSeries ℚ) +
        9 * coeff (n - 1) ((X : PowerSeries ℚ) ^ 2) -
        12 * coeff (n - 1) ((X : PowerSeries ℚ) ^ 3) = 0 := by
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
        show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
        show n - 1 ≠ 2 by omega, show n - 1 ≠ 3 by omega]
    rw [coeff_X_pow_mul_deriv 0 n (by omega) (by omega),
        coeff_X_pow_mul_deriv 1 n (by omega) (by omega),
        coeff_X_pow_mul_deriv 2 n (by omega) (by omega),
        coeff_X_pow_mul_deriv 3 n (by omega) (by omega),
        coeff_X_pow_mul_deriv 4 n (by omega) (by omega),
        coeff_X_pow_mul_deriv 5 n (by omega) (by omega),
        coeff_X_pow_mul_deriv 6 n (by omega) (by omega),
        coeff_X_pow_mul_deriv 7 n (by omega) (by omega),
        coeff_X_pow_mul_F0 0 n (by omega),
        coeff_X_pow_mul_F0 1 n (by omega),
        coeff_X_pow_mul_F0 2 n (by omega),
        coeff_X_pow_mul_F0 3 n (by omega),
        coeff_X_pow_mul_F0 4 n (by omega),
        coeff_X_pow_mul_F0 6 n (by omega)] at h0
    simp only [Nat.sub_zero, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
      Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 6 ≤ n by omega),
      Nat.cast_sub (show 7 ≤ n by omega), Nat.cast_one, Nat.cast_ofNat] at h0
    linarith
  exact_mod_cast hq

end OMA.A211276Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a211276.main :=
  OMA.A211276Proof.solve
