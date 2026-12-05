import OMAReductions.R_oeis_a075855_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step oeis-a075855.R1.H2: hypothesis H2 of reduction oeis-a075855.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_oeis_a075855_R1_H2

open OMA.S_oeis_a075855 Finset

/-! ### Part 1: Explicit inductive construction of a path of length `2k^2 - k + 1` -/

private def rot (n : ℕ) (q : Square) : Square := (n - 1 - q.1, n - 1 - q.2)

private lemma rot_black {n : ℕ} {q : Square} (h : Black n n q) :
    Black n n (rot n q) := by
  unfold Black rot at *
  refine ⟨by omega, by omega, by omega⟩

private lemma rot_adj {n : ℕ} {u v : Square} (hu : u.1 < n ∧ u.2 < n) (hv : v.1 < n ∧ v.2 < n)
    (h : Adjacent u v) : Adjacent (rot n u) (rot n v) := by
  unfold Adjacent Step rot at *
  constructor <;> omega

private lemma rot_inj {n : ℕ} {u v : Square} (hu : u.1 < n ∧ u.2 < n) (hv : v.1 < n ∧ v.2 < n)
    (h : rot n u = rot n v) : u = v := by
  unfold rot at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  exact Prod.ext (by omega) (by omega)

private def border (m j : ℕ) : Square :=
  if j < 2 * m then
    if j % 2 = 0 then (j, 2 * m) else (j, 2 * m + 1)
  else if j = 2 * m then
    (2 * m, 2 * m)
  else
    let t := j - (2 * m + 1)
    if t % 2 = 0 then (2 * m + 1, 2 * m - 1 - t) else (2 * m, 2 * m - 1 - t)

private lemma border_black {m j : ℕ} (hm : 0 < m) (hj : j < 4 * m + 1) :
    Black (2 * (m + 1)) (2 * (m + 1)) (border m j) := by
  unfold border Black
  dsimp only
  split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, by omega⟩

private lemma border_outside {m j : ℕ} (_hj : j < 4 * m + 1) :
    2 * m ≤ (border m j).1 ∨ 2 * m ≤ (border m j).2 := by
  unfold border
  dsimp only
  split_ifs <;> dsimp only <;> omega

private lemma border_inj {m : ℕ} (hm : 0 < m) :
    ∀ j₁ < 4 * m + 1, ∀ j₂ < 4 * m + 1, border m j₁ = border m j₂ → j₁ = j₂ := by
  intro j₁ hj₁ j₂ hj₂ heq
  unfold border at heq
  dsimp only at heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  split_ifs at h1 h2 <;> dsimp only at h1 h2 <;> omega

private lemma border_adj {m j : ℕ} (hm : 0 < m) (hj : j + 1 < 4 * m + 1) :
    Adjacent (border m j) (border m (j + 1)) := by
  unfold border Adjacent Step
  dsimp only
  split_ifs <;> dsimp only <;> constructor <;> omega

private lemma exists_even_path (k : ℕ) (hk : 0 < k) :
    ∃ p : ℕ → Square,
      (∀ i < 2 * k ^ 2 - k + 1, Black (2 * k) (2 * k) (p i)) ∧
      (∀ i < 2 * k ^ 2 - k + 1, ∀ j < 2 * k ^ 2 - k + 1, p i = p j → i = j) ∧
      (∀ i, i + 1 < 2 * k ^ 2 - k + 1 → Adjacent (p i) (p (i + 1))) ∧
      p (2 * k ^ 2 - k) = (1, 2 * k - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨fun i => if i = 0 then (0, 0) else (1, 1), ?_, ?_, ?_, ?_⟩
      · intro i hi
        unfold Black
        dsimp only
        split_ifs <;> refine ⟨by omega, by omega, by omega⟩
      · intro i hi j hj heq
        dsimp only at heq
        split_ifs at heq <;> try omega
        · simp at heq
        · simp at heq
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        unfold Adjacent Step
        simp
      · simp
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      obtain ⟨p, hp_blk, hp_inj, hp_adj, hp_end⟩ := ih hm
      let L := 2 * m ^ 2 - m + 1
      have hL_ge : m ≤ 2 * m ^ 2 := by nlinarith
      have hL_new : 2 * (m + 1) ^ 2 - (m + 1) + 1 = L + 4 * m + 1 := by
        dsimp only [L]
        have h1 : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + 4 * m + 2 := by ring
        omega
      let raw : ℕ → Square := fun i => if i < L then p i else border m (i - L)
      let q : ℕ → Square := fun i => rot (2 * (m + 1)) (raw i)
      have hraw_blk : ∀ i < L + 4 * m + 1, Black (2 * (m + 1)) (2 * (m + 1)) (raw i) := by
        intro i hi
        dsimp only [raw]
        split_ifs with h
        · have hb := hp_blk i h
          unfold Black at hb ⊢
          exact ⟨by omega, by omega, hb.2.2⟩
        · exact border_black hm (by omega)
      have hraw_inj : ∀ i < L + 4 * m + 1, ∀ j < L + 4 * m + 1, raw i = raw j → i = j := by
        intro i hi j hj heq
        dsimp only [raw] at heq
        by_cases h1 : i < L
        · by_cases h2 : j < L
          · rw [if_pos h1, if_pos h2] at heq
            exact hp_inj i h1 j h2 heq
          · rw [if_pos h1, if_neg h2] at heq
            have hb := hp_blk i h1
            have ho := border_outside (m := m) (j := j - L) (by omega)
            rw [← heq] at ho
            unfold Black at hb
            omega
        · by_cases h2 : j < L
          · rw [if_neg h1, if_pos h2] at heq
            have hb := hp_blk j h2
            have ho := border_outside (m := m) (j := i - L) (by omega)
            rw [heq] at ho
            unfold Black at hb
            omega
          · rw [if_neg h1, if_neg h2] at heq
            have hsub := border_inj hm (i - L) (by omega) (j - L) (by omega) heq
            omega
      have hraw_adj : ∀ i, i + 1 < L + 4 * m + 1 → Adjacent (raw i) (raw (i + 1)) := by
        intro i hi
        dsimp only [raw]
        by_cases h1 : i + 1 < L
        · rw [if_pos (by omega), if_pos h1]
          exact hp_adj i h1
        · by_cases h2 : i < L
          · have hi_eq : i = 2 * m ^ 2 - m := by omega
            have hi1_eq : i + 1 - L = 0 := by omega
            rw [if_pos h2, if_neg h1, hi1_eq, hi_eq, hp_end]
            unfold border Adjacent Step
            rw [if_pos (by omega : 0 < 2 * m), if_pos rfl]
            dsimp only
            constructor <;> omega
          · rw [if_neg h2, if_neg h1]
            have hsub : i + 1 - L = (i - L) + 1 := by omega
            rw [hsub]
            exact border_adj hm (by omega)
      refine ⟨q, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [hL_new] at hi
        exact rot_black (hraw_blk i hi)
      · intro i hi j hj heq
        rw [hL_new] at hi hj
        have hbi := hraw_blk i hi
        have hbj := hraw_blk j hj
        exact hraw_inj i hi j hj (rot_inj ⟨hbi.1, hbi.2.1⟩ ⟨hbj.1, hbj.2.1⟩ heq)
      · intro i hi
        rw [hL_new] at hi
        have hbi := hraw_blk i (by omega)
        have hbi1 := hraw_blk (i + 1) hi
        exact rot_adj ⟨hbi.1, hbi.2.1⟩ ⟨hbi1.1, hbi1.2.1⟩ (hraw_adj i hi)
      · have hidx : 2 * (m + 1) ^ 2 - (m + 1) = L + 4 * m := by omega
        rw [hidx]
        dsimp only [q, raw]
        rw [if_neg (by omega : ¬ L + 4 * m < L)]
        have hsub : L + 4 * m - L = 4 * m := by omega
        rw [hsub]
        unfold border rot
        rw [if_neg (by omega : ¬ 4 * m < 2 * m), if_neg (by omega : ¬ 4 * m = 2 * m)]
        dsimp only
        rw [if_neg (by omega : ¬ (4 * m - (2 * m + 1)) % 2 = 0)]
        dsimp only
        exact Prod.ext (by omega) (by omega)

/-! ### Part 2: Sharp upper bound `2k^2 - k + 1` via separator cut -/

private def inSep (k : ℕ) (q : Square) : Bool :=
  (q.1 % 2 == 1 && decide (q.1 / 2 + q.2 / 2 < k - 1)) ||
  (q.1 % 2 == 0 && decide (k ≤ q.1 / 2 + q.2 / 2))

private def comp (q : Square) : ℕ × ℕ := (q.1 / 2, q.2 / 2)

private lemma inSep_true_iff (k : ℕ) (q : Square) :
    inSep k q = true ↔
      (q.1 % 2 = 1 ∧ q.1 / 2 + q.2 / 2 < k - 1) ∨
      (q.1 % 2 = 0 ∧ k ≤ q.1 / 2 + q.2 / 2) := by
  unfold inSep
  simp

private lemma inSep_false_iff (k : ℕ) (hk : 0 < k) (q : Square) :
    inSep k q = false ↔
      (q.1 % 2 = 1 → k - 1 ≤ q.1 / 2 + q.2 / 2) ∧
      (q.1 % 2 = 0 → q.1 / 2 + q.2 / 2 ≤ k - 1) := by
  rw [← Bool.not_eq_true, inSep_true_iff]
  omega

private lemma same_comp_of_adj {k : ℕ} (hk : 0 < k) {u v : Square}
    (hu : Black (2 * k) (2 * k) u) (hv : Black (2 * k) (2 * k) v)
    (hadj : Adjacent u v) (hsu : inSep k u = false) (hsv : inSep k v = false) :
    comp u = comp v := by
  rw [inSep_false_iff k hk] at hsu hsv
  unfold Black at hu hv
  unfold Adjacent Step at hadj
  unfold comp
  exact Prod.ext (by omega) (by omega)

private lemma diag_card (k : ℕ) (hk : 0 < k) :
    ((Finset.range k ×ˢ Finset.range k).filter (fun c => c.1 + c.2 = k - 1)).card = k := by
  let M := (Finset.range k ×ˢ Finset.range k).filter (fun c => c.1 + c.2 = k - 1)
  have hEq : M = (Finset.range k).image (fun j => (j, k - 1 - j)) := by
    ext ⟨a, b⟩
    simp only [M, mem_filter, mem_product, mem_range, mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, hsum⟩
      exact ⟨a, ha, Prod.ext rfl (by omega)⟩
    · rintro ⟨j, hj, heq⟩
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  change M.card = k
  rw [hEq, card_image_of_injective _ (fun j₁ j₂ h => congrArg Prod.fst h), card_range]

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1
  ext x
  by_cases hx : p x <;> simp [hx]

private lemma sep_card_le {k m : ℕ} (hk : 0 < k) {p : ℕ → Square}
    (hblk : ∀ i < m, Black (2 * k) (2 * k) (p i))
    (hinj : ∀ i < m, ∀ j < m, p i = p j → i = j) :
    ((Finset.range m).filter (fun i => inSep k (p i) = true)).card ≤ k * k - k := by
  let S := (Finset.range m).filter (fun i => inSep k (p i) = true)
  let U := Finset.range k ×ˢ Finset.range k
  let T := U.filter (fun c => c.1 + c.2 ≠ k - 1)
  have hmaps : ∀ i ∈ S, comp (p i) ∈ T := by
    intro i hi
    obtain ⟨him, hsep⟩ := mem_filter.mp hi
    have hi' : i < m := mem_range.mp him
    have hb := hblk i hi'
    rw [inSep_true_iff] at hsep
    simp only [T, U, mem_filter, mem_product, mem_range, comp]
    unfold Black at hb
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hcomp_inj : Set.InjOn (fun i => comp (p i)) (S : Set ℕ) := by
    intro i hi j hj heq
    obtain ⟨him, hsepi⟩ := mem_filter.mp hi
    obtain ⟨hjm, hsepj⟩ := mem_filter.mp hj
    have hi' : i < m := mem_range.mp him
    have hj' : j < m := mem_range.mp hjm
    have hbi := hblk i hi'
    have hbj := hblk j hj'
    rw [inSep_true_iff] at hsepi hsepj
    have h1 : (p i).1 / 2 = (p j).1 / 2 := congrArg Prod.fst heq
    have h2 : (p i).2 / 2 = (p j).2 / 2 := congrArg Prod.snd heq
    have hpeq : p i = p j := by
      unfold Black at hbi hbj
      exact Prod.ext (by omega) (by omega)
    exact hinj i hi' j hj' hpeq
  have hle := Finset.card_le_card_of_injOn (fun i => comp (p i)) hmaps hcomp_inj
  have hTcard : T.card = k * k - k := by
    have hpart := card_filter_add_not U (fun c : ℕ × ℕ => c.1 + c.2 = k - 1)
    have hUcard : U.card = k * k := by simp [U]
    have hMcard : (U.filter (fun c => c.1 + c.2 = k - 1)).card = k := diag_card k hk
    have hTeq : T = U.filter (fun c => ¬ c.1 + c.2 = k - 1) := rfl
    rw [hTeq]
    omega
  exact hle.trans_eq hTcard

private lemma comp_image_card_le {k m : ℕ} (hk : 0 < k) {p : ℕ → Square}
    (hblk : ∀ i < m, Black (2 * k) (2 * k) (p i))
    (hadj : ∀ i, i + 1 < m → Adjacent (p i) (p (i + 1))) :
    (((Finset.range m).filter (fun i => inSep k (p i) = false)).image
      (fun i => comp (p i))).card ≤
      ((Finset.range m).filter (fun i => inSep k (p i) = true)).card + 1 := by
  let S := (Finset.range m).filter (fun i => inSep k (p i) = true)
  let R := (Finset.range m).filter (fun i => inSep k (p i) = false)
  let starts := R.filter (fun i => i = 0 ∨ inSep k (p (i - 1)) = true)
  have hsub : R.image (fun i => comp (p i)) ⊆ starts.image (fun i => comp (p i)) := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    obtain ⟨him, hri⟩ := mem_filter.mp hi
    have hi' : i < m := mem_range.mp him
    suffices h : ∀ n, n < m → inSep k (p n) = false →
        ∃ j ∈ starts, comp (p j) = comp (p n) by
      obtain ⟨j, hj, heq⟩ := h i hi' hri
      exact mem_image.mpr ⟨j, hj, heq⟩
    intro n
    induction n with
    | zero =>
      intro h0 hr0
      exact ⟨0, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h0, hr0⟩, Or.inl rfl⟩, rfl⟩
    | succ d ih =>
      intro hd hrd
      by_cases hprev : inSep k (p d) = true
      · exact ⟨d + 1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hd, hrd⟩, Or.inr hprev⟩, rfl⟩
      · have hprev_f : inSep k (p d) = false := Bool.eq_false_iff.mpr hprev
        obtain ⟨j, hj, heq⟩ := ih (by omega) hprev_f
        refine ⟨j, hj, heq.trans (same_comp_of_adj hk (hblk d (by omega)) (hblk (d + 1) hd)
          (hadj d hd) hprev_f hrd)⟩
  have h1 : (R.image (fun i => comp (p i))).card ≤ starts.card :=
    (card_le_card hsub).trans card_image_le
  have h2 : (starts.erase 0).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun i => i - 1)
    · intro i hi
      obtain ⟨hne0, hst⟩ := mem_erase.mp hi
      obtain ⟨hR, hcond⟩ := mem_filter.mp hst
      obtain ⟨him, _⟩ := mem_filter.mp hR
      have hi' : i < m := mem_range.mp him
      have hsep : inSep k (p (i - 1)) = true := hcond.resolve_left hne0
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only; omega), hsep⟩
    · intro i hi j hj heq
      dsimp only at heq
      have hi0 := (mem_erase.mp hi).1
      have hj0 := (mem_erase.mp hj).1
      omega
  have h3 : starts.card ≤ (starts.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ starts
    · rw [card_erase_of_mem h0]; omega
    · rw [erase_eq_of_notMem h0]; omega
  exact (h1.trans h3).trans (Nat.add_le_add_right h2 1)

private lemma rem_card_le {k m : ℕ} (hk : 0 < k) {p : ℕ → Square}
    (hblk : ∀ i < m, Black (2 * k) (2 * k) (p i))
    (hinj : ∀ i < m, ∀ j < m, p i = p j → i = j) :
    ((Finset.range m).filter (fun i => inSep k (p i) = false)).card ≤
      (((Finset.range m).filter (fun i => inSep k (p i) = false)).image
        (fun i => comp (p i))).card + k := by
  let R := (Finset.range m).filter (fun i => inSep k (p i) = false)
  let C := R.image (fun i => comp (p i))
  have hfib : R.card = ∑ c ∈ C, (R.filter (fun i => comp (p i) = c)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun i => comp (p i)) (t := C)]
    intro i hi
    exact mem_image_of_mem _ hi
  have hbound : ∀ c ∈ C, (R.filter (fun i => comp (p i) = c)).card ≤
      if c.1 + c.2 = k - 1 then 2 else 1 := by
    intro c _
    let F := R.filter (fun i => comp (p i) = c)
    split_ifs with hdiag
    · have hpar : Set.InjOn (fun i => (p i).1 % 2) (F : Set ℕ) := by
        intro i hi j hj heq
        dsimp only at heq
        obtain ⟨hRi, hci⟩ := mem_filter.mp hi
        obtain ⟨hRj, hcj⟩ := mem_filter.mp hj
        have hi' : i < m := mem_range.mp (mem_filter.mp hRi).1
        have hj' : j < m := mem_range.mp (mem_filter.mp hRj).1
        have hbi := hblk i hi'
        have hbj := hblk j hj'
        have hc1 : (p i).1 / 2 = (p j).1 / 2 := (congrArg Prod.fst (hci.trans hcj.symm))
        have hc2 : (p i).2 / 2 = (p j).2 / 2 := (congrArg Prod.snd (hci.trans hcj.symm))
        have hpeq : p i = p j := by
          unfold Black at hbi hbj
          exact Prod.ext (by omega) (by omega)
        exact hinj i hi' j hj' hpeq
      have hmaps : ∀ i ∈ F, (p i).1 % 2 ∈ Finset.range 2 := by
        intro i _; exact mem_range.mpr (by omega)
      exact (Finset.card_le_card_of_injOn _ hmaps hpar).trans_eq (card_range 2)
    · apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨hRi, hci⟩ := mem_filter.mp hi
      obtain ⟨hRj, hcj⟩ := mem_filter.mp hj
      obtain ⟨him, hsepi⟩ := mem_filter.mp hRi
      obtain ⟨hjm, hsepj⟩ := mem_filter.mp hRj
      have hi' : i < m := mem_range.mp him
      have hj' : j < m := mem_range.mp hjm
      have hbi := hblk i hi'
      have hbj := hblk j hj'
      rw [inSep_false_iff k hk] at hsepi hsepj
      have hc1i : (p i).1 / 2 = c.1 := congrArg Prod.fst hci
      have hc2i : (p i).2 / 2 = c.2 := congrArg Prod.snd hci
      have hc1j : (p j).1 / 2 = c.1 := congrArg Prod.fst hcj
      have hc2j : (p j).2 / 2 = c.2 := congrArg Prod.snd hcj
      have hpeq : p i = p j := by
        unfold Black at hbi hbj
        exact Prod.ext (by omega) (by omega)
      exact hinj i hi' j hj' hpeq
  have hsum := Finset.sum_le_sum hbound
  rw [← hfib] at hsum
  have hsplit : ∑ c ∈ C, (if c.1 + c.2 = k - 1 then (2 : ℕ) else 1) =
      C.card + (C.filter (fun c => c.1 + c.2 = k - 1)).card := by
    have h1 : ∀ c ∈ C, (if c.1 + c.2 = k - 1 then (2 : ℕ) else 1) =
        1 + (if c.1 + c.2 = k - 1 then 1 else 0) := by
      intro c _; split_ifs <;> omega
    have h2 : ∑ c ∈ C, (if c.1 + c.2 = k - 1 then (1 : ℕ) else 0) =
        (C.filter (fun c => c.1 + c.2 = k - 1)).card := by
      induction C using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.filter_insert]
        split_ifs <;> simp [ha, ih, add_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, h2]
    simp
  have hCdiag : (C.filter (fun c => c.1 + c.2 = k - 1)).card ≤ k := by
    have hsub : C.filter (fun c => c.1 + c.2 = k - 1) ⊆
        (Finset.range k ×ˢ Finset.range k).filter (fun c => c.1 + c.2 = k - 1) := by
      intro c hc
      obtain ⟨hcC, hcd⟩ := mem_filter.mp hc
      obtain ⟨i, hiR, rfl⟩ := mem_image.mp hcC
      have hb := hblk i (mem_range.mp (mem_filter.mp hiR).1)
      simp only [mem_filter, mem_product, mem_range, comp] at hcd ⊢
      unfold Black at hb
      exact ⟨⟨by omega, by omega⟩, hcd⟩
    exact (card_le_card hsub).trans_eq (diag_card k hk)
  dsimp only [R, C] at hsum hsplit hCdiag ⊢
  omega

private lemma upper_bound (k m : ℕ) (hk : 0 < k) (hm : m ∈ lengths (2 * k) (2 * k)) :
    m ≤ 2 * k ^ 2 - k + 1 := by
  obtain ⟨p, hblk, hinj, hadj⟩ := hm
  have hpart := card_filter_add_not (Finset.range m) (fun i => inSep k (p i) = true)
  have hneg : (Finset.range m).filter (fun i => ¬ inSep k (p i) = true) =
      (Finset.range m).filter (fun i => inSep k (p i) = false) := by
    congr 1; ext i; simp
  rw [hneg, card_range] at hpart
  have hS := sep_card_le hk hblk hinj
  have hC := comp_image_card_le hk hblk hadj
  have hR := rem_card_le hk hblk hinj
  have hsq : k * k = k ^ 2 := (sq k).symm
  have hkle : k ≤ k * k := by nlinarith
  omega

end OMA.Proof_oeis_a075855_R1_H2

theorem OMA.solution : OMA.R_oeis_a075855_R1.H2 := by
  intro k hk
  refine ⟨?_, fun m hm => OMA.Proof_oeis_a075855_R1_H2.upper_bound k m hk hm⟩
  obtain ⟨p, h1, h2, h3, _⟩ := OMA.Proof_oeis_a075855_R1_H2.exists_even_path k hk
  exact ⟨p, h1, h2, h3⟩
