import OMAStatements.S_oeis_a285766
import Mathlib

namespace OMAH186

open OMA.S_oeis_a285766 Finset

lemma mem_board {n : ℕ} {p : Cell} :
    p ∈ board n ↔ 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n := by
  simp [board, square, mem_product, mem_Icc, and_assoc]

lemma mem_inside {n : ℕ} {p : Cell} :
    p ∈ inside n ↔ 1 ≤ p.1 ∧ p.1 ≤ (n:ℤ) - 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ (n:ℤ) - 1 := by
  simp [inside, square, mem_product, mem_Icc, and_assoc]

lemma mem_banks {n : ℕ} {W : Finset Cell} {p : Cell} :
    p ∈ banks n W ↔ p ∈ board n ∧ p ∉ W ∧ ∃ w ∈ W, Rook w p := by
  classical
  unfold banks
  simp [mem_filter, mem_sdiff, and_assoc]

lemma card_board (n : ℕ) : (board n).card = (n+1)^2 := by
  simp [board, square, card_product, Int.card_Icc]
  ring

lemma upper {n v : ℕ} {h : Cell → ℕ} {W : Finset Cell} (hT : Terrain n h)
    (hL : LakeAt n v h W) : v + (banks n W).card ≤ (n+1)^2 + 1 := by
  obtain ⟨-, -, -, -, hB, s, hs, hsv, -⟩ := hL
  have hsub : (banks n W).card ≤ (Icc v ((n+1)^2)).card := by
    apply Finset.card_le_card_of_injOn h
    · intro p hp
      have hpb := (mem_banks.1 hp).1
      simp only [Finset.mem_coe, mem_Icc]
      exact ⟨hB p hp, (hT.range p hpb).2⟩
    · intro p hp q hq hpq
      exact hT.inj (mem_banks.1 hp).1 (mem_banks.1 hq).1 hpq
  have : v ≤ (n+1)^2 := hsv ▸ (hT.range s (mem_banks.1 hs).1).2
  simp at hsub
  omega

lemma achieve {n : ℕ} {W : Finset Cell} {s : Cell} (hO : OneBend n W) (hne : W.Nonempty)
    (hWi : W ⊆ inside n) (hLk : Linked Rook W) (hs : s ∈ banks n W) (hsi : s ∉ inside n) :
    (n+1)^2 + 1 - (banks n W).card ∈ spillLevels n := by
  classical
  set B := banks n W with hBdef
  let kind : Cell → ℕ := fun p => if p ∈ B then (if p = s then 1 else 2) else 0
  let key : Cell → Lex (ℕ × Lex (ℤ × ℤ)) := fun p => toLex (kind p, toLex p)
  let h : Cell → ℕ := fun p => ((board n).filter (fun q => key q < key p)).card + 1
  have hkinj : Function.Injective key := by
    intro a b hab
    simp only [key] at hab
    have := congrArg (fun z => (ofLex z).2) hab
    simpa using this
  have hmono : ∀ a b, key a ≤ key b → h a ≤ h b := by
    intro a b hab
    simp only [h]
    have : (board n).filter (fun q => key q < key a) ⊆ (board n).filter (fun q => key q < key b) := by
      intro q hq
      simp only [mem_filter] at hq ⊢
      exact ⟨hq.1, lt_of_lt_of_le hq.2 hab⟩
    have := card_le_card this
    omega
  have hsmono : ∀ a b, a ∈ board n → key a < key b → h a < h b := by
    intro a b ha hab
    simp only [h]
    have hsub : (board n).filter (fun q => key q < key a) ⊂ (board n).filter (fun q => key q < key b) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨a, ?_, ?_⟩
        · simp [mem_filter, ha, hab]
        · simp
      · intro q hq
        simp only [mem_filter] at hq ⊢
        exact ⟨hq.1, lt_trans hq.2 hab⟩
    have := card_lt_card hsub
    omega
  have hlt : ∀ a b, kind a < kind b → key a < key b := by
    intro a b hab
    simp only [key]
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl hab
  have hlt2 : ∀ a b, key a < key b → kind a ≤ kind b := by
    intro a b hab
    simp only [key] at hab
    rw [Prod.Lex.toLex_lt_toLex] at hab
    rcases hab with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le
  have hBsub : B ⊆ board n := fun p hp => (mem_banks.1 hp).1
  have hcB : B.card ≤ (n+1)^2 := card_board n ▸ card_le_card hBsub
  have hks : kind s = 1 := by simp [kind, hs]
  have hsb : s ∈ board n := hBsub hs
  have hsv : h s = (n+1)^2 + 1 - B.card := by
    have : (board n).filter (fun q => key q < key s) = board n \ B := by
      ext q
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hq, hlt'⟩
        refine ⟨hq, fun hqB => ?_⟩
        have := hlt2 _ _ hlt'
        by_cases hqs : q = s
        · subst hqs; exact lt_irrefl _ hlt'
        · simp [kind, hqB, hqs, hs] at this
      · rintro ⟨hq, hqB⟩
        refine ⟨hq, hlt _ _ ?_⟩
        simp [kind, hqB, hs]
    simp only [h]
    rw [this, card_sdiff_of_subset hBsub, card_board]
    omega
  have hT : Terrain n h := by
    refine ⟨fun p hp => ⟨by simp [h], ?_⟩, ?_⟩
    · simp only [h]
      have : (board n).filter (fun q => key q < key p) ⊆ (board n).erase p := by
        intro q hq
        simp only [mem_filter, mem_erase] at hq ⊢
        exact ⟨fun hqp => by subst hqp; exact lt_irrefl _ hq.2, hq.1⟩
      have h1 := card_le_card this
      rw [card_erase_of_mem hp, card_board] at h1
      have : 0 < (n+1)^2 := by positivity
      omega
    · intro a ha b hb hab
      by_contra hne
      have hk : key a ≠ key b := fun e => hne (hkinj e)
      rcases lt_or_gt_of_ne hk with h1 | h1
      · exact absurd hab (hsmono a b ha h1).ne
      · exact absurd hab (hsmono b a hb h1).ne'
  refine Or.inr ⟨h, W, hT, hO, hne, hWi, hLk, ?_, ?_, s, hs, hsv, s, ?_, Relation.ReflTransGen.refl⟩
  · intro w hw
    have hwB : w ∉ B := fun hwB => (mem_banks.1 hwB).2.1 hw
    have hwb : w ∈ board n := by
      have := mem_inside.1 (hWi hw); rw [mem_board]; omega
    rw [← hsv]
    exact hsmono w s hwb (hlt _ _ (by simp [kind, hwB, hs]))
  · intro p hp
    rw [← hsv]
    apply hmono
    by_cases hps : p = s
    · subst hps; exact le_rfl
    · have hpB : p ∈ B := hp
      exact (hlt _ _ (by simp [kind, hpB, hps, hs])).le
  · exact mem_sdiff.2 ⟨hsb, hsi⟩

noncomputable def W11 (n : ℕ) : Finset Cell :=
  Icc 1 ((n:ℤ)-1) ×ˢ {1} ∪ {1} ×ˢ Icc 1 ((n:ℤ)-1)

noncomputable def E11 (n : ℕ) : Finset Cell :=
  (Icc 1 ((n:ℤ)-1) ×ˢ {0}) ∪ ({0} ×ˢ Icc 1 ((n:ℤ)-1)) ∪ (Icc 2 ((n:ℤ)-1) ×ˢ {2}) ∪
    ({2} ×ˢ Icc 3 ((n:ℤ)-1)) ∪ {((n:ℤ), 1), (1, (n:ℤ))}

lemma banks_W11 {n : ℕ} (hn : 3 ≤ n) : banks n (W11 n) = E11 n := by
  ext ⟨a, b⟩
  rw [mem_banks]
  simp only [W11, E11, mem_board, Rook, mem_union, mem_product, mem_Icc, mem_singleton,
    mem_insert, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨hb, hnw, c, d, hw, hR⟩
    omega
  · intro h
    refine ⟨by omega, by omega, ?_⟩
    rcases h with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h | h)
    · exact ⟨a, 1, by omega, by omega⟩
    · exact ⟨1, b, by omega, by omega⟩
    · exact ⟨a, 1, by omega, by omega⟩
    · exact ⟨1, b, by omega, by omega⟩
    · exact ⟨(n:ℤ)-1, 1, by omega, by omega⟩
    · exact ⟨1, (n:ℤ)-1, by omega, by omega⟩

lemma card_E11 {n : ℕ} (hn : 3 ≤ n) : (E11 n).card = 4 * n - 5 := by
  unfold E11
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_union_of_disjoint]
  · simp only [card_product, Int.card_Icc, card_singleton]
    rw [card_insert_of_notMem (by simp; omega), card_singleton]
    omega
  all_goals
    rw [disjoint_left]
    rintro ⟨a, b⟩
    simp only [mem_union, mem_product, mem_Icc, mem_singleton, mem_insert, Prod.mk.injEq]
    omega

lemma linked_W11 (n : ℕ) : Linked Rook (W11 n) := by
  intro f hf
  have mem : ∀ a b : ℤ, (a, b) ∈ W11 n ↔ (1 ≤ a ∧ a ≤ (n:ℤ)-1 ∧ b = 1) ∨ (a = 1 ∧ 1 ≤ b ∧ b ≤ (n:ℤ)-1) := by
    intro a b
    simp only [W11, mem_union, mem_product, mem_Icc, mem_singleton]
    omega
  have row : ∀ k : ℕ, (k:ℤ) + 1 ≤ (n:ℤ) - 1 → f ((k:ℤ)+1, 1) = f (1, 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← ih (by push_cast at hk; omega)]
      symm
      apply hf
      · rw [mem]; omega
      · rw [mem]; omega
      · dsimp only [Rook]; omega
  have col : ∀ k : ℕ, (k:ℤ) + 1 ≤ (n:ℤ) - 1 → f (1, (k:ℤ)+1) = f (1, 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← ih (by push_cast at hk; omega)]
      symm
      apply hf
      · rw [mem]; omega
      · rw [mem]; omega
      · dsimp only [Rook]; omega
  have key : ∀ p ∈ W11 n, f p = f (1, 1) := by
    rintro ⟨a, b⟩ hp
    rw [mem] at hp
    rcases hp with ⟨h1, h2, rfl⟩ | ⟨rfl, h1, h2⟩
    · have := row (a-1).toNat (by omega)
      rwa [show (((a-1).toNat : ℕ) : ℤ) + 1 = a by omega] at this
    · have := col (b-1).toNat (by omega)
      rwa [show (((b-1).toNat : ℕ) : ℤ) + 1 = b by omega] at this
  intro p hp q hq
  rw [key p hp, key q hq]

def sig (fx fy : Bool) (n : ℕ) (p : Cell) : Cell :=
  (if fx then (n:ℤ) - p.1 else p.1, if fy then (n:ℤ) - p.2 else p.2)

lemma sig_sig (fx fy : Bool) (n : ℕ) (p : Cell) : sig fx fy n (sig fx fy n p) = p := by
  cases fx <;> cases fy <;> simp [sig]

lemma mem_image_sig {fx fy : Bool} {n : ℕ} {W : Finset Cell} {p : Cell} :
    p ∈ W.image (sig fx fy n) ↔ sig fx fy n p ∈ W := by
  constructor
  · rintro hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    rwa [sig_sig]
  · intro hp
    exact mem_image.2 ⟨_, hp, sig_sig _ _ _ _⟩

lemma rook_sig (fx fy : Bool) (n : ℕ) (p q : Cell) :
    Rook (sig fx fy n p) (sig fx fy n q) ↔ Rook p q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  cases fx <;> cases fy <;> simp only [sig, Rook] <;> simp <;> omega

lemma board_sig (fx fy : Bool) (n : ℕ) (p : Cell) :
    sig fx fy n p ∈ board n ↔ p ∈ board n := by
  obtain ⟨a, b⟩ := p
  cases fx <;> cases fy <;> simp only [sig, mem_board] <;> simp <;> omega

lemma banks_sig {fx fy : Bool} {n : ℕ} {W : Finset Cell} {p : Cell} :
    p ∈ banks n (W.image (sig fx fy n)) ↔ sig fx fy n p ∈ banks n W := by
  rw [mem_banks, mem_banks, mem_image_sig, board_sig]
  constructor
  · rintro ⟨h1, h2, w, hw, hR⟩
    refine ⟨h1, h2, sig fx fy n w, mem_image_sig.1 hw, ?_⟩
    rw [rook_sig]; exact hR
  · rintro ⟨h1, h2, w, hw, hR⟩
    refine ⟨h1, h2, sig fx fy n w, mem_image_sig.2 (by rwa [sig_sig]), ?_⟩
    rw [← rook_sig fx fy n, sig_sig]; exact hR

lemma card_banks_sig (fx fy : Bool) (n : ℕ) (W : Finset Cell) :
    (banks n (W.image (sig fx fy n))).card = (banks n W).card := by
  have : banks n (W.image (sig fx fy n)) = (banks n W).image (sig fx fy n) := by
    ext p
    rw [banks_sig, mem_image_sig]
  rw [this, card_image_of_injective]
  intro a b hab
  rw [← sig_sig fx fy n a, hab, sig_sig]

lemma onebend_eq {n : ℕ} {W : Finset Cell} (hn : 2 ≤ n) (hO : OneBend n W) :
    ∃ fx fy, W = (W11 n).image (sig fx fy n) := by
  obtain ⟨x, x', y, y', h1, h2, h3, h4, rfl⟩ := hO
  rw [h1, h2, h3, h4]
  have hx : x = 1 ∨ x = (n:ℤ) - 1 := by omega
  have hy : y = 1 ∨ y = (n:ℤ) - 1 := by omega
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · refine ⟨false, false, ?_⟩
    ext ⟨a, b⟩; rw [mem_image_sig]
    simp only [sig, W11, mem_union, mem_product, mem_Icc, mem_singleton]; simp; try omega
  · refine ⟨false, true, ?_⟩
    ext ⟨a, b⟩; rw [mem_image_sig]
    simp only [sig, W11, mem_union, mem_product, mem_Icc, mem_singleton]; simp; try omega
  · refine ⟨true, false, ?_⟩
    ext ⟨a, b⟩; rw [mem_image_sig]
    simp only [sig, W11, mem_union, mem_product, mem_Icc, mem_singleton]; simp; try omega
  · refine ⟨true, true, ?_⟩
    ext ⟨a, b⟩; rw [mem_image_sig]
    simp only [sig, W11, mem_union, mem_product, mem_Icc, mem_singleton]; simp; try omega

lemma card_banks_W11_two : (banks 2 (W11 2)).card = 4 := by
  have : banks 2 (W11 2) = {(0, 1), (2, 1), (1, 0), (1, 2)} := by
    ext ⟨a, b⟩
    rw [mem_banks]
    simp only [W11, mem_board, Rook, mem_union, mem_product, mem_Icc, mem_singleton,
      mem_insert, Prod.mk.injEq, Prod.exists]
    push_cast
    constructor
    · rintro ⟨hb, hnw, c, d, hw, hR⟩
      omega
    · intro h
      refine ⟨by omega, by omega, 1, 1, by omega, by omega⟩
  rw [this]
  rfl

lemma hs_eq {n : ℕ} (hn : 2 ≤ n) :
    highestSpill n = (n+1)^2 + 1 - (banks n (W11 n)).card := by
  unfold highestSpill
  apply IsGreatest.csSup_eq
  constructor
  · apply achieve (s := (0, 1))
    · refine ⟨1, (n:ℤ)-1, 1, (n:ℤ)-1, by omega, by omega, by omega, by omega, ?_⟩
      rw [min_eq_left (by omega), max_eq_right (by omega)]
      rfl
    · exact ⟨(1, 1), by simp [W11]; omega⟩
    · rintro ⟨a, b⟩ hp
      simp only [W11, mem_union, mem_product, mem_Icc, mem_singleton] at hp
      rw [mem_inside]
      omega
    · exact linked_W11 n
    · rw [mem_banks, mem_board]
      refine ⟨by simp; omega, ?_, (1, 1), ?_, ?_⟩
      · simp [W11]
      · simp [W11]; omega
      · dsimp only [Rook]; omega
    · rw [mem_inside]; simp
  · rintro v (rfl | ⟨h, W, hT, hO, hL⟩)
    · exact Nat.zero_le _
    · have := upper hT hL
      obtain ⟨fx, fy, rfl⟩ := onebend_eq hn hO
      rw [card_banks_sig] at this
      omega

lemma hs_small {n : ℕ} (hn : n ≤ 1) : highestSpill n = 0 := by
  unfold highestSpill
  apply IsGreatest.csSup_eq
  refine ⟨Or.inl rfl, ?_⟩
  rintro v (rfl | ⟨h, W, hT, hO, hL⟩)
  · exact le_rfl
  · exfalso
    obtain ⟨w, hw⟩ := hL.1
    have := mem_inside.1 (hL.2.1 hw)
    omega

lemma hs_big {n : ℕ} (hn : 3 ≤ n) : (highestSpill n : ℤ) = (n:ℤ)^2 - 2*n + 7 := by
  have h1 := hs_eq (by omega : 2 ≤ n)
  rw [banks_W11 hn, card_E11 hn] at h1
  have hX : 4 * n ≤ (n+1)^2 := by nlinarith
  have h2 : highestSpill n + 4 * n = (n+1)^2 + 6 := by omega
  have h3 := congrArg (Nat.cast : ℕ → ℤ) h2
  push_cast at h3
  linear_combination h3

lemma hs_two : highestSpill 2 = 6 := by
  rw [hs_eq le_rfl, card_banks_W11_two]
  norm_num

end OMAH186

open OMA.S_oeis_a285766 OMAH186 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a285766.main := by
  refine ⟨fun n hn => hs_big (by omega), fun n hn => ?_, ?_⟩
  · rw [hs_big (by omega), hs_big (by omega : 3 ≤ n - 1), hs_big (by omega : 3 ≤ n - 2),
      hs_big (by omega : 3 ≤ n - 3)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega]
    ring
  · have eL : series highestSpill * (1 - X) ^ 3 = series highestSpill - series highestSpill * X ^ 1
        - series highestSpill * X ^ 1 - series highestSpill * X ^ 1 + series highestSpill * X ^ 2
        + series highestSpill * X ^ 2 + series highestSpill * X ^ 2 - series highestSpill * X ^ 3 := by
      ring
    have eR : (X ^ 2 * (6 - 8 * X + 3 * X ^ 2 + X ^ 3) : Series) =
        C (6 : ℤ) * X ^ 2 - C (8 : ℤ) * X ^ 3 + C (3 : ℤ) * X ^ 4 + C (1 : ℤ) * X ^ 5 := by
      simp only [map_ofNat, map_one]
      ring
    rw [eL, eR]
    ext k
    simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C, series, coeff_mk]
    match k with
    | 0 => simp [hs_small]
    | 1 => simp [hs_small]
    | 2 => simp [hs_small, hs_two]
    | 3 => simp [hs_small, hs_two, hs_big]
    | 4 => simp [hs_small, hs_two, hs_big]
    | 5 => simp [hs_two, hs_big]
    | k + 6 =>
      simp
      rw [hs_big (by omega), hs_big (by omega), hs_big (by omega), hs_big (by omega)]
      push_cast
      ring
