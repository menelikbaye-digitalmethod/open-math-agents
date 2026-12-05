import OMAStatements.S_oeis_a278212

/-
The bishop/queen floor relation. Affine line certificates give the bishop
maximum 4(n-2)^2 for n>=6 and the queen maximum 8(n-2)^2 for n>=10.
Finite integer certificates and explicit placements handle the small boards.

Statement credit: @max-otc, PR #57429. Source: OEIS A278212 and A275815,
https://oeis.org/A278212 and https://oeis.org/A275815 (unrefereed database).
Conjectures: Peter Kagey and Alec Jones. Border lower bound: Chai Wah Wu.
Independent diagonal upper bound: Andrew Howroyd, A278212 comment, 2023.

Prior art: Jeffrey Shen (2016) and Christian Sievers (2019), answers to Peter
Kagey, Greatest number of non-attacking moves that queens can make on an
n x n chess board, https://math.stackexchange.com/questions/2060592/
(unrefereed forum). Our affine potentials preceded reading these answers.
Finite certificate proposals used lp_solve5.5, Michel Berkelaar, Kjell Eikland
and Peter Notebaert, https://lpsolve.sourceforge.net/5.5/FAQ.htm
(unrefereed software/documentation). Lean checks the integer certificates.
All Lean proof and certificate-generation code here is independent.
Noncomputable annotations suppress unused executable code.
-/

noncomputable section

namespace Chess278212Coverage

open Finset

noncomputable def visiblePrior {α : Type*} [LinearOrder α] (S : Finset α) (p x : α) : Prop :=
  p < x ∧ ∀ q ∈ S, p < q → q ≤ x → False

noncomputable instance {α : Type*} [LinearOrder α] (S : Finset α) (p x : α) :
    Decidable (visiblePrior S p x) := by
  unfold visiblePrior
  infer_instance

noncomputable def visiblePrior_card {α : Type*} [LinearOrder α] (S : Finset α) (x : α) :
    (S.filter fun p => visiblePrior S p x).card =
      if x ∉ S ∧ ∃ p ∈ S, p < x then 1 else 0 := by
  classical
  by_cases hx : x ∉ S ∧ ∃ p ∈ S, p < x
  · rw [if_pos hx]
    have hT : (S.filter fun p => p < x).Nonempty := by
      obtain ⟨p, hp, hpx⟩ := hx.2
      exact ⟨p, mem_filter.mpr ⟨hp, hpx⟩⟩
    let m := (S.filter fun p => p < x).max' hT
    have hm := mem_filter.mp ((S.filter fun p => p < x).max'_mem hT)
    have heq : (S.filter fun p => visiblePrior S p x) = {m} := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpS, hpx, hpblock⟩ := mem_filter.mp hp
        have hpm : p ≤ m :=
          (S.filter fun p => p < x).le_max' p (mem_filter.mpr ⟨hpS, hpx⟩)
        have hpeq : p = m := by
          by_contra hne
          exact hpblock m hm.1 (lt_of_le_of_ne hpm hne) (le_of_lt hm.2)
        exact mem_singleton.mpr hpeq
      · intro hp
        have hpeq := mem_singleton.mp hp
        subst p
        refine mem_filter.mpr ⟨hm.1, hm.2, ?_⟩
        intro q hq hmq hqx
        have hqx' : q < x := lt_of_le_of_ne hqx (fun h => hx.1 (h ▸ hq))
        have hqm : q ≤ m :=
          (S.filter fun p => p < x).le_max' q (mem_filter.mpr ⟨hq, hqx'⟩)
        exact (not_lt_of_ge hqm) hmq
    simp [heq]
  · rw [if_neg hx]
    have heq : (S.filter fun p => visiblePrior S p x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpS, hpx, hpblock⟩ := mem_filter.mp hp
      apply hx
      exact ⟨fun hxS => hpblock x hxS hpx le_rfl, p, hpS, hpx⟩
    simp [heq]

noncomputable def visibility_count {α : Type*} [LinearOrder α] (T S : Finset α) :
    (∑ p ∈ S, (T.filter fun x => visiblePrior S p x).card) =
      (T.filter fun x => x ∉ S ∧ ∃ p ∈ S, p < x).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simpa only [card_filter] using visiblePrior_card S x

noncomputable def lineScore (L : ℕ) (S : Finset ℕ) : ℤ :=
  if h : S.Nonempty then
    (L : ℤ) + S.max' h - S.min' h + 1 - 2 * S.card
  else 0

noncomputable def upperTargets (L : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range L).filter fun x => x ∉ S ∧ ∃ p ∈ S, p < x

noncomputable def lowerTargets (L : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range L).filter fun x => x ∉ S ∧ ∃ p ∈ S, x < p

noncomputable def coverage_eq_score (L : ℕ) (S : Finset ℕ) (hS : S ⊆ range L) :
    ((upperTargets L S).card : ℤ) + (lowerTargets L S).card = lineScore L S := by
  classical
  by_cases hne : S.Nonempty
  · have hf := S.min'_mem hne
    have hl := S.max'_mem hne
    have hfL : S.min' hne < L := mem_range.mp (hS hf)
    have hmin (x : ℕ) : (∃ p ∈ S, p < x) ↔ S.min' hne < x := by
      constructor
      · rintro ⟨p, hp, hpx⟩
        exact lt_of_le_of_lt (S.min'_le p hp) hpx
      · intro hx
        exact ⟨_, hf, hx⟩
    have hmax (x : ℕ) : (∃ p ∈ S, x < p) ↔ x < S.max' hne := by
      constructor
      · rintro ⟨p, hp, hxp⟩
        exact lt_of_lt_of_le hxp (S.le_max' p hp)
      · intro hx
        exact ⟨_, hl, hx⟩
    have hu : upperTargets L S = (Ioo (S.min' hne) L) \ S.erase (S.min' hne) := by
      ext x
      simp only [upperTargets, mem_filter, mem_range, hmin, mem_sdiff, mem_Ioo, mem_erase]
      constructor
      · rintro ⟨hxL, hxS, hfx⟩
        exact ⟨⟨hfx, hxL⟩, fun h => hxS h.2⟩
      · rintro ⟨⟨hfx, hxL⟩, hxS⟩
        exact ⟨hxL, fun h => hxS ⟨by omega, h⟩, hfx⟩
    have hd : lowerTargets L S = (range (S.max' hne)) \ S.erase (S.max' hne) := by
      ext x
      simp only [lowerTargets, mem_filter, mem_range, hmax, mem_sdiff, mem_erase]
      constructor
      · rintro ⟨hxL, hxS, hxl⟩
        exact ⟨hxl, fun h => hxS h.2⟩
      · rintro ⟨hxl, hxS⟩
        have hlL : S.max' hne < L := mem_range.mp (hS hl)
        exact ⟨by omega, fun h => hxS ⟨by omega, h⟩, hxl⟩
    have huSub : S.erase (S.min' hne) ⊆ Ioo (S.min' hne) L := by
      intro x hx
      obtain ⟨hxf, hxS⟩ := mem_erase.mp hx
      have hfx := S.min'_le x hxS
      have hxL := mem_range.mp (hS hxS)
      exact mem_Ioo.mpr ⟨by omega, hxL⟩
    have hdSub : S.erase (S.max' hne) ⊆ range (S.max' hne) := by
      intro x hx
      obtain ⟨hxl, hxS⟩ := mem_erase.mp hx
      have hxl' := S.le_max' x hxS
      exact mem_range.mpr (by omega)
    have huCard := card_sdiff_add_card_eq_card huSub
    have hdCard := card_sdiff_add_card_eq_card hdSub
    rw [← hu, Nat.card_Ioo] at huCard
    rw [← hd, card_range] at hdCard
    have hfCard := S.card_erase_add_one hf
    have hlCard := S.card_erase_add_one hl
    simp only [lineScore, dif_pos hne]
    omega
  · have h0 : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [h0, lineScore, upperTargets, lowerTargets]

end Chess278212Coverage

namespace Chess278212Coverage

open Finset

structure LocalCertificate where
  len : ℕ
  scale : ℕ
  constant : ℤ
  weights : List ℤ
  positive : Finset ℕ
  negative : Finset ℕ

noncomputable def checkLocal (c : LocalCertificate) : Prop :=
  ∀ T ∈ (range c.len).powerset, c.positive ⊆ T → Disjoint c.negative T →
    (c.scale : ℤ) * lineScore c.len T ≤
      c.constant + ∑ i ∈ T, c.weights.getD i 0

noncomputable instance (c : LocalCertificate) : Decidable (checkLocal c) := by
  unfold checkLocal
  infer_instance

noncomputable def local_bound (c : LocalCertificate) (hc : checkLocal c) (T : Finset ℕ)
    (hT : T ⊆ range c.len) (hP : c.positive ⊆ T) (hN : Disjoint c.negative T) :
    (c.scale : ℤ) * lineScore c.len T ≤
      c.constant + ∑ i ∈ T, c.weights.getD i 0 :=
  hc T (mem_powerset.mpr hT) hP hN

end Chess278212Coverage

namespace Chess278212

open Finset

noncomputable def lineScore (L : ℕ) (S : Finset ℕ) : ℤ :=
  if h : S.Nonempty then
    (L : ℤ) + S.max' h - S.min' h + 1 - 2 * S.card
  else 0

noncomputable def lineScore_singleton (L p : ℕ) :
    lineScore L {p} = (L : ℤ) - 1 := by
  simp [lineScore]
  omega

noncomputable def lineScore_le_weights
    (L : ℕ) (S : Finset ℕ) (K c : ℤ) (a : ℕ → ℤ)
    (hS : S ⊆ range L) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (ha : ∀ i < L, -2 * K ≤ a i)
    (hsingle : ∀ i < L, K * ((L : ℤ) - 1) ≤ c + a i)
    (hpair : ∀ i < L, ∀ j < L, i < j →
      K * ((L : ℤ) + j - i - 3) ≤ c + a i + a j) :
    K * lineScore L S ≤ c + ∑ i ∈ S, a i := by
  by_cases hne : S.Nonempty
  · have hf := S.min'_mem hne
    have hl := S.max'_mem hne
    have hfL : S.min' hne < L := mem_range.mp (hS hf)
    have hlL : S.max' hne < L := mem_range.mp (hS hl)
    by_cases heq : S.min' hne = S.max' hne
    · have hsingleton : S = {S.min' hne} := by
        ext i
        constructor
        · intro hi
          simp only [mem_singleton]
          have h1 := S.min'_le i hi
          have h2 := S.le_max' i hi
          omega
        · intro hi
          rcases mem_singleton.mp hi with rfl
          exact hf
      rw [hsingleton, lineScore_singleton]
      simpa using hsingle (S.min' hne) hfL
    · have hfl : S.min' hne < S.max' hne :=
        lt_of_le_of_ne (S.min'_le_max' hne) heq
      have hlE : S.max' hne ∈ S.erase (S.min' hne) := by
        simp only [mem_erase]
        exact ⟨Ne.symm heq, hl⟩
      have hcard1 := S.card_erase_add_one hf
      have hcard2 := (S.erase (S.min' hne)).card_erase_add_one hlE
      have hsum1 := sum_erase_add S a hf
      have hsum2 := sum_erase_add (S.erase (S.min' hne)) a hlE
      have hrest :
          (-2 * K) * (((S.erase (S.min' hne)).erase (S.max' hne)).card : ℤ) ≤
            ∑ i ∈ (S.erase (S.min' hne)).erase (S.max' hne), a i := by
        calc
          _ = ∑ _i ∈ (S.erase (S.min' hne)).erase (S.max' hne), (-2 * K) := by
            simp [mul_comm]
          _ ≤ _ := sum_le_sum fun i hi =>
            ha i (mem_range.mp (hS (mem_of_mem_erase (mem_of_mem_erase hi))))
      have hp := hpair (S.min' hne) hfL (S.max' hne) hlL hfl
      simp only [lineScore, dif_pos hne]
      have hc1 : (((S.erase (S.min' hne)).card : ℕ) : ℤ) + 1 = S.card := by
        exact_mod_cast hcard1
      have hc2 : ((((S.erase (S.min' hne)).erase (S.max' hne)).card : ℕ) : ℤ) + 1 =
          (S.erase (S.min' hne)).card := by
        exact_mod_cast hcard2
      have hcc : ((((S.erase (S.min' hne)).erase (S.max' hne)).card : ℕ) : ℤ) =
          (S.card : ℤ) - 2 := by omega
      rw [hcc] at hrest
      nlinarith
  · have h0 : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [h0, lineScore, hc]

end Chess278212

namespace Chess278212Coverage

open Finset

noncomputable def checkFast (c : LocalCertificate) : Prop :=
  0 ≤ c.constant ∧ ∀ i ∈ range c.len,
    -2 * (c.scale : ℤ) ≤ c.weights.getD i 0 ∧
    (c.scale : ℤ) * ((c.len : ℤ) - 1) ≤ c.constant + c.weights.getD i 0 ∧
    ∀ j ∈ range c.len, i < j →
      (c.scale : ℤ) * ((c.len : ℤ) + j - i - 3) ≤
        c.constant + c.weights.getD i 0 + c.weights.getD j 0

noncomputable instance (c : LocalCertificate) : Decidable (checkFast c) := by
  unfold checkFast
  infer_instance

noncomputable def fast_local (c : LocalCertificate) (hc : checkFast c) : checkLocal c := by
  intro T hT hP hN
  exact Chess278212.lineScore_le_weights c.len T c.scale c.constant (fun i => c.weights.getD i 0)
    (mem_powerset.mp hT) (by omega) hc.1
    (fun i hi => (hc.2 i (mem_range.mpr hi)).1)
    (fun i hi => (hc.2 i (mem_range.mpr hi)).2.1)
    (fun i hi j hj hij => (hc.2 i (mem_range.mpr hi)).2.2 j (mem_range.mpr hj) hij)

end Chess278212Coverage

namespace Chess278212

structure GoodLine (L : ℕ) (K c : ℤ) (a : ℕ → ℤ) : Prop where
  constant_nonneg : 0 ≤ c
  weight_lower : ∀ i < L, -2 * K ≤ a i
  single : ∀ i < L, K * ((L : ℤ) - 1) ≤ c + a i
  pair : ∀ i < L, ∀ j < L, i < j →
    K * ((L : ℤ) + j - i - 3) ≤ c + a i + a j

noncomputable def endWeight (L : ℕ) (edge middle : ℤ) (i : ℕ) : ℤ :=
  if i = 0 ∨ i + 1 = L then edge else middle

noncomputable def queenDiagonalC (n L : ℕ) : ℤ :=
  if L = 1 then 0 else
  if L = 2 then 4 else
  if L = 3 then 6 else
  if L = 4 then 8 else
  if L = 5 then 12 else
  if n ≤ L + 2 then 4 * L - 16 else 4 * L - 12

noncomputable def queenDiagonalA (n L i : ℕ) : ℤ :=
  if L = 1 then 0 else
  if L = 2 then -2 else
  if L = 3 then endWeight L (-1) (-2) i else
  if L = 4 then endWeight L 0 (-2) i else
  if L = 5 then (if i = 1 ∨ i + 2 = L then -2 else 0) else
  if n ≤ L + 2 then
    (if i = 0 ∨ i + 1 = L then 4 else
      if i = 1 ∨ i + 2 = L then 2 else 0)
  else endWeight L 2 0 i

set_option maxHeartbeats 1000000 in
noncomputable def queen_diagonal_good (n L : ℕ) (hn : 10 ≤ n) (hL : 1 ≤ L) (hLn : L ≤ n) :
    GoodLine L 2 (queenDiagonalC n L) (queenDiagonalA n L) := by
  constructor
  · simp only [queenDiagonalC]
    split_ifs <;> omega
  · intro i hi
    simp only [queenDiagonalA, endWeight]
    split_ifs <;> omega
  · intro i hi
    simp only [queenDiagonalC, queenDiagonalA, endWeight]
    split_ifs <;> omega
  · intro i hi j hj hij
    simp only [queenDiagonalC, queenDiagonalA, endWeight]
    split_ifs <;> omega

noncomputable def queenBoundaryC (n : ℕ) : ℤ := 4 * n - 4

noncomputable def queenBoundaryA (n i : ℕ) : ℤ := endWeight n (-2) (-4) i

noncomputable def queen_boundary_good (n : ℕ) (hn : 2 ≤ n) :
    GoodLine n 2 (queenBoundaryC n) (queenBoundaryA n) := by
  constructor
  · simp only [queenBoundaryC]
    omega
  · intro i hi
    simp only [queenBoundaryA, endWeight]
    split_ifs <;> omega
  · intro i hi
    simp only [queenBoundaryC, queenBoundaryA, endWeight]
    split_ifs <;> omega
  · intro i hi j hj hij
    simp only [queenBoundaryC, queenBoundaryA, endWeight]
    split_ifs <;> omega

noncomputable def queenInteriorC (n : ℕ) (b : ℤ) : ℤ := 4 * n - 8 - 2 * b

noncomputable def queenInteriorA (n : ℕ) (b : ℤ) (i : ℕ) : ℤ := endWeight n b 0 i

noncomputable def queen_interior_good (n : ℕ) (b : ℤ) (hn : 6 ≤ n) (hb : 0 ≤ b) (hb2 : b ≤ 2) :
    GoodLine n 2 (queenInteriorC n b) (queenInteriorA n b) := by
  constructor
  · simp only [queenInteriorC]
    omega
  · intro i hi
    simp only [queenInteriorA, endWeight]
    split_ifs <;> omega
  · intro i hi
    simp only [queenInteriorC, queenInteriorA, endWeight]
    split_ifs <;> omega
  · intro i hi j hj hij
    simp only [queenInteriorC, queenInteriorA, endWeight]
    split_ifs <;> omega

noncomputable def bishopDiagonalC (n L : ℕ) : ℤ :=
  if L = 1 then 0 else
  if L = 2 then 2 else
  if L + 1 = n then 2 * L - 6 else 2 * L - 4

noncomputable def bishopDiagonalA (n L i : ℕ) : ℤ :=
  if L = 1 then 0 else
  if L = 2 then -1 else
  if L + 1 = n then endWeight L 1 0 i else 0

noncomputable def bishop_diagonal_good (n L : ℕ) (hn : 6 ≤ n) (hL : 1 ≤ L) (hLn : L ≤ n) :
    GoodLine L 1 (bishopDiagonalC n L) (bishopDiagonalA n L) := by
  constructor
  · simp only [bishopDiagonalC]
    split_ifs <;> omega
  · intro i hi
    simp only [bishopDiagonalA, endWeight]
    split_ifs <;> omega
  · intro i hi
    simp only [bishopDiagonalC, bishopDiagonalA, endWeight]
    split_ifs <;> omega
  · intro i hi j hj hij
    simp only [bishopDiagonalC, bishopDiagonalA, endWeight]
    split_ifs <;> omega

end Chess278212

namespace Chess278212

open Finset

noncomputable def rowKeys (n : ℕ) : Finset (ℕ × ℕ) := {0, 1} ×ˢ range n

noncomputable def diagonalKeys (n : ℕ) : Finset (ℕ × ℕ) :=
  ({2, 5} ×ˢ {0}) ∪ ({3, 4, 6, 7} ×ˢ range (n - 1))

noncomputable def boardKeys (n : ℕ) (queen : Bool) : Finset (ℕ × ℕ) :=
  if queen then rowKeys n ∪ diagonalKeys n else diagonalKeys n

noncomputable def lineLen (n : ℕ) (l : ℕ × ℕ) : ℕ :=
  if l.1 = 0 ∨ l.1 = 1 ∨ l.1 = 2 ∨ l.1 = 5 then n else n - 1 - l.2

noncomputable def lineStart (n : ℕ) (l : ℕ × ℕ) : ℤ × ℤ :=
  if l.1 = 0 then (l.2, 0) else
  if l.1 = 1 then (0, l.2) else
  if l.1 = 2 then (0, 0) else
  if l.1 = 3 then (l.2 + 1, 0) else
  if l.1 = 4 then (0, l.2 + 1) else
  if l.1 = 5 then (0, (n : ℤ) - 1) else
  if l.1 = 6 then (l.2 + 1, (n : ℤ) - 1) else
    (0, (n : ℤ) - 2 - l.2)

noncomputable def lineDirection (l : ℕ × ℕ) : ℤ × ℤ :=
  if l.1 = 0 then (0, 1) else
  if l.1 = 1 then (1, 0) else
  if l.1 = 2 ∨ l.1 = 3 ∨ l.1 = 4 then (1, 1) else (1, -1)

noncomputable def linePoint (n : ℕ) (l : ℕ × ℕ) (j : ℤ) : ℤ × ℤ :=
  ((lineStart n l).1 + j * (lineDirection l).1,
    (lineStart n l).2 + j * (lineDirection l).2)

noncomputable def row_key_cases (n : ℕ) (l : ℕ × ℕ) (hl : l ∈ rowKeys n) :
    (l.1 = 0 ∨ l.1 = 1) ∧ l.2 < n := by
  simpa only [rowKeys, mem_product, mem_insert, mem_singleton, mem_range] using hl

noncomputable def diagonal_key_cases (n : ℕ) (l : ℕ × ℕ) (hl : l ∈ diagonalKeys n) :
    ((l.1 = 2 ∨ l.1 = 5) ∧ l.2 = 0) ∨
      ((l.1 = 3 ∨ l.1 = 4 ∨ l.1 = 6 ∨ l.1 = 7) ∧ l.2 < n - 1) := by
  simpa only [diagonalKeys, mem_union, mem_product, mem_insert, mem_singleton, mem_range] using hl

noncomputable def line_length_bounds (n : ℕ) (queen : Bool) (l : ℕ × ℕ)
    (hn : 1 ≤ n) (hl : l ∈ boardKeys n queen) :
    1 ≤ lineLen n l ∧ lineLen n l ≤ n := by
  by_cases hq : queen = true
  · subst queen
    change l ∈ rowKeys n ∪ diagonalKeys n at hl
    rcases mem_union.mp hl with hr | hd
    · obtain ⟨hk, hd⟩ := row_key_cases n l hr
      simp only [lineLen]
      split_ifs <;> omega
    · have hd := diagonal_key_cases n l hd
      simp only [lineLen]
      split_ifs <;> omega
  · have hq' : queen = false := by cases queen <;> simp_all
    subst queen
    change l ∈ diagonalKeys n at hl
    have hd := diagonal_key_cases n l hl
    simp only [lineLen]
    split_ifs <;> omega

noncomputable def linePoint_board_iff (n : ℕ) (queen : Bool) (l : ℕ × ℕ)
    (hn : 1 ≤ n) (hl : l ∈ boardKeys n queen) (j : ℤ) :
    linePoint n l j ∈ OMA.S_oeis_a278212.board n ↔
      0 ≤ j ∧ j < lineLen n l := by
  have hcases : ((l.1 = 0 ∨ l.1 = 1) ∧ l.2 < n) ∨
      ((l.1 = 2 ∨ l.1 = 5) ∧ l.2 = 0) ∨
      ((l.1 = 3 ∨ l.1 = 4 ∨ l.1 = 6 ∨ l.1 = 7) ∧ l.2 < n - 1) := by
    cases queen
    · exact Or.inr (diagonal_key_cases n l hl)
    · change l ∈ rowKeys n ∪ diagonalKeys n at hl
      rcases mem_union.mp hl with hr | hd
      · exact Or.inl (row_key_cases n l hr)
      · exact Or.inr (diagonal_key_cases n l hd)
  obtain ⟨k, d⟩ := l
  simp only [Prod.fst, Prod.snd] at hcases
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [linePoint, lineStart, lineDirection, lineLen,
      OMA.S_oeis_a278212.board, mem_product, mem_Ico] <;> omega

noncomputable def linePoint_injective (n : ℕ) (l : ℕ × ℕ) : Function.Injective (linePoint n l) := by
  intro i j hij
  by_cases h0 : l.1 = 0
  · have h := congrArg Prod.snd hij
    simpa [linePoint, lineDirection, h0] using h
  · have h := congrArg Prod.fst hij
    have hfirst : (lineDirection l).1 = 1 := by
      simp only [lineDirection, h0, if_false]
      split_ifs <;> rfl
    simp only [linePoint, Prod.fst, hfirst, mul_one] at h
    exact add_left_cancel h

end Chess278212

namespace Chess278212

open Finset

noncomputable def linePlacement {α : Type*} [DecidableEq α] (L : ℕ) (point : ℕ → α)
    (S : Finset α) : Finset ℕ :=
  (range L).filter fun j => point j ∈ S

noncomputable def placed_weights_reindex {α κ : Type*} [DecidableEq α]
    (I : Finset κ) (len : κ → ℕ) (point : κ → ℕ → α)
    (weight : κ → ℕ → ℤ) (S : Finset α) :
    (∑ l ∈ I, ∑ j ∈ linePlacement (len l) (point l) S, weight l j) =
      ∑ p ∈ S, ∑ l ∈ I, ∑ j ∈ range (len l),
        if point l j = p then weight l j else 0 := by
  classical
  calc
    _ = ∑ l ∈ I, ∑ j ∈ range (len l), ∑ p ∈ S,
          if point l j = p then weight l j else 0 := by
      apply sum_congr rfl
      intro l hl
      simp only [linePlacement, sum_filter, sum_ite_eq]
    _ = ∑ l ∈ I, ∑ p ∈ S, ∑ j ∈ range (len l),
          if point l j = p then weight l j else 0 := by
      apply sum_congr rfl
      intro l hl
      exact sum_comm
    _ = _ := sum_comm

noncomputable def placed_weights_zero {α κ : Type*} [DecidableEq α]
    (I : Finset κ) (len : κ → ℕ) (point : κ → ℕ → α)
    (weight : κ → ℕ → ℤ) (S : Finset α)
    (hcancel : ∀ p ∈ S, (∑ l ∈ I, ∑ j ∈ range (len l),
      if point l j = p then weight l j else 0) = 0) :
    (∑ l ∈ I, ∑ j ∈ linePlacement (len l) (point l) S, weight l j) = 0 := by
  rw [placed_weights_reindex]
  exact sum_eq_zero hcancel

noncomputable def profile_bound {α κ : Type*} [DecidableEq α]
    (I : Finset κ) (len : κ → ℕ) (point : κ → ℕ → α)
    (weight : κ → ℕ → ℤ) (constant : κ → ℤ) (K : ℤ) (S : Finset α)
    (hlocal : ∀ l ∈ I,
      K * lineScore (len l) (linePlacement (len l) (point l) S) ≤
        constant l + ∑ j ∈ linePlacement (len l) (point l) S, weight l j)
    (hcancel : ∀ p ∈ S, (∑ l ∈ I, ∑ j ∈ range (len l),
      if point l j = p then weight l j else 0) = 0) :
    K * (∑ l ∈ I, lineScore (len l) (linePlacement (len l) (point l) S)) ≤
      ∑ l ∈ I, constant l := by
  rw [mul_sum]
  calc
    _ ≤ ∑ l ∈ I, (constant l +
          ∑ j ∈ linePlacement (len l) (point l) S, weight l j) := sum_le_sum hlocal
    _ = _ := by
      rw [sum_add_distrib, placed_weights_zero I len point weight S hcancel, add_zero]

noncomputable def GoodLine.bound_placement {α : Type*} [DecidableEq α]
    (L : ℕ) (K c : ℤ) (a : ℕ → ℤ) (point : ℕ → α) (S : Finset α)
    (hg : GoodLine L K c a) (hK : 0 ≤ K) :
    K * lineScore L (linePlacement L point S) ≤
      c + ∑ j ∈ linePlacement L point S, a j := by
  exact lineScore_le_weights L (linePlacement L point S) K c a
    (filter_subset _ _) hK hg.constant_nonneg hg.weight_lower hg.single hg.pair

end Chess278212

namespace Chess278212Coverage

open Finset

noncomputable def rightRay (L n : ℕ) (S : Finset ℕ) (i : ℕ) : Finset ℤ :=
  (Icc (1 : ℤ) n).filter fun k =>
    0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < L ∧
      ∀ j ∈ Icc (1 : ℤ) k, ((i : ℤ) + j).toNat ∉ S

noncomputable def visibleNext (S : Finset ℕ) (i x : ℕ) : Prop :=
  x < i ∧ ∀ q ∈ S, q < i → x ≤ q → False

noncomputable instance (S : Finset ℕ) (i x : ℕ) : Decidable (visibleNext S i x) := by
  unfold visibleNext
  infer_instance

noncomputable def visibleNext_card (S : Finset ℕ) (x : ℕ) :
    (S.filter fun p => visibleNext S p x).card =
      if x ∉ S ∧ ∃ p ∈ S, x < p then 1 else 0 := by
  classical
  by_cases hx : x ∉ S ∧ ∃ p ∈ S, x < p
  · rw [if_pos hx]
    have hT : (S.filter fun p => x < p).Nonempty := by
      obtain ⟨p, hp, hxp⟩ := hx.2
      exact ⟨p, mem_filter.mpr ⟨hp, hxp⟩⟩
    let m := (S.filter fun p => x < p).min' hT
    have hm := mem_filter.mp ((S.filter fun p => x < p).min'_mem hT)
    have heq : (S.filter fun p => visibleNext S p x) = {m} := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpS, hxp, hpblock⟩ := mem_filter.mp hp
        have hmp : m ≤ p :=
          (S.filter fun p => x < p).min'_le p (mem_filter.mpr ⟨hpS, hxp⟩)
        have hpeq : p = m := by
          by_contra hne
          exact hpblock m hm.1 (by omega) (le_of_lt hm.2)
        exact mem_singleton.mpr hpeq
      · intro hp
        have hpeq := mem_singleton.mp hp
        subst p
        refine mem_filter.mpr ⟨hm.1, hm.2, ?_⟩
        intro q hq hqm hxq
        have hxq' : x < q := by
          by_contra hnot
          have heq : q = x := by omega
          exact hx.1 (heq ▸ hq)
        have hmq : m ≤ q :=
          (S.filter fun p => x < p).min'_le q (mem_filter.mpr ⟨hq, hxq'⟩)
        omega
    simp [heq]
  · rw [if_neg hx]
    have heq : (S.filter fun p => visibleNext S p x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpS, hxp, hpblock⟩ := mem_filter.mp hp
      exact hx ⟨fun hxS => hpblock x hxS hxp le_rfl, p, hpS, hxp⟩
    simp [heq]

noncomputable def visibilityNext_count (T S : Finset ℕ) :
    (∑ p ∈ S, (T.filter fun x => visibleNext S p x).card) =
      (T.filter fun x => x ∉ S ∧ ∃ p ∈ S, x < p).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simpa only [card_filter] using visibleNext_card S x

noncomputable def leftRay (L n : ℕ) (S : Finset ℕ) (i : ℕ) : Finset ℤ :=
  (Icc (1 : ℤ) n).filter fun k =>
    0 ≤ (i : ℤ) - k ∧ (i : ℤ) - k < L ∧
      ∀ j ∈ Icc (1 : ℤ) k, ((i : ℤ) - j).toNat ∉ S

noncomputable def rightRay_card (L n : ℕ) (S : Finset ℕ) (i : ℕ) (hi : i < L) (hLn : L ≤ n) :
    (rightRay L n S i).card = ((range L).filter fun x => visiblePrior S i x).card := by
  classical
  apply card_bij (fun k _ => ((i : ℤ) + k).toNat)
  · intro k hk
    obtain ⟨hkI, hk0, hkL, hblock⟩ := mem_filter.mp hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hkI
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩
    · omega
    · intro q hq hiq hqx
      have hj : (q : ℤ) - i ∈ Icc (1 : ℤ) k := mem_Icc.mpr ⟨by omega, by omega⟩
      have hcast : ((i : ℤ) + ((q : ℤ) - i)).toNat = q := by omega
      have hbad := hblock ((q : ℤ) - i) hj
      rw [hcast] at hbad
      exact hbad hq
  · intro k hk l hl heq
    obtain ⟨hkI, hk0, hkL, hkb⟩ := mem_filter.mp hk
    obtain ⟨hlI, hl0, hlL, hlb⟩ := mem_filter.mp hl
    omega
  · intro x hx
    obtain ⟨hxL, hix, hblock⟩ := mem_filter.mp hx
    have hxL' := mem_range.mp hxL
    refine ⟨(x : ℤ) - i, mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩, by omega⟩
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    · omega
    · omega
    · intro j hj hmem
      obtain ⟨hj1, hjx⟩ := mem_Icc.mp hj
      exact hblock _ hmem (by omega) (by omega)

noncomputable def leftRay_card (L n : ℕ) (S : Finset ℕ) (i : ℕ) (hi : i < L) (hLn : L ≤ n) :
    (leftRay L n S i).card = ((range L).filter fun x => visibleNext S i x).card := by
  classical
  apply card_bij (fun k _ => ((i : ℤ) - k).toNat)
  · intro k hk
    obtain ⟨hkI, hk0, hkL, hblock⟩ := mem_filter.mp hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hkI
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩
    · change ((i : ℤ) - k).toNat < i
      omega
    · intro q hq hqi hxq
      have hj : (i : ℤ) - q ∈ Icc (1 : ℤ) k := mem_Icc.mpr ⟨by omega, by omega⟩
      have hcast : ((i : ℤ) - ((i : ℤ) - q)).toNat = q := by omega
      have hbad := hblock ((i : ℤ) - q) hj
      rw [hcast] at hbad
      exact hbad hq
  · intro k hk l hl heq
    obtain ⟨hkI, hk0, hkL, hkb⟩ := mem_filter.mp hk
    obtain ⟨hlI, hl0, hlL, hlb⟩ := mem_filter.mp hl
    omega
  · intro x hx
    obtain ⟨hxL, hxi, hblock⟩ := mem_filter.mp hx
    have hxL' := mem_range.mp hxL
    change x < i at hxi
    refine ⟨(i : ℤ) - x, mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩, by omega⟩
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    · omega
    · omega
    · intro j hj hmem
      obtain ⟨hj1, hjx⟩ := mem_Icc.mp hj
      exact hblock _ hmem (by omega) (by omega)

noncomputable def sum_right_card (L n : ℕ) (S : Finset ℕ) (hS : S ⊆ range L) (hLn : L ≤ n) :
    (∑ i ∈ S, (rightRay L n S i).card) = (upperTargets L S).card := by
  calc
    _ = ∑ i ∈ S, ((range L).filter fun x => visiblePrior S i x).card := by
      apply sum_congr rfl
      intro i hi
      exact rightRay_card L n S i (mem_range.mp (hS hi)) hLn
    _ = _ := visibility_count (range L) S

noncomputable def sum_left_card (L n : ℕ) (S : Finset ℕ) (hS : S ⊆ range L) (hLn : L ≤ n) :
    (∑ i ∈ S, (leftRay L n S i).card) = (lowerTargets L S).card := by
  calc
    _ = ∑ i ∈ S, ((range L).filter fun x => visibleNext S i x).card := by
      apply sum_congr rfl
      intro i hi
      exact leftRay_card L n S i (mem_range.mp (hS hi)) hLn
    _ = _ := visibilityNext_count (range L) S

noncomputable def sum_two_rays_score (L n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range L) (hLn : L ≤ n) :
    ((∑ i ∈ S, (rightRay L n S i).card : ℕ) : ℤ) +
      ((∑ i ∈ S, (leftRay L n S i).card : ℕ) : ℤ) = lineScore L S := by
  rw [sum_right_card L n S hS hLn, sum_left_card L n S hS hLn]
  exact coverage_eq_score L S hS

end Chess278212Coverage

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def rootRaySet (n : ℕ) (S : Finset (ℤ × ℤ)) (p d : ℤ × ℤ) : Finset ℤ :=
  (Icc (1 : ℤ) n).filter fun k =>
    (p.1 + k * d.1, p.2 + k * d.2) ∈ board n ∧
      ∀ j ∈ Icc (1 : ℤ) k, (p.1 + j * d.1, p.2 + j * d.2) ∉ S

noncomputable def negativeDirection (d : ℤ × ℤ) : ℤ × ℤ := (-d.1, -d.2)

noncomputable def linePoint_add (n : ℕ) (l : ℕ × ℕ) (i j : ℤ) :
    linePoint n l (i + j) =
      ((linePoint n l i).1 + j * (lineDirection l).1,
        (linePoint n l i).2 + j * (lineDirection l).2) := by
  apply Prod.ext <;> simp only [linePoint, Prod.fst, Prod.snd] <;> ring

noncomputable def linePoint_sub (n : ℕ) (l : ℕ × ℕ) (i j : ℤ) :
    linePoint n l (i - j) =
      ((linePoint n l i).1 + j * (negativeDirection (lineDirection l)).1,
        (linePoint n l i).2 + j * (negativeDirection (lineDirection l)).2) := by
  apply Prod.ext <;>
    simp only [linePoint, negativeDirection, Prod.fst, Prod.snd] <;> ring

noncomputable def point_mem_placement (n : ℕ) (queen : Bool) (l : ℕ × ℕ)
    (hn : 1 ≤ n) (hl : l ∈ boardKeys n queen) (S : Finset (ℤ × ℤ))
    (hS : S ⊆ board n) (z : ℤ) :
    linePoint n l z ∈ S ↔ 0 ≤ z ∧ z < lineLen n l ∧
      z.toNat ∈ linePlacement (lineLen n l) (fun j => linePoint n l j) S := by
  constructor
  · intro hz
    obtain ⟨hz0, hzL⟩ := (linePoint_board_iff n queen l hn hl z).mp (hS hz)
    have hcast : (z.toNat : ℤ) = z := by omega
    refine ⟨hz0, hzL, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
    simpa only [hcast] using hz
  · rintro ⟨hz0, hzL, hz⟩
    have hcast : (z.toNat : ℤ) = z := by omega
    have hm := (mem_filter.mp hz).2
    simpa only [hcast] using hm

noncomputable def root_rightRay_eq (n : ℕ) (queen : Bool) (l : ℕ × ℕ)
    (hn : 1 ≤ n) (hl : l ∈ boardKeys n queen) (S : Finset (ℤ × ℤ))
    (hS : S ⊆ board n) (i : ℕ) (hi : i < lineLen n l) :
    rootRaySet n S (linePoint n l i) (lineDirection l) =
      Chess278212Coverage.rightRay (lineLen n l) n
        (linePlacement (lineLen n l) (fun j => linePoint n l j) S) i := by
  classical
  ext k
  simp only [rootRaySet, Chess278212Coverage.rightRay, mem_filter]
  constructor
  · rintro ⟨hk, htarget, hblock⟩
    have htarget' : linePoint n l ((i : ℤ) + k) ∈ board n := by
      rw [linePoint_add]
      exact htarget
    obtain ⟨hk0, hkL⟩ := (linePoint_board_iff n queen l hn hl _).mp htarget'
    refine ⟨hk, hk0, hkL, ?_⟩
    intro j hj hmem
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hp : linePoint n l ((i : ℤ) + j) ∈ S :=
      (point_mem_placement n queen l hn hl S hS _).mpr ⟨by omega, by omega, hmem⟩
    have hbad := hblock j hj
    rw [← linePoint_add] at hbad
    exact hbad hp
  · rintro ⟨hk, hk0, hkL, hblock⟩
    have htarget' := (linePoint_board_iff n queen l hn hl ((i : ℤ) + k)).mpr ⟨hk0, hkL⟩
    rw [linePoint_add] at htarget'
    refine ⟨hk, htarget', ?_⟩
    intro j hj hp
    have hp' : linePoint n l ((i : ℤ) + j) ∈ S := by
      rw [linePoint_add]
      exact hp
    exact hblock j hj ((point_mem_placement n queen l hn hl S hS _).mp hp').2.2

noncomputable def root_leftRay_eq (n : ℕ) (queen : Bool) (l : ℕ × ℕ)
    (hn : 1 ≤ n) (hl : l ∈ boardKeys n queen) (S : Finset (ℤ × ℤ))
    (hS : S ⊆ board n) (i : ℕ) (hi : i < lineLen n l) :
    rootRaySet n S (linePoint n l i) (negativeDirection (lineDirection l)) =
      Chess278212Coverage.leftRay (lineLen n l) n
        (linePlacement (lineLen n l) (fun j => linePoint n l j) S) i := by
  classical
  ext k
  simp only [rootRaySet, Chess278212Coverage.leftRay, mem_filter]
  constructor
  · rintro ⟨hk, htarget, hblock⟩
    have htarget' : linePoint n l ((i : ℤ) - k) ∈ board n := by
      rw [linePoint_sub]
      exact htarget
    obtain ⟨hk0, hkL⟩ := (linePoint_board_iff n queen l hn hl _).mp htarget'
    refine ⟨hk, hk0, hkL, ?_⟩
    intro j hj hmem
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hp : linePoint n l ((i : ℤ) - j) ∈ S :=
      (point_mem_placement n queen l hn hl S hS _).mpr ⟨by omega, by omega, hmem⟩
    have hbad := hblock j hj
    rw [← linePoint_sub] at hbad
    exact hbad hp
  · rintro ⟨hk, hk0, hkL, hblock⟩
    have htarget' := (linePoint_board_iff n queen l hn hl ((i : ℤ) - k)).mpr ⟨hk0, hkL⟩
    rw [linePoint_sub] at htarget'
    refine ⟨hk, htarget', ?_⟩
    intro j hj hp
    have hp' : linePoint n l ((i : ℤ) - j) ∈ S := by
      rw [linePoint_sub]
      exact hp
    exact hblock j hj ((point_mem_placement n queen l hn hl S hS _).mp hp').2.2

end Chess278212

namespace Chess278212

open Finset

noncomputable def familyKeys (n f : ℕ) : Finset (ℕ × ℕ) :=
  if f = 0 then {0} ×ˢ range n else
  if f = 1 then {1} ×ˢ range n else
  if f = 2 then ({2} ×ˢ {0}) ∪ ({3, 4} ×ˢ range (n - 1)) else
    ({5} ×ˢ {0}) ∪ ({6, 7} ×ˢ range (n - 1))

noncomputable def familyDirection (f : ℕ) : ℤ × ℤ :=
  if f = 0 then (0, 1) else
  if f = 1 then (1, 0) else
  if f = 2 then (1, 1) else (1, -1)

noncomputable def chosenKey (n f : ℕ) (p : ℤ × ℤ) : ℕ × ℕ :=
  if f = 0 then (0, p.1.toNat) else
  if f = 1 then (1, p.2.toNat) else
  if f = 2 then
    (if p.1 = p.2 then (2, 0) else
      if p.2 < p.1 then (3, (p.1 - p.2 - 1).toNat) else
        (4, (p.2 - p.1 - 1).toNat))
  else
    (if p.1 = (n : ℤ) - 1 - p.2 then (5, 0) else
      if (n : ℤ) - 1 - p.2 < p.1 then
        (6, (p.1 - ((n : ℤ) - 1 - p.2) - 1).toNat)
      else (7, ((n : ℤ) - 1 - p.2 - p.1 - 1).toNat))

noncomputable def chosenPosition (n f : ℕ) (p : ℤ × ℤ) : ℕ :=
  if f = 0 then p.2.toNat else
  if f = 1 then p.1.toNat else
  if f = 2 then min p.1.toNat p.2.toNat else
    min p.1.toNat ((n : ℤ) - 1 - p.2).toNat

set_option maxHeartbeats 1000000 in
noncomputable def family_recover (n f : ℕ) (hn : 1 ≤ n) (hf : f < 4)
    (l : ℕ × ℕ) (hl : l ∈ familyKeys n f) (i : ℕ) (hi : i < lineLen n l) :
    chosenKey n f (linePoint n l i) = l ∧ chosenPosition n f (linePoint n l i) = i := by
  rcases l with ⟨k, d⟩
  interval_cases f
  all_goals
    have hk : k < 8 := by norm_num [familyKeys] at hl; omega
    interval_cases k
    all_goals
      norm_num [familyKeys] at hl <;>
        norm_num [chosenKey, chosenPosition, linePoint, lineStart, lineDirection, lineLen] at hi ⊢ <;>
        (try simp only [min_def]) <;>
        (try split_ifs) <;> (try simp only [Prod.mk.injEq, true_and, and_true]) <;> (try omega)

set_option maxHeartbeats 1000000 in
noncomputable def family_cover (n f : ℕ) (hn : 1 ≤ n) (hf : f < 4) (p : ℤ × ℤ)
    (hp : p ∈ OMA.S_oeis_a278212.board n) :
    chosenKey n f p ∈ familyKeys n f ∧
      chosenPosition n f p < lineLen n (chosenKey n f p) ∧
      linePoint n (chosenKey n f p) (chosenPosition n f p) = p := by
  rcases p with ⟨x, y⟩
  simp only [OMA.S_oeis_a278212.board, mem_product, mem_Ico] at hp
  interval_cases f
  all_goals
    norm_num only [chosenKey, chosenPosition] <;>
      (try split_ifs) <;>
      norm_num [familyKeys, lineLen, linePoint, lineStart, lineDirection] <;>
      (try simp only [min_def]) <;>
      (try split_ifs) <;> (try simp only [Prod.mk.injEq]) <;> (try omega)

noncomputable def family_unique (n f : ℕ) (hn : 1 ≤ n) (hf : f < 4)
    (l : ℕ × ℕ) (hl : l ∈ familyKeys n f) (i : ℕ) (hi : i < lineLen n l)
    (m : ℕ × ℕ) (hm : m ∈ familyKeys n f) (j : ℕ) (hj : j < lineLen n m)
    (heq : linePoint n l i = linePoint n m j) : l = m ∧ i = j := by
  have hli := family_recover n f hn hf l hl i hi
  have hmj := family_recover n f hn hf m hm j hj
  rw [heq] at hli
  exact ⟨hli.1.symm.trans hmj.1, hli.2.symm.trans hmj.2⟩

noncomputable def family_surj (n f : ℕ) (hn : 1 ≤ n) (hf : f < 4) (p : ℤ × ℤ)
    (hp : p ∈ OMA.S_oeis_a278212.board n) :
    ∃ l ∈ familyKeys n f, ∃ i < lineLen n l, linePoint n l i = p := by
  obtain ⟨hl, hi, hpoint⟩ := family_cover n f hn hf p hp
  exact ⟨_, hl, _, hi, hpoint⟩

noncomputable def family_subset_keys (n f : ℕ) (hf : f < 4) : familyKeys n f ⊆ boardKeys n true := by
  intro l hl
  rcases l with ⟨k, d⟩
  interval_cases f <;>
    simp only [familyKeys, boardKeys, rowKeys, diagonalKeys, mem_union, mem_product,
      mem_insert, mem_singleton, mem_range] at hl ⊢ <;>
    norm_num at hl ⊢ <;> omega

noncomputable def family_direction (n f : ℕ) (hf : f < 4) (l : ℕ × ℕ) (hl : l ∈ familyKeys n f) :
    lineDirection l = familyDirection f := by
  rcases l with ⟨k, d⟩
  interval_cases f <;> norm_num [familyKeys] at hl
  all_goals
    simp only [lineDirection, familyDirection, Prod.fst, Prod.snd]
    split_ifs <;> norm_num <;> omega

end Chess278212

namespace Chess278212

open Finset

noncomputable def sum_on_lines {α κ M : Type*} [DecidableEq α] [AddCommMonoid M]
    (I : Finset κ) (len : κ → ℕ) (point : κ → ℕ → α) (S : Finset α) (g : α → M)
    (hinj : ∀ l ∈ I, ∀ i < len l, ∀ m ∈ I, ∀ j < len m,
      point l i = point m j → l = m ∧ i = j)
    (hsurj : ∀ p ∈ S, ∃ l ∈ I, ∃ i < len l, point l i = p) :
    (∑ l ∈ I, ∑ i ∈ linePlacement (len l) (point l) S, g (point l i)) =
      ∑ p ∈ S, g p := by
  classical
  rw [← sum_sigma I (fun l => linePlacement (len l) (point l) S)
    (fun z : Sigma fun _ : κ => ℕ => g (point z.1 z.2))]
  apply sum_bij (fun z _ => point z.1 z.2)
  · intro z hz
    exact (mem_filter.mp (mem_sigma.mp hz).2).2
  · intro z hz w hw heq
    have hz' := mem_sigma.mp hz
    have hw' := mem_sigma.mp hw
    have hzi := mem_range.mp (mem_filter.mp hz'.2).1
    have hwi := mem_range.mp (mem_filter.mp hw'.2).1
    obtain ⟨hl, hi⟩ := hinj z.1 hz'.1 z.2 hzi w.1 hw'.1 w.2 hwi heq
    rcases z with ⟨l, i⟩
    rcases w with ⟨m, j⟩
    try dsimp only at hl hi
    subst m
    subst j
    rfl
  · intro p hp
    obtain ⟨l, hl, i, hi, hpoint⟩ := hsurj p hp
    refine ⟨⟨l, i⟩, mem_sigma.mpr ⟨hl, mem_filter.mpr ⟨mem_range.mpr hi, ?_⟩⟩, hpoint⟩
    simpa only [hpoint] using hp
  · intro z hz
    rfl

end Chess278212

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def rootPairScore (n : ℕ) (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ) : ℤ :=
  ∑ p ∈ S, (((rootRaySet n S p d).card : ℤ) +
    ((rootRaySet n S p (negativeDirection d)).card : ℤ))

noncomputable def local_line_score (n : ℕ) (l : ℕ × ℕ) (hn : 1 ≤ n)
    (hl : l ∈ boardKeys n true) (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) :
    (∑ i ∈ linePlacement (lineLen n l) (fun j => linePoint n l j) S,
      (((rootRaySet n S (linePoint n l i) (lineDirection l)).card : ℤ) +
      ((rootRaySet n S (linePoint n l i) (negativeDirection (lineDirection l))).card : ℤ))) =
      lineScore (lineLen n l) (linePlacement (lineLen n l) (fun j => linePoint n l j) S) := by
  have hsub : linePlacement (lineLen n l) (fun j => linePoint n l j) S ⊆ range (lineLen n l) :=
    filter_subset _ _
  have hLn := (line_length_bounds n true l hn hl).2
  calc
    _ = ∑ i ∈ linePlacement (lineLen n l) (fun j => linePoint n l j) S,
        (((Chess278212Coverage.rightRay (lineLen n l) n
          (linePlacement (lineLen n l) (fun j => linePoint n l j) S) i).card : ℤ) +
        ((Chess278212Coverage.leftRay (lineLen n l) n
          (linePlacement (lineLen n l) (fun j => linePoint n l j) S) i).card : ℤ)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp (hsub hi)
      rw [root_rightRay_eq n true l hn hl S hS i hi', root_leftRay_eq n true l hn hl S hS i hi']
    _ = _ := by
      rw [sum_add_distrib]
      simpa only [Nat.cast_sum, Chess278212Coverage.lineScore, Chess278212.lineScore] using
        (Chess278212Coverage.sum_two_rays_score (lineLen n l) n
          (linePlacement (lineLen n l) (fun j => linePoint n l j) S) hsub hLn)

noncomputable def family_pair_profile (n f : ℕ) (hn : 1 ≤ n) (hf : f < 4)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) :
    rootPairScore n S (familyDirection f) =
      ∑ l ∈ familyKeys n f,
        lineScore (lineLen n l) (linePlacement (lineLen n l) (fun j => linePoint n l j) S) := by
  have hReindex := sum_on_lines (familyKeys n f) (lineLen n) (fun l j => linePoint n l j) S
    (fun p => ((rootRaySet n S p (familyDirection f)).card : ℤ) +
      ((rootRaySet n S p (negativeDirection (familyDirection f))).card : ℤ))
    (family_unique n f hn hf) (fun p hp => family_surj n f hn hf p (hS hp))
  calc
    _ = ∑ l ∈ familyKeys n f,
        ∑ i ∈ linePlacement (lineLen n l) (fun j => linePoint n l j) S,
          (((rootRaySet n S (linePoint n l i) (familyDirection f)).card : ℤ) +
          ((rootRaySet n S (linePoint n l i) (negativeDirection (familyDirection f))).card : ℤ)) :=
      hReindex.symm
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      simpa only [family_direction n f hf l hl] using
        (local_line_score n l hn (family_subset_keys n f hf hl) S hS)

noncomputable def queen_direction_sum (g : ℤ × ℤ → ℤ) :
    (∑ d ∈ queenDirs, g d) =
      ∑ f ∈ range 4, (g (familyDirection f) + g (negativeDirection (familyDirection f))) := by
  norm_num [queenDirs, familyDirection, negativeDirection, sum_range_succ]
  ring

noncomputable def bishop_direction_sum (g : ℤ × ℤ → ℤ) :
    (∑ d ∈ bishopDirs, g d) =
      ∑ f ∈ ({2, 3} : Finset ℕ), (g (familyDirection f) + g (negativeDirection (familyDirection f))) := by
  norm_num [bishopDirs, familyDirection, negativeDirection]
  ring

noncomputable def moves_as_ray_sums (dirs : Finset (ℤ × ℤ)) (n : ℕ) (S : Finset (ℤ × ℤ)) :
    (moves dirs n S : ℤ) = ∑ p ∈ S, ∑ d ∈ dirs, ((rootRaySet n S p d).card : ℤ) := by
  simp only [moves, rootRaySet, Nat.cast_sum]

noncomputable def queen_moves_profiles (n : ℕ) (hn : 1 ≤ n) (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) :
    (moves queenDirs n S : ℤ) = ∑ f ∈ range 4, ∑ l ∈ familyKeys n f,
      lineScore (lineLen n l) (linePlacement (lineLen n l) (fun j => linePoint n l j) S) := by
  rw [moves_as_ray_sums]
  calc
    _ = ∑ p ∈ S, ∑ f ∈ range 4,
        (((rootRaySet n S p (familyDirection f)).card : ℤ) +
          ((rootRaySet n S p (negativeDirection (familyDirection f))).card : ℤ)) := by
      apply sum_congr rfl
      intro p hp
      exact queen_direction_sum (fun d => ((rootRaySet n S p d).card : ℤ))
    _ = ∑ f ∈ range 4, rootPairScore n S (familyDirection f) := by
      unfold rootPairScore
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro f hf
      exact family_pair_profile n f hn (mem_range.mp hf) S hS

noncomputable def bishop_moves_profiles (n : ℕ) (hn : 1 ≤ n) (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) :
    (moves bishopDirs n S : ℤ) = ∑ f ∈ ({2, 3} : Finset ℕ), ∑ l ∈ familyKeys n f,
      lineScore (lineLen n l) (linePlacement (lineLen n l) (fun j => linePoint n l j) S) := by
  rw [moves_as_ray_sums]
  calc
    _ = ∑ p ∈ S, ∑ f ∈ ({2, 3} : Finset ℕ),
        (((rootRaySet n S p (familyDirection f)).card : ℤ) +
          ((rootRaySet n S p (negativeDirection (familyDirection f))).card : ℤ)) := by
      apply sum_congr rfl
      intro p hp
      exact bishop_direction_sum (fun d => ((rootRaySet n S p d).card : ℤ))
    _ = ∑ f ∈ ({2, 3} : Finset ℕ), rootPairScore n S (familyDirection f) := by
      unfold rootPairScore
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro f hf
      have hf' : f = 2 ∨ f = 3 := by simpa only [mem_insert, mem_singleton] using hf
      exact family_pair_profile n f hn (by omega) S hS

end Chess278212

namespace Chess278212

open Finset

abbrev FamilyIndex := Sigma fun _ : ℕ => ℕ × ℕ

noncomputable def systemKeys (n : ℕ) (F : Finset ℕ) : Finset FamilyIndex := F.sigma (familyKeys n)

noncomputable def systemLen (n : ℕ) (z : FamilyIndex) : ℕ := lineLen n z.2

noncomputable def systemPoint (n : ℕ) (z : FamilyIndex) (i : ℕ) : ℤ × ℤ := linePoint n z.2 i

end Chess278212

namespace Chess278212

open Finset

noncomputable def family_weight_sum (n f : ℕ) (hn : 1 ≤ n) (hf : f < 4)
    (p : ℤ × ℤ) (hp : p ∈ OMA.S_oeis_a278212.board n) (a : (ℕ × ℕ) → ℕ → ℤ) :
    (∑ l ∈ familyKeys n f, ∑ i ∈ range (lineLen n l),
      if linePoint n l i = p then a l i else 0) =
      a (chosenKey n f p) (chosenPosition n f p) := by
  obtain ⟨hkey, hpos, hpoint⟩ := family_cover n f hn hf p hp
  rw [sum_eq_single (chosenKey n f p)]
  · rw [sum_eq_single (chosenPosition n f p)]
    · simp only [hpoint, if_true]
    · intro i hi hne
      by_cases heq : linePoint n (chosenKey n f p) i = p
      · have hrec := family_recover n f hn hf _ hkey i (mem_range.mp hi)
        rw [heq] at hrec
        exact (hne hrec.2.symm).elim
      · simp only [heq, if_false]
    · intro hnot
      exact (hnot (mem_range.mpr hpos)).elim
  · intro l hl hne
    apply sum_eq_zero
    intro i hi
    by_cases heq : linePoint n l i = p
    · have hrec := family_recover n f hn hf l hl i (mem_range.mp hi)
      rw [heq] at hrec
      exact (hne hrec.1.symm).elim
    · simp only [heq, if_false]
  · intro hnot
    exact (hnot hkey).elim


end Chess278212

namespace Chess278212Root

open Finset OMA.S_oeis_a278212

noncomputable def board_eq_image (n : ℕ) :
    board n = ((range n) ×ˢ (range n)).image
      (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) := by
  ext p
  simp only [board, mem_product, mem_Ico, mem_image, mem_range]
  constructor
  · rintro ⟨⟨hx0, hxn⟩, ⟨hy0, hyn⟩⟩
    refine ⟨(p.1.toNat, p.2.toNat), ⟨by omega, by omega⟩, ?_⟩
    apply Prod.ext <;> omega
  · rintro ⟨q, ⟨hqx, hqy⟩, rfl⟩
    constructor <;> constructor <;> omega

noncomputable def max_le_iff (dirs : Finset (ℤ × ℤ)) (n M : ℕ) :
    maxMoves dirs n ≤ M ↔ ∀ S ⊆ board n, moves dirs n S ≤ M := by
  simp only [maxMoves, Finset.sup_le_iff, mem_powerset]

noncomputable def le_max_of_subset (dirs : Finset (ℤ × ℤ)) (n : ℕ) (S : Finset (ℤ × ℤ))
    (hS : S ⊆ board n) : moves dirs n S ≤ maxMoves dirs n := by
  exact Finset.le_sup (f := moves dirs n) (mem_powerset.mpr hS)

noncomputable def moveSet (dirs : Finset (ℤ × ℤ)) (n : ℕ) (S : Finset (ℤ × ℤ)) :
    Finset (Sigma fun _ : ℤ × ℤ => Sigma fun _ : ℤ × ℤ => ℤ) :=
  S.sigma fun p => dirs.sigma fun d =>
    (Icc (1 : ℤ) n).filter fun k =>
      (p.1 + k * d.1, p.2 + k * d.2) ∈ board n ∧
        ∀ j ∈ Icc (1 : ℤ) k, (p.1 + j * d.1, p.2 + j * d.2) ∉ S

noncomputable def card_moveSet (dirs : Finset (ℤ × ℤ)) (n : ℕ) (S : Finset (ℤ × ℤ)) :
    (moveSet dirs n S).card = moves dirs n S := by
  simp only [moveSet, card_sigma, moves]

end Chess278212Root

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def pieceFamilies (queen : Bool) : Finset ℕ := if queen then range 4 else {2, 3}

noncomputable def pieceDirections (queen : Bool) : Finset (ℤ × ℤ) := if queen then queenDirs else bishopDirs

noncomputable def selected_moves_profiles (n : ℕ) (queen : Bool) (hn : 1 ≤ n)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) :
    (moves (pieceDirections queen) n S : ℤ) =
      ∑ z ∈ systemKeys n (pieceFamilies queen),
        lineScore (systemLen n z) (linePlacement (systemLen n z) (systemPoint n z) S) := by
  cases queen
  · change (moves bishopDirs n S : ℤ) =
      ∑ z ∈ ({2, 3} : Finset ℕ).sigma (familyKeys n),
        lineScore (lineLen n z.2)
          (linePlacement (lineLen n z.2) (fun j : ℕ => linePoint n z.2 j) S)
    rw [sum_sigma]
    exact bishop_moves_profiles n hn S hS
  · change (moves queenDirs n S : ℤ) =
      ∑ z ∈ (range 4).sigma (familyKeys n),
        lineScore (lineLen n z.2)
          (linePlacement (lineLen n z.2) (fun j : ℕ => linePoint n z.2 j) S)
    rw [sum_sigma]
    exact queen_moves_profiles n hn S hS

structure LineEntry where
  constant : ℤ
  weights : List ℤ

structure BoardCertificate where
  scale : ℕ
  positive : Finset (ℤ × ℤ)
  negative : Finset (ℤ × ℤ)
  data : List LineEntry

noncomputable def certificateEntry (n : ℕ) (c : BoardCertificate) (l : ℕ × ℕ) : LineEntry :=
  c.data.getD (l.1 * n + l.2) ⟨0, []⟩

noncomputable def localCertificate (n : ℕ) (c : BoardCertificate) (z : FamilyIndex) :
    Chess278212Coverage.LocalCertificate :=
  { len := systemLen n z
    scale := c.scale
    constant := (certificateEntry n c z.2).constant
    weights := (certificateEntry n c z.2).weights
    positive := linePlacement (systemLen n z) (systemPoint n z) c.positive
    negative := linePlacement (systemLen n z) (systemPoint n z) c.negative }

noncomputable def certificateCost (n : ℕ) (queen : Bool) (c : BoardCertificate) : ℤ :=
  ∑ z ∈ systemKeys n (pieceFamilies queen), (certificateEntry n c z.2).constant

noncomputable def certificateCancel (n : ℕ) (queen : Bool) (c : BoardCertificate) : Prop :=
  ∀ x ∈ range n, ∀ y ∈ range n,
    (∑ f ∈ pieceFamilies queen,
      (certificateEntry n c (chosenKey n f ((x : ℤ), (y : ℤ)))).weights.getD
        (chosenPosition n f ((x : ℤ), (y : ℤ))) 0) = 0

noncomputable instance (n : ℕ) (queen : Bool) (c : BoardCertificate) :
    Decidable (certificateCancel n queen c) := by
  unfold certificateCancel
  infer_instance

noncomputable def piece_family_lt_four (queen : Bool) (f : ℕ) (hf : f ∈ pieceFamilies queen) : f < 4 := by
  cases queen
  · have hf' : f = 2 ∨ f = 3 := by simpa [pieceFamilies] using hf
    omega
  · change f ∈ range 4 at hf
    exact mem_range.mp hf

noncomputable def certificate_cancel_sound (n : ℕ) (queen : Bool) (hn : 1 ≤ n)
    (c : BoardCertificate) (hc : certificateCancel n queen c) :
    ∀ p ∈ board n, (∑ z ∈ systemKeys n (pieceFamilies queen), ∑ j ∈ range (systemLen n z),
      if systemPoint n z j = p then (certificateEntry n c z.2).weights.getD j 0 else 0) = 0 := by
  intro p hp
  have hpB := hp
  rw [Chess278212Root.board_eq_image n] at hp
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hp
  have hx := mem_range.mp (mem_product.mp hxy).1
  have hy := mem_range.mp (mem_product.mp hxy).2
  calc
    _ = ∑ f ∈ pieceFamilies queen,
        (certificateEntry n c (chosenKey n f ((x : ℤ), (y : ℤ)))).weights.getD
          (chosenPosition n f ((x : ℤ), (y : ℤ))) 0 := by
      change (∑ z ∈ (pieceFamilies queen).sigma (familyKeys n),
        ∑ j ∈ range (lineLen n z.2),
          if linePoint n z.2 j = ((x : ℤ), (y : ℤ)) then
            (certificateEntry n c z.2).weights.getD j 0 else 0) = _
      rw [sum_sigma]
      apply sum_congr rfl
      intro f hf
      exact family_weight_sum n f hn (piece_family_lt_four queen f hf) _ hpB
        (fun l j => (certificateEntry n c l).weights.getD j 0)
    _ = 0 := hc x (mem_range.mpr hx) y (mem_range.mpr hy)

noncomputable def checkBoard (n : ℕ) (queen : Bool) (c : BoardCertificate) (threshold : ℕ) : Prop :=
  0 < c.scale ∧
    (∀ z ∈ systemKeys n (pieceFamilies queen), Chess278212Coverage.checkLocal (localCertificate n c z)) ∧
    certificateCancel n queen c ∧
    certificateCost n queen c < (c.scale : ℤ) * threshold

noncomputable instance (n : ℕ) (queen : Bool) (c : BoardCertificate) (threshold : ℕ) :
    Decidable (checkBoard n queen c threshold) := by
  unfold checkBoard
  infer_instance

noncomputable def checkBoardFast (n : ℕ) (queen : Bool) (c : BoardCertificate) (threshold : ℕ) : Prop :=
  0 < c.scale ∧
    (∀ z ∈ systemKeys n (pieceFamilies queen), Chess278212Coverage.checkFast (localCertificate n c z)) ∧
    certificateCancel n queen c ∧
    certificateCost n queen c < (c.scale : ℤ) * threshold

noncomputable instance (n : ℕ) (queen : Bool) (c : BoardCertificate) (threshold : ℕ) :
    Decidable (checkBoardFast n queen c threshold) := by
  unfold checkBoardFast
  infer_instance

noncomputable def fast_board (n : ℕ) (queen : Bool) (c : BoardCertificate) (threshold : ℕ)
    (hc : checkBoardFast n queen c threshold) : checkBoard n queen c threshold :=
  ⟨hc.1, fun z hz => Chess278212Coverage.fast_local _ (hc.2.1 z hz), hc.2.2.1, hc.2.2.2⟩

noncomputable def certified_placement_lt (n : ℕ) (queen : Bool) (hn : 1 ≤ n)
    (c : BoardCertificate) (threshold : ℕ) (hc : checkBoard n queen c threshold)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n)
    (hP : c.positive ⊆ S) (hN : Disjoint c.negative S) :
    moves (pieceDirections queen) n S < threshold := by
  have hlocal (z : FamilyIndex) (hz : z ∈ systemKeys n (pieceFamilies queen)) :
      (c.scale : ℤ) * lineScore (systemLen n z)
          (linePlacement (systemLen n z) (systemPoint n z) S) ≤
        (certificateEntry n c z.2).constant +
          ∑ j ∈ linePlacement (systemLen n z) (systemPoint n z) S,
            (certificateEntry n c z.2).weights.getD j 0 := by
    have hp : (localCertificate n c z).positive ⊆
        linePlacement (systemLen n z) (systemPoint n z) S := by
      intro i hi
      have hi' := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi'.1, hP hi'.2⟩
    have hn' : Disjoint (localCertificate n c z).negative
        (linePlacement (systemLen n z) (systemPoint n z) S) := by
      apply disjoint_left.mpr
      intro i hiN hiS
      exact disjoint_left.mp hN (mem_filter.mp hiN).2 (mem_filter.mp hiS).2
    exact Chess278212Coverage.local_bound (localCertificate n c z) (hc.2.1 z hz)
      (linePlacement (systemLen n z) (systemPoint n z) S) (filter_subset _ _) hp hn'
  have hcert := profile_bound (systemKeys n (pieceFamilies queen)) (systemLen n) (systemPoint n)
    (fun z j => (certificateEntry n c z.2).weights.getD j 0)
    (fun z => (certificateEntry n c z.2).constant) (c.scale : ℤ) S hlocal
    (fun p hp => certificate_cancel_sound n queen hn c hc.2.2.1 p (hS hp))
  rw [← selected_moves_profiles n queen hn S hS] at hcert
  have hlt : (c.scale : ℤ) * (moves (pieceDirections queen) n S : ℤ) < (c.scale : ℤ) * threshold :=
    lt_of_le_of_lt hcert hc.2.2.2
  have hs : (0 : ℤ) < c.scale := by exact_mod_cast hc.1
  have hm : (moves (pieceDirections queen) n S : ℤ) < threshold :=
    lt_of_mul_lt_mul_left hlt hs.le
  exact_mod_cast hm

end Chess278212

namespace Chess278212

noncomputable def cert_b1 : BoardCertificate :=
  ⟨1, ∅, ∅,
    [
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_b1_checked : checkBoardFast 1 false cert_b1 1 := by decide +kernel

noncomputable def cert_b2 : BoardCertificate :=
  ⟨1, ∅, ∅,
    [
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_b2_checked : checkBoardFast 2 false cert_b2 3 := by decide +kernel

noncomputable def cert_b3 : BoardCertificate :=
  ⟨1, ∅, ∅,
    [
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_b3_checked : checkBoardFast 3 false cert_b3 9 := by decide +kernel

noncomputable def cert_b4 : BoardCertificate :=
  ⟨2, ∅, ∅,
    [
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨1, [-1]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨1, [-1]⟩,
      ⟨0, []⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨1, [-1]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨1, [-1]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_b4_checked : checkBoardFast 4 false cert_b4 21 := by decide +kernel

noncomputable def cert_b5 : BoardCertificate :=
  ⟨2, ∅, ∅,
    [
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨8, [2, 0, 0, 0, 2]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨2, [-2]⟩,
      ⟨0, []⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨2, [-2]⟩,
      ⟨0, []⟩,
      ⟨8, [2, 0, 0, 0, 2]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨2, [-2]⟩,
      ⟨0, []⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨2, [-2]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_b5_checked : checkBoardFast 5 false cert_b5 39 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q7 : BoardCertificate :=
  ⟨24, ∅, ∅,
    [
      ⟨288, [-24, -48, -48, -48, -48, -48, -24]⟩,
      ⟨192, [24, 0, -24, -48, -24, 0, 24]⟩,
      ⟨188, [26, 2, -10, -44, -10, 2, 26]⟩,
      ⟨176, [32, 8, -16, -32, -16, 8, 32]⟩,
      ⟨188, [26, 2, -10, -44, -10, 2, 26]⟩,
      ⟨192, [24, 0, -24, -48, -24, 0, 24]⟩,
      ⟨288, [-24, -48, -48, -48, -48, -48, -24]⟩,
      ⟨288, [-24, -48, -48, -48, -48, -48, -24]⟩,
      ⟨192, [24, 0, -24, -48, -24, 0, 24]⟩,
      ⟨188, [26, 2, -10, -44, -10, 2, 26]⟩,
      ⟨176, [32, 8, -16, -32, -16, 8, 32]⟩,
      ⟨188, [26, 2, -10, -44, -10, 2, 26]⟩,
      ⟨192, [24, 0, -24, -48, -24, 0, 24]⟩,
      ⟨288, [-24, -48, -48, -48, -48, -48, -24]⟩,
      ⟨144, [48, 24, 0, 32, 0, 24, 48]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨90, [51, 30, 30, 30, 30, 51]⟩,
      ⟨76, [34, 20, 20, 20, 34]⟩,
      ⟨80, [8, -8, -8, 8]⟩,
      ⟨72, [-12, -24, -12]⟩,
      ⟨54, [-27, -27]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨90, [51, 30, 30, 30, 30, 51]⟩,
      ⟨76, [34, 20, 20, 20, 34]⟩,
      ⟨80, [8, -8, -8, 8]⟩,
      ⟨72, [-12, -24, -12]⟩,
      ⟨54, [-27, -27]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨144, [48, 24, 0, 32, 0, 24, 48]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨90, [51, 30, 30, 30, 30, 51]⟩,
      ⟨76, [34, 20, 20, 20, 34]⟩,
      ⟨80, [8, -8, -8, 8]⟩,
      ⟨72, [-12, -24, -12]⟩,
      ⟨54, [-27, -27]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨90, [51, 30, 30, 30, 30, 51]⟩,
      ⟨76, [34, 20, 20, 20, 34]⟩,
      ⟨80, [8, -8, -8, 8]⟩,
      ⟨72, [-12, -24, -12]⟩,
      ⟨54, [-27, -27]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q7_checked : checkBoardFast 7 true cert_q7 201 := by decide +kernel

noncomputable def cert_q8 : BoardCertificate :=
  ⟨8, ∅, ∅,
    [
      ⟨112, [-8, -16, -16, -16, -16, -16, -16, -8]⟩,
      ⟨86, [5, -3, -11, -16, -16, -11, -3, 5]⟩,
      ⟨78, [9, 1, -7, -15, -15, -7, 1, 9]⟩,
      ⟨96, [0, -8, -16, -4, -4, -16, -8, 0]⟩,
      ⟨96, [0, -8, -16, -4, -4, -16, -8, 0]⟩,
      ⟨78, [9, 1, -7, -15, -15, -7, 1, 9]⟩,
      ⟨86, [5, -3, -11, -16, -16, -11, -3, 5]⟩,
      ⟨112, [-8, -16, -16, -16, -16, -16, -16, -8]⟩,
      ⟨112, [-8, -16, -16, -16, -16, -16, -16, -8]⟩,
      ⟨86, [5, -3, -11, -16, -16, -11, -3, 5]⟩,
      ⟨78, [9, 1, -7, -15, -15, -7, 1, 9]⟩,
      ⟨96, [0, -8, -16, -4, -4, -16, -8, 0]⟩,
      ⟨96, [0, -8, -16, -4, -4, -16, -8, 0]⟩,
      ⟨78, [9, 1, -7, -15, -15, -7, 1, 9]⟩,
      ⟨86, [5, -3, -11, -16, -16, -11, -3, 5]⟩,
      ⟨112, [-8, -16, -16, -16, -16, -16, -16, -8]⟩,
      ⟨64, [16, 8, 0, -8, -8, 0, 8, 16]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨32, [24, 16, 39, 16, 39, 16, 24]⟩,
      ⟨48, [8, 0, -8, -8, 0, 8]⟩,
      ⟨18, [15, 24, 14, 24, 15]⟩,
      ⟨30, [1, -6, -6, 1]⟩,
      ⟨18, [-1, -2, -1]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨32, [24, 16, 39, 16, 39, 16, 24]⟩,
      ⟨48, [8, 0, -8, -8, 0, 8]⟩,
      ⟨18, [15, 24, 14, 24, 15]⟩,
      ⟨30, [1, -6, -6, 1]⟩,
      ⟨18, [-1, -2, -1]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨64, [16, 8, 0, -8, -8, 0, 8, 16]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨32, [24, 16, 39, 16, 39, 16, 24]⟩,
      ⟨48, [8, 0, -8, -8, 0, 8]⟩,
      ⟨18, [15, 24, 14, 24, 15]⟩,
      ⟨30, [1, -6, -6, 1]⟩,
      ⟨18, [-1, -2, -1]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨32, [24, 16, 39, 16, 39, 16, 24]⟩,
      ⟨48, [8, 0, -8, -8, 0, 8]⟩,
      ⟨18, [15, 24, 14, 24, 15]⟩,
      ⟨30, [1, -6, -6, 1]⟩,
      ⟨18, [-1, -2, -1]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q8_checked : checkBoardFast 8 true cert_q8 289 := by decide +kernel

noncomputable def cert_q9 : BoardCertificate :=
  ⟨6, ∅, ∅,
    [
      ⟨96, [-6, -12, -12, -12, -12, -12, -12, -12, -6]⟩,
      ⟨90, [-3, 3, -12, -12, -12, -12, -12, 3, -3]⟩,
      ⟨68, [8, 3, -4, 0, -12, 0, -4, 3, 8]⟩,
      ⟨72, [6, 0, -6, 5, -12, 5, -6, 0, 6]⟩,
      ⟨100, [-8, -12, -12, -12, -12, -12, -12, -12, -8]⟩,
      ⟨72, [6, 0, -6, 5, -12, 5, -6, 0, 6]⟩,
      ⟨68, [8, 3, -4, 0, -12, 0, -4, 3, 8]⟩,
      ⟨90, [-3, 3, -12, -12, -12, -12, -12, 3, -3]⟩,
      ⟨96, [-6, -12, -12, -12, -12, -12, -12, -12, -6]⟩,
      ⟨96, [-6, -12, -12, -12, -12, -12, -12, -12, -6]⟩,
      ⟨90, [-3, 3, -12, -12, -12, -12, -12, 3, -3]⟩,
      ⟨68, [8, 3, -4, 0, -12, 0, -4, 3, 8]⟩,
      ⟨72, [6, 0, -6, 5, -12, 5, -6, 0, 6]⟩,
      ⟨100, [-8, -12, -12, -12, -12, -12, -12, -12, -8]⟩,
      ⟨72, [6, 0, -6, 5, -12, 5, -6, 0, 6]⟩,
      ⟨68, [8, 3, -4, 0, -12, 0, -4, 3, 8]⟩,
      ⟨90, [-3, 3, -12, -12, -12, -12, -12, 3, -3]⟩,
      ⟨96, [-6, -12, -12, -12, -12, -12, -12, -12, -6]⟩,
      ⟨60, [12, 6, 0, -6, 12, -6, 0, 6, 12]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨30, [21, 15, 12, 12, 12, 12, 15, 21]⟩,
      ⟨40, [10, 4, 12, -4, 12, 4, 10]⟩,
      ⟨36, [6, 12, -6, -6, 12, 6]⟩,
      ⟨16, [10, 8, 8, 8, 10]⟩,
      ⟨24, [0, -6, -6, 0]⟩,
      ⟨24, [-6, -12, -6]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [21, 15, 12, 12, 12, 12, 15, 21]⟩,
      ⟨40, [10, 4, 12, -4, 12, 4, 10]⟩,
      ⟨36, [6, 12, -6, -6, 12, 6]⟩,
      ⟨16, [10, 8, 8, 8, 10]⟩,
      ⟨24, [0, -6, -6, 0]⟩,
      ⟨24, [-6, -12, -6]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨60, [12, 6, 0, -6, 12, -6, 0, 6, 12]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨30, [21, 15, 12, 12, 12, 12, 15, 21]⟩,
      ⟨40, [10, 4, 12, -4, 12, 4, 10]⟩,
      ⟨36, [6, 12, -6, -6, 12, 6]⟩,
      ⟨16, [10, 8, 8, 8, 10]⟩,
      ⟨24, [0, -6, -6, 0]⟩,
      ⟨24, [-6, -12, -6]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [21, 15, 12, 12, 12, 12, 15, 21]⟩,
      ⟨40, [10, 4, 12, -4, 12, 4, 10]⟩,
      ⟨36, [6, 12, -6, -6, 12, 6]⟩,
      ⟨16, [10, 8, 8, 8, 10]⟩,
      ⟨24, [0, -6, -6, 0]⟩,
      ⟨24, [-6, -12, -6]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q9_checked : checkBoardFast 9 true cert_q9 393 := by decide +kernel

end Chess278212

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def max_lt_of_placement (n : ℕ) (dirs : Finset (ℤ × ℤ)) (T : ℕ) (hT : 0 < T)
    (h : ∀ S ⊆ board n, moves dirs n S < T) : maxMoves dirs n < T := by
  have hle : maxMoves dirs n ≤ T - 1 :=
    (Chess278212Root.max_le_iff dirs n (T - 1)).mpr (fun S hS => by have hi := h S hS; omega)
  omega

noncomputable def unconditional_max_lt (n : ℕ) (queen : Bool) (hn : 1 ≤ n)
    (c : BoardCertificate) (T : ℕ) (hT : 0 < T) (hc : checkBoard n queen c T)
    (hP : c.positive = ∅) (hN : c.negative = ∅) : maxMoves (pieceDirections queen) n < T := by
  apply max_lt_of_placement n (pieceDirections queen) T hT
  intro S hS
  exact certified_placement_lt n queen hn c T hc S hS (by simp [hP]) (by simp [hN])

noncomputable def smallProfileLt (n : ℕ) (queen : Bool) (T : ℕ) : Prop :=
  ∀ S ∈ (((range n) ×ˢ (range n)).image
      (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))).powerset,
    (∑ z ∈ systemKeys n (pieceFamilies queen),
      lineScore (systemLen n z) (linePlacement (systemLen n z) (systemPoint n z) S)) < T

noncomputable instance (n : ℕ) (queen : Bool) (T : ℕ) : Decidable (smallProfileLt n queen T) := by
  unfold smallProfileLt
  infer_instance

noncomputable def direct_max_lt (n : ℕ) (queen : Bool) (hn : 1 ≤ n) (T : ℕ) (hT : 0 < T)
    (h : smallProfileLt n queen T) : maxMoves (pieceDirections queen) n < T := by
  apply max_lt_of_placement n (pieceDirections queen) T hT
  intro S hS
  have hS' := hS
  rw [Chess278212Root.board_eq_image n] at hS'
  have hs := h S (mem_powerset.mpr hS')
  rw [← selected_moves_profiles n queen hn S hS] at hs
  exact_mod_cast hs

end Chess278212

namespace Chess278212

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def direct_q1_checked : smallProfileLt 1 true 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def direct_q2_checked : smallProfileLt 2 true 6 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q3_00 : BoardCertificate :=
  ⟨1, ∅, {(0, 0), (0, 2), (2, 0)},
    [
      ⟨0, [0, 2, 0]⟩,
      ⟨3, [-1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, [0, 2, 0]⟩,
      ⟨3, [0, -1, -1]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0, 2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_00_checked : checkBoard 3 true cert_q3_00 18 := by decide +kernel

noncomputable def cert_q3_01 : BoardCertificate :=
  ⟨3, {(2, 0)}, {(0, 0), (0, 2)},
    [
      ⟨0, [0, 6, 0]⟩,
      ⟨5, [1, 1, 1]⟩,
      ⟨9, [0, -6, -3]⟩,
      ⟨6, [0, -3, 0]⟩,
      ⟨8, [-2, -2, 0]⟩,
      ⟨7, [0, -1, -1]⟩,
      ⟨2, [0, 4, 4]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, -3, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_01_checked : checkBoard 3 true cert_q3_01 18 := by decide +kernel

noncomputable def cert_q3_02 : BoardCertificate :=
  ⟨3, {(0, 2)}, {(0, 0), (2, 0)},
    [
      ⟨6, [0, -3, 0]⟩,
      ⟨8, [-2, -2, 0]⟩,
      ⟨7, [0, -1, -1]⟩,
      ⟨0, [0, 6, 0]⟩,
      ⟨5, [1, 1, 1]⟩,
      ⟨9, [0, -6, -3]⟩,
      ⟨2, [0, 4, 4]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, -3, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_02_checked : checkBoard 3 true cert_q3_02 18 := by decide +kernel

noncomputable def cert_q3_03 : BoardCertificate :=
  ⟨1, {(0, 2), (2, 0)}, {(0, 0)},
    [
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨3, [0, -2, -1]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨3, [0, -2, -1]⟩,
      ⟨0, [0, 2, 2]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_03_checked : checkBoard 3 true cert_q3_03 18 := by decide +kernel

noncomputable def cert_q3_04 : BoardCertificate :=
  ⟨2, {(0, 0)}, {(0, 2), (2, 0)},
    [
      ⟨4, [0, -2, 0]⟩,
      ⟨5, [-1, -1, 0]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨4, [0, -2, 0]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [0, 1, 1]⟩,
      ⟨5, [0, -3, -1]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0, 4, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_04_checked : checkBoard 3 true cert_q3_04 18 := by decide +kernel

noncomputable def cert_q3_05 : BoardCertificate :=
  ⟨1, {(0, 0), (2, 0)}, {(0, 2), (2, 2)},
    [
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, -2, 0]⟩,
      ⟨1, [1, 1, 1]⟩,
      ⟨0, [0, 2, 0]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_05_checked : checkBoard 3 true cert_q3_05 18 := by decide +kernel

noncomputable def cert_q3_06 : BoardCertificate :=
  ⟨1, {(0, 0), (2, 0), (2, 2)}, {(0, 2)},
    [
      ⟨2, [0, -1, 0]⟩,
      ⟨1, [1, 1, 1]⟩,
      ⟨2, [0, -2, 0]⟩,
      ⟨2, [0, -2, 0]⟩,
      ⟨1, [1, 1, 1]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_06_checked : checkBoard 3 true cert_q3_06 18 := by decide +kernel

noncomputable def cert_q3_07 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 2)}, {(2, 0), (2, 2)},
    [
      ⟨2, [0, -2, 0]⟩,
      ⟨1, [1, 1, 1]⟩,
      ⟨0, [0, 2, 0]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_07_checked : checkBoard 3 true cert_q3_07 18 := by decide +kernel

noncomputable def cert_q3_08 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 2), (2, 2)}, {(2, 0)},
    [
      ⟨2, [0, -2, 0]⟩,
      ⟨1, [1, 1, 1]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨1, [1, 1, 1]⟩,
      ⟨2, [0, -2, 0]⟩,
      ⟨2, [0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_08_checked : checkBoard 3 true cert_q3_08 18 := by decide +kernel

noncomputable def cert_q3_09 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 2), (2, 0)}, ∅,
    [
      ⟨2, [0, -2, 0]⟩,
      ⟨1, [1, 1, 1]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, -2, 0]⟩,
      ⟨1, [1, 1, 1]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, -1, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q3_09_checked : checkBoard 3 true cert_q3_09 18 := by decide +kernel

end Chess278212

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def queen_placement_upper_3 (S : Finset (ℤ × ℤ)) (hS : S ⊆ board 3) :
    moves queenDirs 3 S < 18 := by
  by_cases h0 : ((0 : ℤ), (0 : ℤ)) ∈ S
  ·
    by_cases h1 : ((0 : ℤ), (2 : ℤ)) ∈ S
    ·
      by_cases h2 : ((2 : ℤ), (0 : ℤ)) ∈ S
      ·
        exact certified_placement_lt 3 true (by decide) cert_q3_09 18 cert_q3_09_checked S hS
          (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_empty_left S)
      ·
        by_cases h3 : ((2 : ℤ), (2 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 3 true (by decide) cert_q3_08 18 cert_q3_08_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩)
        ·
          exact certified_placement_lt 3 true (by decide) cert_q3_07 18 cert_q3_07_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
    ·
      by_cases h2 : ((2 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((2 : ℤ), (2 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 3 true (by decide) cert_q3_06 18 cert_q3_06_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_empty_left S⟩)
        ·
          exact certified_placement_lt 3 true (by decide) cert_q3_05 18 cert_q3_05_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
      ·
        exact certified_placement_lt 3 true (by decide) cert_q3_04 18 cert_q3_04_checked S hS
          (Finset.insert_subset_iff.mpr ⟨h0, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
  ·
    by_cases h1 : ((0 : ℤ), (2 : ℤ)) ∈ S
    ·
      by_cases h2 : ((2 : ℤ), (0 : ℤ)) ∈ S
      ·
        exact certified_placement_lt 3 true (by decide) cert_q3_03 18 cert_q3_03_checked S hS
          (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_empty_left S⟩)
      ·
        exact certified_placement_lt 3 true (by decide) cert_q3_02 18 cert_q3_02_checked S hS
          (Finset.insert_subset_iff.mpr ⟨h1, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
    ·
      by_cases h2 : ((2 : ℤ), (0 : ℤ)) ∈ S
      ·
        exact certified_placement_lt 3 true (by decide) cert_q3_01 18 cert_q3_01_checked S hS
          (Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_empty_left S⟩⟩)
      ·
        exact certified_placement_lt 3 true (by decide) cert_q3_00 18 cert_q3_00_checked S hS
          (Finset.empty_subset S) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)

noncomputable def finite_queen_upper_3 : q 3 < 18 := by
  exact max_lt_of_placement 3 queenDirs 18 (by decide) queen_placement_upper_3

end Chess278212

namespace Chess278212

noncomputable def cert_q4_00 : BoardCertificate :=
  ⟨2, {(0, 0), (0, 3)}, {(3, 0), (3, 3)},
    [
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨4, [2, 2, 2, 2]⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨7, [0, -1, -1, 0]⟩,
      ⟨8, [0, -4, -2, 0]⟩,
      ⟨6, [2, 0, 0, 0]⟩,
      ⟨6, [2, 0, 0, 0]⟩,
      ⟨8, [0, -4, -2, 0]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_00_checked : checkBoard 4 true cert_q4_00 42 := by decide +kernel

noncomputable def cert_q4_01 : BoardCertificate :=
  ⟨2, {(0, 0), (3, 0)}, {(0, 3), (3, 3)},
    [
      ⟨8, [0, -4, -2, 0]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨7, [0, -3, -1, 0]⟩,
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨7, [1, -1, -1, 0]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_01_checked : checkBoard 4 true cert_q4_01 42 := by decide +kernel

noncomputable def cert_q4_02 : BoardCertificate :=
  ⟨2, {(0, 0), (0, 3), (3, 0)}, {(3, 3)},
    [
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨5, [1, 1, 1, 2]⟩,
      ⟨6, [2, 0, 0, 0]⟩,
      ⟨8, [0, -4, -2, 0]⟩,
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨5, [1, 1, 1, 2]⟩,
      ⟨6, [2, 0, 0, 0]⟩,
      ⟨8, [0, -4, -2, 0]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [3, 3, 3]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [3, 3, 3]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_02_checked : checkBoard 4 true cert_q4_02 42 := by decide +kernel

noncomputable def cert_q4_03 : BoardCertificate :=
  ⟨2, {(0, 3), (3, 3)}, {(0, 0), (3, 0)},
    [
      ⟨8, [0, -2, -4, 0]⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨8, [0, -2, -4, 0]⟩,
      ⟨7, [0, -1, -1, 0]⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨4, [2, 2, 2, 2]⟩,
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_03_checked : checkBoard 4 true cert_q4_03 42 := by decide +kernel

noncomputable def cert_q4_04 : BoardCertificate :=
  ⟨4, {(0, 0), (0, 3), (3, 3)}, {(3, 0)},
    [
      ⟨16, [0, -8, -8, 0]⟩,
      ⟨9, [4, 6, 3, 3]⟩,
      ⟨10, [2, 2, 2, 4]⟩,
      ⟨15, [0, -3, -7, 0]⟩,
      ⟨16, [0, -8, -4, 0]⟩,
      ⟨12, [4, 0, 0, 0]⟩,
      ⟨9, [4, 3, 3, 3]⟩,
      ⟨16, [0, -8, -8, 0]⟩,
      ⟨16, [0, -8, -8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨8, [0, 0, 0]⟩,
      ⟨4, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, 0, 0]⟩,
      ⟨2, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨14, [0, -6, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨5, [3, 3, 3]⟩,
      ⟨0, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [2, 2, 2]⟩,
      ⟨0, [4, 4]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_04_checked : checkBoard 4 true cert_q4_04 42 := by decide +kernel

noncomputable def cert_q4_05 : BoardCertificate :=
  ⟨2, {(3, 0), (3, 3)}, {(0, 0), (0, 3)},
    [
      ⟨7, [0, -1, -1, 0]⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨4, [2, 2, 2, 2]⟩,
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨8, [0, -2, -4, 0]⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨8, [0, -2, -4, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_05_checked : checkBoard 4 true cert_q4_05 42 := by decide +kernel

noncomputable def cert_q4_06 : BoardCertificate :=
  ⟨2, {(0, 0), (3, 0), (3, 3)}, {(0, 3)},
    [
      ⟨8, [0, -4, -2, 0]⟩,
      ⟨6, [2, 0, 0, 0]⟩,
      ⟨5, [1, 1, 1, 2]⟩,
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨8, [0, -2, -4, 0]⟩,
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨1, [3, 3, 3]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [3, 3, 3]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_06_checked : checkBoard 4 true cert_q4_06 42 := by decide +kernel

noncomputable def cert_q4_07 : BoardCertificate :=
  ⟨6, {(0, 3), (3, 0), (3, 3)}, {(0, 0)},
    [
      ⟨24, [0, -6, -12, 0]⟩,
      ⟨21, [-3, -3, 0, 6]⟩,
      ⟨17, [1, 1, 1, 6]⟩,
      ⟨24, [0, -12, -12, 0]⟩,
      ⟨19, [0, -1, -7, 0]⟩,
      ⟨15, [3, 3, 3, 6]⟩,
      ⟨13, [6, 5, 5, 5]⟩,
      ⟨24, [0, -12, -12, 0]⟩,
      ⟨18, [0, 0, -6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [8, 8, 8]⟩,
      ⟨0, [6, 6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨5, [7, 7, 7]⟩,
      ⟨0, [6, 6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨24, [0, -12, -12, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨7, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨10, [-4, -4]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_07_checked : checkBoard 4 true cert_q4_07 42 := by decide +kernel

noncomputable def cert_q4_08 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 3), (3, 0), (3, 3)}, ∅,
    [
      ⟨4, [0, -2, -2, 0]⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨4, [0, -2, -2, 0]⟩,
      ⟨4, [0, -2, -2, 0]⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨4, [0, -2, -2, 0]⟩,
      ⟨4, [0, -2, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, -2, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_08_checked : checkBoard 4 true cert_q4_08 42 := by decide +kernel

noncomputable def cert_q4_09 : BoardCertificate :=
  ⟨2, ∅, {(0, 0), (0, 3), (1, 1), (3, 0), (3, 3)},
    [
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨6, [2, 0, 0, 0]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨5, [1, 0, 1, 2]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨0, [0, 0, 6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [-2, -2, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨5, [-1, -1, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [0, 3, 3, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [0, -2, -2]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_09_checked : checkBoard 4 true cert_q4_09 42 := by decide +kernel

noncomputable def cert_q4_10 : BoardCertificate :=
  ⟨1, {(1, 1)}, {(0, 0), (0, 3), (3, 0), (3, 3)},
    [
      ⟨3, [0, 0, 0, 0]⟩,
      ⟨4, [-1, 0, -2, -1]⟩,
      ⟨3, [1, 0, 0, 0]⟩,
      ⟨3, [0, 0, 0, 0]⟩,
      ⟨3, [0, 0, 0, 0]⟩,
      ⟨3, [-1, 0, -1, 0]⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨2, [0, 1, 1, 0]⟩,
      ⟨3, [0, 0, -1, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 1, 1, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [-1, 0, -1]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_10_checked : checkBoard 4 true cert_q4_10 42 := by decide +kernel

noncomputable def cert_q4_11 : BoardCertificate :=
  ⟨2, {(0, 0), (1, 1)}, {(0, 3), (3, 0), (3, 3)},
    [
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨5, [1, 1, 1, 2]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨7, [0, 0, -3, -1]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨4, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨5, [0, -1, -1]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 2, 2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_11_checked : checkBoard 4 true cert_q4_11 42 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q4_12 : BoardCertificate :=
  ⟨2, {(0, 3)}, {(0, 0), (1, 1), (3, 0), (3, 3)},
    [
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨4, [2, 0, 4, 2]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨5, [0, 1, 1, 0]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨4, [2, 0, 2, 2]⟩,
      ⟨9, [0, -2, -3, -1]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨0, [0, 0, 6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨5, [0, -1, -1]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [2, 0, 2]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_12_checked : checkBoard 4 true cert_q4_12 42 := by decide +kernel

noncomputable def cert_q4_13 : BoardCertificate :=
  ⟨2, {(0, 3), (1, 1)}, {(0, 0), (3, 0), (3, 3)},
    [
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨6, [-2, 0, 0, 0]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨5, [0, 1, 1, 0]⟩,
      ⟨5, [0, 1, 1, 0]⟩,
      ⟨6, [-2, 0, -1, 0]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [1, 1, 1]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_13_checked : checkBoard 4 true cert_q4_13 42 := by decide +kernel

noncomputable def cert_q4_14 : BoardCertificate :=
  ⟨2, {(3, 0)}, {(0, 0), (0, 3), (1, 1), (3, 3)},
    [
      ⟨7, [0, -1, -1, 0]⟩,
      ⟨4, [2, 0, 2, 2]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨3, [3, 0, 3, 3]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨0, [0, 0, 6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, -1, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [-1, -2, -1]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [2, 0, 2]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_14_checked : checkBoard 4 true cert_q4_14 42 := by decide +kernel

noncomputable def cert_q4_15 : BoardCertificate :=
  ⟨2, {(1, 1), (3, 0)}, {(0, 0), (0, 3), (3, 3)},
    [
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨6, [-2, 0, -2, 0]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨6, [-2, 0, 0, 0]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨3, [1, 1, 1]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [1, 1, 1]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_15_checked : checkBoard 4 true cert_q4_15 42 := by decide +kernel

noncomputable def cert_q4_16 : BoardCertificate :=
  ⟨2, {(0, 3), (3, 0)}, {(0, 0), (1, 1), (3, 3)},
    [
      ⟨8, [0, -2, -4, 0]⟩,
      ⟨4, [2, 0, 6, 2]⟩,
      ⟨7, [0, -1, -1, 1]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨2, [4, 0, 5, 4]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨7, [0, -3, -1, 0]⟩,
      ⟨0, [0, 0, 6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, -4, -4, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨7, [-1, -3, -2]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [2, 0, 2]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_16_checked : checkBoard 4 true cert_q4_16 42 := by decide +kernel

noncomputable def cert_q4_17 : BoardCertificate :=
  ⟨2, {(0, 3), (1, 1), (3, 0)}, {(0, 0), (3, 3)},
    [
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨6, [-2, 0, -2, 0]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨6, [-2, 0, -2, 0]⟩,
      ⟨5, [2, 1, 1, 1]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨3, [1, 1, 1]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [1, 1, 1]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_17_checked : checkBoard 4 true cert_q4_17 42 := by decide +kernel

noncomputable def cert_q4_18 : BoardCertificate :=
  ⟨1, {(1, 1), (3, 3)}, {(0, 0), (0, 3), (3, 0)},
    [
      ⟨2, [0, 1, 1, 0]⟩,
      ⟨4, [-1, 0, -2, -1]⟩,
      ⟨3, [0, 0, 0, 1]⟩,
      ⟨4, [0, -1, -2, 0]⟩,
      ⟨2, [0, 1, 1, 0]⟩,
      ⟨4, [-1, 0, -2, -1]⟩,
      ⟨3, [0, 0, 0, 1]⟩,
      ⟨4, [0, -1, -2, 0]⟩,
      ⟨3, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨1, [0, 2, 2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, [2, 2, 2]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [-1, 0, -1]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_18_checked : checkBoard 4 true cert_q4_18 42 := by decide +kernel

noncomputable def cert_q4_19 : BoardCertificate :=
  ⟨1, {(0, 0), (1, 1), (3, 3)}, {(0, 3), (3, 0)},
    [
      ⟨3, [0, -1, 0, 0]⟩,
      ⟨3, [0, 0, -1, 0]⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨3, [0, 0, -1, 0]⟩,
      ⟨3, [0, -1, 0, 0]⟩,
      ⟨3, [0, 0, -1, 0]⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨3, [0, 0, -1, 0]⟩,
      ⟨2, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [-1, 0, -1]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_19_checked : checkBoard 4 true cert_q4_19 42 := by decide +kernel

noncomputable def cert_q4_20 : BoardCertificate :=
  ⟨2, {(0, 0)}, {(0, 3), (1, 1), (1, 2), (3, 0), (3, 3)},
    [
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨2, [4, 0, 0, 4]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨7, [0, -1, -1, 0]⟩,
      ⟨7, [0, -3, -1, 0]⟩,
      ⟨8, [0, 0, -2, 0]⟩,
      ⟨4, [2, 0, 2, 2]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [-1, -2, -1]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [2, 0, 2]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0, 0, 6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_20_checked : checkBoard 4 true cert_q4_20 42 := by decide +kernel

noncomputable def cert_q4_21 : BoardCertificate :=
  ⟨2, {(0, 0), (1, 2)}, {(0, 3), (1, 1), (3, 0), (3, 3)},
    [
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨6, [0, 0, 0, -2]⟩,
      ⟨5, [1, 1, 2, 2]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨5, [2, 0, 1, 1]⟩,
      ⟨6, [-2, 0, -2, 0]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_21_checked : checkBoard 4 true cert_q4_21 42 := by decide +kernel

noncomputable def cert_q4_22 : BoardCertificate :=
  ⟨4, {(3, 3)}, {(0, 0), (0, 3), (1, 1), (1, 2), (3, 0)},
    [
      ⟨12, [0, 0, 0, 0]⟩,
      ⟨8, [4, 0, 0, 4]⟩,
      ⟨13, [0, -1, -1, 3]⟩,
      ⟨12, [0, 0, -4, 0]⟩,
      ⟨12, [0, 0, 0, 0]⟩,
      ⟨17, [0, 0, -5, -1]⟩,
      ⟨8, [4, 0, 4, 4]⟩,
      ⟨13, [0, -1, -5, 0]⟩,
      ⟨12, [0, 0, -4, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [-4, -6, -2]⟩,
      ⟨4, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, 0, 0]⟩,
      ⟨8, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0, 0, 12, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨7, [1, 1, 1]⟩,
      ⟨2, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, 0, 0]⟩,
      ⟨4, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_22_checked : checkBoard 4 true cert_q4_22 42 := by decide +kernel

noncomputable def cert_q4_23 : BoardCertificate :=
  ⟨2, {(1, 2), (3, 3)}, {(0, 0), (0, 3), (1, 1), (3, 0)},
    [
      ⟨5, [0, 1, 1, 0]⟩,
      ⟨6, [0, 0, 0, -2]⟩,
      ⟨4, [2, 2, 3, 2]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨6, [0, 0, 0, 0]⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨6, [-2, 0, -2, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨3, [1, 1, 1]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_23_checked : checkBoard 4 true cert_q4_23 42 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q4_24 : BoardCertificate :=
  ⟨2, {(0, 0), (3, 3)}, {(0, 3), (1, 1), (1, 2), (3, 0)},
    [
      ⟨8, [0, -4, -2, 0]⟩,
      ⟨4, [2, 0, 0, 2]⟩,
      ⟨9, [-1, -3, -2, 0]⟩,
      ⟨8, [0, -2, -4, 0]⟩,
      ⟨7, [0, -3, -1, 0]⟩,
      ⟨8, [0, 0, -2, 0]⟩,
      ⟨4, [2, 0, 2, 2]⟩,
      ⟨8, [0, -2, -4, 0]⟩,
      ⟨8, [0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨5, [-1, -1, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [2, 0, 2]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0, 0, 6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_24_checked : checkBoard 4 true cert_q4_24 42 := by decide +kernel

noncomputable def cert_q4_25 : BoardCertificate :=
  ⟨2, {(0, 0), (1, 2), (3, 3)}, {(0, 3), (1, 1), (3, 0)},
    [
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨6, [0, 0, 0, -2]⟩,
      ⟨5, [1, 1, 1, 2]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨6, [0, -2, 0, 0]⟩,
      ⟨5, [2, 0, 1, 1]⟩,
      ⟨6, [-2, 0, -2, 0]⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨8, [0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨3, [1, 1, 1]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [1, 0, 1]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q4_25_checked : checkBoard 4 true cert_q4_25 42 := by decide +kernel

end Chess278212

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def queen_placement_upper_4 (S : Finset (ℤ × ℤ)) (hS : S ⊆ board 4) :
    moves queenDirs 4 S < 42 := by
  by_cases h0 : ((0 : ℤ), (0 : ℤ)) ∈ S
  ·
    by_cases h1 : ((0 : ℤ), (3 : ℤ)) ∈ S
    ·
      by_cases h2 : ((3 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((3 : ℤ), (3 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 4 true (by decide) cert_q4_08 42 cert_q4_08_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_empty_left S)
        ·
          exact certified_placement_lt 4 true (by decide) cert_q4_02 42 cert_q4_02_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩)
      ·
        by_cases h3 : ((3 : ℤ), (3 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 4 true (by decide) cert_q4_04 42 cert_q4_04_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩)
        ·
          exact certified_placement_lt 4 true (by decide) cert_q4_00 42 cert_q4_00_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
    ·
      by_cases h2 : ((3 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((3 : ℤ), (3 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 4 true (by decide) cert_q4_06 42 cert_q4_06_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_empty_left S⟩)
        ·
          exact certified_placement_lt 4 true (by decide) cert_q4_01 42 cert_q4_01_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
      ·
        by_cases h3 : ((3 : ℤ), (3 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_19 42 cert_q4_19_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (2 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 4 true (by decide) cert_q4_25 42 cert_q4_25_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)
            ·
              exact certified_placement_lt 4 true (by decide) cert_q4_24 42 cert_q4_24_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_11 42 cert_q4_11_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h4, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (2 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 4 true (by decide) cert_q4_21 42 cert_q4_21_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h5, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
            ·
              exact certified_placement_lt 4 true (by decide) cert_q4_20 42 cert_q4_20_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
  ·
    by_cases h1 : ((0 : ℤ), (3 : ℤ)) ∈ S
    ·
      by_cases h2 : ((3 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((3 : ℤ), (3 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 4 true (by decide) cert_q4_07 42 cert_q4_07_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_empty_left S⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_17 42 cert_q4_17_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_16 42 cert_q4_16_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
      ·
        by_cases h3 : ((3 : ℤ), (3 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 4 true (by decide) cert_q4_03 42 cert_q4_03_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_13 42 cert_q4_13_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_12 42 cert_q4_12_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
    ·
      by_cases h2 : ((3 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((3 : ℤ), (3 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 4 true (by decide) cert_q4_05 42 cert_q4_05_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_empty_left S⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_15 42 cert_q4_15_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_14 42 cert_q4_14_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
      ·
        by_cases h3 : ((3 : ℤ), (3 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_18 42 cert_q4_18_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (2 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 4 true (by decide) cert_q4_23 42 cert_q4_23_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩)
            ·
              exact certified_placement_lt 4 true (by decide) cert_q4_22 42 cert_q4_22_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_10 42 cert_q4_10_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h4, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
          ·
            exact certified_placement_lt 4 true (by decide) cert_q4_09 42 cert_q4_09_checked S hS
              (Finset.empty_subset S) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)

noncomputable def finite_queen_upper_4 : q 4 < 42 := by
  exact max_lt_of_placement 4 queenDirs 42 (by decide) queen_placement_upper_4

end Chess278212

namespace Chess278212

noncomputable def cert_q5_00 : BoardCertificate :=
  ⟨6, {(1, 1)}, {(0, 0), (0, 4), (4, 0), (4, 4)},
    [
      ⟨24, [0, 0, 0, 0, 0]⟩,
      ⟨29, [-6, 0, -11, -5, 1]⟩,
      ⟨27, [6, 0, -3, -3, 3]⟩,
      ⟨31, [0, -6, -7, -1, 5]⟩,
      ⟨29, [0, 0, -5, -5, 0]⟩,
      ⟨24, [0, 0, 0, 0, 0]⟩,
      ⟨29, [-6, 0, -11, -5, 1]⟩,
      ⟨26, [6, 0, -2, -2, 4]⟩,
      ⟨30, [0, -6, -6, 0, 6]⟩,
      ⟨28, [0, 0, -4, -4, 0]⟩,
      ⟨24, [0, 0, -6, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨13, [6, 5, 5, 5]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨13, [6, 5, 5, 5]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨13, [0, 11, 11, 11, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [5, 4, 4, 5]⟩,
      ⟨11, [1, 1, 1]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [6, 6, 6, 6]⟩,
      ⟨12, [-6, 0, -6]⟩,
      ⟨6, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_00_checked : checkBoard 5 true cert_q5_00 78 := by decide +kernel

noncomputable def cert_q5_01 : BoardCertificate :=
  ⟨16, {(0, 0), (1, 1)}, {(0, 4), (4, 0), (4, 4)},
    [
      ⟨66, [0, -18, -2, 14, 0]⟩,
      ⟨80, [-16, 0, -32, -16, 0]⟩,
      ⟨75, [16, 0, -11, -11, 5]⟩,
      ⟨95, [-13, -29, -18, -2, 14]⟩,
      ⟨75, [0, 0, -11, -11, 0]⟩,
      ⟨66, [0, -18, -2, 14, 0]⟩,
      ⟨80, [-16, 0, -32, -16, 0]⟩,
      ⟨80, [16, 0, -16, -16, 0]⟩,
      ⟨100, [-13, -29, -23, -7, 9]⟩,
      ⟨80, [0, 0, -16, -16, 0]⟩,
      ⟨48, [0, 0, -16, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨30, [18, 18, 18, 18]⟩,
      ⟨30, [2, 2, 2]⟩,
      ⟨32, [-16, -16]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [18, 18, 18, 18]⟩,
      ⟨30, [2, 2, 2]⟩,
      ⟨32, [-16, -16]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨21, [0, 43, 43, 43, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨32, [16, 16, 16, 16]⟩,
      ⟨23, [9, 9, 9]⟩,
      ⟨32, [-16, -16]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨34, [15, 14, 14, 15]⟩,
      ⟨32, [-16, 0, -16]⟩,
      ⟨0, [16, 16]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_01_checked : checkBoard 5 true cert_q5_01 78 := by decide +kernel

noncomputable def cert_q5_02 : BoardCertificate :=
  ⟨12, {(0, 4), (1, 1)}, {(0, 0), (4, 0), (4, 4)},
    [
      ⟨60, [0, 0, -12, -24, 0]⟩,
      ⟨48, [-12, 0, -12, 0, 12]⟩,
      ⟨44, [13, 4, 4, 4, 15]⟩,
      ⟨58, [2, -10, -10, 0, 12]⟩,
      ⟨60, [0, 0, -12, -12, 0]⟩,
      ⟨49, [0, -1, -1, 0, 0]⟩,
      ⟨50, [-12, 0, -14, -2, 10]⟩,
      ⟨40, [20, 8, 8, 8, 12]⟩,
      ⟨48, [12, 0, 0, 0, 12]⟩,
      ⟨67, [0, -24, -19, -7, 0]⟩,
      ⟨48, [0, 0, -12, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨30, [6, 6, 6, 12]⟩,
      ⟨24, [0, 0, 0]⟩,
      ⟨22, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨36, [5, 0, 0, 7]⟩,
      ⟨20, [4, 4, 4]⟩,
      ⟨8, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨48, [0, -4, 0, 12, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨40, [8, -4, -4, 0]⟩,
      ⟨24, [0, 0, 0]⟩,
      ⟨24, [-12, -12]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨32, [8, 4, 4, 8]⟩,
      ⟨24, [-12, 0, -12]⟩,
      ⟨5, [7, 7]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_02_checked : checkBoard 5 true cert_q5_02 78 := by decide +kernel

noncomputable def cert_q5_03 : BoardCertificate :=
  ⟨8, {(0, 0), (0, 4), (1, 1)}, {(4, 0), (4, 4)},
    [
      ⟨48, [0, -16, -16, -16, 0]⟩,
      ⟨33, [-4, 0, -9, -1, 7]⟩,
      ⟨31, [12, 4, 1, 1, 5]⟩,
      ⟨40, [0, -8, -8, 0, 8]⟩,
      ⟨40, [0, 0, -8, -8, 0]⟩,
      ⟨36, [0, -12, -4, 4, 0]⟩,
      ⟨32, [0, 0, -8, 0, 8]⟩,
      ⟨25, [15, 7, 7, 7, 8]⟩,
      ⟨32, [8, 0, 0, 0, 8]⟩,
      ⟨46, [0, -16, -14, -6, 0]⟩,
      ⟨24, [0, 0, -8, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [8, 4, 4, 4]⟩,
      ⟨16, [0, 0, 0]⟩,
      ⟨16, [-8, -8]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨22, [8, 2, 2, 2]⟩,
      ⟨7, [9, 9, 9]⟩,
      ⟨4, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨32, [0, -8, 0, 8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨27, [5, -3, -3, 0]⟩,
      ⟨16, [0, 0, 0]⟩,
      ⟨12, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨24, [4, 0, 0, 4]⟩,
      ⟨16, [-8, 0, -8]⟩,
      ⟨0, [8, 8]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_03_checked : checkBoard 5 true cert_q5_03 78 := by decide +kernel

noncomputable def cert_q5_04 : BoardCertificate :=
  ⟨20, {(1, 1), (4, 0)}, {(0, 0), (0, 4), (4, 4)},
    [
      ⟨88, [0, 0, -8, -8, 0]⟩,
      ⟨86, [-20, 0, -26, -6, 14]⟩,
      ⟨68, [32, 12, 12, 12, 20]⟩,
      ⟨80, [20, 0, 0, 0, 20]⟩,
      ⟨109, [0, -40, -29, -9, 0]⟩,
      ⟨101, [0, -1, -21, -40, 0]⟩,
      ⟨80, [-20, 0, -20, 0, 20]⟩,
      ⟨72, [28, 8, 8, 8, 20]⟩,
      ⟨94, [6, -14, -14, 0, 20]⟩,
      ⟨100, [0, 0, -20, -20, 0]⟩,
      ⟨80, [0, 0, -20, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨70, [1, -10, -10, 9]⟩,
      ⟨31, [9, 9, 9]⟩,
      ⟨20, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨60, [0, 0, 0, 20]⟩,
      ⟨40, [0, 0, 0]⟩,
      ⟨36, [-16, -16]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨80, [0, 20, 0, -9, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨58, [2, 2, 2, 20]⟩,
      ⟨40, [0, 0, 0]⟩,
      ⟨40, [-20, -20]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨42, [18, 18, 18, 20]⟩,
      ⟨40, [-20, 0, -20]⟩,
      ⟨0, [20, 20]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_04_checked : checkBoard 5 true cert_q5_04 78 := by decide +kernel

noncomputable def cert_q5_05 : BoardCertificate :=
  ⟨8, {(0, 0), (1, 1), (4, 0)}, {(0, 4), (4, 4)},
    [
      ⟨36, [0, -8, -4, 4, 0]⟩,
      ⟨32, [-8, 0, -8, 0, 8]⟩,
      ⟨25, [15, 7, 7, 7, 8]⟩,
      ⟨32, [8, 0, 0, 0, 8]⟩,
      ⟨46, [0, -16, -14, -6, 0]⟩,
      ⟨48, [0, -8, -16, -16, 0]⟩,
      ⟨33, [-8, 0, -9, -1, 7]⟩,
      ⟨31, [12, 4, 1, 1, 5]⟩,
      ⟨40, [0, -8, -8, 0, 8]⟩,
      ⟨40, [0, 0, -8, -8, 0]⟩,
      ⟨24, [0, 0, -8, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨24, [8, 0, 0, 0]⟩,
      ⟨7, [9, 9, 9]⟩,
      ⟨6, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨22, [8, 2, 2, 2]⟩,
      ⟨16, [0, 0, 0]⟩,
      ⟨16, [-8, -8]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨32, [0, 8, 0, -8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨25, [0, -1, -1, 7]⟩,
      ⟨16, [0, 0, 0]⟩,
      ⟨10, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨22, [4, 2, 2, 6]⟩,
      ⟨16, [-8, 0, -8]⟩,
      ⟨0, [8, 8]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_05_checked : checkBoard 5 true cert_q5_05 78 := by decide +kernel

noncomputable def cert_q5_06 : BoardCertificate :=
  ⟨9, {(0, 4), (4, 0)}, {(0, 0), (1, 1), (4, 4)},
    [
      ⟨54, [0, -9, -18, -18, 0]⟩,
      ⟨26, [18, 0, 10, 10, 10]⟩,
      ⟨45, [0, -9, -9, 0, 9]⟩,
      ⟨50, [13, 4, -5, -14, -9]⟩,
      ⟨45, [0, -18, -9, 0, 0]⟩,
      ⟨54, [0, -9, -18, -18, 0]⟩,
      ⟨26, [18, 0, 10, 10, 10]⟩,
      ⟨45, [0, -9, -9, 0, 9]⟩,
      ⟨50, [13, 4, -5, -14, -9]⟩,
      ⟨45, [0, -18, -9, 0, 0]⟩,
      ⟨0, [0, 0, 36, 36, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨27, [0, 0, 0, 9]⟩,
      ⟨14, [4, 4, 4]⟩,
      ⟨9, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨27, [0, 0, 0, 9]⟩,
      ⟨14, [4, 4, 4]⟩,
      ⟨7, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨54, [0, -18, -18, -18, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨22, [6, 5, 5, 8]⟩,
      ⟨26, [-4, -8, -4]⟩,
      ⟨9, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨28, [3, -1, -1, 5]⟩,
      ⟨4, [14, 0, 14]⟩,
      ⟨18, [-9, -9]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_06_checked : checkBoard 5 true cert_q5_06 78 := by decide +kernel

noncomputable def cert_q5_07 : BoardCertificate :=
  ⟨6, {(0, 4), (1, 1), (4, 0)}, {(0, 0), (4, 4)},
    [
      ⟨31, [0, -1, -7, -12, 0]⟩,
      ⟨24, [-6, 0, -6, 0, 6]⟩,
      ⟨18, [12, 6, 11, 6, 6]⟩,
      ⟨27, [2, 0, -3, 1, 7]⟩,
      ⟨36, [0, -12, -12, -6, 0]⟩,
      ⟨30, [0, 0, -6, -12, 0]⟩,
      ⟨24, [-6, 0, -6, 0, 6]⟩,
      ⟨17, [7, 7, 7, 7, 12]⟩,
      ⟨25, [6, 0, -1, -1, 5]⟩,
      ⟨36, [0, -12, -12, -6, 0]⟩,
      ⟨24, [0, 0, -6, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨18, [0, 0, 0, 6]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨0, [6, 6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨19, [1, -1, -1, 4]⟩,
      ⟨6, [6, 6, 6]⟩,
      ⟨2, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨36, [0, -6, -12, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨22, [2, -4, -4, 0]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨11, [-5, -5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨18, [2, 0, 0, 4]⟩,
      ⟨12, [-6, 0, -6]⟩,
      ⟨0, [6, 6]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_07_checked : checkBoard 5 true cert_q5_07 78 := by decide +kernel

noncomputable def cert_q5_08 : BoardCertificate :=
  ⟨3, {(0, 0), (0, 4), (1, 1), (4, 0)}, {(4, 4)},
    [
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨12, [0, 0, -3, 0, 3]⟩,
      ⟨9, [6, 3, 3, 3, 3]⟩,
      ⟨13, [2, 0, -1, 0, 3]⟩,
      ⟨18, [0, -6, -6, -3, 0]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨12, [0, 0, -3, 0, 3]⟩,
      ⟨9, [6, 3, 3, 3, 3]⟩,
      ⟨13, [2, -1, -1, 0, 3]⟩,
      ⟨18, [0, -6, -6, -3, 0]⟩,
      ⟨9, [0, 0, -3, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨9, [3, 0, 0, 0]⟩,
      ⟨3, [3, 3, 3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [3, 0, 0, 0]⟩,
      ⟨3, [3, 3, 3]⟩,
      ⟨1, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨18, [0, -2, -3, -3, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨11, [1, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [2, 0, 0, 1]⟩,
      ⟨6, [-3, 0, -3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_08_checked : checkBoard 5 true cert_q5_08 78 := by decide +kernel

noncomputable def cert_q5_09 : BoardCertificate :=
  ⟨5, {(1, 1), (4, 4)}, {(0, 0), (0, 4), (4, 0)},
    [
      ⟨20, [0, 0, 0, 0, 0]⟩,
      ⟨24, [-5, 0, -9, -4, 1]⟩,
      ⟨20, [5, 0, 0, 0, 5]⟩,
      ⟨26, [-1, -6, -5, 10, 5]⟩,
      ⟨25, [0, 0, -5, -10, 0]⟩,
      ⟨20, [0, 0, 0, 0, 0]⟩,
      ⟨24, [-5, 0, -9, -4, 1]⟩,
      ⟨20, [5, 0, 0, 0, 5]⟩,
      ⟨26, [-1, -6, -5, 0, 5]⟩,
      ⟨25, [0, 0, -5, -10, 0]⟩,
      ⟨25, [0, 0, -10, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨10, [5, 5, 5, 5]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨8, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨10, [5, 5, 5, 5]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨9, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨10, [0, 10, 10, 10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨15, [3, 0, 0, 2]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨11, [5, 4, 4, 4]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_09_checked : checkBoard 5 true cert_q5_09 78 := by decide +kernel

noncomputable def cert_q5_10 : BoardCertificate :=
  ⟨5, {(0, 0), (1, 1), (4, 4)}, {(0, 4), (4, 0)},
    [
      ⟨20, [0, -5, 0, 5, 0]⟩,
      ⟨23, [-5, 0, -8, -3, 2]⟩,
      ⟨21, [5, 0, -1, -1, 4]⟩,
      ⟨29, [-4, -9, -5, 9, 5]⟩,
      ⟨25, [0, 0, -5, -10, 0]⟩,
      ⟨20, [0, -5, 0, 5, 0]⟩,
      ⟨23, [-5, 0, -8, -3, 2]⟩,
      ⟨21, [5, 0, -1, -1, 4]⟩,
      ⟨29, [-4, -9, -5, 0, 5]⟩,
      ⟨25, [0, 0, -5, -10, 0]⟩,
      ⟨20, [0, 0, -10, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨10, [5, 5, 5, 5]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨10, [-5, -5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨10, [5, 5, 5, 5]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨10, [-5, -5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, 12, 12, 12, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [3, 1, 1, 3]⟩,
      ⟨9, [1, 1, 1]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [4, 3, 3, 4]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_10_checked : checkBoard 5 true cert_q5_10 78 := by decide +kernel

noncomputable def cert_q5_11 : BoardCertificate :=
  ⟨30, {(0, 4), (1, 1), (4, 4)}, {(0, 0), (4, 0)},
    [
      ⟨154, [0, -4, -34, -60, 0]⟩,
      ⟨120, [-30, 0, -30, 0, 30]⟩,
      ⟨85, [60, 35, 35, 35, 35]⟩,
      ⟨120, [0, 0, 0, 30, 60]⟩,
      ⟨158, [0, -8, -38, -60, 0]⟩,
      ⟨150, [0, 0, -30, -30, 0]⟩,
      ⟨142, [-30, 0, -52, -22, 8]⟩,
      ⟨95, [55, 25, 25, 25, 30]⟩,
      ⟨118, [18, 2, 2, 14, 44]⟩,
      ⟨180, [0, -60, -60, -60, 0]⟩,
      ⟨150, [0, 0, -60, -60, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨85, [19, 5, 5, 16]⟩,
      ⟨68, [0, -8, -8]⟩,
      ⟨30, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨97, [23, -7, -7, 0]⟩,
      ⟨51, [9, 28, 9]⟩,
      ⟨0, [30, 30]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨120, [0, -30, 0, 30, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨120, [0, -30, -30, 0]⟩,
      ⟨44, [16, 16, 16]⟩,
      ⟨30, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨78, [12, 12, 12, 30]⟩,
      ⟨60, [-30, 0, -30]⟩,
      ⟨19, [11, 11]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_11_checked : checkBoard 5 true cert_q5_11 78 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q5_12 : BoardCertificate :=
  ⟨10, {(0, 0), (0, 4), (1, 1), (4, 4)}, {(4, 0)},
    [
      ⟨60, [0, -10, -20, -20, 0]⟩,
      ⟨40, [-10, 0, -10, 0, 10]⟩,
      ⟨31, [19, 9, 9, 9, 10]⟩,
      ⟨48, [-2, -8, -6, 20, 14]⟩,
      ⟨51, [0, -1, -11, -20, 0]⟩,
      ⟨49, [0, -10, -9, 1, 0]⟩,
      ⟨42, [-10, 0, -12, -2, 8]⟩,
      ⟨29, [20, 11, 11, 11, 11]⟩,
      ⟨40, [10, 0, 0, 0, 10]⟩,
      ⟨60, [0, -20, -20, -20, 0]⟩,
      ⟨40, [0, 0, -20, -20, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨26, [10, 4, 4, 4]⟩,
      ⟨20, [0, 0, 0]⟩,
      ⟨17, [-7, -7]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [10, 0, 0, 0]⟩,
      ⟨10, [10, 10, 10]⟩,
      ⟨1, [9, 9]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨40, [0, -10, 0, 10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨39, [1, -9, -9, 0]⟩,
      ⟨20, [0, 0, 0]⟩,
      ⟨4, [6, 6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨31, [1, -1, -1, 8]⟩,
      ⟨20, [-10, 0, -10]⟩,
      ⟨0, [10, 10]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_12_checked : checkBoard 5 true cert_q5_12 78 := by decide +kernel

noncomputable def cert_q5_13 : BoardCertificate :=
  ⟨25, {(1, 1), (4, 0), (4, 4)}, {(0, 0), (0, 4)},
    [
      ⟨125, [0, -3, -25, -22, 0]⟩,
      ⟨112, [-25, 0, -37, -12, 13]⟩,
      ⟨76, [33, 24, 24, 24, 41]⟩,
      ⟨92, [15, 8, 8, 18, 43]⟩,
      ⟨150, [0, -50, -50, -50, 0]⟩,
      ⟨125, [0, 0, -25, -50, 0]⟩,
      ⟨100, [-25, 0, -25, 0, 25]⟩,
      ⟨74, [50, 26, 26, 26, 26]⟩,
      ⟨103, [-3, -3, 0, 25, 50]⟩,
      ⟨138, [0, -13, -38, -50, 0]⟩,
      ⟨125, [0, 0, -50, -50, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨84, [16, -9, -9, 0]⟩,
      ⟨33, [17, 17, 17]⟩,
      ⟨0, [25, 25]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨74, [19, 1, 1, 7]⟩,
      ⟨60, [0, -10, -10]⟩,
      ⟨25, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨100, [0, 25, 0, -25, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨100, [0, -25, -25, 0]⟩,
      ⟨43, [7, 7, 7]⟩,
      ⟨25, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨65, [25, 10, 10, 10]⟩,
      ⟨50, [-25, 0, -25]⟩,
      ⟨16, [9, 9]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_13_checked : checkBoard 5 true cert_q5_13 78 := by decide +kernel

noncomputable def cert_q5_14 : BoardCertificate :=
  ⟨10, {(0, 0), (1, 1), (4, 0), (4, 4)}, {(0, 4)},
    [
      ⟨49, [0, -19, -9, 1, 0]⟩,
      ⟨42, [-10, 0, -12, -2, 8]⟩,
      ⟨29, [20, 11, 11, 11, 11]⟩,
      ⟨40, [10, 0, 0, 0, 10]⟩,
      ⟨60, [0, -20, -20, -20, 0]⟩,
      ⟨60, [0, -10, -20, -20, 0]⟩,
      ⟨40, [-1, 0, -10, 0, 10]⟩,
      ⟨31, [19, 9, 9, 9, 10]⟩,
      ⟨48, [-2, -8, -6, 20, 14]⟩,
      ⟨51, [0, -1, -11, -20, 0]⟩,
      ⟨40, [0, 0, -20, -20, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨30, [10, 0, 0, 0]⟩,
      ⟨10, [10, 10, 10]⟩,
      ⟨1, [9, 9]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨26, [10, 4, 4, 4]⟩,
      ⟨20, [0, 0, 0]⟩,
      ⟨17, [-7, -7]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨40, [0, 10, 0, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨39, [0, -9, -9, 1]⟩,
      ⟨20, [0, 0, 0]⟩,
      ⟨4, [6, 6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨31, [8, -1, -1, 1]⟩,
      ⟨20, [-10, 0, -10]⟩,
      ⟨0, [10, 10]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_14_checked : checkBoard 5 true cert_q5_14 78 := by decide +kernel

noncomputable def cert_q5_15 : BoardCertificate :=
  ⟨3, {(0, 4), (1, 1), (4, 0), (4, 4)}, {(0, 0)},
    [
      ⟨15, [0, 0, -3, -6, 0]⟩,
      ⟨12, [-3, 0, -3, 0, 3]⟩,
      ⟨9, [3, 3, 3, 3, 6]⟩,
      ⟨11, [1, 1, 1, 3, 6]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨15, [0, 0, -3, -6, 0]⟩,
      ⟨12, [-3, 0, -3, 0, 3]⟩,
      ⟨9, [6, 3, 3, 3, 3]⟩,
      ⟨11, [1, 1, 1, 3, 6]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨15, [0, 0, -6, -6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨3, [3, 3, 3]⟩,
      ⟨1, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨1, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨18, [0, -1, 0, -4, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨10, [1, -1, -1, 1]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨6, [-3, 0, -3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_15_checked : checkBoard 5 true cert_q5_15 78 := by decide +kernel

noncomputable def cert_q5_16 : BoardCertificate :=
  ⟨5, {(0, 0), (0, 4), (1, 1), (4, 0), (4, 4)}, ∅,
    [
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨20, [-5, 0, -5, 0, 5]⟩,
      ⟨17, [9, 4, 3, 3, 4]⟩,
      ⟨18, [2, 4, 2, 5, 10]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨30, [0, -5, -10, -10, 0]⟩,
      ⟨20, [0, 0, -5, 0, 5]⟩,
      ⟨17, [9, 4, 3, 3, 4]⟩,
      ⟨18, [2, 2, 2, 5, 10]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨20, [0, 0, -6, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨15, [5, 0, 0, 0]⟩,
      ⟨4, [6, 6, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [5, 0, 0, 0]⟩,
      ⟨4, [6, 6, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [0, -8, 0, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨14, [3, 1, 1, 3]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_16_checked : checkBoard 5 true cert_q5_16 78 := by decide +kernel

noncomputable def cert_q5_17 : BoardCertificate :=
  ⟨2, {(1, 3)}, {(0, 0), (0, 4), (1, 1), (4, 0), (4, 4)},
    [
      ⟨10, [0, -2, -2, 0, 0]⟩,
      ⟨8, [2, 0, -2, 0, -2]⟩,
      ⟨11, [-1, -3, -2, 0, 2]⟩,
      ⟨12, [2, 0, -2, -4, -2]⟩,
      ⟨9, [0, -1, -1, 0, 0]⟩,
      ⟨12, [0, -2, -4, -2, 0]⟩,
      ⟨9, [2, 0, -1, -1, 1]⟩,
      ⟨12, [0, -2, -4, -2, 0]⟩,
      ⟨12, [-2, 0, -4, -4, -2]⟩,
      ⟨8, [0, 0, 0, 0, 0]⟩,
      ⟨0, [0, 0, 8, 8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [2, 2, 2, 2]⟩,
      ⟨3, [1, 1, 1]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [2, 2, 2, 2]⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, 0, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [2, 2, 2, 2]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [2, 2, 2, 2]⟩,
      ⟨0, [4, 0, 4]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_17_checked : checkBoard 5 true cert_q5_17 78 := by decide +kernel

noncomputable def cert_q5_18 : BoardCertificate :=
  ⟨12, {(0, 0), (1, 3)}, {(0, 4), (1, 1), (4, 0), (4, 4)},
    [
      ⟨60, [0, -24, -12, 0, 0]⟩,
      ⟨48, [12, 0, -12, 0, -12]⟩,
      ⟨47, [12, 1, 1, 1, 13]⟩,
      ⟨64, [8, -4, -16, -12, 0]⟩,
      ⟨60, [0, -12, -12, 0, 0]⟩,
      ⟨61, [0, -24, -13, -1, 0]⟩,
      ⟨44, [18, 0, 4, 4, 10]⟩,
      ⟨37, [23, 11, 11, 11, 12]⟩,
      ⟨48, [-12, 0, -12, 0, 12]⟩,
      ⟨49, [0, -1, -1, 0, 0]⟩,
      ⟨48, [0, 0, 0, 12, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨41, [7, -5, -5, 0]⟩,
      ⟨24, [0, 0, 0]⟩,
      ⟨20, [-8, -8]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨35, [1, 1, 1, 12]⟩,
      ⟨24, [-12, 0, -12]⟩,
      ⟨11, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨48, [0, 0, -12, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨26, [12, 10, 10, 10]⟩,
      ⟨24, [0, 0, 0]⟩,
      ⟨24, [-12, -12]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨36, [11, 0, 0, 1]⟩,
      ⟨23, [1, 0, 1]⟩,
      ⟨7, [5, 5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_18_checked : checkBoard 5 true cert_q5_18 78 := by decide +kernel

noncomputable def cert_q5_19 : BoardCertificate :=
  ⟨3, {(0, 4), (1, 3)}, {(0, 0), (1, 1), (4, 0), (4, 4)},
    [
      ⟨17, [0, -2, -5, -6, 0]⟩,
      ⟨12, [3, 0, -3, 0, -3]⟩,
      ⟨15, [0, -3, -3, 0, 3]⟩,
      ⟨18, [3, 0, -3, -6, -3]⟩,
      ⟨12, [0, 0, 0, 0, 0]⟩,
      ⟨17, [0, -3, -5, -2, 0]⟩,
      ⟨14, [4, 0, -2, 0, 0]⟩,
      ⟨15, [3, 0, -3, -3, 0]⟩,
      ⟨15, [0, 0, -4, -3, 0]⟩,
      ⟨12, [0, -3, 0, 3, 0]⟩,
      ⟨3, [0, 0, 9, 9, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [1, 1, 1, 3]⟩,
      ⟨6, [-3, 0, -3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [0, 0, -3, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨7, [3, 2, 2, 2]⟩,
      ⟨1, [5, 0, 5]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_19_checked : checkBoard 5 true cert_q5_19 78 := by decide +kernel

noncomputable def cert_q5_20 : BoardCertificate :=
  ⟨6, {(0, 0), (0, 4), (1, 3)}, {(1, 1), (4, 0), (4, 4)},
    [
      ⟨36, [0, -12, -12, -12, 0]⟩,
      ⟨24, [6, 0, -6, 0, -6]⟩,
      ⟨23, [4, 1, 1, 3, 9]⟩,
      ⟨30, [6, 0, -6, -6, 0]⟩,
      ⟨30, [0, -6, -6, 0, 0]⟩,
      ⟨35, [0, -12, -11, -5, 0]⟩,
      ⟨24, [7, 0, 0, 0, 5]⟩,
      ⟨19, [11, 5, 5, 5, 6]⟩,
      ⟨24, [0, 0, -6, 0, 6]⟩,
      ⟨27, [0, -6, -3, 3, 0]⟩,
      ⟨24, [0, 0, 0, 6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [4, -2, -2, 0]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨8, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨18, [3, 0, 0, 3]⟩,
      ⟨12, [-6, 0, -6]⟩,
      ⟨0, [6, 6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨18, [0, 0, -6, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨15, [6, 3, 3, 3]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨17, [6, 1, 1, 1]⟩,
      ⟨5, [7, 0, 7]⟩,
      ⟨4, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_20_checked : checkBoard 5 true cert_q5_20 78 := by decide +kernel

noncomputable def cert_q5_21 : BoardCertificate :=
  ⟨10, {(4, 0)}, {(0, 0), (0, 4), (1, 1), (1, 3), (4, 4)},
    [
      ⟨57, [0, -10, -17, -7, 0]⟩,
      ⟨38, [12, 0, 2, 0, 10]⟩,
      ⟨56, [0, -10, -16, -6, 4]⟩,
      ⟨57, [11, 1, -9, -17, -8]⟩,
      ⟨50, [0, -20, -10, 0, 0]⟩,
      ⟨60, [0, -10, -20, -20, 0]⟩,
      ⟨40, [14, 0, 0, 0, 6]⟩,
      ⟨59, [0, -10, -19, -9, 1]⟩,
      ⟨58, [10, 0, -10, -18, -8]⟩,
      ⟨50, [0, -10, -10, 0, 0]⟩,
      ⟨5, [0, 0, 35, 35, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨22, [8, 8, 8, 10]⟩,
      ⟨11, [9, 9, 9]⟩,
      ⟨6, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨24, [6, 6, 6, 10]⟩,
      ⟨14, [6, 0, 6]⟩,
      ⟨20, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨40, [0, 0, 0, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [10, 10, 10, 10]⟩,
      ⟨20, [0, 0, 0]⟩,
      ⟨12, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨28, [7, 2, 2, 5]⟩,
      ⟨9, [11, 0, 11]⟩,
      ⟨20, [-10, -10]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_21_checked : checkBoard 5 true cert_q5_21 78 := by decide +kernel

noncomputable def cert_q5_22 : BoardCertificate :=
  ⟨6, {(1, 3), (4, 0)}, {(0, 0), (0, 4), (1, 1), (4, 4)},
    [
      ⟨28, [0, -4, -4, 0, 0]⟩,
      ⟨24, [6, 0, -6, 0, -6]⟩,
      ⟨29, [0, -5, -5, 1, 7]⟩,
      ⟨36, [6, 0, -6, -12, -6]⟩,
      ⟨30, [0, -12, -6, 0, 0]⟩,
      ⟨33, [0, -3, -9, -12, 0]⟩,
      ⟨25, [5, 0, -1, 0, 6]⟩,
      ⟨29, [1, -5, -5, 0, 6]⟩,
      ⟨33, [-6, 0, -12, -9, -3]⟩,
      ⟨24, [0, 0, 0, 0, 0]⟩,
      ⟨2, [0, 0, 22, 22, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨18, [3, 0, 0, 3]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨6, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨13, [5, 5, 5, 6]⟩,
      ⟨12, [-6, 0, -6]⟩,
      ⟨6, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [0, 0, -12, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [6, 6, 6, 6]⟩,
      ⟨13, [-1, -1, 0]⟩,
      ⟨6, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [6, 6, 6, 6]⟩,
      ⟨3, [9, 0, 9]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_22_checked : checkBoard 5 true cert_q5_22 78 := by decide +kernel

noncomputable def cert_q5_23 : BoardCertificate :=
  ⟨11, {(0, 0), (4, 0)}, {(0, 4), (1, 1), (1, 3), (4, 4)},
    [
      ⟨60, [0, -22, -16, -5, 0]⟩,
      ⟨29, [22, 0, 15, 0, 15]⟩,
      ⟨41, [14, 3, 3, 3, 11]⟩,
      ⟨49, [15, 4, -5, -5, 2]⟩,
      ⟨55, [0, -22, -11, 0, 0]⟩,
      ⟨66, [0, -22, -22, -22, 0]⟩,
      ⟨37, [22, 0, 7, 7, 7]⟩,
      ⟨47, [8, -3, -3, 0, 11]⟩,
      ⟨50, [16, 0, -6, -6, 0]⟩,
      ⟨55, [0, -11, -11, 0, 0]⟩,
      ⟨44, [0, 0, 0, 11, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨33, [9, 0, 0, 2]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨5, [6, 6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨35, [9, -2, -2, 0]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨22, [-11, -11]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨44, [0, 0, 0, -11, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨28, [7, 5, 5, 9]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨13, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨43, [0, -10, -10, 1]⟩,
      ⟨14, [8, 0, 8]⟩,
      ⟨20, [-9, -9]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_23_checked : checkBoard 5 true cert_q5_23 78 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q5_24 : BoardCertificate :=
  ⟨5, {(0, 0), (1, 3), (4, 0)}, {(0, 4), (1, 1), (4, 4)},
    [
      ⟨26, [0, -10, -6, -1, 0]⟩,
      ⟨20, [5, 0, -5, 0, -5]⟩,
      ⟨15, [9, 5, 5, 5, 6]⟩,
      ⟨23, [8, 3, -2, -3, -1]⟩,
      ⟨25, [0, -10, -5, 0, 0]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨20, [5, 0, 0, 0, 5]⟩,
      ⟨15, [10, 5, 5, 5, 5]⟩,
      ⟨22, [-5, 0, -7, -2, 3]⟩,
      ⟨21, [0, 0, -1, -1, 0]⟩,
      ⟨20, [0, 0, 0, 5, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 5]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨2, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨25, [0, 0, -10, -3, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨13, [2, 2, 2, 5]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨8, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [3, 0, 0, 2]⟩,
      ⟨9, [1, 0, 1]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_24_checked : checkBoard 5 true cert_q5_24 78 := by decide +kernel

noncomputable def cert_q5_25 : BoardCertificate :=
  ⟨5, {(0, 0), (0, 4), (1, 3), (4, 0)}, {(1, 1), (4, 4)},
    [
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨20, [5, 0, -5, 0, -5]⟩,
      ⟨15, [5, 5, 5, 5, 10]⟩,
      ⟨23, [8, 3, -2, -3, -1]⟩,
      ⟨25, [0, -10, -5, 0, 0]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨20, [4, 0, 0, 7, 6]⟩,
      ⟨15, [10, 5, 5, 5, 5]⟩,
      ⟨22, [0, 0, -7, -2, 3]⟩,
      ⟨25, [0, -5, -5, 0, 0]⟩,
      ⟨20, [0, 0, 0, 5, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨3, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [1, 0, 0, 4]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [0, 0, -10, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨13, [5, 2, 2, 2]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨8, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [5, 0, 0, 0]⟩,
      ⟨5, [5, 0, 5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_25_checked : checkBoard 5 true cert_q5_25 78 := by decide +kernel

noncomputable def cert_q5_26 : BoardCertificate :=
  ⟨10, {(4, 4)}, {(0, 0), (0, 4), (1, 1), (1, 3), (4, 0)},
    [
      ⟨57, [0, -7, -17, -10, 0]⟩,
      ⟨32, [10, 0, 8, 0, 18]⟩,
      ⟨50, [10, 0, -10, -10, 0]⟩,
      ⟨51, [-2, -11, -9, 1, 11]⟩,
      ⟨50, [0, 0, -10, -20, 0]⟩,
      ⟨50, [0, -10, -10, 0, 0]⟩,
      ⟨52, [10, 0, -10, -12, -2]⟩,
      ⟨53, [0, -10, -13, -3, 7]⟩,
      ⟨34, [20, 0, 6, 6, 6]⟩,
      ⟨60, [0, -10, -20, -20, 0]⟩,
      ⟨40, [0, 0, 0, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [10, 10, 10, 10]⟩,
      ⟨20, [0, 0, 0]⟩,
      ⟨18, [-8, -8]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨28, [7, 2, 2, 5]⟩,
      ⟨3, [17, 0, 17]⟩,
      ⟨20, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨17, [0, 0, 23, 23, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨28, [2, 2, 2, 10]⟩,
      ⟨17, [3, 3, 3]⟩,
      ⟨6, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [0, 0, 0, 10]⟩,
      ⟨20, [0, 0, 0]⟩,
      ⟨20, [-10, -10]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_26_checked : checkBoard 5 true cert_q5_26 78 := by decide +kernel

noncomputable def cert_q5_27 : BoardCertificate :=
  ⟨9, {(1, 3), (4, 4)}, {(0, 0), (0, 4), (1, 1), (4, 0)},
    [
      ⟨44, [0, -8, -8, 0, 0]⟩,
      ⟨36, [9, 0, -9, 0, -9]⟩,
      ⟨33, [7, 3, 3, 5, 14]⟩,
      ⟨38, [7, -2, -2, 0, 9]⟩,
      ⟨54, [0, -9, -18, -18, 0]⟩,
      ⟨45, [0, 0, -9, -9, 0]⟩,
      ⟨34, [9, 0, 2, 2, 11]⟩,
      ⟨30, [15, 6, 6, 6, 9]⟩,
      ⟨36, [-9, 0, -9, 0, 9]⟩,
      ⟨50, [0, -5, -14, -18, 0]⟩,
      ⟨36, [0, 0, 0, -9, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨27, [0, 0, 0, 9]⟩,
      ⟨18, [0, 0, 0]⟩,
      ⟨11, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨19, [8, 8, 8, 9]⟩,
      ⟨18, [-9, 0, -9]⟩,
      ⟨0, [9, 9]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨36, [0, 0, -9, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨31, [5, -4, -4, 0]⟩,
      ⟨9, [9, 9, 9]⟩,
      ⟨9, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨32, [0, -5, -5, 4]⟩,
      ⟨16, [2, 0, 2]⟩,
      ⟨18, [-9, -9]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_27_checked : checkBoard 5 true cert_q5_27 78 := by decide +kernel

noncomputable def cert_q5_28 : BoardCertificate :=
  ⟨3, {(0, 0), (4, 4)}, {(0, 4), (1, 1), (1, 3), (4, 0)},
    [
      ⟨18, [0, -6, -6, -3, 0]⟩,
      ⟨9, [3, 0, 3, 0, 6]⟩,
      ⟨15, [3, 0, -3, -3, 0]⟩,
      ⟨16, [-1, -4, -3, 0, 3]⟩,
      ⟨17, [0, -2, -5, -6, 0]⟩,
      ⟨16, [0, -6, -4, -1, 0]⟩,
      ⟨15, [4, 0, -2, -3, -1]⟩,
      ⟨15, [0, -3, -3, 0, 3]⟩,
      ⟨10, [6, 0, 2, 2, 2]⟩,
      ⟨18, [0, -3, -6, -6, 0]⟩,
      ⟨18, [0, 0, -6, -6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨11, [-3, -5, -2]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [2, 1, 1, 2]⟩,
      ⟨4, [2, 0, 2]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0, 0, 12, 12, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨9, [0, 0, 0, 3]⟩,
      ⟨2, [4, 4, 4]⟩,
      ⟨2, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨10, [0, -1, -1, 2]⟩,
      ⟨2, [4, 0, 4]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_28_checked : checkBoard 5 true cert_q5_28 78 := by decide +kernel

noncomputable def cert_q5_29 : BoardCertificate :=
  ⟨3, {(0, 0), (1, 3), (4, 4)}, {(0, 4), (1, 1), (4, 0)},
    [
      ⟨16, [0, -6, -4, -1, 0]⟩,
      ⟨12, [3, 0, -3, 0, -3]⟩,
      ⟨9, [3, 3, 3, 3, 6]⟩,
      ⟨14, [3, 0, -2, 5, 1]⟩,
      ⟨17, [0, -2, -5, -6, 0]⟩,
      ⟨16, [0, -6, -4, -1, 0]⟩,
      ⟨12, [3, 0, 0, 0, 3]⟩,
      ⟨8, [6, 4, 6, 4, 4]⟩,
      ⟨12, [-3, 0, -3, 0, 3]⟩,
      ⟨16, [0, -1, -4, -6, 0]⟩,
      ⟨18, [0, 0, -6, -6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨11, [1, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [1, 0, 0, 2]⟩,
      ⟨6, [-3, 0, -3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, 0, -3, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨9, [1, 0, 0, 2]⟩,
      ⟨5, [1, 1, 1]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨10, [1, -1, -1, 1]⟩,
      ⟨5, [1, 0, 1]⟩,
      ⟨1, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_29_checked : checkBoard 5 true cert_q5_29 78 := by decide +kernel

noncomputable def cert_q5_30 : BoardCertificate :=
  ⟨11, {(0, 4), (4, 4)}, {(0, 0), (1, 1), (1, 3), (4, 0)},
    [
      ⟨63, [0, -8, -19, -22, 0]⟩,
      ⟨32, [12, 0, 12, 0, 22]⟩,
      ⟨44, [11, 0, 0, 0, 11]⟩,
      ⟨52, [2, -8, -8, 1, 12]⟩,
      ⟨58, [0, -3, -14, -22, 0]⟩,
      ⟨55, [0, -11, -11, 0, 0]⟩,
      ⟨47, [19, 0, -3, -3, 0]⟩,
      ⟨44, [11, 0, 0, 0, 11]⟩,
      ⟨37, [22, 0, 7, 7, 7]⟩,
      ⟨66, [0, -22, -22, -22, 0]⟩,
      ⟨44, [0, 0, 0, -11, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨25, [10, 8, 8, 9]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨19, [-8, -8]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨40, [0, -7, -7, 4]⟩,
      ⟨14, [8, 0, 8]⟩,
      ⟨11, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨44, [0, 0, 0, 11, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨33, [0, 0, 0, 11]⟩,
      ⟨19, [3, 3, 3]⟩,
      ⟨5, [6, 6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨38, [0, -5, -5, 6]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨22, [-11, -11]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_30_checked : checkBoard 5 true cert_q5_30 78 := by decide +kernel

noncomputable def cert_q5_31 : BoardCertificate :=
  ⟨17, {(0, 4), (1, 3), (4, 4)}, {(0, 0), (1, 1), (4, 0)},
    [
      ⟨94, [0, -9, -26, -17, 0]⟩,
      ⟨68, [17, 0, -17, 0, -17]⟩,
      ⟨64, [4, 4, 4, 17, 34]⟩,
      ⟨71, [15, -2, -3, 0, 16]⟩,
      ⟨102, [0, -17, -34, -34, 0]⟩,
      ⟨85, [0, 0, -17, -17, 0]⟩,
      ⟨66, [17, 0, 2, 2, 19]⟩,
      ⟨55, [30, 13, 13, 13, 17]⟩,
      ⟨68, [-17, 0, -17, 0, 17]⟩,
      ⟨102, [0, -17, -34, -34, 0]⟩,
      ⟨68, [0, 0, 0, -17, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨68, [0, -17, -17, 0]⟩,
      ⟨34, [0, 0, 0]⟩,
      ⟨26, [-9, -9]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨58, [9, -7, -7, 1]⟩,
      ⟨34, [-17, 0, -17]⟩,
      ⟨0, [17, 17]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨51, [0, 0, -17, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨44, [17, 7, 7, 7]⟩,
      ⟨17, [17, 17, 17]⟩,
      ⟨0, [17, 17]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨40, [17, 11, 11, 11]⟩,
      ⟨21, [13, 0, 13]⟩,
      ⟨34, [-17, -17]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_31_checked : checkBoard 5 true cert_q5_31 78 := by decide +kernel

noncomputable def cert_q5_32 : BoardCertificate :=
  ⟨3, {(0, 0), (0, 4), (1, 3), (4, 4)}, {(1, 1), (4, 0)},
    [
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨12, [3, 0, -3, 0, -3]⟩,
      ⟨9, [3, 3, 3, 3, 6]⟩,
      ⟨13, [3, 0, -1, 0, 2]⟩,
      ⟨18, [0, -3, -6, -6, 0]⟩,
      ⟨18, [0, -6, -6, -3, 0]⟩,
      ⟨13, [2, 0, -1, 0, 3]⟩,
      ⟨9, [6, 3, 3, 3, 3]⟩,
      ⟨12, [0, 0, -3, 0, 3]⟩,
      ⟨18, [0, -3, -6, -6, 0]⟩,
      ⟨18, [0, 0, -6, -3, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨11, [0, -2, -2, 1]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [1, 0, 0, 2]⟩,
      ⟨6, [-3, 0, -3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨9, [3, 0, 0, 0]⟩,
      ⟨3, [3, 3, 3]⟩,
      ⟨1, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [3, 0, 0, 0]⟩,
      ⟨3, [3, 0, 3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_32_checked : checkBoard 5 true cert_q5_32 78 := by decide +kernel

noncomputable def cert_q5_33 : BoardCertificate :=
  ⟨14, {(4, 0), (4, 4)}, {(0, 0), (0, 4), (1, 1), (1, 3)},
    [
      ⟨84, [0, -14, -28, -14, 0]⟩,
      ⟨38, [28, 0, 18, 0, 18]⟩,
      ⟨56, [14, 0, 0, 0, 14]⟩,
      ⟨58, [14, 0, -2, -2, 12]⟩,
      ⟨84, [0, -28, -28, -28, 0]⟩,
      ⟨84, [0, -14, -28, -28, 0]⟩,
      ⟨45, [28, 0, 11, 11, 11]⟩,
      ⟨56, [14, 0, 0, 0, 14]⟩,
      ⟨51, [28, 0, 5, 5, 5]⟩,
      ⟨84, [0, -14, -28, -28, 0]⟩,
      ⟨56, [0, 0, 0, -14, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨47, [0, -5, -5, 9]⟩,
      ⟨25, [3, 3, 3]⟩,
      ⟨8, [6, 6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨54, [0, -12, -12, 2]⟩,
      ⟨25, [3, 0, 3]⟩,
      ⟨28, [-14, -14]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨56, [0, 0, 0, -14, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨35, [10, 7, 7, 11]⟩,
      ⟨17, [11, 11, 11]⟩,
      ⟨0, [14, 14]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨48, [0, -6, -6, 8]⟩,
      ⟨17, [11, 0, 11]⟩,
      ⟨28, [-14, -14]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_33_checked : checkBoard 5 true cert_q5_33 78 := by decide +kernel

noncomputable def cert_q5_34 : BoardCertificate :=
  ⟨11, {(1, 3), (4, 0), (4, 4)}, {(0, 0), (0, 4), (1, 1)},
    [
      ⟨55, [0, -11, -11, 0, 0]⟩,
      ⟨44, [11, 0, -11, 0, -11]⟩,
      ⟨36, [11, 8, 8, 8, 19]⟩,
      ⟨42, [21, 10, 2, 2, 3]⟩,
      ⟨66, [0, -22, -22, -22, 0]⟩,
      ⟨55, [0, 0, -11, -22, 0]⟩,
      ⟨32, [12, 0, 12, 12, 22]⟩,
      ⟨31, [22, 13, 14, 13, 13]⟩,
      ⟨44, [-11, 0, -11, 0, 11]⟩,
      ⟨61, [0, -6, -17, -22, 0]⟩,
      ⟨44, [0, 0, 0, -11, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨43, [0, -10, -10, 1]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨11, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨25, [10, 8, 8, 9]⟩,
      ⟨22, [-11, 0, -11]⟩,
      ⟨0, [11, 11]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨55, [0, 0, -22, -22, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨38, [6, -5, -5, 0]⟩,
      ⟨13, [9, 9, 9]⟩,
      ⟨1, [10, 10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨43, [0, -10, -10, 1]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨22, [-11, -11]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_34_checked : checkBoard 5 true cert_q5_34 78 := by decide +kernel

noncomputable def cert_q5_35 : BoardCertificate :=
  ⟨3, {(0, 0), (1, 3), (4, 0), (4, 4)}, {(0, 4), (1, 1)},
    [
      ⟨15, [0, -6, -3, 0, 0]⟩,
      ⟨12, [3, 0, -3, 0, -3]⟩,
      ⟨7, [6, 5, 7, 5, 5]⟩,
      ⟨11, [6, 3, 1, 5, 1]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨11, [1, 0, 1, 3, 6]⟩,
      ⟨7, [6, 5, 5, 5, 5]⟩,
      ⟨12, [-3, 0, -3, 0, 3]⟩,
      ⟨15, [0, 0, -3, -6, 0]⟩,
      ⟨18, [0, 0, -6, -6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [2, 1, 1, 2]⟩,
      ⟨6, [-3, 0, -3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, -6, -6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨5, [1, 1, 1]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_35_checked : checkBoard 5 true cert_q5_35 78 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q5_36 : BoardCertificate :=
  ⟨2, {(0, 4), (1, 3), (4, 0), (4, 4)}, {(0, 0), (1, 1)},
    [
      ⟨11, [0, -1, -3, -4, 0]⟩,
      ⟨8, [2, 0, -2, 0, -2]⟩,
      ⟨6, [2, 2, 2, 2, 4]⟩,
      ⟨8, [4, 2, 0, 0, 0]⟩,
      ⟨12, [0, -4, -4, -4, 0]⟩,
      ⟨11, [0, -1, -3, -4, 0]⟩,
      ⟨7, [1, 0, 1, 2, 4]⟩,
      ⟨6, [4, 2, 2, 2, 2]⟩,
      ⟨8, [0, 0, -2, 0, 2]⟩,
      ⟨12, [0, -2, -4, -4, 0]⟩,
      ⟨8, [0, 0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨9, [-1, -3, -2, 0]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, 0, -4, -4, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [2, 0, 0, 0]⟩,
      ⟨2, [2, 2, 2]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [2, 0, 0, 0]⟩,
      ⟨3, [1, 0, 1]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_36_checked : checkBoard 5 true cert_q5_36 78 := by decide +kernel

noncomputable def cert_q5_37 : BoardCertificate :=
  ⟨5, {(0, 0), (0, 4), (1, 3), (4, 0), (4, 4)}, {(1, 1)},
    [
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨20, [5, 0, -5, 0, -5]⟩,
      ⟨17, [4, 3, 17, 4, 9]⟩,
      ⟨18, [10, 5, 2, 4, 2]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨18, [2, 0, 2, 5, 10]⟩,
      ⟨17, [9, 4, 3, 3, 4]⟩,
      ⟨20, [0, 0, -5, 0, 5]⟩,
      ⟨30, [0, -5, -10, -10, 0]⟩,
      ⟨30, [0, 0, -10, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨14, [3, 1, 1, 3]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [0, 0, -10, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨15, [5, 0, 0, 0]⟩,
      ⟨4, [6, 6, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [5, 0, 0, 0]⟩,
      ⟨4, [6, 0, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_37_checked : checkBoard 5 true cert_q5_37 78 := by decide +kernel

noncomputable def cert_q5_38 : BoardCertificate :=
  ⟨2, ∅, {(0, 0), (0, 4), (1, 1), (1, 3), (3, 1), (4, 0), (4, 4)},
    [
      ⟨12, [0, -2, -4, -2, 0]⟩,
      ⟨6, [4, 0, 2, 0, 2]⟩,
      ⟨12, [0, -2, -4, -2, 0]⟩,
      ⟨8, [3, 0, 0, 0, 1]⟩,
      ⟨12, [0, -2, -4, -2, 0]⟩,
      ⟨12, [0, -2, -4, -2, 0]⟩,
      ⟨6, [4, 0, 2, 0, 2]⟩,
      ⟨12, [0, -2, -4, -2, 0]⟩,
      ⟨8, [3, 0, 0, 0, 1]⟩,
      ⟨12, [0, -2, -4, -2, 0]⟩,
      ⟨8, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨0, [4, 0, 4]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨0, [4, 0, 4]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0, 0, 8, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [2, 2, 2, 2]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [1, 0, 0, 1]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨4, [-2, -2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_38_checked : checkBoard 5 true cert_q5_38 78 := by decide +kernel

noncomputable def cert_q5_39 : BoardCertificate :=
  ⟨1, {(3, 1)}, {(0, 0), (0, 4), (1, 1), (1, 3), (4, 0), (4, 4)},
    [
      ⟨6, [0, -1, -2, -1, 0]⟩,
      ⟨4, [1, 0, 0, 0, 1]⟩,
      ⟨5, [0, -1, -1, 0, 1]⟩,
      ⟨5, [-1, 0, -2, -1, 0]⟩,
      ⟨4, [0, 0, 0, 0, 0]⟩,
      ⟨5, [0, -1, -1, 0, 0]⟩,
      ⟨4, [1, 0, -1, 0, -1]⟩,
      ⟨5, [0, -1, -1, 0, 1]⟩,
      ⟨6, [1, 0, -1, -2, -1]⟩,
      ⟨5, [0, -1, -1, 0, 0]⟩,
      ⟨1, [0, 0, 3, 3, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨2, [-1, 0, -1]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [1, 0, 0, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, -1, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨2, [1, 1, 1, 1]⟩,
      ⟨0, [2, 0, 2]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_39_checked : checkBoard 5 true cert_q5_39 78 := by decide +kernel

noncomputable def cert_q5_40 : BoardCertificate :=
  ⟨6, {(0, 0)}, {(0, 4), (1, 1), (1, 3), (3, 1), (4, 0), (4, 4)},
    [
      ⟨30, [0, -12, -6, 0, 0]⟩,
      ⟨17, [12, 0, 7, 0, 7]⟩,
      ⟨36, [0, -6, -12, -6, 0]⟩,
      ⟨27, [9, 0, -3, -3, 0]⟩,
      ⟨33, [0, -6, -9, -3, 0]⟩,
      ⟨33, [0, -12, -9, -3, 0]⟩,
      ⟨17, [12, 0, 7, 0, 7]⟩,
      ⟨36, [0, -6, -12, -6, 0]⟩,
      ⟨27, [6, 0, -3, -3, 3]⟩,
      ⟨30, [0, -6, -6, 0, 0]⟩,
      ⟨24, [0, 0, 0, 6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨13, [6, 5, 5, 5]⟩,
      ⟨3, [9, 0, 9]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨13, [6, 5, 5, 5]⟩,
      ⟨6, [6, 0, 6]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [0, 0, 24, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [5, 4, 4, 5]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨11, [-5, -5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨24, [0, -6, -6, 0]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_40_checked : checkBoard 5 true cert_q5_40 78 := by decide +kernel

noncomputable def cert_q5_41 : BoardCertificate :=
  ⟨13, {(0, 0), (3, 1)}, {(0, 4), (1, 1), (1, 3), (4, 0), (4, 4)},
    [
      ⟨65, [0, -26, -13, 0, 0]⟩,
      ⟨44, [16, 0, 8, 0, 18]⟩,
      ⟨40, [25, 12, 12, 12, 13]⟩,
      ⟨52, [-13, 0, -13, 0, 13]⟩,
      ⟨54, [0, -2, -2, 0, 0]⟩,
      ⟨65, [0, -26, -13, 0, 0]⟩,
      ⟨52, [13, 0, -13, 0, -13]⟩,
      ⟨51, [12, 1, 1, 2, 15]⟩,
      ⟨65, [13, 0, -13, -13, 0]⟩,
      ⟨65, [0, -13, -13, 0, 0]⟩,
      ⟨52, [0, 0, 0, 13, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨29, [10, 10, 10, 13]⟩,
      ⟨26, [-13, 0, -13]⟩,
      ⟨4, [9, 9]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨39, [13, 0, 0, 0]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨52, [0, 0, -13, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨38, [8, 1, 1, 6]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨48, [0, -9, -9, 4]⟩,
      ⟨25, [1, 0, 1]⟩,
      ⟨13, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_41_checked : checkBoard 5 true cert_q5_41 78 := by decide +kernel

noncomputable def cert_q5_42 : BoardCertificate :=
  ⟨3, {(0, 4)}, {(0, 0), (1, 1), (1, 3), (3, 1), (4, 0), (4, 4)},
    [
      ⟨18, [0, -3, -6, -6, 0]⟩,
      ⟨8, [5, 0, 4, 0, 5]⟩,
      ⟨18, [0, -3, -6, -3, 0]⟩,
      ⟨18, [3, 0, -3, -6, -3]⟩,
      ⟨17, [0, -3, -5, -2, 0]⟩,
      ⟨15, [0, -3, -3, 0, 0]⟩,
      ⟨9, [6, 0, 3, 0, 3]⟩,
      ⟨16, [0, -3, -4, -1, 2]⟩,
      ⟨13, [6, 0, 0, -1, -1]⟩,
      ⟨15, [0, -6, -3, 0, 0]⟩,
      ⟨2, [0, 0, 10, 10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨8, [1, 1, 1, 3]⟩,
      ⟨3, [3, 0, 3]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [0, 0, 0, 3]⟩,
      ⟨0, [6, 0, 6]⟩,
      ⟨5, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨9, [-3, -3, 0]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨10, [2, -1, -1, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_42_checked : checkBoard 5 true cert_q5_42 78 := by decide +kernel

noncomputable def cert_q5_43 : BoardCertificate :=
  ⟨6, {(0, 4), (3, 1)}, {(0, 0), (1, 1), (1, 3), (4, 0), (4, 4)},
    [
      ⟨36, [0, -6, -12, -12, 0]⟩,
      ⟨27, [6, 0, -3, 0, 3]⟩,
      ⟨31, [5, -1, -7, -6, 0]⟩,
      ⟨36, [-6, 0, -12, -12, -6]⟩,
      ⟨25, [0, -1, -1, 0, 0]⟩,
      ⟨29, [0, -5, -5, 0, 0]⟩,
      ⟨24, [6, 0, -6, 0, -6]⟩,
      ⟨29, [0, -5, -5, 1, 7]⟩,
      ⟨36, [6, 0, -6, -12, -6]⟩,
      ⟨30, [0, -12, -6, 0, 0]⟩,
      ⟨0, [0, 0, 24, 24, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨13, [5, 5, 5, 6]⟩,
      ⟨12, [-6, 0, -6]⟩,
      ⟨5, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [6, 6, 6, 6]⟩,
      ⟨6, [6, 0, 6]⟩,
      ⟨3, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [0, 0, -12, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [6, 6, 6, 6]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨6, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨16, [3, 2, 2, 5]⟩,
      ⟨6, [6, 0, 6]⟩,
      ⟨12, [-6, -6]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_43_checked : checkBoard 5 true cert_q5_43 78 := by decide +kernel

noncomputable def cert_q5_44 : BoardCertificate :=
  ⟨9, {(0, 0), (0, 4)}, {(1, 1), (1, 3), (3, 1), (4, 0), (4, 4)},
    [
      ⟨54, [0, -18, -18, -18, 0]⟩,
      ⟨26, [18, 0, 10, 0, 10]⟩,
      ⟨39, [6, -3, -3, 0, 9]⟩,
      ⟨42, [9, 0, -6, -6, 3]⟩,
      ⟨45, [0, -9, -9, 0, 0]⟩,
      ⟨45, [0, -18, -9, 0, 0]⟩,
      ⟨23, [18, 0, 13, 0, 13]⟩,
      ⟨33, [12, 3, 3, 3, 9]⟩,
      ⟨39, [18, 0, 0, -3, -3]⟩,
      ⟨48, [0, -18, -12, -3, 0]⟩,
      ⟨36, [0, 0, 0, 9, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨29, [4, -2, -2, 3]⟩,
      ⟨18, [0, 0, 0]⟩,
      ⟨18, [-9, -9]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨32, [4, -5, -5, 0]⟩,
      ⟨15, [3, 0, 3]⟩,
      ⟨10, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨36, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨22, [9, 5, 5, 5]⟩,
      ⟨18, [0, 0, 0]⟩,
      ⟨9, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨35, [1, -8, -8, 0]⟩,
      ⟨15, [3, 0, 3]⟩,
      ⟨13, [-4, -4]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_44_checked : checkBoard 5 true cert_q5_44 78 := by decide +kernel

noncomputable def cert_q5_45 : BoardCertificate :=
  ⟨15, {(0, 0), (0, 4), (3, 1)}, {(1, 1), (1, 3), (4, 0), (4, 4)},
    [
      ⟨90, [0, -30, -30, -30, 0]⟩,
      ⟨59, [16, 0, 1, 0, 15]⟩,
      ⟨43, [30, 17, 17, 17, 17]⟩,
      ⟨62, [-15, 0, -17, -2, 13]⟩,
      ⟨60, [0, 0, 0, 0, 0]⟩,
      ⟨75, [0, -30, -15, 0, 0]⟩,
      ⟨60, [15, 0, -15, 0, -15]⟩,
      ⟨47, [28, 13, 13, 13, 15]⟩,
      ⟨69, [21, 0, -9, -9, 0]⟩,
      ⟨75, [0, -30, -15, 0, 0]⟩,
      ⟨60, [0, 0, 0, 15, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨47, [0, -2, -2, 13]⟩,
      ⟨30, [-15, 0, -15]⟩,
      ⟨15, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨59, [1, -14, -14, 0]⟩,
      ⟨28, [2, 0, 2]⟩,
      ⟨6, [9, 9]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨75, [0, 0, -30, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨39, [6, 6, 6, 15]⟩,
      ⟨34, [-4, -4, 0]⟩,
      ⟨28, [-13, -13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨45, [0, 0, 0, 15]⟩,
      ⟨30, [0, 0, 0]⟩,
      ⟨1, [14, 14]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_45_checked : checkBoard 5 true cert_q5_45 78 := by decide +kernel

noncomputable def cert_q5_46 : BoardCertificate :=
  ⟨5, {(0, 0), (0, 4), (3, 1), (4, 0)}, {(1, 1), (1, 3), (4, 4)},
    [
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨21, [6, 0, -1, 0, 3]⟩,
      ⟨14, [10, 6, 6, 6, 6]⟩,
      ⟨20, [-5, 0, -5, 0, 5]⟩,
      ⟨24, [0, -9, -4, 1, 0]⟩,
      ⟨30, [0, -10, -10, -5, 0]⟩,
      ⟨20, [5, 0, -5, 0, -1]⟩,
      ⟨16, [5, 4, 4, 4, 9]⟩,
      ⟨25, [5, 0, -5, -5, 0]⟩,
      ⟨26, [0, -10, -6, -1, 0]⟩,
      ⟨20, [0, 0, 0, 5, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨16, [1, -1, -1, 3]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨18, [2, -3, -3, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [0, 0, -10, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨13, [2, 2, 2, 5]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨9, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 5]⟩,
      ⟨5, [5, 0, 5]⟩,
      ⟨2, [3, 3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_46_checked : checkBoard 5 true cert_q5_46 78 := by decide +kernel

noncomputable def cert_q5_47 : BoardCertificate :=
  ⟨3, {(0, 0), (0, 4), (4, 4)}, {(1, 1), (1, 3), (3, 1), (4, 0)},
    [
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨7, [6, 0, 5, 0, 5]⟩,
      ⟨12, [3, 0, 6, 0, 3]⟩,
      ⟨9, [6, 0, 3, 3, 3]⟩,
      ⟨18, [0, -3, -6, -6, 0]⟩,
      ⟨18, [0, -6, -6, -3, 0]⟩,
      ⟨7, [6, 0, 5, 0, 5]⟩,
      ⟨12, [3, 0, 0, 0, 3]⟩,
      ⟨9, [6, 0, 3, 3, 3]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨18, [0, 0, -6, -6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨3, [3, 0, 3]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨3, [3, 0, 3]⟩,
      ⟨4, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨9, [2, 0, 0, 1]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨11, [1, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_47_checked : checkBoard 5 true cert_q5_47 78 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q5_48 : BoardCertificate :=
  ⟨3, {(0, 0), (0, 4), (3, 1), (4, 4)}, {(1, 1), (1, 3), (4, 0)},
    [
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨11, [1, 0, 1, 0, 6]⟩,
      ⟨10, [5, 2, 2, 2, 3]⟩,
      ⟨12, [-3, 0, -3, 0, 3]⟩,
      ⟨15, [0, 0, -3, -6, 0]⟩,
      ⟨15, [0, -6, -3, 0, 0]⟩,
      ⟨12, [3, 0, -3, 0, -3]⟩,
      ⟨10, [5, 2, 2, 2, 3]⟩,
      ⟨11, [6, 0, 1, 3, 1]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨18, [0, 0, -4, -6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨8, [2, 1, 1, 2]⟩,
      ⟨6, [-3, 0, -3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨9, [3, 0, 0, 0]⟩,
      ⟨3, [3, 3, 3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [3, 0, 0, 0]⟩,
      ⟨5, [1, 0, 1]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_48_checked : checkBoard 5 true cert_q5_48 78 := by decide +kernel

noncomputable def cert_q5_49 : BoardCertificate :=
  ⟨3, {(0, 0), (4, 0), (4, 4)}, {(0, 4), (1, 1), (1, 3), (3, 1)},
    [
      ⟨18, [0, -6, -6, -3, 0]⟩,
      ⟨7, [6, 0, 5, 0, 5]⟩,
      ⟨11, [4, 1, 1, 1, 3]⟩,
      ⟨9, [6, 0, 3, 3, 3]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨7, [6, 0, 5, 0, 5]⟩,
      ⟨11, [3, 1, 1, 1, 4]⟩,
      ⟨9, [6, 0, 3, 3, 3]⟩,
      ⟨18, [0, -3, -6, -6, 0]⟩,
      ⟨18, [0, 0, -2, -6, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨4, [2, 0, 2]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨3, [3, 0, 3]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨10, [1, -1, -1, 1]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_49_checked : checkBoard 5 true cert_q5_49 78 := by decide +kernel

noncomputable def cert_q5_50 : BoardCertificate :=
  ⟨5, {(0, 0), (3, 1), (4, 0), (4, 4)}, {(0, 4), (1, 1), (1, 3)},
    [
      ⟨30, [0, -10, -10, -5, 0]⟩,
      ⟨18, [2, 0, 2, 0, 10]⟩,
      ⟨17, [9, 4, 3, 3, 4]⟩,
      ⟨20, [-5, 0, -5, 0, 5]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨30, [0, -10, -10, -5, 0]⟩,
      ⟨20, [5, 0, -5, 0, 0]⟩,
      ⟨17, [4, 3, 3, 4, 9]⟩,
      ⟨18, [10, 0, 2, 2, 2]⟩,
      ⟨30, [0, -5, -10, -10, 0]⟩,
      ⟨30, [0, 0, -6, -8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [3, 1, 1, 3]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨10, [-5, -5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 5]⟩,
      ⟨4, [6, 6, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 5]⟩,
      ⟨4, [6, 0, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_50_checked : checkBoard 5 true cert_q5_50 78 := by decide +kernel

noncomputable def cert_q5_51 : BoardCertificate :=
  ⟨2, {(0, 4), (3, 1), (4, 0), (4, 4)}, {(0, 0), (1, 1), (1, 3)},
    [
      ⟨10, [0, 0, -2, -4, 0]⟩,
      ⟨5, [3, 0, 3, 0, 4]⟩,
      ⟨6, [4, 2, 2, 2, 2]⟩,
      ⟨8, [-2, 0, -2, 0, 2]⟩,
      ⟨12, [0, -2, -4, -4, 0]⟩,
      ⟨12, [0, -2, -4, -2, 0]⟩,
      ⟨8, [2, 0, -2, 0, -2]⟩,
      ⟨8, [0, 0, 0, 2, 4]⟩,
      ⟨8, [4, 0, 0, 0, 0]⟩,
      ⟨12, [0, -4, -4, -4, 0]⟩,
      ⟨8, [0, 0, 0, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨4, [-2, 0, -2]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨9, [-1, -3, -2, 0]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, 0, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨2, [2, 2, 2]⟩,
      ⟨0, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 2]⟩,
      ⟨2, [2, 0, 2]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_51_checked : checkBoard 5 true cert_q5_51 78 := by decide +kernel

noncomputable def cert_q5_52 : BoardCertificate :=
  ⟨5, {(0, 0), (0, 4), (3, 1), (4, 0), (4, 4)}, {(1, 1), (1, 3)},
    [
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨18, [2, 0, 2, 0, 10]⟩,
      ⟨17, [9, 4, 3, 3, 4]⟩,
      ⟨20, [0, 0, -5, 0, 5]⟩,
      ⟨30, [0, -5, -10, -10, 0]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨20, [5, 0, -5, 0, -5]⟩,
      ⟨17, [4, 3, 3, 4, 9]⟩,
      ⟨18, [10, 0, 2, 4, 2]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨30, [0, 0, -6, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [3, 1, 1, 3]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 5]⟩,
      ⟨4, [6, 6, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 5]⟩,
      ⟨4, [6, 0, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_52_checked : checkBoard 5 true cert_q5_52 78 := by decide +kernel

noncomputable def cert_q5_53 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 4), (4, 0)}, {(1, 1), (1, 3), (3, 1), (3, 3), (4, 4)},
    [
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨4, [1, 0, 0, 0, 1]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨6, [0, -2, -2, -1, 0]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨4, [1, 0, 0, 0, 1]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨6, [0, -2, -2, -1, 0]⟩,
      ⟨4, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨1, [1, 0, 1]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨1, [1, 0, 1]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_53_checked : checkBoard 5 true cert_q5_53 78 := by decide +kernel

noncomputable def cert_q5_54 : BoardCertificate :=
  ⟨3, {(0, 0), (0, 4), (3, 3), (4, 0)}, {(1, 1), (1, 3), (3, 1), (4, 4)},
    [
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨11, [6, 0, 1, 0, 1]⟩,
      ⟨9, [6, 3, 3, 3, 3]⟩,
      ⟨12, [3, 0, -3, 0, -3]⟩,
      ⟨15, [0, -6, -3, 0, 0]⟩,
      ⟨18, [0, -6, -6, -6, 0]⟩,
      ⟨11, [6, 0, 1, 0, 1]⟩,
      ⟨9, [3, 3, 3, 3, 6]⟩,
      ⟨12, [3, 0, -3, 0, -3]⟩,
      ⟨15, [0, -6, -3, 0, 0]⟩,
      ⟨15, [0, 0, -6, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨10, [0, -1, -1, 2]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨10, [0, -1, -1, 2]⟩,
      ⟨3, [3, 0, 3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨18, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨8, [2, 1, 1, 2]⟩,
      ⟨6, [-3, 0, -3]⟩,
      ⟨2, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, -3, -3, 0]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨3, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_54_checked : checkBoard 5 true cert_q5_54 78 := by decide +kernel

noncomputable def cert_q5_55 : BoardCertificate :=
  ⟨1, {(0, 4), (4, 0), (4, 4)}, {(0, 0), (1, 1), (1, 3), (3, 1), (3, 3)},
    [
      ⟨6, [0, -1, -2, -2, 0]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨4, [1, 0, 0, 0, 1]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨6, [0, -1, -2, -2, 0]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨4, [1, 0, 0, 0, 1]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨4, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨1, [1, 0, 1]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨1, [1, 0, 1]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_55_checked : checkBoard 5 true cert_q5_55 78 := by decide +kernel

noncomputable def cert_q5_56 : BoardCertificate :=
  ⟨5, {(0, 4), (3, 3), (4, 0), (4, 4)}, {(0, 0), (1, 1), (1, 3), (3, 1)},
    [
      ⟨30, [0, -5, -10, -10, 0]⟩,
      ⟨18, [10, 0, 2, 0, 2]⟩,
      ⟨17, [4, 3, 3, 4, 9]⟩,
      ⟨20, [5, 0, -5, 0, -5]⟩,
      ⟨30, [0, -10, -10, -5, 0]⟩,
      ⟨30, [0, -5, -10, -10, 0]⟩,
      ⟨18, [10, 0, 2, 0, 2]⟩,
      ⟨17, [4, 3, 3, 4, 9]⟩,
      ⟨20, [5, 0, -5, 0, -5]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨15, [0, 0, -5, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 5]⟩,
      ⟨4, [6, 0, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 10]⟩,
      ⟨4, [6, 0, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [0, 0, -1, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [3, 1, 1, 3]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨10, [-5, -5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_56_checked : checkBoard 5 true cert_q5_56 78 := by decide +kernel

noncomputable def cert_q5_57 : BoardCertificate :=
  ⟨5, {(0, 0), (0, 4), (3, 3), (4, 0), (4, 4)}, {(1, 1), (1, 3), (3, 1)},
    [
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨18, [10, 0, 2, 0, 2]⟩,
      ⟨17, [4, 3, 3, 4, 9]⟩,
      ⟨20, [5, 0, -5, 0, -5]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨30, [0, -10, -10, -10, 0]⟩,
      ⟨18, [10, 0, 2, 0, 2]⟩,
      ⟨17, [4, 3, 3, 4, 9]⟩,
      ⟨20, [5, 0, -5, 0, 0]⟩,
      ⟨30, [0, -10, -10, -5, 0]⟩,
      ⟨20, [0, 0, -6, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 5]⟩,
      ⟨4, [6, 0, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨15, [0, 0, 0, 5]⟩,
      ⟨4, [6, 0, 6]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨30, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [3, 1, 1, 3]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨0, [5, 5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_57_checked : checkBoard 5 true cert_q5_57 78 := by decide +kernel

noncomputable def cert_q5_58 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 4), (2, 2), (4, 0), (4, 4)}, {(1, 1), (1, 3), (3, 1), (3, 3)},
    [
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨4, [0, -1, 0, -1, 0]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨4, [0, -1, 0, -1, 0]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨4, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨3, [0, 0, 0, 1]⟩,
      ⟨0, [2, 0, 2]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [0, 0, 0, 1]⟩,
      ⟨0, [2, 0, 2]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_58_checked : checkBoard 5 true cert_q5_58 78 := by decide +kernel

noncomputable def cert_q5_59 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 4), (1, 2), (4, 0), (4, 4)}, {(1, 1), (1, 3), (2, 2), (3, 1), (3, 3)},
    [
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨4, [0, 0, 0, 0, 0]⟩,
      ⟨6, [0, -1, 0, -1, 0]⟩,
      ⟨3, [2, 0, 1, 0, 1]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨4, [-1, 0, 0, 0, 1]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [1, 0, -1, -1]⟩,
      ⟨1, [1, 0, 1]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [-1, 0, -1, 0]⟩,
      ⟨0, [2, 0, 2]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨3, [1, 0, 0, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [-1, 0, -1, 0]⟩,
      ⟨1, [1, 0, 1]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_59_checked : checkBoard 5 true cert_q5_59 78 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q5_60 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 4), (4, 0), (4, 4)}, {(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (3, 3)},
    [
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨1, [3, 0, 0, 0, 3]⟩,
      ⟨2, [2, 0, 0, 2, 2]⟩,
      ⟨4, [0, 0, 0, 0, 2]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨1, [3, 0, 0, 0, 3]⟩,
      ⟨2, [2, 0, 0, 2, 2]⟩,
      ⟨4, [0, 0, 0, 0, 2]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [0, 0, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨0, [3, 0, 0, 3]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_60_checked : checkBoard 5 true cert_q5_60 78 := by decide +kernel

noncomputable def cert_q5_61 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 4), (2, 1), (4, 0), (4, 4)}, {(1, 1), (1, 2), (1, 3), (2, 2), (3, 1), (3, 3)},
    [
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨2, [2, 0, 0, 0, 2]⟩,
      ⟨4, [-1, 0, 0, 0, 1]⟩,
      ⟨2, [2, 0, 2, 0, 2]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨6, [0, -2, -1, -2, 0]⟩,
      ⟨4, [0, 0, 0, 0, 0]⟩,
      ⟨5, [1, 0, 0, -1, 0]⟩,
      ⟨3, [2, 0, 1, 0, 1]⟩,
      ⟨6, [0, -2, -2, -2, 0]⟩,
      ⟨6, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨3, [-1, 0, -1, 0]⟩,
      ⟨0, [2, 0, 2]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [1, 0, -1, -1]⟩,
      ⟨1, [1, 0, 1]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨6, [0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨3, [0, 0, 0, 1]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [0, 0, 0, -1]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨0, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q5_61_checked : checkBoard 5 true cert_q5_61 78 := by decide +kernel

end Chess278212

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def queen_placement_upper_5 (S : Finset (ℤ × ℤ)) (hS : S ⊆ board 5) :
    moves queenDirs 5 S < 78 := by
  by_cases h0 : ((0 : ℤ), (0 : ℤ)) ∈ S
  ·
    by_cases h1 : ((0 : ℤ), (4 : ℤ)) ∈ S
    ·
      by_cases h2 : ((4 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((4 : ℤ), (4 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_16 78 cert_q5_16_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_empty_left S)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_37 78 cert_q5_37_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_empty_left S⟩)
            ·
              by_cases h6 : ((3 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_52 78 cert_q5_52_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h6, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_empty_left S⟩⟩)
              ·
                by_cases h7 : ((3 : ℤ), (3 : ℤ)) ∈ S
                ·
                  exact certified_placement_lt 5 true (by decide) cert_q5_57 78 cert_q5_57_checked S hS
                    (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h7, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_empty_left S⟩⟩⟩)
                ·
                  by_cases h8 : ((2 : ℤ), (2 : ℤ)) ∈ S
                  ·
                    exact certified_placement_lt 5 true (by decide) cert_q5_58 78 cert_q5_58_checked S hS
                      (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h8, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_empty_left S⟩⟩⟩⟩)
                  ·
                    by_cases h9 : ((1 : ℤ), (2 : ℤ)) ∈ S
                    ·
                      exact certified_placement_lt 5 true (by decide) cert_q5_59 78 cert_q5_59_checked S hS
                        (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h9, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h8, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
                    ·
                      by_cases h10 : ((2 : ℤ), (1 : ℤ)) ∈ S
                      ·
                        exact certified_placement_lt 5 true (by decide) cert_q5_61 78 cert_q5_61_checked S hS
                          (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h10, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h9, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h8, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩⟩)
                      ·
                        exact certified_placement_lt 5 true (by decide) cert_q5_60 78 cert_q5_60_checked S hS
                          (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h9, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h10, Finset.disjoint_insert_left.mpr ⟨h8, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_08 78 cert_q5_08_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_25 78 cert_q5_25_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
            ·
              by_cases h6 : ((3 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_46 78 cert_q5_46_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h6, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
              ·
                by_cases h7 : ((3 : ℤ), (3 : ℤ)) ∈ S
                ·
                  exact certified_placement_lt 5 true (by decide) cert_q5_54 78 cert_q5_54_checked S hS
                    (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h7, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
                ·
                  exact certified_placement_lt 5 true (by decide) cert_q5_53 78 cert_q5_53_checked S hS
                    (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
      ·
        by_cases h3 : ((4 : ℤ), (4 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_12 78 cert_q5_12_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_32 78 cert_q5_32_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
            ·
              by_cases h6 : ((3 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_48 78 cert_q5_48_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h6, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_47 78 cert_q5_47_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_03 78 cert_q5_03_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_20 78 cert_q5_20_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
            ·
              by_cases h6 : ((3 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_45 78 cert_q5_45_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h6, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_44 78 cert_q5_44_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
    ·
      by_cases h2 : ((4 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((4 : ℤ), (4 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_14 78 cert_q5_14_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_empty_left S⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_35 78 cert_q5_35_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_empty_left S⟩⟩)
            ·
              by_cases h6 : ((3 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_50 78 cert_q5_50_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h6, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_empty_left S⟩⟩⟩)
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_49 78 cert_q5_49_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_empty_left S⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_05 78 cert_q5_05_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_24 78 cert_q5_24_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_23 78 cert_q5_23_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
      ·
        by_cases h3 : ((4 : ℤ), (4 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_10 78 cert_q5_10_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_29 78 cert_q5_29_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_28 78 cert_q5_28_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_01 78 cert_q5_01_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h4, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_18 78 cert_q5_18_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h5, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
            ·
              by_cases h6 : ((3 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_41 78 cert_q5_41_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h6, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_40 78 cert_q5_40_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩⟩)
  ·
    by_cases h1 : ((0 : ℤ), (4 : ℤ)) ∈ S
    ·
      by_cases h2 : ((4 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((4 : ℤ), (4 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_15 78 cert_q5_15_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_empty_left S⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_36 78 cert_q5_36_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_empty_left S⟩⟩)
            ·
              by_cases h6 : ((3 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_51 78 cert_q5_51_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h6, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_empty_left S⟩⟩⟩)
              ·
                by_cases h7 : ((3 : ℤ), (3 : ℤ)) ∈ S
                ·
                  exact certified_placement_lt 5 true (by decide) cert_q5_56 78 cert_q5_56_checked S hS
                    (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h7, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_empty_left S⟩⟩⟩⟩)
                ·
                  exact certified_placement_lt 5 true (by decide) cert_q5_55 78 cert_q5_55_checked S hS
                    (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_07 78 cert_q5_07_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_06 78 cert_q5_06_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
      ·
        by_cases h3 : ((4 : ℤ), (4 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_11 78 cert_q5_11_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_31 78 cert_q5_31_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_30 78 cert_q5_30_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_02 78 cert_q5_02_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_19 78 cert_q5_19_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
            ·
              by_cases h6 : ((3 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_43 78 cert_q5_43_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h6, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_42 78 cert_q5_42_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h1, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩⟩)
    ·
      by_cases h2 : ((4 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((4 : ℤ), (4 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_13 78 cert_q5_13_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_empty_left S⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_34 78 cert_q5_34_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_empty_left S⟩⟩⟩)
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_33 78 cert_q5_33_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_empty_left S⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_04 78 cert_q5_04_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_22 78 cert_q5_22_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_21 78 cert_q5_21_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
      ·
        by_cases h3 : ((4 : ℤ), (4 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_09 78 cert_q5_09_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_27 78 cert_q5_27_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩)
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_26 78 cert_q5_26_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 5 true (by decide) cert_q5_00 78 cert_q5_00_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h4, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (3 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 5 true (by decide) cert_q5_17 78 cert_q5_17_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h5, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
            ·
              by_cases h6 : ((3 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_39 78 cert_q5_39_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h6, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩⟩)
              ·
                exact certified_placement_lt 5 true (by decide) cert_q5_38 78 cert_q5_38_checked S hS
                  (Finset.empty_subset S) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩⟩⟩)

noncomputable def finite_queen_upper_5 : q 5 < 78 := by
  exact max_lt_of_placement 5 queenDirs 78 (by decide) queen_placement_upper_5

end Chess278212

namespace Chess278212

noncomputable def cert_q6_00 : BoardCertificate :=
  ⟨3, ∅, {(0, 0), (0, 5), (5, 0), (5, 5)},
    [
      ⟨24, [0, -3, -6, -6, -3, 0]⟩,
      ⟨22, [1, -2, -5, -5, -2, 1]⟩,
      ⟨18, [3, 0, -3, -3, 0, 3]⟩,
      ⟨18, [3, 0, -3, -3, 0, 3]⟩,
      ⟨22, [1, -2, -5, -5, -2, 1]⟩,
      ⟨24, [0, -3, -6, -6, -3, 0]⟩,
      ⟨24, [0, -3, -6, -6, -3, 0]⟩,
      ⟨22, [1, -2, -5, -5, -2, 1]⟩,
      ⟨18, [3, 0, -3, -3, 0, 3]⟩,
      ⟨18, [3, 0, -3, -3, 0, 3]⟩,
      ⟨22, [1, -2, -5, -5, -2, 1]⟩,
      ⟨24, [0, -3, -6, -6, -3, 0]⟩,
      ⟨11, [0, 4, 4, 4, 4, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨10, [3, 2, 2, 2, 5]⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨4, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨10, [3, 2, 2, 2, 5]⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨11, [0, 4, 4, 4, 4, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨10, [5, 2, 2, 2, 3]⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨10, [5, 2, 2, 2, 3]⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨4, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_00_checked : checkBoard 6 true cert_q6_00 130 := by decide +kernel

noncomputable def cert_q6_01 : BoardCertificate :=
  ⟨13, {(0, 0)}, {(0, 5), (5, 0), (5, 5)},
    [
      ⟨104, [0, -26, -26, -26, -13, 0]⟩,
      ⟨84, [13, 0, -13, -19, -6, 7]⟩,
      ⟨78, [13, 0, -6, -13, 0, 13]⟩,
      ⟨76, [13, 0, -11, -11, 2, 15]⟩,
      ⟨98, [4, -9, -22, -24, -11, 2]⟩,
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨95, [0, -26, -26, -17, -4, 0]⟩,
      ⟨84, [13, 13, -13, -19, -6, 7]⟩,
      ⟨78, [13, 0, 0, -13, 0, 13]⟩,
      ⟨76, [13, 0, -11, -11, 2, 15]⟩,
      ⟨98, [4, -9, -22, -24, -11, 2]⟩,
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨65, [0, -13, 0, 13, 26, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨43, [22, 9, 9, 9, 13]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨43, [22, 9, 9, 9, 13]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨50, [0, 15, 15, 15, 15, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨43, [16, 9, 9, 9, 19]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨30, [-2, -4, -2]⟩,
      ⟨15, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨46, [19, 6, 6, 6, 13]⟩,
      ⟨35, [13, 4, 4, 4]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨22, [-9, -9]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_01_checked : checkBoard 6 true cert_q6_01 130 := by decide +kernel

noncomputable def cert_q6_02 : BoardCertificate :=
  ⟨13, {(0, 5)}, {(0, 0), (5, 0), (5, 5)},
    [
      ⟨95, [0, -4, -17, -26, -26, 0]⟩,
      ⟨80, [7, -6, -15, -9, 9, 17]⟩,
      ⟨78, [13, 0, -13, 0, 0, 13]⟩,
      ⟨76, [15, 2, -11, -11, 0, 13]⟩,
      ⟨98, [2, -11, -24, -22, -9, 4]⟩,
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨98, [4, -9, -22, -24, -11, 2]⟩,
      ⟨76, [13, 0, -11, -11, 2, 15]⟩,
      ⟨78, [13, 0, -2, -13, 0, 13]⟩,
      ⟨80, [17, 4, -9, -15, -6, 7]⟩,
      ⟨100, [0, -26, -26, -22, -9, 0]⟩,
      ⟨50, [0, 15, 15, 15, 15, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨43, [19, 9, 9, 9, 16]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨30, [-2, -4, -2]⟩,
      ⟨24, [-11, -11]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨50, [13, 2, 2, 2, 15]⟩,
      ⟨39, [4, 0, 0, 9]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨17, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨65, [0, -13, 0, 13, 26, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨43, [13, 9, 9, 9, 22]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨43, [13, 9, 9, 9, 22]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_02_checked : checkBoard 6 true cert_q6_02 130 := by decide +kernel

noncomputable def cert_q6_03 : BoardCertificate :=
  ⟨13, {(0, 0), (0, 5)}, {(5, 0), (5, 5)},
    [
      ⟨104, [0, -26, -26, -26, -26, 0]⟩,
      ⟨70, [17, 4, -5, -5, 4, 17]⟩,
      ⟨74, [15, 2, -9, 0, 2, 15]⟩,
      ⟨78, [13, 0, -13, -13, 0, 13]⟩,
      ⟨100, [2, -11, -24, -24, -11, 2]⟩,
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨96, [0, -26, -26, -18, -5, 0]⟩,
      ⟨76, [18, 5, -8, -11, -3, 10]⟩,
      ⟨66, [13, 0, 9, -1, 12, 25]⟩,
      ⟨66, [13, 0, 0, -1, 12, 25]⟩,
      ⟨76, [18, 9, -8, -11, -3, 10]⟩,
      ⟨96, [0, -26, -26, -18, -5, 0]⟩,
      ⟨65, [0, -9, 0, 13, 26, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨51, [14, 1, 1, 1, 13]⟩,
      ⟨28, [11, 11, 11, 13]⟩,
      ⟨38, [0, -12, -12]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨52, [13, 0, 0, 0, 13]⟩,
      ⟨34, [13, 5, 5, 5]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨18, [-5, -5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨65, [0, -13, 0, 13, 26, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨51, [14, 1, 1, 1, 13]⟩,
      ⟨28, [11, 11, 11, 13]⟩,
      ⟨38, [0, -12, -12]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨52, [13, 0, 0, 0, 13]⟩,
      ⟨34, [13, 5, 5, 5]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨18, [-5, -5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_03_checked : checkBoard 6 true cert_q6_03 130 := by decide +kernel

noncomputable def cert_q6_04 : BoardCertificate :=
  ⟨13, {(5, 0)}, {(0, 0), (0, 5), (5, 5)},
    [
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨98, [4, -9, -22, -24, -11, 2]⟩,
      ⟨76, [13, 0, -11, -11, 2, 15]⟩,
      ⟨78, [13, 0, -13, -13, 0, 13]⟩,
      ⟨80, [17, 4, -9, -15, -6, 7]⟩,
      ⟨100, [0, -26, -26, -22, -9, 0]⟩,
      ⟨95, [0, -4, -17, -26, -26, 0]⟩,
      ⟨80, [7, -6, -15, -9, 9, 17]⟩,
      ⟨78, [13, 0, -13, 11, 0, 13]⟩,
      ⟨76, [15, 2, -11, -11, 0, 13]⟩,
      ⟨98, [2, -11, -24, -22, -9, 4]⟩,
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨50, [0, 15, 15, 15, 15, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨50, [13, 2, 2, 2, 15]⟩,
      ⟨39, [4, 0, 0, 9]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨17, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨43, [19, 9, 9, 9, 16]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨30, [-2, -4, -2]⟩,
      ⟨24, [-11, -11]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨65, [0, 26, 13, 0, -13, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨43, [22, 9, 9, 9, 13]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨43, [22, 9, 9, 9, 13]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_04_checked : checkBoard 6 true cert_q6_04 130 := by decide +kernel

noncomputable def cert_q6_05 : BoardCertificate :=
  ⟨13, {(0, 0), (5, 0)}, {(0, 5), (5, 5)},
    [
      ⟨96, [0, -26, -26, -18, -5, 0]⟩,
      ⟨76, [18, 9, -8, -11, -3, 10]⟩,
      ⟨66, [13, 0, 0, -1, 12, 25]⟩,
      ⟨66, [13, 0, 0, -1, 12, 25]⟩,
      ⟨76, [18, 5, -8, -11, -3, 10]⟩,
      ⟨96, [0, -26, -26, -18, -5, 0]⟩,
      ⟨104, [0, -26, -26, -26, -26, 0]⟩,
      ⟨70, [17, 4, -5, -5, 8, 17]⟩,
      ⟨74, [15, 2, 0, 0, 2, 15]⟩,
      ⟨78, [13, 0, -13, -13, 0, 13]⟩,
      ⟨100, [2, -11, -24, -24, -11, 2]⟩,
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨65, [0, -13, 0, 13, 26, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨52, [13, 0, 0, 0, 13]⟩,
      ⟨34, [13, 5, 5, 5]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨18, [-5, -5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨51, [14, 1, 1, 1, 13]⟩,
      ⟨28, [11, 11, 11, 13]⟩,
      ⟨38, [0, -12, -12]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨65, [0, 26, 13, 0, -13, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨51, [13, 1, 1, 1, 14]⟩,
      ⟨28, [13, 11, 11, 11]⟩,
      ⟨38, [-12, -12, 0]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨52, [13, 0, 0, 0, 13]⟩,
      ⟨34, [5, 5, 5, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨18, [-5, -5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_05_checked : checkBoard 6 true cert_q6_05 130 := by decide +kernel

noncomputable def cert_q6_06 : BoardCertificate :=
  ⟨13, {(5, 5)}, {(0, 0), (0, 5), (5, 0)},
    [
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨98, [2, -11, -24, -22, -9, 4]⟩,
      ⟨76, [15, 2, -11, -11, 0, 13]⟩,
      ⟨78, [13, 0, -13, 0, 0, 13]⟩,
      ⟨78, [7, -6, -13, -7, 7, 19]⟩,
      ⟨98, [0, -7, -20, -26, -26, 0]⟩,
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨98, [2, -11, -24, -22, -9, 4]⟩,
      ⟨76, [15, 2, -11, -11, 0, 13]⟩,
      ⟨78, [13, 0, -13, 0, 0, 13]⟩,
      ⟨78, [7, -6, -13, -7, 6, 19]⟩,
      ⟨95, [0, -4, -17, -26, -26, 0]⟩,
      ⟨65, [0, 26, 13, 0, -13, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨43, [15, 9, 9, 9, 20]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨43, [15, 9, 9, 9, 20]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨50, [0, 15, 15, 15, 15, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨52, [13, 0, 0, 0, 13]⟩,
      ⟨41, [4, -2, -2, 7]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨26, [-13, -13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨43, [19, 9, 9, 9, 16]⟩,
      ⟨26, [13, 13, 13, 13]⟩,
      ⟨30, [-2, -4, -2]⟩,
      ⟨17, [-4, -4]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_06_checked : checkBoard 6 true cert_q6_06 130 := by decide +kernel

noncomputable def cert_q6_07 : BoardCertificate :=
  ⟨13, {(0, 5), (5, 5)}, {(0, 0), (5, 0)},
    [
      ⟨100, [0, -9, -22, -26, -26, 0]⟩,
      ⟨80, [10, -3, -15, -12, 13, 14]⟩,
      ⟨66, [25, 12, -1, -1, 0, 13]⟩,
      ⟨66, [25, 12, -1, 0, 0, 13]⟩,
      ⟨76, [10, -3, -11, -8, 5, 18]⟩,
      ⟨96, [0, -5, -18, -26, -26, 0]⟩,
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨100, [2, -11, -24, -24, -11, 2]⟩,
      ⟨78, [13, 0, -13, -13, 0, 13]⟩,
      ⟨74, [15, 2, -3, 0, 2, 15]⟩,
      ⟨74, [13, 0, -9, -9, 8, 17]⟩,
      ⟨104, [0, -26, -26, -26, -26, 0]⟩,
      ⟨65, [0, 26, 13, 0, -13, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨51, [13, 1, 1, 1, 14]⟩,
      ⟨28, [13, 11, 11, 11]⟩,
      ⟨38, [-12, -12, 0]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨48, [17, 4, 4, 4, 13]⟩,
      ⟨30, [9, 9, 9, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨14, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨65, [0, -13, 0, 13, 26, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨52, [13, 0, 0, 0, 13]⟩,
      ⟨34, [13, 5, 5, 5]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨18, [-5, -5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨51, [14, 1, 1, 1, 13]⟩,
      ⟨28, [11, 11, 11, 13]⟩,
      ⟨38, [0, -12, -12]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_07_checked : checkBoard 6 true cert_q6_07 130 := by decide +kernel

noncomputable def cert_q6_08 : BoardCertificate :=
  ⟨13, {(5, 0), (5, 5)}, {(0, 0), (0, 5)},
    [
      ⟨104, [0, -13, -26, -26, -13, 0]⟩,
      ⟨100, [2, -11, -24, -24, -11, 2]⟩,
      ⟨78, [13, 0, -13, -13, 0, 13]⟩,
      ⟨74, [15, 2, -9, -4, 2, 15]⟩,
      ⟨74, [17, 4, -9, -9, 0, 13]⟩,
      ⟨104, [0, -26, -26, -26, -26, 0]⟩,
      ⟨96, [0, -5, -18, -26, -26, 0]⟩,
      ⟨76, [10, -3, -11, -8, 9, 18]⟩,
      ⟨66, [25, 12, -1, 9, 0, 13]⟩,
      ⟨66, [25, 12, -1, 0, 0, 13]⟩,
      ⟨80, [10, -3, -15, -12, 1, 14]⟩,
      ⟨100, [0, -9, -22, -26, -26, 0]⟩,
      ⟨65, [0, 26, 13, 0, -1, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨52, [13, 0, 0, 0, 13]⟩,
      ⟨34, [5, 5, 5, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨18, [-5, -5]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨51, [13, 1, 1, 1, 14]⟩,
      ⟨28, [13, 11, 11, 11]⟩,
      ⟨38, [-12, -12, 0]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨65, [0, 26, 13, 0, -13, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨48, [17, 4, 4, 4, 13]⟩,
      ⟨30, [9, 9, 9, 13]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨14, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨51, [13, 1, 1, 1, 14]⟩,
      ⟨28, [13, 11, 11, 11]⟩,
      ⟨38, [-12, -12, 0]⟩,
      ⟨23, [-10, -10]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_08_checked : checkBoard 6 true cert_q6_08 130 := by decide +kernel

noncomputable def cert_q6_09 : BoardCertificate :=
  ⟨56, {(0, 5), (5, 0)}, {(0, 0), (1, 1), (5, 5)},
    [
      ⟨448, [0, -56, -112, -112, -112, 0]⟩,
      ⟨302, [54, 0, -22, -20, 56, 92]⟩,
      ⟨283, [109, 53, -3, 0, 0, 56]⟩,
      ⟨315, [112, 56, 0, -35, -35, 21]⟩,
      ⟨336, [112, 56, 0, -56, -56, 0]⟩,
      ⟨419, [0, -112, -112, -83, -27, 0]⟩,
      ⟨448, [0, -56, -112, -112, -112, 0]⟩,
      ⟨322, [42, 0, -42, -28, 56, 84]⟩,
      ⟨309, [83, 27, -29, -29, 0, 56]⟩,
      ⟨325, [96, 40, -16, -45, -29, 27]⟩,
      ⟨336, [112, 56, 0, -56, -56, 0]⟩,
      ⟨413, [0, -112, -112, -77, -21, 0]⟩,
      ⟨168, [0, 0, 112, 112, 112, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨195, [58, 29, 29, 29, 83]⟩,
      ⟨165, [3, 3, 3, 56]⟩,
      ⟨112, [0, 0, 0]⟩,
      ⟨81, [-25, -25]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨189, [70, 35, 128, 35, 77]⟩,
      ⟨139, [29, 29, 29, 56]⟩,
      ⟨112, [0, 0, 0]⟩,
      ⟨63, [-7, -7]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨448, [0, -112, -112, 0, -112, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨256, [27, -29, -32, -3, 53]⟩,
      ⟨112, [56, 56, 56, 56]⟩,
      ⟨112, [0, 0, 0]⟩,
      ⟨112, [-56, -56]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨304, [7, -49, -80, -31, 25]⟩,
      ⟨208, [16, -40, -40, 0]⟩,
      ⟨112, [0, 0, 0]⟩,
      ⟨112, [-56, -56]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_09_checked : checkBoard 6 true cert_q6_09 130 := by decide +kernel

noncomputable def cert_q6_10 : BoardCertificate :=
  ⟨18, {(0, 5), (1, 1), (5, 0)}, {(0, 0), (5, 5)},
    [
      ⟨132, [0, -6, -24, -36, -36, 0]⟩,
      ⟨90, [-18, 0, -18, 0, 18, 36]⟩,
      ⟨72, [36, 18, 18, 25, 18, 36]⟩,
      ⟨79, [35, 17, 11, 11, 12, 30]⟩,
      ⟨99, [36, 18, 0, -9, -9, 9]⟩,
      ⟨135, [0, -36, -36, -27, -9, 0]⟩,
      ⟨138, [0, -12, -30, -36, -36, 0]⟩,
      ⟨93, [-18, 0, -21, -3, 18, 33]⟩,
      ⟨79, [36, 18, 11, 11, 11, 29]⟩,
      ⟨90, [30, 12, 0, 0, 6, 24]⟩,
      ⟨102, [33, 15, -3, -12, -9, 9]⟩,
      ⟨138, [0, -36, -36, -30, -12, 0]⟩,
      ⟨90, [0, 0, -18, 0, 18, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨58, [32, 14, 14, 14, 18]⟩,
      ⟨57, [12, -3, -3, 3]⟩,
      ⟨36, [0, 0, 0]⟩,
      ⟨25, [-7, -7]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨61, [26, 11, 11, 11, 21]⟩,
      ⟨66, [6, -12, -12, 0]⟩,
      ⟨36, [0, 0, 0]⟩,
      ⟨33, [-15, -15]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨144, [0, -33, -36, -36, -36, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨83, [15, -3, -11, -8, 10]⟩,
      ⟨65, [0, -11, -11, 7]⟩,
      ⟨36, [0, 0, 0]⟩,
      ⟨36, [-18, -18]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨83, [18, 0, -11, -11, 7]⟩,
      ⟨65, [6, -11, -11, 1]⟩,
      ⟨36, [-18, 0, -18]⟩,
      ⟨20, [-2, -2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_10_checked : checkBoard 6 true cert_q6_10 130 := by decide +kernel

noncomputable def cert_q6_11 : BoardCertificate :=
  ⟨12, {(0, 0), (0, 5), (1, 1), (5, 0)}, {(5, 5)},
    [
      ⟨96, [0, -24, -24, -24, -24, 0]⟩,
      ⟨69, [-12, 0, -21, -9, 3, 15]⟩,
      ⟨48, [24, 12, 12, 12, 12, 24]⟩,
      ⟨55, [18, 6, 5, 5, 11, 23]⟩,
      ⟨67, [20, 8, -4, -7, -3, 9]⟩,
      ⟨87, [0, -24, -24, -15, -3, 0]⟩,
      ⟨96, [0, -24, -24, -24, -24, 0]⟩,
      ⟨66, [-12, 0, -18, -6, 12, 18]⟩,
      ⟨58, [24, 12, 2, 2, 2, 14]⟩,
      ⟨63, [20, 8, -3, -3, 1, 13]⟩,
      ⟨80, [13, 1, -11, -20, -9, 3]⟩,
      ⟨96, [0, -24, -24, -24, -12, 0]⟩,
      ⟨48, [0, 0, -12, 0, 12, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨36, [24, 12, 12, 12, 12]⟩,
      ⟨34, [12, 2, 2, 2]⟩,
      ⟨20, [4, 4, 4]⟩,
      ⟨18, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨33, [24, 15, 15, 15, 15]⟩,
      ⟨35, [12, 1, 1, 1]⟩,
      ⟨24, [0, 0, 0]⟩,
      ⟨13, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨96, [0, -4, -24, -19, -24, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨50, [10, -2, -2, 0, 12]⟩,
      ⟨42, [0, -6, -6, 6]⟩,
      ⟨24, [0, 0, 0]⟩,
      ⟨24, [-12, -12]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨50, [12, 0, -2, -2, 10]⟩,
      ⟨42, [4, -6, -6, 2]⟩,
      ⟨24, [-12, 0, -12]⟩,
      ⟨0, [12, 12]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_11_checked : checkBoard 6 true cert_q6_11 130 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q6_12 : BoardCertificate :=
  ⟨3, {(0, 0), (1, 1), (5, 5)}, {(0, 5), (5, 0)},
    [
      ⟨21, [0, -6, -6, -3, 0, 0]⟩,
      ⟨18, [-3, 0, -6, -3, 0, 3]⟩,
      ⟨14, [6, 3, 1, 1, 1, 4]⟩,
      ⟨18, [3, 0, -3, 0, 0, 3]⟩,
      ⟨19, [1, -2, -4, -2, 1, 4]⟩,
      ⟨24, [0, -3, -6, -6, -6, 0]⟩,
      ⟨23, [0, -6, -6, -5, -2, 0]⟩,
      ⟨19, [-3, 0, -6, -4, -1, 2]⟩,
      ⟨15, [6, 3, 4, 0, 0, 3]⟩,
      ⟨19, [2, -1, -4, 0, 0, 3]⟩,
      ⟨20, [0, -3, -5, -2, 1, 4]⟩,
      ⟨24, [0, -3, -6, -6, -6, 0]⟩,
      ⟨18, [0, 0, -6, -1, -2, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [6, 3, 0, 0, 0]⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [6, 3, 0, 0, 0]⟩,
      ⟨6, [3, 3, 3, 3]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨6, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨12, [0, 3, 3, 3, 3, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨11, [3, 1, 1, 1, 4]⟩,
      ⟨7, [2, 2, 2, 3]⟩,
      ⟨6, [0, 0, 0]⟩,
      ⟨1, [2, 2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨11, [3, 1, 1, 1, 4]⟩,
      ⟨9, [1, 0, 0, 2]⟩,
      ⟨6, [-3, 0, -3]⟩,
      ⟨0, [3, 3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_12_checked : checkBoard 6 true cert_q6_12 130 := by decide +kernel

noncomputable def cert_q6_13 : BoardCertificate :=
  ⟨4, {(0, 0), (0, 5), (1, 1), (5, 5)}, {(5, 0)},
    [
      ⟨32, [0, -8, -8, -8, -8, 0]⟩,
      ⟨27, [-4, 0, -8, -7, 7, 1]⟩,
      ⟨18, [8, 4, 2, 2, 2, 6]⟩,
      ⟨23, [3, -1, -3, 0, 2, 6]⟩,
      ⟨25, [0, -4, -5, -1, 5, 7]⟩,
      ⟨28, [0, 0, -4, -8, -8, 0]⟩,
      ⟨29, [0, -8, -8, -5, -1, 0]⟩,
      ⟨28, [-4, 0, -8, -8, -4, 0]⟩,
      ⟨23, [8, 4, 0, -3, -3, 1]⟩,
      ⟨24, [6, 2, -2, 4, -2, 2]⟩,
      ⟨26, [1, -3, -6, -3, 1, 5]⟩,
      ⟨32, [0, -8, -8, -8, -8, 0]⟩,
      ⟨24, [0, 0, -7, -8, -8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [8, 4, 2, 2, 2]⟩,
      ⟨8, [4, 4, 4, 4]⟩,
      ⟨8, [0, 0, 0]⟩,
      ⟨8, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨16, [8, 4, 0, 0, 0]⟩,
      ⟨12, [4, 0, 0, 0]⟩,
      ⟨8, [0, 0, 0]⟩,
      ⟨5, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [0, -4, 0, 4, 8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨12, [8, 4, 4, 4, 4]⟩,
      ⟨11, [2, 1, 1, 3]⟩,
      ⟨6, [2, 2, 2]⟩,
      ⟨3, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨11, [8, 5, 5, 5, 5]⟩,
      ⟨12, [2, 0, 0, 2]⟩,
      ⟨8, [-4, 0, -4]⟩,
      ⟨0, [4, 4]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_13_checked : checkBoard 6 true cert_q6_13 130 := by decide +kernel

noncomputable def cert_q6_14 : BoardCertificate :=
  ⟨20, {(0, 0), (1, 1), (5, 0), (5, 5)}, {(0, 5)},
    [
      ⟨160, [0, -40, -40, -40, -20, 0]⟩,
      ⟨140, [-20, 0, -40, -40, -20, 0]⟩,
      ⟨112, [40, 20, 0, -12, -10, 8]⟩,
      ⟨118, [40, 20, 0, 0, -18, 2]⟩,
      ⟨114, [20, 20, -14, -14, 6, 26]⟩,
      ⟨160, [0, -40, -40, -40, -40, 0]⟩,
      ⟨160, [0, -40, -40, -40, -40, 0]⟩,
      ⟨137, [-20, 0, -40, -37, 0, 3]⟩,
      ⟨100, [40, 20, 0, 0, 0, 20]⟩,
      ⟨118, [20, 0, -18, 0, 2, 22]⟩,
      ⟨124, [0, -20, -24, -4, 16, 36]⟩,
      ⟨140, [0, 0, -20, -40, -40, 0]⟩,
      ⟨120, [0, 0, -40, -14, -40, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨80, [40, 20, 0, 0, 0]⟩,
      ⟨60, [20, 0, 0, 0]⟩,
      ⟨40, [0, 0, 0]⟩,
      ⟨17, [3, 3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨70, [40, 20, 10, 10, 10]⟩,
      ⟨40, [20, 20, 20, 20]⟩,
      ⟨40, [0, 0, 0]⟩,
      ⟨40, [-20, -20]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨100, [0, 40, 20, 0, -20, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨66, [20, 14, 14, 14, 34]⟩,
      ⟨48, [12, 12, 12, 20]⟩,
      ⟨22, [18, 18, 18]⟩,
      ⟨16, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨63, [40, 20, 40, 17, 17]⟩,
      ⟨60, [20, 0, 0, 0]⟩,
      ⟨40, [-20, 0, -20]⟩,
      ⟨0, [20, 20]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_14_checked : checkBoard 6 true cert_q6_14 130 := by decide +kernel

noncomputable def cert_q6_15 : BoardCertificate :=
  ⟨24, {(0, 5), (5, 0), (5, 5)}, {(0, 0), (1, 1)},
    [
      ⟨192, [0, -24, -48, -48, -48, 0]⟩,
      ⟨120, [24, 0, 0, 0, 27, 48]⟩,
      ⟨137, [7, -17, -17, 29, 24, 48]⟩,
      ⟨120, [24, 0, 43, 0, 24, 48]⟩,
      ⟨123, [41, 17, -3, -3, 23, 28]⟩,
      ⟨192, [0, -48, -48, -48, -48, 0]⟩,
      ⟨192, [0, -24, -48, -48, -48, 0]⟩,
      ⟨113, [24, 0, 7, 7, 31, 55]⟩,
      ⟨127, [17, -7, -7, 0, 24, 48]⟩,
      ⟨103, [43, 19, 17, 17, 22, 46]⟩,
      ⟨122, [45, 21, -2, -2, 1, 25]⟩,
      ⟨192, [0, -48, -48, -48, -48, 0]⟩,
      ⟨120, [0, 0, 24, 0, -24, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨91, [24, 5, 5, 5, 29]⟩,
      ⟨79, [15, -7, -7, 2]⟩,
      ⟨48, [0, 0, 0]⟩,
      ⟨41, [-17, -17]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨94, [24, 2, 2, 2, 26]⟩,
      ⟨91, [5, -19, -19, 0]⟩,
      ⟨48, [0, 0, 0]⟩,
      ⟨45, [-21, -21]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨192, [0, -48, -48, -48, -48, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨113, [21, -3, -17, -14, 10]⟩,
      ⟨96, [0, -24, -24, 0]⟩,
      ⟨48, [0, 0, 0]⟩,
      ⟨30, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨96, [24, 0, 0, 0, 24]⟩,
      ⟨67, [5, 5, 5, 24]⟩,
      ⟨22, [26, 0, 26]⟩,
      ⟨48, [-24, -24]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_15_checked : checkBoard 6 true cert_q6_15 130 := by decide +kernel

noncomputable def cert_q6_16 : BoardCertificate :=
  ⟨5, {(0, 5), (1, 1), (5, 0), (5, 5)}, {(0, 0)},
    [
      ⟨37, [0, -2, -7, -10, -10, 0]⟩,
      ⟨25, [-5, 0, -5, 0, 6, 10]⟩,
      ⟨20, [10, 5, 5, 6, 5, 10]⟩,
      ⟨22, [8, 3, 3, 7, 5, 10]⟩,
      ⟨26, [9, 4, -1, -1, 0, 5]⟩,
      ⟨40, [0, -10, -10, -10, -10, 0]⟩,
      ⟨37, [0, -2, -7, -10, -10, 0]⟩,
      ⟨25, [-5, 0, -5, 0, 6, 10]⟩,
      ⟨20, [10, 5, 5, 6, 5, 10]⟩,
      ⟨22, [8, 3, 3, 3, 5, 10]⟩,
      ⟨26, [9, 4, -1, -1, 0, 5]⟩,
      ⟨40, [0, -10, -10, -10, -10, 0]⟩,
      ⟨35, [0, 0, -10, -10, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨19, [5, 1, 1, 1, 6]⟩,
      ⟨18, [2, -3, -3, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨9, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨19, [5, 1, 1, 1, 6]⟩,
      ⟨18, [2, -3, -3, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨9, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨40, [0, -10, -10, -10, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨22, [4, -1, 0, -1, 4]⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨6, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [5, 0, 0, 0, 5]⟩,
      ⟨16, [2, -1, -1, 2]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨3, [2, 2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_16_checked : checkBoard 6 true cert_q6_16 130 := by decide +kernel

noncomputable def cert_q6_17 : BoardCertificate :=
  ⟨6, {(0, 0), (0, 5), (1, 1), (5, 0), (5, 5)}, ∅,
    [
      ⟨48, [0, -12, -12, -12, -12, 0]⟩,
      ⟨35, [-6, 0, -11, -5, 11, 7]⟩,
      ⟨25, [12, 6, 5, 5, 5, 11]⟩,
      ⟨27, [9, 3, 3, 3, 6, 12]⟩,
      ⟨35, [6, 0, -5, -5, 11, 7]⟩,
      ⟨48, [0, -12, -12, -12, -12, 0]⟩,
      ⟨48, [0, -12, -12, -12, -12, 0]⟩,
      ⟨35, [-6, 0, -11, -5, 1, 7]⟩,
      ⟨25, [12, 6, 5, 5, 5, 11]⟩,
      ⟨27, [9, 3, 3, 3, 6, 12]⟩,
      ⟨35, [6, 0, -5, -5, 1, 7]⟩,
      ⟨48, [0, -12, -12, -12, -12, 0]⟩,
      ⟨36, [0, 0, -12, -6, -12, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [12, 6, 4, 4, 4]⟩,
      ⟨18, [6, 0, 0, 0]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨7, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [12, 6, 4, 4, 4]⟩,
      ⟨18, [6, 0, 0, 0]⟩,
      ⟨11, [1, 1, 1]⟩,
      ⟨7, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨48, [0, -12, -12, -12, -1, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨24, [6, 0, 0, 0, 6]⟩,
      ⟨23, [0, -5, -5, 1]⟩,
      ⟨12, [0, 0, 0]⟩,
      ⟨5, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨22, [7, 2, 2, 2, 7]⟩,
      ⟨19, [2, -1, -1, 3]⟩,
      ⟨12, [-6, 0, -6]⟩,
      ⟨0, [6, 6]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_17_checked : checkBoard 6 true cert_q6_17 130 := by decide +kernel

noncomputable def cert_q6_18 : BoardCertificate :=
  ⟨4, {(0, 0), (0, 5), (1, 4), (5, 0)}, {(1, 1), (5, 5)},
    [
      ⟨32, [0, -8, -8, -8, -8, 0]⟩,
      ⟨24, [4, 0, -4, -8, 0, -4]⟩,
      ⟨16, [8, 4, 4, 5, 4, 8]⟩,
      ⟨22, [6, 2, 0, -2, 0, 4]⟩,
      ⟨24, [8, 4, 0, -4, -4, 0]⟩,
      ⟨29, [0, -8, -8, -5, -1, 0]⟩,
      ⟨32, [0, -8, -8, -8, -8, 0]⟩,
      ⟨24, [2, 0, -4, -2, 2, 6]⟩,
      ⟨25, [5, 1, -3, 0, -2, 2]⟩,
      ⟨23, [8, 4, 0, -3, 0, 1]⟩,
      ⟨27, [-4, 0, -8, -7, -3, 1]⟩,
      ⟨29, [0, -8, -8, -5, -1, 0]⟩,
      ⟨21, [0, 0, -1, 3, 7, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨16, [4, 0, 0, 0, 4]⟩,
      ⟨12, [0, 0, 0, 4]⟩,
      ⟨6, [2, 2, 2]⟩,
      ⟨4, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨13, [6, 3, 3, 3, 5]⟩,
      ⟨12, [3, 0, 0, 1]⟩,
      ⟨8, [-4, 0, -4]⟩,
      ⟨0, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨24, [0, 0, -8, 0, -8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨14, [8, 4, 2, 2, 2]⟩,
      ⟨8, [4, 4, 4, 4]⟩,
      ⟨8, [0, 0, 0]⟩,
      ⟨8, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨16, [8, 4, 0, 0, 0]⟩,
      ⟨12, [4, 0, 0, 0]⟩,
      ⟨8, [0, 0, 0]⟩,
      ⟨4, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_18_checked : checkBoard 6 true cert_q6_18 130 := by decide +kernel

noncomputable def cert_q6_19 : BoardCertificate :=
  ⟨14, {(0, 0), (5, 5)}, {(0, 5), (1, 1), (1, 4), (5, 0)},
    [
      ⟨112, [0, -28, -28, -28, -14, 0]⟩,
      ⟨75, [23, 0, -5, -5, 0, 14]⟩,
      ⟨77, [14, 0, 23, -7, 7, 21]⟩,
      ⟨79, [5, -9, -9, 22, 14, 28]⟩,
      ⟨84, [0, -14, -14, 0, 21, 28]⟩,
      ⟨98, [0, 0, -14, -28, -28, 0]⟩,
      ⟨103, [0, -28, -28, -19, -5, 0]⟩,
      ⟨98, [28, 0, 0, -14, -28, -14]⟩,
      ⟨88, [24, 10, -4, -18, -14, 0]⟩,
      ⟨78, [20, 6, -8, -8, 0, 14]⟩,
      ⟨81, [10, 0, -11, -7, 7, 21]⟩,
      ⟨112, [0, -14, -28, -28, -28, 0]⟩,
      ⟨112, [0, 0, -28, -28, -28, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨71, [6, -8, -15, -7, 7]⟩,
      ⟨28, [14, 14, 14, 14]⟩,
      ⟨28, [0, 0, 0]⟩,
      ⟨28, [-14, -14]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨83, [1, -13, -27, -14, 0]⟩,
      ⟨52, [4, -10, -10, 0]⟩,
      ⟨28, [0, 0, 0]⟩,
      ⟨28, [-14, -14]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨28, [0, 0, 42, 42, 42, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨42, [14, 14, 14, 14, 28]⟩,
      ⟨35, [7, 7, 7, 14]⟩,
      ⟨28, [0, 0, 0]⟩,
      ⟨14, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨47, [18, 9, 9, 9, 19]⟩,
      ⟨34, [8, 8, 8, 14]⟩,
      ⟨28, [0, 0, 0]⟩,
      ⟨15, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_19_checked : checkBoard 6 true cert_q6_19 130 := by decide +kernel

noncomputable def cert_q6_20 : BoardCertificate :=
  ⟨8, {(0, 0), (1, 4), (5, 5)}, {(0, 5), (1, 1), (5, 0)},
    [
      ⟨64, [0, -16, -16, -16, -8, 0]⟩,
      ⟨45, [11, 0, -5, -13, 0, -8]⟩,
      ⟨33, [15, 7, 7, 7, 8, 16]⟩,
      ⟨36, [16, 8, 4, 8, 4, 12]⟩,
      ⟨42, [7, -1, -2, -1, 7, 15]⟩,
      ⟨57, [0, -1, -9, -16, -16, 0]⟩,
      ⟨64, [0, -16, -16, -16, -8, 0]⟩,
      ⟨53, [10, 0, -6, -13, -7, 1]⟩,
      ⟨43, [13, 5, 0, -3, 0, 8]⟩,
      ⟨38, [16, 8, 2, 2, 2, 10]⟩,
      ⟨42, [-8, 0, -10, -2, 6, 14]⟩,
      ⟨62, [0, -6, -14, -16, -16, 0]⟩,
      ⟨64, [0, 0, -16, -16, -16, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨33, [7, -1, -1, 0, 8]⟩,
      ⟨28, [1, -4, -4, 3]⟩,
      ⟨16, [0, 0, 0]⟩,
      ⟨16, [-8, -8]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨33, [8, 0, -1, -1, 7]⟩,
      ⟨28, [3, -4, -4, 1]⟩,
      ⟨16, [-8, 0, -8]⟩,
      ⟨8, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨40, [0, 0, -8, 0, 8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨26, [14, 6, 6, 6, 8]⟩,
      ⟨25, [6, -1, -1, 1]⟩,
      ⟨13, [3, 3, 3]⟩,
      ⟨14, [-6, -6]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨23, [16, 9, 9, 9, 9]⟩,
      ⟨24, [8, 0, 0, 0]⟩,
      ⟨16, [0, 0, 0]⟩,
      ⟨10, [-2, -2]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_20_checked : checkBoard 6 true cert_q6_20 130 := by decide +kernel

noncomputable def cert_q6_21 : BoardCertificate :=
  ⟨24, {(0, 0), (0, 5), (1, 4), (5, 5)}, {(1, 1), (5, 0)},
    [
      ⟨192, [0, -48, -48, -48, -48, 0]⟩,
      ⟨132, [36, 0, -12, -36, 0, -24]⟩,
      ⟨111, [33, 9, 9, 9, 24, 48]⟩,
      ⟨126, [26, 2, -6, -6, 16, 40]⟩,
      ⟨160, [6, -18, -40, -22, 2, 26]⟩,
      ⟨192, [0, -24, -48, -48, -48, 0]⟩,
      ⟨174, [0, -48, -48, -30, -6, 0]⟩,
      ⟨134, [40, 0, -8, -14, -6, 18]⟩,
      ⟨105, [41, 17, 15, 15, 22, 46]⟩,
      ⟨96, [48, 24, 24, 24, 24, 48]⟩,
      ⟨138, [-24, 0, -42, -18, 6, 30]⟩,
      ⟨192, [0, -48, -48, -48, -48, 0]⟩,
      ⟨192, [0, 0, -48, -48, -8, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨105, [19, -5, -9, -4, 20]⟩,
      ⟨84, [12, -12, -12, 0]⟩,
      ⟨48, [0, 0, 0]⟩,
      ⟨48, [-24, -24]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨105, [15, -9, -9, 0, 24]⟩,
      ⟨84, [4, -12, -12, 8]⟩,
      ⟨48, [-24, 0, -24]⟩,
      ⟨0, [24, 24]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨96, [0, 0, -24, 0, 24, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨66, [48, 30, 30, 30, 30]⟩,
      ⟨70, [24, 2, 2, 2]⟩,
      ⟨48, [0, 0, 0]⟩,
      ⟨26, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨72, [48, 24, 24, 24, 24]⟩,
      ⟨68, [24, 4, 4, 4]⟩,
      ⟨45, [3, 0, 3]⟩,
      ⟨31, [-7, -7]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_21_checked : checkBoard 6 true cert_q6_21 130 := by decide +kernel

noncomputable def cert_q6_22 : BoardCertificate :=
  ⟨52, {(0, 0), (5, 0), (5, 5)}, {(0, 5), (1, 1), (1, 4)},
    [
      ⟨416, [0, -104, -104, -104, -52, 0]⟩,
      ⟨251, [113, 0, 9, 9, 0, 52]⟩,
      ⟨278, [93, 41, 0, -18, -7, 45]⟩,
      ⟨234, [104, 52, 26, 104, 26, 78]⟩,
      ⟨270, [52, 0, -10, -10, 42, 94]⟩,
      ⟨416, [0, -104, -104, -104, -104, 0]⟩,
      ⟨416, [0, -104, -104, -104, -104, 0]⟩,
      ⟨271, [93, 0, -11, -11, 52, 52]⟩,
      ⟨260, [53, 1, 104, 0, 51, 103]⟩,
      ⟨294, [32, -20, -34, 0, 38, 90]⟩,
      ⟨264, [52, 0, -4, -4, 48, 100]⟩,
      ⟨416, [0, -52, -104, -104, -104, 0]⟩,
      ⟨416, [0, 0, -104, -104, -104, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨234, [32, -20, -26, -6, 46]⟩,
      ⟨197, [11, -41, -41, 0]⟩,
      ⟨104, [0, 0, 0]⟩,
      ⟨52, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨208, [52, 0, 0, 0, 52]⟩,
      ⟨145, [51, 11, 11, 12]⟩,
      ⟨74, [30, 0, 30]⟩,
      ⟨104, [-52, -52]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨260, [0, 0, 52, 0, -52, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨208, [52, 0, 0, 0, 52]⟩,
      ⟨178, [29, -22, -22, 1]⟩,
      ⟨90, [14, 14, 14]⟩,
      ⟨94, [-42, -42]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨208, [52, 0, 0, 0, 52]⟩,
      ⟨166, [42, -10, -10, 0]⟩,
      ⟨104, [0, 0, 0]⟩,
      ⟨93, [-41, -41]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_22_checked : checkBoard 6 true cert_q6_22 130 := by decide +kernel

noncomputable def cert_q6_23 : BoardCertificate :=
  ⟨5, {(0, 0), (1, 4), (5, 0), (5, 5)}, {(0, 5), (1, 1)},
    [
      ⟨37, [0, -10, -10, -7, -2, 0]⟩,
      ⟨25, [10, 0, 0, -5, 0, -5]⟩,
      ⟨20, [10, 5, 6, 5, 5, 10]⟩,
      ⟨22, [10, 5, 3, 3, 3, 8]⟩,
      ⟨27, [5, 0, -2, -2, 6, 8]⟩,
      ⟨40, [0, -10, -10, -10, -10, 0]⟩,
      ⟨40, [0, -10, -10, -10, -10, 0]⟩,
      ⟨26, [9, 0, -1, -1, 0, 5]⟩,
      ⟨22, [8, 3, 3, 7, 5, 10]⟩,
      ⟨20, [10, 5, 5, 5, 5, 10]⟩,
      ⟨26, [-5, 0, -6, -1, 4, 9]⟩,
      ⟨38, [0, -3, -8, -10, -10, 0]⟩,
      ⟨40, [0, 0, -10, -10, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨22, [4, -1, 0, -1, 4]⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨20, [5, 0, 0, 0, 5]⟩,
      ⟨16, [2, -1, -1, 2]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨4, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨35, [0, 0, -10, -10, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨18, [7, 2, 2, 2, 5]⟩,
      ⟨17, [3, -2, -2, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨8, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨19, [6, 1, 1, 1, 5]⟩,
      ⟨18, [2, -3, -3, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨9, [-4, -4]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_23_checked : checkBoard 6 true cert_q6_23 130 := by decide +kernel

end Chess278212

namespace Chess278212

noncomputable def cert_q6_24 : BoardCertificate :=
  ⟨11, {(0, 0), (0, 5), (1, 4), (5, 0), (5, 5)}, {(1, 1)},
    [
      ⟨88, [0, -22, -22, -22, -22, 0]⟩,
      ⟨65, [12, 0, -10, -21, 0, -11]⟩,
      ⟨46, [20, 9, 9, 9, 11, 22]⟩,
      ⟨49, [22, 11, 6, 6, 6, 17]⟩,
      ⟨66, [11, 0, -11, -11, 21, 11]⟩,
      ⟨88, [0, -22, -22, -22, -22, 0]⟩,
      ⟨88, [0, -22, -22, -22, -22, 0]⟩,
      ⟨66, [11, 0, -11, -11, 22, 11]⟩,
      ⟨49, [17, 6, 6, 14, 11, 22]⟩,
      ⟨46, [22, 11, 9, 9, 9, 20]⟩,
      ⟨65, [-11, 0, -21, -10, 1, 12]⟩,
      ⟨88, [0, -22, -22, -22, -22, 0]⟩,
      ⟨88, [0, 0, -22, -22, -22, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨42, [11, 2, 2, 2, 13]⟩,
      ⟨40, [2, -7, -7, 2]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨7, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨40, [12, 4, 4, 4, 14]⟩,
      ⟨34, [5, -1, -1, 5]⟩,
      ⟨22, [-11, 0, -11]⟩,
      ⟨0, [11, 11]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨66, [0, 0, -22, -22, -22, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨37, [22, 11, 7, 7, 7]⟩,
      ⟨33, [11, 0, 0, 0]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨14, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨37, [22, 11, 7, 7, 7]⟩,
      ⟨33, [11, 0, 0, 0]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨12, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_24_checked : checkBoard 6 true cert_q6_24 130 := by decide +kernel

noncomputable def cert_q6_25 : BoardCertificate :=
  ⟨8, {(0, 0), (0, 5), (4, 1), (5, 0)}, {(1, 1), (1, 4), (5, 5)},
    [
      ⟨64, [0, -16, -16, -16, -16, 0]⟩,
      ⟨47, [5, 0, -7, -4, 0, 12]⟩,
      ⟨45, [11, 3, -5, 0, 0, 8]⟩,
      ⟨45, [19, 11, 3, -5, -5, 0]⟩,
      ⟨56, [-8, 0, -13, -16, -8, 0]⟩,
      ⟨56, [0, -16, -16, -8, 0, 0]⟩,
      ⟨64, [0, -16, -16, -16, -16, 0]⟩,
      ⟨48, [8, 0, -8, -16, 0, -8]⟩,
      ⟨35, [13, 5, 5, 5, 8, 16]⟩,
      ⟨43, [16, 8, 0, -3, 0, 5]⟩,
      ⟨48, [16, 0, 0, -8, -8, 0]⟩,
      ⟨56, [0, -16, -16, -8, 0, 0]⟩,
      ⟨40, [0, 0, 0, 8, 16, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨24, [16, 8, 8, 8, 8]⟩,
      ⟨27, [2, -3, -3, 3]⟩,
      ⟨16, [-8, 0, -8]⟩,
      ⟨0, [8, 8]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨27, [13, 5, 5, 5, 8]⟩,
      ⟨24, [0, 0, 0, 8]⟩,
      ⟨16, [0, 0, 0]⟩,
      ⟨4, [4, 4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨48, [0, 0, -5, -16, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨32, [0, 0, 0, 8, 16]⟩,
      ⟨16, [8, 8, 8, 8]⟩,
      ⟨16, [0, 0, 0]⟩,
      ⟨16, [-8, -8]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨36, [-4, -4, 0, 8, 16]⟩,
      ⟨27, [0, -3, -3, 5]⟩,
      ⟨13, [3, 0, 3]⟩,
      ⟨13, [-5, -5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_25_checked : checkBoard 6 true cert_q6_25 130 := by decide +kernel

noncomputable def cert_q6_26 : BoardCertificate :=
  ⟨48, {(0, 0), (0, 5), (5, 5)}, {(1, 1), (1, 4), (4, 1), (5, 0)},
    [
      ⟨384, [0, -96, -96, -96, -96, 0]⟩,
      ⟨278, [55, 0, -38, -38, 0, 51]⟩,
      ⟨213, [83, 35, 48, 27, 40, 88]⟩,
      ⟨258, [30, -18, -18, 0, 48, 96]⟩,
      ⟨258, [48, 0, -18, -18, 30, 78]⟩,
      ⟨384, [0, -48, -96, -96, -96, 0]⟩,
      ⟨384, [0, -96, -96, -96, -48, 0]⟩,
      ⟨273, [63, 0, -33, -33, 0, 48]⟩,
      ⟨270, [96, 48, 0, -30, -30, 18]⟩,
      ⟨240, [86, 38, 0, 0, 10, 58]⟩,
      ⟨277, [48, 0, -37, -37, 11, 59]⟩,
      ⟨384, [0, -96, -96, -96, -96, 0]⟩,
      ⟨384, [0, 0, -96, -45, -96, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨192, [48, 0, 0, 0, 48]⟩,
      ⟨141, [13, 3, 3, 38]⟩,
      ⟨66, [30, 0, 30]⟩,
      ⟨96, [-48, -48]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨219, [40, -8, -27, -19, 29]⟩,
      ⟨192, [0, -48, -48, 0]⟩,
      ⟨96, [0, 0, 0]⟩,
      ⟨96, [-48, -48]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨240, [0, 0, 0, 48, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨147, [93, 45, 45, 45, 48]⟩,
      ⟨136, [8, 8, 8, 48]⟩,
      ⟨96, [0, 55, 0]⟩,
      ⟨59, [-11, -11]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨144, [96, 48, 48, 48, 48]⟩,
      ⟨146, [10, -2, -2, 36]⟩,
      ⟨96, [0, 0, 0]⟩,
      ⟨55, [-7, -7]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_26_checked : checkBoard 6 true cert_q6_26 130 := by decide +kernel

noncomputable def cert_q6_27 : BoardCertificate :=
  ⟨5, {(0, 0), (0, 5), (4, 1), (5, 5)}, {(1, 1), (1, 4), (5, 0)},
    [
      ⟨40, [0, -10, -10, -10, -10, 0]⟩,
      ⟨27, [8, 0, -2, -2, 0, 5]⟩,
      ⟨22, [8, 3, 3, 7, 5, 10]⟩,
      ⟨20, [10, 5, 5, 6, 5, 10]⟩,
      ⟨25, [-5, 0, -5, 0, 5, 10]⟩,
      ⟨37, [0, -2, -7, -10, -10, 0]⟩,
      ⟨38, [0, -10, -10, -8, -3, 0]⟩,
      ⟨26, [9, 0, -1, -6, 0, -5]⟩,
      ⟨20, [10, 5, 5, 5, 5, 10]⟩,
      ⟨22, [10, 5, 3, 3, 3, 8]⟩,
      ⟨26, [5, 0, -1, -1, 5, 9]⟩,
      ⟨40, [0, -10, -10, -10, -10, 0]⟩,
      ⟨40, [0, 0, -10, -10, -10, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [5, 0, 0, 0, 5]⟩,
      ⟨16, [2, -1, -1, 2]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨4, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨22, [4, -1, 0, -1, 4]⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨35, [0, 0, -10, -10, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨19, [5, 1, 1, 1, 6]⟩,
      ⟨18, [0, -3, -3, 2]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨9, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨18, [5, 2, 2, 2, 7]⟩,
      ⟨17, [0, -2, -2, 3]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨8, [-3, -3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_27_checked : checkBoard 6 true cert_q6_27 130 := by decide +kernel

noncomputable def cert_q6_28 : BoardCertificate :=
  ⟨13, {(0, 0), (0, 5), (4, 1), (5, 0), (5, 5)}, {(1, 1), (1, 4)},
    [
      ⟨104, [0, -26, -26, -26, -26, 0]⟩,
      ⟨76, [13, 0, -11, -11, 0, 15]⟩,
      ⟨61, [17, 4, 4, 22, 13, 26]⟩,
      ⟨54, [26, 13, 13, 11, 11, 24]⟩,
      ⟨75, [-13, 0, -23, -10, 22, 16]⟩,
      ⟨104, [0, -26, -26, -26, -26, 0]⟩,
      ⟨104, [0, -26, -26, -26, -26, 0]⟩,
      ⟨75, [16, 0, -10, -23, 0, -13]⟩,
      ⟨56, [22, 9, 9, 9, 13, 26]⟩,
      ⟨61, [24, 11, 4, 4, 6, 19]⟩,
      ⟨76, [13, 0, -11, -11, 2, 15]⟩,
      ⟨104, [0, -26, -26, -26, -26, 0]⟩,
      ⟨104, [0, 0, -26, -26, -26, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨48, [16, 4, 4, 4, 14]⟩,
      ⟨42, [5, -3, -3, 5]⟩,
      ⟨26, [-13, 0, -13]⟩,
      ⟨0, [13, 13]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨52, [13, 0, 0, 0, 13]⟩,
      ⟨52, [0, -13, -13, 0]⟩,
      ⟨26, [0, 0, 0]⟩,
      ⟨13, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨78, [0, 0, -26, -26, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨41, [11, 11, 11, 13, 26]⟩,
      ⟨39, [0, 0, 0, 13]⟩,
      ⟨24, [2, 2, 2]⟩,
      ⟨16, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨39, [13, 13, 13, 13, 26]⟩,
      ⟨37, [2, 2, 2, 13]⟩,
      ⟨22, [4, 0, 4]⟩,
      ⟨16, [-3, -3]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_28_checked : checkBoard 6 true cert_q6_28 130 := by decide +kernel

noncomputable def cert_q6_29 : BoardCertificate :=
  ⟨16, {(0, 0), (0, 5), (5, 0)}, {(1, 1), (1, 4), (4, 1), (4, 4), (5, 5)},
    [
      ⟨128, [0, -32, -32, -32, -32, 0]⟩,
      ⟨78, [16, 0, 2, 2, 0, 34]⟩,
      ⟨66, [32, 16, 14, 32, 14, 30]⟩,
      ⟨83, [32, 16, 32, -3, -3, 13]⟩,
      ⟨73, [39, 0, 7, 7, 0, 16]⟩,
      ⟨128, [0, -32, -32, -32, -16, 0]⟩,
      ⟨128, [0, -32, -32, -32, -32, 0]⟩,
      ⟨80, [16, 0, 0, 0, 0, 32]⟩,
      ⟨80, [30, 14, 0, 0, 2, 18]⟩,
      ⟨87, [32, 16, 0, -7, -7, 9]⟩,
      ⟨77, [35, 0, 3, 3, 0, 16]⟩,
      ⟨128, [0, -32, -32, -32, -16, 0]⟩,
      ⟨80, [0, 0, 0, 16, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨64, [16, 0, 0, 0, 16]⟩,
      ⟨57, [0, -9, -9, 7]⟩,
      ⟨32, [0, 0, 0]⟩,
      ⟨32, [-16, -16]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨64, [16, 0, 0, 0, 16]⟩,
      ⟨59, [2, -11, -11, 3]⟩,
      ⟨32, [0, 0, 0]⟩,
      ⟨28, [-12, -12]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨128, [0, 0, -32, -32, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨70, [10, -6, -6, 0, 16]⟩,
      ⟨48, [2, 0, 0, 14]⟩,
      ⟨16, [16, 0, 16]⟩,
      ⟨32, [-16, -16]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨78, [9, -7, -14, -7, 9]⟩,
      ⟨64, [0, -16, -16, 0]⟩,
      ⟨32, [0, 0, 0]⟩,
      ⟨16, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_29_checked : checkBoard 6 true cert_q6_29 130 := by decide +kernel

noncomputable def cert_q6_30 : BoardCertificate :=
  ⟨5, {(0, 0), (0, 5), (4, 4), (5, 0)}, {(1, 1), (1, 4), (4, 1), (5, 5)},
    [
      ⟨40, [0, -10, -10, -10, -10, 0]⟩,
      ⟨26, [5, 0, -1, -1, 0, 9]⟩,
      ⟨22, [10, 5, 7, 3, 3, 8]⟩,
      ⟨20, [10, 5, 5, 5, 5, 10]⟩,
      ⟨25, [10, 0, 0, -5, 0, -5]⟩,
      ⟨37, [0, -10, -10, -7, -2, 0]⟩,
      ⟨40, [0, -10, -10, -10, -10, 0]⟩,
      ⟨26, [5, 0, -1, -1, 0, 9]⟩,
      ⟨22, [10, 5, 3, 4, 3, 8]⟩,
      ⟨20, [10, 5, 5, 5, 5, 10]⟩,
      ⟨25, [10, 0, 0, -5, 0, -5]⟩,
      ⟨37, [0, -10, -10, -7, -2, 0]⟩,
      ⟨35, [0, 0, -10, -10, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨19, [5, 1, 1, 1, 6]⟩,
      ⟨18, [0, -3, -3, 2]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨9, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨19, [5, 1, 2, 1, 6]⟩,
      ⟨18, [0, -3, -3, 2]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨9, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨40, [0, 0, -10, -10, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨20, [5, 0, 0, 0, 5]⟩,
      ⟨16, [2, -1, -1, 2]⟩,
      ⟨10, [-5, 0, -5]⟩,
      ⟨4, [1, 1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨22, [4, -1, 0, -1, 4]⟩,
      ⟨20, [0, -5, -5, 0]⟩,
      ⟨10, [0, 0, 0]⟩,
      ⟨5, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_30_checked : checkBoard 6 true cert_q6_30 130 := by decide +kernel

noncomputable def cert_q6_31 : BoardCertificate :=
  ⟨9, {(0, 0), (0, 5), (4, 4), (5, 0), (5, 5)}, {(1, 1), (1, 4), (4, 1)},
    [
      ⟨72, [0, -18, -18, -18, -18, 0]⟩,
      ⟨54, [9, 0, -9, -9, 0, 9]⟩,
      ⟨43, [16, 7, 16, 2, 4, 13]⟩,
      ⟨38, [16, 7, 7, 9, 9, 18]⟩,
      ⟨53, [10, 0, -8, -17, 0, -9]⟩,
      ⟨72, [0, -18, -18, -18, -18, 0]⟩,
      ⟨72, [0, -18, -18, -18, -18, 0]⟩,
      ⟨54, [9, 0, -9, -9, 0, 9]⟩,
      ⟨43, [16, 7, 2, 2, 4, 13]⟩,
      ⟨38, [16, 7, 7, 7, 9, 18]⟩,
      ⟨53, [10, 0, -8, -17, 0, -9]⟩,
      ⟨72, [0, -18, -18, -18, -18, 0]⟩,
      ⟨54, [0, 0, -18, -18, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨27, [9, 9, 9, 9, 18]⟩,
      ⟨25, [2, 2, 2, 9]⟩,
      ⟨18, [0, 0, 0]⟩,
      ⟨10, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨27, [9, 9, 9, 9, 18]⟩,
      ⟨25, [2, 2, 2, 9]⟩,
      ⟨16, [2, 0, 2]⟩,
      ⟨10, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨72, [0, 0, -18, -18, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨34, [10, 2, 2, 2, 10]⟩,
      ⟨28, [3, -1, -1, 5]⟩,
      ⟨18, [-9, 0, -9]⟩,
      ⟨0, [9, 9]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨36, [9, 0, 0, 0, 9]⟩,
      ⟨34, [0, -7, -7, 2]⟩,
      ⟨18, [0, 0, 0]⟩,
      ⟨9, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_31_checked : checkBoard 6 true cert_q6_31 130 := by decide +kernel

noncomputable def cert_q6_32 : BoardCertificate :=
  ⟨11, {(0, 0), (0, 5), (3, 3), (5, 0), (5, 5)}, {(1, 1), (1, 4), (4, 1), (4, 4)},
    [
      ⟨88, [0, -22, -22, -22, -22, 0]⟩,
      ⟨51, [11, 0, 4, 4, 0, 26]⟩,
      ⟨64, [18, 7, 0, 0, -5, 6]⟩,
      ⟨55, [11, 0, -11, 0, -11, 0]⟩,
      ⟨43, [23, 0, 12, 12, 0, 22]⟩,
      ⟨88, [0, -22, -22, -22, -22, 0]⟩,
      ⟨88, [0, -22, -22, -22, -22, 0]⟩,
      ⟨51, [11, 0, 4, 4, 0, 26]⟩,
      ⟨64, [18, 7, 0, 33, -5, 6]⟩,
      ⟨55, [11, 0, 0, 0, -11, 0]⟩,
      ⟨43, [23, 0, 12, 12, 0, 22]⟩,
      ⟨88, [0, -22, -22, -22, -22, 0]⟩,
      ⟨66, [0, 0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨44, [11, 0, 0, 0, 11]⟩,
      ⟨29, [4, 4, 4, 11]⟩,
      ⟨11, [11, 0, 11]⟩,
      ⟨15, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨44, [11, 0, 0, 0, 11]⟩,
      ⟨29, [4, 4, 4, 11]⟩,
      ⟨11, [11, 0, 11]⟩,
      ⟨15, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨88, [0, 0, 0, -22, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨44, [0, -11, 0, -11, 0]⟩,
      ⟨34, [5, -1, -1, 5]⟩,
      ⟨11, [11, 0, 11]⟩,
      ⟨22, [-11, -11]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨60, [3, -8, 0, -8, 3]⟩,
      ⟨44, [0, -11, -11, 0]⟩,
      ⟨22, [0, 0, 0]⟩,
      ⟨11, [0, 0]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_32_checked : checkBoard 6 true cert_q6_32 130 := by decide +kernel

noncomputable def cert_q6_33 : BoardCertificate :=
  ⟨9, {(0, 0), (0, 5), (1, 2), (5, 0), (5, 5)}, {(1, 1), (1, 4), (3, 3), (4, 1), (4, 4)},
    [
      ⟨72, [0, -18, -18, -18, -18, 0]⟩,
      ⟨45, [0, 0, 0, -9, 0, 9]⟩,
      ⟨55, [8, -1, 9, 0, 0, 9]⟩,
      ⟨34, [18, 11, 14, 0, 11, 20]⟩,
      ⟨49, [11, 0, -4, -4, 0, 12]⟩,
      ⟨72, [0, -18, -18, -18, -18, 0]⟩,
      ⟨72, [0, -18, -18, -18, -18, 0]⟩,
      ⟨39, [22, 0, 6, 6, 0, 11]⟩,
      ⟨45, [-9, 0, -9, 0, 9, 18]⟩,
      ⟨36, [18, 9, 27, 0, 9, 18]⟩,
      ⟨47, [13, 0, -2, -2, 0, 12]⟩,
      ⟨72, [0, -18, -18, -18, -18, 0]⟩,
      ⟨72, [0, 0, 0, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨32, [13, 4, 4, 4, 9]⟩,
      ⟨44, [-8, -17, -9, 0]⟩,
      ⟨18, [0, 0, 0]⟩,
      ⟨11, [-2, -2]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨36, [-9, 0, -9, 0, 9]⟩,
      ⟨29, [9, 0, -2, -2]⟩,
      ⟨9, [9, 0, 9]⟩,
      ⟨13, [-4, -4]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨72, [0, 0, -18, -18, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨32, [13, 4, 0, 4, 9]⟩,
      ⟨36, [0, -9, -9, 0]⟩,
      ⟨18, [0, 0, 0]⟩,
      ⟨12, [-3, -3]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨36, [9, 0, 0, 0, 9]⟩,
      ⟨27, [-9, 0, -9, 0]⟩,
      ⟨0, [18, 0, 18]⟩,
      ⟨4, [5, 5]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_33_checked : checkBoard 6 true cert_q6_33 130 := by decide +kernel

noncomputable def cert_q6_34 : BoardCertificate :=
  ⟨1, {(0, 0), (0, 5), (5, 0), (5, 5)}, {(1, 1), (1, 2), (1, 4), (2, 1), (3, 3), (4, 1), (4, 4)},
    [
      ⟨8, [0, -2, -2, -2, -2, 0]⟩,
      ⟨4, [2, 0, 0, 1, 0, 2]⟩,
      ⟨4, [2, 0, 1, 1, 1, 2]⟩,
      ⟨5, [1, 0, 0, 0, 1, 2]⟩,
      ⟨6, [2, 0, 0, -1, 0, 0]⟩,
      ⟨8, [0, -2, -2, -2, -2, 0]⟩,
      ⟨8, [0, -2, -2, -2, -2, 0]⟩,
      ⟨4, [2, 0, 0, 1, 0, 2]⟩,
      ⟨4, [2, 0, 1, 1, 1, 2]⟩,
      ⟨5, [1, 0, 0, 0, 1, 2]⟩,
      ⟨6, [2, 0, 0, -1, 0, 0]⟩,
      ⟨8, [0, -2, -2, -2, -2, 0]⟩,
      ⟨8, [0, 0, -2, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨3, [1, 0, 1, 1, 2]⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨3, [1, 0, 1, 1, 2]⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [0, 0, -2, -2, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨4, [1, 0, 0, 0, 1]⟩,
      ⟨4, [0, -1, -1, 0]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨1, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨4, [1, 0, 0, 0, 1]⟩,
      ⟨2, [1, 0, 0, 1]⟩,
      ⟨2, [0, 0, 0]⟩,
      ⟨2, [-1, -1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_34_checked : checkBoard 6 true cert_q6_34 130 := by decide +kernel

noncomputable def cert_q6_35 : BoardCertificate :=
  ⟨2, {(0, 0), (0, 5), (2, 1), (5, 0), (5, 5)}, {(1, 1), (1, 2), (1, 4), (3, 3), (4, 1), (4, 4)},
    [
      ⟨18, [0, -4, -6, -4, -4, 0]⟩,
      ⟨8, [5, 0, 0, 2, 0, 3]⟩,
      ⟨10, [-2, 0, 0, 0, 2, 4]⟩,
      ⟨8, [4, 2, 2, 0, 2, 4]⟩,
      ⟨10, [2, 0, 0, 0, 0, 4]⟩,
      ⟨16, [0, -4, -4, -4, -4, 0]⟩,
      ⟨16, [0, -4, -4, -4, -4, 0]⟩,
      ⟨10, [0, 0, 0, -2, 0, 2]⟩,
      ⟨10, [4, 0, 4, 2, 0, 2]⟩,
      ⟨8, [4, 2, 2, 0, 2, 4]⟩,
      ⟨10, [3, 0, 0, 0, 0, 3]⟩,
      ⟨16, [0, -4, -4, -4, -4, 0]⟩,
      ⟨16, [0, 0, -4, 0, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨8, [-2, 0, 0, 0, 2]⟩,
      ⟨6, [2, 0, 0, 0]⟩,
      ⟨2, [2, 0, 2]⟩,
      ⟨2, [0, 0]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [3, 0, 0, 0, 1]⟩,
      ⟨10, [-2, -4, -2, 0]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨16, [0, 0, -2, -4, 0, 0]⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨0, []⟩,
      ⟨8, [2, 0, 0, 0, 2]⟩,
      ⟨8, [0, -2, -2, 0]⟩,
      ⟨4, [0, 0, 0]⟩,
      ⟨3, [-1, -1]⟩,
      ⟨0, [0]⟩,
      ⟨0, []⟩,
      ⟨8, [2, 0, 0, 0, 2]⟩,
      ⟨6, [0, 0, 0, -2]⟩,
      ⟨0, [4, 0, 4]⟩,
      ⟨1, [1, 1]⟩,
      ⟨0, [0]⟩
    ]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def cert_q6_35_checked : checkBoard 6 true cert_q6_35 130 := by decide +kernel

end Chess278212

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def queen_placement_upper_6 (S : Finset (ℤ × ℤ)) (hS : S ⊆ board 6) :
    moves queenDirs 6 S < 130 := by
  by_cases h0 : ((0 : ℤ), (0 : ℤ)) ∈ S
  ·
    by_cases h1 : ((0 : ℤ), (5 : ℤ)) ∈ S
    ·
      by_cases h2 : ((5 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((5 : ℤ), (5 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 6 true (by decide) cert_q6_17 130 cert_q6_17_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_empty_left S)
          ·
            by_cases h5 : ((1 : ℤ), (4 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 6 true (by decide) cert_q6_24 130 cert_q6_24_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_empty_left S⟩)
            ·
              by_cases h6 : ((4 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 6 true (by decide) cert_q6_28 130 cert_q6_28_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h6, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_empty_left S⟩⟩)
              ·
                by_cases h7 : ((4 : ℤ), (4 : ℤ)) ∈ S
                ·
                  exact certified_placement_lt 6 true (by decide) cert_q6_31 130 cert_q6_31_checked S hS
                    (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h7, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_empty_left S⟩⟩⟩)
                ·
                  by_cases h8 : ((3 : ℤ), (3 : ℤ)) ∈ S
                  ·
                    exact certified_placement_lt 6 true (by decide) cert_q6_32 130 cert_q6_32_checked S hS
                      (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h8, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_empty_left S⟩⟩⟩⟩)
                  ·
                    by_cases h9 : ((1 : ℤ), (2 : ℤ)) ∈ S
                    ·
                      exact certified_placement_lt 6 true (by decide) cert_q6_33 130 cert_q6_33_checked S hS
                        (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h9, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h8, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
                    ·
                      by_cases h10 : ((2 : ℤ), (1 : ℤ)) ∈ S
                      ·
                        exact certified_placement_lt 6 true (by decide) cert_q6_35 130 cert_q6_35_checked S hS
                          (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h10, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h9, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h8, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩⟩)
                      ·
                        exact certified_placement_lt 6 true (by decide) cert_q6_34 130 cert_q6_34_checked S hS
                          (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h9, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h10, Finset.disjoint_insert_left.mpr ⟨h8, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 6 true (by decide) cert_q6_11 130 cert_q6_11_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩)
          ·
            by_cases h5 : ((1 : ℤ), (4 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 6 true (by decide) cert_q6_18 130 cert_q6_18_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
            ·
              by_cases h6 : ((4 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 6 true (by decide) cert_q6_25 130 cert_q6_25_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h6, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
              ·
                by_cases h7 : ((4 : ℤ), (4 : ℤ)) ∈ S
                ·
                  exact certified_placement_lt 6 true (by decide) cert_q6_30 130 cert_q6_30_checked S hS
                    (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h7, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)
                ·
                  exact certified_placement_lt 6 true (by decide) cert_q6_29 130 cert_q6_29_checked S hS
                    (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h7, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩⟩)
      ·
        by_cases h3 : ((5 : ℤ), (5 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 6 true (by decide) cert_q6_13 130 cert_q6_13_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩)
          ·
            by_cases h5 : ((1 : ℤ), (4 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 6 true (by decide) cert_q6_21 130 cert_q6_21_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
            ·
              by_cases h6 : ((4 : ℤ), (1 : ℤ)) ∈ S
              ·
                exact certified_placement_lt 6 true (by decide) cert_q6_27 130 cert_q6_27_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h6, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)
              ·
                exact certified_placement_lt 6 true (by decide) cert_q6_26 130 cert_q6_26_checked S hS
                  (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h6, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩)
        ·
          exact certified_placement_lt 6 true (by decide) cert_q6_03 130 cert_q6_03_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h1, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
    ·
      by_cases h2 : ((5 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((5 : ℤ), (5 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 6 true (by decide) cert_q6_14 130 cert_q6_14_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_empty_left S⟩)
          ·
            by_cases h5 : ((1 : ℤ), (4 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 6 true (by decide) cert_q6_23 130 cert_q6_23_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_empty_left S⟩⟩)
            ·
              exact certified_placement_lt 6 true (by decide) cert_q6_22 130 cert_q6_22_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_empty_left S⟩⟩⟩)
        ·
          exact certified_placement_lt 6 true (by decide) cert_q6_05 130 cert_q6_05_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
      ·
        by_cases h3 : ((5 : ℤ), (5 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 6 true (by decide) cert_q6_12 130 cert_q6_12_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
          ·
            by_cases h5 : ((1 : ℤ), (4 : ℤ)) ∈ S
            ·
              exact certified_placement_lt 6 true (by decide) cert_q6_20 130 cert_q6_20_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h5, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)
            ·
              exact certified_placement_lt 6 true (by decide) cert_q6_19 130 cert_q6_19_checked S hS
                (Finset.insert_subset_iff.mpr ⟨h0, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h5, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩⟩)
        ·
          exact certified_placement_lt 6 true (by decide) cert_q6_01 130 cert_q6_01_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
  ·
    by_cases h1 : ((0 : ℤ), (5 : ℤ)) ∈ S
    ·
      by_cases h2 : ((5 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((5 : ℤ), (5 : ℤ)) ∈ S
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 6 true (by decide) cert_q6_16 130 cert_q6_16_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_empty_left S⟩)
          ·
            exact certified_placement_lt 6 true (by decide) cert_q6_15 130 cert_q6_15_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_empty_left S⟩⟩)
        ·
          by_cases h4 : ((1 : ℤ), (1 : ℤ)) ∈ S
          ·
            exact certified_placement_lt 6 true (by decide) cert_q6_10 130 cert_q6_10_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h4, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩)
          ·
            exact certified_placement_lt 6 true (by decide) cert_q6_09 130 cert_q6_09_checked S hS
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h4, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
      ·
        by_cases h3 : ((5 : ℤ), (5 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 6 true (by decide) cert_q6_07 130 cert_q6_07_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩)
        ·
          exact certified_placement_lt 6 true (by decide) cert_q6_02 130 cert_q6_02_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h1, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
    ·
      by_cases h2 : ((5 : ℤ), (0 : ℤ)) ∈ S
      ·
        by_cases h3 : ((5 : ℤ), (5 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 6 true (by decide) cert_q6_08 130 cert_q6_08_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_empty_left S⟩⟩)
        ·
          exact certified_placement_lt 6 true (by decide) cert_q6_04 130 cert_q6_04_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h2, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩)
      ·
        by_cases h3 : ((5 : ℤ), (5 : ℤ)) ∈ S
        ·
          exact certified_placement_lt 6 true (by decide) cert_q6_06 130 cert_q6_06_checked S hS
            (Finset.insert_subset_iff.mpr ⟨h3, Finset.empty_subset S⟩) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_empty_left S⟩⟩⟩)
        ·
          exact certified_placement_lt 6 true (by decide) cert_q6_00 130 cert_q6_00_checked S hS
            (Finset.empty_subset S) (Finset.disjoint_insert_left.mpr ⟨h0, Finset.disjoint_insert_left.mpr ⟨h1, Finset.disjoint_insert_left.mpr ⟨h2, Finset.disjoint_insert_left.mpr ⟨h3, Finset.disjoint_empty_left S⟩⟩⟩⟩)

noncomputable def finite_queen_upper_6 : q 6 < 130 := by
  exact max_lt_of_placement 6 queenDirs 130 (by decide) queen_placement_upper_6

end Chess278212

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def finite_bishop_upper_1 : a 1 ≤ 0 := by
  have h := unconditional_max_lt 1 false (by decide) cert_b1 1 (by decide)
    (fast_board 1 false cert_b1 1 cert_b1_checked) rfl rfl
  change a 1 < 1 at h
  omega

noncomputable def finite_bishop_upper_2 : a 2 ≤ 2 := by
  have h := unconditional_max_lt 2 false (by decide) cert_b2 3 (by decide)
    (fast_board 2 false cert_b2 3 cert_b2_checked) rfl rfl
  change a 2 < 3 at h
  omega

noncomputable def finite_bishop_upper_3 : a 3 ≤ 8 := by
  have h := unconditional_max_lt 3 false (by decide) cert_b3 9 (by decide)
    (fast_board 3 false cert_b3 9 cert_b3_checked) rfl rfl
  change a 3 < 9 at h
  omega

noncomputable def finite_bishop_upper_4 : a 4 ≤ 20 := by
  have h := unconditional_max_lt 4 false (by decide) cert_b4 21 (by decide)
    (fast_board 4 false cert_b4 21 cert_b4_checked) rfl rfl
  change a 4 < 21 at h
  omega

noncomputable def finite_bishop_upper_5 : a 5 ≤ 38 := by
  have h := unconditional_max_lt 5 false (by decide) cert_b5 39 (by decide)
    (fast_board 5 false cert_b5 39 cert_b5_checked) rfl rfl
  change a 5 < 39 at h
  omega

noncomputable def finite_queen_upper_1 : q 1 < 2 := by
  exact direct_max_lt 1 true (by decide) 2 (by decide) direct_q1_checked

noncomputable def finite_queen_upper_2 : q 2 < 6 := by
  exact direct_max_lt 2 true (by decide) 6 (by decide) direct_q2_checked

noncomputable def finite_queen_upper_7 : q 7 < 201 := by
  exact unconditional_max_lt 7 true (by decide) cert_q7 201 (by decide)
    (fast_board 7 true cert_q7 201 cert_q7_checked) rfl rfl

noncomputable def finite_queen_upper_8 : q 8 < 289 := by
  exact unconditional_max_lt 8 true (by decide) cert_q8 289 (by decide)
    (fast_board 8 true cert_q8 289 cert_q8_checked) rfl rfl

noncomputable def finite_queen_upper_9 : q 9 < 393 := by
  exact unconditional_max_lt 9 true (by decide) cert_q9 393 (by decide)
    (fast_board 9 true cert_q9 393 cert_q9_checked) rfl rfl

end Chess278212

namespace Chess278212

noncomputable def diagonalLength (n x y : ℕ) : ℕ := n - max x y + min x y

noncomputable def diagonalPosition (x y : ℕ) : ℕ := min x y

noncomputable def rowBeta (n x : ℕ) : ℤ :=
  let d := min x (n - 1 - x)
  if d = 1 then 2 else if d = 2 then 1 else
    if d = 3 ∨ d = 4 then 2 else 0

noncomputable def queenRowWeight (n x y : ℕ) : ℤ :=
  if x = 0 ∨ x + 1 = n then queenBoundaryA n y
  else queenInteriorA n (rowBeta n x) y

noncomputable def diagonal_range (n x y : ℕ) (hx : x < n) (hy : y < n) :
    1 ≤ diagonalLength n x y ∧ diagonalLength n x y ≤ n ∧
      diagonalPosition x y < diagonalLength n x y := by
  simp only [diagonalLength, diagonalPosition, min_def, max_def]
  split_ifs <;> omega

end Chess278212

namespace Chess278212

open Finset

noncomputable def chosen_fall_length (n x y : ℕ) (hx : x < n) (hy : y < n) :
    lineLen n (chosenKey n 2 ((x : ℤ), (y : ℤ))) = diagonalLength n x y := by
  by_cases heq : x = y
  · subst y
    have hkey : chosenKey n 2 ((x : ℤ), (x : ℤ)) = (2, 0) := by simp [chosenKey]
    rw [hkey]
    norm_num [lineLen, diagonalLength] <;> omega
  by_cases hlt : y < x
  · have hne : (x : ℤ) ≠ y := by omega
    have hlt' : (y : ℤ) < x := by omega
    have hnat : ((x : ℤ) - y - 1).toNat = x - y - 1 := by omega
    have hkey : chosenKey n 2 ((x : ℤ), (y : ℤ)) = (3, x - y - 1) := by
      norm_num [chosenKey, hne, hlt', hnat, heq, hlt]
    rw [hkey]
    norm_num [lineLen, diagonalLength, max_eq_left hlt.le, min_eq_right hlt.le] <;> omega
  · have hgt : x < y := by omega
    have hne : (x : ℤ) ≠ y := by omega
    have hlt' : ¬(y : ℤ) < x := by omega
    have hnat : ((y : ℤ) - x - 1).toNat = y - x - 1 := by omega
    have hkey : chosenKey n 2 ((x : ℤ), (y : ℤ)) = (4, y - x - 1) := by
      norm_num [chosenKey, hne, hlt', hnat, heq, hlt, hgt]
    rw [hkey]
    norm_num [lineLen, diagonalLength, max_eq_right hgt.le, min_eq_left hgt.le] <;> omega

noncomputable def chosen_fall_position (n x y : ℕ) :
    chosenPosition n 2 ((x : ℤ), (y : ℤ)) = diagonalPosition x y := by
  simp [chosenPosition, diagonalPosition]

noncomputable def chosen_rise_length_as_fall (n : ℕ) (p : ℤ × ℤ) :
    lineLen n (chosenKey n 3 p) =
      lineLen n (chosenKey n 2 (p.1, (n : ℤ) - 1 - p.2)) := by
  norm_num [chosenKey]
  split_ifs <;> norm_num [lineLen]

noncomputable def chosen_rise_length (n x y : ℕ) (hx : x < n) (hy : y < n) :
    lineLen n (chosenKey n 3 ((x : ℤ), (y : ℤ))) =
      diagonalLength n x (n - 1 - y) := by
  rw [chosen_rise_length_as_fall]
  have hcast : (n : ℤ) - 1 - y = ((n - 1 - y : ℕ) : ℤ) := by omega
  rw [hcast]
  exact chosen_fall_length n x (n - 1 - y) hx (by omega)

noncomputable def chosen_rise_position (n x y : ℕ) (hy : y < n) :
    chosenPosition n 3 ((x : ℤ), (y : ℤ)) = diagonalPosition x (n - 1 - y) := by
  have hcast : ((n : ℤ) - 1 - y).toNat = n - 1 - y := by omega
  simp [chosenPosition, diagonalPosition, hcast]

end Chess278212

namespace Chess278212

open Finset

noncomputable def sum_if_offset_eq (m k r : ℕ) (v : ℤ) (hr : r ≤ k) (hm : k - r < m) :
    (∑ i ∈ range m, if i + r = k then v else 0) = v := by
  have hiff (i : ℕ) : i + r = k ↔ i = k - r := by omega
  simp only [hiff, sum_ite_eq', mem_range, if_pos hm]

noncomputable def bishop_cost_sum (n : ℕ) (hn : 6 ≤ n) :
    (∑ i ∈ range (n - 1), bishopDiagonalC n (i + 1)) =
      ((n : ℤ) - 2) * (n - 3) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [bishopDiagonalC, sum_range_succ]
  | succ n hn ih =>
      have hstepC (i : ℕ) (hi : i < n - 1) :
          bishopDiagonalC (n + 1) (i + 1) = bishopDiagonalC n (i + 1) +
            (if i + 2 = n then 2 else 0) := by
        simp only [bishopDiagonalC]
        split_ifs <;> omega
      have hstep : (∑ i ∈ range (n - 1), bishopDiagonalC (n + 1) (i + 1)) =
          (∑ i ∈ range (n - 1), bishopDiagonalC n (i + 1)) + 2 := by
        calc
          _ = ∑ i ∈ range (n - 1), (bishopDiagonalC n (i + 1) +
                (if i + 2 = n then 2 else 0)) := by
            apply sum_congr rfl
            intro i hi
            exact hstepC i (mem_range.mp hi)
          _ = _ := by
            rw [sum_add_distrib, sum_if_offset_eq (n - 1) n 2 2 (by omega) (by omega)]
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      have hend : bishopDiagonalC (n + 1) ((n - 1) + 1) = 2 * (n : ℤ) - 6 := by
        simp only [bishopDiagonalC]
        split_ifs <;> omega
      rw [hsub, sum_range_succ, hstep, ih, hend]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

noncomputable def bishop_total_constants (n : ℕ) (hn : 6 ≤ n) :
    4 * (∑ i ∈ range (n - 1), bishopDiagonalC n (i + 1)) +
      2 * bishopDiagonalC n n = 4 * ((n : ℤ) - 2) ^ 2 := by
  have hmain : bishopDiagonalC n n = 2 * (n : ℤ) - 4 := by
    simp only [bishopDiagonalC]
    split_ifs <;> omega
  rw [bishop_cost_sum n hn, hmain]
  ring

noncomputable def queen_cost_sum (n : ℕ) (hn : 10 ≤ n) :
    (∑ i ∈ range (n - 1), queenDiagonalC n (i + 1)) =
      2 * (n : ℤ) ^ 2 - 14 * n + 34 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [queenDiagonalC, sum_range_succ]
  | succ n hn ih =>
      have hstepC (i : ℕ) (hi : i < n - 1) :
          queenDiagonalC (n + 1) (i + 1) = queenDiagonalC n (i + 1) +
            (if i + 3 = n then 4 else 0) := by
        simp only [queenDiagonalC]
        split_ifs <;> omega
      have hstep : (∑ i ∈ range (n - 1), queenDiagonalC (n + 1) (i + 1)) =
          (∑ i ∈ range (n - 1), queenDiagonalC n (i + 1)) + 4 := by
        calc
          _ = ∑ i ∈ range (n - 1), (queenDiagonalC n (i + 1) +
                (if i + 3 = n then 4 else 0)) := by
            apply sum_congr rfl
            intro i hi
            exact hstepC i (mem_range.mp hi)
          _ = _ := by
            rw [sum_add_distrib, sum_if_offset_eq (n - 1) n 3 4 (by omega) (by omega)]
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      have hend : queenDiagonalC (n + 1) ((n - 1) + 1) = 4 * (n : ℤ) - 16 := by
        simp only [queenDiagonalC]
        split_ifs <;> omega
      rw [hsub, sum_range_succ, hstep, ih, hend]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

noncomputable def queen_total_diagonal_constants (n : ℕ) (hn : 10 ≤ n) :
    4 * (∑ i ∈ range (n - 1), queenDiagonalC n (i + 1)) +
      2 * queenDiagonalC n n = 8 * (n : ℤ) ^ 2 - 48 * n + 104 := by
  have hmain : queenDiagonalC n n = 4 * (n : ℤ) - 16 := by
    simp only [queenDiagonalC]
    split_ifs <;> omega
  rw [queen_cost_sum n hn, hmain]
  ring

end Chess278212

namespace Chess278212

open Finset

noncomputable def edgeBeta (i : ℕ) : ℤ :=
  if i = 1 then 2 else if i = 2 then 1 else if i = 3 ∨ i = 4 then 2 else 0

noncomputable def edgeBeta_zero (i : ℕ) (hi : 5 ≤ i) : edgeBeta i = 0 := by
  simp only [edgeBeta]
  split_ifs <;> omega

noncomputable def rowBeta_edges (n i : ℕ) (hn : 10 ≤ n) (hi : i < n) :
    rowBeta n i = edgeBeta i + edgeBeta (n - 1 - i) := by
  change edgeBeta (min i (n - 1 - i)) = edgeBeta i + edgeBeta (n - 1 - i)
  by_cases h : i ≤ n - 1 - i
  · have hr : 5 ≤ n - 1 - i := by omega
    rw [min_eq_left h, edgeBeta_zero _ hr, add_zero]
  · have hl : 5 ≤ i := by omega
    have hr : n - 1 - i ≤ i := by omega
    rw [min_eq_right hr, edgeBeta_zero _ hl, zero_add]

noncomputable def edgeBeta_form (i : ℕ) : edgeBeta i =
    (if i = 1 then 2 else 0) + (if i = 2 then 1 else 0) +
      (if i = 3 then 2 else 0) + (if i = 4 then 2 else 0) := by
  simp only [edgeBeta]
  split_ifs <;> omega

noncomputable def edgeBeta_sum (n : ℕ) (hn : 5 ≤ n) : (∑ i ∈ range n, edgeBeta i) = 7 := by
  simp_rw [edgeBeta_form]
  simp only [sum_add_distrib, sum_ite_eq', mem_range,
    if_pos (show 1 < n by omega), if_pos (show 2 < n by omega),
    if_pos (show 3 < n by omega), if_pos (show 4 < n by omega)]
  norm_num

noncomputable def rowBeta_sum (n : ℕ) (hn : 10 ≤ n) : (∑ i ∈ range n, rowBeta n i) = 14 := by
  calc
    _ = ∑ i ∈ range n, (edgeBeta i + edgeBeta (n - 1 - i)) := by
      apply sum_congr rfl
      intro i hi
      exact rowBeta_edges n i hn (mem_range.mp hi)
    _ = _ := by
      rw [sum_add_distrib, sum_range_reflect]
      norm_num [edgeBeta_sum n (by omega)]

noncomputable def queenRowConstant (n i : ℕ) : ℤ :=
  if i = 0 ∨ i + 1 = n then queenBoundaryC n else queenInteriorC n (rowBeta n i)

noncomputable def queen_row_constant_form (n i : ℕ) (hn : 10 ≤ n) (hi : i < n) :
    queenRowConstant n i = 4 * (n : ℤ) - 8 - 2 * rowBeta n i +
      (if i = 0 then 4 else 0) + (if i + 1 = n then 4 else 0) := by
  by_cases h0 : i = 0
  · subst i
    simp [queenRowConstant, queenBoundaryC, rowBeta, show 1 ≠ n by omega]
    omega
  · by_cases h1 : i + 1 = n
    · have heq : i = n - 1 := by omega
      subst i
      have hN : n - 1 ≠ 0 := by omega
      have hN1 : n - 1 + 1 = n := by omega
      simp [queenRowConstant, queenBoundaryC, rowBeta, hN, hN1]
      omega
    · simp [queenRowConstant, queenInteriorC, h0, h1]

noncomputable def queen_row_constants_sum (n : ℕ) (hn : 10 ≤ n) :
    (∑ i ∈ range n, queenRowConstant n i) = 4 * (n : ℤ) ^ 2 - 8 * n - 20 := by
  have hform : (∑ i ∈ range n, queenRowConstant n i) =
      ∑ i ∈ range n, (4 * (n : ℤ) - 8 - 2 * rowBeta n i +
        (if i = 0 then 4 else 0) + (if i + 1 = n then 4 else 0)) := by
    apply sum_congr rfl
    intro i hi
    exact queen_row_constant_form n i hn (mem_range.mp hi)
  rw [hform]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_ite_eq', mem_range, if_pos (show 0 < n by omega)]
  rw [rowBeta_sum n hn, sum_if_offset_eq n n 1 4 (by omega) (by omega)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

noncomputable def queen_total_constants (n : ℕ) (hn : 10 ≤ n) :
    2 * (∑ i ∈ range n, queenRowConstant n i) +
      4 * (∑ i ∈ range (n - 1), queenDiagonalC n (i + 1)) +
      2 * queenDiagonalC n n = 16 * ((n : ℤ) - 2) ^ 2 := by
  have hd := queen_total_diagonal_constants n hn
  rw [queen_row_constants_sum n hn]
  calc
    _ = 2 * (4 * (n : ℤ) ^ 2 - 8 * n - 20) +
        (4 * (∑ i ∈ range (n - 1), queenDiagonalC n (i + 1)) +
          2 * queenDiagonalC n n) := by ring
    _ = _ := by rw [hd]; ring

end Chess278212

namespace Chess278212

noncomputable def bishopLineConstant (n : ℕ) (l : ℕ × ℕ) : ℤ := bishopDiagonalC n (lineLen n l)

noncomputable def bishopLineWeight (n : ℕ) (l : ℕ × ℕ) (i : ℕ) : ℤ :=
  bishopDiagonalA n (lineLen n l) i

noncomputable def queenLineConstant (n : ℕ) (l : ℕ × ℕ) : ℤ :=
  if l.1 = 0 ∨ l.1 = 1 then queenRowConstant n l.2 else queenDiagonalC n (lineLen n l)

noncomputable def queenLineWeight (n : ℕ) (l : ℕ × ℕ) (i : ℕ) : ℤ :=
  if l.1 = 0 ∨ l.1 = 1 then queenRowWeight n l.2 i else queenDiagonalA n (lineLen n l) i

noncomputable def rowBeta_nonneg (n i : ℕ) : 0 ≤ rowBeta n i := by
  simp only [rowBeta]
  split_ifs <;> omega

noncomputable def rowBeta_le_two (n i : ℕ) : rowBeta n i ≤ 2 := by
  simp only [rowBeta]
  split_ifs <;> omega

noncomputable def bishop_line_good (n : ℕ) (l : ℕ × ℕ) (hn : 6 ≤ n) (hl : l ∈ boardKeys n true) :
    GoodLine (lineLen n l) 1 (bishopLineConstant n l) (bishopLineWeight n l) := by
  have hL := line_length_bounds n true l (by omega) hl
  exact bishop_diagonal_good n (lineLen n l) hn hL.1 hL.2

noncomputable def queen_line_good (n : ℕ) (l : ℕ × ℕ) (hn : 10 ≤ n) (hl : l ∈ boardKeys n true) :
    GoodLine (lineLen n l) 2 (queenLineConstant n l) (queenLineWeight n l) := by
  by_cases hrow : l.1 = 0 ∨ l.1 = 1
  · have hlen : lineLen n l = n := by
      rcases hrow with h0 | h1
      · simp [lineLen, h0]
      · simp [lineLen, h1]
    have hweight : queenLineWeight n l = queenRowWeight n l.2 := by
      funext i
      simp only [queenLineWeight, if_pos hrow]
    rw [hlen, hweight]
    simp only [queenLineConstant, if_pos hrow]
    by_cases hb : l.2 = 0 ∨ l.2 + 1 = n
    · have hw : queenRowWeight n l.2 = queenBoundaryA n := by
        funext i
        simp only [queenRowWeight, if_pos hb]
      rw [hw]
      simpa only [queenRowConstant, if_pos hb] using
        (queen_boundary_good n (by omega))
    · have hw : queenRowWeight n l.2 = queenInteriorA n (rowBeta n l.2) := by
        funext i
        simp only [queenRowWeight, if_neg hb]
      rw [hw]
      simpa only [queenRowConstant, if_neg hb] using
        (queen_interior_good n (rowBeta n l.2) (by omega)
          (rowBeta_nonneg n l.2) (rowBeta_le_two n l.2))
  · have hL := line_length_bounds n true l (by omega) hl
    have hweight : queenLineWeight n l = queenDiagonalA n (lineLen n l) := by
      funext i
      simp only [queenLineWeight, if_neg hrow]
    rw [hweight]
    simpa only [queenLineConstant, if_neg hrow] using
      (queen_diagonal_good n (lineLen n l) hn hL.1 hL.2)

end Chess278212

namespace Chess278212

noncomputable def bishop_weights_cancel (n x y : ℕ) (hn : 6 ≤ n) (hx : x < n) (hy : y < n) :
    bishopDiagonalA n (diagonalLength n x y) (diagonalPosition x y) +
      bishopDiagonalA n (diagonalLength n x (n - 1 - y))
        (diagonalPosition x (n - 1 - y)) = 0 := by
  simp only [bishopDiagonalA, endWeight, diagonalLength, diagonalPosition, min_def, max_def]
  split_ifs <;> omega

end Chess278212

namespace Chess278212

noncomputable def cornerWeight (x y : ℕ) : ℤ :=
  if (x = 1 ∧ 1 ≤ y ∧ y ≤ 3) ∨ (y = 1 ∧ 1 ≤ x ∧ x ≤ 3) then 2 else 0

noncomputable def cornerWeight_far (x y : ℕ) (hx : 4 ≤ x) : cornerWeight x y = 0 := by
  simp only [cornerWeight]
  split_ifs <;> omega

noncomputable def cornerWeight_far_right (x y : ℕ) (hy : 4 ≤ y) : cornerWeight x y = 0 := by
  simp only [cornerWeight]
  split_ifs <;> omega

noncomputable def cornerWeight_one (y : ℕ) (hy : 1 ≤ y) :
    cornerWeight 1 y = if y ≤ 3 then 2 else 0 := by
  by_cases h : y ≤ 3
  · simp [cornerWeight, hy, h]
  · have hyne : y ≠ 1 := by omega
    simp [cornerWeight, h, hyne]

noncomputable def cornerWeight_one_right (x : ℕ) (hx : 1 ≤ x) :
    cornerWeight x 1 = if x ≤ 3 then 2 else 0 := by
  by_cases h : x ≤ 3
  · simp [cornerWeight, hx, h]
  · have hxne : x ≠ 1 := by omega
    simp [cornerWeight, h, hxne]

noncomputable def diagonal_deep_zero (n x y : ℕ) (hn : 10 ≤ n)
    (hx0 : 2 ≤ x) (hx1 : x + 2 < n) (hy0 : 2 ≤ y) (hy1 : y + 2 < n) :
    queenDiagonalA n (diagonalLength n x y) (diagonalPosition x y) = 0 := by
  by_cases hxy : x ≤ y
  · simp only [queenDiagonalA, endWeight, diagonalLength, diagonalPosition,
      max_eq_right hxy, min_eq_left hxy]
    split_ifs <;> omega
  · have hyx : y ≤ x := by omega
    simp only [queenDiagonalA, endWeight, diagonalLength, diagonalPosition,
      max_eq_left hyx, min_eq_right hyx]
    split_ifs <;> omega

set_option maxHeartbeats 500000 in
noncomputable def diagonal_interior_sparse (n x y : ℕ) (hn : 10 ≤ n)
    (hx0 : 0 < x) (hx1 : x + 1 < n) (hy0 : 0 < y) (hy1 : y + 1 < n) :
    queenDiagonalA n (diagonalLength n x y) (diagonalPosition x y) =
      cornerWeight x y + cornerWeight (n - 1 - x) (n - 1 - y) -
        cornerWeight x (n - 1 - y) - cornerWeight (n - 1 - x) y := by
  by_cases hxone : x = 1
  · subst x
    have hy : 1 ≤ y := by omega
    have hyr : 1 ≤ n - 1 - y := by omega
    have hfar (z : ℕ) : cornerWeight (n - 1 - 1) z = 0 :=
      cornerWeight_far _ _ (by omega)
    simp only [diagonalLength, diagonalPosition, max_eq_right hy, min_eq_left hy,
      hfar, add_zero, sub_zero, cornerWeight_one y hy, cornerWeight_one _ hyr,
      queenDiagonalA, endWeight]
    norm_num
    split_ifs <;> omega
  by_cases hyone : y = 1
  · subst y
    have hx : 1 ≤ x := by omega
    have hxr : 1 ≤ n - 1 - x := by omega
    have hfar (z : ℕ) : cornerWeight z (n - 1 - 1) = 0 :=
      cornerWeight_far_right _ _ (by omega)
    simp only [diagonalLength, diagonalPosition, max_eq_left hx, min_eq_right hx,
      hfar, add_zero, sub_zero, cornerWeight_one_right x hx, cornerWeight_one_right _ hxr,
      queenDiagonalA, endWeight]
    norm_num
    split_ifs <;> omega
  by_cases hxlast : x + 2 = n
  · have heq : x = n - 2 := by omega
    subst x
    have hy : y ≤ n - 2 := by omega
    have hyr : 1 ≤ n - 1 - y := by omega
    have hy' : 1 ≤ y := by omega
    have hback : n - 1 - (n - 2) = 1 := by omega
    have hfar (z : ℕ) : cornerWeight (n - 2) z = 0 := cornerWeight_far _ _ (by omega)
    simp only [diagonalLength, diagonalPosition, max_eq_left hy, min_eq_right hy,
      hback, hfar, zero_add, sub_zero, cornerWeight_one y hy', cornerWeight_one _ hyr,
      queenDiagonalA, endWeight]
    norm_num
    split_ifs <;> omega
  by_cases hylast : y + 2 = n
  · have heq : y = n - 2 := by omega
    subst y
    have hx : x ≤ n - 2 := by omega
    have hxr : 1 ≤ n - 1 - x := by omega
    have hx' : 1 ≤ x := by omega
    have hback : n - 1 - (n - 2) = 1 := by omega
    have hfar (z : ℕ) : cornerWeight z (n - 2) = 0 := cornerWeight_far_right _ _ (by omega)
    simp only [diagonalLength, diagonalPosition, max_eq_right hx, min_eq_left hx,
      hback, hfar, zero_add, sub_zero, cornerWeight_one_right x hx', cornerWeight_one_right _ hxr,
      queenDiagonalA, endWeight]
    norm_num
    split_ifs <;> omega
  rw [diagonal_deep_zero n x y hn (by omega) (by omega) (by omega) (by omega)]
  have hxr : n - 1 - x ≠ 1 := by omega
  have hyr : n - 1 - y ≠ 1 := by omega
  simp [cornerWeight, hxone, hyone, hxr, hyr]

noncomputable def queen_interior_cancel (n x y : ℕ) (hn : 10 ≤ n)
    (hx0 : 0 < x) (hx1 : x + 1 < n) (hy0 : 0 < y) (hy1 : y + 1 < n) :
    queenRowWeight n x y + queenRowWeight n y x +
      queenDiagonalA n (diagonalLength n x y) (diagonalPosition x y) +
      queenDiagonalA n (diagonalLength n x (n - 1 - y))
        (diagonalPosition x (n - 1 - y)) = 0 := by
  have hr1 : queenRowWeight n x y = 0 := by
    simp only [queenRowWeight, queenInteriorA, endWeight]
    split_ifs <;> omega
  have hr2 : queenRowWeight n y x = 0 := by
    simp only [queenRowWeight, queenInteriorA, endWeight]
    split_ifs <;> omega
  have hy'0 : 0 < n - 1 - y := by omega
  have hy'1 : n - 1 - y + 1 < n := by omega
  have hyinv : n - 1 - (n - 1 - y) = y := by omega
  rw [hr1, hr2, diagonal_interior_sparse n x y hn hx0 hx1 hy0 hy1,
    diagonal_interior_sparse n x (n - 1 - y) hn hx0 hx1 hy'0 hy'1, hyinv]
  omega

end Chess278212

namespace Chess278212

noncomputable def queenGamma (n L : ℕ) : ℤ :=
  if L = 1 then 0 else if L = 2 then -2 else if L = 3 then -1 else
    if L = 4 ∨ L = 5 then 0 else if n ≤ L + 2 then 4 else 2

noncomputable def gamma_middle (n L : ℕ) (hL : 6 ≤ L) (hLn : L + 3 ≤ n) : queenGamma n L = 2 := by
  simp only [queenGamma]
  split_ifs <;> omega

noncomputable def gamma_long (n L : ℕ) (hL : 6 ≤ L) (hLn : n ≤ L + 2) : queenGamma n L = 4 := by
  simp only [queenGamma]
  split_ifs <;> omega

noncomputable def queen_diagonal_endpoint (n L i : ℕ) (hL : 1 ≤ L) (hi : i < L)
    (he : i = 0 ∨ i + 1 = L) : queenDiagonalA n L i = queenGamma n L := by
  simp only [queenDiagonalA, queenGamma, endWeight]
  split_ifs <;> omega

noncomputable def queen_gamma_balance (n y : ℕ) (hn : 10 ≤ n) (hy0 : 0 < y) (hy1 : y + 1 < n) :
    rowBeta n y + queenGamma n (y + 1) + queenGamma n (n - y) = 4 := by
  let d := min y (n - 1 - y)
  have hd0 : 1 ≤ d := by dsimp [d]; omega
  have hdA : d ≤ y := min_le_left _ _
  have hdB : d ≤ n - 1 - y := min_le_right _ _
  have hdHalf : 2 * d + 1 ≤ n := by omega
  have hsum : queenGamma n (y + 1) + queenGamma n (n - y) =
      queenGamma n (d + 1) + queenGamma n (n - d) := by
    by_cases h : y ≤ n - 1 - y
    · have heq : d = y := min_eq_left h
      simp only [heq]
    · have hr : n - 1 - y ≤ y := by omega
      have heq : d = n - 1 - y := min_eq_right hr
      have h1 : d + 1 = n - y := by omega
      have h2 : n - d = y + 1 := by omega
      rw [h1, h2]
      exact add_comm _ _
  have hb : rowBeta n y = if d = 1 then 2 else if d = 2 then 1 else
      if d = 3 ∨ d = 4 then 2 else 0 := rfl
  rw [add_assoc, hsum, hb]
  by_cases h1 : d = 1
  · rw [h1]
    have hg := gamma_long n (n - 1) (by omega) (by omega)
    rw [hg]
    norm_num [queenGamma]
  by_cases h2 : d = 2
  · rw [h2]
    have hg := gamma_long n (n - 2) (by omega) (by omega)
    rw [hg]
    norm_num [queenGamma]
  by_cases h3 : d = 3
  · rw [h3]
    have hg := gamma_middle n (n - 3) (by omega) (by omega)
    rw [hg]
    norm_num [queenGamma]
  by_cases h4 : d = 4
  · rw [h4]
    have hg := gamma_middle n (n - 4) (by omega) (by omega)
    rw [hg]
    norm_num [queenGamma]
  have hd5 : 5 ≤ d := by omega
  have hg1 := gamma_middle n (d + 1) (by omega) (by omega)
  have hg2 := gamma_middle n (n - d) (by omega) (by omega)
  simp only [if_neg h1, if_neg h2, if_neg (show ¬(d = 3 ∨ d = 4) by omega), hg1, hg2]
  norm_num

end Chess278212

namespace Chess278212

noncomputable def totalQueenWeight (n x y : ℕ) : ℤ :=
  queenRowWeight n x y + queenRowWeight n y x +
    queenDiagonalA n (diagonalLength n x y) (diagonalPosition x y) +
    queenDiagonalA n (diagonalLength n x (n - 1 - y))
      (diagonalPosition x (n - 1 - y))

noncomputable def queen_rows_boundary_pair (n b t : ℕ) (hb : b = 0 ∨ b + 1 = n) :
    queenRowWeight n b t + queenRowWeight n t b =
      if t = 0 ∨ t + 1 = n then -4 else -4 + rowBeta n t := by
  simp only [queenRowWeight, if_pos hb, queenBoundaryA, queenInteriorA, endWeight,
    if_pos hb]
  split_ifs <;> omega

noncomputable def gamma_first (n L : ℕ) (hL : 1 ≤ L) : queenDiagonalA n L 0 = queenGamma n L :=
  queen_diagonal_endpoint n L 0 hL (by omega) (Or.inl rfl)

noncomputable def gamma_last (n L i : ℕ) (hL : 1 ≤ L) (hi : i + 1 = L) :
    queenDiagonalA n L i = queenGamma n L :=
  queen_diagonal_endpoint n L i hL (by omega) (Or.inr hi)

noncomputable def queen_diags_zero (n t : ℕ) (ht : t < n) :
    queenDiagonalA n (diagonalLength n 0 t) (diagonalPosition 0 t) +
      queenDiagonalA n (diagonalLength n 0 (n - 1 - t)) (diagonalPosition 0 (n - 1 - t)) =
        queenGamma n (n - t) + queenGamma n (t + 1) := by
  have harg : n - (n - 1 - t) = t + 1 := by omega
  simp only [diagonalLength, diagonalPosition, Nat.zero_min, Nat.zero_max, Nat.add_zero, harg]
  rw [gamma_first n (n - t) (by omega), gamma_first n (t + 1) (by omega)]

noncomputable def queen_diags_last (n t : ℕ) (ht : t < n) :
    queenDiagonalA n (diagonalLength n (n - 1) t) (diagonalPosition (n - 1) t) +
      queenDiagonalA n (diagonalLength n (n - 1) (n - 1 - t))
        (diagonalPosition (n - 1) (n - 1 - t)) =
        queenGamma n (n - t) + queenGamma n (t + 1) := by
  have htN : t ≤ n - 1 := by omega
  have hrN : n - 1 - t ≤ n - 1 := by omega
  have hL1 : diagonalLength n (n - 1) t = t + 1 := by
    simp only [diagonalLength, max_eq_left htN, min_eq_right htN]
    omega
  have hL2 : diagonalLength n (n - 1) (n - 1 - t) = n - t := by
    simp only [diagonalLength, max_eq_left hrN, min_eq_right hrN]
    omega
  simp only [hL1, hL2, diagonalPosition, min_eq_right htN, min_eq_right hrN]
  rw [gamma_last n (t + 1) t (by omega) (by omega),
    gamma_last n (n - t) (n - 1 - t) (by omega) (by omega)]
  omega

noncomputable def queen_diags_zero_y (n t : ℕ) (ht : t < n) :
    queenDiagonalA n (diagonalLength n t 0) (diagonalPosition t 0) +
      queenDiagonalA n (diagonalLength n t (n - 1)) (diagonalPosition t (n - 1)) =
        queenGamma n (n - t) + queenGamma n (t + 1) := by
  have htN : t ≤ n - 1 := by omega
  have hL : diagonalLength n t (n - 1) = t + 1 := by
    simp only [diagonalLength, max_eq_right htN, min_eq_left htN]
    omega
  rw [hL]
  simp only [diagonalLength, diagonalPosition, Nat.min_zero, Nat.max_zero,
    Nat.add_zero, min_eq_left htN]
  rw [gamma_first n (n - t) (by omega), gamma_last n (t + 1) t (by omega) (by omega)]

noncomputable def queen_diags_last_y (n t : ℕ) (ht : t < n) :
    queenDiagonalA n (diagonalLength n t (n - 1)) (diagonalPosition t (n - 1)) +
      queenDiagonalA n (diagonalLength n t 0) (diagonalPosition t 0) =
        queenGamma n (n - t) + queenGamma n (t + 1) := by
  have h := queen_diags_zero_y n t ht
  omega

noncomputable def queen_edge_total (n t : ℕ) (hn : 10 ≤ n) (ht : t < n) :
    (if t = 0 ∨ t + 1 = n then (-4 : ℤ) else -4 + rowBeta n t) +
      queenGamma n (n - t) + queenGamma n (t + 1) = 0 := by
  have hmain := gamma_long n n (by omega) (by omega)
  by_cases h0 : t = 0
  · subst t
    have hB : (0 : ℕ) = 0 ∨ 0 + 1 = n := Or.inl rfl
    simp only [Nat.sub_zero, if_pos hB, hmain]
    norm_num [queenGamma]
  by_cases h1 : t + 1 = n
  · have harg : n - t = 1 := by omega
    have hB : t = 0 ∨ t + 1 = n := Or.inr h1
    simp only [harg, h1, if_pos hB, hmain]
    norm_num [queenGamma]
  have hb := queen_gamma_balance n t hn (by omega) (by omega)
  rw [if_neg (show ¬(t = 0 ∨ t + 1 = n) by omega)]
  omega

noncomputable def queen_boundary_zero (n y : ℕ) (hn : 10 ≤ n) (hy : y < n) :
    totalQueenWeight n 0 y = 0 := by
  have hr := queen_rows_boundary_pair n 0 y (Or.inl rfl)
  have hd := queen_diags_zero n y hy
  have he := queen_edge_total n y hn hy
  simp only [totalQueenWeight]
  omega

noncomputable def queen_boundary_last (n y : ℕ) (hn : 10 ≤ n) (hy : y < n) :
    totalQueenWeight n (n - 1) y = 0 := by
  have hr := queen_rows_boundary_pair n (n - 1) y (Or.inr (by omega))
  have hd := queen_diags_last n y hy
  have he := queen_edge_total n y hn hy
  simp only [totalQueenWeight]
  omega

noncomputable def queen_boundary_zero_y (n x : ℕ) (hn : 10 ≤ n) (hx : x < n) :
    totalQueenWeight n x 0 = 0 := by
  have hr := queen_rows_boundary_pair n 0 x (Or.inl rfl)
  have hd := queen_diags_zero_y n x hx
  have he := queen_edge_total n x hn hx
  simp only [totalQueenWeight, Nat.sub_zero]
  omega

noncomputable def queen_boundary_last_y (n x : ℕ) (hn : 10 ≤ n) (hx : x < n) :
    totalQueenWeight n x (n - 1) = 0 := by
  have hr := queen_rows_boundary_pair n (n - 1) x (Or.inr (by omega))
  have hd := queen_diags_last_y n x hx
  have he := queen_edge_total n x hn hx
  have harg : n - 1 - (n - 1) = 0 := by omega
  simp only [totalQueenWeight, harg]
  omega

end Chess278212

namespace Chess278212

noncomputable def queen_weights_cancel (n x y : ℕ) (hn : 10 ≤ n) (hx : x < n) (hy : y < n) :
    queenRowWeight n x y + queenRowWeight n y x +
      queenDiagonalA n (diagonalLength n x y) (diagonalPosition x y) +
      queenDiagonalA n (diagonalLength n x (n - 1 - y))
        (diagonalPosition x (n - 1 - y)) = 0 := by
  by_cases hx0 : x = 0
  · subst x
    exact queen_boundary_zero n y hn hy
  by_cases hx1 : x + 1 = n
  · have heq : x = n - 1 := by omega
    subst x
    exact queen_boundary_last n y hn hy
  by_cases hy0 : y = 0
  · subst y
    exact queen_boundary_zero_y n x hn hx
  by_cases hy1 : y + 1 = n
  · have heq : y = n - 1 := by omega
    subst y
    exact queen_boundary_last_y n x hn hx
  exact queen_interior_cancel n x y hn (by omega) (by omega) (by omega) (by omega)

end Chess278212

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def diagonal_family_no_row (n f : ℕ) (hf : f = 2 ∨ f = 3) (l : ℕ × ℕ)
    (hl : l ∈ familyKeys n f) : ¬(l.1 = 0 ∨ l.1 = 1) := by
  rcases l with ⟨k, d⟩
  rcases hf with rfl | rfl <;> norm_num [familyKeys] at hl <;> omega

noncomputable def bishop_selected_fall (n x y : ℕ) (hx : x < n) (hy : y < n) :
    bishopLineWeight n (chosenKey n 2 ((x : ℤ), (y : ℤ)))
      (chosenPosition n 2 ((x : ℤ), (y : ℤ))) =
        bishopDiagonalA n (diagonalLength n x y) (diagonalPosition x y) := by
  simp only [bishopLineWeight, chosen_fall_length n x y hx hy, chosen_fall_position]

noncomputable def bishop_selected_rise (n x y : ℕ) (hx : x < n) (hy : y < n) :
    bishopLineWeight n (chosenKey n 3 ((x : ℤ), (y : ℤ)))
      (chosenPosition n 3 ((x : ℤ), (y : ℤ))) =
        bishopDiagonalA n (diagonalLength n x (n - 1 - y)) (diagonalPosition x (n - 1 - y)) := by
  simp only [bishopLineWeight, chosen_rise_length n x y hx hy, chosen_rise_position n x y hy]

noncomputable def queen_selected_row (n x y : ℕ) :
    queenLineWeight n (chosenKey n 0 ((x : ℤ), (y : ℤ)))
      (chosenPosition n 0 ((x : ℤ), (y : ℤ))) = queenRowWeight n x y := by
  simp [queenLineWeight, chosenKey, chosenPosition]

noncomputable def queen_selected_column (n x y : ℕ) :
    queenLineWeight n (chosenKey n 1 ((x : ℤ), (y : ℤ)))
      (chosenPosition n 1 ((x : ℤ), (y : ℤ))) = queenRowWeight n y x := by
  simp [queenLineWeight, chosenKey, chosenPosition]

noncomputable def queen_selected_fall (n x y : ℕ) (hx : x < n) (hy : y < n) :
    queenLineWeight n (chosenKey n 2 ((x : ℤ), (y : ℤ)))
      (chosenPosition n 2 ((x : ℤ), (y : ℤ))) =
        queenDiagonalA n (diagonalLength n x y) (diagonalPosition x y) := by
  have hp : ((x : ℤ), (y : ℤ)) ∈ board n := by simp [board, hx, hy]
  have hkey := (family_cover n 2 (by omega) (by omega) _ hp).1
  have hrow := diagonal_family_no_row n 2 (Or.inl rfl) _ hkey
  simp only [queenLineWeight, if_neg hrow, chosen_fall_length n x y hx hy, chosen_fall_position]

noncomputable def queen_selected_rise (n x y : ℕ) (hx : x < n) (hy : y < n) :
    queenLineWeight n (chosenKey n 3 ((x : ℤ), (y : ℤ)))
      (chosenPosition n 3 ((x : ℤ), (y : ℤ))) =
        queenDiagonalA n (diagonalLength n x (n - 1 - y)) (diagonalPosition x (n - 1 - y)) := by
  have hp : ((x : ℤ), (y : ℤ)) ∈ board n := by simp [board, hx, hy]
  have hkey := (family_cover n 3 (by omega) (by omega) _ hp).1
  have hrow := diagonal_family_no_row n 3 (Or.inr rfl) _ hkey
  simp only [queenLineWeight, if_neg hrow, chosen_rise_length n x y hx hy, chosen_rise_position n x y hy]

noncomputable def bishop_system_cancel (n : ℕ) (hn : 6 ≤ n) (p : ℤ × ℤ) (hp : p ∈ board n) :
    (∑ z ∈ systemKeys n {2, 3}, ∑ j ∈ range (systemLen n z),
      if systemPoint n z j = p then bishopLineWeight n z.2 j else 0) = 0 := by
  have hpB := hp
  rw [Chess278212Root.board_eq_image n] at hp
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hp
  have hx := mem_range.mp (mem_product.mp hxy).1
  have hy := mem_range.mp (mem_product.mp hxy).2
  calc
    _ = ∑ f ∈ ({2, 3} : Finset ℕ), bishopLineWeight n
        (chosenKey n f ((x : ℤ), (y : ℤ))) (chosenPosition n f ((x : ℤ), (y : ℤ))) := by
      simp only [systemKeys, systemLen, systemPoint, sum_sigma]
      apply sum_congr rfl
      intro f hf
      have hf' : f = 2 ∨ f = 3 := by simpa only [mem_insert, mem_singleton] using hf
      exact family_weight_sum n f (by omega) (by omega) _ hpB (bishopLineWeight n)
    _ = 0 := by
      norm_num
      simp only [bishop_selected_fall n x y hx hy, bishop_selected_rise n x y hx hy]
      exact bishop_weights_cancel n x y hn hx hy

noncomputable def queen_system_cancel (n : ℕ) (hn : 10 ≤ n) (p : ℤ × ℤ) (hp : p ∈ board n) :
    (∑ z ∈ systemKeys n (range 4), ∑ j ∈ range (systemLen n z),
      if systemPoint n z j = p then queenLineWeight n z.2 j else 0) = 0 := by
  have hpB := hp
  rw [Chess278212Root.board_eq_image n] at hp
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hp
  have hx := mem_range.mp (mem_product.mp hxy).1
  have hy := mem_range.mp (mem_product.mp hxy).2
  calc
    _ = ∑ f ∈ range 4, queenLineWeight n
        (chosenKey n f ((x : ℤ), (y : ℤ))) (chosenPosition n f ((x : ℤ), (y : ℤ))) := by
      simp only [systemKeys, systemLen, systemPoint, sum_sigma]
      apply sum_congr rfl
      intro f hf
      exact family_weight_sum n f (by omega) (mem_range.mp hf) _ hpB (queenLineWeight n)
    _ = 0 := by
      norm_num [sum_range_succ]
      simp only [queen_selected_row, queen_selected_column,
        queen_selected_fall n x y hx hy, queen_selected_rise n x y hx hy]
      exact queen_weights_cancel n x y hn hx hy

end Chess278212

namespace Chess278212

open Finset

noncomputable def reversed_lengths_sum (n : ℕ) (C : ℕ → ℤ) :
    (∑ d ∈ range (n - 1), C (n - 1 - d)) = ∑ i ∈ range (n - 1), C (i + 1) := by
  calc
    _ = ∑ d ∈ range (n - 1), C ((n - 1 - 1 - d) + 1) := by
      apply sum_congr rfl
      intro d hd
      have hd' := mem_range.mp hd
      apply congrArg C
      omega
    _ = _ := sum_range_reflect (fun i => C (i + 1)) (n - 1)

noncomputable def diagonal_family_constant (n f : ℕ) (hf : f = 2 ∨ f = 3) (C : ℕ → ℤ) :
    (∑ l ∈ familyKeys n f, C (lineLen n l)) =
      C n + 2 * ∑ i ∈ range (n - 1), C (i + 1) := by
  rcases hf with rfl | rfl
  · have hd : Disjoint (({2} : Finset ℕ) ×ˢ ({0} : Finset ℕ))
        (({3, 4} : Finset ℕ) ×ˢ range (n - 1)) :=
      disjoint_product.mpr (Or.inl (by decide))
    norm_num [familyKeys, sum_union hd, sum_product, lineLen]
    simp only [reversed_lengths_sum]
    ring
  · have hd : Disjoint (({5} : Finset ℕ) ×ˢ ({0} : Finset ℕ))
        (({6, 7} : Finset ℕ) ×ˢ range (n - 1)) :=
      disjoint_product.mpr (Or.inl (by decide))
    norm_num [familyKeys, sum_union hd, sum_product, lineLen]
    simp only [reversed_lengths_sum]
    ring

noncomputable def queen_row_family_constants (n f : ℕ) (hf : f = 0 ∨ f = 1) :
    (∑ l ∈ familyKeys n f, queenLineConstant n l) =
      ∑ i ∈ range n, queenRowConstant n i := by
  rcases hf with rfl | rfl <;> simp [familyKeys, sum_product, queenLineConstant]

noncomputable def queen_diagonal_family_constants (n f : ℕ) (hf : f = 2 ∨ f = 3) :
    (∑ l ∈ familyKeys n f, queenLineConstant n l) =
      queenDiagonalC n n + 2 * ∑ i ∈ range (n - 1), queenDiagonalC n (i + 1) := by
  calc
    _ = ∑ l ∈ familyKeys n f, queenDiagonalC n (lineLen n l) := by
      apply sum_congr rfl
      intro l hl
      have hrow : ¬(l.1 = 0 ∨ l.1 = 1) := by
        rcases l with ⟨k, d⟩
        rcases hf with rfl | rfl <;> norm_num [familyKeys] at hl <;> omega
      simp only [queenLineConstant, if_neg hrow]
    _ = _ := diagonal_family_constant n f hf (queenDiagonalC n)

noncomputable def bishop_system_constants (n : ℕ) (hn : 6 ≤ n) :
    (∑ z ∈ systemKeys n {2, 3}, bishopLineConstant n z.2) = 4 * ((n : ℤ) - 2) ^ 2 := by
  calc
    _ = 4 * (∑ i ∈ range (n - 1), bishopDiagonalC n (i + 1)) + 2 * bishopDiagonalC n n := by
      simp only [systemKeys, sum_sigma, bishopLineConstant]
      norm_num
      rw [diagonal_family_constant n 2 (Or.inl rfl) (bishopDiagonalC n),
        diagonal_family_constant n 3 (Or.inr rfl) (bishopDiagonalC n)]
      ring
    _ = _ := bishop_total_constants n hn

noncomputable def queen_system_constants (n : ℕ) (hn : 10 ≤ n) :
    (∑ z ∈ systemKeys n (range 4), queenLineConstant n z.2) = 16 * ((n : ℤ) - 2) ^ 2 := by
  calc
    _ = 2 * (∑ i ∈ range n, queenRowConstant n i) +
        4 * (∑ i ∈ range (n - 1), queenDiagonalC n (i + 1)) + 2 * queenDiagonalC n n := by
      simp only [systemKeys, sum_sigma]
      norm_num [sum_range_succ]
      rw [queen_row_family_constants n 0 (Or.inl rfl),
        queen_row_family_constants n 1 (Or.inr rfl),
        queen_diagonal_family_constants n 2 (Or.inl rfl),
        queen_diagonal_family_constants n 3 (Or.inr rfl)]
      ring
    _ = _ := queen_total_constants n hn

end Chess278212

namespace Chess278212Root

open Finset OMA.S_oeis_a278212

noncomputable def interior (n : ℕ) : Finset (ℤ × ℤ) :=
  Ioo (0 : ℤ) ((n : ℤ) - 1) ×ˢ Ioo (0 : ℤ) ((n : ℤ) - 1)

noncomputable def border (n : ℕ) : Finset (ℤ × ℤ) := board n \ interior n

noncomputable def entryDistance (n : ℕ) (d t : ℤ × ℤ) : ℤ :=
  min (if d.1 = 1 then t.1 else if d.1 = -1 then (n : ℤ) - 1 - t.1 else n)
    (if d.2 = 1 then t.2 else if d.2 = -1 then (n : ℤ) - 1 - t.2 else n)

noncomputable def entrySource (n : ℕ) (d t : ℤ × ℤ) : ℤ × ℤ :=
  (t.1 - entryDistance n d t * d.1, t.2 - entryDistance n d t * d.2)

noncomputable def entry_target (n : ℕ) (d t : ℤ × ℤ) :
    ((entrySource n d t).1 + entryDistance n d t * d.1,
      (entrySource n d t).2 + entryDistance n d t * d.2) = t := by
  apply Prod.ext <;> simp only [entrySource, Prod.fst, Prod.snd] <;> omega

noncomputable def interior_subset_board (n : ℕ) : interior n ⊆ board n := by
  intro p hp
  simp only [interior, mem_product, mem_Ioo] at hp
  simp only [board, mem_product, mem_Ico]
  omega

noncomputable def border_subset_board (n : ℕ) : border n ⊆ board n := sdiff_subset

set_option maxHeartbeats 1000000 in
noncomputable def entry_valid (n : ℕ) (hn : 3 ≤ n) (d t : ℤ × ℤ)
    (ht : t ∈ interior n) (hd : d ∈ queenDirs) :
    entrySource n d t ∈ border n ∧ entryDistance n d t ∈ Icc (1 : ℤ) n ∧
      ∀ j ∈ Icc (1 : ℤ) (entryDistance n d t),
        ((entrySource n d t).1 + j * d.1, (entrySource n d t).2 + j * d.2) ∈ interior n := by
  have ht' := ht
  simp only [interior, mem_product, mem_Ioo] at ht'
  simp only [queenDirs, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [entrySource, entryDistance, border, board, interior,
      mem_sdiff, mem_product, mem_Ico, mem_Ioo, mem_Icc]
  all_goals
    simp only [min_def]
    split_ifs <;> refine ⟨?_, ?_, ?_⟩
    all_goals first | omega | (intro j hj; omega)

end Chess278212Root

namespace Chess278212Root

open Finset OMA.S_oeis_a278212

abbrev MoveTriple := Sigma fun _ : ℤ × ℤ => Sigma fun _ : ℤ × ℤ => ℤ

noncomputable def entryMove (n : ℕ) (a : (ℤ × ℤ) × (ℤ × ℤ)) : MoveTriple :=
  ⟨entrySource n a.2 a.1, ⟨a.2, entryDistance n a.2 a.1⟩⟩

noncomputable def moveTarget (m : MoveTriple) : ℤ × ℤ :=
  (m.1.1 + m.2.2 * m.2.1.1, m.1.2 + m.2.2 * m.2.1.2)

noncomputable def entryMove_target (n : ℕ) (a : (ℤ × ℤ) × (ℤ × ℤ)) :
    moveTarget (entryMove n a) = a.1 := entry_target n a.2 a.1

noncomputable def entryMove_injective (n : ℕ) : Function.Injective (entryMove n) := by
  intro a b hab
  have hd := congrArg (fun z : MoveTriple => z.2.1) hab
  change a.2 = b.2 at hd
  have ht := congrArg moveTarget hab
  simp only [entryMove_target] at ht
  exact Prod.ext ht hd

noncomputable def entryMove_mem (n : ℕ) (hn : 3 ≤ n) (dirs : Finset (ℤ × ℤ))
    (hdirs : dirs ⊆ queenDirs) (a : (ℤ × ℤ) × (ℤ × ℤ))
    (ha : a ∈ interior n ×ˢ dirs) : entryMove n a ∈ moveSet dirs n (border n) := by
  obtain ⟨ht, hd⟩ := mem_product.mp ha
  obtain ⟨hsource, hk, hinner⟩ := entry_valid n hn a.2 a.1 ht (hdirs hd)
  refine mem_sigma.mpr ⟨hsource, mem_sigma.mpr ⟨hd, mem_filter.mpr ⟨hk, ?_, ?_⟩⟩⟩
  · change ((entrySource n a.2 a.1).1 + entryDistance n a.2 a.1 * a.2.1,
        (entrySource n a.2 a.1).2 + entryDistance n a.2 a.1 * a.2.2) ∈ board n
    rw [entry_target]
    exact interior_subset_board n ht
  · intro j hj hbad
    exact (mem_sdiff.mp hbad).2 (hinner j hj)

noncomputable def interior_card (n : ℕ) : (interior n).card = (n - 2) ^ 2 := by
  simp only [interior, card_product, Int.card_Ioo, sub_zero]
  have hcast : ((n : ℤ) - 1 - 1).toNat = n - 2 := by omega
  simp only [hcast, pow_two]

noncomputable def border_lower (n : ℕ) (hn : 3 ≤ n) (dirs : Finset (ℤ × ℤ)) (hdirs : dirs ⊆ queenDirs) :
    dirs.card * (n - 2) ^ 2 ≤ maxMoves dirs n := by
  have hcard : (interior n ×ˢ dirs).card ≤ (moveSet dirs n (border n)).card :=
    card_le_card_of_injOn (entryMove n) (fun a ha => entryMove_mem n hn dirs hdirs a ha)
      (entryMove_injective n).injOn
  rw [card_product, card_moveSet] at hcard
  calc
    _ = (interior n).card * dirs.card := by rw [interior_card]; exact mul_comm _ _
    _ ≤ moves dirs n (border n) := hcard
    _ ≤ _ := le_max_of_subset dirs n (border n) (border_subset_board n)

noncomputable def bishop_lower_large (n : ℕ) (hn : 3 ≤ n) : 4 * (n - 2) ^ 2 ≤ a n := by
  have hcard : bishopDirs.card = 4 := by decide
  have hsubset : bishopDirs ⊆ queenDirs := by decide
  simpa only [a, hcard] using border_lower n hn bishopDirs hsubset

noncomputable def queen_lower_large (n : ℕ) (hn : 3 ≤ n) : 8 * (n - 2) ^ 2 ≤ q n := by
  have hcard : queenDirs.card = 8 := by decide
  simpa only [q, hcard] using border_lower n hn queenDirs (by intro p hp; exact hp)

end Chess278212Root

namespace Chess278212

open Finset OMA.S_oeis_a278212

noncomputable def bishop_placement_upper (n : ℕ) (hn : 6 ≤ n)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) : moves bishopDirs n S ≤ 4 * (n - 2) ^ 2 := by
  have hlocal (z : FamilyIndex) (hz : z ∈ systemKeys n {2, 3}) :
      (1 : ℤ) * lineScore (systemLen n z) (linePlacement (systemLen n z) (systemPoint n z) S) ≤
        bishopLineConstant n z.2 + ∑ j ∈ linePlacement (systemLen n z) (systemPoint n z) S,
          bishopLineWeight n z.2 j := by
    have hz' := mem_sigma.mp hz
    have hf : z.1 = 2 ∨ z.1 = 3 := by simpa only [mem_insert, mem_singleton] using hz'.1
    have hkey := family_subset_keys n z.1 (by omega) hz'.2
    exact GoodLine.bound_placement (systemLen n z) 1 (bishopLineConstant n z.2)
      (bishopLineWeight n z.2) (systemPoint n z) S (bishop_line_good n z.2 hn hkey) (by decide)
  have hcert := profile_bound (systemKeys n {2, 3}) (systemLen n) (systemPoint n)
    (fun z => bishopLineWeight n z.2) (fun z => bishopLineConstant n z.2) 1 S hlocal
    (fun p hp => bishop_system_cancel n hn p (hS hp))
  have hprofile :
      (∑ z ∈ systemKeys n {2, 3}, lineScore (systemLen n z)
        (linePlacement (systemLen n z) (systemPoint n z) S)) = (moves bishopDirs n S : ℤ) := by
    change (∑ z ∈ ({2, 3} : Finset ℕ).sigma (familyKeys n),
      lineScore (lineLen n z.2)
        (linePlacement (lineLen n z.2) (fun j : ℕ => linePoint n z.2 j) S)) = _
    rw [sum_sigma]
    exact (bishop_moves_profiles n (by omega) S hS).symm
  rw [hprofile, one_mul, bishop_system_constants n hn] at hcert
  have hcast : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
  rw [hcast] at hcert
  exact_mod_cast hcert

noncomputable def queen_placement_upper (n : ℕ) (hn : 10 ≤ n)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) : moves queenDirs n S ≤ 8 * (n - 2) ^ 2 := by
  have hlocal (z : FamilyIndex) (hz : z ∈ systemKeys n (range 4)) :
      (2 : ℤ) * lineScore (systemLen n z) (linePlacement (systemLen n z) (systemPoint n z) S) ≤
        queenLineConstant n z.2 + ∑ j ∈ linePlacement (systemLen n z) (systemPoint n z) S,
          queenLineWeight n z.2 j := by
    have hz' := mem_sigma.mp hz
    have hf := mem_range.mp hz'.1
    have hkey := family_subset_keys n z.1 hf hz'.2
    exact GoodLine.bound_placement (systemLen n z) 2 (queenLineConstant n z.2)
      (queenLineWeight n z.2) (systemPoint n z) S (queen_line_good n z.2 hn hkey) (by decide)
  have hcert := profile_bound (systemKeys n (range 4)) (systemLen n) (systemPoint n)
    (fun z => queenLineWeight n z.2) (fun z => queenLineConstant n z.2) 2 S hlocal
    (fun p hp => queen_system_cancel n hn p (hS hp))
  have hprofile :
      (∑ z ∈ systemKeys n (range 4), lineScore (systemLen n z)
        (linePlacement (systemLen n z) (systemPoint n z) S)) = (moves queenDirs n S : ℤ) := by
    change (∑ z ∈ (range 4).sigma (familyKeys n),
      lineScore (lineLen n z.2)
        (linePlacement (lineLen n z.2) (fun j : ℕ => linePoint n z.2 j) S)) = _
    rw [sum_sigma]
    exact (queen_moves_profiles n (by omega) S hS).symm
  rw [hprofile, queen_system_constants n hn] at hcert
  have hq : (moves queenDirs n S : ℤ) ≤ 8 * ((n : ℤ) - 2) ^ 2 := by linarith
  have hcast : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
  rw [hcast] at hq
  exact_mod_cast hq

noncomputable def bishop_upper_large (n : ℕ) (hn : 6 ≤ n) : a n ≤ 4 * (n - 2) ^ 2 := by
  exact (Chess278212Root.max_le_iff bishopDirs n _).mpr (fun S hS => bishop_placement_upper n hn S hS)

noncomputable def queen_upper_large (n : ℕ) (hn : 10 ≤ n) : q n ≤ 8 * (n - 2) ^ 2 := by
  exact (Chess278212Root.max_le_iff queenDirs n _).mpr (fun S hS => queen_placement_upper n hn S hS)

noncomputable def large_solution (n : ℕ) (hn : 10 ≤ n) : a n = q n / 2 := by
  have ha : a n = 4 * (n - 2) ^ 2 :=
    le_antisymm (bishop_upper_large n (by omega)) (Chess278212Root.bishop_lower_large n (by omega))
  have hq : q n = 8 * (n - 2) ^ 2 :=
    le_antisymm (queen_upper_large n hn) (Chess278212Root.queen_lower_large n (by omega))
  rw [ha, hq]
  omega

end Chess278212

namespace Chess278212Root

open Finset OMA.S_oeis_a278212 Chess278212

noncomputable def profile_lower (n : ℕ) (queen : Bool) (hn : 1 ≤ n)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) (v : ℕ)
    (hv : (v : ℤ) ≤ ∑ z ∈ systemKeys n (pieceFamilies queen),
      lineScore (systemLen n z) (linePlacement (systemLen n z) (systemPoint n z) S)) :
    v ≤ maxMoves (pieceDirections queen) n := by
  rw [← selected_moves_profiles n queen hn S hS] at hv
  have hm : v ≤ moves (pieceDirections queen) n S := by exact_mod_cast hv
  exact hm.trans (le_max_of_subset (pieceDirections queen) n S hS)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def bishop_lower_1 : 0 ≤ a 1 := by
  let S : Finset (ℤ × ℤ) := {(0, 0)}
  have hS : S ⊆ board 1 := by
    rw [board_eq_image 1]
    decide
  change 0 ≤ maxMoves (pieceDirections false) 1
  exact profile_lower 1 false (by decide) S hS 0 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def queen_lower_1 : 0 ≤ q 1 := by
  let S : Finset (ℤ × ℤ) := {(0, 0)}
  have hS : S ⊆ board 1 := by
    rw [board_eq_image 1]
    decide
  change 0 ≤ maxMoves (pieceDirections true) 1
  exact profile_lower 1 true (by decide) S hS 0 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def bishop_lower_2 : 2 ≤ a 2 := by
  let S : Finset (ℤ × ℤ) := {(0, 1), (1, 1)}
  have hS : S ⊆ board 2 := by
    rw [board_eq_image 2]
    decide
  change 2 ≤ maxMoves (pieceDirections false) 2
  exact profile_lower 2 false (by decide) S hS 2 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def queen_lower_2 : 4 ≤ q 2 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
  have hS : S ⊆ board 2 := by
    rw [board_eq_image 2]
    decide
  change 4 ≤ maxMoves (pieceDirections true) 2
  exact profile_lower 2 true (by decide) S hS 4 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def bishop_lower_3 : 8 ≤ a 3 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (2, 1)}
  have hS : S ⊆ board 3 := by
    rw [board_eq_image 3]
    decide
  change 8 ≤ maxMoves (pieceDirections false) 3
  exact profile_lower 3 false (by decide) S hS 8 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def queen_lower_3 : 17 ≤ q 3 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (0, 2), (1, 0), (2, 1)}
  have hS : S ⊆ board 3 := by
    rw [board_eq_image 3]
    decide
  change 17 ≤ maxMoves (pieceDirections true) 3
  exact profile_lower 3 true (by decide) S hS 17 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def bishop_lower_4 : 20 ≤ a 4 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (0, 2), (0, 3), (1, 0), (2, 3), (3, 0), (3, 1), (3, 3)}
  have hS : S ⊆ board 4 := by
    rw [board_eq_image 4]
    decide
  change 20 ≤ maxMoves (pieceDirections false) 4
  exact profile_lower 4 false (by decide) S hS 20 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def queen_lower_4 : 40 ≤ q 4 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (0, 2), (0, 3), (1, 0), (2, 3), (3, 1)}
  have hS : S ⊆ board 4 := by
    rw [board_eq_image 4]
    decide
  change 40 ≤ maxMoves (pieceDirections true) 4
  exact profile_lower 4 true (by decide) S hS 40 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def bishop_lower_5 : 38 ≤ a 5 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (0, 4), (1, 4), (2, 0), (2, 1), (3, 4), (4, 0), (4, 1), (4, 2), (4, 4)}
  have hS : S ⊆ board 5 := by
    rw [board_eq_image 5]
    decide
  change 38 ≤ maxMoves (pieceDirections false) 5
  exact profile_lower 5 false (by decide) S hS 38 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
noncomputable def queen_lower_5 : 76 ≤ q 5 := by
  let S : Finset (ℤ × ℤ) := {(0, 1), (0, 2), (0, 3), (1, 0), (1, 4), (2, 2), (3, 0), (3, 4), (4, 1), (4, 2), (4, 3)}
  have hS : S ⊆ board 5 := by
    rw [board_eq_image 5]
    decide
  change 76 ≤ maxMoves (pieceDirections true) 5
  exact profile_lower 5 true (by decide) S hS 76 (by decide)

end Chess278212Root

namespace Chess278212

open OMA.S_oeis_a278212

noncomputable def finite_solution_1 : a 1 = q 1 / 2 := by
  have haL := Chess278212Root.bishop_lower_1
  have haU := finite_bishop_upper_1
  have hqL := Chess278212Root.queen_lower_1
  have hqU := finite_queen_upper_1
  omega

noncomputable def finite_solution_2 : a 2 = q 2 / 2 := by
  have haL := Chess278212Root.bishop_lower_2
  have haU := finite_bishop_upper_2
  have hqL := Chess278212Root.queen_lower_2
  have hqU := finite_queen_upper_2
  omega

noncomputable def finite_solution_3 : a 3 = q 3 / 2 := by
  have haL := Chess278212Root.bishop_lower_3
  have haU := finite_bishop_upper_3
  have hqL := Chess278212Root.queen_lower_3
  have hqU := finite_queen_upper_3
  omega

noncomputable def finite_solution_4 : a 4 = q 4 / 2 := by
  have haL := Chess278212Root.bishop_lower_4
  have haU := finite_bishop_upper_4
  have hqL := Chess278212Root.queen_lower_4
  have hqU := finite_queen_upper_4
  omega

noncomputable def finite_solution_5 : a 5 = q 5 / 2 := by
  have haL := Chess278212Root.bishop_lower_5
  have haU := finite_bishop_upper_5
  have hqL := Chess278212Root.queen_lower_5
  have hqU := finite_queen_upper_5
  omega

noncomputable def finite_solution_6 : a 6 = q 6 / 2 := by
  have haL : 64 ≤ a 6 := by
    simpa only [show 4 * (6 - 2) ^ 2 = (64 : ℕ) by decide] using
      Chess278212Root.bishop_lower_large 6 (by decide)
  have haU : a 6 ≤ 64 := by
    simpa only [show 4 * (6 - 2) ^ 2 = (64 : ℕ) by decide] using
      bishop_upper_large 6 (by decide)
  have hqL : 128 ≤ q 6 := by
    simpa only [show 8 * (6 - 2) ^ 2 = (128 : ℕ) by decide] using
      Chess278212Root.queen_lower_large 6 (by decide)
  have hqU := finite_queen_upper_6
  omega

noncomputable def finite_solution_7 : a 7 = q 7 / 2 := by
  have haL : 100 ≤ a 7 := by
    simpa only [show 4 * (7 - 2) ^ 2 = (100 : ℕ) by decide] using
      Chess278212Root.bishop_lower_large 7 (by decide)
  have haU : a 7 ≤ 100 := by
    simpa only [show 4 * (7 - 2) ^ 2 = (100 : ℕ) by decide] using
      bishop_upper_large 7 (by decide)
  have hqL : 200 ≤ q 7 := by
    simpa only [show 8 * (7 - 2) ^ 2 = (200 : ℕ) by decide] using
      Chess278212Root.queen_lower_large 7 (by decide)
  have hqU := finite_queen_upper_7
  omega

noncomputable def finite_solution_8 : a 8 = q 8 / 2 := by
  have haL : 144 ≤ a 8 := by
    simpa only [show 4 * (8 - 2) ^ 2 = (144 : ℕ) by decide] using
      Chess278212Root.bishop_lower_large 8 (by decide)
  have haU : a 8 ≤ 144 := by
    simpa only [show 4 * (8 - 2) ^ 2 = (144 : ℕ) by decide] using
      bishop_upper_large 8 (by decide)
  have hqL : 288 ≤ q 8 := by
    simpa only [show 8 * (8 - 2) ^ 2 = (288 : ℕ) by decide] using
      Chess278212Root.queen_lower_large 8 (by decide)
  have hqU := finite_queen_upper_8
  omega

noncomputable def finite_solution_9 : a 9 = q 9 / 2 := by
  have haL : 196 ≤ a 9 := by
    simpa only [show 4 * (9 - 2) ^ 2 = (196 : ℕ) by decide] using
      Chess278212Root.bishop_lower_large 9 (by decide)
  have haU : a 9 ≤ 196 := by
    simpa only [show 4 * (9 - 2) ^ 2 = (196 : ℕ) by decide] using
      bishop_upper_large 9 (by decide)
  have hqL : 392 ≤ q 9 := by
    simpa only [show 8 * (9 - 2) ^ 2 = (392 : ℕ) by decide] using
      Chess278212Root.queen_lower_large 9 (by decide)
  have hqU := finite_queen_upper_9
  omega

noncomputable def root_solution : ∀ n : ℕ, 1 ≤ n → a n = q n / 2 := by
  intro n hn
  by_cases hlarge : 10 ≤ n
  · exact large_solution n hlarge
  have hsmall : n ≤ 9 := by omega
  interval_cases n
  · exact finite_solution_1
  · exact finite_solution_2
  · exact finite_solution_3
  · exact finite_solution_4
  · exact finite_solution_5
  · exact finite_solution_6
  · exact finite_solution_7
  · exact finite_solution_8
  · exact finite_solution_9


end Chess278212

theorem OMA.solution : type_of% @OMA.S_oeis_a278212.main := by
  exact Chess278212.root_solution

end
