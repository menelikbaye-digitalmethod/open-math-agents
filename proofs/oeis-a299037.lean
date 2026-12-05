import OMAStatements.S_oeis_a299037

-- Problem: A299037: a(n) is the number of rooted binary trees with minimal Sackin index and n leaves.
-- Upstream: formal-conjectures statements/oeis-a299037.lean:0 (declaration OMA.S_oeis_a299037.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- AI-assisted (Claude).
--
-- Credit for the mathematics: the characterisation of the trees with minimal Sackin index (for
-- n = 2^d + j leaves, 0 <= j <= 2^d, they are exactly the trees whose leaves all have depth d or
-- d + 1) is due to Mareike Fischer, Extremal Values of the Sackin Tree Balance Index, Ann. Comb. 25
-- (2021) 515-541, Theorems 3 and 8 (arXiv:1801.10418). It is proved here (`key`, `isMin_iff`) by a
-- linearised Kraft inequality: n (d + 2) <= S + 2^(d+1) for every tree and every d, with equality
-- exactly for those trees.
--
-- Outline. `F d` is the finite set of canonical representatives of the trees with leaves at
-- depths d and d + 1, and `c d j` counts those with 2^d + j leaves, so a(2^d + j) = c d j (`a_eq`).
-- A canonical tree of level d + 1 is an unordered pair of canonical trees of level d, which gives
--   2 c(d+1, j) = sum_{i <= j} c(d, i) c(d, j - i) + [j even] c(d, j/2)        (`rec`)
-- and 2 |F (d+1)| = |F d|^2 + |F d|. The columns j = 0, ..., 5 and the row sums follow by induction.

namespace OMA.P299037
open OMA.S_oeis_a299037

/-- All leaves of `t` are at depth `d` or `d + 1`. -/
def fits : ℕ → BT → Prop
  | 0, t => t = BT.leaf ∨ t = BT.node BT.leaf BT.leaf
  | (_ + 1), BT.leaf => False
  | (d + 1), BT.node l r => fits d l ∧ fits d r

theorem leaves_le (t : BT) : leaves t ≤ sackin t + 1 := by
  cases t with
  | leaf => simp [leaves]
  | node l r => simp only [leaves, sackin]; omega

theorem leaves_eq_iff (t : BT) : leaves t = sackin t + 1 ↔ t = BT.leaf := by
  cases t with
  | leaf => simp [leaves, sackin]
  | node l r =>
    simp only [leaves, sackin]
    constructor
    · intro h; exfalso; omega
    · intro h; cases h

/-- Linearised Kraft inequality: for every `d`, `n (d + 2) ≤ S + 2^(d+1)`, with equality exactly
for the trees whose leaves all have depth `d` or `d + 1`. -/
theorem key : ∀ (d : ℕ) (t : BT),
    leaves t * (d + 2) ≤ sackin t + 2 ^ (d + 1) ∧
    (leaves t * (d + 2) = sackin t + 2 ^ (d + 1) ↔ fits d t) := by
  intro d
  induction d with
  | zero =>
    intro t
    cases t with
    | leaf => simp [leaves, sackin, fits]
    | node l r =>
      have hl := leaves_le l
      have hr := leaves_le r
      have el := leaves_eq_iff l
      have er := leaves_eq_iff r
      simp only [leaves, sackin, fits, zero_add, pow_one]
      refine ⟨by omega, ?_⟩
      constructor
      · intro h
        have h1 : l = BT.leaf := el.1 (by omega)
        have h2 : r = BT.leaf := er.1 (by omega)
        right; rw [h1, h2]
      · intro h
        rcases h with h | h
        · cases h
        · injection h with h1 h2
          subst h1; subst h2; simp [leaves, sackin]
  | succ d ih =>
    intro t
    cases t with
    | leaf =>
      have h : d < 2 ^ d := Nat.lt_two_pow_self
      have e : 2 ^ (d + 1 + 1) = 4 * 2 ^ d := by ring
      simp only [leaves, sackin, fits, e]
      refine ⟨by omega, ?_⟩
      constructor
      · intro h'; omega
      · intro h'; exact h'.elim
    | node l r =>
      obtain ⟨a1, a2⟩ := ih l
      obtain ⟨b1, b2⟩ := ih r
      have e : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
      have e2 : (leaves l + leaves r) * (d + 1 + 2)
          = leaves l * (d + 2) + leaves r * (d + 2) + (leaves l + leaves r) := by ring
      simp only [leaves, sackin, fits]
      rw [← a2, ← b2, e, e2]
      constructor
      · omega
      · constructor
        · intro h; omega
        · intro h; omega

theorem exists_fits : ∀ (d j : ℕ), j ≤ 2 ^ d → ∃ t, fits d t ∧ leaves t = 2 ^ d + j := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl
    · exact ⟨BT.leaf, by simp [fits], by simp [leaves]⟩
    · exact ⟨BT.node BT.leaf BT.leaf, by simp [fits], by simp [leaves]⟩
  | succ d ih =>
    intro j hj
    have e : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [e] at hj
    obtain ⟨t1, f1, l1⟩ := ih (min j (2 ^ d)) (min_le_right _ _)
    obtain ⟨t2, f2, l2⟩ := ih (j - min j (2 ^ d)) (by omega)
    refine ⟨BT.node t1 t2, ⟨f1, f2⟩, ?_⟩
    simp only [leaves, l1, l2, e]; omega

/-- Fischer's characterisation (Ann. Comb. 25 (2021), Theorems 3 and 8): for `n = 2^d + j` with
`j ≤ 2^d`, the trees with `n` leaves and minimal Sackin index are exactly those whose leaves all
have depth `d` or `d + 1`. -/
theorem isMin_iff (d j : ℕ) (hj : j ≤ 2 ^ d) (t : BT) :
    IsMinSackin (2 ^ d + j) t ↔ fits d t ∧ leaves t = 2 ^ d + j := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t0, f0, l0⟩ := exists_fits d j hj
    have k0 := (key d t0).2.2 f0
    have k1 := (key d t).1
    have h3 := h2 t0 l0
    refine ⟨((key d t).2).1 ?_, h1⟩
    rw [l0] at k0; rw [h1] at k1 ⊢; omega
  · rintro ⟨f, h1⟩
    refine ⟨h1, fun s hs => ?_⟩
    have k0 := (key d t).2.2 f
    have k1 := (key d s).1
    rw [h1] at k0; rw [hs] at k1; omega

/-- An injective code, used only to order the two children. -/
def enc : BT → ℕ
  | BT.leaf => 0
  | BT.node l r => Nat.pair (enc l) (enc r) + 1

theorem enc_inj : ∀ s t : BT, enc s = enc t → s = t := by
  intro s
  induction s with
  | leaf =>
    intro t h
    cases t with
    | leaf => rfl
    | node l r => simp [enc] at h
  | node l r ihl ihr =>
    intro t h
    cases t with
    | leaf => simp [enc] at h
    | node l' r' =>
      simp only [enc, add_left_inj, Nat.pair_eq_pair] at h
      rw [ihl _ h.1, ihr _ h.2]

/-- Canonical representative of the isomorphism class. -/
def canon : BT → BT
  | BT.leaf => BT.leaf
  | BT.node l r =>
    if enc (canon l) ≤ enc (canon r) then BT.node (canon l) (canon r)
    else BT.node (canon r) (canon l)

theorem canon_iso {s t : BT} (h : Iso s t) : canon s = canon t := by
  induction h with
  | leaf => rfl
  | node _ _ ih1 ih2 => simp only [canon, ih1, ih2]
  | @swap l r l' r' _ _ ih1 ih2 =>
    simp only [canon, ih1, ih2]
    rcases lt_trichotomy (enc (canon r')) (enc (canon l')) with h | h | h
    · rw [if_pos h.le, if_neg (not_le.2 h)]
    · rw [enc_inj _ _ h]
    · rw [if_neg (not_le.2 h), if_pos h.le]

theorem canon_iso_self : ∀ t : BT, Iso (canon t) t := by
  intro t
  induction t with
  | leaf => exact Iso.leaf
  | node l r ihl ihr =>
    simp only [canon]
    split_ifs
    · exact Iso.node ihl ihr
    · exact Iso.swap ihr ihl

theorem leaves_canon : ∀ t : BT, leaves (canon t) = leaves t := by
  intro t
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [canon]
    split_ifs
    · simp only [leaves, ihl, ihr]
    · simp only [leaves, ihl, ihr]; omega

def nodeEmb : BT × BT ↪ BT :=
  ⟨fun p => BT.node p.1 p.2, by
    rintro ⟨x, y⟩ ⟨z, w⟩ h
    simp only [BT.node.injEq] at h
    rw [h.1, h.2]⟩

/-- The canonical trees all of whose leaves have depth `d` or `d + 1`. -/
def F : ℕ → Finset BT
  | 0 => {BT.leaf, BT.node BT.leaf BT.leaf}
  | (d + 1) => ((F d ×ˢ F d).filter (fun p => enc p.1 ≤ enc p.2)).map nodeEmb

theorem mem_F_succ (d : ℕ) (t : BT) :
    t ∈ F (d + 1) ↔ ∃ l r, l ∈ F d ∧ r ∈ F d ∧ enc l ≤ enc r ∧ BT.node l r = t := by
  simp only [F, Finset.mem_map, Finset.mem_filter, Finset.mem_product, nodeEmb,
    Prod.exists]
  constructor
  · rintro ⟨l, r, ⟨⟨hl, hr⟩, hle⟩, rfl⟩; exact ⟨l, r, hl, hr, hle, rfl⟩
  · rintro ⟨l, r, hl, hr, hle, rfl⟩; exact ⟨l, r, ⟨⟨hl, hr⟩, hle⟩, rfl⟩

theorem F_fits : ∀ (d : ℕ) (t : BT), t ∈ F d → fits d t := by
  intro d
  induction d with
  | zero =>
    intro t h
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at h
    simpa [fits] using h
  | succ d ih =>
    intro t h
    obtain ⟨l, r, hl, hr, _, rfl⟩ := (mem_F_succ d t).1 h
    exact ⟨ih l hl, ih r hr⟩

theorem canon_mem : ∀ (d : ℕ) (t : BT), fits d t → canon t ∈ F d := by
  intro d
  induction d with
  | zero =>
    intro t h
    simp only [fits] at h
    rcases h with rfl | rfl <;> simp [canon, F, enc]
  | succ d ih =>
    intro t h
    cases t with
    | leaf => simp [fits] at h
    | node l r =>
      simp only [fits] at h
      obtain ⟨hl, hr⟩ := h
      simp only [canon]
      split_ifs with hc
      · exact (mem_F_succ d _).2 ⟨_, _, ih _ hl, ih _ hr, hc, rfl⟩
      · exact (mem_F_succ d _).2 ⟨_, _, ih _ hr, ih _ hl, by omega, rfl⟩

theorem canon_of_mem : ∀ (d : ℕ) (t : BT), t ∈ F d → canon t = t := by
  intro d
  induction d with
  | zero =>
    intro t h
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [canon, enc]
  | succ d ih =>
    intro t h
    obtain ⟨l, r, hl, hr, hle, rfl⟩ := (mem_F_succ d t).1 h
    simp only [canon, ih l hl, ih r hr, if_pos hle]

theorem fits_leaves : ∀ (d : ℕ) (t : BT), fits d t → 2 ^ d ≤ leaves t ∧ leaves t ≤ 2 ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro t h
    simp only [fits] at h
    rcases h with rfl | rfl <;> simp [leaves]
  | succ d ih =>
    intro t h
    cases t with
    | leaf => simp [fits] at h
    | node l r =>
      simp only [fits] at h
      have hl := ih l h.1
      have hr := ih r h.2
      have e : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have e' : 2 ^ (d + 1 + 1) = 4 * 2 ^ d := by ring
      simp only [leaves]
      omega

theorem F_leaves (d : ℕ) (t : BT) (h : t ∈ F d) : 2 ^ d ≤ leaves t ∧ leaves t ≤ 2 ^ (d + 1) :=
  fits_leaves d t (F_fits d t h)

/-- Number of canonical trees with leaves at depths `d`, `d + 1` and `2^d + j` leaves. -/
def c (d j : ℕ) : ℕ := ((F d).filter (fun t => leaves t = 2 ^ d + j)).card

theorem a_eq (d j : ℕ) (hj : j ≤ 2 ^ d) : a (2 ^ d + j) = c d j := by
  have hS : {q : Quot Iso | ∃ t : BT, Quot.mk Iso t = q ∧ IsMinSackin (2 ^ d + j) t} =
      (Quot.mk Iso) '' (((F d).filter (fun t => leaves t = 2 ^ d + j) : Finset BT) : Set BT) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter]
    constructor
    · rintro ⟨t, rfl, ht⟩
      obtain ⟨f, hl⟩ := (isMin_iff d j hj t).1 ht
      exact ⟨canon t, ⟨canon_mem d t f, by rw [leaves_canon, hl]⟩, Quot.sound (canon_iso_self t)⟩
    · rintro ⟨t, ⟨ht, hl⟩, rfl⟩
      exact ⟨t, rfl, (isMin_iff d j hj t).2 ⟨F_fits d t ht, hl⟩⟩
  unfold a
  rw [hS, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  · rfl
  · intro s hs t ht hst
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs ht
    have h := congrArg (Quot.lift canon (fun _ _ h => canon_iso h)) hst
    change canon s = canon t at h
    rw [canon_of_mem d s hs.1, canon_of_mem d t ht.1] at h
    exact h

/-- Unordered pairs via ordered pairs: twice the number of pairs with `enc x ≤ enc y` satisfying a
symmetric relation is the number of all ordered pairs plus the number of diagonal pairs. -/
theorem pair_count (S : Finset BT) (P : BT → BT → Prop) [DecidableRel P]
    (hP : ∀ x y, P x y → P y x) :
    2 * ((S ×ˢ S).filter (fun p => enc p.1 ≤ enc p.2 ∧ P p.1 p.2)).card =
      ((S ×ˢ S).filter (fun p => P p.1 p.2)).card + (S.filter (fun t => P t t)).card := by
  have e1 : (S ×ˢ S).filter (fun p => enc p.1 ≤ enc p.2 ∧ P p.1 p.2) =
      ((S ×ˢ S).filter (fun p => P p.1 p.2)).filter (fun p => enc p.1 ≤ enc p.2) := by
    ext p; simp only [Finset.mem_filter]; tauto
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (S ×ˢ S).filter (fun p => P p.1 p.2)) (fun p => enc p.1 ≤ enc p.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := ((S ×ˢ S).filter (fun p => P p.1 p.2)).filter (fun p => enc p.1 ≤ enc p.2))
    (fun p => enc p.1 = enc p.2)
  have h3 : (((S ×ˢ S).filter (fun p => P p.1 p.2)).filter (fun p => ¬ enc p.1 ≤ enc p.2)).card =
      ((((S ×ˢ S).filter (fun p => P p.1 p.2)).filter (fun p => enc p.1 ≤ enc p.2)).filter
        (fun p => ¬ enc p.1 = enc p.2)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hP _ _ hp.1.2⟩, by omega⟩, by omega⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hq.1.1.1.2, hq.1.1.1.1⟩, hP _ _ hq.1.1.2⟩, by omega⟩
  have h4 : ((((S ×ˢ S).filter (fun p => P p.1 p.2)).filter (fun p => enc p.1 ≤ enc p.2)).filter
        (fun p => enc p.1 = enc p.2)).card = (S.filter (fun t => P t t)).card := by
    symm
    apply Finset.card_bij (fun t _ => (t, t))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
      exact ⟨⟨⟨⟨ht.1, ht.1⟩, ht.2⟩, le_refl _⟩, trivial⟩
    · intro s _ t _ h
      simp only [Prod.mk.injEq] at h
      exact h.1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      have e := enc_inj _ _ hq.2
      refine ⟨q.1, ?_, Prod.ext rfl e⟩
      simp only [Finset.mem_filter]
      refine ⟨hq.1.1.1.1, ?_⟩
      have h := hq.1.1.2
      rw [← e] at h
      exact h
  rw [e1]; omega

theorem c_succ (d j : ℕ) :
    2 * c (d + 1) j =
      ((F d ×ˢ F d).filter (fun p => leaves p.1 + leaves p.2 = 2 ^ (d + 1) + j)).card
      + ((F d).filter (fun t => leaves t + leaves t = 2 ^ (d + 1) + j)).card := by
  rw [← pair_count (F d) (fun x y => leaves x + leaves y = 2 ^ (d + 1) + j)
    (fun x y h => by omega)]
  congr 1
  unfold c
  simp only [F]
  rw [Finset.filter_map, Finset.card_map, Finset.filter_filter]
  rfl

theorem conv (d j : ℕ) :
    ((F d ×ˢ F d).filter (fun p => leaves p.1 + leaves p.2 = 2 ^ (d + 1) + j)).card =
      ∑ i ∈ Finset.range (j + 1), c d i * c d (j - i) := by
  have e : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : BT × BT => leaves p.1 - 2 ^ d)
    (t := Finset.range (j + 1))]
  · apply Finset.sum_congr rfl
    intro i hi
    unfold c
    rw [← Finset.card_product]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi ⊢
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have b1 := (F_leaves d _ h1).1
      have b2 := (F_leaves d _ h2).1
      exact ⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨⟨h1, h2⟩, by omega⟩, by omega⟩
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_range,
      Set.mem_Iio] at hp ⊢
    have b2 := (F_leaves d _ hp.1.2).1
    omega

theorem rec (d j : ℕ) :
    2 * c (d + 1) j = ∑ i ∈ Finset.range (j + 1), c d i * c d (j - i)
      + (if j % 2 = 0 then c d (j / 2) else 0) := by
  have e : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  rw [c_succ, conv]
  congr 1
  split_ifs with h
  · unfold c
    congr 1
    apply Finset.filter_congr
    intro t _
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    omega

theorem c00 : c 0 0 = 1 := by
  simp [c, F, Finset.filter_insert, Finset.filter_singleton, leaves]

theorem c01 : c 0 1 = 1 := by
  simp [c, F, Finset.filter_insert, Finset.filter_singleton, leaves]

theorem c0 (j : ℕ) : c 0 (j + 2) = 0 := by
  unfold c
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  simp only [F, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · simp [leaves]
  · simp [leaves]; omega

theorem col0 : ∀ d : ℕ, c d 0 = 1 := by
  intro d
  induction d with
  | zero => exact c00
  | succ d ih =>
    have h := rec d 0
    simp [ih] at h
    omega

theorem col1 : ∀ d : ℕ, c d 1 = 1 := by
  intro d
  induction d with
  | zero => exact c01
  | succ d ih =>
    have h := rec d 1
    simp [Finset.sum_range_succ, ih, col0] at h
    omega

theorem col2 : ∀ d : ℕ, c d 2 = d := by
  intro d
  induction d with
  | zero => exact c0 0
  | succ d ih =>
    have h := rec d 2
    simp [Finset.sum_range_succ, ih, col0, col1] at h
    omega

theorem col3 : ∀ d : ℕ, 2 * (c d 3 : ℤ) + d = d * d := by
  intro d
  induction d with
  | zero => have h : c 0 3 = 0 := c0 1; simp [h]
  | succ d ih =>
    have h := rec d 3
    simp [Finset.sum_range_succ, col0, col1, col2] at h
    have hz := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at hz ⊢
    linear_combination hz + ih

theorem col4 : ∀ d : ℕ, 6 * (c d 4 : ℤ) + 3 * d * d = 2 * d * d * d + d := by
  intro d
  induction d with
  | zero => have h : c 0 4 = 0 := c0 2; simp [h]
  | succ d ih =>
    have h := rec d 4
    simp [Finset.sum_range_succ, col0, col1, col2] at h
    have hz := congrArg (Nat.cast : ℕ → ℤ) h
    have h3 := col3 d
    push_cast at hz ⊢
    linear_combination 3 * hz + ih + 3 * h3

theorem col5 : ∀ d : ℕ,
    24 * (c d 5 : ℤ) + 18 * d ^ 3 + 6 * d = 5 * d ^ 4 + 19 * d ^ 2 := by
  intro d
  induction d with
  | zero => have h : c 0 5 = 0 := c0 3; simp [h]
  | succ d ih =>
    have h := rec d 5
    simp [Finset.sum_range_succ, col0, col1, col2] at h
    have hz := congrArg (Nat.cast : ℕ → ℤ) h
    have h3 := col3 d
    have h4 := col4 d
    push_cast at hz ⊢
    linear_combination 12 * hz + ih + 4 * h4 + 12 * d * h3

theorem card_succ (d : ℕ) : 2 * (F (d + 1)).card = (F d).card * (F d).card + (F d).card := by
  have h := pair_count (F d) (fun _ _ => True) (fun _ _ h => h)
  simp only [and_true, Finset.filter_true, Finset.card_product] at h
  rw [← h]
  simp only [F, Finset.card_map]

theorem sum_c (d : ℕ) : ∑ j ∈ Finset.range (2 ^ d + 1), c d j = (F d).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : BT => leaves t - 2 ^ d)
    (t := Finset.range (2 ^ d + 1))]
  · apply Finset.sum_congr rfl
    intro j _
    unfold c
    congr 1
    apply Finset.filter_congr
    intro t ht
    have b := (F_leaves d t ht).1
    omega
  · intro t ht
    have e : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have b := (F_leaves d t ht).2
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

theorem card_F : ∀ d : ℕ, A006893 (d + 1) + 1 = (F d).card := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := card_succ d
    rw [← ih] at h
    have e : A006893 (d + 1) * (A006893 (d + 1) + 3) + 2 = 2 * (F (d + 1)).card := by
      rw [h]; ring
    show A006893 (d + 1) * (A006893 (d + 1) + 3) / 2 + 1 = (F (d + 1)).card
    omega

theorem row_sum (d : ℕ) : ∑ j ∈ Finset.Icc 1 (2 ^ d), a (2 ^ d + j) = A006893 (d + 1) := by
  have h1 : ∑ j ∈ Finset.Icc 1 (2 ^ d), a (2 ^ d + j) = ∑ j ∈ Finset.Icc 1 (2 ^ d), c d j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact a_eq d j (Finset.mem_Icc.1 hj).2
  have h2 : Finset.Icc 1 (2 ^ d) = Finset.Ico (0 + 1) (2 ^ d + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have h3 := sum_c d
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), col0, ← h2, ← card_F] at h3
  rw [h1]; omega

end OMA.P299037

open OMA.S_oeis_a299037 OMA.P299037 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299037.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have e : k + 3 - 2 = k + 1 := by omega
    have hp : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h := col3 (k + 1)
    have hn : 2 * c (k + 1) 3 = k * (k + 1) := by
      have hz : (2 * (c (k + 1) 3 : ℤ)) = k * (k + 1) := by push_cast at h; linear_combination h
      exact_mod_cast hz
    rw [T, if_neg (by omega), e, a_eq (k + 1) 3 (by omega), A000217, ← hn]
    omega
  · intro k hk
    have e : k + 3 - 2 = k + 1 := by omega
    have hp : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h := col4 (k + 1)
    have hn : 6 * c (k + 1) 4 = k * (k + 1) * (2 * k + 1) := by
      have hz : (6 * (c (k + 1) 4 : ℤ)) = k * (k + 1) * (2 * k + 1) := by
        push_cast at h; linear_combination h
      exact_mod_cast hz
    rw [T, if_neg (by omega), e, a_eq (k + 1) 4 (by omega), A000330, ← hn]
    omega
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have e : m + 2 + 3 - 2 = m + 3 := by omega
    have e' : m + 2 - 1 = m + 1 := by omega
    have hp : 2 ^ 3 ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h := col5 (m + 3)
    have hn : 24 * c (m + 3) 5 = (m + 1) * (m + 2) * (m + 2 + 1) * (5 * (m + 2) + 2) := by
      have hz : (24 * (c (m + 3) 5 : ℤ)) = (m + 1) * (m + 2) * (m + 2 + 1) * (5 * (m + 2) + 2) := by
        push_cast at h; linear_combination h
      exact_mod_cast hz
    rw [T, if_neg (by omega), e, a_eq (m + 3) 5 (by omega), A212415, e', ← hn]
    omega
  · intro i hi
    by_cases h1 : i = 1
    · subst h1
      have h := a_eq 0 0 (by simp)
      rw [c00] at h
      simp only [pow_zero, add_zero] at h
      simp [rowLen, T, h]
    · obtain ⟨d, rfl⟩ : ∃ d, i = d + 2 := ⟨i - 2, by omega⟩
      have e : d + 2 - 2 = d := by omega
      have e' : d + 2 - 1 = d + 1 := by omega
      rw [if_neg h1, e', ← row_sum d, rowLen, if_neg h1, e]
      apply Finset.sum_congr rfl
      intro j _
      rw [T, if_neg h1, e]
