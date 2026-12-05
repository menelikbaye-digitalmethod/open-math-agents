import OMAStatements.S_oeis_a007059

namespace OMA.S_oeis_a007059

private def N (n : ℕ) : ℕ := (4 ^ n - 1) / 3

private lemma N_succ (n : ℕ) : N (n + 1) = 4 * N n + 1 := by
  unfold N
  have h1 : 3 ∣ 4 ^ n - 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
      have : 4 ^ (k + 1) - 1 = 4 * (4 ^ k - 1) + 3 := by omega
      rw [this]
      exact Nat.dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  have hpos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
  have h2 : 4 ^ (n + 1) - 1 = 4 * (4 ^ n - 1) + 3 := by omega
  omega

private lemma N_testBit (n k : ℕ) : (N n).testBit k = (decide (k % 2 = 0) && decide (k < 2 * n)) := by
  induction n generalizing k with
  | zero =>
    simp [N]
  | succ n ih =>
    rw [N_succ]
    match k with
    | 0 =>
      have : (4 * N n + 1) % 2 = 1 := by omega
      simp [Nat.testBit_zero, this]
    | 1 =>
      simp [Nat.testBit_succ]
      omega
    | k + 2 =>
      have hdiv : (4 * N n + 1) / 2 = 2 * N n := by omega
      have hdiv2 : (2 * N n) / 2 = N n := by omega
      rw [Nat.testBit_succ, hdiv, Nat.testBit_succ, hdiv2, ih k]
      have hm : (k + 2) % 2 = k % 2 := by omega
      have hlt : (k + 2 < 2 * (n + 1)) ↔ (k < 2 * n) := by omega
      simp [hm, hlt]

private lemma foldl_or_testBit (d k : ℕ) (l : List ℕ) (acc : ℕ) :
    (l.foldl (fun a j => a ||| (d <<< j)) acc).testBit k =
      (acc.testBit k || l.any (fun j => decide (j ≤ k) && d.testBit (k - j))) := by
  induction l generalizing acc with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases acc.testBit k <;> cases (decide (j ≤ k) && d.testBit (k - j)) <;> simp

private lemma lt_size_of_testBit {e b : ℕ} (h : e.testBit b = true) : b < e.size := by
  have hle : 2 ^ b ≤ e := Nat.ge_two_pow_of_testBit h
  by_contra hge
  have hlt : e < 2 ^ b := Nat.size_le.mp (Nat.le_of_not_lt hge)
  omega

private lemma numbralMul_testBit (d e k : ℕ) :
    (numbralMul d e).testBit k = true ↔ ∃ a b : ℕ, a + b = k ∧ d.testBit a = true ∧ e.testBit b = true := by
  unfold numbralMul
  rw [foldl_or_testBit]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨_, hej⟩, hjk, hd⟩
    exact ⟨k - j, j, Nat.sub_add_cancel hjk, hd, hej⟩
  · rintro ⟨a, b, hab, hd, he⟩
    refine ⟨b, ⟨lt_size_of_testBit he, he⟩, by omega, ?_⟩
    have : k - b = a := by omega
    rw [this]
    exact hd

private lemma add_eq_or_of_disjoint (a b : ℕ) (h : ∀ j, (a.testBit j && b.testBit j) = false) :
    a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have h0 := h 0
      simp only [Nat.testBit_zero] at h0
      have hsub : ∀ j, ((a / 2).testBit j && (b / 2).testBit j) = false := by
        intro j
        have := h (j + 1)
        simpa [Nat.testBit_succ] using this
      have ih' := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by norm_num)) (b / 2) hsub
      apply Nat.eq_of_testBit_eq
      intro k
      match k with
      | 0 =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
          intro ⟨ha1, hb1⟩
          simp [ha1, hb1] at h0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all <;> omega
      | k + 1 =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, ← Nat.testBit_or, ← ih']
        have : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
          intro ⟨ha1, hb1⟩
          simp [ha1, hb1] at h0
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [hdiv]

private lemma testBit_sum_four_pow (A : Finset ℕ) :
    ∀ k : ℕ, (∑ x ∈ A, 4 ^ x).testBit k = decide (k % 2 = 0 ∧ k / 2 ∈ A) := by
  induction A using Finset.induction_on with
  | empty => intro k; simp
  | @insert x s hxs ih =>
    intro k
    rw [Finset.sum_insert hxs]
    have h4 : ∀ j, (4 ^ x).testBit j = decide (j = 2 * x) := by
      intro j
      have : 4 ^ x = 2 ^ (2 * x) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [this, Nat.testBit_two_pow]
      simp [eq_comm]
    have hdisj : ∀ j, ((4 ^ x).testBit j && (∑ y ∈ s, 4 ^ y).testBit j) = false := by
      intro j
      rw [h4 j, ih j]
      by_cases hj : j = 2 * x
      · subst hj; simp [hxs]
      · simp [hj]
    rw [add_eq_or_of_disjoint _ _ hdisj, Nat.testBit_or, h4 k, ih k]
    by_cases hk : k = 2 * x
    · subst hk; simp
    · simp only [hk, decide_false, Bool.false_or, Finset.mem_insert]
      by_cases hm : k % 2 = 0
      · have hne : k / 2 ≠ x := by omega
        simp [hm, hne]
      · simp [hm]

private lemma goodDiv_iff {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (∃ e : ℕ, numbralMul d e = N n) ↔
      ∃ A : Finset ℕ, A ⊆ Finset.range n ∧ 0 ∈ A ∧
        d = ∑ x ∈ A, 4 ^ x ∧
        ∀ m ∈ A, ∀ r : ℕ, r < n → ∃ a ∈ A, a ≤ r ∧ r - a + m < n := by
  constructor
  · rintro ⟨e, he⟩
    have h0 : (N n).testBit 0 = true := by
      rw [N_testBit]; simp [hn]
    rw [← he, numbralMul_testBit] at h0
    rcases h0 with ⟨a0, b0, hab0, hd0, he0⟩
    have ha0 : a0 = 0 := by omega
    have hb0 : b0 = 0 := by omega
    subst ha0; subst hb0
    have hd_sub : ∀ k, d.testBit k = true → k % 2 = 0 ∧ k < 2 * n := by
      intro k hk
      have h1 : (numbralMul d e).testBit k = true := by
        rw [numbralMul_testBit]
        exact ⟨k, 0, by omega, hk, he0⟩
      rw [he, N_testBit] at h1
      simpa using h1
    have he_sub : ∀ k, e.testBit k = true → k % 2 = 0 ∧ k < 2 * n := by
      intro k hk
      have h1 : (numbralMul d e).testBit k = true := by
        rw [numbralMul_testBit]
        exact ⟨0, k, by omega, hd0, hk⟩
      rw [he, N_testBit] at h1
      simpa using h1
    let A : Finset ℕ := (Finset.range n).filter (fun x => d.testBit (2 * x))
    refine ⟨A, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · simp [A, hn, hd0]
    · apply Nat.eq_of_testBit_eq
      intro k
      rw [testBit_sum_four_pow]
      cases hdk : d.testBit k
      · simp only [Bool.false_eq, decide_eq_false_iff_not, not_and]
        intro hmod hmem
        simp only [A, Finset.mem_filter, Finset.mem_range] at hmem
        have : 2 * (k / 2) = k := by omega
        rw [this] at hmem
        rw [hdk] at hmem
        exact Bool.false_ne_true hmem.2
      · obtain ⟨hmod, hlt⟩ := hd_sub k hdk
        have hlt2 : k / 2 < n := by omega
        have h2k : 2 * (k / 2) = k := by omega
        simp [A, hmod, hlt2, h2k, hdk]
    · intro m hm r hr
      simp only [A, Finset.mem_filter, Finset.mem_range] at hm
      have hNr : (N n).testBit (2 * r) = true := by
        rw [N_testBit]; simp [hr]
      rw [← he, numbralMul_testBit] at hNr
      rcases hNr with ⟨a', b', hab, hda', heb'⟩
      obtain ⟨ha_mod, ha_lt⟩ := hd_sub a' hda'
      obtain ⟨hb_mod, _⟩ := he_sub b' heb'
      have hmb : (numbralMul d e).testBit (2 * m + b') = true := by
        rw [numbralMul_testBit]
        exact ⟨2 * m, b', rfl, hm.2, heb'⟩
      rw [he, N_testBit] at hmb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmb
      refine ⟨a' / 2, ?_, by omega, by omega⟩
      simp only [A, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have : 2 * (a' / 2) = a' := by omega
      rw [this]
      exact hda'
  · rintro ⟨A, hAsub, h0A, hd, hgap⟩
    have hAne : A.Nonempty := ⟨0, h0A⟩
    let M := A.max' hAne
    have hMmem : M ∈ A := Finset.max'_mem A hAne
    have hMlt : M < n := Finset.mem_range.mp (hAsub hMmem)
    refine ⟨N (n - M), ?_⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Bool.eq_iff_iff, numbralMul_testBit, N_testBit]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, hab, hda, heb⟩
      rw [hd, testBit_sum_four_pow] at hda
      rw [N_testBit] at heb
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hda heb
      have haM : a / 2 ≤ M := Finset.le_max' A (a / 2) hda.2
      omega
    · rintro ⟨hkmod, hklt⟩
      obtain ⟨a, haA, har, hgap'⟩ := hgap M hMmem (k / 2) (by omega)
      refine ⟨2 * a, 2 * (k / 2 - a), by omega, ?_, ?_⟩
      · rw [hd, testBit_sum_four_pow]
        simp [haA]
      · rw [N_testBit]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega

private def prefixSumsFrom : ℕ → List ℕ → List ℕ
  | s, [] => [s]
  | s, p :: ps => s :: prefixSumsFrom (s + p) ps

private lemma prefixSumsFrom_strict (s : ℕ) (ps : List ℕ) (hpos : ∀ p ∈ ps, 0 < p) :
    (prefixSumsFrom s ps).Pairwise (· < ·) := by
  induction ps generalizing s with
  | nil => simp [prefixSumsFrom]
  | cons p ps ih =>
    simp only [prefixSumsFrom, List.pairwise_cons]
    refine ⟨?_, ih (s + p) (fun q hq => hpos q (List.mem_cons_of_mem p hq))⟩
    intro x hx
    have hge : ∀ y ∈ prefixSumsFrom (s + p) ps, s + p ≤ y := by
      clear ih
      suffices ∀ (t : ℕ) (l : List ℕ), ∀ y ∈ prefixSumsFrom t l, t ≤ y from this (s + p) ps
      intro t l
      induction l generalizing t with
      | nil => simp [prefixSumsFrom]
      | cons q qs ih2 =>
        intro y hy
        simp only [prefixSumsFrom, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact le_refl _
        · exact le_trans (Nat.le_add_right _ _) (ih2 _ y hy)
    have hp : 0 < p := hpos p List.mem_cons_self
    have := hge x hx
    omega

private lemma prefixSumsFrom_mem_le (s : ℕ) (ps : List ℕ) :
    ∀ x ∈ prefixSumsFrom s ps, s ≤ x ∧ x ≤ s + ps.sum := by
  induction ps generalizing s with
  | nil => simp [prefixSumsFrom]
  | cons p ps ih =>
    intro x hx
    simp only [prefixSumsFrom, List.mem_cons, List.sum_cons] at hx ⊢
    rcases hx with rfl | hx
    · omega
    · obtain ⟨h1, h2⟩ := ih (s + p) x hx
      omega

private lemma prefixSumsFrom_last (s : ℕ) (ps : List ℕ) :
    s + ps.sum ∈ prefixSumsFrom s ps := by
  induction ps generalizing s with
  | nil => simp [prefixSumsFrom]
  | cons p ps ih =>
    simp only [prefixSumsFrom, List.mem_cons, List.sum_cons]
    right
    rw [← add_assoc]
    exact ih (s + p)

private lemma prefixSumsFrom_head (s : ℕ) (ps : List ℕ) :
    s ∈ prefixSumsFrom s ps := by
  cases ps <;> simp [prefixSumsFrom]

private lemma prefixSumsFrom_gap (s : ℕ) (ps : List ℕ) (B : ℕ) (hB : ∀ p ∈ ps, p ≤ B)
    (r : ℕ) (hs : s ≤ r) :
    ∃ a ∈ prefixSumsFrom s ps, a ≤ r ∧ (r < s + ps.sum → r - a < B) := by
  induction ps generalizing s with
  | nil =>
    refine ⟨s, by simp [prefixSumsFrom], hs, by simp; omega⟩
  | cons p ps ih =>
    by_cases hr : r < s + p
    · refine ⟨s, by simp [prefixSumsFrom], hs, ?_⟩
      intro _
      have hp : p ≤ B := hB p List.mem_cons_self
      omega
    · obtain ⟨a, ha, har, hgap⟩ := ih (s + p) (fun q hq => hB q (List.mem_cons_of_mem p hq)) (by omega)
      refine ⟨a, ?_, har, ?_⟩
      · simp [prefixSumsFrom, ha]
      · intro hlt
        simp only [List.sum_cons] at hlt
        exact hgap (by omega)

private def diffs : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: diffs (b :: rest)

private lemma diffs_prefixSumsFrom (s : ℕ) (ps : List ℕ) :
    diffs (prefixSumsFrom s ps) = ps := by
  induction ps generalizing s with
  | nil => simp [prefixSumsFrom, diffs]
  | cons p ps ih =>
    cases ps with
    | nil => simp [prefixSumsFrom, diffs]
    | cons q qs =>
      simp only [prefixSumsFrom, diffs] at ih ⊢
      rw [Nat.add_sub_cancel_left]
      exact congrArg (p :: ·) (ih (s + p))

private lemma prefixSumsFrom_diffs (a : ℕ) (l : List ℕ) (h : (a :: l).Pairwise (· < ·)) :
    prefixSumsFrom a (diffs (a :: l)) = a :: l := by
  induction l generalizing a with
  | nil => simp [diffs, prefixSumsFrom]
  | cons b rest ih =>
    simp only [diffs, prefixSumsFrom]
    have hab : a < b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
    have hrest : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp h).2
    rw [Nat.add_sub_cancel' (le_of_lt hab)]
    exact congrArg (a :: ·) (ih b hrest)

private lemma diffs_pos (l : List ℕ) (h : l.Pairwise (· < ·)) :
    ∀ p ∈ diffs l, 0 < p := by
  match l with
  | [] => simp [diffs]
  | [_] => simp [diffs]
  | a :: b :: rest =>
    intro p hp
    simp only [diffs, List.mem_cons] at hp
    have hab : a < b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
    rcases hp with rfl | hp
    · omega
    · exact diffs_pos (b :: rest) (List.pairwise_cons.mp h).2 p hp

private lemma diffs_sum (a : ℕ) (l : List ℕ) (h : (a :: l).Pairwise (· < ·)) :
    a + (diffs (a :: l)).sum = (a :: l).getLast (List.cons_ne_nil a l) := by
  induction l generalizing a with
  | nil => simp [diffs]
  | cons b rest ih =>
    simp only [diffs, List.sum_cons, List.getLast_cons (List.cons_ne_nil b rest)]
    have hab : a < b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
    have hrest : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp h).2
    have := ih b hrest
    omega

private lemma diffs_le_of_gap (a : ℕ) (l : List ℕ) (h : (a :: l).Pairwise (· < ·)) (B : ℕ)
    (hgap : ∀ r, a ≤ r → r < (a :: l).getLast (List.cons_ne_nil a l) →
      ∃ x ∈ a :: l, x ≤ r ∧ r - x < B) :
    ∀ p ∈ diffs (a :: l), p ≤ B := by
  induction l generalizing a with
  | nil => simp [diffs]
  | cons b rest ih =>
    have hab : a < b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
    have hrest : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp h).2
    have hlast_ge : b ≤ (b :: rest).getLast (List.cons_ne_nil b rest) := by
      clear ih hgap h hab
      induction rest generalizing b with
      | nil => simp
      | cons c cs ih2 =>
        have hbc : b < c := (List.pairwise_cons.mp hrest).1 c List.mem_cons_self
        have hcs : (c :: cs).Pairwise (· < ·) := (List.pairwise_cons.mp hrest).2
        simp only [List.getLast_cons (List.cons_ne_nil c cs)]
        exact le_trans (le_of_lt hbc) (ih2 c hcs)
    intro p hp
    simp only [diffs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · obtain ⟨x, hx, hxb, hxB⟩ := hgap (b - 1) (by omega) (by
        simp only [List.getLast_cons (List.cons_ne_nil b rest)]; omega)
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have hbx : b < x := (List.pairwise_cons.mp hrest).1 x hx
        omega
    · refine ih b hrest ?_ p hp
      intro r hbr hrlt
      obtain ⟨x, hx, hxr, hxB⟩ := hgap r (by omega) (by
        simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hrlt)
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, hbr, by omega⟩
      · exact ⟨x, List.mem_cons.mpr hx, hxr, hxB⟩

private lemma list_eq_of_pairwise_lt {l1 l2 : List ℕ}
    (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a as ih =>
    cases l2 with
    | nil =>
      have := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b bs =>
      have ha_in : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
      have hb_in : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
      have hab : a = b := by
        simp only [List.mem_cons] at ha_in hb_in
        rcases ha_in with h | h
        · exact h
        · rcases hb_in with h' | h'
          · exact h'.symm
          · have hlt1 : b < a := (List.pairwise_cons.mp h2).1 a h
            have hlt2 : a < b := (List.pairwise_cons.mp h1).1 b h'
            omega
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 ?_
      intro x
      have hne1 : a ∉ as := fun h => absurd ((List.pairwise_cons.mp h1).1 a h) (lt_irrefl a)
      have hne2 : a ∉ bs := fun h => absurd ((List.pairwise_cons.mp h2).1 a h) (lt_irrefl a)
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro h
        have hne : x ≠ a := fun heq => hne1 (heq ▸ h)
        rcases hx.mp (Or.inr h) with rfl | h2'
        · exact absurd rfl hne
        · exact h2'
      · intro h
        have hne : x ≠ a := fun heq => hne2 (heq ▸ h)
        rcases hx.mpr (Or.inr h) with rfl | h1'
        · exact absurd rfl hne
        · exact h1'

private lemma sum_four_pow_lt (n : ℕ) : ∑ x ∈ Finset.range n, 4 ^ x < 4 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    omega

lemma goodComp_card_eq (n : ℕ) (hn : 0 < n) :
    a (n + 1) = numbralDivisorCount (N n) := by
  have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  unfold a numbralDivisorCount
  rw [if_neg hne]
  let S : Finset (Composition (n + 1)) :=
    Finset.univ.filter (fun c : Composition (n + 1) => ∀ p ∈ c.blocks.tail, p < c.blocks.headI)
  let D : Finset ℕ := (Finset.range (4 ^ n)).filter (fun d =>
    ∃ A : Finset ℕ, A ⊆ Finset.range n ∧ 0 ∈ A ∧
      d = ∑ x ∈ A, 4 ^ x ∧
      ∀ m ∈ A, ∀ r : ℕ, r < n → ∃ a ∈ A, a ≤ r ∧ r - a + m < n)
  have hset : {d : ℕ | ∃ e : ℕ, numbralMul d e = N n} = (D : Set ℕ) := by
    ext d
    simp only [Set.mem_setOf_eq, Finset.mem_coe, D, Finset.mem_filter, Finset.mem_range]
    rw [goodDiv_iff hn d]
    constructor
    · rintro ⟨A, hAsub, h0A, hd, hgap⟩
      refine ⟨?_, A, hAsub, h0A, hd, hgap⟩
      rw [hd]
      calc ∑ x ∈ A, 4 ^ x ≤ ∑ x ∈ Finset.range n, 4 ^ x :=
            Finset.sum_le_sum_of_subset hAsub
        _ < 4 ^ n := sum_four_pow_lt n
    · exact fun h => h.2
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  refine Finset.card_bij
    (fun c _ => ∑ x ∈ (prefixSumsFrom 0 c.blocks.tail).toFinset, 4 ^ x)
    ?_ ?_ ?_
  · intro c hc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    cases hbl : c.blocks with
    | nil =>
      have := c.blocks_sum
      rw [hbl] at this
      simp at this
    | cons p0 rest =>
      rw [hbl] at hc
      simp only [List.tail_cons, List.headI_cons] at hc
      have hsum : p0 + rest.sum = n + 1 := by
        have := c.blocks_sum
        rw [hbl, List.sum_cons] at this
        exact this
      have hp0_pos : 0 < p0 := c.blocks_pos (by rw [hbl]; simp)
      have hrest_pos : ∀ p ∈ rest, 0 < p := fun p hp => c.blocks_pos (by rw [hbl]; simp [hp])
      have hp0_ge2 : 2 ≤ p0 := by
        by_contra hlt
        have hp1 : p0 = 1 := by omega
        subst hp1
        cases rest with
        | nil => simp at hsum; omega
        | cons q qs =>
          have hq1 := hc q List.mem_cons_self
          have hq0 := hrest_pos q List.mem_cons_self
          omega
      let A := (prefixSumsFrom 0 rest).toFinset
      have hAsub : A ⊆ Finset.range n := by
        intro x hx
        simp only [A, List.mem_toFinset] at hx
        obtain ⟨_, hle⟩ := prefixSumsFrom_mem_le 0 rest x hx
        simp only [Finset.mem_range]
        omega
      have h0A : 0 ∈ A := by
        simp [A, prefixSumsFrom_head]
      simp only [D, Finset.mem_filter, Finset.mem_range, hbl, List.tail_cons]
      refine ⟨?_, A, hAsub, h0A, rfl, ?_⟩
      · calc ∑ x ∈ A, 4 ^ x ≤ ∑ x ∈ Finset.range n, 4 ^ x := Finset.sum_le_sum_of_subset hAsub
          _ < 4 ^ n := sum_four_pow_lt n
      · intro m hm r hr
        simp only [A, List.mem_toFinset] at hm
        obtain ⟨_, hmle⟩ := prefixSumsFrom_mem_le 0 rest m hm
        have hB : ∀ p ∈ rest, p ≤ p0 - 1 := fun p hp => by have := hc p hp; omega
        by_cases hrlt : r < rest.sum
        · obtain ⟨x, hx, hxr, hgap⟩ := prefixSumsFrom_gap 0 rest (p0 - 1) hB r (Nat.zero_le r)
          have hgap' := hgap (by omega)
          refine ⟨x, by simp [A, hx], hxr, by omega⟩
        · refine ⟨rest.sum, ?_, by omega, by omega⟩
          have := prefixSumsFrom_last 0 rest
          simpa [A] using this
  · intro c1 hc1 c2 hc2 heq
    have hset_eq : (prefixSumsFrom 0 c1.blocks.tail).toFinset = (prefixSumsFrom 0 c2.blocks.tail).toFinset := by
      ext x
      have htb := congrArg (fun m => m.testBit (2 * x)) heq
      simp only [testBit_sum_four_pow, Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num : 0 < 2),
        true_and, decide_eq_decide] at htb
      exact htb
    have hpos1 : ∀ p ∈ c1.blocks.tail, 0 < p := fun p hp =>
      c1.blocks_pos (List.mem_of_mem_tail hp)
    have hpos2 : ∀ p ∈ c2.blocks.tail, 0 < p := fun p hp =>
      c2.blocks_pos (List.mem_of_mem_tail hp)
    have hlist_eq : prefixSumsFrom 0 c1.blocks.tail = prefixSumsFrom 0 c2.blocks.tail := by
      have hp1 := prefixSumsFrom_strict 0 c1.blocks.tail hpos1
      have hp2 := prefixSumsFrom_strict 0 c2.blocks.tail hpos2
      have hmem : ∀ x, x ∈ prefixSumsFrom 0 c1.blocks.tail ↔ x ∈ prefixSumsFrom 0 c2.blocks.tail := by
        intro x
        simpa [List.mem_toFinset] using Finset.ext_iff.mp hset_eq x
      exact list_eq_of_pairwise_lt hp1 hp2 hmem
    have htail_eq : c1.blocks.tail = c2.blocks.tail := by
      have := congrArg diffs hlist_eq
      rwa [diffs_prefixSumsFrom, diffs_prefixSumsFrom] at this
    ext1
    cases h1 : c1.blocks with
    | nil =>
      have := c1.blocks_sum; rw [h1] at this; simp at this
    | cons a1 t1 =>
      cases h2 : c2.blocks with
      | nil =>
        have := c2.blocks_sum; rw [h2] at this; simp at this
      | cons a2 t2 =>
        rw [h1, h2] at htail_eq
        simp only [List.tail_cons] at htail_eq
        subst htail_eq
        have hs1 := c1.blocks_sum; rw [h1, List.sum_cons] at hs1
        have hs2 := c2.blocks_sum; rw [h2, List.sum_cons] at hs2
        have ha : a1 = a2 := by omega
        subst ha
        rfl
  · intro d hd
    simp only [D, Finset.mem_filter, Finset.mem_range] at hd
    rcases hd with ⟨_, A, hAsub, h0A, hdeq, hgap⟩
    let l := A.sort (· ≤ ·)
    have hl_strict : l.Pairwise (· < ·) :=
      ((A.pairwise_sort (· ≤ ·)).and (A.sort_nodup (· ≤ ·))).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have hl_mem : ∀ x, x ∈ l ↔ x ∈ A := fun x => Finset.mem_sort (· ≤ ·)
    have hl_ne : l ≠ [] := by
      intro hnil
      have := (hl_mem 0).mpr h0A
      rw [hnil] at this
      simp at this
    cases hl_cons : l with
    | nil => exact absurd hl_cons hl_ne
    | cons a0 rest =>
      have ha0_eq : a0 = 0 := by
        have h0in : 0 ∈ a0 :: rest := hl_cons ▸ (hl_mem 0).mpr h0A
        simp only [List.mem_cons] at h0in
        rcases h0in with h | h
        · omega
        · rw [hl_cons] at hl_strict
          have := (List.pairwise_cons.mp hl_strict).1 0 h
          omega
      subst ha0_eq
      rw [hl_cons] at hl_strict
      let M := (0 :: rest).getLast (List.cons_ne_nil 0 rest)
      have hM_mem : M ∈ A := (hl_mem M).mp (hl_cons ▸ List.getLast_mem (List.cons_ne_nil 0 rest))
      have hM_lt : M < n := Finset.mem_range.mp (hAsub hM_mem)
      let ps := diffs (0 :: rest)
      have hps_sum : ps.sum = M := by
        have := diffs_sum 0 rest hl_strict
        simpa [ps, M] using this
      have hps_pos : ∀ p ∈ ps, 0 < p := diffs_pos (0 :: rest) hl_strict
      let p0 := n + 1 - M
      have hp0_pos : 0 < p0 := by omega
      let c : Composition (n + 1) :=
        { blocks := p0 :: ps
          blocks_pos := by
            intro i hi
            simp only [List.mem_cons] at hi
            rcases hi with rfl | hi
            · exact hp0_pos
            · exact hps_pos i hi
          blocks_sum := by
            simp only [List.sum_cons, hps_sum]
            omega }
      refine ⟨c, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, c, List.tail_cons, List.headI_cons]
        have hps_le : ∀ p ∈ ps, p ≤ n - M := by
          refine diffs_le_of_gap 0 rest hl_strict (n - M) ?_
          intro r _ hrlt
          obtain ⟨x, hxA, hxr, hrxM⟩ := hgap M hM_mem r (by omega)
          refine ⟨x, hl_cons ▸ (hl_mem x).mpr hxA, hxr, by omega⟩
        intro p hp
        have := hps_le p hp
        omega
      · simp only [c, List.tail_cons, ps]
        rw [prefixSumsFrom_diffs 0 rest hl_strict]
        have hfin : (0 :: rest).toFinset = A := by
          ext x
          simp only [List.mem_toFinset]
          rw [← hl_cons]
          exact hl_mem x
        rw [hfin, ← hdeq]

end OMA.S_oeis_a007059

theorem OMA.solution : type_of% @OMA.S_oeis_a007059.main := by
  intro n hn
  exact OMA.S_oeis_a007059.goodComp_card_eq n hn
