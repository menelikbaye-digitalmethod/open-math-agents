import OMAStatements.S_oeis_a209860

/-!
# Proof of OEIS A209860

Shows that `treeCode (List.ofFn u) < treeCode (List.ofFn w)` is equivalent to comparing
Hamming weight `u.count true` ascending and then reverse-lexicographically (`w < u`).
Bitwise complement reverses this strict total order on lists of length `k`, yielding
`rowRank (fun i => !(f i)) = 2 ^ k - 1 - rowRank f`, which immediately proves that
`2 ^ k + x` is a fixed point of `A209861` iff `A054429(2 ^ k + x)` is.
-/

namespace A209860Proof

open OMA.S_oeis_a209860

private def suf (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [false] else [false, true]

private lemma replicate_succ_append (n : ℕ) (a : Bool) (l : List Bool) :
    List.replicate n a ++ a :: l = List.replicate (n + 1) a ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private lemma foldl_putBit (s w : List Bool) :
    w.foldl putBit s = List.replicate (w.count true) true ++ s ++ suf w := by
  induction w generalizing s with
  | nil => simp [suf]
  | cons b ws ih =>
    cases b
    · rw [List.foldl_cons, putBit, if_neg Bool.false_ne_true, ih]
      simp [suf, List.append_assoc]
    · rw [List.foldl_cons, putBit, if_pos rfl, ih]
      simp only [suf, List.flatMap_cons, List.count_cons, beq_self_eq_true, ↓reduceIte,
        List.append_assoc, List.cons_append, List.nil_append]
      rw [replicate_succ_append]

private lemma foldl_putBit_length (s w : List Bool) :
    (w.foldl putBit s).length = s.length + 2 * w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b ws ih =>
    cases b
    · rw [List.foldl_cons, putBit, if_neg Bool.false_ne_true, ih]
      simp; omega
    · rw [List.foldl_cons, putBit, if_pos rfl, ih]
      simp; omega

private lemma append_left_lt_iff (s l₁ l₂ : List Bool) :
    s ++ l₁ < s ++ l₂ ↔ l₁ < l₂ := by
  induction s with
  | nil => simp
  | cons a s ih =>
    change List.Lex (· < ·) (a :: (s ++ l₁)) (a :: (s ++ l₂)) ↔ _
    rw [List.lex_cons_iff]
    exact ih

private lemma append_singleton_lt_iff {l₁ l₂ : List Bool} (hl : l₁.length = l₂.length) (x : Bool) :
    l₁ ++ [x] < l₂ ++ [x] ↔ l₁ < l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hl
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hl
    | cons b l₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      change List.Lex (· < ·) (a :: (l₁ ++ [x])) (b :: (l₂ ++ [x])) ↔
        List.Lex (· < ·) (a :: l₁) (b :: l₂)
      cases a <;> cases b
      · rw [List.lex_cons_iff, List.lex_cons_iff]
        exact ih hl
      · simp [List.Lex.rel Bool.false_lt_true]
      · constructor <;> intro h <;> cases h with
        | rel hr => cases hr
      · rw [List.lex_cons_iff, List.lex_cons_iff]
        exact ih hl

private lemma suf_lt_true_cons (u l : List Bool) : suf u < true :: l := by
  cases u with
  | nil => exact List.Lex.nil
  | cons a _ =>
    cases a <;> simp only [suf, List.flatMap_cons] <;>
      exact List.Lex.rel Bool.false_lt_true

private lemma not_true_cons_lt_suf (w l : List Bool) : ¬ (true :: l < suf w) := by
  intro h
  cases w with
  | nil => simp [suf] at h
  | cons b _ =>
    cases b <;> simp only [suf, List.flatMap_cons] at h <;>
      cases h with
      | rel hr => cases hr

private lemma suf_lt_iff {u w : List Bool} (hl : u.length = w.length) :
    suf u < suf w ↔ w < u := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => simp [suf]
    | cons _ _ => simp at hl
  | cons a us ih =>
    cases w with
    | nil => simp at hl
    | cons b ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases a <;> cases b
      · simp only [suf, List.flatMap_cons]
        change List.Lex (· < ·) (false :: true :: suf us) (false :: true :: suf ws) ↔
          List.Lex (· < ·) (false :: ws) (false :: us)
        rw [List.lex_cons_iff, List.lex_cons_iff, List.lex_cons_iff]
        exact ih hl
      · simp only [suf, List.flatMap_cons]
        change List.Lex (· < ·) (false :: true :: suf us) (false :: suf ws) ↔
          List.Lex (· < ·) (true :: ws) (false :: us)
        rw [List.lex_cons_iff]
        constructor
        · intro h
          exact (not_true_cons_lt_suf ws (suf us) h).elim
        · intro h
          cases h with
          | rel hr => cases hr
      · simp only [suf, List.flatMap_cons]
        change List.Lex (· < ·) (false :: suf us) (false :: true :: suf ws) ↔
          List.Lex (· < ·) (false :: ws) (true :: us)
        rw [List.lex_cons_iff]
        constructor
        · intro _
          exact List.Lex.rel Bool.false_lt_true
        · intro _
          exact suf_lt_true_cons us (suf ws)
      · simp only [suf, List.flatMap_cons]
        change List.Lex (· < ·) (false :: suf us) (false :: suf ws) ↔
          List.Lex (· < ·) (true :: ws) (true :: us)
        rw [List.lex_cons_iff, List.lex_cons_iff]
        exact ih hl

private lemma fold_lt_iff {u w : List Bool} (hl : u.length = w.length) :
    u.foldl putBit [] < w.foldl putBit [] ↔
      u.count true < w.count true ∨ (u.count true = w.count true ∧ w < u) := by
  rw [foldl_putBit, foldl_putBit]
  simp only [List.append_nil]
  rcases lt_trichotomy (u.count true) (w.count true) with hc | hc | hc
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
    have hd' : w.count true = u.count true + (d + 1) := by omega
    have hlt : List.replicate (u.count true) true ++ suf u <
        List.replicate (w.count true) true ++ suf w := by
      rw [hd', List.replicate_add, List.append_assoc, append_left_lt_iff]
      simp only [List.replicate_succ, List.cons_append]
      exact suf_lt_true_cons u (List.replicate d true ++ suf w)
    simp [hlt, hc]
  · rw [hc, append_left_lt_iff, suf_lt_iff hl]
    simp
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
    have hd' : u.count true = w.count true + (d + 1) := by omega
    have hnlt : ¬ (List.replicate (u.count true) true ++ suf u <
        List.replicate (w.count true) true ++ suf w) := by
      rw [hd', List.replicate_add, List.append_assoc, append_left_lt_iff]
      simp only [List.replicate_succ, List.cons_append]
      exact not_true_cons_lt_suf w (List.replicate d true ++ suf u)
    simp only [hnlt, false_iff, not_or, not_and]
    exact ⟨by omega, fun h => by omega⟩

private lemma treeCode_lt_iff {u w : List Bool} (hl : u.length = w.length) :
    treeCode u < treeCode w ↔
      u.count true < w.count true ∨ (u.count true = w.count true ∧ w < u) := by
  unfold treeCode
  have hcons : (true :: (u.foldl putBit [] ++ [false])) <
      (true :: (w.foldl putBit [] ++ [false])) ↔
      (u.foldl putBit [] ++ [false]) < (w.foldl putBit [] ++ [false]) :=
    List.lex_cons_iff
  rw [hcons, append_singleton_lt_iff (by simp [foldl_putBit_length, hl]), fold_lt_iff hl]

private lemma count_true_map_not (u : List Bool) :
    (u.map not).count true + u.count true = u.length := by
  induction u with
  | nil => simp
  | cons a us ih => cases a <;> simp <;> omega

private lemma map_not_lt_iff {u w : List Bool} (hl : u.length = w.length) :
    w.map not < u.map not ↔ u < w := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons _ _ => simp at hl
  | cons a us ih =>
    cases w with
    | nil => simp at hl
    | cons b ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases a <;> cases b
      · simp only [List.map_cons, Bool.not_false]
        change List.Lex (· < ·) (true :: ws.map not) (true :: us.map not) ↔
          List.Lex (· < ·) (false :: us) (false :: ws)
        rw [List.lex_cons_iff, List.lex_cons_iff]
        exact ih hl
      · simp only [List.map_cons, Bool.not_true, Bool.not_false]
        constructor <;> intro _ <;> exact List.Lex.rel Bool.false_lt_true
      · simp only [List.map_cons, Bool.not_false, Bool.not_true]
        constructor <;> intro h <;> cases h with
        | rel hr => cases hr
      · simp only [List.map_cons, Bool.not_true]
        change List.Lex (· < ·) (false :: ws.map not) (false :: us.map not) ↔
          List.Lex (· < ·) (true :: us) (true :: ws)
        rw [List.lex_cons_iff, List.lex_cons_iff]
        exact ih hl

private lemma treeCode_not_lt_iff {u w : List Bool} (hl : u.length = w.length) :
    treeCode (u.map not) < treeCode (w.map not) ↔ treeCode w < treeCode u := by
  rw [treeCode_lt_iff (by simp [hl]), treeCode_lt_iff hl.symm]
  have hu := count_true_map_not u
  have hw := count_true_map_not w
  have hlt1 : (u.map not).count true < (w.map not).count true ↔ w.count true < u.count true := by
    omega
  have heq1 : (u.map not).count true = (w.map not).count true ↔ w.count true = u.count true := by
    omega
  rw [map_not_lt_iff hl, hlt1, heq1]

private lemma treeCode_eq_of_length_eq {u w : List Bool} (hl : u.length = w.length)
    (heq : treeCode u = treeCode w) : u = w := by
  by_contra hne
  have hlt : treeCode u < treeCode w ∨ treeCode w < treeCode u := by
    rcases lt_trichotomy (u.count true) (w.count true) with hc | hc | hc
    · exact Or.inl ((treeCode_lt_iff hl).2 (Or.inl hc))
    · rcases lt_trichotomy u w with huw | rfl | hwu
      · exact Or.inr ((treeCode_lt_iff hl.symm).2 (Or.inr ⟨hc.symm, huw⟩))
      · exact (hne rfl).elim
      · exact Or.inl ((treeCode_lt_iff hl).2 (Or.inr ⟨hc, hwu⟩))
    · exact Or.inr ((treeCode_lt_iff hl.symm).2 (Or.inl hc))
  rcases hlt with h | h <;> rw [heq] at h <;> exact lt_irrefl _ h

private lemma rowRank_complement {k : ℕ} (f : Fin k → Bool) :
    rowRank f + 1 + rowRank (fun i => !(f i)) = 2 ^ k := by
  let g : (Fin k → Bool) → (Fin k → Bool) := fun u i => !(u i)
  let A : Finset (Fin k → Bool) :=
    Finset.univ.filter (fun u => treeCode (List.ofFn u) < treeCode (List.ofFn f))
  let B : Finset (Fin k → Bool) :=
    Finset.univ.filter (fun u => treeCode (List.ofFn f) < treeCode (List.ofFn u))
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
    exact lt_asymm huA huB
  have hfA : f ∉ A := by
    simp [A]
  have hfB : f ∉ B := by
    simp [B]
  have hU : insert f (A ∪ B) = Finset.univ := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy (treeCode (List.ofFn u)) (treeCode (List.ofFn f)) with h | h | h
    · exact Or.inr (Or.inl h)
    · left
      exact List.ofFn_injective (treeCode_eq_of_length_eq (by simp) h)
    · exact Or.inr (Or.inr h)
  have hB : B.card = rowRank (g f) := by
    symm
    refine Finset.card_bij (fun u _ => g u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmap : ∀ v : Fin k → Bool, List.ofFn (g v) = (List.ofFn v).map not := by
        intro v
        simp [g, List.map_ofFn, Function.comp_def]
      rw [hmap f] at hu
      have hgg : (List.ofFn (g u)).map not = List.ofFn u := by
        rw [hmap u, List.map_map]
        simp [Function.comp_def]
      rw [← hgg, treeCode_not_lt_iff (by simp)] at hu
      exact hu
    · intro u₁ _ u₂ _ hu
      ext i
      have hi := congrFun hu i
      simp only [g] at hi
      simpa using hi
    · intro u hu
      refine ⟨g u, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmap : ∀ v : Fin k → Bool, List.ofFn (g v) = (List.ofFn v).map not := by
          intro v
          simp [g, List.map_ofFn, Function.comp_def]
        rw [hmap u, hmap f, treeCode_not_lt_iff (by simp)]
        exact hu
      · ext i
        simp [g]
  have hcard : (insert f (A ∪ B)).card = (Finset.univ : Finset (Fin k → Bool)).card :=
    congrArg Finset.card hU
  rw [Finset.card_insert_of_notMem (by simp [hfA, hfB]), Finset.card_union_of_disjoint hAB,
    hB] at hcard
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  change rowRank f + rowRank (fun i => !(f i)) + 1 = 2 ^ k at hcard
  omega

private lemma testBit_sub {k x i : ℕ} (hx : x < 2 ^ k) (hi : i < k) :
    (2 ^ k - (x + 1)).testBit i = !(x.testBit i) := by
  induction k generalizing x i with
  | zero => omega
  | succ k ih =>
    have hk : 2 ^ (k + 1) - (x + 1) = 2 * (2 ^ k - (x / 2 + 1)) + (1 - x % 2) := by
      rw [Nat.pow_succ']
      omega
    cases i with
    | zero =>
      rw [hk, Nat.testBit_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
        simp [h, Nat.add_mod, Nat.mul_mod_right]
    | succ j =>
      rw [hk, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (2 * (2 ^ k - (x / 2 + 1)) + (1 - x % 2)) / 2 = 2 ^ k - (x / 2 + 1) := by
        omega
      rw [hdiv]
      exact ih (by omega) (by omega)

private lemma bits_reversed {k : ℕ} (x : Fin (2 ^ k)) :
    bits (reversed x) = fun i => !(bits x i) := by
  ext i
  exact testBit_sub x.isLt i.isLt

end A209860Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a209860.main := by
  intro k x
  have hrc := A209860Proof.rowRank_complement (OMA.S_oeis_a209860.bits x)
  rw [← A209860Proof.bits_reversed x] at hrc
  unfold OMA.S_oeis_a209860.output
  have hrev : (OMA.S_oeis_a209860.reversed x).val = 2 ^ k - (x.val + 1) := rfl
  rw [hrev]
  have hx := x.isLt
  omega
