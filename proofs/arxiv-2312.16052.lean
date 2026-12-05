import OMAStatements.S_arxiv_2312_16052

namespace OMA.P_arxiv_2312_16052

open OMA.S_arxiv_2312_16052 List

/-- The four forbidden shapes of a length-three subsequence x y z. -/
def Bad (x y z : ℕ) : Prop :=
  (x = z ∧ x < y) ∨ (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z)

lemma bad_le {x y z : ℕ} (h : Bad x y z) : x ≤ z := by
  unfold Bad at h; omega

/-- Avoidance in terms of `Bad`. -/
def Av (w : List ℕ) : Prop := ∀ x y z : ℕ, [x, y, z] <+ w → ¬ Bad x y z

lemma avoids_iff (w : List ℕ) : Avoids w ↔ Av w := by
  unfold Avoids Av Bad
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ x y z hs hb
    rcases hb with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h1 ⟨x, y, h, hs⟩
    · exact h2 ⟨x, y, z, h, h', hs⟩
    · exact h3 ⟨x, z, y, h, h', hs⟩
    · exact h4 ⟨y, x, z, h, h', hs⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, hab, hs⟩; exact h _ _ _ hs (Or.inl ⟨rfl, hab⟩)
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inr (Or.inl ⟨hab, hbc⟩))
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inr (Or.inr (Or.inl ⟨hab, hbc⟩)))
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inr (Or.inr (Or.inr ⟨hab, hbc⟩)))

lemma Av.sub {u w : List ℕ} (h : Av w) (hs : u <+ w) : Av u :=
  fun x y z hx => h x y z (hx.trans hs)

lemma av_replicate (k m : ℕ) : Av (List.replicate k m) := by
  intro x y z hs hb
  have hx : x = m := List.eq_of_mem_replicate (hs.subset (by simp))
  have hy : y = m := List.eq_of_mem_replicate (hs.subset (by simp))
  have hz : z = m := List.eq_of_mem_replicate (hs.subset (by simp))
  subst hx hy hz; unfold Bad at hb; omega

/-- Concatenating an avoiding word of large letters with an avoiding word of small
letters gives an avoiding word: in every forbidden shape the last letter is at least
the first. -/
lemma av_append {u v : List ℕ} (hu : Av u) (hv : Av v)
    (hlt : ∀ x ∈ u, ∀ y ∈ v, y < x) : Av (u ++ v) := by
  intro x y z hs hb
  obtain ⟨l₁, l₂, he, h1, h2⟩ := List.sublist_append_iff.mp hs
  rcases l₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, l₁⟩⟩⟩
  · simp at he; subst he; exact hv _ _ _ h2 hb
  · simp at he
    obtain ⟨rfl, rfl⟩ := he
    have := hlt x (h1.subset (by simp)) z (h2.subset (by simp))
    have := bad_le hb; omega
  · simp at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have := hlt x (h1.subset (by simp)) z (h2.subset (by simp))
    have := bad_le hb; omega
  · simp at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    exact hu _ _ _ (by simpa using h1) hb

/-- The k-regular words over the letters s+1, …, s+n. -/
def R (k s n : ℕ) (w : List ℕ) : Prop :=
  ∀ i : ℕ, w.count i = if s < i ∧ i ≤ s + n then k else 0

lemma R.mem {k s n : ℕ} {w : List ℕ} (h : R k s n w) {x : ℕ} (hx : x ∈ w) :
    s < x ∧ x ≤ s + n := by
  have := h x
  have hp : 0 < w.count x := List.count_pos_iff.mpr hx
  split_ifs at this with hc
  · exact hc
  · omega

def T (k s n : ℕ) : Set (List ℕ) := {w | R k s n w ∧ Av w}

lemma split_first (m : ℕ) : ∀ w : List ℕ, m ∈ w → ∃ A B, w = A ++ m :: B ∧ m ∉ A
  | [], h => by simp at h
  | a :: w, h => by
    by_cases ha : a = m
    · exact ⟨[], w, by simp [ha], by simp⟩
    · have : m ∈ w := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      obtain ⟨A, B, rfl, hA⟩ := split_first m w this
      exact ⟨a :: A, B, by simp, by simp [hA, Ne.symm ha]⟩

/-- If nothing other than `c` follows a `c`, the `c`s sit at the end. -/
lemma tail_block (c : ℕ) : ∀ A : List ℕ, (∀ y, [c, y] <+ A → y = c) →
    A = A.filter (· ≠ c) ++ List.replicate (A.count c) c
  | [], _ => by simp
  | a :: A, h => by
    by_cases ha : a = c
    · subst ha
      have hall : ∀ y ∈ A, y = a := fun y hy =>
        h y (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy))
      have hA : A = List.replicate A.length a := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      have hf : A.filter (· ≠ a) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; simp [hall y hy]
      have hc : A.count a = A.length := List.count_eq_length.mpr (fun y hy => (hall y hy).symm)
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        if_false, hf, List.nil_append, List.count_cons_self, hc]
      conv_lhs => rw [hA]
      simp [List.replicate_succ]
    · have ih := tail_block c A (fun y hy => h y (hy.trans (List.sublist_cons_self a A)))
      have : (a :: A).count c = A.count c := by simp [List.count_cons, ha]
      rw [this]
      simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, if_true,
        List.cons_append]
      exact congrArg (a :: ·) ih

/-- If nothing other than `c` precedes a `c`, the `c`s sit at the front. -/
lemma head_block (c : ℕ) : ∀ B : List ℕ, (∀ y, [y, c] <+ B → y = c) →
    B = List.replicate (B.count c) c ++ B.filter (· ≠ c)
  | [], _ => by simp
  | b :: B, h => by
    by_cases hb : b = c
    · subst hb
      have ih := head_block b B (fun y hy => h y (hy.trans (List.sublist_cons_self b B)))
      simp only [List.count_cons_self, List.replicate_succ, List.filter_cons, ne_eq,
        not_true_eq_false, decide_false, Bool.false_eq_true, if_false, List.cons_append]
      exact congrArg (b :: ·) ih
    · have hc : c ∉ B := fun hc =>
        hb (h b (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hc)))
      have h0 : (b :: B).count c = 0 := List.count_eq_zero.mpr (by simp [hc, Ne.symm hb])
      rw [h0]
      have hf : (b :: B).filter (· ≠ c) = b :: B := by
        rw [List.filter_eq_self]; intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [hb]
        · simp [show y ≠ c from fun e => hc (e ▸ hy)]
      rw [List.replicate_zero, List.nil_append, hf]


/-- The tail that follows the block `u` in the second family. -/
def suf (k m j : ℕ) : List ℕ :=
  List.replicate (k - 1 - j) (m + 1) ++ List.replicate k m ++ List.replicate (j + 1) (m + 1)

lemma not_sub_last (m c : ℕ) (P : List ℕ) (h : [m, m + 1, m] <+ P ++ List.replicate c (m + 1)) :
    [m, m + 1, m] <+ P := by
  obtain ⟨l₁, l₂, he, h1, h2⟩ := List.sublist_append_iff.mp h
  obtain ⟨r, -, rfl⟩ := List.sublist_replicate_iff.mp h2
  rcases r with _ | r
  · simpa [he] using h1
  · have := congrArg List.getLast? he
    simp [List.getLast?_append, List.getLast?_replicate] at this

lemma not_sub_first (m a b : ℕ) :
    ¬ [m, m + 1, m] <+ List.replicate a (m + 1) ++ List.replicate b m := by
  intro h
  obtain ⟨l₁, l₂, he, h1, h2⟩ := List.sublist_append_iff.mp h
  obtain ⟨r, -, rfl⟩ := List.sublist_replicate_iff.mp h1
  obtain ⟨r', -, rfl⟩ := List.sublist_replicate_iff.mp h2
  rcases r with _ | r
  · have : m + 1 ∈ List.replicate r' m := by
      simp only [List.replicate_zero, List.nil_append] at he
      rw [← he]; simp
    simp [List.mem_replicate] at this
  · have := congrArg List.head? he
    simp [List.replicate_succ] at this

lemma av_suf (k m j : ℕ) : Av (suf k m j) := by
  intro x y z hs hb
  have hmem : ∀ t ∈ suf k m j, t = m ∨ t = m + 1 := by
    intro t ht; simp only [suf, List.mem_append, List.mem_replicate] at ht; omega
  have hx := hmem x (hs.subset (by simp))
  have hy := hmem y (hs.subset (by simp))
  have hz := hmem z (hs.subset (by simp))
  have : x = m ∧ y = m + 1 ∧ z = m := by unfold Bad at hb; omega
  rw [this.1, this.2.1, this.2.2] at hs
  unfold suf at hs
  exact not_sub_first m _ _ (not_sub_last m _ _ hs)

lemma count_rep (i n a : ℕ) : (List.replicate n a).count i = if i = a then n else 0 := by
  rw [List.count_replicate]
  by_cases h : i = a
  · subst h; simp
  · simp [h, Ne.symm h]

lemma build1 {k s n : ℕ} {u : List ℕ} (hu : u ∈ T k (s + 1) (n + 1)) :
    u ++ List.replicate k (s + 1) ∈ T k s (n + 2) := by
  obtain ⟨hR, hA⟩ := hu
  refine ⟨fun i => ?_, av_append hA (av_replicate _ _) ?_⟩
  · rw [List.count_append, hR i, count_rep]
    split_ifs <;> omega
  · intro x hx y hy
    have := hR.mem hx
    rw [List.eq_of_mem_replicate hy]; omega

lemma build2 {k s n j : ℕ} (hj : j < k) {u : List ℕ} (hu : u ∈ T k (s + 2) n) :
    u ++ suf k (s + 1) j ∈ T k s (n + 2) := by
  obtain ⟨hR, hA⟩ := hu
  refine ⟨fun i => ?_, av_append hA (av_suf _ _ _) ?_⟩
  · simp only [suf, List.count_append, hR i, count_rep]
    split_ifs <;> omega
  · intro x hx y hy
    have := hR.mem hx
    simp only [suf, List.mem_append, List.mem_replicate] at hy; omega

lemma decomp {k s n : ℕ} (hk : 1 ≤ k) {w : List ℕ} (hw : w ∈ T k s (n + 2)) :
    (∃ u ∈ T k (s + 1) (n + 1), w = u ++ List.replicate k (s + 1)) ∨
      ∃ j < k, ∃ u ∈ T k (s + 2) n, w = u ++ suf k (s + 1) j := by
  obtain ⟨hR, hA⟩ := hw
  have hcm : w.count (s + 1) = k := by rw [hR]; rw [if_pos (by omega)]
  have hmw : s + 1 ∈ w := List.count_pos_iff.mp (by omega)
  obtain ⟨A, B, rfl, hmA⟩ := split_first (s + 1) w hmw
  have hhb : ∀ y, [y, s + 1] <+ (s + 1) :: B → y = s + 1 := by
    intro y hy
    by_contra hne
    have hyB : [y, s + 1] <+ B := by
      rcases List.sublist_cons_iff.mp hy with h | ⟨r, hr, -⟩
      · exact h
      · simp at hr; exact absurd hr.1 hne
    have h3 : [s + 1, y, s + 1] <+ A ++ (s + 1) :: B :=
      (List.cons_sublist_cons.mpr hyB).trans (List.sublist_append_right A _)
    have hy' : y ∈ A ++ (s + 1) :: B :=
      List.mem_append_right _ (List.mem_cons_of_mem _ (hyB.subset (by simp)))
    have := hR.mem hy'
    exact hA _ _ _ h3 (Or.inl ⟨rfl, by omega⟩)
  have hcB : ((s + 1) :: B).count (s + 1) = k := by
    have := hcm
    rw [List.count_append, List.count_eq_zero.mpr hmA] at this; omega
  obtain ⟨C, hBC, hmC⟩ : ∃ C, (s + 1) :: B = List.replicate k (s + 1) ++ C ∧ s + 1 ∉ C := by
    refine ⟨((s + 1) :: B).filter (· ≠ s + 1), ?_, ?_⟩
    · have := head_block (s + 1) _ hhb
      rwa [hcB] at this
    · simp [List.mem_filter]
  rw [hBC] at hR hA ⊢
  clear hBC hcB hhb hcm hmw B
  have hmemA : ∀ x ∈ A, s + 1 < x := by
    intro x hx
    have := hR.mem (List.mem_append_left _ hx)
    have : x ≠ s + 1 := fun e => hmA (e ▸ hx)
    omega
  have hrk : [s + 1] <+ List.replicate k (s + 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [List.replicate_succ]
  rcases C with _ | ⟨c, C'⟩
  · left
    refine ⟨A, ⟨fun i => ?_, hA.sub (List.sublist_append_left _ _)⟩, by simp⟩
    have := hR i
    rw [List.append_nil, List.count_append, count_rep] at this
    by_cases hi : i = s + 1
    · subst hi; rw [List.count_eq_zero.mpr hmA, if_neg (by omega)]
    · rw [if_neg hi] at this; split_ifs at this ⊢ <;> omega
  · right
    have hmemC : ∀ y ∈ c :: C', s + 1 < y := by
      intro y hy
      have := hR.mem (List.mem_append_right _ (List.mem_append_right _ hy))
      have : y ≠ s + 1 := fun e => hmC (e ▸ hy)
      omega
    have hallC : ∀ y ∈ C', y = c := by
      intro y hy
      have hs3 : [s + 1, c, y] <+ A ++ (List.replicate k (s + 1) ++ c :: C') := by
        have : [s + 1] ++ [c, y] <+ List.replicate k (s + 1) ++ c :: C' :=
          hrk.append (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy))
        exact this.trans (List.sublist_append_right _ _)
      have h1 := hmemC c (by simp)
      have h2 := hmemC y (by simp [hy])
      by_contra hne
      exact hA _ _ _ hs3 (by unfold Bad; omega)
    have hcA : ∀ x ∈ A, c ≤ x := by
      intro x hx
      have hs3 : [x, s + 1, c] <+ A ++ (List.replicate k (s + 1) ++ c :: C') :=
        (List.singleton_sublist.mpr hx).append (hrk.append (by simp))
      have h1 := hmemA x hx
      by_contra hlt
      exact hA _ _ _ hs3 (by unfold Bad; omega)
    have hc1 : c = s + 2 := by
      have hcnt := hR (s + 2)
      rw [if_pos (by omega)] at hcnt
      have hm2 : s + 2 ∈ A ++ (List.replicate k (s + 1) ++ c :: C') :=
        List.count_pos_iff.mp (by omega)
      have hc := hmemC c (by simp)
      rcases List.mem_append.mp hm2 with h | h
      · have := hcA _ h; omega
      · rcases List.mem_append.mp h with h | h
        · have := List.eq_of_mem_replicate h; omega
        · rcases List.mem_cons.mp h with h | h
          · omega
          · have := hallC _ h; omega
    subst hc1
    have hCrep : (s + 2) :: C' = List.replicate (C'.length + 1) (s + 2) := by
      rw [List.eq_replicate_iff]; refine ⟨by simp, ?_⟩
      intro b hb; rcases List.mem_cons.mp hb with h | h
      · exact h
      · exact hallC b h
    have htb : ∀ y, [s + 2, y] <+ A → y = s + 2 := by
      intro y hy
      have hyA : y ∈ A := hy.subset (by simp)
      have h1 := hcA y hyA
      by_contra hne
      have hs3 : [s + 2, y] ++ [s + 2] <+ A ++ (List.replicate k (s + 1) ++ (s + 2) :: C') :=
        hy.append ((List.singleton_sublist.mpr (by simp)))
      exact hA _ _ _ hs3 (Or.inl ⟨rfl, by omega⟩)
    have hAt := tail_block (s + 2) A htb
    set A1 := A.filter (· ≠ s + 2) with hA1
    set t := A.count (s + 2) with ht
    have hcnt := hR (s + 2)
    rw [if_pos (by omega), List.count_append, List.count_append, count_rep, if_neg (by omega),
      hCrep, count_rep, if_pos rfl] at hcnt
    refine ⟨C'.length, by omega, A1, ⟨fun i => ?_, hA.sub ?_⟩, ?_⟩
    · by_cases hi : i = s + 2
      · subst hi
        rw [if_neg (by omega)]
        exact List.count_eq_zero.mpr (by simp [hA1, List.mem_filter])
      · have hci : A1.count i = A.count i := List.count_filter (by simp [hi])
        rw [hci]
        have := hR i
        rw [List.count_append, List.count_append, count_rep, hCrep, count_rep, if_neg hi] at this
        by_cases hi1 : i = s + 1
        · subst hi1; rw [List.count_eq_zero.mpr hmA, if_neg (by omega)]
        · rw [if_neg hi1] at this; split_ifs at this ⊢ <;> omega
    · exact (List.filter_sublist).trans (List.sublist_append_left _ _)
    · conv_lhs => rw [hAt, hCrep]
      have : t = k - 1 - C'.length := by omega
      simp only [suf, this, List.append_assoc]


lemma T_zero (k s : ℕ) : T k s 0 = {[]} := by
  ext w
  simp only [T, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hR, -⟩
    rcases w with _ | ⟨x, w⟩
    · rfl
    · have := hR.mem (List.mem_cons_self (a := x) (l := w)); omega
  · rintro rfl
    exact ⟨fun i => by simp, fun x y z h => by simp at h⟩

lemma T_one (k s : ℕ) : T k s 1 = {List.replicate k (s + 1)} := by
  ext w
  simp only [T, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hR, -⟩
    have hall : ∀ b ∈ w, b = s + 1 := fun b hb => by have := hR.mem hb; omega
    rw [List.eq_replicate_iff]
    refine ⟨?_, hall⟩
    rw [← List.count_eq_length.mpr (fun b hb => (hall b hb).symm), hR, if_pos (by omega)]
  · rintro rfl
    exact ⟨fun i => by rw [count_rep]; split_ifs <;> omega, av_replicate _ _⟩

lemma T_succ_succ {k : ℕ} (hk : 1 ≤ k) (s n : ℕ) : T k s (n + 2) =
    (fun u => u ++ List.replicate k (s + 1)) '' T k (s + 1) (n + 1) ∪
      (fun p : ℕ × List ℕ => p.2 ++ suf k (s + 1) p.1) '' (Set.Iio k ×ˢ T k (s + 2) n) := by
  ext w
  constructor
  · intro hw
    rcases decomp hk hw with ⟨u, hu, rfl⟩ | ⟨j, hj, u, hu, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨(j, u), ⟨hj, hu⟩, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩)
    · exact build1 hu
    · exact build2 hj hu

lemma suf_len (k m j : ℕ) (hj : j < k) : (suf k m j).length = 2 * k := by
  simp [suf]; omega

lemma take_suf (k m j : ℕ) (hj : j < k) :
    (suf k m j).take k = List.replicate (k - 1 - j) (m + 1) ++ List.replicate (j + 1) m := by
  unfold suf
  rw [List.append_assoc, List.take_append, List.take_append]
  simp only [List.length_replicate, List.take_replicate]
  rw [show min k (k - 1 - j) = k - 1 - j by omega, show min (k - (k - 1 - j)) k = j + 1 by omega,
    show k - (k - 1 - j) - k = 0 by omega, Nat.zero_min, List.replicate_zero, List.append_nil]

lemma suf_inj (k m j j' : ℕ) (hj : j < k) (hj' : j' < k) (h : suf k m j = suf k m j') :
    j = j' := by
  have := congrArg (fun l => (l.take k).count m) h
  simp only [take_suf k m _ hj, take_suf k m _ hj', List.count_append, count_rep,
    if_neg (show m ≠ m + 1 by omega)] at this
  simp at this
  omega

lemma T_finite {k : ℕ} (hk : 1 ≤ k) : ∀ n s, (T k s n).Finite
  | 0, s => by rw [T_zero]; exact Set.finite_singleton _
  | 1, s => by rw [T_one]; exact Set.finite_singleton _
  | n + 2, s => by
    rw [T_succ_succ hk]
    exact ((T_finite hk (n + 1) (s + 1)).image _).union
      (((Set.finite_Iio k).prod (T_finite hk n (s + 2))).image _)

lemma T_ncard {k : ℕ} (hk : 1 ≤ k) : ∀ n s, (T k s n).ncard = a k n
  | 0, s => by rw [T_zero]; simp [a]
  | 1, s => by rw [T_one]; simp [a]
  | n + 2, s => by
    have hdisj : Disjoint ((fun u => u ++ List.replicate k (s + 1)) '' T k (s + 1) (n + 1))
        ((fun p : ℕ × List ℕ => p.2 ++ suf k (s + 1) p.1) '' (Set.Iio k ×ˢ T k (s + 2) n)) := by
      rw [Set.disjoint_left]
      rintro w ⟨u, -, rfl⟩ ⟨⟨j, u'⟩, ⟨hj, -⟩, he⟩
      have := congrArg List.getLast? he
      simp only [suf, List.getLast?_append, List.getLast?_replicate] at this
      simp at this
      split_ifs at this <;> simp_all <;> omega
    have hinj : Set.InjOn (fun p : ℕ × List ℕ => p.2 ++ suf k (s + 1) p.1)
        (Set.Iio k ×ˢ T k (s + 2) n) := by
      rintro ⟨j, u⟩ ⟨hj, hu⟩ ⟨j', u'⟩ ⟨hj', hu'⟩ he
      simp only [Set.mem_Iio] at he hj hj'
      have hl := congrArg List.length he
      simp only [List.length_append, suf_len k _ _ hj, suf_len k _ _ hj'] at hl
      obtain ⟨h1, h2⟩ := List.append_inj he (by omega)
      rw [h1, suf_inj k _ _ _ hj hj' h2]
    have hIio : (Set.Iio k).ncard = k := by
      rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    rw [T_succ_succ hk, Set.ncard_union_eq hdisj ((T_finite hk _ _).image _)
      (((Set.finite_Iio k).prod (T_finite hk n (s + 2))).image _),
      Set.ncard_image_of_injective _ (List.append_left_injective _),
      hinj.ncard_image, Set.ncard_prod, T_ncard hk, T_ncard hk, hIio, a]

theorem main_proof : type_of% @OMA.S_arxiv_2312_16052.main := by
  intro k n hk
  have : {w : List ℕ | IsRegular k n w ∧ Avoids w} = T k 0 n := by
    ext w
    simp only [Set.mem_setOf_eq, T, OMA.S_arxiv_2312_16052.IsRegular, avoids_iff]
    unfold R
    have : ∀ i : ℕ, (1 ≤ i ∧ i ≤ n) ↔ (0 < i ∧ i ≤ 0 + n) := fun i => by omega
    simp only [this]
  rw [this, T_ncard hk]

end OMA.P_arxiv_2312_16052

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16052.main :=
  OMA.P_arxiv_2312_16052.main_proof
