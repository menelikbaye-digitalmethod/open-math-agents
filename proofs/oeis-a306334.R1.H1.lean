import OMAReductions.R_oeis_a306334_R1
import Mathlib

/-!
# Linear recurrence for linear hydrocarbon molecules (OEIS A306334)

We prove `OMA.R_oeis_a306334_R1.H1`: for every `n ≥ 10`,
`(a n : ℤ) = 2 * a (n - 1) + 3 * a (n - 2) - 5 * a (n - 3) - a (n - 4) - 2 * a (n - 6) +
  3 * a (n - 7) + a (n - 8) - a (n - 9)`.

Let `T m` be the number of valid bond lists of length `m`, and `P m` the number of palindromic
valid bond lists of length `m`.
1. By counting equivalence classes of size `1` (palindromes) and size `2` (non-palindromic
   reversal pairs), `2 * a n = T (n - 1) + P (n - 1)`.
2. Grouping nonempty valid lists by their first bond order (`1`, `2`, or `3`) gives a 3-state
   linear recurrence with characteristic polynomial `1 - 2x - x^2 + x^3`, so
   `T (m + 3) = 2 * T (m + 2) + T (m + 1) - T m` for all `m ≥ 0`.
3. Palindromic valid lists of length `2k` correspond bijectively to valid lists of length `k`
   starting with `1` or `2`, and those of length `2k + 1` to all valid lists of length `k + 1`,
   so `P (m + 6) = 2 * P (m + 4) + P (m + 2) - P m` for all `m ≥ 0`.
4. Multiplying the two annihilating operators yields the stated order-9 recurrence for `T + P`,
   hence for `a n`.
-/

open OMA.S_oeis_a306334

namespace A306334H1Proof

private def stepSets : ℕ → Finset (List ℕ) × Finset (List ℕ) × Finset (List ℕ)
  | 0 => (∅, ∅, ∅)
  | 1 => ({[1]}, {[2]}, {[3]})
  | m + 2 =>
    let (s1, s2, s3) := stepSets (m + 1)
    ((s1 ∪ s2 ∪ s3).image (1 :: ·), (s1 ∪ s2).image (2 :: ·), s1.image (3 :: ·))

private def s1 (m : ℕ) : Finset (List ℕ) := (stepSets m).1
private def s2 (m : ℕ) : Finset (List ℕ) := (stepSets m).2.1
private def s3 (m : ℕ) : Finset (List ℕ) := (stepSets m).2.2

private def allValid : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => s1 (m + 1) ∪ s2 (m + 1) ∪ s3 (m + 1)

private lemma mem_stepSets_iff :
    ∀ m : ℕ, 1 ≤ m →
      (∀ l, l ∈ s1 m ↔ l.length = m ∧ Valid l ∧ l.head? = some 1) ∧
      (∀ l, l ∈ s2 m ↔ l.length = m ∧ Valid l ∧ l.head? = some 2) ∧
      (∀ l, l ∈ s3 m ↔ l.length = m ∧ Valid l ∧ l.head? = some 3) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> intro l <;>
        simp only [s1, s2, s3, stepSets, Finset.mem_singleton]
      · constructor
        · rintro rfl; exact ⟨rfl, ⟨by simp, List.isChain_singleton _⟩, rfl⟩
        · rintro ⟨hlen, _, hhd⟩
          cases l with
          | nil => simp at hlen
          | cons a t =>
            cases t with
            | nil => simp at hhd; subst hhd; rfl
            | cons _ _ => simp at hlen
      · constructor
        · rintro rfl; exact ⟨rfl, ⟨by simp, List.isChain_singleton _⟩, rfl⟩
        · rintro ⟨hlen, _, hhd⟩
          cases l with
          | nil => simp at hlen
          | cons a t =>
            cases t with
            | nil => simp at hhd; subst hhd; rfl
            | cons _ _ => simp at hlen
      · constructor
        · rintro rfl; exact ⟨rfl, ⟨by simp, List.isChain_singleton _⟩, rfl⟩
        · rintro ⟨hlen, _, hhd⟩
          cases l with
          | nil => simp at hlen
          | cons a t =>
            cases t with
            | nil => simp at hhd; subst hhd; rfl
            | cons _ _ => simp at hlen
    | succ m' =>
      obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
      refine ⟨?_, ?_, ?_⟩ <;> intro l
      · have h_eq : s1 (m' + 2) = (s1 (m' + 1) ∪ s2 (m' + 1) ∪ s3 (m' + 1)).image (1 :: ·) := rfl
        rw [h_eq]
        simp only [Finset.mem_image, Finset.mem_union, ih1, ih2, ih3]
        constructor
        · rintro ⟨t, (⟨hlen, hval, hhd⟩ | ⟨hlen, hval, hhd⟩) | ⟨hlen, hval, hhd⟩, rfl⟩ <;>
          · refine ⟨by simp [hlen], ⟨?_, ?_⟩, rfl⟩
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · left; rfl
              · exact hval.1 x hx
            · cases t with
              | nil => simp at hhd
              | cons b u =>
                simp only [List.head?_cons, Option.some.injEq] at hhd
                subst hhd
                exact List.isChain_cons_cons.2 ⟨by omega, hval.2⟩
        · rintro ⟨hlen, hval, hhd⟩
          cases l with
          | nil => simp at hhd
          | cons a t =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            cases t with
            | nil => simp at hlen
            | cons b u =>
              have hb : b = 1 ∨ b = 2 ∨ b = 3 := hval.1 b (by simp)
              have hch := List.isChain_cons_cons.1 hval.2
              have hval_t : Valid (b :: u) := ⟨fun x hx => hval.1 x (List.mem_cons_of_mem _ hx), hch.2⟩
              refine ⟨b :: u, ?_, rfl⟩
              rcases hb with rfl | rfl | rfl
              · exact Or.inl (Or.inl ⟨by simpa using hlen, hval_t, rfl⟩)
              · exact Or.inl (Or.inr ⟨by simpa using hlen, hval_t, rfl⟩)
              · exact Or.inr ⟨by simpa using hlen, hval_t, rfl⟩
      · have h_eq : s2 (m' + 2) = (s1 (m' + 1) ∪ s2 (m' + 1)).image (2 :: ·) := rfl
        rw [h_eq]
        simp only [Finset.mem_image, Finset.mem_union, ih1, ih2]
        constructor
        · rintro ⟨t, ⟨hlen, hval, hhd⟩ | ⟨hlen, hval, hhd⟩, rfl⟩ <;>
          · refine ⟨by simp [hlen], ⟨?_, ?_⟩, rfl⟩
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · right; left; rfl
              · exact hval.1 x hx
            · cases t with
              | nil => simp at hhd
              | cons b u =>
                simp only [List.head?_cons, Option.some.injEq] at hhd
                subst hhd
                exact List.isChain_cons_cons.2 ⟨by omega, hval.2⟩
        · rintro ⟨hlen, hval, hhd⟩
          cases l with
          | nil => simp at hhd
          | cons a t =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            cases t with
            | nil => simp at hlen
            | cons b u =>
              have hb : b = 1 ∨ b = 2 ∨ b = 3 := hval.1 b (by simp)
              have hch := List.isChain_cons_cons.1 hval.2
              have hval_t : Valid (b :: u) := ⟨fun x hx => hval.1 x (List.mem_cons_of_mem _ hx), hch.2⟩
              refine ⟨b :: u, ?_, rfl⟩
              rcases hb with rfl | rfl | rfl
              · exact Or.inl ⟨by simpa using hlen, hval_t, rfl⟩
              · exact Or.inr ⟨by simpa using hlen, hval_t, rfl⟩
              · omega
      · have h_eq : s3 (m' + 2) = (s1 (m' + 1)).image (3 :: ·) := rfl
        rw [h_eq]
        simp only [Finset.mem_image, ih1]
        constructor
        · rintro ⟨t, ⟨hlen, hval, hhd⟩, rfl⟩
          refine ⟨by simp [hlen], ⟨?_, ?_⟩, rfl⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · right; right; rfl
            · exact hval.1 x hx
          · cases t with
            | nil => simp at hhd
            | cons b u =>
              simp only [List.head?_cons, Option.some.injEq] at hhd
              subst hhd
              exact List.isChain_cons_cons.2 ⟨by omega, hval.2⟩
        · rintro ⟨hlen, hval, hhd⟩
          cases l with
          | nil => simp at hhd
          | cons a t =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            cases t with
            | nil => simp at hlen
            | cons b u =>
              have hb : b = 1 ∨ b = 2 ∨ b = 3 := hval.1 b (by simp)
              have hch := List.isChain_cons_cons.1 hval.2
              have hval_t : Valid (b :: u) := ⟨fun x hx => hval.1 x (List.mem_cons_of_mem _ hx), hch.2⟩
              refine ⟨b :: u, ?_, rfl⟩
              rcases hb with rfl | rfl | rfl
              · exact ⟨by simpa using hlen, hval_t, rfl⟩
              · omega
              · omega

private lemma mem_allValid_iff (m : ℕ) (l : List ℕ) :
    l ∈ allValid m ↔ l.length = m ∧ Valid l := by
  cases m with
  | zero =>
    simp only [allValid, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, ⟨by simp, List.isChain_nil⟩⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ m =>
    obtain ⟨h1, h2, h3⟩ := mem_stepSets_iff (m + 1) (by omega)
    simp only [allValid, Finset.mem_union, h1, h2, h3]
    constructor
    · rintro ((⟨hl, hv, _⟩ | ⟨hl, hv, _⟩) | ⟨hl, hv, _⟩) <;> exact ⟨hl, hv⟩
    · rintro ⟨hl, hv⟩
      cases l with
      | nil => simp at hl
      | cons a t =>
        have ha : a = 1 ∨ a = 2 ∨ a = 3 := hv.1 a (by simp)
        rcases ha with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨hl, hv, rfl⟩)
        · exact Or.inl (Or.inr ⟨hl, hv, rfl⟩)
        · exact Or.inr ⟨hl, hv, rfl⟩

private def t1 (m : ℕ) : ℕ := (s1 m).card
private def t2 (m : ℕ) : ℕ := (s2 m).card
private def t3 (m : ℕ) : ℕ := (s3 m).card
private def T (m : ℕ) : ℕ := (allValid m).card
private def P (m : ℕ) : ℕ := ((allValid m).filter fun l => l = l.reverse).card

private lemma disj_12 (m : ℕ) (hm : 1 ≤ m) : Disjoint (s1 m) (s2 m) := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  have := (mem_stepSets_iff m hm).1 l
  have := (mem_stepSets_iff m hm).2.1 l
  have ha := (this.1 h2).2.2
  have hb := ((mem_stepSets_iff m hm).1 l).1 h1
  rw [hb.2.2] at ha
  simp at ha

private lemma disj_13 (m : ℕ) (hm : 1 ≤ m) : Disjoint (s1 m) (s3 m) := by
  rw [Finset.disjoint_left]
  intro l h1 h3
  have ha := (((mem_stepSets_iff m hm).1 l).1 h1).2.2
  have hb := (((mem_stepSets_iff m hm).2.2 l).1 h3).2.2
  rw [ha] at hb
  simp at hb

private lemma disj_23 (m : ℕ) (hm : 1 ≤ m) : Disjoint (s2 m) (s3 m) := by
  rw [Finset.disjoint_left]
  intro l h2 h3
  have ha := (((mem_stepSets_iff m hm).2.1 l).1 h2).2.2
  have hb := (((mem_stepSets_iff m hm).2.2 l).1 h3).2.2
  rw [ha] at hb
  simp at hb

private lemma t_step (m : ℕ) (hm : 1 ≤ m) :
    t1 (m + 1) = t1 m + t2 m + t3 m ∧
    t2 (m + 1) = t1 m + t2 m ∧
    t3 (m + 1) = t1 m ∧
    T m = t1 m + t2 m + t3 m := by
  have hd12 := disj_12 m hm
  have hd13 := disj_13 m hm
  have hd23 := disj_23 m hm
  have hd12_3 : Disjoint (s1 m ∪ s2 m) (s3 m) := Finset.disjoint_union_left.2 ⟨hd13, hd23⟩
  cases m with
  | zero => omega
  | succ m' =>
    have h1 : t1 (m' + 2) = t1 (m' + 1) + t2 (m' + 1) + t3 (m' + 1) := by
      have hcard : t1 (m' + 2) = ((s1 (m' + 1) ∪ s2 (m' + 1) ∪ s3 (m' + 1)).image (1 :: ·)).card := by
        simp [t1, s1, s2, s3, stepSets]
      rw [hcard, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
      rfl
    have h2 : t2 (m' + 2) = t1 (m' + 1) + t2 (m' + 1) := by
      have hcard : t2 (m' + 2) = ((s1 (m' + 1) ∪ s2 (m' + 1)).image (2 :: ·)).card := by
        simp [t2, s1, s2, stepSets]
      rw [hcard, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        Finset.card_union_of_disjoint hd12]
      rfl
    have h3 : t3 (m' + 2) = t1 (m' + 1) := by
      have hcard : t3 (m' + 2) = ((s1 (m' + 1)).image (3 :: ·)).card := rfl
      rw [hcard, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      rfl
    have hT : T (m' + 1) = t1 (m' + 1) + t2 (m' + 1) + t3 (m' + 1) := by
      unfold T allValid t1 t2 t3
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
    exact ⟨h1, h2, h3, hT⟩

private lemma t1_rec (m : ℕ) (hm : 1 ≤ m) :
    (t1 (m + 3) : ℤ) = 2 * t1 (m + 2) + t1 (m + 1) - t1 m := by
  have s0 := t_step m hm
  have s1 := t_step (m + 1) (by omega)
  have s2 := t_step (m + 2) (by omega)
  simp only [Nat.add_assoc, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl] at s1 s2
  omega

private lemma T_rec (m : ℕ) :
    (T (m + 3) : ℤ) = 2 * T (m + 2) + T (m + 1) - T m := by
  cases m with
  | zero => decide
  | succ m' =>
    have h0 := (t_step (m' + 1) (by omega)).2.2.2
    have h1 := (t_step (m' + 2) (by omega)).2.2.2
    have h2 := (t_step (m' + 3) (by omega)).2.2.2
    have h3 := (t_step (m' + 4) (by omega)).2.2.2
    have e0 := (t_step (m' + 1) (by omega)).1
    have e1 := (t_step (m' + 2) (by omega)).1
    have e2 := (t_step (m' + 3) (by omega)).1
    have e3 := (t_step (m' + 4) (by omega)).1
    have hr := t1_rec (m' + 2) (by omega)
    simp only [Nat.add_assoc, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl,
      show 3 + 1 = 4 from rfl, show 4 + 1 = 5 from rfl] at e0 e1 e2 e3 hr ⊢
    omega

private lemma valid_reverse {l : List ℕ} (hl : Valid l) : Valid l.reverse := by
  refine ⟨fun x hx => hl.1 x (List.mem_reverse.1 hx), ?_⟩
  rw [List.isChain_reverse]
  exact hl.2.imp fun x y h => by omega

private lemma valid_append_iff {u v : List ℕ} :
    Valid (u ++ v) ↔ Valid u ∧ Valid v ∧
      ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, a + b ≤ 4 := by
  unfold Valid
  rw [List.isChain_append]
  constructor
  · rintro ⟨hall, h1, h2, h3⟩
    exact ⟨⟨fun x hx => hall x (List.mem_append_left _ hx), h1⟩,
      ⟨fun x hx => hall x (List.mem_append_right _ hx), h2⟩, h3⟩
  · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, h3⟩
    refine ⟨fun x hx => ?_, hu2, hv2, h3⟩
    rcases List.mem_append.1 hx with h | h
    · exact hu1 x h
    · exact hv1 x h

private lemma P_even (k : ℕ) (hk : 1 ≤ k) : P (2 * k) = t1 k + t2 k := by
  unfold P t1 t2
  rw [← Finset.card_union_of_disjoint (disj_12 k hk)]
  have hEq : (allValid (2 * k)).filter (fun l => l = l.reverse) =
      (s1 k ∪ s2 k).image (fun u => u.reverse ++ u) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union, mem_allValid_iff]
    obtain ⟨h1, h2, _⟩ := mem_stepSets_iff k hk
    simp only [h1, h2]
    constructor
    · rintro ⟨⟨hlen, hval⟩, hrev⟩
      let u := l.drop k
      have hu_len : u.length = k := by simp [u, hlen]; omega
      have htake_len : (l.take k).length = k := by simp [hlen]; omega
      have hsplit : l = l.take k ++ u := (List.take_append_drop k l).symm
      have hrev_eq : l.take k = u.reverse := by
        have h := congrArg (List.take k) hrev
        rw [List.take_reverse] at h
        have hsub : l.length - k = k := by omega
        rw [hsub] at h
        exact h
      have hlu : l = u.reverse ++ u := by rw [← hrev_eq]; exact hsplit
      rw [hlu, valid_append_iff] at hval
      refine ⟨u, ?_, hlu.symm⟩
      cases hu_eq : u with
      | nil => simp [hu_eq] at hu_len; omega
      | cons c rest =>
        have hc : c = 1 ∨ c = 2 ∨ c = 3 := hval.2.1.1 c (by simp [hu_eq])
        have hmid := hval.2.2 c (by simp [hu_eq]) c (by simp [hu_eq])
        rcases hc with rfl | rfl | rfl
        · rw [← hu_eq]; exact Or.inl ⟨hu_len, hval.2.1, by simp [hu_eq]⟩
        · rw [← hu_eq]; exact Or.inr ⟨hu_len, hval.2.1, by simp [hu_eq]⟩
        · omega
    · rintro ⟨u, ⟨hlen, hval, hhd⟩ | ⟨hlen, hval, hhd⟩, rfl⟩ <;>
      · refine ⟨⟨by simp [hlen]; omega, ?_⟩, by simp⟩
        rw [valid_append_iff]
        refine ⟨valid_reverse hval, hval, ?_⟩
        intro a ha b hb
        rw [List.getLast?_reverse] at ha
        rw [hhd] at ha hb
        simp only [Option.mem_def, Option.some.injEq] at ha hb
        omega
  rw [hEq, Finset.card_image_of_injOn]
  intro u1 hu1 u2 hu2 heq
  rw [Finset.mem_coe, Finset.mem_union] at hu1 hu2
  have hl1 : u1.length = k := by
    rcases hu1 with h | h
    · exact (((mem_stepSets_iff k hk).1 u1).1 h).1
    · exact (((mem_stepSets_iff k hk).2.1 u1).1 h).1
  have hl2 : u2.length = k := by
    rcases hu2 with h | h
    · exact (((mem_stepSets_iff k hk).1 u2).1 h).1
    · exact (((mem_stepSets_iff k hk).2.1 u2).1 h).1
  have := congrArg (List.drop k) heq
  simp [hl1, hl2] at this
  exact this

private lemma P_odd (k : ℕ) : P (2 * k + 1) = T (k + 1) := by
  unfold P T
  have hEq : (allValid (2 * k + 1)).filter (fun l => l = l.reverse) =
      (allValid (k + 1)).image (fun u => u.tail.reverse ++ u) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_image, mem_allValid_iff]
    constructor
    · rintro ⟨⟨hlen, hval⟩, hrev⟩
      let u := l.drop k
      have hu_len : u.length = k + 1 := by simp [u, hlen]; omega
      cases hu_eq : u with
      | nil => simp [hu_eq] at hu_len
      | cons c rest =>
        have hrest_len : rest.length = k := by simp [hu_eq] at hu_len; omega
        have hsplit : l = l.take k ++ (c :: rest) := by
          rw [← hu_eq]; exact (List.take_append_drop k l).symm
        have hrev_eq : l.take k = rest.reverse := by
          have h := congrArg (List.take k) hrev
          rw [List.take_reverse] at h
          have hsub : l.length - k = k + 1 := by omega
          rw [hsub] at h
          have hdrop : l.drop (k + 1) = rest := by
            have : l.drop (k + 1) = (l.drop k).tail := by
              rw [show k + 1 = k + 1 from rfl, ← List.drop_drop, List.drop_one]
            rw [this, show l.drop k = u from rfl, hu_eq]
            rfl
          rw [hdrop] at h
          exact h
        have hlu : l = u.tail.reverse ++ u := by
          rw [hu_eq, List.tail_cons, ← hrev_eq]
          exact hsplit
        have hval_u : Valid u := by
          rw [hlu, valid_append_iff] at hval
          exact hval.2.1
        exact ⟨u, ⟨hu_len, hval_u⟩, hlu.symm⟩
    · rintro ⟨u, ⟨hlen, hval⟩, rfl⟩
      cases u with
      | nil => simp at hlen
      | cons c rest =>
        have hrest_len : rest.length = k := by simp at hlen; omega
        have hval_rest : Valid rest :=
          ⟨fun x hx => hval.1 x (List.mem_cons_of_mem _ hx), (List.isChain_cons.1 hval.2).2⟩
        refine ⟨⟨by simp [hrest_len]; omega, ?_⟩, by simp⟩
        rw [List.tail_cons, valid_append_iff]
        refine ⟨valid_reverse hval_rest, hval, ?_⟩
        intro a ha b hb
        rw [List.getLast?_reverse] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        cases rest with
        | nil => simp at ha
        | cons d rest' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
          subst ha
          have := (List.isChain_cons_cons.1 hval.2).1
          omega
  rw [hEq, Finset.card_image_of_injOn]
  intro u1 hu1 u2 hu2 heq
  rw [Finset.mem_coe, mem_allValid_iff] at hu1 hu2
  have hl1 : u1.tail.length = k := by simp [hu1.1]
  have hl2 : u2.tail.length = k := by simp [hu2.1]
  have := congrArg (List.drop k) heq
  simp [hl1, hl2] at this
  exact this

private lemma P_rec (m : ℕ) :
    (P (m + 6) : ℤ) = 2 * P (m + 4) + P (m + 2) - P m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k]
    cases k with
    | zero =>
      rw [show 2 * 0 + 6 = 2 * 3 by omega, show 2 * 0 + 4 = 2 * 2 by omega,
        show 2 * 0 + 2 = 2 * 1 by omega, show 2 * 0 = 0 by omega,
        P_even 3 (by omega), P_even 2 (by omega), P_even 1 (by omega)]
      decide
    | succ k' =>
      rw [show 2 * (k' + 1) + 6 = 2 * (k' + 4) by omega,
        show 2 * (k' + 1) + 4 = 2 * (k' + 3) by omega,
        show 2 * (k' + 1) + 2 = 2 * (k' + 2) by omega,
        P_even (k' + 4) (by omega), P_even (k' + 3) (by omega),
        P_even (k' + 2) (by omega), P_even (k' + 1) (by omega)]
      have s1 := t_step (k' + 1) (by omega)
      have s2 := t_step (k' + 2) (by omega)
      have s3 := t_step (k' + 3) (by omega)
      have s4 := t_step (k' + 4) (by omega)
      have hr1 := t1_rec (k' + 1) (by omega)
      have hr2 := t1_rec (k' + 2) (by omega)
      simp only [Nat.add_assoc, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl,
        show 3 + 1 = 4 from rfl, show 4 + 1 = 5 from rfl] at s1 s2 s3 s4 hr1 hr2
      omega
  · rw [show 2 * k + 1 + 6 = 2 * (k + 3) + 1 by omega,
      show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      P_odd (k + 3), P_odd (k + 2), P_odd (k + 1), P_odd k]
    exact T_rec (k + 1)

private lemma same_eqv (n : ℕ) : Equivalence (Same n) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro _ _ hxy
    rcases hxy with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, List.reverse_reverse])
  · intro _ _ _ hxy hyz
    rcases hxy with h1 | h1 <;> rcases hyz with h2 | h2
    · exact Or.inl (h2.trans h1)
    · exact Or.inr (by rw [h2, h1])
    · exact Or.inr (by rw [h2, h1])
    · exact Or.inl (by rw [h2, h1, List.reverse_reverse])

private lemma same_of_eqvGen {n : ℕ} {x y : Chains n}
    (hrel : Relation.EqvGen (Same n) x y) : Same n x y := by
  induction hrel with
  | rel _ _ h => exact h
  | refl _ => exact (same_eqv n).refl _
  | symm _ _ _ ih => exact (same_eqv n).symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact (same_eqv n).trans ih1 ih2

private def fallbackChain (n : ℕ) : Chains n :=
  ⟨List.replicate (n - 1) 1, by
    refine ⟨by simp, ?_, ?_⟩
    · intro x hx; rw [List.mem_replicate] at hx; left; exact hx.2
    · rw [List.isChain_iff_getElem]; intro i hi; simp⟩

private def qmap (n : ℕ) (l : List ℕ) : Quot (Same n) :=
  if h : l ∈ allValid (n - 1) then Quot.mk (Same n) ⟨l, (mem_allValid_iff (n - 1) l).1 h⟩
  else Quot.mk (Same n) (fallbackChain n)

private lemma qmap_of_mem {n : ℕ} {l : List ℕ} (h : l ∈ allValid (n - 1)) :
    qmap n l = Quot.mk (Same n) ⟨l, (mem_allValid_iff (n - 1) l).1 h⟩ :=
  dif_pos h

open scoped Classical in
private lemma a_eq_card_image (n : ℕ) :
    a n = ((allValid (n - 1)).image (qmap n)).card := by
  unfold a
  have hsurj : ((allValid (n - 1)).image (qmap n) : Set (Quot (Same n))) = Set.univ := by
    ext q
    simp only [Set.mem_univ, iff_true, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    induction q using Quot.ind with
    | _ c =>
      have hc : c.1 ∈ allValid (n - 1) := (mem_allValid_iff (n - 1) c.1).2 c.2
      exact ⟨c.1, hc, by rw [qmap_of_mem hc]; rfl⟩
  have hfin : Finite (Quot (Same n)) :=
    Finite.of_surjective
      (fun x : {l // l ∈ allValid (n - 1)} => Quot.mk (Same n) ⟨x.1, (mem_allValid_iff (n - 1) x.1).1 x.2⟩)
      fun q => by
        induction q using Quot.ind with
        | _ c => exact ⟨⟨c.1, (mem_allValid_iff (n - 1) c.1).2 c.2⟩, rfl⟩
  let _ : Fintype (Quot (Same n)) := Fintype.ofFinite (Quot (Same n))
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  congr 1
  ext q
  simp only [Finset.mem_univ, true_iff]
  have h := Set.ext_iff.1 hsurj q
  simpa using h

open scoped Classical in
private lemma fiber_eq_pair {n : ℕ} {l0 : List ℕ} (hl0 : l0 ∈ allValid (n - 1)) :
    ((allValid (n - 1)).filter fun l => qmap n l = qmap n l0) = {l0, l0.reverse} := by
  have hrev_mem : l0.reverse ∈ allValid (n - 1) := by
    have hv := (mem_allValid_iff (n - 1) l0).1 hl0
    exact (mem_allValid_iff (n - 1) l0.reverse).2 ⟨by simp [hv.1], valid_reverse hv.2⟩
  ext l
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hl, heq⟩
    rw [qmap_of_mem hl, qmap_of_mem hl0] at heq
    have hsame := same_of_eqvGen (Quot.eq.1 heq)
    rcases hsame with h | h
    · dsimp only at h; exact Or.inl h.symm
    · dsimp only at h; exact Or.inr (by rw [h, List.reverse_reverse])
  · rintro (rfl | rfl)
    · exact ⟨hl0, rfl⟩
    · refine ⟨hrev_mem, ?_⟩
      rw [qmap_of_mem hrev_mem, qmap_of_mem hl0]
      exact Quot.sound (Or.inr (List.reverse_reverse l0).symm)

open scoped Classical in
private lemma fiber_sum_two {n : ℕ} {q : Quot (Same n)}
    (hq : q ∈ (allValid (n - 1)).image (qmap n)) :
    ((allValid (n - 1)).filter fun l => qmap n l = q).card +
      (if ∃ l ∈ allValid (n - 1), qmap n l = q ∧ l = l.reverse then 1 else 0) = 2 := by
  rw [Finset.mem_image] at hq
  rcases hq with ⟨l0, hl0, rfl⟩
  have hfilt := fiber_eq_pair hl0
  rw [hfilt]
  by_cases hpal : l0 = l0.reverse
  · have hpair : ({l0, l0.reverse} : Finset (List ℕ)) = {l0} := by
      rw [← hpal]; simp
    rw [hpair, Finset.card_singleton, if_pos ⟨l0, hl0, rfl, hpal⟩]
  · have hpair : ({l0, l0.reverse} : Finset (List ℕ)).card = 2 := Finset.card_pair hpal
    have hno : ¬ ∃ l ∈ allValid (n - 1), qmap n l = qmap n l0 ∧ l = l.reverse := by
      rintro ⟨l, hl, heq, hlpal⟩
      have hmem : l ∈ (allValid (n - 1)).filter (fun x => qmap n x = qmap n l0) :=
        Finset.mem_filter.2 ⟨hl, heq⟩
      rw [hfilt, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hpal hlpal
      · exact hpal (by simpa using hlpal.symm)
    rw [hpair, if_neg hno]

open scoped Classical in
private lemma sum_fibers_eq_T (n : ℕ) :
    (∑ q ∈ (allValid (n - 1)).image (qmap n),
      ((allValid (n - 1)).filter fun l => qmap n l = q).card) = T (n - 1) := by
  unfold T
  rw [← Finset.card_biUnion]
  · congr 1
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, _, hl, _⟩; exact hl
    · intro hl; exact ⟨qmap n l, ⟨l, hl, rfl⟩, hl, rfl⟩
  · intro q1 _ q2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

open scoped Classical in
private lemma sum_pals_eq_P (n : ℕ) :
    (∑ q ∈ (allValid (n - 1)).image (qmap n),
      if ∃ l ∈ allValid (n - 1), qmap n l = q ∧ l = l.reverse then 1 else 0) = P (n - 1) := by
  rw [← Finset.card_filter (p := fun q => ∃ l ∈ allValid (n - 1), qmap n l = q ∧ l = l.reverse)]
  have hbij : ((allValid (n - 1)).image (qmap n)).filter
      (fun q => ∃ l ∈ allValid (n - 1), qmap n l = q ∧ l = l.reverse) =
      ((allValid (n - 1)).filter fun l => l = l.reverse).image (qmap n) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, l, hl, rfl, hpal⟩; exact ⟨l, ⟨hl, hpal⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hpal⟩, rfl⟩; exact ⟨⟨l, hl, rfl⟩, l, hl, rfl, hpal⟩
  rw [hbij, Finset.card_image_of_injOn]
  · unfold P
    refine congrArg Finset.card ?_
    ext l
    simp only [Finset.mem_filter]
  · intro l1 hl1 l2 hl2 heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hl1 hl2
    rw [qmap_of_mem hl1.1, qmap_of_mem hl2.1] at heq
    have hsame := same_of_eqvGen (Quot.eq.1 heq)
    rcases hsame with h | h
    · dsimp only at h; exact h.symm
    · dsimp only at h; rw [← hl1.2] at h; exact h.symm

open scoped Classical in
private lemma two_mul_a (n : ℕ) : 2 * a n = T (n - 1) + P (n - 1) := by
  have hsum : ∑ q ∈ (allValid (n - 1)).image (qmap n),
      (((allValid (n - 1)).filter fun l => qmap n l = q).card +
        (if ∃ l ∈ allValid (n - 1), qmap n l = q ∧ l = l.reverse then 1 else 0)) =
      ∑ _q ∈ (allValid (n - 1)).image (qmap n), 2 :=
    Finset.sum_congr rfl fun q hq => fiber_sum_two hq
  rw [Finset.sum_add_distrib, sum_fibers_eq_T, sum_pals_eq_P,
    Finset.sum_const, smul_eq_mul, mul_comm, ← a_eq_card_image] at hsum
  exact hsum.symm

private lemma combine_rec (fa fT fP : ℕ → ℤ) (m : ℕ)
    (ha : ∀ k, 2 * fa (k + 1) = fT k + fP k)
    (hT : ∀ k, fT (k + 3) = 2 * fT (k + 2) + fT (k + 1) - fT k)
    (hP : ∀ k, fP (k + 6) = 2 * fP (k + 4) + fP (k + 2) - fP k) :
    fa (m + 10) = 2 * fa (m + 9) + 3 * fa (m + 8) - 5 * fa (m + 7) - fa (m + 6) -
      2 * fa (m + 4) + 3 * fa (m + 3) + fa (m + 2) - fa (m + 1) := by
  have a10 := ha (m + 9); have a9 := ha (m + 8); have a8 := ha (m + 7)
  have a7 := ha (m + 6); have a6 := ha (m + 5); have a4 := ha (m + 3)
  have a3 := ha (m + 2); have a2 := ha (m + 1); have a1 := ha m
  have t6 := hT (m + 6); have t4 := hT (m + 4); have t2 := hT (m + 2); have t0 := hT m
  have p3 := hP (m + 3); have p2 := hP (m + 2); have p1 := hP (m + 1); have p0 := hP m
  simp only [Nat.add_assoc, Nat.reduceAdd] at a10 a9 a8 a7 a6 a4 a3 a2 t6 t4 t2 p3 p2 p1
  linarith

end A306334H1Proof

theorem OMA.solution : OMA.R_oeis_a306334_R1.H1 := by
  intro n hn
  set m := n - 10
  have hn_eq : n = m + 10 := by omega
  have h1 : n - 1 = m + 9 := by omega
  have h2 : n - 2 = m + 8 := by omega
  have h3 : n - 3 = m + 7 := by omega
  have h4 : n - 4 = m + 6 := by omega
  have h6 : n - 6 = m + 4 := by omega
  have h7 : n - 7 = m + 3 := by omega
  have h8 : n - 8 = m + 2 := by omega
  have h9 : n - 9 = m + 1 := by omega
  rw [h1, h2, h3, h4, h6, h7, h8, h9, hn_eq]
  exact A306334H1Proof.combine_rec
    (fun k => (a k : ℤ)) (fun k => (A306334H1Proof.T k : ℤ)) (fun k => (A306334H1Proof.P k : ℤ)) m
    (fun k => by
      have h := A306334H1Proof.two_mul_a (k + 1)
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast h)
    A306334H1Proof.T_rec
    A306334H1Proof.P_rec
