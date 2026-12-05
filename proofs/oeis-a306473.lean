import OMAStatements.S_oeis_a306473

/-!
Let M(n) be the maximum number of distinct nonempty palindromic subsequences
of a binary word of length n. We prove M(n+4) = M(n+2) + M(n) + 4.

Count the palindromes separately by their outer letter. In a word b w b,
the ones starting with b are the singleton b, the pair bb, and b u b for
each nonempty palindrome u in w. An endpoint different from b can be
discarded when counting this class.

If the two endpoints agree, the two classes therefore have inner words
of lengths at most n+2 and n. If the endpoints differ, both inner words
have length at most n+1. Discrete convexity of the proposed bound covers
the latter case. To attain the bound, surround a shorter extremal word
with equal letters, alternating the letter with each new pair of endpoints.
-/

namespace OMA.PalindromeMaximum

open OMA.S_oeis_a306473 List

private def pals (w : List Bool) : Finset (List Bool) :=
  w.sublists.toFinset.filter fun u => u ≠ [] ∧ u.reverse = u

private def outer (b : Bool) (w : List Bool) :=
  (pals w).filter fun u => u.head? = some b

private theorem mem_pals {u w} :
    u ∈ pals w ↔ u.Sublist w ∧ u ≠ [] ∧ u.reverse = u := by
  simp [pals, List.mem_sublists]

private theorem split_count (b : Bool) (w : List Bool) :
    palindromes w = (outer b w).card + (outer (!b) w).card := by
  change (pals w).card = _
  have h : pals w = outer b w ∪ outer (!b) w := by
    ext u
    cases u with
    | nil => simp [outer, mem_pals]
    | cons c t => cases b <;> cases c <;> simp [outer]
  rw [h, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (by
    intro u hu hv
    have h₁ := (Finset.mem_filter.mp hu).2
    have h₂ := (Finset.mem_filter.mp hv).2
    cases b <;> simp_all)

private def wrap (b : Bool) (u : List Bool) := b :: (u ++ [b])

private theorem outer_wrap (b : Bool) (w : List Bool) :
    outer b (wrap b w) = insert [b] (insert [b,b] ((pals w).image (wrap b))) := by
  ext u
  simp only [outer, Finset.mem_filter, mem_pals, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨⟨hs, hn, hr⟩, hh⟩
    cases List.Palindrome.of_reverse_eq hr with
    | nil => contradiction
    | singleton c =>
      have : c = b := by simpa using hh
      simp [this]
    | @cons_concat c v hp =>
      have : c = b := by simpa using hh
      subst c
      by_cases he : v = []
      · simp [he]
      · right; right
        exact ⟨v, ⟨by simpa [wrap] using hs, he, hp.reverse_eq⟩, rfl⟩
  · rintro (rfl | rfl | ⟨v, ⟨hs, hn, hr⟩, rfl⟩)
    · simp [wrap]
    · simp [wrap, List.cons_sublist_cons]
    · simpa [wrap, List.cons_sublist_cons, hr] using hs

private theorem outer_wrap_count (b : Bool) (w : List Bool) :
    (outer b (wrap b w)).card = palindromes w + 2 := by
  rw [outer_wrap, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective]
  · rfl
  · intro u v h
    simpa [wrap] using h
  · simp only [Finset.mem_image, not_exists]
    rintro v ⟨hv, he⟩
    have := congrArg List.length he
    simp [wrap] at this
    exact (mem_pals.mp hv).2.1 (by simpa using this)
  · simp [wrap]

private theorem strip_left (b c : Bool) (w : List Bool) (hne : c ≠ b) :
    outer b (c :: w) = outer b w := by
  ext u
  simp only [outer, Finset.mem_filter, mem_pals, List.sublist_cons_iff]
  constructor
  · rintro ⟨⟨hs, hn, hr⟩, hh⟩
    rcases hs with h | ⟨t, rfl, h⟩
    · exact ⟨⟨h, hn, hr⟩, hh⟩
    · simp [hne] at hh
  · rintro ⟨⟨hs, hn, hr⟩, hh⟩
    exact ⟨⟨Or.inl hs, hn, hr⟩, hh⟩

private theorem outer_reverse (b : Bool) (w : List Bool) :
    outer b w.reverse = outer b w := by
  ext u
  simp only [outer, Finset.mem_filter, mem_pals]
  constructor <;> rintro ⟨⟨hs, hn, hr⟩, hh⟩ <;>
    exact ⟨⟨by simpa [hr] using hs.reverse, hn, hr⟩, hh⟩

private theorem strip_right (b c : Bool) (w : List Bool) (hne : c ≠ b) :
    outer b (w ++ [c]) = outer b w := by
  rw [← outer_reverse b (w ++ [c])]
  simp [strip_left b c _ hne, outer_reverse]

/-- Removing one letter at either end frees room to remove the two
outer letters of every palindrome of length at least two. -/
private theorem outer_bound (a b c : Bool) (w : List Bool) :
    (outer b (a :: (w ++ [c]))).card ≤ palindromes w + 2 := by
  rw [← outer_wrap_count b w]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨⟨hs, hn, hr⟩, hh⟩ := (Finset.mem_filter.mp hu).imp_left mem_pals.mp
  apply Finset.mem_filter.mpr
  refine ⟨mem_pals.mpr ⟨?_, hn, hr⟩, hh⟩
  cases List.Palindrome.of_reverse_eq hr with
  | nil => contradiction
  | singleton x =>
    have : x = b := by simpa using hh
    simp [wrap, this]
  | @cons_concat x v hp =>
    have : x = b := by simpa using hh
    subst x
    have h₁ := hs.of_cons_cons.reverse
    have h₂ : (b :: v.reverse).Sublist (c :: w.reverse) := by simpa using h₁
    have h₃ : v.Sublist w := by simpa using h₂.of_cons_cons.reverse
    simpa [wrap, List.cons_sublist_cons] using h₃

private def bound : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | n + 4 => bound (n+2) + bound n + 4

private theorem convex (n : ℕ) : 2 * bound (n+1) ≤ bound n + bound (n+2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => decide
    | n+4 =>
      have h₀ := ih n (by omega)
      have h₂ := ih (n+2) (by omega)
      rw [show bound (n+4+1) = bound (n+3) + bound (n+1) + 4 from bound.eq_5 _,
          show bound (n+4+2) = bound (n+4) + bound (n+2) + 4 from bound.eq_5 _,
          bound.eq_5 n]
      change 2 * bound (n+3) ≤ bound (n+2) + bound (n+4) at h₂
      rw [bound.eq_5 n] at h₂
      omega

private theorem four_ends {n : ℕ} (w : List Bool) (hw : w.length = n+4) :
    ∃ a b v c d, w = a :: b :: (v ++ [c,d]) ∧ v.length = n := by
  cases w with
  | nil => simp at hw
  | cons a t => cases t with
    | nil => simp at hw
    | cons b t =>
      induction t using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton t d _ =>
        induction t using List.reverseRecOn with
        | nil => simp at hw
        | append_singleton v c _ =>
          exact ⟨a,b,v,c,d,by simp,by simp at hw; omega⟩

private theorem word_mem (w : List Bool) (n : ℕ) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

private theorem maximum_ge (w : List Bool) (n : ℕ) (hw : w.length = n) :
    (palindromes w : ℤ) ≤ maximum n := by
  unfold S_oeis_a306473.maximum
  exact_mod_cast Finset.le_sup (f := palindromes)
    (List.mem_toFinset.mpr ((word_mem w n).mpr hw))

private theorem upper (n : ℕ) (w : List Bool) (hw : w.length = n) :
    palindromes w ≤ bound n := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      have h := maximum_ge w _ hw
      have hb : S_oeis_a306473.maximum w.length = (bound w.length : ℤ) := by rw [hw]; decide
      rw [hw] at hb
      omega
    | n+4 =>
      obtain ⟨a,b,v,c,d,rfl,hv⟩ := four_ends w hw
      have hi := ih (n+2) (by omega) (b :: (v ++ [c])) (by simp [hv])
      have hm := ih n (by omega) v hv
      rw [bound.eq_5, split_count a]
      by_cases h : a = d
      · subst d
        have h₁ := outer_bound a a a (b :: (v ++ [c]))
        have h₂ := outer_bound b (!a) c v
        rw [strip_left (!a) a _ (by cases a <;> decide)]
        simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
          (show (outer a (a :: ((b :: (v ++ [c])) ++ [a]))).card +
              (outer (!a) ((b :: (v ++ [c])) ++ [a])).card ≤ _ by
            rw [strip_right (!a) a _ (by cases a <;> decide)]
            omega)
      · have hd : d = !a := by cases a <;> cases d <;> simp_all
        subst d
        have h₁ := outer_bound a a c (b :: v)
        have h₂ := outer_bound b (!a) (!a) (v ++ [c])
        have h₃ := ih (n+1) (by omega) (b :: v) (by simp [hv])
        have h₄ := ih (n+1) (by omega) (v ++ [c]) (by simp [hv])
        have hc := convex n
        rw [strip_left (!a) a _ (by cases a <;> decide)]
        simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
          (show (outer a ((a :: b :: (v ++ [c])) ++ [!a])).card +
              (outer (!a) (b :: ((v ++ [c]) ++ [!a]))).card ≤ _ by
            rw [strip_right a (!a) _ (by cases a <;> decide)]
            simp only [List.cons_append] at h₁
            omega)

private def witness : ℕ → Bool → List Bool
  | 0, _ => []
  | 1, b => [b]
  | n+2, b => wrap b (witness n (!b))

private theorem witness_length (n : ℕ) (b : Bool) : (witness n b).length = n := by
  induction n using Nat.twoStepInduction generalizing b with
  | zero => rfl
  | one => rfl
  | more n ih _ => simp [witness, wrap, ih]

private theorem double_wrap (b : Bool) (w : List Bool) :
    palindromes (wrap b (wrap (!b) w)) = palindromes (wrap (!b) w) + palindromes w + 4 := by
  rw [split_count b, outer_wrap_count]
  change _ + (outer (!b) (b :: (wrap (!b) w ++ [b]))).card = _
  rw [strip_left (!b) b _ (by simp), strip_right (!b) b _ (by simp), outer_wrap_count]
  omega

private theorem attain (n : ℕ) (b : Bool) : palindromes (witness n b) = bound n := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => cases b <;> decide
    | n+4 =>
      change palindromes (wrap b (wrap (!b) (witness n (!(!b))))) = _
      rw [double_wrap]
      change palindromes (witness (n+2) (!b)) + palindromes (witness n (!(!b))) + 4 = _
      rw [ih (n+2) (by omega), ih n (by omega), bound.eq_5]

private theorem maximum_eq (n : ℕ) : S_oeis_a306473.maximum n = (bound n : ℤ) := by
  apply le_antisymm
  · unfold S_oeis_a306473.maximum
    exact_mod_cast Finset.sup_le (fun w hw => upper n w ((word_mem w n).mp (List.mem_toFinset.mp hw)))
  · rw [← attain n false]
    exact maximum_ge _ _ (witness_length n false)

end OMA.PalindromeMaximum

open OMA.PalindromeMaximum in
theorem OMA.solution : type_of% @OMA.S_oeis_a306473.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n-5, by omega⟩
  simp only [maximum_eq]
  rw [show k+5-1 = k+4 by omega, show k+5-2 = k+3 by omega,
    show k+5-3 = k+2 by omega, show k+5-4 = k+1 by omega, show k+5-5 = k by omega]
  rw [show bound (k+5) = bound (k+3) + bound (k+1) + 4 from bound.eq_5 (k+1),
    bound.eq_5 k]
  omega
