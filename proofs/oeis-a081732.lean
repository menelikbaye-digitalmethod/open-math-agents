import OMAStatements.S_oeis_a081732

open OMA.S_oeis_a081732 Finset

theorem Xc (d : Digit) (s : Word) (h : 2 ≤ s.length) : canonical (d::s) ↔ canonical s := by
  obtain _|⟨_,_|_⟩ := s <;> simp_all [canonical]

theorem Xl (s : Word) :
    (∀ w ∈ deletions s, w.length+1 = s.length) ∧
    (∀ w ∈ insertions s, w.length = s.length+1) ∧
    (∀ w ∈ substitutions s, w.length = s.length) := by
  induction s <;> simp_all [deletions,insertions,substitutions,pref,firstDigit,or_imp,forall_and,DFunLike.coe] <;> aesop

def T (A : Finset Word) := (A.filter canonical).card

theorem Xt (A) (e : Digit) (h : ∀ w ∈ A, 2 ≤ w.length) : T (A.map (pref e)) = T A := by
  unfold T; rw [filter_map, card_map]; exact congrArg card (filter_congr fun w k => Xc e w (h w k))

theorem Xf (e) (s : Word) (A) (l : 2 ≤ s.length) (o : canonical s) (h : ∀ w ∈ A, 2 ≤ w.length) :
    T (((univ.erase e).map (firstDigit s)) ∪ A.map (pref e)) = 2+T A := by
  rw [← Xt A e h]; unfold T
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter ?_), filter_true_of_mem]
  · simp
  · simp [firstDigit, DFunLike.coe]; rintro _ - _ rfl; exact (Xc _ _ l).2 o
  · simp [disjoint_left, pref, firstDigit, DFunLike.coe]; aesop

theorem Xs (s : Word) (d e : Digit) (h : 2 ≤ s.length ∧ canonical s) :
    count (e::d::s) = count (d::s) + if d=e then 4 else 5 := by
  have c := (Xc d s h.1).2 h.2
  obtain ⟨p,q,r⟩ := Xl (d::s)
  simp at p q r
  change T _ + T _ + T _ = T _ + T _ + T _ + _
  rw [insertions, ← insert_erase (mem_univ e), map_insert, insert_union, insert_eq_of_mem, Xf _ _ _ (by simp) ((Xc e _ (by simp; omega)).2 c) (fun w k => by simp [q w k]), substitutions, Xf _ _ _ (by simp; omega) c (fun w k => by simp [r w k]; omega), deletions, ← Xt (deletions _) e (fun w k => p w k ▸ h.1)]
  · unfold T
    rw [filter_insert, if_pos c, card_insert_eq_ite]
    split_ifs <;> simp_all [pref, DFunLike.coe, deletions] <;> omega
  simp [insertions, firstDigit, pref, DFunLike.coe]

theorem Xn (n : ℕ) (h : 0 < n) (d : Digit) : numeral (d+3*n) = d :: numeral n := by
  simp [numeral, h.ne', Nat.digits_add 3 (by decide) d n d.2 (.inr h.ne'), trit, Nat.mod_eq_of_lt d.2]

theorem Xg (n : ℕ) (k : 3 ≤ n) : 2 ≤ (numeral n).length ∧ canonical (numeral n) := by
  have h : n ≠ 0 := by omega
  have h' := (Nat.digits_ne_nil_iff_ne_zero (b := 3)).mpr h
  have := Nat.getLast_digit_ne_zero 3 h
  have := (Nat.lt_digits_length_iff (b := 3) (k := 1) (by decide) n).mpr (by simpa)
  have := Nat.digits_lt_base (b := 3) (by decide) (List.getLast_mem h')
  simp_all [numeral, canonical, List.getLast?_eq_some_getLast h', trit, Fin.ext_iff, Nat.mod_eq_of_lt]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a081732.main := by
  intro m k d e
  unfold a
  rw [show 9*m+3*(d:ℕ)+e = e+3*(d+3*m) by omega, show 3*m+(d:ℕ) = d+3*m by omega, Xn _ (by omega) e, Xn m (by omega) d]
  exact Xs _ _ _ (Xg m k)
