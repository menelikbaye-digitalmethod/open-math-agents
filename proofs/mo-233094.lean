import OMAStatements.S_mo_233094
import Mathlib
open OMA.S_mo_233094
theorem OMA.solution : type_of% @OMA.S_mo_233094.main := by
  intro n m hn hm P inst D br hD hB R s1 s2 pair xx yy f g hf hg hoff koff cyc
  have mix (a b : I n m) (i : Fin n) (j : Fin m) (p : P) : R a b (.inl i) (.inr j) p = 0 := by
    have h : InX (frame (P := P) (m := m) (.inl i)) := by intro k q; simp [frame]
    change D a (D b _) _ p - D b (D a _) _ p - br a b _ _ p = 0
    rw [hD a _ (hD b _ h) j p, hD b _ (hD a _ h) j p, hB a b _ h j p]
    ring
  have first (i : Fin n) (j : Fin m) (c d : I n m) (p : P) : R (.inl i) (.inr j) c d p = 0 := by
    rw [pair, mix]
  have rev (i : Fin m) (j : Fin n) (c d : I n m) (p : P) : R (.inr i) (.inl j) c d p = 0 := by
    rw [s1, first, neg_zero]
  have xxY (i j : Fin n) (k : Fin m) (d : I n m) (p : P) :
      R (.inl i) (.inl j) (.inr k) d p = 0 := by
    have h := cyc (.inl i) (.inl j) (.inr k) d p
    rw [first, rev] at h
    linarith
  have yyX (i j : Fin m) (k : Fin n) (d : I n m) (p : P) :
      R (.inr i) (.inr j) (.inl k) d p = 0 := by
    have h := cyc (.inr i) (.inr j) (.inl k) d p
    rw [rev, first] at h
    linarith
  intro a b c d p
  cases a <;> cases b <;> cases c <;> first | apply xx | apply yy | apply first | apply rev | apply xxY | apply yyX
