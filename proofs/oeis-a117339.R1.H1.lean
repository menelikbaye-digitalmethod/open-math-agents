import OMAReductions.R_oeis_a117339_R1

/-!
Original proof: @ehsanmok. Shortening and strict entry bound: @vailKAKO (Codex).
Two consecutive composite reductions decrease the pair maximum unless it is fixed.
The proof gives the stronger bound `i < 2 * max a b`.
-/

open OMA.S_oeis_a117339
open OMA.R_oeis_a117339_R1

namespace OMA.A117339

def Good (x y : ℕ) : Prop :=
  (x = y ∧ reduceSum (x + y) = x ∧ ∃ e : ℕ, 0 < e ∧ x = 2 ^ e) ∨
    (0 < x ∧ x < y ∧ y.Prime)

lemma reduction (s : ℕ) (hs : 2 ≤ s) :
    (s.Prime ∧ reduceSum s = s) ∨
    (¬ s.Prime ∧ ∃ p, p.Prime ∧ reduceSum s * p = s ∧
      ∀ q, q.Prime → q ∣ s → q ≤ p) := by
  by_cases hp : s.Prime
  · exact Or.inl ⟨hp, by simp [reduceSum, hp]⟩
  have hne : s.primeFactorsList ≠ [] := by
    simpa [Nat.primeFactorsList_eq_nil] using (show s ≠ 0 ∧ s ≠ 1 by omega)
  have hm := List.getLast_mem hne
  refine Or.inr ⟨hp, s.primeFactorsList.getLast hne,
    Nat.prime_of_mem_primeFactorsList hm, ?_, ?_⟩
  · simpa [reduceSum, hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] using
      Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactorsList hm)
  · intro q hq hd
    exact (Nat.primeFactorsList_sorted s).pairwise.rel_getLast
      ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hd⟩)

lemma step (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ((x + y).Prime ∧ reduceSum (x + y) = x + y) ∨ Good x y ∨
      (0 < reduceSum (x + y) ∧ reduceSum (x + y) < max x y) := by
  rcases reduction (x + y) (by omega) with h | ⟨hnp, p, hp, heq, hmax⟩
  · exact Or.inl h
  have hz : 0 < reduceSum (x + y) := by nlinarith
  have hb : 2 * reduceSum (x + y) ≤ x + y := by nlinarith [hp.two_le]
  by_cases hlt : reduceSum (x + y) < max x y
  · exact Or.inr (Or.inr ⟨hz, hlt⟩)
  have hxy : x = y := by omega
  have hr : reduceSum (x + y) = x := by omega
  have hp2 : p = 2 := by nlinarith
  have hpow : x = 2 ^ x.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hx.ne' fun hq hd =>
      le_antisymm (hp2 ▸ hmax _ hq (dvd_add hd (hxy ▸ hd))) hq.two_le
  refine Or.inr (Or.inl (Or.inl ⟨hxy, hr, _, ?_, hpow⟩))
  by_contra h
  have hx1 : x = 1 := by simpa [show x.primeFactorsList.length = 0 by omega] using hpow
  exact hnp (by simpa [hx1, ← hxy] using Nat.prime_two)

lemma entry (M a b : ℕ) (ha : 0 < a) (hb : 0 < b) (haM : a ≤ M) (hbM : b ≤ M) :
    ∃ i, i < 2 * M ∧ Good (term a b i) (term a b (i + 1)) := by
  induction M generalizing a b with
  | zero => omega
  | succ M ih =>
    rcases step a b ha hb with h | h | hc
    · exact ⟨1, by omega, Or.inr ⟨hb, by simpa [term, h.2] using ha,
        by simpa [term, h.2] using h.1⟩⟩
    · exact ⟨0, by omega, h⟩
    · let c := reduceSum (a + b)
      have hcM : c ≤ M := by dsimp [c]; omega
      rcases step b c hb hc.1 with h | h | hd
      · refine ⟨2, by omega, Or.inr ⟨hc.1, ?_, ?_⟩⟩
        · change c < reduceSum (b + c)
          rw [h.2]; omega
        · change (reduceSum (b + c)).Prime
          simpa only [h.2] using h.1
      · exact ⟨1, by omega, h⟩
      · have hdM : reduceSum (b + c) ≤ M := by omega
        obtain ⟨i, hi, hg⟩ := ih c (reduceSum (b + c)) hc.1 hd.1 hcM hdM
        refine ⟨2 + i, by omega, ?_⟩
        change Good (term a b (2 + i)) (term a b (2 + (i + 1)))
        rw [← shift a b 2 i, ← shift a b 2 (i + 1)]
        exact hg

end OMA.A117339

theorem OMA.solution : OMA.R_oeis_a117339_R1.H1 := by
  intro a b ha hb
  obtain ⟨i, hi, hg⟩ := OMA.A117339.entry (max a b) a b ha hb
    (le_max_left _ _) (le_max_right _ _)
  exact ⟨i, hi.le, hg⟩
