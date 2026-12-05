import OMAReductions.R_arxiv_2112_02854_R1
import Mathlib

/-! Below the proposed bound, repeats at distances below `d - 1` are impossible,
as are consecutive matches at distance `d - 1` or `d`. Balance determines
which adjacent pairs swap under a shift by `d`. The resulting recurrence has
finite memory and forces a periodic tail. -/

namespace OMA.BalancedExponent

open OMA.S_arxiv_2112_02854

private theorem bound_of_matches {d : ℕ} {w : ℕ → Fin d} (hd : 11 ≤ d)
    {i p r : ℕ} (hp : 0 < p) (hr : p ≤ r * (d - 2))
    (hm : ∀ k < r, w (i + k) = w (i + k + p)) :
    ((d - 1 : ℕ) : ENNReal) / ((d - 2 : ℕ) : ENNReal) ≤ critExp w := by
  have hperiod : 0 < p ∧ ∀ k, k + p < p + r → w (i + k) = w (i + k + p) :=
    ⟨hp, fun k hk => hm k (by omega)⟩
  refine le_trans ?_ (le_iSup_of_le i (le_iSup_of_le (p + r) (le_iSup_of_le p
    (le_iSup_of_le hperiod le_rfl))))
  have hd0 : ((d - 2 : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast (show d - 2 ≠ 0 by omega)
  have hp0 : (p : ENNReal) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [ENNReal.div_le_iff hd0 (ENNReal.natCast_ne_top _), ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl hp0) (.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast (show (d - 1) * p ≤ (p + r) * (d - 2) by
    rw [show d - 1 = (d - 2) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul,
      Nat.mul_comm p (d - 2)]
    omega)

variable {q : ℕ} {w : ℕ → Fin (q + 1)}

private def ShortReturn (w : ℕ → Fin (q + 1)) (i : ℕ) : Prop :=
  w i = w (i + q)

/-- A letter is fast if it occurs twice at distance `q`. -/
private def Fast (w : ℕ → Fin (q + 1)) (a : Fin (q + 1)) : Prop :=
  ∃ i, w i = a ∧ ShortReturn w i

private theorem window_surjective
    (hclose : ∀ i j, i < j → j < i + q → w i ≠ w j)
    {i : ℕ} (hi : ¬ ShortReturn w i) :
    Function.Surjective (fun k : Fin (q + 1) => w (i + k.val)) := by
  apply Finite.surjective_of_injective
  have hne (a b : Fin (q + 1)) (hab : a.val < b.val) : w (i + a.val) ≠ w (i + b.val) := by
    have hb := b.isLt
    intro he
    by_cases hk : b.val < a.val + q
    · exact hclose _ _ (by omega) (by omega) he
    · have ha0 : a.val = 0 := by omega
      have hbq : b.val = q := by omega
      exact hi (by simpa [ShortReturn, ha0, hbq] using he)
  intro a b he
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · exact (hne a b hab he).elim
  · exact hab
  · exact (hne b a hab he.symm).elim

private theorem return_of_no_swaps
    (hclose : ∀ i j, i < j → j < i + q → w i ≠ w j)
    {i : ℕ} (hi : ¬ ShortReturn w i) (hj : ¬ ShortReturn w (i + 1)) :
    w i = w (i + (q + 1)) := by
  obtain ⟨k, hk⟩ := window_surjective hclose hi (w (i + (q + 1)))
  have hklt := k.isLt
  by_cases hk0 : k.val = 0
  · simpa [hk0] using hk
  exfalso
  by_cases hk1 : k.val = 1
  · exact hj (by simpa [ShortReturn, hk1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk)
  · exact hclose _ _ (by omega) (by omega) hk

private theorem not_fast_of_absent (hq : 0 < q)
    (hb : OMA.S_arxiv_2112_02854.Balanced w) {i : ℕ} {a : Fin (q + 1)}
    (ha : ∀ k < q + 1, w (i + k) ≠ a) : ¬ Fast w a := by
  rintro ⟨j, hj, hret⟩
  have hzero : cnt w i (q + 1) a = 0 := by
    unfold cnt
    have hempty : ((Finset.range (q + 1)).filter (fun k => w (i + k) = a)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact ha k hk.1 hk.2
    simp [hempty]
  have hsubset : ({0, q} : Finset ℕ) ⊆ (Finset.range (q + 1)).filter
      (fun k => w (j + k) = a) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | hk
    · simp [hj]
    · subst k
      simp [show w (j + q) = a from hret.symm.trans hj]
  have htwo : 2 ≤ ((Finset.range (q + 1)).filter (fun k => w (j + k) = a)).card := by
    simpa [show 0 ≠ q by omega] using Finset.card_le_card hsubset
  have hle := (abs_le.mp (hb j i (q + 1) a)).2
  rw [hzero, sub_zero] at hle
  unfold cnt at hle
  omega

/-- A return at distance `q` leaves a window of length `q + 1` without the preceding letter. -/
private theorem preceding_not_fast (hq : 1 < q)
    (hb : OMA.S_arxiv_2112_02854.Balanced w)
    (hclose : ∀ i j, i < j → j < i + q → w i ≠ w j)
    (hno : ∀ i, ¬ (ShortReturn w i ∧ ShortReturn w (i + 1)))
    {i : ℕ} (hs : ShortReturn w (i + 1)) : ¬ Fast w (w i) := by
  apply not_fast_of_absent (by omega) hb (i := i + 1)
  intro k hk he
  by_cases hkq : k = q
  · have hre : w (i + 1 + q) = w (i + 1) := hs.symm
    rw [hkq, hre] at he
    exact hclose i (i + 1) (by omega) (by omega) he.symm
  by_cases hlast : k + 1 = q
  · rw [show i + 1 + k = i + q by omega] at he
    exact hno i ⟨he.symm, hs⟩
  · exact hclose i (i + 1 + k) (by omega) (by omega) he.symm

/-- A neighboring pair with the first letter slow and the second fast must have a short
return at the second letter, since without that return it would recur intact at distance
`q + 1`. -/
private theorem short_return_iff (hq : 1 < q)
    (hb : OMA.S_arxiv_2112_02854.Balanced w)
    (hclose : ∀ i j, i < j → j < i + q → w i ≠ w j)
    (hno : ∀ i, ¬ (ShortReturn w i ∧ ShortReturn w (i + 1)))
    (hnoLong : ∀ i, ¬ (w i = w (i + (q + 1)) ∧ w (i + 1) = w (i + 1 + (q + 1))))
    (i : ℕ) : ShortReturn w (i + 1) ↔ ¬ Fast w (w i) ∧ Fast w (w (i + 1)) := by
  constructor
  · intro hs
    exact ⟨preceding_not_fast hq hb hclose hno hs, ⟨i + 1, rfl, hs⟩⟩
  · rintro ⟨hi, hj⟩
    by_contra hs
    have hs₀ : ¬ ShortReturn w i := fun h => hi ⟨i, rfl, h⟩
    have hs₂ : ¬ ShortReturn w (i + 1 + 1) :=
      fun h => preceding_not_fast hq hb hclose hno h hj
    exact hnoLong i ⟨return_of_no_swaps hclose hs₀ hs, return_of_no_swaps hclose hs hs₂⟩

/-- A short return exchanges the two letters with their copies at distance `q + 1`. -/
private theorem swapped_preceding_letter (hq : 1 < q)
    (hclose : ∀ i j, i < j → j < i + q → w i ≠ w j)
    (hno : ∀ i, ¬ (ShortReturn w i ∧ ShortReturn w (i + 1)))
    {i : ℕ} (hs : ShortReturn w (i + 1)) : w i = w (i + (q + 2)) := by
  have hi : ¬ ShortReturn w i := fun h => hno i ⟨h, hs⟩
  obtain ⟨k, hk⟩ := window_surjective hclose hi (w (i + (q + 2)))
  have hklt := k.isLt
  by_cases hk0 : k.val = 0
  · simpa [hk0] using hk
  exfalso
  by_cases hk1 : k.val = 1
  · have hret : w (i + (q + 1)) = w (i + 1) := by
      simpa [ShortReturn, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs.symm
    exact hclose (i + (q + 1)) (i + (q + 2)) (by omega) (by omega)
      (hret.trans (by simpa [hk1] using hk))
  by_cases hk2 : k.val = 2
  · apply hno (i + 1)
    refine ⟨hs, ?_⟩
    simpa [ShortReturn, hk2, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk
  · exact hclose _ _ (by omega) (by omega) hk

private theorem periodic_of_rule (hq : 1 < q)
    (advance : Fin (q + 1) → Fin (q + 1) → Fin (q + 1) → Fin (q + 1))
    (hrule : ∀ i, w (i + (q + 2)) = advance (w i) (w (i + 1)) (w (i + 2))) :
    ∃ i p : ℕ, 0 < p ∧ ∀ k, w (i + k) = w (i + k + p) := by
  let block (i : ℕ) (k : Fin (q + 2)) := w (i + k.val)
  have next {i j : ℕ} (h : block i = block j) : block (i + 1) = block (j + 1) := by
    have he (t : ℕ) (ht : t < q + 2) : w (i + t) = w (j + t) := congrFun h ⟨t, ht⟩
    funext k
    change w (i + 1 + k.val) = w (j + 1 + k.val)
    by_cases hk : k.val + 1 < q + 2
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he (k.val + 1) hk
    · have hklt := k.isLt
      rw [show i + 1 + k.val = i + (q + 2) by omega,
        show j + 1 + k.val = j + (q + 2) by omega, hrule i, hrule j,
        (by simpa using he 0 (by omega) : w i = w j), he 1 (by omega), he 2 (by omega)]
  obtain ⟨x, y, hxy, he⟩ := Finite.exists_ne_map_eq_of_infinite block
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ block i = block j := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, he⟩
    · exact ⟨y, x, h, he.symm⟩
  have hshift (k : ℕ) : block (i + k) = block (j + k) := by
    induction k with
    | zero => simpa using heq
    | succ k ih => simpa only [Nat.add_succ] using next ih
  refine ⟨i, j - i, by omega, fun k => ?_⟩
  have h := congrFun (hshift k) (⟨0, by omega⟩ : Fin (q + 2))
  simpa [block, show j + k = i + k + (j - i) by omega] using h

private theorem lower_bound (hq : 11 ≤ q + 1) (hb : OMA.S_arxiv_2112_02854.Balanced w) :
    ((q + 1 - 1 : ℕ) : ENNReal) / ((q + 1 - 2 : ℕ) : ENNReal) ≤ critExp w := by
  classical
  by_contra! hsmall
  have havoid (i p r : ℕ) (hp : 0 < p) (hr : p ≤ r * ((q + 1) - 2)) :
      ¬ (∀ k < r, w (i + k) = w (i + k + p)) :=
    fun hm => (not_le_of_gt hsmall) (bound_of_matches hq hp hr hm)
  have hclose (i j : ℕ) (hij : i < j) (hj : j < i + q) : w i ≠ w j := by
    intro he
    refine havoid i (j - i) 1 (by omega) (by omega) (fun k hk => ?_)
    rw [show i + k + (j - i) = j by omega, show i + k = i by omega]
    exact he
  have hnoPair (p : ℕ) (hp : 0 < p) (hle : p ≤ 2 * ((q + 1) - 2)) (i : ℕ) :
      ¬ (w i = w (i + p) ∧ w (i + 1) = w (i + 1 + p)) := by
    rintro ⟨h0, h1⟩
    refine havoid i p 2 hp hle (fun k hk => ?_)
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simpa using h0
    · exact h1
  have hno : ∀ i, ¬ (ShortReturn w i ∧ ShortReturn w (i + 1)) :=
    hnoPair q (by omega) (by omega)
  have hnoLong := hnoPair (q + 1) (by omega) (by omega)
  have hclass := short_return_iff (by omega : 1 < q) hb hclose hno hnoLong
  let advance (a b c : Fin (q + 1)) :=
    if ¬ Fast w b ∧ Fast w c then c
    else if ¬ Fast w a ∧ Fast w b then a
    else b
  have hrule (i : ℕ) : w (i + (q + 2)) = advance (w i) (w (i + 1)) (w (i + 2)) := by
    dsimp only [advance]
    by_cases hn : ShortReturn w (i + 1 + 1)
    · rw [if_pos ((hclass (i + 1)).mp hn)]
      simpa [ShortReturn, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn.symm
    rw [if_neg (fun h => hn ((hclass (i + 1)).mpr h))]
    by_cases hi : ShortReturn w (i + 1)
    · rw [if_pos ((hclass i).mp hi)]
      exact (swapped_preceding_letter (by omega) hclose hno hi).symm
    · rw [if_neg (fun h => hi ((hclass i).mpr h))]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (return_of_no_swaps hclose hi hn).symm
  obtain ⟨i, p, hp, hperiod⟩ := periodic_of_rule (by omega) advance hrule
  have hle : p ≤ p * ((q + 1) - 2) := Nat.le_mul_of_pos_right _ (by omega)
  exact havoid i p p hp hle (fun k _ => hperiod k)

end OMA.BalancedExponent

theorem OMA.solution : OMA.R_arxiv_2112_02854_R1.H2 := by
  intro d hd
  obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
  rintro _ ⟨w, _, hb, rfl⟩
  exact OMA.BalancedExponent.lower_bound hd hb
