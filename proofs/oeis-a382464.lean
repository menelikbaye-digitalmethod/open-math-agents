import OMAStatements.S_oeis_a382464
import Mathlib

/-! Proof, adapted from the merged proof of oeis-a383248. A repunit `11…1` is admissible, follows every term (its first digit is odd) and is followed by every admissible term (its last digit 1 is less than every nonzero even digit). Such a number can always be
appended by the greedy sequence, whose terms are distinct; a number that stayed a candidate
forever would bound infinitely many distinct terms. So the terms are exactly the admissible
numbers, and `bad` is the negation of `admissible` on the stated domain. -/

namespace OMA.P382464

open OMA.S_oeis_a382464

lemma chain_iff_infix {R : ℕ → ℕ → Prop} {L : List ℕ} :
    L.IsChain R ↔ ∀ x y, [x, y] <:+: L → R x y := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  constructor
  · rintro h x y ⟨s, t, hst⟩
    exact h (l₁ := s) (l₂ := t) (by rw [← hst]; simp)
  · intro h x y l₁ l₂ hl
    exact h x y ⟨l₁, l₂, by rw [hl]; simp⟩

lemma fd_spec {m : ℕ} (hm : m ≠ 0) : firstDigit m ∈ Nat.digits 10 m ∧ firstDigit m ≠ 0 := by
  have hlast := Nat.getLast_digit_ne_zero 10 hm
  rcases List.eq_nil_or_concat (Nat.digits 10 m) with h | ⟨L, x, h⟩
  · exact absurd h (Nat.digits_ne_nil_iff_ne_zero.mpr hm)
  · have hfx : firstDigit m = x := by simp [firstDigit, h]
    refine ⟨by rw [hfx, h]; simp, ?_⟩
    rw [hfx]
    have hx : (Nat.digits 10 m).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hm) = x := by
      simp [h]
    rw [← hx]
    exact hlast

/-- The admissible numbers and the seed previous term. -/
def good (m : ℕ) : Prop := admissible m ∨ m = 0

lemma univ (t : ℕ) : ∃ b, t < b ∧ admissible b ∧
    (∀ m, good m → follows m b) ∧ ∀ m, admissible m → follows b m := by
  let b := Nat.ofDigits 10 (List.replicate (t + 1) 1)
  have hgr : ∀ k, k ≤ Nat.ofDigits 10 (List.replicate k 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons]; omega
  have hd : Nat.digits 10 b = List.replicate (t + 1) 1 :=
    Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)
  have hf : firstDigit b = 1 := by
    rw [firstDigit, hd, List.reverse_replicate, List.replicate_succ]; rfl
  have hl : lastDigit b = 1 := by simp [lastDigit, hd, List.replicate_succ]
  have hch : ((Nat.digits 10 b).reverse).IsChain digitStep := by
    rw [hd, List.reverse_replicate]
    exact List.isChain_replicate_of_rel _ (by simp [digitStep])
  have hbpos : 0 < b := lt_of_lt_of_le (Nat.succ_pos t) (hgr (t + 1))
  refine ⟨b, hgr (t + 1), ⟨hbpos, hch⟩, fun m hm => ?_, fun m hm => ?_⟩
  · simp [follows, hf, digitStep]
  · simp only [follows, hl, digitStep]
    intro heven
    have hfd := (fd_spec (show m ≠ 0 by have := hm.1; omega)).2
    omega

end OMA.P382464

open OMA.S_oeis_a382464 OMA.P382464 in
theorem OMA.solution : type_of% @OMA.S_oeis_a382464.main := by
  have hbr := univ
  have hused : ∀ n, (state n).1 = (Finset.range n).image a := fun n => by
    induction n with
    | zero => simp [state]
    | succ n ih => change insert (a n) (state n).1 = _; simp [Finset.range_add_one, ih]
  have hpick : ∀ n, good (state n).2 →
      admissible (a n) ∧ a n ∉ (state n).1 ∧ follows (state n).2 (a n) := fun n h => by
    obtain ⟨b, hb, hadm, hin, _⟩ := hbr ((state n).1.sup id)
    exact Nat.sInf_mem (s := {m | admissible m ∧ m ∉ (state n).1 ∧ follows (state n).2 m})
      ⟨b, hadm, fun H => (not_lt_of_ge (Finset.le_sup (f := id) H)) hb, hin _ h⟩
  have hprev : ∀ n, good (state n).2 := fun n => by
    induction n with
    | zero => right; rfl
    | succ n ih => left; exact (hpick n ih).1
  have hch (n : ℕ) := hpick n (hprev n)
  have hinj : Function.Injective a := fun i j eq => by
    have hne : ∀ {x y}, x < y → a x ≠ a y := fun h e =>
      (hch _).2.1 (by rw [hused]; exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 h, e⟩)
    rcases lt_trichotomy i j with h | h | h
    · exact (hne h eq).elim
    · exact h
    · exact (hne h eq.symm).elim
  have hfree : ∀ {m}, (¬ ∃ n, a n = m) → ∀ n, m ∉ (state n).1 := fun hm n h => by
    rw [hused] at h; obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h; exact hm ⟨i, hi⟩
  have hrange : ∀ m, (∃ n, a n = m) ↔ admissible m := by
    refine fun m => ⟨fun ⟨n, h⟩ => h ▸ (hch n).1, fun hm => ?_⟩
    by_contra h
    obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage hinj.injOn).bddAbove
    obtain ⟨b, hb, hadm, hin, hout⟩ := hbr ((state (N + 1)).1.sup id)
    have hbo : ∃ j, a j = b := by
      by_contra hb'
      exact (Set.infinite_range_of_injective hinj) ((Set.finite_le_nat b).subset
        (Set.range_subset_iff.2 fun n => Nat.sInf_le ⟨hadm, hfree hb' n, hin _ (hprev n)⟩))
    obtain ⟨j, hj⟩ := hbo
    have hlg : N < j := by
      by_contra! hjN
      exact (not_lt_of_ge (Finset.le_sup (f := id) (by
        rw [hused]; exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), hj⟩))) hb
    have hsm : a (j + 1) ≤ m :=
      Nat.sInf_le ⟨hm, hfree h (j + 1), by change follows (a j) m; rw [hj]; exact hout m hm⟩
    have := hN hsm
    omega
  intro m hm
  rw [hrange m]
  unfold bad admissible
  rw [chain_iff_infix]
  constructor
  · rintro ⟨p, d, hi, he, hle⟩ ⟨_, hc⟩
    have := hc p d hi he
    omega
  · intro h
    by_contra hb
    exact h ⟨hm, fun x y hxy he => by
      by_contra hlt
      exact hb ⟨x, y, hxy, he, by omega⟩⟩
