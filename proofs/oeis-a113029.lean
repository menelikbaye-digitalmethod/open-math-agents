import OMAStatements.S_oeis_a113029
import Mathlib

/-!
Proof that every prime other than 11, 13, 23 occurs in A113029 (Murphy's conjecture, proved
in the entry by Charles R Greathouse IV).

Let `T` be the set of primes other than 11, 13, 23.
* Invariant: for n ≥ 1 the first n terms are exactly the elements of `T` up to `a n`.
* If that holds and `q` is the next element of `T` after `m = a n`, then `step` returns `q`:
  - the primes below `q` not yet used are among 11, 13, 23, and none of them is a sum of two
    or more distinct elements of {2, 3, 5, 7, 17, 19} (finite check);
  - `q` itself is such a sum: for q < 41 by a finite check, and for q ≥ 41 by Richert's
    argument: every x in (35, 35 + q] is a sum of distinct elements of `T` below `q`. This
    holds for q = 41 (finite check) and passes from an element `q0` of `T` to the next one
    `q ≤ 2 q0` (Bertrand's postulate): add `q0` to a representation of `x - q0`.
* Then every element of `T` is reached, by induction along `T`.
-/

namespace OMA.A113029Proof

open OMA.S_oeis_a113029

def T (p : ℕ) : Prop := p.Prime ∧ p ≠ 11 ∧ p ≠ 13 ∧ p ≠ 23

instance : DecidablePred T := fun p => by unfold T; infer_instance

/-- Elements of `T` up to `m`. -/
def Tset (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter T

/-- Elements of `T` below `q`. -/
def Tlt (q : ℕ) : Finset ℕ := (Finset.range q).filter T

theorem mem_Tset {m p : ℕ} : p ∈ Tset m ↔ p ≤ m ∧ T p := by
  simp [Tset]

theorem mem_Tlt {q p : ℕ} : p ∈ Tlt q ↔ p < q ∧ T p := by
  simp [Tlt]

/-- `q` is the next element of `T` after `m`. -/
def Next (m q : ℕ) : Prop := m < q ∧ T q ∧ ∀ p, m < p → p < q → ¬ T p

theorem exists_next (m : ℕ) : ∃ q, Next m q := by
  have h : ∃ q, m < q ∧ T q := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (m + 24)
    exact ⟨p, by omega, hp2, by omega, by omega, by omega⟩
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun p h1 h2 hT => Nat.find_min h h2 ⟨h1, hT⟩⟩

theorem Tset_eq_Tlt {m q : ℕ} (h : Next m q) : Tset m = Tlt q := by
  ext p
  rw [mem_Tset, mem_Tlt]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by have := h.1; omega, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hc
    exact h.2.2 p (by omega) h1 h2

theorem Tset_next {m q : ℕ} (h : Next m q) : Tset q = insert q (Tset m) := by
  ext p
  rw [Finset.mem_insert, mem_Tset, mem_Tset]
  constructor
  · rintro ⟨hpq, hT⟩
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · left; rfl
    · right
      refine ⟨?_, hT⟩
      by_contra hc
      exact h.2.2 p (by omega) hlt hT
  · rintro (rfl | ⟨hpm, hT⟩)
    · exact ⟨le_rfl, h.2.1⟩
    · exact ⟨by have := h.1; omega, hT⟩

/-- Richert's property for `q`. -/
def R (q : ℕ) : Prop := ∀ x, 35 < x → x ≤ 35 + q → ∃ t ⊆ Tlt q, t.sum id = x

theorem R_step {q0 q : ℕ} (hT : T q0) (hlt : q0 < q) (hle : q ≤ 2 * q0) (h : R q0) : R q := by
  intro x hx1 hx2
  by_cases hx : x ≤ 35 + q0
  · obtain ⟨t, ht, hs⟩ := h x hx1 hx
    refine ⟨t, fun y hy => ?_, hs⟩
    have := mem_Tlt.mp (ht hy)
    exact mem_Tlt.mpr ⟨by omega, this.2⟩
  · obtain ⟨t, ht, hs⟩ := h (x - q0) (by omega) (by omega)
    have hnot : q0 ∉ t := fun hm => by
      have := mem_Tlt.mp (ht hm); omega
    refine ⟨insert q0 t, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact mem_Tlt.mpr ⟨hlt, hT⟩
      · have := mem_Tlt.mp (ht hy)
        exact mem_Tlt.mpr ⟨by omega, this.2⟩
    · rw [Finset.sum_insert hnot, hs]
      simp only [id]
      omega

theorem base41 : ∀ x < 77, 35 < x → ∃ t ∈ (Tlt 41).powerset, t.sum id = x := by
  decide +kernel

theorem R41 : R 41 := by
  intro x h1 h2
  obtain ⟨t, ht, hs⟩ := base41 x (by omega) h1
  exact ⟨t, Finset.mem_powerset.mp ht, hs⟩

theorem T_ge (p : ℕ) (h : 23 < p) (hp : p.Prime) : T p := ⟨hp, by omega, by omega, by omega⟩

theorem R_all : ∀ q, T q → 41 ≤ q → R q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hT hq
    rcases eq_or_lt_of_le hq with h | h
    · subst h; exact R41
    · -- the previous element of T
      set q0 := Nat.findGreatest T (q - 1) with hq0
      have h41 : T 41 := by decide
      have hT0 : T q0 := Nat.findGreatest_spec (m := 41) (by omega) h41
      have hge : 41 ≤ q0 := Nat.le_findGreatest (by omega) h41
      have hlt : q0 < q := by have := Nat.findGreatest_le (P := T) (q - 1); omega
      obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul q0 (by omega)
      have hqp : q ≤ p := by
        by_contra hc
        exact Nat.findGreatest_is_greatest (P := T) (n := q - 1) hp1 (by omega)
          (T_ge p (by omega) hp)
      exact R_step hT0 hlt (by omega) (ih q0 hlt hT0 hge)

theorem small_repr : ∀ q < 41, T q → 3 < q →
    ∃ t ∈ (Tlt q).powerset, 2 ≤ t.card ∧ t.sum id = q := by
  intro q hq; interval_cases q <;> decide +kernel

theorem repr {m q : ℕ} (hm : T m) (hm3 : 3 ≤ m) (h : Next m q) :
    ∃ t ⊆ Tset m, 2 ≤ t.card ∧ t.sum id = q := by
  rw [Tset_eq_Tlt h]
  have hm2 := hm.1.two_le
  have hq := h.1
  by_cases h41 : q < 41
  · obtain ⟨t, ht, h2⟩ := small_repr q h41 h.2.1 (by omega)
    exact ⟨t, Finset.mem_powerset.mp ht, h2⟩
  · obtain ⟨t, ht, hs⟩ := R_all q h.2.1 (by omega) q (by omega) (by omega)
    refine ⟨t, ht, ?_, hs⟩
    by_contra hc
    have hc' : t.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hc' with ⟨y, hy⟩
    rcases Finset.subset_singleton_iff.mp hy with rfl | rfl
    · simp at hs; omega
    · have := mem_Tlt.mp (ht (Finset.mem_singleton_self y))
      simp at hs; omega

theorem no_small : ∀ t ∈ (Tset 23).powerset, 2 ≤ t.card →
    t.sum id ≠ 11 ∧ t.sum id ≠ 13 ∧ t.sum id ≠ 23 := by
  decide +kernel

theorem step_eq {m q : ℕ} (hm : T m) (hm3 : 3 ≤ m) (h : Next m q) : step (Tset m) = q := by
  obtain ⟨t, ht, hc, hs⟩ := repr hm hm3 h
  have hfind : (List.range ((Tset m).sum id + 1)).find? (fun p =>
      decide (p.Prime ∧ p ∉ Tset m ∧ ∃ t ∈ (Tset m).powerset, 2 ≤ t.card ∧ t.sum id = p))
      = some q := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      refine ⟨h.2.1.1, fun hq => ?_, t, Finset.mem_powerset.mpr ht, hc, hs⟩
      have := (mem_Tset.mp hq).1; have := h.1; omega
    · rw [List.mem_range]
      have : t.sum id ≤ (Tset m).sum id := Finset.sum_le_sum_of_subset ht
      omega
    · intro j hj
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨hjp, hjn, s, hs1, hs2, hs3⟩
      have hjT : ¬ T j := by
        intro hjT
        by_cases hjm : j ≤ m
        · exact hjn (mem_Tset.mpr ⟨hjm, hjT⟩)
        · exact h.2.2 j (by omega) hj hjT
      have hj3 : j = 11 ∨ j = 13 ∨ j = 23 := by
        unfold T at hjT; tauto
      have hsub : s ⊆ Tset 23 := by
        intro y hy
        have hyle : y ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
        have := mem_Tset.mp (Finset.mem_powerset.mp hs1 hy)
        exact mem_Tset.mpr ⟨by omega, this.2⟩
      have := no_small s (Finset.mem_powerset.mpr hsub) hs2
      omega
  unfold step
  rw [hfind]
  rfl

theorem invariant : ∀ n, 1 ≤ n → first n = Tset (a n) ∧ T (a n) ∧ (2 ≤ n → 3 ≤ a n) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 1, _ => exact ⟨by decide, by decide, by omega⟩
    | 2, _ => exact ⟨by decide, by decide, fun _ => le_rfl⟩
    | k + 3, _ =>
      obtain ⟨h1, h2, h3⟩ := ih (k + 2) (by omega) (by omega)
      obtain ⟨q, hq⟩ := exists_next (a (k + 2))
      have hs : step (first (k + 2)) = q := by rw [h1]; exact step_eq h2 (h3 (by omega)) hq
      have ha : a (k + 3) = q := by rw [← hs]; rfl
      have hf : first (k + 3) = insert (step (first (k + 2))) (first (k + 2)) := rfl
      rw [ha, hf, hs, h1, Tset_next hq]
      exact ⟨rfl, hq.2.1, fun _ => by have := hq.1; have := h3 (by omega); omega⟩

theorem reach : ∀ p, T p → ∃ n, 1 ≤ n ∧ a n = p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hT
    have hp2 := hT.1.two_le
    rcases eq_or_lt_of_le hp2 with h | h
    · exact ⟨1, le_rfl, by rw [← h]; rfl⟩
    · set m := Nat.findGreatest T (p - 1) with hm
      have h2 : T 2 := by decide
      have hTm : T m := Nat.findGreatest_spec (m := 2) (by omega) h2
      have hmlt : m < p := by have := Nat.findGreatest_le (P := T) (p - 1); omega
      have hnext : Next m p := ⟨hmlt, hT, fun r h1 h2 =>
        Nat.findGreatest_is_greatest (P := T) (n := p - 1) h1 (by omega)⟩
      obtain ⟨n, hn1, hn⟩ := ih m hmlt hTm
      match n, hn1, hn with
      | 1, _, hn =>
        have hm2 : m = 2 := by rw [← hn]; rfl
        have hp3 : p = 3 := by
          by_contra hc
          have h3 : T 3 := by decide
          exact hnext.2.2 3 (by omega) (by omega) h3
        exact ⟨2, by norm_num, by rw [hp3]; rfl⟩
      | k + 2, _, hn =>
        refine ⟨k + 3, by omega, ?_⟩
        have hinv := (invariant (k + 2) (by omega)).1
        have hm3 := (invariant (k + 2) (by omega)).2.2 (by omega)
        rw [hn] at hinv hm3
        show step (first (k + 2)) = p
        rw [hinv]
        exact step_eq hTm hm3 hnext

end OMA.A113029Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a113029.main := by
  intro p hp h11 h13 h23
  exact OMA.A113029Proof.reach p ⟨hp, h11, h13, h23⟩
