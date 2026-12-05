import OMAReductions.R_oeis_a394752_R1

/-!
# `G 286 = 0` for the octal game `.404`

Step `oeis-a394752.R1.H1`.

`tab` lists the Sprague-Grundy values `G 0, …, G 286`. For each `n ≤ 286`, the kernel builds
the list of option values `G a xor G (n - k - a)` (for `k ∈ {1, 3}`, `a ≥ 1`, `k + a < n`)
from `tab`, collects it into a bit mask, and checks that `tab[n]` is its least missing value.
Strong induction on `n` then shows `G n = tab[n]`: the options of `n` only use smaller
piles. In particular `G 286 = tab[286] = 0`.
-/

namespace OMA.Proof_oeis_a394752_R1_H1

open OMA.S_oeis_a394752

/-- `G 0, …, G 286`. -/
def tab : List ℕ :=
  [0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 1, 1, 5, 6, 3, 3, 2, 2, 1, 1, 0, 8, 7, 7, 2, 5, 5, 4, 0, 1,
  1, 2, 2, 8, 8, 4, 5, 5, 6, 6, 7, 7, 2, 8, 1, 1, 11, 10, 7, 6, 6, 5, 5, 4, 4, 11, 11, 2, 2, 8,
  8, 4, 5, 5, 2, 6, 7, 7, 8, 5, 1, 1, 2, 10, 7, 6, 8, 1, 1, 4, 14, 11, 11, 6, 1, 1, 0, 4, 11, 11,
  2, 6, 12, 12, 16, 1, 11, 10, 2, 18, 16, 8, 12, 5, 5, 15, 14, 19, 20, 8, 1, 1, 16, 16, 11, 2, 18, 20, 12, 4,
  24, 1, 11, 2, 26, 19, 8, 8, 1, 17, 16, 6, 7, 7, 12, 8, 8, 16, 10, 11, 11, 15, 18, 5, 5, 4, 23, 15, 11, 25,
  30, 9, 8, 8, 5, 11, 2, 30, 23, 20, 8, 8, 25, 29, 2, 10, 11, 32, 8, 1, 29, 20, 20, 6, 11, 26, 1, 1, 8, 8,
  11, 11, 15, 26, 23, 12, 8, 8, 15, 10, 2, 11, 23, 8, 8, 12, 20, 25, 7, 11, 22, 12, 1, 25, 16, 24, 2, 11, 32, 23,
  4, 12, 12, 34, 15, 6, 23, 23, 19, 8, 8, 20, 6, 6, 14, 15, 32, 5, 5, 20, 20, 19, 11, 11, 26, 5, 13, 13, 20, 7,
  6, 11, 23, 9, 16, 8, 2, 11, 34, 20, 23, 4, 5, 5, 34, 16, 10, 11, 11, 32, 33, 8, 12, 20, 7, 6, 6, 19, 5, 9,
  8, 8, 16, 3, 26, 26, 23, 20, 5, 5, 29, 2, 26, 11, 11, 5, 0]

/-- The option values of a pile of `n` stones, read from the table `t`. -/
def opts (t : List ℕ) (n : ℕ) : List ℕ :=
  [1, 3].flatMap fun k => (List.range n).filterMap fun a =>
    if 1 ≤ a ∧ k + a < n then some (t.getD a 0 ^^^ t.getD (n - k - a) 0) else none

/-- The bit mask of a list of small naturals. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | v :: l => 2 ^ v ||| maskOf l

theorem testBit_maskOf (v : ℕ) : ∀ l : List ℕ, (maskOf l).testBit v = true ↔ v ∈ l
  | [] => by simp [maskOf]
  | w :: l => by
    rw [maskOf, Nat.testBit_or, Bool.or_eq_true, testBit_maskOf v l, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

/-- `tab[n]` is the least value missing from the options of `n`. -/
def okAt (n : ℕ) : Bool :=
  !((maskOf (opts tab n)).testBit (tab.getD n 0)) &&
    Nat.beq (maskOf (opts tab n) &&& (2 ^ tab.getD n 0 - 1)) (2 ^ tab.getD n 0 - 1)

set_option maxRecDepth 100000 in
theorem okAll : (List.range 287).all okAt = true := by decide +kernel

theorem ok_spec (n : ℕ) (hn : n < 287) :
    tab.getD n 0 ∉ opts tab n ∧ ∀ k < tab.getD n 0, k ∈ opts tab n := by
  have h := List.all_eq_true.mp okAll n (List.mem_range.mpr hn)
  simp only [okAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hm => ?_, fun k hk => ?_⟩
  · rw [← testBit_maskOf] at hm
    rw [hm] at h1
    exact absurd h1 (by decide)
  · rw [← testBit_maskOf]
    have e := congrArg (fun x => x.testBit k) (Nat.eq_of_beq_eq_true h2)
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hk, decide_true,
      Bool.and_true] at e
    exact e

theorem mex_eq (s : Finset ℕ) (m : ℕ) (h1 : m ∉ s) (h2 : ∀ k < m, k ∈ s) : mex s = m := by
  unfold mex
  rw [Nat.find_eq_iff]
  exact ⟨h1, fun k hk => not_not.mpr (h2 k hk)⟩

theorem G_eq : ∀ n, n < 287 → G n = tab.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have key : ∀ v, v ∈ ((({1, 3} : Finset ℕ) ×ˢ Finset.range n).filter
        (fun p => 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => (if p.2 < n then G p.2 else 0) ^^^
          (if n - p.1 - p.2 < n then G (n - p.1 - p.2) else 0)) ↔ v ∈ opts tab n := by
      intro v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_range, Prod.exists, opts, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_filterMap, List.mem_range,
        Option.ite_none_right_eq_some, Option.some.injEq]
      constructor
      · rintro ⟨k, a, ⟨⟨hk, ha⟩, h1, h2⟩, rfl⟩
        have e1 : n - k - a < n := by rcases hk with rfl | rfl <;> omega
        refine ⟨k, hk, a, ha, ⟨h1, h2⟩, ?_⟩
        rw [if_pos ha, if_pos e1, ih a ha (by omega), ih (n - k - a) e1 (by omega)]
      · rintro ⟨k, hk, a, ha, ⟨h1, h2⟩, rfl⟩
        have e1 : n - k - a < n := by rcases hk with rfl | rfl <;> omega
        refine ⟨k, a, ⟨⟨hk, ha⟩, h1, h2⟩, ?_⟩
        rw [if_pos ha, if_pos e1, ih a ha (by omega), ih (n - k - a) e1 (by omega)]
    rw [G]
    obtain ⟨s1, s2⟩ := ok_spec n hn
    apply mex_eq
    · rw [key]; exact s1
    · intro k hk; rw [key]; exact s2 k hk

theorem main_proof : OMA.R_oeis_a394752_R1.H1 := by
  rw [OMA.R_oeis_a394752_R1.H1, G_eq 286 (by norm_num)]
  decide +kernel

end OMA.Proof_oeis_a394752_R1_H1

theorem OMA.solution : OMA.R_oeis_a394752_R1.H1 := OMA.Proof_oeis_a394752_R1_H1.main_proof
