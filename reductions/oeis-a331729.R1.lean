import OMAStatements.S_oeis_a331729
import Mathlib

-- Reduction oeis-a331729.R1 of A331729: Number of Ulam numbers u (A002858) between powers of 2, 2^n < u <= 2^(n+1).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Ulam numbers between `m` and `2m`: conjecture 1 proved, conjecture 2 reduced to a growth bound

Both claims of the target follow from two elementary facts about the Ulam numbers `u`, proved below
from the definition alone:

* `u` is strictly increasing from index 1, and
* `u (n+1) ≤ u n + u (n-1)` for `n ≥ 2`: for `l = h :: s :: _` strictly decreasing, `h + s` has the
  unique representation `s + h` (every other pair `x < y` of entries has `y ≤ s`, so `x + y < h + s`),
  hence `next l ≤ h + s`.

**Conjecture 1 is proved here outright** (a Bertrand postulate for Ulam numbers): for `m > 1` let `N` be
the least index with `m < u N`; then `N ≥ 3`, `u (N-1) ≤ m`, and
`u N ≤ u (N-1) + u (N-2) < 2m`.

**Conjecture 2** needs a second Ulam number in `(m, 2m)`. With `N` as above it is `u (N+1)`, and it lies
below `2m` as soon as `u (n+2) < 2 u n` for `n = N - 1 ≥ 5`; the case `m = 5` is checked directly
(`u 5 = 6`, `u 6 = 8`). So the only missing input is the two-gap growth bound
`u (n+2) < 2 u n` (`n ≥ 5`), split here into a finite range and the open tail:

* `H1`: `u (n+2) < 2 u n` for `5 ≤ n ≤ 20`, a finite computation (the Ulam numbers up to `u 22 = 77`).
* `H2`: the same for every `n > 20`. Numerically `u (n+2)/u n ≤ 1.84` for all `n ≥ 5` with `u n ≤ 2·10^5`
  (maximum `11/6` at `n = 5`), but no growth bound of this strength is known: the definition only yields exponential upper
  bounds such as `u (n+1) ≤ u n + u (n-1)` (and it is not even known that the Ulam numbers have
  positive density).
-/

namespace OMA.R_oeis_a331729_R1
open OMA.S_oeis_a331729

/-- The two-gap bound on a checked range. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 20 → u (n + 2) < 2 * u n

/-- The two-gap bound beyond the checked range: the open part of conjecture 2. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → u (n + 2) < 2 * u n

/-- The candidate `h + s` lies in the defining set of `next (h :: s :: r)`. -/
theorem cand_mem (h s : ℕ) (r : List ℕ) (hl : (h :: s :: r).Pairwise (· > ·)) (hs : 0 < s) :
    (h + s) ∈ {m | (h :: s :: r).headD 0 < m ∧
      (((h :: s :: r).toFinset ×ˢ (h :: s :: r).toFinset).filter
        fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1} := by
  have hhs : s < h := List.rel_of_pairwise_cons hl (List.mem_cons_self)
  have key : ∀ z ∈ h :: s :: r, z = h ∨ z ≤ s := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    · right
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact le_of_lt (List.rel_of_pairwise_cons (List.pairwise_cons.mp hl).2 hz)
  refine ⟨by simp; omega, ?_⟩
  rw [Finset.card_eq_one]
  refine ⟨(s, h), ?_⟩
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy, hsum⟩
    rcases key y hy with rfl | hy'
    · exact ⟨by omega, rfl⟩
    · rcases key x hx with rfl | hx'
      · omega
      · omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by simp, by simp⟩, hhs, by omega⟩

theorem next_spec (h s : ℕ) (r : List ℕ) (hl : (h :: s :: r).Pairwise (· > ·)) (hs : 0 < s) :
    h < next (h :: s :: r) ∧ next (h :: s :: r) ≤ h + s := by
  have hm := cand_mem h s r hl hs
  constructor
  · have := Nat.sInf_mem ⟨_, hm⟩
    exact this.1
  · exact Nat.sInf_le hm

theorem terms_shape : ∀ k, ∃ h s r, terms k = h :: s :: r ∧ (h :: s :: r).Pairwise (· > ·) ∧
    0 < s ∧ r.length = k := by
  intro k
  induction k with
  | zero => exact ⟨2, 1, [], rfl, by decide, by decide, rfl⟩
  | succ k ih =>
    obtain ⟨h, s, r, hk, hp, hs, hr⟩ := ih
    have hn := next_spec h s r hp hs
    have hsh : s < h := List.rel_of_pairwise_cons hp List.mem_cons_self
    refine ⟨next (h :: s :: r), h, s :: r, ?_, ?_, by omega, by simp [hr]⟩
    · simp [terms, hk]
    · refine List.Pairwise.cons ?_ hp
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hn.1
      · have : h > z := List.rel_of_pairwise_cons hp hz
        exact lt_trans this hn.1

theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  obtain ⟨h, s, r, hk, -, -, hr⟩ := terms_shape k
  simp [hk, hr]

theorem rev_stable (k j i : ℕ) (hi : i < k + 2) :
    (terms (k + j)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlen : i < ((terms (k + j)).reverse).length := by
      simp [terms_length]; omega
    rw [show k + (j + 1) = (k + j) + 1 by omega]
    simp only [terms, List.reverse_cons]
    rw [List.getD_append _ _ _ _ hlen, ih]

theorem u_head (k : ℕ) (h s : ℕ) (r : List ℕ) (hk : terms k = h :: s :: r) (hr : r.length = k) :
    u (k + 2) = h ∧ u (k + 1) = s := by
  constructor
  · have := rev_stable k 2 (k + 1) (by omega)
    simp only [u, show k + 2 - 1 = k + 1 by omega] at this ⊢
    rw [this, hk]
    simp [List.getD_eq_getElem?_getD, hr]
  · have := rev_stable k 1 k (by omega)
    simp only [u, show k + 1 - 1 = k by omega] at this ⊢
    rw [this, hk]
    simp [List.getD_eq_getElem?_getD, hr]

/-- `u (k+3) = next (terms k)`, the head of `terms (k+1)`. -/
theorem u_succ_succ_succ (k : ℕ) : u (k + 3) = next (terms k) := by
  obtain ⟨h, s, r, hk, -, -, hr⟩ := terms_shape k
  have := (u_head (k + 1) (next (terms k)) h (s :: r) (by simp [terms, hk]) (by simp [hr])).1
  simpa using this

/-- Each Ulam number exceeds the previous one, and is at most the sum of the two previous ones. -/
theorem u_step (k : ℕ) : u (k + 2) < u (k + 3) ∧ u (k + 3) ≤ u (k + 2) + u (k + 1) := by
  obtain ⟨h, s, r, hk, hp, hs, hr⟩ := terms_shape k
  obtain ⟨h1, h2⟩ := u_head k h s r hk hr
  rw [u_succ_succ_succ, h1, h2, hk]
  exact next_spec h s r hp hs

theorem u_one : u 1 = 1 := by
  have := (u_head 0 2 1 [] rfl rfl).2
  simpa using this

theorem u_two : u 2 = 2 := (u_head 0 2 1 [] rfl rfl).1

theorem u_strict (n : ℕ) (hn : 1 ≤ n) : u n < u (n + 1) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; rw [u_one, u_two]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (u_step k).1

theorem u_ge (n : ℕ) (hn : 1 ≤ n) : n ≤ u n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [u_one]
    · have := u_strict n h; have := ih h; omega

theorem u_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : u a ≤ u b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact le_trans ih (le_of_lt (u_strict b (by omega)))

theorem u_zero : u 0 = 1 := by simp [u, terms]

theorem next21 : next [2, 1] = 3 := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨by decide, by decide⟩
  · refine le_csInf ⟨3, by decide, by decide⟩ ?_
    rintro m ⟨hm, -⟩
    simp at hm; omega

theorem next321 : next [3, 2, 1] = 4 := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨by decide, by decide⟩
  · refine le_csInf ⟨4, by decide, by decide⟩ ?_
    rintro m ⟨hm, -⟩
    simp at hm; omega

theorem next4321 : next [4, 3, 2, 1] = 6 := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨by decide, by decide⟩
  · refine le_csInf ⟨6, by decide, by decide⟩ ?_
    rintro m ⟨hm, hc⟩
    simp at hm
    by_contra hlt
    have : m = 5 := by omega
    subst this
    revert hc; decide

theorem next64321 : next [6, 4, 3, 2, 1] = 8 := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨by decide, by decide⟩
  · refine le_csInf ⟨8, by decide, by decide⟩ ?_
    rintro m ⟨hm, hc⟩
    simp at hm
    by_contra hlt
    have : m = 7 := by omega
    subst this
    revert hc; decide

theorem terms1 : terms 1 = [3, 2, 1] := by simp [terms, next21]
theorem terms2 : terms 2 = [4, 3, 2, 1] := by
  rw [show terms 2 = next (terms 1) :: terms 1 from rfl, terms1, next321]
theorem terms3 : terms 3 = [6, 4, 3, 2, 1] := by
  rw [show terms 3 = next (terms 2) :: terms 2 from rfl, terms2, next4321]

theorem u_three : u 3 = 3 := by rw [u_succ_succ_succ 0]; simpa [terms] using next21
theorem u_four : u 4 = 4 := by rw [u_succ_succ_succ 1, terms1, next321]
theorem u_five : u 5 = 6 := by rw [u_succ_succ_succ 2, terms2, next4321]
theorem u_six : u 6 = 8 := by rw [u_succ_succ_succ 3, terms3, next64321]

/-- The least index with `m < u N` exists and is at least 3 when `1 < m`. -/
theorem first_above (m : ℕ) (hm : 1 < m) :
    ∃ N, 3 ≤ N ∧ m < u N ∧ u (N - 1) ≤ m := by
  have hex : ∃ N, m < u N := ⟨m + 1, by have := u_ge (m + 1) (by omega); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h
    have hlt : Nat.find hex < 3 := by omega
    have hs := Nat.find_spec hex
    interval_cases (Nat.find hex)
    · rw [u_zero] at hs; omega
    · rw [u_one] at hs; omega
    · rw [u_two] at hs; omega
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by
      have : 0 < Nat.find hex := by
        by_contra h0
        have hs := Nat.find_spec hex
        rw [show Nat.find hex = 0 by omega, u_zero] at hs; omega
      omega)
    omega

theorem conj1 : ∀ m : ℕ, 1 < m → ∃ j : ℕ, 1 ≤ j ∧ m < u j ∧ u j < 2 * m := by
  intro m hm
  obtain ⟨N, hN3, hmN, hle⟩ := first_above m hm
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  refine ⟨k + 3, by omega, hmN, ?_⟩
  have h1 := (u_step k).2
  have h2 : u (k + 1) < u (k + 2) := u_strict (k + 1) (by omega)
  simp only [show k + 3 - 1 = k + 2 by omega] at hle
  omega

theorem conj2 (H : ∀ n : ℕ, 5 ≤ n → u (n + 2) < 2 * u n) :
    ∀ m : ℕ, 4 < m → ∃ j : ℕ, 1 ≤ j ∧ m < u j ∧ u j < u (j + 1) ∧ u (j + 1) < 2 * m := by
  intro m hm
  obtain ⟨N, hN3, hmN, hle⟩ := first_above m (by omega)
  have hN5 : 5 ≤ N := by
    by_contra h
    interval_cases N
    · rw [u_three] at hmN; omega
    · rw [u_four] at hmN; omega
  refine ⟨N, by omega, hmN, u_strict N (by omega), ?_⟩
  rcases Nat.eq_or_lt_of_le hN5 with h | h
  · subst h
    rw [u_five] at hmN
    rw [show 5 + 1 = 6 by rfl, u_six]; omega
  · have := H (N - 1) (by omega)
    rw [show N - 1 + 2 = N + 1 by omega] at this
    omega


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331729.main := by
  intro h1 h2
  have H : ∀ n : ℕ, 5 ≤ n → u (n + 2) < 2 * u n := by
    intro n hn
    rcases Nat.lt_or_ge 20 n with h | h
    · exact h2 n h
    · exact h1 n hn h
  exact ⟨conj1, conj2 H⟩

end OMA.R_oeis_a331729_R1
