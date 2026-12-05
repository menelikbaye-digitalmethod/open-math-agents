import OMAStatements.S_oeis_a128280

-- Reduction oeis-a128280.R1 of A128280: least unused number with a(n) + a(n-1) prime, a(0) = 0.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A128280 (`Function.Bijective a`)

We prove directly that:
* The candidate set at every step is nonempty (by Euclid's theorem on infinitely many primes),
  yielding `a (n + 1) ∉ pre n` and `(a n + a (n + 1)).Prime` for all `n`.
* `a` is injective (`Function.Injective a`), with initial values `a 0 = 0`, `a 1 = 2`, `a 2 = 1`.
* For every `n ≥ 1`, `a n + a (n + 1) ≥ 3` is an odd prime, forcing strict parity alternation
  for all `k : ℕ`: `Even (a (2 * k + 1))` and `Odd (a (2 * k + 2))`.

This reduces `Function.Bijective a` to surjectivity onto the remaining positive even and odd
integers at their forced parity indices:
* `H1`: every even `m > 2` occurs at an odd index `2 * k + 1`.
* `H2`: every odd `m > 1` occurs at an even index `2 * k + 2`.
-/

namespace OMA.R_oeis_a128280_R1

open OMA.S_oeis_a128280

/-- Every even integer `m > 2` appears at some odd index `2 * k + 1`. -/
def H1 : Prop := ∀ m : ℕ, 2 < m → Even m → ∃ k : ℕ, a (2 * k + 1) = m

/-- Every odd integer `m > 1` appears at some positive even index `2 * k + 2`. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → ∃ k : ℕ, a (2 * k + 2) = m

lemma candidate_nonempty (p : List ℕ) :
    ({m : ℕ | m ∉ p ∧ (p.getLastD 0 + m).Prime}).Nonempty := by
  have hle : ∀ x ∈ p, x ≤ p.foldl max 0 := by
    have hgen : ∀ (init : ℕ) (xs : List ℕ),
        init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init := by
      intro init xs
      induction xs generalizing init with
      | nil => exact ⟨le_rfl, by simp⟩
      | cons y ys ih =>
        obtain ⟨h1, h2⟩ := ih (max init y)
        refine ⟨le_trans (le_max_left init y) h1, ?_⟩
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_trans (le_max_right init x) h1
        · exact h2 x hx
    exact (hgen 0 p).2
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (p.foldl max 0 + p.getLastD 0 + 1)
  refine ⟨q - p.getLastD 0, ?_, ?_⟩
  · intro hmem
    have := hle _ hmem
    omega
  · have heq : p.getLastD 0 + (q - p.getLastD 0) = q := by omega
    rwa [heq]

lemma a_succ_eq (n : ℕ) :
    a (n + 1) = sInf {m : ℕ | m ∉ pre n ∧ (a n + m).Prime} := by
  unfold a
  rw [pre, List.getLastD_concat]

lemma a_succ_spec (n : ℕ) :
    a (n + 1) ∉ pre n ∧ (a n + a (n + 1)).Prime := by
  rw [a_succ_eq]
  exact Nat.sInf_mem (candidate_nonempty (pre n))

lemma a_mem_pre {i n : ℕ} (h : i ≤ n) : a i ∈ pre n := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    simp [a, pre]
  | succ k ih =>
    by_cases hik : i ≤ k
    · rw [pre]
      exact List.mem_append_left _ (ih hik)
    · have hi : i = k + 1 := by omega
      subst hi
      rw [a_succ_eq, pre]
      simp [a]

lemma a_injective : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    cases j with
    | zero => omega
    | succ k =>
      have hmem : a i ∈ pre k := a_mem_pre (by omega)
      rw [hij] at hmem
      exact (a_succ_spec k).1 hmem
  · rfl
  · exfalso
    cases i with
    | zero => omega
    | succ k =>
      have hmem : a j ∈ pre k := a_mem_pre (by omega)
      rw [← hij] at hmem
      exact (a_succ_spec k).1 hmem

lemma a_zero : a 0 = 0 := by
  rfl

lemma a_one : a 1 = 2 := by
  have hspec := a_succ_spec 0
  have hle : a 1 ≤ 2 := by
    rw [a_succ_eq]
    apply Nat.sInf_le
    refine ⟨by simp [pre], by rw [a_zero]; norm_num⟩
  have hne0 : a 1 ≠ 0 := fun h => absurd (a_injective (h.trans a_zero.symm)) (by decide)
  have hne1 : a 1 ≠ 1 := by
    intro h
    have hp := hspec.2
    rw [a_zero, h] at hp
    norm_num at hp
  omega

lemma a_two : a 2 = 1 := by
  have hpre1 : pre 1 = [0, 2] := by
    have h1 : sInf {m : ℕ | m ∉ pre 0 ∧ ((pre 0).getLastD 0 + m).Prime} = 2 := by
      have := a_succ_eq 0
      unfold a at this
      rw [← this]
      exact a_one
    rw [pre, h1]
    rfl
  have hspec := a_succ_spec 1
  have hle : a 2 ≤ 1 := by
    rw [a_succ_eq]
    apply Nat.sInf_le
    refine ⟨by simp [hpre1], by rw [a_one]; norm_num⟩
  have hne0 : a 2 ≠ 0 := fun h => hspec.1 (by simp [hpre1, ← h])
  omega

lemma odd_sum_of_ge_one {n : ℕ} (hn : 1 ≤ n) : Odd (a n + a (n + 1)) := by
  have hp : (a n + a (n + 1)).Prime := (a_succ_spec n).2
  have hne0 : a n ≠ 0 := fun h => by
    have := a_injective (h.trans a_zero.symm)
    omega
  have hne0' : a (n + 1) ≠ 0 := fun h => by
    have := a_injective (h.trans a_zero.symm)
    omega
  have hne : a n ≠ a (n + 1) := fun h => by
    have := a_injective h
    omega
  have hgt2 : a n + a (n + 1) ≠ 2 := by omega
  exact hp.odd_of_ne_two hgt2

lemma a_parity_alt (k : ℕ) : Even (a (2 * k + 1)) ∧ Odd (a (2 * k + 2)) := by
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by norm_num, show 2 * 0 + 2 = 2 by norm_num, a_one, a_two]
    exact ⟨by decide, by decide⟩
  | succ j ih =>
    have hodd1 : Odd (a (2 * j + 2) + a (2 * j + 3)) := odd_sum_of_ge_one (by omega)
    have hev : Even (a (2 * j + 3)) := by
      obtain ⟨r, hr⟩ := ih.2
      obtain ⟨s, hs⟩ := hodd1
      exact ⟨s - r, by omega⟩
    have hodd2 : Odd (a (2 * j + 3) + a (2 * j + 4)) := odd_sum_of_ge_one (by omega)
    have hodd_next : Odd (a (2 * j + 4)) := by
      obtain ⟨r, hr⟩ := hev
      obtain ⟨s, hs⟩ := hodd2
      exact ⟨s - r, by omega⟩
    exact ⟨by simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by omega] using hev,
           by simpa [show 2 * (j + 1) + 2 = 2 * j + 4 by omega] using hodd_next⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128280.main := by
  intro h1 h2
  refine ⟨a_injective, ?_⟩
  intro m
  by_cases hm0 : m = 0
  · exact ⟨0, hm0 ▸ a_zero⟩
  by_cases hm1 : m = 1
  · exact ⟨2, hm1 ▸ a_two⟩
  by_cases hm2 : m = 2
  · exact ⟨1, hm2 ▸ a_one⟩
  rcases Nat.even_or_odd m with hev | hodd
  · obtain ⟨k, hk⟩ := h1 m (by omega) hev
    exact ⟨2 * k + 1, hk⟩
  · obtain ⟨k, hk⟩ := h2 m (by omega) hodd
    exact ⟨2 * k + 2, hk⟩

end OMA.R_oeis_a128280_R1
