import OMAStatements.S_oeis_a158704
import Mathlib

-- Problem: oeis-a158704, lights-out style conjecture on binary vectors of length 4n+3
-- Upstream: formal-conjectures statements/oeis-a158704.lean:0 (declaration OMA.S_oeis_a158704.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the OEIS entry A158704 lists the statement as a conjecture
-- (comment by M. Kurkov, 2021). In the reading fixed by the statement file it is a standard fact
-- of linear algebra over the field with two elements: the neighbour-sum map of a path with an odd
-- number of vertices has the indicator of the even positions as its only nonzero kernel vector,
-- and its image is the orthogonal complement of the kernel. So this is a formalization of a fact
-- that follows from known theory (lights-out type games on paths); no new result is claimed and I
-- did not find this exact statement proved in print (quick check only).
--
-- Proof idea. With w j the complement of bit j of v, solve s (j - 1) + s (j + 1) = w j from the
-- left: s 0 = 0, s 1 = w 0, s (j + 2) = w (j + 1) + s j. All equations hold by construction except
-- the last one, s (4 n + 1) = w (4 n + 2). Since s (2 i + 1) is the sum of w over the even
-- positions up to 2 i, the last equation says that the number of even positions with w = 1 is
-- even, which is the hypothesis because there are 2 n + 2 even positions. The hypothesis
-- v < 2 ^ (4 n + 3) is not needed.

namespace OMA.A158704

/-- Parity of the number of set bits of `v` at the even positions `0, 2, ..., 2 i`. -/
def e (v : ℕ) : ℕ → Bool
  | 0 => v.testBit 0
  | i + 1 => xor (e v i) (v.testBit (2 * i + 2))

/-- The solution vector: `s 0 = 0`, `s 1 = w 0`, `s (j + 2) = w (j + 1) + s j`, where `w` is the
complement of the bits of `v`. -/
def s (v : ℕ) : ℕ → Bool
  | 0 => false
  | 1 => !v.testBit 0
  | j + 2 => xor (!v.testBit (j + 1)) (s v j)

theorem s_odd (v i : ℕ) : s v (2 * i + 1) = xor (e v i) (decide (i % 2 = 0)) := by
  induction i with
  | zero => simp [s, e]
  | succ i ih =>
    have h : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by ring
    rw [h, s, ih, e]
    have h2 : 2 * i + 1 + 1 = 2 * i + 2 := by ring
    rw [h2]
    generalize e v i = a
    generalize v.testBit (2 * i + 2) = b
    rcases Nat.mod_two_eq_zero_or_one i with h3 | h3
    · have h4 : (i + 1) % 2 = 1 := by omega
      cases a <;> cases b <;> simp [h3, h4]
    · have h4 : (i + 1) % 2 = 0 := by omega
      cases a <;> cases b <;> simp [h3, h4]

theorem count_even (v i : ℕ) :
    Odd ((Finset.range (2 * i + 1)).filter (fun t => Even t ∧ v.testBit t)).card ↔
      e v i = true := by
  induction i with
  | zero =>
    rw [Finset.card_filter, Finset.sum_range_one]
    cases hb : v.testBit 0 <;> simp [e, hb]
  | succ i ih =>
    rw [Finset.card_filter] at ih ⊢
    have h : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : ¬ Even (2 * i + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨i, rfl⟩
    have h2 : Even (2 * i + 1 + 1) := ⟨i + 1, by ring⟩
    have h3 : 2 * i + 1 + 1 = 2 * i + 2 := by ring
    rw [if_neg (fun hh => h1 hh.1), add_zero, e]
    rw [h3] at h2 ⊢
    cases hb : v.testBit (2 * i + 2)
    · have h5 : ¬ (Even (2 * i + 2) ∧ false = true) := by simp
      rw [if_neg h5, add_zero, ih]
      simp
    · have h5 : Even (2 * i + 2) ∧ true = true := ⟨h2, rfl⟩
      rw [if_pos h5, Nat.odd_add_one, ih]
      cases e v i <;> simp

theorem last (v n : ℕ)
    (hev : Even ((Finset.range (4 * n + 3)).filter (fun i => Even i ∧ v.testBit i)).card) :
    s v (4 * n + 1) = !v.testBit (4 * n + 2) := by
  have h1 := count_even v (2 * n + 1)
  have h2 : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by ring
  rw [h2] at h1
  have h3 : e v (2 * n + 1) = false := by
    cases h4 : e v (2 * n + 1)
    · rfl
    · exfalso
      exact (Nat.not_odd_iff_even.mpr hev) (h1.mpr h4)
  have h5 := s_odd v (2 * n)
  have h6 : 2 * (2 * n) + 1 = 4 * n + 1 := by ring
  have h7 : 2 * (2 * n) + 2 = 4 * n + 2 := by ring
  have h8 : 2 * n % 2 = 0 := by omega
  rw [h6, h8] at h5
  rw [e, h7] at h3
  rw [h5]
  revert h3
  generalize e v (2 * n) = a
  generalize v.testBit (4 * n + 2) = b
  cases a <;> cases b <;> simp

theorem card0 (S : Finset ℕ) :
    (S.filter (fun i => i + 1 = 0 ∨ 0 + 1 = i)).card = if 1 ∈ S then 1 else 0 := by
  have h : S.filter (fun i => i + 1 = 0 ∨ 0 + 1 = i) = S.filter (fun i => 1 = i) := by
    ext i
    simp only [Finset.mem_filter]
    have h1 : (i + 1 = 0 ∨ 0 + 1 = i) ↔ 1 = i := by omega
    rw [h1]
  rw [h, Finset.filter_eq]
  split_ifs <;> simp

theorem card1 (S : Finset ℕ) (k : ℕ) :
    (S.filter (fun i => i + 1 = k + 1 ∨ k + 1 + 1 = i)).card =
      (if k ∈ S then 1 else 0) + (if k + 2 ∈ S then 1 else 0) := by
  have h : S.filter (fun i => i + 1 = k + 1 ∨ k + 1 + 1 = i) =
      S.filter (fun i => k = i) ∪ S.filter (fun i => k + 2 = i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    have h1 : (i + 1 = k + 1 ∨ k + 1 + 1 = i) ↔ (k = i ∨ k + 2 = i) := by omega
    rw [h1]
    tauto
  have hd : Disjoint (S.filter (fun i => k = i)) (S.filter (fun i => k + 2 = i)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  rw [h, Finset.card_union_of_disjoint hd, Finset.filter_eq, Finset.filter_eq]
  split_ifs <;> simp

end OMA.A158704

theorem OMA.solution : type_of% @OMA.S_oeis_a158704.main := by
  intro n v _ hev
  refine ⟨(Finset.range (4 * n + 3)).filter (fun i => OMA.A158704.s v i = true),
    Finset.filter_subset _ _, ?_⟩
  intro j hj
  have key := OMA.A158704.last v n hev
  have h1 : OMA.A158704.s v 1 = !v.testBit 0 := rfl
  have h2 (k : ℕ) : OMA.A158704.s v (k + 2) = xor (!v.testBit (k + 1)) (OMA.A158704.s v k) := rfl
  cases j with
  | zero =>
    rw [OMA.A158704.card0]
    simp [h1, show 1 < 4 * n + 3 by omega]
    split <;> simp_all
  | succ k =>
    rw [OMA.A158704.card1]
    by_cases hk2 : k + 2 < 4 * n + 3
    · simp only [Finset.mem_filter, Finset.mem_range, h2, hk2, true_and, show k < 4 * n + 3 by omega]
      cases OMA.A158704.s v k <;> cases v.testBit (k + 1) <;> simp
    · obtain rfl : k = 4 * n + 1 := by omega
      simp [key]
      cases v.testBit (4 * n + 1 + 1) <;> simp
