import OMAStatements.S_oeis_a389880

/-!
Disproof of `OMA.S_oeis_a389880.main` at n = 146.

Let `Sl` be the 72 numbers below and `Tl = [1, 2, 3] ++ Sl` (75 numbers). For u in `Sl` and v in
`Tl`, the product m = u * v is not practical, because it has a gap at j = 2, 4 or 13: j ≤ m and
the divisors of m that are at most j sum to less than j, so j is not a sum of distinct divisors.
(m odd: gap at 2. m = 2 * odd with 3 not dividing m: gap at 4. m = 6pq with p, q ≥ 17: gap at 13.)
So a permutation as in the conjecture sends the 72 elements of `Sl` into the 71 numbers of
{1, ..., 146} outside `Tl`, which contradicts injectivity.
-/

namespace OMA.A389880Disproof

open OMA.S_oeis_a389880

/-- Sum of the divisors of `m` among `1, ..., j`. -/
def lowSum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => lowSum m j + if m % (j + 1) = 0 then j + 1 else 0

lemma lowSum_eq (m j : ℕ) :
    lowSum m j = ∑ d ∈ Finset.range (j + 1), if d ∣ m then d else 0 := by
  induction j with
  | zero => simp [lowSum]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, lowSum]
    simp only [Nat.dvd_iff_mod_eq_zero]

/-- `m` has a gap at `j`. -/
def gapAt (m j : ℕ) : Bool := decide (0 < m) && decide (j ≤ m) && decide (lowSum m j < j)

/-- `m` has a gap at 2, 4 or 13. -/
def ok (m : ℕ) : Bool := gapAt m 2 || gapAt m 4 || gapAt m 13

lemma not_practical_of_gapAt {m j : ℕ} (h : gapAt m j = true) : ¬ Practical m := by
  simp only [gapAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hj⟩, hlow⟩ := h
  rintro ⟨-, hp⟩
  have hsig : j ≤ ∑ d ∈ m.divisors, d :=
    le_trans hj (Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self m hm.ne'))
  obtain ⟨s, hs, hsum⟩ := hp j hsig
  have hsub : s ⊆ Finset.range (j + 1) := by
    intro d hd
    have h3 : d ≤ ∑ x ∈ s, x :=
      Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
    exact Finset.mem_range.2 (by omega)
  have h1 : ∑ d ∈ s, d = ∑ d ∈ s, (if d ∣ m then d else 0) :=
    Finset.sum_congr rfl fun d hd => (if_pos (Nat.dvd_of_mem_divisors (hs hd))).symm
  have h2 : ∑ d ∈ s, (if d ∣ m then d else 0) ≤
      ∑ d ∈ Finset.range (j + 1), (if d ∣ m then d else 0) :=
    Finset.sum_le_sum_of_subset hsub
  rw [← lowSum_eq] at h2
  omega

lemma not_practical_of_ok {m : ℕ} (h : ok m = true) : ¬ Practical m := by
  simp only [ok, Bool.or_eq_true] at h
  rcases h with (h | h) | h <;> exact not_practical_of_gapAt h

/-- The 72 numbers u. -/
def Sl : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 34, 35, 37, 38, 41, 43, 46, 47, 49, 51, 53, 55, 57, 58,
    59, 61, 62, 65, 67, 69, 71, 73, 74, 77, 79, 82, 83, 85, 86, 87, 89, 91, 93, 94, 95, 97, 101,
    103, 106, 107, 109, 111, 113, 115, 118, 119, 121, 122, 123, 125, 127, 129, 131, 133, 134, 137,
    139, 141, 142, 143, 145, 146]

/-- The 75 numbers v with u * v never practical for u in `Sl`. -/
def Tl : List ℕ := [1, 2, 3] ++ Sl

lemma check : (Sl.all fun u => Tl.all fun v => ok (u * v)) = true := by decide +kernel

/-- `Sl` inside `Fin 146` (shifted by one). -/
def S : Finset (Fin 146) := Finset.univ.filter fun k => (k : ℕ) + 1 ∈ Sl

/-- The complement of `Tl` inside `Fin 146` (shifted by one). -/
def N : Finset (Fin 146) := Finset.univ.filter fun k => (k : ℕ) + 1 ∉ Tl

lemma card_S : S.card = 72 := by decide +kernel

lemma card_N : N.card = 71 := by decide +kernel

end OMA.A389880Disproof

open OMA.A389880Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389880.main) := by
  intro h
  obtain ⟨σ, -, hp, -⟩ := h 146 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have key : ∀ k ∈ S, σ k ∈ N := by
    intro k hk
    simp only [S, N, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    intro hm
    exact not_practical_of_ok
      (List.all_eq_true.1 (List.all_eq_true.1 check _ hk) _ hm) (hp k)
  have hle := Finset.card_le_card_of_injOn σ (fun k hk => key k hk) σ.injective.injOn
  rw [card_S, card_N] at hle
  omega
