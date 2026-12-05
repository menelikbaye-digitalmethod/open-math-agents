import OMAStatements.S_oeis_a321651

/-!
Disproof of `OMA.S_oeis_a321651.main`: its second conjunct (Sun's Conjecture 2) fails for n = 146.

Let `Sl` be the 72 values of k below and `Ml = [1, 2, 3] ++ Sl` (75 values). For every k in `Sl`
and m in `Ml`, the product k * m is not practical: it has a gap, a number j ≤ k * m such that the
divisors of k * m that are at most j sum to less than j, so j is not a sum of distinct divisors.
Hence a permutation f of {1, ..., 146} as in Conjecture 2 maps the 72 values of `Sl` into the
71 values of {1, ..., 146} outside `Ml`, which is impossible since f is injective.
-/

namespace OMA.A321651Disproof

open OMA.S_oeis_a321651

/-- Sum of the divisors of `M` among `1, ..., j`. -/
def lowSum (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => lowSum M j + if M % (j + 1) = 0 then j + 1 else 0

/-- Search for the first `j` that is not a sum of distinct smaller divisors (with fuel). -/
def findJ (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, d, s =>
    if M % d = 0 then findJ M fuel (d + 1) (s + d)
    else if s < d then d else findJ M fuel (d + 1) s

/-- A certified gap of `M`: `j ≤ M` and the divisors of `M` up to `j` sum to less than `j`. -/
def ok (M : ℕ) : Bool :=
  decide (findJ M 100 1 0 ≤ M) && decide (lowSum M (findJ M 100 1 0) < findJ M 100 1 0)

lemma lowSum_eq (M j : ℕ) :
    lowSum M j = ∑ d ∈ Finset.range (j + 1), if d ∣ M then d else 0 := by
  induction j with
  | zero => simp [lowSum]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, lowSum]
    simp only [Nat.dvd_iff_mod_eq_zero]

lemma not_practical_of_gap {M j : ℕ} (hj : j ≤ M) (hlow : lowSum M j < j) :
    ¬ IsPractical M := by
  rintro ⟨-, h⟩
  obtain ⟨s, hs, hsum⟩ := h j hj
  have hsub : s ⊆ Finset.range (j + 1) := by
    intro d hd
    have h3 : d ≤ ∑ x ∈ s, x :=
      Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
    exact Finset.mem_range.2 (by omega)
  have h1 : ∑ d ∈ s, d = ∑ d ∈ s, (if d ∣ M then d else 0) :=
    Finset.sum_congr rfl fun d hd => (if_pos (Nat.dvd_of_mem_divisors (hs hd))).symm
  have h2 : ∑ d ∈ s, (if d ∣ M then d else 0) ≤
      ∑ d ∈ Finset.range (j + 1), (if d ∣ M then d else 0) :=
    Finset.sum_le_sum_of_subset hsub
  rw [← lowSum_eq] at h2
  omega

lemma not_practical_of_ok {M : ℕ} (h : ok M = true) : ¬ IsPractical M := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact not_practical_of_gap h.1 h.2

/-- The 72 values of k. -/
def Sl : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 34, 35, 37, 38, 41, 43, 46, 47, 49, 51, 53, 55, 57, 58,
    59, 61, 62, 65, 67, 69, 71, 73, 74, 77, 79, 82, 83, 85, 86, 87, 89, 91, 93, 94, 95, 97, 101,
    103, 106, 107, 109, 111, 113, 115, 118, 119, 121, 122, 123, 125, 127, 129, 131, 133, 134, 137,
    139, 141, 142, 143, 145, 146]

/-- The 75 values of m with k * m never practical for k in `Sl`. -/
def Ml : List ℕ := [1, 2, 3] ++ Sl

lemma check : (Sl.all fun k => Ml.all fun m => ok (k * m)) = true := by decide +kernel

/-- The values k (shifted by one) of `Sl` inside `Fin 146`. -/
def S : Finset (Fin 146) := Finset.univ.filter fun k => (k : ℕ) + 1 ∈ Sl

/-- The values m (shifted by one) outside `Ml` inside `Fin 146`. -/
def N : Finset (Fin 146) := Finset.univ.filter fun m => (m : ℕ) + 1 ∉ Ml

lemma card_S : S.card = 72 := by decide +kernel

lemma card_N : N.card = 71 := by decide +kernel

end OMA.A321651Disproof

open OMA.A321651Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321651.main) := by
  intro h
  obtain ⟨f, hf⟩ := h.2 146 (by norm_num)
  have key : ∀ k ∈ S, f k ∈ N := by
    intro k hk
    simp only [S, N, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    intro hm
    exact not_practical_of_ok
      (List.all_eq_true.1 (List.all_eq_true.1 check _ hk) _ hm) (hf k)
  have hle := Finset.card_le_card_of_injOn f (fun k hk => key k hk) f.injective.injOn
  rw [card_S, card_N] at hle
  omega
