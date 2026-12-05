import OMAStatements.S_oeis_a356253

namespace OMA.S_oeis_a356253

open Polynomial

/-- Constant, linear, and quadratic coefficients after the first n factors. -/
def row (f : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 0, 0)
  | n+1 => let (a,b,c) := row f n
           (f n * a, a + f n * b, b + f n * c)

noncomputable def poly (f : ℕ → ℕ) (n : ℕ) : ℕ[X] :=
  ∏ i ∈ Finset.range n, (X + C (f i))

private theorem coeffs (f : ℕ → ℕ) (n : ℕ) :
    ((poly f n).coeff 0, (poly f n).coeff 1, (poly f n).coeff 2) = row f n := by
  induction n with
  | zero => simp [poly, row, coeff_one]
  | succ n ih =>
    rw [row, ← ih]
    simp only [poly, Finset.prod_range_succ, mul_add, coeff_add, coeff_mul_C,
      coeff_mul_X_zero, coeff_mul_X, zero_add]
    simp [mul_comm]

noncomputable abbrev primeAt : ℕ → ℕ := Nat.nth Nat.Prime

private theorem primorial_poly (n : ℕ) : P (A002110 n) = poly primeAt n := by
  let l := (Finset.range n).toList.map primeAt
  have hl : l.prod = A002110 n := Finset.prod_map_toList _ _
  have primes : ∀ q ∈ l, Nat.Prime q := by
    intro q h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact Nat.prime_nth_prime _
  rw [P, ← ((Nat.primeFactorsList_unique hl primes).map (fun q : ℕ => (X : ℕ[X]) + C q)).prod_eq]
  simpa only [l, List.map_map, Function.comp_def, poly] using
    (Finset.range n).prod_map_toList (fun i => (X : ℕ[X]) + C (primeAt i))

/-- The rational sum is the linear coefficient divided by the constant coefficient. -/
private theorem ratio (n : ℕ) :
    0 < (row primeAt n).1 ∧ ∑ i ∈ Finset.range n, (1 : ℚ) / (primeAt i : ℚ) =
      ((row primeAt n).2.1 : ℚ) / (row primeAt n).1 := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    obtain ⟨hp, hs⟩ := ih
    have hq := (Nat.prime_nth_prime n).pos
    simp only [row, Finset.sum_range_succ, hs, Nat.cast_add, Nat.cast_mul]
    constructor
    · positivity
    · have hp' : (row primeAt n).1 ≠ 0 := by omega
      have hq' : primeAt n ≠ 0 := (Nat.prime_nth_prime n).ne_zero
      field_simp
      ring

private def screen (k : ℕ) : Prop :=
  if k ≤ 32 then k.Prime else k.Coprime (32).factorial

private instance (k : ℕ) : Decidable (screen k) := by
  unfold screen
  split <;> infer_instance

private theorem screen_iff (k : ℕ) (hk : k < 1050) : screen k ↔ k.Prime := by
  unfold screen
  split_ifs with h
  · rfl
  constructor
  · intro hc
    rw [Nat.coprime_factorial_iff (by omega)] at hc
    by_contra hn
    have := Nat.minFac_sq_le_self (by omega : 0 < k) hn
    nlinarith
  · exact fun hp => hp.coprime_factorial_of_lt (by omega)

private def small (i : ℕ) := ((List.range 1050).filter screen).getD i 0

private theorem filtered_range (f : ℕ → Prop) [DecidablePred f] (n : ℕ) :
    (List.range n).filter f = (List.range (Nat.count f n)).map (Nat.nth f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih, Nat.count_succ]
    by_cases h : f n
    · simp [h, List.range_succ, Nat.nth_count h]
    · simp [h]

set_option maxRecDepth 10000 in
private theorem prime_prefix (i : ℕ) (hi : i < 176) : primeAt i = small i := by
  have same : (List.range 1050).filter screen = (List.range 1050).filter Nat.Prime := by
    apply List.filter_congr
    intro k hk
    simp [screen_iff k (List.mem_range.mp hk)]
  have length : ((List.range 1050).filter screen).length = 176 := by decide +kernel
  rw [same, filtered_range, List.length_map, List.length_range] at length
  rw [small, same, filtered_range, List.getD_eq_getElem _ _ (by simpa [length] using hi)]
  simp

set_option maxRecDepth 10000 in
private theorem row_prefix (n : ℕ) (hn : n ≤ 176) : row primeAt n = row small n := by
  induction n with
  | zero => simp only [row]
  | succ n ih => simp only [row, ih (by omega), prime_prefix n (by omega)]

private def rising (r : ℕ × ℕ × ℕ) := r.1 < r.2.1 ∧ r.2.1 < r.2.2

set_option maxRecDepth 10000 in
theorem rising_from (n : ℕ) (hn : 176 ≤ n) : rising (row primeAt n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [row_prefix 176 le_rfl]
    unfold rising
    decide +kernel
  | succ n hn ih =>
    obtain ⟨h₀,h₁⟩ := ih
    have pos := (Nat.prime_nth_prime n).pos
    have lt₀ := Nat.mul_lt_mul_of_pos_left h₀ pos
    have lt₁ := Nat.mul_lt_mul_of_pos_left h₁ pos
    exact ⟨lt₀.trans_le (Nat.le_add_left _ _), Nat.add_lt_add h₀ lt₁⟩

private theorem num_bound (a b : ℕ) (hb : 0 < b) : ((a : ℚ) / b).num ≤ (a : ℤ) := by
  rw [← Int.cast_natCast a, ← Rat.mkRat_eq_div, Rat.num_mkRat, if_neg hb.ne']
  exact Int.ediv_le_self _ (Int.natCast_nonneg _)

private theorem coeff_le_max (n d : ℕ) : (poly primeAt n).coeff d ≤ a (A002110 n) := by
  rw [a, primorial_poly]
  by_cases h : (poly primeAt n).coeff d = 0
  · simp [h]
  · exact Finset.le_sup (mem_support_iff.mpr h)

theorem strict_from (n : ℕ) (hn : 176 ≤ n) : A024451 n < (a (A002110 n) : ℤ) := by
  obtain ⟨hp, hs⟩ := ratio n
  rw [A024451, hs]
  have hc := congrArg (fun r : ℕ × ℕ × ℕ => r.2.2) (coeffs primeAt n)
  have hm := coeff_le_max n 2
  change (poly primeAt n).coeff 2 = _ at hc
  rw [hc] at hm
  exact lt_of_le_of_lt (num_bound _ _ hp) (by exact_mod_cast ((rising_from n hn).2.trans_le hm))

end OMA.S_oeis_a356253

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356253.main) := by
  intro h
  exact (OMA.S_oeis_a356253.strict_from 176 le_rfl).ne' (h 176 (by decide))

