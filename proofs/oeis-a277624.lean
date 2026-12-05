import OMAStatements.S_oeis_a277624

/-! Granville and Selfridge, "Product of integers in an interval, modulo squares"
(2001), Corollary 1. https://doi.org/10.37236/1549 -/

namespace DominantPrimeInterval

open OMA.S_oeis_a277624

private theorem no_multiple_inside {p m x : ℕ}
    (low : p * m < x) (high : x < p * (m + 1)) : ¬ p ∣ x := by
  rintro ⟨j, rfl⟩
  have hj : m < j := lt_of_mul_lt_mul_left low (Nat.zero_le p)
  exact (not_le_of_gt high) (Nat.mul_le_mul_left p (Nat.succ_le_of_lt hj))

private theorem impossible_below {p m k : ℕ} (hp : p.Prime) (hm : 0 < m)
    (small : m < p) (before : k < p) (S : Finset ℕ)
    (bounded : S ⊆ Finset.Icc (p * m + 1) (p * m + k)) :
    ¬ IsSquare (p * m * ∏ x ∈ S, x) := by
  rintro ⟨z, hz⟩
  have hd : p ∣ z * z := by
    rw [← hz, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨u, hu⟩ := (hp.dvd_mul.mp hd).elim id id
  have eq : m * (∏ x ∈ S, x) = p * (u * u) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * (m * ∏ x ∈ S, x) = z * z := by simpa only [mul_assoc] using hz
      _ = p * (p * (u * u)) := by rw [hu]; ring
  have factor : p ∣ m * ∏ x ∈ S, x := ⟨u * u, eq⟩
  rcases hp.dvd_mul.mp factor with first | rest
  · exact (not_le_of_gt small) (Nat.le_of_dvd hm first)
  · obtain ⟨x, hx, divides⟩ := (hp.prime.dvd_finsetProd_iff id).mp rest
    have mem := Finset.mem_Icc.mp (bounded hx)
    have high : x < p * (m + 1) := by rw [Nat.mul_add, mul_one]; omega
    exact no_multiple_inside (by omega) high divides

private theorem square_endpoint (m t : ℕ) (hm : 0 < m) (ht : 2 * m + 1 < t) :
    ∃ S : Finset ℕ,
      S ⊆ Finset.Icc ((2 * t + 1) * m + 1) ((2 * t + 1) * m + (2 * t + 1)) ∧
      IsSquare ((2 * t + 1) * m * ∏ x ∈ S, x) := by
  let n := (2 * t + 1) * m
  let a := 2 * m * (t + 1)
  let b := (2 * m + 1) * t
  let c := (2 * m + 1) * (t + 1)
  let d := 2 * (m + 1) * t
  let e := n + (2 * t + 1)
  have hna : n < a := by dsimp [n, a]; nlinarith
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hbc : b < c := by dsimp [b, c]; nlinarith
  have hcd : c < d := by dsimp [c, d]; nlinarith
  have hde : d < e := by dsimp [d, e, n]; nlinarith
  let S : Finset ℕ := {a, b, c, d, e}
  refine ⟨S, ?_, ?_⟩
  · change S ⊆ Finset.Icc (n + 1) e
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have prod : ∏ x ∈ S, x = a * (b * (c * (d * e))) := by
      simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton]; omega) [S]
    refine ⟨2 * m * (m + 1) * (2 * t + 1) * (2 * m + 1) * t * (t + 1), ?_⟩
    rw [prod]
    dsimp [a, b, c, d, e, n]
    ring

private theorem available_at (p m : ℕ) (hp : p.Prime) (hm : 2 ≤ m) (dominates : (m + 1) ^ 2 ≤ p) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc (p * m + 1) (p * m + p) ∧
      IsSquare (p * m * ∏ x ∈ S, x) := by
  by_cases enough : 4 * m + 3 < p
  · have odd := hp.odd_of_ne_two (by omega)
    obtain ⟨t, rfl⟩ := odd
    exact square_endpoint m t (by omega) (by omega)
  have m2 : m = 2 := by nlinarith [sq_nonneg (m - 3 : ℤ)]
  subst m
  have between : 9 ≤ p ∧ p ≤ 11 := by constructor <;> omega
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · refine ⟨{24, 33}, by decide, ⟨132, ?_⟩⟩
    norm_num [Finset.prod_insert]

private theorem largest_factor (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (small : m < p) :
    A006530 (p * m) = p := by
  have hn : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero hm.ne'
  unfold A006530
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hq
    exact (prime.dvd_mul.mp divides).elim (Nat.le_of_dvd hp.pos)
      (fun d => (Nat.le_of_dvd hm d).trans small.le)
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, hn⟩)

theorem result : ∀ n : ℕ, 1 < n → ¬ n.Prime → (∃ p, Dominant n p) →
    A092487 n = A006530 n := by
  rintro n hn composite ⟨p, hp, ⟨m, rfl⟩, big⟩
  have hm : 2 ≤ m := by
    by_contra! h
    interval_cases m
    · simp at hn
    · exact composite (by simpa using hp)
  have div : p * m / p = m := Nat.mul_div_cancel_left _ hp.pos
  rw [div] at big
  have small := big.trans (Nat.sqrt_lt_self hp.one_lt)
  have dominates := Nat.le_sqrt'.mp (Nat.succ_le_of_lt big)
  rw [largest_factor p m hp (by omega) small]
  unfold A092487
  refine IsLeast.csInf_eq ⟨available_at p m hp hm dominates, ?_⟩
  intro k hk
  by_contra! before
  obtain ⟨S, bound, square⟩ := hk
  exact impossible_below hp (by omega) small before S bound square


end DominantPrimeInterval

theorem OMA.solution : type_of% @OMA.S_oeis_a277624.main :=
  DominantPrimeInterval.result
