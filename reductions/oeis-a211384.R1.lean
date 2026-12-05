import OMAStatements.S_oeis_a211384

namespace OMA.A211384

open OMA.S_oeis_a211384

private theorem terms_size (k : ℕ) : (terms k).size = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem terms_one (k : ℕ) : (terms k)[1]? = some 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : 1 < (terms k).size := by rw [terms_size]; omega
    rw [terms, Array.getElem?_push_lt hlt]
    simpa only [getElem?_pos (terms k) 1 hlt] using ih

private theorem terms_two (k : ℕ) : (terms k)[2]? = some 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : 2 < (terms k).size := by rw [terms_size]; omega
    rw [terms, Array.getElem?_push_lt hlt]
    simpa only [getElem?_pos (terms k) 2 hlt] using ih

private theorem pushed_value (xs : Array ℕ) (i x : ℕ) (hi : i = xs.size) :
    (xs.push x)[i]?.getD 0 = x := by
  subst i
  rw [getElem?_pos (xs.push x) xs.size (by simp), Array.getElem_push_eq]
  rfl

private theorem prime_fold (n : ℕ) (hp : n.Prime) (xs : Array ℕ)
    (hone : xs[1]? = some 1) (ds : List ℕ) (hds : ∀ d ∈ ds, d < n) :
    ds.foldl (fun acc d =>
      if 0 < d ∧ n % d = 0 then Nat.lcm acc (xs[d]?.getD 1) else acc) 1 = 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hlt := hds d (by simp)
    have htail : ∀ q ∈ ds, q < n := fun q hq => hds q (by simp [hq])
    rw [List.foldl_cons]
    by_cases h : 0 < d ∧ n % d = 0
    · have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2)
      have : d = 1 := hd.resolve_right (ne_of_lt hlt)
      subst d
      simpa [hone, h] using ih htail
    · simpa [h] using ih htail

/-- After the special initial value at two, every prime index increases the sequence by one. -/
theorem prime_increment (n : ℕ) (hn : 3 ≤ n) (hp : n.Prime) :
    a n = a (n - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hprev : k + 3 - 1 - 2 = k := by omega
  have hcurr : k + 3 - 2 = k + 1 := by omega
  have hfold := prime_fold (k + 3) hp (terms k) (terms_one k) (List.range (k + 3))
    (fun d hd => List.mem_range.mp hd)
  rw [a, a, hcurr, hprev, terms, hfold]
  rw [pushed_value _ _ _ (terms_size k).symm]
  simp [show k + 3 - 1 = k + 2 by omega]

private def foldStep (n : ℕ) (xs : Array ℕ) (acc d : ℕ) : ℕ :=
  if 0 < d ∧ n % d = 0 then Nat.lcm acc (xs[d]?.getD 1) else acc

private theorem fold_preserves_dvd {b n : ℕ} (xs : Array ℕ) (ds : List ℕ)
    (acc : ℕ) (hacc : b ∣ acc) : b ∣ ds.foldl (foldStep n xs) acc := by
  induction ds generalizing acc with
  | nil => exact hacc
  | cons d ds ih =>
    rw [List.foldl_cons]
    apply ih
    unfold foldStep
    split
    · exact dvd_trans hacc (Nat.dvd_lcm_left _ _)
    · exact hacc

private theorem fold_includes_two (n : ℕ) (he : 2 ∣ n) (xs : Array ℕ)
    (htwo : xs[2]? = some 3) (ds : List ℕ) (hd : 2 ∈ ds) (acc : ℕ) :
    3 ∣ ds.foldl (foldStep n xs) acc := by
  induction ds generalizing acc with
  | nil => simp at hd
  | cons d ds ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hd with h | h
    · subst d
      have hm : n % 2 = 0 := Nat.mod_eq_zero_of_dvd he
      apply fold_preserves_dvd
      simpa [foldStep, hm, htwo] using Nat.dvd_lcm_right acc 3
    · exact ih h (foldStep n xs acc d)

/-- Every positive even index greater than one has a value divisible by three. -/
theorem three_dvd_even_index (n : ℕ) (hn : 2 ≤ n) (he : 2 ∣ n) :
    3 ∣ a n := by
  by_cases htwo : n = 2
  · subst n
    decide
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [a, show k + 3 - 2 = k + 1 by omega, terms]
  rw [pushed_value _ _ _ (terms_size k).symm]
  apply dvd_mul_of_dvd_right
  exact fold_includes_two (k + 3) he (terms k) (terms_two k)
    (List.range (k + 3)) (List.mem_range.mpr (by omega)) 1

/-- An even index immediately after a prime greater than two cannot be an exception. -/
theorem even_after_prime (n : ℕ) (hn : 4 ≤ n) (he : 2 ∣ n) (hp : (n - 1).Prime) :
    a n ≠ a (n - 1) + 1 := by
  intro h
  have hNow := three_dvd_even_index n (by omega) he
  have hPrevious := three_dvd_even_index (n - 2) (by omega) (by omega)
  have hPrime := prime_increment (n - 1) (by omega) hp
  rw [show n - 1 - 1 = n - 2 by omega] at hPrime
  omega

/-- The stated equivalence holds at every composite index through 25. -/
theorem bounded (n : ℕ) (hn : n < 26) (h1 : 1 < n) (hp : ¬ n.Prime) :
    a n = a (n - 1) + 1 ↔ n = 10 ∨ n = 25 := by
  have table : ∀ i : Fin 26, 1 < i.val → ¬ i.val.Prime →
      (a i.val = a (i.val - 1) + 1 ↔ i.val = 10 ∨ i.val = 25) := by decide +kernel
  exact table ⟨n, hn⟩ h1 hp

end OMA.A211384

namespace OMA.R_oeis_a211384_R1

open OMA.S_oeis_a211384

/-- Odd composite indices beyond the finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 26 ≤ n → ¬ n.Prime → ¬ 2 ∣ n → a n ≠ a (n - 1) + 1

/-- Even indices beyond the finite check whose predecessor is composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 26 ≤ n → 2 ∣ n → ¬ (n - 1).Prime → a n ≠ a (n - 1) + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211384.main := by
  intro hOdd hEven n hn hp
  by_cases small : n < 26
  · exact OMA.A211384.bounded n small hn hp
  · have hlarge : a n ≠ a (n - 1) + 1 := by
      by_cases he : 2 ∣ n
      · by_cases hPrev : (n - 1).Prime
        · exact OMA.A211384.even_after_prime n (by omega) he hPrev
        · exact hEven n (by omega) he hPrev
      · exact hOdd n (by omega) hp he
    constructor
    · exact fun heq => False.elim (hlarge heq)
    · omega

end OMA.R_oeis_a211384_R1
