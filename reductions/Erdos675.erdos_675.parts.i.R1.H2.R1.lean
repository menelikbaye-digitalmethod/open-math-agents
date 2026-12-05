import OMAReductions.R_Erdos675_erdos_675_parts_i_R1

/-!
A shift divisible by the square of the factorial preserves every small prime valuation on the
whole initial window. This takes all negative instances out of the search: only new large
prime factors of the translated positive instances can cause trouble. A concrete shift also
certifies the complete two-sided pattern through 24.
-/

namespace OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R1

theorem valuation_preserved {a q shift : ℕ} (ha : 0 < a) (hq : q.Prime)
    (hshift : q ^ (a.factorization q + 1) ∣ shift) : (a + shift).factorization q = a.factorization q := by
  have hspos : a + shift ≠ 0 := by omega
  have lower : q ^ a.factorization q ∣ a := (hq.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl
  have lowerShift : q ^ a.factorization q ∣ shift :=
    (pow_dvd_pow q (Nat.le_succ (a.factorization q))).trans hshift
  have hlow := (hq.pow_dvd_iff_le_factorization hspos).mp (dvd_add lower lowerShift)
  have hnon : ¬ q ^ (a.factorization q + 1) ∣ a + shift := by
    intro h
    exact Nat.pow_succ_factorization_not_dvd ha.ne' hq ((Nat.dvd_add_iff_left hshift).mpr h)
  have hhigh : ¬ a.factorization q + 1 ≤ (a + shift).factorization q :=
    fun he => hnon ((hq.pow_dvd_iff_le_factorization hspos).mpr he)
  omega

theorem factorial_shift_preserves {n a q shift : ℕ} (ha : 0 < a) (han : a ≤ n) (hq : q.Prime)
    (hqn : q ≤ n) (hm : n.factorial ^ 2 ∣ shift) : (a + shift).factorization q = a.factorization q := by
  apply valuation_preserved ha hq
  have first : q ^ a.factorization q ∣ n.factorial :=
    ((hq.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl).trans (Nat.dvd_factorial ha han)
  have second := Nat.dvd_factorial hq.pos hqn
  rw [pow_succ]
  apply Dvd.dvd.trans _ hm
  simpa only [sq] using mul_dvd_mul first second

theorem parity_iff_squares {m : ℕ} (hm : 0 < m) :
    (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q)) ↔ ∃ x y : ℕ, m = x ^ 2 + y ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  constructor
  · intro h q hq hmod
    have hp := Nat.prime_of_mem_primeFactors hq
    simpa only [Nat.factorization_def _ hp] using h q hp hmod
  · intro h q hq hmod
    by_cases divides : q ∣ m
    · rw [Nat.factorization_def m hq]
      exact h q (Nat.mem_primeFactors.mpr ⟨hq, divides, hm.ne'⟩) hmod
    · rw [Nat.factorization_eq_zero_of_not_dvd divides]; exact Even.zero

private theorem impossible_residue {m : ℕ} (bad : m % 4 = 3 ∨ m % 8 = 6) :
    ¬ ∃ x y : ℕ, m = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, rfl⟩
  have allowed : ∀ x y : Fin 8,
      ¬ ((x.val ^ 2 + y.val ^ 2) % 4 = 3 ∨ (x.val ^ 2 + y.val ^ 2) % 8 = 6) := by decide
  have mod8 : (x ^ 2 + y ^ 2) % 8 = ((x % 8) ^ 2 + (y % 8) ^ 2) % 8 := by
    simp [Nat.add_mod, Nat.pow_mod]
  have mod4 : (x ^ 2 + y ^ 2) % 4 = ((x % 8) ^ 2 + (y % 8) ^ 2) % 4 := by omega
  apply allowed ⟨x % 8, Nat.mod_lt _ (by decide)⟩ ⟨y % 8, Nat.mod_lt _ (by decide)⟩
  simpa only [← mod8, ← mod4] using bad

theorem window_twenty_four : Erdos675.IsTranslation
    {m : ℕ | ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q)} 24 1761984 := by
  refine ⟨by decide, ?_⟩
  intro a ha han
  change (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) ↔
    ∀ q : ℕ, q.Prime → q % 4 = 3 → Even ((a + 1761984).factorization q)
  rw [parity_iff_squares ha, parity_iff_squares (by omega : 0 < a + 1761984)]
  have yes {u v x y z w : ℕ} (hu : u = x ^ 2 + y ^ 2) (hv : v = z ^ 2 + w ^ 2) :
      (∃ x y : ℕ, u = x ^ 2 + y ^ 2) ↔ ∃ z w : ℕ, v = z ^ 2 + w ^ 2 :=
    iff_of_true ⟨x, y, hu⟩ ⟨z, w, hv⟩
  have no {u v : ℕ} (hu : u % 4 = 3 ∨ u % 8 = 6) (hv : v % 4 = 3 ∨ v % 8 = 6) :
      (∃ x y : ℕ, u = x ^ 2 + y ^ 2) ↔ ∃ z w : ℕ, v = z ^ 2 + w ^ 2 :=
    iff_of_false (impossible_residue hu) (impossible_residue hv)
  have modNine {u v : ℕ} (hu : 3 ∣ u) (hu9 : ¬ 9 ∣ u) (hv : 3 ∣ v) (hv9 : ¬ 9 ∣ v) :
      (∃ x y : ℕ, u = x ^ 2 + y ^ 2) ↔ ∃ x y : ℕ, v = x ^ 2 + y ^ 2 := by
    have forbids {w : ℕ} (hw : 3 ∣ w) (hw9 : ¬ 9 ∣ w) : ¬ ∃ x y : ℕ, w = x ^ 2 + y ^ 2 := by
      have hwpos : 0 < w := by cases w <;> simp_all
      rw [← parity_iff_squares hwpos]
      intro parity
      have low : 1 ≤ w.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hwpos.ne').mp (by simpa using hw)
      have high : ¬ 2 ≤ w.factorization 3 := fun h => hw9 ((Nat.prime_three.pow_dvd_iff_le_factorization hwpos.ne').mpr h)
      obtain ⟨half, hhalf⟩ := parity 3 Nat.prime_three (by decide)
      omega
    exact iff_of_false (forbids hu hu9) (forbids hv hv9)
  interval_cases a
  · exact yes (x := 0) (y := 1) (z := 208) (w := 1311) (by decide) (by decide)
  · exact yes (x := 1) (y := 1) (z := 181) (w := 1315) (by decide) (by decide)
  · exact no (by decide) (by decide)
  · exact yes (x := 0) (y := 2) (z := 882) (w := 992) (by decide) (by decide)
  · exact yes (x := 1) (y := 2) (z := 530) (w := 1217) (by decide) (by decide)
  · exact no (by decide) (by decide)
  · exact no (by decide) (by decide)
  · exact yes (x := 2) (y := 2) (z := 734) (w := 1106) (by decide) (by decide)
  · exact yes (x := 0) (y := 3) (z := 108) (w := 1323) (by decide) (by decide)
  · exact yes (x := 1) (y := 3) (z := 195) (w := 1313) (by decide) (by decide)
  · exact no (by decide) (by decide)
  · exact modNine (by decide) (by decide) (by decide) (by decide)
  · exact yes (x := 2) (y := 3) (z := 61) (w := 1326) (by decide) (by decide)
  · exact no (by decide) (by decide)
  · exact no (by decide) (by decide)
  · exact yes (x := 0) (y := 4) (z := 140) (w := 1320) (by decide) (by decide)
  · exact yes (x := 1) (y := 4) (z := 95) (w := 1324) (by decide) (by decide)
  · exact yes (x := 3) (y := 3) (z := 759) (w := 1089) (by decide) (by decide)
  · exact no (by decide) (by decide)
  · exact yes (x := 2) (y := 4) (z := 740) (w := 1102) (by decide) (by decide)
  · exact modNine (by decide) (by decide) (by decide) (by decide)
  · exact no (by decide) (by decide)
  · exact no (by decide) (by decide)
  · exact modNine (by decide) (by decide) (by decide) (by decide)

theorem large_primes_suffice {n shift : ℕ} (hpos : 0 < shift) (hfac : n.factorial ^ 2 ∣ shift)
    (hlarge : ∀ a : ℕ, 1 ≤ a → a ≤ n → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)) :
    Erdos675.IsTranslation {m : ℕ | ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q)} n shift := by
  refine ⟨hpos, ?_⟩
  intro a ha han
  constructor
  · intro good q hq hmod
    by_cases hsmall : q ≤ n
    · rw [factorial_shift_preserves ha han hq hsmall hfac]; exact good q hq hmod
    · exact hlarge a ha han good q hq hmod (by omega)
  · intro shifted q hq hmod
    by_cases hdvd : q ∣ a
    · have bound := (Nat.le_of_dvd ha hdvd).trans han
      rw [← factorial_shift_preserves ha han hq bound hfac]; exact shifted q hq hmod
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]; exact Even.zero

def H1 : Prop :=
  ∀ n : ℕ, 25 ≤ n → ∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
    ∀ a : ℕ, 1 ≤ a → a ≤ n → (a = 1 ∨ a.Prime) → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
    ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)

def H2 : Prop :=
  ∀ n : ℕ, 25 ≤ n →
    (∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (a = 1 ∨ a.Prime) → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)) →
    ∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)

theorem main : H1 → H2 → OMA.R_Erdos675_erdos_675_parts_i_R1.H2 := by
  intro primeOffsets extend n
  by_cases small : n ≤ 24
  · exact ⟨1761984, window_twenty_four.1, fun a ha han => window_twenty_four.2 a ha (han.trans small)⟩
  have bound : 25 ≤ n := by omega
  obtain ⟨shift, hpos, hfac, hlarge⟩ := extend n bound (primeOffsets n bound)
  exact ⟨shift, large_primes_suffice hpos hfac hlarge⟩

end OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R1
