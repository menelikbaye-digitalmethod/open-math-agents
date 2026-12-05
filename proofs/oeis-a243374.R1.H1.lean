import OMAReductions.R_oeis_a243374_R1

namespace OMA.A243374Aux

/-- Trial division from `d` on, with fuel. -/
def ptest (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => n < d * d || (n % d != 0 && ptest n k (d + 1))

/-- A kernel-friendly primality test. -/
def primeB (n : ℕ) : Bool := 2 ≤ n && ptest n n 2

theorem ptest_spec (n : ℕ) : ∀ k d, ptest n k d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, h => by simp [ptest] at h
  | k + 1, d, h => by
    intro m hdm hmm hdiv
    simp only [ptest, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ptest_spec n k (d + 1) h2 m hlt hmm hdiv

theorem primeB_spec (n : ℕ) (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms hdiv => ptest_spec n n 2 h.2 m hm ?_ hdiv⟩
  exact Nat.le_sqrt.mp hms

/-- Number of decimal digits below 1000. -/
def dl (b : ℕ) : ℕ := if b < 10 then 1 else if b < 100 then 2 else 3

theorem len_eq (b : ℕ) (h0 : 0 < b) (h1 : b < 1000) : (Nat.digits 10 b).length = dl b := by
  unfold dl
  split_ifs with ha hb
  · apply le_antisymm
    · exact (Nat.digits_length_le_iff (by norm_num) b).2 (by norm_num; omega)
    · exact (Nat.lt_digits_length_iff (by norm_num) b).2 (by norm_num; omega)
  · apply le_antisymm
    · exact (Nat.digits_length_le_iff (by norm_num) b).2 (by norm_num; omega)
    · exact (Nat.lt_digits_length_iff (by norm_num) b).2 (by norm_num; omega)
  · apply le_antisymm
    · exact (Nat.digits_length_le_iff (by norm_num) b).2 (by norm_num; omega)
    · exact (Nat.lt_digits_length_iff (by norm_num) b).2 (by norm_num; omega)

theorem cat_eq (a b : ℕ) (h0 : 0 < b) (h1 : b < 1000) :
    OMA.S_oeis_a243374.cat a b = a * 10 ^ dl b + b := by
  show a * 10 ^ (Nat.digits 10 b).length + b = _
  rw [len_eq b h0 h1]

/-- Witness table. -/
def W : List ℕ := [0, 1, 0, 1, 0, 0, 0, 1, 0, 7, 0, 3, 0, 1, 0, 0, 0, 3, 0, 7, 0, 13, 0, 11, 0, 0, 0, 1, 0, 27, 0, 1, 0, 7, 0, 0, 0, 3, 0, 7, 0, 9, 0, 39, 0, 0, 0, 9, 0, 1, 0, 19, 0, 51, 0, 0, 0, 1, 0, 3, 0, 7, 0, 1, 0, 0, 0, 3, 0, 49, 0, 9, 0, 3, 0, 0, 0, 17, 0, 19, 0, 1, 0, 9, 0, 0, 0, 7, 0, 23, 0, 1, 0, 11, 0, 0, 0, 1, 0, 1, 0, 77, 0, 1, 0, 0, 0, 33, 0, 1, 0, 109, 0, 11, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 7, 0, 1, 0, 51, 0, 39, 0, 0, 0, 3, 0, 21, 0, 59, 0, 21, 0, 0, 0, 13, 0, 47, 0, 1, 0, 1, 0, 0, 0, 9, 0, 7, 0, 9, 0, 19, 0, 0, 0, 29, 0, 3, 0, 37, 0, 149, 0, 0, 0, 7, 0, 21, 0, 1, 0, 13, 0, 0, 0, 1, 0, 17, 0, 3, 0, 1, 0, 0, 0, 27, 0, 9, 0]

def cnd (n : ℕ) : Bool := n % 10 = 1 || n % 10 = 3 || n % 10 = 7 || n % 10 = 9

def okK (n k : ℕ) : Bool :=
  0 < k && k < 1000 && primeB (n * 10 ^ dl k + k) && primeB (k * 10 ^ dl n + n)

def okN (n : ℕ) : Bool := !(0 < n && cnd n) || okK n (W.getD n 0)

set_option maxRecDepth 100000 in
theorem okAll : ∀ n < 201, okN n = true := by
  decide +kernel

end OMA.A243374Aux

open OMA.A243374Aux in
theorem OMA.solution : OMA.R_oeis_a243374_R1.H1 := by
  intro n hn h0 hc
  have h := okAll n (by omega)
  have hc' : cnd n = true := by
    simp only [cnd, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have h2 : okK n (W.getD n 0) = true := by
    simpa [okN, hc', h0] using h
  generalize W.getD n 0 = k at h2
  simp only [okK, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨hk0, hk1⟩, hp1⟩, hp2⟩ := h2
  refine ⟨k, hk0, ?_, ?_⟩
  · rw [cat_eq _ _ hk0 hk1]; exact primeB_spec _ hp1
  · rw [cat_eq _ _ h0 (by omega)]; exact primeB_spec _ hp2
