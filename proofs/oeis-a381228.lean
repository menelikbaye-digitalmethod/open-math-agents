import OMAStatements.S_oeis_a381228

/-! Daniel Zagaynov's A381228 proof, with an explicit quadratic bound on the
first factorial row containing each positive integer. The proof selects a
power of two immediately above a quadratic threshold. -/

/-- Iterating the floor of the square root `j` times sends every `x` with
`m ^ (2 ^ j) ≤ x < (m + 1) ^ (2 ^ j)` to `m`. -/
theorem OMA.reach (m : ℕ) : ∀ (j x : ℕ), m ^ (2 ^ j) ≤ x → x < (m + 1) ^ (2 ^ j) →
    Relation.ReflTransGen OMA.S_oeis_a381228.step x m := by
  intro j
  induction j with
  | zero =>
    intro x h1 h2
    simp only [pow_zero, pow_one] at h1 h2
    have hx : x = m := by omega
    subst hx
    exact Relation.ReflTransGen.refl
  | succ j ih =>
    intro x h1 h2
    have hs : OMA.S_oeis_a381228.step x (Nat.sqrt x) := by
      left
      exact (Real.nat_floor_real_sqrt_eq_nat_sqrt (a := x)).symm
    refine Relation.ReflTransGen.head hs (ih _ ?_ ?_)
    · rw [Nat.le_sqrt']
      calc (m ^ 2 ^ j) ^ 2 = m ^ (2 ^ (j + 1)) := by rw [← pow_mul, pow_succ]
        _ ≤ x := h1
    · rw [Nat.sqrt_lt']
      calc x < (m + 1) ^ (2 ^ (j + 1)) := h2
        _ = ((m + 1) ^ 2 ^ j) ^ 2 := by rw [← pow_mul, pow_succ]

/-- Bernoulli's inequality in the form `(m + n) * m ^ n ≤ m * (m + 1) ^ n`. -/
theorem OMA.bern (m : ℕ) : ∀ n : ℕ, (m + n) * m ^ n ≤ m * (m + 1) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc (m + (n + 1)) * m ^ (n + 1) = ((m + n + 1) * m) * m ^ n := by ring
      _ ≤ ((m + 1) * (m + n)) * m ^ n := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (m + 1) * ((m + n) * m ^ n) := by ring
      _ ≤ (m + 1) * (m * (m + 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = m * (m + 1) ^ (n + 1) := by ring

/-- For `n ≥ 2 m ^ 2` the power `(m + 1) ^ (2 n)` beats `(m + 2 n) * m ^ (2 n)`. -/
theorem OMA.key (m n : ℕ) (hm : 1 ≤ m) (hn : 2 * m ^ 2 ≤ n) :
    (m + 2 * n) * m ^ (2 * n) ≤ (m + 1) ^ (2 * n) := by
  have h := OMA.bern m n
  have h2 : ((m + n) * m ^ n) ^ 2 ≤ (m * (m + 1) ^ n) ^ 2 := Nat.pow_le_pow_left h 2
  have h3 : m ^ 2 * (m + 2 * n) ≤ (m + n) ^ 2 := by
    nlinarith [Nat.mul_le_mul_right n hn, Nat.mul_le_mul_left m hn]
  have h4 : m ^ 2 * ((m + 2 * n) * m ^ (2 * n)) ≤ m ^ 2 * (m + 1) ^ (2 * n) := by
    calc m ^ 2 * ((m + 2 * n) * m ^ (2 * n)) = (m ^ 2 * (m + 2 * n)) * m ^ (2 * n) := by ring
      _ ≤ (m + n) ^ 2 * m ^ (2 * n) := Nat.mul_le_mul_right _ h3
      _ = ((m + n) * m ^ n) ^ 2 := by ring
      _ ≤ (m * (m + 1) ^ n) ^ 2 := h2
      _ = m ^ 2 * (m + 1) ^ (2 * n) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)

/-- A power of two can be chosen within a factor of two of any positive threshold. -/
private theorem dyadic_upper (a : ℕ) (ha : 0 < a) :
    ∃ j : ℕ, a ≤ 2^j ∧ 2^j ≤ 2*a := by
  have hex : ∃ j : ℕ, a ≤ 2^j := ⟨a,Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  cases he : Nat.find hex with
  | zero => simp only [pow_zero]; omega
  | succ k =>
    have h := Nat.find_min hex (show k < Nat.find hex by omega)
    rw [pow_succ]
    omega

/-- Some factorial lies in `[m ^ (2 ^ j), (m + 1) ^ (2 ^ j))` for a suitable `j`. -/
theorem OMA.exists_fact (m : ℕ) (hm : 2 ≤ m) :
    ∃ j k : ℕ, 1 ≤ k ∧ k ≤ m + 8*m^2 ∧ m ^ (2 ^ j) ≤ k.factorial ∧ k.factorial < (m + 1) ^ (2 ^ j) := by
  obtain ⟨r,hr,hupper⟩ := dyadic_upper (2*m^2) (by positivity)
  let n := 2^r
  have hkey := OMA.key m n (by omega) hr
  have h2n : 2 ^ (r+1) = 2*n := by dsimp [n]; rw [pow_succ,Nat.mul_comm]
  have hn1 : 1 ≤ 2 * n := by
    have : 0 < n := by dsimp [n]; positivity
    omega
  have hbig : m ^ (2 * n) ≤ (m + 2 * n).factorial := by
    calc m ^ (2 * n) ≤ (m + 1) ^ (2 * n) := Nat.pow_le_pow_left (by omega) _
      _ ≤ m.factorial * (m + 1) ^ (2 * n) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
      _ ≤ (m + 2 * n).factorial := Nat.factorial_mul_pow_le_factorial
  have hex : ∃ k : ℕ, m ^ (2 * n) ≤ k.factorial := ⟨_, hbig⟩
  have hk : m ^ (2 * n) ≤ (Nat.find hex).factorial := Nat.find_spec hex
  have hkle : Nat.find hex ≤ m + 2 * n := Nat.find_min' hex hbig
  have hm2 : 2 ≤ m ^ (2 * n) := by
    calc 2 ≤ m ^ 1 := by simpa using hm
      _ ≤ m ^ (2 * n) := Nat.pow_le_pow_right (by omega) hn1
  have hmin : ∀ i : ℕ, i < Nat.find hex → ¬ m ^ (2 * n) ≤ i.factorial :=
    fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = k at hk hkle hmin
  refine ⟨r+1, k, ?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at hk
      omega
    · exact h0
  · change n ≤ 2*(2*m^2) at hupper
    omega
  · rw [h2n]; exact hk
  · rw [h2n]
    rcases k with _ | k
    · simp at hk
      omega
    · have hlt : k.factorial < m ^ (2 * n) := Nat.lt_of_not_le (hmin k (Nat.lt_succ_self k))
      calc (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        _ < (k + 1) * m ^ (2 * n) := Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos k)
        _ ≤ (m + 2 * n) * m ^ (2 * n) := Nat.mul_le_mul_right _ hkle
        _ ≤ (m + 1) ^ (2 * n) := hkey

/-- The first row containing a positive integer m is at most m+8m². -/
theorem OMA.bounded_row (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m+8*m^2 ∧ OMA.S_oeis_a381228.InRow k m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    exact ⟨1, le_refl 1, by decide, Nat.one_pos, by simpa using Relation.ReflTransGen.refl⟩
  · obtain ⟨j, k, hk1, hbound, h1, h2⟩ := OMA.exists_fact m h
    exact ⟨k, hk1, hbound, hm, OMA.reach m j _ h1 h2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a381228.main := by
  intro m hm
  obtain ⟨k,hk,_,hrow⟩ := OMA.bounded_row m hm
  exact ⟨k,hk,hrow⟩
