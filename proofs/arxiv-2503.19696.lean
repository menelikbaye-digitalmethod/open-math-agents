import OMAStatements.S_arxiv_2503_19696

-- Problem: Theorem 2.3 of Barcena-Petisco, Martinez, Merino, Montoya and Vera-Lopez (arXiv 2503.19696)
-- Upstream: formal-conjectures statements/arxiv-2503.19696.lean (declaration OMA.S_arxiv_2503_19696.main)
-- Proof: with A n = ⌊n φ⌋ and n > 0, A (A n) = A n + n - 1 and A (A n + n) = 2 A n + n (from φ^2 = φ + 1
-- and the irrationality of φ). By Rayleigh's theorem for φ and φ + 1 = φ^2, every positive integer is
-- exactly one of A m or ⌊m φ^2⌋ = A m + m (m > 0); substituting and using the Fibonacci recurrence
-- gives the union. The term is strictly increasing in n, which gives disjointness.

namespace OMA.P_arxiv_2503_19696

open OMA.S_arxiv_2503_19696 Real
open scoped goldenRatio

theorem lower_eq (n : ℤ) : lower n = ⌊(n : ℝ) * φ⌋ := rfl

theorem frac (n : ℤ) (hn : n ≠ 0) :
    ((lower n : ℤ) : ℝ) < n * φ ∧ (n : ℝ) * φ < (lower n : ℝ) + 1 := by
  rw [lower_eq]
  refine ⟨lt_of_le_of_ne (Int.floor_le _) ?_, Int.lt_floor_add_one _⟩
  intro h
  exact (goldenRatio_irrational.intCast_mul hn).ne_int _ h.symm

theorem key (n : ℤ) (hn : n ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (lower n : ℝ) = n * φ - x := by
  obtain ⟨h1, h2⟩ := frac n hn
  exact ⟨n * φ - lower n, by linarith, by linarith, by ring⟩

theorem I1 (n : ℤ) (hn : 0 < n) : lower (lower n) = lower n + n - 1 := by
  obtain ⟨x, hx0, hx1, hx⟩ := key n hn.ne'
  rw [lower_eq (lower n), Int.floor_eq_iff]
  have e : (lower n : ℝ) * φ = lower n + n - x * (φ - 1) := by
    rw [hx]; linear_combination (n : ℝ) * goldenRatio_sq
  have h1 : 0 < x * (φ - 1) := mul_pos hx0 (by linarith [one_lt_goldenRatio])
  have h2 : x * (φ - 1) < 1 := by
    have : φ - 1 < 1 := by linarith [goldenRatio_lt_two]
    nlinarith
  push_cast
  constructor <;> linarith

theorem I2 (n : ℤ) (hn : 0 < n) : lower (lower n + n) = 2 * lower n + n := by
  obtain ⟨x, hx0, hx1, hx⟩ := key n hn.ne'
  rw [lower_eq (lower n + n), Int.floor_eq_iff]
  have e : ((lower n : ℝ) + n) * φ = 2 * lower n + n + x * (2 - φ) := by
    rw [hx]; linear_combination (n : ℝ) * goldenRatio_sq
  have h1 : 0 < x * (2 - φ) := mul_pos hx0 (by linarith [goldenRatio_lt_two])
  have h2 : x * (2 - φ) < 1 := by
    have : 2 - φ < 1 := by linarith [one_lt_goldenRatio]
    nlinarith
  push_cast
  constructor <;> linarith

theorem B_eq (k : ℤ) : beattySeq (φ + 1) k = lower k + k := by
  rw [beattySeq, lower_eq, mul_add, mul_one, Int.floor_add_intCast]

theorem lower_strictMono {n m : ℤ} (h : n < m) : lower n < lower m := by
  rw [lower_eq m, Int.lt_iff_add_one_le, Int.le_floor, lower_eq]
  have h1 := Int.floor_le ((n : ℝ) * φ)
  have h2 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
  have h3 : ((n : ℝ) + 1) * φ ≤ m * φ := mul_le_mul_of_nonneg_right h2 goldenRatio_pos.le
  push_cast
  nlinarith [one_lt_goldenRatio]

theorem lower_pos {n : ℤ} (h : 0 < n) : 0 < lower n := by
  have := lower_strictMono h
  simpa [lower_eq] using this

theorem term_strictMono (i : ℕ) (j : ℤ) {n m : ℤ} (h : n < m) : term i j n < term i j m := by
  unfold term
  have h1 := lower_strictMono h
  have hf : (1 : ℤ) ≤ (Nat.fib (i + 1) : ℤ) := by exact_mod_cast Nat.fib_pos.2 (by omega)
  have hf0 : (0 : ℤ) ≤ (Nat.fib i : ℤ) := by positivity
  nlinarith

theorem fib2 (i : ℕ) : (Nat.fib (i + 2) : ℤ) = Nat.fib i + Nat.fib (i + 1) := by
  rw [Nat.fib_add_two]; push_cast; ring

theorem fib3 (i : ℕ) : (Nat.fib (i + 3) : ℤ) = Nat.fib (i + 1) + Nat.fib (i + 2) := by
  rw [show i + 3 = (i + 1) + 2 by ring, Nat.fib_add_two]; push_cast; ring

theorem T1 (i : ℕ) (j m : ℤ) (hm : 0 < m) :
    term i j (lower m) = term (i + 1) ((Nat.fib (i + 1) : ℤ) + j) m := by
  unfold term
  rw [I1 m hm, fib2 i]
  ring

theorem T2 (i : ℕ) (j m : ℤ) (hm : 0 < m) :
    term i j (lower m + m) = term (i + 2) j m := by
  unfold term
  rw [I2 m hm, fib3 i, fib2 i]
  ring

theorem conj : Real.HolderConjugate φ (φ + 1) := by
  rw [Real.holderConjugate_iff]
  refine ⟨one_lt_goldenRatio, ?_⟩
  have a : φ - 1 = φ⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination goldenRatio_sq)
  have b : 2 - φ = (φ + 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination (-1 : ℝ) * goldenRatio_sq)
  rw [← a, ← b]
  ring

theorem rayleigh (m : ℤ) (hm : 0 < m) :
    ((∃ k > 0, lower k = m) ∧ ¬ ∃ k > 0, lower k + k = m) ∨
      ((∃ k > 0, lower k + k = m) ∧ ¬ ∃ k > 0, lower k = m) := by
  have hR := Irrational.beattySeq_symmDiff_beattySeq_pos conj goldenRatio_irrational
  have hmem : m ∈ ({n | 0 < n} : Set ℤ) := hm
  rw [← hR, Set.mem_symmDiff] at hmem
  simp only [Set.mem_ofPred_eq, B_eq] at hmem
  exact hmem

end OMA.P_arxiv_2503_19696

open OMA.P_arxiv_2503_19696 OMA.S_arxiv_2503_19696 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19696.main := by
  intro i j
  constructor
  · ext z
    simp only [Set.mem_union, part, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases rayleigh n hn with ⟨⟨m, hm, rfl⟩, -⟩ | ⟨⟨m, hm, rfl⟩, -⟩
      · exact Or.inl ⟨m, hm, (T1 i j m hm).symm⟩
      · exact Or.inr ⟨m, hm, (T2 i j m hm).symm⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact ⟨lower m, lower_pos hm, T1 i j m hm⟩
      · exact ⟨lower m + m, by linarith [lower_pos hm], T2 i j m hm⟩
  · rw [Set.disjoint_left]
    rintro z ⟨m, hm, rfl⟩ ⟨m', hm', h⟩
    rw [← T1 i j m hm, ← T2 i j m' hm'] at h
    have heq : lower m' + m' = lower m := by
      rcases lt_trichotomy (lower m' + m') (lower m) with hlt | heq | hgt
      · exact absurd h (term_strictMono i j hlt).ne
      · exact heq
      · exact absurd h.symm (term_strictMono i j hgt).ne
    rcases rayleigh (lower m) (lower_pos hm) with ⟨-, hno⟩ | ⟨-, hno⟩
    · exact hno ⟨m', hm', heq⟩
    · exact hno ⟨m, hm, rfl⟩
