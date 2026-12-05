import Mathlib

/-! Mirko Primc, *New partition identities for odd w odd*, Conjecture 2.1
(arXiv:2301.12484). Rows are numbered upwards from zero as in the author's
list of initial frequencies below equation (2.6). -/

namespace OMA.S_arxiv_2301_12484

abbrev Row (ℓ : ℕ) := Fin (2 * ℓ - 1)

/-- Column index `c` stores the multiplicity of the positive part `c+1`.
A partition of weight `n` has no part or multiplicity larger than `n`. -/
abbrev Frequencies (ℓ n : ℕ) := Row ℓ → Fin n → Fin (n + 1)

/-- Initial frequencies of the extended array. From the bottom they are
`k₀, k₁, 0, k₂, 0, …, k_{ℓ−1}, kℓ`, with the zeros only in interior even rows. -/
def boundary {ℓ : ℕ} (k : Fin (ℓ + 1) → ℕ) (r : Row ℓ) : ℕ :=
  if r.val = 0 then k 0
  else if r.val + 2 = 2 * ℓ then k (Fin.last ℓ)
  else if r.val % 2 = 1 then
    k ⟨(r.val + 1) / 2, by have hr : r.val < 2 * ℓ - 1 := r.isLt; omega⟩
  else 0

/-- The path coordinate `x` is the part size plus one. On an even row,
the initial cell has coordinate 1 (size 0). On an odd row it has coordinate
0 (size −1). At larger path coordinates only the actual parts contribute. -/
def entry {ℓ n : ℕ} (k : Fin (ℓ + 1) → ℕ) (f : Frequencies ℓ n)
    (r : Row ℓ) (x : ℕ) : ℕ :=
  if x ≤ 1 then boundary k r
  else if h : x - 2 < n then (f r ⟨x - 2, h⟩).val
  else 0

/-- Equation (2.6). Reading a downward path backwards preserves its sum.
The first condition makes exactly the positive cells of (2.1) available. -/
def admissible {ℓ n : ℕ} (k : Fin (ℓ + 1) → ℕ) (f : Frequencies ℓ n) : Prop :=
  (∀ r c, r.val % 2 ≠ (c.val + 1) % 2 → (f r c).val = 0) ∧
    ∀ path : Row ℓ → ℕ, (∀ r, (r.val + path r) % 2 = 1) →
      (∀ r s : Row ℓ, s.val = r.val + 1 →
        path s = path r + 1 ∨ path r = path s + 1) →
      (∑ r, entry k f r (path r)) ≤ ∑ i, k i

/-- Number of admissible colored partitions of weight `n`, equation (2.2). -/
noncomputable def partitionCount {ℓ : ℕ} (k : Fin (ℓ + 1) → ℕ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Frequencies ℓ n =>
    (∑ r, ∑ c, (c.val + 1) * (f r c).val) = n ∧ admissible k f)).card

/-- All terms of the partition generating function through degree `N`. -/
noncomputable def generatingSection {ℓ : ℕ} (k : Fin (ℓ + 1) → ℕ) (N : ℕ) :
    Polynomial ℤ :=
  ∑ n ∈ Finset.range (N + 1),
    Polynomial.monomial n (partitionCount k n : ℤ)

/-- All Euler factors that can change a coefficient of degree at most `N`. -/
noncomputable def factors (N : ℕ) (e : ℕ → ℕ) : Polynomial ℤ :=
  ∏ d ∈ Finset.Icc 1 N, (1 - Polynomial.X ^ d) ^ e d

/-- Conjecture 2.1. The Euler product has signed exponents `b d` in the
denominator, periodic modulo `2ℓ+2k`. Clearing its denominator gives
the displayed coefficient identity in every degree. -/
theorem main :
    ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 2 ≤ ℓ → 0 < ∑ i, k i →
      ∃ b : ℕ → ℤ, Function.Periodic b (2 * ℓ + 2 * ∑ i, k i) ∧
        ∀ N : ℕ,
          (generatingSection k N * factors N (fun d => (b d).toNat)).coeff N =
            (factors N (fun d => (-(b d)).toNat)).coeff N := by
  sorry

end OMA.S_arxiv_2301_12484
