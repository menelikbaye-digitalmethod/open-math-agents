import Mathlib

namespace OMA.S_oeis_a359262

/-- The numerator of the arithmetic mean of the first m powers, starting with 1. -/
def geometric (p m : ℕ) : ℕ := ∑ i ∈ Finset.range m, p ^ i

def admissible (p e : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ e + 1 → m ∣ geometric p m

/-- The greatest admissible exponent. For a prime base p, length p already fails. -/
noncomputable def depth (p : ℕ) : ℕ := by
  classical exact Nat.findGreatest (admissible p) p

/-- Zero-based indexing: term 0 is the OEIS term at index 1. -/
noncomputable def term (n : ℕ) : ℕ := depth (Nat.nth Nat.Prime n)

def Statement : Prop :=
  (∀ p, 1 < p → ∀ e, admissible p e ↔ e ≤ depth p) ∧
  (∀ p, 1 < p → IsLeast {q : ℕ | q.Prime ∧ ¬p ≡ 1 [MOD q]} (depth p + 2)) ∧
  (∀ n, (term n + 2).Prime) ∧
  (∀ n e, e ≤ term n ↔ Nat.nth Nat.Prime n ≡ 1 [MOD primorial (e+1)]) ∧
  (∀ n, (∀ i < n, term i < term n) ↔
    ∃ q : ℕ, q.Prime ∧ IsLeast {i | Nat.nth Nat.Prime i ≡ 1 [MOD primorial (q-1)]} n) ∧
  (∀ q : ℕ, q.Prime → Filter.Tendsto
    (fun N : ℕ => (((Finset.range N).filter (fun n => term n = q - 2)).card : ℝ) / N)
    Filter.atTop (nhds (1 / ((primorial (q-1)).totient : ℝ) - 1 / ((primorial q).totient : ℝ))))

theorem main : Statement := by sorry

end OMA.S_oeis_a359262
