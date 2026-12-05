import OMAStatements.S_oeis_a391269

/-! A391269. A finite cycle of length k has a representative m with
2m+1 ≤ k(2^k+1). This reduces cycle classification at each period to
an explicit finite interval of starting values. -/
namespace OMA.R_oeis_a391269_R1
open OMA.S_oeis_a391269

/-- Small representative of a cycle, with an explicit period-dependent bound. -/
def H1 : Prop := ∀ n k : ℕ, 0 < n → 0 < k → g^[k] n = n →
    ∃ i < k, 0 < g^[i] n ∧ 2 * g^[i] n + 1 ≤ k * (2^k + 1)

/-- Every positive orbit eventually enters a periodic orbit. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∃ j k : ℕ, 0 < k ∧ 0 < g^[j] n ∧
    g^[k] (g^[j] n) = g^[j] n

/-- Finite cycle check at each candidate period. -/
def H3 : Prop := ∀ k m : ℕ, 0 < k → 0 < m → 2*m+1 ≤ k*(2^k+1) →
    g^[k] m = m → ∃ t < k, g^[t] m = 3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a391269.main := by
  intro small periodic classify n hn
  obtain ⟨j,k,hk,hj,hper⟩ := periodic n hn
  obtain ⟨i,_,hi,hle⟩ := small _ _ hj hk hper
  have hshift : g^[k] (g^[i] (g^[j] n)) = g^[i] (g^[j] n) := by
    rw [← Function.iterate_add_apply, Nat.add_comm k i, Function.iterate_add_apply, hper]
  obtain ⟨t,_,ht⟩ := classify _ _ hk hi hle hshift
  exact ⟨t + (i+j), by simpa only [Function.iterate_add_apply] using ht⟩
end OMA.R_oeis_a391269_R1
