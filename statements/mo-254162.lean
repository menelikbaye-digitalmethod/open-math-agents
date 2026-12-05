import Mathlib

/-!
# Quantum power of the first Chern class
Source: https://mathoverflow.net/questions/254162

A sufficient criterion (not a necessary condition): use a positive Chern-number
expansion, as in the monotone case, and suppose the minimal Chern number N
exceeds ceil(n/2). In the algebraic formulation below Q has its quantum
multiplication, H d is the embedded ordinary summand of degree d, and c is
the embedded first Chern class. The divisor multiplication formula on an
ordinary class x consists of its cup term and curve terms q^m times classes
of ordinary degree d+2-2mN. The finite set indexes the nonzero positive
Chern-number levels (classes at the same level may be grouped). Negative
ordinary degrees vanish. No assumption on products of general quantum
classes or on whether c is nonzero is needed.
-/
namespace OMA.S_mo_254162

theorem main : ∀ {Q : Type*} [Ring Q] [Algebra ℂ Q]
    (H : ℤ → Submodule ℂ Q) (c q : Q) (n N : ℕ),
    2 ≤ n → (n+1)/2 < N →
    (1 : Q) ∈ H 0 → (∀ d < 0, H d = ⊥) →
    (∀ (d : ℤ) (x : Q), x ∈ H d →
      ∃ (cup : Q) (s : Finset ℕ) (v : ℕ → Q), cup ∈ H (d+2) ∧
        (∀ m ∈ s, 0 < m ∧ v m ∈ H (d+2-2*(m:ℤ)*(N:ℤ))) ∧
        x*c = cup + ∑ m ∈ s, q^m * v m) →
    ∃ k : ℕ, (n+1)/2 ≤ k ∧ k ≤ n-1 ∧ c^k ∈ H (2*(k:ℤ)) := by sorry
end OMA.S_mo_254162
