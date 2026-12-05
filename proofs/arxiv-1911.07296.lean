import OMAStatements.S_arxiv_1911_07296

/-!
Proof of Theorem 1.1 of arXiv:1911.07296 (Maria Borralho), following the paper.

Write `a = a₁a₂`, `b = a₂a₁ = b₁b₂`, `c = b₂b₁` in `S¹`. If `a₁a₂ = a₂a₁` then `a = b`, and if
`b₁b₂ = b₂b₁` then `b = c`; both cases are immediate. Otherwise all four factors lie in `S`, so
the hypothesis gives `a = (a₁a₂)ⁿ` and `c = (b₂b₁)ⁿ`. With `n = m + 2`,
`a = a₁ bⁿ⁻¹ a₂ = (a₁b₁)(b₂ bᵐ a₂)` and `c = b₂ bⁿ⁻¹ b₁ = (b₂ bᵐ a₂)(a₁b₁)`.
-/
namespace OMA.P_arxiv_1911_07296

open OMA.S_arxiv_1911_07296

universe u

theorem key {W : Type u} [Monoid W] (p q : W) (k : ℕ) : p * (q * p) ^ k * q = (p * q) ^ (k + 1) := by
  have h : SemiconjBy p (q * p) (p * q) := by
    unfold SemiconjBy
    simp only [mul_assoc]
  rw [(h.pow_right k).eq, pow_succ, mul_assoc]

theorem pow_of_ne {S : Type u} [Semigroup S] (n : ℕ)
    (hS : ∀ x y : S, x * y = y * x ∨ ((x * y : S) : WithOne S) = ((x * y : S) : WithOne S) ^ n)
    (p q : WithOne S) (hpq : p * q ≠ q * p) : p * q = (p * q) ^ n := by
  have cases (r : WithOne S) : r = 1 ∨ ∃ x : S, r = x := by
    induction r using WithOne.cases_on <;> simp
  obtain rfl | ⟨x, rfl⟩ := cases p
  · simp at hpq
  obtain rfl | ⟨y, rfl⟩ := cases q
  · simp at hpq
  rcases hS x y with h | h
  · exact absurd (by rw [← WithOne.coe_mul, ← WithOne.coe_mul, h]) hpq
  · rw [← WithOne.coe_mul]
    exact h

theorem final :
    ∀ (S : Type u) [Semigroup S] (n : ℕ), 1 < n →
      (∀ x y : S, x * y = y * x ∨ ((x * y : S) : WithOne S) = ((x * y : S) : WithOne S) ^ n) →
      ∀ a b c : S, PConj a b → PConj b c → PConj a c := by
  intro S _ n hn hS a b c hab hbc
  obtain ⟨a1, a2, ha, hb⟩ := hab
  obtain ⟨b1, b2, hb', hc⟩ := hbc
  by_cases h1 : a1 * a2 = a2 * a1
  · exact ⟨b1, b2, by rw [ha, h1, ← hb, hb'], hc⟩
  by_cases h2 : b1 * b2 = b2 * b1
  · exact ⟨a1, a2, ha, by rw [hc, ← h2, ← hb', hb]⟩
  have pa := pow_of_ne n hS a1 a2 h1
  have pc := pow_of_ne n hS b2 b1 (fun h => h2 h.symm)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hab21 : a2 * a1 = b1 * b2 := hb.symm.trans hb'
  refine ⟨a1 * b1, b2 * (b1 * b2) ^ m * a2, ?_, ?_⟩
  · calc (a : WithOne S) = a1 * a2 := ha
      _ = (a1 * a2) ^ (m + 1 + 1) := pa
      _ = a1 * (a2 * a1) ^ (m + 1) * a2 := (key a1 a2 (m + 1)).symm
      _ = a1 * b1 * (b2 * (b1 * b2) ^ m * a2) := by
        rw [hab21, pow_succ']
        simp only [mul_assoc]
  · calc (c : WithOne S) = b2 * b1 := hc
      _ = (b2 * b1) ^ (m + 1 + 1) := pc
      _ = b2 * (b1 * b2) ^ (m + 1) * b1 := (key b2 b1 (m + 1)).symm
      _ = b2 * (b1 * b2) ^ m * a2 * (a1 * b1) := by
        rw [← hab21, pow_succ]
        simp only [mul_assoc]

end OMA.P_arxiv_1911_07296

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_07296.main := OMA.P_arxiv_1911_07296.final
