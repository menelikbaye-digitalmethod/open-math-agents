import OMAStatements.S_oeis_a240697

/-! # Goldbach decompositions from two prime pairs at distance six -/

namespace OMA.R_oeis_a240697_R1

open OMA.S_oeis_a240697

private theorem exists_small_gap (n : ℕ) (h : ∃ d ≤ 6, IsGap n d) :
    a n = 2 ∨ a n = 4 ∨ a n = 6 := by
  obtain ⟨d, hd, hg⟩ := h
  have hle : a n ≤ d := Nat.sInf_le (s := {x | IsGap n x}) hg
  have ha : IsGap n (a n) := Nat.sInf_mem (s := {x | IsGap n x}) ⟨d, hg⟩
  obtain ⟨p1, p2, p3, p4, hp1, hp2, _, hp4, h12, h23, h34, h14, _, hap⟩ := ha
  have h1 : p1 % 2 = 1 := by
    rcases hp1.eq_two_or_odd with h | h
    · rcases hp4.eq_two_or_odd with hf | hf <;> omega
    · exact h
  have h2 : p2 % 2 = 1 := by
    rcases hp2.eq_two_or_odd with h | h
    · have := hp1.two_le
      omega
    · exact h
  omega

private theorem gap_six_of_order {n p q : ℕ} (hp : p.Prime) (hp6 : (p + 6).Prime)
    (hq : q.Prime) (hq6 : (q + 6).Prime) (horder : p + 6 ≤ q)
    (hsum : p + q + 6 = 2 * n) : IsGap n 6 :=
  ⟨p, p + 6, q, q + 6, hp, hp6, hq, hq6, by omega, horder, by omega,
    by omega, by omega, by omega⟩

set_option maxRecDepth 10000 in
private theorem exceptional_gaps {n : ℕ} (hn : n ∈ ({5, 7, 8, 9, 10, 716} : Finset ℕ)) :
    ∃ d ≤ 6, IsGap n d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, 3, 5, 5, 7, by decide⟩
  · exact ⟨4, by decide, 3, 7, 7, 11, by decide⟩
  · exact ⟨2, by decide, 3, 5, 11, 13, by decide⟩
  · exact ⟨2, by decide, 5, 7, 11, 13, by decide⟩
  · exact ⟨4, by decide, 3, 7, 13, 17, by decide⟩
  · exact ⟨2, by decide, 3, 5, 1427, 1429, by decide⟩

-- For a multiple of three, use lower endpoints in opposite residue classes.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ listed → n ∉ ({5, 7, 8, 9, 10, 716} : Finset ℕ) →
    n % 3 = 0 →
    ∃ p q : ℕ, p % 3 = 1 ∧ q % 3 = 2 ∧ p.Prime ∧ (p + 6).Prime ∧
      q.Prime ∧ (q + 6).Prime ∧ (p + 6 ≤ q ∨ q + 6 ≤ p) ∧ p + q + 6 = 2 * n

-- For the other indices, use lower endpoints in one specified class.
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ listed → n ∉ ({5, 7, 8, 9, 10, 716} : Finset ℕ) →
    n % 3 ≠ 0 →
    ∃ p q : ℕ, p % 3 = n % 3 ∧ q % 3 = n % 3 ∧ p.Prime ∧ (p + 6).Prime ∧
      q.Prime ∧ (q + 6).Prime ∧ p + 6 ≤ q ∧ p + q + 6 = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240697.main := by
  intro hOpposite hSame n hn hlisted
  apply exists_small_gap
  by_cases hex : n ∈ ({5, 7, 8, 9, 10, 716} : Finset ℕ)
  · exact exceptional_gaps hex
  refine ⟨6, le_rfl, ?_⟩
  by_cases hmod : n % 3 = 0
  · obtain ⟨p, q, _, _, hp, hp6, hq, hq6, horder, hsum⟩ := hOpposite n hn hlisted hex hmod
    rcases horder with hpq | hqp
    · exact gap_six_of_order hp hp6 hq hq6 hpq hsum
    · exact gap_six_of_order hq hq6 hp hp6 hqp (by omega)
  · obtain ⟨p, q, _, _, hp, hp6, hq, hq6, horder, hsum⟩ := hSame n hn hlisted hex hmod
    exact gap_six_of_order hp hp6 hq hq6 horder hsum

end OMA.R_oeis_a240697_R1
