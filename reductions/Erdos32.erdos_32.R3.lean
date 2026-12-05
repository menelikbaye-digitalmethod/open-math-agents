import FormalConjectures.ErdosProblems.«32»

/-! A sparse additive cover of the even integers suffices. Adding each
shift's successor covers the next odd integer, and at most doubles the
counting function. The remaining construction can work on one parity. -/
namespace OMA.R_Erdos32_erdos_32_R3

open Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) → ∀ N : ℕ,
    ((Finset.Icc 1 N).filter (· ∈ A ∪ Nat.succ '' A)).card ≤
      2 * ((Finset.Icc 1 N).filter (· ∈ A)).card

def H2 : Prop :=
  ∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧
    (∀ᶠ n : ℕ in atTop, Even n → ∃ p, p.Prime ∧ ∃ a ∈ A, n = p + a) ∧
    (fun N : ℕ => (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) =o[atTop]
      (fun N : ℕ => (Real.log N) ^ 2)

theorem main : H1 → H2 → type_of% @Erdos32.erdos_32 := by
  classical
  rintro hcount ⟨A, hpos, hcover, hsparse⟩
  refine ⟨A ∪ Nat.succ '' A, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := eventually_atTop.mp hcover
    refine eventually_atTop.mpr ⟨K + 1, fun n hn => ?_⟩
    by_cases he : Even n
    · obtain ⟨p, hp, a, ha, h⟩ := hK n (by omega) he
      exact ⟨p, hp, a, Or.inl ha, h⟩
    · have hprev : Even (n - 1) := by
        rw [Nat.even_iff] at he ⊢
        omega
      obtain ⟨p, hp, a, ha, h⟩ := hK (n - 1) (by omega) hprev
      exact ⟨p, hp, a + 1, Or.inr ⟨a, ha, rfl⟩, by omega⟩
  · apply IsLittleO.of_bound
    intro c hc
    filter_upwards [hsparse.bound (show 0 < c / 2 by positivity)] with N hN
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hN ⊢
    have h := hcount A hpos N
    have hr : ((((Finset.Icc 1 N).filter (· ∈ A ∪ Nat.succ '' A)).card : ℕ) : ℝ) ≤
        2 * (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) := by exact_mod_cast h
    have bound := hr.trans (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 2))
    rw [show 2 * (c / 2 * (Real.log N) ^ 2) = c * (Real.log N) ^ 2 by ring] at bound
    convert bound using 1 <;> first
      | rfl
      | (apply congrArg (fun S : Finset ℕ => (S.card : ℝ)); ext x; simp only [Finset.mem_filter])

end OMA.R_Erdos32_erdos_32_R3

