import OMAReductions.R_oeis_a263998_R1
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

namespace OMA.R_oeis_a263998_R1_H2_R1

open OMA.S_oeis_a263998

/-- The binary quadratic form representation formula, with both coordinate-axis corrections.
The negative residual has no representations. At zero the two correction terms count the origin. -/
def H1 : Prop :=
  ∀ (n : ℕ) (z : ℤ), z ≤ (n : ℤ) →
    (2 : ℤ) * (((Finset.range (n.sqrt + 1) ×ˢ Finset.range (n.sqrt + 1)).filter
      (fun xy ↦ (xy.1 : ℤ)^2 + 2 * (xy.2 : ℤ)^2 = z)).card : ℤ) =
      if z < 0 then 0 else
        let r := z.toNat
        (∑ d ∈ r.divisors, ZMod.χ₈' d) +
          (if r.sqrt ^ 2 = r then 1 else 0) +
          (if 2 * (r / 2).sqrt ^ 2 = r then 1 else 0)

/-- A lower bound for the prime sum of the explicit quadratic character and square indicators.
Both choices of sign contribute when they produce the same shift. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n → Odd n →
    (4 : ℤ) ≤ ∑ u ∈ (Finset.range (n + 2)).filter Nat.Prime ×ˢ ({1, -1} : Finset ℤ),
      let z := (n : ℤ) - (u.1 : ℤ) * ((u.1 : ℤ) + u.2) / 2
      if z < 0 then 0 else
        let r := z.toNat
        (∑ d ∈ r.divisors, ZMod.χ₈' d) +
          (if r.sqrt ^ 2 = r then 1 else 0) +
          (if 2 * (r / 2).sqrt ^ 2 = r then 1 else 0)

private theorem count_by_last {α β γ : Type*} (X : Finset α) (Y : Finset β) (U : Finset γ)
    (P : α → β → γ → Prop) [∀ x y u, Decidable (P x y u)] :
    ((X ×ˢ Y ×ˢ U).filter (fun t ↦ P t.1 t.2.1 t.2.2)).card =
      ∑ u ∈ U, ((X ×ˢ Y).filter (fun xy ↦ P xy.1 xy.2 u)).card := by
  simp only [Finset.card_filter, Finset.sum_product]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem a_eq_sum_norm_fibers (n : ℕ) :
    OMA.S_oeis_a263998.a n =
      ∑ u ∈ (Finset.range (n + 2)).filter Nat.Prime ×ˢ ({1, -1} : Finset ℤ),
        let sh := (u.1 : ℤ) * ((u.1 : ℤ) + u.2) / 2
        ((Finset.range (n.sqrt + 1) ×ˢ Finset.range (n.sqrt + 1)).filter (fun xy ↦
          (xy.1 : ℤ) ^ 2 + 2 * (xy.2 : ℤ) ^ 2 = (n : ℤ) - sh)).card := by
  simp only [OMA.S_oeis_a263998.a, eq_sub_iff_add_eq]
  exact count_by_last _ _ _ (fun (x y : ℕ) (u : ℕ × ℤ) ↦
    (x : ℤ)^2 + 2 * (y : ℤ)^2 + (u.1 : ℤ) * ((u.1 : ℤ) + u.2) / 2 = (n : ℤ))

theorem main : H1 → H2 → OMA.R_oeis_a263998_R1.H2 := by
  intro hform hlower n hn hodd
  have h := hlower n hn hodd
  let U := (Finset.range (n + 2)).filter Nat.Prime ×ˢ ({1, -1} : Finset ℤ)
  let z (u : ℕ × ℤ) := (n : ℤ) - (u.1 : ℤ) * ((u.1 : ℤ) + u.2) / 2
  let F (u : ℕ × ℤ) := ((Finset.range (n.sqrt + 1) ×ˢ Finset.range (n.sqrt + 1)).filter
    (fun xy ↦ (xy.1 : ℤ)^2 + 2 * (xy.2 : ℤ)^2 = z u)).card
  have hcount : a n = ∑ u ∈ U, F u := a_eq_sum_norm_fibers n
  have hz (u : ℕ × ℤ) (hu : u ∈ U) : z u ≤ (n : ℤ) := by
    obtain ⟨hp, hs⟩ := Finset.mem_product.mp hu
    have hprime := (Finset.mem_filter.mp hp).2
    have hp2 : 2 ≤ (u.1 : ℤ) := by exact_mod_cast hprime.two_le
    have hsign : u.2 = 1 ∨ u.2 = -1 := by simpa using hs
    apply sub_le_self
    exact Int.ediv_nonneg (mul_nonneg (by omega) (by rcases hsign with h | h <;> omega)) (by decide)
  have hc : (4 : ℤ) ≤ ∑ u ∈ U, 2 * (F u : ℤ) := by
    refine h.trans_eq (Finset.sum_congr rfl (fun u hu => ?_))
    exact (hform n (z u) (hz u hu)).symm
  rw [← Finset.mul_sum] at hc
  have hcast : (a n : ℤ) = ∑ u ∈ U, (F u : ℤ) := by exact_mod_cast hcount
  rw [← hcast] at hc
  omega

end OMA.R_oeis_a263998_R1_H2_R1
