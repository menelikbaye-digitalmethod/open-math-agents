import FormalConjectures.OEIS.«262781»

/-!
# Reduction OeisA262781.conjecture_2.R2

Reduce the singleton conjecture to a bounded count and a prime-shift covering problem.

Credit: @julianibarz
-/

namespace OMA.R_OeisA262781_conjecture_2_R2

open Finset
open OeisA262781 (a singletons)

private theorem totient_sq (z : ℕ) : (z ^ 2).totient = z * z.totient := by
  rcases eq_zero_or_pos z with rfl | hz
  · simp
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hz)
  simpa [pow_two, mul_assoc, mul_comm z z.totient] using Nat.totient_gcd_mul_totient_mul z z

private theorem le_totient_sq {z : ℕ} (hz : 0 < z) : z ≤ (z ^ 2).totient := by
  rw [totient_sq]
  calc
    z = z * 1 := (Nat.mul_one z).symm
    _ ≤ z * z.totient := Nat.mul_le_mul_left _ (Nat.totient_pos.mpr hz)

private theorem a_eq_card (n : ℕ) :
    a n = (((range (n + 1)) ×ˢ ((Ico 1 (n + 1)) ×ˢ (Ico 1 (n + 1)))).filter
      (fun t : ℕ × ℕ × ℕ =>
        t.2.1 ≤ t.2.2 ∧ (t.2.1.Prime ∨ t.2.2.Prime) ∧
        t.1 ^ 2 + (t.2.1 ^ 2).totient + (t.2.2 ^ 2).totient = n)).card := by
  classical
  rw [card_eq_sum_ones, sum_filter, sum_product, a]
  apply sum_congr rfl
  intro x hx
  rw [sum_product]
  apply sum_congr rfl
  intro y hy
  have hIco : Ico y (n + 1) = (Ico 1 (n + 1)).filter (fun z => y ≤ z) := by
    have hy₁ := (mem_Ico.mp hy).1
    ext z
    simp only [mem_Ico, mem_filter]
    omega
  rw [hIco, sum_filter]
  apply sum_congr rfl
  intro z hz
  by_cases h : y ≤ z <;> simp [h]

private theorem prime_shift_mem_roots {n : ℕ} (ha : a n = 1) :
    ∃ y z : ℕ, ∀ p : ℕ, p.Prime →
      (∃ x w : ℕ, 0 < w ∧ n = p * (p - 1) + (x ^ 2 + w * w.totient)) →
      p = y ∨ p = z := by
  classical
  let reps := ((range (n + 1)) ×ˢ ((Ico 1 (n + 1)) ×ˢ (Ico 1 (n + 1)))).filter
    (fun t : ℕ × ℕ × ℕ => t.2.1 ≤ t.2.2 ∧ (t.2.1.Prime ∨ t.2.2.Prime) ∧
      t.1 ^ 2 + (t.2.1 ^ 2).totient + (t.2.2 ^ 2).totient = n)
  have hcard : reps.card = 1 := (a_eq_card n).symm.trans ha
  obtain ⟨⟨_, y, z⟩, hsingle⟩ := card_eq_one.mp hcard
  refine ⟨y, z, ?_⟩
  intro p hp
  rintro ⟨x, w, hw, hn⟩
  have hp₀ := hp.pos
  have hweight : (p ^ 2).totient = p * (p - 1) := by
    simpa using Nat.totient_prime_pow_succ hp 1
  have hsum : x ^ 2 + (p ^ 2).totient + (w ^ 2).totient = n := by
    rw [hweight, totient_sq, hn]
    ac_rfl
  have hx : x ≤ n := by
    have hxx : x ≤ x ^ 2 := Nat.le_pow (by omega)
    omega
  have hp' : p ≤ n := by
    have := le_totient_sq hp.pos
    omega
  have hw' : w ≤ n := by
    have := le_totient_sq hw
    omega
  rcases le_total p w with hpw | hwp
  · have hmem : (x, p, w) ∈ reps := by
      simp only [reps, mem_filter, mem_product, mem_range, mem_Ico]
      exact ⟨⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩, hpw, Or.inl hp, hsum⟩
    rw [hsingle, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hmem
    exact Or.inl hmem.2.1
  · have hmem : (x, w, p) ∈ reps := by
      simp only [reps, mem_filter, mem_product, mem_range, mem_Ico]
      exact ⟨⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩, hwp, Or.inr hp,
        by simpa only [add_right_comm] using hsum⟩
    rw [hsingle, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hmem
    exact Or.inr hmem.2.2

/-- Classify the singleton counts through the last tested exception to the prime-shift condition. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 5948 → (OeisA262781.a n = 1 ↔ n ∈ OeisA262781.singletons)

/-- Every large integer has three distinct prime shifts into the set of a square plus
an integer times its totient. -/
def H2 : Prop :=
  ∀ n : ℕ, 5948 < n →
    ∃ p₁ p₂ p₃ : ℕ, p₁ < p₂ ∧ p₂ < p₃ ∧
      ∀ p ∈ ({p₁, p₂, p₃} : Finset ℕ),
        p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)

theorem main : H1 → H2 → type_of% @OeisA262781.conjecture_2 := by
  intro hfinite hshifts n
  by_cases hn : n ≤ 5948
  · exact hfinite n hn
  have hlarge : 5948 < n := Nat.lt_of_not_ge hn
  constructor
  · intro ha
    obtain ⟨y, z, hroots⟩ := prime_shift_mem_roots ha
    obtain ⟨p₁, p₂, p₃, h₁₂, h₂₃, hshift⟩ := hshifts n hlarge
    obtain ⟨hp₁, hrep₁⟩ := hshift p₁ (by simp)
    obtain ⟨hp₂, hrep₂⟩ := hshift p₂ (by simp)
    obtain ⟨hp₃, hrep₃⟩ := hshift p₃ (by simp)
    rcases hroots p₁ hp₁ hrep₁ with h | h <;>
      rcases hroots p₂ hp₂ hrep₂ with h' | h' <;>
      rcases hroots p₃ hp₃ hrep₃ with h'' | h'' <;> omega
  · intro hmem
    have hsmall : ∀ k ∈ singletons, k ≤ 5948 := by
      intro k hk
      fin_cases hk <;> norm_num
    exact (hn (hsmall n hmem)).elim

end OMA.R_OeisA262781_conjecture_2_R2
