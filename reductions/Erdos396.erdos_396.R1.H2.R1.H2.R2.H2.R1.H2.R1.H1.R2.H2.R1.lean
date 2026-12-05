import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
# Compressing recurrent progressions of cube-smooth integers

For fixed step d let S(d,X) count the 18-term progressions of cube-smooth
integers starting in [X,2X). H1 is bounded-step Varnavides recurrence for
this one-variable set. Its ordinary positive density follows from the
one-variable Dickman theorem, and the finite Szemerédi theorem then gives
H1 by counting disjoint blocks. H2 concerns the distribution of starts
modulo a fixed recurring step. It asks for a one-sided discrepancy bound
along a cofinal subsequence of the dense scales for that step.

The proof first selects one recurring step. A progression starting at a
multiple of its step divides through to give eighteen consecutive terms.
The cube-smooth bound before division implies the required square-smooth
bound afterwards. Different eligible starts give different window centres.
-/

-- Credit: @parton69, CurioSAI Lab, Codex (gpt-6.2-astra)

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2_H2_R1

open Finset
open scoped Classical

/-- Bounded-step Varnavides recurrence for the single set of cube-smooth integers. -/
def H1 : Prop :=
  let starts (d X : ℕ) := (Ico X (2 * X)).filter fun a =>
    ∀ j < 18, ∀ p ∈ (a + d * j).primeFactors, p ^ 3 ≤ a + d * j
  ∃ D c : ℕ, 0 < D ∧ 0 < c ∧ ∀ L : ℕ, ∃ X ≥ L,
    X < c * ∑ d ∈ Icc 1 D, (starts d X).card

/-- A fixed recurring step has the indicated one-sided residue discrepancy
along a cofinal subsequence of its dense scales. -/
def H2 : Prop :=
  let starts (d X : ℕ) := (Ico X (2 * X)).filter fun a =>
    ∀ j < 18, ∀ p ∈ (a + d * j).primeFactors, p ^ 3 ≤ a + d * j
  ∀ d c : ℕ, 0 < d → 0 < c →
    (∀ L : ℕ, ∃ X ≥ L, X < c * (starts d X).card) →
    ∀ L : ℕ, ∃ X ≥ L, X < c * (starts d X).card ∧
      2 * c * (starts d X).card ≤
        2 * c * d * ((starts d X).filter fun a => d ∣ a).card + X

lemma fixed_step (starts : ℕ → ℕ → Finset ℕ)
    (h : ∃ D c : ℕ, 0 < D ∧ 0 < c ∧ ∀ L : ℕ, ∃ X ≥ L,
      X < c * ∑ d ∈ Icc 1 D, (starts d X).card) :
    ∃ d c : ℕ, 0 < d ∧ 0 < c ∧ ∀ L : ℕ, ∃ X ≥ L, X < c * (starts d X).card := by
  obtain ⟨D, c, hD, hc, many⟩ := h
  let K := Icc 1 D
  have size : K.card = D := by simp [K]
  have one (X : ℕ) (hX : X < c * ∑ d ∈ K, (starts d X).card) :
      ∃ d ∈ K, X < (D * c) * (starts d X).card := by
    by_contra! bad
    have tot := sum_le_sum bad
    rw [← mul_sum] at tot
    simp only [sum_const, smul_eq_mul, size] at tot
    have big := Nat.mul_lt_mul_of_pos_left hX hD
    rw [← Nat.mul_assoc] at big
    omega
  by_contra! no
  have each (d : ℕ) : ∃ L : ℕ, ∀ X ≥ L, d ∉ K ∨ (D * c) * (starts d X).card ≤ X := by
    by_cases hd : d ∈ K
    · obtain ⟨L, hL⟩ := no d (D * c) (mem_Icc.mp hd).1 (Nat.mul_pos hD hc)
      exact ⟨L, fun X hX => Or.inr (hL X hX)⟩
    · exact ⟨0, fun _ _ => Or.inl hd⟩
  choose cut cap using each
  obtain ⟨X, large, pos⟩ := many (K.sup cut)
  obtain ⟨d, hd, hit⟩ := one X pos
  exact hit.not_ge ((cap d X ((le_sup (f := cut) hd).trans large)).resolve_left (not_not.mpr hd))

private theorem square_after_division {d x p : ℕ} (hp : p.Prime)
    (hsize : d ^ 2 ≤ x) (hprime : p ^ 3 ≤ d * x) : p ≤ 2 * (x / p) := by
  have hs : p ^ 2 ≤ x := by
    rcases le_total p d with small | large
    · exact (Nat.pow_le_pow_left small 2).trans hsize
    · have hh := hprime.trans (Nat.mul_le_mul_right x large)
      rw [show p ^ 3 = p * p ^ 2 by ring] at hh
      exact Nat.le_of_mul_le_mul_left hh hp.pos
  have lower := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [pow_two] using hs)
  omega

private theorem compression {d X : ℕ} (hd : 0 < d) (hX : d ^ 3 + 10 ≤ X) :
    (((Ico X (2 * X)).filter fun a =>
      ∀ j < 18, ∀ p ∈ (a + d * j).primeFactors, p ^ 3 ≤ a + d * j).filter
        fun a => d ∣ a).card ≤ ((range (3 * X)).filter fun m => 9 ≤ m ∧
      ∀ x ∈ Icc (m - 8) (m + 9), ∀ p ∈ x.primeFactors, 17 < p → p ≤ 2 * (x / p)).card := by
  apply card_le_card_of_injOn (fun a => a / d + 8)
  · intro a ha
    obtain ⟨ha, s, rfl⟩ := mem_filter.mp ha
    obtain ⟨interval, hsmooth⟩ := mem_filter.mp ha
    obtain ⟨lo, hi⟩ := mem_Ico.mp interval
    have squares : d ^ 2 ≤ s := by
      apply Nat.le_of_mul_le_mul_left (hc := hd)
      calc d * d ^ 2 = d ^ 3 := by ring
           _ ≤ d * s := by omega
    have ds : s ≤ d * s := Nat.le_mul_of_pos_left s hd
    have sp : 0 < s := lt_of_lt_of_le (pow_pos hd 2) squares
    simp only [Nat.mul_div_cancel_left _ hd, mem_filter, mem_range, SetLike.mem_coe]
    refine ⟨by omega, by omega, ?_⟩
    intro x hx p hpx _
    obtain ⟨lo', hi'⟩ := mem_Icc.mp hx
    have sx : s ≤ x := by omega
    have xrepr : d * s + d * (x - s) = d * x := by
      rw [← Nat.mul_add, Nat.add_sub_of_le sx]
    have xp : 0 < x := lt_of_lt_of_le sp sx
    have pd : p ∈ (d * x).primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hpx, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpx) d,
       (Nat.mul_pos hd xp).ne'⟩
    have h := hsmooth (x - s) (by omega) p (xrepr ▸ pd)
    rw [xrepr] at h
    exact square_after_division (Nat.prime_of_mem_primeFactors hpx) (squares.trans sx) h
  · intro a ha b hb eq
    obtain ⟨u, rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨v, rfl⟩ := (mem_filter.mp hb).2
    simp only [Nat.mul_div_cancel_left _ hd, Nat.add_right_cancel_iff] at eq
    rw [eq]

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H2 := by
  intro recurrence balance
  let starts (d X : ℕ) := (Ico X (2 * X)).filter fun a =>
    ∀ j < 18, ∀ p ∈ (a + d * j).primeFactors, p ^ 3 ≤ a + d * j
  obtain ⟨d, c, hd, hc, dense⟩ := fixed_step starts recurrence
  refine ⟨3 * (2 * c * d), fun L => ?_⟩
  obtain ⟨X, large, freq, disc⟩ := balance d c hd hc dense (L + d ^ 3 + 10)
  change X < c * (starts d X).card at freq
  change 2 * c * (starts d X).card ≤
    2 * c * d * ((starts d X).filter fun a => d ∣ a).card + X at disc
  have total : X < 2 * c * d * ((starts d X).filter fun a => d ∣ a).card := by
    rw [Nat.mul_assoc 2 c] at disc
    omega
  have size := compression hd (show d ^ 3 + 10 ≤ X by omega)
  have h := Nat.mul_lt_mul_of_pos_left
    (total.trans_le (Nat.mul_le_mul_left (2 * c * d) size)) (by decide : 0 < 3)
  rw [← Nat.mul_assoc] at h
  refine ⟨3 * X, by omega, h.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro m hm
  simpa only [mem_filter, mem_range] using hm

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2_H2_R1
