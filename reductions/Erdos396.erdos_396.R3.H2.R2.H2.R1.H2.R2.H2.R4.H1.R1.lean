import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R4
import Mathlib

/-!
# Prime-by-prime descent for smooth windows of every finite length

CurioSAI Lab, @parton69, Codex (gpt-6.2-astra).

Finite Szemerédi recurrence for the positive-density cube-smooth integers
gives bounded-step progressions of each fixed length. The other hypothesis
asks for positive upper density in multiples of some prime dividing a fixed
recurring step. It is a residue statistic of the starts of one progression.

We normalize the smoothness condition as d*q³ ≤ C*(a+dj), so division by
a prime dividing both start and step cancels exactly. Strong induction on
the positive step gives a unit-spaced progression for the same fixed C.
The fixed lower cutoff then gives the required square-root bounds.

The parent reduction of the carry problem is due to @yuka30240.
-/

-- Credit: @parton69

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R4_H1_R1

open Finset
open scoped Classical

/-- Bounded-step Varnavides recurrence for the single set of cube-smooth integers. -/
def H1 : Prop :=
  ∀ k : ℕ,
  let starts (d X : ℕ) := (Ico X (2 * X)).filter fun a =>
    ∀ j ≤ k, ∀ p ∈ (a + d * j).primeFactors, p ^ 3 ≤ a + d * j
  ∃ D c : ℕ, 0 < D ∧ 0 < c ∧ ∀ L : ℕ, ∃ X ≥ L,
    X < c * ∑ d ∈ Icc 1 D, (starts d X).card

/-- Positive-density starts with a common prime at a fixed recurrent nonunit step.
The rescaling constant is held fixed during a descent. -/
def H2 : Prop :=
  ∀ k : ℕ,
  let starts (C d X : ℕ) := (Ico (d * (C ^ 2 + 10)) X).filter fun a =>
    ∀ j ≤ k, ∀ q ∈ (a + d * j).primeFactors, d * q ^ 3 ≤ C * (a + d * j)
  ∀ C d : ℕ, 0 < C → 1 < d →
    (∃ c : ℕ, 0 < c ∧ ∀ L : ℕ, ∃ X ≥ L, X < c * (starts C d X).card) →
    ∃ p ∈ d.primeFactors, ∃ c : ℕ, 0 < c ∧ ∀ L : ℕ, ∃ X ≥ L,
      X < c * ((starts C d X).filter fun a => p ∣ a).card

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

private theorem square_small {C x p : ℕ} (hp : p.Prime)
    (hsize : C ^ 2 ≤ x) (hprime : p ^ 3 ≤ C * x) : p ^ 2 ≤ x := by
  rcases le_total p C with small | large
  · exact (Nat.pow_le_pow_left small 2).trans hsize
  · have hh := hprime.trans (Nat.mul_le_mul_right x large)
    rw [show p ^ 3 = p * p ^ 2 by ring] at hh
    exact Nat.le_of_mul_le_mul_left hh hp.pos

private theorem compress_prime (k C e p X : ℕ) (pe : 0 < p) :
    (((Ico (p * e * (C ^ 2 + 10)) X).filter fun a =>
      ∀ j ≤ k, ∀ q ∈ (a + p * e * j).primeFactors,
        p * e * q ^ 3 ≤ C * (a + p * e * j)).filter fun a => p ∣ a).card ≤
    ((Ico (e * (C ^ 2 + 10)) X).filter fun b =>
      ∀ j ≤ k, ∀ q ∈ (b + e * j).primeFactors,
        e * q ^ 3 ≤ C * (b + e * j)).card := by
  apply card_le_card_of_injOn fun a => a / p
  · intro a ha
    obtain ⟨ha, b, rfl⟩ := mem_filter.mp ha
    obtain ⟨interval, smooth⟩ := mem_filter.mp ha
    obtain ⟨low, high⟩ := mem_Ico.mp interval
    simp only [SetLike.mem_coe, Nat.mul_div_cancel_left _ pe, mem_filter, mem_Ico]
    have low' : e * (C ^ 2 + 10) ≤ b := Nat.le_of_mul_le_mul_left
      (by simpa only [Nat.mul_assoc] using low) pe
    refine ⟨⟨low', lt_of_le_of_lt (Nat.le_mul_of_pos_left _ pe) high⟩, ?_⟩
    intro j hj q hq
    have x0 := (Nat.mem_primeFactors.mp hq).2.2
    have qdiv := Nat.dvd_of_mem_primeFactors hq
    have repr : p * b + p * e * j = p * (b + e * j) := by ring
    have memb : q ∈ (p * b + p * e * j).primeFactors := by
      rw [repr]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_mul_of_dvd_right qdiv p, Nat.mul_ne_zero pe.ne' x0⟩
    have h := smooth j hj q memb
    rw [repr, Nat.mul_assoc, Nat.mul_left_comm C p] at h
    exact Nat.le_of_mul_le_mul_left h pe
  · intro a ha a' ha' h
    obtain ⟨b, rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨b', rfl⟩ := (mem_filter.mp ha').2
    simp only [Nat.mul_div_cancel_left _ pe] at h
    rw [h]

private theorem unit_to_window {k C X : ℕ} (hX : k ≤ X) :
    ((Ico (1 * (C ^ 2 + 10)) X).filter fun a =>
      ∀ j ≤ k, ∀ q ∈ (a + 1 * j).primeFactors,
        1 * q ^ 3 ≤ C * (a + 1 * j)).card ≤
    ((range (2 * X)).filter fun n => k < n ∧
      ∀ i ≤ k, ∀ q ∈ (n - i).primeFactors, q ^ 2 ≤ 2 * (n - i)).card := by
  apply card_le_card_of_injOn fun a => a + k
  · intro a ha
    obtain ⟨interval, smooth⟩ := mem_filter.mp ha
    obtain ⟨low, high⟩ := mem_Ico.mp interval
    simp only [one_mul] at low smooth
    simp only [SetLike.mem_coe, mem_filter, mem_range]
    refine ⟨by omega, by omega, ?_⟩
    intro i hi q hq
    have repr : a + (k - i) = a + k - i := by omega
    have h := smooth (k - i) (Nat.sub_le _ _) q (by rw [repr]; exact hq)
    rw [repr] at h
    have sq := square_small (Nat.prime_of_mem_primeFactors hq)
      (show C ^ 2 ≤ a + k - i by omega) h
    omega
  · intro a ha b hb eq
    exact Nat.add_right_cancel eq

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R4.H1 := by
  intro recurrence common k
  let starts (d X : ℕ) := (Ico X (2 * X)).filter fun a =>
    ∀ j ≤ k, ∀ q ∈ (a + d * j).primeFactors, q ^ 3 ≤ a + d * j
  let normalized (C d X : ℕ) := (Ico (d * (C ^ 2 + 10)) X).filter fun a =>
    ∀ j ≤ k, ∀ q ∈ (a + d * j).primeFactors, d * q ^ 3 ≤ C * (a + d * j)
  obtain ⟨C, c, hC, hc, initial⟩ := fixed_step starts (recurrence k)
  let recurrent (d : ℕ) := ∃ b : ℕ, 0 < b ∧ ∀ L : ℕ, ∃ X ≥ L, X < b * (normalized C d X).card
  have first : recurrent C := by
    refine ⟨2 * c, by omega, fun L => ?_⟩
    obtain ⟨X, large, hit⟩ := initial (L + C * (C ^ 2 + 10))
    have size : (starts C X).card ≤ (normalized C C (2 * X)).card := by
      apply card_le_card
      intro a ha
      obtain ⟨interval, hs⟩ := mem_filter.mp ha
      obtain ⟨lo, hi⟩ := mem_Ico.mp interval
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hi⟩, ?_⟩
      intro j hj q hq
      exact Nat.mul_le_mul_left C (hs j hj q hq)
    have double := Nat.mul_lt_mul_of_pos_left (hit.trans_le (Nat.mul_le_mul_left c size))
      (by decide : 0 < 2)
    exact ⟨2 * X, by omega, by simpa only [Nat.mul_assoc] using double⟩
  have descend (d : ℕ) : 0 < d → recurrent d → recurrent 1 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd recd
      by_cases unit : d = 1
      · simpa only [unit] using recd
      obtain ⟨p, hp, b, hb, rich⟩ := common k C d hC (by omega) recd
      obtain ⟨e, eq⟩ := Nat.dvd_of_mem_primeFactors hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have ep : 0 < e := by
        by_contra! hz
        simp [show e = 0 by omega] at eq
        omega
      have smaller : e < d := by
        rw [eq]
        have h2 := pp.two_le
        nlinarith
      apply ih e smaller ep
      refine ⟨b, hb, fun L => ?_⟩
      obtain ⟨X, hX, hit⟩ := rich L
      refine ⟨X, hX, hit.trans_le (Nat.mul_le_mul_left b ?_)⟩
      rw [eq]
      exact compress_prime k C e p X pp.pos
  obtain ⟨b, hb, rich⟩ := descend C hC first
  refine ⟨2 * b, by omega, fun L => ?_⟩
  obtain ⟨X, large, hit⟩ := rich (L + k)
  have size := unit_to_window (k := k) (C := C) (X := X) (by omega)
  have double := Nat.mul_lt_mul_of_pos_left (hit.trans_le (Nat.mul_le_mul_left b size))
    (by decide : 0 < 2)
  refine ⟨2 * X, by omega, ?_⟩
  simpa only [Nat.mul_assoc] using double.le

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R4_H1_R1
