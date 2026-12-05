import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R2.H1.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R2.H1
-- Credit: @drdedge

/-!
# Bertrand cyclic-group embedding reduction for 4-AP density increment

Reduces the single-step polylogarithmic sub-progression density increment on `[0, N)`
for `4`-AP-free sets (`OMA.R_...R2.H2.R2.H1`) to the corresponding increment statement
equipped with a Bertrand prime `p in (2N, 4N]` and a `4`-AP-free embedded image in
`ZMod p` (`H2`), paired with a proved Freiman embedding and `k`-AP-freeness preservation
theorem (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R3

open Finset Real

/-- Bertrand prime cyclic embedding and wrap-around-free `k`-AP preservation for `A subseteq [0, N)`. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (A : Finset ℕ), 2 ≤ k → 1 ≤ N → A ⊆ Finset.range N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : Fin k,
        a + (i.val : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p))

/-- Single-step polylogarithmic sub-progression density increment given a Bertrand prime
`p in (2N, 4N]` and a `4`-AP-free image of `A` in `ZMod p`. -/
def H2 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p], p.Prime → 2 * N < p → p ≤ 4 * N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : Fin 4,
          a + (i.val : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p))) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

lemma ap_step_fwd {k N p e : ℕ} (hk : 2 ≤ k) (hp : 2 * N < p) {A : Finset ℕ}
    (hA : A ⊆ Finset.range N) (heN : e < N) {a : ZMod p}
    (hmem : ∀ i : Fin k, a + (i.val : ZMod p) * (e : ZMod p) ∈ A.image (fun x : ℕ => (x : ZMod p))) :
    ∃ x₀ : ℕ, ∀ i < k, x₀ + i * e ∈ A := by
  have : NeZero p := ⟨by omega⟩
  have h0 := Finset.mem_image.mp (hmem ⟨0, by omega⟩)
  rcases h0 with ⟨x₀, hx₀A, hx₀eq⟩
  simp only [Nat.cast_zero, zero_mul, add_zero] at hx₀eq
  refine ⟨x₀, fun i hi => ?_⟩
  induction i with
  | zero => simpa using hx₀A
  | succ i ih =>
    have hprev := ih (by omega)
    have hsucc := Finset.mem_image.mp (hmem ⟨i + 1, hi⟩)
    rcases hsucc with ⟨y, hyA, hyeq⟩
    have hprevN : x₀ + i * e < N := Finset.mem_range.mp (hA hprev)
    have hyN : y < N := Finset.mem_range.mp (hA hyA)
    have hcast : (y : ZMod p) = ((x₀ + (i + 1) * e : ℕ) : ZMod p) := by
      calc (y : ZMod p)
          = a + (((⟨i + 1, hi⟩ : Fin k).val : ℕ) : ZMod p) * (e : ZMod p) := hyeq
        _ = (x₀ : ZMod p) + ((i + 1 : ℕ) : ZMod p) * (e : ZMod p) := by
            dsimp only; rw [← hx₀eq]
        _ = ((x₀ + (i + 1) * e : ℕ) : ZMod p) := by push_cast; ring
    have hsum_lt : x₀ + (i + 1) * e < p := by
      have : x₀ + (i + 1) * e = (x₀ + i * e) + e := by ring
      omega
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hsum_lt] at hval
    rwa [← hval]

theorem prove_H1 : H1 := by
  intro k N A hk hN hA hfree
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : (A.image (fun x : ℕ => (x : ZMod p))).card = A.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hxN : x < N := Finset.mem_range.mp (hA hx)
    have hyN : y < N := Finset.mem_range.mp (hA hy)
    have hv := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  refine ⟨p, hp, hlt, by omega, hcard, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  rcases Finset.mem_image.mp (hmem ⟨0, by omega⟩) with ⟨x₀, hx₀A, hx₀eq⟩
  rcases Finset.mem_image.mp (hmem ⟨1, by omega⟩) with ⟨x₁, hx₁A, hx₁eq⟩
  simp only [Nat.cast_zero, zero_mul, add_zero] at hx₀eq
  simp only [Nat.cast_one, one_mul] at hx₁eq
  have hx₀N : x₀ < N := Finset.mem_range.mp (hA hx₀A)
  have hx₁N : x₁ < N := Finset.mem_range.mp (hA hx₁A)
  have hne : x₀ ≠ x₁ := by
    intro h
    apply hd
    have heq : a + d = a := by rw [← hx₁eq, ← hx₀eq, h]
    exact add_eq_left.mp heq
  rcases lt_or_gt_of_ne hne with hlt01 | hlt10
  · let e := x₁ - x₀
    have hed : (e : ZMod p) = d := by
      have : (e : ZMod p) = (x₁ : ZMod p) - (x₀ : ZMod p) := by
        dsimp [e]; rw [Nat.cast_sub hlt01.le]
      rw [this, hx₁eq, hx₀eq]
      ring
    have hmem' : ∀ i : Fin k, a + (i.val : ZMod p) * (e : ZMod p) ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
      intro i
      rw [hed]
      exact hmem i
    obtain ⟨b, hb⟩ := ap_step_fwd hk hlt hA (by omega : e < N) hmem'
    exact hfree ⟨b, e, by omega, fun i => hb i.val i.isLt⟩
  · let e := x₀ - x₁
    have hed : (e : ZMod p) = -d := by
      have : (e : ZMod p) = (x₀ : ZMod p) - (x₁ : ZMod p) := by
        dsimp [e]; rw [Nat.cast_sub hlt10.le]
      rw [this, hx₀eq, hx₁eq]
      ring
    let a' : ZMod p := a + ((k - 1 : ℕ) : ZMod p) * d
    have hmem' : ∀ i : Fin k, a' + (i.val : ZMod p) * (e : ZMod p) ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
      intro i
      let j : Fin k := ⟨k - 1 - i.val, by omega⟩
      have hj : (j.val : ZMod p) + (i.val : ZMod p) = ((k - 1 : ℕ) : ZMod p) := by
        have hnat : j.val + i.val = k - 1 := by dsimp [j]; omega
        rw [← Nat.cast_add, hnat]
      have heq : a' + (i.val : ZMod p) * (e : ZMod p) = a + (j.val : ZMod p) * d := by
        dsimp [a']
        rw [hed, ← hj]
        ring
      rw [heq]
      exact hmem j
    obtain ⟨b, hb⟩ := ap_step_fwd hk hlt hA (by omega : e < N) hmem'
    exact hfree ⟨b, e, by omega, fun i => hb i.val i.isLt⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2.H1 := by
  intro h1 h2
  obtain ⟨C, c, B, q, hC, hc, hc1, hB, hstep⟩ := h2
  refine ⟨C, c, B, q, hC, hc, hc1, hB, ?_⟩
  intro N A hA hApos hlog hfree
  have hNpos : 1 ≤ N := by
    rcases Finset.card_pos.mp hApos with ⟨x, hx⟩
    have hxN := Finset.mem_range.mp (hA hx)
    omega
  obtain ⟨p, hp, h2Np, hp4N, _, hpfree⟩ := h1 4 N A (by omega) hNpos hA hfree
  have : NeZero p := ⟨hp.ne_zero⟩
  exact hstep N p hp h2Np hp4N A hA hApos hlog hpfree

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R3
