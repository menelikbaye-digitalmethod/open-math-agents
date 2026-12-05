import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1

/-! An ordered triple of elements of A is primitive when no prime up to N
divides both differences from its first entry. The all-dilates hypothesis of
#72227 restricts prime and twice-prime fibers. The first obligation asks for
a positive fraction of primitive triples using these fiber restrictions;
the second asks for an upper bound on their number in the four-term-free case.
The small-set estimate below uses the ternary lift proved in #72227. -/

-- Credit: @pmaster
-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R1.H1.R1.H2.R2 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R1.H1.R1.H2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1_H2_R2

open Finset Erdos142
open scoped Classical
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (maxCard_monotone)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1 (iterate_lift ternary_lift)

private theorem ternary_square (N : ℕ) (hN : 0 < N) : N ≤ 3 * (r 3 N)^2 := by
  have single : 1 ≤ r 3 1 := by
    have subset : ({1} : Finset ℕ) ⊆ Icc 1 1 := by simp
    have free : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
      apply free_of_noAP (by decide)
      rintro ⟨b, d, hd, points⟩
      have first := points 0 (by decide)
      have second := points 1 (by decide)
      simp at first second
      omega
    simpa using OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard subset free
  let j := Nat.log 3 N
  have hj : 3^j ≤ N := Nat.pow_log_le_self _ hN.ne'
  have ht : N < 3^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl : 2^j ≤ r 3 N := calc
    2^j = 2^j*1 := by simp
    _ ≤ 2^j*r 3 1 := Nat.mul_le_mul_left _ single
    _ ≤ r 3 (3^j*1) := iterate_lift ternary_lift _ _
    _ ≤ r 3 N := maxCard_monotone 3 (by simpa using hj)
  have hm : (3:ℕ)^j ≤ (2^j)^2 := calc
    _ ≤ 4^j := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul, Nat.mul_comm j 2, pow_mul]; norm_num
  calc
    N ≤ 3^j*3 := by rw [← pow_succ]; exact ht.le
    _ ≤ (2^j)^2*3 := by gcongr
    _ ≤ 3*(r 3 N)^2 := by rw [mul_comm]; gcongr

/-- Affine nonconcentration forces a positive fraction of triples to be primitive. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N → 32768*N < A.card^2 →
    (∀ k M a s : ℕ, 0 < M → M < N → 3^k*M ≤ N → 0 < s →
      N*(2^k)^2*((Icc 1 M).filter (fun x => a+s*(x-1)∈A)).card^3 < M*A.card^3) →
    A.card^3 ≤ 256*((A ×ˢ (A ×ˢ A)).filter (fun t : ℕ × ℕ × ℕ => ∀ p ∈ range (N+1), p.Prime →
      ¬(t.2.1%p=t.1%p ∧ t.2.2%p=t.1%p))).card

/-- Bound the primitive triples of the dense four-term-free sets in this branch. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 → 32768*N < A.card^2 →
    (∀ k M a s : ℕ, 0 < M → M < N → 3^k*M ≤ N → 0 < s →
      N*(2^k)^2*((Icc 1 M).filter (fun x => a+s*(x-1)∈A)).card^3 < M*A.card^3) →
    ((A ×ˢ (A ×ˢ A)).filter (fun t : ℕ × ℕ × ℕ => ∀ p ∈ range (N+1), p.Prime →
      ¬(t.2.1%p=t.1%p ∧ t.2.2%p=t.1%p))).card ≤ C*N*(r 3 N)^2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1.H2 := by
  rintro h1 ⟨C,h2⟩
  let K := max 98304 (256*C)
  refine ⟨K, ?_⟩
  intro N A hN ha hf hu
  by_cases hd : 32768*N < A.card^2
  · calc
      A.card^3 ≤ _ := h1 N A hN ha hd hu
      _ ≤ 256*(C*N*(r 3 N)^2) := Nat.mul_le_mul_left 256 (h2 N A hN ha hf hd hu)
      _ = (256*C)*N*(r 3 N)^2 := by ring
      _ ≤ K*N*(r 3 N)^2 := by gcongr; exact le_max_right _ _
  · have hs : A.card^2 ≤ 32768*N := by omega
    have hn : A.card ≤ N := by simpa using card_le_card ha
    have hr := ternary_square N hN
    calc
      A.card^3 = A.card^2*A.card := by ring
      _ ≤ (32768*N)*N := Nat.mul_le_mul hs hn
      _ ≤ 32768*N*(3*(r 3 N)^2) := Nat.mul_le_mul_left _ hr
      _ = 98304*N*(r 3 N)^2 := by ring
      _ ≤ K*N*(r 3 N)^2 := by gcongr; exact le_max_left _ _

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1_H2_R2
