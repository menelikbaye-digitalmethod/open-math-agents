import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3
import Mathlib

-- Credit: @Denyven

/-!
# A fixed high-prime test for two adjacent windows of nine
For the two endpoints in #49763, a single divisibility check at each large
prime suffices outside an explicitly bounded exceptional set. This differs
from merely rewriting the valuation demand by Kummer's formula: it removes
the power demand and ignores every prime below a chosen growing cutoff.
For H1, at either endpoint a failure after the test is a missing prime
below the cutoff or a deficient prime already dividing the central binomial.
The former has exponentially small measure in the cutoff depth and the
latter has zero upper density. Accounting for both endpoints gives 4h+58.
H2 asks for positive frequency at the one explicit cutoff 4*ceil(log2(2C))+58
for a claimed density 1/C. It is the open input. The unconditional estimate for H1 was
checked separately under the pinned Lean toolchain.
KaleidoKurt's #68912 gives a related result for shifted single-site tests.
The ordinary missing-prime estimate uses @sobrien032 #53419, @physbuzz
#41708 and Ford and Konyagin, arXiv:1909.03903.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R2

open Finset
open scoped Classical

private theorem density_after_loss (F : ℕ→Prop) (W : ℕ→ℕ→Prop) (C H : ℕ)
    (price : 2*C≤H)
    (loss : ∃ J : ℕ, ∀ N≥J, H*((range N).filter (fun m => W N m ∧ ¬F m)).card≤N)
    (supply : ∀ L : ℕ, ∃ N≥L, N<C*((range N).filter (W N)).card) :
    ∀ L : ℕ, ∃ N≥L, N<(2*C)*((range N).filter F).card := by
  obtain ⟨J,bound⟩ := loss
  intro L
  obtain ⟨N,late,many⟩ := supply (max J L)
  let G := (range N).filter (W N)
  let S := (range N).filter F
  let E := (range N).filter (fun m => W N m ∧ ¬F m)
  have cover : G⊆S∪E := by
    intro m hm
    obtain ⟨inside,yes⟩ := mem_filter.mp hm
    by_cases ok : F m
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,ok⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inside,yes,ok⟩)
  have count := (card_le_card cover).trans (Finset.card_union_le _ _)
  have sum := many.trans_le (Nat.mul_le_mul_left C count)
  rw [Nat.mul_add] at sum
  have scarce : H*E.card≤N := bound N (by omega)
  have twice := (Nat.mul_le_mul_right E.card price).trans scarce
  rw [Nat.mul_assoc] at twice
  refine ⟨N,by omega,?_⟩
  change N<(2*C)*S.card
  rw [Nat.mul_assoc]
  omega

private theorem adapt_count {P : ℕ→Prop} {a b : DecidablePred P} {N D : ℕ}
    (h : N<D*(@Finset.filter ℕ P a (range N)).card) : N<D*(@Finset.filter ℕ P b (range N)).card := by
  have e : a=b := Subsingleton.elim _ _
  cases e
  exact h

private theorem adapt_loss {P : ℕ→Prop} {a b : DecidablePred P} {N D : ℕ}
    (h : D*(@Finset.filter ℕ P a (range N)).card≤N) : D*(@Finset.filter ℕ P b (range N)).card≤N := by
  have e : a=b := Subsingleton.elim _ _
  cases e
  exact h

/-- The loss paid to restore the omitted small primes and missing multiplicities. -/
def H1 : Prop :=
  let Test : ℕ→ℕ→ℕ→Prop := fun N d n =>
    ∀ p : ℕ, p.Prime → 17<p → N<p^d → p∣n.descFactorial 9 → p∣n.centralBinom
  let W : ℕ→ℕ→ℕ→Prop := fun N d m => 9 ≤ m ∧ Test N d m ∧ Test N d (m+9)
  let F : ℕ→Prop := fun m => 9 ≤ m ∧ ∀ p : ℕ, p.Prime → 17<p →
    (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
    ((m+9).descFactorial 9).factorization p ≤ (m+9).centralBinom.factorization p
  ∀ h d : ℕ, 4*h+58≤d → ∃ J : ℕ, ∀ N≥J,
    2^h*((range N).filter (fun m => W N d m ∧ ¬F m)).card≤N

/-- One large-prime test at the explicit exponent determined by the claimed density. -/
def H2 : Prop :=
  let Test : ℕ→ℕ→ℕ→Prop := fun N d n =>
    ∀ p : ℕ, p.Prime → 17<p → N<p^d → p∣n.descFactorial 9 → p∣n.centralBinom
  let W : ℕ→ℕ→ℕ→Prop := fun N d m => 9 ≤ m ∧ Test N d m ∧ Test N d (m+9)
  ∃ C : ℕ, ∀ L : ℕ, ∃ N≥L,
    N<C*((range N).filter (W N (4*Nat.clog 2 (2*C)+58))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3.H3 := by
  intro low high _ _
  let Test : ℕ→ℕ→ℕ→Prop := fun N d n =>
    ∀ p : ℕ, p.Prime → 17<p → N<p^d → p∣n.descFactorial 9 → p∣n.centralBinom
  let W : ℕ→ℕ→ℕ→Prop := fun N d m => 9 ≤ m ∧ Test N d m ∧ Test N d (m+9)
  let F : ℕ→Prop := fun m => 9 ≤ m ∧ ∀ p : ℕ, p.Prime → 17<p →
    (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
    ((m+9).descFactorial 9).factorization p ≤ (m+9).centralBinom.factorization p
  obtain ⟨C,frequent⟩ := high
  let h := Nat.clog 2 (2*C)
  let d := 4*h+58
  have price : 2*C≤2^h := Nat.le_pow_clog (by decide : 1<2) _
  have all := density_after_loss F (fun N m => W N d m) C (2^h) price
    (by obtain ⟨J,small⟩ := low h d (le_refl _)
        exact ⟨J,fun N late => adapt_loss (small N late)⟩)
    (by intro L
        obtain ⟨N,large,many⟩ := frequent L
        exact ⟨N,large,adapt_count many⟩)
  refine ⟨2*C,?_⟩
  intro L
  obtain ⟨N,large,success⟩ := all L
  exact ⟨N,large,adapt_count success⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R2
