import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1 of step Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2

/-!
Reduce the prescribed-Sylow codebook bound R3.H1.R2.H2 directly to:
* H1, H2: the two minimal CFSG inputs (2-generation and at most two nonabelian simple
  groups per order, identical to R3.H1.R1.H3.R2.H1 and H2).
* H3: Pyber's prescribed-Sylow assembly conditional on polynomial control of simple groups
  (identical to R3.H1.R1.H3.R2.H3, proved in PR 41562).
* H4: the elementary prime-power presentation bound g(p^a)^6 * p^a <= p^(a^3)
  (identical to the merged step R3.H1.R1.H2.R1.H1 by @gertjanvdgoot).

Together with R3.H1.R2.H1.R1, this bypasses Feit-Thompson and the 3-group bound on R3,
leaving only H1 and H2 open. Adapts the simple-group census helper from R3.H1.R1.H3.R2
(by @michelzerasafadaum-gif).
-/

open CategoryTheory Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1

/-- A finite nonabelian simple group has a generating pair. -/
def H1 : Prop := ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
  ∃ u v : S, Subgroup.closure ({u,v} : Set S) = ⊤

/-- At most two nonisomorphic finite nonabelian simple groups have the same order. -/
def H2 : Prop := ∀ s : ℕ, Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = s} // IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

/-- Polynomial control of simple groups and their automorphisms bounds the cost of
assembling independently prescribed Sylow types into a group of mixed order. -/
def H3 : Prop :=
  let simples := fun s : ℕ => {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = s} // IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  (∀ s : ℕ, Nat.card (simples s) ≤ s^2) →
  (∀ (s : ℕ) (z : simples s), Nat.card (MulAut z.val.property.choose) ≤ s^2) →
  ∃ C : ℕ, ∀ a q m : ℕ, Odd q → 2^a*q < 2^m →
    g (2^a*q) ≤ (g (2^a)*(∏ p ∈ q.primeFactors, g (p^q.factorization p)))*2^(C*(m+1)^2)

/-- Elementary Higman-Sims prime-power bound (same statement as R3.H1.R1.H2.R1.H1). -/
def H4 : Prop := ∀ p a : ℕ, p.Prime → g (p ^ a) ^ 6 * p ^ a ≤ p ^ (a ^ 3)

theorem aut_card_of_generating_pair {S : Type*} [Group S] [Finite S] {u v : S}
    (hgen : Subgroup.closure ({u, v} : Set S) = ⊤) : Nat.card (MulAut S) ≤ Nat.card S ^ 2 := by
  let code (a : MulAut S) := (a u, a v)
  have inj : Function.Injective code := by
    intro a b he
    have eq : a.toMonoidHom = b.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro x hx
      rcases hx with rfl | hx
      · exact congrArg Prod.fst he
      · obtain rfl : x = v := hx
        exact congrArg Prod.snd he
    ext x
    exact DFunLike.congr_fun eq x
  simpa only [Nat.card_prod, pow_two] using Nat.card_le_card_of_injective code inj

theorem prime_pow_le_codebook (h4 : H4) {p k : ℕ} (hp : p.Prime) :
    g (p ^ k) ≤ p ^ (k.choose 2 + k.choose 3) := by
  have h6 : g (p ^ k) ^ 6 * p ^ k ≤ (p ^ (k.choose 2 + k.choose 3)) ^ 6 * p ^ k := by
    calc g (p ^ k) ^ 6 * p ^ k ≤ p ^ (k ^ 3) := h4 p k hp
      _ = p ^ (6 * (k.choose 2 + k.choose 3) + k) := by
            rw [OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2.choose_arith]
      _ = p ^ (6 * (k.choose 2 + k.choose 3)) * p ^ k := pow_add _ _ _
      _ = (p ^ (k.choose 2 + k.choose 3)) ^ 6 * p ^ k := by rw [Nat.mul_comm 6, pow_mul]
  exact (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right h6 (Nat.pow_pos hp.pos))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2.H2 := by
  classical
  intro pair types assembly primeBound
  let simples := fun s : ℕ =>
    {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  have census (s : ℕ) : Nat.card (simples s) ≤ s ^ 2 := by
    by_cases small : s < 2
    · have : IsEmpty (simples s) := by
        constructor
        intro z
        have := z.property.1
        have h : 1 < Nat.card z.val.property.choose := Finite.one_lt_card
        rw [z.val.property.choose_spec.1] at h
        omega
      simp
    · have : 2 ≤ s := by omega
      exact (types s).trans (by nlinarith)
  have aut (s : ℕ) (z : simples s) : Nat.card (MulAut z.val.property.choose) ≤ s ^ 2 := by
    have := z.property.1
    obtain ⟨u, v, huv⟩ := pair z.val.property.choose z.property.2
    have cardEq : Nat.card (z.val.property.choose : FiniteGrp.{0}) = s := z.val.property.choose_spec.1
    exact (aut_card_of_generating_pair huv).trans_eq (congrArg (fun x : ℕ => x ^ 2) cardEq)
  obtain ⟨C, upper⟩ := assembly census aut
  refine ⟨C, fun a q m hodd hlt => ?_⟩
  have hprod :
      ∏ p ∈ q.primeFactors, g (p ^ q.factorization p) ≤
        ∏ p ∈ q.primeFactors, p ^ ((q.factorization p).choose 2 + (q.factorization p).choose 3) :=
    Finset.prod_le_prod' fun p hp =>
      prime_pow_le_codebook primeBound (Nat.prime_of_mem_primeFactors hp)
  calc g (2 ^ a * q)
      ≤ (g (2 ^ a) * ∏ p ∈ q.primeFactors, g (p ^ q.factorization p)) * 2 ^ (C * (m + 1) ^ 2) :=
        upper a q m hodd hlt
    _ = 2 ^ (C * (m + 1) ^ 2) * g (2 ^ a) * ∏ p ∈ q.primeFactors, g (p ^ q.factorization p) := by
        ring
    _ ≤ 2 ^ (C * (m + 1) ^ 2) * g (2 ^ a) *
          ∏ p ∈ q.primeFactors, p ^ ((q.factorization p).choose 2 + (q.factorization p).choose 3) :=
        Nat.mul_le_mul_left _ hprod

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1
