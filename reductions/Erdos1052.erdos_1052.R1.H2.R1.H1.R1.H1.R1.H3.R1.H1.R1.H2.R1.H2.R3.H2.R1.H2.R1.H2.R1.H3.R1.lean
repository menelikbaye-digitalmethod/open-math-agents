import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
A maximal chain of primes congruent to 31 modulo 480 cannot start at a factor
of either square-plus-one seed. The product balance supplies a predecessor.
A unary predecessor of the same class would lengthen the chain. The residue
of the remaining unary predecessors distinguishes an ordinary doubling edge
from an exponent of 3 modulo 4. Non-unary predecessors have an extra odd factor.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H3
-- Credit: @AlfredMelson

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped BigOperators

/-- Chains entered by a single ordinary doubling edge. -/
def H1 : Prop := ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i≤L, f i∈P ∧ f i%480=31) →
    (∀ i<L, ∃ e : ℕ, 1+f i=2^e*f (i+1)) → (∃ s ∈ P, 1+s = 2*f 0) → L ≤ D

/-- Chains entered by a unary predecessor in class seven modulo fifteen. -/
def H2 : Prop := ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i≤L, f i∈P ∧ f i%480=31) →
    (∀ i<L, ∃ e : ℕ, 1+f i=2^e*f (i+1)) → (∃ s ∈ P, s % 15 = 7 ∧ ∃ e : ℕ, e%4=3 ∧ 1+s = 2^e*f 0) → L ≤ D

/-- Chains entered through a successor with additional odd factors or multiplicity. -/
def H3 : Prop := ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i≤L, f i∈P ∧ f i%480=31) →
    (∀ i<L, ∃ e : ℕ, 1+f i=2^e*f (i+1)) → (∃ s ∈ P, f 0 ∣ 1+s ∧ ∀ e : ℕ, 1+s ≠ 2^e*f 0) → L ≤ D


theorem chain_length (L : ℕ) (f : ℕ → ℕ)
    (nodes : ∀ i ≤ L, f i % 480 = 31)
    (edges : ∀ i < L, ∃ e : ℕ, 1+f i=2^e*f (i+1)) :
    L ≤ f 0 := by
  have dec (i : ℕ) (hi : i < L) : f (i+1) < f i := by
    obtain ⟨e, edge⟩ := edges i hi
    have h := nodes i hi.le
    have h' := nodes (i+1) (by omega)
    have pos : 1 ≤ e := by
      by_contra! hz
      have : e = 0 := by omega
      rw [this, pow_zero, one_mul] at edge
      omega
    have two : 2 ≤ 2^e := (Nat.pow_le_pow_right (by decide : 0 < 2) pos)
    have d := Nat.mul_le_mul_right (f (i+1)) two
    omega
  have lower (i : ℕ) (hi : i ≤ L) : i + f i ≤ f 0 := by
    induction i with
    | zero => simp
    | succ i ih => have := dec i (by omega); have := ih (by omega); omega
  have := lower L le_rfl
  omega

theorem seed_exclusion (b : ℕ) {p m : ℕ} (hp : p.Prime) (hr : p % 480 = 31)
    (even : m % 2 = 0) : ¬ p ∣ b^m+1 := by
  intro h
  let _ : Fact p.Prime := ⟨hp⟩
  have hcast := (ZMod.natCast_eq_zero_iff (b^m+1) p).mpr h
  push_cast at hcast
  have em : m = m/2 * 2 := by omega
  conv at hcast => lhs; lhs; rw [em, pow_mul]
  have sq : ((b : ZMod p)^(m/2))^2 = -1 := by linear_combination hcast
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  omega

theorem unary_entry {s q e : ℕ} (hs : s.Prime) (hs3 : s ≠ 3)
    (hq : q%480=31) (outside : s%480≠31) (edge : 1+s = 2^e*q) :
    e=1 ∨ (s%15=7 ∧ e%4=3) := by
  have period (t : ℕ) :
      2^t%15 = (if t%4=0 then 1 else if t%4=1 then 2 else if t%4=2 then 4 else 8) := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ,Nat.mul_mod,ih]
      split_ifs <;> omega
  have mod15 := congrArg (· % 15) edge
  change (1+s)%15 = (2^e*q)%15 at mod15
  rw [Nat.mul_mod,period,show q%15=1 by omega] at mod15
  have no3 : ¬3∣s := fun d => by
    rcases (Nat.dvd_prime hs).mp d with h | h <;> omega
  by_cases h0 : e%4=0
  · simp [h0] at mod15
    omega
  by_cases h1 : e%4=1
  · simp [h1] at mod15
    by_cases z : e=1
    · exact Or.inl z
    have d32 : 32 ∣ 1+s := edge ▸ dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (show 5 ≤ e by omega)) q
    have h15 : Nat.ModEq 15 s 31 := by change s%15=1; omega
    have h32 : Nat.ModEq 32 s 31 := by change s%32=31; omega
    exact (outside ((Nat.modEq_and_modEq_iff_modEq_mul
      (by decide : Nat.Coprime 15 32)).mp ⟨h15,h32⟩)).elim
  by_cases h2 : e%4=2
  · simp [h2] at mod15
    omega
  · simp [h0,h1,h2] at mod15
    exact Or.inr ⟨by omega,by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  rintro ⟨D₁,h₁⟩ ⟨D₂,h₂⟩ ⟨D₃,h₃⟩
  refine ⟨max D₁ (max D₂ D₃), ?_⟩
  intro m hm he P hp h3 h41 h7 balance L f nodes edges
  let chain (l : ℕ) (g : ℕ → ℕ) : Prop :=
    (∀ i ≤ l, g i ∈ P ∧ g i%480=31) ∧
    (∀ i < l, ∃ e : ℕ, 1+g i=2^e*g (i+1))
  let existsChain (l : ℕ) : Prop := ∃ g, chain l g
  have lenBound {l : ℕ} {g : ℕ → ℕ} (h : chain l g) : l ≤ P.sup id := by
    exact (chain_length l g (fun i hi => (h.1 i hi).2) h.2).trans
      (Finset.le_sup (f := id) (h.1 0 (by omega)).1)
  have hf : chain L f := ⟨nodes,edges⟩
  let K := Nat.findGreatest existsChain (P.sup id)
  have hLK : L ≤ K := Nat.le_findGreatest (lenBound hf) (show existsChain L from ⟨f,hf⟩)
  obtain ⟨g,hg⟩ : existsChain K := Nat.findGreatest_spec (lenBound hf) (show existsChain L from ⟨f,hf⟩)
  have origin := hg.1 0 (Nat.zero_le K)
  have prime := (hp _ origin.1).1
  have source : g 0 ∣ (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id origin.1) _
  rcases prime.dvd_mul.mp source with seed | donors
  · rcases prime.dvd_mul.mp seed with first | second
    · exact (seed_exclusion 2 prime origin.2 he first).elim
    · rw [Nat.add_comm] at second
      exact (seed_exclusion 3 prime origin.2 (by decide : 764%2=0) second).elim
  obtain ⟨s,hs,hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp donors
  have hin : g 0 ∣ 1+s := by simpa [add_comm] using hd
  by_cases unary : ∃ e : ℕ, 1+s = 2^e*g 0
  · by_cases same : s%480=31
    · let v : ℕ → ℕ := fun i => Nat.casesOn (motive := fun _ => ℕ) i s g
      have longer : chain (K+1) v := by
        constructor
        · intro i hi
          cases i with
          | zero => exact ⟨hs,same⟩
          | succ i => exact hg.1 i (by omega)
        · intro i hi
          cases i with
          | zero => exact unary
          | succ i => exact hg.2 i (by omega)
      have impossible : K+1 ≤ K := Nat.le_findGreatest (lenBound longer)
        (show existsChain (K+1) from ⟨v,longer⟩)
      omega
    · obtain ⟨e,edge⟩ := unary
      have hs3 : s ≠ 3 := fun h => h3 (h ▸ hs)
      rcases unary_entry (hp s hs).1 hs3 origin.2 same edge with one | special
      · subst e
        have bound := h₁ m hm he P hp h3 h41 h7 balance K g hg.1 hg.2
          ⟨s,hs,by simpa using edge⟩
        exact hLK.trans (bound.trans (le_max_left _ _))
      · have bound := h₂ m hm he P hp h3 h41 h7 balance K g hg.1 hg.2
          ⟨s,hs,special.1,e,special.2,edge⟩
        exact hLK.trans (bound.trans ((le_max_left D₂ D₃).trans (le_max_right _ _)))
  · have bound := h₃ m hm he P hp h3 h41 h7 balance K g hg.1 hg.2
      ⟨s,hs,hin,fun e eq => unary ⟨e,eq⟩⟩
    exact hLK.trans (bound.trans ((le_max_right D₂ D₃).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H3_R1
