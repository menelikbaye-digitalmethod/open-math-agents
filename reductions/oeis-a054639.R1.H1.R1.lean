import OMAReductions.R_oeis_a054639_R1
import Mathlib

-- Credit: @witeg4

namespace OMA.R_oeis_a054639_R1_H1_R1

open Filter Finset
open scoped Topology

private theorem eqPred {A B : ℕ → Prop} (h : ∀ p, A p ↔ B p) : A = B :=
  funext fun p => propext (h p)

/-- Removing one class is subtraction of the two normalized counting functions. -/
theorem remove_class {A B : ℕ → Prop} {a b : ℝ}
    (hA : Tendsto (fun N : ℕ => (@Nat.count (A) (Classical.decPred _) N : ℝ) * Real.log (N:ℝ) / N) atTop (𝓝 (a)))
    (hAB : Tendsto (fun N : ℕ => (@Nat.count (fun p => A p ∧ B p) (Classical.decPred _) N : ℝ) * Real.log (N:ℝ) / N) atTop (𝓝 (b))) :
    Tendsto (fun N : ℕ => (@Nat.count (fun p => A p ∧ ¬ B p) (Classical.decPred _) N : ℝ) * Real.log (N:ℝ) / N) atTop (𝓝 (a-b)) := by
  classical
  have count (N : ℕ) :
      @Nat.count (fun p => A p ∧ ¬B p) (Classical.decPred _) N +
      @Nat.count (fun p => A p ∧ B p) (Classical.decPred _) N = @Nat.count A (Classical.decPred _) N := by
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Nat.count_succ]
      by_cases ha : A N <;> by_cases hb : B N <;> simp [ha,hb] <;> omega
  apply (hA.sub hAB).congr'
  filter_upwards with N
  have hc := congrArg (fun m : ℕ => (m:ℝ)) (count N)
  push_cast at hc
  change _ - _ = _
  rw [← hc]
  ring

/-- Finite inclusion-exclusion, retaining arbitrary base classes and local factors. -/
theorem sieve (Density : (ℕ → Prop) → ℝ → Prop)
    (subtract : ∀ {A B : ℕ → Prop} {a b : ℝ}, Density A a →
      Density (fun p => A p ∧ B p) b → Density (fun p => A p ∧ ¬B p) (a-b))
    (S : Finset ℕ) (A : ℕ → Prop) (bad : ℕ → ℕ → Prop) (w : ℕ → ℝ) (c : ℝ)
    (joint : ∀ T ⊆ S, Density (fun p => A p ∧ ∀ q ∈ T, bad q p) (c * ∏ q ∈ T, w q)) :
    Density (fun p => A p ∧ ∀ q ∈ S, ¬bad q p) (c * ∏ q ∈ S, (1-w q)) := by
  classical
  induction S using Finset.induction_on generalizing A c with
  | empty => simpa using joint ∅ (by simp)
  | @insert q S hq ih =>
    have h₀ := ih A c (fun T hT => joint T (hT.trans (Finset.subset_insert ..)))
    have h₁ := ih (fun p => A p ∧ bad q p) (c*w q) (by
      intro T hT
      have h := joint (insert q T) (Finset.insert_subset_insert q hT)
      rw [Finset.prod_insert (fun h => hq (hT h))] at h
      simpa [and_assoc, mul_assoc] using h)
    have h₁' : Density (fun p => (A p ∧ ∀ t ∈ S, ¬bad t p) ∧ bad q p)
        ((c*w q) * ∏ t ∈ S, (1-w t)) := by
      convert h₁ using 1
      apply eqPred
      intro p
      tauto
    have h := subtract h₀ h₁'
    rw [Finset.prod_insert hq]
    convert h using 1
    · apply eqPred
      intro p
      simp only [Finset.forall_mem_insert]
      tauto
    · ring

theorem single_index {p q : ℕ} (hp : p.Prime) (p2 : 2<p) :
    q ∣ (p-1)/orderOf (2 : ZMod p) ↔ q ∣ p-1 ∧ (2 : ZMod p)^((p-1)/q) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (not_le_of_gt p2) (Nat.le_of_dvd (by decide) hd)
  have ho : orderOf (2 : ZMod p) ∣ p-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ne)
  rw [Nat.dvd_div_iff_mul_dvd ho, ← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hm
    have hq : q ∣ p-1 := (dvd_mul_left q _).trans hm
    exact ⟨hq, (Nat.dvd_div_iff_mul_dvd hq).2 (by simpa [mul_comm] using hm)⟩
  · rintro ⟨hq,h⟩
    simpa [mul_comm] using (Nat.dvd_div_iff_mul_dvd hq).1 h

theorem squarefree_product (T : Finset ℕ) (ht : ∀ q ∈ T, q.Prime ∧ 2<q) (d : ℕ) :
    (∏ q ∈ T, q) ∣ d ↔ ∀ q ∈ T, q ∣ d := by
  refine ⟨fun h q hq => (Finset.dvd_prod_of_mem id hq).trans h, fun h => ?_⟩
  apply Finset.prod_dvd_of_isRelPrime _ h
  intro i hi j hj ne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ht _ hi).1 (ht _ hj).1).mpr ne)

/-- For odd squarefree products d, primes where the index of 2 is divisible by d.
These are the completely split primes of Q(zeta_d,2^(1/d)), away from ramification. -/
def H1 : Prop := ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ 2<q) →
  Tendsto (fun N : ℕ =>
    (@Nat.count (fun p => (p.Prime ∧ 2<p) ∧ (∏ q ∈ T, q) ∣ ((p-1) / orderOf (2 : ZMod p)))
      (Classical.decPred _) N : ℝ) * Real.log (N:ℝ) / N)
    atTop (𝓝 (∏ q ∈ T, 1 / ((q:ℝ)*((q:ℝ)-1))))

/-- Requiring p = 1 mod 8 tests complete splitting after adjoining zeta_8. -/
def H2 : Prop := ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ 2<q) →
  Tendsto (fun N : ℕ =>
    (@Nat.count (fun p => ((p.Prime ∧ 2<p) ∧ (∏ q ∈ T, q) ∣ ((p-1) / orderOf (2 : ZMod p))) ∧ p%8=1)
      (Classical.decPred _) N : ℝ) * Real.log (N:ℝ) / N)
    atTop (𝓝 ((1/4 : ℝ) * ∏ q ∈ T, 1 / ((q:ℝ)*((q:ℝ)-1))))

theorem main : H1 → H2 → OMA.R_oeis_a054639_R1.H1 := by
  classical
  intro h₁ h₂ B
  let Density (P : ℕ → Prop) (x : ℝ) :=
    Tendsto (fun N : ℕ => (@Nat.count (P) (Classical.decPred _) N : ℝ) * Real.log (N:ℝ) / N) atTop (𝓝 (x))
  let S := (Finset.range (B+1)).filter (fun q => q.Prime ∧ 2<q)
  let A (p : ℕ) := (p.Prime ∧ 2<p) ∧ p%8 ≠ 1
  have test := sieve Density (fun h h' => remove_class h h') S A
    (fun q p => q ∣ ((p-1) / orderOf (2 : ZMod p)))
    (fun q => 1 / ((q:ℝ)*((q:ℝ)-1))) (3/4) (by
    intro T hT
    have ht : ∀ q ∈ T, q.Prime ∧ 2<q := fun q hq => (Finset.mem_filter.mp (hT hq)).2
    have both := remove_class (h₁ T ht) (h₂ T ht)
    convert both using 1
    · apply eqPred
      intro p
      simp only [A, squarefree_product T ht]
      tauto
    · ring)
  have reform : (fun p => A p ∧ ∀ q ∈ S, ¬q ∣ ((p-1) / orderOf (2 : ZMod p))) =
      (fun p : ℕ => (p.Prime ∧ (p%8=3 ∨ p%8=5 ∨ p%8=7)) ∧ ∀ q ≤ B,
        ¬(q.Prime ∧ 2<q ∧ q ∣ p-1 ∧ (2 : ZMod p)^((p-1)/q) = 1)) := by
    apply eqPred
    intro p
    have mem (q : ℕ) : q ∈ S ↔ q ≤ B ∧ q.Prime ∧ 2<q := by simp [S]
    constructor
    · rintro ⟨⟨⟨hp,hp2⟩,hm⟩,h⟩
      obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
      refine ⟨⟨hp,by omega⟩,?_⟩
      rintro q hq ⟨qp,ql,qt⟩
      exact h q ((mem q).mpr ⟨hq,qp,ql⟩) ((single_index hp hp2).mpr qt)
    · rintro ⟨⟨hp,hm⟩,h⟩
      have hp2 : 2<p := by omega
      refine ⟨⟨⟨hp,hp2⟩,by omega⟩,?_⟩
      intro q hq divides
      obtain ⟨qb,qp,ql⟩ := (mem q).mp hq
      exact h q qb ⟨qp,ql,(single_index hp hp2).mp divides⟩
  rw [reform] at test
  exact test

end OMA.R_oeis_a054639_R1_H1_R1
