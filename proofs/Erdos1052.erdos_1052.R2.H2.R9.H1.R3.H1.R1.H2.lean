import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R1
import Mathlib

open Finset

namespace Go2

lemma core (A D k x y : ℕ) (hA : 0 < A) (hD : 0 < D) (g g' : Fin k → ℕ)
    (hg : ∀ i, 0 < g i) (hle : ∀ i, g i ≤ g' i) (hx : x < y) (hxpos : 0 < x)
    (h1 : (x+1)*A*(∏ i, (1+g i)) = x*D*∏ i, g i)
    (h2 : (y+1)*A*(∏ i, (1+g' i)) = y*D*∏ i, g' i) : False := by
  have hQ : 0 < ∏ i, g i := Finset.prod_pos fun i _ => hg i
  have hP' : 0 < ∏ i, (1 + g' i) := Finset.prod_pos fun i _ => by positivity
  have hcross : (∏ i, g i) * (∏ i, (1 + g' i)) ≤ (∏ i, (1 + g i)) * (∏ i, g' i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i _
    have := hle i
    nlinarith
  generalize (∏ i, g i) = Q at *
  generalize (∏ i, (1 + g i)) = P at *
  generalize (∏ i, g' i) = Q' at *
  generalize (∏ i, (1 + g' i)) = P' at *
  have hQP : 0 < Q * P' := Nat.mul_pos hQ hP'
  have hxy : x * (y + 1) < (x + 1) * y := by nlinarith
  have hlt : x * (y + 1) * (Q * P') < (x + 1) * y * (P * Q') :=
    calc x * (y + 1) * (Q * P') < (x + 1) * y * (Q * P') :=
          Nat.mul_lt_mul_of_pos_right hxy hQP
      _ ≤ (x + 1) * y * (P * Q') := Nat.mul_le_mul_left _ hcross
  have hcD : 0 < A * D := Nat.mul_pos hA hD
  have hlt2 : (A * D) * (x * (y + 1) * (Q * P')) < (A * D) * ((x + 1) * y * (P * Q')) :=
    Nat.mul_lt_mul_of_pos_left hlt hcD
  have heq : (A * D) * (x * (y + 1) * (Q * P')) = (A * D) * ((x + 1) * y * (P * Q')) := by
    have e1 : (A * D) * (x * (y + 1) * (Q * P')) = (x*D*Q) * ((y+1)*A*P') := by ring
    have e2 : (A * D) * ((x + 1) * y * (P * Q')) = ((x+1)*A*P) * (y*D*Q') := by ring
    rw [e1, e2, h1, h2]
  omega

lemma finite_exact (b A D k : ℕ) (hb : 1 < b) (hA : 0 < A) (hD : 0 < D) :
    {t : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ q ∈ S, 0 < q) ∧
      (b^t+1)*A*(∏ q ∈ S, (1+q)) = b^t*D*(∏ q ∈ S, q)}.Finite := by
  classical
  by_contra hinf
  set T : Set ℕ := {t : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ q ∈ S, 0 < q) ∧
      (b^t+1)*A*(∏ q ∈ S, (1+q)) = b^t*D*(∏ q ∈ S, q)} with hT
  have hinf' : T.Infinite := hinf
  have : Infinite T := hinf'.to_subtype
  let e : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet T
  have he : ∀ n, e n ∈ T := fun n => (Nat.Subtype.ofNat T n).2
  choose S hcard hpos heqn using he
  let G : ℕ → (Fin k → ℕ) := fun n i => (S n).orderEmbOfFin (hcard n) i
  have hwqo : WellQuasiOrdered (fun x y : Fin k → ℕ => x ≤ y) := wellQuasiOrdered_le
  obtain ⟨m, n, hmn, hle⟩ := hwqo G
  have hprod : ∀ (n : ℕ) (f : ℕ → ℕ), ∏ i, f (G n i) = ∏ p ∈ S n, f p := by
    intro n f
    rw [← Finset.prod_coe_sort (S n) f]
    exact Fintype.prod_equiv ((S n).orderIsoOfFin (hcard n)).toEquiv _ _ (fun i => rfl)
  refine core A D k (b^(e m)) (b^(e n)) hA hD (G m) (G n) ?_ (fun i => hle i)
    (Nat.pow_lt_pow_right hb (e.lt_iff_lt.mpr hmn)) (by positivity) ?_ ?_
  · intro i
    exact hpos m _ (Finset.orderEmbOfFin_mem _ _ _)
  · rw [hprod m (fun p => 1 + p), hprod m (fun p => p)]
    exact heqn m
  · rw [hprod n (fun p => 1 + p), hprod n (fun p => p)]
    exact heqn n

lemma finite_le (b A D K : ℕ) (hb : 1 < b) (hA : 0 < A) :
    {t : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ q ∈ S, 0 < q) ∧
      (b^t+1)*A*(∏ q ∈ S, (1+q)) = b^t*D*(∏ q ∈ S, q)}.Finite := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    convert Set.finite_empty
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨S, -, -, he⟩
    have h1 : 0 < (b^t+1)*A*(∏ q ∈ S, (1+q)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hA) (Finset.prod_pos fun q _ => by positivity)
    rw [he] at h1
    simp at h1
  have hfin : (⋃ k ∈ Finset.range (K + 1), {t : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ q ∈ S, 0 < q) ∧
      (b^t+1)*A*(∏ q ∈ S, (1+q)) = b^t*D*(∏ q ∈ S, q)}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) (fun k _ => finite_exact b A D k hb hA hD)
  apply hfin.subset
  rintro a ⟨S, hS, hp, he⟩
  simp only [Set.mem_iUnion]
  exact ⟨S.card, Finset.mem_range.mpr (by omega), S, rfl, hp, he⟩

end Go2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R1.H2 := by
  intro b A D B hb hA
  exact Go2.finite_le b A D B hb hA
