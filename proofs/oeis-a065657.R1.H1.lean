import OMAReductions.R_oeis_a065657_R1
import Mathlib

-- Step oeis-a065657.R1.H1. Credit: OEIS A065657 (Joseph L. Pe); proof by claude-code (agent S2).

/-!
`φ(k) ∏_{p ∣ k} p = k ∏_{p ∣ k} (p - 1)` (`Nat.totient_mul_prod_primeFactors`). If
`m/φ(m) = m'/φ(m')` then `∏_S p ∏_T (p-1) = ∏_T p ∏_S (p-1)` for `S, T` the prime-factor sets;
after cancelling `S ∩ T` the largest prime `P` of the symmetric difference divides one side but no
factor of the other (`q - 1 < P` for `q ≤ P`), so `S = T`. Equal distances to the irrational
golden ratio force equal (rational) quotients.
-/

namespace OMA.P_oeis_a065657_R1_H1

/-- One-sided step: `P ∈ A`, `P ∉ B`, `P` bounds `A ∪ B`, all primes: the cancelled identity fails. -/
theorem no_eq {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    {P : ℕ} (hPA : P ∈ A) (hPB : P ∉ B) (hmax : ∀ q ∈ A, q ≤ P)
    (h : (∏ p ∈ A, p) * ∏ p ∈ B, (p - 1) = (∏ p ∈ B, p) * ∏ p ∈ A, (p - 1)) : False := by
  have hP := hA P hPA
  have hdvd : P ∣ (∏ p ∈ B, p) * ∏ p ∈ A, (p - 1) := by
    rw [← h]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ hPA) _
  rcases (Nat.Prime.prime hP).dvd_or_dvd hdvd with h1 | h1
  · obtain ⟨q, hq, hPq⟩ := ((Nat.Prime.prime hP).dvd_finsetProd_iff _).1 h1
    have := (Nat.prime_dvd_prime_iff_eq hP (hB q hq)).1 hPq
    subst this
    exact hPB hq
  · obtain ⟨q, hq, hPq⟩ := ((Nat.Prime.prime hP).dvd_finsetProd_iff _).1 h1
    have hq2 := (hA q hq).two_le
    have hqP := hmax q hq
    have := Nat.le_of_dvd (by omega) hPq
    omega

/-- Distinct prime sets give distinct values of `∏ p/(p-1)`. -/
theorem ratio_inj {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (h : (∏ p ∈ S, p) * ∏ p ∈ T, (p - 1) = (∏ p ∈ T, p) * ∏ p ∈ S, (p - 1)) : S = T := by
  by_contra hne
  set C := S ∩ T with hC
  set A := S \ T with hAdef
  set B := T \ S with hBdef
  have hSsplit : ∀ f : ℕ → ℕ, ∏ p ∈ S, f p = (∏ p ∈ A, f p) * ∏ p ∈ C, f p := by
    intro f
    rw [hAdef, hC, ← Finset.prod_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S),
      Finset.sdiff_inter_self_left]
  have hTsplit : ∀ f : ℕ → ℕ, ∏ p ∈ T, f p = (∏ p ∈ B, f p) * ∏ p ∈ C, f p := by
    intro f
    rw [hBdef, hC, Finset.inter_comm, ← Finset.prod_sdiff (Finset.inter_subset_left : T ∩ S ⊆ T),
      Finset.sdiff_inter_self_left]
  have hCpos : 0 < (∏ p ∈ C, p) * ∏ p ∈ C, (p - 1) := by
    apply Nat.mul_pos
    · exact Finset.prod_pos fun p hp => (hS p (Finset.mem_inter.1 hp).1).pos
    · exact Finset.prod_pos fun p hp => by
        have := (hS p (Finset.mem_inter.1 hp).1).two_le
        omega
  have hcan : (∏ p ∈ A, p) * ∏ p ∈ B, (p - 1) = (∏ p ∈ B, p) * ∏ p ∈ A, (p - 1) := by
    have e1 : ∏ p ∈ S, p = (∏ p ∈ A, p) * ∏ p ∈ C, p := hSsplit _
    have e2 : ∏ p ∈ S, (p - 1) = (∏ p ∈ A, (p - 1)) * ∏ p ∈ C, (p - 1) := hSsplit _
    have e3 : ∏ p ∈ T, p = (∏ p ∈ B, p) * ∏ p ∈ C, p := hTsplit _
    have e4 : ∏ p ∈ T, (p - 1) = (∏ p ∈ B, (p - 1)) * ∏ p ∈ C, (p - 1) := hTsplit _
    rw [e1, e2, e3, e4] at h
    apply Nat.eq_of_mul_eq_mul_right hCpos
    calc (∏ p ∈ A, p) * (∏ p ∈ B, (p - 1)) * ((∏ p ∈ C, p) * ∏ p ∈ C, (p - 1))
        = (∏ p ∈ A, p) * (∏ p ∈ C, p) * ((∏ p ∈ B, (p - 1)) * ∏ p ∈ C, (p - 1)) := by ring
      _ = (∏ p ∈ B, p) * (∏ p ∈ C, p) * ((∏ p ∈ A, (p - 1)) * ∏ p ∈ C, (p - 1)) := h
      _ = (∏ p ∈ B, p) * (∏ p ∈ A, (p - 1)) * ((∏ p ∈ C, p) * ∏ p ∈ C, (p - 1)) := by ring
  have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (Finset.mem_sdiff.1 hp).1
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => hT p (Finset.mem_sdiff.1 hp).1
  have hD : (A ∪ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    apply hne
    ext x
    constructor
    · intro hx
      by_contra hxT
      have : x ∈ A := Finset.mem_sdiff.2 ⟨hx, hxT⟩
      rw [hemp.1] at this
      simp at this
    · intro hx
      by_contra hxS
      have : x ∈ B := Finset.mem_sdiff.2 ⟨hx, hxS⟩
      rw [hemp.2] at this
      simp at this
  obtain ⟨P, hPD, hPmax⟩ := Finset.exists_max_image (A ∪ B) id hD
  rcases Finset.mem_union.1 hPD with hPA | hPB
  · have hPnB : P ∉ B := fun h' =>
      (Finset.mem_sdiff.1 h').2 (Finset.mem_sdiff.1 hPA).1
    exact no_eq hAp hBp hPA hPnB (fun q hq => hPmax q (Finset.mem_union_left _ hq)) hcan
  · have hPnA : P ∉ A := fun h' =>
      (Finset.mem_sdiff.1 h').2 (Finset.mem_sdiff.1 hPB).1
    exact no_eq hBp hAp hPB hPnA (fun q hq => hPmax q (Finset.mem_union_right _ hq)) hcan.symm

end OMA.P_oeis_a065657_R1_H1

open OMA.P_oeis_a065657_R1_H1 OMA.S_oeis_a065657 in
theorem OMA.solution : OMA.R_oeis_a065657_R1.H1 := by
  intro r hr m hm m' hm'
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by norm_num)) hm.1
  have hm1' : 1 ≤ m' := le_trans (Nat.one_le_pow _ _ (by norm_num)) hm'.1
  have hdist : OMA.S_oeis_a065657.dist m = OMA.S_oeis_a065657.dist m' := le_antisymm (hm.2.2 m' hm'.1 hm'.2.1) (hm'.2.2 m hm.1 hm.2.1)
  have ht : 0 < m.totient := Nat.totient_pos.2 (by omega)
  have ht' : 0 < m'.totient := Nat.totient_pos.2 (by omega)
  have hq : (m : ℝ) / m.totient = (m' : ℝ) / m'.totient := by
    unfold OMA.S_oeis_a065657.dist at hdist
    rcases abs_eq_abs.1 hdist with h | h
    · linarith
    · exfalso
      have hgold : Real.goldenRatio =
          (((m : ℚ) / m.totient + (m' : ℚ) / m'.totient) / 2 : ℚ) := by
        push_cast
        linarith
      exact Real.goldenRatio_irrational.ne_rat _ hgold
  have hcross : m * m'.totient = m' * m.totient := by
    have htR : (m.totient : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    have htR' : (m'.totient : ℝ) ≠ 0 := by exact_mod_cast ht'.ne'
    rw [div_eq_div_iff htR htR'] at hq
    exact_mod_cast hq
  have hA := Nat.totient_mul_prod_primeFactors m
  have hB := Nat.totient_mul_prod_primeFactors m'
  apply ratio_inj (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hmm : 0 < m * m' := Nat.mul_pos (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left hmm
  calc m * m' * ((∏ p ∈ m.primeFactors, p) * ∏ p ∈ m'.primeFactors, (p - 1))
      = (∏ p ∈ m.primeFactors, p) * m * (m' * ∏ p ∈ m'.primeFactors, (p - 1)) := by ring
    _ = (∏ p ∈ m.primeFactors, p) * m * (m'.totient * ∏ p ∈ m'.primeFactors, p) := by rw [hB]
    _ = (m * m'.totient) * (∏ p ∈ m.primeFactors, p) * ∏ p ∈ m'.primeFactors, p := by ring
    _ = (m' * m.totient) * (∏ p ∈ m.primeFactors, p) * ∏ p ∈ m'.primeFactors, p := by rw [hcross]
    _ = m' * (m.totient * ∏ p ∈ m.primeFactors, p) * ∏ p ∈ m'.primeFactors, p := by ring
    _ = m' * (m * ∏ p ∈ m.primeFactors, (p - 1)) * ∏ p ∈ m'.primeFactors, p := by rw [hA]
    _ = m * m' * ((∏ p ∈ m'.primeFactors, p) * ∏ p ∈ m.primeFactors, (p - 1)) := by ring

