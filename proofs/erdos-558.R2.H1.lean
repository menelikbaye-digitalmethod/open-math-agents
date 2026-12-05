import OMAReductions.R_erdos_558_R2
import Mathlib

/-!
Step erdos-558.R2.H1: finiteness of the multicolour Ramsey number R_k(K_{s,t}) and the
upper bound R_k(K_{s,t}) = O(k^t) for fixed s, t (Kovari-Sos-Turan counting).

In a k-colouring of K_m without a monochromatic K_{s,t}, every t-set T lies in the
colour-i neighbourhood of at most s - 1 vertices, so the sum over vertices v and colours i
of C(d_i(v), t) is at most k (s - 1) C(m, t). Since the colour degrees at v add up to m - 1,
the bound (d + 1 - t)^t <= t! C(d, t) and the power-mean inequality over the m k pairs give
(m - 1 - k (t - 1))^t <= (s - 1) k^t m^(t - 1), impossible for
m >= 2 k t + 2^t s k^t. Hence R_k(K_{s,t}) <= (2 t + 2^t s) k^t.
-/

namespace OMA.Erdos558R2H1

open Finset OMA.S_erdos_558

theorem few_common {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k) (hno : ¬ HasMonoKst c s t)
    (i : Fin k) (T : Finset (Fin m)) (hT : T.card = t) :
    (univ.filter fun v : Fin m => T ⊆ univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card
      ≤ s - 1 := by
  classical
  by_contra h
  rw [not_le] at h
  set A := (univ.filter fun v : Fin m => T ⊆ univ.filter fun u => u ≠ v ∧ c s(v, u) = i)
    with hA
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show s ≤ A.card by omega)
  have hSA : ∀ v ∈ S, T ⊆ univ.filter fun u => u ≠ v ∧ c s(v, u) = i := by
    intro v hv
    have := hS hv
    rw [hA, mem_filter] at this
    exact this.2
  apply hno
  refine ⟨i, S, T, ?_, hcard, hT, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hvT
    have := hSA v hv hvT
    simp at this
  · intro u hu w hw
    have := hSA u hu hw
    simp only [mem_filter, mem_univ, true_and] at this
    exact this.2

theorem upper {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k) (hno : ¬ HasMonoKst c s t) :
    ∑ v : Fin m, ∑ i : Fin k,
      ((univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card).choose t
      ≤ k * (m.choose t * (s - 1)) := by
  classical
  have h1 : ∀ v : Fin m, ∀ i : Fin k,
      ((univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card).choose t
      = ∑ T ∈ (univ : Finset (Fin m)).powersetCard t,
          if T ⊆ univ.filter (fun u => u ≠ v ∧ c s(v, u) = i) then 1 else 0 := by
    intro v i
    rw [← card_powersetCard, sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ i : Fin k, ∑ v : Fin m, ∑ T ∈ (univ : Finset (Fin m)).powersetCard t,
      (if T ⊆ univ.filter (fun u => u ≠ v ∧ c s(v, u) = i) then 1 else 0)
      ≤ m.choose t * (s - 1) := by
    intro i
    rw [sum_comm]
    calc _ ≤ ∑ T ∈ (univ : Finset (Fin m)).powersetCard t, (s - 1) := by
          apply sum_le_sum
          intro T hT
          rw [sum_boole]
          simp only [Nat.cast_id]
          exact few_common c hno i T (mem_powersetCard.mp hT).2
      _ = m.choose t * (s - 1) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  calc _ ≤ ∑ i : Fin k, m.choose t * (s - 1) := sum_le_sum fun i _ => h2 i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem degsum {m k : ℕ} (c : Sym2 (Fin m) → Fin k) (v : Fin m) :
    ∑ i : Fin k, (univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card = m - 1 := by
  classical
  have h := card_eq_sum_card_fiberwise (f := fun u => c s(v, u))
    (s := univ.filter fun u : Fin m => u ≠ v) (t := (univ : Finset (Fin k)))
    (fun x _ => mem_univ _)
  rw [filter_ne' univ v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  congr 1
  ext u
  simp

theorem forces_of (k s n m : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hm : 2 * k * (n + 1) + 2 ^ (n + 1) * s * k ^ (n + 1) ≤ m) :
    Forces k s (n + 1) m := by
  classical
  intro c
  by_contra hno
  set d : Fin m → Fin k → ℕ := fun v i => (univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card
    with hd
  have hU : ∑ v : Fin m, ∑ i : Fin k, (d v i).choose (n + 1)
      ≤ k * (m.choose (n + 1) * (s - 1)) := upper c hno
  have hdeg : ∀ v, ∑ i : Fin k, d v i = m - 1 := fun v => degsum c v
  -- pointwise lower bound for binomials
  have hpt : ∀ v i, (d v i - n) ^ (n + 1) ≤ (n + 1).factorial * (d v i).choose (n + 1) := by
    intro v i
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have := Nat.pow_sub_le_descFactorial (d v i) (n + 1)
    simpa [Nat.add_sub_add_right] using this
  set X := ∑ v : Fin m, ∑ i : Fin k, (d v i - n) with hX
  -- the sum of the shifted degrees
  have hXlow : m * (m - 1) ≤ X + m * (k * n) := by
    have hv : ∀ v : Fin m, m - 1 ≤ ∑ i : Fin k, (d v i - n) + k * n := by
      intro v
      rw [← hdeg v]
      calc ∑ i : Fin k, d v i ≤ ∑ i : Fin k, (d v i - n + n) :=
            sum_le_sum fun i _ => by omega
        _ = ∑ i : Fin k, (d v i - n) + k * n := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    calc m * (m - 1) = ∑ v : Fin m, (m - 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v : Fin m, (∑ i : Fin k, (d v i - n) + k * n) := sum_le_sum fun v _ => hv v
      _ = X + m * (k * n) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  -- power mean over all pairs
  have hpm : X ^ (n + 1) ≤ (m * k) ^ n * ∑ v : Fin m, ∑ i : Fin k, (d v i - n) ^ (n + 1) := by
    have h := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin m × Fin k)))
      (f := fun p => d p.1 p.2 - n) (fun _ _ => Nat.zero_le _) n
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    simp only [← Finset.univ_product_univ, Finset.sum_product] at h
    exact h
  have hsum : ∑ v : Fin m, ∑ i : Fin k, (d v i - n) ^ (n + 1)
      ≤ (n + 1).factorial * (k * (m.choose (n + 1) * (s - 1))) := by
    calc _ ≤ ∑ v : Fin m, ∑ i : Fin k, (n + 1).factorial * (d v i).choose (n + 1) :=
          sum_le_sum fun v _ => sum_le_sum fun i _ => hpt v i
      _ = (n + 1).factorial * ∑ v : Fin m, ∑ i : Fin k, (d v i).choose (n + 1) := by
          rw [mul_sum]; simp_rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hU
  have hfac : (n + 1).factorial * m.choose (n + 1) ≤ m ^ (n + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m (n + 1)
  have hXup : X ^ (n + 1) ≤ (m * k) ^ n * (k * (m ^ (n + 1) * (s - 1))) := by
    calc X ^ (n + 1) ≤ (m * k) ^ n * ((n + 1).factorial * (k * (m.choose (n + 1) * (s - 1)))) :=
          hpm.trans (Nat.mul_le_mul_left _ hsum)
      _ = (m * k) ^ n * (k * (((n + 1).factorial * m.choose (n + 1)) * (s - 1))) := by ring
      _ ≤ _ := by gcongr
  -- size of m
  have hm2 : 2 * k * (n + 1) ≤ m := by omega
  have hmpos : 0 < m := by
    have : 0 < 2 * k * (n + 1) := by positivity
    omega
  have h2X : m * m ≤ 2 * X := by
    obtain ⟨q, hq⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    rw [hq, show q + 1 - 1 = q by omega] at hXlow
    rw [hq] at hm2 ⊢
    nlinarith
  have hbig : m * (m ^ n * m ^ (n + 1)) ≤ (2 ^ (n + 1) * k ^ (n + 1) * (s - 1)) * (m ^ n * m ^ (n + 1)) := by
    calc m * (m ^ n * m ^ (n + 1)) = (m * m) ^ (n + 1) := by ring
      _ ≤ (2 * X) ^ (n + 1) := Nat.pow_le_pow_left h2X _
      _ = 2 ^ (n + 1) * X ^ (n + 1) := by ring
      _ ≤ 2 ^ (n + 1) * ((m * k) ^ n * (k * (m ^ (n + 1) * (s - 1)))) :=
          Nat.mul_le_mul_left _ hXup
      _ = _ := by ring
  have hle := Nat.le_of_mul_le_mul_right hbig (by positivity)
  have hkpos : 0 < 2 ^ (n + 1) * k ^ (n + 1) := by positivity
  have : 2 ^ (n + 1) * s * k ^ (n + 1) = 2 ^ (n + 1) * k ^ (n + 1) * (s - 1) + 2 ^ (n + 1) * k ^ (n + 1) := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem forces_bound (k s t : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Forces k s t (2 * k * t + 2 ^ t * s * k ^ t) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  exact forces_of k s n _ hk hs le_rfl

theorem R_le (k s t : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    R k s t ≤ (2 * t + 2 ^ t * s) * k ^ t := by
  have h1 : R k s t ≤ 2 * k * t + 2 ^ t * s * k ^ t := Nat.sInf_le (forces_bound k s t hk hs ht)
  have h2 : k ≤ k ^ t := Nat.le_self_pow (by omega) k
  calc R k s t ≤ 2 * k * t + 2 ^ t * s * k ^ t := h1
    _ ≤ 2 * k ^ t * t + 2 ^ t * s * k ^ t := by gcongr
    _ = (2 * t + 2 ^ t * s) * k ^ t := by ring

end OMA.Erdos558R2H1

open OMA.Erdos558R2H1

theorem OMA.solution : OMA.R_erdos_558_R2.H1 := by
  refine ⟨fun k s t hk hs ht => ?_, ?_⟩
  · exact Nat.sInf_mem (s := {m : ℕ | OMA.S_erdos_558.Forces k s t m})
      ⟨_, forces_bound k s t hk hs ht⟩
  intro s t hs ht
  refine Asymptotics.IsBigO.of_bound ((2 * t + 2 ^ t * s : ℕ) : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast R_le k s t hk hs ht
