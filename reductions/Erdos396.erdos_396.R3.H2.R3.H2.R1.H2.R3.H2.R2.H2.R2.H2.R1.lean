import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k L N : ℕ, ∃ n : ℕ, N ≤ n ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      p ∣ n - i → p ^ L ≤ n - i)

def H2 : Prop := by
  classical
  exact
    ∀ k : ℕ, ∃ L N : ℕ, ∀ T ≥ N,
      let S := (Finset.range (T + 1)).filter fun n =>
        k < n ∧
          (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
          (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
            p ∣ n - i → p ^ L ≤ n - i)
      ∀ i ≤ k, (k + 2) * (S.filter fun n =>
        ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ p ∣ n - i ∧
          ¬ (∃ j : ℕ, 0 < j ∧ ∀ a < padicValNat p (n - i),
            p ^ (j + a) ≤ 2 * (((n - i) / p) % p ^ (j + a)))).card ≤ S.card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨L, N, hfreq⟩ := h2 k
  obtain ⟨T, hNT, hTk, hTsmall, hTsmooth⟩ := h1 k L N
  let S := (Finset.range (T + 1)).filter fun n =>
    k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
      (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
        p ∣ n - i → p ^ L ≤ n - i)
  let bad (i : ℕ) := S.filter fun n =>
    ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ p ∣ n - i ∧
      ¬ (∃ j : ℕ, 0 < j ∧ ∀ a < padicValNat p (n - i),
        p ^ (j + a) ≤ 2 * (((n - i) / p) % p ^ (j + a)))
  have hT : T ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hTk, hTsmall, hTsmooth⟩
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨T, hT⟩
  have hbad (i : ℕ) (hi : i ≤ k) :
      (k + 2) * (bad i).card ≤ S.card :=
    hfreq T hNT i hi
  let U := (Finset.range (k + 1)).biUnion bad
  have hU : U.card ≤ ∑ i ∈ Finset.range (k + 1), (bad i).card := by
    dsimp [U]
    first
    | exact Finset.card_biUnion_le
    | exact Finset.card_biUnion_le _ _
    | exact?
  have hsum :
      (k + 2) * (∑ i ∈ Finset.range (k + 1), (bad i).card) ≤
        (k + 1) * S.card := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i ∈ Finset.range (k + 1), S.card := by
        apply Finset.sum_le_sum
        intro i hi
        exact hbad i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := by simp [nsmul_eq_mul]
  have hUlt : U.card < S.card := by
    apply lt_of_not_ge
    intro hcover
    have hle := (Nat.mul_le_mul_left (k + 2) (hcover.trans hU)).trans hsum
    have hlt : (k + 1) * S.card < (k + 2) * S.card :=
      Nat.mul_lt_mul_of_pos_right (by omega) hSpos
    exact (not_lt_of_ge hle) hlt
  have hex : ∃ n : ℕ, n ∈ S ∧ n ∉ U := by
    by_contra h
    have hsub : S ⊆ U := by
      intro n hn
      by_contra hnu
      exact h ⟨n, hn, hnu⟩
    exact (not_le_of_gt hUlt) (Finset.card_le_card hsub)
  obtain ⟨n, hnS, hnU⟩ := hex
  obtain ⟨hkn, hsmall, _⟩ := (Finset.mem_filter.mp hnS).2
  refine ⟨n, hkn, hsmall, ?_⟩
  intro p hp hkp i hi hdiv
  let e := padicValNat p (n - i)
  let q := (n - i) / p
  have hrun : ∃ j : ℕ, 0 < j ∧ ∀ a < e,
      p ^ (j + a) ≤ 2 * (q % p ^ (j + a)) := by
    by_contra hr
    have hnbad : n ∈ bad i :=
      Finset.mem_filter.mpr ⟨hnS, ⟨p, hp, hkp, hdiv, hr⟩⟩
    have hir : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    exact hnU (Finset.mem_biUnion.mpr ⟨i, hir, hnbad⟩)
  obtain ⟨j, hj, hjrun⟩ := hrun
  have hip : i < p := by omega
  have hnq : n = p * q + i := by
    have hm : q * p = n - i := Nat.div_mul_cancel hdiv
    rw [Nat.mul_comm p q]
    omega
  have hrem (b : ℕ) : n % p ^ (b + 1) = p * (q % p ^ b) + i := by
    let d := p ^ b
    have hdpos : 0 < d := pow_pos hp.pos b
    have hmd : q % d + d * (q / d) = q := Nat.mod_add_div q d
    have hrd : q % d < d := Nat.mod_lt _ hdpos
    have hrlt : p * (q % d) + i < p * d := by
      calc
        p * (q % d) + i < p * (q % d) + p := Nat.add_lt_add_left hip _
        _ = p * (q % d + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ p * d := Nat.mul_le_mul_left _ (by omega)
    have hn_split : n = p * (q % d) + i + (p * d) * (q / d) := by
      calc
        n = p * q + i := hnq
        _ = p * (q % d + d * (q / d)) + i :=
          congrArg (fun x : ℕ => p * x + i) hmd.symm
        _ = _ := by ring
    have hz : ((p * d) * (q / d)) % (p * d) = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp ⟨q / d, rfl⟩
    rw [pow_succ' p b]
    change n % (p * d) = p * (q % d) + i
    rw [hn_split, Nat.add_mod]
    simp only [hz, Nat.add_zero, Nat.mod_eq_of_lt hrlt]
  let C := (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter fun b =>
    p ^ b ≤ 2 * (n % p ^ b)
  let f (a : ℕ) := j + a + 1
  have hf : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    omega
  have hsub : (Finset.range e).image f ⊆ C := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have hae : a < e := Finset.mem_range.mp ha
    have hc : p ^ (j + a + 1) ≤ 2 * (n % p ^ (j + a + 1)) := by
      rw [hrem (j + a), pow_succ' p (j + a)]
      calc
        p * p ^ (j + a) ≤ p * (2 * (q % p ^ (j + a))) :=
          Nat.mul_le_mul_left _ (hjrun a hae)
        _ = 2 * (p * (q % p ^ (j + a))) := by ring
        _ ≤ 2 * (p * (q % p ^ (j + a)) + i) :=
          Nat.mul_le_mul_left _ (by omega)
    have hpow : p ^ (j + a + 1) ≤ 2 * n :=
      hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have hlog : j + a + 1 ≤ Nat.log p (2 * n) := by
      first
      | exact Nat.le_log_of_pow_le hp.one_lt hpow
      | exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).2 hpow
      | exact?
    change j + a + 1 ∈ C
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hc⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_range] at hcard
  exact hcard

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1
