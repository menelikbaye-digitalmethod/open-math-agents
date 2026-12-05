import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2
import Mathlib

/-! Transfer a long unrestricted window to the preceding aligned endpoint.
The two remaining problems are extension from length eighteen and bounded
valuations of finitely many odd integers at the old endpoints. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2_H3_R3

open Finset

def H1 : Prop :=
  (∃ m : ℕ, m.descFactorial 18 ∣ m.centralBinom) →
    ∀ T : ℕ, ∃ L m : ℕ, T ≤ L ∧ L ≤ m ∧ m.descFactorial L ∣ m.centralBinom

def H2 : Prop :=
  (∀ T : ℕ, ∃ L m : ℕ, T ≤ L ∧ L ≤ m ∧ m.descFactorial L ∣ m.centralBinom) →
  ∀ h : ℕ, 19 ≤ h →
    let M := h.factorial * ∏ p ∈ (Ioc (h / 2) h).filter Nat.Prime, p
    ∃ B : ℕ, ∀ T : ℕ, ∃ L m : ℕ, T ≤ L ∧ L ≤ m ∧
      m.descFactorial L ∣ m.centralBinom ∧
      ∀ p : ℕ, p.Prime → h < p → p ≤ 2 * (M + h) →
      ∀ s : ℕ, s < M → (2 * m - (2 * s + 1)).factorization p ≤ B

lemma window_shift (n j : ℕ) :
    (n + j).centralBinom * (n + j).descFactorial j =
      2 ^ j * (∏ t ∈ range j, (2 * (n + t) + 1)) * n.centralBinom := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Nat.succ_descFactorial_succ, prod_range_succ, pow_succ]
    calc
      _ = ((n + j + 1) * (n + j + 1).centralBinom) * (n + j).descFactorial j := by ac_rfl
      _ = (2 * (2 * (n + j) + 1)) * ((n + j).centralBinom * (n + j).descFactorial j) := by
        rw [Nat.succ_mul_centralBinom_succ]; ac_rfl
      _ = _ := by rw [ih]; ac_rfl

lemma window_split (n j h L : ℕ) (hL : j + h ≤ L) :
    (n + j).descFactorial L =
      ((n - h).descFactorial (L - (j + h)) * n.descFactorial h) *
        (n + j).descFactorial j := by
  have h₁ := Nat.descFactorial_mul_descFactorial (n := n + j) (k := j)
    (m := j + h) (by omega)
  have h₂ := Nat.descFactorial_mul_descFactorial (n := n + j) (k := j + h)
    (m := L) hL
  rw [show n + j - j = n by omega, show j + h - j = h by omega] at h₁
  rw [show n + j - (j + h) = n - h by omega, ← h₁] at h₂
  simpa only [mul_assoc] using h₂.symm

lemma far_cost (n j h M p : ℕ) (hn : h ≤ n) (hj : j < M)
    (hp : p.Prime) (hbig : 2 * (M + h) < p) (hdiv : p ∣ n.descFactorial h) :
    ¬ p ∣ ∏ t ∈ range j, (2 * (n + t) + 1) := by
  rw [Nat.descFactorial_eq_prod_range] at hdiv
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  have hi' := mem_range.mp hi
  intro hd
  obtain ⟨t, ht, hpt⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have ht' := mem_range.mp ht
  have hdouble : p ∣ 2 * (n - i) := dvd_mul_of_dvd_right hpi 2
  rw [show 2 * (n + t) + 1 = 2 * (n - i) + (2 * (t + i) + 1) by omega] at hpt
  have hle := Nat.le_of_dvd (show 0 < 2 * (t + i) + 1 by omega)
    ((Nat.dvd_add_iff_right hdouble).2 hpt)
  omega

lemma small_cost (n j M B p : ℕ) (hj : j < M)
    (avoid : ∀ s : ℕ, s < M → (2 * (n + j) - (2 * s + 1)).factorization p ≤ B) :
    (∏ t ∈ range j, (2 * (n + t) + 1)).factorization p ≤ M * B := by
  rw [Nat.factorization_prod_apply (fun t _ => by omega)]
  calc
    _ ≤ ∑ _t ∈ range j, B := by
      apply Finset.sum_le_sum
      intro t ht
      have hlt := mem_range.mp ht
      have ha := avoid (j - 1 - t) (by omega)
      rwa [show 2 * (n + j) - (2 * (j - 1 - t) + 1) = 2 * (n + t) + 1 by omega] at ha
    _ = j * B := by simp
    _ ≤ M * B := Nat.mul_le_mul_right B hj.le

lemma tail_capacity (a b p K : ℕ) (hp : p.Prime) (hsize : p * K ≤ b) (hba : b ≤ a) :
    K ≤ (a.descFactorial b).factorization p := by
  have hd := (Nat.factorial_dvd_factorial hsize).trans (Nat.factorial_dvd_descFactorial a b)
  have he := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.descFactorial_pos.mpr hba).ne').2 hd p
  rw [Nat.factorization_factorial_mul hp] at he
  omega

lemma shifted_bound {h M B L n j p : ℕ} (hh : 19 ≤ h) (hj : j < M)
    (hL : M + h + 2 * (M + h) * (M * B) ≤ L) (hm : L ≤ n + j)
    (hp : p.Prime) (hph : h < p)
    (hw : (n + j).descFactorial L ∣ (n + j).centralBinom)
    (avoid : p ≤ 2 * (M + h) → ∀ s : ℕ, s < M →
      (2 * (n + j) - (2 * s + 1)).factorization p ≤ B) :
    (n.descFactorial h).factorization p ≤ n.centralBinom.factorization p := by
  by_cases hit : p ∣ n.descFactorial h
  · let O := ∏ t ∈ range j, (2 * (n + t) + 1)
    let A := (n - h).descFactorial (L - (j + h))
    have hn : h ≤ n := by omega
    have hA : A ≠ 0 := (Nat.descFactorial_pos.mpr (by omega : L - (j + h) ≤ n - h)).ne'
    have hO : O ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
    have hD : n.descFactorial h ≠ 0 := (Nat.descFactorial_pos.mpr hn).ne'
    have hJ : (n + j).descFactorial j ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
    have hsplit : (n + j).descFactorial L = (A * n.descFactorial h) *
        (n + j).descFactorial j := window_split n j h L (by omega)
    have he := (Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr hm).ne'
      (Nat.centralBinom_ne_zero _)).2 hw p
    rw [hsplit, Nat.factorization_mul (mul_ne_zero hA hD) hJ, Nat.factorization_mul hA hD] at he
    simp only [Finsupp.add_apply] at he
    have hshift : (n + j).centralBinom * (n + j).descFactorial j =
        2 ^ j * O * n.centralBinom := window_shift n j
    have hval := congrArg (fun z : ℕ => z.factorization p) hshift
    change ((n + j).centralBinom * (n + j).descFactorial j).factorization p =
      (2 ^ j * O * n.centralBinom).factorization p at hval
    have hpow : (2 : ℕ) ^ j ≠ 0 := pow_ne_zero _ (by decide)
    rw [Nat.factorization_mul (Nat.centralBinom_ne_zero _) hJ,
      Nat.factorization_mul (mul_ne_zero hpow hO) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul hpow hO] at hval
    have noTwo : ¬ p ∣ 2 ^ j := by
      intro hpowdiv
      have htwo := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpowdiv)
      omega
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd noTwo, zero_add] at hval
    have hcost : O.factorization p ≤ A.factorization p := by
      by_cases hsmall : p ≤ 2 * (M + h)
      · have hc : O.factorization p ≤ M * B := small_cost n j M B p hj (avoid hsmall)
        apply hc.trans
        apply tail_capacity _ _ p (M * B) hp
        · have hmul := Nat.mul_le_mul_right (M * B) hsmall
          omega
        · omega
      · have hfree := far_cost n j h M p hn hj hp (by omega) hit
        exact (Nat.factorization_eq_zero_of_not_dvd hfree).le.trans (Nat.zero_le _)
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2.H3 := by
  intro extend avoid _ _ k hk hw
  obtain ⟨a, ha⟩ := hw
  have hd18 : a.descFactorial 18 ∣ a.descFactorial (k + 1) := by
    rw [← Nat.descFactorial_mul_descFactorial (n := a) (k := 18) (m := k + 1) (by omega)]
    exact dvd_mul_left _ _
  have supply := extend ⟨a, hd18.trans ha⟩
  let h := k + 2
  let M := h.factorial * ∏ p ∈ (Ioc (h / 2) h).filter Nat.Prime, p
  have hh : 19 ≤ h := by dsimp [h]; omega
  have hM : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos h.factorial_pos (Finset.prod_pos fun p hp =>
      ((Finset.mem_filter.mp hp).2).pos)
  obtain ⟨B, ample⟩ := avoid supply h hh
  change ∀ T : ℕ, ∃ L m : ℕ, T ≤ L ∧ L ≤ m ∧ m.descFactorial L ∣ m.centralBinom ∧
    ∀ p : ℕ, p.Prime → h < p → p ≤ 2 * (M + h) → ∀ s : ℕ, s < M →
      (2 * m - (2 * s + 1)).factorization p ≤ B at ample
  obtain ⟨L, m, hL, hm, hw, havoid⟩ := ample (M + h + 2 * (M + h) * (M * B))
  let j := (m + 1) % M
  have hj : j < M := Nat.mod_lt _ hM
  let n := m - j
  have hnj : n + j = m := by dsimp [n]; omega
  have hn : h ≤ n := by omega
  have halign : M ∣ n + 1 := by
    have hdiv := Nat.mod_add_div (m + 1) M
    change j + M * ((m + 1) / M) = m + 1 at hdiv
    exact ⟨(m + 1) / M, by omega⟩
  refine ⟨n, hn, halign, ?_⟩
  intro p hp hph
  apply shifted_bound (h := h) (M := M) (B := B) (L := L) (n := n) (j := j) (p := p)
    hh hj (by omega) (by omega) hp hph
  · simpa only [hnj] using hw
  · intro hsmall s hs
    simpa only [hnj] using havoid p hp hph hsmall s hs

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2_H3_R3
