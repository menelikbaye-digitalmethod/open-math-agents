import OMAStatements.S_oeis_a093456
import Mathlib

namespace OMA.A093456Disproof

open OMA.S_oeis_a093456

/-- Triangular number `T(k) = k * (k + 1) / 2`. -/
private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  have h2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  rw [h1]
  omega

private lemma tri_strictMono : StrictMono tri := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [tri_succ]; omega

private lemma tri_prev (k : ℕ) (hk : 1 ≤ k) : k * (k - 1) / 2 = tri (k - 1) := by
  unfold tri
  rw [Nat.sub_add_cancel hk, mul_comm]

/-- For every `x >= 1`, there exists `k >= 1` such that `tri (k - 1) < x ≤ tri k`. -/
private lemma exists_tri_block (x : ℕ) (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ tri (k - 1) < x ∧ x ≤ tri k := by
  have hex : ∃ k : ℕ, x ≤ tri k := ⟨x, by
    unfold tri
    have h2 : 2 * x ≤ x * (x + 1) := by nlinarith
    omega⟩
  classical
  let k := Nat.find hex
  have hk_le : x ≤ tri k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_le
    simp [tri] at hk_le
    omega
  have hk_lt : tri (k - 1) < x := by
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    omega
  exact ⟨k, hk_pos, hk_lt, hk_le⟩

/-- For any prime `p >= 23`, if `2 * p` lies in block `k`, then `a093456 k` does not divide
`a093456 (k + 1)`. -/
private lemma not_dvd_of_prime {p k : ℕ} (hp : Nat.Prime p) (hp23 : 23 ≤ p)
    (hk1 : 1 ≤ k) (hlo : tri (k - 1) < 2 * p) (hhi : 2 * p ≤ tri k) :
    ¬ (a093456 k ∣ a093456 (k + 1)) := by
  have hcomp : IsComposite (2 * p) := by
    refine ⟨by omega, ?_⟩
    intro hpr
    rcases (Nat.dvd_prime hpr).mp (dvd_mul_right 2 p) with h | h <;> omega
  have hmem : 2 * p ∈ (Finset.Icc (k * (k - 1) / 2 + 1) (k * (k + 1) / 2)).filter IsComposite := by
    rw [Finset.mem_filter, Finset.mem_Icc, tri_prev k hk1]
    exact ⟨⟨by omega, hhi⟩, hcomp⟩
  have h2p_dvd : 2 * p ∣ a093456 k := by
    unfold a093456
    exact Finset.dvd_prod_of_mem _ hmem
  have hp_dvd : p ∣ a093456 k := dvd_trans (dvd_mul_left p 2) h2p_dvd
  -- Show 2 * k + 1 < p, hence every element of block (k + 1) lies strictly between 2*p and 3*p.
  have h2k_lt_p : 2 * k + 1 < p := by
    by_contra hge
    have hk_ge : p ≤ 2 * k + 1 := by omega
    have htri_lb : 2 * tri (k - 1) = k * (k - 1) := by
      unfold tri
      rw [Nat.sub_add_cancel hk1, mul_comm (k - 1) k]
      have hd : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
      omega
    have h4p : k * (k - 1) < 4 * p := by omega
    have hsub : k = (k - 1) + 1 := by omega
    have h4k : 4 * (k * (k - 1)) < 16 * p := by omega
    nlinarith
  have hp_not_dvd : ¬ (p ∣ a093456 (k + 1)) := by
    unfold a093456
    rw [Prime.dvd_finsetProd_iff hp.prime]
    push Not
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hlo' : (k + 1) * k / 2 = tri k := by
      unfold tri; rw [mul_comm]
    have hhi' : (k + 1) * (k + 2) / 2 = tri (k + 1) := rfl
    rw [Nat.add_sub_cancel, hlo', hhi', tri_succ] at hm
    have hgt2p : 2 * p < m := by omega
    have htri_k : tri k = tri (k - 1) + k := by
      have := tri_succ (k - 1)
      rwa [Nat.sub_add_cancel hk1] at this
    have hlt3p : m < 3 * p := by omega
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    have : q ≤ 2 ∨ 3 ≤ q := by omega
    rcases this with hle | hge <;> nlinarith
  intro hdvd
  exact hp_not_dvd (dvd_trans hp_dvd hdvd)

theorem refute : ¬ ({n : ℕ | 2 ≤ n ∧ ¬ (a093456 (n - 1) ∣ a093456 n)}.Finite) := by
  intro hfin
  have hbdd : BddAbove {n : ℕ | 2 ≤ n ∧ ¬ (a093456 (n - 1) ∣ a093456 n)} := hfin.bddAbove
  rcases hbdd with ⟨M, hM⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 23 (M * M + 1))
  have hp23 : 23 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hpM : M * M + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
  obtain ⟨k, hk1, hlo, hhi⟩ := exists_tri_block (2 * p) (by omega)
  have hnot := not_dvd_of_prime hp_prime hp23 hk1 hlo hhi
  have hmem : k + 1 ∈ {n : ℕ | 2 ≤ n ∧ ¬ (a093456 (n - 1) ∣ a093456 n)} := by
    simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel]
    exact ⟨by omega, hnot⟩
  have hle : k + 1 ≤ M := hM hmem
  have htri_ub : 2 * tri k = k * (k + 1) := by
    unfold tri
    have hd : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    omega
  nlinarith

end OMA.A093456Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a093456.main) :=
  OMA.A093456Disproof.refute
