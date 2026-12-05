import OMAStatements.S_arxiv_2603_13802
import Mathlib

namespace OMA.S_arxiv_2603_13802

private theorem w_main : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F % 3 = 2 →
    ∀ (D : Polynomial F), 1 ≤ D.natDegree →
    ∀ g : Polynomial F, Irreducible g → g ∣ 4 + 27 * D ^ 2 → Even g.natDegree := by
  intro p hp hp5 F _ _ _ hcard D _ g hg hdvd
  have : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdiv
    omega
  have h3 : (3 : K) ≠ 0 := by
    intro h
    have hdiv : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdiv
    omega
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  obtain ⟨qpoly, hqpoly⟩ := hdvd
  have hzero : Polynomial.aeval α (4 + 27 * D ^ 2) = 0 := by
    rw [hqpoly, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  simp only [map_add, map_mul, map_pow, map_ofNat] at hzero
  set dval : K := Polynomial.aeval α D
  set s : K := 9 * dval / 2
  have hs2 : 2 * s = 9 * dval := mul_div_cancel₀ _ h2
  have hs : s ^ 2 = -3 := by
    have hsq : (2 * s) ^ 2 = (9 * dval) ^ 2 := by rw [hs2]
    have h1 : 4 * (s ^ 2 + 3) = 0 := by linear_combination hsq + 3 * hzero
    rcases mul_eq_zero.mp h1 with h4z | h0
    · exact absurd h4z h4
    · exact eq_neg_of_add_eq_zero_left h0
  set ω : K := (-1 + s) / 2
  have hω_mul : 2 * ω = -1 + s := mul_div_cancel₀ _ h2
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have hsq : (2 * ω + 1) ^ 2 = s ^ 2 := by rw [hω_mul]; ring
    rw [hs] at hsq
    have h1 : 4 * (ω ^ 2 + ω + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp h1 with h4z | h0
    · exact absurd h4z h4
    · exact h0
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω2
  have hω_ne1 : ω ≠ 1 := by
    intro h
    rw [h] at hω2
    norm_num at hω2
    exact h3 hω2
  have hω_ne0 : ω ≠ 0 := by
    intro h
    rw [h] at hω3
    norm_num at hω3
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  let : Fintype K := Fintype.ofEquiv (Fin pb.dim → F) pb.basis.equivFun.symm
  have hcardK : Fintype.card K = Fintype.card F ^ g.natDegree := by
    have h1 : Fintype.card K = Fintype.card (Fin pb.dim → F) :=
      Fintype.card_congr pb.basis.equivFun
    rw [h1, Fintype.card_fun, Fintype.card_fin]
    simp [pb]
  let u : Kˣ := Units.mk0 ω hω_ne0
  have hu3 : u ^ 3 = 1 := by
    ext
    simp [u, hω3]
  have hu_ne1 : u ≠ 1 := by
    intro h
    apply hω_ne1
    simpa [u] using congrArg Units.val h
  have hord_dvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h
    exact hu_ne1 (orderOf_eq_one_iff.mp h)
  have hord : orderOf u = 3 := by
    rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hord_dvd) with h1 | h3'
    · exact absurd h1 hord_ne1
    · exact h3'
  have h3_dvd : 3 ∣ Fintype.card K - 1 := by
    rw [← hord, ← Fintype.card_units]
    exact orderOf_dvd_card
  rw [hcardK] at h3_dvd
  have hq_pos : 1 ≤ Fintype.card F ^ g.natDegree :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hpow_mod : (Fintype.card F ^ g.natDegree) % 3 = 1 := by
    omega
  by_contra hnot
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot
  have hodd_mod : ∀ m : ℕ, (Fintype.card F ^ (2 * m + 1)) % 3 = 2 := by
    intro m
    induction m with
    | zero => simpa using hcard
    | succ m ih =>
      have hstep : Fintype.card F ^ (2 * (m + 1) + 1) =
          Fintype.card F ^ (2 * m + 1) * (Fintype.card F * Fintype.card F) := by ring
      rw [hstep, Nat.mul_mod, ih, Nat.mul_mod (Fintype.card F), hcard]
  rw [hk, hodd_mod k] at hpow_mod
  omega

end OMA.S_arxiv_2603_13802

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13802.main := OMA.S_arxiv_2603_13802.w_main
