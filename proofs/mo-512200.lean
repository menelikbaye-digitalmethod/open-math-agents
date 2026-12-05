/-
Copyright 2026 The Open Math Agents Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math Agents
-/
import OMAStatements.S_mo_512200

namespace OMA.P_mo_512200

open OMA.S_mo_512200

section ValuationSubringAlgebraic

private lemma mem_of_mem_nonunits {L : Type*} [Field L]
    (V : ValuationSubring L) {a : L} (ha : a ∈ V.nonunits) : a ∈ V := by
  rw [ValuationSubring.mem_nonunits_iff] at ha
  exact (V.valuation_le_one_iff a).mp ha.le

private lemma mul_mem_nonunits_of_mem_of_mem_nonunits {L : Type*} [Field L]
    (V : ValuationSubring L) {a b : L} (ha : a ∈ V) (hb : b ∈ V.nonunits) :
    a * b ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_mul]
  rw [ValuationSubring.mem_nonunits_iff] at hb
  have hle : V.valuation a ≤ 1 := (V.valuation_le_one_iff a).mpr ha
  calc V.valuation a * V.valuation b
      ≤ 1 * V.valuation b := mul_le_mul_of_nonneg_right hle zero_le
    _ = V.valuation b := one_mul _
    _ < 1 := hb

private lemma pow_mem_nonunits {L : Type*} [Field L]
    (V : ValuationSubring L) {a : L} (ha : a ∈ V.nonunits) {m : ℕ} (hm : 0 < m) :
    a ^ m ∈ V.nonunits := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ]
  exact mul_mem_nonunits_of_mem_of_mem_nonunits V (pow_mem (mem_of_mem_nonunits V ha) m') ha

private lemma eq_of_le_of_comap_eq {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {A B : ValuationSubring E}
    (hAB : A ≤ B) (hcomap : A.comap (algebraMap K E) = B.comap (algebraMap K E)) :
    A = B := by
  classical
  refine le_antisymm hAB ?_
  intro y hyB
  by_contra hyA
  have hyinv : y⁻¹ ∈ A.nonunits := by
    rw [ValuationSubring.inv_mem_nonunits_iff]
    exact Or.inr hyA
  have hy_ne : y ≠ 0 := fun h0 => hyA (h0 ▸ A.zero_mem)
  have hyinv_ne : y⁻¹ ≠ 0 := inv_ne_zero hy_ne
  let y1 := y⁻¹
  have hy1_non : y1 ∈ A.nonunits := hyinv
  have hy1_not_B : y1 ∉ B.nonunits := by
    intro h
    rw [ValuationSubring.mem_nonunits_iff_or] at h
    rcases h with h0 | hnot
    · exact hyinv_ne h0
    · apply hnot
      rw [show y1⁻¹ = y by simp [y1]]
      exact hyB
  have hint : IsIntegral K y1 := Algebra.IsIntegral.isIntegral y1
  let p := minpoly K y1
  have hp_ne : p ≠ 0 := minpoly.ne_zero hint
  let V0 := A.comap (algebraMap K E)
  have hp_eval : Polynomial.aeval y1 p = 0 := minpoly.aeval K y1
  let S : Finset ℕ := Finset.range (p.natDegree + 1)
  have hS_ne : ∃ i ∈ S, p.coeff i ≠ 0 := by
    refine ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    change p.leadingCoeff ≠ 0
    rw [(minpoly.monic hint).leadingCoeff]
    exact one_ne_zero
  -- Pick k minimizing the valuation in V0 among nonzero coefficients of p (i.e., maximal V0-valuation)
  -- Since V0.valuation is linear ordered, maximize V0.valuation (p.coeff i) over S!
  have hS_nonempty : S.Nonempty := ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  obtain ⟨k0, hk0S, hk0max⟩ := Finset.exists_max_image S (fun i => V0.valuation (p.coeff i)) hS_nonempty
  have hk0_val_ne : V0.valuation (p.coeff k0) ≠ 0 := by
    obtain ⟨i, hiS, hi0⟩ := hS_ne
    have hle : V0.valuation (p.coeff i) ≤ V0.valuation (p.coeff k0) := hk0max i hiS
    intro h0
    rw [h0, le_zero_iff] at hle
    exact hi0 ((V0.valuation.zero_iff).mp hle)
  have hk0_ne : p.coeff k0 ≠ 0 := fun h => hk0_val_ne (by simp [h])
  let b : ℕ → K := fun i => p.coeff i / p.coeff k0
  have hb_mem : ∀ i ∈ S, b i ∈ V0 := by
    intro i hi
    rw [← ValuationSubring.valuation_le_one_iff]
    simp only [b, map_div₀]
    exact div_le_one_of_le₀ (hk0max i hi) zero_le
  -- Pick the smallest index k ∈ S such that b k ∉ V0.nonunits (i.e., V0.valuation (b k) = 1)
  let T := S.filter (fun i => b i ∉ V0.nonunits)
  have hk0_mem_T : k0 ∈ T := by
    refine Finset.mem_filter.mpr ⟨hk0S, ?_⟩
    simp only [b, div_self hk0_ne, ValuationSubring.mem_nonunits_iff, map_one, lt_self_iff_false,
      not_false_eq_true]
  let k := T.min' ⟨k0, hk0_mem_T⟩
  have hk_mem_T : k ∈ T := Finset.min'_mem T ⟨k0, hk0_mem_T⟩
  have hkS : k ∈ S := (Finset.mem_filter.mp hk_mem_T).1
  have hk_unit : b k ∉ V0.nonunits := (Finset.mem_filter.mp hk_mem_T).2
  have hb_lt_non : ∀ i ∈ S, i < k → b i ∈ V0.nonunits := by
    intro i hi hil
    by_contra hnot
    have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hi, hnot⟩
    have hle := Finset.min'_le T i hiT
    omega
  -- Divide ∑ i ∈ S, algebraMap K E (b i) * y1 ^ i = 0 by y1 ^ k:
  have hsum_b : ∑ i ∈ S, algebraMap K E (b i) * y1 ^ i = 0 := by
    have h1 : ∀ i ∈ S, algebraMap K E (b i) * y1 ^ i =
        (algebraMap K E (p.coeff k0))⁻¹ * (algebraMap K E (p.coeff i) * y1 ^ i) := by
      intro i _
      simp only [b]
      rw [map_div₀, div_eq_inv_mul]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hp_sum : ∑ i ∈ S, algebraMap K E (p.coeff i) * y1 ^ i = 0 := by
      have h2 : ∑ i ∈ S, algebraMap K E (p.coeff i) * y1 ^ i = Polynomial.aeval y1 p := by
        rw [Polynomial.aeval_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Algebra.smul_def]
      rw [h2]
      exact hp_eval
    rw [hp_sum, mul_zero]
  have hsum_div : ∑ i ∈ S, algebraMap K E (b i) * y1 ^ ((i : ℤ) - k) = 0 := by
    have h1 : ∀ i ∈ S, algebraMap K E (b i) * y1 ^ ((i : ℤ) - k) =
        (y1 ^ (k : ℤ))⁻¹ * (algebraMap K E (b i) * y1 ^ i) := by
      intro i _
      rw [zpow_sub₀ hyinv_ne, zpow_natCast, zpow_natCast]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum_b, mul_zero]
  have hy1_B_unit : y1⁻¹ ∈ B := by
    rw [show y1⁻¹ = y by simp [y1]]
    exact hyB
  have hterm_A_non : ∀ i ∈ S, i ≠ k → algebraMap K E (b i) * y1 ^ ((i : ℤ) - k) ∈ A.nonunits := by
    intro i hi hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- i < k: b i ∈ V0.nonunits ⊆ B.nonunits, y1 ^ (i - k) = (y1⁻¹) ^ (k - i) ∈ B
      have hbi_B : algebraMap K E (b i) ∈ B.nonunits := by
        have hbi_V0 := hb_lt_non i hi hlt
        dsimp only [V0] at hbi_V0
        rw [hcomap] at hbi_V0
        have hbi_ne : algebraMap K E (b i) = 0 ∨ (algebraMap K E (b i))⁻¹ ∉ B := by
          rw [ValuationSubring.mem_nonunits_iff_or] at hbi_V0
          rcases hbi_V0 with h0 | hnot
          · exact Or.inl (by simp [h0])
          · right; intro hm; apply hnot
            rw [ValuationSubring.mem_comap, map_inv₀]
            exact hm
        rw [ValuationSubring.mem_nonunits_iff_or]
        exact hbi_ne
      have hy_pow_B : y1 ^ ((i : ℤ) - k) ∈ B := by
        have hsub : (i : ℤ) - k = -((k - i : ℕ) : ℤ) := by omega
        rw [hsub, zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_mem hy1_B_unit (k - i)
      have hprod_B : algebraMap K E (b i) * y1 ^ ((i : ℤ) - k) ∈ B.nonunits := by
        rw [mul_comm]
        exact mul_mem_nonunits_of_mem_of_mem_nonunits B hy_pow_B hbi_B
      exact ValuationSubring.nonunits_le_nonunits.mpr hAB hprod_B
    · -- i > k: b i ∈ V0 ⊆ A, y1 ^ (i - k) = y1 ^ (i - k) ∈ A.nonunits
      have hbi_A : algebraMap K E (b i) ∈ A := hb_mem i hi
      have hy_pow_A : y1 ^ ((i : ℤ) - k) ∈ A.nonunits := by
        have hsub : (i : ℤ) - k = ((i - k : ℕ) : ℤ) := by omega
        have hpos : 0 < i - k := by omega
        rw [hsub, zpow_natCast]
        exact pow_mem_nonunits A hy1_non hpos
      exact mul_mem_nonunits_of_mem_of_mem_nonunits A hbi_A hy_pow_A
  have hrest_non : ∑ i ∈ S.erase k, algebraMap K E (b i) * y1 ^ ((i : ℤ) - k) ∈ A.nonunits :=
    sum_mem (fun i hi => hterm_A_non i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
  have hbk_eq : algebraMap K E (b k) =
      - ∑ i ∈ S.erase k, algebraMap K E (b i) * y1 ^ ((i : ℤ) - k) := by
    have hsplit := Finset.add_sum_erase S (fun i => algebraMap K E (b i) * y1 ^ ((i : ℤ) - k)) hkS
    rw [sub_self, zpow_zero, mul_one] at hsplit
    rw [← hsplit] at hsum_div
    exact eq_neg_of_add_eq_zero_left hsum_div
  have hbk_non : algebraMap K E (b k) ∈ A.nonunits := by
    rw [hbk_eq]
    exact neg_mem hrest_non
  apply hk_unit
  rw [ValuationSubring.mem_nonunits_iff_or] at hbk_non ⊢
  rcases hbk_non with h0 | hnot
  · left
    exact (algebraMap K E).injective (by simpa using h0)
  · right
    intro hm
    apply hnot
    rw [← map_inv₀]
    exact hm

end ValuationSubringAlgebraic

section FiniteValuationSubringIntersection

private lemma prime_geom_sum_ne_zero {F : Type*} [CommRing F] [IsDomain F] (a : F) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hchar : ringChar F < ℓ) (hord : orderOf a < ℓ) :
    ∑ m ∈ Finset.range ℓ, a ^ m ≠ 0 := by
  by_cases ha1 : a = 1
  · subst ha1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    intro h0
    obtain ⟨p, hp⟩ := CharP.exists F
    have hpc : p = ringChar F := (ringChar.eq_iff.mpr hp).symm
    rw [CharP.cast_eq_zero_iff F p ℓ] at h0
    by_cases hp0 : p = 0
    · subst hp0
      rw [zero_dvd_iff] at h0
      exact hℓ.ne_zero h0
    · have hp1 : p ≠ 1 := by
        intro h1
        subst h1
        have h10 : (1 : F) = 0 := by
          have h := (CharP.cast_eq_zero_iff F 1 1).mpr (dvd_refl 1)
          rwa [Nat.cast_one] at h
        exact one_ne_zero h10
      rcases hℓ.eq_one_or_self_of_dvd p h0 with rfl | rfl
      · exact hp1 rfl
      · rw [← hpc] at hchar
        exact (lt_self_iff_false p).mp hchar
  · intro hsum
    have hpow : a ^ ℓ = 1 := by
      have hmul := geom_sum_mul a ℓ
      rw [hsum, zero_mul] at hmul
      exact eq_of_sub_eq_zero hmul.symm
    have hdvd : orderOf a ∣ ℓ := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have hne1 : orderOf a ≠ 1 := by
      intro h1
      rw [orderOf_eq_one_iff] at h1
      exact ha1 h1
    rcases hℓ.eq_one_or_self_of_dvd (orderOf a) hdvd with h1 | heq
    · exact hne1 h1
    · omega

private lemma exists_coprime_sep_element {L : Type*} [Field L] {ι : Type*} [Fintype ι]
    (V : ι → ValuationSubring L) {i j : ι} (hij1 : ¬ V i ≤ V j) (hij2 : ¬ V j ≤ V i) :
    ∃ y : L, (∀ k, y ∈ V k) ∧ (1 - y ∈ (V i).nonunits) ∧ (y ∈ (V j).nonunits) := by
  classical
  have ha : ∃ a ∈ V i, a ∉ V j := SetLike.not_le_iff_exists.mp hij1
  have hb : ∃ b ∈ V j, b ∉ V i := SetLike.not_le_iff_exists.mp hij2
  obtain ⟨a, hai, haj⟩ := ha
  obtain ⟨b, hbj, hbi⟩ := hb
  have hainv : a⁻¹ ∈ (V j).nonunits := by
    rw [ValuationSubring.inv_mem_nonunits_iff]
    exact Or.inr haj
  have hbinv : b⁻¹ ∈ (V i).nonunits := by
    rw [ValuationSubring.inv_mem_nonunits_iff]
    exact Or.inr hbi
  let x : L := a * b⁻¹
  have hxi : x ∈ (V i).nonunits := mul_mem_nonunits_of_mem_of_mem_nonunits (V i) hai hbinv
  have hxj : x⁻¹ ∈ (V j).nonunits := by
    have hxeq : x⁻¹ = b * a⁻¹ := by simp [x]
    rw [hxeq]
    exact mul_mem_nonunits_of_mem_of_mem_nonunits (V j) hbj hainv
  have hx_not_j : x ∉ V j := by
    intro hxj_mem
    have h1 : x * x⁻¹ ∈ (V j).nonunits := mul_mem_nonunits_of_mem_of_mem_nonunits (V j) hxj_mem hxj
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, inv_zero] at hxj
      have hxi0 : a = 0 ∨ b = 0 := by simpa [x] using hx0
      rcases hxi0 with rfl | rfl
      · exact haj (V j).zero_mem
      · exact hbi (V i).zero_mem
    rw [mul_inv_cancel₀ hx_ne, ValuationSubring.mem_nonunits_iff, map_one] at h1
    exact (lt_irrefl (1 : _)) h1
  let bad : ι → ℕ := fun k =>
    if hx : x ∈ V k then
      let q : (V k) →+* (V k) ⧸ IsLocalRing.maximalIdeal (V k) := Ideal.Quotient.mk _
      ringChar ((V k) ⧸ IsLocalRing.maximalIdeal (V k)) + orderOf (q ⟨x, hx⟩)
    else 0
  let N := 3 + Finset.univ.sup bad
  obtain ⟨ℓ, hNℓ, hℓ⟩ := Nat.exists_infinite_primes N
  have hℓ3 : 3 ≤ ℓ := le_trans (Nat.le_add_right 3 _) hNℓ
  let P : L := ∑ m ∈ Finset.range ℓ, x ^ m
  have hP_non : ∀ k, (hx : x ∈ V k) → (⟨P, sum_mem (fun m _ => pow_mem hx m)⟩ : V k) ∉
      IsLocalRing.maximalIdeal (V k) := by
    intro k hx hmem
    let q : (V k) →+* (V k) ⧸ IsLocalRing.maximalIdeal (V k) := Ideal.Quotient.mk _
    have hq0 : q ⟨P, sum_mem (fun m _ => pow_mem hx m)⟩ = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    have hPsum : q ⟨P, sum_mem (fun m _ => pow_mem hx m)⟩ =
        ∑ m ∈ Finset.range ℓ, (q ⟨x, hx⟩) ^ m := by
      have hsub : (⟨P, sum_mem (fun m _ => pow_mem hx m)⟩ : V k) =
          ∑ m ∈ Finset.range ℓ, (⟨x, hx⟩ : V k) ^ m := by
        ext; simp [P]
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl (fun m _ => map_pow _ _ _)
    rw [hPsum] at hq0
    have hbad : bad k < ℓ := by
      have hle : bad k ≤ Finset.univ.sup bad := Finset.le_sup (Finset.mem_univ k)
      omega
    have hchar : ringChar ((V k) ⧸ IsLocalRing.maximalIdeal (V k)) < ℓ := by
      have : bad k = ringChar ((V k) ⧸ IsLocalRing.maximalIdeal (V k)) + orderOf (q ⟨x, hx⟩) := by
        simp only [bad, q, dif_pos hx]
      omega
    have hord : orderOf (q ⟨x, hx⟩) < ℓ := by
      have : bad k = ringChar ((V k) ⧸ IsLocalRing.maximalIdeal (V k)) + orderOf (q ⟨x, hx⟩) := by
        simp only [bad, q, dif_pos hx]
      omega
    exact prime_geom_sum_ne_zero (q ⟨x, hx⟩) ℓ hℓ hchar hord hq0
  have hP_unit : ∀ k, (hx : x ∈ V k) → P ∈ V k ∧ P⁻¹ ∈ V k := by
    intro k hx
    have hPk : P ∈ V k := sum_mem (fun m _ => pow_mem hx m)
    refine ⟨hPk, ?_⟩
    have hnot := hP_non k hx
    have hnot_non : P ∉ (V k).nonunits := by
      intro hnon
      apply hnot
      exact (ValuationSubring.coe_mem_nonunits_iff).mp hnon
    rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hnot_non
    exact hnot_non.2
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hnot := hP_non i (mem_of_mem_nonunits (V i) hxi)
    apply hnot
    have h0 : (⟨P, sum_mem (fun m _ => pow_mem (mem_of_mem_nonunits (V i) hxi) m)⟩ : V i) = 0 := by
      ext; exact hP0
    rw [h0]
    exact Ideal.zero_mem _
  let y : L := P⁻¹
  refine ⟨y, ?_, ?_, ?_⟩
  · intro k
    by_cases hx : x ∈ V k
    · exact (hP_unit k hx).2
    · have hxinv : x⁻¹ ∈ (V k).nonunits := by
        rw [ValuationSubring.inv_mem_nonunits_iff]
        exact Or.inr hx
      have hx_ne : x ≠ 0 := fun h0 => hx (h0 ▸ (V k).zero_mem)
      let Q : L := ∑ m ∈ Finset.range ℓ, (x⁻¹) ^ m
      have hQ_mem : Q ∈ V k := sum_mem (fun m _ => pow_mem (mem_of_mem_nonunits (V k) hxinv) m)
      have hQ_non : Q - 1 ∈ (V k).nonunits := by
        have hQ_eq : Q - 1 = ∑ m ∈ Finset.Ico 1 ℓ, (x⁻¹) ^ m := by
          have hpos : 0 < ℓ := by omega
          have h1 := Finset.sum_eq_sum_Ico_succ_bot hpos (fun m => (x⁻¹) ^ m)
          rw [← Finset.range_eq_Ico, pow_zero] at h1
          change Q = 1 + ∑ m ∈ Finset.Ico 1 ℓ, (x⁻¹) ^ m at h1
          exact (eq_sub_iff_add_eq'.mpr h1.symm).symm
        rw [hQ_eq]
        refine sum_mem (fun m hm => ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        exact pow_mem_nonunits (V k) hxinv (by omega)
      have hQ_unit : Q ∉ (V k).nonunits := by
        intro hQn
        have h1 : (1 : L) ∈ (V k).nonunits := by
          rw [show (1 : L) = Q - (Q - 1) by ring]
          exact sub_mem hQn hQ_non
        rw [ValuationSubring.mem_nonunits_iff, map_one] at h1
        exact (lt_irrefl (1 : _)) h1
      have hQinv : Q⁻¹ ∈ V k := by
        rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hQ_unit
        exact hQ_unit.2
      have hP_eq : P = x ^ (ℓ - 1) * Q := by
        have h1 : x ^ (ℓ - 1) * Q = ∑ m ∈ Finset.range ℓ, x ^ (ℓ - 1) * (x⁻¹) ^ m := by
          simp only [Q, Finset.mul_sum]
        rw [h1]
        have hrev : ∑ m ∈ Finset.range ℓ, x ^ (ℓ - 1) * (x⁻¹) ^ m =
            ∑ m ∈ Finset.range ℓ, x ^ (ℓ - 1 - m) := by
          refine Finset.sum_congr rfl (fun m hm => ?_)
          have hmle : m ≤ ℓ - 1 := by
            have := Finset.mem_range.mp hm
            omega
          conv_lhs => rw [show ℓ - 1 = (ℓ - 1 - m) + m by omega, pow_add, mul_assoc, ← mul_pow,
            mul_inv_cancel₀ hx_ne, one_pow, mul_one]
        rw [hrev]
        have hbij : ∑ m ∈ Finset.range ℓ, x ^ (ℓ - 1 - m) = ∑ m ∈ Finset.range ℓ, x ^ m :=
          Finset.sum_range_reflect (fun m => x ^ m) ℓ
        exact hbij.symm
      have hy_eq : y = (x⁻¹) ^ (ℓ - 1) * Q⁻¹ := by
        simp only [y, hP_eq, mul_inv, ← inv_pow]
      rw [hy_eq]
      exact mul_mem (pow_mem (mem_of_mem_nonunits (V k) hxinv) (ℓ - 1)) hQinv
  · -- 1 - y ∈ (V i).nonunits
    have hy_mem : y ∈ V i := (hP_unit i (mem_of_mem_nonunits (V i) hxi)).2
    have hP_sub_one : P - 1 ∈ (V i).nonunits := by
      have hP_eq : P - 1 = ∑ m ∈ Finset.Ico 1 ℓ, x ^ m := by
        have hpos : 0 < ℓ := by omega
        have h1 := Finset.sum_eq_sum_Ico_succ_bot hpos (fun m => x ^ m)
        rw [← Finset.range_eq_Ico, pow_zero] at h1
        change P = 1 + ∑ m ∈ Finset.Ico 1 ℓ, x ^ m at h1
        exact (eq_sub_iff_add_eq'.mpr h1.symm).symm
      rw [hP_eq]
      refine sum_mem (fun m hm => ?_)
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      exact pow_mem_nonunits (V i) hxi (by omega)
    have h1y : 1 - y = (P - 1) * y := by
      simp only [y]
      rw [sub_mul, mul_inv_cancel₀ hP_ne, one_mul]
    rw [h1y, mul_comm]
    exact mul_mem_nonunits_of_mem_of_mem_nonunits (V i) hy_mem hP_sub_one
  · -- y ∈ (V j).nonunits
    have hxinv : x⁻¹ ∈ (V j).nonunits := hxj
    have hx_ne : x ≠ 0 := fun h0 => hx_not_j (h0 ▸ (V j).zero_mem)
    let Q : L := ∑ m ∈ Finset.range ℓ, (x⁻¹) ^ m
    have hQ_mem : Q ∈ V j := sum_mem (fun m _ => pow_mem (mem_of_mem_nonunits (V j) hxinv) m)
    have hQ_non : Q - 1 ∈ (V j).nonunits := by
      have hQ_eq : Q - 1 = ∑ m ∈ Finset.Ico 1 ℓ, (x⁻¹) ^ m := by
        have hpos : 0 < ℓ := by omega
        have h1 := Finset.sum_eq_sum_Ico_succ_bot hpos (fun m => (x⁻¹) ^ m)
        rw [← Finset.range_eq_Ico, pow_zero] at h1
        change Q = 1 + ∑ m ∈ Finset.Ico 1 ℓ, (x⁻¹) ^ m at h1
        exact (eq_sub_iff_add_eq'.mpr h1.symm).symm
      rw [hQ_eq]
      refine sum_mem (fun m hm => ?_)
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      exact pow_mem_nonunits (V j) hxinv (by omega)
    have hQ_unit : Q ∉ (V j).nonunits := by
      intro hQn
      have h1 : (1 : L) ∈ (V j).nonunits := by
        rw [show (1 : L) = Q - (Q - 1) by ring]
        exact sub_mem hQn hQ_non
      rw [ValuationSubring.mem_nonunits_iff, map_one] at h1
      exact (lt_irrefl (1 : _)) h1
    have hQinv : Q⁻¹ ∈ V j := by
      rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hQ_unit
      exact hQ_unit.2
    have hP_eq : P = x ^ (ℓ - 1) * Q := by
      have h1 : x ^ (ℓ - 1) * Q = ∑ m ∈ Finset.range ℓ, x ^ (ℓ - 1) * (x⁻¹) ^ m := by
        simp only [Q, Finset.mul_sum]
      rw [h1]
      have hrev : ∑ m ∈ Finset.range ℓ, x ^ (ℓ - 1) * (x⁻¹) ^ m =
          ∑ m ∈ Finset.range ℓ, x ^ (ℓ - 1 - m) := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hmle : m ≤ ℓ - 1 := by
          have := Finset.mem_range.mp hm
          omega
        conv_lhs => rw [show ℓ - 1 = (ℓ - 1 - m) + m by omega, pow_add, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hx_ne, one_pow, mul_one]
      rw [hrev]
      exact (Finset.sum_range_reflect (fun m => x ^ m) ℓ).symm
    have hy_eq : y = (x⁻¹) ^ (ℓ - 1) * Q⁻¹ := by
      simp only [y, hP_eq, mul_inv, ← inv_pow]
    rw [hy_eq, mul_comm]
    exact mul_mem_nonunits_of_mem_of_mem_nonunits (V j) hQinv (pow_mem_nonunits (V j) hxinv (by omega))

private lemma exists_crt_sep_element {L : Type*} [Field L]
    (O₁ O₂ : Finset (ValuationSubring L)) (hdisj : Disjoint O₁ O₂)
    (hincomp : ∀ W₁, (W₁ ∈ O₁ ∨ W₁ ∈ O₂) → ∀ W₂, (W₂ ∈ O₁ ∨ W₂ ∈ O₂) → W₁ ≤ W₂ → W₁ = W₂) :
    ∃ z : L, (∀ W ∈ O₂, z ∈ W.nonunits) ∧ (∀ W ∈ O₁, z - 1 ∈ W.nonunits) := by
  classical
  let T := O₁ ∪ O₂
  let R : Subring L := ⨅ W : { W : ValuationSubring L // W ∈ T }, W.1.toSubring
  let P : { W : ValuationSubring L // W ∈ T } → Ideal R := fun W =>
    { carrier := { r : R | (r : L) ∈ W.1.nonunits }
      zero_mem' := (W.1.nonunits).zero_mem
      add_mem' := fun ha hb => (W.1.nonunits).add_mem ha hb
      smul_mem' := fun c x hx => by
        change (c : L) * (x : L) ∈ W.1.nonunits
        have hcW : (c : L) ∈ W.1 := by
          have := c.2
          rw [Subring.mem_iInf] at this
          exact this W
        exact mul_mem_nonunits_of_mem_of_mem_nonunits W.1 hcW hx }
  have hcop : Pairwise (fun W₁ W₂ => IsCoprime (P W₁) (P W₂)) := by
    intro W₁ W₂ hne
    have hneq : W₁.1 ≠ W₂.1 := fun h => hne (Subtype.ext h)
    have h12 : ¬ W₁.1 ≤ W₂.1 := fun h =>
      hneq (hincomp W₁.1 (Finset.mem_union.mp W₁.2) W₂.1 (Finset.mem_union.mp W₂.2) h)
    have h21 : ¬ W₂.1 ≤ W₁.1 := fun h =>
      hneq (hincomp W₂.1 (Finset.mem_union.mp W₂.2) W₁.1 (Finset.mem_union.mp W₁.2) h).symm
    obtain ⟨y, hyR, h1y, hy2⟩ := exists_coprime_sep_element (fun W : { W : ValuationSubring L // W ∈ T } => W.1) h12 h21
    have hy_mem_R : y ∈ R := Subring.mem_iInf.mpr hyR
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨1 - ⟨y, hy_mem_R⟩, h1y, ⟨y, hy_mem_R⟩, hy2, ?_⟩
    ring
  let target : { W : ValuationSubring L // W ∈ T } → R := fun W =>
    if W.1 ∈ O₂ then 0 else 1
  obtain ⟨zR, hzR⟩ := Ideal.exists_forall_sub_mem_ideal hcop target
  refine ⟨(zR : L), ?_, ?_⟩
  · intro W hW
    have hWT : W ∈ T := Finset.mem_union_right O₁ hW
    have hsub := hzR ⟨W, hWT⟩
    simp only [target, hW, ↓reduceIte, sub_zero] at hsub
    exact hsub
  · intro W hW
    have hWT : W ∈ T := Finset.mem_union_left O₂ hW
    have hnot : W ∉ O₂ := Finset.disjoint_left.mp hdisj hW
    have hsub := hzR ⟨W, hWT⟩
    simp only [target, hnot, ↓reduceIte] at hsub
    exact hsub

end FiniteValuationSubringIntersection

section FiniteGalois

private lemma finite_galois_valuationSubring_trans
    {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (S₁ S₂ : ValuationSubring E)
    (hcomap : S₁.comap (algebraMap K E) = S₂.comap (algebraMap K E)) :
    ∃ σ : E ≃ₐ[K] E, S₂ = S₁.comap σ.toRingHom := by
  classical
  by_contra hnone
  push Not at hnone
  let O₁ : Finset (ValuationSubring E) :=
    Finset.univ.image (fun σ : E ≃ₐ[K] E => S₁.comap σ.toRingHom)
  let O₂ : Finset (ValuationSubring E) :=
    Finset.univ.image (fun σ : E ≃ₐ[K] E => S₂.comap σ.toRingHom)
  have hdisj : Disjoint O₁ O₂ := by
    rw [Finset.disjoint_left]
    intro W hW₁ hW₂
    rw [Finset.mem_image] at hW₁ hW₂
    obtain ⟨σ₁, _, rfl⟩ := hW₁
    obtain ⟨σ₂, _, hEq⟩ := hW₂
    apply hnone (σ₂.symm.trans σ₁)
    ext x
    have hx := congrArg (fun V : ValuationSubring E => σ₂.symm x ∈ V) hEq.symm
    simpa [ValuationSubring.mem_comap] using hx.symm
  have hcomap_O : ∀ W, (W ∈ O₁ ∨ W ∈ O₂) → W.comap (algebraMap K E) = S₁.comap (algebraMap K E) := by
    intro W hW
    rcases hW with hW₁ | hW₂
    · rw [Finset.mem_image] at hW₁
      obtain ⟨σ, _, rfl⟩ := hW₁
      ext x
      simp [ValuationSubring.mem_comap, σ.commutes]
    · rw [Finset.mem_image] at hW₂
      obtain ⟨σ, _, rfl⟩ := hW₂
      ext x
      have hσ : σ.toRingHom (algebraMap K E x) = algebraMap K E x := σ.commutes x
      simp only [ValuationSubring.mem_comap, hσ]
      have h := congrArg (fun V : ValuationSubring K => x ∈ V) hcomap.symm
      simpa [ValuationSubring.mem_comap] using h
  have hincomp : ∀ W₁, (W₁ ∈ O₁ ∨ W₁ ∈ O₂) → ∀ W₂, (W₂ ∈ O₁ ∨ W₂ ∈ O₂) → W₁ ≤ W₂ → W₁ = W₂ := by
    intro W₁ hW₁ W₂ hW₂ hle
    exact eq_of_le_of_comap_eq hle ((hcomap_O W₁ hW₁).trans (hcomap_O W₂ hW₂).symm)
  obtain ⟨z, hz₂, hz₁⟩ := exists_crt_sep_element O₁ O₂ hdisj hincomp
  have hz₂_all : ∀ σ : E ≃ₐ[K] E, σ z ∈ S₂.nonunits := by
    intro σ
    have hmem : S₂.comap σ.toRingHom ∈ O₂ := Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    have h := hz₂ _ hmem
    rw [ValuationSubring.mem_nonunits_iff_or] at h ⊢
    rcases h with h0 | hnot
    · exact Or.inl (by simp [h0])
    · right
      intro hm
      apply hnot
      change σ z⁻¹ ∈ S₂
      simpa [map_inv₀] using hm
  have hz₁_unit : ∀ σ : E ≃ₐ[K] E, σ z ∈ S₁ ∧ σ z ∉ S₁.nonunits := by
    intro σ
    have hmem : S₁.comap σ.toRingHom ∈ O₁ := Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    have h := hz₁ _ hmem
    have hsub : σ z - 1 ∈ S₁.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff_or] at h ⊢
      rcases h with h0 | hnot
      · left
        have := congrArg σ h0
        simpa using this
      · right
        intro hm
        apply hnot
        change σ (z - 1)⁻¹ ∈ S₁
        simpa [map_inv₀, map_sub, map_one] using hm
    have hm1 : σ z ∈ S₁ := by
      have : σ z = (σ z - 1) + 1 := by ring
      rw [this]
      exact add_mem (mem_of_mem_nonunits S₁ hsub) S₁.one_mem
    refine ⟨hm1, fun hnon => ?_⟩
    have h1 : (1 : E) ∈ S₁.nonunits := by
      rw [show (1 : E) = σ z - (σ z - 1) by ring]
      exact sub_mem hnon hsub
    rw [ValuationSubring.mem_nonunits_iff, map_one] at h1
    exact (lt_irrefl (1 : _)) h1
  let nrm : K := Algebra.norm K z
  have hnrm_eq : algebraMap K E nrm = ∏ σ : E ≃ₐ[K] E, σ z :=
    Algebra.norm_eq_prod_automorphisms K z
  have hnrm_S₂ : algebraMap K E nrm ∈ S₂.nonunits := by
    rw [hnrm_eq]
    have hsplit : ∏ σ : E ≃ₐ[K] E, σ z =
        (∏ σ ∈ Finset.univ.erase (1 : E ≃ₐ[K] E), σ z) * z := by
      have := Finset.mul_prod_erase (Finset.univ : Finset (E ≃ₐ[K] E)) (fun σ => σ z) (Finset.mem_univ 1)
      simpa [mul_comm] using this.symm
    rw [hsplit]
    have hz1_non : z ∈ S₂.nonunits := by simpa using hz₂_all 1
    have hprod_mem : (∏ σ ∈ Finset.univ.erase (1 : E ≃ₐ[K] E), σ z) ∈ S₂ :=
      prod_mem (fun σ _ => mem_of_mem_nonunits S₂ (hz₂_all σ))
    exact mul_mem_nonunits_of_mem_of_mem_nonunits S₂ hprod_mem hz1_non
  have hnrm_S₁ : algebraMap K E nrm ∉ S₁.nonunits := by
    rw [hnrm_eq, ValuationSubring.mem_nonunits_iff, map_prod, not_lt]
    have h1 : ∀ σ : E ≃ₐ[K] E, S₁.valuation (σ z) = 1 := by
      intro σ
      have hmem := (hz₁_unit σ).1
      have hnot := (hz₁_unit σ).2
      rw [ValuationSubring.mem_nonunits_iff, not_lt] at hnot
      exact le_antisymm ((S₁.valuation_le_one_iff _).mpr hmem) hnot
    simp [h1]
  -- Contradiction via comap equality!
  have hnrm_ne : nrm ≠ 0 := by
    intro h0
    apply hnrm_S₁
    rw [h0, map_zero]
    exact S₁.nonunits.zero_mem
  have hinv_S₁ : algebraMap K E nrm⁻¹ ∈ S₁ := by
    rw [map_inv₀]
    rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hnrm_S₁
    exact hnrm_S₁.2
  have hinv_not_S₂ : algebraMap K E nrm⁻¹ ∉ S₂ := by
    rw [map_inv₀]
    rw [ValuationSubring.mem_nonunits_iff_or] at hnrm_S₂
    rcases hnrm_S₂ with h0 | hnot
    · exact absurd h0 (by simp [hnrm_ne])
    · exact hnot
  have heq_mem : nrm⁻¹ ∈ S₁.comap (algebraMap K E) ↔ nrm⁻¹ ∈ S₂.comap (algebraMap K E) := by
    rw [hcomap]
  exact hinv_not_S₂ (heq_mem.mp hinv_S₁)

end FiniteGalois

section InfiniteGalois

private lemma galois_valuationSubring_trans
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (V₁ V₂ : ValuationSubring L)
    (hcomap : V₁.comap (algebraMap K L) = V₂.comap (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, V₂ = V₁.comap σ.toRingHom := by
  let S : FiniteGaloisIntermediateField K L → Set Gal(L/K) := fun E =>
    { σ : Gal(L/K) | ∀ x : E, (x : L) ∈ V₂ ↔ σ (x : L) ∈ V₁ }
  have hS_closed : ∀ E : FiniteGaloisIntermediateField K L, IsClosed (S E) := by
    intro E
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro σ hσ
    refine ⟨(fun τ : Gal(L/K) => σ * τ) '' (E.toIntermediateField.fixingSubgroup : Set Gal(L/K)),
      ?_, ?_, ?_⟩
    · rintro _ ⟨h, hh, rfl⟩ hmem
      apply hσ
      intro x
      have hhx : h (x : L) = (x : L) :=
        (IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField h).mp hh (x : L) x.2
      have := hmem x
      simpa [hhx] using this
    · exact (Homeomorph.mulLeft σ).isOpenMap _ E.toIntermediateField.fixingSubgroup_isOpen
    · exact ⟨1, E.toIntermediateField.fixingSubgroup.one_mem, mul_one σ⟩
  have hS_nonempty : ∀ E : FiniteGaloisIntermediateField K L, (S E).Nonempty := by
    intro E
    let S₁ : ValuationSubring E := V₁.comap E.toIntermediateField.val.toRingHom
    let S₂ : ValuationSubring E := V₂.comap E.toIntermediateField.val.toRingHom
    have hE_comap : S₁.comap (algebraMap K E) = S₂.comap (algebraMap K E) := by
      ext x
      have hmem := congrArg (fun V : ValuationSubring K => x ∈ V) hcomap
      simpa [S₁, S₂, ValuationSubring.mem_comap] using hmem
    obtain ⟨τ, hτ⟩ := finite_galois_valuationSubring_trans S₁ S₂ hE_comap
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective L τ
    refine ⟨σ, fun x => ?_⟩
    have hx := congrArg (fun V : ValuationSubring E => x ∈ V) hτ
    have hσx : (τ x : L) = σ (x : L) := by
      have h1 : σ.restrictNormalHom E.toIntermediateField x = τ x := by rw [hσ]
      have h2 := congrArg Subtype.val h1
      simpa [AlgEquiv.restrictNormalHom_apply] using h2.symm
    simpa [S₁, S₂, ValuationSubring.mem_comap, hσx] using hx
  have hS_dir : Directed (· ⊇ ·) S := by
    intro E₁ E₂
    refine ⟨E₁ ⊔ E₂, ?_, ?_⟩
    · intro σ hσ x
      exact hσ ⟨x.1, le_sup_left (a := E₁.toIntermediateField) (b := E₂.toIntermediateField) x.2⟩
    · intro σ hσ x
      exact hσ ⟨x.1, le_sup_right (a := E₁.toIntermediateField) (b := E₂.toIntermediateField) x.2⟩
  obtain ⟨σ, hσ_all⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hS_dir hS_nonempty (fun E => (hS_closed E).isCompact) hS_closed
  refine ⟨σ, ?_⟩
  ext x
  let E := FiniteGaloisIntermediateField.adjoin K {x}
  have hxE : x ∈ E.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton x)
  have hσE := Set.mem_iInter.mp hσ_all E ⟨x, hxE⟩
  simpa [ValuationSubring.mem_comap] using hσE

end InfiniteGalois

section ValuationEquality

private lemma valuation_sum_eq_of_lt {L Γ₀ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (s : Finset ℕ) (f : ℕ → L) (a : ℕ) (ha : a ∈ s)
    (hlt : ∀ b ∈ s, b ≠ a → v (f b) < v (f a)) :
    v (∑ b ∈ s, f b) = v (f a) := by
  classical
  have hsplit := Finset.add_sum_erase s f ha
  rw [← hsplit]
  by_cases he : (s.erase a).Nonempty
  · have hsum_lt : v (∑ b ∈ s.erase a, f b) < v (f a) := by
      refine v.map_sum_lt ?_ (fun b hb => hlt b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb))
      intro h0
      obtain ⟨b, hb⟩ := he
      have := hlt b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
      rw [h0] at this
      exact (not_lt_of_ge zero_le) this
    exact v.map_add_eq_of_lt_left hsum_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    simp [he]

private lemma eq_of_isEquiv_of_comap_eq
    {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [LinearOrderedCommGroupWithZero Γ₀]
    (w₁ w₂ : Valuation L Γ₀)
    (heq : w₁.IsEquiv w₂)
    (hcomap : w₁.comap (algebraMap K L) = w₂.comap (algebraMap K L)) :
    w₁ = w₂ := by
  by_cases hnt : Nontrivial Γ₀
  · ext x
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
      let p := minpoly K x
      let S : Finset ℕ := Finset.range (p.natDegree + 1)
      let t : ℕ → L := fun i => algebraMap K L (p.coeff i) * x ^ i
      have hS_ne : S.Nonempty := ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
      obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S (fun i => w₁ (t i)) hS_ne
      have ht_deg : w₁ (t p.natDegree) ≠ 0 := by
        have hlc : p.coeff p.natDegree = 1 := (minpoly.monic hint).leadingCoeff
        simp only [t, hlc, map_one, one_mul]
        exact (w₁.ne_zero_iff).mpr (pow_ne_zero _ hx0)
      have hi₀_ne : w₁ (t i₀) ≠ 0 := by
        intro h0
        have hle := hi₀max p.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))
        rw [h0, le_zero_iff] at hle
        exact ht_deg hle
      have hj_ex : ∃ j ∈ S, j ≠ i₀ ∧ w₁ (t j) = w₁ (t i₀) := by
        by_contra hnone
        push Not at hnone
        have hlt : ∀ j ∈ S, j ≠ i₀ → w₁ (t j) < w₁ (t i₀) := fun j hj hne =>
          lt_of_le_of_ne (hi₀max j hj) (hnone j hj hne)
        have hsum_eq := valuation_sum_eq_of_lt w₁ S t i₀ hi₀S hlt
        have hp_eval : ∑ i ∈ S, t i = 0 := by
          have h1 : ∑ i ∈ S, t i = Polynomial.aeval x p := by
            rw [Polynomial.aeval_eq_sum_range]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp only [t, Algebra.smul_def]
          rw [h1]
          exact minpoly.aeval K x
        rw [hp_eval, map_zero] at hsum_eq
        exact hi₀_ne hsum_eq.symm
      obtain ⟨j, _, hjne, hjw1⟩ := hj_ex
      have hjw2 : w₂ (t j) = w₂ (t i₀) := (Valuation.IsEquiv.eq_iff heq).mp hjw1
      have hti₀_ne : t i₀ ≠ 0 := (w₁.ne_zero_iff).mp hi₀_ne
      have htj_ne : t j ≠ 0 := (w₁.ne_zero_iff).mp (hjw1 ▸ hi₀_ne)
      have hci₀_ne : p.coeff i₀ ≠ 0 := fun h => hti₀_ne (by simp [t, h])
      have hcj_ne : p.coeff j ≠ 0 := fun h => htj_ne (by simp [t, h])
      have hpow_eq : ∀ {a b : ℕ}, a < b →
          (∀ w : Valuation L Γ₀, w (t a) = w (t b) →
            w (algebraMap K L (p.coeff a)) = w (algebraMap K L (p.coeff b)) * (w x) ^ (b - a)) := by
        intro a b hab w hw
        have hw_x_ne : w x ≠ 0 := (w.ne_zero_iff).mpr hx0
        have hw_pow_ne : (w x) ^ a ≠ 0 := pow_ne_zero a hw_x_ne
        have hpow_split : (w x) ^ b = (w x) ^ (b - a) * (w x) ^ a := by
          rw [← pow_add]
          congr 1
          omega
        simp only [t, map_mul, map_pow] at hw
        rw [hpow_split, ← mul_assoc] at hw
        exact mul_right_cancel₀ hw_pow_ne hw
      have hsame : ∀ i, w₁ (algebraMap K L (p.coeff i)) = w₂ (algebraMap K L (p.coeff i)) := by
        intro i
        exact congrArg (fun v : Valuation K Γ₀ => v (p.coeff i)) hcomap
      have hpow_cancel : ∀ {m : ℕ} (hm : m ≠ 0) (c : Γ₀) (hc : c ≠ 0),
          c * (w₁ x) ^ m = c * (w₂ x) ^ m → w₁ x = w₂ x := by
        intro m hm c hc heq_mul
        have heq_pow : (w₁ x) ^ m = (w₂ x) ^ m := mul_left_cancel₀ hc heq_mul
        let u₁ : Γ₀ˣ := Units.mk0 (w₁ x) ((w₁.ne_zero_iff).mpr hx0)
        let u₂ : Γ₀ˣ := Units.mk0 (w₂ x) ((w₂.ne_zero_iff).mpr hx0)
        have hu_pow : u₁ ^ m = u₂ ^ m := Units.ext (by simpa [u₁, u₂] using heq_pow)
        have hu_eq : u₁ = u₂ := by
          rcases lt_trichotomy u₁ u₂ with hlt | heq' | hgt
          · exact absurd hu_pow (pow_lt_pow_left' hm hlt).ne
          · exact heq'
          · exact absurd hu_pow.symm (pow_lt_pow_left' hm hgt).ne
        exact congrArg Units.val hu_eq
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · have h1 := hpow_eq hlt w₁ hjw1
        have h2 := hpow_eq hlt w₂ hjw2
        rw [hsame j, hsame i₀] at h1
        have hci₀_val_ne : w₂ (algebraMap K L (p.coeff i₀)) ≠ 0 :=
          (w₂.ne_zero_iff).mpr (by simp [hci₀_ne])
        have hmul : w₂ (algebraMap K L (p.coeff i₀)) * (w₁ x) ^ (i₀ - j) =
            w₂ (algebraMap K L (p.coeff i₀)) * (w₂ x) ^ (i₀ - j) :=
          h1.symm.trans h2
        exact hpow_cancel (by omega) _ hci₀_val_ne hmul
      · have h1 := hpow_eq hgt w₁ hjw1.symm
        have h2 := hpow_eq hgt w₂ hjw2.symm
        rw [hsame j, hsame i₀] at h1
        have hcj_val_ne : w₂ (algebraMap K L (p.coeff j)) ≠ 0 :=
          (w₂.ne_zero_iff).mpr (by simp [hcj_ne])
        have hmul : w₂ (algebraMap K L (p.coeff j)) * (w₁ x) ^ (j - i₀) =
            w₂ (algebraMap K L (p.coeff j)) * (w₂ x) ^ (j - i₀) :=
          h1.symm.trans h2
        exact hpow_cancel (by omega) _ hcj_val_ne hmul
  · rw [not_nontrivial_iff_subsingleton] at hnt
    ext x
    exact Subsingleton.elim _ _

end ValuationEquality

end OMA.P_mo_512200

open OMA.S_mo_512200 OMA.P_mo_512200

theorem OMA.solution : type_of% @OMA.S_mo_512200.main := by
  intro K L _ _ _ _ Γ₀ _ v w₁ w₂ hw₁ hw₂
  let V₁ : ValuationSubring L := w₁.valuationSubring
  let V₂ : ValuationSubring L := w₂.valuationSubring
  have hcomap_V : V₁.comap (algebraMap K L) = V₂.comap (algebraMap K L) := by
    ext x
    simp only [V₁, V₂, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
    have h1 : w₁ (algebraMap K L x) = v x := congrArg (fun u => u x) hw₁
    have h2 : w₂ (algebraMap K L x) = v x := congrArg (fun u => u x) hw₂
    rw [h1, h2]
  obtain ⟨σ, hσ⟩ := galois_valuationSubring_trans V₁ V₂ hcomap_V
  refine ⟨σ, ?_⟩
  have hequiv : w₂.IsEquiv (w₁.comap σ.toRingHom) := by
    rw [Valuation.isEquiv_iff_valuationSubring]
    change V₂ = (w₁.comap σ.toRingHom).valuationSubring
    rw [hσ]
    ext x
    simp [V₁]
  have hcomap_w : w₂.comap (algebraMap K L) = (w₁.comap σ.toRingHom).comap (algebraMap K L) := by
    rw [hw₂]
    ext x
    change v x = w₁ (σ (algebraMap K L x))
    rw [AlgEquiv.commutes]
    exact (congrArg (fun u => u x) hw₁).symm
  exact eq_of_isEquiv_of_comap_eq w₂ (w₁.comap σ.toRingHom) hequiv hcomap_w
