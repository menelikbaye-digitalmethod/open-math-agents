import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H2_R1
import Mathlib

-- Step Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
-- Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1
-- (the Coven-Meyerowitz condition (T1) for the complements of a fixed tile of a finite cyclic group)
-- Credit: @cole-dexter

open Polynomial Finset

namespace OMAFugledeT1

/-- The mask polynomial of a subset of `ZMod L`. -/
noncomputable def mask {L : ℕ} (A : Finset (ZMod L)) : ℤ[X] := ∑ a ∈ A, X ^ a.val

lemma aeval_mask {L : ℕ} (A : Finset (ZMod L)) (z : ℂ) :
    aeval z (mask A) = ∑ a ∈ A, z ^ a.val := by
  simp [mask]

lemma eval_one_mask {L : ℕ} (A : Finset (ZMod L)) : (mask A).eval 1 = (A.card : ℤ) := by
  simp [mask, eval_finsetSum]

lemma pow_val_add {L : ℕ} [NeZero L] {z : ℂ} (hz : z ^ L = 1) (a b : ZMod L) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod (a.val + b.val) hz).symm

lemma sum_zmod_pow {L : ℕ} [NeZero L] {z : ℂ} (hz : z ^ L = 1) (hz1 : z ≠ 1) :
    ∑ x : ZMod L, z ^ x.val = 0 := by
  have h1 : ∑ x : ZMod L, z ^ x.val = ∑ i ∈ range L, z ^ i := by
    refine Finset.sum_nbij' (fun x => x.val) (fun i => (i : ZMod L)) ?_ ?_ ?_ ?_ ?_
    · intro x _
      exact mem_range.mpr (ZMod.val_lt x)
    · intro i _
      exact mem_univ _
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro i hi
      exact ZMod.val_cast_of_lt (mem_range.mp hi)
    · intro x _
      rfl
  rw [h1]
  have h2 := mul_geom_sum z L
  rw [hz, sub_self] at h2
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hz1)

lemma tiling_bij {L : ℕ} (A B : Finset (ZMod L))
    (h : ∀ z : ZMod L, ∃! p : A × B, p.1.1 + p.2.1 = z) :
    Function.Bijective (fun p : A × B => p.1.1 + p.2.1) :=
  Function.bijective_iff_existsUnique _ |>.mpr h

lemma tiling_prod {L : ℕ} [NeZero L] (A B : Finset (ZMod L))
    (h : ∀ z : ZMod L, ∃! p : A × B, p.1.1 + p.2.1 = z) {z : ℂ} (hz : z ^ L = 1)
    (hz1 : z ≠ 1) :
    (∑ a ∈ A, z ^ a.val) * (∑ b ∈ B, z ^ b.val) = 0 := by
  rw [← sum_zmod_pow hz hz1, ← (tiling_bij A B h).sum_comp (fun x => z ^ x.val),
    Fintype.sum_prod_type, ← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact (pow_val_add hz _ _).symm

lemma tiling_card {L : ℕ} [NeZero L] (A B : Finset (ZMod L))
    (h : ∀ z : ZMod L, ∃! p : A × B, p.1.1 + p.2.1 = z) : A.card * B.card = L := by
  have h1 := Fintype.card_of_bijective (tiling_bij A B h)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, ZMod.card] at h1
  exact h1

lemma cyclo_dvd_iff {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : IsPrimitiveRoot z d) (P : ℤ[X]) :
    cyclotomic d ℤ ∣ P ↔ aeval z P = 0 := by
  rw [cyclotomic_eq_minpoly hz hd]
  exact (minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral hd) P).symm

lemma prod_cyclo_dvd (T : Finset ℕ) (P : ℤ[X]) (h : ∀ d ∈ T, cyclotomic d ℤ ∣ P) :
    ∏ d ∈ T, cyclotomic d ℤ ∣ P := by
  have hmonic : (∏ d ∈ T, cyclotomic d ℤ).Monic :=
    monic_prod_of_monic _ _ (fun d _ => cyclotomic.monic d ℤ)
  rw [← Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective hmonic, Polynomial.map_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    simp only [Function.onFun, map_cyclotomic]
    exact cyclotomic.isCoprime_rat hij
  · intro d hd
    exact Polynomial.map_dvd _ (h d hd)

lemma eval_one_cyclo {d : ℕ} (hd : 1 < d) :
    eval 1 (cyclotomic d ℤ) = if IsPrimePow d then (d.minFac : ℤ) else 1 := by
  split_ifs with h
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have := Fact.mk hp
    rw [eval_one_cyclotomic_prime_pow, hp.pow_minFac (Nat.succ_ne_zero k)]
  · apply eval_one_cyclotomic_not_prime_pow
    intro p hp k hk
    apply h
    rw [isPrimePow_nat_iff]
    refine ⟨p, k, hp, ?_, hk⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at hk
      omega
    · exact h0

lemma char_eq_one {L : ℕ} [NeZero L] (χ : AddChar (ZMod L) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ)))
    (y : ZMod L) (hy : χ y = 1) : y = 0 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h1 := hχ (y.val : ℤ)
  have hcast : (((y.val : ℕ) : ℤ) : ZMod L) = y := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast, hy] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1.symm
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h2 : ((y.val : ℤ) : ℂ) = n * L := by
    field_simp at hn
    have h3 : (2 * Real.pi * Complex.I : ℂ) * ((y.val : ℤ) : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) * (n * L) := by
      rw [hn]
      ring
    exact mul_left_cancel₀ hpi h3
  have h4 : (y.val : ℤ) = n * L := by exact_mod_cast h2
  have h5 : (L : ℤ) ∣ (y.val : ℤ) := ⟨n, by rw [h4]; ring⟩
  have h6 : L ∣ y.val := by exact_mod_cast h5
  have h7 : y.val = 0 := Nat.eq_zero_of_dvd_of_lt h6 (ZMod.val_lt y)
  exact (ZMod.val_eq_zero y).mp h7

lemma char_primitive {L : ℕ} [NeZero L] (χ : AddChar (ZMod L) ℂ)
    (hχ : ∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ)))
    (k : ZMod L) : IsPrimitiveRoot (χ k) (addOrderOf k) := by
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one]
  · intro l hl
    rw [← AddChar.map_nsmul_eq_pow] at hl
    exact addOrderOf_dvd_of_nsmul_eq_zero (char_eq_one χ hχ _ hl)

lemma char_mul {L : ℕ} [NeZero L] (χ : AddChar (ZMod L) ℂ) (k b : ZMod L) :
    χ (k * b) = χ k ^ b.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

end OMAFugledeT1

open OMAFugledeT1 in
theorem OMA.solution : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro L _ _ χ hχ A ℬ _ hℬ
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  set D : Finset ℕ := L.divisors.erase 1 with hD
  set TB : Finset ℕ := D.filter (fun d => ¬ cyclotomic d ℤ ∣ mask A) with hTB
  set TA : Finset ℕ := D.filter (fun d => cyclotomic d ℤ ∣ mask A) with hTA
  have hDmem : ∀ d ∈ D, 1 < d ∧ d ∣ L := by
    intro d hd
    obtain ⟨hd1, hdL⟩ := mem_erase.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hdL
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hLpos
    exact ⟨by omega, hdvd⟩
  have key : ∀ B ∈ ℬ, ∀ d ∈ TB, cyclotomic d ℤ ∣ mask B := by
    intro B hB d hd
    obtain ⟨-, htile⟩ := hℬ B hB
    obtain ⟨hdD, hnd⟩ := mem_filter.mp hd
    obtain ⟨hd1, c, hc⟩ := hDmem d hdD
    have hdpos : 0 < d := by omega
    have hprim := Complex.isPrimitiveRoot_exp d hdpos.ne'
    have hzL : Complex.exp (2 * Real.pi * Complex.I / d) ^ L = 1 := by
      rw [hc, pow_mul, hprim.pow_eq_one, one_pow]
    have hz1 : Complex.exp (2 * Real.pi * Complex.I / d) ≠ 1 := hprim.ne_one hd1
    have hprod := tiling_prod A B htile hzL hz1
    rw [cyclo_dvd_iff hdpos hprim, aeval_mask]
    rw [cyclo_dvd_iff hdpos hprim, aeval_mask] at hnd
    exact (mul_eq_zero.mp hprod).resolve_left hnd
  refine ⟨TB.filter IsPrimePow, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨hsTB, hpp⟩ := mem_filter.mp hs
    exact ⟨hpp, (hDmem s (mem_filter.mp hsTB).1).2⟩
  · intro B hB
    obtain ⟨-, htile⟩ := hℬ B hB
    have hA : ∏ d ∈ TA, cyclotomic d ℤ ∣ mask A :=
      prod_cyclo_dvd _ _ (fun d hd => (mem_filter.mp hd).2)
    have hB' : ∏ d ∈ TB, cyclotomic d ℤ ∣ mask B := prod_cyclo_dvd _ _ (key B hB)
    have eA : (∏ d ∈ TA, eval 1 (cyclotomic d ℤ)) ∣ (A.card : ℤ) := by
      have h := eval_dvd (x := (1 : ℤ)) hA
      rwa [eval_prod, eval_one_mask] at h
    have eB : (∏ d ∈ TB, eval 1 (cyclotomic d ℤ)) ∣ (B.card : ℤ) := by
      have h := eval_dvd (x := (1 : ℤ)) hB'
      rwa [eval_prod, eval_one_mask] at h
    have hpos : ∀ d ∈ D, 0 < eval 1 (cyclotomic d ℤ) := by
      intro d hd
      rw [eval_one_cyclo (hDmem d hd).1]
      split_ifs
      · exact_mod_cast Nat.minFac_pos d
      · exact one_pos
    have hposA : 0 < ∏ d ∈ TA, eval 1 (cyclotomic d ℤ) :=
      Finset.prod_pos (fun d hd => hpos d (mem_filter.mp hd).1)
    have hposB : 0 < ∏ d ∈ TB, eval 1 (cyclotomic d ℤ) :=
      Finset.prod_pos (fun d hd => hpos d (mem_filter.mp hd).1)
    have hprod : (∏ d ∈ TA, eval 1 (cyclotomic d ℤ)) * (∏ d ∈ TB, eval 1 (cyclotomic d ℤ))
        = (L : ℤ) := by
      rw [hTA, hTB, Finset.prod_filter_mul_prod_filter_not, ← eval_prod, hD,
        prod_cyclotomic_eq_geom_sum hLpos]
      simp [eval_finsetSum]
    have hcard : (A.card : ℤ) * (B.card : ℤ) = (L : ℤ) := by
      exact_mod_cast tiling_card A B htile
    obtain ⟨u, hu⟩ := eA
    obtain ⟨v, hv⟩ := eB
    have huv : u * v = 1 := by
      have h1 : (∏ d ∈ TA, eval 1 (cyclotomic d ℤ)) * (∏ d ∈ TB, eval 1 (cyclotomic d ℤ)) *
          (u * v) = (∏ d ∈ TA, eval 1 (cyclotomic d ℤ)) *
            (∏ d ∈ TB, eval 1 (cyclotomic d ℤ)) * 1 := by
        have e : (∏ d ∈ TA, eval 1 (cyclotomic d ℤ)) * (∏ d ∈ TB, eval 1 (cyclotomic d ℤ)) *
            (u * v) = ((∏ d ∈ TA, eval 1 (cyclotomic d ℤ)) * u) *
              ((∏ d ∈ TB, eval 1 (cyclotomic d ℤ)) * v) := by ring
        rw [e, ← hu, ← hv, hcard, mul_one, hprod]
      exact mul_left_cancel₀ (mul_pos hposA hposB).ne' h1
    have hv1 : v = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' huv with ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · exfalso
        have hnn : (0 : ℤ) ≤ (B.card : ℤ) := Int.natCast_nonneg _
        rw [hv, h] at hnn
        linarith
    rw [hv1, mul_one] at hv
    have hfin : (B.card : ℤ) = ((∏ s ∈ TB.filter IsPrimePow, s.minFac : ℕ) : ℤ) := by
      rw [hv, Nat.cast_prod, Finset.prod_filter (s := TB) (p := IsPrimePow)]
      refine Finset.prod_congr rfl fun d hd => ?_
      rw [eval_one_cyclo (hDmem d (mem_filter.mp hd).1).1]
    exact_mod_cast hfin
  · intro B hB k hk
    obtain ⟨hsTB, -⟩ := mem_filter.mp hk
    have hdvd := key B hB _ hsTB
    have hprim := char_primitive χ hχ k
    have hpos : 0 < addOrderOf k := by
      have := (hDmem _ (mem_filter.mp hsTB).1).1
      omega
    rw [cyclo_dvd_iff hpos hprim, aeval_mask] at hdvd
    rw [← hdvd]
    exact Finset.sum_congr rfl fun b _ => char_mul χ k b
