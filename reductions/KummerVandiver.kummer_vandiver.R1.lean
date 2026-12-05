import FormalConjectures.Wikipedia.KummerVandiver
import Mathlib.NumberTheory.Bernoulli

namespace OMA.R_KummerVandiver_kummer_vandiver_R1

open NumberField

lemma kummerVandiver_at_two :
    ¬ (2 : ℕ) ∣ classNumber (maximalRealSubfield (CyclotomicField (2 : ℕ+) ℚ)) := by
  let K := CyclotomicField (2 : ℕ) ℚ
  let F := maximalRealSubfield K
  have hK : Module.finrank ℚ K = 1 := by
    change Module.finrank ℚ (CyclotomicField 2 ℚ) = 1
    haveI : IsCyclotomicExtension {2} ℚ (CyclotomicField 2 ℚ) :=
      CyclotomicField.isCyclotomicExtension 2 ℚ
    exact (IsCyclotomicExtension.Rat.finrank 2 (CyclotomicField 2 ℚ)).trans (by decide)
  have hle := Module.finrank_bot_le_finrank_of_isScalarTower ℚ F K
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hF : Module.finrank ℚ F = 1 := by omega
  let e : ℚ ≃+* F := RingEquiv.ofBijective (algebraMap ℚ F)
    (Module.Free.bijective_algebraMap_of_finrank_eq_one hF)
  let eInt := Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapRingEquiv e)
  have hone : classNumber F = 1 :=
    classNumber_eq_one_iff.mpr (IsPrincipalIdealRing.of_surjective eInt eInt.surjective)
  change ¬ 2 ∣ classNumber F
  rw [hone]
  decide

-- For the irregular pair (37,32), the corrected product is 3 modulo 149,
-- and its fourth power is 81 modulo 149.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma witness37_32 :
    ∃ q : ℕ, q.Prime ∧ 37 ∣ q - 1 ∧ ∃ z : ZMod q, IsPrimitiveRoot z 37 ∧
      ((Finset.Icc 1 (((37 : ℕ) - 1) / 2)).prod fun c =>
        let d := (c * (((37 : ℕ) + 1) / 2)) % 37
        (z ^ d - (z ^ d)⁻¹) ^ (c ^ ((37 : ℕ) - 1 - 32))) ^ ((q - 1) / 37) ≠ 1 := by
  have hpow : (16 : ZMod 149) ^ 37 = 1 := by decide
  have hone : (16 : ZMod 149) ≠ 1 := by decide
  have hzero : (16 : ZMod 149) ≠ 0 := by decide
  have hterms : ∀ c ∈ Finset.Icc 1 18, (16 : ZMod 149) ^ ((c * 19) % 37) -
      16 ^ (37 - ((c * 19) % 37)) ≠ 0 := by decide +kernel
  have hprod : ((Finset.Icc 1 18).prod fun c : ℕ =>
      let d := (c * 19) % 37
      ((16 : ZMod 149) ^ d - 16 ^ (37 - d)) ^ ((c ^ 4) % 148)) = 3 := by decide +kernel
  refine ⟨149, by decide, by decide, 16, ?_, ?_⟩
  · haveI : Fact (Nat.Prime 37) := ⟨by decide⟩
    exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hpow hone)
  · simp only [show ((37 : ℕ) - 1) / 2 = 18 by decide,
          show ((37 : ℕ) + 1) / 2 = 19 by decide,
          show (37 : ℕ) - 1 - 32 = 4 by decide,
          show ((149 : ℕ) - 1) / 37 = 4 by decide]
    let f (c : ℕ) := (16 : ZMod 149) ^ ((c * 19) % 37)
    let base (c : ℕ) := f c - (16 : ZMod 149) ^ (37 - ((c * 19) % 37))
    have hbase (c : ℕ) : f c - (f c)⁻¹ = base c := by
      haveI : Fact (Nat.Prime 149) := ⟨by decide⟩
      unfold base
      congr 1
      unfold f
      rw [← one_div]
      apply (div_eq_iff (pow_ne_zero _ hzero)).mpr
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 37)))]
      exact hpow.symm
    have hv : ((Finset.Icc 1 18).prod fun c : ℕ => (f c - (f c)⁻¹) ^ (c ^ 4)) = 3 := by
      simp_rw [hbase]
      trans (Finset.Icc 1 18).prod (fun c => base c ^ ((c ^ 4) % 148))
      · apply Finset.prod_congr rfl
        intro c hc
        apply pow_eq_pow_mod
        haveI : Fact (Nat.Prime 149) := ⟨by decide⟩
        apply ZMod.pow_card_sub_one_eq_one
        exact hterms c hc
      · exact hprod
    rw [hv, show (3 : ZMod 149) ^ 4 = 81 by decide]
    decide

-- Contrapositive of the cyclotomic-unit test in Buhler and Harvey, section 4,
-- with the half-exponent correction of Hart, Harvey and Ong, section 7.
def H1 : Prop :=
  ∀ (p : ℕ+), p.Prime → p ≠ 2 →
    (p : ℕ) ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ)) →
    let n : ℕ := p
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ n - 3 ∧ Even r ∧ (n : ℤ) ∣ (bernoulli r).num ∧
      ∀ (q : ℕ), q.Prime → n ∣ q - 1 → ∀ z : ZMod q, IsPrimitiveRoot z n →
        ((Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
          let d := (c * ((n + 1) / 2)) % n
          (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))) ^ ((q - 1) / n) = 1

-- Find a split auxiliary prime with nontrivial pth-power residue for every
-- irregular pair apart from the one certified above.
def H2 : Prop :=
  ∀ (p : ℕ+), p.Prime →
    let n : ℕ := p
    ∀ r : ℕ, 2 ≤ r → r ≤ n - 3 → Even r → (n : ℤ) ∣ (bernoulli r).num →
      ¬ (n = 37 ∧ r = 32) →
      ∃ q : ℕ, q.Prime ∧ n ∣ q - 1 ∧ ∃ z : ZMod q, IsPrimitiveRoot z n ∧
        ((Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
          let d := (c * ((n + 1) / 2)) % n
          (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))) ^ ((q - 1) / n) ≠ 1

theorem main : H1 → H2 → type_of% @KummerVandiver.kummer_vandiver := by
  intro hclass hwitness p hp hdiv
  by_cases htwo : p = 2
  · subst p
    exact kummerVandiver_at_two hdiv
  obtain ⟨r, hlow, hhigh, heven, hirreg, hresidue⟩ := hclass p hp htwo hdiv
  by_cases hpair : (p : ℕ) = 37 ∧ r = 32
  · obtain ⟨hp37, rfl⟩ := hpair
    rw [hp37] at hresidue
    obtain ⟨q, hq, hsplit, z, hz, hnontrivial⟩ := witness37_32
    exact hnontrivial (hresidue q hq hsplit z hz)
  obtain ⟨q, hq, hsplit, z, hz, hnontrivial⟩ :=
    hwitness p hp r hlow hhigh heven hirreg hpair
  exact hnontrivial (hresidue q hq hsplit z hz)

end OMA.R_KummerVandiver_kummer_vandiver_R1
