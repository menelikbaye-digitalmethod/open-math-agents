import OMAStatements.S_mo_76411
import Mathlib
open IsLocalRing IsDiscreteValuationRing OMA.S_mo_76411
private lemma orders (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] : HasOrders R := by
  intro π hπ f hf
  let i := algebraMap R (FractionRing R)
  have inj := IsFractionRing.injective R (FractionRing R)
  have hn : i π ≠ 0 := fun h => hπ.ne_zero (inj (h.trans (map_zero i).symm))
  obtain ⟨n,u,h⟩ := exists_units_eq_smul_zpow_of_irreducible hπ hf
  change f = (u:R) • _ at h
  rw [Algebra.smul_def] at h
  refine ⟨n, ⟨u,h⟩, ?_⟩
  rintro m ⟨v,hv⟩
  have aux (a b : ℤ) (s t : Rˣ) (hlt : a < b) (he : i (s:R) * i π ^ a = i (t:R) * i π ^ b) : False := by
    let k := (b-a).toNat
    have hk : b = (k:ℤ) + a := by dsimp [k]; omega
    rw [hk, zpow_add₀ hn, zpow_natCast, ← mul_assoc] at he
    have eq := mul_right_cancel₀ (zpow_ne_zero a hn) he
    have heq : (s:R) = (t:R) * π ^ k := inj (by simpa [i] using eq)
    have hd : π ∣ (s:R) := heq ▸ dvd_mul_of_dvd_right (dvd_pow_self π (by dsimp [k]; omega)) _
    exact hπ.not_isUnit (isUnit_of_dvd_unit hd s.isUnit)
  exact le_antisymm (le_of_not_gt fun hh => aux n m u v hh (h.symm.trans hv)) (le_of_not_gt fun hh => aux m n v u hh (hv.symm.trans h))
 theorem OMA.solution : type_of% @OMA.S_mo_76411.main := by
  intro A _ _ U hU p hgen hp dvr
  dsimp only
  constructor
  · convert hgen using 1
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ (IsLocalization.injective _ p.asIdeal.primeCompl_le_nonZeroDivisors)
  constructor
  · apply PrimeSpectrum.ext
    exact Localization.AtPrime.under_maximalIdeal
  · exact orders _
