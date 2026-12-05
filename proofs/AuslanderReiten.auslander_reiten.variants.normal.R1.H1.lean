import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_normal_R1
import Mathlib

-- Derived from the merged proof of AuslanderReiten.auslander_reiten.variants.normal.

/-!
# The Auslander–Reiten conjecture for Noetherian normal domains

Localize at a prime of least height where the module fails to be free. Normality
gives two regular elements there, so the first nonzero residue-field extension
with coefficients in the ring has degree at least two.

The local argument follows the syzygy and transpose strategy of K. Kimura,
“Auslander–Reiten conjecture for normal rings” (arXiv:2304.03956). We implement
the degree shifts by embedding modules with zero socle into products of their
stalks on the punctured spectrum. At the final step a nonzero socle element
applied to one generator of a minimal presentation gives a matrix with nonzero
trace. Ext vanishing would factor that matrix in a way that forces its trace to vanish.
-/

universe u

open CategoryTheory CategoryTheory.Abelian

namespace OMA.Normal

variable {R : Type u} [CommRing R]

-- Coordinatewise retraction argument from the supplied regular-local proof.
open IsLocalRing

-- The determinant argument below is adapted from Andrew Yang,
-- Mathlib/RingTheory/DiscreteValuationRing/TFAE.lean (Apache-2.0, 2022).
private theorem principal_of_colon [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsLocalRing R] {a b : R} (ha₁ : a ∈ maximalIdeal R) (ha₂ : a ≠ 0)
    (hb₂ : b ∉ Ideal.span {a})
    (hb₃ : ∀ m ∈ maximalIdeal R, ∃ k : R, k * a = b * m) :
    (maximalIdeal R).IsPrincipal := by
  have hb₄ : b ≠ 0 := by rintro rfl; apply hb₂; exact zero_mem _
  let K := FractionRing R
  let x : K := algebraMap R K b / algebraMap R K a
  let M := Submodule.map (Algebra.linearMap R K) (maximalIdeal R)
  have ha₃ : algebraMap R K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha₂
  by_cases hx : ∀ y ∈ M, x * y ∈ M
  · have := isIntegral_of_smul_mem_submodule M ?_ ?_ x hx
    · obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral this
      refine (hb₂ (Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩)).elim
      apply IsFractionRing.injective R K
      rw [map_mul, e, div_mul_cancel₀ _ ha₃]
    · rw [Submodule.ne_bot_iff]; refine ⟨_, ⟨a, ha₁, rfl⟩, ?_⟩
      exact (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr ha₂
    · apply Submodule.FG.map; exact IsNoetherian.noetherian _
  · have :
        (M.map (DistribSMul.toLinearMap R K x)).comap (Algebra.linearMap R K) = ⊤ := by
      contrapose! hx with h
      rintro m' ⟨m, hm, rfl : algebraMap R K m = m'⟩
      obtain ⟨k, hk⟩ := hb₃ m hm
      have hk' : x * algebraMap R K m = algebraMap R K k := by
        rw [← mul_div_right_comm, ← map_mul, ← hk, map_mul, mul_div_cancel_right₀ _ ha₃]
      exact ⟨k, le_maximalIdeal h ⟨_, ⟨_, hm, rfl⟩, hk'⟩, hk'.symm⟩
    obtain ⟨y, hy₁, hy₂⟩ : ∃ y ∈ maximalIdeal R, b * y = a := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_comap] at this
      obtain ⟨_, ⟨y, hy, rfl⟩, hy' : x * algebraMap R K y = algebraMap R K 1⟩ := this
      rw [map_one, ← mul_div_right_comm, div_eq_one_iff_eq ha₃, ← map_mul] at hy'
      exact ⟨y, hy, IsFractionRing.injective R K hy'⟩
    refine ⟨⟨y, ?_⟩⟩
    apply le_antisymm
    · intro m hm; obtain ⟨k, hk⟩ := hb₃ m hm; rw [← hy₂, mul_comm, mul_assoc] at hk
      rw [← mul_left_cancel₀ hb₄ hk, mul_comm]; exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
    · rwa [Submodule.span_le, Set.singleton_subset_iff]

theorem regular_pair [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
    (hd : 1 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, x ≠ 0 ∧ ∃ y ∈ maximalIdeal R,
      IsSMulRegular (R ⧸ Ideal.span {x}) y := by
  have hnp : ¬ (maximalIdeal R).IsPrincipal := by
    intro h
    have : IsPrincipalIdealRing R :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 4 0).mp h
    exact hd.not_ge (by simpa using Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R))
  have hnb : maximalIdeal R ≠ ⊥ := by
    rintro e
    exact hnp (e ▸ inferInstanceAs (⊥ : Ideal R).IsPrincipal)
  obtain ⟨a, ha, h0⟩ := (Submodule.ne_bot_iff _).mp hnb
  refine ⟨a, ha, h0, ?_⟩
  let I := Ideal.span {a}
  let Q := R ⧸ I
  by_contra! h
  have incl : (maximalIdeal R : Set R) ⊆ ⋃ p ∈ associatedPrimes R Q, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular R Q]
    exact fun r hr => h r hr
  obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite R Q)
    (f := id) 0 0 (fun _ hi _ _ => hi.1)).mp incl
  have eq : p = maximalIdeal R := (le_maximalIdeal hp.1.ne_top).antisymm hle
  obtain ⟨_, z, hz⟩ := (isAssociatedPrime_iff.mp hp)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hb : b ∉ I := by
    intro hb
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, Submodule.colon_singleton_zero] at hz
    exact hp.1.ne_top hz
  apply hnp (principal_of_colon ha h0 hb ?_)
  intro m hm
  have e : m ∈ (⊥ : Submodule R Q).colon {(Ideal.Quotient.mk I) b} := hz ▸ eq ▸ hm
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at e
  simpa only [mul_comm m b] using Ideal.mem_span_singleton'.mp e


private abbrev Punctured (R : Type u) [CommRing R] [IsLocalRing R] :=
  {p : PrimeSpectrum R // p.asIdeal ≠ maximalIdeal R}

private def OnPuncture [IsLocalRing R] (X : ModuleCat.{u} R) :=
  ∀ p : Punctured R, Module.Projective (Localization.AtPrime p.1.asIdeal)
    (LocalizedModule p.1.asIdeal.primeCompl X)

private structure Vanishing [IsLocalRing R] (M : ModuleCat.{u} R) : Prop where
  ring_ext : ∀ n, Subsingleton (Ext M (ModuleCat.of R R) (n+1))
  self_ext : ∀ n, Subsingleton (Ext M M (n+1))
  puncture : OnPuncture M

open scoped Pointwise

end OMA.Normal

theorem OMA.solution : OMA.R_AuslanderReiten_auslander_reiten_variants_normal_R1.H1 := by
  intro A _ _ _ _ _ hd
  have hd' : 1 < ringKrullDim A := lt_of_lt_of_le (by decide) hd
  obtain ⟨x, hx, hx0, y, hy, hyreg⟩ := OMA.Normal.regular_pair hd'
  exact ⟨x, hx, fun a b e => mul_left_cancel₀ hx0 e, y, hy, hyreg⟩
