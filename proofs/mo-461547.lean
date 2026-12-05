import OMAStatements.S_mo_461547
import Mathlib

namespace OMA.P461547

open Filter Topology

lemma pow_surj {n : ℕ} (hn : n ≠ 0) : Function.Surjective (fun a : ℂˣ => a ^ n) := fun x => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hz
    exact x.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

noncomputable def rootC : RootableBy ℂˣ ℤ :=
  @Group.rootableByIntOfRootableByNat ℂˣ _ (rootableByOfPowLeftSurj ℂˣ ℕ pow_surj)

noncomputable instance : DivisibleBy (Additive ℂˣ) ℤ where
  div a n := Additive.ofMul (rootC.root a.toMul n)
  div_zero _ := congrArg Additive.ofMul (rootC.root_zero _)
  div_cancel _ hn := congrArg Additive.ofMul (rootC.root_cancel _ hn)

lemma ext_hom {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) (g : A →* ℂˣ)
    (h : f.ker ≤ g.ker) : ∃ m : B →* ℂˣ, ∀ a, m (f a) = g a := by
  have hB := Module.Baer.of_divisible (Additive ℂˣ)
  let i : Additive (A ⧸ f.ker) →ₗ[ℤ] Additive B :=
    (MonoidHom.toAdditive (QuotientGroup.kerLift f)).toIntLinearMap
  let g' : Additive (A ⧸ f.ker) →ₗ[ℤ] Additive ℂˣ :=
    (MonoidHom.toAdditive (QuotientGroup.lift f.ker g h)).toIntLinearMap
  have hi : Function.Injective i := QuotientGroup.kerLift_injective f
  obtain ⟨m, hm⟩ := hB.extension_property i hi g'
  refine ⟨MonoidHom.toAdditive.symm m.toAddMonoidHom, fun a => ?_⟩
  have := LinearMap.congr_fun hm (Additive.ofMul (QuotientGroup.mk a))
  exact this

lemma map_pow_nhds {F : Type} [NontriviallyNormedField F] [CompleteSpace F] (n : ℕ)
    (hn : (n : F) ≠ 0) : map (fun x : Fˣ => x ^ n) (𝓝 1) = 𝓝 1 := by
  have h1 : HasStrictDerivAt (fun x : F => x ^ n) ((n : F) * 1 ^ (n - 1)) 1 :=
    hasStrictDerivAt_pow n 1
  have h2 : map (fun x : F => x ^ n) (𝓝 1) = 𝓝 ((1 : F) ^ n) :=
    h1.map_nhds_eq (by simpa using hn)
  rw [one_pow] at h2
  have he : IsOpenEmbedding (Units.val : Fˣ → F) := Units.isOpenEmbedding_val
  have hv : map (Units.val : Fˣ → F) (𝓝 1) = 𝓝 1 := he.map_nhds_eq 1
  apply Filter.map_injective Units.val_injective
  rw [Filter.map_map, hv]
  have : (Units.val : Fˣ → F) ∘ (fun x : Fˣ => x ^ n) = (fun x : F => x ^ n) ∘ Units.val := by
    funext x; simp
  rw [this, ← Filter.map_map, hv, h2]

theorem key (F : Type) [NontriviallyNormedField F] [CompleteSpace F] (n : ℕ)
    (hn : (n : F) ≠ 0) (χ : Fˣ →* ℂˣ) (hχ : Continuous χ) :
    (∃ μ : Fˣ →* ℂˣ, Continuous μ ∧ χ = μ ^ n) ↔ ∀ x : Fˣ, x ^ n = 1 → χ x = 1 := by
  constructor
  · rintro ⟨μ, -, rfl⟩ x hx
    rw [MonoidHom.pow_apply, ← map_pow, hx, map_one]
  · intro h
    obtain ⟨μ, hμ⟩ := ext_hom (powMonoidHom n : Fˣ →* Fˣ) χ (fun x hx => by
      rw [MonoidHom.mem_ker] at hx ⊢
      exact h x (by simpa using hx))
    refine ⟨μ, ?_, ?_⟩
    · apply continuous_of_continuousAt_one
      unfold ContinuousAt
      rw [map_one, ← map_pow_nhds n hn, Filter.tendsto_map'_iff]
      have : (μ : Fˣ → ℂˣ) ∘ (fun x : Fˣ => x ^ n) = χ := by
        funext x; exact hμ x
      rw [this]
      have := hχ.tendsto 1
      rwa [map_one] at this
    · ext x
      rw [MonoidHom.pow_apply, ← map_pow]
      exact congrArg Units.val (hμ x).symm

end OMA.P461547

theorem OMA.solution : type_of% @OMA.S_mo_461547.main := by
  intro p _ F _ _ _ n hn _ χ hχ
  haveI : CompleteSpace F := FiniteDimensional.complete ℚ_[p] F
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  exact OMA.P461547.key F n (Nat.cast_ne_zero.mpr hn.ne') χ hχ
