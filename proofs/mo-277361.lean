import OMAStatements.S_mo_277361

-- Problem mo-277361: the torsion subgroup of E^× / ℚ^× is finite for a quadratic field E.
-- A quadratic extension of ℚ is Galois. The map x ↦ (σ ↦ σ(x) / x) from E^× to functions on
-- Gal(E/ℚ) has kernel exactly ℚ^×, so it embeds E^× / ℚ^× into Gal(E/ℚ) → E^×. Torsion classes
-- land in functions with values in the (finite) group of roots of unity of E.

open NumberField

namespace OMA.P_mo_277361

lemma torsion_mem {E : Type} [Field E] [NumberField E] (ζ : Eˣ) (hζ : IsOfFinOrder ζ) :
    ζ ∈ Set.range (fun t : Units.torsion E => Units.map (algebraMap (𝓞 E) E).toMonoidHom t.1) := by
  have hpos : 0 < orderOf (ζ : E) := by
    rw [orderOf_units]; exact hζ.orderOf_pos
  have hint : IsIntegral ℤ (ζ : E) := (IsPrimitiveRoot.orderOf (ζ : E)).isIntegral hpos
  have hζ' : IsOfFinOrder ζ⁻¹ := hζ.inv
  have hpos' : 0 < orderOf ((ζ⁻¹ : Eˣ) : E) := by
    rw [orderOf_units]; exact hζ'.orderOf_pos
  have hint' : IsIntegral ℤ ((ζ⁻¹ : Eˣ) : E) :=
    (IsPrimitiveRoot.orderOf ((ζ⁻¹ : Eˣ) : E)).isIntegral hpos'
  let a : 𝓞 E := ⟨(ζ : E), hint⟩
  let b : 𝓞 E := ⟨((ζ⁻¹ : Eˣ) : E), hint'⟩
  have hab : a * b = 1 :=
    Subtype.ext (by show (ζ : E) * ((ζ⁻¹ : Eˣ) : E) = 1; exact ζ.mul_inv)
  have hba : b * a = 1 := by rw [mul_comm]; exact hab
  let u : (𝓞 E)ˣ := ⟨a, b, hab, hba⟩
  have hu : u ∈ Units.torsion E := by
    rw [Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
    refine ⟨n, hn, ?_⟩
    have := congrArg Units.val hn1
    apply Units.ext
    apply Subtype.ext
    show (ζ : E) ^ n = 1
    simpa using this
  exact ⟨⟨u, hu⟩, by ext; rfl⟩

end OMA.P_mo_277361

open OMA.P_mo_277361 in
theorem OMA.solution : type_of% @OMA.S_mo_277361.main := by
  intro E _ _ h2
  have : Algebra.IsQuadraticExtension ℚ E := { finrank_eq_two' := h2 }
  have : IsGalois ℚ E := inferInstance
  set Q := (Units.map (algebraMap ℚ E).toMonoidHom).range with hQ
  let ψ : Eˣ →* ((E ≃ₐ[ℚ] E) → Eˣ) :=
    { toFun := fun x σ => Units.map (σ : E →* E) x / x
      map_one' := by funext σ; simp
      map_mul' := by
        intro x y; funext σ
        simp only [map_mul, Pi.mul_apply]
        exact mul_div_mul_comm _ _ _ _ }
  have hker : ∀ x, ψ x = 1 ↔ x ∈ Q := by
    intro x
    constructor
    · intro h
      have hfix : ∀ σ : E ≃ₐ[ℚ] E, σ (x : E) = x := by
        intro σ
        have := congrFun h σ
        have h' : Units.map (σ : E →* E) x = x := div_eq_one.mp this
        have := congrArg Units.val h'
        simpa using this
      have hbot := (IsGalois.mem_bot_iff_fixed (x : E)).mpr hfix
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hbot
      have hq0 : q ≠ 0 := by
        rintro rfl; simp at hq; exact x.ne_zero hq.symm
      exact ⟨Units.mk0 q hq0, Units.ext (by simp [hq])⟩
    · rintro ⟨u, rfl⟩
      funext σ
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, Pi.one_apply]
      rw [div_eq_one]
      ext
      simp
  let ψbar := QuotientGroup.lift Q ψ (fun x hx => (MonoidHom.mem_ker).mpr ((hker x).mpr hx))
  have hinj : Function.Injective ψbar := by
    rw [injective_iff_map_eq_one]
    intro a ha
    induction a using QuotientGroup.induction_on with
    | H x =>
      rw [QuotientGroup.lift_mk] at ha
      exact (QuotientGroup.eq_one_iff x).mpr ((hker x).mp ha)
  let S : Set Eˣ :=
    Set.range (fun t : Units.torsion E => Units.map (algebraMap (𝓞 E) E).toMonoidHom t.1)
  have hS : S.Finite := Set.finite_range _
  have hsub : (CommGroup.torsion (Eˣ ⧸ Q) : Set (Eˣ ⧸ Q)) ⊆
      ψbar ⁻¹' (Set.univ.pi fun _ => S) := by
    intro a ha σ _
    have h0 : IsOfFinOrder a := (CommGroup.mem_torsion _).mp ha
    have h1 : IsOfFinOrder (ψbar a) := ψbar.isOfFinOrder h0
    have h2 : IsOfFinOrder (ψbar a σ) := (Pi.evalMonoidHom (fun _ => Eˣ) σ).isOfFinOrder h1
    exact torsion_mem _ h2
  have hfin : (Set.univ.pi fun _ : (E ≃ₐ[ℚ] E) => S).Finite := Set.Finite.pi (fun _ => hS)
  exact ((hfin.preimage hinj.injOn).subset hsub).to_subtype
