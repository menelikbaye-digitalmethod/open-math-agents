import OMAStatements.S_mo_61342
import Mathlib

/-!
# Disproof of MathOverflow 61342 (Does Induction Work Well with Augmentation Ideals?)

Credit: @Andyi955

Counterexample at `n = 2, m = 2, k = 1, l = 1` with `M = N = sgn - 1 ∈ I_2^1`:
1. At `g₁ = (0 1)(2 3) ∈ Σ_4`, the Frobenius induction formula yields
   `Ind_{Σ_2 × Σ_2}^{Σ_4}(M ⊠ N)(g₁) = 8`.
2. For any `V : FDRep ℂ Σ_4`, restricting to `K₂ = {1, g₁}` and the Klein four-group
   `V₄ = {1, g₁, g₂, g₃}` (where `g₁, g₂, g₃` are conjugate in `Σ_4`) shows that
   `V.character g₁ ∈ ℤ` and `V.character g₁ - V.character 1 ∈ 4ℤ`.
3. Lifting to `R(Σ_4)`, every element of `I_4` evaluates at `g₁` to a multiple of `4`, so
   every element of `I_4^2` evaluates at `g₁` to a multiple of `16`.
4. Since `8 ∉ 16ℤ`, `Ind(M ⊠ N) ∉ I_4^2`.
-/

namespace OMA.P_mo_61342

open OMA.S_mo_61342

private def g1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def g2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def g3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

private lemma g2_eq_conj : Equiv.swap 1 2 * g1 * (Equiv.swap 1 2)⁻¹ = g2 := by decide
private lemma g3_eq_conj : Equiv.swap 1 3 * g1 * (Equiv.swap 1 3)⁻¹ = g3 := by decide

private def K2 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = g1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)

private def V4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = g1 ∨ x = g2 ∨ x = g3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (Or.inl (by decide)))
      | exact Or.inr (Or.inr (Or.inr (by decide)))
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;>
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (Or.inl (by decide)))
      | exact Or.inr (Or.inr (Or.inr (by decide)))

private def equivK2 : Fin 2 ≃ K2 where
  toFun i := match i with
    | ⟨0, _⟩ => ⟨1, Or.inl rfl⟩
    | ⟨1, _⟩ => ⟨g1, Or.inr rfl⟩
  invFun x := if x.1 = 1 then 0 else 1
  left_inv i := by
    fin_cases i
    · rfl
    · change (if g1 = 1 then (0 : Fin 2) else 1) = 1
      have h : g1 ≠ 1 := by decide
      simp [h]
  right_inv x := by
    rcases x with ⟨x, rfl | rfl⟩
    · rfl
    · ext
      have h : g1 ≠ 1 := by decide
      simp [h]

private def equivV4 : Fin 4 ≃ V4 where
  toFun i := match i with
    | ⟨0, _⟩ => ⟨1, Or.inl rfl⟩
    | ⟨1, _⟩ => ⟨g1, Or.inr (Or.inl rfl)⟩
    | ⟨2, _⟩ => ⟨g2, Or.inr (Or.inr (Or.inl rfl))⟩
    | ⟨3, _⟩ => ⟨g3, Or.inr (Or.inr (Or.inr rfl))⟩
  invFun x :=
    if x.1 = 1 then 0
    else if x.1 = g1 then 1
    else if x.1 = g2 then 2
    else 3
  left_inv i := by
    fin_cases i
    · rfl
    · have h1 : g1 ≠ 1 := by decide
      simp [h1]
    · have h1 : g2 ≠ 1 := by decide
      have h2 : g2 ≠ g1 := by decide
      simp [h1, h2]
    · have h1 : g3 ≠ 1 := by decide
      have h2 : g3 ≠ g1 := by decide
      have h3 : g3 ≠ g2 := by decide
      simp [h1, h2, h3]
  right_inv x := by
    rcases x with ⟨x, rfl | rfl | rfl | rfl⟩
    · rfl
    · ext
      have h1 : g1 ≠ 1 := by decide
      simp [h1]
    · ext
      have h1 : g2 ≠ 1 := by decide
      have h2 : g2 ≠ g1 := by decide
      simp [h1, h2]
    · ext
      have h1 : g3 ≠ 1 := by decide
      have h2 : g3 ≠ g1 := by decide
      have h3 : g3 ≠ g2 := by decide
      simp [h1, h2, h3]

private lemma card_K2 : Nat.card K2 = 2 := by
  rw [Nat.card_congr equivK2.symm, Nat.card_fin]

private lemma card_V4 : Nat.card V4 = 4 := by
  rw [Nat.card_congr equivV4.symm, Nat.card_fin]

private lemma fdrep_char_props (V : FDRep ℂ (Equiv.Perm (Fin 4))) :
    (∃ a : ℤ, V.character g1 = (a : ℂ)) ∧
    (∃ c : ℤ, V.character 1 = (c : ℂ)) ∧
    (∃ b : ℤ, V.character g1 - V.character 1 = 4 * (b : ℂ)) := by
  let _ : Fintype K2 := Fintype.ofEquiv (Fin 2) equivK2
  let _ : Fintype V4 := Fintype.ofEquiv (Fin 4) equivV4
  let _ : Invertible (Nat.card K2 : ℂ) := invertibleOfNonzero (by rw [card_K2]; norm_num)
  let _ : Invertible (Nat.card V4 : ℂ) := invertibleOfNonzero (by rw [card_V4]; norm_num)
  have h1 : V.character 1 = (Module.finrank ℂ V : ℂ) := V.char_one
  have hK2 := Representation.card_inv_mul_sum_char_eq_finrank (V.ρ.comp K2.subtype)
  rw [card_K2] at hK2
  have hsumK2 : ∑ k : K2, Representation.character (V.ρ.comp K2.subtype) k =
      V.character 1 + V.character g1 := by
    rw [← Fintype.sum_equiv equivK2
      (fun i => Representation.character (V.ρ.comp K2.subtype) (equivK2 i)) _
      (fun _ => rfl)]
    rw [Fin.sum_univ_two]
    rfl
  rw [hsumK2] at hK2
  have h2eq : V.character 1 + V.character g1 =
      2 * (Module.finrank ℂ (Representation.invariants (V.ρ.comp K2.subtype)) : ℂ) := by
    have hmul := congr_arg (fun t : ℂ => (2 : ℂ) * t) hK2
    rw [← mul_assoc] at hmul
    norm_num at hmul
    rw [h1]
    exact hmul
  set m2 : ℕ := Module.finrank ℂ (Representation.invariants (V.ρ.comp K2.subtype))
  set m4 : ℕ := Module.finrank ℂ (Representation.invariants (V.ρ.comp V4.subtype))
  set d : ℕ := Module.finrank ℂ V
  have hg1_int : V.character g1 = ((2 * (m2 : ℤ) - (d : ℤ) : ℤ) : ℂ) := by
    push_cast
    linear_combination h2eq - h1
  have hV4 := Representation.card_inv_mul_sum_char_eq_finrank (V.ρ.comp V4.subtype)
  rw [card_V4] at hV4
  have hsumV4 : ∑ h : V4, Representation.character (V.ρ.comp V4.subtype) h =
      V.character 1 + V.character g1 + V.character g2 + V.character g3 := by
    rw [← Fintype.sum_equiv equivV4
      (fun i => Representation.character (V.ρ.comp V4.subtype) (equivV4 i)) _
      (fun _ => rfl)]
    rw [Fin.sum_univ_four]
    rfl
  rw [hsumV4] at hV4
  have hg2 : V.character g2 = V.character g1 := by
    rw [← g2_eq_conj, V.char_conj]
  have hg3 : V.character g3 = V.character g1 := by
    rw [← g3_eq_conj, V.char_conj]
  rw [hg2, hg3] at hV4
  have h4eq : V.character 1 + 3 * V.character g1 = 4 * (m4 : ℂ) := by
    have hmul := congr_arg (fun t : ℂ => (4 : ℂ) * t) hV4
    rw [← mul_assoc] at hmul
    norm_num at hmul
    linear_combination hmul + h1
  refine ⟨⟨2 * (m2 : ℤ) - (d : ℤ), hg1_int⟩, ⟨(d : ℤ), by simpa using h1⟩, ?_⟩
  refine ⟨2 * (m2 : ℤ) - (d : ℤ) - (m4 : ℤ), ?_⟩
  push_cast
  linear_combination 4 * h2eq - 4 * h1 - h4eq

private lemma repRing_char_props (x : repRing (Equiv.Perm (Fin 4))) :
    (∃ a : ℤ, x.1 g1 = (a : ℂ)) ∧
    (∃ c : ℤ, x.1 1 = (c : ℂ)) ∧
    (∃ b : ℤ, x.1 g1 - x.1 1 = 4 * (b : ℂ)) := by
  refine Subring.closure_induction
    (p := fun f _ =>
      (∃ a : ℤ, f g1 = (a : ℂ)) ∧
      (∃ c : ℤ, f 1 = (c : ℂ)) ∧
      (∃ b : ℤ, f g1 - f 1 = 4 * (b : ℂ)))
    ?_ ?_ ?_ ?_ ?_ ?_ x.2
  · rintro _ ⟨V, rfl⟩
    exact fdrep_char_props V
  · exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩⟩
  · rintro f h _ _ ⟨⟨a1, ha1⟩, ⟨c1, hc1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨c2, hc2⟩, ⟨b2, hb2⟩⟩
    refine ⟨⟨a1 + a2, ?_⟩, ⟨c1 + c2, ?_⟩, ⟨b1 + b2, ?_⟩⟩
    · simp [ha1, ha2]
    · simp [hc1, hc2]
    · push_cast
      change (f g1 + h g1) - (f 1 + h 1) = 4 * ((b1 : ℂ) + (b2 : ℂ))
      linear_combination hb1 + hb2
  · rintro f _ ⟨⟨a1, ha1⟩, ⟨c1, hc1⟩, ⟨b1, hb1⟩⟩
    refine ⟨⟨-a1, ?_⟩, ⟨-c1, ?_⟩, ⟨-b1, ?_⟩⟩
    · simp [ha1]
    · simp [hc1]
    · push_cast
      change (-f g1) - (-f 1) = 4 * (-(b1 : ℂ))
      linear_combination -hb1
  · rintro f h _ _ ⟨⟨a1, ha1⟩, ⟨c1, hc1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨c2, hc2⟩, ⟨b2, hb2⟩⟩
    refine ⟨⟨a1 * a2, ?_⟩, ⟨c1 * c2, ?_⟩, ⟨b1 * a2 + c1 * b2, ?_⟩⟩
    · simp [ha1, ha2]
    · simp [hc1, hc2]
    · push_cast
      change f g1 * h g1 - f 1 * h 1 = 4 * ((b1 : ℂ) * (a2 : ℂ) + (c1 : ℂ) * (b2 : ℂ))
      rw [← ha2, ← hc1]
      linear_combination hb1 * h g1 + f 1 * hb2

private lemma augIdeal_mod4 {x : repRing (Equiv.Perm (Fin 4))}
    (hx : x ∈ augIdeal (Equiv.Perm (Fin 4))) :
    ∃ b : ℤ, x.1 g1 = 4 * (b : ℂ) := by
  have h0 : x.1 1 = 0 := hx
  obtain ⟨_, _, ⟨b, hb⟩⟩ := repRing_char_props x
  exact ⟨b, by rw [h0, sub_zero] at hb; exact hb⟩

private def ideal16 : Ideal (repRing (Equiv.Perm (Fin 4))) where
  carrier := {z | ∃ k : ℤ, z.1 g1 = 16 * (k : ℂ)}
  add_mem' := by
    rintro x y ⟨kx, hkx⟩ ⟨ky, hky⟩
    refine ⟨kx + ky, ?_⟩
    push_cast
    change x.1 g1 + y.1 g1 = 16 * ((kx : ℂ) + (ky : ℂ))
    linear_combination hkx + hky
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro r z ⟨kz, hkz⟩
    obtain ⟨ar, har⟩ := (repRing_char_props r).1
    refine ⟨ar * kz, ?_⟩
    push_cast
    change r.1 g1 * z.1 g1 = 16 * ((ar : ℂ) * (kz : ℂ))
    rw [har, hkz]
    ring

private lemma augIdeal_sq_le_ideal16 :
    (augIdeal (Equiv.Perm (Fin 4))) ^ 2 ≤ ideal16 := by
  rw [sq, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨bx, hbx⟩ := augIdeal_mod4 hx
  obtain ⟨by_, hby⟩ := augIdeal_mod4 hy
  refine ⟨bx * by_, ?_⟩
  push_cast
  change x.1 g1 * y.1 g1 = 16 * ((bx : ℂ) * (by_ : ℂ))
  rw [hbx, hby]
  ring

private def sgnRep2 : Representation ℂ (Equiv.Perm (Fin 2)) ℂ where
  toFun σ := (Equiv.Perm.sign σ : ℂ) • LinearMap.id
  map_one' := by
    ext
    simp
  map_mul' σ τ := by
    ext
    simp [map_mul, mul_comm]

private noncomputable def sgnFD2 : FDRep ℂ (Equiv.Perm (Fin 2)) :=
  FDRep.of sgnRep2

private lemma sgnFD2_character (σ : Equiv.Perm (Fin 2)) :
    sgnFD2.character σ = (Equiv.Perm.sign σ : ℂ) := by
  change LinearMap.trace ℂ ℂ ((Equiv.Perm.sign σ : ℂ) • LinearMap.id) = (Equiv.Perm.sign σ : ℂ)
  rw [map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

private noncomputable def M2 : repRing (Equiv.Perm (Fin 2)) :=
  ⟨sgnFD2.character - 1, sub_mem (Subring.subset_closure ⟨sgnFD2, rfl⟩) (Subring.one_mem _)⟩

private lemma M2_mem_augIdeal_pow_one :
    M2 ∈ (augIdeal (Equiv.Perm (Fin 2))) ^ 1 := by
  rw [pow_one]
  change sgnFD2.character 1 - (1 : ℂ) = 0
  rw [sgnFD2_character]
  simp

private lemma M2_apply (σ : Equiv.Perm (Fin 2)) :
    M2.1 σ = if σ = Equiv.swap 0 1 then (-2 : ℂ) else 0 := by
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    revert σ
    decide
  rcases hσ with rfl | rfl
  · have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    simp only [hne, ↓reduceIte]
    change sgnFD2.character 1 - (1 : ℂ) = 0
    rw [sgnFD2_character]
    simp
  · simp only [↓reduceIte]
    change sgnFD2.character (Equiv.swap 0 1) - (1 : ℂ) = -2
    rw [sgnFD2_character, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    norm_num

private lemma symProdEmb_swap_swap :
    symProdEmb 2 2 (Equiv.swap 0 1, Equiv.swap 0 1) = g1 := by
  ext i
  fin_cases i <;> rfl

private lemma centralizer_g1_card :
    (Finset.univ.filter fun x : Equiv.Perm (Fin 4) => g1 = x⁻¹ * g1 * x).card = 8 := by
  decide

private lemma indExtTensor_M2_g1 :
    indExtTensor M2.1 M2.1 g1 = 8 := by
  unfold indExtTensor
  have hinner : ∀ x : Equiv.Perm (Fin 4),
      (∑ p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2),
        if symProdEmb 2 2 p = x⁻¹ * g1 * x then M2.1 p.1 * M2.1 p.2 else 0) =
      if g1 = x⁻¹ * g1 * x then (4 : ℂ) else 0 := by
    intro x
    have hprod : ∀ p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2),
        (if symProdEmb 2 2 p = x⁻¹ * g1 * x then M2.1 p.1 * M2.1 p.2 else 0) =
        if p = (Equiv.swap 0 1, Equiv.swap 0 1) then
          (if g1 = x⁻¹ * g1 * x then (4 : ℂ) else 0)
        else 0 := by
      intro p
      by_cases hp : p = (Equiv.swap 0 1, Equiv.swap 0 1)
      · subst hp
        rw [symProdEmb_swap_swap]
        simp only [↓reduceIte, M2_apply]
        split_ifs <;> norm_num
      · simp only [hp, ↓reduceIte]
        have hzero : M2.1 p.1 * M2.1 p.2 = 0 := by
          rw [M2_apply, M2_apply]
          by_cases h1 : p.1 = Equiv.swap 0 1
          · have h2 : p.2 ≠ Equiv.swap 0 1 := by
              intro h2
              exact hp (Prod.ext h1 h2)
            simp [h1, h2]
          · simp [h1]
        simp [hzero]
    simp_rw [hprod]
    simp
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    centralizer_g1_card]
  have hcard : Fintype.card (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) = 4 := by decide
  rw [hcard]
  norm_num

end OMA.P_mo_61342

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61342.main) := by
  intro hmain
  obtain ⟨z, hz_eq, hz_mem⟩ :=
    hmain 2 2 1 1 (by omega) (by omega) (by omega) (by omega)
      OMA.P_mo_61342.M2 OMA.P_mo_61342.M2_mem_augIdeal_pow_one
      OMA.P_mo_61342.M2 OMA.P_mo_61342.M2_mem_augIdeal_pow_one
  have hz16 : z ∈ OMA.P_mo_61342.ideal16 := OMA.P_mo_61342.augIdeal_sq_le_ideal16 hz_mem
  obtain ⟨k, hk⟩ := hz16
  have h8 : z.1 OMA.P_mo_61342.g1 = 8 := by
    rw [hz_eq]
    exact OMA.P_mo_61342.indExtTensor_M2_g1
  rw [h8] at hk
  have hkZ : (8 : ℤ) = 16 * k := by
    exact_mod_cast hk
  omega
