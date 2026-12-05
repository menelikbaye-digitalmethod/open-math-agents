import OMAStatements.S_oeis_a065558

-- Proof of OEIS A065558: a(2n) = 2 * psi(n) for n >= 1.
-- Credit: @Brean0

namespace A065558Proof

open scoped BigOperators TensorProduct MonoidAlgebra
open Representation

/-! ## Section 1: Abstract finite-group representation theory toolbox -/

def IsIrrep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤

def degSet (G : Type) [Group G] : Set ℕ :=
  {d | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), IsIrrep ρ ∧ Module.finrank ℂ V = d}

noncomputable def maxDeg (G : Type) [Group G] : ℕ := sSup (degSet G)

lemma degrees_eq_degSet (n : ℕ) :
    OMA.S_oeis_a065558.degrees n = degSet (Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) := by
  ext d
  simp only [OMA.S_oeis_a065558.degrees, degSet, IsIrrep, Set.mem_ofPred_eq, and_assoc]

lemma a_eq_maxDeg (n : ℕ) :
    OMA.S_oeis_a065558.a n = maxDeg (Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) := by
  simp only [OMA.S_oeis_a065558.a, maxDeg, degrees_eq_degSet]

lemma isIrrep_congr {G₁ G₂ V : Type} [Group G₁] [Group G₂] [AddCommGroup V] [Module ℂ V]
    (e : G₁ ≃* G₂) {ρ : Representation ℂ G₂ V} (h : IsIrrep ρ) :
    IsIrrep (ρ.comp e.toMonoidHom) := by
  refine ⟨h.1, fun W hW => h.2 W fun g w hw => ?_⟩
  simpa using hW (e.symm g) w hw

lemma degSet_congr {G₁ G₂ : Type} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    degSet G₁ = degSet G₂ := by
  ext d
  constructor
  · rintro ⟨V, h1, h2, h3, ρ, hirr, hdim⟩
    exact ⟨V, h1, h2, h3, ρ.comp e.symm.toMonoidHom, isIrrep_congr e.symm hirr, hdim⟩
  · rintro ⟨V, h1, h2, h3, ρ, hirr, hdim⟩
    exact ⟨V, h1, h2, h3, ρ.comp e.toMonoidHom, isIrrep_congr e hirr, hdim⟩

lemma maxDeg_congr {G₁ G₂ : Type} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    maxDeg G₁ = maxDeg G₂ := by
  simp only [maxDeg, degSet_congr e]

lemma one_mem_degSet (G : Type) [Group G] : 1 ∈ degSet G := by
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, Representation.trivial ℂ G ℂ, ?_, ?_⟩
  · refine ⟨inferInstance, fun W _ => ?_⟩
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      rw [Submodule.eq_top_iff']
      intro y
      have h1 : (y * x⁻¹) • x ∈ W := W.smul_mem (y * x⁻¹) hx
      simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0] using h1
  · exact Module.finrank_self ℂ

lemma degSet_nonempty (G : Type) [Group G] : (degSet G).Nonempty :=
  ⟨1, one_mem_degSet G⟩

lemma finrank_le_card_of_isIrrep {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (h : IsIrrep ρ) :
    Module.finrank ℂ V ≤ Fintype.card G := by
  have : Nontrivial V := h.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun g : G => ρ g v)
  have hW_inv : ∀ g, ∀ w ∈ W, ρ g w ∈ W := by
    intro g w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨g', rfl⟩
      refine Submodule.subset_span ⟨g * g', ?_⟩
      simp [map_mul]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact W.add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact W.smul_mem c hx
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hvmem : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
    rw [hbot, Submodule.mem_bot] at hvmem
    exact hv hvmem
  have hW_top : W = ⊤ := (h.2 W hW_inv).resolve_left hW_ne
  classical
  have hfin : Module.finrank ℂ W ≤ Fintype.card G := by
    have hcard : (Finset.univ.image fun g : G => ρ g v).card ≤ Fintype.card G :=
      Finset.card_image_le.trans (by simp)
    have hspan : W = Submodule.span ℂ ((Finset.univ.image fun g : G => ρ g v : Finset V) : Set V) := by
      simp [W]
    rw [hspan]
    exact (finrank_span_le_card _).trans (by simpa using hcard)
  rwa [hW_top, finrank_top] at hfin

lemma degSet_bddAbove (G : Type) [Group G] [Fintype G] : BddAbove (degSet G) := by
  refine ⟨Fintype.card G, ?_⟩
  rintro d ⟨V, _, _, _, ρ, hirr, rfl⟩
  exact finrank_le_card_of_isIrrep hirr

lemma maxDeg_eq_of_bounds {G : Type} [Group G] [Fintype G] {d : ℕ}
    (hmem : d ∈ degSet G) (hle : ∀ d' ∈ degSet G, d' ≤ d) :
    maxDeg G = d :=
  le_antisymm (csSup_le (degSet_nonempty G) hle) (le_csSup (degSet_bddAbove G) hmem)

lemma le_maxDeg {G : Type} [Group G] [Fintype G] {d : ℕ} (hmem : d ∈ degSet G) :
    d ≤ maxDeg G :=
  le_csSup (degSet_bddAbove G) hmem

lemma exists_mem_degSet_eq_maxDeg (G : Type) [Group G] [Fintype G] :
    maxDeg G ∈ degSet G :=
  Nat.sSup_mem (degSet_nonempty G) (degSet_bddAbove G)

lemma isIrrep_iff_isIrreducible {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) :
    IsIrrep ρ ↔ Representation.IsIrreducible ρ := by
  constructor
  · rintro ⟨hnt, hsub⟩
    have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
      intro heq
      have h1 : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule heq
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hvbot : v ∈ (⊥ : Submodule ℂ V) := by rw [h1]; trivial
      exact hv ((Submodule.mem_bot ℂ).mp hvbot)
    have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
    refine ⟨fun W => ?_⟩
    rcases hsub W.toSubmodule W.apply_mem_toSubmodule with h | h
    · left; exact Subrepresentation.toSubmodule_injective h
    · right; exact Subrepresentation.toSubmodule_injective h
  · intro hirr
    have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
    refine ⟨?_, fun W hW => ?_⟩
    · by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hbot_ne_top
      ext x
      simp [Subsingleton.elim x 0]
    · let S : Subrepresentation ρ := ⟨W, hW⟩
      rcases eq_bot_or_eq_top S with h | h
      · left; exact congrArg Subrepresentation.toSubmodule h
      · right; exact congrArg Subrepresentation.toSubmodule h

lemma exists_compl_subrep {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (W : Submodule ℂ V)
    (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) :
    ∃ W' : Submodule ℂ V, (∀ g, ∀ w ∈ W', ρ g w ∈ W') ∧ IsCompl W W' := by
  have : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  let S : Subrepresentation ρ := ⟨W, hW⟩
  obtain ⟨Q, hQ⟩ := MonoidAlgebra.Submodule.exists_isCompl (Subrepresentation.asSubmodule S)
  let S' : Subrepresentation ρ := Subrepresentation.ofSubmodule' Q
  refine ⟨S'.toSubmodule, S'.apply_mem_toSubmodule, ?_⟩
  constructor
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hx1, hx2⟩
      have h1 : x ∈ Subrepresentation.asSubmodule S ⊓ Q := ⟨hx1, hx2⟩
      rw [hQ.inf_eq_bot] at h1
      exact h1
    · rintro rfl; exact ⟨W.zero_mem, S'.toSubmodule.zero_mem⟩
  · rw [codisjoint_iff]
    ext x
    simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
    have hx : x ∈ Subrepresentation.asSubmodule S ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, hxyz⟩ := (Submodule.mem_sup (M := ρ.asModule)).mp hx
    exact ⟨y, hy, z, hz, hxyz⟩

lemma isIrrep_iff_finrank_intertwining_eq_one {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    IsIrrep ρ ↔ Module.finrank ℂ (IntertwiningMap ρ ρ) = 1 := by
  constructor
  · intro hirr
    have : Representation.IsIrreducible ρ := (isIrrep_iff_isIrreducible ρ).mp hirr
    exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  · intro hdim
    have hnt : Nontrivial V := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have : Subsingleton (IntertwiningMap ρ ρ) := ⟨fun f g => by
        ext v; exact Subsingleton.elim _ _⟩
      have h0 : Module.finrank ℂ (IntertwiningMap ρ ρ) = 0 := Module.finrank_zero_of_subsingleton
      omega
    refine ⟨hnt, fun W hW => ?_⟩
    by_contra hneither
    push Not at hneither
    obtain ⟨hWbot, hWtop⟩ := hneither
    obtain ⟨W', hW'inv, hcompl⟩ := exists_compl_subrep ρ W hW
    have hW'bot : W' ≠ ⊥ := by
      intro hbot
      apply hWtop
      rw [← hcompl.sup_eq_top, hbot, sup_bot_eq]
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
    obtain ⟨w', hw'W', hw'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'bot
    let p₁ : V →ₗ[ℂ] V := W.subtype.comp (Submodule.projectionOnto W W' hcompl)
    let p₂ : V →ₗ[ℂ] V := W'.subtype.comp (Submodule.projectionOnto W' W hcompl.symm)
    have hp₁_left : ∀ x ∈ W, p₁ x = x := fun x hx => by
      change ((Submodule.projectionOnto W W' hcompl x : W) : V) = x
      rw [Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩]
    have hp₁_right : ∀ y ∈ W', p₁ y = 0 := fun y hy => by
      change ((Submodule.projectionOnto W W' hcompl y : W) : V) = 0
      rw [Submodule.projectionOnto_apply_right hcompl ⟨y, hy⟩]; rfl
    have hp₂_left : ∀ y ∈ W', p₂ y = y := fun y hy => by
      change ((Submodule.projectionOnto W' W hcompl.symm y : W') : V) = y
      rw [Submodule.projectionOnto_apply_left hcompl.symm ⟨y, hy⟩]
    have hp₂_right : ∀ x ∈ W, p₂ x = 0 := fun x hx => by
      change ((Submodule.projectionOnto W' W hcompl.symm x : W') : V) = 0
      rw [Submodule.projectionOnto_apply_right hcompl.symm ⟨x, hx⟩]; rfl
    have hp₁_inter : ∀ g, p₁.comp (ρ g) = (ρ g).comp p₁ := by
      intro g
      ext v
      obtain ⟨x, hx, y, hy, rfl⟩ : ∃ x ∈ W, ∃ y ∈ W', x + y = v := by
        have hv : v ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
        exact Submodule.mem_sup.mp hv
      simp only [LinearMap.comp_apply, map_add, hp₁_left x hx, hp₁_right y hy,
        hp₁_left (ρ g x) (hW g x hx), hp₁_right (ρ g y) (hW'inv g y hy), map_zero, add_zero]
    have hp₂_inter : ∀ g, p₂.comp (ρ g) = (ρ g).comp p₂ := by
      intro g
      ext v
      obtain ⟨x, hx, y, hy, rfl⟩ : ∃ x ∈ W, ∃ y ∈ W', x + y = v := by
        have hv : v ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
        exact Submodule.mem_sup.mp hv
      simp only [LinearMap.comp_apply, map_add, hp₂_left y hy, hp₂_right x hx,
        hp₂_left (ρ g y) (hW'inv g y hy), hp₂_right (ρ g x) (hW g x hx), map_zero, zero_add]
    let f₁ : IntertwiningMap ρ ρ := ⟨p₁, hp₁_inter⟩
    let f₂ : IntertwiningMap ρ ρ := ⟨p₂, hp₂_inter⟩
    have hli : LinearIndependent ℂ ![f₁, f₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hval : c 0 • f₁ + c 1 • f₂ = 0 := by
        simpa [Fin.sum_univ_two] using hc
      fin_cases i
      · have h0 : (c 0 • f₁ + c 1 • f₂).toLinearMap w = 0 :=
          congrArg (fun (f : IntertwiningMap ρ ρ) => f.toLinearMap w) hval
        change c 0 • p₁ w + c 1 • p₂ w = 0 at h0
        rw [hp₁_left w hwW, hp₂_right w hwW, smul_zero, add_zero] at h0
        exact (smul_eq_zero.mp h0).resolve_right hw0
      · have h0 : (c 0 • f₁ + c 1 • f₂).toLinearMap w' = 0 :=
          congrArg (fun (f : IntertwiningMap ρ ρ) => f.toLinearMap w') hval
        change c 0 • p₁ w' + c 1 • p₂ w' = 0 at h0
        rw [hp₁_right w' hw'W', hp₂_left w' hw'W', smul_zero, zero_add] at h0
        exact (smul_eq_zero.mp h0).resolve_right hw'0
    have hle : 2 ≤ Module.finrank ℂ (IntertwiningMap ρ ρ) := by
      simpa using hli.fintype_card_le_finrank
    omega

lemma isIrrep_iff_char_norm {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    IsIrrep ρ ↔ ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Fintype.card G : ℂ) := by
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  have hchar := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [isIrrep_iff_finrank_intertwining_eq_one]
  constructor
  · intro h1
    rw [h1, Nat.cast_one] at hchar
    have hmul := congrArg (fun z : ℂ => (Nat.card G : ℂ) * z) hchar
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, Nat.card_eq_fintype_card] at hmul
    exact hmul
  · intro hsum
    rw [← Nat.card_eq_fintype_card] at hsum
    rw [hsum, inv_mul_cancel₀ hcard] at hchar
    exact_mod_cast hchar.symm

lemma exists_min_subrep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ G V) :
    ∃ W : Subrepresentation ρ, IsIrrep W.toRepresentation := by
  let S : Set ℕ := {d | ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ Module.finrank ℂ W.toSubmodule = d}
  have hSne : S.Nonempty := ⟨Module.finrank ℂ V, ⊤, by
    intro h
    have h1 : (⊤ : Submodule ℂ V) = ⊥ := congrArg Subrepresentation.toSubmodule h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hvbot : v ∈ (⊥ : Submodule ℂ V) := by rw [← h1]; trivial
    exact hv ((Submodule.mem_bot ℂ).mp hvbot), finrank_top ℂ V⟩
  obtain ⟨W, hWne, hWdim⟩ := Nat.sInf_mem hSne
  refine ⟨W, ?_, fun U hU => ?_⟩
  · have hWsubne : W.toSubmodule ≠ ⊥ := fun h => hWne (Subrepresentation.toSubmodule_injective h)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWsubne
    exact ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  · by_cases hUbot : U = ⊥
    · exact Or.inl hUbot
    · right
      let U' : Subrepresentation ρ :=
        ⟨U.map W.toSubmodule.subtype, fun g v hv => by
          obtain ⟨⟨x, hxW⟩, hxU, rfl⟩ := Submodule.mem_map.mp hv
          exact Submodule.mem_map.mpr
            ⟨⟨ρ g x, W.apply_mem_toSubmodule g hxW⟩, hU g ⟨x, hxW⟩ hxU, rfl⟩⟩
      have hU'ne : U' ≠ ⊥ := by
        intro hbot
        apply hUbot
        ext ⟨x, hxW⟩
        have heq0 : U'.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
        simp only [Submodule.mem_bot]
        constructor
        · intro hxU
          have hxmem : x ∈ U'.toSubmodule := ⟨⟨x, hxW⟩, hxU, rfl⟩
          rw [heq0, Submodule.mem_bot] at hxmem
          exact Subtype.ext hxmem
        · intro hx0
          rw [hx0]
          exact U.zero_mem
      have hU'le : U'.toSubmodule ≤ W.toSubmodule := by
        rintro _ ⟨⟨x, hxW⟩, _, rfl⟩; exact hxW
      have hle1 : Module.finrank ℂ W.toSubmodule ≤ Module.finrank ℂ U'.toSubmodule := by
        rw [hWdim]
        exact Nat.sInf_le ⟨U', hU'ne, rfl⟩
      have heq_sub : U'.toSubmodule = W.toSubmodule :=
        Submodule.eq_of_le_of_finrank_le hU'le hle1
      rw [Submodule.eq_top_iff']
      intro ⟨x, hxW⟩
      have hxU' : x ∈ U'.toSubmodule := by rw [heq_sub]; exact hxW
      rcases hxU' with ⟨⟨y, hyW⟩, hyU, hxy⟩
      have : (⟨x, hxW⟩ : W.toSubmodule) = ⟨y, hyW⟩ := Subtype.ext hxy.symm
      rwa [this]

lemma maxDeg_prod (G₁ G₂ : Type) [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂] :
    maxDeg (G₁ × G₂) = maxDeg G₁ * maxDeg G₂ := by
  apply maxDeg_eq_of_bounds
  · obtain ⟨V₁, h1a, h1b, h1c, ρ₁, hirr₁, hdim₁⟩ := exists_mem_degSet_eq_maxDeg G₁
    obtain ⟨V₂, h2a, h2b, h2c, ρ₂, hirr₂, hdim₂⟩ := exists_mem_degSet_eq_maxDeg G₂
    let ρ : Representation ℂ (G₁ × G₂) (V₁ ⊗[ℂ] V₂) :=
      Representation.tprod (ρ₁.comp (MonoidHom.fst G₁ G₂)) (ρ₂.comp (MonoidHom.snd G₁ G₂))
    refine ⟨V₁ ⊗[ℂ] V₂, inferInstance, inferInstance, inferInstance, ρ, ?_, ?_⟩
    · rw [isIrrep_iff_char_norm]
      have h1 := (isIrrep_iff_char_norm ρ₁).mp hirr₁
      have h2 := (isIrrep_iff_char_norm ρ₂).mp hirr₂
      have hch : ∀ p : G₁ × G₂, ρ.character p = ρ₁.character p.1 * ρ₂.character p.2 := by
        intro p
        have ht := congrFun (Representation.char_tensor
          (ρ₁.comp (MonoidHom.fst G₁ G₂) : Representation ℂ (G₁ × G₂) V₁)
          (ρ₂.comp (MonoidHom.snd G₁ G₂) : Representation ℂ (G₁ × G₂) V₂)) p
        exact ht
      simp_rw [hch, Prod.fst_inv, Prod.snd_inv]
      calc ∑ p : G₁ × G₂, (ρ₁.character p.1 * ρ₂.character p.2) *
            (ρ₁.character p.1⁻¹ * ρ₂.character p.2⁻¹)
          = ∑ g₁ : G₁, ∑ g₂ : G₂, (ρ₁.character g₁ * ρ₁.character g₁⁻¹) *
            (ρ₂.character g₂ * ρ₂.character g₂⁻¹) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
            ring
        _ = (∑ g₁ : G₁, ρ₁.character g₁ * ρ₁.character g₁⁻¹) *
            (∑ g₂ : G₂, ρ₂.character g₂ * ρ₂.character g₂⁻¹) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun g₁ _ => (Finset.mul_sum _ _ _).symm
        _ = (Fintype.card G₁ : ℂ) * (Fintype.card G₂ : ℂ) := by rw [h1, h2]
        _ = (Fintype.card (G₁ × G₂) : ℂ) := by simp
    · rw [Module.finrank_tensorProduct, hdim₁, hdim₂]
  · rintro d ⟨V, hVa, hVb, hVc, ρ, hirr, rfl⟩
    have : Nontrivial V := hirr.1
    let ρ₁ : Representation ℂ G₁ V := ρ.comp (MonoidHom.inl G₁ G₂)
    obtain ⟨W₁, hW₁irr⟩ := exists_min_subrep ρ₁
    have hW₁_le : Module.finrank ℂ W₁.toSubmodule ≤ maxDeg G₁ :=
      le_maxDeg ⟨W₁.toSubmodule, inferInstance, inferInstance, inferInstance,
        W₁.toRepresentation, hW₁irr, rfl⟩
    let HomSpace := IntertwiningMap W₁.toRepresentation ρ₁
    have hHom_fd : FiniteDimensional ℂ HomSpace := by
      let emb : HomSpace →ₗ[ℂ] (W₁.toSubmodule →ₗ[ℂ] V) :=
        { toFun := fun f => f.toLinearMap
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective emb := fun f g h => by
        ext x; exact congrArg (fun L : W₁.toSubmodule →ₗ[ℂ] V => L x) h
      exact FiniteDimensional.of_injective emb hinj
    let σ : Representation ℂ G₂ HomSpace :=
      { toFun := fun g₂ =>
          { toFun := fun f =>
              { toFun := fun w => ρ (1, g₂) (f.toLinearMap w)
                map_add' := fun x y => by simp
                map_smul' := fun c x => by simp
                isIntertwining' := fun g₁ => by
                  ext w
                  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
                  have hcomm : ((1 : G₁), g₂) * (g₁, 1) = (g₁, 1) * (1, g₂) := by simp
                  have h1 := congrArg (fun g => ρ g (f.toLinearMap w)) hcomm
                  simp only [map_mul, Module.End.mul_apply] at h1
                  have hf : f.toLinearMap (W₁.toRepresentation g₁ w) = ρ (g₁, 1) (f.toLinearMap w) :=
                    congrArg (fun L : W₁.toSubmodule →ₗ[ℂ] V => L w) (f.isIntertwining' g₁)
                  calc ρ (1, g₂) (f.toLinearMap (W₁.toRepresentation g₁ w))
                      = ρ (1, g₂) (ρ (g₁, 1) (f.toLinearMap w)) := by rw [hf]
                    _ = ρ (g₁, 1) (ρ (1, g₂) (f.toLinearMap w)) := h1 }
            map_add' := fun f₁ f₂ => by ext w; exact map_add (ρ (1, g₂)) _ _
            map_smul' := fun c f => by ext w; exact map_smul (ρ (1, g₂)) _ _ }
        map_one' := by
          ext f w
          change ρ (1, 1) (f.toLinearMap w) = f.toLinearMap w
          have h1 : ((1 : G₁), (1 : G₂)) = 1 := rfl
          rw [h1, map_one, Module.End.one_apply]
        map_mul' := fun g₂ g₂' => by
          ext f w
          change ρ (1, g₂ * g₂') (f.toLinearMap w) = ρ (1, g₂) (ρ (1, g₂') (f.toLinearMap w))
          have hmul : ((1 : G₁), g₂ * g₂') = (1, g₂) * (1, g₂') := by simp
          rw [hmul, map_mul, Module.End.mul_apply] }
    have hHom_nt : Nontrivial HomSpace := by
      have : Nontrivial W₁.toSubmodule := hW₁irr.1
      let incl : HomSpace :=
        { toLinearMap := W₁.toSubmodule.subtype
          isIntertwining' := fun g₁ => by ext ⟨x, hx⟩; rfl }
      have hincl : incl ≠ 0 := by
        intro h0
        obtain ⟨w, hw⟩ := exists_ne (0 : W₁.toSubmodule)
        have := congrArg (fun f : HomSpace => f.toLinearMap w) h0
        exact hw (Subtype.ext this)
      exact ⟨⟨incl, 0, hincl⟩⟩
    obtain ⟨U₀, hU₀irr⟩ := exists_min_subrep σ
    have hU₀_le : Module.finrank ℂ U₀.toSubmodule ≤ maxDeg G₂ :=
      le_maxDeg ⟨U₀.toSubmodule, inferInstance, inferInstance, inferInstance,
        U₀.toRepresentation, hU₀irr, rfl⟩
    let evalBilin : W₁.toSubmodule →ₗ[ℂ] U₀.toSubmodule →ₗ[ℂ] V :=
      { toFun := fun w =>
          { toFun := fun f => f.val.toLinearMap w
            map_add' := fun f₁ f₂ => rfl
            map_smul' := fun c f => rfl }
        map_add' := fun w₁ w₂ => by ext f; exact map_add f.val.toLinearMap w₁ w₂
        map_smul' := fun c w => by ext f; exact map_smul f.val.toLinearMap c w }
    let Φ : W₁.toSubmodule ⊗[ℂ] U₀.toSubmodule →ₗ[ℂ] V := TensorProduct.lift evalBilin
    have hΦ_range_inv : ∀ g : G₁ × G₂, ∀ v ∈ LinearMap.range Φ, ρ g v ∈ LinearMap.range Φ := by
      rintro ⟨g₁, g₂⟩ _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul w f =>
        refine ⟨(W₁.toRepresentation g₁ w) ⊗ₜ[ℂ] (U₀.toRepresentation g₂ f), ?_⟩
        simp only [Φ, TensorProduct.lift.tmul, evalBilin, LinearMap.coe_mk, AddHom.coe_mk]
        change ρ (1, g₂) (f.val.toLinearMap (W₁.toRepresentation g₁ w)) =
          ρ (g₁, g₂) (f.val.toLinearMap w)
        have hf : f.val.toLinearMap (W₁.toRepresentation g₁ w) = ρ (g₁, 1) (f.val.toLinearMap w) :=
          congrArg (fun L : W₁.toSubmodule →ₗ[ℂ] V => L w) (f.val.isIntertwining' g₁)
        rw [hf]
        have hmul : (1, g₂) * (g₁, 1) = (g₁, g₂) := by simp
        rw [← Module.End.mul_apply, ← map_mul, hmul]
      | add t₁ t₂ ht₁ ht₂ =>
        rw [map_add, map_add]
        exact (LinearMap.range Φ).add_mem ht₁ ht₂
    have hΦ_ne_bot : LinearMap.range Φ ≠ ⊥ := by
      have : Nontrivial U₀.toSubmodule := hU₀irr.1
      obtain ⟨f, hf0⟩ := exists_ne (0 : U₀.toSubmodule)
      have hfval0 : f.val ≠ 0 := fun h => hf0 (Subtype.ext h)
      have ⟨w, hfw⟩ : ∃ w : W₁.toSubmodule, f.val.toLinearMap w ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hfval0
        ext w; exact hall w
      intro hbot
      have hmem : f.val.toLinearMap w ∈ LinearMap.range Φ := ⟨w ⊗ₜ[ℂ] f, by simp [Φ, evalBilin]⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hfw hmem
    have hΦ_top : LinearMap.range Φ = ⊤ := (hirr.2 _ hΦ_range_inv).resolve_left hΦ_ne_bot
    have hle : Module.finrank ℂ V ≤ Module.finrank ℂ (W₁.toSubmodule ⊗[ℂ] U₀.toSubmodule) := by
      have h1 := LinearMap.finrank_range_le Φ
      rwa [hΦ_top, finrank_top] at h1
    rw [Module.finrank_tensorProduct] at hle
    exact hle.trans (Nat.mul_le_mul hW₁_le hU₀_le)

lemma finrank_le_index_of_abelian {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (hirr : IsIrrep ρ)
    (A : Subgroup G) (hA : ∀ x y : A, x * y = y * x) :
    Module.finrank ℂ V ≤ A.index := by
  have : Nontrivial V := hirr.1
  have : IsMulCommutative A := ⟨⟨hA⟩⟩
  obtain ⟨L, hLirr⟩ := exists_min_subrep (ρ.comp A.subtype)
  have : Representation.IsIrreducible L.toRepresentation :=
    (isIrrep_iff_isIrreducible _).mp hLirr
  have : Nontrivial L.toSubmodule := hLirr.1
  have hL1 : Module.finrank ℂ L.toSubmodule = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative L.toRepresentation
  obtain ⟨v₀, hv₀ne⟩ := exists_ne (0 : L.toSubmodule)
  have hv₀_val_ne : v₀.val ≠ 0 := fun h => hv₀ne (Subtype.ext h)
  have hA_scale : ∀ a : A, ∃ c : ℂ, ρ a v₀.val = c • v₀.val := by
    intro a
    have hmem : ⟨ρ a v₀.val, L.apply_mem_toSubmodule a v₀.property⟩ ∈ (⊤ : Submodule ℂ L.toSubmodule) :=
      trivial
    have hspan : Submodule.span ℂ ({v₀} : Set L.toSubmodule) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hL1, finrank_span_singleton hv₀ne]
    rw [← hspan, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  let W : Submodule ℂ V :=
    Submodule.span ℂ (Set.range fun q : G ⧸ A => ρ (Quotient.out q) v₀.val)
  have hW_inv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    intro g w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨q, rfl⟩
      let g' : G := g * Quotient.out q
      let q' : G ⧸ A := QuotientGroup.mk g'
      have hrel : (Quotient.out q')⁻¹ * g' ∈ A := by
        rw [← QuotientGroup.eq]
        exact Quotient.out_eq q'
      let a : A := ⟨(Quotient.out q')⁻¹ * g', hrel⟩
      have hfact : g' = Quotient.out q' * a := by simp [a]
      obtain ⟨c, hc⟩ := hA_scale a
      have heq : ρ g (ρ (Quotient.out q) v₀.val) = c • ρ (Quotient.out q') v₀.val := by
        rw [← Module.End.mul_apply, ← map_mul]
        change ρ g' v₀.val = _
        rw [hfact, map_mul, Module.End.mul_apply, hc, map_smul]
      rw [heq]
      exact W.smul_mem c (Submodule.subset_span ⟨q', rfl⟩)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact W.smul_mem c hx
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    let q0 : G ⧸ A := QuotientGroup.mk (1 : G)
    have hmem : ρ (Quotient.out q0) v₀.val ∈ W := Submodule.subset_span ⟨q0, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hzero : v₀.val = 0 := by
      have := congrArg (ρ (Quotient.out q0)⁻¹) hmem
      simpa [← Module.End.mul_apply, ← map_mul] using this
    exact hv₀_val_ne hzero
  have hW_top : W = ⊤ := (hirr.2 W hW_inv).resolve_left hW_ne
  classical
  have hfin : Module.finrank ℂ W ≤ Fintype.card (G ⧸ A) := by
    have hspan : W = Submodule.span ℂ
        ((Finset.univ.image fun q : G ⧸ A => ρ (Quotient.out q) v₀.val : Finset V) : Set V) := by
      simp [W]
    rw [hspan]
    exact (finrank_span_le_card _).trans (by
      have hc : (Finset.univ.image fun q : G ⧸ A => ρ (Quotient.out q) v₀.val).card ≤
          Fintype.card (G ⧸ A) := Finset.card_image_le.trans (by simp)
      simpa using hc)
  rw [hW_top, finrank_top] at hfin
  rwa [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

lemma exists_complex_pow_eq (w : ℂˣ) (m : ℕ) (hm : 0 < m) : ∃ z : ℂˣ, z ^ m = w := by
  have hw0 : (w : ℂ) ≠ 0 := w.ne_zero
  let z0 : ℂ := Complex.exp (Complex.log (w : ℂ) / (m : ℂ))
  have hz0 : z0 ≠ 0 := Complex.exp_ne_zero _
  refine ⟨Units.mk0 z0 hz0, Units.ext ?_⟩
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, z0, ← Complex.exp_nat_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [mul_div_cancel₀ _ hmC, Complex.exp_log hw0]

lemma exists_char_extension {A : Type} [CommGroup A] [Fintype A]
    (N : Subgroup A) (χ : N →* ℂˣ) :
    ∃ η : A →* ℂˣ, ∀ x : N, η x = χ x := by
  classical
  suffices ∀ n : ℕ, ∀ (M : Subgroup A), Fintype.card (A ⧸ M) = n →
      ∀ (φ : M →* ℂˣ), ∃ η : A →* ℂˣ, ∀ x : M, η x = φ x by
    exact this (Fintype.card (A ⧸ N)) N rfl χ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hcard φ
    by_cases htop : M = ⊤
    · refine ⟨{ toFun := fun a => φ ⟨a, htop ▸ Subgroup.mem_top a⟩
                map_one' := φ.map_one
                map_mul' := fun a b => by
                  exact φ.map_mul ⟨a, htop ▸ Subgroup.mem_top a⟩ ⟨b, htop ▸ Subgroup.mem_top b⟩ },
        fun x => by simp⟩
    · have ⟨g, hg⟩ : ∃ g : A, g ∉ M := by
        by_contra hall
        push Not at hall
        exact htop (eq_top_iff.mpr fun a _ => hall a)
      let gbar : A ⧸ M := QuotientGroup.mk g
      let m : ℕ := orderOf gbar
      have hm_pos : 0 < m := orderOf_pos gbar
      have hgm : g ^ m ∈ M := by
        have h1 : gbar ^ m = 1 := pow_orderOf_eq_one gbar
        have h2 : (QuotientGroup.mk (g ^ m) : A ⧸ M) = 1 := by
          simpa [gbar, map_pow] using h1
        exact (QuotientGroup.eq_one_iff (g ^ m)).mp h2
      have hmin : ∀ r : ℤ, g ^ r ∈ M → (m : ℤ) ∣ r := by
        intro r hr
        have h1 : gbar ^ r = 1 := by
          have : (QuotientGroup.mk (g ^ r) : A ⧸ M) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hr
          simpa [gbar, map_zpow] using this
        exact orderOf_dvd_iff_zpow_eq_one.mpr h1
      obtain ⟨z, hz⟩ := exists_complex_pow_eq (φ ⟨g ^ m, hgm⟩) m hm_pos
      let M' : Subgroup A := M ⊔ Subgroup.zpowers g
      have hmemM' : ∀ x : A, x ∈ M' ↔ ∃ y : A, ∃ r : ℤ, y ∈ M ∧ x = y * g ^ r := by
        intro x
        rw [Subgroup.mem_sup]
        constructor
        · rintro ⟨y, hy, w, ⟨r, rfl⟩, rfl⟩
          exact ⟨y, r, hy, rfl⟩
        · rintro ⟨y, r, hy, rfl⟩
          exact ⟨y, hy, g ^ r, ⟨r, rfl⟩, rfl⟩
      have hwell : ∀ (y₁ y₂ : A) (hy₁ : y₁ ∈ M) (hy₂ : y₂ ∈ M) (r₁ r₂ : ℤ),
          y₁ * g ^ r₁ = y₂ * g ^ r₂ → φ ⟨y₁, hy₁⟩ * z ^ r₁ = φ ⟨y₂, hy₂⟩ * z ^ r₂ := by
        intro y₁ y₂ hy₁ hy₂ r₁ r₂ heq
        have hgr_eq : g ^ (r₁ - r₂) = y₁⁻¹ * y₂ := by
          rw [zpow_sub]
          calc g ^ r₁ * (g ^ r₂)⁻¹ = y₁⁻¹ * (y₁ * g ^ r₁) * (g ^ r₂)⁻¹ := by group
            _ = y₁⁻¹ * (y₂ * g ^ r₂) * (g ^ r₂)⁻¹ := by rw [heq]
            _ = y₁⁻¹ * y₂ := by group
        have hgr : g ^ (r₁ - r₂) ∈ M := hgr_eq ▸ M.mul_mem (M.inv_mem hy₁) hy₂
        obtain ⟨k, hk⟩ := hmin (r₁ - r₂) hgr
        have hval : (φ ⟨y₁, hy₁⟩)⁻¹ * φ ⟨y₂, hy₂⟩ = φ ⟨g ^ (r₁ - r₂), hgr⟩ := by
          rw [← map_inv, ← map_mul]
          congr 1; exact Subtype.ext hgr_eq.symm
        have hzk : z ^ (r₁ - r₂) = φ ⟨g ^ (r₁ - r₂), hgr⟩ := by
          have h1 : z ^ (r₁ - r₂) = (z ^ m) ^ k := by rw [hk, zpow_mul, zpow_natCast]
          rw [h1, hz, ← map_zpow]
          congr 1
          apply Subtype.ext
          change (g ^ m) ^ k = g ^ (r₁ - r₂)
          rw [hk, zpow_mul, zpow_natCast]
        have hdiff : (φ ⟨y₁, hy₁⟩)⁻¹ * φ ⟨y₂, hy₂⟩ = z ^ r₁ * (z ^ r₂)⁻¹ := by
          rw [hval, ← hzk, zpow_sub]
        calc φ ⟨y₁, hy₁⟩ * z ^ r₁ = φ ⟨y₁, hy₁⟩ * (z ^ r₁ * (z ^ r₂)⁻¹) * z ^ r₂ := by group
          _ = φ ⟨y₁, hy₁⟩ * ((φ ⟨y₁, hy₁⟩)⁻¹ * φ ⟨y₂, hy₂⟩) * z ^ r₂ := by rw [← hdiff]
          _ = φ ⟨y₂, hy₂⟩ * z ^ r₂ := by group
      let φ'fun : M' → ℂˣ := fun x =>
        let h := (hmemM' x.val).mp x.property
        φ ⟨h.choose, h.choose_spec.choose_spec.1⟩ * z ^ h.choose_spec.choose
      have hφ'eval : ∀ (y : A) (hy : y ∈ M) (r : ℤ) (hx : y * g ^ r ∈ M'),
          φ'fun ⟨y * g ^ r, hx⟩ = φ ⟨y, hy⟩ * z ^ r := by
        intro y hy r hx
        dsimp [φ'fun]
        set h := (hmemM' (y * g ^ r)).mp hx
        exact hwell h.choose y h.choose_spec.choose_spec.1 hy h.choose_spec.choose r
          h.choose_spec.choose_spec.2.symm
      let φ' : M' →* ℂˣ :=
        { toFun := φ'fun
          map_one' := by
            have h1 : (1 : A) = 1 * g ^ (0 : ℤ) := by simp
            have hmem1 : 1 * g ^ (0 : ℤ) ∈ M' := h1 ▸ M'.one_mem
            have heq1 : (1 : M') = ⟨1 * g ^ (0 : ℤ), hmem1⟩ := Subtype.ext h1
            rw [heq1, hφ'eval 1 M.one_mem 0 hmem1]
            change φ 1 * z ^ (0 : ℤ) = 1
            rw [map_one, zpow_zero, mul_one]
          map_mul' := fun x₁ x₂ => by
            obtain ⟨y₁, r₁, hy₁, hx₁⟩ := (hmemM' x₁.val).mp x₁.property
            obtain ⟨y₂, r₂, hy₂, hx₂⟩ := (hmemM' x₂.val).mp x₂.property
            have hmul : (x₁ * x₂).val = (y₁ * y₂) * g ^ (r₁ + r₂) := by
              change x₁.val * x₂.val = _
              rw [hx₁, hx₂, zpow_add]
              ac_rfl
            have heq1 : x₁ = ⟨y₁ * g ^ r₁, hx₁ ▸ x₁.property⟩ := Subtype.ext hx₁
            have heq2 : x₂ = ⟨y₂ * g ^ r₂, hx₂ ▸ x₂.property⟩ := Subtype.ext hx₂
            have heq12 : x₁ * x₂ = ⟨(y₁ * y₂) * g ^ (r₁ + r₂), hmul ▸ (x₁ * x₂).property⟩ :=
              Subtype.ext hmul
            rw [heq12, hφ'eval (y₁ * y₂) (M.mul_mem hy₁ hy₂) (r₁ + r₂), heq1,
              hφ'eval y₁ hy₁ r₁, heq2, hφ'eval y₂ hy₂ r₂]
            have : φ ⟨y₁ * y₂, M.mul_mem hy₁ hy₂⟩ = φ ⟨y₁, hy₁⟩ * φ ⟨y₂, hy₂⟩ :=
              φ.map_mul ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
            rw [this, zpow_add]
            ac_rfl }
      have hMle : M ≤ M' := le_sup_left
      have hgM' : g ∈ M' := (le_sup_right : Subgroup.zpowers g ≤ M') (Subgroup.mem_zpowers g)
      have hMlt : M < M' := lt_of_le_of_ne hMle fun heq => hg (heq ▸ hgM')
      have hcard_lt : Fintype.card (A ⧸ M') < n := by
        rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
        have h1 : M.index * Nat.card M = Nat.card A := Subgroup.index_mul_card M
        have h2 : M'.index * Nat.card M' = Nat.card A := Subgroup.index_mul_card M'
        have hcardM_lt : Nat.card M < Nat.card M' := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hMlt)
        have hM'pos : 0 < Nat.card M' := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
        have hidx_pos : 0 < M'.index := by
          rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]; exact Fintype.card_pos
        nlinarith
      obtain ⟨η, hη⟩ := ih (Fintype.card (A ⧸ M')) hcard_lt M' rfl φ'
      refine ⟨η, fun x => ?_⟩
      have hx' : x.val ∈ M' := hMle x.property
      have h1 : η x.val = φ' ⟨x.val, hx'⟩ := hη ⟨x.val, hx'⟩
      have h2 : x.val = x.val * g ^ (0 : ℤ) := by simp
      have hmemx : x.val * g ^ (0 : ℤ) ∈ M' := h2 ▸ hx'
      have heqx : (⟨x.val, hx'⟩ : M') = ⟨x.val * g ^ (0 : ℤ), hmemx⟩ := Subtype.ext h2
      rw [h1]
      change φ'fun ⟨x.val, hx'⟩ = φ x
      rw [heqx, hφ'eval x.val x.property 0 hmemx, zpow_zero, mul_one]

lemma finite_hom_units_complex (A : Type) [Group A] [Fintype A] : Finite (A →* ℂˣ) := by
  let n : ℕ+ := ⟨Fintype.card A, Fintype.card_pos⟩
  let f : (A →* ℂˣ) → (A → rootsOfUnity n ℂ) := fun χ a =>
    ⟨χ a, by
      rw [mem_rootsOfUnity]
      have : a ^ (n : ℕ) = 1 := pow_card_eq_one
      rw [← map_pow, this, map_one]⟩
  have hinj : Function.Injective f := fun χ₁ χ₂ h => by
    ext a
    exact congrArg (fun g : A → rootsOfUnity n ℂ => ((g a : ℂˣ) : ℂ)) h
  exact Finite.of_injective f hinj

def weightSpace {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) (χ : A →* ℂˣ) : Submodule ℂ V where
  carrier := {v | ∀ a : A, ρ a v = (χ a : ℂ) • v}
  add_mem' hx hy a := by rw [map_add, hx a, hy a, smul_add]
  zero_mem' a := by simp
  smul_mem' c x hx a := by rw [map_smul, hx a, smul_comm]

noncomputable def weightProj {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A] (χ : A →* ℂˣ) : V →ₗ[ℂ] V :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a : A, ((χ a)⁻¹ : ℂ) • ρ a

lemma weightProj_apply {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A] (χ : A →* ℂˣ) (v : V) :
    weightProj ρ A χ v = (Fintype.card A : ℂ)⁻¹ • ∑ a : A, ((χ a)⁻¹ : ℂ) • ρ a v := by
  simp [weightProj]

lemma weightProj_mem {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A] (χ : A →* ℂˣ) (v : V) :
    weightProj ρ A χ v ∈ weightSpace ρ A χ := by
  intro b
  simp only [weightProj_apply, map_smul, map_sum, ← Module.End.mul_apply, ← map_mul]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_bijective (fun a : A => b * a)
    (Group.mulLeft_bijective b) _ _ fun a => ?_
  simp only [Subgroup.coe_mul, smul_smul]
  congr 1
  rw [map_mul, Units.val_mul, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (χ b).ne_zero, one_mul]

lemma weightProj_of_mem {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A] (χ : A →* ℂˣ)
    {v : V} (hv : v ∈ weightSpace ρ A χ) :
    weightProj ρ A χ v = v := by
  rw [weightProj_apply]
  have hterm : ∀ a : A, ((χ a)⁻¹ : ℂ) • ρ a v = v := by
    intro a
    rw [hv a, smul_smul, inv_mul_cancel₀ (χ a).ne_zero, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := A))), one_smul]

lemma weightProj_of_mem_ne {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A] {χ₁ χ₂ : A →* ℂˣ}
    (hne : χ₁ ≠ χ₂) {v : V} (hv : v ∈ weightSpace ρ A χ₂) :
    weightProj ρ A χ₁ v = 0 := by
  have ⟨b, hb⟩ : ∃ b : A, χ₁ b ≠ χ₂ b := by
    by_contra hall
    push Not at hall
    exact hne (MonoidHom.ext hall)
  rw [weightProj_apply]
  have hsum : ∑ a : A, ((χ₁ a)⁻¹ : ℂ) • ρ a v =
      (∑ a : A, ((χ₁ a)⁻¹ : ℂ) * (χ₂ a : ℂ)) • v := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hv a, smul_smul]
  rw [hsum]
  set S : ℂ := ∑ a : A, ((χ₁ a)⁻¹ : ℂ) * (χ₂ a : ℂ)
  have hshift : (((χ₁ b)⁻¹ : ℂ) * (χ₂ b : ℂ)) * S = S := by
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective (fun a : A => b * a) (Group.mulLeft_bijective b) _ _ fun a => ?_
    simp only [map_mul, Units.val_mul, mul_inv]
    ring
  have hne1 : ((χ₁ b)⁻¹ : ℂ) * (χ₂ b : ℂ) ≠ 1 := by
    intro h1
    apply hb
    apply Units.ext
    have h2 : (χ₁ b : ℂ) * (((χ₁ b)⁻¹ : ℂ) * (χ₂ b : ℂ)) = (χ₁ b : ℂ) * 1 :=
      congrArg ((χ₁ b : ℂ) * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ (χ₁ b).ne_zero, one_mul, mul_one] at h2
    exact h2.symm
  have hS0 : S = 0 := by
    have : (((χ₁ b)⁻¹ : ℂ) * (χ₂ b : ℂ) - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1)
  simp [hS0]

lemma iSupIndep_weightSpace {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A] :
    iSupIndep (weightSpace ρ A) := by
  intro χ
  rw [Submodule.disjoint_def]
  intro v hv1 hv2
  have h1 : weightProj ρ A χ v = v := weightProj_of_mem ρ A χ hv1
  have h2 : weightProj ρ A χ v = 0 := by
    have hker : (⨆ (χ' : A →* ℂˣ) (_ : χ' ≠ χ), weightSpace ρ A χ') ≤
        LinearMap.ker (weightProj ρ A χ) := by
      refine iSup₂_le fun χ' hne => ?_
      intro x hx
      exact weightProj_of_mem_ne ρ A hne.symm hx
    exact hker hv2
  rw [← h1, h2]

lemma iSup_weightSpace_eq_top {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A]
    (hA : ∀ x y : A, x * y = y * x) :
    ⨆ χ : A →* ℂˣ, weightSpace ρ A χ = ⊤ := by
  let W : Submodule ℂ V := ⨆ χ : A →* ℂˣ, weightSpace ρ A χ
  have hW_inv : ∀ a : A, ∀ v ∈ W, ρ a v ∈ W := by
    intro a v hv
    have hle : W ≤ (W.comap (ρ a)) := by
      refine iSup_le fun χ => ?_
      intro x hx
      change ρ a x ∈ W
      rw [hx a]
      exact W.smul_mem _ (le_iSup (weightSpace ρ A) χ hx)
    exact hle hv
  obtain ⟨W', hW'inv, hcompl⟩ := exists_compl_subrep (ρ.comp A.subtype) W hW_inv
  by_contra hne
  have hW'ne : W' ≠ ⊥ := by
    intro hbot
    apply hne
    change W = ⊤
    rw [← hcompl.sup_eq_top, hbot, sup_bot_eq]
  obtain ⟨x, hxW', hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'ne
  have : Nontrivial W' := ⟨⟨⟨x, hxW'⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  let S' : Subrepresentation (ρ.comp A.subtype) := ⟨W', hW'inv⟩
  have : IsMulCommutative A := ⟨⟨hA⟩⟩
  obtain ⟨L, hLirr⟩ := exists_min_subrep S'.toRepresentation
  have : Representation.IsIrreducible L.toRepresentation :=
    (isIrrep_iff_isIrreducible _).mp hLirr
  have : Nontrivial L.toSubmodule := hLirr.1
  have hL1 : Module.finrank ℂ L.toSubmodule = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative L.toRepresentation
  obtain ⟨v₀, hv₀ne⟩ := exists_ne (0 : L.toSubmodule)
  have hv₀_val_ne : v₀.val.val ≠ 0 := fun h => hv₀ne (Subtype.ext (Subtype.ext h))
  have hscale : ∀ a : A, ∃ c : ℂ, ρ a v₀.val.val = c • v₀.val.val := by
    intro a
    have hspan : Submodule.span ℂ ({v₀} : Set L.toSubmodule) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hL1, finrank_span_singleton hv₀ne]
    have hmem : L.toRepresentation a v₀ ∈ Submodule.span ℂ ({v₀} : Set L.toSubmodule) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, (congrArg (fun u : L.toSubmodule => u.val.val) hc).symm⟩
  choose cfun hcfun using hscale
  have hcfun_ne : ∀ a : A, cfun a ≠ 0 := by
    intro a hc0
    have h1 := hcfun a
    rw [hc0, zero_smul] at h1
    have h2 := congrArg (ρ a⁻¹) h1
    simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply, map_zero] at h2
    exact hv₀_val_ne h2
  let χ : A →* ℂˣ :=
    { toFun := fun a => Units.mk0 (cfun a) (hcfun_ne a)
      map_one' := Units.ext <| by
        have h1 := hcfun 1
        simp only [OneMemClass.coe_one, map_one, Module.End.one_apply] at h1
        have h2 : (cfun 1 - 1) • v₀.val.val = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀_val_ne)
      map_mul' := fun a b => Units.ext <| by
        have h1 : cfun (a * b) • v₀.val.val = (cfun a * cfun b) • v₀.val.val := by
          rw [← hcfun (a * b), Subgroup.coe_mul, map_mul, Module.End.mul_apply,
            hcfun b, map_smul, hcfun a, smul_smul, mul_comm]
        have h2 : (cfun (a * b) - cfun a * cfun b) • v₀.val.val = 0 := by
          rw [sub_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀_val_ne) }
  have hv₀_in_W : v₀.val.val ∈ W :=
    le_iSup (weightSpace ρ A) χ fun a => by simpa [χ] using hcfun a
  have hv₀_in_W' : v₀.val.val ∈ W' := v₀.val.property
  have hdisj : v₀.val.val ∈ W ⊓ W' := ⟨hv₀_in_W, hv₀_in_W'⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hdisj
  exact hv₀_val_ne hdisj

lemma finrank_iSup_weightSpace {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A]
    (s : Finset (A →* ℂˣ)) :
    Module.finrank ℂ (⨆ χ ∈ s, weightSpace ρ A χ : Submodule ℂ V) =
      ∑ χ ∈ s, Module.finrank ℂ (weightSpace ρ A χ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert χ s hχ ih =>
    rw [Finset.sum_insert hχ]
    have hsup : (⨆ χ' ∈ insert χ s, weightSpace ρ A χ') =
        weightSpace ρ A χ ⊔ ⨆ χ' ∈ s, weightSpace ρ A χ' := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hsup]
    have hdisj : Disjoint (weightSpace ρ A χ) (⨆ χ' ∈ s, weightSpace ρ A χ') := by
      have hle : (⨆ χ' ∈ s, weightSpace ρ A χ') ≤
          ⨆ (χ' : A →* ℂˣ) (_ : χ' ≠ χ), weightSpace ρ A χ' := by
        refine iSup₂_le fun χ' hχ' => ?_
        have hne : χ' ≠ χ := fun heq => hχ (heq ▸ hχ')
        exact le_iSup₂ (f := fun (ψ : A →* ℂˣ) (_ : ψ ≠ χ) => weightSpace ρ A ψ) χ' hne
      exact (iSupIndep_weightSpace ρ A χ).mono_right hle
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (weightSpace ρ A χ) (⨆ χ' ∈ s, weightSpace ρ A χ')
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    rw [hadd, ih]

lemma finrank_eq_sum_weightSpace {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A]
    (hA : ∀ x y : A, x * y = y * x) [Fintype (A →* ℂˣ)] :
    Module.finrank ℂ V = ∑ χ : A →* ℂˣ, Module.finrank ℂ (weightSpace ρ A χ) := by
  have h1 := finrank_iSup_weightSpace ρ A Finset.univ
  have htop : (⨆ χ ∈ (Finset.univ : Finset (A →* ℂˣ)), weightSpace ρ A χ) = ⊤ := by
    simpa using iSup_weightSpace_eq_top ρ A hA
  rw [htop, finrank_top] at h1
  exact h1

/-! ### Induced representations and Mackey irreducibility criterion -/

def IndSpace {G : Type} [Group G] (H : Subgroup G) (lam : H →* ℂˣ) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ h : H, ∀ g : G, f (h * g) = (lam h : ℂ) * f g}
  add_mem' hf₁ hf₂ h g := by simp [hf₁ h g, hf₂ h g, mul_add]
  zero_mem' h g := by simp
  smul_mem' c f hf h g := by simp only [Pi.smul_apply, smul_eq_mul, hf h g]; ring

def indRep {G : Type} [Group G] (H : Subgroup G) (lam : H →* ℂˣ) :
    Representation ℂ G (IndSpace H lam) where
  toFun g :=
    { toFun := fun f =>
        ⟨fun x => f.val (x * g), fun h x => by
          simpa [mul_assoc] using f.property h (x * g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' := fun g₁ g₂ => by ext f x; simp [mul_assoc]

lemma finrank_indSpace {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (lam : H →* ℂˣ) :
    Module.finrank ℂ (IndSpace H lam) = H.index := by
  classical
  let s : (G ⧸ H) → G := fun q => (Quotient.out q)⁻¹
  have hrel_fn : ∀ x : G, x * (s (QuotientGroup.mk x⁻¹))⁻¹ ∈ H := fun x => by
    dsimp [s]; rw [inv_inv]
    have h1 : (Quotient.out (QuotientGroup.mk x⁻¹ : G ⧸ H))⁻¹ * x⁻¹ ∈ H :=
      (QuotientGroup.eq).mp (Quotient.out_eq _)
    simpa [mul_inv_rev] using H.inv_mem h1
  let eval : IndSpace H lam →ₗ[ℂ] ((G ⧸ H) → ℂ) :=
    { toFun := fun f q => f.val (s q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective eval := by
    constructor
    · intro f₁ f₂ heq
      ext x
      let q : G ⧸ H := QuotientGroup.mk x⁻¹
      let h : H := ⟨x * (s q)⁻¹, hrel_fn x⟩
      have hx : x = h * s q := by simp [h]
      have hfq := congrArg (fun u : (G ⧸ H) → ℂ => u q) heq
      dsimp [eval] at hfq
      rw [hx, f₁.property h (s q), f₂.property h (s q), hfq]
    · intro v
      let ffun : G → ℂ := fun x =>
        (lam ⟨x * (s (QuotientGroup.mk x⁻¹))⁻¹, hrel_fn x⟩ : ℂ) * v (QuotientGroup.mk x⁻¹)
      have hmem : ffun ∈ IndSpace H lam := by
        intro h x
        have hq : (QuotientGroup.mk ((h : G) * x)⁻¹ : G ⧸ H) = QuotientGroup.mk x⁻¹ := by
          rw [mul_inv_rev, QuotientGroup.eq]
          simp
        dsimp [ffun]
        have hs_eq : s (QuotientGroup.mk ((h : G) * x)⁻¹) = s (QuotientGroup.mk x⁻¹) :=
          congrArg s hq
        have hprod : (⟨((h : G) * x) * (s (QuotientGroup.mk ((h : G) * x)⁻¹))⁻¹,
            hrel_fn ((h : G) * x)⟩ : H) =
            h * ⟨x * (s (QuotientGroup.mk x⁻¹))⁻¹, hrel_fn x⟩ := by
          apply Subtype.ext
          change ((h : G) * x) * (s (QuotientGroup.mk ((h : G) * x)⁻¹))⁻¹ =
            (h : G) * (x * (s (QuotientGroup.mk x⁻¹))⁻¹)
          rw [hs_eq, mul_assoc]
        rw [hprod, hq, map_mul, Units.val_mul, mul_assoc]
      refine ⟨⟨ffun, hmem⟩, ?_⟩
      ext q
      dsimp [eval, ffun]
      have hq : (QuotientGroup.mk (s q)⁻¹ : G ⧸ H) = q := by
        simp [s, Quotient.out_eq]
      have h1 : (⟨s q * (s (QuotientGroup.mk (s q)⁻¹))⁻¹, hrel_fn (s q)⟩ : H) = 1 := by
        apply Subtype.ext
        change s q * (s (QuotientGroup.mk (s q)⁻¹))⁻¹ = 1
        rw [hq, mul_inv_cancel]
      rw [h1, hq, map_one, Units.val_one, one_mul]
  have heq := (LinearEquiv.ofBijective eval hbij).finrank_eq
  rw [heq, Module.finrank_pi, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

lemma isIrrep_indRep {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (lam : H →* ℂˣ)
    (hmackey : ∀ g : G, g ∉ H → ∃ h : H, ∃ hmem : g⁻¹ * h * g ∈ H,
      lam h ≠ lam ⟨g⁻¹ * h * g, hmem⟩) :
    IsIrrep (indRep H lam) := by
  classical
  let f₀ : IndSpace H lam :=
    ⟨fun x => if hx : x ∈ H then (lam ⟨x, hx⟩ : ℂ) else 0, by
      intro h x
      by_cases hx : x ∈ H
      · have hxh : (h : G) * x ∈ H := H.mul_mem h.property hx
        simp only [hx, hxh, dif_pos]
        have : (⟨(h : G) * x, hxh⟩ : H) = h * ⟨x, hx⟩ := Subtype.ext rfl
        rw [this, map_mul, Units.val_mul]
      · have hxh : (h : G) * x ∉ H := fun hmem => by
          have : x = (h : G)⁻¹ * ((h : G) * x) := by group
          rw [this] at hx
          exact hx (H.mul_mem (H.inv_mem h.property) hmem)
        simp [hx, hxh]⟩
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : IndSpace H lam => f.val 1) h0
    simp [f₀, H.one_mem] at h1
  have hf₀_mem_wt : f₀ ∈ weightSpace (indRep H lam) H lam := by
    intro h
    ext x
    change f₀.val (x * h) = (lam h : ℂ) * f₀.val x
    by_cases hx : x ∈ H
    · have hxh : x * (h : G) ∈ H := H.mul_mem hx h.property
      simp only [f₀, hx, hxh, dif_pos]
      have : (⟨x * (h : G), hxh⟩ : H) = ⟨x, hx⟩ * h := Subtype.ext rfl
      rw [this, map_mul, Units.val_mul, mul_comm]
    · have hxh : x * (h : G) ∉ H := fun hmem => by
        have : x = (x * (h : G)) * (h : G)⁻¹ := by group
        rw [this] at hx
        exact hx (H.mul_mem hmem (H.inv_mem h.property))
      simp [f₀, hx, hxh]
  have hwt_span : ∀ f ∈ weightSpace (indRep H lam) H lam, f = (f.val 1) • f₀ := by
    intro f hf
    ext x
    by_cases hx : x ∈ H
    · have h1 : f.val x = (lam ⟨x, hx⟩ : ℂ) * f.val 1 := by
        simpa using f.property ⟨x, hx⟩ 1
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, f₀, hx, dif_pos]
      rw [h1, mul_comm]
    · simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, f₀, dif_neg hx, mul_zero]
      obtain ⟨h, hmem, hne⟩ := hmackey x hx
      let h' : H := ⟨x⁻¹ * h * x, hmem⟩
      have heq1 : f.val (h * x) = (lam h : ℂ) * f.val x := f.property h x
      have heq2 : f.val (x * h') = (lam h' : ℂ) * f.val x := by
        have := congrArg (fun u : IndSpace H lam => u.val x) (hf h')
        exact this
      have hmul : (h : G) * x = x * (h' : G) := by dsimp [h']; group
      rw [hmul] at heq1
      have hdiff : ((lam h : ℂ) - (lam h' : ℂ)) * f.val x = 0 := by
        rw [sub_mul, ← heq1, ← heq2, sub_self]
      have hneC : (lam h : ℂ) - (lam h' : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun heq => hne (Units.ext heq))
      exact (mul_eq_zero.mp hdiff).resolve_left hneC
  have hcyclic : ∀ W : Submodule ℂ (IndSpace H lam),
      (∀ g, ∀ w ∈ W, indRep H lam g w ∈ W) → f₀ ∈ W → W = ⊤ := by
    intro W hW hf₀W
    rw [Submodule.eq_top_iff']
    intro f
    have hrecon : f = (Fintype.card H : ℂ)⁻¹ • ∑ g : G, f.val g • indRep H lam g⁻¹ f₀ := by
      ext x
      simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ g : G, f.val g * f₀.val (x * g⁻¹)) = (Fintype.card H : ℂ) * f.val x := by
        have hfilt : (∑ g : G, f.val g * f₀.val (x * g⁻¹)) =
            ∑ h : H, f.val ((h : G)⁻¹ * x) * f₀.val (h : G) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G => x * g⁻¹ ∈ H)]
          have hzero : ∑ g ∈ Finset.univ.filter (fun g : G => ¬ x * g⁻¹ ∈ H),
              f.val g * f₀.val (x * g⁻¹) = 0 := by
            refine Finset.sum_eq_zero fun g hg => ?_
            have hnot : x * g⁻¹ ∉ H := (Finset.mem_filter.mp hg).2
            simp [f₀, hnot]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun g hg => (⟨x * g⁻¹, (Finset.mem_filter.mp hg).2⟩ : H))
            (fun _ _ => Finset.mem_univ _)
            (fun g₁ _ g₂ _ heq => by
              have h1 : x * g₁⁻¹ = x * g₂⁻¹ := congrArg Subtype.val heq
              have h2 : g₁⁻¹ = g₂⁻¹ := mul_left_cancel h1
              exact inv_injective h2)
            (fun h _ => ⟨(h : G)⁻¹ * x, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have : x * ((h : G)⁻¹ * x)⁻¹ = (h : G) := by group
              rw [this]; exact h.property,
              Subtype.ext (by group)⟩)
            (fun g hg => by
              have : ((⟨x * g⁻¹, (Finset.mem_filter.mp hg).2⟩ : H) : G)⁻¹ * x = g := by group
              rw [this])
        rw [hfilt]
        have hterm : ∀ h : H, f.val ((h : G)⁻¹ * x) * f₀.val (h : G) = f.val x := by
          intro h
          have h1 := f.property h⁻¹ x
          change f.val ((h : G)⁻¹ * x) = (lam h⁻¹ : ℂ) * f.val x at h1
          simp only [f₀, h.property, dif_pos, h1, map_inv, Units.val_inv_eq_inv_val]
          have h2 : (lam h : ℂ)⁻¹ * (lam h : ℂ) = 1 := inv_mul_cancel₀ (lam h).ne_zero
          calc (lam h : ℂ)⁻¹ * f.val x * (lam h : ℂ)
              = ((lam h : ℂ)⁻¹ * (lam h : ℂ)) * f.val x := by ring
            _ = f.val x := by rw [h2, one_mul]
        simp [hterm]
      change f.val x = (Fintype.card H : ℂ)⁻¹ * ∑ g : G, f.val g * f₀.val (x * g⁻¹)
      rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    rw [hrecon]
    exact W.smul_mem _ (W.sum_mem fun g _ => W.smul_mem _ (hW g⁻¹ f₀ hf₀W))
  refine ⟨⟨⟨f₀, 0, hf₀_ne⟩⟩, fun W hW => ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    obtain ⟨W', hW'inv, hcompl⟩ := exists_compl_subrep (indRep H lam) W hW
    have hf₀_in : f₀ ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨w, hwW, w', hw'W', hsum⟩ := Submodule.mem_sup.mp hf₀_in
    have hpW : weightProj (indRep H lam) H lam w ∈ W := by
      rw [weightProj_apply]
      exact W.smul_mem _ (W.sum_mem fun h _ => W.smul_mem _ (hW h w hwW))
    have hpW' : weightProj (indRep H lam) H lam w' ∈ W' := by
      rw [weightProj_apply]
      exact W'.smul_mem _ (W'.sum_mem fun h _ => W'.smul_mem _ (hW'inv h w' hw'W'))
    have h1 := hwt_span _ (weightProj_mem (indRep H lam) H lam w)
    have h2 := hwt_span _ (weightProj_mem (indRep H lam) H lam w')
    set c₁ : ℂ := (weightProj (indRep H lam) H lam w).val 1
    set c₂ : ℂ := (weightProj (indRep H lam) H lam w').val 1
    have hsum_p : c₁ • f₀ + c₂ • f₀ = f₀ := by
      rw [← h1, ← h2, ← map_add, hsum, weightProj_of_mem (indRep H lam) H lam hf₀_mem_wt]
    by_cases hc₁ : c₁ ≠ 0
    · have hf₀W : f₀ ∈ W := by
        have hmem : c₁ • f₀ ∈ W := h1 ▸ hpW
        have := W.smul_mem c₁⁻¹ hmem
        simpa [smul_smul, inv_mul_cancel₀ hc₁] using this
      exact hcyclic W hW hf₀W
    · push Not at hc₁
      have hc₂ : c₂ ≠ 0 := by
        intro hc₂0
        rw [hc₁, hc₂0, zero_smul, zero_add] at hsum_p
        exact hf₀_ne hsum_p.symm
      have hf₀W' : f₀ ∈ W' := by
        have hmem : c₂ • f₀ ∈ W' := h2 ▸ hpW'
        have := W'.smul_mem c₂⁻¹ hmem
        simpa [smul_smul, inv_mul_cancel₀ hc₂] using this
      have hW'top : W' = ⊤ := hcyclic W' hW'inv hf₀W'
      exfalso
      apply hWbot
      have : W ≤ ⊥ := by
        rw [← hcompl.inf_eq_bot, hW'top, inf_top_eq]
      exact le_antisymm this bot_le

/-! ### Gelfand-Graev commutativity criterion for multiplicity-one -/

lemma finrank_weightSpace_le_one {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (hirr : IsIrrep ρ)
    (U : Subgroup G) (ψ : U →* ℂˣ)
    (τ : G → G) (hτ_mul : ∀ x y, τ (x * y) = τ y * τ x)
    (hτ_inv : ∀ g, τ (τ g) = g)
    (hτ_U : ∀ u : U, τ u = u)
    (hdich : ∀ g : G,
      (∃ u₁ u₂ : U, (u₁ : G) * g * u₂ = τ g ∧ ψ u₁ * ψ u₂ = 1) ∨
      (∃ u₁ u₂ : U, (u₁ : G) * g = g * u₂ ∧ ψ u₁ ≠ ψ u₂)) :
    Module.finrank ℂ (weightSpace ρ U ψ) ≤ 1 := by
  classical
  let InHecke : (G → ℂ) → Prop := fun f =>
    ∀ (u₁ u₂ : U) (g : G), f ((u₁ : G) * g * u₂) = ((ψ u₁)⁻¹ : ℂ) * f g * ((ψ u₂)⁻¹ : ℂ)
  have hτ_eq : ∀ f : G → ℂ, InHecke f → ∀ g : G, f (τ g) = f g := by
    intro f hf g
    rcases hdich g with ⟨u₁, u₂, heq, hprod⟩ | ⟨u₁, u₂, heq, hne⟩
    · rw [← heq, hf u₁ u₂ g]
      have h1 : ((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ) = 1 := by
        have h2 : (ψ u₁ : ℂ) * (ψ u₂ : ℂ) = 1 := by
          rw [← Units.val_mul, hprod, Units.val_one]
        rw [← mul_inv, h2, inv_one]
      calc ((ψ u₁)⁻¹ : ℂ) * f g * ((ψ u₂)⁻¹ : ℂ)
          = (((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ)) * f g := by ring
        _ = f g := by rw [h1, one_mul]
    · have hfg0 : f g = 0 := by
        have h1 : f ((u₁ : G) * g) = ((ψ u₁)⁻¹ : ℂ) * f g := by
          simpa using hf u₁ 1 g
        have h2 : f (g * u₂) = f g * ((ψ u₂)⁻¹ : ℂ) := by
          simpa using hf 1 u₂ g
        rw [heq] at h1
        have hdiff : (((ψ u₁)⁻¹ : ℂ) - ((ψ u₂)⁻¹ : ℂ)) * f g = 0 := by
          calc (((ψ u₁)⁻¹ : ℂ) - ((ψ u₂)⁻¹ : ℂ)) * f g
              = ((ψ u₁)⁻¹ : ℂ) * f g - f g * ((ψ u₂)⁻¹ : ℂ) := by ring
            _ = f (g * u₂) - f (g * u₂) := by rw [← h1, ← h2]
            _ = 0 := sub_self _
        have hneC : ((ψ u₁)⁻¹ : ℂ) - ((ψ u₂)⁻¹ : ℂ) ≠ 0 := by
          intro h0
          apply hne
          exact Units.ext (inv_injective (sub_eq_zero.mp h0))
        exact (mul_eq_zero.mp hdiff).resolve_left hneC
      have hfτg0 : f (τ g) = 0 := by
        have hτeq : (u₂ : G) * τ g = τ g * u₁ := by
          calc (u₂ : G) * τ g = τ (u₂ : G) * τ g := by rw [hτ_U u₂]
            _ = τ (g * u₂) := (hτ_mul g u₂).symm
            _ = τ ((u₁ : G) * g) := by rw [← heq]
            _ = τ g * τ (u₁ : G) := hτ_mul u₁ g
            _ = τ g * u₁ := by rw [hτ_U u₁]
        have h1 : f ((u₂ : G) * τ g) = ((ψ u₂)⁻¹ : ℂ) * f (τ g) := by
          simpa using hf u₂ 1 (τ g)
        have h2 : f (τ g * u₁) = f (τ g) * ((ψ u₁)⁻¹ : ℂ) := by
          simpa using hf 1 u₁ (τ g)
        rw [hτeq] at h1
        have hdiff : (((ψ u₂)⁻¹ : ℂ) - ((ψ u₁)⁻¹ : ℂ)) * f (τ g) = 0 := by
          calc (((ψ u₂)⁻¹ : ℂ) - ((ψ u₁)⁻¹ : ℂ)) * f (τ g)
              = ((ψ u₂)⁻¹ : ℂ) * f (τ g) - f (τ g) * ((ψ u₁)⁻¹ : ℂ) := by ring
            _ = f (τ g * u₁) - f (τ g * u₁) := by rw [← h1, ← h2]
            _ = 0 := sub_self _
        have hneC : ((ψ u₂)⁻¹ : ℂ) - ((ψ u₁)⁻¹ : ℂ) ≠ 0 := by
          intro h0
          apply hne
          exact (Units.ext (inv_injective (sub_eq_zero.mp h0))).symm
        exact (mul_eq_zero.mp hdiff).resolve_left hneC
      rw [hfτg0, hfg0]
  have hτ_bij : Function.Bijective τ := Function.Involutive.bijective hτ_inv
  have hconv_comm : ∀ f₁ f₂ : G → ℂ, InHecke f₁ → InHecke f₂ →
      ∀ g : G, (∑ x : G, f₁ x * f₂ (x⁻¹ * g)) = ∑ x : G, f₂ x * f₁ (x⁻¹ * g) := by
    intro f₁ f₂ hf₁ hf₂ g
    have hτ_one : τ 1 = 1 := by
      have := hτ_U 1; simpa using this
    have hτ_inv_g : ∀ x : G, τ x⁻¹ = (τ x)⁻¹ := by
      intro x
      apply eq_inv_of_mul_eq_one_left
      rw [← hτ_mul, mul_inv_cancel, hτ_one]
    have hconv_in : InHecke (fun z => ∑ x : G, f₁ x * f₂ (x⁻¹ * z)) := by
      intro u₁ u₂ z
      simp only [Finset.mul_sum, Finset.sum_mul]
      symm
      refine Fintype.sum_bijective (fun x : G => (u₁ : G) * x)
        (Group.mulLeft_bijective (u₁ : G)) _ _ fun x => ?_
      have h1 : f₁ ((u₁ : G) * x) = ((ψ u₁)⁻¹ : ℂ) * f₁ x := by
        simpa using hf₁ u₁ 1 x
      have h2 : ((u₁ : G) * x)⁻¹ * ((u₁ : G) * z * u₂) = x⁻¹ * z * u₂ := by group
      have h3 : f₂ (x⁻¹ * z * u₂) = f₂ (x⁻¹ * z) * ((ψ u₂)⁻¹ : ℂ) := by
        simpa using hf₂ 1 u₂ (x⁻¹ * z)
      rw [h1, h2, h3]; ring
    have hstep1 : (∑ x : G, f₁ x * f₂ (x⁻¹ * g)) = ∑ x : G, f₁ x * f₂ (x⁻¹ * τ g) :=
      (hτ_eq (fun z => ∑ x : G, f₁ x * f₂ (x⁻¹ * z)) hconv_in g).symm
    rw [hstep1]
    symm
    refine Fintype.sum_bijective (fun y : G => τ (y⁻¹ * g))
      (hτ_bij.comp ((Group.mulRight_bijective g).comp inv_bijective)) _ _ fun y => ?_
    have harg : (τ (y⁻¹ * g))⁻¹ * τ g = τ y := by
      rw [← hτ_inv_g, ← hτ_mul]
      congr 1; group
    rw [harg, hτ_eq f₁ hf₁, hτ_eq f₂ hf₂, mul_comm]
  let T : (G → ℂ) → (V →ₗ[ℂ] V) := fun f => ∑ g : G, f g • ρ g
  have hT_mul : ∀ f₁ f₂ : G → ℂ,
      (T f₁).comp (T f₂) = T (fun g => ∑ x : G, f₁ x * f₂ (x⁻¹ * g)) := by
    intro f₁ f₂
    ext v
    simp only [T, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, ← Module.End.mul_apply, ← map_mul, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    symm
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun x _ => ?_
    symm
    refine Fintype.sum_bijective (fun y : G => x * y) (Group.mulLeft_bijective x) _ _ fun y => ?_
    simp only [inv_mul_cancel_left, smul_smul, mul_comm]
  have hT_comm : ∀ f₁ f₂ : G → ℂ, InHecke f₁ → InHecke f₂ →
      (T f₁).comp (T f₂) = (T f₂).comp (T f₁) := by
    intro f₁ f₂ hf₁ hf₂
    rw [hT_mul, hT_mul]
    congr 1; funext g
    exact hconv_comm f₁ f₂ hf₁ hf₂ g
  have hT_maps : ∀ f : G → ℂ, InHecke f → ∀ v : V, T f v ∈ weightSpace ρ U ψ := by
    intro f hf v u
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      ← Module.End.mul_apply, ← map_mul, Finset.smul_sum]
    refine Fintype.sum_bijective (fun g : G => (u : G) * g)
      (Group.mulLeft_bijective (u : G)) _ _ fun g => ?_
    have h1 : f ((u : G) * g) = ((ψ u)⁻¹ : ℂ) * f g := by
      simpa using hf u 1 g
    rw [h1, smul_smul]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ (ψ u).ne_zero, one_mul]
  let fg : G → G → ℂ := fun g₀ x =>
    ∑ u₁ : U, ∑ u₂ : U, if (u₁ : G) * g₀ * u₂ = x then ((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ) else 0
  have hfg_hecke : ∀ g₀ : G, InHecke (fg g₀) := by
    intro g₀ a b x
    dsimp [fg]
    rw [Finset.mul_sum, Finset.sum_mul]
    symm
    refine Fintype.sum_bijective (fun u₁ : U => a * u₁) (Group.mulLeft_bijective a) _ _ fun u₁ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_bijective (fun u₂ : U => u₂ * b) (Group.mulRight_bijective b) _ _ fun u₂ => ?_
    have hiff : ((a * u₁ : U) : G) * g₀ * (u₂ * b : U) = (a : G) * x * b ↔
        (u₁ : G) * g₀ * u₂ = x := by
      simp only [Subgroup.coe_mul]
      constructor
      · intro h
        have h1 : (a : G) * ((u₁ : G) * g₀ * u₂) * b = (a : G) * x * b := by
          simpa [mul_assoc] using h
        exact mul_left_cancel (mul_right_cancel h1)
      · intro h; rw [← h]; group
    by_cases hc : (u₁ : G) * g₀ * u₂ = x
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      simp only [map_mul, mul_inv_rev, Units.val_mul]
      ring
    · rw [if_neg (mt hiff.mp hc), if_neg hc]
      ring
  have hT_fg : ∀ (g₀ : G) (v : V), v ∈ weightSpace ρ U ψ →
      T (fg g₀) v = ((Fintype.card U : ℂ) ^ 2) • weightProj ρ U ψ (ρ g₀ v) := by
    intro g₀ v hv
    simp only [T, fg, LinearMap.sum_apply, LinearMap.smul_apply]
    have hswap : (∑ x : G, (∑ u₁ : U, ∑ u₂ : U,
          if (u₁ : G) * g₀ * u₂ = x then ((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ) else 0) • ρ x v) =
        ∑ u₁ : U, ∑ u₂ : U, (((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ)) • ρ ((u₁ : G) * g₀ * u₂) v := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      simp [ite_smul]
    rw [hswap]
    have hinner : ∀ u₁ : U, (∑ u₂ : U, (((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ)) •
        ρ ((u₁ : G) * g₀ * u₂) v) = (Fintype.card U : ℂ) • (((ψ u₁)⁻¹ : ℂ) • ρ u₁ (ρ g₀ v)) := by
      intro u₁
      have hterm : ∀ u₂ : U, (((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ)) • ρ ((u₁ : G) * g₀ * u₂) v =
          ((ψ u₁)⁻¹ : ℂ) • ρ u₁ (ρ g₀ v) := by
        intro u₂
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv u₂,
          map_smul, map_smul, smul_smul]
        congr 1
        rw [mul_assoc, inv_mul_cancel₀ (ψ u₂).ne_zero, mul_one]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    simp_rw [hinner, ← Finset.smul_sum, weightProj_apply, smul_smul]
    congr 1
    have hU0 : (Fintype.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hU0]
  let M := weightSpace ρ U ψ
  by_cases hMbot : M = ⊥
  · have h0 : Module.finrank ℂ M = 0 := by rw [hMbot]; exact finrank_bot ℂ V
    change Module.finrank ℂ M ≤ 1
    omega
  · obtain ⟨w₀, hw₀M, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMbot
    have : Nontrivial M := ⟨⟨⟨w₀, hw₀M⟩, 0, fun h => hw₀ne (congrArg Subtype.val h)⟩⟩
    have hM_irred : ∀ N : Submodule ℂ M, N ≠ ⊥ →
        (∀ (f : G → ℂ) (hf : InHecke f), ∀ x ∈ N, (⟨T f x.val, hT_maps f hf x.val⟩ : M) ∈ N) →
        N = ⊤ := by
      intro N hNbot hNinv
      obtain ⟨u, huN, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNbot
      have huval0 : u.val ≠ 0 := fun h => hu0 (Subtype.ext h)
      let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun g : G => ρ g u.val)
      have hW_inv : ∀ g, ∀ w ∈ W, ρ g w ∈ W := by
        intro g w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨g', rfl⟩; exact Submodule.subset_span ⟨g * g', by simp [map_mul]⟩
        · simp
        · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
        · intro c x _ hx; rw [map_smul]; exact W.smul_mem c hx
      have hW_ne : W ≠ ⊥ := by
        intro hbot
        have hmem : u.val ∈ W := Submodule.subset_span ⟨1, by simp⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact huval0 hmem
      have hW_top : W = ⊤ := (hirr.2 W hW_inv).resolve_left hW_ne
      rw [Submodule.eq_top_iff']
      intro y
      have hyW : y.val ∈ W := by rw [hW_top]; trivial
      have hproj_in_N : ∀ w ∈ W, (⟨weightProj ρ U ψ w, weightProj_mem ρ U ψ w⟩ : M) ∈ N := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨g₀, rfl⟩
          have h1 := hNinv (fg g₀) (hfg_hecke g₀) u huN
          have h2 : (⟨T (fg g₀) u.val, hT_maps (fg g₀) (hfg_hecke g₀) u.val⟩ : M) =
              ((Fintype.card U : ℂ) ^ 2) •
                (⟨weightProj ρ U ψ (ρ g₀ u.val), weightProj_mem ρ U ψ (ρ g₀ u.val)⟩ : M) :=
            Subtype.ext (hT_fg g₀ u.val u.property)
          rw [h2] at h1
          have hU2 : ((Fintype.card U : ℂ) ^ 2) ≠ 0 :=
            pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          have := N.smul_mem (((Fintype.card U : ℂ) ^ 2)⁻¹) h1
          simpa [smul_smul, inv_mul_cancel₀ hU2] using this
        · have : (⟨weightProj ρ U ψ 0, weightProj_mem ρ U ψ 0⟩ : M) = 0 :=
            Subtype.ext (map_zero _)
          rw [this]; exact N.zero_mem
        · intro x₁ x₂ _ _ hx₁ hx₂
          have : (⟨weightProj ρ U ψ (x₁ + x₂), weightProj_mem ρ U ψ (x₁ + x₂)⟩ : M) =
              ⟨weightProj ρ U ψ x₁, weightProj_mem ρ U ψ x₁⟩ +
              ⟨weightProj ρ U ψ x₂, weightProj_mem ρ U ψ x₂⟩ :=
            Subtype.ext (map_add _ _ _)
          rw [this]; exact N.add_mem hx₁ hx₂
        · intro c x _ hx
          have : (⟨weightProj ρ U ψ (c • x), weightProj_mem ρ U ψ (c • x)⟩ : M) =
              c • ⟨weightProj ρ U ψ x, weightProj_mem ρ U ψ x⟩ :=
            Subtype.ext (map_smul _ _ _)
          rw [this]; exact N.smul_mem c hx
      have hyN := hproj_in_N y.val hyW
      have heqy : (⟨weightProj ρ U ψ y.val, weightProj_mem ρ U ψ y.val⟩ : M) = y :=
        Subtype.ext (weightProj_of_mem ρ U ψ y.property)
      rwa [heqy] at hyN
    have hscalar : ∀ (f : G → ℂ) (hf : InHecke f), ∃ c : ℂ,
        ∀ x : M, (⟨T f x.val, hT_maps f hf x.val⟩ : M) = c • x := by
      intro f hf
      let TfM : Module.End ℂ M :=
        { toFun := fun x => ⟨T f x.val, hT_maps f hf x.val⟩
          map_add' := fun x y => Subtype.ext (map_add (T f) x.val y.val)
          map_smul' := fun c x => Subtype.ext (map_smul (T f) c x.val) }
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue TfM
      let E : Submodule ℂ M := TfM.eigenspace μ
      have hEne : E ≠ ⊥ := hμ
      have hEinv : ∀ (f' : G → ℂ) (hf' : InHecke f'), ∀ x ∈ E,
          (⟨T f' x.val, hT_maps f' hf' x.val⟩ : M) ∈ E := by
        intro f' hf' x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        apply Subtype.ext
        change T f (T f' x.val) = μ • T f' x.val
        have hc := congrArg (fun L : V →ₗ[ℂ] V => L x.val) (hT_comm f f' hf hf')
        simp only [LinearMap.comp_apply] at hc
        rw [hc]
        have hx' : T f x.val = μ • x.val := congrArg Subtype.val hx
        rw [hx', map_smul]
      have hEtop : E = ⊤ := hM_irred E hEne hEinv
      refine ⟨μ, fun x => ?_⟩
      have hxE : x ∈ E := by rw [hEtop]; trivial
      exact Module.End.mem_eigenspace_iff.mp hxE
    let L : Submodule ℂ M := Submodule.span ℂ ({⟨w₀, hw₀M⟩} : Set M)
    have hLne : L ≠ ⊥ := by
      intro hbot
      have hmem : (⟨w₀, hw₀M⟩ : M) ∈ L := Submodule.subset_span (Set.mem_singleton _)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hw₀ne (congrArg Subtype.val hmem)
    have hLinv : ∀ (f : G → ℂ) (hf : InHecke f), ∀ x ∈ L,
        (⟨T f x.val, hT_maps f hf x.val⟩ : M) ∈ L := by
      intro f hf x hx
      obtain ⟨c, hc⟩ := hscalar f hf
      rw [hc x]
      exact L.smul_mem c hx
    have hLtop : L = ⊤ := hM_irred L hLne hLinv
    have h1 : Module.finrank ℂ M = 1 := by
      rw [← finrank_top, ← hLtop]
      exact finrank_span_singleton (fun h => hw₀ne (congrArg Subtype.val h))
    change Module.finrank ℂ M ≤ 1
    omega

/-! ## Section 2A: GL2(ZMod n), CRT multiplicativity, local ring, and lower bounds -/

abbrev GL2 (n : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod n)

noncomputable def mkGL2 {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (h : IsUnit M.det) : Matrix.GeneralLinearGroup (Fin 2) R :=
  ((Matrix.isUnit_iff_isUnit_det M).mpr h).unit

lemma mkGL2_val {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (h : IsUnit M.det) :
    ((mkGL2 M h : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = M :=
  IsUnit.unit_spec _

lemma gl2_ext {R : Type} [CommRing R] {g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) R}
    (h00 : (g₁ : Matrix (Fin 2) (Fin 2) R) 0 0 = (g₂ : Matrix (Fin 2) (Fin 2) R) 0 0)
    (h01 : (g₁ : Matrix (Fin 2) (Fin 2) R) 0 1 = (g₂ : Matrix (Fin 2) (Fin 2) R) 0 1)
    (h10 : (g₁ : Matrix (Fin 2) (Fin 2) R) 1 0 = (g₂ : Matrix (Fin 2) (Fin 2) R) 1 0)
    (h11 : (g₁ : Matrix (Fin 2) (Fin 2) R) 1 1 = (g₂ : Matrix (Fin 2) (Fin 2) R) 1 1) :
    g₁ = g₂ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma gl2_inv_val {R : Type} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) •
        !![(g : Matrix (Fin 2) (Fin 2) R) 1 1, -(g : Matrix (Fin 2) (Fin 2) R) 0 1;
           -(g : Matrix (Fin 2) (Fin 2) R) 1 0, (g : Matrix (Fin 2) (Fin 2) R) 0 0] := by
  set M : Matrix (Fin 2) (Fin 2) R :=
    (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) •
      !![(g : Matrix (Fin 2) (Fin 2) R) 1 1, -(g : Matrix (Fin 2) (Fin 2) R) 0 1;
         -(g : Matrix (Fin 2) (Fin 2) R) 1 0, (g : Matrix (Fin 2) (Fin 2) R) 0 0]
  have hdet_mul : (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) *
      ((g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 -
       (g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0) = 1 := by
    have h1 : (Matrix.GeneralLinearGroup.det g : R) =
        (g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0 := by
      exact Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) R)
    rw [← h1]
    exact Units.inv_mul (Matrix.GeneralLinearGroup.det g)
  have hmul : (g : Matrix (Fin 2) (Fin 2) R) * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_fin_one]
    · simp only [↓reduceIte]
      calc (g : Matrix (Fin 2) (Fin 2) R) 0 0 *
            ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) * (g : Matrix (Fin 2) (Fin 2) R) 1 1) +
            (g : Matrix (Fin 2) (Fin 2) R) 0 1 *
            ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) * -(g : Matrix (Fin 2) (Fin 2) R) 1 0)
          = (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) *
            ((g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 -
             (g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0) := by ring
        _ = 1 := hdet_mul
    · simp only [Fin.reduceEq, ↓reduceIte]; ring
    · simp only [Fin.reduceEq, ↓reduceIte]; ring
    · simp only [↓reduceIte]
      calc (g : Matrix (Fin 2) (Fin 2) R) 1 0 *
            ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) * -(g : Matrix (Fin 2) (Fin 2) R) 0 1) +
            (g : Matrix (Fin 2) (Fin 2) R) 1 1 *
            ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) * (g : Matrix (Fin 2) (Fin 2) R) 0 0)
          = (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) *
            ((g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 -
             (g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0) := by ring
        _ = 1 := hdet_mul
  have hleft : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (g : Matrix (Fin 2) (Fin 2) R) = 1 :=
    congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) R => (u : Matrix (Fin 2) (Fin 2) R))
      (inv_mul_cancel g)
  calc ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * 1 := (Matrix.mul_one _).symm
    _ = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          ((g : Matrix (Fin 2) (Fin 2) R) * M) := by rw [hmul]
    _ = (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          (g : Matrix (Fin 2) (Fin 2) R)) * M := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * M := by rw [hleft]
    _ = M := Matrix.one_mul M

def gl2RingEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Matrix.GeneralLinearGroup (Fin 2) R ≃* Matrix.GeneralLinearGroup (Fin 2) S where
  toFun := Matrix.GeneralLinearGroup.map e.toRingHom
  invFun := Matrix.GeneralLinearGroup.map e.symm.toRingHom
  left_inv g := by
    apply Units.ext; ext i j
    change e.symm (e ((g : Matrix (Fin 2) (Fin 2) R) i j)) = _
    simp
  right_inv g := by
    apply Units.ext; ext i j
    change e (e.symm ((g : Matrix (Fin 2) (Fin 2) S) i j)) = _
    simp
  map_mul' := (Matrix.GeneralLinearGroup.map e.toRingHom).map_mul

noncomputable def gl2ProdEquiv (R S : Type) [CommRing R] [CommRing S] :
    Matrix.GeneralLinearGroup (Fin 2) (R × S) ≃*
      Matrix.GeneralLinearGroup (Fin 2) R × Matrix.GeneralLinearGroup (Fin 2) S where
  toFun g := (Matrix.GeneralLinearGroup.map (RingHom.fst R S) g,
    Matrix.GeneralLinearGroup.map (RingHom.snd R S) g)
  invFun p := mkGL2 (Matrix.of fun i j => ((p.1 : Matrix (Fin 2) (Fin 2) R) i j,
      (p.2 : Matrix (Fin 2) (Fin 2) S) i j)) <| by
    have h1 : IsUnit (p.1 : Matrix (Fin 2) (Fin 2) R).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp p.1.isUnit
    have h2 : IsUnit (p.2 : Matrix (Fin 2) (Fin 2) S).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp p.2.isUnit
    have hdet : (Matrix.of fun i j : Fin 2 =>
        ((p.1 : Matrix (Fin 2) (Fin 2) R) i j, (p.2 : Matrix (Fin 2) (Fin 2) S) i j)).det =
        ((p.1 : Matrix (Fin 2) (Fin 2) R).det, (p.2 : Matrix (Fin 2) (Fin 2) S).det) := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
      rfl
    rw [hdet, isUnit_iff_exists_inv]
    obtain ⟨u₁, hu₁⟩ := isUnit_iff_exists_inv.mp h1
    obtain ⟨u₂, hu₂⟩ := isUnit_iff_exists_inv.mp h2
    exact ⟨(u₁, u₂), Prod.ext hu₁ hu₂⟩
  left_inv g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change ((mkGL2 (Matrix.of fun i j =>
      (((Matrix.GeneralLinearGroup.map (RingHom.fst R S) g : Matrix (Fin 2) (Fin 2) R) i j),
       ((Matrix.GeneralLinearGroup.map (RingHom.snd R S) g : Matrix (Fin 2) (Fin 2) S) i j))) _ :
      Matrix.GeneralLinearGroup (Fin 2) (R × S)) : Matrix (Fin 2) (Fin 2) (R × S)) i j =
      (g : Matrix (Fin 2) (Fin 2) (R × S)) i j
    rw [mkGL2_val]
    exact Prod.mk.eta
  right_inv p := by
    have hfst : ∀ (M : Matrix (Fin 2) (Fin 2) (R × S)) (h : IsUnit M.det) (i j : Fin 2),
        (Matrix.GeneralLinearGroup.map (RingHom.fst R S) (mkGL2 M h) : Matrix (Fin 2) (Fin 2) R) i j =
          (M i j).1 := fun M h i j => by
      change ((mkGL2 M h : Matrix (Fin 2) (Fin 2) (R × S)).map (RingHom.fst R S)) i j = (M i j).1
      rw [mkGL2_val]; rfl
    have hsnd : ∀ (M : Matrix (Fin 2) (Fin 2) (R × S)) (h : IsUnit M.det) (i j : Fin 2),
        (Matrix.GeneralLinearGroup.map (RingHom.snd R S) (mkGL2 M h) : Matrix (Fin 2) (Fin 2) S) i j =
          (M i j).2 := fun M h i j => by
      change ((mkGL2 M h : Matrix (Fin 2) (Fin 2) (R × S)).map (RingHom.snd R S)) i j = (M i j).2
      rw [mkGL2_val]; rfl
    apply Prod.ext
    · apply Units.ext; apply Matrix.ext; intro i j
      exact hfst _ _ i j
    · apply Units.ext; apply Matrix.ext; intro i j
      exact hsnd _ _ i j
  map_mul' g₁ g₂ := Prod.ext
    ((Matrix.GeneralLinearGroup.map (RingHom.fst R S)).map_mul g₁ g₂)
    ((Matrix.GeneralLinearGroup.map (RingHom.snd R S)).map_mul g₁ g₂)

lemma a_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    OMA.S_oeis_a065558.a (m * n) = OMA.S_oeis_a065558.a m * OMA.S_oeis_a065558.a n := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (m * n) := ⟨by positivity⟩
  rw [a_eq_maxDeg, a_eq_maxDeg, a_eq_maxDeg]
  let e : GL2 (m * n) ≃* GL2 m × GL2 n :=
    (gl2RingEquiv (ZMod.chineseRemainder hcop)).trans (gl2ProdEquiv (ZMod m) (ZMod n))
  rw [maxDeg_congr e, maxDeg_prod]

/-! ### Local ring facts for ZMod (p ^ k) -/

lemma zmod_pow_dvd_iff {p k j : ℕ} (hp : p.Prime) (hjk : j ≤ k) (x : ZMod (p ^ k)) :
    ((p ^ j : ℕ) : ZMod (p ^ k)) ∣ x ↔ p ^ j ∣ x.val := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt hpk_pos⟩
  constructor
  · rintro ⟨y, hy⟩
    have hval := congrArg ZMod.val hy
    rw [ZMod.val_mul, ZMod.val_natCast] at hval
    have hmod : (p ^ j % p ^ k * y.val) % p ^ k ≡ p ^ j * y.val [MOD p ^ j] := by
      have hdvd : p ^ j ∣ p ^ k := pow_dvd_pow p hjk
      have h1 : (p ^ j % p ^ k * y.val) % p ^ k ≡ p ^ j % p ^ k * y.val [MOD p ^ j] :=
        (Nat.mod_modEq _ _).of_dvd hdvd
      have h2 : p ^ j % p ^ k ≡ p ^ j [MOD p ^ j] := (Nat.mod_modEq _ _).of_dvd hdvd
      exact h1.trans (h2.mul_right y.val)
    rw [← hval] at hmod
    have h0 : p ^ j * y.val ≡ 0 [MOD p ^ j] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    exact Nat.modEq_zero_iff_dvd.mp (hmod.trans h0)
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ k)), ?_⟩
    have h1 : x = (x.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x).symm
    rw [h1, hq, Nat.cast_mul]

lemma zmod_pow_isUnit_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (x : ZMod (p ^ k)) :
    IsUnit x ↔ ¬ ((p : ZMod (p ^ k)) ∣ x) := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  have hx : x = (x.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x).symm
  rw [hx, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < k),
    Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have hdvd : ((p : ZMod (p ^ k)) ∣ (x.val : ZMod (p ^ k))) ↔ p ∣ x.val := by
    have h1 := zmod_pow_dvd_iff (p := p) (k := k) (j := 1) hp hk x
    rw [pow_one] at h1
    rwa [← hx]
  rw [hdvd]

lemma zmod_pow_mul_pow_eq_zero {p k a b : ℕ} (hab : k ≤ a + b) :
    ((p ^ a : ℕ) : ZMod (p ^ k)) * ((p ^ b : ℕ) : ZMod (p ^ k)) = 0 := by
  rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p hab

lemma zmod_pow_ideal_total {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (c d : ZMod (p ^ k)) :
    (∃ x : ZMod (p ^ k), x * c = d) ∨
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
      ((p ^ t : ℕ) : ZMod (p ^ k)) ∣ c ∧
      ((p ^ (k - t) : ℕ) : ZMod (p ^ k)) * c = 0 ∧
      ((p ^ (k - t) : ℕ) : ZMod (p ^ k)) * d ≠ 0) := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  by_cases hc0 : c = 0
  · by_cases hd0 : d = 0
    · left; exact ⟨0, by simp [hc0, hd0]⟩
    · right
      refine ⟨k, hk, le_refl k, ?_, ?_, ?_⟩
      · rw [hc0]; exact dvd_zero _
      · simp [hc0]
      · simpa using hd0
  · have hcval0 : c.val ≠ 0 := fun h => hc0 ((ZMod.val_eq_zero c).mp h)
    let t : ℕ := padicValNat p c.val
    have hpt_dvd : p ^ t ∣ c.val := pow_padicValNat_dvd
    have ht_lt : t < k := by
      by_contra hge
      push Not at hge
      have hpk_dvd : p ^ k ∣ c.val := (pow_dvd_pow p hge).trans hpt_dvd
      have hlt : c.val < p ^ k := ZMod.val_lt c
      exact hcval0 (Nat.eq_zero_of_dvd_of_lt hpk_dvd hlt)
    obtain ⟨c₀, hc₀⟩ := hpt_dvd
    have hp_ndvd_c₀ : ¬ p ∣ c₀ := by
      intro hpc₀
      have : Fact p.Prime := ⟨hp⟩
      have h1 : p ^ (t + 1) ∣ c.val := by
        rw [hc₀, pow_succ]
        exact mul_dvd_mul_left (p ^ t) hpc₀
      have h2 : t + 1 ≤ padicValNat p c.val :=
        (padicValNat_dvd_iff_le hcval0).mp h1
      omega
    have hc₀_unit : IsUnit (c₀ : ZMod (p ^ k)) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < k), Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr hp_ndvd_c₀
    by_cases htd : p ^ t ∣ d.val
    · left
      obtain ⟨d₀, hd₀⟩ := htd
      refine ⟨(d₀ : ZMod (p ^ k)) * ((hc₀_unit.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)), ?_⟩
      have hc_eq : c = ((p ^ t : ℕ) : ZMod (p ^ k)) * (c₀ : ZMod (p ^ k)) := by
        rw [← Nat.cast_mul, ← hc₀, ZMod.natCast_zmod_val]
      have hd_eq : d = ((p ^ t : ℕ) : ZMod (p ^ k)) * (d₀ : ZMod (p ^ k)) := by
        rw [← Nat.cast_mul, ← hd₀, ZMod.natCast_zmod_val]
      rw [hc_eq, hd_eq]
      have hinv : ((hc₀_unit.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (c₀ : ZMod (p ^ k)) = 1 :=
        hc₀_unit.val_inv_mul
      calc (d₀ : ZMod (p ^ k)) * ((hc₀_unit.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
            (((p ^ t : ℕ) : ZMod (p ^ k)) * (c₀ : ZMod (p ^ k)))
          = ((p ^ t : ℕ) : ZMod (p ^ k)) * (d₀ : ZMod (p ^ k)) *
            (((hc₀_unit.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (c₀ : ZMod (p ^ k))) := by ring
        _ = ((p ^ t : ℕ) : ZMod (p ^ k)) * (d₀ : ZMod (p ^ k)) := by rw [hinv, mul_one]
    · right
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have ht_zero : t = 0 := by omega
        rw [ht_zero, pow_zero] at htd
        exact htd (one_dvd _)
      refine ⟨t, ht1, le_of_lt ht_lt, (zmod_pow_dvd_iff hp (le_of_lt ht_lt) c).mpr ⟨c₀, hc₀⟩, ?_, ?_⟩
      · have hc_eq : c = ((p ^ t : ℕ) : ZMod (p ^ k)) * (c₀ : ZMod (p ^ k)) := by
          rw [← Nat.cast_mul, ← hc₀, ZMod.natCast_zmod_val]
        rw [hc_eq, ← mul_assoc, zmod_pow_mul_pow_eq_zero (by omega), zero_mul]
      · intro h0
        have hd_eq : d = (d.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val d).symm
        rw [hd_eq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
        have hpk : p ^ k = p ^ (k - t) * p ^ t := by rw [← pow_add]; congr 1; omega
        have h0' : p ^ (k - t) * p ^ t ∣ p ^ (k - t) * d.val := dvd_trans (dvd_of_eq hpk.symm) h0
        exact htd ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (k - t))).mp h0')

lemma exists_prim_unit_char {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    ∃ χ : (ZMod (p ^ k))ˣ →* ℂˣ,
      ∀ (y : ZMod (p ^ k)), ¬ ((p : ZMod (p ^ k)) ∣ y) →
        ∀ (hu : IsUnit (1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * y)),
          χ hu.unit ≠ 1 := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  have hsq : ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = 0 :=
    zmod_pow_mul_pow_eq_zero (by omega)
  have hu0_isUnit : IsUnit (1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) := by
    rw [zmod_pow_isUnit_iff hp (by omega)]
    intro hdvd
    have h1 : ((p : ZMod (p ^ k)) ∣ ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) := by
      have : p ^ (k - 1) = p * p ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
      rw [this, Nat.cast_mul]; exact dvd_mul_right _ _
    have h1dvd : (p : ZMod (p ^ k)) ∣ 1 := by
      have := dvd_sub hdvd h1
      simpa using this
    have := (zmod_pow_dvd_iff (p := p) (k := k) (j := 1) hp (by omega : 1 ≤ k) 1).mp (by simpa using h1dvd)
    have hval1 : (1 : ZMod (p ^ k)).val = 1 := by
      have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
      exact ZMod.val_one (p ^ k)
    rw [pow_one, hval1] at this
    exact hp.not_dvd_one this
  let u₀ : (ZMod (p ^ k))ˣ := hu0_isUnit.unit
  have hu₀_val : (u₀ : ZMod (p ^ k)) = 1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) :=
    IsUnit.unit_spec hu0_isUnit
  have hu₀_pow : ∀ m : ℕ, ((u₀ ^ m : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
      1 + (m : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Units.val_mul, ih, hu₀_val]
      calc (1 + (m : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) *
            (1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)))
          = 1 + ((m : ZMod (p ^ k)) + 1) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) +
            (m : ZMod (p ^ k)) * (((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) *
              ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) := by ring
        _ = 1 + ((m + 1 : ℕ) : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
            rw [hsq, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  have hu₀_order : orderOf u₀ = p := by
    have hp_pow : u₀ ^ p = 1 := by
      apply Units.ext
      rw [hu₀_pow p, Units.val_one]
      have : (p : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = 0 := by
        rw [← Nat.cast_mul, ← pow_succ', show k - 1 + 1 = k by omega, ZMod.natCast_self]
      rw [this, add_zero]
    have hne1 : u₀ ≠ 1 := by
      intro h1
      have h2 : (1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) = 1 := by
        rw [← hu₀_val, h1, Units.val_one]
      have h3 : ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = 0 := by linear_combination h2
      rw [ZMod.natCast_eq_zero_iff] at h3
      have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
      exact Nat.not_le_of_gt hlt (Nat.le_of_dvd (pow_pos hp.pos _) h3)
    have hdvd : orderOf u₀ ∣ p := orderOf_dvd_of_pow_eq_one hp_pow
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact hp'
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ_prim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
  let ζu : ℂˣ := Units.mk0 ζ hζ_ne0
  have hζu_pow : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hζ_prim.pow_eq_one)
  let N : Subgroup (ZMod (p ^ k))ˣ := Subgroup.zpowers u₀
  have hwell : ∀ r₁ r₂ : ℤ, u₀ ^ r₁ = u₀ ^ r₂ → ζu ^ r₁ = ζu ^ r₂ := by
    intro r₁ r₂ heq
    have h1 : u₀ ^ (r₁ - r₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
    have hdvd : (p : ℤ) ∣ r₁ - r₂ := by
      rw [← hu₀_order]; exact orderOf_dvd_iff_zpow_eq_one.mpr h1
    obtain ⟨m, hm⟩ := hdvd
    have h2 : ζu ^ (r₁ - r₂) = 1 := by
      rw [hm, zpow_mul, zpow_natCast, hζu_pow, one_zpow]
    rw [zpow_sub] at h2
    exact eq_of_mul_inv_eq_one h2
  let φ : N →* ℂˣ :=
    { toFun := fun x => ζu ^ (Subgroup.mem_zpowers_iff.mp x.property).choose
      map_one' := by
        have h0 : u₀ ^ (0 : ℤ) = (1 : N).val := by simp
        have hspec := (Subgroup.mem_zpowers_iff.mp (1 : N).property).choose_spec
        have := hwell _ 0 (hspec.trans h0.symm)
        simpa using this
      map_mul' := fun x₁ x₂ => by
        have hs1 := (Subgroup.mem_zpowers_iff.mp x₁.property).choose_spec
        have hs2 := (Subgroup.mem_zpowers_iff.mp x₂.property).choose_spec
        have hs12 := (Subgroup.mem_zpowers_iff.mp (x₁ * x₂).property).choose_spec
        have hmul : u₀ ^ ((Subgroup.mem_zpowers_iff.mp x₁.property).choose +
            (Subgroup.mem_zpowers_iff.mp x₂.property).choose) = (x₁ * x₂).val := by
          rw [zpow_add, hs1, hs2]; rfl
        have := hwell _ _ (hs12.trans hmul.symm)
        simpa [zpow_add] using this }
  obtain ⟨χ, hχ⟩ := exists_char_extension N φ
  refine ⟨χ, fun y hy hu => ?_⟩
  have heq_pow : hu.unit = u₀ ^ y.val := by
    apply Units.ext
    rw [IsUnit.unit_spec, hu₀_pow y.val, ZMod.natCast_zmod_val, mul_comm]
  have hmemN : hu.unit ∈ N := by rw [heq_pow]; exact ⟨(y.val : ℤ), zpow_natCast u₀ y.val⟩
  have hval : χ hu.unit = ζu ^ y.val := by
    have h1 := hχ ⟨hu.unit, hmemN⟩
    have h2 : φ ⟨hu.unit, hmemN⟩ = ζu ^ (y.val : ℤ) := by
      dsimp [φ]
      have hs := (Subgroup.mem_zpowers_iff.mp hmemN).choose_spec
      exact hwell _ (y.val : ℤ) (hs.trans (heq_pow.trans (zpow_natCast u₀ y.val).symm))
    rw [h1, h2, zpow_natCast]
  rw [hval]
  intro h1
  have h1C : ζ ^ y.val = 1 := by simpa [ζu] using congrArg (fun u : ℂˣ => (u : ℂ)) h1
  have hp_dvd : p ∣ y.val := hζ_prim.dvd_of_pow_eq_one y.val h1C
  have hdvd1 := (zmod_pow_dvd_iff (p := p) (k := k) (j := 1) hp (by omega : 1 ≤ k) y).mpr (by simpa using hp_dvd)
  exact hy (by simpa [pow_one] using hdvd1)

/-! ### Cardinalities of GL2(ZMod (p^k)) and subgroup H -/

def redMod (p : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : GL2 (p ^ k₂) →* GL2 (p ^ k₁) :=
  Matrix.GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k₁)))

lemma redMod_surjective {p k₁ k₂ : ℕ} (hp : p.Prime) (hk₁ : 1 ≤ k₁) (h : k₁ ≤ k₂) :
    Function.Surjective (redMod p h) := by
  have : NeZero (p ^ k₁) := ⟨Nat.ne_of_gt (pow_pos hp.pos k₁)⟩
  have : NeZero (p ^ k₂) := ⟨Nat.ne_of_gt (pow_pos hp.pos k₂)⟩
  intro g
  let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k₂)) :=
    fun i j => (((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k₁))) i j).val : ZMod (p ^ k₂))
  have hmap : M.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k₁))) =
      (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k₁))) := by
    ext i j
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k₁))
      ((((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k₁))) i j).val : ℕ) : ZMod (p ^ k₂)) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdet_unit : IsUnit M.det := by
    rw [zmod_pow_isUnit_iff hp (by omega)]
    intro hdvd
    have hmap_det : ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k₁)) M.det =
        (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k₁))).det :=
      (RingHom.map_det (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k₁))) M).trans
        (congrArg Matrix.det hmap)
    have hp_dvd_gdet : (p : ZMod (p ^ k₁)) ∣ (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k₁))).det := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k₁)) q, ?_⟩
      rw [← hmap_det, hq, map_mul, map_natCast]
    have hg_unit : IsUnit (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k₁))).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
    exact (zmod_pow_isUnit_iff hp hk₁ _).mp hg_unit hp_dvd_gdet
  refine ⟨mkGL2 M hdet_unit, ?_⟩
  apply Units.ext
  change (mkGL2 M hdet_unit : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k₂))).map
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k₁))) = _
  rw [mkGL2_val, hmap]

lemma card_gl2_prime {p : ℕ} (hp : p.Prime) :
    Nat.card (GL2 p) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  rw [Nat.card_eq_fintype_card]
  let Good : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) :=
    Finset.univ.filter fun vw => vw.1 0 * vw.2 1 - vw.1 1 * vw.2 0 ≠ 0
  have hbij : Fintype.card (GL2 p) = Good.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun g : GL2 p =>
      (⟨(fun i => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0,
        fun i => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) i 1), by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hu : IsUnit (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
        have hne := isUnit_iff_ne_zero.mp hu
        rw [Matrix.det_fin_two] at hne
        exact fun h => hne (by simpa [mul_comm] using h)⟩ : Good)) ?_
    constructor
    · intro g₁ g₂ heq
      have h1 := congrArg (fun x : Good => x.val.1) heq
      have h2 := congrArg (fun x : Good => x.val.2) heq
      exact gl2_ext (congrFun h1 0) (congrFun h2 0) (congrFun h1 1) (congrFun h2 1)
    · rintro ⟨⟨v, w⟩, hvw⟩
      have hne : v 0 * w 1 - v 1 * w 0 ≠ 0 := (Finset.mem_filter.mp hvw).2
      let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![v 0, w 0; v 1, w 1]
      have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
        rw [Matrix.det_fin_two_of]; exact fun h => hne (by simpa [mul_comm] using h))
      refine ⟨mkGL2 M hdet, Subtype.ext (Prod.ext ?_ ?_)⟩
      · ext i; fin_cases i <;> simp [M, mkGL2_val]
      · ext i; fin_cases i <;> simp [M, mkGL2_val]
  rw [hbij]
  have hsum : Good.card = ∑ v : Fin 2 → ZMod p,
      (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 ≠ 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  have hfiber : ∀ v : Fin 2 → ZMod p,
      (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 ≠ 0).card =
        if v = 0 then 0 else p ^ 2 - p := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · rw [if_neg hv]
      have hcompl : (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 ≠ 0).card +
          (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 = 0).card =
          Fintype.card (Fin 2 → ZMod p) := by
        simpa [not_not] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 2 → ZMod p)))
          (p := fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 ≠ 0)
      have hzero_card : (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 = 0).card = p := by
        have himg : (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 = 0) =
            Finset.univ.image (fun c : ZMod p => c • v) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hdet0
            by_cases hv0 : v 0 ≠ 0
            · refine ⟨w 0 * (v 0)⁻¹, ?_⟩
              ext i; fin_cases i
              · simp [hv0]
              · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
                have h1 : v 0 * w 1 = v 1 * w 0 := sub_eq_zero.mp hdet0
                calc w 0 * (v 0)⁻¹ * v 1 = (v 0)⁻¹ * (v 1 * w 0) := by ring
                  _ = (v 0)⁻¹ * (v 0 * w 1) := by rw [← h1]
                  _ = w 1 := by rw [← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
            · push Not at hv0
              have hv1 : v 1 ≠ 0 := by
                intro hv1; apply hv; ext i; fin_cases i <;> assumption
              refine ⟨w 1 * (v 1)⁻¹, ?_⟩
              ext i; fin_cases i
              · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, hv0, mul_zero]
                rw [hv0, zero_mul, zero_sub, neg_eq_zero] at hdet0
                exact (mul_eq_zero.mp hdet0).resolve_left hv1 |>.symm
              · simp [hv1]
          · rintro ⟨c, rfl⟩
            simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [himg, Finset.card_image_of_injective]
        · simp
        · intro c₁ c₂ heq
          by_cases hv0 : v 0 ≠ 0
          · exact mul_right_cancel₀ hv0 (congrFun heq 0)
          · push Not at hv0
            have hv1 : v 1 ≠ 0 := fun hv1 => hv (by ext i; fin_cases i <;> assumption)
            exact mul_right_cancel₀ hv1 (congrFun heq 1)
      have htot : Fintype.card (Fin 2 → ZMod p) = p ^ 2 := by simp
      omega
  simp_rw [hfiber]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hnz : (Finset.univ.filter fun v : Fin 2 → ZMod p => ¬ v = 0).card = p ^ 2 - 1 := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 2 → ZMod p))) (p := fun v => v = 0)
    have h2 : (Finset.univ.filter fun v : Fin 2 → ZMod p => v = 0).card = 1 := by
      rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton]
    have h3 : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p ^ 2 := by simp
    omega
  rw [hnz]

lemma card_ker_redMod_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card (redMod p hk).ker = p ^ (4 * (k - 1)) := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  have : NeZero (p ^ 1) := ⟨Nat.ne_of_gt (pow_pos hp.pos 1)⟩
  rw [Nat.card_eq_fintype_card]
  have hmul_p : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ']; congr 1; omega
  let toMat : (Fin 2 → Fin 2 → Fin (p ^ (k - 1))) → Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
    fun A => 1 + (p : ZMod (p ^ k)) • Matrix.of fun i j => ((A i j).val : ZMod (p ^ k))
  have hunit : ∀ A, IsUnit (toMat A).det := by
    intro A
    rw [zmod_pow_isUnit_iff hp hk]
    intro hdvd
    have hdet_mod : (p : ZMod (p ^ k)) ∣ (toMat A).det - 1 := by
      have h00 : toMat A 0 0 = 1 + (p : ZMod (p ^ k)) * ((A 0 0).val : ZMod (p ^ k)) := by simp [toMat]
      have h01 : toMat A 0 1 = (p : ZMod (p ^ k)) * ((A 0 1).val : ZMod (p ^ k)) := by simp [toMat]
      have h10 : toMat A 1 0 = (p : ZMod (p ^ k)) * ((A 1 0).val : ZMod (p ^ k)) := by simp [toMat]
      have h11 : toMat A 1 1 = 1 + (p : ZMod (p ^ k)) * ((A 1 1).val : ZMod (p ^ k)) := by simp [toMat]
      rw [Matrix.det_fin_two, h00, h01, h10, h11]
      refine ⟨((A 0 0).val : ZMod (p ^ k)) + ((A 1 1).val : ZMod (p ^ k)) +
          (p : ZMod (p ^ k)) * (((A 0 0).val : ZMod (p ^ k)) * ((A 1 1).val : ZMod (p ^ k)) -
            ((A 0 1).val : ZMod (p ^ k)) * ((A 1 0).val : ZMod (p ^ k))), ?_⟩
      ring
    have h1dvd : (p : ZMod (p ^ k)) ∣ 1 := by
      have := dvd_sub hdvd hdet_mod
      simpa using this
    have h2 := (zmod_pow_dvd_iff (p := p) (k := k) (j := 1) hp hk 1).mp (by simpa using h1dvd)
    have hval1 : (1 : ZMod (p ^ k)).val = 1 := by
      have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
      exact ZMod.val_one (p ^ k)
    rw [pow_one, hval1] at h2
    exact hp.not_dvd_one h2
  let f : (Fin 2 → Fin 2 → Fin (p ^ (k - 1))) → (redMod p hk).ker := fun A =>
    ⟨mkGL2 (toMat A) (hunit A), by
      rw [MonoidHom.mem_ker]
      apply Units.ext; ext i j
      change ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1)) ((mkGL2 (toMat A) (hunit A) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) i j
      rw [mkGL2_val]
      simp only [toMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        map_add, map_mul, map_natCast]
      have hp0 : (p : ZMod (p ^ 1)) = 0 := by rw [ZMod.natCast_eq_zero_iff]; simp
      rw [hp0, zero_mul, add_zero]
      fin_cases i <;> fin_cases j <;> simp only [Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        ↓reduceIte, Fin.reduceEq, map_one, map_zero]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro A₁ A₂ heq
      have hmat : toMat A₁ = toMat A₂ := by
        have := congrArg (fun x : (redMod p hk).ker => (x.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) heq
        simpa [f, mkGL2_val] using this
      ext i j
      have hij : (p : ZMod (p ^ k)) * ((A₁ i j).val : ZMod (p ^ k)) =
          (p : ZMod (p ^ k)) * ((A₂ i j).val : ZMod (p ^ k)) := by
        have h1 := congrFun (congrFun hmat i) j
        simp only [toMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h1
        exact add_left_cancel h1
      have hval1 : (p * (A₁ i j).val) % p ^ k = p * (A₁ i j).val :=
        Nat.mod_eq_of_lt (by rw [← hmul_p]; exact Nat.mul_lt_mul_of_pos_left (A₁ i j).isLt hp.pos)
      have hval2 : (p * (A₂ i j).val) % p ^ k = p * (A₂ i j).val :=
        Nat.mod_eq_of_lt (by rw [← hmul_p]; exact Nat.mul_lt_mul_of_pos_left (A₂ i j).isLt hp.pos)
      have hnat : p * (A₁ i j).val = p * (A₂ i j).val := by
        have h2 := congrArg ZMod.val hij
        simp only [← Nat.cast_mul, ZMod.val_natCast] at h2
        rwa [hval1, hval2] at h2
      exact Nat.eq_of_mul_eq_mul_left hp.pos hnat
    · rintro ⟨g, hg⟩
      have hdiv : ∀ i j : Fin 2, p ∣ ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j -
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j).val := by
        intro i j
        have h0 : ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1))
            ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j -
             (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j) = 0 := by
          rw [map_sub]
          have hg1 := congrFun (congrFun
            (congrArg (fun u : GL2 (p ^ 1) => (u : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) hg) i) j
          change ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1))
            ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j) =
            (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) i j at hg1
          rw [hg1]
          fin_cases i <;> fin_cases j <;> simp only [Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
            ↓reduceIte, Fin.reduceEq, map_one, map_zero, sub_self]
        have h1 : ((((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j -
            (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j).val : ℕ) : ZMod (p ^ 1)) = 0 := by
          have hcast := congrArg (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1)))
            (ZMod.natCast_zmod_val ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j -
              (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j)).symm
          rw [h0, map_natCast] at hcast
          exact hcast.symm
        simpa [pow_one] using (ZMod.natCast_eq_zero_iff _ _).mp h1
      let A : Fin 2 → Fin 2 → Fin (p ^ (k - 1)) := fun i j =>
        ⟨((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j -
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j).val / p, by
          have hlt := ZMod.val_lt ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j -
            (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j)
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt hmul_p.symm)⟩
      refine ⟨A, Subtype.ext (Units.ext ?_)⟩
      change toMat A = (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
      ext i j
      simp only [toMat, A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdiv i j), ZMod.natCast_zmod_val, add_sub_cancel]
  rw [← Fintype.card_of_bijective hbij]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul, ← pow_mul]
  congr 1; ring

lemma card_gl2_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card (GL2 (p ^ k)) = p ^ (4 * (k - 1)) * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  have : NeZero (p ^ 1) := ⟨Nat.ne_of_gt (pow_pos hp.pos 1)⟩
  have hsurj : Function.Surjective (redMod p hk) := redMod_surjective hp (le_refl 1) hk
  let e : (GL2 (p ^ k) ⧸ (redMod p hk).ker) ≃* GL2 (p ^ 1) :=
    QuotientGroup.quotientKerEquivOfSurjective (redMod p hk) hsurj
  have h1 : (redMod p hk).ker.index * Nat.card (redMod p hk).ker = Nat.card (GL2 (p ^ k)) :=
    Subgroup.index_mul_card (redMod p hk).ker
  rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, card_ker_redMod_one hp hk] at h1
  have hp1 : GL2 (p ^ 1) ≃* GL2 p := gl2RingEquiv (ZMod.ringEquivCongr (pow_one p))
  rw [Nat.card_congr hp1.toEquiv, card_gl2_prime hp, mul_comm] at h1
  exact h1.symm

/-! ### The explicit subgroup H(p, k) of index p^(k-1) * (p + 1) -/

def subH (p k : ℕ) : Subgroup (GL2 (p ^ k)) where
  carrier := {g | ((p ^ (k / 2) : ℕ) : ZMod (p ^ k)) ∣ (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1 ∧
                  ((p ^ (k - k / 2) : ℕ) : ZMod (p ^ k)) ∣ (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0}
  one_mem' := by simp
  mul_mem' := by
    rintro g₁ g₂ ⟨hb₁, hc₁⟩ ⟨hb₂, hc₂⟩
    constructor
    · change ((p ^ (k / 2) : ℕ) : ZMod (p ^ k)) ∣
        ((g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * (g₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 0 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
      exact dvd_add (dvd_mul_of_dvd_right hb₂ _) (dvd_mul_of_dvd_left hb₁ _)
    · change ((p ^ (k - k / 2) : ℕ) : ZMod (p ^ k)) ∣
        ((g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * (g₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 1 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
      exact dvd_add (dvd_mul_of_dvd_left hc₁ _) (dvd_mul_of_dvd_right hc₂ _)
  inv_mem' := by
    rintro g ⟨hb, hc⟩
    change ((p ^ (k / 2) : ℕ) : ZMod (p ^ k)) ∣
        ((g⁻¹ : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1 ∧
      ((p ^ (k - k / 2) : ℕ) : ZMod (p ^ k)) ∣
        ((g⁻¹ : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0
    rw [gl2_inv_val g]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Fin.isValue]
    exact ⟨dvd_mul_of_dvd_right (dvd_neg.mpr hb) _, dvd_mul_of_dvd_right (dvd_neg.mpr hc) _⟩

lemma subH_mul_offdiag_zero {p k : ℕ} (g₁ g₂ : subH p k) :
    (g₁.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1 *
    (g₂.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0 = 0 := by
  obtain ⟨⟨u, hu⟩, _⟩ := g₁.property
  obtain ⟨_, ⟨v, hv⟩⟩ := g₂.property
  rw [hu, hv]
  calc ((p ^ (k / 2) : ℕ) : ZMod (p ^ k)) * u * (((p ^ (k - k / 2) : ℕ) : ZMod (p ^ k)) * v)
      = (((p ^ (k / 2) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - k / 2) : ℕ) : ZMod (p ^ k))) * (u * v) := by ring
    _ = 0 := by rw [zmod_pow_mul_pow_eq_zero (by omega), zero_mul]

lemma subH_det_eq {p k : ℕ} (g : subH p k) :
    (Matrix.GeneralLinearGroup.det g.val : ZMod (p ^ k)) =
      (g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0 *
      (g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 1 := by
  change (g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))).det = _
  rw [Matrix.det_fin_two, subH_mul_offdiag_zero g g, sub_zero]

noncomputable def topLeftHom (p k : ℕ) : subH p k →* (ZMod (p ^ k))ˣ where
  toFun g := (isUnit_of_mul_isUnit_left (by
    rw [← subH_det_eq g]; exact (Matrix.GeneralLinearGroup.det g.val).isUnit)).unit
  map_one' := Units.ext (by rw [IsUnit.unit_spec]; rfl)
  map_mul' g₁ g₂ := Units.ext <| by
    rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec]
    change ((g₁.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
        (g₂.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 0 0 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [subH_mul_offdiag_zero g₁ g₂, add_zero]

lemma topLeftHom_val (p k : ℕ) (g : subH p k) :
    ((topLeftHom p k g : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
      (g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0 :=
  IsUnit.unit_spec _

lemma card_subH {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card (subH p k) = (p ^ (k - 1) * (p - 1)) ^ 2 * p ^ k := by
  classical
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  rw [Nat.card_eq_fintype_card]
  let l := k / 2
  let m := k - l
  have hlm : l + m = k := by dsimp [l, m]; omega
  have hplm : p ^ l * p ^ m = p ^ k := by rw [← pow_add, hlm]
  have hpml : p ^ m * p ^ l = p ^ k := by rw [mul_comm, hplm]
  let mkM : ((ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ × Fin (p ^ m) × Fin (p ^ l)) →
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := fun t =>
    !![(t.1 : ZMod (p ^ k)), ((p ^ l : ℕ) : ZMod (p ^ k)) * (t.2.2.1.val : ZMod (p ^ k));
       ((p ^ m : ℕ) : ZMod (p ^ k)) * (t.2.2.2.val : ZMod (p ^ k)), (t.2.1 : ZMod (p ^ k))]
  have hdet : ∀ t, IsUnit (mkM t).det := by
    intro t
    rw [Matrix.det_fin_two_of]
    have h0 : ((p ^ l : ℕ) : ZMod (p ^ k)) * (t.2.2.1.val : ZMod (p ^ k)) *
        (((p ^ m : ℕ) : ZMod (p ^ k)) * (t.2.2.2.val : ZMod (p ^ k))) = 0 := by
      calc _ = (((p ^ l : ℕ) : ZMod (p ^ k)) * ((p ^ m : ℕ) : ZMod (p ^ k))) *
            ((t.2.2.1.val : ZMod (p ^ k)) * (t.2.2.2.val : ZMod (p ^ k))) := by ring
        _ = 0 := by rw [zmod_pow_mul_pow_eq_zero (by omega), zero_mul]
    rw [h0, sub_zero]
    exact t.1.isUnit.mul t.2.1.isUnit
  let f : ((ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ × Fin (p ^ m) × Fin (p ^ l)) → subH p k := fun t =>
    ⟨mkGL2 (mkM t) (hdet t), ⟨by rw [mkGL2_val]; exact dvd_mul_right _ _,
      by rw [mkGL2_val]; exact dvd_mul_right _ _⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨a₁, d₁, b₁, c₁⟩ ⟨a₂, d₂, b₂, c₂⟩ heq
      have hmat : mkM (a₁, d₁, b₁, c₁) = mkM (a₂, d₂, b₂, c₂) := by
        have := congrArg (fun x : subH p k => (x.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) heq
        simpa [f, mkGL2_val] using this
      have ha : a₁ = a₂ := Units.ext (by simpa [mkM] using congrFun (congrFun hmat 0) 0)
      have hd : d₁ = d₂ := Units.ext (by simpa [mkM] using congrFun (congrFun hmat 1) 1)
      have hb : b₁ = b₂ := by
        have h1 : ((p ^ l : ℕ) : ZMod (p ^ k)) * (b₁.val : ZMod (p ^ k)) =
            ((p ^ l : ℕ) : ZMod (p ^ k)) * (b₂.val : ZMod (p ^ k)) := by
          simpa [mkM] using congrFun (congrFun hmat 0) 1
        have h2 := congrArg ZMod.val h1
        simp only [← Nat.cast_mul, ZMod.val_natCast] at h2
        rw [Nat.mod_eq_of_lt (by rw [← hplm]; exact Nat.mul_lt_mul_of_pos_left b₁.isLt (pow_pos hp.pos l)),
            Nat.mod_eq_of_lt (by rw [← hplm]; exact Nat.mul_lt_mul_of_pos_left b₂.isLt (pow_pos hp.pos l))] at h2
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos l) h2)
      have hc : c₁ = c₂ := by
        have h1 : ((p ^ m : ℕ) : ZMod (p ^ k)) * (c₁.val : ZMod (p ^ k)) =
            ((p ^ m : ℕ) : ZMod (p ^ k)) * (c₂.val : ZMod (p ^ k)) := by
          simpa [mkM] using congrFun (congrFun hmat 1) 0
        have h2 := congrArg ZMod.val h1
        simp only [← Nat.cast_mul, ZMod.val_natCast] at h2
        rw [Nat.mod_eq_of_lt (by rw [← hpml]; exact Nat.mul_lt_mul_of_pos_left c₁.isLt (pow_pos hp.pos m)),
            Nat.mod_eq_of_lt (by rw [← hpml]; exact Nat.mul_lt_mul_of_pos_left c₂.isLt (pow_pos hp.pos m))] at h2
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m) h2)
      subst ha hd hb hc; rfl
    · intro g
      have ha_u : IsUnit ((g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0) :=
        isUnit_of_mul_isUnit_left (by rw [← subH_det_eq g]; exact (Matrix.GeneralLinearGroup.det g.val).isUnit)
      have hd_u : IsUnit ((g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 1) :=
        isUnit_of_mul_isUnit_right (by rw [← subH_det_eq g]; exact (Matrix.GeneralLinearGroup.det g.val).isUnit)
      have hb_dvd : p ^ l ∣ ((g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1).val :=
        (zmod_pow_dvd_iff hp (by omega) _).mp g.property.1
      have hc_dvd : p ^ m ∣ ((g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0).val :=
        (zmod_pow_dvd_iff hp (by omega) _).mp g.property.2
      let b' : Fin (p ^ m) := ⟨((g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1).val / p ^ l, by
        have hlt := ZMod.val_lt ((g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1)
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt hplm.symm)⟩
      let c' : Fin (p ^ l) := ⟨((g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0).val / p ^ m, by
        have hlt := ZMod.val_lt ((g.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0)
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt hpml.symm)⟩
      refine ⟨(ha_u.unit, hd_u.unit, b', c'), Subtype.ext (gl2_ext ?_ ?_ ?_ ?_)⟩
      · simp [f, mkGL2_val, mkM, IsUnit.unit_spec]
      · simp only [f, mkGL2_val, mkM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, b']
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hb_dvd, ZMod.natCast_zmod_val]
      · simp only [f, mkGL2_val, mkM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, c']
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hc_dvd, ZMod.natCast_zmod_val]
      · simp [f, mkGL2_val, mkM, IsUnit.unit_spec]
  rw [← Fintype.card_of_bijective hbij]
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega : 0 < k)]
  rw [sq, ← mul_assoc, mul_assoc (_ * _), ← pow_add, show m + l = k by omega]
  ring

lemma index_subH {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (subH p k).index = p ^ (k - 1) * (p + 1) := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  have h1 : (subH p k).index * Nat.card (subH p k) = Nat.card (GL2 (p ^ k)) :=
    Subgroup.index_mul_card (subH p k)
  rw [card_subH hp hk, card_gl2_prime_pow hp hk] at h1
  have hpos : 0 < (p ^ (k - 1) * (p - 1)) ^ 2 * p ^ k := by
    have hp0 : 0 < p := hp.pos
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    exact mul_pos (sq_pos_of_pos (mul_pos (pow_pos hp0 _) hp1)) (pow_pos hp0 _)
  have hmul : (p ^ (k - 1) * (p + 1)) * ((p ^ (k - 1) * (p - 1)) ^ 2 * p ^ k) =
      p ^ (4 * (k - 1)) * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
    have h1p : 1 ≤ p := hp.one_le
    have h1p2 : 1 ≤ p ^ 2 := one_le_pow₀ h1p
    have hp_le_p2 : p ≤ p ^ 2 := by nlinarith
    have hdiff1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [h1p, h1p2]; ring
    have hdiff2 : p ^ 2 - p = p * (p - 1) := by zify [h1p, hp_le_p2]; ring
    rw [hdiff1, hdiff2]
    have hpow : p ^ (k - 1) * (p ^ (k - 1)) ^ 2 * p ^ k = p ^ (4 * (k - 1)) * p := by
      have : p ^ (k - 1) * (p ^ (k - 1)) ^ 2 * p ^ k = p ^ ((k - 1) + 2 * (k - 1) + k) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      rw [this, ← pow_succ]
      congr 1; omega
    calc (p ^ (k - 1) * (p + 1)) * ((p ^ (k - 1) * (p - 1)) ^ 2 * p ^ k)
        = (p ^ (k - 1) * (p ^ (k - 1)) ^ 2 * p ^ k) * ((p - 1) * (p + 1) * (p - 1)) := by ring
      _ = (p ^ (4 * (k - 1)) * p) * ((p - 1) * (p + 1) * (p - 1)) := by rw [hpow]
      _ = p ^ (4 * (k - 1)) * ((p - 1) * (p + 1) * (p * (p - 1))) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans hmul.symm)

/-! ### Exact value for GL2(ZMod 2) and lower bounds for all prime powers -/

lemma maxDeg_gl2_two : maxDeg (GL2 2) = 2 := by
  let g₁ : GL2 2 := mkGL2 !![0, 1; 1, 1] (by decide)
  let g₂ : GL2 2 := mkGL2 !![1, 1; 1, 0] (by decide)
  have hg1_sq : g₁ * g₁ = g₂ := by
    apply gl2_ext <;> (simp [g₁, g₂, mkGL2_val]; try decide)
  have hg1_cube : g₁ ^ 3 = 1 := by
    rw [pow_succ, pow_two, hg1_sq]
    apply gl2_ext <;> (simp [g₁, g₂, mkGL2_val]; try decide)
  have hg1_ne1 : g₁ ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg (fun u : GL2 2 => (u : Matrix (Fin 2) (Fin 2) (ZMod 2))) h) 0) 0
    simp [g₁, mkGL2_val] at h00
  let C3 : Subgroup (GL2 2) := Subgroup.zpowers g₁
  have hC3_ord : orderOf g₁ = 3 := by
    have hdvd : orderOf g₁ ∣ 3 := orderOf_dvd_of_pow_eq_one hg1_cube
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hg1_ne1
    · exact h3
  have hC3_card : Fintype.card C3 = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hC3_ord]
  have hGL2_card : Fintype.card (GL2 2) = 6 := by
    have h := card_gl2_prime Nat.prime_two
    rw [Nat.card_eq_fintype_card] at h
    simpa using h
  have hC3_index : C3.index = 2 := by
    have h := Subgroup.index_mul_card C3
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hC3_card, hGL2_card] at h
    omega
  have hC3_abel : ∀ x y : C3, x * y = y * x := by
    rintro ⟨_, ⟨r₁, rfl⟩⟩ ⟨_, ⟨r₂, rfl⟩⟩
    apply Subtype.ext
    change g₁ ^ r₁ * g₁ ^ r₂ = g₁ ^ r₂ * g₁ ^ r₁
    rw [← zpow_add, ← zpow_add, add_comm]
  apply maxDeg_eq_of_bounds
  · -- Lower bound: induce nontrivial char of C3 to GL2 2
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hω_prim : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    let ωu : ℂˣ := Units.mk0 ω (Complex.exp_ne_zero _)
    have hωu_pow : ωu ^ 3 = 1 := Units.ext (by simpa [ωu] using hω_prim.pow_eq_one)
    have hwell : ∀ r₁ r₂ : ℤ, g₁ ^ r₁ = g₁ ^ r₂ → ωu ^ r₁ = ωu ^ r₂ := by
      intro r₁ r₂ heq
      have h1 : g₁ ^ (r₁ - r₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
      have hdvd : (3 : ℤ) ∣ r₁ - r₂ := by
        simpa [hC3_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h1
      obtain ⟨m, hm⟩ := hdvd
      have h2 : ωu ^ (r₁ - r₂) = 1 := by
        rw [hm, zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, hωu_pow, one_zpow]
      rw [zpow_sub] at h2
      exact eq_of_mul_inv_eq_one h2
    let lam : C3 →* ℂˣ :=
      { toFun := fun x => ωu ^ (Subgroup.mem_zpowers_iff.mp x.property).choose
        map_one' := by
          have hs := (Subgroup.mem_zpowers_iff.mp (1 : C3).property).choose_spec
          have := hwell _ 0 (hs.trans (by simp))
          simpa using this
        map_mul' := fun x₁ x₂ => by
          have hs1 := (Subgroup.mem_zpowers_iff.mp x₁.property).choose_spec
          have hs2 := (Subgroup.mem_zpowers_iff.mp x₂.property).choose_spec
          have hs12 := (Subgroup.mem_zpowers_iff.mp (x₁ * x₂).property).choose_spec
          have hmul : g₁ ^ ((Subgroup.mem_zpowers_iff.mp x₁.property).choose +
              (Subgroup.mem_zpowers_iff.mp x₂.property).choose) = (x₁ * x₂).val := by
            rw [zpow_add]
            exact congrArg₂ (· * ·) hs1 hs2
          have := hwell _ _ (hs12.trans hmul.symm)
          simpa [zpow_add] using this }
    have hlam_g1 : lam ⟨g₁, Subgroup.mem_zpowers g₁⟩ = ωu := by
      dsimp [lam]
      have hs := (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers g₁)).choose_spec
      simpa using hwell _ 1 (hs.trans (by simp))
    have hlam_g2 : lam ⟨g₂, by rw [← hg1_sq]; exact C3.mul_mem (Subgroup.mem_zpowers g₁) (Subgroup.mem_zpowers g₁)⟩ = ωu ^ 2 := by
      have heq : (⟨g₂, by rw [← hg1_sq]; exact C3.mul_mem (Subgroup.mem_zpowers g₁) (Subgroup.mem_zpowers g₁)⟩ : C3) =
          ⟨g₁, Subgroup.mem_zpowers g₁⟩ * ⟨g₁, Subgroup.mem_zpowers g₁⟩ := Subtype.ext hg1_sq.symm
      rw [heq, map_mul, hlam_g1, sq]
    have hω_ne_sq : ωu ≠ ωu ^ 2 := by
      intro h
      have h1 : ωu = 1 := by
        have : ωu * 1 = ωu * ωu := by simpa [sq] using h
        exact (mul_left_cancel this).symm
      have h1C : ω ^ 1 = 1 := by simpa [ωu] using congrArg (fun u : ℂˣ => (u : ℂ)) h1
      have := hω_prim.dvd_of_pow_eq_one 1 h1C
      omega
    have hC3_normal : C3.Normal := Subgroup.normal_of_index_eq_two hC3_index
    have hmackey : ∀ g : GL2 2, g ∉ C3 →
        ∃ h : C3, ∃ hmem : g⁻¹ * h * g ∈ C3, lam h ≠ lam ⟨g⁻¹ * h * g, hmem⟩ := by
      intro g hg
      have hmem : g⁻¹ * g₁ * g ∈ C3 := by
        have := hC3_normal.conj_mem g₁ (Subgroup.mem_zpowers g₁) g⁻¹
        simpa [mul_assoc] using this
      refine ⟨⟨g₁, Subgroup.mem_zpowers g₁⟩, hmem, ?_⟩
      -- Since C3 has 3 elements {1, g1, g2}, g⁻¹ g1 g ≠ 1 (as g1 ≠ 1), and if g⁻¹ g1 g = g1 then g commutes with g1!
      have hconj_ne1 : g⁻¹ * g₁ * g ≠ 1 := by
        intro h1; apply hg1_ne1
        have := congrArg (fun x => g * x * g⁻¹) h1
        simpa [mul_assoc] using this
      have hconj_eq_g2 : g⁻¹ * g₁ * g = g₂ := by
        -- Every element of C3 is 1, g1, or g2
        obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have hr_mod : g₁ ^ r = g₁ ^ (r % 3) := by
          have hdvd : (3 : ℤ) ∣ r - r % 3 := ⟨r / 3, by omega⟩
          obtain ⟨q, hq⟩ := hdvd
          have hsub : g₁ ^ (r - r % 3) = 1 := by
            rw [hq, zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, hg1_cube, one_zpow]
          rw [zpow_sub] at hsub
          exact eq_of_mul_inv_eq_one hsub
        have hlt : 0 ≤ r % 3 ∧ r % 3 < 3 := ⟨Int.emod_nonneg r (by norm_num), Int.emod_lt_of_pos r (by norm_num)⟩
        have hcases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · exfalso; apply hconj_ne1; rw [← hr, hr_mod, h0]; simp
        · exfalso
          have hcomm : g₁ * g = g * g₁ := by
            have h1' : g⁻¹ * g₁ * g = g₁ := by rw [← hr, hr_mod, h1]; simp
            calc g₁ * g = g * (g⁻¹ * g₁ * g) := by group
              _ = g * g₁ := by rw [h1']
          -- Check directly: any 2x2 matrix over ZMod 2 commuting with g1 = !![0,1;1,1] has a = d+c, b = c, hence lies in {0, 1, g1, g2}!
          have h00 : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 := by
            have := congrFun (congrFun
              (congrArg (fun u : GL2 2 => (u : Matrix (Fin 2) (Fin 2) (ZMod 2))) hcomm) 0) 0
            simp [g₁, mkGL2_val, Matrix.mul_apply, Fin.sum_univ_two] at this
            exact this
          have h01 : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 =
              (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 + (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 := by
            have := congrFun (congrFun
              (congrArg (fun u : GL2 2 => (u : Matrix (Fin 2) (Fin 2) (ZMod 2))) hcomm) 0) 1
            simp [g₁, mkGL2_val, Matrix.mul_apply, Fin.sum_univ_two] at this
            exact this
          have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          rcases hz2 ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0) with ha | ha <;>
            rcases hz2 ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1) with hb | hb
          · have hdet := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
            rw [Matrix.det_fin_two, h00, h01, ha, hb] at hdet
            simp at hdet
          · apply hg
            have heq : g = g₁ := gl2_ext (by rw [ha]; simp [g₁, mkGL2_val])
              (by rw [hb]; simp [g₁, mkGL2_val])
              (by rw [h00, hb]; simp [g₁, mkGL2_val])
              (by rw [h01, ha, hb]; simp [g₁, mkGL2_val])
            rw [heq]; exact Subgroup.mem_zpowers g₁
          · apply hg
            have heq : g = 1 := gl2_ext (by rw [ha]; simp)
              (by rw [hb]; simp)
              (by rw [h00, hb]; simp)
              (by rw [h01, ha, hb]; simp)
            rw [heq]; exact C3.one_mem
          · apply hg
            have heq : g = g₂ := gl2_ext (by rw [ha]; simp [g₂, mkGL2_val])
              (by rw [hb]; simp [g₂, mkGL2_val])
              (by rw [h00, hb]; simp [g₂, mkGL2_val])
              (by rw [h01, ha, hb]; simp [g₂, mkGL2_val]; decide)
            rw [heq]; rw [← hg1_sq]; exact C3.mul_mem (Subgroup.mem_zpowers g₁) (Subgroup.mem_zpowers g₁)
        · rw [← hr, hr_mod, h2]
          change g₁ ^ (2 : ℕ) = g₂
          rw [sq, hg1_sq]
      rw [hlam_g1]
      have hsub : (⟨g⁻¹ * g₁ * g, hmem⟩ : C3) =
          ⟨g₂, by rw [← hg1_sq]; exact C3.mul_mem (Subgroup.mem_zpowers g₁) (Subgroup.mem_zpowers g₁)⟩ :=
        Subtype.ext hconj_eq_g2
      rw [hsub, hlam_g2]
      exact hω_ne_sq
    refine ⟨IndSpace C3 lam, inferInstance, inferInstance, inferInstance, indRep C3 lam,
      isIrrep_indRep C3 lam hmackey, by rw [finrank_indSpace, hC3_index]⟩
  · rintro d ⟨V, _, _, _, ρ, hirr, rfl⟩
    have := finrank_le_index_of_abelian hirr C3 hC3_abel
    rwa [hC3_index] at this

lemma le_maxDeg_gl2_prime_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p + 1 ≤ maxDeg (GL2 p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    rcases (Nat.prime_two.eq_one_or_self_of_dvd p h2') with h1 | h2''
    · exact hp.ne_one h1
    · exact hp2 h2''
  have hneg1_ne1 : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have h1 : (-1 : ZMod p) = 1 := congrArg Units.val h
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h1]
        _ = 0 := sub_self _
    exact hp_odd h2
  -- Character χ : (ZMod p)ˣ →* ℂˣ with χ (-1) = -1
  let N : Subgroup (ZMod p)ˣ := Subgroup.zpowers (-1 : (ZMod p)ˣ)
  have hneg1_sq : (-1 : (ZMod p)ˣ) ^ 2 = 1 := by ext; simp
  have hneg1_ord : orderOf (-1 : (ZMod p)ˣ) = 2 := by
    have hdvd := orderOf_dvd_of_pow_eq_one hneg1_sq
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hneg1_ne1
    · exact h2
  have hwell : ∀ r₁ r₂ : ℤ, (-1 : (ZMod p)ˣ) ^ r₁ = (-1 : (ZMod p)ˣ) ^ r₂ →
      (-1 : ℂˣ) ^ r₁ = (-1 : ℂˣ) ^ r₂ := by
    intro r₁ r₂ heq
    have h1 : (-1 : (ZMod p)ˣ) ^ (r₁ - r₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
    have hdvd : (2 : ℤ) ∣ r₁ - r₂ := by
      simpa [hneg1_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h1
    obtain ⟨m, hm⟩ := hdvd
    have h2 : (-1 : ℂˣ) ^ (r₁ - r₂) = 1 := by
      rw [hm, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        show (-1 : ℂˣ) ^ 2 = 1 by ext; simp, one_zpow]
    rw [zpow_sub] at h2
    exact eq_of_mul_inv_eq_one h2
  let φ : N →* ℂˣ :=
    { toFun := fun x => (-1 : ℂˣ) ^ (Subgroup.mem_zpowers_iff.mp x.property).choose
      map_one' := by
        have hs := (Subgroup.mem_zpowers_iff.mp (1 : N).property).choose_spec
        simpa using hwell _ 0 (hs.trans (by simp))
      map_mul' := fun x₁ x₂ => by
        have hs1 := (Subgroup.mem_zpowers_iff.mp x₁.property).choose_spec
        have hs2 := (Subgroup.mem_zpowers_iff.mp x₂.property).choose_spec
        have hs12 := (Subgroup.mem_zpowers_iff.mp (x₁ * x₂).property).choose_spec
        have hmul : (-1 : (ZMod p)ˣ) ^ ((Subgroup.mem_zpowers_iff.mp x₁.property).choose +
            (Subgroup.mem_zpowers_iff.mp x₂.property).choose) = (x₁ * x₂).val := by
          rw [zpow_add]
          exact congrArg₂ (· * ·) hs1 hs2
        simpa [zpow_add] using hwell _ _ (hs12.trans hmul.symm) }
  obtain ⟨χ, hχ⟩ := exists_char_extension N φ
  have hχ_neg1 : χ (-1) = -1 := by
    have h1 := hχ ⟨-1, Subgroup.mem_zpowers (-1)⟩
    have hs := (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers (-1 : (ZMod p)ˣ))).choose_spec
    have h2 := hwell _ 1 (hs.trans (by simp))
    simpa [φ, h2] using h1
  -- Work on GL2 (p ^ 1) ≃* GL2 p
  let e1 : GL2 (p ^ 1) ≃* GL2 p := gl2RingEquiv (ZMod.ringEquivCongr (pow_one p))
  rw [← maxDeg_congr e1]
  let χ1 : (ZMod (p ^ 1))ˣ →* ℂˣ := χ.comp (Units.map (ZMod.ringEquivCongr (pow_one p)).toMonoidHom)
  let lam : subH p 1 →* ℂˣ := χ1.comp (topLeftHom p 1)
  have hmackey : ∀ g : GL2 (p ^ 1), g ∉ subH p 1 →
      ∃ h : subH p 1, ∃ hmem : g⁻¹ * h * g ∈ subH p 1, lam h ≠ lam ⟨g⁻¹ * h * g, hmem⟩ := by
    intro g hg
    let eR : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    set a : ZMod (p ^ 1) := (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 0
    set b : ZMod (p ^ 1) := (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 1
    set c : ZMod (p ^ 1) := (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 0
    set d : ZMod (p ^ 1) := (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 1
    have hc_unit : IsUnit c := by
      rw [zmod_pow_isUnit_iff hp (le_refl 1)]
      intro hdvd
      apply hg
      refine ⟨by simp, ?_⟩
      simpa using hdvd
    let ci : ZMod (p ^ 1) := (hc_unit.unit⁻¹ : (ZMod (p ^ 1))ˣ)
    have hci : ci * c = 1 := hc_unit.val_inv_mul
    let Hmat : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)) := !![-1, 2 * a * ci; 0, 1]
    have hHdet : IsUnit Hmat.det := by
      rw [Matrix.det_fin_two_of]
      have : (-1 : ZMod (p ^ 1)) * 1 - 2 * a * ci * 0 = -1 := by ring
      rw [this]; exact isUnit_one.neg
    let h0 : GL2 (p ^ 1) := mkGL2 Hmat hHdet
    have hh0_mem : h0 ∈ subH p 1 := ⟨by simp [h0, mkGL2_val, Hmat], by simp [h0, mkGL2_val, Hmat]⟩
    let Hmat' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)) := !![1, 2 * d * ci; 0, -1]
    have hHdet' : IsUnit Hmat'.det := by
      rw [Matrix.det_fin_two_of]
      have : (1 : ZMod (p ^ 1)) * -1 - 2 * d * ci * 0 = -1 := by ring
      rw [this]; exact isUnit_one.neg
    let h0' : GL2 (p ^ 1) := mkGL2 Hmat' hHdet'
    have hconj_eq : g⁻¹ * h0 * g = h0' := by
      have hmul : h0 * g = g * h0' := by
        apply gl2_ext
        · change ((h0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 0 0 =
            ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (h0' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 0 0
          rw [mkGL2_val, mkGL2_val]
          simp only [Hmat, Hmat', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          calc -1 * a + 2 * a * ci * c = -a + 2 * a * (ci * c) := by ring
            _ = a := by rw [hci]; ring
            _ = a * 1 + b * 0 := by ring
        · change ((h0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 0 1 =
            ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (h0' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 0 1
          rw [mkGL2_val, mkGL2_val]
          simp only [Hmat, Hmat', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          ring
        · change ((h0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 1 0 =
            ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (h0' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 1 0
          rw [mkGL2_val, mkGL2_val]
          simp only [Hmat, Hmat', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          ring
        · change ((h0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 1 1 =
            ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (h0' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 1 1
          rw [mkGL2_val, mkGL2_val]
          simp only [Hmat, Hmat', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          calc 0 * b + 1 * d = d := by ring
            _ = 2 * d * (ci * c) - d := by rw [hci]; ring
            _ = c * (2 * d * ci) + d * -1 := by ring
      calc g⁻¹ * h0 * g = g⁻¹ * (h0 * g) := by group
        _ = g⁻¹ * (g * h0') := by rw [hmul]
        _ = h0' := by group
    have hh0'_mem : g⁻¹ * h0 * g ∈ subH p 1 := by
      rw [hconj_eq]
      exact ⟨by simp [h0', mkGL2_val, Hmat'], by simp [h0', mkGL2_val, Hmat']⟩
    refine ⟨⟨h0, hh0_mem⟩, hh0'_mem, ?_⟩
    have htl1 : topLeftHom p 1 ⟨h0, hh0_mem⟩ = -1 := by
      apply Units.ext; rw [topLeftHom_val]; simp [h0, mkGL2_val, Hmat]
    have htl2 : topLeftHom p 1 ⟨g⁻¹ * h0 * g, hh0'_mem⟩ = 1 := by
      apply Units.ext; rw [topLeftHom_val]
      change ((g⁻¹ * h0 * g : GL2 (p ^ 1)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 0 = 1
      rw [hconj_eq]; simp [h0', mkGL2_val, Hmat']
    simp only [lam, MonoidHom.comp_apply, htl1, htl2, map_one, χ1]
    have hneg : Units.map (ZMod.ringEquivCongr (pow_one p)).toMonoidHom (-1 : (ZMod (p ^ 1))ˣ) =
        (-1 : (ZMod p)ˣ) := by ext; simp
    rw [hneg, hχ_neg1]
    intro hcontra
    have := congrArg (fun u : ℂˣ => (u : ℂ)) hcontra
    norm_num at this
  have hmem : (subH p 1).index ∈ degSet (GL2 (p ^ 1)) :=
    ⟨IndSpace (subH p 1) lam, inferInstance, inferInstance, inferInstance,
      indRep (subH p 1) lam, isIrrep_indRep (subH p 1) lam hmackey, finrank_indSpace _ _⟩
  have hle := le_maxDeg hmem
  rw [index_subH hp (le_refl 1)] at hle
  simpa using hle

lemma le_maxDeg_gl2_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    p ^ (k - 1) * (p + 1) ≤ maxDeg (GL2 (p ^ k)) := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  obtain ⟨χ, hχ⟩ := exists_prim_unit_char hp hk
  let lam : subH p k →* ℂˣ := χ.comp (topLeftHom p k)
  let l := k / 2
  let m := k - l
  have hl1 : 1 ≤ l := by dsimp [l]; omega
  have hlm : l + m = k := by dsimp [l, m]; omega
  have hl_le_m : l ≤ m := by dsimp [l, m]; omega
  have h2m : k ≤ m + m := by omega
  have hmackey : ∀ g : GL2 (p ^ k), g ∉ subH p k →
      ∃ h : subH p k, ∃ hmem : g⁻¹ * h * g ∈ subH p k, lam h ≠ lam ⟨g⁻¹ * h * g, hmem⟩ := by
    intro g hg
    set gm : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
    set gi : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
      ((g⁻¹ : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
    have hgg : gi * gm = 1 :=
      congrArg (fun u : GL2 (p ^ k) => (u : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))))
        (inv_mul_cancel g)
    set a : ZMod (p ^ k) := gm 0 0
    set b : ZMod (p ^ k) := gm 0 1
    set c : ZMod (p ^ k) := gm 1 0
    set d : ZMod (p ^ k) := gm 1 1
    set detInv : ZMod (p ^ k) := (((Matrix.GeneralLinearGroup.det g)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
    have hdetInv_unit : IsUnit detInv := ((Matrix.GeneralLinearGroup.det g)⁻¹).isUnit
    -- Helper: for any matrix E, build h = I + p^m * s * E ∈ K_m ≤ subH p k!
    have hKm_build : ∀ (s : ℕ) (E : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))),
        let c0 : ZMod (p ^ k) := ((p ^ m : ℕ) : ZMod (p ^ k)) * (s : ZMod (p ^ k))
        ∃ h : subH p k, ∃ hmem : g⁻¹ * h * g ∈ subH p k,
          ((topLeftHom p k h : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 + c0 * E 0 0 ∧
          ((topLeftHom p k ⟨g⁻¹ * h * g, hmem⟩ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
            1 + c0 * (gi * E * gm) 0 0 := by
      intro s E c0
      have hc0_sq : c0 * c0 = 0 := by
        dsimp [c0]
        calc ((p ^ m : ℕ) : ZMod (p ^ k)) * (s : ZMod (p ^ k)) *
              (((p ^ m : ℕ) : ZMod (p ^ k)) * (s : ZMod (p ^ k)))
            = (((p ^ m : ℕ) : ZMod (p ^ k)) * ((p ^ m : ℕ) : ZMod (p ^ k))) *
              ((s : ZMod (p ^ k)) * (s : ZMod (p ^ k))) := by ring
          _ = 0 := by rw [zmod_pow_mul_pow_eq_zero h2m, zero_mul]
      have hM_unit : IsUnit (1 + c0 • E).det := by
        rw [zmod_pow_isUnit_iff hp (by omega)]
        intro hdvd
        have hp_c0 : (p : ZMod (p ^ k)) ∣ c0 := by
          dsimp [c0]
          have : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
          rw [this, Nat.cast_mul, mul_assoc]; exact dvd_mul_right _ _
        have hdet_sub : (p : ZMod (p ^ k)) ∣ (1 + c0 • E).det - 1 := by
          have h00 : (1 + c0 • E) 0 0 = 1 + c0 * E 0 0 := by simp
          have h01 : (1 + c0 • E) 0 1 = c0 * E 0 1 := by simp
          have h10 : (1 + c0 • E) 1 0 = c0 * E 1 0 := by simp
          have h11 : (1 + c0 • E) 1 1 = 1 + c0 * E 1 1 := by simp
          rw [Matrix.det_fin_two, h00, h01, h10, h11]
          have h1 : (1 + c0 * E 0 0) * (1 + c0 * E 1 1) - (c0 * E 0 1) * (c0 * E 1 0) - 1 =
              c0 * (E 0 0 + E 1 1) + (c0 * c0) * (E 0 0 * E 1 1 - E 0 1 * E 1 0) := by ring
          rw [h1, hc0_sq, zero_mul, add_zero]
          exact dvd_mul_of_dvd_left hp_c0 _
        have h1dvd : (p : ZMod (p ^ k)) ∣ 1 := by simpa using dvd_sub hdvd hdet_sub
        have h2 := (zmod_pow_dvd_iff (p := p) (k := k) (j := 1) hp (by omega : 1 ≤ k) 1).mp (by simpa using h1dvd)
        have hval1 : (1 : ZMod (p ^ k)).val = 1 := by
          have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
          exact ZMod.val_one (p ^ k)
        rw [pow_one, hval1] at h2
        exact hp.not_dvd_one h2
      let h0 : GL2 (p ^ k) := mkGL2 (1 + c0 • E) hM_unit
      have hpl_pm : ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ ((p ^ m : ℕ) : ZMod (p ^ k)) := by
        have : p ^ m = p ^ l * p ^ (m - l) := by rw [← pow_add]; congr 1; omega
        rw [this, Nat.cast_mul]; exact dvd_mul_right _ _
      have hh0_mem : h0 ∈ subH p k := by
        refine ⟨?_, ?_⟩
        · rw [mkGL2_val]; simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.smul_apply, smul_eq_mul, zero_add]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpl_pm _) _
        · rw [mkGL2_val]; simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
            Matrix.smul_apply, smul_eq_mul, zero_add]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hconj_mat : ((g⁻¹ * h0 * g : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) =
          1 + c0 • (gi * E * gm) := by
        change gi * (h0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm = _
        rw [mkGL2_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hgg,
          Matrix.mul_smul, Matrix.smul_mul]
      have hconj_mem : g⁻¹ * h0 * g ∈ subH p k := by
        refine ⟨?_, ?_⟩
        · change ((p ^ l : ℕ) : ZMod (p ^ k)) ∣
            ((g⁻¹ * h0 * g : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1
          rw [hconj_mat]; simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.smul_apply, smul_eq_mul, zero_add]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpl_pm _) _
        · change ((p ^ m : ℕ) : ZMod (p ^ k)) ∣
            ((g⁻¹ * h0 * g : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0
          rw [hconj_mat]; simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
            Matrix.smul_apply, smul_eq_mul, zero_add]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      refine ⟨⟨h0, hh0_mem⟩, hconj_mem, ?_, ?_⟩
      · rw [topLeftHom_val]; simp [h0, mkGL2_val]
      · rw [topLeftHom_val]
        change ((g⁻¹ * h0 * g : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0 = _
        rw [hconj_mat]; simp
    -- Case split: is b and c BOTH divisible by p^l?
    by_cases hbc : ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ b ∧ ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ c
    · -- Then k must be odd (m = l + 1) and p^m does not divide c!
      have hc_not_pm : ¬ ((p ^ m : ℕ) : ZMod (p ^ k)) ∣ c := fun hcm => hg ⟨hbc.1, hcm⟩
      have hlm_ne : l ≠ m := fun heq => hc_not_pm (heq ▸ hbc.2)
      have hm_eq : m = l + 1 := by dsimp [l, m] at hlm_ne ⊢; omega
      have h3l : k ≤ 3 * l := by omega
      obtain ⟨c₀, hc₀⟩ := (zmod_pow_dvd_iff hp (by omega) c).mp hbc.2
      have hp_ndvd_c₀ : ¬ p ∣ c₀ := by
        intro hpc₀
        apply hc_not_pm
        rw [zmod_pow_dvd_iff hp (by omega), hm_eq, pow_succ, hc₀]
        exact mul_dvd_mul_left (p ^ l) hpc₀
      have hp_dvd_b : (p : ZMod (p ^ k)) ∣ b :=
        dvd_trans (by
          have : p ^ l = p * p ^ (l - 1) := by rw [← pow_succ']; congr 1; omega
          rw [this, Nat.cast_mul]; exact dvd_mul_right _ _) hbc.1
      have hd_unit : IsUnit d := by
        rw [zmod_pow_isUnit_iff hp (by omega)]
        intro hpd
        have hdet_u : IsUnit (a * d - b * c) := by
          have := (Matrix.isUnit_iff_isUnit_det gm).mp g.isUnit
          rwa [Matrix.det_fin_two] at this
        exact (zmod_pow_isUnit_iff hp (by omega) _).mp hdet_u
          (dvd_sub (dvd_mul_of_dvd_right hpd a) (dvd_mul_of_dvd_left hp_dvd_b c))
      -- Take h0 = !![1, p^l; 0, 1] ∈ subH p k!
      let Hmat : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := !![1, ((p ^ l : ℕ) : ZMod (p ^ k)); 0, 1]
      have hHdet : IsUnit Hmat.det := by rw [Matrix.det_fin_two_of]; simp
      let h0 : GL2 (p ^ k) := mkGL2 Hmat hHdet
      have hh0_mem : h0 ∈ subH p k := ⟨by simp [h0, mkGL2_val, Hmat, l], by simp [h0, mkGL2_val, Hmat]⟩
      have hconj_mat : ((g⁻¹ * h0 * g : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) =
          1 + ((p ^ l : ℕ) : ZMod (p ^ k)) •
            !![detInv * d * c, detInv * d * d;
               -(detInv * c * c), -(detInv * c * d)] := by
        have hHsplit : (h0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) =
            1 + ((p ^ l : ℕ) : ZMod (p ^ k)) • !![(0 : ZMod (p ^ k)), 1; 0, 0] := by
          rw [mkGL2_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [Hmat]
        change gi * (h0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm = _
        rw [hHsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hgg,
          Matrix.mul_smul, Matrix.smul_mul]
        congr 2
        dsimp [gi]
        rw [gl2_inv_val g]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, Matrix.cons_val_fin_one] <;>
          ring
      have hpl_c_sq : ((p ^ l : ℕ) : ZMod (p ^ k)) * -(detInv * c * c) = 0 := by
        obtain ⟨u, hu⟩ := hbc.2
        rw [hu]
        have h3 : ((p ^ l : ℕ) : ZMod (p ^ k)) * ((p ^ l : ℕ) : ZMod (p ^ k)) *
            ((p ^ l : ℕ) : ZMod (p ^ k)) = 0 := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add, ZMod.natCast_eq_zero_iff]
          exact pow_dvd_pow p (by omega)
        calc ((p ^ l : ℕ) : ZMod (p ^ k)) * -(detInv * (((p ^ l : ℕ) : ZMod (p ^ k)) * u) *
              (((p ^ l : ℕ) : ZMod (p ^ k)) * u))
            = -(((p ^ l : ℕ) : ZMod (p ^ k)) * ((p ^ l : ℕ) : ZMod (p ^ k)) *
                ((p ^ l : ℕ) : ZMod (p ^ k))) * (detInv * u * u) := by ring
          _ = 0 := by rw [h3, neg_zero, zero_mul]
      have hconj_mem : g⁻¹ * h0 * g ∈ subH p k := by
        refine ⟨?_, ?_⟩
        · change ((p ^ l : ℕ) : ZMod (p ^ k)) ∣
            ((g⁻¹ * h0 * g : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1
          rw [hconj_mat]
          simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, smul_eq_mul, zero_add]
          exact dvd_mul_right _ _
        · change ((p ^ m : ℕ) : ZMod (p ^ k)) ∣
            ((g⁻¹ * h0 * g : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0
          rw [hconj_mat]
          simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
            Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, smul_eq_mul, zero_add, hpl_c_sq]
          exact dvd_zero _
      refine ⟨⟨h0, hh0_mem⟩, hconj_mem, ?_⟩
      have htl1 : topLeftHom p k ⟨h0, hh0_mem⟩ = 1 := by
        apply Units.ext; rw [topLeftHom_val]; simp [h0, mkGL2_val, Hmat]
      have htl2_val : ((topLeftHom p k ⟨g⁻¹ * h0 * g, hconj_mem⟩ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
          1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * (detInv * d * (c₀ : ZMod (p ^ k))) := by
        rw [topLeftHom_val]
        change ((g⁻¹ * h0 * g : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0 = _
        rw [hconj_mat]
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, smul_eq_mul]
        have hc_eq : c = ((p ^ l : ℕ) : ZMod (p ^ k)) * (c₀ : ZMod (p ^ k)) := by
          rw [← Nat.cast_mul, ← hc₀, ZMod.natCast_zmod_val]
        rw [hc_eq]
        have h2l : k - 1 = l + l := by omega
        rw [h2l, pow_add, Nat.cast_mul]
        ring
      have hy_unit : IsUnit (detInv * d * (c₀ : ZMod (p ^ k))) := by
        refine (hdetInv_unit.mul hd_unit).mul ?_
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < k), Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr hp_ndvd_c₀
      have hy_ndvd : ¬ ((p : ZMod (p ^ k)) ∣ (detInv * d * (c₀ : ZMod (p ^ k)))) :=
        (zmod_pow_isUnit_iff hp (by omega) _).mp hy_unit
      have hu2 : IsUnit (1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * (detInv * d * (c₀ : ZMod (p ^ k)))) := by
        rw [← htl2_val]; exact (topLeftHom p k ⟨g⁻¹ * h0 * g, hconj_mem⟩).isUnit
      have htl2_eq : topLeftHom p k ⟨g⁻¹ * h0 * g, hconj_mem⟩ = hu2.unit := Units.ext htl2_val
      simp only [lam, MonoidHom.comp_apply, htl1, map_one, htl2_eq]
      exact (hχ _ hy_ndvd hu2).symm
    · -- Not both b, c divisible by p^l: pick E ∈ {E₁₁, E₁₂, E₂₁} with (gi * E * gm) 0 0 - E 0 0 not div by p^l!
      have hex_E : ∃ E : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
          ¬ ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ ((gi * E * gm) 0 0 - E 0 0) := by
        by_contra hall
        push Not at hall
        have hE12 := hall !![0, 1; 0, 0]
        have hE21 := hall !![0, 0; 1, 0]
        have hE11 := hall !![1, 0; 0, 0]
        have hv12 : (gi * !![(0 : ZMod (p ^ k)), 1; 0, 0] * gm) 0 0 - 0 = detInv * d * c := by
          dsimp [gi]; rw [gl2_inv_val g]
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue]
          ring
        have hv21 : (gi * !![(0 : ZMod (p ^ k)), 0; 1, 0] * gm) 0 0 - 0 = -(detInv * b * a) := by
          dsimp [gi]; rw [gl2_inv_val g]
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue]
          ring
        have hv11 : (gi * !![(1 : ZMod (p ^ k)), 0; 0, 0] * gm) 0 0 - 1 = detInv * b * c := by
          dsimp [gi]; rw [gl2_inv_val g]
          have hdet_mul : detInv * (a * d - b * c) = 1 := by
            have h1 : (Matrix.GeneralLinearGroup.det g : ZMod (p ^ k)) = a * d - b * c :=
              Matrix.det_fin_two gm
            rw [← h1]
            exact Units.inv_mul (Matrix.GeneralLinearGroup.det g)
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue]
          calc _ = detInv * (a * d) - detInv * (a * d - b * c) := by rw [hdet_mul]; ring
            _ = detInv * b * c := by ring
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero] at hE12 hE21 hE11
        rw [hv12] at hE12
        rw [hv21] at hE21
        rw [hv11] at hE11
        have hdetInv_cancel : ∀ x : ZMod (p ^ k),
            ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ detInv * x → ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ x := by
          intro x hx
          have hmul := dvd_mul_of_dvd_right hx (Matrix.GeneralLinearGroup.det g : ZMod (p ^ k))
          have : (Matrix.GeneralLinearGroup.det g : ZMod (p ^ k)) * (detInv * x) = x := by
            rw [← mul_assoc, Units.mul_inv, one_mul]
          rwa [this] at hmul
        have hdc : ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ d * c := hdetInv_cancel (d * c) (by simpa [mul_assoc] using hE12)
        have hba : ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ b * a := hdetInv_cancel (b * a) (by
          have := dvd_neg.mp hE21; simpa [mul_assoc] using this)
        have hbc_prod : ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ b * c := hdetInv_cancel (b * c) (by simpa [mul_assoc] using hE11)
        have hp_dvd_bc : (p : ZMod (p ^ k)) ∣ b * c :=
          dvd_trans (by
            have : p ^ l = p * p ^ (l - 1) := by rw [← pow_succ']; congr 1; omega
            rw [this, Nat.cast_mul]; exact dvd_mul_right _ _) hbc_prod
        have had_unit : IsUnit (a * d) := by
          rw [zmod_pow_isUnit_iff hp (by omega)]
          intro hpad
          have hdet_u : IsUnit (a * d - b * c) := by
            have := (Matrix.isUnit_iff_isUnit_det gm).mp g.isUnit
            rwa [Matrix.det_fin_two] at this
          exact (zmod_pow_isUnit_iff hp (by omega) _).mp hdet_u (dvd_sub hpad hp_dvd_bc)
        have ha_u : IsUnit a := isUnit_of_mul_isUnit_left had_unit
        have hd_u : IsUnit d := isUnit_of_mul_isUnit_right had_unit
        have hbd : ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ b := by
          have := dvd_mul_of_dvd_left hba ((ha_u.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
          rwa [mul_assoc, ha_u.mul_val_inv, mul_one] at this
        have hcd : ((p ^ l : ℕ) : ZMod (p ^ k)) ∣ c := by
          have := dvd_mul_of_dvd_right hdc ((hd_u.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
          rwa [← mul_assoc, hd_u.val_inv_mul, one_mul] at this
        exact hbc ⟨hbd, hcd⟩
      obtain ⟨E, hE⟩ := hex_E
      set δ : ZMod (p ^ k) := (gi * E * gm) 0 0 - E 0 0
      have hδ_ndvd : ¬ p ^ l ∣ δ.val := fun h => hE ((zmod_pow_dvd_iff hp (by omega) δ).mpr h)
      have hδ_ne0 : δ.val ≠ 0 := fun h0 => hδ_ndvd (by rw [h0]; exact dvd_zero _)
      let v : ℕ := padicValNat p δ.val
      have hv_lt : v < l := by
        by_contra hge; push Not at hge
        exact hδ_ndvd ((pow_dvd_pow p hge).trans pow_padicValNat_dvd)
      obtain ⟨δ₀, hδ₀⟩ := (pow_padicValNat_dvd : p ^ v ∣ δ.val)
      have hp_ndvd_δ₀ : ¬ p ∣ δ₀ := by
        intro hpδ₀
        have : Fact p.Prime := ⟨hp⟩
        have h1 : p ^ (v + 1) ∣ δ.val := by rw [hδ₀, pow_succ]; exact mul_dvd_mul_left _ hpδ₀
        have h2 : v + 1 ≤ padicValNat p δ.val := (padicValNat_dvd_iff_le hδ_ne0).mp h1
        omega
      let s : ℕ := p ^ (l - 1 - v)
      obtain ⟨h, hmem, htl1, htl2⟩ := hKm_build s E
      refine ⟨h, hmem, ?_⟩
      -- Show (topLeftHom h2) * (topLeftHom h)⁻¹ = 1 + p^(k-1) * δ₀!
      set c0 : ZMod (p ^ k) := ((p ^ m : ℕ) : ZMod (p ^ k)) * (s : ZMod (p ^ k))
      have hc0_sq : c0 * c0 = 0 := by
        dsimp [c0]
        calc ((p ^ m : ℕ) : ZMod (p ^ k)) * (s : ZMod (p ^ k)) *
              (((p ^ m : ℕ) : ZMod (p ^ k)) * (s : ZMod (p ^ k)))
            = (((p ^ m : ℕ) : ZMod (p ^ k)) * ((p ^ m : ℕ) : ZMod (p ^ k))) *
              ((s : ZMod (p ^ k)) * (s : ZMod (p ^ k))) := by ring
          _ = 0 := by rw [zmod_pow_mul_pow_eq_zero h2m, zero_mul]
      have hratio : (((topLeftHom p k ⟨g⁻¹ * h * g, hmem⟩ * (topLeftHom p k h)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
          1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * (δ₀ : ZMod (p ^ k)) := by
        have hinv1 : ((topLeftHom p k h)⁻¹ : (ZMod (p ^ k))ˣ).val = 1 - c0 * E 0 0 := by
          have hmul : (1 + c0 * E 0 0) * (1 - c0 * E 0 0) = 1 := by
            calc (1 + c0 * E 0 0) * (1 - c0 * E 0 0) = 1 - (c0 * c0) * (E 0 0 * E 0 0) := by ring
              _ = 1 := by rw [hc0_sq, zero_mul, sub_zero]
          have h1 : (topLeftHom p k h : ZMod (p ^ k)) * (1 - c0 * E 0 0) = 1 := by
            rw [htl1, hmul]
          have h2 := congrArg (fun x => ((topLeftHom p k h)⁻¹ : (ZMod (p ^ k))ˣ).val * x) h1
          rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at h2
          exact h2.symm
        rw [Units.val_mul, htl2, hinv1]
        have hc0δ : c0 * δ = ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * (δ₀ : ZMod (p ^ k)) := by
          have hδ_eq : δ = ((p ^ v : ℕ) : ZMod (p ^ k)) * (δ₀ : ZMod (p ^ k)) := by
            rw [← Nat.cast_mul, ← hδ₀, ZMod.natCast_zmod_val]
          rw [hδ_eq]
          dsimp [c0, s]
          rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add,
            show m + (l - 1 - v) + v = k - 1 by omega]
        calc (1 + c0 * (gi * E * gm) 0 0) * (1 - c0 * E 0 0)
            = 1 + c0 * δ - (c0 * c0) * ((gi * E * gm) 0 0 * E 0 0) := by
              dsimp [δ]; ring
          _ = 1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * (δ₀ : ZMod (p ^ k)) := by
              rw [hc0_sq, zero_mul, sub_zero, hc0δ]
      have hδ₀_ndvd : ¬ ((p : ZMod (p ^ k)) ∣ (δ₀ : ZMod (p ^ k))) := by
        rw [← zmod_pow_isUnit_iff hp (by omega), ZMod.isUnit_iff_coprime,
          Nat.coprime_pow_right_iff (by omega : 0 < k), Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr hp_ndvd_δ₀
      have hu_ratio : IsUnit (1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * (δ₀ : ZMod (p ^ k))) := by
        rw [← hratio]; exact (topLeftHom p k ⟨g⁻¹ * h * g, hmem⟩ * (topLeftHom p k h)⁻¹).isUnit
      have hne1 : χ (topLeftHom p k ⟨g⁻¹ * h * g, hmem⟩ * (topLeftHom p k h)⁻¹) ≠ 1 := by
        have heq : topLeftHom p k ⟨g⁻¹ * h * g, hmem⟩ * (topLeftHom p k h)⁻¹ = hu_ratio.unit :=
          Units.ext hratio
        rw [heq]; exact hχ _ hδ₀_ndvd hu_ratio
      intro heq_lam
      apply hne1
      simp only [lam, MonoidHom.comp_apply] at heq_lam
      rw [map_mul, map_inv, ← heq_lam, mul_inv_cancel]
  have hmem : (subH p k).index ∈ degSet (GL2 (p ^ k)) :=
    ⟨IndSpace (subH p k) lam, inferInstance, inferInstance, inferInstance,
      indRep (subH p k) lam, isIrrep_indRep (subH p k) lam hmackey, finrank_indSpace _ _⟩
  have hle := le_maxDeg hmem
  rwa [index_subH hp (by omega)] at hle

/-! ## Section 2B: Upper bounds for GL2(ZMod (p^k)) -/

lemma sum_weightProj_eq {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A]
    (hA : ∀ x y : A, x * y = y * x) [Fintype (A →* ℂˣ)] (v : V) :
    ∑ χ : A →* ℂˣ, weightProj ρ A χ v = v := by
  classical
  let L : V →ₗ[ℂ] V := (∑ χ : A →* ℂˣ, weightProj ρ A χ) - LinearMap.id
  have hle : (⨆ χ₀ : A →* ℂˣ, weightSpace ρ A χ₀) ≤ LinearMap.ker L := by
    refine iSup_le fun χ₀ => ?_
    intro w hw
    rw [LinearMap.mem_ker]
    simp only [L, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply]
    have hsum : ∑ χ : A →* ℂˣ, weightProj ρ A χ w = w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ χ₀)]
      rw [weightProj_of_mem ρ A χ₀ hw]
      have hzero : ∑ χ ∈ Finset.univ.erase χ₀, weightProj ρ A χ w = 0 := by
        refine Finset.sum_eq_zero fun χ hχ => ?_
        exact weightProj_of_mem_ne ρ A (Finset.ne_of_mem_erase hχ) hw
      rw [hzero, add_zero]
    rw [hsum, sub_self]
  rw [iSup_weightSpace_eq_top ρ A hA, top_le_iff] at hle
  have hv : v ∈ LinearMap.ker L := by rw [hle]; trivial
  rw [LinearMap.mem_ker] at hv
  simp only [L, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply] at hv
  exact sub_eq_zero.mp hv

lemma weightProj_comm_of_abelian {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A]
    (hA : ∀ x y : A, x * y = y * x) (χ : A →* ℂˣ) (a₀ : A) (v : V) :
    ρ a₀ (weightProj ρ A χ v) = weightProj ρ A χ (ρ a₀ v) := by
  rw [weightProj_apply, weightProj_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  have hab : (a₀ : G) * a = a * a₀ := congrArg Subtype.val (hA a₀ a)
  rw [hab]

lemma weightSpace_le_iSup_of_eig_ne_one {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (A : Subgroup G) [Fintype A]
    (hA : ∀ x y : A, x * y = y * x) [Fintype (A →* ℂˣ)] [DecidableEq (A →* ℂˣ)]
    (a₀ : A) (μ : ℂ) (hμ : μ ≠ 1) (W : Submodule ℂ V)
    (hW : ∀ v ∈ W, ρ a₀ v = μ • v)
    (Prim : Finset (A →* ℂˣ)) (hPrim : ∀ ψ : A →* ℂˣ, ψ ∉ Prim → ψ a₀ = 1) :
    W ≤ ⨆ ψ ∈ Prim, weightSpace ρ A ψ := by
  intro v hv
  have hproj0 : ∀ ψ : A →* ℂˣ, ψ ∉ Prim → weightProj ρ A ψ v = 0 := by
    intro ψ hnot
    have hψ1 : ψ a₀ = 1 := hPrim ψ hnot
    set w := weightProj ρ A ψ v
    have hw1 : ρ a₀ w = w := by
      have hmem := weightProj_mem ρ A ψ v a₀
      rw [hψ1, Units.val_one, one_smul] at hmem
      exact hmem
    have hw2 : ρ a₀ w = μ • w := by
      dsimp [w]
      rw [weightProj_comm_of_abelian ρ A hA ψ a₀ v, hW v hv, map_smul]
    have hdiff : (μ - 1) • w = 0 := by
      rw [sub_smul, one_smul, ← hw2, hw1, sub_self]
    exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hμ)
  have hv_sum : v = ∑ ψ ∈ Prim, weightProj ρ A ψ v := by
    conv_lhs => rw [← sum_weightProj_eq ρ A hA v]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun ψ _ hnot => hproj0 ψ hnot
  rw [hv_sum]
  exact Submodule.sum_mem _ fun ψ hψ =>
    le_iSup₂ (f := fun (ψ' : A →* ℂˣ) (_ : ψ' ∈ Prim) => weightSpace ρ A ψ') ψ hψ
      (weightProj_mem ρ A ψ v)

/-! ### Unipotent subgroup U, anti-involution tau, and Gelfand-Graev multiplicity-one -/

def matU {p k : ℕ} (x : ZMod (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
  !![1, x; 0, 1]

noncomputable def mkU {p k : ℕ} (x : ZMod (p ^ k)) : GL2 (p ^ k) :=
  mkGL2 (matU x) (by rw [matU, Matrix.det_fin_two_of]; simp)

lemma mkU_val {p k : ℕ} (x : ZMod (p ^ k)) :
    (mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) = !![1, x; 0, 1] :=
  mkGL2_val (matU x) _

lemma mkU_zero (p k : ℕ) : mkU (0 : ZMod (p ^ k)) = 1 := by
  apply gl2_ext <;> simp [mkU_val]

lemma mkU_add {p k : ℕ} (x y : ZMod (p ^ k)) : mkU (x + y) = mkU x * mkU y := by
  apply gl2_ext
  · change (mkU (x + y) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0 =
      ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
        (mkU y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 0 0
    simp [mkU_val, Matrix.mul_apply, Fin.sum_univ_two]
  · change (mkU (x + y) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1 =
      ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
        (mkU y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 0 1
    simp [mkU_val, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · change (mkU (x + y) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0 =
      ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
        (mkU y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 1 0
    simp [mkU_val, Matrix.mul_apply, Fin.sum_univ_two]
  · change (mkU (x + y) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 1 =
      ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
        (mkU y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 1 1
    simp [mkU_val, Matrix.mul_apply, Fin.sum_univ_two]

def subU (p k : ℕ) : Subgroup (GL2 (p ^ k)) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0 = 1 ∧
                  (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0 = 0 ∧
                  (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro g₁ g₂ ⟨h100, h110, h111⟩ ⟨h200, h210, h211⟩
    refine ⟨?_, ?_, ?_⟩
    · change ((g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
          (g₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 0 0 = 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, h100, h200, h210]
    · change ((g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
          (g₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, h110, h210]
    · change ((g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
          (g₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 1 1 = 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, h110, h111, h211]
  inv_mem' := by
    rintro g ⟨h00, h10, h11⟩
    have hdet : (Matrix.GeneralLinearGroup.det g : ZMod (p ^ k)) = 1 := by
      change (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))).det = 1
      rw [Matrix.det_fin_two, h00, h10, h11]; ring
    have hdetInv : (((Matrix.GeneralLinearGroup.det g)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by
      have hu : Matrix.GeneralLinearGroup.det g = 1 := Units.ext hdet
      rw [hu, inv_one, Units.val_one]
    refine ⟨?_, ?_, ?_⟩ <;>
      change ((g⁻¹ : GL2 (p ^ k)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) _ _ = _ <;>
      rw [gl2_inv_val g] <;>
      simp [hdetInv, h00, h10, h11]

noncomputable def mkUSub {p k : ℕ} (x : ZMod (p ^ k)) : subU p k :=
  ⟨mkU x, ⟨by simp [mkU_val], by simp [mkU_val], by simp [mkU_val]⟩⟩

lemma mkUSub_zero (p k : ℕ) : mkUSub (0 : ZMod (p ^ k)) = 1 :=
  Subtype.ext (mkU_zero p k)

lemma mkUSub_add {p k : ℕ} (x y : ZMod (p ^ k)) : mkUSub (x + y) = mkUSub x * mkUSub y :=
  Subtype.ext (mkU_add x y)

lemma mkUSub_pow_nat {p k : ℕ} (m : ℕ) (x : ZMod (p ^ k)) :
    (mkUSub x) ^ m = mkUSub ((m : ZMod (p ^ k)) * x) := by
  induction m with
  | zero => simp [mkUSub_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← mkUSub_add]
    congr 1
    push_cast; ring

lemma mkUSub_surj {p k : ℕ} (u : subU p k) :
    ∃ x : ZMod (p ^ k), mkUSub x = u := by
  refine ⟨(u.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1, Subtype.ext ?_⟩
  rcases u.property with ⟨h00, h10, h11⟩
  exact gl2_ext (by simp [mkUSub, mkU_val, h00]) (by simp [mkUSub, mkU_val])
    (by simp [mkUSub, mkU_val, h10]) (by simp [mkUSub, mkU_val, h11])

lemma subU_abel (p k : ℕ) : ∀ u₁ u₂ : subU p k, u₁ * u₂ = u₂ * u₁ := by
  intro u₁ u₂
  obtain ⟨x₁, rfl⟩ := mkUSub_surj u₁
  obtain ⟨x₂, rfl⟩ := mkUSub_surj u₂
  rw [← mkUSub_add, ← mkUSub_add, add_comm]

noncomputable def tauGL2 {R : Type} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.GeneralLinearGroup (Fin 2) R :=
  mkGL2 !![(g : Matrix (Fin 2) (Fin 2) R) 1 1, (g : Matrix (Fin 2) (Fin 2) R) 0 1;
           (g : Matrix (Fin 2) (Fin 2) R) 1 0, (g : Matrix (Fin 2) (Fin 2) R) 0 0] <| by
    have hdet : IsUnit (g : Matrix (Fin 2) (Fin 2) R).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
    rw [Matrix.det_fin_two_of]
    rw [Matrix.det_fin_two] at hdet
    simpa [mul_comm] using hdet

lemma tauGL2_val {R : Type} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    (tauGL2 g : Matrix (Fin 2) (Fin 2) R) =
      !![(g : Matrix (Fin 2) (Fin 2) R) 1 1, (g : Matrix (Fin 2) (Fin 2) R) 0 1;
         (g : Matrix (Fin 2) (Fin 2) R) 1 0, (g : Matrix (Fin 2) (Fin 2) R) 0 0] :=
  mkGL2_val _ _

lemma tauGL2_mul {R : Type} [CommRing R] (x y : Matrix.GeneralLinearGroup (Fin 2) R) :
    tauGL2 (x * y) = tauGL2 y * tauGL2 x := by
  apply gl2_ext <;>
    (change (tauGL2 (x * y) : Matrix (Fin 2) (Fin 2) R) _ _ =
      ((tauGL2 y : Matrix (Fin 2) (Fin 2) R) * (tauGL2 x : Matrix (Fin 2) (Fin 2) R)) _ _
     rw [tauGL2_val, tauGL2_val, tauGL2_val]
     change (!![((x : Matrix (Fin 2) (Fin 2) R) * (y : Matrix (Fin 2) (Fin 2) R)) 1 1,
                ((x : Matrix (Fin 2) (Fin 2) R) * (y : Matrix (Fin 2) (Fin 2) R)) 0 1;
                ((x : Matrix (Fin 2) (Fin 2) R) * (y : Matrix (Fin 2) (Fin 2) R)) 1 0,
                ((x : Matrix (Fin 2) (Fin 2) R) * (y : Matrix (Fin 2) (Fin 2) R)) 0 0]) _ _ = _
     simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
       Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
     ring)

lemma tauGL2_inv {R : Type} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    tauGL2 (tauGL2 g) = g := by
  apply gl2_ext <;> simp [tauGL2_val]

lemma tauGL2_subU {p k : ℕ} (u : subU p k) : tauGL2 (u : GL2 (p ^ k)) = u := by
  rcases u.property with ⟨h00, _, h11⟩
  apply gl2_ext <;> simp [tauGL2_val, h00, h11]

lemma finrank_weightSpace_subU_le_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL2 (p ^ k)) V} (hirr : IsIrrep ρ)
    (ψ : subU p k →* ℂˣ)
    (hprim : ψ (mkUSub ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) ≠ 1) :
    Module.finrank ℂ (weightSpace ρ (subU p k) ψ) ≤ 1 := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  have hψ_inj : ∀ x : ZMod (p ^ k), x ≠ 0 → ψ (mkUSub x) ≠ 1 := by
    intro x hx0 hψ1
    have hxval0 : x.val ≠ 0 := fun h => hx0 ((ZMod.val_eq_zero x).mp h)
    let v : ℕ := padicValNat p x.val
    have hv_lt : v < k := by
      by_contra hge; push Not at hge
      have hpk_dvd : p ^ k ∣ x.val := (pow_dvd_pow p hge).trans pow_padicValNat_dvd
      exact hxval0 (Nat.eq_zero_of_dvd_of_lt hpk_dvd (ZMod.val_lt x))
    obtain ⟨x₀, hx₀⟩ := (pow_padicValNat_dvd : p ^ v ∣ x.val)
    have hp_ndvd_x₀ : ¬ p ∣ x₀ := by
      intro hpx₀
      have : Fact p.Prime := ⟨hp⟩
      have h1 : p ^ (v + 1) ∣ x.val := by rw [hx₀, pow_succ]; exact mul_dvd_mul_left _ hpx₀
      have h2 : v + 1 ≤ padicValNat p x.val := (padicValNat_dvd_iff_le hxval0).mp h1
      omega
    have hx₀_u : IsUnit (x₀ : ZMod (p ^ k)) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < k), Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr hp_ndvd_x₀
    let invX : ZMod (p ^ k) := (hx₀_u.unit⁻¹ : (ZMod (p ^ k))ˣ)
    let m : ℕ := p ^ (k - 1 - v) * invX.val
    have hmx : (m : ZMod (p ^ k)) * x = ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
      have hx_eq : x = ((p ^ v : ℕ) : ZMod (p ^ k)) * (x₀ : ZMod (p ^ k)) := by
        rw [← Nat.cast_mul, ← hx₀, ZMod.natCast_zmod_val]
      rw [hx_eq]
      dsimp [m]
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      have hinv : invX * (x₀ : ZMod (p ^ k)) = 1 := hx₀_u.val_inv_mul
      calc ((p ^ (k - 1 - v) : ℕ) : ZMod (p ^ k)) * invX *
            (((p ^ v : ℕ) : ZMod (p ^ k)) * (x₀ : ZMod (p ^ k)))
          = (((p ^ (k - 1 - v) : ℕ) : ZMod (p ^ k)) * ((p ^ v : ℕ) : ZMod (p ^ k))) *
            (invX * (x₀ : ZMod (p ^ k))) := by ring
        _ = ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
            rw [hinv, mul_one, ← Nat.cast_mul, ← pow_add, show k - 1 - v + v = k - 1 by omega]
    apply hprim
    rw [← hmx, ← mkUSub_pow_nat m x, map_pow, hψ1, one_pow]
  refine finrank_weightSpace_le_one hirr (subU p k) ψ tauGL2 tauGL2_mul tauGL2_inv tauGL2_subU ?_
  intro g
  set gm : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
  set a : ZMod (p ^ k) := gm 0 0
  set b : ZMod (p ^ k) := gm 0 1
  set c : ZMod (p ^ k) := gm 1 0
  set d : ZMod (p ^ k) := gm 1 1
  rcases zmod_pow_ideal_total hp hk c (d - a) with ⟨x, hx⟩ | ⟨t, ht1, htk, hpt_c, hkt_c0, hkt_da⟩
  · left
    refine ⟨mkUSub x, mkUSub (-x), ?_, ?_⟩
    · apply gl2_ext
      · change ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm *
            (mkU (-x) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 0 0 =
          (tauGL2 g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0
        rw [mkU_val, mkU_val, tauGL2_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        linear_combination hx
      · change ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm *
            (mkU (-x) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 0 1 =
          (tauGL2 g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 1
        rw [mkU_val, mkU_val, tauGL2_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        linear_combination -x * hx
      · change ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm *
            (mkU (-x) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 1 0 =
          (tauGL2 g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0
        rw [mkU_val, mkU_val, tauGL2_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      · change ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm *
            (mkU (-x) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 1 1 =
          (tauGL2 g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 1
        rw [mkU_val, mkU_val, tauGL2_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        linear_combination -hx
    · rw [← map_mul, ← mkUSub_add, add_neg_cancel, mkUSub_zero, map_one]
  · right
    have hp_c : (p : ZMod (p ^ k)) ∣ c :=
      dvd_trans (by
        have : p ^ t = p * p ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
        rw [this, Nat.cast_mul]; exact dvd_mul_right _ _) hpt_c
    have ha_unit : IsUnit a := by
      rw [zmod_pow_isUnit_iff hp hk]
      intro hpa
      have hdet_u : IsUnit (a * d - b * c) := by
        have := (Matrix.isUnit_iff_isUnit_det gm).mp g.isUnit
        rwa [Matrix.det_fin_two] at this
      exact (zmod_pow_isUnit_iff hp hk _).mp hdet_u
        (dvd_sub (dvd_mul_of_dvd_left hpa d) (dvd_mul_of_dvd_right hp_c b))
    let ai : ZMod (p ^ k) := (ha_unit.unit⁻¹ : (ZMod (p ^ k))ˣ)
    have hai : ai * a = 1 := ha_unit.val_inv_mul
    let x : ZMod (p ^ k) := ((p ^ (k - t) : ℕ) : ZMod (p ^ k))
    let y : ZMod (p ^ k) := x * d * ai
    refine ⟨mkUSub x, mkUSub y, ?_, ?_⟩
    · apply gl2_ext
      · change ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm) 0 0 =
          (gm * (mkU y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 0 0
        rw [mkU_val, mkU_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        linear_combination hkt_c0
      · change ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm) 0 1 =
          (gm * (mkU y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 0 1
        rw [mkU_val, mkU_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        dsimp [y]
        linear_combination -(x * d) * hai
      · change ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm) 1 0 =
          (gm * (mkU y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 1 0
        rw [mkU_val, mkU_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      · change ((mkU x : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * gm) 1 1 =
          (gm * (mkU y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) 1 1
        rw [mkU_val, mkU_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        dsimp [y]
        linear_combination -(d * ai) * hkt_c0
    · intro heq
      have hdiff1 : ψ (mkUSub (y + -x)) = 1 := by
        rw [mkUSub_add, map_mul, ← heq, ← map_mul, ← mkUSub_add, add_neg_cancel, mkUSub_zero, map_one]
      have hyx0 : y + -x = 0 := by
        by_contra hne
        exact hψ_inj (y + -x) hne hdiff1
      apply hkt_da
      dsimp [x, y] at hyx0 ⊢
      have h1 : x * d * ai * a = x * a := by
        have : x * d * ai = x := by linear_combination hyx0
        rw [this]
      calc x * (d - a) = x * d * (ai * a) - x * a := by rw [hai]; ring
        _ = x * d * ai * a - x * a := by ring
        _ = 0 := by rw [h1, sub_self]

lemma card_prim_subU_chars {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    [Fintype (subU p k →* ℂˣ)] :
    (Finset.univ.filter fun ψ : subU p k →* ℂˣ =>
      ψ (mkUSub ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) ≠ 1).card ≤ (p - 1) * p ^ (k - 1) := by
  classical
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  let Q : Polynomial ℂ := ∑ i ∈ Finset.range p, (Polynomial.X ^ (p ^ (k - 1))) ^ i
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (1 : ℂ)) h0
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_zero] at h1
    exact Nat.cast_ne_zero.mpr hp.ne_zero h1
  have hQ_deg : Q.natDegree ≤ (p - 1) * p ^ (k - 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [← pow_mul, Polynomial.natDegree_X_pow]
    calc p ^ (k - 1) * i ≤ p ^ (k - 1) * (p - 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (p - 1) * p ^ (k - 1) := mul_comm _ _
  let f : (subU p k →* ℂˣ) → ℂ := fun ψ => (ψ (mkUSub 1) : ℂ)
  have hf_inj : Function.Injective f := by
    intro ψ₁ ψ₂ heq
    have h1 : ψ₁ (mkUSub 1) = ψ₂ (mkUSub 1) := Units.ext heq
    ext u
    obtain ⟨x, rfl⟩ := mkUSub_surj u
    have hx : mkUSub x = (mkUSub 1) ^ x.val := by
      rw [mkUSub_pow_nat, mul_one, ZMod.natCast_zmod_val]
    rw [hx, map_pow, map_pow, h1]
  let PrimU := Finset.univ.filter fun ψ : subU p k →* ℂˣ =>
    ψ (mkUSub ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) ≠ 1
  have hsub : PrimU.image f ⊆ Q.roots.toFinset := by
    intro z hz
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hz
    have hprim : ψ (mkUSub ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) ≠ 1 := (Finset.mem_filter.mp hψ).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot]
    have hpk1 : (f ψ) ^ (p ^ k) = 1 := by
      have hpow : (mkUSub (1 : ZMod (p ^ k))) ^ (p ^ k) = 1 := by
        rw [mkUSub_pow_nat, mul_one, ZMod.natCast_self, mkUSub_zero]
      have := congrArg (fun u : ℂˣ => (u : ℂ)) (show ψ ((mkUSub 1) ^ (p ^ k)) = 1 by rw [hpow, map_one])
      simpa [f, map_pow] using this
    have hpk_sub : (f ψ) ^ (p ^ (k - 1)) ≠ 1 := by
      intro h1
      apply hprim
      have hpow : mkUSub ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = (mkUSub 1) ^ (p ^ (k - 1)) := by
        rw [mkUSub_pow_nat, mul_one]
      rw [hpow, map_pow]
      exact Units.ext (by simpa [f] using h1)
    have hgeom : Q.eval (f ψ) * ((f ψ) ^ (p ^ (k - 1)) - 1) = 0 := by
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
      rw [geom_sum_mul, ← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega, hpk1, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hpk_sub)
  calc PrimU.card = (PrimU.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ (p - 1) * p ^ (k - 1) := hQ_deg

/-! ### Base case k = 1 upper bound for odd prime p -/

lemma maxDeg_gl2_prime_odd_le {p : ℕ} (hp : p.Prime) :
    maxDeg (GL2 p) ≤ p + 1 := by
  have : NeZero (p ^ 1) := ⟨Nat.ne_of_gt (pow_pos hp.pos 1)⟩
  let e1 : GL2 (p ^ 1) ≃* GL2 p := gl2RingEquiv (ZMod.ringEquivCongr (pow_one p))
  rw [← maxDeg_congr e1]
  apply csSup_le (degSet_nonempty _)
  rintro d ⟨V, _, _, _, ρ, hirr, rfl⟩
  classical
  have : Finite (subU p 1 →* ℂˣ) := finite_hom_units_complex (subU p 1)
  have : Fintype (subU p 1 →* ℂˣ) := Fintype.ofFinite _
  by_cases htriv : weightSpace ρ (subU p 1) 1 ≠ ⊥
  · -- Diagonal torus subT normalizes subU p 1 and B = subH p 1 = subT * subU
    let subT : Subgroup (GL2 (p ^ 1)) :=
      { carrier := {g | (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 1 = 0 ∧
                        (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 0 = 0}
        one_mem' := by simp
        mul_mem' := by
          rintro g₁ g₂ ⟨h101, h110⟩ ⟨h201, h210⟩
          refine ⟨?_, ?_⟩
          · change ((g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
                (g₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 0 1 = 0
            simp [Matrix.mul_apply, Fin.sum_univ_two, h101, h201]
          · change ((g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
                (g₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 1 0 = 0
            simp [Matrix.mul_apply, Fin.sum_univ_two, h110, h210]
        inv_mem' := by
          rintro g ⟨h01, h10⟩
          refine ⟨?_, ?_⟩ <;>
            change ((g⁻¹ : GL2 (p ^ 1)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) _ _ = 0 <;>
            rw [gl2_inv_val g] <;> simp [h01, h10] }
    have hT_abel : ∀ t₁ t₂ : subT, t₁ * t₂ = t₂ * t₁ := by
      rintro ⟨t₁, h101, h110⟩ ⟨t₂, h201, h210⟩
      apply Subtype.ext; apply gl2_ext <;>
        (change ((t₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
            (t₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) _ _ =
          ((t₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
            (t₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) _ _
         simp [Matrix.mul_apply, Fin.sum_univ_two, h101, h110, h201, h210]; try ring)
    have hT_norm_U : ∀ (t : subT) (u : subU p 1), (t : GL2 (p ^ 1))⁻¹ * u * t ∈ subU p 1 := by
      rintro ⟨t, ht01, ht10⟩ ⟨u, hu00, hu10, hu11⟩
      have hdet : (((Matrix.GeneralLinearGroup.det t)⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) *
          ((t : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 0 *
           (t : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 1) = 1 := by
        have hd : (Matrix.GeneralLinearGroup.det t : ZMod (p ^ 1)) =
            (t : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 0 *
            (t : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 1 := by
          change (t : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))).det = _
          rw [Matrix.det_fin_two, ht01, ht10]; ring
        rw [← hd]; exact Units.inv_mul (Matrix.GeneralLinearGroup.det t)
      refine ⟨?_, ?_, ?_⟩
      · change (((t⁻¹ : GL2 (p ^ 1)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
            (u : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
            (t : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 0 0 = 1
        rw [gl2_inv_val t]
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue,
          ht01, ht10, hu00, hu10, hu11]
        linear_combination hdet
      · change (((t⁻¹ : GL2 (p ^ 1)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
            (u : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
            (t : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 1 0 = 0
        rw [gl2_inv_val t]
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue,
          ht01, ht10, hu00, hu10, hu11]
        ring
      · change (((t⁻¹ : GL2 (p ^ 1)) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
            (u : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
            (t : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 1 1 = 1
        rw [gl2_inv_val t]
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue,
          ht01, ht10, hu00, hu10, hu11]
        linear_combination hdet
    let W₀ := weightSpace ρ (subU p 1) 1
    have hW₀_inv : ∀ t : subT, ∀ v ∈ W₀, ρ t v ∈ W₀ := by
      intro t v hv u
      have hconj := hv ⟨(t : GL2 (p ^ 1))⁻¹ * u * t, hT_norm_U t u⟩
      simp only [MonoidHom.one_apply, Units.val_one, one_smul] at hconj ⊢
      have heq : (u : GL2 (p ^ 1)) * t = t * ((t : GL2 (p ^ 1))⁻¹ * u * t) := by group
      calc ρ u (ρ t v) = ρ ((u : GL2 (p ^ 1)) * t) v := by rw [map_mul, Module.End.mul_apply]
        _ = ρ (t * ((t : GL2 (p ^ 1))⁻¹ * u * t)) v := by rw [heq]
        _ = ρ t (ρ ((t : GL2 (p ^ 1))⁻¹ * u * t) v) := by rw [map_mul, Module.End.mul_apply]
        _ = ρ t v := by rw [hconj]
    obtain ⟨w₀, hw₀W₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htriv
    have : Nontrivial W₀ := ⟨⟨⟨w₀, hw₀W₀⟩, 0, fun h => hw₀ne (congrArg Subtype.val h)⟩⟩
    let S₀ : Subrepresentation (ρ.comp subT.subtype) := ⟨W₀, hW₀_inv⟩
    have : IsMulCommutative subT := ⟨⟨hT_abel⟩⟩
    obtain ⟨L, hLirr⟩ := exists_min_subrep S₀.toRepresentation
    have : Representation.IsIrreducible L.toRepresentation := (isIrrep_iff_isIrreducible _).mp hLirr
    have : Nontrivial L.toSubmodule := hLirr.1
    have hL1 : Module.finrank ℂ L.toSubmodule = 1 :=
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative L.toRepresentation
    obtain ⟨v₀, hv₀ne⟩ := exists_ne (0 : L.toSubmodule)
    have hv₀_val_ne : v₀.val.val ≠ 0 := fun h => hv₀ne (Subtype.ext (Subtype.ext h))
    have hT_eig : ∀ t : subT, ∃ c : ℂ, ρ t v₀.val.val = c • v₀.val.val := by
      intro t
      have hspan : Submodule.span ℂ ({v₀} : Set L.toSubmodule) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [hL1, finrank_span_singleton hv₀ne]
      have hmem : L.toRepresentation t v₀ ∈ Submodule.span ℂ ({v₀} : Set L.toSubmodule) := by
        rw [hspan]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨c, (congrArg (fun u : L.toSubmodule => u.val.val) hc).symm⟩
    have hB_eig : ∀ b : subH p 1, ∃ c : ℂ, ρ b v₀.val.val = c • v₀.val.val := by
      intro b
      have hb10 : (b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 0 = 0 := by
        obtain ⟨q, hq⟩ := b.property.2
        have hp0 : ((p ^ (1 - 1 / 2) : ℕ) : ZMod (p ^ 1)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (by simp)
        rw [hq, hp0, zero_mul]
      have ha_u : IsUnit ((b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 0) :=
        isUnit_of_mul_isUnit_left (by rw [← subH_det_eq b]; exact (Matrix.GeneralLinearGroup.det b.val).isUnit)
      have hd_u : IsUnit ((b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 1) :=
        isUnit_of_mul_isUnit_right (by rw [← subH_det_eq b]; exact (Matrix.GeneralLinearGroup.det b.val).isUnit)
      let Tmat : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)) :=
        !![(b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 0, 0;
           0, (b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 1]
      have hTdet : IsUnit Tmat.det := by
        rw [Matrix.det_fin_two_of]; simp [ha_u.mul hd_u]
      let t : subT := ⟨mkGL2 Tmat hTdet, ⟨by simp [mkGL2_val, Tmat], by simp [mkGL2_val, Tmat]⟩⟩
      let u : subU p 1 := mkUSub (((ha_u.unit⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) *
        (b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 1)
      have hbu : (b : GL2 (p ^ 1)) = (t : GL2 (p ^ 1)) * u := by
        apply gl2_ext
        · change (b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 0 =
            ((t.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (u.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 0 0
          simp [t, u, mkUSub, mkGL2_val, mkU_val, Tmat, Matrix.mul_apply, Fin.sum_univ_two]
        · change (b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 0 1 =
            ((t.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (u.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 0 1
          simp only [t, u, mkUSub, mkGL2_val, mkU_val, Tmat, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          rw [zero_mul, add_zero, ← mul_assoc, ha_u.mul_val_inv, one_mul]
        · change (b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 0 =
            ((t.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (u.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 1 0
          simp [t, u, mkUSub, mkGL2_val, mkU_val, Tmat, Matrix.mul_apply, Fin.sum_univ_two, hb10]
        · change (b.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 1 =
            ((t.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) *
              (u.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1)))) 1 1
          simp [t, u, mkUSub, mkGL2_val, mkU_val, Tmat, Matrix.mul_apply, Fin.sum_univ_two]
      obtain ⟨c, hc⟩ := hT_eig t
      refine ⟨c, ?_⟩
      have hu_fix : ρ u v₀.val.val = v₀.val.val := by
        simpa using v₀.val.property u
      rw [hbu, map_mul, Module.End.mul_apply, hu_fix, hc]
    let W : Submodule ℂ V :=
      Submodule.span ℂ (Set.range fun q : GL2 (p ^ 1) ⧸ subH p 1 => ρ (Quotient.out q) v₀.val.val)
    have hW_inv : ∀ g : GL2 (p ^ 1), ∀ w ∈ W, ρ g w ∈ W := by
      intro g w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨q, rfl⟩
        let q' : GL2 (p ^ 1) ⧸ subH p 1 := QuotientGroup.mk (g * Quotient.out q)
        have hmemB : (Quotient.out q')⁻¹ * (g * Quotient.out q) ∈ subH p 1 :=
          (QuotientGroup.eq).mp (Quotient.out_eq q')
        let b : subH p 1 := ⟨(Quotient.out q')⁻¹ * (g * Quotient.out q), hmemB⟩
        have hfac : g * Quotient.out q = Quotient.out q' * b := by simp [b]
        obtain ⟨c, hc⟩ := hB_eig b
        rw [← Module.End.mul_apply, ← map_mul, hfac, map_mul, Module.End.mul_apply, hc, map_smul]
        exact W.smul_mem c (Submodule.subset_span ⟨q', rfl⟩)
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
      · intro c x _ hx; rw [map_smul]; exact W.smul_mem c hx
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      let q₁ : GL2 (p ^ 1) ⧸ subH p 1 := QuotientGroup.mk 1
      have hmemB : (Quotient.out q₁)⁻¹ * 1 ∈ subH p 1 := (QuotientGroup.eq).mp (Quotient.out_eq q₁)
      have hq1_mem : Quotient.out q₁ ∈ subH p 1 := by
        simpa using (subH p 1).inv_mem hmemB
      obtain ⟨c, hc⟩ := hB_eig ⟨Quotient.out q₁, hq1_mem⟩
      have hv_in : c • v₀.val.val ∈ W := by
        rw [← hc]; exact Submodule.subset_span ⟨q₁, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv_in
      have hc_ne : c ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at hc
        have := congrArg (ρ (Quotient.out q₁)⁻¹) hc
        simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
          map_one, Module.End.one_apply, map_zero] at this
        exact hv₀_val_ne this
      exact hv₀_val_ne ((smul_eq_zero.mp hv_in).resolve_left hc_ne)
    have hW_top : W = ⊤ := (hirr.2 W hW_inv).resolve_left hW_ne
    have hfin : Module.finrank ℂ W ≤ Fintype.card (GL2 (p ^ 1) ⧸ subH p 1) := by
      have hcard : (Finset.univ.image fun q : GL2 (p ^ 1) ⧸ subH p 1 =>
          ρ (Quotient.out q) v₀.val.val).card ≤ Fintype.card (GL2 (p ^ 1) ⧸ subH p 1) :=
        Finset.card_image_le.trans (by simp)
      have hspan : W = Submodule.span ℂ ((Finset.univ.image fun q : GL2 (p ^ 1) ⧸ subH p 1 =>
          ρ (Quotient.out q) v₀.val.val : Finset V) : Set V) := by simp [W]
      rw [hspan]
      exact (finrank_span_le_card _).trans (by simpa using hcard)
    rw [hW_top, finrank_top, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
      index_subH hp (le_refl 1)] at hfin
    simpa using hfin
  · push Not at htriv
    rw [finrank_eq_sum_weightSpace ρ (subU p 1) (subU_abel p 1)]
    let PrimU := Finset.univ.filter fun ψ : subU p 1 →* ℂˣ =>
      ψ (mkUSub ((p ^ (1 - 1) : ℕ) : ZMod (p ^ 1))) ≠ 1
    have hsum_eq : (∑ ψ : subU p 1 →* ℂˣ, Module.finrank ℂ (weightSpace ρ (subU p 1) ψ)) =
        ∑ ψ ∈ PrimU, Module.finrank ℂ (weightSpace ρ (subU p 1) ψ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ψ _ hnot => ?_
      have hψ1 : ψ = 1 := by
        have h1 : ψ (mkUSub 1) = 1 := by
          have := (Finset.mem_filter.not.mp hnot)
          push Not at this
          simpa using this (Finset.mem_univ ψ)
        ext u
        obtain ⟨x, rfl⟩ := mkUSub_surj u
        have hx : mkUSub x = (mkUSub 1) ^ x.val := by
          rw [mkUSub_pow_nat, mul_one, ZMod.natCast_zmod_val]
        rw [hx, map_pow, h1, one_pow]; simp
      rw [hψ1, htriv, finrank_bot]
    rw [hsum_eq]
    calc ∑ ψ ∈ PrimU, Module.finrank ℂ (weightSpace ρ (subU p 1) ψ)
        ≤ ∑ _ψ ∈ PrimU, 1 := Finset.sum_le_sum fun ψ hψ =>
            finrank_weightSpace_subU_le_one hp (le_refl 1) hirr ψ (Finset.mem_filter.mp hψ).2
      _ = PrimU.card := by simp
      _ ≤ (p - 1) * p ^ (1 - 1) := card_prim_subU_chars hp (le_refl 1)
      _ ≤ p + 1 := by simp; omega

/-! ### Conjugation orbit and eigenline double-counting over ZMod p -/

def conjGL2 {R : Type} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (X : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  (g : Matrix (Fin 2) (Fin 2) R) * X *
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)

lemma conjGL2_one {R : Type} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    conjGL2 (1 : Matrix.GeneralLinearGroup (Fin 2) R) X = X := by
  simp [conjGL2]

lemma conjGL2_mul {R : Type} [CommRing R] (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) R)
    (X : Matrix (Fin 2) (Fin 2) R) :
    conjGL2 (g₁ * g₂) X = conjGL2 g₁ (conjGL2 g₂ X) := by
  simp only [conjGL2, mul_inv_rev]
  change ((g₁ : Matrix (Fin 2) (Fin 2) R) * (g₂ : Matrix (Fin 2) (Fin 2) R)) * X *
      (((g₂⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
       ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) = _
  simp only [Matrix.mul_assoc]

lemma card_gl2_prime_col0_eq {p : ℕ} [Fact p.Prime]
    (v : Fin 2 → ZMod p) (hv : v ≠ 0) :
    (Finset.univ.filter fun g : GL2 p =>
      (fun i => ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0) = v).card =
      p ^ 2 - p := by
  classical
  have hinv_card : (Finset.univ.filter fun g : GL2 p =>
      (fun i => ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0) = v).card =
      (Finset.univ.filter fun h : GL2 p =>
      (fun i => (h : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0) = v).card := by
    refine Finset.card_bij (fun g _ => g⁻¹)
      (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ _ _ h => inv_injective h)
      (fun h hh => ⟨h⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [inv_inv] using (Finset.mem_filter.mp hh).2⟩, inv_inv h⟩)
  rw [hinv_card]
  have hcol1_card : (Finset.univ.filter fun h : GL2 p =>
      (fun i => (h : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0) = v).card =
      (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 ≠ 0).card := by
    refine Finset.card_bij (fun h _ => fun i => (h : Matrix (Fin 2) (Fin 2) (ZMod p)) i 1)
      (fun h hh => by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hv_eq := (Finset.mem_filter.mp hh).2
        have hu : IsUnit (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
        have hne := isUnit_iff_ne_zero.mp hu
        rw [Matrix.det_fin_two] at hne
        have hv0 : v 0 = (h : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 := (congrFun hv_eq 0).symm
        have hv1 : v 1 = (h : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 := (congrFun hv_eq 1).symm
        rw [hv0, hv1]
        exact fun h0 => hne (by simpa [mul_comm] using h0))
      (fun h₁ hh₁ h₂ hh₂ heq => by
        have hv₁ := (Finset.mem_filter.mp hh₁).2
        have hv₂ := (Finset.mem_filter.mp hh₂).2
        exact gl2_ext ((congrFun hv₁ 0).trans (congrFun hv₂ 0).symm) (congrFun heq 0)
          ((congrFun hv₁ 1).trans (congrFun hv₂ 1).symm) (congrFun heq 1))
      (fun w hw => by
        have hne : v 0 * w 1 - v 1 * w 0 ≠ 0 := (Finset.mem_filter.mp hw).2
        let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![v 0, w 0; v 1, w 1]
        have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_fin_two_of]; exact fun h0 => hne (by simpa [mul_comm] using h0))
        refine ⟨mkGL2 M hdet, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext i; fin_cases i <;> simp [M, mkGL2_val]
        · ext i; fin_cases i <;> simp [M, mkGL2_val])
  rw [hcol1_card]
  have hcompl : (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 ≠ 0).card +
      (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 = 0).card =
      (Finset.univ : Finset (Fin 2 → ZMod p)).card := by
    simpa [not_not] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 2 → ZMod p)))
      (p := fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 ≠ 0)
  have hzero_card : (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 = 0).card = p := by
    have himg : (Finset.univ.filter fun w : Fin 2 → ZMod p => v 0 * w 1 - v 1 * w 0 = 0) =
        Finset.univ.image (fun c : ZMod p => c • v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hdet0
        by_cases hv0 : v 0 ≠ 0
        · refine ⟨w 0 * (v 0)⁻¹, ?_⟩
          ext i; fin_cases i
          · simp [hv0]
          · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
            have h1 : v 0 * w 1 = v 1 * w 0 := sub_eq_zero.mp hdet0
            calc w 0 * (v 0)⁻¹ * v 1 = (v 0)⁻¹ * (v 1 * w 0) := by ring
              _ = (v 0)⁻¹ * (v 0 * w 1) := by rw [← h1]
              _ = w 1 := by rw [← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
        · push Not at hv0
          have hv1 : v 1 ≠ 0 := fun hv1 => hv (by ext i; fin_cases i <;> assumption)
          refine ⟨w 1 * (v 1)⁻¹, ?_⟩
          ext i; fin_cases i
          · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, hv0, mul_zero]
            rw [hv0, zero_mul, zero_sub, neg_eq_zero] at hdet0
            exact (mul_eq_zero.mp hdet0).resolve_left hv1 |>.symm
          · simp [hv1]
      · rintro ⟨c, rfl⟩
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [himg, Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ heq
      by_cases hv0 : v 0 ≠ 0
      · exact mul_right_cancel₀ hv0 (congrFun heq 0)
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := fun hv1 => hv (by ext i; fin_cases i <;> assumption)
        exact mul_right_cancel₀ hv1 (congrFun heq 1)
  have htot : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p ^ 2 := by simp
  omega

lemma eigenline_double_count {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (X₀ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hns : ∀ c : ZMod p, X₀ ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    let Orb := Finset.univ.image (fun g : GL2 p => conjGL2 g X₀)
    let Orb_nz := Orb.filter (fun X => X 1 0 ≠ 0)
    (p - 1) * Orb.card ≤ (p + 1) * Orb_nz.card := by
  classical
  intro Orb Orb_nz
  let S : Finset (GL2 p) := Finset.univ.filter (fun g : GL2 p => (conjGL2 g X₀) 1 0 = 0)
  let Stab : Finset (GL2 p) := Finset.univ.filter (fun g : GL2 p => conjGL2 g X₀ = X₀)
  have hfiber_card : ∀ X ∈ Orb,
      (Finset.univ.filter (fun g : GL2 p => conjGL2 g X₀ = X)).card = Stab.card := by
    intro X hX
    obtain ⟨g₀, _, rfl⟩ := Finset.mem_image.mp hX
    refine Finset.card_bij (fun g _ => g₀⁻¹ * g)
      (fun g hg => by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [conjGL2_mul, (Finset.mem_filter.mp hg).2, ← conjGL2_mul, inv_mul_cancel, conjGL2_one])
      (fun g₁ _ g₂ _ heq => mul_left_cancel heq)
      (fun h hh => ⟨g₀ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [conjGL2_mul, (Finset.mem_filter.mp hh).2]⟩, by group⟩)
  have hGL_eq : Fintype.card (GL2 p) = Orb.card * Stab.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (GL2 p))) (t := Orb) (f := fun g : GL2 p => conjGL2 g X₀)
      (fun g _ => Finset.mem_image_of_mem _ (Finset.mem_univ g))
    rw [Finset.card_univ] at h1
    rw [h1, Finset.sum_congr rfl fun X hX => hfiber_card X hX, Finset.sum_const, smul_eq_mul]
  let Orb_z := Orb.filter (fun X => X 1 0 = 0)
  have hS_eq : S.card = Orb_z.card * Stab.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := S) (t := Orb_z) (f := fun g : GL2 p => conjGL2 g X₀)
      (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ g),
        (Finset.mem_filter.mp hg).2⟩)
    rw [h1]
    have hcongr : ∀ X ∈ Orb_z, (S.filter fun g => conjGL2 g X₀ = X).card = Stab.card := by
      intro X hX
      have hX_orb : X ∈ Orb := (Finset.mem_filter.mp hX).1
      have hX10 : X 1 0 = 0 := (Finset.mem_filter.mp hX).2
      have heq_f : S.filter (fun g => conjGL2 g X₀ = X) =
          Finset.univ.filter (fun g => conjGL2 g X₀ = X) := by
        ext g
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h, hX10], h⟩⟩
      rw [heq_f, hfiber_card X hX_orb]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hOrb_split : Orb_z.card + Orb_nz.card = Orb.card := by
    simpa [Orb_z, Orb_nz, not_not] using Finset.card_filter_add_card_filter_not
      (s := Orb) (p := fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X 1 0 = 0)
  -- Relate S to nonzero eigenvectors EV of X₀
  let EV : Finset (Fin 2 → ZMod p) := Finset.univ.filter fun v : Fin 2 → ZMod p =>
    v ≠ 0 ∧ v 0 * (X₀.mulVec v) 1 - v 1 * (X₀.mulVec v) 0 = 0
  have hS_maps : ∀ g ∈ S,
      (fun i => ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0) ∈ EV := by
    intro g hg
    have hg10 : (conjGL2 g X₀) 1 0 = 0 := (Finset.mem_filter.mp hg).2
    let v : Fin 2 → ZMod p := fun i => ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0
    have hgg : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 :=
      congrArg (fun u : GL2 p => (u : Matrix (Fin 2) (Fin 2) (ZMod p))) (mul_inv_cancel g)
    have hgv : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = ![1, 0] := by
      ext i
      have h1 := congrFun (congrFun hgg i) 0
      fin_cases i
      · simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
          Matrix.one_apply] using h1
      · simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one,
          Matrix.one_apply] using h1
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      rw [hv0, Matrix.mulVec_zero] at hgv
      have := congrFun hgv 0
      simp at this
    have hcol : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec (X₀.mulVec v) =
        ((conjGL2 g X₀) 0 0) • (![1, 0] : Fin 2 → ZMod p) := by
      ext i
      have h1 : ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec (X₀.mulVec v)) i = (conjGL2 g X₀) i 0 := by
        rw [Matrix.mulVec_mulVec]
        simp [v, conjGL2, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1]
      fin_cases i
      · simp
      · simp [hg10]
    have heig : X₀.mulVec v = ((conjGL2 g X₀) 0 0) • v := by
      have hgg' : ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          (g : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 :=
        congrArg (fun u : GL2 p => (u : Matrix (Fin 2) (Fin 2) (ZMod p))) (inv_mul_cancel g)
      have h1 := congrArg (fun w => ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec w) hcol
      rw [Matrix.mulVec_mulVec, hgg', Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      have h2 : ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec ![1, 0] = v := by
        ext i; simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rwa [h2] at h1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hv_ne0, ?_⟩
    rw [heig]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hS_le_EV : S.card ≤ EV.card * (p ^ 2 - p) := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := S) (t := EV)
      (f := fun g : GL2 p => (fun i => ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0))
      hS_maps
    rw [h1]
    calc ∑ v ∈ EV, (S.filter fun g => (fun i => ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0) = v).card
        ≤ ∑ v ∈ EV, (Finset.univ.filter fun g : GL2 p =>
            (fun i => ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0) = v).card :=
          Finset.sum_le_sum fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = ∑ v ∈ EV, (p ^ 2 - p) :=
          Finset.sum_congr rfl fun v hv => card_gl2_prime_col0_eq v (Finset.mem_filter.mp hv).2.1
      _ = EV.card * (p ^ 2 - p) := by simp
  -- Bound EV.card ≤ 2 * (p - 1) using the quadratic equation c*v0^2 + (d-a)*v0*v1 - b*v1^2 = 0
  have hEV_le : EV.card ≤ 2 * (p - 1) := by
    set a := X₀ 0 0
    set b := X₀ 0 1
    set c := X₀ 1 0
    set d := X₀ 1 1
    have hquad : ∀ v ∈ EV, c * (v 0) ^ 2 + (d - a) * v 0 * v 1 - b * (v 1) ^ 2 = 0 := by
      intro v hv
      have h0 := (Finset.mem_filter.mp hv).2.2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      linear_combination h0
    let EV0 := EV.filter (fun v => v 1 = 0)
    let EV1 := EV.filter (fun v => v 1 ≠ 0)
    have hEV_split : EV.card = EV0.card + EV1.card :=
      (Finset.card_filter_add_card_filter_not (s := EV) (p := fun v => v 1 = 0)).symm
    rw [hEV_split]
    let NZ : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => ¬ x = 0)
    have hNZ_card : NZ.card = p - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p))) (p := fun x => x = 0)
      change (Finset.univ.filter fun x : ZMod p => x = 0).card + NZ.card =
        (Finset.univ : Finset (ZMod p)).card at h1
      have h2 : (Finset.univ.filter fun x : ZMod p => x = 0).card = 1 := by
        rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton]
      have h3 : (Finset.univ : Finset (ZMod p)).card = p := by simp
      omega
    have hEV0_le : EV0.card ≤ p - 1 := by
      rw [← hNZ_card]
      refine Finset.card_le_card_of_injOn (fun v => v 0) ?_ ?_
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, fun hv0 => ?_⟩
        exact (Finset.mem_filter.mp hv.1).2.1 (by ext i; fin_cases i <;> [exact hv0; exact hv.2])
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
        dsimp only at heq
        ext i; fin_cases i <;> [exact heq; exact h1.trans h2.symm]
    by_cases hc0 : c ≠ 0
    · have hEV0_zero : EV0.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hvEV := (Finset.mem_filter.mp hv).1
        have hv1 := (Finset.mem_filter.mp hv).2
        have hv0 : v 0 ≠ 0 := fun h0 =>
          (Finset.mem_filter.mp hvEV).2.1 (by ext i; fin_cases i <;> assumption)
        have hq := hquad v hvEV
        rw [hv1] at hq
        have hq' : c * (v 0) ^ 2 = 0 := by linear_combination hq
        exact (pow_ne_zero 2 hv0) ((mul_eq_zero.mp hq').resolve_left hc0)
      let R : Finset (ZMod p) := Finset.univ.filter fun t : ZMod p => c * t ^ 2 + (d - a) * t - b = 0
      have hR_le : R.card ≤ 2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        have hcard1 : 1 < (R.erase t₁).card := by rw [Finset.card_erase_of_mem ht₁]; omega
        obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp (by omega : 0 < (R.erase t₁).card)
        have hcard2 : 0 < ((R.erase t₁).erase t₂).card := by rw [Finset.card_erase_of_mem ht₂]; omega
        obtain ⟨t₃, ht₃⟩ := Finset.card_pos.mp hcard2
        have hne12 : t₂ ≠ t₁ := Finset.ne_of_mem_erase ht₂
        have hne13 : t₃ ≠ t₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht₃)
        have hne23 : t₃ ≠ t₂ := Finset.ne_of_mem_erase ht₃
        have hr1 : c * t₁ ^ 2 + (d - a) * t₁ - b = 0 := (Finset.mem_filter.mp ht₁).2
        have hr2 : c * t₂ ^ 2 + (d - a) * t₂ - b = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht₂)).2
        have hr3 : c * t₃ ^ 2 + (d - a) * t₃ - b = 0 :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht₃))).2
        have h12 : (t₂ - t₁) * (c * (t₂ + t₁) + (d - a)) = 0 := by linear_combination hr2 - hr1
        have h13 : (t₃ - t₁) * (c * (t₃ + t₁) + (d - a)) = 0 := by linear_combination hr3 - hr1
        have hs12 : c * (t₂ + t₁) + (d - a) = 0 := (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hne12)
        have hs13 : c * (t₃ + t₁) + (d - a) = 0 := (mul_eq_zero.mp h13).resolve_left (sub_ne_zero.mpr hne13)
        have h23 : c * (t₃ - t₂) = 0 := by linear_combination hs13 - hs12
        exact (sub_ne_zero.mpr hne23) ((mul_eq_zero.mp h23).resolve_left hc0)
      have hEV1_le : EV1.card ≤ (R ×ˢ NZ).card := by
        refine Finset.card_le_card_of_injOn (fun v => (v 0 * (v 1)⁻¹, v 1)) ?_ ?_
        · intro v hv
          have hvEV := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
          have hv1 : v 1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
          rw [Finset.mem_coe, Finset.mem_product]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩
          have hq := hquad v hvEV
          have hinv : (v 1)⁻¹ * v 1 = 1 := inv_mul_cancel₀ hv1
          have hmul : (c * (v 0 * (v 1)⁻¹) ^ 2 + (d - a) * (v 0 * (v 1)⁻¹) - b) * (v 1) ^ 2 = 0 := by
            calc _ = c * (v 0) ^ 2 * ((v 1)⁻¹ * v 1) ^ 2 + (d - a) * v 0 * v 1 * ((v 1)⁻¹ * v 1) - b * (v 1) ^ 2 := by ring
              _ = c * (v 0) ^ 2 + (d - a) * v 0 * v 1 - b * (v 1) ^ 2 := by rw [hinv]; ring
              _ = 0 := hq
          exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hv1)
        · intro v₁ hv₁ v₂ hv₂ heq
          dsimp only at heq
          have h1 : v₁ 0 * (v₁ 1)⁻¹ = v₂ 0 * (v₂ 1)⁻¹ := congrArg Prod.fst heq
          have h2 : v₁ 1 = v₂ 1 := congrArg Prod.snd heq
          have hnz1 : v₁ 1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
          rw [← h2] at h1
          have h0 : v₁ 0 = v₂ 0 := by
            have := congrArg (· * v₁ 1) h1
            simpa [mul_assoc, inv_mul_cancel₀ hnz1] using this
          ext i; fin_cases i <;> assumption
      rw [Finset.card_product, hNZ_card] at hEV1_le
      rw [hEV0_zero, zero_add]
      calc EV1.card ≤ R.card * (p - 1) := hEV1_le
        _ ≤ 2 * (p - 1) := Nat.mul_le_mul_right (p - 1) hR_le
    · push Not at hc0
      by_cases hda : d - a ≠ 0
      · have hEV1_le : EV1.card ≤ NZ.card := by
          refine Finset.card_le_card_of_injOn (fun v => v 1) ?_ ?_
          · intro v hv
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2⟩)
          · intro v₁ hv₁ v₂ hv₂ heq1
            dsimp only at heq1
            have hq1 := hquad v₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).1
            have hq2 := hquad v₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).1
            have hnz1 : v₁ 1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
            rw [hc0, zero_mul, zero_add] at hq1 hq2
            have heq0 : v₁ 0 = v₂ 0 := by
              have hdiff : (d - a) * v₁ 1 * (v₁ 0 - v₂ 0) = 0 := by
                rw [← heq1] at hq2
                linear_combination hq1 - hq2
              exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hda hnz1))
            ext i; fin_cases i <;> assumption
        rw [hNZ_card] at hEV1_le
        omega
      · push Not at hda
        have hb0 : b ≠ 0 := by
          intro hb
          apply hns a
          ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, hc0, hb]
          exact (sub_eq_zero.mp hda)
        have hEV1_zero : EV1.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have hq := hquad v (Finset.mem_filter.mp hv).1
          have hv1 : v 1 ≠ 0 := (Finset.mem_filter.mp hv).2
          rw [hc0, hda] at hq
          have hq' : b * (v 1) ^ 2 = 0 := by linear_combination -hq
          exact (pow_ne_zero 2 hv1) ((mul_eq_zero.mp hq').resolve_left hb0)
        omega
  -- Combine S.card ≤ 2 * (p - 1) * (p^2 - p) with S.card * Orb.card = Orb_z.card * |GL2 p|
  have hS_bound : (p + 1) * S.card ≤ 2 * Fintype.card (GL2 p) := by
    have hcard_gl : Fintype.card (GL2 p) = (p ^ 2 - 1) * (p ^ 2 - p) := by
      have := card_gl2_prime hp; rwa [Nat.card_eq_fintype_card] at this
    rw [hcard_gl]
    have h1p : 1 ≤ p := hp.one_le
    have h1p2 : 1 ≤ p ^ 2 := one_le_pow₀ h1p
    have hdiff : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [h1p, h1p2]; ring
    rw [hdiff]
    calc (p + 1) * S.card ≤ (p + 1) * (EV.card * (p ^ 2 - p)) := Nat.mul_le_mul_left _ hS_le_EV
      _ ≤ (p + 1) * (2 * (p - 1) * (p ^ 2 - p)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hEV_le)
      _ = 2 * ((p - 1) * (p + 1) * (p ^ 2 - p)) := by ring
  have hprod : (p + 1) * (Orb_z.card * Fintype.card (GL2 p)) ≤ 2 * Orb.card * Fintype.card (GL2 p) := by
    have hrel : S.card * Orb.card = Orb_z.card * Fintype.card (GL2 p) := by
      rw [hS_eq, hGL_eq]; ring
    calc (p + 1) * (Orb_z.card * Fintype.card (GL2 p))
        = (p + 1) * (S.card * Orb.card) := by rw [hrel]
      _ = ((p + 1) * S.card) * Orb.card := by ring
      _ ≤ (2 * Fintype.card (GL2 p)) * Orb.card := Nat.mul_le_mul_right _ hS_bound
      _ = 2 * Orb.card * Fintype.card (GL2 p) := by ring
  have hcard_pos : 0 < Fintype.card (GL2 p) := Fintype.card_pos
  have hcancel : (p + 1) * Orb_z.card ≤ 2 * Orb.card :=
    Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using hprod) hcard_pos
  have hp1 : 1 ≤ p := hp.one_le
  zify [hp1] at hcancel hOrb_split ⊢
  nlinarith

/-! ### Inductive upper bound for GL2(ZMod (p^k)) via kernel K and Fourier characters -/

def kerRed (p k : ℕ) : Subgroup (GL2 (p ^ (k + 1))) :=
  (redMod p (Nat.le_succ k)).ker

def castP (p k : ℕ) : ZMod (p ^ (k + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)

def redP (p k : ℕ) : GL2 (p ^ (k + 1)) →* GL2 p :=
  Matrix.GeneralLinearGroup.map (castP p k)

lemma redP_surjective {p k : ℕ} (hp : p.Prime) :
    Function.Surjective (redP p k) := by
  have : NeZero (p ^ (k + 1)) := ⟨Nat.ne_of_gt (pow_pos hp.pos (k + 1))⟩
  have : NeZero (p ^ 1) := ⟨Nat.ne_of_gt (pow_pos hp.pos 1)⟩
  let e1 : GL2 (p ^ 1) ≃* GL2 p := gl2RingEquiv (ZMod.ringEquivCongr (pow_one p))
  have hcomp : redP p k = e1.toMonoidHom.comp (redMod p (by omega : 1 ≤ k + 1)) := by
    apply MonoidHom.ext; intro g
    apply Units.ext; apply Matrix.ext; intro i j
    change castP p k ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j) =
      (ZMod.ringEquivCongr (pow_one p)).toRingHom
        (ZMod.castHom (pow_dvd_pow p (by omega : 1 ≤ k + 1)) (ZMod (p ^ 1))
          ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j))
    set x := (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  rw [hcomp]
  exact e1.surjective.comp (redMod_surjective hp (le_refl 1) (by omega))

lemma zmod_pk_mul_eq {p k : ℕ} (hp : p.Prime) (x : ZMod (p ^ (k + 1))) (y : ZMod p)
    (hxy : castP p k x = y) :
    ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * x =
      ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * (y.val : ZMod (p ^ (k + 1))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 1)) := ⟨Nat.ne_of_gt (pow_pos hp.pos (k + 1))⟩
  set z : ZMod (p ^ (k + 1)) := x - (y.val : ZMod (p ^ (k + 1)))
  have hz0 : castP p k z = 0 := by
    dsimp [z]; rw [map_sub, hxy, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hp_dvd_z : p ∣ z.val := by
    have h1 : (z.val : ZMod p) = 0 := by
      have := congrArg (castP p k) (ZMod.natCast_zmod_val z).symm
      rw [hz0, map_natCast] at this
      exact this.symm
    exact (ZMod.natCast_eq_zero_iff z.val p).mp h1
  have hpkz : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * z = 0 := by
    rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (dvd_of_eq (pow_succ p k)) (mul_dvd_mul_left (p ^ k) hp_dvd_z)
  linear_combination hpkz

def liftMatK (p k : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))) :=
  Matrix.of fun i j => ((A i j).val : ZMod (p ^ (k + 1)))

def toMatK (p k : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))) :=
  1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • liftMatK p k A

lemma toMatK_mul {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (A B : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    toMatK p k A * toMatK p k B = toMatK p k (A + B) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpk_sq : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
    zmod_pow_mul_pow_eq_zero (by omega)
  have hexp : toMatK p k A * toMatK p k B =
      1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • (liftMatK p k A + liftMatK p k B) := by
    dsimp [toMatK]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpk_sq, zero_smul,
      add_zero, Matrix.one_mul, smul_add]
    abel
  rw [hexp]
  dsimp [toMatK]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, liftMatK, Matrix.of_apply, smul_eq_mul]
  exact zmod_pk_mul_eq hp _ (A i j + B i j) (by
    rw [map_add, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])

lemma toMatK_det {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (toMatK p k A).det =
      1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((Matrix.trace A).val : ZMod (p ^ (k + 1))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpk_sq : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
    zmod_pow_mul_pow_eq_zero (by omega)
  have h00 : toMatK p k A 0 0 =
      1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A 0 0).val : ZMod (p ^ (k + 1))) := by
    simp [toMatK, liftMatK]
  have h01 : toMatK p k A 0 1 =
      ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A 0 1).val : ZMod (p ^ (k + 1))) := by
    simp [toMatK, liftMatK]
  have h10 : toMatK p k A 1 0 =
      ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A 1 0).val : ZMod (p ^ (k + 1))) := by
    simp [toMatK, liftMatK]
  have h11 : toMatK p k A 1 1 =
      1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A 1 1).val : ZMod (p ^ (k + 1))) := by
    simp [toMatK, liftMatK]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  have hexp : (1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A 0 0).val : ZMod (p ^ (k + 1)))) *
        (1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A 1 1).val : ZMod (p ^ (k + 1)))) -
      ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A 0 1).val : ZMod (p ^ (k + 1))) *
        (((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A 1 0).val : ZMod (p ^ (k + 1)))) =
      1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) *
        (((A 0 0).val : ZMod (p ^ (k + 1))) + ((A 1 1).val : ZMod (p ^ (k + 1)))) +
      (((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))) *
        (((A 0 0).val : ZMod (p ^ (k + 1))) * ((A 1 1).val : ZMod (p ^ (k + 1))) -
         ((A 0 1).val : ZMod (p ^ (k + 1))) * ((A 1 0).val : ZMod (p ^ (k + 1)))) := by ring
  rw [hexp, hpk_sq, zero_mul, add_zero]
  congr 1
  refine zmod_pk_mul_eq hp _ (Matrix.trace A) ?_
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  rw [map_add, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma toMatK_unit {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    IsUnit (toMatK p k A).det := by
  have : NeZero (p ^ (k + 1)) := ⟨Nat.ne_of_gt (pow_pos hp.pos (k + 1))⟩
  rw [zmod_pow_isUnit_iff hp (by omega), toMatK_det hp hk]
  intro hdvd
  have hp_pk : (p : ZMod (p ^ (k + 1))) ∣ ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) := by
    have : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, Nat.cast_mul]; exact dvd_mul_right _ _
  have h1dvd : (p : ZMod (p ^ (k + 1))) ∣ 1 := by
    have hsub := dvd_sub hdvd (dvd_mul_of_dvd_left hp_pk ((Matrix.trace A).val : ZMod (p ^ (k + 1))))
    simpa using hsub
  have h2 := (zmod_pow_dvd_iff (p := p) (k := k + 1) (j := 1) hp (by omega) 1).mp (by simpa using h1dvd)
  have hval1 : (1 : ZMod (p ^ (k + 1))).val = 1 := by
    have : Fact (1 < p ^ (k + 1)) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
    exact ZMod.val_one (p ^ (k + 1))
  rw [pow_one, hval1] at h2
  exact hp.not_dvd_one h2

noncomputable def liftK {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : GL2 (p ^ (k + 1)) :=
  mkGL2 (toMatK p k A) (toMatK_unit hp hk A)

lemma liftK_mem {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    liftK hp hk A ∈ kerRed p k := by
  rw [kerRed, MonoidHom.mem_ker]
  apply Units.ext; apply Matrix.ext; intro i j
  let f : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
  have hcast : f (toMatK p k A i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j := by
    rw [toMatK, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_natCast,
      ZMod.natCast_self, zero_mul, add_zero]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, Fin.reduceEq, map_one, map_zero]
  change f ((liftK hp hk A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j) = _
  dsimp [liftK]; rw [mkGL2_val]
  exact hcast

lemma liftK_add {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (A B : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    liftK hp hk (A + B) = liftK hp hk A * liftK hp hk B := by
  apply Units.ext
  change (liftK hp hk (A + B) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) =
    (liftK hp hk A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) *
    (liftK hp hk B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))))
  dsimp [liftK]; rw [mkGL2_val, mkGL2_val, mkGL2_val, toMatK_mul hp hk]

lemma liftK_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    liftK hp hk 0 = 1 := by
  apply Units.ext
  dsimp [liftK]; rw [mkGL2_val]; ext i j; simp [toMatK, liftMatK]

noncomputable def liftKSubFun {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : kerRed p k :=
  ⟨liftK hp hk A, liftK_mem hp hk A⟩

lemma liftKSubFun_bijective {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Function.Bijective (liftKSubFun hp hk) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  have : NeZero (p ^ (k + 1)) := ⟨Nat.ne_of_gt (pow_pos hp.pos (k + 1))⟩
  constructor
  · intro A₁ A₂ heq
    have hmat : toMatK p k A₁ = toMatK p k A₂ := by
      have := congrArg (fun x : kerRed p k => (x.val : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))))) heq
      simpa [liftKSubFun, liftK, mkGL2_val] using this
    ext i j
    have hij : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A₁ i j).val : ZMod (p ^ (k + 1))) =
        ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((A₂ i j).val : ZMod (p ^ (k + 1))) := by
      have h1 := congrFun (congrFun hmat i) j
      simp only [toMatK, liftMatK, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h1
      exact add_left_cancel h1
    have hmul_lt : ∀ x : ZMod p, p ^ k * x.val < p ^ (k + 1) := fun x => by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (pow_pos hp.pos k)
    have hnat : p ^ k * (A₁ i j).val = p ^ k * (A₂ i j).val := by
      have h2 := congrArg ZMod.val hij
      simp only [← Nat.cast_mul, ZMod.val_natCast] at h2
      rwa [Nat.mod_eq_of_lt (hmul_lt _), Nat.mod_eq_of_lt (hmul_lt _)] at h2
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) hnat)
  · rintro ⟨g, hg⟩
    have hdiv : ∀ i j : Fin 2, p ^ k ∣
        ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j -
         (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j).val := by
      intro i j
      have h0 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
          ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j -
           (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j) = 0 := by
        rw [map_sub]
        have hg1 := congrFun (congrFun
          (congrArg (fun u : GL2 (p ^ k) => (u : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) hg) i) j
        change ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
          ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j at hg1
        rw [hg1]
        fin_cases i <;> fin_cases j <;> simp only [Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
          ↓reduceIte, Fin.reduceEq, map_one, map_zero, sub_self]
      have h1 : ((((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j -
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j).val : ℕ) : ZMod (p ^ k)) = 0 := by
        have hcast := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)))
          (ZMod.natCast_zmod_val ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j -
            (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j)).symm
        rw [h0, map_natCast] at hcast
        exact hcast.symm
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    let A : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of fun i j =>
      ((((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j -
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j).val / p ^ k : ℕ) : ZMod p)
    refine ⟨A, Subtype.ext (Units.ext ?_)⟩
    change toMatK p k A = (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))))
    ext i j
    simp only [toMatK, liftMatK, A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hlt_q : ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j -
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j).val / p ^ k < p := by
      have hlt := ZMod.val_lt ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j -
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) i j)
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ p k))
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_q, ← Nat.cast_mul,
      Nat.mul_div_cancel' (hdiv i j), ZMod.natCast_zmod_val, add_sub_cancel]

noncomputable def liftKSub {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Matrix (Fin 2) (Fin 2) (ZMod p) ≃ kerRed p k :=
  Equiv.ofBijective (liftKSubFun hp hk) (liftKSubFun_bijective hp hk)

lemma liftKSub_add {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (A B : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    liftKSub hp hk (A + B) = liftKSub hp hk A * liftKSub hp hk B :=
  Subtype.ext (liftK_add hp hk A B)

lemma liftKSub_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    liftKSub hp hk 0 = 1 :=
  Subtype.ext (liftK_zero hp hk)

lemma kerRed_abel {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∀ h₁ h₂ : kerRed p k, h₁ * h₂ = h₂ * h₁ := by
  intro h₁ h₂
  obtain ⟨A₁, rfl⟩ := (liftKSub hp hk).surjective h₁
  obtain ⟨A₂, rfl⟩ := (liftKSub hp hk).surjective h₂
  rw [← liftKSub_add, ← liftKSub_add, add_comm A₁ A₂]

lemma liftK_conj {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (g : GL2 (p ^ (k + 1))) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    g * liftK hp hk A * g⁻¹ = liftK hp hk (conjGL2 (redP p k g) A) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply Units.ext
  have hgg : (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) *
      ((g⁻¹ : GL2 (p ^ (k + 1))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) = 1 :=
    congrArg (fun u : GL2 (p ^ (k + 1)) => (u : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))))
      (mul_inv_cancel g)
  change (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) *
      (liftK hp hk A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) *
      ((g⁻¹ : GL2 (p ^ (k + 1))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) =
    (liftK hp hk (conjGL2 (redP p k g) A) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))))
  dsimp [liftK]; rw [mkGL2_val, mkGL2_val]
  dsimp [toMatK]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hgg, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  change ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) *
      ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) * liftMatK p k A *
        ((g⁻¹ : GL2 (p ^ (k + 1))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))))) i j =
    ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((conjGL2 (redP p k g) A i j).val : ZMod (p ^ (k + 1)))
  refine zmod_pk_mul_eq hp _ (conjGL2 (redP p k g) A i j) ?_
  have hmap_mul : ∀ M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))),
      (M₁ * M₂).map (castP p k) = M₁.map (castP p k) * M₂.map (castP p k) := fun M₁ M₂ =>
    (RingHom.mapMatrix (castP p k)).map_mul M₁ M₂
  have h1 : castP p k (((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) *
      liftMatK p k A *
      ((g⁻¹ : GL2 (p ^ (k + 1))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))))) i j) =
      (((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) *
        liftMatK p k A *
        ((g⁻¹ : GL2 (p ^ (k + 1))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))))).map (castP p k)) i j := rfl
  rw [h1, hmap_mul, hmap_mul]
  have hAmap : (liftMatK p k A).map (castP p k) = A := by
    ext r s
    change castP p k ((A r s).val : ZMod (p ^ (k + 1))) = A r s
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hg_inv_map : ((g⁻¹ : GL2 (p ^ (k + 1))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))).map (castP p k) =
      (((redP p k g)⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    congrArg (fun u : GL2 p => (u : Matrix (Fin 2) (Fin 2) (ZMod p))) (map_inv (redP p k) g)
  rw [hAmap, hg_inv_map]; rfl

noncomputable def zetaU (p : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / p)) (Complex.exp_ne_zero _)

lemma zetaU_pow_p {p : ℕ} (hp : p.Prime) : zetaU p ^ p = 1 :=
  Units.ext (by simpa [zetaU] using (Complex.isPrimitiveRoot_exp p hp.ne_zero).pow_eq_one)

lemma zetaU_pow_add {p : ℕ} (hp : p.Prime) (u v : ZMod p) :
    zetaU p ^ (u + v).val = zetaU p ^ u.val * zetaU p ^ v.val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.val_add]
  have hdiv : u.val + v.val = p * ((u.val + v.val) / p) + (u.val + v.val) % p :=
    (Nat.div_add_mod (u.val + v.val) p).symm
  conv_rhs => rw [← pow_add, hdiv, pow_add, pow_mul, zetaU_pow_p hp, one_pow, one_mul]

lemma zetaU_pow_mul {p : ℕ} (hp : p.Prime) (u v : ZMod p) :
    zetaU p ^ (u * v).val = zetaU p ^ (u.val * v.val) := by
  rw [ZMod.val_mul]
  have hdiv : u.val * v.val = p * ((u.val * v.val) / p) + (u.val * v.val) % p :=
    (Nat.div_add_mod (u.val * v.val) p).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, zetaU_pow_p hp, one_pow, one_mul]

lemma zetaU_pow_inj {p : ℕ} (hp : p.Prime) {a₁ a₂ : ZMod p}
    (h : zetaU p ^ a₁.val = zetaU p ^ a₂.val) : a₁ = a₂ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  have h1C : Complex.exp (2 * Real.pi * Complex.I / p) ^ a₁.val =
      Complex.exp (2 * Real.pi * Complex.I / p) ^ a₂.val := by
    simpa [zetaU] using congrArg (fun u : ℂˣ => (u : ℂ)) h
  have hveq : a₁.val = a₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Complex.exp (2 * Real.pi * Complex.I / p) ^ (a₂.val - a₁.val) = 1 := by
        have hmul : Complex.exp (2 * Real.pi * Complex.I / p) ^ a₁.val *
            Complex.exp (2 * Real.pi * Complex.I / p) ^ (a₂.val - a₁.val) =
            Complex.exp (2 * Real.pi * Complex.I / p) ^ a₁.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), h1C, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) hmul
      have hdvd := hprim.dvd_of_pow_eq_one _ hsub
      have hltp : a₂.val - a₁.val < p := by have := ZMod.val_lt a₂; omega
      exact Nat.not_le_of_gt hltp (Nat.le_of_dvd (by omega) hdvd)
    · have hsub : Complex.exp (2 * Real.pi * Complex.I / p) ^ (a₁.val - a₂.val) = 1 := by
        have hmul : Complex.exp (2 * Real.pi * Complex.I / p) ^ a₂.val *
            Complex.exp (2 * Real.pi * Complex.I / p) ^ (a₁.val - a₂.val) =
            Complex.exp (2 * Real.pi * Complex.I / p) ^ a₂.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), ← h1C, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) hmul
      have hdvd := hprim.dvd_of_pow_eq_one _ hsub
      have hltp : a₁.val - a₂.val < p := by have := ZMod.val_lt a₁; omega
      exact Nat.not_le_of_gt hltp (Nat.le_of_dvd (by omega) hdvd)
  exact ZMod.val_injective p hveq

lemma zetaU_root_eq {p : ℕ} (hp : p.Prime) (z : ℂˣ) (hz : z ^ p = 1) :
    ∃ a : ZMod p, z = zetaU p ^ a.val := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let P : Polynomial ℂ := Polynomial.X ^ p - 1
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [P, zero_pow hp.ne_zero] at this
  have hP_deg : P.natDegree ≤ p := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  let R : Finset ℂ := Finset.univ.image fun a : ZMod p => ((zetaU p ^ a.val : ℂˣ) : ℂ)
  have hR_card : R.card = p := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a₁ a₂ heq
      exact zetaU_pow_inj hp (Units.ext heq)
  have hR_sub : R ⊆ P.roots.toFinset := by
    intro w hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have : ((zetaU p ^ a.val : ℂˣ) : ℂ) ^ p = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, zetaU_pow_p hp, one_pow, Units.val_one]
    rw [this, sub_self]
  have hP_card_le : P.roots.toFinset.card ≤ R.card := by
    rw [hR_card]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
  have hR_eq : R = P.roots.toFinset := Finset.eq_of_subset_of_card_le hR_sub hP_card_le
  have hz_in : (z : ℂ) ∈ R := by
    rw [hR_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hzp : (z : ℂ) ^ p = 1 := by rw [← Units.val_pow_eq_pow_val, hz, Units.val_one]
    rw [hzp, sub_self]
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz_in
  exact ⟨a, Units.ext ha.symm⟩

noncomputable def charK {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : kerRed p k →* ℂˣ where
  toFun h := zetaU p ^ (Matrix.trace (X * (liftKSub hp hk).symm h)).val
  map_one' := by
    have h1 : (liftKSub hp hk).symm 1 = 0 := by
      apply (liftKSub hp hk).injective
      rw [Equiv.apply_symm_apply, liftKSub_zero]
    rw [h1, Matrix.mul_zero, Matrix.trace_zero, ZMod.val_zero, pow_zero]
  map_mul' h₁ h₂ := by
    have hadd : (liftKSub hp hk).symm (h₁ * h₂) =
        (liftKSub hp hk).symm h₁ + (liftKSub hp hk).symm h₂ := by
      apply (liftKSub hp hk).injective
      rw [Equiv.apply_symm_apply, liftKSub_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hadd, Matrix.mul_add, Matrix.trace_add, zetaU_pow_add hp]

lemma charK_eval {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (X A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    charK hp hk X (liftKSub hp hk A) = zetaU p ^ (Matrix.trace (X * A)).val := by
  change zetaU p ^ (Matrix.trace (X * (liftKSub hp hk).symm (liftKSub hp hk A))).val = _
  rw [Equiv.symm_apply_apply]

lemma charK_injective {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Function.Injective (charK hp hk) := by
  intro X₁ X₂ heq
  ext i j
  let Eji : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.single j i 1
  have h1 := congrArg (fun χ : kerRed p k →* ℂˣ => χ (liftKSub hp hk Eji)) heq
  rw [charK_eval, charK_eval] at h1
  have htr : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p), Matrix.trace (X * Eji) = X i j := by
    intro X
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Eji, Matrix.single]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  rw [htr X₁, htr X₂] at h1
  exact zetaU_pow_inj hp h1

lemma charK_surjective {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Function.Surjective (charK hp hk) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro χ
  have hlift_nsmul : ∀ (m : ℕ) (B : Matrix (Fin 2) (Fin 2) (ZMod p)),
      liftKSub hp hk (m • B) = (liftKSub hp hk B) ^ m := by
    intro m B
    induction m with
    | zero => simp [liftKSub_zero]
    | succ m ihm =>
      rw [succ_nsmul, liftKSub_add, ihm, pow_succ (liftKSub hp hk B) m]
  have hpow_p : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), (liftKSub hp hk A) ^ p = 1 := by
    intro A
    rw [← hlift_nsmul p A]
    have h0 : p • A = 0 := by
      ext r s; simp [nsmul_eq_mul]
    rw [h0, liftKSub_zero]
  have hex : ∀ i j : Fin 2, ∃ c : ZMod p,
      χ (liftKSub hp hk (Matrix.single j i 1)) = zetaU p ^ c.val := by
    intro i j
    apply zetaU_root_eq hp
    rw [← map_pow, hpow_p, map_one]
  choose Xfun hXfun using hex
  let X : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of Xfun
  refine ⟨X, ?_⟩
  ext h
  obtain ⟨A, rfl⟩ := (liftKSub hp hk).surjective h
  have hdecomp : A =
      (A 0 0).val • Matrix.single (0 : Fin 2) 0 1 +
      (A 0 1).val • Matrix.single (0 : Fin 2) 1 1 +
      (A 1 0).val • Matrix.single (1 : Fin 2) 0 1 +
      (A 1 1).val • Matrix.single (1 : Fin 2) 1 1 := by
    ext r s
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply]
    fin_cases r <;> fin_cases s <;>
      (simp only [Matrix.single_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
         and_self, and_false, false_and, ↓reduceIte, nsmul_eq_mul,
         mul_one, mul_zero, add_zero, zero_add]
       exact (ZMod.natCast_zmod_val _).symm)
  have hagree_gen : ∀ j i : Fin 2,
      charK hp hk X (liftKSub hp hk (Matrix.single j i 1)) =
        χ (liftKSub hp hk (Matrix.single j i 1)) := by
    intro j i
    rw [charK_eval, hXfun i j]
    congr 2
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, X, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  rw [hdecomp, liftKSub_add, liftKSub_add, liftKSub_add,
    hlift_nsmul, hlift_nsmul, hlift_nsmul, hlift_nsmul]
  simp only [map_mul, map_pow, hagree_gen]

lemma charK_conj {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (g : GL2 (p ^ (k + 1))) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : kerRed p k) :
    charK hp hk X ⟨g⁻¹ * h * g, by
      have := (redMod p (Nat.le_succ k)).normal_ker.conj_mem h h.property g⁻¹
      simpa [kerRed, mul_assoc] using this⟩ =
      charK hp hk (conjGL2 (redP p k g) X) h := by
  obtain ⟨A, rfl⟩ := (liftKSub hp hk).surjective h
  have hconj_eq : (⟨g⁻¹ * (liftKSub hp hk A : GL2 (p ^ (k + 1))) * g, by
      have := (redMod p (Nat.le_succ k)).normal_ker.conj_mem _ (liftKSub hp hk A).property g⁻¹
      simpa [kerRed, mul_assoc] using this⟩ : kerRed p k) =
      liftKSub hp hk (conjGL2 (redP p k g⁻¹) A) := by
    apply Subtype.ext
    have := liftK_conj hp hk g⁻¹ A
    simpa [liftKSub, liftKSubFun, inv_inv] using this
  rw [hconj_eq, charK_eval, charK_eval]
  congr 2
  dsimp [conjGL2]
  rw [map_inv, inv_inv]
  calc Matrix.trace (X * ((((redP p k g)⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) * A *
          ((redP p k g : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p))))
      = Matrix.trace ((X * (((redP p k g)⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) * A) *
          ((redP p k g : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p))) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (((redP p k g : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          (X * (((redP p k g)⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) * A)) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((redP p k g : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) * X *
          (((redP p k g)⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) * A) := by
        simp [Matrix.mul_assoc]

lemma maxDeg_gl2_prime_pow_step_scalar {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL2 (p ^ (k + 1))) V} (hirr : IsIrrep ρ)
    (c : ZMod p)
    (hK_top : weightSpace ρ (kerRed p k) (charK hp hk (c • 1)) = ⊤) :
    Module.finrank ℂ V ≤ maxDeg (GL2 (p ^ k)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (pow_pos hp.pos k)⟩
  have : NeZero (p ^ (k + 1)) := ⟨Nat.ne_of_gt (pow_pos hp.pos (k + 1))⟩
  have hpk_sq : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
    zmod_pow_mul_pow_eq_zero (by omega)
  have hu0_isUnit : IsUnit (1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))) := by
    have := toMatK_unit hp hk !![1, 0; 0, 0]
    rw [toMatK_det hp hk] at this
    have htr1 : (Matrix.trace (!![(1 : ZMod p), 0; 0, 0])).val = 1 := by
      have h1 : Matrix.trace (!![(1 : ZMod p), 0; 0, 0]) = 1 := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      rw [h1]; exact ZMod.val_one p
    rwa [htr1, Nat.cast_one, mul_one] at this
  let u₀ : (ZMod (p ^ (k + 1)))ˣ := hu0_isUnit.unit
  have hu₀_val : (u₀ : ZMod (p ^ (k + 1))) = 1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) :=
    IsUnit.unit_spec hu0_isUnit
  have hu₀_pow : ∀ m : ℕ, ((u₀ ^ m : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) =
      1 + (m : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ u₀ m, Units.val_mul, ihm, hu₀_val]
      calc (1 + (m : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))) *
            (1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))))
          = 1 + ((m : ZMod (p ^ (k + 1))) + 1) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) +
            (m : ZMod (p ^ (k + 1))) *
              (((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))) := by ring
        _ = 1 + ((m + 1 : ℕ) : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) := by
            rw [hpk_sq, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  have hu₀_ord : orderOf u₀ = p := by
    have hp_pow : u₀ ^ p = 1 := by
      apply Units.ext
      rw [hu₀_pow p, Units.val_one]
      have : (p : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
        rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
      rw [this, add_zero]
    have hne1 : u₀ ≠ 1 := by
      intro h1
      have h2 : (1 + ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))) = 1 := by
        rw [← hu₀_val, h1, Units.val_one]
      have h3 : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 := by linear_combination h2
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact Nat.not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k))
        (Nat.le_of_dvd (pow_pos hp.pos _) h3)
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp_pow) with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact hp'
  let U₁ : Subgroup (ZMod (p ^ (k + 1)))ˣ := Subgroup.zpowers u₀
  let ωu : ℂˣ := (zetaU p ^ c.val)⁻¹
  have hωu_pow : ωu ^ p = 1 := by
    dsimp [ωu]; rw [inv_pow, ← pow_mul, mul_comm, pow_mul, zetaU_pow_p hp, one_pow, inv_one]
  have hwell : ∀ r₁ r₂ : ℤ, u₀ ^ r₁ = u₀ ^ r₂ → ωu ^ r₁ = ωu ^ r₂ := by
    intro r₁ r₂ heq
    have h1 : u₀ ^ (r₁ - r₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
    have hdvd : (p : ℤ) ∣ r₁ - r₂ := by
      rw [← hu₀_ord]; exact orderOf_dvd_iff_zpow_eq_one.mpr h1
    obtain ⟨q, hq⟩ := hdvd
    have h2 : ωu ^ (r₁ - r₂) = 1 := by rw [hq, zpow_mul, zpow_natCast, hωu_pow, one_zpow]
    rw [zpow_sub] at h2
    exact eq_of_mul_inv_eq_one h2
  let φ : U₁ →* ℂˣ :=
    { toFun := fun x => ωu ^ (Subgroup.mem_zpowers_iff.mp x.property).choose
      map_one' := by
        have hs := (Subgroup.mem_zpowers_iff.mp (1 : U₁).property).choose_spec
        simpa using hwell _ 0 (hs.trans (by simp))
      map_mul' := fun x₁ x₂ => by
        have hs1 := (Subgroup.mem_zpowers_iff.mp x₁.property).choose_spec
        have hs2 := (Subgroup.mem_zpowers_iff.mp x₂.property).choose_spec
        have hs12 := (Subgroup.mem_zpowers_iff.mp (x₁ * x₂).property).choose_spec
        have hmul : u₀ ^ ((Subgroup.mem_zpowers_iff.mp x₁.property).choose +
            (Subgroup.mem_zpowers_iff.mp x₂.property).choose) = (x₁ * x₂).val := by
          rw [zpow_add]; exact congrArg₂ (· * ·) hs1 hs2
        simpa [zpow_add] using hwell _ _ (hs12.trans hmul.symm) }
  obtain ⟨η, hη⟩ := exists_char_extension U₁ φ
  have hη_pow : ∀ m : ℕ, η (u₀ ^ m) = ωu ^ m := by
    intro m
    have hmem : u₀ ^ m ∈ U₁ := ⟨(m : ℤ), zpow_natCast u₀ m⟩
    have h1 := hη ⟨u₀ ^ m, hmem⟩
    have h2 : φ ⟨u₀ ^ m, hmem⟩ = ωu ^ (m : ℤ) := by
      dsimp [φ]
      have hs := (Subgroup.mem_zpowers_iff.mp hmem).choose_spec
      exact hwell _ (m : ℤ) (hs.trans (zpow_natCast u₀ m).symm)
    rw [h1, h2, zpow_natCast]
  let ρ' : Representation ℂ (GL2 (p ^ (k + 1))) V :=
    { toFun := fun g => (η (Matrix.GeneralLinearGroup.det g) : ℂ) • ρ g
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        ext v
        simp only [map_mul, Units.val_mul, Module.End.mul_apply, LinearMap.smul_apply,
          map_smul, smul_smul, mul_comm] }
  have hρ'_triv_K : ∀ h : kerRed p k, ρ' h = 1 := by
    intro h
    obtain ⟨A, rfl⟩ := (liftKSub hp hk).surjective h
    have hdet_eq : Matrix.GeneralLinearGroup.det (liftK hp hk A) = u₀ ^ (Matrix.trace A).val := by
      apply Units.ext
      change (liftK hp hk A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))).det =
        ((u₀ : ZMod (p ^ (k + 1))) ^ (Matrix.trace A).val)
      dsimp [liftK]; rw [mkGL2_val, toMatK_det hp hk, ← Units.val_pow_eq_pow_val, hu₀_pow, mul_comm]
    have hη_val : η (Matrix.GeneralLinearGroup.det (liftK hp hk A)) =
        (zetaU p ^ (Matrix.trace ((c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * A)).val)⁻¹ := by
      rw [hdet_eq, hη_pow]
      have htr : Matrix.trace ((c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * A) =
          c * Matrix.trace A := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      rw [htr, zetaU_pow_mul hp, pow_mul]
      dsimp [ωu]; rw [inv_pow]
    ext v
    change (η (Matrix.GeneralLinearGroup.det (liftK hp hk A)) : ℂ) • ρ (liftKSub hp hk A) v = v
    have hv_in : v ∈ weightSpace ρ (kerRed p k) (charK hp hk (c • 1)) := by rw [hK_top]; trivial
    have hv_act := hv_in (liftKSub hp hk A)
    rw [charK_eval] at hv_act
    rw [hv_act, smul_smul, hη_val, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ (zetaU p ^ _).ne_zero, one_smul]
  have hred_surj : Function.Surjective (redMod p (Nat.le_succ k)) :=
    redMod_surjective hp hk (Nat.le_succ k)
  let sec : GL2 (p ^ k) → GL2 (p ^ (k + 1)) := fun y => (hred_surj y).choose
  have hsec : ∀ y, redMod p (Nat.le_succ k) (sec y) = y := fun y => (hred_surj y).choose_spec
  have hρ'_desc : ∀ g₁ g₂ : GL2 (p ^ (k + 1)),
      redMod p (Nat.le_succ k) g₁ = redMod p (Nat.le_succ k) g₂ → ρ' g₁ = ρ' g₂ := by
    intro g₁ g₂ heq
    have hmem : g₁⁻¹ * g₂ ∈ kerRed p k := by
      rw [kerRed, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    have h1 : ρ' (g₁⁻¹ * g₂) = 1 := hρ'_triv_K ⟨g₁⁻¹ * g₂, hmem⟩
    calc ρ' g₁ = ρ' g₁ * 1 := (mul_one _).symm
      _ = ρ' g₁ * ρ' (g₁⁻¹ * g₂) := by rw [h1]
      _ = ρ' (g₁ * (g₁⁻¹ * g₂)) := (map_mul ρ' _ _).symm
      _ = ρ' g₂ := by group
  let ρbar : Representation ℂ (GL2 (p ^ k)) V :=
    { toFun := fun y => ρ' (sec y)
      map_one' := by
        rw [hρ'_desc (sec 1) 1 (by rw [hsec, map_one]), map_one]
      map_mul' := fun y₁ y₂ => by
        rw [← map_mul]
        exact hρ'_desc (sec (y₁ * y₂)) (sec y₁ * sec y₂) (by rw [hsec, map_mul, hsec, hsec]) }
  have hρbar_irr : IsIrrep ρbar := by
    refine ⟨hirr.1, fun W hW => hirr.2 W fun g w hw => ?_⟩
    have h1 := hW (redMod p (Nat.le_succ k) g) w hw
    change ρ' (sec (redMod p (Nat.le_succ k) g)) w ∈ W at h1
    rw [hρ'_desc (sec (redMod p (Nat.le_succ k) g)) g (hsec _)] at h1
    change (η (Matrix.GeneralLinearGroup.det g) : ℂ) • ρ g w ∈ W at h1
    have h2 := W.smul_mem ((η (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹) h1
    simpa [smul_smul, inv_mul_cancel₀ (η _).ne_zero] using h2
  exact le_maxDeg ⟨V, inferInstance, inferInstance, inferInstance, ρbar, hρbar_irr, rfl⟩

lemma maxDeg_gl2_prime_pow_step {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hih : maxDeg (GL2 (p ^ k)) ≤ p ^ k * (p + 1)) :
    maxDeg (GL2 (p ^ (k + 1))) ≤ p ^ k * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ (k + 1)) := ⟨Nat.ne_of_gt (pow_pos hp.pos (k + 1))⟩
  apply csSup_le (degSet_nonempty _)
  rintro d ⟨V, _, _, _, ρ, hirr, rfl⟩
  classical
  have : Finite (kerRed p k →* ℂˣ) := finite_hom_units_complex (kerRed p k)
  have : Fintype (kerRed p k →* ℂˣ) := Fintype.ofFinite _
  have : Finite (subU p (k + 1) →* ℂˣ) := finite_hom_units_complex (subU p (k + 1))
  have : Fintype (subU p (k + 1) →* ℂˣ) := Fintype.ofFinite _
  have hwt_conj_mem : ∀ (g : GL2 (p ^ (k + 1))) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : V),
      v ∈ weightSpace ρ (kerRed p k) (charK hp hk X) →
        ρ g v ∈ weightSpace ρ (kerRed p k) (charK hp hk (conjGL2 (redP p k g) X)) := by
    intro g X v hv h
    have hmem : g⁻¹ * (h : GL2 (p ^ (k + 1))) * g ∈ kerRed p k := by
      have := (redMod p (Nat.le_succ k)).normal_ker.conj_mem h h.property g⁻¹
      simpa [kerRed, mul_assoc] using this
    have heq : (h : GL2 (p ^ (k + 1))) * g = g * (g⁻¹ * h * g) := by group
    calc ρ h (ρ g v) = ρ ((h : GL2 (p ^ (k + 1))) * g) v := by rw [map_mul, Module.End.mul_apply]
      _ = ρ (g * (g⁻¹ * h * g)) v := by rw [heq]
      _ = ρ g (ρ (⟨g⁻¹ * h * g, hmem⟩ : kerRed p k) v) := by rw [map_mul, Module.End.mul_apply]
      _ = ρ g ((charK hp hk X ⟨g⁻¹ * h * g, hmem⟩ : ℂ) • v) := by rw [hv ⟨g⁻¹ * h * g, hmem⟩]
      _ = (charK hp hk (conjGL2 (redP p k g) X) h : ℂ) • ρ g v := by rw [map_smul, charK_conj]
  have hwt_finrank_conj : ∀ (g : GL2 (p ^ (k + 1))) (X : Matrix (Fin 2) (Fin 2) (ZMod p)),
      Module.finrank ℂ (weightSpace ρ (kerRed p k) (charK hp hk (conjGL2 (redP p k g) X))) =
        Module.finrank ℂ (weightSpace ρ (kerRed p k) (charK hp hk X)) := by
    intro g X
    let fL : weightSpace ρ (kerRed p k) (charK hp hk X) ≃ₗ[ℂ]
        weightSpace ρ (kerRed p k) (charK hp hk (conjGL2 (redP p k g) X)) :=
      { toFun := fun v => ⟨ρ g v.val, hwt_conj_mem g X v.val v.property⟩
        invFun := fun w => ⟨ρ g⁻¹ w.val, by
          have h1 := hwt_conj_mem g⁻¹ (conjGL2 (redP p k g) X) w.val w.property
          rwa [← conjGL2_mul, ← map_mul, inv_mul_cancel, map_one, conjGL2_one] at h1⟩
        map_add' := fun u v => Subtype.ext (map_add (ρ g) u.val v.val)
        map_smul' := fun c u => Subtype.ext (map_smul (ρ g) c u.val)
        left_inv := fun v => Subtype.ext (by
          change ρ g⁻¹ (ρ g v.val) = v.val
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])
        right_inv := fun w => Subtype.ext (by
          change ρ g (ρ g⁻¹ w.val) = w.val
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]) }
    exact fL.finrank_eq.symm
  have hex_X0 : ∃ X₀ : Matrix (Fin 2) (Fin 2) (ZMod p),
      weightSpace ρ (kerRed p k) (charK hp hk X₀) ≠ ⊥ := by
    have htop : (⨆ χ : kerRed p k →* ℂˣ, weightSpace ρ (kerRed p k) χ) = ⊤ :=
      iSup_weightSpace_eq_top ρ (kerRed p k) (kerRed_abel hp hk)
    have hVne : (⊤ : Submodule ℂ V) ≠ ⊥ := by
      have : Nontrivial V := hirr.1
      exact top_ne_bot
    by_contra hall
    push Not at hall
    have hbot : (⨆ χ : kerRed p k →* ℂˣ, weightSpace ρ (kerRed p k) χ) = ⊥ := by
      rw [eq_bot_iff]
      refine iSup_le fun χ => ?_
      obtain ⟨X, rfl⟩ := charK_surjective hp hk χ
      rw [hall X]
    exact hVne (htop.symm.trans hbot)
  obtain ⟨X₀, hX₀_ne⟩ := hex_X0
  let Orb : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    Finset.univ.image fun g : GL2 p => conjGL2 g X₀
  let sOrb : Finset (kerRed p k →* ℂˣ) := Orb.image (charK hp hk)
  let W_orb : Submodule ℂ V := ⨆ χ ∈ sOrb, weightSpace ρ (kerRed p k) χ
  have hW_orb_inv : ∀ g : GL2 (p ^ (k + 1)), ∀ w ∈ W_orb, ρ g w ∈ W_orb := by
    intro g w hw
    have hle : W_orb ≤ W_orb.comap (ρ g) := by
      refine iSup₂_le fun χ hχ => ?_
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hχ
      obtain ⟨h₀, _, rfl⟩ := Finset.mem_image.mp hX
      intro x hx
      change ρ g x ∈ W_orb
      have hx' := hwt_conj_mem g (conjGL2 h₀ X₀) x hx
      have hmem_sOrb : charK hp hk (conjGL2 (redP p k g) (conjGL2 h₀ X₀)) ∈ sOrb := by
        rw [← conjGL2_mul]
        exact Finset.mem_image_of_mem (charK hp hk)
          (Finset.mem_image_of_mem _ (Finset.mem_univ (redP p k g * h₀)))
      exact le_iSup₂ (f := fun (ψ : kerRed p k →* ℂˣ) (_ : ψ ∈ sOrb) => weightSpace ρ (kerRed p k) ψ)
        _ hmem_sOrb hx'
    exact hle hw
  have hW_orb_ne : W_orb ≠ ⊥ := by
    intro hbot
    have hX0_in : charK hp hk X₀ ∈ sOrb :=
      Finset.mem_image_of_mem (charK hp hk)
        (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, conjGL2_one X₀⟩)
    have hle : weightSpace ρ (kerRed p k) (charK hp hk X₀) ≤ W_orb :=
      le_iSup₂ (f := fun (ψ : kerRed p k →* ℂˣ) (_ : ψ ∈ sOrb) => weightSpace ρ (kerRed p k) ψ) _ hX0_in
    rw [hbot, le_bot_iff] at hle
    exact hX₀_ne hle
  have hW_orb_top : W_orb = ⊤ := (hirr.2 W_orb hW_orb_inv).resolve_left hW_orb_ne
  by_cases hscalar : ∃ c : ZMod p, X₀ = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  · obtain ⟨c, rfl⟩ := hscalar
    have hOrb_sing : Orb = {c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))} := by
      ext X
      simp only [Orb, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨g, rfl⟩
        have hgg : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
            ((g⁻¹ : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 :=
          congrArg (fun u : GL2 p => (u : Matrix (Fin 2) (Fin 2) (ZMod p))) (mul_inv_cancel g)
        dsimp [conjGL2]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hgg]
      · rintro rfl; exact ⟨1, conjGL2_one _⟩
    have hK_top : weightSpace ρ (kerRed p k) (charK hp hk (c • 1)) = ⊤ := by
      have hs : sOrb = {charK hp hk (c • 1)} := by simp [sOrb, hOrb_sing]
      have : W_orb = weightSpace ρ (kerRed p k) (charK hp hk (c • 1)) := by simp [W_orb, hs]
      exact this.symm.trans hW_orb_top
    exact (maxDeg_gl2_prime_pow_step_scalar hp hk hirr c hK_top).trans hih
  · push Not at hscalar
    set d₀ : ℕ := Module.finrank ℂ (weightSpace ρ (kerRed p k) (charK hp hk X₀))
    have hdim_orb : ∀ X ∈ Orb, Module.finrank ℂ (weightSpace ρ (kerRed p k) (charK hp hk X)) = d₀ := by
      intro X hX
      obtain ⟨h₀, _, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨g₀, rfl⟩ := redP_surjective (k := k) hp h₀
      exact hwt_finrank_conj g₀ X₀
    let Orb_nz : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) := Orb.filter (fun X => X 1 0 ≠ 0)
    let sOrb_nz : Finset (kerRed p k →* ℂˣ) := Orb_nz.image (charK hp hk)
    let PrimU : Finset (subU p (k + 1) →* ℂˣ) :=
      Finset.univ.filter fun ψ : subU p (k + 1) →* ℂˣ =>
        ψ (mkUSub ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))) ≠ 1
    have hfin_V : Module.finrank ℂ V = Orb.card * d₀ := by
      have h1 := finrank_iSup_weightSpace ρ (kerRed p k) sOrb
      change Module.finrank ℂ W_orb = _ at h1
      rw [hW_orb_top, finrank_top] at h1
      rw [h1, Finset.sum_image (fun _ _ _ _ h => charK_injective hp hk h)]
      rw [Finset.sum_congr rfl fun X hX => hdim_orb X hX, Finset.sum_const, smul_eq_mul]
    have hfin_nz : Module.finrank ℂ (⨆ χ ∈ sOrb_nz, weightSpace ρ (kerRed p k) χ : Submodule ℂ V) =
        Orb_nz.card * d₀ := by
      rw [finrank_iSup_weightSpace ρ (kerRed p k) sOrb_nz,
        Finset.sum_image (fun _ _ _ _ h => charK_injective hp hk h)]
      rw [Finset.sum_congr rfl fun X hX => hdim_orb X (Finset.mem_filter.mp hX).1,
        Finset.sum_const, smul_eq_mul]
    let u_top : subU p (k + 1) := mkUSub ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))
    have hu_top_eq : (u_top : GL2 (p ^ (k + 1))) = liftK hp hk !![(0 : ZMod p), 1; 0, 0] := by
      have hval1 : (((1 : ZMod p).val : ℕ) : ZMod (p ^ (k + 1))) = 1 := by
        rw [ZMod.val_one, Nat.cast_one]
      apply gl2_ext
      · simp [u_top, mkUSub, mkU_val, liftK, mkGL2_val, toMatK, liftMatK]
      · change (mkU ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) 0 1 =
          (liftK hp hk !![(0 : ZMod p), 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) 0 1
        dsimp [liftK]; rw [mkU_val, mkGL2_val]
        simp only [toMatK, liftMatK, Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, zero_add, hval1, mul_one]
      · simp [u_top, mkUSub, mkU_val, liftK, mkGL2_val, toMatK, liftMatK]
      · simp [u_top, mkUSub, mkU_val, liftK, mkGL2_val, toMatK, liftMatK]
    have hsub_le : (⨆ χ ∈ sOrb_nz, weightSpace ρ (kerRed p k) χ : Submodule ℂ V) ≤
        ⨆ ψ ∈ PrimU, weightSpace ρ (subU p (k + 1)) ψ := by
      refine iSup₂_le fun χ hχ => ?_
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hχ
      have hX10 : X 1 0 ≠ 0 := (Finset.mem_filter.mp hX).2
      refine weightSpace_le_iSup_of_eig_ne_one ρ (subU p (k + 1)) (subU_abel p (k + 1)) u_top
        ((zetaU p ^ (X 1 0).val : ℂˣ) : ℂ) ?_ _ ?_ PrimU ?_
      · intro h1
        have hu1 : zetaU p ^ (X 1 0).val = zetaU p ^ (0 : ZMod p).val := by
          simpa using Units.ext h1
        exact hX10 (zetaU_pow_inj hp hu1)
      · intro v hv
        have h1 := hv (liftKSub hp hk !![0, 1; 0, 0])
        rw [charK_eval] at h1
        have htr : Matrix.trace (X * !![(0 : ZMod p), 1; 0, 0]) = X 1 0 := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        rw [htr] at h1
        have hcoe : ((liftKSub hp hk !![(0 : ZMod p), 1; 0, 0] : kerRed p k) : GL2 (p ^ (k + 1))) =
            u_top := hu_top_eq.symm
        simpa [hcoe] using h1
      · intro ψ hnot
        have := Finset.mem_filter.not.mp hnot
        push Not at this
        exact this (Finset.mem_univ ψ)
    have hnz_bound : Orb_nz.card * d₀ ≤ (p - 1) * p ^ k := by
      have hcard_prim : PrimU.card ≤ (p - 1) * p ^ k := by
        simpa [PrimU, Nat.add_sub_cancel] using card_prim_subU_chars (p := p) (k := k + 1) hp (by omega)
      calc Orb_nz.card * d₀
          = Module.finrank ℂ (⨆ χ ∈ sOrb_nz, weightSpace ρ (kerRed p k) χ : Submodule ℂ V) :=
              hfin_nz.symm
        _ ≤ Module.finrank ℂ (⨆ ψ ∈ PrimU, weightSpace ρ (subU p (k + 1)) ψ : Submodule ℂ V) :=
            Submodule.finrank_mono hsub_le
        _ = ∑ ψ ∈ PrimU, Module.finrank ℂ (weightSpace ρ (subU p (k + 1)) ψ) :=
            finrank_iSup_weightSpace ρ (subU p (k + 1)) PrimU
        _ ≤ ∑ _ψ ∈ PrimU, 1 := Finset.sum_le_sum fun ψ hψ =>
            finrank_weightSpace_subU_le_one hp (by omega) hirr ψ (Finset.mem_filter.mp hψ).2
        _ = PrimU.card := by simp
        _ ≤ (p - 1) * p ^ k := hcard_prim
    have hdouble : (p - 1) * Orb.card ≤ (p + 1) * Orb_nz.card :=
      eigenline_double_count hp X₀ hscalar
    have hmul_ineq : (p - 1) * Module.finrank ℂ V ≤ (p - 1) * (p ^ k * (p + 1)) := by
      rw [hfin_V]
      calc (p - 1) * (Orb.card * d₀)
          = ((p - 1) * Orb.card) * d₀ := by ring
        _ ≤ ((p + 1) * Orb_nz.card) * d₀ := Nat.mul_le_mul_right d₀ hdouble
        _ = (p + 1) * (Orb_nz.card * d₀) := by ring
        _ ≤ (p + 1) * ((p - 1) * p ^ k) := Nat.mul_le_mul_left (p + 1) hnz_bound
        _ = (p - 1) * (p ^ k * (p + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_ineq (Nat.sub_pos_of_lt hp.one_lt)

lemma maxDeg_gl2_prime_pow_le {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k →
      maxDeg (GL2 (p ^ k)) ≤ if p = 2 ∧ k = 1 then 2 else p ^ (k - 1) * (p + 1) := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_add, Nat.sub_self, pow_zero, one_mul]
      rw [maxDeg_congr (gl2RingEquiv (ZMod.ringEquivCongr (pow_one p)))]
      by_cases hp2 : p = 2
      · subst hp2
        simp [maxDeg_gl2_two]
      · simp only [hp2, false_and, ↓reduceIte]
        exact maxDeg_gl2_prime_odd_le hp
    · have hk1 : 1 ≤ k := by omega
      have hih_le : maxDeg (GL2 (p ^ k)) ≤ p ^ k * (p + 1) := by
        have h1 := ih hk1
        by_cases h21 : p = 2 ∧ k = 1
        · rcases h21 with ⟨rfl, rfl⟩
          simp at h1 ⊢; omega
        · simp only [h21, ↓reduceIte] at h1
          have hpow : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
          exact h1.trans (Nat.mul_le_mul_right (p + 1) hpow)
      have hnot21 : ¬ (p = 2 ∧ k + 1 = 1) := by omega
      simp only [hnot21, ↓reduceIte, Nat.add_sub_cancel]
      exact maxDeg_gl2_prime_pow_step hp hk1 hih_le

/-! ## Section 3: Prime-power formula, Dedekind psi, and final theorem -/

lemma a_one : OMA.S_oeis_a065558.a 1 = 1 := by
  rw [a_eq_maxDeg]
  have hsub : Subsingleton (GL2 1) := by
    refine ⟨fun g₁ g₂ => gl2_ext ?_ ?_ ?_ ?_⟩ <;> exact Subsingleton.elim _ _
  have hcard1 : Fintype.card (GL2 1) = 1 := Fintype.card_unique
  apply maxDeg_eq_of_bounds (one_mem_degSet _)
  rintro d ⟨V, _, _, _, ρ, hirr, rfl⟩
  have := finrank_le_card_of_isIrrep hirr
  rwa [hcard1] at this

lemma a_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    OMA.S_oeis_a065558.a (p ^ k) = if p = 2 ∧ k = 1 then 2 else p ^ (k - 1) * (p + 1) := by
  rw [a_eq_maxDeg]
  apply le_antisymm (maxDeg_gl2_prime_pow_le hp k hk)
  by_cases h21 : p = 2 ∧ k = 1
  · rcases h21 with ⟨rfl, rfl⟩
    simp [maxDeg_gl2_two]
  · simp only [h21, ↓reduceIte]
    by_cases hk1 : k = 1
    · subst hk1
      have hp2 : p ≠ 2 := fun h => h21 ⟨h, rfl⟩
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [maxDeg_congr (gl2RingEquiv (ZMod.ringEquivCongr (pow_one p)))]
      exact le_maxDeg_gl2_prime_odd hp hp2
    · exact le_maxDeg_gl2_prime_pow hp (by omega)

lemma psi_one : OMA.S_oeis_a065558.psi 1 = 1 := by
  simp [OMA.S_oeis_a065558.psi]

lemma psi_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    OMA.S_oeis_a065558.psi (p ^ k) = ((p ^ (k - 1) * (p + 1) : ℕ) : ℚ) := by
  simp only [OMA.S_oeis_a065558.psi, Nat.primeFactors_pow _ (by omega : k ≠ 0),
    hp.primeFactors, Finset.prod_singleton]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpk : (p ^ k : ℚ) = (p ^ (k - 1) : ℚ) * (p : ℚ) := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  push_cast
  rw [hpk]
  field_simp [hp0]

lemma psi_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    OMA.S_oeis_a065558.psi (m * n) = OMA.S_oeis_a065558.psi m * OMA.S_oeis_a065558.psi n := by
  simp only [OMA.S_oeis_a065558.psi]
  rw [Nat.primeFactors_mul (by omega) (by omega),
    Finset.prod_union hcop.disjoint_primeFactors]
  push_cast; ring

lemma a_odd_eq_psi : ∀ m : ℕ, 1 ≤ m → Odd m →
    (OMA.S_oeis_a065558.a m : ℚ) = OMA.S_oeis_a065558.psi m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hodd
    by_cases hm1 : m = 1
    · subst hm1; rw [a_one, psi_one]; simp
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd
        obtain ⟨r, hr⟩ := hodd
        omega
      let k := m.factorization p
      have hk : 1 ≤ k := by
        have hpos : 0 < m.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
        omega
      let q := m / p ^ k
      have hm_eq : p ^ k * q = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have hcop_p : Nat.Coprime p q := Nat.coprime_ordCompl hp (by omega)
      have hcop : Nat.Coprime (p ^ k) q := hcop_p.pow_left k
      have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        rw [h0, mul_zero] at hm_eq; omega
      have hq_lt : q < m := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc q = 1 * q := (one_mul q).symm
          _ < p ^ k * q := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = m := hm_eq
      have hq_odd : Odd q := by
        rw [Nat.odd_iff]
        by_contra hne
        have heven : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        have hm_even : 2 ∣ m := by rw [← hm_eq]; exact dvd_mul_of_dvd_right heven _
        obtain ⟨r, hr⟩ := hodd
        omega
      rw [← hm_eq, a_mul_of_coprime (pow_pos hp.pos k) hq_pos hcop,
        psi_mul_of_coprime (pow_pos hp.pos k) hq_pos hcop,
        a_prime_pow hp hk, if_neg (fun h => hp2 h.1),
        Nat.cast_mul, ih q hq_lt hq_pos hq_odd, psi_prime_pow hp hk]

end A065558Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a065558.main := by
  intro n hn
  let e := n.factorization 2
  let m := n / 2 ^ e
  have hn_eq : 2 ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop2 : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    rw [h0, mul_zero] at hn_eq; omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2dvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop2) h2dvd
  have h2n : 2 * n = 2 ^ (e + 1) * m := by
    rw [← hn_eq, pow_succ']; ring
  rw [h2n, A065558Proof.a_mul_of_coprime (pow_pos (by norm_num : 0 < 2) _) hm_pos (hcop2.pow_left _),
    Nat.cast_mul, A065558Proof.a_odd_eq_psi m hm_pos hm_odd]
  by_cases he0 : e = 0
  · have hm_eq_n : m = n := by simpa [he0] using hn_eq
    rw [he0, zero_add, A065558Proof.a_prime_pow Nat.prime_two (le_refl 1), if_pos ⟨rfl, rfl⟩, hm_eq_n]
    norm_num
  · have he1 : 1 ≤ e := by omega
    rw [A065558Proof.a_prime_pow Nat.prime_two (by omega), if_neg (by omega), Nat.add_sub_cancel]
    rw [← hn_eq, A065558Proof.psi_mul_of_coprime (pow_pos (by norm_num : 0 < 2) _) hm_pos (hcop2.pow_left _),
      A065558Proof.psi_prime_pow Nat.prime_two he1]
    have h2e : (2 : ℚ) ^ e = 2 * (2 : ℚ) ^ (e - 1) := by
      rw [← pow_succ']; congr 1; omega
    push_cast
    rw [h2e]
    ring
