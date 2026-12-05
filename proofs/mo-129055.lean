import OMAStatements.S_mo_129055
import Mathlib

/-!
# Disproof of MathOverflow #129055

We disprove the inequality `m(G) ≤ |N| * m(G / N)` from MathOverflow #129055 using the dihedral
group `G = DihedralGroup 15` of order `30` and its cyclic normal subgroup `N ≅ C_3` of order `3`
(the kernel of the canonical quotient map `DihedralGroup 15 →* DihedralGroup 5`).

Note that `N` is even cyclic of prime order, so this counterexample refutes both the general
conjecture and the cyclic-`N` case noted in the question.

## Proof outline

1. **Isomorphism invariance:** If `e : G₁ ≃* G₂`, then `maxIrredCharMult G₁ = maxIrredCharMult G₂`.
2. **Quotient setup:** Define the surjective homomorphism `proj : DihedralGroup 15 →* DihedralGroup 5`
   reducing the `ZMod 15` index modulo `5`. Its kernel `N = proj.ker` is normal of order
   `Nat.card N = 3`, with `DihedralGroup 15 ⧸ N ≃* DihedralGroup 5`.
3. **Classification of `Irr(DihedralGroup n)` for odd `n`:** For any irreducible complex
   representation `ρ` of `DihedralGroup n` (`n` odd), `ρ (r 1)` has an eigenvector `v ≠ 0` with
   eigenvalue `ω` (`ω ^ n = 1`). The span of `{v, ρ (sr 0) v}` is a nonzero subrepresentation and
   hence equals the whole space.
   - If `ρ (sr 0) v ∈ ℂ ∙ v`, then `dim = 1`, `ω = 1`, and `ρ.character` is one of the `2` linear
     characters `r j ↦ 1, sr j ↦ ±1`.
   - Otherwise `{v, ρ (sr 0) v}` is a basis of size `2`, `ω ≠ 1`, and `ρ.character` sends
     `r j ↦ ω ^ j.val + ω⁻¹ ^ j.val` and `sr j ↦ 0`.
4. **Upper bound `m(DihedralGroup 5) ≤ 2`:** Since `deg2Char 5 (ω⁻¹) = deg2Char 5 ω`, the four
   nontrivial 5th roots of unity yield at most `2` distinct degree-2 characters, and there are at
   most `2` degree-1 characters and `0` characters of any other degree. Hence
   `maxIrredCharMult (DihedralGroup 5) ≤ 2`.
5. **Lower bound `m(DihedralGroup 15) ≥ 7`:** For `k = 1, ..., 7` and `ζ = exp (2πi / 15)`, we
   construct explicit irreducible 2-dimensional representations `ρ_k` with characters
   `deg2Char 15 (ζ ^ k)`. Their values at `r 1` have strictly decreasing real parts
   `2 cos (2πk / 15)`, so all `7` characters are pairwise distinct of degree `2`. Together with
   the finiteness from step 3, this gives `7 ≤ maxIrredCharMult (DihedralGroup 15)`.
6. **Contradiction:** `7 ≤ maxIrredCharMult (DihedralGroup 15) ≤ 3 * 2 = 6`, absurd.
-/

namespace OMA.P_mo_129055

open OMA.S_mo_129055

section IsomorphismInvariance

private lemma isIrredChar_comp_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {χ : G₂ → ℂ} (hχ : IsIrredChar G₂ χ) :
    IsIrredChar G₁ (χ ∘ e) := by
  rcases hχ with ⟨V, _, _, _, ρ, hρ, rfl⟩
  let ρ' : Representation ℂ G₁ V := ρ.comp e.toMonoidHom
  refine ⟨V, inferInstance, inferInstance, inferInstance, ρ', ?_, rfl⟩
  let iso : Subrepresentation ρ' ≃o Subrepresentation ρ :=
    { toFun := fun W =>
        ⟨W.toSubmodule, fun g v hv => by
          have h := W.apply_mem_toSubmodule (e.symm g) hv
          simpa [ρ'] using h⟩
      invFun := fun W =>
        ⟨W.toSubmodule, fun g v hv => W.apply_mem_toSubmodule (e g) hv⟩
      left_inv := fun W => by ext; rfl
      right_inv := fun W => by ext; rfl
      map_rel_iff' := Iff.rfl }
  exact (OrderIso.isSimpleOrder_iff iso).mpr hρ

private lemma irredCharMult_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (d : ℕ) :
    irredCharMult G₁ d = irredCharMult G₂ d := by
  unfold irredCharMult
  let f : (G₁ → ℂ) ≃ (G₂ → ℂ) :=
    { toFun := fun χ => χ ∘ e.symm
      invFun := fun χ => χ ∘ e
      left_inv := fun χ => by ext g; simp
      right_inv := fun χ => by ext g; simp }
  have himg : f '' {χ : G₁ → ℂ | IsIrredChar G₁ χ ∧ χ 1 = (d : ℂ)} =
      {χ : G₂ → ℂ | IsIrredChar G₂ χ ∧ χ 1 = (d : ℂ)} := by
    ext χ
    constructor
    · rintro ⟨ψ, ⟨hψ, hdeg⟩, rfl⟩
      refine ⟨isIrredChar_comp_mulEquiv e.symm hψ, ?_⟩
      simpa [f] using hdeg
    · rintro ⟨hχ, hdeg⟩
      refine ⟨χ ∘ e, ⟨isIrredChar_comp_mulEquiv e hχ, ?_⟩, ?_⟩
      · simpa using hdeg
      · ext g; simp [f]
  rw [← himg, Set.ncard_image_of_injective _ f.injective]

private lemma maxIrredCharMult_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) :
    maxIrredCharMult G₁ = maxIrredCharMult G₂ := by
  unfold maxIrredCharMult
  congr 1
  ext n
  simp [irredCharMult_congr e]

end IsomorphismInvariance

section QuotientSetup

private def projHom : DihedralGroup 15 →* DihedralGroup 5 where
  toFun
    | .r i => .r (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) i)
    | .sr i => .sr (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) i)
  map_one' := by
    change DihedralGroup.r (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) 0) = DihedralGroup.r 0
    simp
  map_mul' := by
    rintro (a | a) (b | b) <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr]

private lemma projHom_surjective : Function.Surjective projHom := by
  rintro (j | j)
  · refine ⟨DihedralGroup.r (j.val : ZMod 15), ?_⟩
    change DihedralGroup.r (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) (j.val : ZMod 15)) =
      DihedralGroup.r j
    rw [map_natCast, ZMod.natCast_zmod_val]
  · refine ⟨DihedralGroup.sr (j.val : ZMod 15), ?_⟩
    change DihedralGroup.sr (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) (j.val : ZMod 15)) =
      DihedralGroup.sr j
    rw [map_natCast, ZMod.natCast_zmod_val]

private def kerN : Subgroup (DihedralGroup 15) := projHom.ker

private instance kerN_normal : kerN.Normal := projHom.normal_ker

private noncomputable def quotientKerNEquiv :
    (DihedralGroup 15 ⧸ kerN) ≃* DihedralGroup 5 :=
  QuotientGroup.quotientKerEquivOfSurjective projHom projHom_surjective

private lemma natCard_kerN : Nat.card kerN = 3 := by
  have hlag := Subgroup.card_mul_index kerN
  have hidx : kerN.index = Nat.card (DihedralGroup 15 ⧸ kerN) := rfl
  have hquot : Nat.card (DihedralGroup 15 ⧸ kerN) = Nat.card (DihedralGroup 5) :=
    Nat.card_congr quotientKerNEquiv.toEquiv
  have h15 : Nat.card (DihedralGroup 15) = 30 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have h5 : Nat.card (DihedralGroup 5) = 10 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  rw [hidx, hquot, h5, h15] at hlag
  omega

end QuotientSetup

section DihedralClassification

private def linChar (n : ℕ) (c : ℂ) : DihedralGroup n → ℂ
  | .r _ => 1
  | .sr _ => c

private noncomputable def deg2Char (n : ℕ) (ω : ℂ) : DihedralGroup n → ℂ
  | .r j => ω ^ j.val + ω⁻¹ ^ j.val
  | .sr _ => 0

private lemma linChar_one (n : ℕ) (c : ℂ) : linChar n c 1 = 1 := rfl

private lemma deg2Char_one (n : ℕ) [NeZero n] (ω : ℂ) : deg2Char n ω 1 = 2 := by
  change ω ^ (0 : ZMod n).val + ω⁻¹ ^ (0 : ZMod n).val = 2
  simp [one_add_one_eq_two]

private lemma deg2Char_inv (n : ℕ) (ω : ℂ) : deg2Char n ω⁻¹ = deg2Char n ω := by
  ext g
  cases g with
  | r j => simp [deg2Char, add_comm]
  | sr j => rfl

private lemma pow_zmod_add {n : ℕ} [NeZero n] {ω : ℂ} (hω : ω ^ n = 1) (i j : ZMod n) :
    ω ^ (i + j).val = ω ^ i.val * ω ^ j.val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv : i.val + j.val = (i.val + j.val) % n + n * ((i.val + j.val) / n) :=
    (Nat.mod_add_div (i.val + j.val) n).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hω, one_pow, mul_one]

private lemma pow_zmod_sub {n : ℕ} [NeZero n] {ω : ℂ} (hω : ω ^ n = 1) (i j : ZMod n) :
    ω ^ (i - j).val = ω ^ i.val * ω⁻¹ ^ j.val := by
  have hω0 : ω ≠ 0 := by
    intro h0
    have hn : n ≠ 0 := NeZero.ne n
    rw [h0, zero_pow hn] at hω
    exact zero_ne_one hω
  have h := pow_zmod_add hω (i - j) j
  rw [sub_add_cancel] at h
  have hmul : ω ^ (i - j).val * ω ^ j.val * ω⁻¹ ^ j.val = ω ^ i.val * ω⁻¹ ^ j.val :=
    congrArg (· * ω⁻¹ ^ j.val) h.symm
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hω0, one_pow, mul_one] at hmul
  exact hmul

private lemma dihedral_irredChar_classify {n : ℕ} [NeZero n] (hn_odd : Odd n)
    {χ : DihedralGroup n → ℂ} (hχ : IsIrredChar (DihedralGroup n) χ) :
    (χ = linChar n 1 ∨ χ = linChar n (-1)) ∨
    (∃ ω : ℂ, ω ^ n = 1 ∧ ω ≠ 1 ∧ χ = deg2Char n ω) := by
  rcases hχ with ⟨V, _, _, _, ρ, hρ, rfl⟩
  -- V is nontrivial because Subrepresentation ρ is a simple order (⊥ ≠ ⊤).
  have hV_nontriv : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hbot_top : (⊥ : Subrepresentation ρ) = ⊤ := by
      ext x
      simp [Subsingleton.elim x 0]
    exact hρ.bot_ne_top hbot_top
  -- Since ℂ is algebraically closed, ρ (r 1) has an eigenvalue ω and eigenvector v ≠ 0.
  obtain ⟨ω, hω_ev⟩ := Module.End.exists_eigenvalue (ρ (DihedralGroup.r 1))
  obtain ⟨v, hv_eq, hv_ne⟩ := hω_ev.exists_hasEigenvector
  have hr1_v : ρ (DihedralGroup.r 1) v = ω • v := Module.End.mem_eigenspace_iff.mp hv_eq
  -- Action of r (k : ZMod n) on v
  have hrk_v : ∀ k : ℕ, ρ (DihedralGroup.r (k : ZMod n)) v = ω ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : DihedralGroup.r ((k + 1 : ℕ) : ZMod n) =
          DihedralGroup.r 1 * DihedralGroup.r (k : ZMod n) := by
        simp [DihedralGroup.r_mul_r, add_comm]
      rw [hmul, map_mul, Module.End.mul_apply, ih, map_smul, hr1_v, smul_smul, pow_succ]
  -- Hence ω ^ n = 1 and ω ≠ 0
  have hω_pow : ω ^ n = 1 := by
    have h := hrk_v n
    rw [ZMod.natCast_self, DihedralGroup.r_zero, map_one, Module.End.one_apply] at h
    have hsub : (ω ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
  have hω_ne0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (NeZero.ne n)] at hω_pow
    exact zero_ne_one hω_pow
  -- Action of r (-1) and r (-(k : ZMod n)) on v
  have hr_neg1_v : ρ (DihedralGroup.r (-1)) v = ω⁻¹ • v := by
    have h2 : ρ (DihedralGroup.r (-1)) (ρ (DihedralGroup.r 1) v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, DihedralGroup.r_mul_r, neg_add_cancel,
        DihedralGroup.r_zero, map_one, Module.End.one_apply]
    rw [hr1_v, map_smul] at h2
    have h3 := congrArg (ω⁻¹ • ·) h2
    rw [smul_smul, inv_mul_cancel₀ hω_ne0, one_smul] at h3
    exact h3
  have hr_negk_v : ∀ k : ℕ, ρ (DihedralGroup.r (-(k : ZMod n))) v = ω⁻¹ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : DihedralGroup.r (-((k + 1 : ℕ) : ZMod n)) =
          DihedralGroup.r (-1) * DihedralGroup.r (-(k : ZMod n)) := by
        simp [DihedralGroup.r_mul_r, add_comm]
      rw [hmul, map_mul, Module.End.mul_apply, ih, map_smul, hr_neg1_v, smul_smul, pow_succ]
  -- Define w = ρ (sr 0) v and compute the action on v and w
  set w : V := ρ (DihedralGroup.sr 0) v with hw_def
  have hsr0_w : ρ (DihedralGroup.sr 0) w = v := by
    rw [hw_def, ← Module.End.mul_apply, ← map_mul, DihedralGroup.sr_mul_sr, sub_self,
      DihedralGroup.r_zero, map_one, Module.End.one_apply]
  have hrj_v : ∀ j : ZMod n, ρ (DihedralGroup.r j) v = ω ^ j.val • v := by
    intro j
    simpa [ZMod.natCast_zmod_val] using hrk_v j.val
  have hrj_w : ∀ j : ZMod n, ρ (DihedralGroup.r j) w = ω⁻¹ ^ j.val • w := by
    intro j
    have hmul : DihedralGroup.r j * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r (-(j.val : ZMod n)) := by
      simp [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    rw [hw_def, ← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply,
      hr_negk_v j.val, map_smul]
  have hsrj_v : ∀ j : ZMod n, ρ (DihedralGroup.sr j) v = ω ^ j.val • w := by
    intro j
    have hmul : DihedralGroup.sr j = DihedralGroup.sr 0 * DihedralGroup.r j := by
      simp [DihedralGroup.sr_mul_r]
    rw [hmul, map_mul, Module.End.mul_apply, hrj_v j, map_smul]
  have hsrj_w : ∀ j : ZMod n, ρ (DihedralGroup.sr j) w = ω⁻¹ ^ j.val • v := by
    intro j
    have hmul : DihedralGroup.sr j * DihedralGroup.sr 0 = DihedralGroup.r (-(j.val : ZMod n)) := by
      simp [DihedralGroup.sr_mul_sr]
    rw [hw_def, ← Module.End.mul_apply, ← map_mul, hmul, hr_negk_v j.val]
  -- W = span {v, w} is a nonzero subrepresentation, hence W = ⊤
  let W : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ ({v, w} : Set V)
      apply_mem_toSubmodule := by
        intro g x hx
        have hvW : v ∈ Submodule.span ℂ ({v, w} : Set V) := Submodule.subset_span (by simp)
        have hwW : w ∈ Submodule.span ℂ ({v, w} : Set V) := Submodule.subset_span (by simp)
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
          (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
        rintro y (rfl | rfl)
        · cases g with
          | r j => rw [hrj_v j]; exact Submodule.smul_mem _ _ hvW
          | sr j => rw [hsrj_v j]; exact Submodule.smul_mem _ _ hwW
        · cases g with
          | r j => rw [hrj_w j]; exact Submodule.smul_mem _ _ hwW
          | sr j => rw [hsrj_w j]; exact Submodule.smul_mem _ _ hvW }
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hvW : v ∈ W := Submodule.subset_span (by simp)
    rw [hbot] at hvW
    have hv0 : v = 0 := (Submodule.mem_bot ℂ).mp hvW
    exact hv_ne hv0
  have hW_top : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW_ne_bot
  have hspan_top : Submodule.span ℂ ({v, w} : Set V) = ⊤ :=
    congrArg Subrepresentation.toSubmodule hW_top
  -- Split on whether w is a scalar multiple of v
  by_cases hdep : ∃ c : ℂ, w = c • v
  · left
    rcases hdep with ⟨c, hwc⟩
    have hc2 : c ^ 2 = 1 := by
      have h := hsr0_w
      rw [hwc, map_smul, ← hw_def, hwc, smul_smul, ← sq] at h
      have hsub : (c ^ 2 - 1) • v = 0 := by rw [sub_smul, one_smul, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
    have hc_pm : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc2
    have hc_ne0 : c ≠ 0 := by rcases hc_pm with rfl | rfl <;> norm_num
    have hω_inv : ω⁻¹ = ω := by
      have h1 : ρ (DihedralGroup.r 1) w = ω⁻¹ • w := by
        have hmul : DihedralGroup.r (1 : ZMod n) * DihedralGroup.sr 0 =
            DihedralGroup.sr 0 * DihedralGroup.r (-1) := by
          simp [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
        rw [hw_def, ← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply,
          hr_neg1_v, map_smul]
      rw [hwc, map_smul, hr1_v, smul_smul, smul_smul] at h1
      have hsub : (c * ω - ω⁻¹ * c) • v = 0 := by rw [sub_smul, h1, sub_self]
      have heq : c * ω = ω⁻¹ * c := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
      rw [mul_comm ω⁻¹ c] at heq
      exact (mul_left_cancel₀ hc_ne0 heq).symm
    have hω2 : ω ^ 2 = 1 := by
      calc ω ^ 2 = ω * ω := sq ω
        _ = ω * ω⁻¹ := by rw [hω_inv]
        _ = 1 := mul_inv_cancel₀ hω_ne0
    have hω1 : ω = 1 := by
      rcases hn_odd with ⟨m, rfl⟩
      rw [pow_add, pow_mul, hω2, one_pow, one_mul, pow_one] at hω_pow
      exact hω_pow
    -- V is spanned by {v}, so finrank ℂ V = 1
    have hspan_v : Submodule.span ℂ ({v} : Set V) = ⊤ := by
      rw [eq_top_iff, ← hspan_top, Submodule.span_le]
      rintro y (hy | hy)
      · rw [hy]; exact Submodule.subset_span (Set.mem_singleton v)
      · rw [hy, hwc]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))
    have hfinrank1 : Module.finrank ℂ V = 1 := by
      rw [← finrank_top, ← hspan_v, finrank_span_singleton hv_ne]
    have hchar_eq : ρ.character = linChar n c := by
      ext g
      cases g with
      | r j =>
        have hmap : ρ (DihedralGroup.r j) = LinearMap.id := by
          ext x
          have hx : x ∈ Submodule.span ℂ ({v} : Set V) := hspan_v ▸ Submodule.mem_top
          rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
          rw [map_smul, hrj_v j, hω1, one_pow, one_smul, LinearMap.id_apply]
        simp [Representation.character, hmap, hfinrank1, linChar]
      | sr j =>
        have hmap : ρ (DihedralGroup.sr j) = c • LinearMap.id := by
          ext x
          have hx : x ∈ Submodule.span ℂ ({v} : Set V) := hspan_v ▸ Submodule.mem_top
          rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
          rw [map_smul, hsrj_v j, hω1, one_pow, one_smul, hwc, smul_comm,
            LinearMap.smul_apply, LinearMap.id_apply]
        simp [Representation.character, hmap, hfinrank1, linChar]
    rcases hc_pm with rfl | rfl
    · exact Or.inl hchar_eq
    · exact Or.inr hchar_eq
  · right
    -- {v, w} is linearly independent and spans V, forming a basis of size 2
    have hli : LinearIndependent ℂ ![v, w] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hsum : a 0 • v + a 1 • w = 0 := by simpa [Fin.sum_univ_two] using ha
      have ha1 : a 1 = 0 := by
        by_contra h1
        apply hdep
        refine ⟨-(a 1)⁻¹ * a 0, ?_⟩
        have h2 : a 1 • w = -(a 0 • v) := eq_neg_of_add_eq_zero_right hsum
        have h3 := congrArg ((a 1)⁻¹ • ·) h2
        rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul, ← neg_smul] at h3
        simpa [neg_mul] using h3
      have ha0 : a 0 = 0 := by
        rw [ha1, zero_smul, add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right hv_ne
      fin_cases i <;> assumption
    have hrange : Set.range ![v, w] = ({v, w} : Set V) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    let b : Module.Basis (Fin 2) ℂ V :=
      Module.Basis.mk hli (by rw [hrange, hspan_top])
    have hb0 : b 0 = v := by simp [b]
    have hb1 : b 1 = w := by simp [b]
    -- Show ω ≠ 1 (otherwise v + w spans a 1D subrepresentation)
    have hω_ne1 : ω ≠ 1 := by
      intro hω1
      let u : V := v + w
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hcoef := Fintype.linearIndependent_iff.mp hli ![1, 1]
          (by simpa [Fin.sum_univ_two, u] using hu0) 0
        exact one_ne_zero hcoef
      let U : Subrepresentation ρ :=
        { toSubmodule := Submodule.span ℂ ({u} : Set V)
          apply_mem_toSubmodule := by
            intro g x hx
            rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
            rw [map_smul]
            refine Submodule.smul_mem _ a ?_
            have hgu : ρ g u = u := by
              cases g with
              | r j => simp [u, hrj_v j, hrj_w j, hω1]
              | sr j => simp [u, hsrj_v j, hsrj_w j, hω1, add_comm]
            rw [hgu]
            exact Submodule.subset_span (Set.mem_singleton u) }
      have hU_ne_bot : U ≠ ⊥ := by
        intro hbot
        have huU : u ∈ U := Submodule.subset_span (Set.mem_singleton u)
        rw [hbot] at huU
        have hu0 : u = 0 := (Submodule.mem_bot ℂ).mp huU
        exact hu_ne hu0
      have hU_top : U = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top U).resolve_left hU_ne_bot
      have hvU : v ∈ Submodule.span ℂ ({u} : Set V) := by
        have hv' : v ∈ U := hU_top ▸ Submodule.mem_top
        exact hv'
      rcases Submodule.mem_span_singleton.mp hvU with ⟨t, ht⟩
      have hlin : (t - 1) • v + t • w = 0 := by
        rw [sub_smul, one_smul, add_comm, ← add_sub_assoc, add_comm (t • w), ← smul_add,
          show v + w = u from rfl, ht, sub_self]
      have h0 := Fintype.linearIndependent_iff.mp hli ![t - 1, t]
        (by simpa [Fin.sum_univ_two] using hlin) 0
      have h1 := Fintype.linearIndependent_iff.mp hli ![t - 1, t]
        (by simpa [Fin.sum_univ_two] using hlin) 1
      simp at h0 h1
      rw [h1] at h0
      norm_num at h0
    -- Compute ρ.character using basis b
    refine ⟨ω, hω_pow, hω_ne1, ?_⟩
    ext g
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace_fin_two]
    simp only [LinearMap.toMatrix_apply]
    cases g with
    | r j =>
      rw [hb0, hb1, hrj_v j, hrj_w j, ← hb0, ← hb1]
      simp [deg2Char]
    | sr j =>
      rw [hb0, hb1, hsrj_v j, hsrj_w j, ← hb0, ← hb1]
      simp [deg2Char]

end DihedralClassification

section UpperBoundD10

private noncomputable def ζ5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma isPrimitiveRoot_ζ5 : IsPrimitiveRoot ζ5 5 :=
  Complex.isPrimitiveRoot_exp 5 (by decide)

private lemma deg2Char5_mem_pair {ω : ℂ} (hω5 : ω ^ 5 = 1) (hω1 : ω ≠ 1) :
    deg2Char 5 ω = deg2Char 5 ζ5 ∨ deg2Char 5 ω = deg2Char 5 (ζ5 ^ 2) := by
  obtain ⟨k, hk5, rfl⟩ := isPrimitiveRoot_ζ5.eq_pow_of_pow_eq_one hω5
  interval_cases k
  · simp at hω1
  · left; simp
  · right; rfl
  · right
    have hinv : ζ5 ^ 3 = (ζ5 ^ 2)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add]
      exact isPrimitiveRoot_ζ5.pow_eq_one
    rw [hinv, deg2Char_inv]
  · left
    have hinv : ζ5 ^ 4 = ζ5⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ]
      exact isPrimitiveRoot_ζ5.pow_eq_one
    rw [hinv, deg2Char_inv]

private lemma irredCharMult_D10_le_two (d : ℕ) : irredCharMult (DihedralGroup 5) d ≤ 2 := by
  unfold irredCharMult
  by_cases hd1 : d = 1
  · subst hd1
    simp only [Nat.cast_one]
    have hsub : {χ : DihedralGroup 5 → ℂ | IsIrredChar (DihedralGroup 5) χ ∧ χ 1 = (1 : ℂ)} ⊆
        ({linChar 5 1, linChar 5 (-1)} : Set (DihedralGroup 5 → ℂ)) := by
      rintro χ ⟨hχ, hdeg⟩
      rcases dihedral_irredChar_classify (n := 5) (by decide) hχ with (rfl | rfl) | ⟨ω, _, _, rfl⟩
      · simp
      · simp
      · rw [deg2Char_one] at hdeg
        norm_num at hdeg
    calc Set.ncard {χ : DihedralGroup 5 → ℂ | IsIrredChar (DihedralGroup 5) χ ∧ χ 1 = (1 : ℂ)}
        ≤ Set.ncard ({linChar 5 1, linChar 5 (-1)} : Set (DihedralGroup 5 → ℂ)) :=
          Set.ncard_le_ncard hsub (by simp)
      _ ≤ 2 := by
          calc Set.ncard ({linChar 5 1, linChar 5 (-1)} : Set (DihedralGroup 5 → ℂ))
              ≤ Set.ncard ({linChar 5 (-1)} : Set (DihedralGroup 5 → ℂ)) + 1 :=
                Set.ncard_insert_le _ _
            _ = 2 := by simp
  · by_cases hd2 : d = 2
    · subst hd2
      simp only [Nat.cast_ofNat]
      have hsub : {χ : DihedralGroup 5 → ℂ | IsIrredChar (DihedralGroup 5) χ ∧ χ 1 = (2 : ℂ)} ⊆
          ({deg2Char 5 ζ5, deg2Char 5 (ζ5 ^ 2)} : Set (DihedralGroup 5 → ℂ)) := by
        rintro χ ⟨hχ, hdeg⟩
        rcases dihedral_irredChar_classify (n := 5) (by decide) hχ with
          (rfl | rfl) | ⟨ω, hω5, hω1, rfl⟩
        · rw [linChar_one] at hdeg; norm_num at hdeg
        · rw [linChar_one] at hdeg; norm_num at hdeg
        · rcases deg2Char5_mem_pair hω5 hω1 with h | h <;> simp [h]
      calc Set.ncard {χ : DihedralGroup 5 → ℂ | IsIrredChar (DihedralGroup 5) χ ∧ χ 1 = (2 : ℂ)}
          ≤ Set.ncard ({deg2Char 5 ζ5, deg2Char 5 (ζ5 ^ 2)} : Set (DihedralGroup 5 → ℂ)) :=
            Set.ncard_le_ncard hsub (by simp)
        _ ≤ 2 := by
            calc Set.ncard ({deg2Char 5 ζ5, deg2Char 5 (ζ5 ^ 2)} : Set (DihedralGroup 5 → ℂ))
                ≤ Set.ncard ({deg2Char 5 (ζ5 ^ 2)} : Set (DihedralGroup 5 → ℂ)) + 1 :=
                  Set.ncard_insert_le _ _
              _ = 2 := by simp
    · have hempty :
          {χ : DihedralGroup 5 → ℂ | IsIrredChar (DihedralGroup 5) χ ∧ χ 1 = (d : ℂ)} = ∅ := by
        ext χ
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hχ, hdeg⟩
        rcases dihedral_irredChar_classify (n := 5) (by decide) hχ with (rfl | rfl) | ⟨ω, _, _, rfl⟩
        · rw [linChar_one] at hdeg
          have : d = 1 := by exact_mod_cast hdeg.symm
          exact hd1 this
        · rw [linChar_one] at hdeg
          have : d = 1 := by exact_mod_cast hdeg.symm
          exact hd1 this
        · rw [deg2Char_one] at hdeg
          have : d = 2 := by exact_mod_cast hdeg.symm
          exact hd2 this
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_le 2

private lemma maxIrredCharMult_D10_le_two : maxIrredCharMult (DihedralGroup 5) ≤ 2 := by
  unfold maxIrredCharMult
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨d, rfl⟩
  exact irredCharMult_D10_le_two d

end UpperBoundD10

section LowerBoundD30

private noncomputable def ζ15 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 15)

private lemma isPrimitiveRoot_ζ15 : IsPrimitiveRoot ζ15 15 :=
  Complex.isPrimitiveRoot_exp 15 (by decide)

/-- Explicit 2-dimensional complex representation of `DihedralGroup 15` attached to a 15th root
of unity `ω`. -/
private noncomputable def repD30 (ω : ℂ) (hω : ω ^ 15 = 1) :
    Representation ℂ (DihedralGroup 15) (Fin 2 → ℂ) where
  toFun
    | .r j =>
        { toFun := fun v => ![ω ^ j.val * v 0, ω⁻¹ ^ j.val * v 1]
          map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] }
    | .sr j =>
        { toFun := fun v => ![ω⁻¹ ^ j.val * v 1, ω ^ j.val * v 0]
          map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_one' := by
    rw [DihedralGroup.one_def]
    ext v i
    fin_cases i <;> simp
  map_mul' := by
    have hω_inv : (ω⁻¹) ^ 15 = 1 := by rw [inv_pow, hω, inv_one]
    rintro (a | a) (b | b) <;> ext v i <;> fin_cases i <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, pow_zmod_add hω, pow_zmod_add hω_inv,
        pow_zmod_sub hω, pow_zmod_sub hω_inv] <;> ring

private lemma repD30_isIrreducible {ω : ℂ} (hω : ω ^ 15 = 1) (hω2 : ω ≠ ω⁻¹) :
    (repD30 ω hω).IsIrreducible := by
  have hdiff : ω - ω⁻¹ ≠ 0 := sub_ne_zero.mpr hω2
  have hbot_ne_top : (⊥ : Subrepresentation (repD30 ω hω)) ≠ ⊤ := by
    intro hbt
    have h0 : (![1, 0] : Fin 2 → ℂ) ∈ (⊤ : Subrepresentation (repD30 ω hω)) := trivial
    rw [← hbt] at h0
    have h1 : (![1, 0] : Fin 2 → ℂ) = 0 := (Submodule.mem_bot ℂ).mp h0
    exact one_ne_zero (congrFun h1 0)
  have : Nontrivial (Subrepresentation (repD30 ω hω)) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine ⟨fun W => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext x
      change x ∈ W.toSubmodule ↔ x ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ))
      rw [Submodule.mem_bot]
      exact ⟨fun hx => hall x hx, fun hx => hx ▸ Submodule.zero_mem W.toSubmodule⟩
    obtain ⟨v, hvW, hv_ne⟩ := hex
    have hrv : repD30 ω hω (DihedralGroup.r 1) v ∈ W := W.apply_mem_toSubmodule _ hvW
    have hval1 : (1 : ZMod 15).val = 1 := by decide
    have hrv_eq : repD30 ω hω (DihedralGroup.r 1) v = ![ω * v 0, ω⁻¹ * v 1] := by
      ext i; fin_cases i <;> simp [repD30, hval1]
    have h1 : ![(ω - ω⁻¹) * v 0, 0] ∈ W := by
      have hmem := W.toSubmodule.sub_mem hrv (W.toSubmodule.smul_mem ω⁻¹ hvW)
      have heq : repD30 ω hω (DihedralGroup.r 1) v - ω⁻¹ • v = ![(ω - ω⁻¹) * v 0, 0] := by
        rw [hrv_eq]
        ext i
        fin_cases i
        · simp; ring
        · simp
      rwa [heq] at hmem
    have h2 : ![0, (ω - ω⁻¹) * v 1] ∈ W := by
      have hmem := W.toSubmodule.sub_mem (W.toSubmodule.smul_mem ω hvW) hrv
      have heq : ω • v - repD30 ω hω (DihedralGroup.r 1) v = ![0, (ω - ω⁻¹) * v 1] := by
        rw [hrv_eq]
        ext i
        fin_cases i
        · simp
        · simp; ring
      rwa [heq] at hmem
    have hsr0_e0 : repD30 ω hω (DihedralGroup.sr 0) ![1, 0] = ![0, 1] := by
      ext i; fin_cases i <;> simp [repD30]
    have hsr0_e1 : repD30 ω hω (DihedralGroup.sr 0) ![0, 1] = ![1, 0] := by
      ext i; fin_cases i <;> simp [repD30]
    have he01 : ![1, 0] ∈ W ∧ ![0, 1] ∈ W := by
      by_cases hv0 : v 0 ≠ 0
      · have he0 : ![1, 0] ∈ W := by
          have hmem := W.toSubmodule.smul_mem (((ω - ω⁻¹) * v 0)⁻¹) h1
          have heq : (((ω - ω⁻¹) * v 0)⁻¹) • ![(ω - ω⁻¹) * v 0, 0] = ![1, 0] := by
            ext i; fin_cases i
            · simp only [Pi.smul_apply, smul_eq_mul]
              exact inv_mul_cancel₀ (mul_ne_zero hdiff hv0)
            · simp
          rwa [heq] at hmem
        have he1 : ![0, 1] ∈ W := hsr0_e0 ▸ W.apply_mem_toSubmodule _ he0
        exact ⟨he0, he1⟩
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := by
          intro h0
          apply hv_ne
          ext i; fin_cases i <;> assumption
        have he1 : ![0, 1] ∈ W := by
          have hmem := W.toSubmodule.smul_mem (((ω - ω⁻¹) * v 1)⁻¹) h2
          have heq : (((ω - ω⁻¹) * v 1)⁻¹) • ![0, (ω - ω⁻¹) * v 1] = ![0, 1] := by
            ext i; fin_cases i
            · simp
            · simp only [Pi.smul_apply, smul_eq_mul]
              exact inv_mul_cancel₀ (mul_ne_zero hdiff hv1)
          rwa [heq] at hmem
        have he0 : ![1, 0] ∈ W := hsr0_e1 ▸ W.apply_mem_toSubmodule _ he1
        exact ⟨he0, he1⟩
    ext x
    change x ∈ W.toSubmodule ↔ x ∈ (⊤ : Submodule ℂ (Fin 2 → ℂ))
    simp only [Submodule.mem_top, iff_true]
    have hx : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hx]
    exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ he01.1) (W.toSubmodule.smul_mem _ he01.2)

private lemma repD30_character {ω : ℂ} (hω : ω ^ 15 = 1) :
    (repD30 ω hω).character = deg2Char 15 ω := by
  ext g
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)),
    Matrix.trace_fin_two]
  cases g with
  | r j => simp [repD30, deg2Char]
  | sr j => simp [repD30, deg2Char]

private lemma isIrredChar_deg2Char15 (k : Fin 7) :
    IsIrredChar (DihedralGroup 15) (deg2Char 15 (ζ15 ^ (k.val + 1))) := by
  have hpow : (ζ15 ^ (k.val + 1)) ^ 15 = 1 := by
    rw [pow_right_comm, isPrimitiveRoot_ζ15.pow_eq_one, one_pow]
  have hne : ζ15 ^ (k.val + 1) ≠ (ζ15 ^ (k.val + 1))⁻¹ := by
    intro heq
    have hnz : ζ15 ^ (k.val + 1) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 15 ≠ 0)] at hpow
      exact zero_ne_one hpow
    have hsq : (ζ15 ^ (k.val + 1)) ^ 2 = 1 := by
      calc (ζ15 ^ (k.val + 1)) ^ 2
          = ζ15 ^ (k.val + 1) * ζ15 ^ (k.val + 1) := sq _
        _ = ζ15 ^ (k.val + 1) * (ζ15 ^ (k.val + 1))⁻¹ := by rw [← heq]
        _ = 1 := mul_inv_cancel₀ hnz
    rw [← pow_mul] at hsq
    have hdvd : 15 ∣ (k.val + 1) * 2 := (isPrimitiveRoot_ζ15.pow_eq_one_iff_dvd _).mp hsq
    have hlt : (k.val + 1) * 2 < 15 := by omega
    have hpos : 0 < (k.val + 1) * 2 := by omega
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
  exact ⟨Fin 2 → ℂ, inferInstance, inferInstance, inferInstance, repD30 _ hpow,
    repD30_isIrreducible hpow hne, (repD30_character hpow).symm⟩

private lemma deg2Char15_r1_re (k : Fin 7) :
    (deg2Char 15 (ζ15 ^ (k.val + 1)) (DihedralGroup.r 1)).re =
      2 * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / 15) := by
  have hval : (1 : ZMod 15).val = 1 := by decide
  simp only [deg2Char, hval, pow_one]
  set θ : ℝ := 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / 15 with hθ
  have hexp : ζ15 ^ (k.val + 1) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [ζ15, ← Complex.exp_nat_mul]
    congr 1
    simp only [hθ]
    push_cast
    ring
  rw [hexp, ← Complex.exp_neg]
  have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hneg, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg, two_mul]

private lemma deg2Char15_injective :
    Function.Injective (fun k : Fin 7 => deg2Char 15 (ζ15 ^ (k.val + 1))) := by
  intro k₁ k₂ heq
  have hre : (deg2Char 15 (ζ15 ^ (k₁.val + 1)) (DihedralGroup.r 1)).re =
      (deg2Char 15 (ζ15 ^ (k₂.val + 1)) (DihedralGroup.r 1)).re :=
    congrArg (fun χ => (χ (DihedralGroup.r 1)).re) heq
  rw [deg2Char15_r1_re, deg2Char15_r1_re] at hre
  have hcos : Real.cos (2 * Real.pi * ((k₁.val + 1 : ℕ) : ℝ) / 15) =
      Real.cos (2 * Real.pi * ((k₂.val + 1 : ℕ) : ℝ) / 15) := by linarith
  have hmem : ∀ k : Fin 7, 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / 15 ∈ Set.Icc 0 Real.pi := by
    intro k
    have hk_le : ((k.val + 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show k.val + 1 ≤ 7 by omega)
    have hk_ge : (0 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by positivity
    constructor
    · positivity
    · have hpi := Real.pi_pos
      nlinarith
  have hθ : 2 * Real.pi * ((k₁.val + 1 : ℕ) : ℝ) / 15 =
      2 * Real.pi * ((k₂.val + 1 : ℕ) : ℝ) / 15 :=
    Real.strictAntiOn_cos.injOn (hmem k₁) (hmem k₂) hcos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcast : ((k₁.val + 1 : ℕ) : ℝ) = ((k₂.val + 1 : ℕ) : ℝ) := by
    have h1 : 2 * Real.pi * ((k₁.val + 1 : ℕ) : ℝ) = 2 * Real.pi * ((k₂.val + 1 : ℕ) : ℝ) := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi_ne) h1
  have hnat : k₁.val + 1 = k₂.val + 1 := by exact_mod_cast hcast
  exact Fin.ext (by omega)

private lemma finite_isIrredChar_D30 :
    Set.Finite {χ : DihedralGroup 15 → ℂ | IsIrredChar (DihedralGroup 15) χ} := by
  let S : Set (DihedralGroup 15 → ℂ) :=
    {linChar 15 1, linChar 15 (-1)} ∪
      Set.range (fun k : Fin 15 => deg2Char 15 (ζ15 ^ k.val))
  have hS_fin : S.Finite :=
    (Set.toFinite _).union (Set.finite_range _)
  refine hS_fin.subset ?_
  intro χ hχ
  rcases dihedral_irredChar_classify (n := 15) (by decide) hχ with (rfl | rfl) | ⟨ω, hω15, _, rfl⟩
  · left; simp
  · left; simp
  · right
    obtain ⟨k, hk15, rfl⟩ := isPrimitiveRoot_ζ15.eq_pow_of_pow_eq_one hω15
    exact ⟨⟨k, hk15⟩, rfl⟩

private lemma seven_le_maxIrredCharMult_D30 :
    7 ≤ maxIrredCharMult (DihedralGroup 15) := by
  have hbdd : BddAbove (Set.range (irredCharMult (DihedralGroup 15))) := by
    refine ⟨Set.ncard {χ : DihedralGroup 15 → ℂ | IsIrredChar (DihedralGroup 15) χ}, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact Set.ncard_le_ncard (fun χ h => h.1) finite_isIrredChar_D30
  have h7_le : 7 ≤ irredCharMult (DihedralGroup 15) 2 := by
    unfold irredCharMult
    have hfin2 : Set.Finite {χ : DihedralGroup 15 → ℂ |
        IsIrredChar (DihedralGroup 15) χ ∧ χ 1 = (2 : ℂ)} :=
      finite_isIrredChar_D30.subset (fun χ h => h.1)
    have hsub : Set.range (fun k : Fin 7 => deg2Char 15 (ζ15 ^ (k.val + 1))) ⊆
        {χ : DihedralGroup 15 → ℂ | IsIrredChar (DihedralGroup 15) χ ∧ χ 1 = (2 : ℂ)} := by
      rintro _ ⟨k, rfl⟩
      exact ⟨isIrredChar_deg2Char15 k, deg2Char_one 15 _⟩
    calc 7 = Set.ncard (Set.univ : Set (Fin 7)) := by simp
      _ = Set.ncard ((fun k : Fin 7 => deg2Char 15 (ζ15 ^ (k.val + 1))) '' Set.univ) :=
          (Set.ncard_image_of_injective _ deg2Char15_injective).symm
      _ = Set.ncard (Set.range (fun k : Fin 7 => deg2Char 15 (ζ15 ^ (k.val + 1)))) := by
          rw [Set.image_univ]
      _ ≤ Set.ncard {χ : DihedralGroup 15 → ℂ |
            IsIrredChar (DihedralGroup 15) χ ∧ χ 1 = (2 : ℂ)} :=
          Set.ncard_le_ncard hsub hfin2
  exact le_trans h7_le (le_csSup hbdd ⟨2, rfl⟩)

end LowerBoundD30

end OMA.P_mo_129055

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129055.main) := by
  intro h
  have hineq := h (DihedralGroup 15) OMA.P_mo_129055.kerN
  have h7 := OMA.P_mo_129055.seven_le_maxIrredCharMult_D30
  have h3 := OMA.P_mo_129055.natCard_kerN
  have hquot : OMA.S_mo_129055.maxIrredCharMult (DihedralGroup 15 ⧸ OMA.P_mo_129055.kerN) =
      OMA.S_mo_129055.maxIrredCharMult (DihedralGroup 5) :=
    OMA.P_mo_129055.maxIrredCharMult_congr OMA.P_mo_129055.quotientKerNEquiv
  have h2 := OMA.P_mo_129055.maxIrredCharMult_D10_le_two
  rw [h3, hquot] at hineq
  omega
