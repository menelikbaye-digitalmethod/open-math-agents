import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4
import Mathlib

-- The two group growth lemmas below are from @olenzma's merged reduction
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2. The first-level finiteness hypotheses
-- suffice for both. We use the two limiting groups to state independent
-- Taylor bounds and the parity comparison.

open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1

/-- First-level descent gives finiteness of both sides of the Kummer sequence. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) ∧
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- The completed germ at the central point has the sign predicted by the dyadic descent groups. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.log 2 (Nat.card (E.Point ⧸ U) * Nat.card V)
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 1 ∧ u 1 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), (u * F) (2 - z) = (-1 : ℂ) ^ r * (u * F) z

/-- A lower bound for the order of vanishing, allowing an error of one. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.log 2 (Nat.card (E.Point ⧸ U) * Nat.card V)
    ∀ j : ℕ, j + 1 < r → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0

/-- An upper bound for the order when a nonzero derivative exists. -/
def H4 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∃ k : ℕ, iteratedDeriv k (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.log 2 (Nat.card (E.Point ⧸ U) * Nat.card V)
    ∃ j ≤ r + 1, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- Multiplication by pⁿ maps A[pⁿ⁺¹] onto A[p] ∩ pⁿA with kernel A[pⁿ].
The finite descending sequence of images attains its intersection. -/
theorem torsion_growth (A : Type*) [AddCommGroup A] (p : ℕ)
    (hfin : Finite {x : A // p • x = 0}) :
    let V := (nsmulAddMonoidHom (α := A) p).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := A) (p^n)).range
    let s := fun n : ℕ ↦ Nat.card {x : A // (p^n) • x = 0}
    (∀ n, 0 < s n) ∧ ∃ N, ∀ n ≥ N, s (n+1) = Nat.card V * s n := by
  let T (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).ker
  let K (n : ℕ) := (nsmulAddMonoidHom (α := A) p).ker ⊓
    (nsmulAddMonoidHom (α := A) (p^n)).range
  let g (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).comp (T (n+1)).subtype
  have hrange n : (g n).range = K n := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ⟨y.1, rfl⟩⟩
      change p • ((p^n) • y.val) = 0
      rw [← mul_smul, ← pow_succ']
      exact y.property
    · rintro ⟨hx, y, rfl⟩
      refine ⟨⟨y, ?_⟩, rfl⟩
      change p^(n+1) • y = 0
      rw [pow_succ', mul_smul]
      exact hx
  have hker (n : ℕ) : (g n).ker ≃ T n :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, by
        change p^(n+1) • x.val = 0
        rw [pow_succ', mul_smul, show p^n • x.val = 0 from x.property, smul_zero]⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have step n : Nat.card (T (n+1)) = Nat.card (K n) * Nat.card (T n) := by
    rw [← hrange, ← Nat.card_congr (hker n), ← AddSubgroup.index_ker]
    exact (g n).ker.index_mul_card.symm
  have anti : Antitone K := by
    apply antitone_nat_of_succ_le
    rintro n x ⟨hx, y, hy⟩
    refine ⟨hx, ⟨p • y, ?_⟩⟩
    change p^n • p • y = x
    rw [← mul_smul, ← pow_succ]
    exact hy
  let : Finite (nsmulAddMonoidHom (α := A) p).ker := hfin
  have fin (n : ℕ) : Finite (K n) := Finite.of_injective _
    (AddSubgroup.inclusion_injective (show K n ≤ (nsmulAddMonoidHom (α := A) p).ker from inf_le_left))
  constructor
  · intro n
    change 0 < Nat.card (T n)
    induction n with
    | zero =>
      have ht : T 0 = ⊥ := by ext x; simp [T, AddMonoidHom.mem_ker]
      rw [ht]
      exact Nat.card_pos
    | succ n ih => rw [step]; exact Nat.mul_pos Nat.card_pos ih
  · let k (n : ℕ) := Nat.card (K n)
    obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty k)
    have stab {n : ℕ} (hn : N ≤ n) : K n = K N :=
      AddSubgroup.eq_of_le_of_card_ge (anti hn) (hN.trans_le (Nat.sInf_le ⟨n, rfl⟩))
    have hlim : K N = ⨅ n, K n := by
      apply le_antisymm _ (iInf_le _ N)
      apply le_iInf
      intro n
      exact (stab (le_max_left N n)).symm.le.trans (anti (le_max_right N n))
    refine ⟨N, fun n hn ↦ ?_⟩
    change Nat.card (T (n+1)) = _ * Nat.card (T n)
    rw [step, stab hn, hlim]
    simp only [K, ← inf_iInf]

/-- The quotient pⁿA/pⁿ⁺¹A has order [A : pA + A[pⁿ]]. The subgroups
pA + A[pⁿ] increase and stabilize when pA has finite index. -/
theorem quotient_growth (A : Type*) [AddCommGroup A] (p : ℕ)
    (hfin : Finite (A ⧸ (nsmulAddMonoidHom (α := A) p).range)) :
    let U := (nsmulAddMonoidHom (α := A) p).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (p^n)).ker
    let D := fun n : ℕ ↦ Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (p^n)).range)
    (∀ n, 0 < D n) ∧ ∃ N, ∀ n ≥ N, D (n+1) = Nat.card (A ⧸ U) * D n := by
  let R (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).range
  let B (n : ℕ) := (R (n+1)).comap (nsmulAddMonoidHom (α := A) (p^n))
  have hB n : B n = (nsmulAddMonoidHom (α := A) p).range ⊔
      (nsmulAddMonoidHom (α := A) (p^n)).ker := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      change p^(n+1) • y = p^n • x at hy
      apply AddSubgroup.mem_sup.mpr
      refine ⟨p • y, ⟨y, rfl⟩, x - p • y, ?_, by abel⟩
      change p^n • (x - p • y) = 0
      rw [nsmul_sub, ← mul_smul, ← pow_succ, hy, sub_self]
    · intro hx
      obtain ⟨z, ⟨y, rfl⟩, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine ⟨y, ?_⟩
      change p^(n+1) • y = p^n • (p • y + w)
      rw [nsmul_add, show p^n • w = 0 from hw, add_zero, ← mul_smul, pow_succ]
  have step n : (R (n+1)).index = (B n).index * (R n).index := by
    dsimp only [B]
    rw [AddSubgroup.index_comap]
    apply (AddSubgroup.relIndex_mul_index _).symm
    rintro x ⟨y, rfl⟩
    exact ⟨p • y, by change p^n • p • y = p^(n+1) • y; rw [← mul_smul, ← pow_succ]⟩
  have mono : Monotone B := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hB, hB]
    apply sup_le_sup_left
    intro x hx
    change p^(n+1) • x = 0
    rw [pow_succ', mul_smul, show p^n • x = 0 from hx, smul_zero]
  have pos n : 0 < (B n).index := by
    have h : (nsmulAddMonoidHom (α := A) p).range ≤ B n := (hB n).symm ▸ le_sup_left
    exact Nat.pos_of_dvd_of_pos (AddSubgroup.index_dvd_of_le h)
      (@Nat.card_pos (A ⧸ (nsmulAddMonoidHom (α := A) p).range) _ hfin)
  constructor
  · intro n
    change 0 < (R n).index
    induction n with
    | zero =>
      have hr : R 0 = ⊤ := by
        apply AddMonoidHom.range_eq_top.mpr
        intro x
        exact ⟨x, by change (p^0) • x = x; simp⟩
      rw [hr, AddSubgroup.index_top]
      decide
    | succ n ih => rw [step]; exact Nat.mul_pos (pos _) ih
  · let k (n : ℕ) := (B n).index
    obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty k)
    have stab {n : ℕ} (hn : N ≤ n) : B N = B n := by
      have : (B N).FiniteIndex := ⟨(pos N).ne'⟩
      apply (mono hn).eq_of_not_lt
      exact fun h ↦ (hN.trans_le (Nat.sInf_le ⟨n, rfl⟩)).not_gt (AddSubgroup.index_strictAnti h)
    have hlim : (⨆ n, B n) = B N := by
      apply le_antisymm _ (le_iSup _ N)
      apply iSup_le
      intro n
      exact (mono (le_max_right N n)).trans (stab (le_max_left N n)).symm.le
    refine ⟨N, fun n hn ↦ ?_⟩
    change (R (n+1)).index = _ * (R n).index
    rw [step, ← stab hn, ← hlim]
    simp only [hB, ← sup_iSup, AddSubgroup.index_eq_card]

theorem stable_size (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (hA : Finite (A ⧸ (nsmulAddMonoidHom (α := A) 2).range))
    (hB : Finite {x : B // (2:ℕ) • x = 0}) :
    let U := (nsmulAddMonoidHom (α := A) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := B) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := B) (2^n)).range
    2 ^ Nat.log 2 (Nat.card (A ⧸ U) * Nat.card V) = Nat.card (A ⧸ U) * Nat.card V := by
  intro U V
  have hU : (nsmulAddMonoidHom (α := A) 2).range ≤ U := le_sup_left
  have hV : V ≤ (nsmulAddMonoidHom (α := B) 2).ker := inf_le_left
  have hidx : 0 < U.index := Nat.pos_of_dvd_of_pos (AddSubgroup.index_dvd_of_le hU)
    (@Nat.card_pos (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) _ hA)
  let _ : Finite (A ⧸ U) := (Nat.card_pos_iff.mp hidx).2
  let _ : Finite (nsmulAddMonoidHom (α := B) 2).ker := hB
  let _ : Finite V := Finite.of_injective _ (AddSubgroup.inclusion_injective hV)
  let _ : Module (ZMod 2) (A ⧸ U) :=
    QuotientAddGroup.zmodModule (fun x => hU ⟨x, rfl⟩)
  let _ : Module (ZMod 2) V := AddCommGroup.zmodModule (fun x => Subtype.ext (hV x.property))
  have hcard : Nat.card (A ⧸ U) * Nat.card V =
      2 ^ (Module.finrank (ZMod 2) (A ⧸ U) + Module.finrank (ZMod 2) V) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A ⧸ U),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V), Nat.card_zmod, pow_add]
  rw [hcard, Nat.log_pow (by decide : 1 < 2)]


lemma reflection_parity (G : ℂ → ℂ) (r a : ℕ)
    (hfun : ∀ᶠ z in 𝓝 (1 : ℂ), G (2 - z) = (-1 : ℂ)^r * G z) (hn : iteratedDeriv a G 1 ≠ 0) :
    r % 2 = a % 2 := by
  have hfg : (fun z => G (2-z)) =ᶠ[𝓝 (1 : ℂ)] (fun z => (-1 : ℂ)^r * G z) := hfun
  have h := hfg.iteratedDeriv_eq a
  change iteratedDeriv a (fun z => G (2-z)) 1 = iteratedDeriv a (fun z => (-1 : ℂ)^r * G z) 1 at h
  rw [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field] at h
  norm_num only [show (2:ℂ)-1 = 1 by norm_num, smul_eq_mul] at h
  have hs := mul_right_cancel₀ hn h
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two r] at hs
  have hr : r%2 < 2 := Nat.mod_lt _ (by decide)
  have ha : a%2 < 2 := Nat.mod_lt _ (by decide)
  by_contra hh
  rcases (show (r%2=0 ∧ a%2=1) ∨ (r%2=1 ∧ a%2=0) by omega) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> norm_num [h1,h2] at hs

lemma completion_nonzero (u F : ℂ → ℂ) (hu : AnalyticAt ℂ u 1) (hF : AnalyticAt ℂ F 1)
    (hu' : u 1 ≠ 0) (a : ℕ) (hlow : ∀ i < a, iteratedDeriv i F 1 = 0)
    (hne : iteratedDeriv a F 1 ≠ 0) : iteratedDeriv a (u * F) 1 ≠ 0 := by
  have he : analyticOrderAt (u * F) 1 = analyticOrderAt F 1 := by
    rw [analyticOrderAt_mul hu hF, hu.analyticOrderAt_eq_zero.mpr hu', zero_add]
  have hl : ∀ i < a, iteratedDeriv i (u * F) 1 = 0 := by
    rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hu.mul hF),he]
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF).mpr hlow
  intro hc
  have hall : ∀ i < a+1, iteratedDeriv i (u*F) 1 = 0 := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ a) with hi | rfl
    · exact hl i hi
    · exact hc
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hu.mul hF),he,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF] at hall
  exact hne (hall a (by omega))

lemma parity_of_completion (F u : ℂ → ℂ) (a r : ℕ)
    (hF : AnalyticAt ℂ F 1) (hu : AnalyticAt ℂ u 1) (hu' : u 1 ≠ 0)
    (hlow : ∀ i < a, iteratedDeriv i F 1 = 0) (hne : iteratedDeriv a F 1 ≠ 0)
    (hfun : ∀ᶠ z in 𝓝 (1 : ℂ), (u*F) (2-z) = (-1 : ℂ)^r * (u*F) z) : r%2 = a%2 :=
  reflection_parity (u*F) r a hfun (completion_nonzero u F hu hF hu' a hlow hne)

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H2 := by
  intro h1 h2 h3 h4 E hE N hN f a hc hlo hne
  obtain ⟨hA, hS⟩ := h1 E
  let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
  let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
  let r := Nat.log 2 (Nat.card (E.Point ⧸ U) * Nat.card V)
  let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hF : AnalyticAt ℂ F 1 := (CuspForm.differentiable_L _ f).analyticAt 1
  obtain ⟨u, hu, hu1, hreflect⟩ := h2 E N f hc
  have hp : r % 2 = a % 2 := parity_of_completion F u a r hF hu hu1 hlo hne hreflect
  have hlow : r ≤ a + 1 := by
    by_contra! h
    exact hne (h3 E N f hc a h)
  obtain ⟨j, hj, hjne⟩ := h4 E N f hc ⟨a, hne⟩
  change j ≤ r + 1 at hj
  have haj : a ≤ j := by
    by_contra! h
    exact hjne (hlo j h)
  have har : a = r := by omega
  have hsize : 2 ^ r = Nat.card (E.Point ⧸ U) * Nat.card V :=
    stable_size E.Point E.tateShafarevich hA hS
  obtain ⟨dpos, Nd, hd⟩ := quotient_growth E.Point 2 hA
  obtain ⟨spos, Ns, hs⟩ := torsion_growth E.tateShafarevich 2 hS
  refine ⟨max Nd Ns, fun n hn ↦ ⟨(Nat.mul_pos (dpos n) (spos n)).ne', ?_⟩⟩
  rw [hd n ((le_max_left _ _).trans hn), hs n ((le_max_right _ _).trans hn), har, hsize]
  dsimp only [U, V]
  ring

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1
