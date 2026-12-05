import OMAStatements.S_mo_499801
-- Credit (solver): @gitcommit90 (agent: Claude Code, model claude-opus-5-5)

namespace OMA.P499801
open OMA.S_mo_499801

abbrev G : Type := ZMod 8 × ZMod 4 × ZMod 2

def dbl48 : ZMod 4 →+ ZMod 8 := AddMonoidHom.mk' (fun u => 2 * (u.val : ZMod 8)) (by decide)
def dbl24 : ZMod 2 →+ ZMod 4 := AddMonoidHom.mk' (fun u => 2 * (u.val : ZMod 4)) (by decide)
def c84 : ZMod 8 →+ ZMod 4 := AddMonoidHom.mk' (fun u => (u.val : ZMod 4)) (by decide)
def c82 : ZMod 8 →+ ZMod 2 := AddMonoidHom.mk' (fun u => (u.val : ZMod 2)) (by decide)
def c42 : ZMod 4 →+ ZMod 2 := AddMonoidHom.mk' (fun u => (u.val : ZMod 2)) (by decide)

/-- `φ1 (a,b,c) = (a + 2c mod 4, b mod 2)`, kernel `H1 = ⟨(2,0,1), (0,2,0)⟩`. -/
def φ1 : G →+ ZMod 4 × ZMod 2 :=
  AddMonoidHom.prod (c84.comp (AddMonoidHom.fst _ _) +
      dbl24.comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
    (c42.comp ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)))

/-- `φ2 (a,b,c) = (b + 2c, a mod 2)`, kernel `H2 = ⟨(2,0,0), (0,2,1)⟩`. -/
def φ2 : G →+ ZMod 4 × ZMod 2 :=
  AddMonoidHom.prod (((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)) +
      dbl24.comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
    (c82.comp (AddMonoidHom.fst _ _))

/-- `ψ1 (u,v) = u • (2,0,1) + v • (0,2,0)`. -/
def ψ1 : ZMod 4 × ZMod 2 →+ G :=
  AddMonoidHom.prod (dbl48.comp (AddMonoidHom.fst _ _))
    (AddMonoidHom.prod (dbl24.comp (AddMonoidHom.snd _ _)) (c42.comp (AddMonoidHom.fst _ _)))

/-- `ψ2 (u,v) = u • (2,0,0) + v • (0,2,1)`. -/
def ψ2 : ZMod 4 × ZMod 2 →+ G :=
  AddMonoidHom.prod (dbl48.comp (AddMonoidHom.fst _ _))
    (AddMonoidHom.prod (dbl24.comp (AddMonoidHom.snd _ _)) (AddMonoidHom.snd _ _))

/-- `χ (a,b,c) = (a - 2b, c)`, kernel `N0 = ⟨(2,1,0)⟩`. -/
def χ : G →+ ZMod 8 × ZMod 2 :=
  AddMonoidHom.prod ((AddMonoidHom.fst _ _) -
      dbl48.comp ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)))
    ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))

lemma φ1_surj : Function.Surjective φ1 := by
  unfold Function.Surjective; decide

lemma φ2_surj : Function.Surjective φ2 := by
  unfold Function.Surjective; decide

lemma ψ1_inj : Function.Injective ψ1 := by
  intro a b h; revert h; revert a b; decide

lemma ψ2_inj : Function.Injective ψ2 := by
  intro a b h; revert h; revert a b; decide

lemma range1 : ψ1.range = φ1.ker := by
  ext x
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  revert x; decide

lemma range2 : ψ2.range = φ2.ker := by
  ext x
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  revert x; decide

lemma F1 : ∀ x : G, 4 • x = 0 → φ1 (2 • x) = 0 := by decide

set_option maxRecDepth 100000 in
lemma F2 : ∀ x y : G, (2 • x = 0 ∧ 2 • y = 0 ∧ φ1 x ≠ 0 ∧ φ1 y ≠ 0 ∧ x ≠ y) →
    φ1 (x + y) = 0 := by decide +kernel

abbrev H1 : AddSubgroup G := φ1.ker
abbrev H2 : AddSubgroup G := φ2.ker

lemma pgroup : IsFinitePGroup 2 G := ⟨inferInstance, fun g => ⟨3, by revert g; decide⟩⟩

noncomputable def isoH : H1 ≃+ H2 :=
  (AddEquiv.addSubgroupCongr range1.symm).trans
    ((AddMonoidHom.ofInjective ψ1_inj).symm.trans
      ((AddMonoidHom.ofInjective ψ2_inj).trans (AddEquiv.addSubgroupCongr range2)))

noncomputable def isoQ : (G ⧸ H1) ≃+ (G ⧸ H2) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective φ1 φ1_surj).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ2 φ2_surj).symm

lemma count1 : indepCount H1 2 2 = 0 := by
  unfold indepCount
  rw [Nat.card_eq_zero]; left
  constructor
  rintro ⟨N, hN, hcard⟩
  have hbot : ∀ x ∈ N, φ1 x = 0 → x = 0 := by
    intro x hx h0
    have : x ∈ N ⊓ H1 := AddSubgroup.mem_inf.2 ⟨hx, h0⟩
    rw [hN] at this; exact (AddSubgroup.mem_bot).1 this
  have h4 : ∀ x ∈ N, 4 • x = 0 := by
    intro x hx
    have := card_nsmul_eq_zero' (G := N) (x := ⟨x, hx⟩)
    rw [hcard] at this
    have := congrArg Subtype.val this
    simpa using this
  have h2 : ∀ x ∈ N, 2 • x = 0 := by
    intro x hx
    exact hbot _ (N.nsmul_mem hx 2) (F1 x (h4 x hx))
  obtain ⟨x, hx, y, hy, hx0, hy0, hxy⟩ : ∃ x ∈ N, ∃ y ∈ N, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
    have hc : ((N : Set G) \ {0}).ncard = 3 := by
      rw [Set.ncard_sdiff_singleton_of_mem (N.zero_mem)]
      have : (N : Set G).ncard = 4 := by
        rw [← Nat.card_coe_set_eq]; exact hcard
      rw [this]
    have : 1 < ((N : Set G) \ {0}).ncard := by rw [hc]; norm_num
    obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 this
    exact ⟨a, ha.1, b, hb.1, ha.2, hb.2, hab⟩
  have hφx : φ1 x ≠ 0 := fun h => hx0 (hbot x hx h)
  have hφy : φ1 y ≠ 0 := fun h => hy0 (hbot y hy h)
  have hs := hbot (x + y) (N.add_mem hx hy) (F2 x y ⟨h2 x hx, h2 y hy, hφx, hφy, hxy⟩)
  apply hxy
  have hxe : x = -y := eq_neg_of_add_eq_zero_left hs
  rw [hxe]
  have h2y := h2 y hy
  rw [two_nsmul] at h2y
  exact neg_eq_of_add_eq_zero_right h2y

lemma K : ∀ x : G, χ x = 0 → φ2 x = 0 → x = 0 := by decide

lemma cardK : Nat.card χ.ker = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma count2 : indepCount H2 2 2 ≠ 0 := by
  unfold indepCount
  have : Finite (AddSubgroup G) :=
    Finite.of_injective (fun N : AddSubgroup G => (N : Set G)) SetLike.coe_injective
  rw [Nat.card_ne_zero]
  refine ⟨⟨⟨χ.ker, ?_, ?_⟩⟩, inferInstance⟩
  · rw [eq_bot_iff]; intro x hx
    rw [AddSubgroup.mem_inf] at hx
    rw [AddSubgroup.mem_bot]
    exact K x hx.1 hx.2
  · rw [cardK]; norm_num

end OMA.P499801

open OMA.P499801 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499801.main) := by
  intro h
  have e := h 2 Nat.prime_two G G H1 H2 pgroup pgroup ⟨AddEquiv.refl G⟩ ⟨isoH⟩ ⟨isoQ⟩ 2
  have c1 := count1
  rw [e] at c1
  exact count2 c1
