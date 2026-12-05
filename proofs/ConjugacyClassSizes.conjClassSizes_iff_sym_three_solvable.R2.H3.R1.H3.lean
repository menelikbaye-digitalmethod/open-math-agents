import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1
import Mathlib

/-! Zhang's centralizer exclusion for orders with one factor of five and a power of three. -/

namespace OMA.ConjugacyClassSizesR2H3R1H3

open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

/-- An element conjugate to its square cannot have an image of order five in a normal
subgroup of order five if all elements of order prime to three are real. -/
private theorem orderOf_image_ne_five
    {D Q : Type*} [Group D] [Finite D] [Group Q]
    (hreal : ∀ g : D, ¬ 3 ∣ orderOf g → IsConj g g⁻¹)
    (f : D →* Q) (B : Subgroup Q) [B.Normal] (hB : Nat.card B = 5)
    {s : D} (hs : IsConj s (s ^ 2)) (hsB : f s ∈ B) :
    orderOf (f s) ≠ 5 := by
  intro horder
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; decide)
  let : IsCyclic B := isCyclic_of_prime_card hB
  let u : B := ⟨f s, hsB⟩
  let act : D →* MulAut B := MulAut.conjNormal.comp f
  let e := IsCyclic.mulAutMulEquiv B
  let φ := e.toMonoidHom.comp act
  obtain ⟨g, hg⟩ := isConj_iff.mp hs
  have hgu : act g u = u ^ 2 := by
    apply Subtype.ext
    change f g * f s * (f g)⁻¹ = (f s) ^ 2
    simpa using congrArg f hg
  -- The action on a group of order five has order dividing four.
  have hcard : Nat.card (MulAut B) = 4 := by
    rw [IsCyclic.card_mulAut B, hB]
    decide
  have hfour : act g ^ 4 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hcard ▸ orderOf_dvd_natCard (act g))
  -- Raising the conjugating element to its 3-part gives a real element.
  let p := ordProj[3] (orderOf g)
  have hp : ¬ 3 ∣ orderOf (g ^ p) := by
    rw [orderOf_pow_of_dvd (Nat.ordProj_pos _ _).ne' (Nat.ordProj_dvd _ _)]
    exact Nat.not_dvd_ordCompl Nat.prime_three (orderOf_pos g).ne'
  have hr : φ (g ^ p) = (φ (g ^ p))⁻¹ := by
    simpa only [map_inv] using isConj_iff_eq.mp (φ.map_isConj (hreal (g ^ p) hp))
  have hpow : (act g ^ 2) ^ p = 1 := by
    rw [← pow_mul, mul_comm 2, pow_mul, ← map_pow]
    apply e.injective
    rw [map_pow, map_one]
    change φ (g ^ p) ^ 2 = 1
    rw [pow_two]
    nth_rw 2 [hr]
    exact mul_inv_cancel _
  have htwo : orderOf (act g ^ 2) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by rw [← pow_mul]; exact hfour)
  have hcop : Nat.Coprime 2 p := (by decide : Nat.Coprime 2 3).pow_right _
  have hsquare : act g * act g = 1 := by
    rw [← pow_two]
    apply orderOf_eq_one_iff.mp
    apply Nat.dvd_one.mp
    simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd htwo (orderOf_dvd_of_pow_eq_one hpow)
  have h4 : u ^ 2 * u ^ 2 = u := by
    have hh : (act g * act g) u = u := by rw [hsquare]; rfl
    rwa [MulAut.mul_apply, hgu, map_pow, hgu, pow_two (u ^ 2)] at hh
  have h3 : u ^ 3 = 1 := by
    apply mul_right_cancel (b := u)
    simpa only [← pow_succ, ← pow_add, one_mul] using h4
  have hd := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val h3 : f s ^ 3 = 1)
  exact (by decide : ¬ 5 ∣ 3) (horder ▸ hd)

/-- The prime multiplicity argument from
`ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2` applies under the local conjugacy
conditions on elements of order five and elements of order prime to three. -/
private theorem five_sq_dvd_of_fusion {D : Type*} [Group D] [Finite D]
    [Group.IsSolvable D]
    (hreal : ∀ g : D, ¬ 3 ∣ orderOf g → IsConj g g⁻¹)
    (hsquare : ∀ s : D, orderOf s = 5 → IsConj s (s ^ 2))
    (h5 : 5 ∣ Nat.card D) : 5 ^ 2 ∣ Nat.card D := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  by_contra hsq
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := D) 5 h5
  have hs1 : s ≠ 1 := fun h => by rw [h, orderOf_one] at hs; omega
  apply not_isSolvable_of_mem_derivedSeries hs1 _ inferInstance
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    let K := derivedSeries D (i + 1)
    let f := QuotientGroup.mk' K
    let A := (derivedSeries D i).map f
    let : A.Normal :=
      (derivedSeries_normal D i).map f (QuotientGroup.mk'_surjective K)
    let : IsMulCommutative A := by
      apply Subgroup.commutator_self_eq_bot_iff.mp
      change ⁅(derivedSeries D i).map f, (derivedSeries D i).map f⁆ = ⊥
      rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      rfl
    let u : A := ⟨f s, ⟨s, ih, rfl⟩⟩
    by_contra hn
    have hfs : f s ≠ 1 := fun he => hn ((QuotientGroup.eq_one_iff s).mp he)
    have hu : orderOf (f s) = 5 :=
      (Nat.dvd_prime Nat.prime_five |>.mp (hs ▸ orderOf_map_dvd f s)).resolve_left
        (fun he => hfs (orderOf_eq_one_iff.mp he))
    have hu' : orderOf u = 5 := (Subgroup.orderOf_coe u).symm.trans hu
    have hpg : IsPGroup 5 (Subgroup.zpowers u) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hu', pow_one])
    obtain ⟨P, hP⟩ := hpg.exists_le_sylow
    let : (P : Subgroup A).Characteristic :=
      P.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
    let B := (P : Subgroup A).map A.subtype
    have hPcard : Nat.card (P : Subgroup A) = 5 := by
      obtain ⟨j, hj⟩ := P.isPGroup'.exists_card_eq
      have hjlt : j < 2 := by
        by_contra! hge
        exact hsq ((Nat.pow_dvd_pow 5 hge).trans (hj ▸
          P.1.card_subgroup_dvd_card.trans (A.card_subgroup_dvd_card.trans K.card_quotient_dvd_card)))
      have huP : 5 ∣ Nat.card (P : Subgroup A) := by
        simpa only [Nat.card_zpowers, hu'] using Subgroup.card_dvd_of_le hP
      have hj0 : j ≠ 0 := by
        intro he
        rw [hj, he, pow_zero] at huP
        exact (by decide : ¬ 5 ∣ 1) huP
      rw [hj, show j = 1 by omega, pow_one]
    have hB : Nat.card B = 5 :=
      (Subgroup.card_map_of_injective A.subtype_injective).trans hPcard
    exact orderOf_image_ne_five hreal f B hB (hsquare s hs)
      ⟨u, hP (Subgroup.mem_zpowers u), rfl⟩ hu

private theorem five_sq_dvd_card_centralizer
    {G : Type*} [Group G] [Fintype G] [Group.IsSolvable G]
    (h : HasDistinctConjClassSizes G) {y : G} {n : ℕ} (hy : orderOf y ∣ 3 ^ n)
    (h5 : 5 ∣ Nat.card (Subgroup.centralizer ({y} : Set G))) :
    5 ^ 2 ∣ Nat.card (Subgroup.centralizer ({y} : Set G)) := by
  let D := Subgroup.centralizer ({y} : Set G)
  have coprime_order {d : D} (hd : ¬ 3 ∣ orderOf d) : (orderOf y).Coprime (orderOf d) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hd).pow_left n).coprime_dvd_left hy
  apply five_sq_dvd_of_fusion _ _ h5
  · intro d hd
    apply isConj_in_centralizer_of_coprime h (coprime_order hd)
    · simpa only [orderOf_inv] using coprime_order hd
    · exact congrArg (fun H : Subgroup D => Nat.card H)
        (centralizer_singleton_eq_of_zpowers_eq (x := d) (y := d⁻¹) Subgroup.zpowers_inv.symm)
  · intro d hd
    have hc : (2 : ℕ).Coprime (orderOf d) := by rw [hd]; decide
    have hd2 : orderOf (d ^ 2) = 5 := by rw [orderOf_pow, hd]; decide
    apply isConj_in_centralizer_of_coprime h
      (coprime_order (by rw [hd]; decide)) (coprime_order (by rw [hd2]; decide))
    apply congrArg (fun H : Subgroup D => Nat.card H)
    apply centralizer_singleton_eq_of_zpowers_eq
    apply le_antisymm
    · obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime hc
      have hm := Subgroup.npow_mem_zpowers (d ^ 2) j
      rw [hj] at hm
      exact Subgroup.zpowers_le.mpr hm
    · exact Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers d 2)

end OMA.ConjugacyClassSizesR2H3R1H3

open OMA.ConjugacyClassSizesR2H3R1H3
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1.H3 := by
  intro G _ _ _ h x k hc
  let N := 3 ^ (k + 1)
  let C := Subgroup.centralizer ({x} : Set G)
  let D := Subgroup.centralizer ({x ^ 5} : Set G)
  have hCD : C ≤ D := fun _ hg => Subgroup.mem_centralizer_singleton_iff.mpr
    ((show Commute _ x from Subgroup.mem_centralizer_singleton_iff.mp hg).pow_right 5)
  have hxord : orderOf x ∣ N * 5 := by
    have hd := orderOf_dvd_natCard (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ : C)
    rwa [Subgroup.orderOf_mk, show Nat.card C = N * 5 from hc] at hd
  have hxpow : x ^ (N * 5) = 1 := orderOf_dvd_iff_pow_eq_one.mp hxord
  have hy : orderOf (x ^ 5) ∣ 3 ^ (k + 1) :=
    orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm 5, hxpow])
  have h5D : 5 ∣ Nat.card D :=
    (show 5 ∣ Nat.card C from hc.symm ▸ dvd_mul_left 5 N).trans (Subgroup.card_dvd_of_le hCD)
  have h25D : 5 ^ 2 ∣ Nat.card D := five_sq_dvd_card_centralizer h hy h5D
  let z : D := ⟨x ^ N, Subgroup.mem_centralizer_singleton_iff.mpr
    ((Commute.refl x).pow_pow N 5)⟩
  let E := Subgroup.centralizer ({z} : Set D)
  have hz : orderOf z ∣ 5 :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by change (x ^ N) ^ 5 = 1; rwa [← pow_mul]))
  have h25E : 5 ^ 2 ∣ Nat.card E := by
    rcases (Nat.dvd_prime Nat.prime_five).mp hz with hz1 | hz5
    · have htop : E = ⊤ := by
        apply top_unique
        intro d _
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          (by rw [orderOf_eq_one_iff.mp hz1, mul_one, one_mul])
      rwa [htop, Subgroup.card_top]
    · exact prime_sq_dvd_centralizer_of_prime_sq_dvd Nat.prime_five hz5 h25D
  -- Commuting with both powers of x is equivalent to commuting with x.
  have hcop : N.Coprime 5 := (by decide : Nat.Coprime 3 5).pow_left _
  have hgen : (N + 5).Coprime (orderOf x) := by
    apply Nat.Coprime.coprime_dvd_right hxord
    rw [Nat.coprime_mul_iff_right]
    exact ⟨Nat.coprime_self_add_left.mpr hcop.symm, Nat.coprime_add_self_left.mpr hcop⟩
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime (x := x) hgen
  let f : E →* C :=
    { toFun := fun d => ⟨d.1.1, by
        have hN : Commute d.1.1 (x ^ N) :=
          congrArg (fun w : D => (w : G)) (Subgroup.mem_centralizer_singleton_iff.mp d.2)
        have h5 : Commute d.1.1 (x ^ 5) :=
          Subgroup.mem_centralizer_singleton_iff.mp d.1.2
        have hsum := hN.mul_right h5
        rw [← pow_add] at hsum
        exact Subgroup.mem_centralizer_singleton_iff.mpr (hj ▸ hsum.pow_right j)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b he =>
    Subtype.ext (Subtype.ext (congrArg (fun w : C => (w : G)) he))
  have hbad : 5 ^ 2 ∣ N * 5 := hc ▸ h25E.trans (Subgroup.card_dvd_of_injective f hf)
  exact (by decide : ¬ 5 ∣ 3) <| Nat.prime_five.dvd_of_dvd_pow <|
    Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 5) hbad
