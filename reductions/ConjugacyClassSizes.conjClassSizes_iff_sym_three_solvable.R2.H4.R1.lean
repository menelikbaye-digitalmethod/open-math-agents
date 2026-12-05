import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
import Mathlib

/-!
A self-centralizing element of order nine forces the group order to be
divisible by 81. A nonabelian Sylow subgroup of order 27 has 18 elements
of order nine, counted using the cube map onto the center. The Hall
complement argument gives a single conjugacy class of such elements.
Each belongs to a unique Sylow subgroup, since the normalizer of its
cyclic subgroup has order 54. The normalizer of the Sylow subgroup
would therefore have order 162, which is impossible.
-/

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H4_R1

open Subgroup

section
variable {P : Type*} [Group P] [Finite P]

private theorem center_card_three_of_card_twenty_seven
    (hP : Nat.card P = 27) (hnc : ¬ IsMulCommutative P) :
    Nat.card (center P) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk, hz⟩ := IsPGroup.card_center_eq_prime_pow
    (show Nat.card P = 3 ^ 3 by exact hP) (by decide : 0 < 3)
  have hzle := (center P).card_le_card_group
  rw [hP, hz] at hzle
  have hk' : k ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).1 hzle
  have hq : Nat.card (P ⧸ center P) ∣ 3 ∨ k = 1 := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with e | e | e
    · exact Or.inr e
    · left
      rw [e] at hz
      have hm := (center P).card_mul_index
      rw [hP, hz, index_eq_card] at hm
      have h3 : Nat.card (P ⧸ center P) = 3 := by omega
      simp [h3]
    · left
      rw [e] at hz
      have hm := (center P).card_mul_index
      rw [hP, hz, index_eq_card] at hm
      have h1 : Nat.card (P ⧸ center P) = 1 := by omega
      simp [h1]
  rcases hq with hq | rfl
  · let : IsCyclic (P ⧸ center P) := isCyclic_of_card_dvd_prime hq
    exact (hnc (isMulCommutative_of_isCyclic_quotient_center_self P)).elim
  · exact hz

private theorem order_dvd_three_of_card_nine
    {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q = 9) (hnc : ¬ IsCyclic Q) (x : Q) :
    orderOf x ∣ 3 := by
  obtain ⟨k, hk, hx⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (by simpa [hQ] using orderOf_dvd_natCard x : orderOf x ∣ 3 ^ 2)
  interval_cases k
  · simp [hx]
  · simp [hx]
  · exact (hnc (isCyclic_of_orderOf_eq_card x (hx.trans hQ.symm))).elim

theorem count_order_nine_of_card_twenty_seven
    (hP : Nat.card P = 27) (hnc : ¬ IsMulCommutative P)
    (x : P) (hx : orderOf x = 9) :
    Nat.card {y : P // orderOf y = 9} = 18 := by
  classical
  let Z := center P
  have hz : Nat.card Z = 3 := center_card_three_of_card_twenty_seven hP hnc
  have hQ : Nat.card (P ⧸ Z) = 9 := by
    have hm := Z.card_mul_index
    rw [hP, hz, index_eq_card] at hm
    omega
  let q := QuotientGroup.mk' Z
  have hnotCyc : ¬ IsCyclic (P ⧸ Z) := fun _ =>
    hnc (isMulCommutative_of_isCyclic_quotient_center_self P)
  have cubeMem (y : P) : y ^ 3 ∈ Z := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (y ^ 3) = 1
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (order_dvd_three_of_card_nine hQ hnotCyc (q y))
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : CommGroup (P ⧸ Z) := IsPGroup.commGroupOfCardEqPrimeSq (p := 3) hQ
  have mulCube (a b : P) : (a * b) ^ 3 = a ^ 3 * b ^ 3 := by
    let c := b * a * b⁻¹ * a⁻¹
    have hc : c ∈ Z := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (b * a * b⁻¹ * a⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm (q b) (q a)]
      group
    have hca : Commute a c := Subgroup.mem_center_iff.mp hc a
    have hcb : Commute b c := Subgroup.mem_center_iff.mp hc b
    have hc3 : c ^ 3 = 1 := by
      have h := pow_card_eq_one' (x := (⟨c, hc⟩ : Z))
      rw [hz] at h
      exact congrArg Subtype.val h
    have hba : b * a = c * a * b := by dsimp [c]; group
    have hbba : b ^ 2 * a = c ^ 2 * a * b ^ 2 := by
      calc
        _ = b * (b * a) := by simp only [pow_succ, pow_zero, one_mul]; group
        _ = (b * c) * (a * b) := by rw [hba]; group
        _ = c * (b * a) * b := by rw [hcb.eq]; group
        _ = _ := by rw [hba]; simp only [pow_succ, pow_zero, one_mul]; group
    have hab2 : (a * b) ^ 2 = c * a ^ 2 * b ^ 2 := by
      calc
        _ = a * (b * a) * b := by simp only [pow_succ, pow_zero, one_mul]; group
        _ = a * c * a * b ^ 2 := by rw [hba]; simp only [pow_succ, pow_zero, one_mul]; group
        _ = _ := by rw [hca.eq]; simp only [pow_succ, pow_zero, one_mul]; group
    calc
      _ = (a * b) ^ 2 * a * b := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = c * a ^ 2 * (b ^ 2 * a) * b := by rw [hab2]; group
      _ = c * (a ^ 2 * c ^ 2) * a * b ^ 3 := by rw [hbba]; group
      _ = c ^ 3 * (a ^ 3 * b ^ 3) := by rw [(hca.pow_pow 2 2).eq]; group
      _ = _ := by rw [hc3, one_mul]
  let f : P →* Z := {
    toFun := fun y => ⟨y ^ 3, cubeMem y⟩
    map_one' := Subtype.ext (one_pow _)
    map_mul' := fun a b => Subtype.ext (mulCube a b) }
  have hF : Function.Surjective f := by
    have hgen : orderOf (f x) = Nat.card Z := by
      rw [hz, show orderOf (f x) = orderOf (x ^ 3) from Subgroup.orderOf_mk _ _,
        orderOf_pow_of_dvd (by decide : 3 ≠ 0) (hx ▸ (by decide : 3 ∣ 9)), hx]
    have hg : zpowers (f x) = ⊤ := Subgroup.eq_top_of_card_eq _ (by rwa [Nat.card_zpowers])
    intro z
    have hz : z ∈ zpowers (f x) := hg ▸ mem_top z
    obtain ⟨i, hi⟩ := hz
    exact ⟨x ^ i, (map_zpow f x i).trans hi⟩
  have hK : Nat.card f.ker = 9 := by
    have hI : f.ker.index = 3 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hF, Subgroup.card_top, hz]
    have hm := f.ker.card_mul_index
    rw [hP, hI] at hm
    omega
  have hpow9 (y : P) : orderOf y = 9 ↔ y ∉ f.ker := by
    obtain ⟨k, hk, hy⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (by simpa [hP] using orderOf_dvd_natCard y : orderOf y ∣ 3 ^ 3)
    have hker : y ∈ f.ker ↔ orderOf y ∣ 3 := by
      rw [MonoidHom.mem_ker, orderOf_dvd_iff_pow_eq_one]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    interval_cases k
    · simp [hy, hker]
    · simp [hy, hker]
    · norm_num [hy, hker]
    · have hyG : orderOf y = Nat.card P := by simpa [hP] using hy
      let : IsCyclic P := isCyclic_of_orderOf_eq_card y hyG
      exact (hnc ⟨⟨(IsCyclic.commGroup (α := P)).mul_comm⟩⟩).elim
  let e : {y : P // orderOf y = 9} ≃ {y : P // y ∉ f.ker} :=
    Equiv.subtypeEquivRight hpow9
  rw [Nat.card_congr e]
  have hsum := Set.ncard_add_ncard_compl (s := (f.ker : Set P))
  change (f.ker : Set P).ncard + ((f.ker : Set P)ᶜ).ncard = Nat.card P at hsum
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hsum
  change Nat.card f.ker + Nat.card {y : P // y ∉ f.ker} = Nat.card P at hsum
  rw [hK, hP] at hsum
  omega

end

section

variable {G : Type*} [Group G]
private theorem le_normalizer_zpowers_of_sylow_card_twenty_seven
    (P : Sylow 3 G) (hP : Nat.card P = 27) {x : G} (hx : x ∈ P) (hx9 : orderOf x = 9) :
    (P : Subgroup G) ≤ Subgroup.normalizer (zpowers x : Set G) := by
  let A := zpowers x
  have hle : A ≤ (P : Subgroup G) := zpowers_le.mpr hx
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp
  apply Subgroup.normal_of_index_eq_minFac_card
  have hA : Nat.card (A.subgroupOf (P : Subgroup G)) = 9 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, Nat.card_zpowers, hx9]
  have hm := (A.subgroupOf (P : Subgroup G)).card_mul_index
  rw [hA, hP] at hm
  rw [hP]
  norm_num
  omega

variable [Finite G] [Fact (Nat.Prime 3)]

private theorem sylow_eq_of_shared_order_nine
    (P Q : Sylow 3 G) (hP : Nat.card P = 27) (hQ : Nat.card Q = 27)
    {y : G} (hyP : y ∈ P) (hyQ : y ∈ Q) (hy9 : orderOf y = 9)
    (hN : Nat.card (Subgroup.normalizer (zpowers y : Set G)) = 54) : P = Q := by
  let N := Subgroup.normalizer (zpowers y : Set G)
  have hPN : (P : Subgroup G) ≤ N :=
    le_normalizer_zpowers_of_sylow_card_twenty_seven P hP hyP hy9
  have hQN : (Q : Subgroup G) ≤ N :=
    le_normalizer_zpowers_of_sylow_card_twenty_seven Q hQ hyQ hy9
  let P' := P.subtype hPN
  have hP' : Nat.card P' = 27 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPN).toEquiv).trans hP
  have hidx : P'.1.index = 2 := by
    have hm := P'.1.card_mul_index
    change Nat.card P' * P'.1.index = Nat.card N at hm
    rw [hP', hN] at hm
    omega
  have hnorm : P'.1.Normal := Subgroup.normal_of_index_eq_two hidx
  let _ := Sylow.unique_of_normal P' hnorm
  exact Sylow.subtype_injective (hP := hPN) (hQ := hQN) (Subsingleton.elim _ _)

theorem no_sylow_twenty_seven_of_fused_order_nine
    (P : Sylow 3 G) (hP : Nat.card P = 27) (x : P) (hx9 : orderOf x = 9)
    (hC : Nat.card (centralizer ({(x : G)} : Set G)) = 9)
    (hN : ∀ y : G, orderOf y = 9 → Nat.card (Subgroup.normalizer (zpowers y : Set G)) = 54)
    (hf : ∀ y : G, orderOf y = 9 → IsConj (x : G) y) : False := by
  classical
  let N := Subgroup.normalizer (P : Set G)
  have hPN : (P : Subgroup G) ≤ N := (P : Subgroup G).le_normalizer
  let xN : N := ⟨x, hPN x.2⟩
  have hxG : orderOf (x : G) = 9 := (Subgroup.orderOf_coe x).trans hx9
  have hxn : orderOf xN = 9 := (Subgroup.orderOf_coe xN).symm.trans hxG
  have hNC : ¬ IsMulCommutative P := by
    intro hcomm
    have hsub : (P : Subgroup G) ≤ centralizer ({(x : G)} : Set G) := by
      intro y hy
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact congrArg Subtype.val (hcomm.is_comm.comm (⟨y, hy⟩ : P) x)
    have hle := Subgroup.card_le_of_le hsub
    change Nat.card P ≤ _ at hle
    omega
  let S := (ConjClasses.mk xN).carrier
  have mem_of_conj (y : S) : (y.1 : G) ∈ P := by
    obtain ⟨g, e⟩ := isConj_iff.mp (show IsConj xN y.1 from y.2)
    have eG : (g : G) * (x : G) * (g : G)⁻¹ = (y.1 : G) := congrArg Subtype.val e
    rw [← eG]
    exact Subgroup.le_normalizer_iff.mp (le_refl N) _ g.2 _ x.2
  have conjInN (y : P) (hy9 : orderOf y = 9) :
      IsConj xN (⟨y, hPN y.2⟩ : N) := by
    have hyG : orderOf (y : G) = 9 := (Subgroup.orderOf_coe y).trans hy9
    obtain ⟨g, hg⟩ := isConj_iff.mp (hf y hyG)
    have hyP' : (y : G) ∈ g • P := by
      rw [← hg]
      show g * (x : G) * g⁻¹ ∈ ((g • P : Sylow 3 G) : Set G)
      rw [Sylow.coe_smul]
      exact ⟨x, x.2, rfl⟩
    have hc : Nat.card (g • P : Sylow 3 G) = 27 := by
      rw [Sylow.card_eq_multiplicity, ← hP, Sylow.card_eq_multiplicity]
    have e := sylow_eq_of_shared_order_nine P (g • P) hP hc y.2 hyP' hyG (hN y hyG)
    have hgN : g ∈ N := Sylow.smul_eq_iff_mem_normalizer.mp e.symm
    exact isConj_iff.mpr ⟨⟨g, hgN⟩, Subtype.ext hg⟩
  have sameOrder (y : S) : orderOf y.1 = orderOf xN := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (show IsConj xN y.1 from y.2)
    rw [← hg]
    exact (MulAut.conj g).orderOf_eq xN
  let e : S ≃ {y : P // orderOf y = 9} :=
    { toFun := fun y => ⟨⟨y.1, mem_of_conj y⟩,
        (Subgroup.orderOf_mk _ _).trans ((Subgroup.orderOf_coe y.1).trans
          ((sameOrder y).trans hxn))⟩
      invFun := fun y => ⟨⟨y.1, hPN y.1.2⟩, conjInN y.1 y.2⟩
      left_inv := fun y => Subtype.ext (Subtype.ext rfl)
      right_inv := fun y => Subtype.ext (Subtype.ext rfl) }
  have hcount : Nat.card S = 18 := (Nat.card_congr e).trans
    (count_order_nine_of_card_twenty_seven hP hNC x hx9)
  let C := centralizer ({(x : G)} : Set G)
  have hcyc : C = zpowers (x : G) := by
    refine (Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr ?_) ?_).symm
    · exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
    · rw [Nat.card_zpowers, hxG, hC]
  have hCN : C ≤ N := hcyc ▸ (zpowers_le.mpr (hPN x.2))
  have heq : centralizer ({xN} : Set N) = C.subgroupOf N := by
    ext y
    rw [Subgroup.mem_centralizer_singleton_iff]
    change Commute y xN ↔ (y : G) ∈ C
    rw [mem_centralizer_singleton_iff]
    exact ⟨fun h => h.map N.subtype, fun h => Subtype.ext h⟩
  have hcN : Nat.card (centralizer ({xN} : Set N)) = 9 := by
    rw [heq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCN).toEquiv]
    exact hC
  have hprod : Nat.card S * Nat.card (Subgroup.centralizer ({xN} : Set N)) = Nat.card N := by
    change Nat.card (ConjClasses.mk xN).carrier * _ = _
    rw [Subgroup.nat_card_centralizer_nat_card_stabilizer,
      ← ConjAct.orbit_eq_carrier_conjClasses,
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct N) xN),
      ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
    exact Nat.card_congr ConjAct.toConjAct.symm.toEquiv
  have h162 : Nat.card N = 162 := by
    rw [hcount, hcN] at hprod
    exact hprod.symm
  have h81 : 3 ^ 4 ∣ Nat.card G :=
    (show 3 ^ 4 ∣ Nat.card N by rw [h162]; decide).trans N.card_subgroup_dvd_card
  have h81P := P.pow_dvd_card_of_pow_dvd_card h81
  change 3 ^ 4 ∣ Nat.card P at h81P
  rw [hP] at h81P
  exact (by decide : ¬ 3 ^ 4 ∣ 27) h81P

end

open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

section

variable {G : Type} [Group G] [Fintype G]

private theorem normalizer_card_of_order_nine
    (h : HasDistinctConjClassSizes G) {x : G} (hx : orderOf x = 9)
    (hc : Nat.card (centralizer ({x} : Set G)) = 9) :
    Nat.card (normalizer (zpowers x : Set G)) = 54 := by
  let A := zpowers x
  let N := normalizer (A : Set G)
  let f := A.normalizerMonoidHom
  have hker : Nat.card f.ker = 9 := by
    change Nat.card A.normalizerMonoidHom.ker = 9
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (centralizer_le_normalizer (A : Set G))).toEquiv]
    change Nat.card (centralizer (zpowers x : Set G)) = 9
    rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    exact hc
  have hidx : f.ker.index = 6 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (normalizer_zpowers_surjective h x),
      Subgroup.card_top, IsCyclic.card_mulAut, Nat.card_zpowers, hx]
    decide
  change Nat.card N = 54
  rw [← f.ker.card_mul_index, hker, hidx]

private theorem card_twenty_seven_of_three_power {M : Type*} [Group M]
    (hp : IsPGroup 3 M) (h27 : 27 ∣ Nat.card M) (h81 : ¬ 81 ∣ Nat.card M) :
    Nat.card M = 27 := by
  have : Finite M := Nat.finite_of_card_ne_zero (fun e => h81 (e ▸ dvd_zero _))
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  have hlt : k < 4 := by
    by_contra! hh
    exact h81 (hk ▸ pow_dvd_pow 3 hh)
  have hge : 3 ≤ k := by
    by_contra! hh
    have hz : 3 ^ k ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := Nat.le_of_dvd Nat.card_pos h27
    omega
  rwa [show k = 3 by omega] at hk

theorem order_nine_centralizer_requires_eighty_one [Group.IsSolvable G]
    (h : HasDistinctConjClassSizes G)
    (ih : ∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
      Nonempty (K ≃* Equiv.Perm (Fin 3)))
    {x : G} (hx : orderOf x = 9) (hc : Nat.card (centralizer ({x} : Set G)) = 9) :
    81 ∣ Nat.card G := by
  classical
  by_contra h81
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h54 : 54 ∣ Nat.card G := by
    rw [← (zpowers x).index_mul_card, Nat.card_zpowers, hx]
    have hi := totient_orderOf_dvd_zpowers_index h x
    rw [hx, show Nat.totient 9 = 6 by decide] at hi
    exact mul_dvd_mul_right hi 9
  have h27 : 3 ^ 3 ∣ Nat.card G := (by decide : 27 ∣ 54).trans h54
  have hpx : IsPGroup 3 (zpowers x) := IsPGroup.of_card (n := 2) (by
    rw [Nat.card_zpowers, hx]; decide)
  obtain ⟨P, hXP⟩ := hpx.exists_le_sylow
  have hP : Nat.card P = 27 := card_twenty_seven_of_three_power P.isPGroup'
    (P.pow_dvd_card_of_pow_dvd_card h27) (fun d => h81 (d.trans P.1.card_subgroup_dvd_card))
  let a : P := ⟨x, hXP (mem_zpowers x)⟩
  have ha : orderOf a = 9 := (Subgroup.orderOf_coe a).symm.trans hx
  have hnc : ¬ IsMulCommutative P := by
    intro ha
    have hle : (P : Subgroup G) ≤ centralizer ({x} : Set G) := by
      intro y hy
      exact mem_centralizer_singleton_iff.mpr <|
        congrArg Subtype.val (ha.is_comm.comm (⟨y, hy⟩ : P) a)
    have hcard := Subgroup.card_le_of_le hle
    change Nat.card P ≤ Nat.card (centralizer ({x} : Set G)) at hcard
    omega
  have cyOrder (y : G) (hy : orderOf y = 9) : Nat.card (centralizer ({y} : Set G)) = 9 := by
    let C := centralizer ({y} : Set G)
    let z : C := ⟨y, mem_centralizer_singleton_iff.mpr rfl⟩
    have hz9 : orderOf z = 9 := (Subgroup.orderOf_coe z).symm.trans hy
    have h9C : 9 ∣ Nat.card C := by simpa [hz9] using orderOf_dvd_natCard z
    have hn27 : ¬ 27 ∣ Nat.card C := by
      intro h27C
      have hz3 : IsPGroup 3 (zpowers z) := IsPGroup.of_card (n := 2) (by
        rw [Nat.card_zpowers, hz9]; decide)
      obtain ⟨R, hZR⟩ := hz3.exists_le_sylow
      have hR : Nat.card R = 27 := card_twenty_seven_of_three_power R.isPGroup'
        (R.pow_dvd_card_of_pow_dvd_card (show 3^3 ∣ Nat.card C from h27C))
        (fun d => h81 (d.trans (R.1.card_subgroup_dvd_card.trans C.card_subgroup_dvd_card)))
      let M := (R : Subgroup C).map C.subtype
      have hM : Nat.card M = 27 := (Subgroup.card_map_of_injective C.subtype_injective).trans hR
      have hM3 : IsPGroup 3 M := R.isPGroup'.map C.subtype
      obtain ⟨Q, hMQ⟩ := hM3.exists_le_sylow
      let e := P.equiv Q
      have hQ : Nat.card Q = 27 := (Nat.card_congr e.toEquiv).symm.trans hP
      have hMQeq : M = Q.1 := Subgroup.eq_of_le_of_card_ge hMQ (by omega)
      have hyM : y ∈ M := ⟨z, hZR (mem_zpowers z), rfl⟩
      let yQ : Q := ⟨y, hMQ hyM⟩
      have hyQ : yQ ∈ center Q := by
        apply Subgroup.mem_center_iff.mpr
        intro b
        apply Subtype.ext
        have hb : (b : G) ∈ M := hMQeq ▸ b.2
        rcases hb with ⟨w, _, he⟩
        change (b : G) * y = y * (b : G)
        rw [← he]
        exact mem_centralizer_singleton_iff.mp w.2
      have hncQ : ¬ IsMulCommutative Q := by
        intro hs
        apply hnc
        exact ⟨⟨fun u v => e.injective (by
          rw [map_mul, map_mul, hs.is_comm.comm])⟩⟩
      have hcQ := center_card_three_of_card_twenty_seven hQ hncQ
      have hd := orderOf_dvd_natCard (⟨yQ, hyQ⟩ : center Q)
      rw [Subgroup.orderOf_mk, ← Subgroup.orderOf_coe yQ, hy, hcQ] at hd
      exact (by decide : ¬ 9 ∣ 3) hd
    obtain ⟨m, hm⟩ := h9C
    have hm3 : ¬ 3 ∣ m := fun d => hn27 (hm ▸ (Nat.mul_dvd_mul_left 9 d))
    have hcop : Nat.Coprime 9 m := (Nat.prime_three.coprime_iff_not_dvd.mpr hm3).pow_left 2
    have hy1 : y ≠ 1 := fun e => by rw [e, orderOf_one] at hy; omega
    change Nat.card C = 9
    rcases centralizer_hall_index_eq_one_or_six h ih hy1 (by simpa [hy] using hm)
      (hy ▸ hcop) with rfl | rfl
    · simpa using hm
    · exact (hm3 (by decide)).elim
  exact no_sylow_twenty_seven_of_fused_order_nine P hP a ha hc
    (fun y hy => normalizer_card_of_order_nine h hy (cyOrder y hy))
    (fun y hy => isConj_of_card_centralizer_eq h (hc.trans (cyOrder y hy).symm))

end

/-- The centralizer-nine case for an element of order three. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
    HasDistinctConjClassSizes G →
    (∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) → 3600 ∣ Nat.card G →
    ∀ x : G, orderOf x = 3 → Nat.card (centralizer ({x} : Set G)) ≠ 9

/-- A self-centralizing element of order nine after the Sylow-27 case is excluded. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
    HasDistinctConjClassSizes G →
    (∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) → 32400 ∣ Nat.card G →
    ∀ x : G, orderOf x = 9 → Nat.card (centralizer ({x} : Set G)) ≠ 9

theorem main : H1 → H2 →
    OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H4 := by
  intro h1 h2 G _ _ _ _ h ih hs h3600 x hc
  have hx : x ≠ 1 := by
    rintro rfl
    have ht : centralizer ({1} : Set G) = ⊤ := by
      rw [Subgroup.centralizer_eq_top_iff_subset]; simp
    rw [ht, Subgroup.card_top] at hc
    have hbig := Nat.le_of_dvd Nat.card_pos h3600
    omega
  have hm : orderOf x ∣ 9 := by
    let C := centralizer ({x} : Set G)
    let z : C := ⟨x, mem_centralizer_singleton_iff.mpr rfl⟩
    simpa [z, C, hc] using orderOf_dvd_natCard z
  obtain ⟨k, hk, ho⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show orderOf x ∣ 3 ^ 2 from hm)
  interval_cases k
  · exact hx (orderOf_eq_one_iff.mp ho)
  · exact h1 G h ih hs h3600 x ho hc
  · have h81 := order_nine_centralizer_requires_eighty_one h ih ho hc
    have h400 := (by decide : 400 ∣ 3600).trans h3600
    have h32400 := (by decide : Nat.Coprime 81 400).mul_dvd_of_dvd_of_dvd h81 h400
    exact h2 G h ih hs h32400 x ho hc

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H4_R1
