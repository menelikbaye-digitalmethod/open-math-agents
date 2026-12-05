import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum.Prime

/-!
# Simple group orders from 504 to 660

Sylow numbers and faithful permutation representations reduce the interval to
five orders. Transfer, Sylow intersections, and the Brauer–Fowler hypothesis
exclude those orders.
-/

open scoped BigOperators

namespace OMA.EvenSimple504To660

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma exists_inj_hom_alternating_of_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) {m : ℕ} (hidx : H.index = m) :
    ∃ φ : S →* alternatingGroup (Fin m), Function.Injective φ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_Q : Fintype.card (S ⧸ H) = m := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  let eQ : S ⧸ H ≃ Fin m := Fintype.equivFinOfCardEq hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hφ₀_inj : Function.Injective φ₀ := toPermHom_quotient_injective H hH
  let φ : S →* Equiv.Perm (Fin m) := (permCongrMulEquiv eQ).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (permCongrMulEquiv eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hmem_alt : ∀ x : S, φ x ∈ alternatingGroup (Fin m) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  refine ⟨{ toFun := fun x => ⟨φ x, hmem_alt x⟩
            map_one' := Subtype.ext (map_one φ)
            map_mul' := fun a b => Subtype.ext (map_mul φ a b) },
    fun a b h => hφ_inj (congrArg Subtype.val h)⟩

lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * Nat.card S ∣ H.index.factorial := by
  classical
  let m := H.index
  obtain ⟨φ_alt, hφ_alt_inj⟩ := exists_inj_hom_alternating_of_index hnc H hH (m := m) rfl
  have hS_eq : Nat.card S = Nat.card φ_alt.range :=
    Nat.card_congr (Equiv.ofInjective φ_alt hφ_alt_inj)
  have hdvd_alt : Nat.card S ∣ Nat.card (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have hperm_le1 : Nat.card (alternatingGroup (Fin m)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      interval_cases m <;> decide
    have hS_le1 : Nat.card S ≤ 1 :=
      (Nat.card_le_card_of_injective φ_alt hφ_alt_inj).trans hperm_le1
    have hgt1 : 1 < Nat.card S := Finite.one_lt_card
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have halt_mul : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  obtain ⟨d, hd⟩ := hdvd_alt
  refine ⟨d, ?_⟩
  rw [← halt_mul, hd, mul_assoc]

lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma not_card_eq_pow_mul_of_not_dvd_half_fact {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (hndvd : ¬ (2 * (p ^ k * m) ∣ m.factorial)) (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hidx; omega
  have hdvd := two_mul_card_dvd_index_factorial hnc P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    have : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot; change Nat.card P.toSubgroup > 1 at hP_gt1; rw [hbot] at hP_gt1; simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1; rw [htop] at h1; simpa using h1
  exact not_card_prime_pow hnc p _ hp hS_card

lemma not_card_eq_pow_mul_unique_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (huniq : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd hm0 hdvd
  have heq1 : Nat.card (Sylow p S) = 1 :=
    huniq ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  omega

lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hc : Nat.card H = Nat.card K) : H = K := by
  classical
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Fintype K := Fintype.ofFinite _
  let inc (x : H) : K := ⟨x.1, hle x.2⟩
  have hinj : Function.Injective inc := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : K → G) h)
  have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
    ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc]⟩
  apply le_antisymm hle
  intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
  have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2

/-- Burnside normal `p`-complement contradiction when `N_S(P) ≤ C_S(P)`. -/
lemma false_of_normalizer_le_centralizer {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (P : Sylow p S) (hP_gt1 : 1 < Nat.card P)
    (hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) : False := by
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP
  have hK_idx : K.index = Nat.card P := hcomp.symm.index_eq_card
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hm := K.index_mul_card
  rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p :=
    hm.symm.trans P.card_eq_multiplicity
  exact not_card_prime_pow hnc p _ hp hS_card

/-- If `|S| = p * m` (`p` prime, `¬ p ∣ m`) and the only `d > 1` dividing `m` with `d % p = 1`
is `d = m`, then `N_S(P) = P ≤ C_S(P)`, contradicting simplicity by Burnside transfer! -/
lemma not_card_eq_prime_mul_self_norm {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (honly : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1 ∨ d.val = m)
    (hcard : Nat.card S = p * m) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by rw [hcard]; exact dvd_mul_right p m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p := by
    simpa [pow_one] using sylow_card_of_eq_pow_mul p 1 m hp (by omega) hpm (by simpa [pow_one] using hcard) P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hnp_or : Nat.card (Sylow p S) = 1 ∨ Nat.card (Sylow p S) = m :=
    honly ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  have hnp_eq : Nat.card (Sylow p S) = m := hnp_or.resolve_left (by omega)
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = m := (Sylow.card_eq_index_normalizer P).symm.trans hnp_eq
  have hN_card : Nat.card N = p := by
    have hmul := N.index_mul_card
    rw [hN_idx, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul
  have hP_eq_N : P.toSubgroup = N :=
    subgroup_eq_of_le_of_card_eq P.le_normalizer (hP_card.trans hN_card.symm)
  obtain ⟨g₀, hg₀⟩ := (isCyclic_of_prime_card hP_card).exists_generator
  have : IsMulCommutative P.toSubgroup := ⟨⟨fun a b => by
    obtain ⟨u, rfl⟩ := hg₀ a; obtain ⟨v, rfl⟩ := hg₀ b
    exact zpow_mul_comm g₀ u v⟩⟩
  have hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
    change N ≤ Subgroup.centralizer (P : Set S)
    rw [← hP_eq_N]; exact P.le_centralizer
  exact false_of_normalizer_le_centralizer hnc hp P (hP_card.symm ▸ hp.one_lt) hNP

lemma isPGroup_subgroupOf_of_le {G : Type*} [Group G] {p : ℕ}
    {P K N : Subgroup G} (hP : IsPGroup p P) (hKP : K ≤ P) (hKN : K ≤ N) :
    IsPGroup p (K.subgroupOf N) :=
  (hP.to_subgroup (K.subgroupOf P)).of_equiv
    { toFun := fun z => ⟨⟨z.1.1, hKN z.2⟩, z.2⟩
      invFun := fun z => ⟨⟨z.1.1, hKP z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

/-- The nine Sylow 2-subgroups must intersect pairwise in order eight.
An involution in such an intersection fixes five Sylow subgroups.
The induced triples through their pairwise intersections would partition
the twenty ordered distinct pairs into classes of size six. -/
lemma not_simple_card_576 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 576) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow 2 S) := finite_sylow S 2
  let _ : Fintype (Sylow 2 S) := Fintype.ofFinite _
  have hproper_le72 : ∀ H : Subgroup S, H ≠ ⊤ → Nat.card H ≤ 72 := by
    intro H hH
    have hdvd := two_mul_card_dvd_index_factorial hnc H hH
    rw [hcard] at hdvd
    have hidx_ge8 : 8 ≤ H.index := by
      by_contra hlt8
      set idx := H.index
      interval_cases idx <;> revert hdvd <;> decide
    have hm := H.index_mul_card
    rw [hcard] at hm
    have h8 : 8 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hidx_ge8
    omega
  have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 64 := fun P =>
    sylow_card_of_eq_pow_mul 2 6 9 (by decide) (by decide) (by decide) hcard P
  have hn2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P₀ : Sylow 2 S := Classical.arbitrary _
  have hP₀_idx : P₀.toSubgroup.index = 9 := by
    have hm := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hm
    rw [hP2_card P₀, hcard] at hm; omega
  have hn2_eq9 : Nat.card (Sylow 2 S) = 9 := by
    have hdvd : Nat.card (Sylow 2 S) ∣ 9 := hP₀_idx ▸ Sylow.card_dvd_index P₀
    have hle : Nat.card (Sylow 2 S) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    have hcases : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 9 := by
      set c := Nat.card (Sylow 2 S); interval_cases c <;> omega
    rcases hcases with hc3 | hc9
    · exfalso
      let N := Subgroup.normalizer (P₀ : Set S)
      have hN_idx : N.index = 3 := (Sylow.card_eq_index_normalizer P₀).symm.trans hc3
      have hN_ne_top : N ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN_idx; omega
      have hN_card : Nat.card N = 192 := by
        have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
      have := hproper_le72 N hN_ne_top
      omega
    · exact hc9
  have hnorm_eq_self : ∀ P : Sylow 2 S, Subgroup.normalizer (P : Set S) = P.toSubgroup := by
    intro P
    let N := Subgroup.normalizer (P : Set S)
    have hN_idx : N.index = 9 := (Sylow.card_eq_index_normalizer P).symm.trans hn2_eq9
    have hN_card : Nat.card N = 64 := by
      have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
    exact (subgroup_eq_of_le_of_card_eq P.le_normalizer ((hP2_card P).trans hN_card.symm)).symm
  have hinf_ge8 : ∀ P Q : Sylow 2 S, 8 ≤ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) := by
    intro P Q
    let _ : Fintype P.toSubgroup := Fintype.ofFinite _
    let _ : Fintype Q.toSubgroup := Fintype.ofFinite _
    let mulPQ (ab : P.toSubgroup × Q.toSubgroup) : S := ab.1.1 * ab.2.1
    let fibCard (s : S) : ℕ := Fintype.card {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}
    have hsum : ∑ s : S, fibCard s = 4096 := by
      have hsig : Fintype.card (Σ s : S, {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}) =
          Fintype.card (P.toSubgroup × Q.toSubgroup) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv mulPQ)
      rw [Fintype.card_sigma, Fintype.card_prod, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = 64 from hP2_card P,
        show Nat.card Q.toSubgroup = 64 from hP2_card Q] at hsig
      exact hsig
    obtain ⟨s₀, _, hs₀_sup⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨1, Finset.mem_univ 1⟩ fibCard
    set M := fibCard s₀
    have h4096_le : 4096 ≤ 576 * M := by
      have hcardS : (Finset.univ : Finset S).card = 576 := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
      rw [← hsum, ← hcardS]
      calc ∑ s ∈ Finset.univ, fibCard s
          ≤ ∑ _s ∈ (Finset.univ : Finset S), M := Finset.sum_le_sum fun s _ => by
              rw [← hs₀_sup]; exact Finset.le_sup (f := fibCard) (Finset.mem_univ s)
        _ = (Finset.univ : Finset S).card * M := by rw [Finset.sum_const, smul_eq_mul]
    have hM_ge8 : 8 ≤ fibCard s₀ := by change 8 ≤ M; omega
    obtain ⟨ab₀⟩ : Nonempty {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀} :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 8) hM_ge8)
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    let _ : Fintype D := Fintype.ofFinite _
    let toD (ab : {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀}) : D :=
      ⟨ab₀.1.1.1⁻¹ * ab.1.1.1, P.toSubgroup.mul_mem (P.toSubgroup.inv_mem ab₀.1.1.2) ab.1.1.2, by
        have h0 : ab₀.1.1.1 * ab₀.1.2.1 = s₀ := ab₀.2
        have h1 : ab.1.1.1 * ab.1.2.1 = s₀ := ab.2
        have heq : ab₀.1.1.1⁻¹ * ab.1.1.1 = ab₀.1.2.1 * ab.1.2.1⁻¹ := by
          apply mul_left_cancel (a := ab₀.1.1.1)
          apply mul_right_cancel (b := ab.1.2.1)
          calc ab₀.1.1.1 * (ab₀.1.1.1⁻¹ * ab.1.1.1) * ab.1.2.1
              = ab.1.1.1 * ab.1.2.1 := by group
            _ = ab₀.1.1.1 * ab₀.1.2.1 := h1.trans h0.symm
            _ = ab₀.1.1.1 * (ab₀.1.2.1 * ab.1.2.1⁻¹) * ab.1.2.1 := by group
        rw [heq]
        exact Q.toSubgroup.mul_mem ab₀.1.2.2 (Q.toSubgroup.inv_mem ab.1.2.2)⟩
    have htoD_inj : Function.Injective toD := by
      intro x₁ x₂ hx
      have ha : x₁.1.1.1 = x₂.1.1.1 := mul_left_cancel (congrArg Subtype.val hx)
      have hb : x₁.1.2.1 = x₂.1.2.1 := by
        have h1 : x₁.1.1.1 * x₁.1.2.1 = x₂.1.1.1 * x₂.1.2.1 := x₁.2.trans x₂.2.symm
        rw [ha] at h1
        exact mul_left_cancel h1
      apply Subtype.ext
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    have hM_le_D : fibCard s₀ ≤ Nat.card D := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective toD htoD_inj
    change 8 ≤ Nat.card D
    omega
  have hnorm_grow : ∀ (P : Sylow 2 S) (D : Subgroup S),
      D ≤ P.toSubgroup → Nat.card D < 64 →
      2 * Nat.card D ∣ Nat.card (P.toSubgroup ⊓ Subgroup.normalizer (D : Set S) : Subgroup S) := by
    intro P D hDP hD_lt
    let DP : Subgroup P.toSubgroup := D.subgroupOf P.toSubgroup
    have hDP_card : Nat.card DP = Nat.card D :=
      Nat.card_congr
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hDP z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hDP_ne_top : DP ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.card_top, show Nat.card P.toSubgroup = 64 from hP2_card P] at hDP_card
      omega
    have : Group.IsNilpotent P.toSubgroup := P.isPGroup'.isNilpotent
    have hnc_P : NormalizerCondition P.toSubgroup := Group.normalizerCondition_of_isNilpotent
    let NP_D : Subgroup P.toSubgroup := Subgroup.normalizer (DP : Set P.toSubgroup)
    have hDP_lt_NP : DP < NP_D := lt_of_le_of_ne DP.le_normalizer fun heq =>
      hDP_ne_top (normalizerCondition_iff_only_full_group_self_normalizing.mp hnc_P DP heq.symm)
    let PN : Subgroup S := P.toSubgroup ⊓ Subgroup.normalizer (D : Set S)
    have hmap_le : NP_D.map P.toSubgroup.subtype ≤ PN := by
      rintro g ⟨u, hu, rfl⟩
      refine ⟨u.2, ?_⟩
      change u.1 ∈ Subgroup.normalizer (D : Set S)
      rw [Subgroup.mem_normalizer_iff]
      intro z; constructor
      · intro hz
        have h1 := (Subgroup.mem_normalizer_iff.mp hu ⟨z, hDP hz⟩).mp hz
        exact h1
      · intro hz
        have huz_P : u.1 * z * u.1⁻¹ ∈ P.toSubgroup := hDP hz
        have hz_P : z ∈ P.toSubgroup := by
          have h := P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem u.2) huz_P) u.2
          simpa [mul_assoc] using h
        exact (Subgroup.mem_normalizer_iff.mp hu ⟨z, hz_P⟩).mpr hz
    have hNP_card_lt : Nat.card D < Nat.card PN := by
      obtain ⟨u, hu_NP, hu_not_DP⟩ : ∃ u ∈ NP_D, u ∉ DP := by
        by_contra! hall
        exact hDP_lt_NP.ne (le_antisymm hDP_lt_NP.le hall)
      have hD_le_PN : D ≤ PN := le_inf hDP D.le_normalizer
      have hu_PN : u.1 ∈ PN := hmap_le ⟨u, hu_NP, rfl⟩
      have hu_not_D : u.1 ∉ D := hu_not_DP
      by_contra hle_card
      have heq_D_PN := subgroup_eq_of_le_of_card_eq hD_le_PN
        (le_antisymm (Subgroup.card_le_of_le hD_le_PN) (by omega))
      exact hu_not_D (heq_D_PN ▸ hu_PN)
    have hD_dvd_64 : Nat.card D ∣ 64 :=
      (hP2_card P) ▸ Subgroup.card_dvd_of_le hDP
    have hPN_dvd_64 : Nat.card PN ∣ 64 :=
      (hP2_card P) ▸ Subgroup.card_dvd_of_le inf_le_left
    have hD_le64 : Nat.card D ≤ 64 := Nat.le_of_dvd (by decide) hD_dvd_64
    have hPN_le64 : Nat.card PN ≤ 64 := Nat.le_of_dvd (by decide) hPN_dvd_64
    have h : ∀ a b : Fin 65, a.val ∣ 64 → b.val ∣ 64 →
        a.val < b.val → 2 * a.val ∣ b.val := by decide
    exact h ⟨Nat.card D, by omega⟩ ⟨Nat.card PN, by omega⟩
      hD_dvd_64 hPN_dvd_64 hNP_card_lt
  let DistPQ := {pq : Sylow 2 S × Sylow 2 S // pq.1 ≠ pq.2}
  let _ : Fintype DistPQ := Fintype.ofFinite _
  have : Nontrivial (Sylow 2 S) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hn2_eq9]; decide)
  obtain ⟨P_a, P_b, hPab⟩ := exists_pair_ne (Sylow 2 S)
  let intCard (pq : DistPQ) : ℕ := Nat.card (pq.1.1.toSubgroup ⊓ pq.1.2.toSubgroup : Subgroup S)
  obtain ⟨pq_m, _, hpq_sup⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨(P_a, P_b), hPab⟩, Finset.mem_univ _⟩ intCard
  set k_max := intCard pq_m
  have hk_max_ge : ∀ pq : DistPQ, intCard pq ≤ k_max := fun pq => by
    rw [← hpq_sup]; exact Finset.le_sup (f := intCard) (Finset.mem_univ pq)
  have hmax_pair_prop : ∀ (P Q : Sylow 2 S) (hne : P ≠ Q),
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = k_max →
      6 * k_max ∣ Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ∧
      Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ≤ 72 := by
    intro P Q hne hk_eq
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    have hk_D : Nat.card D = k_max := hk_eq
    have hk_ge8 : 8 ≤ k_max := hk_eq ▸ hinf_ge8 P Q
    have hk_lt64 : k_max < 64 := by
      by_contra hge64
      have hle64 : Nat.card D ≤ 64 :=
        Nat.le_of_dvd (by decide) ((hP2_card P) ▸ Subgroup.card_dvd_of_le inf_le_left)
      have hc64 : Nat.card D = 64 := by omega
      have hDP_eq : D = P.toSubgroup := subgroup_eq_of_le_of_card_eq inf_le_left (hc64.trans (hP2_card P).symm)
      have hDQ_eq : D = Q.toSubgroup := subgroup_eq_of_le_of_card_eq inf_le_right (hc64.trans (hP2_card Q).symm)
      exact hne (Sylow.ext (hDP_eq.symm.trans hDQ_eq))
    let N : Subgroup S := Subgroup.normalizer (D : Set S)
    have hN_ne_top : N ≠ ⊤ := by
      intro htop
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hD_top
      · rw [hbot, Subgroup.card_bot] at hk_D; omega
      · rw [hD_top, Subgroup.card_top, hcard] at hk_D; omega
    have hN_le72 : Nat.card N ≤ 72 := hproper_le72 N hN_ne_top
    let PN : Subgroup S := P.toSubgroup ⊓ N
    let QN : Subgroup S := Q.toSubgroup ⊓ N
    have h2k_PN : 2 * k_max ∣ Nat.card PN := hk_D ▸ hnorm_grow P D inf_le_left (hk_D.symm ▸ hk_lt64)
    have h2k_QN : 2 * k_max ∣ Nat.card QN := hk_D ▸ hnorm_grow Q D inf_le_right (hk_D.symm ▸ hk_lt64)
    let _ : Finite (Sylow 2 N) := finite_sylow N 2
    let PN_sub : Subgroup N := PN.subgroupOf N
    let QN_sub : Subgroup N := QN.subgroupOf N
    have hPN_pg : IsPGroup 2 PN_sub := isPGroup_subgroupOf_of_le P.isPGroup' inf_le_left inf_le_right
    have hQN_pg : IsPGroup 2 QN_sub := isPGroup_subgroupOf_of_le Q.isPGroup' inf_le_left inf_le_right
    obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
    obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
    have hT12_ne : T₁ ≠ T₂ := by
      intro hT_eq
      let U : Subgroup S := T₁.toSubgroup.map N.subtype
      have hU_pg : IsPGroup 2 U := T₁.isPGroup'.map N.subtype
      obtain ⟨R, hU_le_R⟩ := hU_pg.exists_le_sylow
      have hPN_le_PR : PN ≤ P.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
      have hQN_le_QR : QN ≤ Q.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
      have hPN_gt : k_max < Nat.card PN := by
        have hpos : 0 < Nat.card PN := Nat.card_pos
        have := Nat.le_of_dvd hpos h2k_PN; omega
      have hQN_gt : k_max < Nat.card QN := by
        have hpos : 0 < Nat.card QN := Nat.card_pos
        have := Nat.le_of_dvd hpos h2k_QN; omega
      have hPR_eq : P = R := by
        by_contra hPR
        have hle := hk_max_ge ⟨(P, R), hPR⟩
        have hgt : k_max < intCard ⟨(P, R), hPR⟩ :=
          lt_of_lt_of_le hPN_gt (Subgroup.card_le_of_le hPN_le_PR)
        omega
      have hQR_eq : Q = R := by
        by_contra hQR
        have hle := hk_max_ge ⟨(Q, R), hQR⟩
        have hgt : k_max < intCard ⟨(Q, R), hQR⟩ :=
          lt_of_lt_of_le hQN_gt (Subgroup.card_le_of_le hQN_le_QR)
        omega
      exact hne (hPR_eq.trans hQR_eq.symm)
    have hn2_N_ge2 : 2 ≤ Nat.card (Sylow 2 N) := by
      have : Nontrivial (Sylow 2 N) := ⟨T₁, T₂, hT12_ne⟩
      exact Finite.one_lt_card
    have h2k_T₁ : 2 * k_max ∣ Nat.card T₁ := by
      have hPN_sub_card : Nat.card PN_sub = Nat.card PN :=
        Nat.card_congr
          { toFun := fun z => ⟨z.1.1, z.2⟩
            invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact h2k_PN.trans (hPN_sub_card.symm ▸ Subgroup.card_dvd_of_le hPN_le_T₁)
    have hidx_gt1 : 1 < T₁.toSubgroup.index := by
      have hdvd_idx := Sylow.card_dvd_index T₁
      have hpos : 0 < T₁.toSubgroup.index := by
        have hm := T₁.toSubgroup.index_mul_card
        have hcN : 0 < Nat.card N := Nat.card_pos
        by_contra h0; have hz : T₁.toSubgroup.index = 0 := by omega
        rw [hz, zero_mul] at hm; omega
      have := Nat.le_of_dvd hpos hdvd_idx
      omega
    have hnot2_idx : ¬ 2 ∣ T₁.toSubgroup.index := T₁.not_dvd_index
    have hidx_dvd_576 : T₁.toSubgroup.index ∣ 576 := by
      have h1 : T₁.toSubgroup.index ∣ Nat.card N := Subgroup.index_dvd_card T₁.toSubgroup
      exact h1.trans (hcard ▸ N.card_subgroup_dvd_card)
    have h3_dvd_idx : 3 ∣ T₁.toSubgroup.index := by
      have hle := (Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card T₁.toSubgroup)).trans hN_le72
      have h : ∀ i : Fin 73, 1 < i.val → ¬ 2 ∣ i.val → i.val ∣ 576 → 3 ∣ i.val := by decide
      exact h ⟨T₁.toSubgroup.index, by omega⟩ hidx_gt1 hnot2_idx hidx_dvd_576
    have h6k_N : 6 * k_max ∣ Nat.card N := by
      rw [← T₁.toSubgroup.index_mul_card]
      obtain ⟨a, ha⟩ := h3_dvd_idx
      obtain ⟨b, hb⟩ := h2k_T₁
      refine ⟨a * b, ?_⟩
      rw [ha, hb]; ring
    exact ⟨h6k_N, hN_le72⟩
  obtain ⟨h6k_m, hNm_le72⟩ := hmax_pair_prop pq_m.1.1 pq_m.1.2 pq_m.2 rfl
  have hk_max_eq8 : k_max = 8 := by
    have hk_ge8 : 8 ≤ k_max := hinf_ge8 pq_m.1.1 pq_m.1.2
    have hpos_Nm : 0 < Nat.card (Subgroup.normalizer ((pq_m.1.1.toSubgroup ⊓ pq_m.1.2.toSubgroup : Subgroup S) : Set S)) :=
      Nat.card_pos
    have h6k_le : 6 * k_max ≤ 72 :=
      (Nat.le_of_dvd hpos_Nm h6k_m).trans hNm_le72
    have hk_dvd64 : k_max ∣ 64 :=
      hP2_card pq_m.1.1 ▸ Subgroup.card_dvd_of_le inf_le_left
    set km := k_max
    change 8 ≤ km at hk_ge8
    change 6 * km ≤ 72 at h6k_le
    change km ∣ 64 at hk_dvd64
    have hkm_le12 : km ≤ 12 := by omega
    interval_cases km <;> omega
  have hall_pair_8_48 : ∀ (P Q : Sylow 2 S), P ≠ Q →
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 8 ∧
      Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) = 48 ∧
      Nat.card (Sylow 2 (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S))) = 3 := by
    intro P Q hne
    have hc8 : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 8 :=
      le_antisymm (hk_max_eq8 ▸ hk_max_ge ⟨(P, Q), hne⟩) (hinf_ge8 P Q)
    obtain ⟨h48_dvd, hle72⟩ := hmax_pair_prop P Q hne (hc8.trans hk_max_eq8.symm)
    rw [hk_max_eq8] at h48_dvd
    let N := Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)
    have hpos : 0 < Nat.card N := Nat.card_pos
    have h48_dvd_N : 48 ∣ Nat.card N := h48_dvd
    have hc48 : Nat.card N = 48 := by
      obtain ⟨m, hm⟩ := h48_dvd_N
      have hle_N : Nat.card N ≤ 72 := hle72
      have hm1 : m = 1 := by omega
      rw [hm, hm1, mul_one]
    let _ : Finite (Sylow 2 N) := finite_sylow N 2
    let T₀ : Sylow 2 N := Classical.arbitrary _
    have hT₀_card : Nat.card T₀ = 16 :=
      sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hc48 T₀
    have hT₀_idx : T₀.toSubgroup.index = 3 := by
      have hm := T₀.toSubgroup.index_mul_card
      change T₀.toSubgroup.index * Nat.card T₀ = Nat.card N at hm
      rw [hT₀_card, hc48] at hm; omega
    have hn2_dvd3 : Nat.card (Sylow 2 N) ∣ 3 := hT₀_idx ▸ Sylow.card_dvd_index T₀
    have hn2_ge2_N : 2 ≤ Nat.card (Sylow 2 N) := by
      by_contra hlt2
      have hsub : Subsingleton (Sylow 2 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hPN_dvd : 16 ∣ Nat.card (P.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := hnorm_grow P (P.toSubgroup ⊓ Q.toSubgroup) inf_le_left (by rw [hc8]; decide)
        rwa [hc8] at h0
      let PN_sub : Subgroup N := (P.toSubgroup ⊓ N).subgroupOf N
      have hPN_pg : IsPGroup 2 PN_sub := isPGroup_subgroupOf_of_le P.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
      let QN_sub : Subgroup N := (Q.toSubgroup ⊓ N).subgroupOf N
      have hQN_pg : IsPGroup 2 QN_sub := isPGroup_subgroupOf_of_le Q.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
      have hT_eq : T₁ = T₂ := Subsingleton.elim T₁ T₂
      obtain ⟨R, hU_le_R⟩ := (T₁.isPGroup'.map N.subtype).exists_le_sylow
      have hPN_card_ge16 : 16 ≤ Nat.card (P.toSubgroup ⊓ N : Subgroup S) :=
        Nat.le_of_dvd Nat.card_pos hPN_dvd
      have hQN_dvd : 16 ∣ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := hnorm_grow Q (P.toSubgroup ⊓ Q.toSubgroup) inf_le_right (by rw [hc8]; decide)
        rwa [hc8] at h0
      have hQN_card_ge16 : 16 ≤ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) :=
        Nat.le_of_dvd Nat.card_pos hQN_dvd
      have hPR : P = R := by
        by_contra hnePR
        have hcPR := le_antisymm (hk_max_eq8 ▸ hk_max_ge ⟨(P, R), hnePR⟩) (hinf_ge8 P R)
        have hlePR : P.toSubgroup ⊓ N ≤ P.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
        have := Subgroup.card_le_of_le hlePR
        omega
      have hQR : Q = R := by
        by_contra hneQR
        have hcQR := le_antisymm (hk_max_eq8 ▸ hk_max_ge ⟨(Q, R), hneQR⟩) (hinf_ge8 Q R)
        have hleQR : Q.toSubgroup ⊓ N ≤ Q.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
        have := Subgroup.card_le_of_le hleQR
        omega
      exact hne (hPR.trans hQR.symm)
    have hn2_eq3 : Nat.card (Sylow 2 N) = 3 := by
      have hle3 := Nat.le_of_dvd (by decide) hn2_dvd3
      set c := Nat.card (Sylow 2 N); interval_cases c <;> omega
    exact ⟨hc8, hc48, hn2_eq3⟩
  let D₀ : Subgroup S := P_a.toSubgroup ⊓ P_b.toSubgroup
  let _ : Fintype D₀ := Fintype.ofFinite _
  have h2_D₀ : 2 ∣ Fintype.card D₀ := by
    rw [← Nat.card_eq_fintype_card, (hall_pair_8_48 P_a P_b hPab).1]; decide
  obtain ⟨d₀, hd₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_D₀
  let d : S := d₀.1
  have hord_d : orderOf d = 2 :=
    (orderOf_injective D₀.subtype Subtype.val_injective d₀).trans hd₀_ord
  have hd_ne1 : d ≠ 1 := fun h => by rw [h, orderOf_one] at hord_d; omega
  have hd_sq : d ^ 2 = 1 := hord_d ▸ pow_orderOf_eq_one d
  let φ_syl : S →* Equiv.Perm (Sylow 2 S) := MulAction.toPermHom S (Sylow 2 S)
  have hfix_syl_iff : ∀ (g : S) (P : Sylow 2 S), φ_syl g P = P ↔ g ∈ P.toSubgroup := by
    intro g P
    change g • P = P ↔ g ∈ P.toSubgroup
    rw [← hnorm_eq_self P]
    exact Sylow.smul_eq_iff_mem_normalizer
  have hφ_syl_inj : Function.Injective φ_syl := by
    have hker_ne_top : φ_syl.ker ≠ ⊤ := by
      intro htop
      have hP_top : P_a.toSubgroup = ⊤ := eq_top_iff.mpr fun g _ => by
        have hg : φ_syl g P_a = P_a := by rw [MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)]; rfl
        exact (hfix_syl_iff g P_a).mp hg
      have hc := hP2_card P_a
      change Nat.card P_a.toSubgroup = 64 at hc
      rw [hP_top, Subgroup.card_top, hcard] at hc; omega
    have hbot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ_syl.ker inferInstance).resolve_right hker_ne_top
    exact (MonoidHom.ker_eq_bot_iff φ_syl).mp hbot
  have hsign_d : Equiv.Perm.sign (φ_syl d) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ_syl
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    have hd_ker : d ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp hd_ker
  let F := Function.fixedPoints (φ_syl d)
  have hPa_F : P_a ∈ F := (hfix_syl_iff d P_a).mpr d₀.2.1
  have hPb_F : P_b ∈ F := (hfix_syl_iff d P_b).mpr d₀.2.2
  have hr_ge2 : 2 ≤ Fintype.card F := by
    have : Nontrivial F := ⟨⟨P_a, hPa_F⟩, ⟨P_b, hPb_F⟩, fun h => hPab (congrArg Subtype.val h)⟩
    exact Fintype.one_lt_card
  have hcard_Syl9 : Fintype.card (Sylow 2 S) = 9 := by
    rw [← Nat.card_eq_fintype_card, hn2_eq9]
  have hr_lt9 : Fintype.card F < 9 := by
    by_contra hge9
    have hge9' : 9 ≤ Fintype.card F := not_lt.mp hge9
    have hle9 : Fintype.card F ≤ 9 := by
      have := Fintype.card_le_of_injective (Subtype.val : F → Sylow 2 S) Subtype.val_injective
      rwa [hcard_Syl9] at this
    have hall_fix : ∀ P : Sylow 2 S, φ_syl d P = P := by
      have hbij : Function.Bijective (Subtype.val : F → Sylow 2 S) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subtype.val_injective, (le_antisymm hle9 hge9').trans hcard_Syl9.symm⟩
      intro P; obtain ⟨z, rfl⟩ := hbij.2 P; exact z.2
    have hφd_one : φ_syl d = 1 := Equiv.ext hall_fix
    exact hd_ne1 (hφ_syl_inj (hφd_one.trans (map_one φ_syl).symm))
  have hr_odd : Fintype.card F % 2 = 1 := by
    let Td : Subgroup S := Subgroup.zpowers d
    have hTd_pg : IsPGroup 2 Td := IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hord_d])
    have hmod : Nat.card (Sylow 2 S) ≡ Nat.card (MulAction.fixedPoints Td (Sylow 2 S)) [MOD 2] :=
      hTd_pg.card_modEq_card_fixedPoints (Sylow 2 S)
    have hset_eq : MulAction.fixedPoints Td (Sylow 2 S) = F := by
      ext P; constructor
      · intro hP; exact hP ⟨d, Subgroup.mem_zpowers d⟩
      · intro hP ⟨g, hg⟩
        change g • P = P
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        clear hg
        have hdP : d • P = P := hP
        induction n with
        | zero => simp
        | succ k ih => rw [zpow_add, zpow_one, mul_smul, hdP, ih]
        | pred k ih =>
          have hd_inv : d⁻¹ = d := inv_eq_of_mul_eq_one_right (by rwa [← sq])
          rw [zpow_sub, zpow_one, mul_smul, hd_inv, hdP, ih]
    rw [hn2_eq9, hset_eq, Nat.card_eq_fintype_card] at hmod
    have hm : 9 % 2 = Fintype.card F % 2 := hmod
    omega
  have hr_eq5 : Fintype.card F = 5 := by
    have hφd_sq : (φ_syl d) ^ 2 = 1 := by rw [← map_pow, hd_sq, map_one]
    set r := Fintype.card F
    have hsign_eq : (1 : ℤˣ) = (-1) ^ ((9 - r) / 2) := by
      have hs := Equiv.Perm.sign_of_pow_two_eq_one hφd_sq
      rwa [hcard_Syl9, hsign_d] at hs
    interval_cases r
    · exact absurd hr_odd (by decide)
    · exact absurd hsign_eq (by decide)
    · exact absurd hr_odd (by decide)
    · rfl
    · exact absurd hr_odd (by decide)
    · exact absurd hsign_eq (by decide)
    · exact absurd hr_odd (by decide)
  let FPairs := {pq : F × F // pq.1 ≠ pq.2}
  let _ : Fintype FPairs := Fintype.ofFinite _
  have hcard_FPairs : Fintype.card FPairs = 20 := by
    have hsum : Fintype.card ({pq : F × F // pq.1 = pq.2} ⊕ FPairs) = Fintype.card (F × F) :=
      Fintype.card_congr (Equiv.sumCompl (fun pq : F × F => pq.1 = pq.2))
    have hdiag : Fintype.card {pq : F × F // pq.1 = pq.2} = Fintype.card F :=
      Fintype.card_congr
        { toFun := fun pq => pq.1.1
          invFun := fun u => ⟨(u, u), rfl⟩
          left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
          right_inv := fun _ => rfl }
    rw [Fintype.card_sum, hdiag, Fintype.card_prod, hr_eq5] at hsum
    omega
  let intSub (pq : FPairs) : Subgroup S := pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup
  let Im := Set.range intSub
  let _ : Fintype Im := Fintype.ofFinite _
  let intSubIm (pq : FPairs) : Im := ⟨intSub pq, ⟨pq, rfl⟩⟩
  have hfib_card6 : ∀ D_im : Im, Fintype.card {pq : FPairs // intSubIm pq = D_im} = 6 := by
    rintro ⟨D', pq₀, rfl⟩
    let P₁ := pq₀.1.1.1
    let Q₁ := pq₀.1.2.1
    have hP1Q1_ne : P₁ ≠ Q₁ := fun h => pq₀.2 (Subtype.ext h)
    obtain ⟨hD'_card8, hND'_card48, hn2_ND'_eq3⟩ := hall_pair_8_48 P₁ Q₁ hP1Q1_ne
    let ND' := Subgroup.normalizer ((P₁.toSubgroup ⊓ Q₁.toSubgroup : Subgroup S) : Set S)
    let _ : Finite (Sylow 2 ND') := finite_sylow ND' 2
    let _ : Fintype (Sylow 2 ND') := Fintype.ofFinite _
    let D'_val : Subgroup S := P₁.toSubgroup ⊓ Q₁.toSubgroup
    have hD'_val_card8 : Nat.card D'_val = 8 := hD'_card8
    have hd_mem_D' : d ∈ D'_val :=
      ⟨(hfix_syl_iff d P₁).mp pq₀.1.1.2, (hfix_syl_iff d Q₁).mp pq₀.1.2.2⟩
    let GoodF := {R : F // D'_val ≤ R.1.toSubgroup}
    let _ : Fintype GoodF := Fintype.ofFinite _
    have hGood_to_Syl : ∀ R : GoodF, ∃! T : Sylow 2 ND',
        ((R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = T.toSubgroup := by
      intro R
      have h16_dvd : 16 ∣ Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := hnorm_grow R.1.1 D'_val R.2 (by rw [hD'_val_card8]; decide)
        rwa [hD'_val_card8] at h0
      let RN_sub : Subgroup ND' := (R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND'
      have hRN_card_ge16 : 16 ≤ Nat.card RN_sub := by
        have heq : Nat.card RN_sub = Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) :=
          Nat.card_congr
            { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [heq]
        exact Nat.le_of_dvd Nat.card_pos h16_dvd
      have hRN_pg : IsPGroup 2 RN_sub :=
        isPGroup_subgroupOf_of_le R.1.1.isPGroup' inf_le_left inf_le_right
      obtain ⟨T, hRN_le_T⟩ := hRN_pg.exists_le_sylow
      have hT_card16 : Nat.card T = 16 :=
        sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hND'_card48 T
      have hRN_le_16 : Nat.card RN_sub ≤ 16 :=
        (Subgroup.card_le_of_le hRN_le_T).trans (le_of_eq hT_card16)
      have hRN_eq_T : RN_sub = T.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hRN_le_T
          ((le_antisymm hRN_le_16 hRN_card_ge16).trans hT_card16.symm)
      exact ⟨T, hRN_eq_T, fun T' hT' => Sylow.ext (hRN_eq_T.symm.trans hT').symm⟩
    let toSyl (R : GoodF) : Sylow 2 ND' := (hGood_to_Syl R).choose
    have htoSyl_inj : Function.Injective toSyl := by
      intro R₁ R₂ hT
      by_contra hneR
      have hne_syl : R₁.1.1 ≠ R₂.1.1 := fun h => hneR (Subtype.ext (Subtype.ext h))
      have hc8 := (hall_pair_8_48 R₁.1.1 R₂.1.1 hne_syl).1
      have h1 := (hGood_to_Syl R₁).choose_spec.1
      have h2 := (hGood_to_Syl R₂).choose_spec.1
      rw [show (hGood_to_Syl R₁).choose = toSyl R₁ from rfl, hT] at h1
      have heq_sub : ((R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') =
          ((R₂.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') := h1.trans h2.symm
      have hle_int : (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) ≤ R₁.1.1.toSubgroup ⊓ R₂.1.1.toSubgroup := by
        intro z hz
        refine ⟨hz.1, ?_⟩
        have hz_sub : (⟨z, hz.2⟩ : ND') ∈ (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := hz
        rw [heq_sub] at hz_sub
        exact hz_sub.1
      have h16_dvd : 16 ∣ Nat.card (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := hnorm_grow R₁.1.1 D'_val R₁.2 (by rw [hD'_val_card8]; decide)
        rwa [hD'_val_card8] at h0
      have h16_le := (Nat.le_of_dvd Nat.card_pos h16_dvd).trans (Subgroup.card_le_of_le hle_int)
      omega
    have htoSyl_surj : Function.Surjective toSyl := by
      intro T
      let D'_N : Subgroup ND' := D'_val.subgroupOf ND'
      have hD'_N_norm : D'_N.Normal := Subgroup.normal_in_normalizer
      have hD'_pg : IsPGroup 2 D'_N :=
        isPGroup_subgroupOf_of_le P₁.isPGroup' inf_le_left D'_val.le_normalizer
      obtain ⟨T_ext, hD'_le_Text⟩ := hD'_pg.exists_le_sylow
      have hD'_le_T : D'_N ≤ T.toSubgroup := by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq ND' T_ext T
        intro z hz
        have hgz : g⁻¹ * z * g ∈ D'_N := hD'_N_norm.conj_mem' z hz g
        have h1 : g⁻¹ * z * g ∈ T_ext.toSubgroup := hD'_le_Text hgz
        exact ⟨g⁻¹ * z * g, h1, by simp [MulAut.conj_apply]; group⟩
      obtain ⟨R_syl, hT_le_Rsyl⟩ := (T.isPGroup'.map ND'.subtype).exists_le_sylow
      have hD'_le_Rsyl : D'_val ≤ R_syl.toSubgroup := by
        intro z hz
        exact hT_le_Rsyl ⟨⟨z, D'_val.le_normalizer hz⟩, hD'_le_T hz, rfl⟩
      have hRsyl_F : R_syl ∈ F := (hfix_syl_iff d R_syl).mpr (hD'_le_Rsyl hd_mem_D')
      let R_good : GoodF := ⟨⟨R_syl, hRsyl_F⟩, hD'_le_Rsyl⟩
      refine ⟨R_good, ?_⟩
      have hT_le_RN : T.toSubgroup ≤ (R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := by
        intro z hz
        exact ⟨hT_le_Rsyl ⟨z, hz, rfl⟩, z.2⟩
      have hT_card16 : Nat.card T = 16 :=
        sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hND'_card48 T
      have hchoose_card16 : Nat.card (toSyl R_good) = 16 :=
        sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hND'_card48 (toSyl R_good)
      have hRN_eq := (hGood_to_Syl R_good).choose_spec.1
      change ((R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = (toSyl R_good).toSubgroup at hRN_eq
      rw [hRN_eq] at hT_le_RN
      exact (Sylow.ext (subgroup_eq_of_le_of_card_eq hT_le_RN (hT_card16.trans hchoose_card16.symm))).symm
    have hcard_GoodF : Fintype.card GoodF = 3 := by
      rw [Fintype.card_of_bijective ⟨htoSyl_inj, htoSyl_surj⟩, ← Nat.card_eq_fintype_card, hn2_ND'_eq3]
    let eFib : {pq : FPairs // intSubIm pq = ⟨D'_val, pq₀, rfl⟩} ≃ {ab : GoodF × GoodF // ab.1 ≠ ab.2} :=
      { toFun := fun ⟨pq, hpq⟩ =>
          have heqD : pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup = D'_val := congrArg Subtype.val hpq
          ⟨(⟨pq.1.1, heqD ▸ inf_le_left⟩, ⟨pq.1.2, heqD ▸ inf_le_right⟩),
            fun h => pq.2 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨a, b⟩, hab⟩ =>
          have hab_F : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          have hab_syl : a.1.1 ≠ b.1.1 := fun h => hab_F (Subtype.ext h)
          ⟨⟨(a.1, b.1), hab_F⟩, Subtype.ext (by
            change a.1.1.toSubgroup ⊓ b.1.1.toSubgroup = D'_val
            exact (subgroup_eq_of_le_of_card_eq (le_inf a.2 b.2)
              (hD'_card8.trans (hall_pair_8_48 a.1.1 b.1.1 hab_syl).1.symm)).symm)⟩
        left_inv := fun ⟨⟨⟨a, b⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, _⟩ => rfl }
    have hGoodPairs : Fintype.card {ab : GoodF × GoodF // ab.1 ≠ ab.2} = 6 := by
      have hsum : Fintype.card ({ab : GoodF × GoodF // ab.1 = ab.2} ⊕ {ab : GoodF × GoodF // ab.1 ≠ ab.2}) =
          Fintype.card (GoodF × GoodF) :=
        Fintype.card_congr (Equiv.sumCompl (fun ab : GoodF × GoodF => ab.1 = ab.2))
      have hdiag : Fintype.card {ab : GoodF × GoodF // ab.1 = ab.2} = Fintype.card GoodF :=
        Fintype.card_congr
          { toFun := fun ab => ab.1.1
            invFun := fun u => ⟨(u, u), rfl⟩
            left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
            right_inv := fun _ => rfl }
      rw [Fintype.card_sum, hdiag, Fintype.card_prod, hcard_GoodF] at hsum
      omega
    exact (Fintype.card_congr eFib).trans hGoodPairs
  have hdiv6 : 6 ∣ 20 := by
    have hsig : Fintype.card (Σ D_im : Im, {pq : FPairs // intSubIm pq = D_im}) = Fintype.card FPairs :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv intSubIm)
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun D_im _ => hfib_card6 D_im,
      Finset.sum_const, smul_eq_mul, hcard_FPairs] at hsig
    exact ⟨(Finset.univ : Finset Im).card, by rw [mul_comm]; exact hsig.symm⟩
  exact absurd hdiv6 (by decide)



lemma sylow_prime_zpowers {S : Type*} [Group S] [Finite S]
    {p : ℕ} (hp : p.Prime) (P : Sylow p S) (hcard : Nat.card P = p)
    {a : S} (ha : a ∈ P.toSubgroup) (ha_ne : a ≠ 1) :
    Subgroup.zpowers a = P.toSubgroup := by
  have hdiv : orderOf a ∣ p := by
    have h : orderOf (⟨a, ha⟩ : P) ∣ Nat.card P.toSubgroup :=
      orderOf_dvd_natCard (⟨a, ha⟩ : P)
    rw [show Nat.card P.toSubgroup = p from hcard] at h
    have heq : orderOf a = orderOf (⟨a, ha⟩ : P) :=
      orderOf_injective P.toSubgroup.subtype Subtype.val_injective (⟨a, ha⟩ : P)
    exact heq.symm ▸ h
  have hord : orderOf a = p :=
    (hp.eq_one_or_self_of_dvd _ hdiv).resolve_left (fun h => ha_ne (orderOf_eq_one_iff.mp h))
  exact subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr ha)
    (by rw [Nat.card_zpowers, hord, show Nat.card P.toSubgroup = p from hcard])

/-- A Sylow subgroup of prime order acts regularly on the other Sylow subgroups
when their total number is `p + 1`. An involution in its normalizer fixes exactly
two Sylow subgroups and centralizes no nonidentity element of the given Sylow. -/
lemma fixed_sylows_of_involution {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hpodd : p % 2 = 1)
    (P : Sylow p S) (hP : Nat.card P = p) (hn : Nat.card (Sylow p S) = p + 1)
    (hev : 2 ∣ Nat.card (Subgroup.normalizer (P : Set S))) :
    ∃ t : S, orderOf t = 2 ∧ t ∈ Subgroup.normalizer (P : Set S) ∧
      Nat.card (Function.fixedPoints ((MulAction.toPermHom S (Sylow p S)) t)) = 2 ∧
      ∀ a ∈ P.toSubgroup, Commute t a → a = 1 := by
  classical
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite _
  let φ := MulAction.toPermHom S (Sylow p S)
  let N := Subgroup.normalizer (P : Set S)
  let _ : Fintype N := Fintype.ofFinite _
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : 2 ∣ Fintype.card N := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨t₀, ht₀⟩ := exists_prime_orderOf_dvd_card 2 h2
  let t : S := t₀.1
  have ht : orderOf t = 2 := (orderOf_injective N.subtype Subtype.val_injective t₀).trans ht₀
  have ht_ne : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht; omega
  have htP : t • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr t₀.2
  let F := Function.fixedPoints (φ t)
  let _ : Fintype F := Fintype.ofFinite _
  have hPF : P ∈ F := htP
  have hF_even : Fintype.card F % 2 = 0 := by
    let T := Subgroup.zpowers t
    have hT : IsPGroup 2 T := IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, ht])
    have hsets : MulAction.fixedPoints T (Sylow p S) = F := by
      ext R
      constructor
      · intro hR
        exact hR ⟨t, Subgroup.mem_zpowers t⟩
      · intro hR u
        exact (Subgroup.zpowers_le.mpr (show t ∈ MulAction.stabilizer S R from hR)) u.2
    have hm := hT.card_modEq_card_fixedPoints (Sylow p S)
    rw [hsets, hn, Nat.card_eq_fintype_card] at hm
    change (p + 1) % 2 = Fintype.card F % 2 at hm
    omega
  have hF_two : 1 < Fintype.card F := by
    have hpos := Fintype.card_pos_iff.mpr (show Nonempty F from ⟨⟨P, hPF⟩⟩)
    omega
  have : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp hF_two
  obtain ⟨Q₀, hQP₀⟩ := exists_ne (⟨P, hPF⟩ : F)
  let Q : Sylow p S := Q₀.1
  have hQP : Q ≠ P := fun h => hQP₀ (Subtype.ext h)
  have htQ : t • Q = Q := Q₀.2
  have hfree : ∀ a ∈ P.toSubgroup, a • Q = Q → a = 1 := by
    intro a ha hfix
    by_contra hne
    have hmem : a ∈ P.toSubgroup ⊓ Subgroup.normalizer (Q : Set S) :=
      ⟨ha, Sylow.smul_eq_iff_mem_normalizer.mp hfix⟩
    rw [P.isPGroup'.inf_normalizer_sylow Q] at hmem
    have hle : P.toSubgroup ≤ Q.toSubgroup := by
      rw [← sylow_prime_zpowers hp P hP ha hne]
      exact Subgroup.zpowers_le.mpr hmem.2
    exact hQP (Sylow.ext (subgroup_eq_of_le_of_card_eq hle (hP.trans
      ((Nat.card_congr (P.equiv Q).toEquiv).symm.trans hP).symm))).symm
  have hPfix : ∀ a ∈ P.toSubgroup, a • P = P := fun a ha =>
    Sylow.smul_eq_iff_mem_normalizer.mpr (P.le_normalizer ha)
  let X := {R : Sylow p S // R ≠ P}
  let _ : Fintype P.toSubgroup := Fintype.ofFinite _
  let _ : Fintype X := Fintype.ofFinite _
  let orb (a : P.toSubgroup) : X := ⟨(a : S) • Q, fun h => hQP (by
    have h' := congrArg (fun R : Sylow p S => (a : S)⁻¹ • R) h
    rwa [inv_smul_smul, hPfix _ (P.toSubgroup.inv_mem a.2)] at h')⟩
  have horb_inj : Function.Injective orb := by
    intro a b h
    have h' : (a : S) • Q = (b : S) • Q := congrArg Subtype.val h
    have h'' := congrArg (fun R : Sylow p S => (a : S)⁻¹ • R) h'
    rw [inv_smul_smul, ← mul_smul] at h''
    exact Subtype.ext (inv_mul_eq_one.mp (hfree _
      (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem a.2) b.2) h''.symm))
  have hX : Fintype.card X = p := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun R : Sylow p S => R = P))
    change Fintype.card ({R : Sylow p S // R = P} ⊕ X) = Fintype.card (Sylow p S) at h
    rw [Fintype.card_sum, Fintype.card_unique, ← Nat.card_eq_fintype_card (α := Sylow p S), hn] at h
    omega
  have horb_surj : Function.Surjective orb :=
    ((Fintype.bijective_iff_injective_and_card orb).mpr
      ⟨horb_inj, by rw [hX, ← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = p from hP]⟩).2
  have hfaithful : Function.Injective φ := by
    have hker : φ.ker ≠ ⊤ := by
      intro h
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S P Q
      have hg' : φ g = 1 := MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top g)
      exact hQP (hg.symm.trans (by change φ g P = P; rw [hg']; rfl))
    exact (MonoidHom.ker_eq_bot_iff φ).mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker)
  have hcentralizes : ∀ a ∈ P.toSubgroup, Commute t a → a = 1 := by
    intro a ha hcomm
    by_contra hne
    have hz := sylow_prime_zpowers hp P hP ha hne
    have hφ : φ t = 1 := by
      apply Equiv.ext
      intro R
      change t • R = R
      by_cases hR : R = P
      · rwa [hR]
      obtain ⟨u, hu⟩ := horb_surj ⟨R, hR⟩
      have hu' : (u : S) • Q = R := congrArg Subtype.val hu
      have hu_z : (u : S) ∈ Subgroup.zpowers a := by rw [hz]; exact u.2
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu_z
      rw [← hu', ← hk, ← mul_smul, (hcomm.zpow_right k).eq, mul_smul, htQ]
    exact ht_ne (hfaithful (hφ.trans (map_one φ).symm))
  have hfixed : ∀ R : Sylow p S, R ∈ F ↔ R = P ∨ R = Q := by
    intro R
    constructor
    · intro hR
      by_cases hRP : R = P
      · exact Or.inl hRP
      right
      obtain ⟨a, ha⟩ := horb_surj ⟨R, hRP⟩
      have ha' : (a : S) • Q = R := congrArg Subtype.val ha
      have hconj : t * (a : S) * t⁻¹ ∈ P.toSubgroup :=
        (Subgroup.mem_normalizer_iff.mp t₀.2 (a : S)).mp a.2
      have hact : (t * (a : S) * t⁻¹) • Q = (a : S) • Q := by
        have hti : t⁻¹ • Q = Q := by rw [inv_smul_eq_iff, htQ]
        rw [mul_smul, hti, mul_smul, ha']
        exact hR
      have hca : t * (a : S) * t⁻¹ = (a : S) :=
        congrArg Subtype.val (horb_inj (Subtype.ext hact : orb ⟨_, hconj⟩ = orb a))
      have hcomm : Commute t (a : S) := by
        change t * (a : S) = (a : S) * t
        calc t * (a : S) = (t * (a : S) * t⁻¹) * t := by group
          _ = (a : S) * t := by rw [hca]
      have ha1 := hcentralizes (a : S) a.2 hcomm
      rw [← ha', ha1, one_smul]
    · rintro (rfl | rfl)
      · exact hPF
      · exact htQ
  refine ⟨t, ht, t₀.2, ?_, hcentralizes⟩
  change Nat.card F = 2
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm ?_ hF_two
  let f (R : F) : Fin 2 := if R.1 = P then 0 else 1
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rcases (hfixed a.1).mp a.2 with ha | ha <;>
      rcases (hfixed b.1).mp b.2 with hb | hb
    · exact ha.trans hb.symm
    · simp [f, ha, hb, hQP] at hab
    · simp [f, ha, hb, hQP] at hab
    · exact ha.trans hb.symm
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- Filter the possible Sylow numbers by divisibility, congruence and the degree
of the faithful action on the cosets of the normalizer. -/
lemma sylow_normalizer_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m r : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hk : k ≠ 0) (hm : 0 < m) (hpm : ¬ p ∣ m) (hcard : Nat.card S = p ^ k * m)
    (P : Sylow p S)
    (honly : ∀ d : Fin (m + 1), 2 ≤ d.val → d.val ∣ m → d.val % p = 1 →
      2 * (p ^ k * m) ∣ d.val.factorial → d.val = r) :
    Nat.card P = p ^ k ∧ (Subgroup.normalizer (P : Set S)).index = r := by
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hc := sylow_card_of_eq_pow_mul p k m hp hm.ne' hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have h := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at h
    rw [hc, hcard, mul_comm (p ^ k) m] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) h
  let N := Subgroup.normalizer (P : Set S)
  let d := Nat.card (Sylow p S)
  have hN : N.index = d := (Sylow.card_eq_index_normalizer P).symm
  have hd := hidx ▸ Sylow.card_dvd_index P
  have hd2 : 2 ≤ d := two_le_card_sylow hnc hp
    (hcard.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p hk) m)
  have hmod : d % p = 1 := Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hN_ne : N ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hN
    omega
  have hfact : 2 * (p ^ k * m) ∣ d.factorial := by
    simpa only [hcard, hN] using two_mul_card_dvd_index_factorial hnc N hN_ne
  refine ⟨hc, hN.trans ?_⟩
  exact honly ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd2 hd hmod hfact

lemma impossible_sylow_involution_sign {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hp4 : p % 4 = 3) (P : Sylow p S) (hc : Nat.card P = p)
    (hn : Nat.card (Sylow p S) = p + 1)
    (hev : 2 ∣ Nat.card (Subgroup.normalizer (P : Set S))) : False := by
  classical
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite _
  obtain ⟨t, ht, _, hfix, _⟩ := fixed_sylows_of_involution hp (by omega) P hc hn hev
  let φ := MulAction.toPermHom S (Sylow p S)
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hker : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hb | htop
    · exfalso
      apply hnc
      have hinj := (MonoidHom.ker_eq_bot_iff ψ).mp hb
      exact ⟨⟨fun a b => hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hs : Equiv.Perm.sign (φ t) = 1 :=
    show ψ t = 1 from MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top t)
  have hsq : (φ t) ^ 2 = 1 := by rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have hsign := Equiv.Perm.sign_of_pow_two_eq_one hsq
  change Nat.card (Function.fixedPoints (φ t)) = 2 at hfix
  have hfix' : Fintype.card (Function.fixedPoints (φ t)) = 2 :=
    Nat.card_eq_fintype_card.symm.trans hfix
  rw [hs, ← Nat.card_eq_fintype_card (α := Sylow p S), hn, hfix'] at hsign
  have hodd : Odd ((p + 1 - 2) / 2) := ⟨(p - 3) / 4, by omega⟩
  rw [hodd.neg_one_pow] at hsign
  exact absurd hsign (by decide)

lemma not_simple_card_528 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 528) : False := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 S := Classical.arbitrary _
  obtain ⟨hc, hidx⟩ := sylow_normalizer_index hnc 11 1 48 12 (by decide)
    (by decide) (by decide) (by decide) hcard P (by decide)
  have hn := (Sylow.card_eq_index_normalizer P).trans hidx
  have hN := (Subgroup.normalizer (P : Set S)).index_mul_card
  rw [hidx, hcard] at hN
  exact impossible_sylow_involution_sign hnc (by decide) (by decide) P hc hn (by omega)

lemma not_simple_card_540 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 540) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 S := Classical.arbitrary _
  obtain ⟨hc, hidx⟩ := sylow_normalizer_index hnc 5 1 108 36 (by decide)
    (by decide) (by decide) (by decide) hcard P (by decide)
  let N := Subgroup.normalizer (P : Set S)
  have hN : Nat.card N = 15 := by
    have h := N.index_mul_card
    rw [show N.index = 36 from hidx, hcard] at h
    omega
  let _ : IsCyclic P.toSubgroup := isCyclic_of_prime_card (show Nat.card P.toSubgroup = 5 from hc)
  let C := Subgroup.centralizer (P : Set S)
  have h4 : C.relIndex N ∣ 4 := by
    have h := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective P.toSubgroup.normalizerMonoidHom)
    rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index_eq_card, ← Subgroup.relIndex,
      IsCyclic.card_mulAut, show Nat.card P.toSubgroup = 5 from hc] at h
    exact h
  have h15 : C.relIndex N ∣ 15 := hN ▸ Subgroup.relIndex_dvd_card C N
  have hC : N ≤ C := Subgroup.relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes (by decide) h15 h4)
  exact false_of_normalizer_le_centralizer hnc (by decide) P (by rw [hc]; decide) hC

lemma not_simple_card_560 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 560) : False := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 S := Classical.arbitrary _
  obtain ⟨hc, hidx⟩ := sylow_normalizer_index hnc 7 1 80 8 (by decide)
    (by decide) (by decide) (by decide) hcard P (by decide)
  have hn := (Sylow.card_eq_index_normalizer P).trans hidx
  have hN := (Subgroup.normalizer (P : Set S)).index_mul_card
  rw [hidx, hcard] at hN
  exact impossible_sylow_involution_sign hnc (by decide) (by decide) P hc hn (by omega)

lemma not_simple_card_600 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 600) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 S := Classical.arbitrary _
  obtain ⟨_, hidx⟩ := sylow_normalizer_index hnc 5 2 24 0 (by decide)
    (by decide) (by decide) (by decide) hcard P (by decide)
  have hN := (Subgroup.normalizer (P : Set S)).index_mul_card
  rw [hidx, hcard, zero_mul] at hN
  exact (by decide : ¬ 0 = 600) hN

/-- For order 612 the centralizer of an involution in a Sylow 17 normalizer has
order at most four. Its orbit on the two fixed Sylow subgroups has size at most
two, and its point stabilizer embeds into the normalizer modulo its Sylow. -/
lemma not_simple_card_612
    (hBF : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], ¬ IsMulCommutative G →
      ∀ t₀ : G, orderOf t₀ = 2 →
        ∃ H : Subgroup G, H ≠ ⊤ ∧
          H.index ≤ Nat.card (Subgroup.centralizer ({t₀} : Set G)) ^ 2 ∧
          2 * Nat.card G ∣ H.index.factorial)
    {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 612) : False := by
  classical
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let _ : Finite (Sylow 17 S) := finite_sylow S 17
  let P : Sylow 17 S := Classical.arbitrary _
  obtain ⟨hc, hidx⟩ := sylow_normalizer_index hnc 17 1 36 18 (by decide)
    (by decide) (by decide) (by decide) hcard P (by decide)
  let N := Subgroup.normalizer (P : Set S)
  have hn := (Sylow.card_eq_index_normalizer P).trans hidx
  have hN : Nat.card N = 34 := by
    have h := N.index_mul_card
    rw [show N.index = 18 from hidx, hcard] at h
    omega
  obtain ⟨t, ht, htN, hfix, hcomm⟩ := fixed_sylows_of_involution (by decide) (by decide)
    P hc hn (show 2 ∣ Nat.card N by rw [hN]; decide)
  let C := Subgroup.centralizer ({t} : Set S)
  let K := MulAction.stabilizer C P
  let X := MulAction.orbit C P
  let F := Function.fixedPoints ((MulAction.toPermHom S (Sylow 17 S)) t)
  have htP : t • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr htN
  have hX : Nat.card X ≤ 2 := by
    let toF (Q : X) : F := ⟨Q.1, by
      obtain ⟨g, hg⟩ := Q.2
      change (g : S) • P = Q.1 at hg
      have htg : t * (g : S) = (g : S) * t :=
        (Subgroup.mem_centralizer_singleton_iff.mp g.2).symm
      change t • Q.1 = Q.1
      rw [← hg, ← mul_smul, htg, mul_smul, htP]⟩
    have hi : Function.Injective toF := fun _ _ h => Subtype.ext (congrArg (fun q : F => q.val) h)
    exact (Nat.card_le_card_of_injective toF hi).trans (le_of_eq hfix)
  let PN := P.toSubgroup.subgroupOf N
  have : PN.Normal := Subgroup.normal_in_normalizer
  have hPN : Nat.card PN = 17 := (Nat.card_congr
    { toFun := fun x => (⟨x.1.1, x.2⟩ : P)
      invFun := fun x => ⟨⟨x.1, P.le_normalizer x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans hc
  have hq : Nat.card (N ⧸ PN) = 2 := by
    have h := PN.index_mul_card
    rw [Subgroup.index_eq_card, hPN, hN] at h
    omega
  have hK : Nat.card K ≤ 2 := by
    let toN (g : K) : N := ⟨g.1.1, Sylow.smul_eq_iff_mem_normalizer.mp g.2⟩
    let proj (g : K) : N ⧸ PN := QuotientGroup.mk (toN g)
    have hi : Function.Injective proj := by
      intro a b h
      have hab : (a.1 : S)⁻¹ * (b.1 : S) ∈ P.toSubgroup :=
        show (toN a)⁻¹ * toN b ∈ PN from QuotientGroup.eq.mp h
      have habC : (a.1 : S)⁻¹ * (b.1 : S) ∈ C := C.mul_mem (C.inv_mem a.1.2) b.1.2
      have h1 := hcomm _ hab (Subgroup.mem_centralizer_singleton_iff.mp habC).symm
      exact Subtype.ext (Subtype.ext (inv_mul_eq_one.mp h1))
    exact (Nat.card_le_card_of_injective proj hi).trans (le_of_eq hq)
  have hC : Nat.card C ≤ 4 := calc
    Nat.card C = Nat.card X * Nat.card K := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup C P).symm
    _ ≤ 4 := Nat.mul_le_mul hX hK
  obtain ⟨H, _, hindex, hdiv⟩ := hBF S hnc t ht
  have hIndex_le : H.index ≤ 16 := hindex.trans (Nat.pow_le_pow_left hC 2)
  have h17_dvd : 17 ∣ H.index.factorial := (show 17 ∣ 2 * Nat.card S by rw [hcard]; decide).trans hdiv
  have h17_le := (Nat.Prime.dvd_factorial (by decide : Nat.Prime 17)).mp h17_dvd
  omega

theorem no_simple_between_504_and_660
    (hBF : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], ¬ IsMulCommutative G →
      ∀ t₀ : G, orderOf t₀ = 2 →
        ∃ H : Subgroup G, H ≠ ⊤ ∧
          H.index ≤ Nat.card (Subgroup.centralizer ({t₀} : Set G)) ^ 2 ∧
          2 * Nat.card G ∣ H.index.factorial)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hdvd : 4 ∣ Nat.card S)
    (hlo : 504 < Nat.card S) (hhi : Nat.card S < 660) : False := by
  obtain ⟨q, hq⟩ := hdvd
  have hqlo : 126 < q := by omega
  have hqhi : q < 165 := by omega
  interval_cases q
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 127 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_prime_pow hnc 2 9 (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 43 1 12 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_prime_mul_self_norm hnc 13 40 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 131 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_528 hnc (by omega)
  · exact not_card_eq_pow_mul_unique_sylow hnc 7 1 76 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 67 1 8 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_540 hnc (by omega)
  · exact not_card_eq_pow_mul_unique_sylow hnc 17 1 32 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 137 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_prime_mul_self_norm hnc 23 24 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 139 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_560 hnc (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 47 1 12 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 71 1 8 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_unique_sylow hnc 11 1 52 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_576 hnc (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 29 1 20 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 73 1 8 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 7 2 12 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 37 1 16 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 149 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_600 hnc (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 151 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_unique_sylow hnc 19 1 32 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_612 hBF hnc (by omega)
  · exact not_card_eq_prime_mul_self_norm hnc 11 56 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 31 1 20 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_unique_sylow hnc 13 1 48 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 157 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 79 1 8 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 53 1 12 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 2 7 5 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_unique_sylow hnc 23 1 28 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 3 4 8 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 163 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 41 1 16 (by norm_num) (by decide) (by decide) (by decide) (by omega)

end OMA.EvenSimple504To660

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro hBF S _ _ _ hnc hdvd hlo hhi
  exact OMA.EvenSimple504To660.no_simple_between_504_and_660 hBF S hnc hdvd hlo hhi
