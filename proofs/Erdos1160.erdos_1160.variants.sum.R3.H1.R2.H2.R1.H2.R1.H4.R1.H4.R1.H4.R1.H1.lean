import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Group
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

namespace OMA.EvenSimple364To500

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  let _ : Fintype K := Fintype.ofFinite K
  let inc : H → K := fun x => ⟨x.1, hle x.2⟩
  have hinc_inj : Function.Injective inc := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : K → G) h)
  let _ : Fintype H := Fintype.ofFinite H
  have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
    ⟨hinc_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]⟩
  apply le_antisymm hle
  intro x hx
  obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
  have hxy : y.1 = x := congrArg Subtype.val hy
  exact hxy ▸ y.2

lemma card_subgroupOf_eq {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    Nat.card (A.subgroupOf B) = Nat.card A :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma card_dvd_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A ∣ Nat.card B := by
  rw [← card_subgroupOf_eq h]
  exact (A.subgroupOf B).card_subgroup_dvd_card

lemma isPGroup_subgroupOf_of_le {G : Type*} [Group G] {p : ℕ} {P A B : Subgroup G}
    (hP : IsPGroup p P) (hAP : A ≤ P) (_hAB : A ≤ B) :
    IsPGroup p (A.subgroupOf B) := by
  intro x
  obtain ⟨k, hk⟩ := hP ⟨x.1.1, hAP x.2⟩
  refine ⟨k, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (Subtype.val : P → G) hk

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
  exact Subgroup.mem_center_iff.mp (by rw [htop]; trivial) a

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := by rw [htop]; trivial
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * Nat.card S ∣ H.index.factorial := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  let m := H.index
  have hcard_Q : Fintype.card (S ⧸ H) = m := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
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
  let φ_alt : S →* alternatingGroup (Fin m) :=
    { toFun := fun x => ⟨φ x, hmem_alt x⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b) }
  have hφ_alt_inj : Function.Injective φ_alt := fun a b h => hφ_inj (congrArg Subtype.val h)
  have hS_eq : Nat.card S = Nat.card φ_alt.range := Nat.card_congr (Equiv.ofInjective φ_alt hφ_alt_inj)
  have hdvd_alt : Nat.card S ∣ Nat.card (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have hperm_le1 : Nat.card (Equiv.Perm (Fin m)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      interval_cases m <;> decide
    have hS_le1 : Nat.card S ≤ 1 :=
      (Nat.card_le_card_of_injective φ hφ_inj).trans hperm_le1
    have hgt1 : 1 < Nat.card S := Finite.one_lt_card
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have halt_mul : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  obtain ⟨d, hd⟩ := hdvd_alt
  refine ⟨d, ?_⟩
  rw [← halt_mul, hd, mul_assoc]

lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
  have hcardP : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
  have hP_gt1 : 1 < Nat.card P := by
    rw [hcardP]
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ < p ^ (Nat.card S).factorization p := Nat.pow_lt_pow_right hp.one_lt hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot
    change Nat.card P.toSubgroup > 1 at hP_gt1
    rw [hbot, Subgroup.card_bot] at hP_gt1; omega
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_pow : Nat.card S = p ^ (Nat.card S).factorization p := by
    change Nat.card P.toSubgroup = _ at hcardP
    rw [htop, Subgroup.card_top] at hcardP; exact hcardP
  exact not_card_prime_pow hnc p _ hp hS_pow

lemma sylow_card_of_eq_pow_mul {G : Type*} [Group G] [Finite G]
    (p k m : ℕ) (hp : p.Prime) (hm_pos : 0 < m) (hndvd : ¬ p ∣ m)
    (hcard : Nat.card G = p ^ k * m) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∀ P : Sylow p G, Nat.card P = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  intro P
  rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_pos hp.pos k).ne' hm_pos.ne',
    Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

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
  have hS_pow : Nat.card S = p ^ (Nat.card S).factorization p :=
    hm.symm.trans P.card_eq_multiplicity
  exact not_card_prime_pow hnc p _ hp hS_pow

/-- Standard Sylow + `2*|S| ∣ n_p!` filter: if no `d > 1` dividing `m` with `d % p = 1`
satisfies `2 * (p ^ k * m) ∣ d!`, then `|S| ≠ p ^ k * m`. -/
lemma not_card_eq_pow_mul_no_valid_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hno : ∀ d : Fin (m + 1), 1 < d.val → d.val ∣ m → d.val % p = 1 →
      ¬ (2 * (p ^ k * m) ∣ d.val.factorial))
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd hm0 hdvd
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = Nat.card (Sylow p S) := (Sylow.card_eq_index_normalizer P).symm
  have hN_ne_top : N ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN_idx; omega
  have hdvd_fact := two_mul_card_dvd_index_factorial hnc N hN_ne_top
  rw [hcard, hN_idx] at hdvd_fact
  exact hno ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ (by dsimp; omega) hdvd hmod hdvd_fact

/-- Core Burnside-fixed-point structure for `k ∈ {1, 2}`: for `P : Sylow p S`, `N = N_S(P)`,
and `C_N = (C_S(P)).subgroupOf N`, the quotient index `r_idx = [N : C_N]` satisfies `1 < r_idx`,
`r_idx ∣ m / n_p`, `Nat.card N = r_idx * Nat.card C_N`, and every prime `q ∣ r_idx` divides `p^k - 1`. -/
lemma sylow_index_centralizer_primes_dvd {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hk12 : k = 1 ∨ k = 2) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) :
    let d := Nat.card (Sylow p S)
    let N := Subgroup.normalizer (P : Set S)
    let C_N := (Subgroup.centralizer (P : Set S)).subgroupOf N
    ∃ r_idx : ℕ, 1 < r_idx ∧ r_idx ∣ (m / d) ∧
      Nat.card N = p ^ k * (m / d) ∧
      Nat.card N = r_idx * Nat.card C_N ∧
      (∀ q : ℕ, q.Prime → q ∣ r_idx → q ∣ p ^ k - 1) := by
  classical
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by rcases hk12 with rfl | rfl <;> decide)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard P
  have hP_gt1 : 1 < Nat.card P := by
    rw [hP_card]
    rcases hk12 with rfl | rfl
    · rw [pow_one]; exact hp.one_lt
    · calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
        _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by decide)
  have hP_comm : ∀ a b : P.toSubgroup, a * b = b * a := by
    rcases hk12 with rfl | rfl
    · rw [pow_one] at hP_card
      have hc := isCyclic_of_prime_card hP_card
      obtain ⟨g, hg⟩ := hc.exists_generator
      intro a b
      obtain ⟨na, rfl⟩ := hg a
      obtain ⟨nb, rfl⟩ := hg b
      rw [← zpow_add, add_comm, zpow_add]
    · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hP_card).is_comm.comm
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  let d := Nat.card (Sylow p S)
  have hdvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = d := (Sylow.card_eq_index_normalizer P).symm
  have hN_card : Nat.card N = p ^ k * (m / d) := by
    have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    have hmul := N.index_mul_card
    rw [hN_idx, hcard, ← hm_eq] at hmul
    have h1 : d * Nat.card N = d * (p ^ k * (m / d)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  let C_N : Subgroup N := (Subgroup.centralizer (P : Set S)).subgroupOf N
  have hP_le_CN : P.toSubgroup.subgroupOf N ≤ C_N := fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (hP_comm ⟨y, hy⟩ ⟨x.1, hx⟩)
  let P_non1 := {u : P.toSubgroup // u.1 ≠ 1}
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  have hcard_Pnon1 : Nat.card P_non1 = p ^ k - 1 := by
    rw [Nat.card_eq_fintype_card]
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun u : P.toSubgroup => u.1 = 1))
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = p ^ k from hP_card] at hsum
    have hone : Nat.card {u : P.toSubgroup // u.1 = 1} = 1 :=
      @Nat.card_unique _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨_, _⟩, hx⟩ ⟨⟨_, _⟩, hy⟩ => Subtype.ext (Subtype.ext (hx.trans hy.symm))⟩
    rw [hone, Nat.card_eq_fintype_card] at hsum
    change 1 + Fintype.card P_non1 = p ^ k at hsum
    omega
  let conjPerm : N →* Equiv.Perm P_non1 :=
    { toFun := fun g =>
        { toFun := fun u =>
            ⟨⟨g.1 * u.1.1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2 u.1.1).mp u.1.2⟩,
              fun h1 => u.2 (by
                have := congrArg (fun z : S => g.1⁻¹ * z * g.1) h1
                dsimp at this; group at this; exact this)⟩
          invFun := fun u =>
            ⟨⟨g.1⁻¹ * u.1.1 * g.1, by
                have hm := (Subgroup.mem_normalizer_iff.mp (N.inv_mem g.2) u.1.1).mp u.1.2
                simpa using hm⟩,
              fun h1 => u.2 (by
                have := congrArg (fun z : S => g.1 * z * g.1⁻¹) h1
                dsimp at this; group at this; exact this)⟩
          left_inv := fun u => by apply Subtype.ext; apply Subtype.ext; dsimp; group
          right_inv := fun u => by apply Subtype.ext; apply Subtype.ext; dsimp; group }
      map_one' := by ext; dsimp; group
      map_mul' := fun a b => by ext; dsimp; group }
  have hker_eq : conjPerm.ker = C_N := by
    ext g
    rw [MonoidHom.mem_ker]
    constructor
    · intro hg
      refine Subgroup.mem_centralizer_iff.mpr fun u hu => ?_
      by_cases hu1 : u = 1
      · subst hu1; group
      · have hfix := congrArg (fun π : Equiv.Perm P_non1 => (π ⟨⟨u, hu⟩, hu1⟩).1.1) hg
        dsimp [conjPerm] at hfix
        calc u * g.1 = g.1 * u * g.1⁻¹ * g.1 := by rw [hfix]
          _ = g.1 * u := by group
    · intro hg
      ext u
      dsimp [conjPerm]
      have hc : u.1.1 * g.1 = g.1 * u.1.1 := Subgroup.mem_centralizer_iff.mp hg u.1.1 u.1.2
      calc g.1 * u.1.1 * g.1⁻¹ = u.1.1 * g.1 * g.1⁻¹ := by rw [hc]
        _ = u.1.1 := by group
  let R := conjPerm.range
  have hquot : Nat.card (N ⧸ conjPerm.ker) = Nat.card R :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange conjPerm).toEquiv
  have hmul_N := Subgroup.card_eq_card_quotient_mul_card_subgroup conjPerm.ker
  rw [hquot, hker_eq] at hmul_N
  have hR_dvd_md : Nat.card R ∣ m / d := by
    have hmul_N' := hmul_N
    rw [hN_card] at hmul_N'
    have hpk_dvd_CN : p ^ k ∣ Nat.card C_N := by
      have hPN_card : Nat.card (P.toSubgroup.subgroupOf N) = p ^ k :=
        (card_subgroupOf_eq P.le_normalizer).trans hP_card
      exact hPN_card ▸ card_dvd_of_le hP_le_CN
    obtain ⟨c_cn, hcn⟩ := hpk_dvd_CN
    refine ⟨c_cn, ?_⟩
    have h1 : p ^ k * (m / d) = p ^ k * (Nat.card R * c_cn) := by
      rw [hmul_N', hcn]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h1
  have hR_gt1 : 1 < Nat.card R := by
    by_contra hle1
    have hc1 : Nat.card R = 1 := le_antisymm (by omega) Nat.card_pos
    have hR_bot : R = ⊥ := Subgroup.card_eq_one.mp hc1
    have hNP : N ≤ Subgroup.centralizer (P : Set S) := by
      intro g hg
      have hmem : conjPerm ⟨g, hg⟩ ∈ R := ⟨⟨g, hg⟩, rfl⟩
      rw [hR_bot, Subgroup.mem_bot] at hmem
      have hker : (⟨g, hg⟩ : N) ∈ C_N := hker_eq ▸ MonoidHom.mem_ker.mpr hmem
      exact hker
    exact false_of_normalizer_le_centralizer hnc hp P hP_gt1 hNP
  refine ⟨Nat.card R, hR_gt1, hR_dvd_md, hN_card, hmul_N, fun q hq_prime hq_dvd_R => ?_⟩
  have hq_dvd_md : q ∣ m / d := dvd_trans hq_dvd_R hR_dvd_md
  have hq_ne_p : q ≠ p := by
    intro hqp
    rw [hqp] at hq_dvd_md
    exact hpm (dvd_trans hq_dvd_md (Nat.div_dvd_of_dvd hdvd))
  let _ : Fintype R := Fintype.ofFinite R
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_dvd_Rfin : q ∣ Fintype.card R := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card q hq_dvd_Rfin
  obtain ⟨g, hg_σ⟩ := σ.2
  let Tq : Subgroup (Equiv.Perm P_non1) := Subgroup.zpowers σ.1
  have hord_σ1 : orderOf σ.1 = q :=
    (orderOf_injective R.subtype Subtype.val_injective σ).trans hσ_ord
  have hTq_pg : IsPGroup q Tq :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hord_σ1])
  have hmod_fix : Nat.card P_non1 ≡ Nat.card (MulAction.fixedPoints Tq P_non1) [MOD q] :=
    hTq_pg.card_modEq_card_fixedPoints P_non1
  let Fix_P : Subgroup P.toSubgroup :=
    { carrier := {u : P.toSubgroup | g.1 * u.1 * g.1⁻¹ = u.1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change g.1 * (a.1 * b.1) * g.1⁻¹ = a.1 * b.1
        calc g.1 * (a.1 * b.1) * g.1⁻¹ = (g.1 * a.1 * g.1⁻¹) * (g.1 * b.1 * g.1⁻¹) := by group
          _ = a.1 * b.1 := by rw [ha, hb]
      inv_mem' := fun {a} ha => by
        change g.1 * a.1⁻¹ * g.1⁻¹ = a.1⁻¹
        calc g.1 * a.1⁻¹ * g.1⁻¹ = (g.1 * a.1 * g.1⁻¹)⁻¹ := by group
          _ = a.1⁻¹ := by rw [ha] }
  have hfix_set_eq : MulAction.fixedPoints Tq P_non1 = {u : P_non1 | u.1 ∈ Fix_P} := by
    ext u; constructor
    · intro hu
      have h1 := hu ⟨σ.1, Subgroup.mem_zpowers σ.1⟩
      change σ.1 u = u at h1
      rw [← hg_σ] at h1
      exact congrArg (fun v : P_non1 => v.1.1) h1
    · intro hu ⟨π, hπ⟩
      change π u = u
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hπ
      clear hπ
      have h1 : σ.1 u = u := by
        rw [← hg_σ]; apply Subtype.ext; apply Subtype.ext; exact hu
      induction n with
      | zero => simp
      | succ n' ih =>
        change (σ.1 ^ ((n' : ℤ) + 1)) u = u
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, h1, ih]
      | pred n' ih =>
        have hinv : σ.1⁻¹ u = u := by
          have := congrArg (fun x => (σ.1⁻¹ : Equiv.Perm P_non1) x) h1
          simpa using this.symm
        change (σ.1 ^ (-(n' : ℤ) - 1)) u = u
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hinv, ih]
  have hcard_Fix_non1 : Nat.card {u : P_non1 // u.1 ∈ Fix_P} = Nat.card Fix_P - 1 := by
    let e : {u : P_non1 // u.1 ∈ Fix_P} ≃ {v : Fix_P // v.1.1 ≠ 1} :=
      { toFun := fun ⟨⟨u, hu1⟩, huf⟩ => ⟨⟨u, huf⟩, hu1⟩
        invFun := fun ⟨⟨u, huf⟩, hu1⟩ => ⟨⟨u, hu1⟩, huf⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    let _ : Fintype Fix_P := Fintype.ofFinite Fix_P
    rw [Nat.card_eq_fintype_card]
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun v : Fix_P => v.1.1 = 1))
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at hsum
    have hone : Nat.card {v : Fix_P // v.1.1 = 1} = 1 :=
      @Nat.card_unique _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨⟨_, _⟩, _⟩, hx⟩ ⟨⟨⟨_, _⟩, _⟩, hy⟩ =>
        Subtype.ext (Subtype.ext (Subtype.ext (hx.trans hy.symm)))⟩
    rw [hone, Nat.card_eq_fintype_card] at hsum
    change 1 + Fintype.card {v : Fix_P // v.1.1 ≠ 1} = Nat.card Fix_P at hsum
    omega
  rw [hcard_Pnon1, hfix_set_eq] at hmod_fix
  change p ^ k - 1 ≡ Nat.card {u : P_non1 // u.1 ∈ Fix_P} [MOD q] at hmod_fix
  rw [hcard_Fix_non1] at hmod_fix
  have hFix_dvd : Nat.card Fix_P ∣ p ^ k := by
    have hd := Fix_P.card_subgroup_dvd_card
    rwa [show Nat.card P.toSubgroup = p ^ k from hP_card] at hd
  have hFix_ne_pk : Nat.card Fix_P ≠ p ^ k := by
    intro hpk
    have hFix_top : Fix_P = ⊤ :=
      subgroup_eq_of_le_of_card_eq le_top (by rw [Subgroup.card_top, show Nat.card P.toSubgroup = p ^ k from hP_card]; exact hpk)
    have hσ1 : σ.1 = 1 := by
      rw [← hg_σ]; ext u
      have hu : u.1 ∈ Fix_P := by rw [hFix_top]; trivial
      exact hu
    rw [hσ1, orderOf_one] at hord_σ1
    exact absurd hord_σ1 hq_prime.ne_one.symm
  obtain ⟨j, hj_le, hFix_pj⟩ := (Nat.dvd_prime_pow hp).mp hFix_dvd
  have hj_lt : j < k := lt_of_le_of_ne hj_le (fun hjk => hFix_ne_pk (hjk ▸ hFix_pj))
  rcases hk12 with rfl | rfl
  · have hj0 : j = 0 := by omega
    rw [hj0, pow_zero] at hFix_pj
    rw [hFix_pj, Nat.sub_self] at hmod_fix
    exact Nat.modEq_zero_iff_dvd.mp hmod_fix
  · have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · rw [pow_zero] at hFix_pj
      rw [hFix_pj, Nat.sub_self] at hmod_fix
      exact Nat.modEq_zero_iff_dvd.mp hmod_fix
    · rw [pow_one] at hFix_pj
      rw [hFix_pj] at hmod_fix
      have hle_sub : p - 1 ≤ p ^ 2 - 1 :=
        Nat.sub_le_sub_right (Nat.le_self_pow (by decide) p) 1
      have hdvd_diff : q ∣ (p ^ 2 - 1) - (p - 1) :=
        (Nat.modEq_iff_dvd' hle_sub).mp hmod_fix.symm
      have hdiff_eq : (p ^ 2 - 1) - (p - 1) = p * (p - 1) := by
        rcases p with _ | p'
        · exact absurd hp Nat.not_prime_zero
        · have hsq : (p' + 1) ^ 2 = p' * p' + 2 * p' + 1 := by ring
          rw [hsq, Nat.add_sub_cancel, Nat.add_sub_cancel]
          have hsub : p' * p' + 2 * p' - p' = p' * p' + p' := by omega
          rw [hsub]; ring
      rw [hdiff_eq] at hdvd_diff
      rcases hq_prime.dvd_mul.mp hdvd_diff with hqp | hqp1
      · exact absurd ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq_prime.ne_one) hq_ne_p
      · have hmul_sq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
          rcases p with _ | p'
          · exact absurd hp Nat.not_prime_zero
          · have hsq : (p' + 1) ^ 2 = p' * (p' + 2) + 1 := by ring
            rw [hsq, Nat.add_sub_cancel, Nat.add_sub_cancel]
        rw [hmul_sq]
        exact dvd_mul_of_dvd_left hqp1 (p + 1)

lemma sylow_not_coprime_aut {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hk12 : k = 1 ∨ k = 2) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) :
    Nat.gcd (p ^ k - 1) (m / Nat.card (Sylow p S)) ≠ 1 := by
  let _ : Finite (Sylow p S) := finite_sylow S p
  let P : Sylow p S := Classical.arbitrary _
  obtain ⟨r_idx, hr_gt1, hr_dvd_md, _, _, hr_primes⟩ :=
    sylow_index_centralizer_primes_dvd hnc p k m hp hk12 hm0 hpm hcard P
  intro hgcd1
  let q := r_idx.minFac
  have hq : q.Prime := Nat.minFac_prime hr_gt1.ne'
  have hqr : q ∣ r_idx := Nat.minFac_dvd r_idx
  have hq_gcd : q ∣ Nat.gcd (p ^ k - 1) (m / Nat.card (Sylow p S)) :=
    Nat.dvd_gcd (hr_primes q hq hqr) (dvd_trans hqr hr_dvd_md)
  rw [hgcd1] at hq_gcd
  exact hq.not_dvd_one hq_gcd

lemma not_card_eq_prime_or_sq_mul_coprime_aut {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk12 : k = 1 ∨ k = 2)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hcop : ∀ d : Fin (m + 1), 1 < d.val → d.val ∣ m → d.val % p = 1 →
      2 * (p ^ k * m) ∣ d.val.factorial → Nat.gcd (p ^ k - 1) (m / d.val) = 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by rcases hk12 with rfl | rfl <;> decide)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  let d := Nat.card (Sylow p S)
  have hdvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : d % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : d ≤ m := Nat.le_of_dvd hm0 hdvd
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = d := (Sylow.card_eq_index_normalizer P).symm
  have hN_ne_top : N ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN_idx; omega
  have hdvd_fact := two_mul_card_dvd_index_factorial hnc N hN_ne_top
  rw [hcard, hN_idx] at hdvd_fact
  exact sylow_not_coprime_aut hnc p k m hp hk12 hm0 hpm hcard
    (hcop ⟨d, Nat.lt_succ_of_le hle⟩ (by dsimp; omega) hdvd hmod hdvd_fact)

/-- Upgraded Frobenius Sylow Intersection Congruence (`n_p ≡ 1 (mod p^2)` with strict `1 < r < d`
and `k = 2` Burnside coprime-automorphism pre-filter): -/
lemma not_card_eq_pow_mul_frobenius_strict {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk2 : 2 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hfrob : ∀ d : ℕ, d ∣ m → 1 < d → d % p = 1 →
      2 * (p ^ k * m) ∣ d.factorial →
      (k = 2 → Nat.gcd (p ^ 2 - 1) (m / d) ≠ 1) →
      (d - 1) % (p ^ 2) ≠ 0 ∧
      ∀ c : ℕ, c ∣ m → 1 < c → c < m → 2 * (p ^ k * m) ∣ (m / c).factorial →
        ∀ r : ℕ, r ∣ c → 1 < r → r < d → r % p ≠ 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  have hP_card : ∀ P : Sylow p S, Nat.card P = p ^ k :=
    sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard
  let P₀ : Sylow p S := Classical.arbitrary _
  have hidx : P₀.toSubgroup.index = m := by
    have hmul := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hmul
    rw [hP_card P₀, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  let d := Nat.card (Sylow p S)
  have hdvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P₀
  have hmod : d % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : d ≤ m := Nat.le_of_dvd hm0 hdvd
  let N₀ := Subgroup.normalizer (P₀ : Set S)
  have hN0_idx : N₀.index = d := (Sylow.card_eq_index_normalizer P₀).symm
  have hN0_ne_top : N₀ ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN0_idx; omega
  have hdvd_fact := two_mul_card_dvd_index_factorial hnc N₀ hN0_ne_top
  rw [hcard, hN0_idx] at hdvd_fact
  have hk2_cop : k = 2 → Nat.gcd (p ^ 2 - 1) (m / d) ≠ 1 := by
    rintro rfl
    exact sylow_not_coprime_aut hnc p 2 m hp (Or.inr rfl) hm0 hpm hcard
  obtain ⟨hnot_mod_sq, hno_proper_c⟩ :=
    hfrob d hdvd (by omega) hmod hdvd_fact hk2_cop
  -- Conjugation action of `P₀.toSubgroup` on `Compl := {Q : Sylow p S // Q ≠ P₀}` (`d - 1` elements)
  let Compl := {Q : Sylow p S // Q ≠ P₀}
  have hcard_Compl : Fintype.card Compl = d - 1 := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun Q : Sylow p S => Q = P₀))
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at hsum
    have hone : Nat.card {Q : Sylow p S // Q = P₀} = 1 :=
      @Nat.card_unique _ ⟨⟨P₀, rfl⟩⟩ ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ => Subtype.ext (hx.trans hy.symm)⟩
    rw [hone, Nat.card_eq_fintype_card] at hsum
    change 1 + Fintype.card Compl = d at hsum
    omega
  let actP0 : MulAction P₀.toSubgroup Compl :=
    { smul := fun g q => ⟨g.1 • q.1, fun heq => q.2 (by
        have h1 : g.1⁻¹ • (g.1 • q.1) = g.1⁻¹ • P₀ := congrArg (g.1⁻¹ • ·) heq
        rw [inv_smul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr (P₀.le_normalizer (P₀.toSubgroup.inv_mem g.2))] at h1
        exact h1)⟩
      one_smul := fun q => Subtype.ext (one_smul S q.1)
      mul_smul := fun a b q => Subtype.ext (mul_smul a.1 b.1 q.1) }
  let _ : MulAction P₀.toSubgroup Compl := actP0
  -- Orbit decomposition of `Compl` under `P₀.toSubgroup`: cannot have `p ^ 2` dividing every orbit size!
  let OrbQuot := Quotient (MulAction.orbitRel P₀.toSubgroup Compl)
  let _ : Fintype OrbQuot := Fintype.ofFinite OrbQuot
  obtain ⟨q₀, hnot_p2_orb⟩ : ∃ q₀ : Compl, ¬ (p ^ 2 ∣ Fintype.card (MulAction.orbit P₀.toSubgroup q₀)) := by
    by_contra! hall_p2
    let eSig : (Σ o : OrbQuot, {q : Compl // Quotient.mk _ q = o}) ≃ Compl :=
      Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel P₀.toSubgroup Compl))
    have hsum_eq : Fintype.card Compl = ∑ o : OrbQuot, Fintype.card {q : Compl // Quotient.mk _ q = o} := by
      rw [← Fintype.card_congr eSig, Fintype.card_sigma]
    have hp2_fib : ∀ o : OrbQuot, p ^ 2 ∣ Fintype.card {q : Compl // Quotient.mk _ q = o} := fun o => by
      obtain ⟨q, rfl⟩ := Quotient.exists_rep o
      have hset : {x : Compl | Quotient.mk (MulAction.orbitRel P₀.toSubgroup Compl) x = Quotient.mk _ q} =
          MulAction.orbit P₀.toSubgroup q := by
        ext x; exact Quotient.eq
      have heq_card : Fintype.card {x : Compl // Quotient.mk _ x = Quotient.mk _ q} =
          Fintype.card (MulAction.orbit P₀.toSubgroup q) :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun x => Set.ext_iff.mp hset x)
      rw [heq_card]
      exact hall_p2 q
    have hp2_sum : p ^ 2 ∣ Fintype.card Compl := by
      rw [hsum_eq]; exact Finset.dvd_sum fun o _ => hp2_fib o
    rw [hcard_Compl] at hp2_sum
    exact hnot_mod_sq (Nat.mod_eq_zero_of_dvd hp2_sum)
  let Q : Sylow p S := q₀.1
  have hQ_ne : Q ≠ P₀ := q₀.2
  -- Show `P₀.toSubgroup ⊓ Subgroup.normalizer (Q : Set S) = P₀.toSubgroup ⊓ Q.toSubgroup`
  let N_Q := Subgroup.normalizer (Q : Set S)
  have hstab_eq_inf : (P₀.toSubgroup ⊓ N_Q : Subgroup S) = P₀.toSubgroup ⊓ Q.toSubgroup := by
    apply le_antisymm
    · intro x hx
      refine ⟨hx.1, ?_⟩
      let Q_NQ : Subgroup N_Q := Q.toSubgroup.subgroupOf N_Q
      have hQNQ_norm : Q_NQ.Normal := Subgroup.normal_in_normalizer
      have hQNQ_card : Nat.card Q_NQ = p ^ k := (card_subgroupOf_eq Q.le_normalizer).trans (hP_card Q)
      have hQNQ_pg : IsPGroup p Q_NQ := isPGroup_subgroupOf_of_le Q.isPGroup' le_rfl Q.le_normalizer
      obtain ⟨R₀, hQ_le_R0⟩ := hQNQ_pg.exists_le_sylow
      have hR0_dvd_pk : Nat.card R₀.toSubgroup ∣ p ^ k := by
        obtain ⟨P_ext, hle_ext⟩ := (R₀.isPGroup'.map N_Q.subtype).exists_le_sylow
        have hcm : Nat.card (R₀.toSubgroup.map N_Q.subtype) = Nat.card R₀.toSubgroup :=
          Subgroup.card_map_of_injective N_Q.subtype_injective
        rw [← hcm]; exact (hP_card P_ext) ▸ card_dvd_of_le hle_ext
      have hR0_card : Nat.card R₀.toSubgroup = p ^ k :=
        Nat.dvd_antisymm hR0_dvd_pk (hQNQ_card ▸ card_dvd_of_le hQ_le_R0)
      have hQ_eq_R0 : Q_NQ = R₀.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hQ_le_R0 (hQNQ_card.trans hR0_card.symm)
      have hR0_norm : R₀.toSubgroup.Normal := hQ_eq_R0 ▸ hQNQ_norm
      have hPNQ_pg : IsPGroup p ((P₀.toSubgroup ⊓ N_Q).subgroupOf N_Q) :=
        isPGroup_subgroupOf_of_le P₀.isPGroup' inf_le_left inf_le_right
      obtain ⟨R₁, hle_R1⟩ := hPNQ_pg.exists_le_sylow
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N_Q R₀ R₁
      have hx_gR0 : (⟨x, hx.2⟩ : N_Q) ∈ (g • R₀).toSubgroup := hle_R1 hx
      obtain ⟨y, hy, hyx⟩ := hx_gR0
      have hg_mem : g * y * g⁻¹ ∈ R₀.toSubgroup := hR0_norm.conj_mem y hy g
      have heq_gy : g * y * g⁻¹ = ⟨x, hx.2⟩ := by
        simpa [MulAut.conj_apply] using hyx
      rw [heq_gy, ← hQ_eq_R0] at hg_mem
      exact hg_mem
    · exact inf_le_inf_left P₀.toSubgroup Q.le_normalizer
  -- Orbit-stabilizer gives `Fintype.card (orbit P₀ q₀) = ((P₀ ⊓ Q).subgroupOf P₀).index`!
  let Stab := MulAction.stabilizer P₀.toSubgroup q₀
  have hStab_eq : Stab = (P₀.toSubgroup ⊓ Q.toSubgroup).subgroupOf P₀.toSubgroup := by
    ext g
    change g • q₀ = q₀ ↔ g.1 ∈ P₀.toSubgroup ∧ g.1 ∈ Q.toSubgroup
    rw [Subtype.ext_iff]
    change g.1 • Q = Q ↔ _
    rw [Sylow.smul_eq_iff_mem_normalizer]
    have hmem : (g.1 ∈ P₀.toSubgroup ∧ g.1 ∈ N_Q) ↔ (g.1 ∈ P₀.toSubgroup ∧ g.1 ∈ Q.toSubgroup) :=
      SetLike.ext_iff.mp hstab_eq_inf g.1
    exact ⟨fun hg => (hmem.mp ⟨g.2, hg⟩), fun hg => (hmem.mpr hg).2⟩
  have horb_card : Fintype.card (MulAction.orbit P₀.toSubgroup q₀) = Stab.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P₀.toSubgroup q₀)
  have hStab_idx_dvd : Stab.index ∣ p ^ k := by
    have hm_s := Stab.index_mul_card
    rw [show Nat.card P₀.toSubgroup = p ^ k from hP_card P₀] at hm_s
    exact ⟨Nat.card Stab, hm_s.symm⟩
  obtain ⟨j, hj_le, hStab_pj⟩ := (Nat.dvd_prime_pow hp).mp hStab_idx_dvd
  have hj_ne0 : j ≠ 0 := by
    intro hj0
    rw [hj0, pow_zero] at hStab_pj
    have hStab_top : Stab = ⊤ := Subgroup.index_eq_one.mp hStab_pj
    have hP0_le_Q : P₀.toSubgroup ≤ Q.toSubgroup := fun x hx => by
      have hm_top : (⟨x, hx⟩ : P₀.toSubgroup) ∈ Stab := by rw [hStab_top]; trivial
      rw [hStab_eq] at hm_top
      exact hm_top.2
    exact hQ_ne (Sylow.ext (subgroup_eq_of_le_of_card_eq hP0_le_Q ((hP_card P₀).trans (hP_card Q).symm))).symm
  have hj_lt2 : j < 2 := by
    by_contra hge2_j
    apply hnot_p2_orb
    rw [horb_card, hStab_pj]
    exact Nat.pow_dvd_pow p (by omega)
  have hj1 : j = 1 := by omega
  rw [hj1, pow_one] at hStab_pj
  -- Hence `D := P₀ ⊓ Q` has `Nat.card D = p ^ (k - 1)`, index `p` in both `P₀` and `Q`, hence normal in both!
  let D : Subgroup S := P₀.toSubgroup ⊓ Q.toSubgroup
  have hD_card : Nat.card D = p ^ (k - 1) := by
    have hm_s := Stab.index_mul_card
    rw [hStab_pj, hStab_eq, card_subgroupOf_eq inf_le_left, show Nat.card P₀.toSubgroup = p ^ k from hP_card P₀] at hm_s
    have hpk_split : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    rw [hpk_split] at hm_s
    exact Nat.eq_of_mul_eq_mul_left hp.pos hm_s
  have hnorm_of_max_p : ∀ R : Sylow p S, D ≤ R.toSubgroup → R.toSubgroup ≤ Subgroup.normalizer (D : Set S) := by
    intro R hDR
    have : Group.IsNilpotent R.toSubgroup := R.isPGroup'.isNilpotent
    have hnc_R := Group.normalizerCondition_of_isNilpotent (G := R.toSubgroup)
    rw [normalizerCondition_iff_only_full_group_self_normalizing] at hnc_R
    let D_R : Subgroup R.toSubgroup := D.subgroupOf R.toSubgroup
    have hDR_card : Nat.card D_R = p ^ (k - 1) := (card_subgroupOf_eq hDR).trans hD_card
    have hDR_ne_top : D_R ≠ ⊤ := by
      intro ht
      rw [ht, Subgroup.card_top, show Nat.card R.toSubgroup = p ^ k from hP_card R] at hDR_card
      have hlt_pow : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    have hlt_norm : D_R < Subgroup.normalizer (D_R : Set R.toSubgroup) :=
      lt_of_le_of_ne D_R.le_normalizer (fun heq => hDR_ne_top (hnc_R D_R heq.symm))
    let N_DR := Subgroup.normalizer (D_R : Set R.toSubgroup)
    have hNDR_dvd : Nat.card N_DR ∣ p ^ k := by
      have hd := N_DR.card_subgroup_dvd_card
      rwa [show Nat.card R.toSubgroup = p ^ k from hP_card R] at hd
    have hDR_dvd_NDR : p ^ (k - 1) ∣ Nat.card N_DR := hDR_card ▸ card_dvd_of_le D_R.le_normalizer
    have hNDR_gt : p ^ (k - 1) < Nat.card N_DR := by
      by_contra hle_c
      have heq_c : Nat.card D_R = Nat.card N_DR :=
        le_antisymm (hDR_card ▸ Nat.le_of_dvd Nat.card_pos hDR_dvd_NDR) (by omega)
      exact hlt_norm.ne (subgroup_eq_of_le_of_card_eq D_R.le_normalizer heq_c)
    obtain ⟨t, ht_le, hNDR_pt⟩ := (Nat.dvd_prime_pow hp).mp hNDR_dvd
    have ht_eq_k : t = k := by
      by_contra hne_k
      have ht_le1 : t ≤ k - 1 := by omega
      have := hNDR_pt ▸ Nat.pow_le_pow_right hp.pos ht_le1
      omega
    rw [ht_eq_k] at hNDR_pt
    have hNDR_top : N_DR = ⊤ :=
      subgroup_eq_of_le_of_card_eq le_top (by rw [Subgroup.card_top, show Nat.card R.toSubgroup = p ^ k from hP_card R]; exact hNDR_pt)
    intro r hr
    have hr_norm : (⟨r, hr⟩ : R.toSubgroup) ∈ N_DR := by rw [hNDR_top]; trivial
    refine Subgroup.mem_normalizer_iff.mpr fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · exact (Subgroup.mem_normalizer_iff.mp hr_norm ⟨s, hDR hs⟩).mp hs
    · have hrs : r * s * r⁻¹ ∈ R.toSubgroup := hDR hs
      have hs_R : s ∈ R.toSubgroup := by
        have h1 := R.toSubgroup.mul_mem (R.toSubgroup.mul_mem (R.toSubgroup.inv_mem hr) hrs) hr
        have heq : r⁻¹ * (r * s * r⁻¹) * r = s := by group
        rwa [heq] at h1
      exact (Subgroup.mem_normalizer_iff.mp hr_norm ⟨s, hs_R⟩).mpr hs
  let N := Subgroup.normalizer (D : Set S)
  have hP0_le_N : P₀.toSubgroup ≤ N := hnorm_of_max_p P₀ inf_le_left
  have hQ_le_N : Q.toSubgroup ≤ N := hnorm_of_max_p Q inf_le_right
  have hD_gt1 : 1 < Nat.card D := by
    rw [hD_card]
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ < p ^ (k - 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hDtop
    · rw [hbot, Subgroup.card_bot] at hD_gt1; omega
    · rw [hDtop, Subgroup.card_top, hcard] at hD_card
      have hlt_pk : p ^ (k - 1) < p ^ k * m := by
        calc p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
          _ ≤ p ^ k * m := Nat.le_mul_of_pos_right _ hm0
      omega
  have hpk_dvd_N : p ^ k ∣ Nat.card N := (hP_card P₀) ▸ card_dvd_of_le hP0_le_N
  obtain ⟨c, hN_card_c⟩ := hpk_dvd_N
  have hc_dvd_m : c ∣ m := by
    obtain ⟨idxN, hmulN⟩ := N.card_subgroup_dvd_card
    rw [hcard, hN_card_c] at hmulN
    refine ⟨idxN, ?_⟩
    have h1 : p ^ k * m = p ^ k * (c * idxN) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h1
  have hN_idx_eq : N.index = m / c := by
    have hm_n := N.index_mul_card
    rw [hN_card_c, hcard] at hm_n
    have hc_pos : 0 < c := by
      have hpN : 0 < Nat.card N := Nat.card_pos
      rw [hN_card_c] at hpN
      exact Nat.pos_of_mul_pos_left hpN
    have hm_c : m = c * (m / c) := (Nat.mul_div_cancel' hc_dvd_m).symm
    have h1 : (p ^ k * c) * N.index = (p ^ k * c) * (m / c) := by
      calc (p ^ k * c) * N.index = N.index * (p ^ k * c) := mul_comm _ _
        _ = p ^ k * m := hm_n
        _ = p ^ k * (c * (m / c)) := by rw [← hm_c]
        _ = (p ^ k * c) * (m / c) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos hp.pos) hc_pos) h1
  have hc_lt_m : c < m := by
    have hle_m : c ≤ m := Nat.le_of_dvd hm0 hc_dvd_m
    refine lt_of_le_of_ne hle_m fun hcm => hN_ne_top ?_
    rw [hcm] at hN_card_c
    exact subgroup_eq_of_le_of_card_eq le_top (by rw [Subgroup.card_top, hcard]; exact hN_card_c)
  have hdvd_mc_fact : 2 * (p ^ k * m) ∣ (m / c).factorial := by
    have hf := two_mul_card_dvd_index_factorial hnc N hN_ne_top
    rwa [hcard, hN_idx_eq] at hf
  -- `n_p(N) > 1` because `P₀` and `Q` are two distinct Sylow `p`-subgroups inside `N`!
  let _ : Finite (Sylow p N) := finite_sylow N p
  have hn_p_N_ge2 : 2 ≤ Nat.card (Sylow p N) := by
    by_contra hlt2
    have hsubN : Subsingleton (Sylow p N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨R₁, h1⟩ := (isPGroup_subgroupOf_of_le P₀.isPGroup' le_rfl hP0_le_N).exists_le_sylow
    obtain ⟨R₂, h2⟩ := (isPGroup_subgroupOf_of_le Q.isPGroup' le_rfl hQ_le_N).exists_le_sylow
    have hR12 : R₁ = R₂ := Subsingleton.elim R₁ R₂
    have hnot_p_c : ¬ p ∣ c := fun hpc => hpm (dvd_trans hpc hc_dvd_m)
    have hc_pos : 0 < c := by
      have hpN : 0 < Nat.card N := Nat.card_pos; rw [hN_card_c] at hpN; exact Nat.pos_of_mul_pos_left hpN
    have hR1_card := sylow_card_of_eq_pow_mul p k c hp hc_pos hnot_p_c hN_card_c R₁
    have hP0N_card : Nat.card (P₀.toSubgroup.subgroupOf N) = p ^ k :=
      (card_subgroupOf_eq hP0_le_N).trans (hP_card P₀)
    have hQN_card : Nat.card (Q.toSubgroup.subgroupOf N) = p ^ k :=
      (card_subgroupOf_eq hQ_le_N).trans (hP_card Q)
    have he1 := subgroup_eq_of_le_of_card_eq h1 (hP0N_card.trans hR1_card.symm)
    have he2 := subgroup_eq_of_le_of_card_eq (hR12 ▸ h2) (hQN_card.trans hR1_card.symm)
    have hPQ : P₀.toSubgroup = Q.toSubgroup := by
      apply le_antisymm
      · intro x hx; have hxN : (⟨x, hP0_le_N hx⟩ : N) ∈ P₀.toSubgroup.subgroupOf N := hx
        rw [he1, ← he2] at hxN; exact hxN
      · intro x hx; have hxN : (⟨x, hQ_le_N hx⟩ : N) ∈ Q.toSubgroup.subgroupOf N := hx
        rw [he2, ← he1] at hxN; exact hxN
    exact hQ_ne (Sylow.ext hPQ).symm
  let R_N : Sylow p N := Classical.arbitrary _
  have hc_pos : 0 < c := by
    have hpN : 0 < Nat.card N := Nat.card_pos; rw [hN_card_c] at hpN; exact Nat.pos_of_mul_pos_left hpN
  have hnot_p_c : ¬ p ∣ c := fun hpc => hpm (dvd_trans hpc hc_dvd_m)
  have hRN_card := sylow_card_of_eq_pow_mul p k c hp hc_pos hnot_p_c hN_card_c R_N
  have hRN_idx : R_N.toSubgroup.index = c := by
    have hm_r := R_N.toSubgroup.index_mul_card
    change R_N.toSubgroup.index * Nat.card R_N = Nat.card N at hm_r
    rw [hRN_card, hN_card_c, mul_comm (p ^ k) c] at hm_r
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hm_r
  let r := Nat.card (Sylow p N)
  have hr_dvd_c : r ∣ c := hRN_idx ▸ Sylow.card_dvd_index R_N
  have hr_mod : r % p = 1 :=
    Eq.trans (card_sylow_modEq_one p N) (Nat.mod_eq_of_lt hp.one_lt)
  have hc_gt1 : 1 < c := by
    have hr_le_c : r ≤ c := Nat.le_of_dvd hc_pos hr_dvd_c
    omega
  -- Prove `r < d` strictly by embedding `Sylow p N ↪ Sylow p S`!
  let _ : Fintype (Sylow p N) := Fintype.ofFinite (Sylow p N)
  have hfact_S_p : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_pos hp.pos k).ne' hm0.ne',
      Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  let embedSylow : Sylow p N → Sylow p S := fun R =>
    Sylow.ofCard (R.toSubgroup.map N.subtype) (by
      rw [Subgroup.card_map_of_injective Subtype.val_injective,
        sylow_card_of_eq_pow_mul p k c hp hc_pos hnot_p_c hN_card_c R, hfact_S_p])
  have hembed_inj : Function.Injective embedSylow := by
    intro R₁ R₂ h12
    have hset : ((R₁.toSubgroup.map N.subtype : Subgroup S) : Set S) =
        ((R₂.toSubgroup.map N.subtype : Subgroup S) : Set S) := by
      have hc1 : (embedSylow R₁ : Subgroup S) = R₁.toSubgroup.map N.subtype := Sylow.coe_ofCard _ _
      have hc2 : (embedSylow R₂ : Subgroup S) = R₂.toSubgroup.map N.subtype := Sylow.coe_ofCard _ _
      rw [← hc1, ← hc2, h12]
    apply Sylow.ext; ext x
    constructor
    · intro hx
      have hm : (x : S) ∈ (R₁.toSubgroup.map N.subtype : Set S) := ⟨x, hx, rfl⟩
      rw [hset] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      exact (Subtype.val_injective hyx) ▸ hy
    · intro hx
      have hm : (x : S) ∈ (R₂.toSubgroup.map N.subtype : Set S) := ⟨x, hx, rfl⟩
      rw [← hset] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      exact (Subtype.val_injective hyx) ▸ hy
  have hr_le_d : r ≤ d := by
    dsimp [r, d]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective embedSylow hembed_inj
  have hr_lt_d : r < d := by
    refine lt_of_le_of_ne hr_le_d fun hrd => hN_ne_top ?_
    have hbij : Function.Bijective embedSylow :=
      (Fintype.bijective_iff_injective_and_card embedSylow).mpr
        ⟨hembed_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hrd⟩
    let S_conj : Set S := {y : S | ∃ (g : S) (x : S), x ∈ P₀ ∧ g * x * g⁻¹ = y}
    let H_conj : Subgroup S := Subgroup.closure S_conj
    have hH_norm : H_conj.Normal := by
      refine ⟨fun n hn g => ?_⟩
      refine Subgroup.closure_induction (p := fun n _ => g * n * g⁻¹ ∈ H_conj)
        (fun y hy => by
          obtain ⟨u, x, hx, rfl⟩ := hy
          exact Subgroup.subset_closure ⟨g * u, x, hx, by group⟩)
        (by simp)
        (fun a b _ _ ha hb => by
          have hm : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [hm]; exact H_conj.mul_mem ha hb)
        (fun a _ ha => by
          have hi : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [hi]; exact H_conj.inv_mem ha) hn
    have hP0_le_H : P₀.toSubgroup ≤ H_conj := fun x hx =>
      Subgroup.subset_closure ⟨1, x, hx, by group⟩
    have hH_ne_bot : H_conj ≠ ⊥ := by
      intro hb
      have hc1 : Nat.card P₀.toSubgroup ≤ 1 := by
        have hd_card := Subgroup.card_dvd_of_le hP0_le_H
        rw [hb, Subgroup.card_bot] at hd_card
        exact Nat.le_of_dvd (by decide) hd_card
      rw [show Nat.card P₀.toSubgroup = p ^ k from hP_card P₀] at hc1
      have hgt1 : 1 < p ^ k := calc
        1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    have hH_top : H_conj = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal H_conj hH_norm).resolve_left hH_ne_bot
    have hH_le_N : H_conj ≤ N := by
      rw [Subgroup.closure_le]
      rintro y ⟨g, x, hx, rfl⟩
      obtain ⟨R_g, hRg⟩ := hbij.2 (g • P₀)
      have hmem_smul : g * x * g⁻¹ ∈ (g • P₀).toSubgroup := ⟨x, hx, MulAut.conj_apply g x⟩
      rw [← hRg] at hmem_smul
      have hc_eq : (embedSylow R_g).toSubgroup = R_g.toSubgroup.map N.subtype :=
        Sylow.coe_ofCard _ _
      have hmem_map : g * x * g⁻¹ ∈ R_g.toSubgroup.map N.subtype := hc_eq ▸ hmem_smul
      obtain ⟨z, _, hz⟩ := hmem_map
      rw [← hz]; exact z.2
    exact top_unique (hH_top ▸ hH_le_N)
  exact hno_proper_c c hc_dvd_m hc_gt1 hc_lt_m hdvd_mc_fact r hr_dvd_c hn_p_N_ge2 hr_lt_d hr_mod

/-!
Fast `O(√m)` + `q_max` decidable wrappers so `decide` runs in `< 1ms` per candidate!
-/

lemma forall_dvd_of_sqrt {m s : ℕ} (hm0 : 0 < m) (hms : m < (s + 1) ^ 2)
    (P : ℕ → Prop)
    (h : ∀ i : Fin (s + 1), 0 < i.val → i.val ∣ m → P i.val ∧ P (m / i.val)) :
    ∀ d : ℕ, d ∣ m → P d := by
  intro d hdvd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
  by_cases hle : d ≤ s
  · exact (h ⟨d, Nat.lt_succ_of_le hle⟩ hd0 hdvd).1
  · let e := m / d
    have hmul : d * e = m := Nat.mul_div_cancel' hdvd
    have he_dvd : e ∣ m := ⟨d, by rw [mul_comm, hmul]⟩
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hm0
    have he_le : e ≤ s := by
      by_contra hgt
      have hd_ge : s + 1 ≤ d := by omega
      have he_ge : s + 1 ≤ e := by omega
      have hsq : (s + 1) ^ 2 ≤ d * e := by
        rw [sq]; exact Nat.mul_le_mul hd_ge he_ge
      omega
    have hd_eq : m / e = d := by
      have h1 : e * (m / e) = e * d :=
        (Nat.mul_div_cancel' he_dvd).trans (by rw [← hmul, mul_comm])
      exact Nat.eq_of_mul_eq_mul_left he0 h1
    rw [← hd_eq]
    exact (h ⟨e, Nat.lt_succ_of_le he_le⟩ he0 he_dvd).2

lemma dvd_fact_implies_fast {n q_max d : ℕ} (hq : q_max.Prime) (hqn : q_max ∣ n)
    (hfact : 2 * n ∣ d.factorial) :
    q_max ≤ d ∧ (d ≤ 25 → 2 * n ∣ d.factorial) :=
  ⟨hq.dvd_factorial.mp (dvd_trans hqn (dvd_trans (dvd_mul_left n 2) hfact)), fun _ => hfact⟩

def b_is_valid_sylow (n p q_max d : ℕ) : Bool :=
  Nat.ble 2 d && (d % p == 1) && Nat.ble q_max d &&
    (!(Nat.ble d 25) || (d.factorial % (2 * n) == 0))

lemma b_is_valid_sylow_true {n p q_max d : ℕ}
    (hd1 : 1 < d) (hmod : d % p = 1) (hq : q_max ≤ d)
    (h25 : d ≤ 25 → 2 * n ∣ d.factorial) :
    b_is_valid_sylow n p q_max d = true := by
  unfold b_is_valid_sylow
  have h1 : Nat.ble 2 d = true := Nat.ble_eq.mpr hd1
  have h2 : (d % p == 1) = true := beq_iff_eq.mpr hmod
  have h3 : Nat.ble q_max d = true := Nat.ble_eq.mpr hq
  have h4 : (!(Nat.ble d 25) || (d.factorial % (2 * n) == 0)) = true := by
    cases hble : Nat.ble d 25
    · rfl
    · have hd25 : d ≤ 25 := Nat.ble_eq.mp hble
      have hdv : d.factorial % (2 * n) = 0 := Nat.mod_eq_zero_of_dvd (h25 hd25)
      simp [hdv]
  simp [h1, h2, h3, h4]

def b_forall_dvd (m s : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range (s + 1)).all (fun i => !(Nat.ble 1 i && (m % i == 0)) || (f i && f (m / i)))

lemma b_forall_dvd_sound {m s : ℕ} (hm0 : 0 < m) (hms : m < (s + 1) ^ 2)
    (f : ℕ → Bool) (h : b_forall_dvd m s f = true) :
    ∀ d : ℕ, d ∣ m → f d = true := by
  have hall : ∀ i : Fin (s + 1), 0 < i.val → i.val ∣ m → f i.val = true ∧ f (m / i.val) = true := by
    intro i hi0 hid
    have hmem : (!(Nat.ble 1 i.val && (m % i.val == 0)) || (f i.val && f (m / i.val))) = true :=
      List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
    have hb1 : Nat.ble 1 i.val = true := Nat.ble_eq.mpr hi0
    have hb2 : (m % i.val == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hid)
    rw [hb1, hb2] at hmem
    simpa using hmem
  exact forall_dvd_of_sqrt hm0 hms (fun x => f x = true) hall

def b_kill_no_sylow (p k m s q_max : ℕ) : Bool :=
  let n := p ^ k * m
  b_forall_dvd m s (fun d => !(b_is_valid_sylow n p q_max d))

lemma kill_no_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m s q_max : ℕ)
    (hp : p.Prime) (hk : 1 ≤ k) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hms : m < (s + 1) ^ 2) (hq : q_max.Prime) (hq_dvd : q_max ∣ p ^ k * m)
    (hdec : b_kill_no_sylow p k m s q_max = true)
    (hcard : Nat.card S = p ^ k * m) : False := by
  refine not_card_eq_pow_mul_no_valid_sylow hnc p k m hp hk hm0 hpm ?_ hcard
  intro d hd1 hd_dvd hd_mod hd_fact
  obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hq hq_dvd hd_fact
  have hval := b_is_valid_sylow_true hd1 hd_mod hq_le h25
  have hnot := b_forall_dvd_sound hm0 hms _ hdec d.val hd_dvd
  rw [hval] at hnot
  cases hnot

def b_kill_coprime_aut (p k m s q_max : ℕ) : Bool :=
  let n := p ^ k * m
  b_forall_dvd m s (fun d => !(b_is_valid_sylow n p q_max d) || (Nat.gcd (p ^ k - 1) (m / d) == 1))

lemma kill_coprime_aut {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m s q_max : ℕ)
    (hp : p.Prime) (hk12 : k = 1 ∨ k = 2) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hms : m < (s + 1) ^ 2) (hq : q_max.Prime) (hq_dvd : q_max ∣ p ^ k * m)
    (hdec : b_kill_coprime_aut p k m s q_max = true)
    (hcard : Nat.card S = p ^ k * m) : False := by
  refine not_card_eq_prime_or_sq_mul_coprime_aut hnc p k m hp hk12 hm0 hpm ?_ hcard
  intro d hd1 hd_dvd hd_mod hd_fact
  obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hq hq_dvd hd_fact
  have hval := b_is_valid_sylow_true hd1 hd_mod hq_le h25
  have hor := b_forall_dvd_sound hm0 hms _ hdec d.val hd_dvd
  rw [hval] at hor
  exact beq_iff_eq.mp (by simpa using hor)

def b_kill_frobenius_sq (p k m s q_max : ℕ) : Bool :=
  let n := p ^ k * m
  b_forall_dvd m s (fun d =>
    !(b_is_valid_sylow n p q_max d) ||
    ((k == 2) && (Nat.gcd (p ^ 2 - 1) (m / d) == 1)) ||
    (!(((d - 1) % (p ^ 2)) == 0) &&
      b_forall_dvd m s (fun c =>
        !(Nat.ble 2 c && Nat.ble (c + 1) m && Nat.ble q_max (m / c) &&
          (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * n) == 0))) ||
        b_forall_dvd c s (fun r => !(Nat.ble 2 r && Nat.ble (r + 1) d) || !((r % p) == 1)))))

lemma kill_frobenius_sq {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m s q_max : ℕ)
    (hp : p.Prime) (hk2 : 2 ≤ k) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hms : m < (s + 1) ^ 2) (hq : q_max.Prime) (hq_dvd : q_max ∣ p ^ k * m)
    (hdec : b_kill_frobenius_sq p k m s q_max = true)
    (hcard : Nat.card S = p ^ k * m) : False := by
  refine not_card_eq_pow_mul_frobenius_strict hnc p k m hp hk2 hm0 hpm ?_ hcard
  intro d hd_dvd hd1 hd_mod hd_fact hk2_cop
  obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hq hq_dvd hd_fact
  have hval := b_is_valid_sylow_true hd1 hd_mod hq_le h25
  have hd_row := b_forall_dvd_sound hm0 hms _ hdec d hd_dvd
  have hk2_false : ((k == 2) && (Nat.gcd (p ^ 2 - 1) (m / d) == 1)) = false := by
    cases hk_eq : (k == 2)
    · rfl
    · have hk2' : k = 2 := beq_iff_eq.mp hk_eq
      have hne := hk2_cop hk2'
      cases hg_eq : (Nat.gcd (p ^ 2 - 1) (m / d) == 1)
      · rfl
      · exact absurd (beq_iff_eq.mp hg_eq) hne
  rw [hval, hk2_false] at hd_row
  have hd_and : (!(((d - 1) % (p ^ 2)) == 0) &&
      b_forall_dvd m s (fun c =>
        !(Nat.ble 2 c && Nat.ble (c + 1) m && Nat.ble q_max (m / c) &&
          (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * (p ^ k * m)) == 0))) ||
        b_forall_dvd c s (fun r => !(Nat.ble 2 r && Nat.ble (r + 1) d) || !((r % p) == 1)))) = true := by
    simpa using hd_row
  obtain ⟨hmod_b, hc_b⟩ := Bool.and_eq_true_iff.mp hd_and
  refine ⟨?_, fun c hc_dvd hc1 hcm hc_fact r hr_dvd hr1 hrd => ?_⟩
  · intro h0
    simp [h0] at hmod_b
  obtain ⟨hqc_le, hc25⟩ := dvd_fact_implies_fast hq hq_dvd hc_fact
  have hc_row := b_forall_dvd_sound hm0 hms _ hc_b c hc_dvd
  have hc_cond : (Nat.ble 2 c && Nat.ble (c + 1) m && Nat.ble q_max (m / c) &&
      (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * (p ^ k * m)) == 0))) = true := by
    have b1 : Nat.ble 2 c = true := Nat.ble_eq.mpr hc1
    have b2 : Nat.ble (c + 1) m = true := Nat.ble_eq.mpr hcm
    have b3 : Nat.ble q_max (m / c) = true := Nat.ble_eq.mpr hqc_le
    have b4 : (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * (p ^ k * m)) == 0)) = true := by
      cases hb25 : Nat.ble (m / c) 25
      · rfl
      · have hdv := Nat.mod_eq_zero_of_dvd (hc25 (Nat.ble_eq.mp hb25))
        simp [hdv]
    simp [b1, b2, b3, b4]
  rw [hc_cond] at hc_row
  have hc_all : b_forall_dvd c s (fun r => !(Nat.ble 2 r && Nat.ble (r + 1) d) || !((r % p) == 1)) = true := by
    simpa using hc_row
  have hc_pos : 0 < c := by omega
  have hcs : c < (s + 1) ^ 2 := lt_trans hcm hms
  have hr_row := b_forall_dvd_sound hc_pos hcs _ hc_all r hr_dvd
  have hr_cond : (Nat.ble 2 r && Nat.ble (r + 1) d) = true := by
    simp [Nat.ble_eq.mpr hr1, Nat.ble_eq.mpr hrd]
  rw [hr_cond] at hr_row
  intro hrmod
  rw [hrmod] at hr_row
  cases hr_row

def mulRightInvHom (S : Type*) [Group S] : S →* Equiv.Perm S where
  toFun g := Equiv.mulRight g⁻¹
  map_one' := by ext y; simp
  map_mul' a b := by ext y; simp [mul_inv_rev, mul_assoc]

lemma sign_mulRightInv_eq_one {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    [Fintype S] [DecidableEq S]
    (hnc : ¬ IsMulCommutative S) (g : S) :
    Equiv.Perm.sign (mulRightInvHom S g) = 1 := by
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp (mulRightInvHom S)
  have htop : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hg_ker : g ∈ ψ.ker := htop ▸ Subgroup.mem_top g
  exact MonoidHom.mem_ker.mp hg_ker

def cyc4Perm : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 3 * Equiv.swap 0 2) * Equiv.swap 0 1

lemma cyc4Perm_val : ∀ k : Fin 4, cyc4Perm k = ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  intro k; fin_cases k <;> decide

def liftIPerm {m : ℕ} (i : Fin m) : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin m × Fin 4) where
  toFun σ :=
    { toFun := fun p => if p.1 = i then (p.1, σ p.2) else p
      invFun := fun p => if p.1 = i then (p.1, σ.symm p.2) else p
      left_inv := fun ⟨i', k⟩ => by by_cases h : i' = i <;> simp [h]
      right_inv := fun ⟨i', k⟩ => by by_cases h : i' = i <;> simp [h] }
  map_one' := by ext ⟨i', k⟩ <;> by_cases h : i' = i <;> simp [h]
  map_mul' σ₁ σ₂ := by ext ⟨i', k⟩ <;> by_cases h : i' = i <;> simp [h]

lemma liftIPerm_swap {m : ℕ} (i : Fin m) (a b : Fin 4) :
    liftIPerm i (Equiv.swap a b) = Equiv.swap (i, a) (i, b) := by
  apply Equiv.ext
  rintro ⟨i', k⟩
  by_cases hi : i' = i
  · subst hi
    by_cases ha : k = a
    · subst ha; simp [liftIPerm, Equiv.swap_apply_left]
    · by_cases hb : k = b
      · subst hb; simp [liftIPerm, Equiv.swap_apply_right]
      · have hne1 : (i', k) ≠ (i', a) := fun h => ha (Prod.mk.inj h).2
        have hne2 : (i', k) ≠ (i', b) := fun h => hb (Prod.mk.inj h).2
        simp [liftIPerm, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · have hne1 : (i', k) ≠ (i, a) := fun h => hi (Prod.mk.inj h).1
    have hne2 : (i', k) ≠ (i, b) := fun h => hi (Prod.mk.inj h).1
    simp [liftIPerm, hi, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

lemma sign_liftIPerm_cyc4 {m : ℕ} (i : Fin m) :
    Equiv.Perm.sign (liftIPerm i cyc4Perm) = -1 := by
  have hc : liftIPerm i cyc4Perm =
      (Equiv.swap (i, (0 : Fin 4)) (i, 3) * Equiv.swap (i, 0) (i, 2)) * Equiv.swap (i, 0) (i, 1) := by
    unfold cyc4Perm
    rw [map_mul, map_mul, liftIPerm_swap, liftIPerm_swap, liftIPerm_swap]
  rw [hc, map_mul, map_mul,
    Equiv.Perm.sign_swap (by intro h; have := (Prod.mk.inj h).2; revert this; decide),
    Equiv.Perm.sign_swap (by intro h; have := (Prod.mk.inj h).2; revert this; decide),
    Equiv.Perm.sign_swap (by intro h; have := (Prod.mk.inj h).2; revert this; decide)]
  decide

lemma list_prod_liftIPerm_apply {m : ℕ} (l : List (Fin m)) (hl : l.Nodup)
    (σ : Equiv.Perm (Fin 4)) (p : Fin m × Fin 4) :
    ((l.map (fun i => liftIPerm i σ)).prod) p = if p.1 ∈ l then (p.1, σ p.2) else p := by
  induction l generalizing p with
  | nil => simp
  | cons i₀ tl ih =>
    obtain ⟨hnot, hnod⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih hnod]
    rcases p with ⟨i', k⟩
    by_cases hmem : i' ∈ tl
    · have hne : i' ≠ i₀ := fun h => hnot (h ▸ hmem)
      simp [liftIPerm, hmem, hne]
    · by_cases hi₀ : i' = i₀
      · subst hi₀; simp [liftIPerm, hmem]
      · simp [liftIPerm, hmem, hi₀]

lemma sign_list_prod_liftIPerm_cyc4 {m : ℕ} (l : List (Fin m)) :
    Equiv.Perm.sign ((l.map (fun i => liftIPerm i cyc4Perm)).prod) = (-1 : ℤˣ) ^ l.length := by
  induction l with
  | nil => simp
  | cons i₀ tl ih =>
    rw [List.map_cons, List.prod_cons, map_mul, sign_liftIPerm_cyc4, ih, List.length_cons, pow_succ']

lemma not_orderOf_eq_four_of_card_four_mul_odd {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {m : ℕ} (hodd : Odd m) (hcard : Nat.card S = 4 * m)
    (x : S) (hx4 : orderOf x = 4) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let H := Subgroup.zpowers x
  have hH_card : Nat.card H = 4 := by rw [Nat.card_zpowers, hx4]
  have hH_idx : H.index = m := by
    have hm := H.index_mul_card
    rw [hH_card, hcard, mul_comm 4 m] at hm
    omega
  let Q := S ⧸ H
  let _ : Fintype Q := Fintype.ofFinite Q
  have hQ_card : Fintype.card Q = m := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hH_idx]
  let eQ : Fin m ≃ Q := (Fintype.equivFinOfCardEq hQ_card).symm
  let β : Fin m × Fin 4 → S := fun ik => (eQ ik.1).out * x ^ ik.2.val
  have hβ_inj : Function.Injective β := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    dsimp [β] at heq
    have hmem_H : (eQ i₁).out⁻¹ * (eQ i₂).out ∈ H := by
      have h1 : (eQ i₁).out⁻¹ * (eQ i₂).out = x ^ k₁.val * (x ^ k₂.val)⁻¹ := by
        apply mul_left_cancel (a := (eQ i₁).out)
        calc (eQ i₁).out * ((eQ i₁).out⁻¹ * (eQ i₂).out) = (eQ i₂).out := by group
          _ = ((eQ i₂).out * x ^ k₂.val) * (x ^ k₂.val)⁻¹ := by group
          _ = ((eQ i₁).out * x ^ k₁.val) * (x ^ k₂.val)⁻¹ := by rw [heq]
          _ = (eQ i₁).out * (x ^ k₁.val * (x ^ k₂.val)⁻¹) := by group
      rw [h1]
      exact H.mul_mem (H.pow_mem (Subgroup.mem_zpowers x) k₁.val)
        (H.inv_mem (H.pow_mem (Subgroup.mem_zpowers x) k₂.val))
    have hq_eq : eQ i₁ = eQ i₂ := by
      rw [← QuotientGroup.out_eq' (eQ i₁), ← QuotientGroup.out_eq' (eQ i₂)]
      exact QuotientGroup.eq.mpr hmem_H
    have hi_eq : i₁ = i₂ := eQ.injective hq_eq
    subst hi_eq
    have hpow_eq : x ^ k₁.val = x ^ k₂.val := mul_left_cancel heq
    have hk_eq : k₁ = k₂ := by
      by_cases hle : k₁.val ≤ k₂.val
      · have hsub : x ^ (k₂.val - k₁.val) = 1 := by
          apply mul_left_cancel (a := x ^ k₁.val)
          rw [← pow_add, Nat.add_sub_of_le hle, hpow_eq, mul_one]
        have hdvd : 4 ∣ k₂.val - k₁.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hx4] at hd0
        exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega)
      · have hle' : k₂.val ≤ k₁.val := by omega
        have hsub : x ^ (k₁.val - k₂.val) = 1 := by
          apply mul_left_cancel (a := x ^ k₂.val)
          rw [← pow_add, Nat.add_sub_of_le hle', hpow_eq, mul_one]
        have hdvd : 4 ∣ k₁.val - k₂.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hx4] at hd0
        exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega)
    exact Prod.ext rfl hk_eq
  have hβ_bij : Function.Bijective β :=
    (Fintype.bijective_iff_injective_and_card β).mpr ⟨hβ_inj, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard, mul_comm]⟩
  let eβ : Fin m × Fin 4 ≃ S := Equiv.ofBijective β hβ_bij
  let τ : Equiv.Perm (Fin m × Fin 4) := ((List.finRange m).map (fun i => liftIPerm i cyc4Perm)).prod
  have hsign_τ_neg : Equiv.Perm.sign τ = -1 := by
    have hs := sign_list_prod_liftIPerm_cyc4 (List.finRange m)
    rw [List.length_finRange] at hs
    exact hs.trans hodd.neg_one_pow
  have hx_pow4 : x ^ 4 = 1 := hx4 ▸ pow_orderOf_eq_one x
  have hconj_τ : eβ.permCongr τ = mulRightInvHom S x⁻¹ := by
    ext y
    obtain ⟨⟨i, k⟩, rfl⟩ := eβ.surjective y
    rw [Equiv.permCongr_apply, eβ.symm_apply_apply]
    have hτ_ap : τ (i, k) = (i, cyc4Perm k) := by
      have h1 := list_prod_liftIPerm_apply (List.finRange m) (List.nodup_finRange m) cyc4Perm (i, k)
      simpa [List.mem_finRange] using h1
    rw [hτ_ap, cyc4Perm_val]
    change (eQ i).out * x ^ ((k.val + 1) % 4) = ((eQ i).out * x ^ k.val) * (x⁻¹)⁻¹
    rw [inv_inv, mul_assoc, ← pow_succ]
    fin_cases k
    · rfl
    · rfl
    · rfl
    · dsimp; rw [hx_pow4, pow_zero]
  have hsign_τ_pos : Equiv.Perm.sign τ = 1 := by
    have h1 := Equiv.Perm.sign_permCongr eβ τ
    rw [hconj_τ, sign_mulRightInv_eq_one hnc x⁻¹] at h1
    exact h1.symm
  have hcontra : (-1 : ℤˣ) = 1 := hsign_τ_neg.symm.trans hsign_τ_pos
  revert hcontra; decide

lemma sylow_two_exp_two_of_card_four_mul_odd {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {m : ℕ} (hodd : Odd m) (hcard : Nat.card S = 4 * m) :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    ∀ (P : Sylow 2 S) (x : P), x ^ 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro P x
  have hm0 : 0 < m := by obtain ⟨k, rfl⟩ := hodd; omega
  have hnot2 : ¬ 2 ∣ m := fun hd => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
  have hP_card : Nat.card P = 4 :=
    sylow_card_of_eq_pow_mul 2 2 m (by decide) hm0 hnot2 hcard P
  have hdvd4 : orderOf x.1 ∣ 4 := by
    have hd : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
    rw [hP_card, ← Subgroup.orderOf_coe x] at hd
    exact hd
  have hne4 : orderOf x.1 ≠ 4 :=
    not_orderOf_eq_four_of_card_four_mul_odd hnc hodd hcard x.1
  have hle4 : orderOf x.1 ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hpos : 0 < orderOf x.1 := orderOf_pos x.1
  have h12 : orderOf x.1 = 1 ∨ orderOf x.1 = 2 := by
    set o := orderOf x.1; interval_cases o <;> omega
  apply Subtype.ext
  change x.1 ^ 2 = 1
  rcases h12 with h1 | h2
  · rw [orderOf_eq_one_iff.mp h1, one_pow]
  · calc x.1 ^ 2 = x.1 ^ orderOf x.1 := by rw [h2]
      _ = 1 := pow_orderOf_eq_one x.1

lemma all_involutions_conj_of_card_four_mul_odd {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {m : ℕ} (hodd : Odd m) (hcard : Nat.card S = 4 * m)
    {u v : S} (hu : orderOf u = 2) (hv : orderOf v = 2) :
    ∃ g : S, g * u * g⁻¹ = v := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hm0 : 0 < m := by obtain ⟨k, rfl⟩ := hodd; omega
  have hnot2 : ¬ 2 ∣ m := fun hd => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
  have hexp2 := sylow_two_exp_two_of_card_four_mul_odd hnc hodd hcard
  have hu_pg : IsPGroup 2 (Subgroup.zpowers u) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hu])
  have hv_pg : IsPGroup 2 (Subgroup.zpowers v) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hv])
  obtain ⟨Pu, hu_Pu⟩ := hu_pg.exists_le_sylow
  obtain ⟨Pv, hv_Pv⟩ := hv_pg.exists_le_sylow
  obtain ⟨g₀, rfl⟩ := MulAction.exists_smul_eq S Pu Pv
  set Q : Sylow 2 S := g₀ • Pu
  have hu'_mem : g₀ * u * g₀⁻¹ ∈ Q.toSubgroup := ⟨u, hu_Pu (Subgroup.mem_zpowers u), MulAut.conj_apply g₀ u⟩
  have hv_mem : v ∈ Q.toSubgroup := hv_Pv (Subgroup.mem_zpowers v)
  have hu'_ne1 : g₀ * u * g₀⁻¹ ≠ 1 := by
    intro h1
    have hu1 : u = 1 := by
      calc u = g₀⁻¹ * (g₀ * u * g₀⁻¹) * g₀ := by group
        _ = 1 := by rw [h1]; group
    rw [hu1, orderOf_one] at hu; omega
  have hv_ne1 : v ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hv; omega
  have hQ_card : Nat.card Q = 4 := sylow_card_of_eq_pow_mul 2 2 m (by decide) hm0 hnot2 hcard Q
  have hQ_comm : IsMulCommutative Q.toSubgroup := ⟨⟨fun a b => by
    have ha : a.1 * a.1 = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 Q a)
    have hb : b.1 * b.1 = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 Q b)
    have hab : (a.1 * b.1) * (a.1 * b.1) = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 Q (a * b))
    have hainv : a.1⁻¹ = a.1 := inv_eq_of_mul_eq_one_right ha
    have hbinv : b.1⁻¹ = b.1 := inv_eq_of_mul_eq_one_right hb
    have habinv : (a.1 * b.1)⁻¹ = a.1 * b.1 := inv_eq_of_mul_eq_one_right hab
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [← habinv, mul_inv_rev, hainv, hbinv]⟩⟩
  let NQ := Subgroup.normalizer (Q : Set S)
  let CQ := (Subgroup.centralizer (Q : Set S)).subgroupOf NQ
  have hnot_le : ¬ (NQ ≤ Subgroup.centralizer (Q : Set S)) :=
    fun hle => false_of_normalizer_le_centralizer hnc (by decide) Q (by rw [hQ_card]; decide) hle
  have hCQ_ne_top : CQ ≠ ⊤ := by
    intro htop
    apply hnot_le
    intro n hn
    have hmem : (⟨n, hn⟩ : NQ) ∈ CQ := htop ▸ Subgroup.mem_top _
    exact hmem
  let IQ := {x : Q.toSubgroup // x.1 ≠ 1}
  let _ : Fintype Q.toSubgroup := Fintype.ofFinite _
  let _ : Fintype IQ := Fintype.ofFinite _
  have hcard_IQ : Fintype.card IQ = 3 := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun x : Q.toSubgroup => x.1 = 1))
    have : Unique {x : Q.toSubgroup // x.1 = 1} :=
      ⟨⟨⟨⟨1, Q.toSubgroup.one_mem⟩, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
    rw [Fintype.card_sum, Fintype.card_unique, ← Nat.card_eq_fintype_card (α := Q.toSubgroup),
      show Nat.card Q.toSubgroup = 4 from hQ_card] at hsum
    change 1 + Fintype.card IQ = 4 at hsum
    omega
  let actNQ : NQ →* Equiv.Perm IQ :=
    { toFun := fun n =>
        { toFun := fun x => ⟨⟨n.1 * x.1.1 * n.1⁻¹, (Subgroup.mem_normalizer_iff.mp n.2 _).mp x.1.2⟩,
            fun h1 => x.2 (by
              have h1' : n.1 * x.1.1 * n.1⁻¹ = 1 := h1
              calc x.1.1 = n.1⁻¹ * (n.1 * x.1.1 * n.1⁻¹) * n.1 := by group
                _ = 1 := by rw [h1']; group)⟩
          invFun := fun x => ⟨⟨n.1⁻¹ * x.1.1 * n.1, by
              have hm := (Subgroup.mem_normalizer_iff.mp (NQ.inv_mem n.2) x.1.1).mp x.1.2
              simpa [inv_inv] using hm⟩,
            fun h1 => x.2 (by
              have h1' : n.1⁻¹ * x.1.1 * n.1 = 1 := h1
              calc x.1.1 = n.1 * (n.1⁻¹ * x.1.1 * n.1) * n.1⁻¹ := by group
                _ = 1 := by rw [h1']; group)⟩
          left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; dsimp; group
          right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; dsimp; group }
      map_one' := by ext x; dsimp; group
      map_mul' := fun a b => by ext x; dsimp; group }
  have hker_CQ : actNQ.ker = CQ := by
    ext n; constructor
    · intro hn
      refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
      by_cases hz1 : z = 1
      · subst hz1; group
      · have hfix := Equiv.congr_fun (MonoidHom.mem_ker.mp hn) ⟨⟨z, hz⟩, hz1⟩
        have heq : n.1 * z * n.1⁻¹ = z := congrArg (fun w : IQ => w.1.1) hfix
        calc z * n.1 = (n.1 * z * n.1⁻¹) * n.1 := by rw [heq]
          _ = n.1 * z := by group
    · intro hn
      apply MonoidHom.mem_ker.mpr
      ext x
      dsimp [actNQ]
      have hc : x.1.1 * n.1 = n.1 * x.1.1 := Subgroup.mem_centralizer_iff.mp hn x.1.1 x.1.2
      calc n.1 * x.1.1 * n.1⁻¹ = (x.1.1 * n.1) * n.1⁻¹ := by rw [hc]
        _ = x.1.1 := by group
  have hCQ_idx_dvd6 : CQ.index ∣ 6 := by
    rw [← hker_CQ, Subgroup.index_ker]
    have hd : Nat.card actNQ.range ∣ Nat.card (Equiv.Perm IQ) := actNQ.range.card_subgroup_dvd_card
    rwa [Nat.card_eq_fintype_card (α := Equiv.Perm IQ), Fintype.card_perm, hcard_IQ] at hd
  have hQNQ_le_CQ : Q.toSubgroup.subgroupOf NQ ≤ CQ := by
    intro q hq
    refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    exact congrArg Subtype.val (hQ_comm.is_comm.comm ⟨z, hz⟩ ⟨q.1, hq⟩)
  have hCQ_idx_odd : Odd CQ.index := by
    have hdvd_idx : CQ.index ∣ (Q.toSubgroup.subgroupOf NQ).index :=
      Subgroup.index_dvd_of_le hQNQ_le_CQ
    have hQNQ_card : Nat.card (Q.toSubgroup.subgroupOf NQ) = 4 :=
      (card_subgroupOf_eq Q.le_normalizer).trans hQ_card
    have hNQ_dvd : Nat.card NQ ∣ 4 * m := hcard ▸ NQ.card_subgroup_dvd_card
    have hm_NQ := (Q.toSubgroup.subgroupOf NQ).index_mul_card
    rw [hQNQ_card] at hm_NQ
    have hidx_dvd_m : (Q.toSubgroup.subgroupOf NQ).index ∣ m := by
      rw [← hm_NQ] at hNQ_dvd
      rw [mul_comm _ 4] at hNQ_dvd
      exact (mul_dvd_mul_iff_left (by decide : 4 ≠ 0)).mp hNQ_dvd
    exact hodd.of_dvd_nat (dvd_trans hdvd_idx hidx_dvd_m)
  have hCQ_idx3 : CQ.index = 3 := by
    have hne1 : CQ.index ≠ 1 := fun h1 => hCQ_ne_top (Subgroup.index_eq_one.mp h1)
    have hle6 : CQ.index ≤ 6 := Nat.le_of_dvd (by decide) hCQ_idx_dvd6
    have hod : CQ.index % 2 = 1 := Nat.odd_iff.mp hCQ_idx_odd
    set ci := CQ.index; interval_cases ci <;> omega
  obtain ⟨n₀, hn₀_not_CQ⟩ : ∃ n₀ : NQ, n₀ ∉ CQ := by
    by_contra! hall; exact hCQ_ne_top (eq_top_iff.mpr fun x _ => hall x)
  have hact_ne1 : actNQ n₀ ≠ 1 := fun h1 => hn₀_not_CQ (hker_CQ ▸ MonoidHom.mem_ker.mpr h1)
  have hord_act3 : orderOf (actNQ n₀) = 3 := by
    have hdvd3 : orderOf (actNQ n₀) ∣ 3 := by
      have hd : orderOf (⟨actNQ n₀, ⟨n₀, rfl⟩⟩ : actNQ.range) ∣ Nat.card actNQ.range :=
        orderOf_dvd_natCard _
      have hrc : Nat.card actNQ.range = 3 := by
        rw [← Subgroup.index_ker, hker_CQ, hCQ_idx3]
      rwa [hrc, ← Subgroup.orderOf_coe] at hd
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd3 with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hact_ne1
    · exact h3
  let i_u : IQ := ⟨⟨g₀ * u * g₀⁻¹, hu'_mem⟩, hu'_ne1⟩
  let i_v : IQ := ⟨⟨v, hv_mem⟩, hv_ne1⟩
  have hno_fix : ∀ x : IQ, actNQ n₀ x ≠ x := by
    intro x hfix
    let Rest := {y : IQ // y ≠ x}
    let _ : Fintype Rest := Fintype.ofFinite _
    have hRest_card : Fintype.card Rest = 2 := by
      have hs := Fintype.card_congr (Equiv.sumCompl (fun y : IQ => y = x))
      have : Unique {y : IQ // y = x} := ⟨⟨⟨x, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
      rw [Fintype.card_sum, Fintype.card_unique, hcard_IQ] at hs
      change 1 + Fintype.card Rest = 3 at hs; omega
    let σR : Equiv.Perm Rest :=
      { toFun := fun y => ⟨actNQ n₀ y.1, fun h => y.2 ((actNQ n₀).injective (h.trans hfix.symm))⟩
        invFun := fun y => ⟨(actNQ n₀).symm y.1, fun h => y.2 (by
          have h2 := congrArg (actNQ n₀) h
          rw [Equiv.apply_symm_apply, hfix] at h2
          exact h2)⟩
        left_inv := fun y => Subtype.ext ((actNQ n₀).symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext ((actNQ n₀).apply_symm_apply y.1) }
    have hσR_sq : σR ^ 2 = 1 := by
      have hd : σR ^ Fintype.card (Equiv.Perm Rest) = 1 := pow_card_eq_one
      rwa [Fintype.card_perm, hRest_card] at hd
    have hsq1 : (actNQ n₀) ^ 2 = 1 := by
      ext y
      by_cases hyx : y = x
      · subst hyx; simp [sq, hfix]
      · have h : ((σR ^ 2) ⟨y, hyx⟩).1 = ((1 : Equiv.Perm Rest) ⟨y, hyx⟩).1 :=
          congrArg (fun p : Equiv.Perm Rest => (p ⟨y, hyx⟩).1) hσR_sq
        have h' : (actNQ n₀) ((actNQ n₀) y) = y := by simpa [sq, σR] using h
        simpa [sq] using congrArg (fun z : IQ => z.1.1) h'
    have hd2 : 3 ∣ 2 := by
      have hd0 := orderOf_dvd_of_pow_eq_one hsq1; rwa [hord_act3] at hd0
    omega
  have hact3_one : (actNQ n₀) ^ 3 = 1 := hord_act3 ▸ pow_orderOf_eq_one (actNQ n₀)
  let orbFun : Fin 3 → IQ := fun k => ((actNQ n₀) ^ k.val) i_u
  have horb_inj : Function.Injective orbFun := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab.symm (by simpa [orbFun] using hno_fix i_u)
    · exfalso
      have h1 : (actNQ n₀) (((actNQ n₀) ^ 2) i_u) = (actNQ n₀) i_u := congrArg (actNQ n₀) hab.symm
      have h3 : (actNQ n₀) (((actNQ n₀) ^ 2) i_u) = ((actNQ n₀) ^ 3) i_u := by
        rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply]
      rw [h3, hact3_one] at h1
      exact hno_fix i_u h1.symm
    · exact absurd hab (by simpa [orbFun] using hno_fix i_u)
    · rfl
    · exfalso
      have h1 : ((actNQ n₀) ^ 2) i_u = (actNQ n₀) ((actNQ n₀) i_u) := by
        rw [sq, Equiv.Perm.mul_apply]
      exact hno_fix ((actNQ n₀) i_u) (h1.symm.trans hab.symm)
    · exfalso
      have h1 : (actNQ n₀) (((actNQ n₀) ^ 2) i_u) = (actNQ n₀) i_u := congrArg (actNQ n₀) hab
      have h3 : (actNQ n₀) (((actNQ n₀) ^ 2) i_u) = ((actNQ n₀) ^ 3) i_u := by
        rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply]
      rw [h3, hact3_one] at h1
      exact hno_fix i_u h1.symm
    · exfalso
      have h1 : ((actNQ n₀) ^ 2) i_u = (actNQ n₀) ((actNQ n₀) i_u) := by
        rw [sq, Equiv.Perm.mul_apply]
      exact hno_fix ((actNQ n₀) i_u) (h1.symm.trans hab)
    · rfl
  have horb_surj : Function.Surjective orbFun :=
    ((Fintype.bijective_iff_injective_and_card orbFun).mpr
      ⟨horb_inj, by rw [Fintype.card_fin, hcard_IQ]⟩).2
  obtain ⟨k, hk⟩ := horb_surj i_v
  refine ⟨(n₀.1 ^ k.val) * g₀, ?_⟩
  have hact_pow : ∀ r : ℕ, ((actNQ n₀ ^ r) i_u).1.1 = (n₀.1 ^ r) * (g₀ * u * g₀⁻¹) * (n₀.1 ^ r)⁻¹ := by
    intro r
    induction r with
    | zero => simp; rfl
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change n₀.1 * ((actNQ n₀ ^ r) i_u).1.1 * n₀.1⁻¹ = _
      rw [ih, pow_succ']; group
  have hv_eq := (hact_pow k.val).symm.trans (congrArg (fun z : IQ => z.1.1) hk)
  calc (n₀.1 ^ k.val * g₀) * u * (n₀.1 ^ k.val * g₀)⁻¹
      = (n₀.1 ^ k.val) * (g₀ * u * g₀⁻¹) * (n₀.1 ^ k.val)⁻¹ := by group
    _ = v := hv_eq

lemma odd_prime_dvd_cent_inv_of_odd_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {q u : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hu_odd : Odd u) (hqu : ¬ q ∣ u)
    (hcard : Nat.card S = 4 * (q * u))
    (hnq_odd : haveI : Fact q.Prime := ⟨hq⟩; Odd (Nat.card (Sylow q S)))
    {t₀ : S} (ht₀ : orderOf t₀ = 2) :
    q ∣ Nat.card (Subgroup.centralizer ({t₀} : Set S)) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hm_odd : Odd (q * u) := hq_odd.mul hu_odd
  have hexp2 := sylow_two_exp_two_of_card_four_mul_odd hnc hm_odd hcard
  let Pq : Sylow q S := Classical.arbitrary _
  have hu0 : 0 < u := by obtain ⟨k, hk⟩ := hu_odd; omega
  have hq_ge3 : 3 ≤ q := by
    have h2 := hq.two_le
    have hmod := Nat.odd_iff.mp hq_odd
    omega
  have hnot_q_4u : ¬ q ∣ 4 * u := by
    intro hd
    rcases hq.dvd_mul.mp hd with hq4 | hqu'
    · have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hq4)
      have hle2 := Nat.le_of_dvd (by decide) hq2
      omega
    · exact hqu hqu'
  have hPq_card : Nat.card Pq = q := by
    have hc : Nat.card S = q ^ 1 * (4 * u) := by rw [pow_one, hcard]; ring
    simpa using sylow_card_of_eq_pow_mul q 1 (4 * u) hq (by omega) hnot_q_4u hc Pq
  let Nq := Subgroup.normalizer (Pq : Set S)
  have hNq_idx : Nq.index = Nat.card (Sylow q S) := (Sylow.card_eq_index_normalizer Pq).symm
  have h4_dvd_Nq : 4 ∣ Nat.card Nq := by
    have hm := Nq.index_mul_card
    rw [hcard, hNq_idx] at hm
    have hcop : Nat.Coprime 4 (Nat.card (Sylow q S)) := by
      have hcop2 : Nat.Coprime 2 (Nat.card (Sylow q S)) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
          (Nat.not_even_iff_odd.mpr hnq_odd) (even_iff_two_dvd.mpr hd)
      simpa using hcop2.pow_left 2
    exact hcop.dvd_of_dvd_mul_left ⟨q * u, hm⟩
  let R : Sylow 2 Nq := Classical.arbitrary _
  obtain ⟨P2, hR_le_P2⟩ := (R.isPGroup'.map Nq.subtype).exists_le_sylow
  have hnot2_qu : ¬ 2 ∣ q * u := fun hd => (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hd)
  have hP2_card : Nat.card P2 = 4 :=
    sylow_card_of_eq_pow_mul 2 2 (q * u) (by decide) (Nat.mul_pos hq.pos hu0) hnot2_qu hcard P2
  have hR_le4 : Nat.card R ≤ 4 := by
    have hcm : Nat.card (R.toSubgroup.map Nq.subtype) = Nat.card R.toSubgroup :=
      Subgroup.card_map_of_injective Nq.subtype_injective
    calc Nat.card R = Nat.card R.toSubgroup := rfl
      _ = Nat.card (R.toSubgroup.map Nq.subtype) := hcm.symm
      _ ≤ Nat.card P2.toSubgroup := Subgroup.card_le_of_le hR_le_P2
      _ = 4 := hP2_card
  have h4_dvd_R : 4 ∣ Nat.card R := by
    rw [R.card_eq_multiplicity]
    have h2_le_fac : 2 ≤ (Nat.card Nq).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.card_pos (α := Nq)).ne').mp
        (show 2 ^ 2 ∣ Nat.card Nq from h4_dvd_Nq)
    exact (show 4 = 2 ^ 2 by rfl) ▸ Nat.pow_dvd_pow 2 h2_le_fac
  have hR_card4 : Nat.card R = 4 := le_antisymm hR_le4 (Nat.le_of_dvd Nat.card_pos h4_dvd_R)
  have hR_exp2 : ∀ r : R, r.1.1 ^ 2 = 1 := fun r => by
    let p2_el : P2 := ⟨r.1.1, hR_le_P2 ⟨r.1, r.2, rfl⟩⟩
    exact congrArg Subtype.val (hexp2 P2 p2_el)
  obtain ⟨y₀, hy₀_gen⟩ := (isCyclic_of_prime_card hPq_card).exists_generator
  let y : S := y₀.1
  have hzpow_y : Subgroup.zpowers y = Pq.toSubgroup := by
    apply le_antisymm (Subgroup.zpowers_le.mpr y₀.2)
    intro z hz; obtain ⟨n, hn⟩ := hy₀_gen ⟨z, hz⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hord_y : orderOf y = q := by rw [← Nat.card_zpowers, hzpow_y]; exact hPq_card
  have hy_powq : y ^ q = 1 := by
    calc y ^ q = y ^ orderOf y := by rw [hord_y]
      _ = 1 := pow_orderOf_eq_one y
  have hr_act : ∀ r : R, r.1.1 * y * r.1.1⁻¹ = y ∨ r.1.1 * y * r.1.1⁻¹ = y⁻¹ := by
    intro r
    have hry_Pq : r.1.1 * y * r.1.1⁻¹ ∈ Pq.toSubgroup :=
      (Subgroup.mem_normalizer_iff.mp r.1.2 y).mp y₀.2
    let _ : Fintype Pq.toSubgroup := Fintype.ofFinite _
    let powQ (i : Fin q) : Pq.toSubgroup := ⟨y ^ i.val, Pq.toSubgroup.pow_mem y₀.2 i.val⟩
    have hpowQ_inj : Function.Injective powQ := by
      intro i j hij
      have heq : y ^ i.val = y ^ j.val := congrArg Subtype.val hij
      by_cases hle : i.val ≤ j.val
      · have hsub : y ^ (j.val - i.val) = 1 := by
          apply mul_left_cancel (a := y ^ i.val)
          rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
        have hd : q ∣ j.val - i.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_y] at hd0
        exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega)
      · have hle' : j.val ≤ i.val := by omega
        have hsub : y ^ (i.val - j.val) = 1 := by
          apply mul_left_cancel (a := y ^ j.val)
          rw [← pow_add, Nat.add_sub_of_le hle', heq, mul_one]
        have hd : q ∣ i.val - j.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_y] at hd0
        exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega)
    have hpowQ_surj : Function.Surjective powQ :=
      ((Fintype.bijective_iff_injective_and_card powQ).mpr
        ⟨hpowQ_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
          show Nat.card Pq.toSubgroup = q from hPq_card]⟩).2
    obtain ⟨k, hk⟩ := hpowQ_surj ⟨r.1.1 * y * r.1.1⁻¹, hry_Pq⟩
    have hk_eq : r.1.1 * y * r.1.1⁻¹ = y ^ k.val := (congrArg Subtype.val hk).symm
    have hstep_pow : ∀ a : ℕ, r.1.1 * y ^ a * r.1.1⁻¹ = (y ^ k.val) ^ a := fun a => by
      induction a with
      | zero => simp
      | succ a ih =>
        calc r.1.1 * y ^ (a + 1) * r.1.1⁻¹ = (r.1.1 * y ^ a * r.1.1⁻¹) * (r.1.1 * y * r.1.1⁻¹) := by group
          _ = (y ^ k.val) ^ a * y ^ k.val := by rw [ih, hk_eq]
          _ = (y ^ k.val) ^ (a + 1) := (pow_succ _ _).symm
    have hy_k2 : y ^ (k.val * k.val) = y := by
      have hr2 : r.1.1 * r.1.1 = 1 := by simpa [sq] using hR_exp2 r
      calc y ^ (k.val * k.val) = (y ^ k.val) ^ k.val := pow_mul y k.val k.val
        _ = r.1.1 * y ^ k.val * r.1.1⁻¹ := (hstep_pow k.val).symm
        _ = r.1.1 * (r.1.1 * y * r.1.1⁻¹) * r.1.1⁻¹ := by rw [← hk_eq]
        _ = (r.1.1 * r.1.1) * y * (r.1.1 * r.1.1)⁻¹ := by group
        _ = y := by rw [hr2]; group
    let kv : ℕ := k.val
    have hkv_lt : kv < q := k.isLt
    have hkv_pos : 1 ≤ kv := by
      by_contra hk0
      have hz : k.val = 0 := by omega
      rw [hz, mul_zero, pow_zero] at hy_k2
      rw [← hy_k2, orderOf_one] at hord_y; omega
    have hqdvd_sub : q ∣ kv * kv - 1 := by
      have hsub : y ^ (kv * kv - 1) = 1 := by
        apply mul_left_cancel (a := y)
        have hge1 : 1 ≤ kv * kv := Nat.mul_pos hkv_pos hkv_pos
        calc y * y ^ (kv * kv - 1) = y ^ (1 + (kv * kv - 1)) := by rw [pow_add, pow_one]
          _ = y ^ (kv * kv) := by rw [Nat.add_sub_of_le hge1]
          _ = y * 1 := by rw [hy_k2, mul_one]
      have hd0 := orderOf_dvd_of_pow_eq_one hsub
      rwa [hord_y] at hd0
    have hmul_fac : kv * kv - 1 = (kv - 1) * (kv + 1) := by
      obtain ⟨k', hk'⟩ : ∃ k', kv = k' + 1 := ⟨kv - 1, by omega⟩
      rw [hk']
      have hs : (k' + 1) * (k' + 1) = k' * (k' + 2) + 1 := by ring
      rw [hs, Nat.add_sub_cancel, Nat.add_sub_cancel]
    rw [hmul_fac] at hqdvd_sub
    rcases hq.dvd_mul.mp hqdvd_sub with hd1 | hd2
    · have hk1 : kv = 1 := by
        have := Nat.eq_zero_of_dvd_of_lt hd1 (by omega); omega
      left; rw [hk_eq, show k.val = 1 from hk1, pow_one]
    · have hk_q1 : kv = q - 1 := by
        obtain ⟨c, hc⟩ := hd2
        have hc_pos : 1 ≤ c := by
          by_contra hc0; have hz : c = 0 := by omega
          rw [hz, mul_zero] at hc; omega
        have hc_lt2 : c < 2 := by
          by_contra hge2
          have h2q : q * 2 ≤ q * c := Nat.mul_le_mul_left q (by omega)
          omega
        have hc1 : c = 1 := by omega
        rw [hc1, mul_one] at hc
        omega
      right; rw [hk_eq, show k.val = q - 1 from hk_q1]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hy_powq]
  let IR := {r : R.toSubgroup // r.1.1 ≠ 1}
  let _ : Fintype R.toSubgroup := Fintype.ofFinite R.toSubgroup
  let _ : Fintype IR := Fintype.ofFinite _
  have hIR_card : Fintype.card IR = 3 := by
    have hs := Fintype.card_congr (Equiv.sumCompl (fun r : R.toSubgroup => r.1.1 = 1))
    have : Unique {r : R.toSubgroup // r.1.1 = 1} :=
      ⟨⟨⟨1, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext (Subtype.ext (Subtype.ext ha))⟩
    rw [Fintype.card_sum, Fintype.card_unique, ← Nat.card_eq_fintype_card (α := R.toSubgroup),
      show Nat.card R.toSubgroup = 4 from hR_card4] at hs
    change 1 + Fintype.card IR = 4 at hs; omega
  have : Nontrivial IR := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r₁, r₂, hr12_ne⟩ := exists_pair_ne IR
  obtain ⟨w, hw_ne1, hwy⟩ : ∃ w : R, w.1.1 ≠ 1 ∧ w.1.1 * y * w.1.1⁻¹ = y := by
    rcases hr_act r₁.1 with h1 | h1_inv
    · exact ⟨r₁.1, r₁.2, h1⟩
    · rcases hr_act r₂.1 with h2 | h2_inv
      · exact ⟨r₂.1, r₂.2, h2⟩
      · refine ⟨r₁.1 * r₂.1, ?_, ?_⟩
        · intro hprod1
          apply hr12_ne
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          let s1 : S := r₁.1.1.1
          let s2 : S := r₂.1.1.1
          have hs_prod : s1 * s2 = 1 := hprod1
          have hs1_sq : s1 * s1 = 1 := by simpa [sq] using hR_exp2 r₁.1
          change s1 = s2
          calc s1 = s1 * (s1 * s2) := by rw [hs_prod, mul_one]
            _ = (s1 * s1) * s2 := by group
            _ = s2 := by rw [hs1_sq, one_mul]
        · let s1 : S := r₁.1.1.1
          let s2 : S := r₂.1.1.1
          have hs1 : s1 * y * s1⁻¹ = y⁻¹ := h1_inv
          have hs2 : s2 * y * s2⁻¹ = y⁻¹ := h2_inv
          change (s1 * s2) * y * (s1 * s2)⁻¹ = y
          calc (s1 * s2) * y * (s1 * s2)⁻¹ = s1 * (s2 * y * s2⁻¹) * s1⁻¹ := by group
            _ = s1 * y⁻¹ * s1⁻¹ := by rw [hs2]
            _ = (s1 * y * s1⁻¹)⁻¹ := by group
            _ = (y⁻¹)⁻¹ := by rw [hs1]
            _ = y := inv_inv y
  have hw_ord2 : orderOf w.1.1 = 2 := by
    have hd2 : orderOf w.1.1 ∣ 2 := orderOf_dvd_of_pow_eq_one (hR_exp2 w)
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd2 with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hw_ne1
    · exact h2
  let ws : S := w.1.1
  have hy_cw : y ∈ Subgroup.centralizer ({ws} : Set S) := by
    refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    have hzw : z = ws := hz
    rw [hzw]
    calc ws * y = (ws * y * ws⁻¹) * ws := by group
      _ = y * ws := by rw [hwy]
  have hPq_le_cw : Pq.toSubgroup ≤ Subgroup.centralizer ({ws} : Set S) := by
    rw [← hzpow_y, Subgroup.zpowers_le]
    exact hy_cw
  have hq_dvd_cw : q ∣ Nat.card (Subgroup.centralizer ({ws} : Set S)) :=
    hPq_card ▸ card_dvd_of_le hPq_le_cw
  obtain ⟨g, hgw⟩ := all_involutions_conj_of_card_four_mul_odd hnc hm_odd hcard hw_ord2 ht₀
  have hcard_eq : Nat.card (Subgroup.centralizer ({ws} : Set S)) =
      Nat.card (Subgroup.centralizer ({t₀} : Set S)) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨g * x.1 * g⁻¹, Subgroup.mem_centralizer_iff.mpr fun z hz => by
          have hzt : z = t₀ := hz
          rw [hzt, ← hgw]
          have hwx : ws * x.1 = x.1 * ws := Subgroup.mem_centralizer_iff.mp x.2 ws rfl
          calc (g * ws * g⁻¹) * (g * x.1 * g⁻¹) = g * (ws * x.1) * g⁻¹ := by group
            _ = g * (x.1 * ws) * g⁻¹ := by rw [hwx]
            _ = (g * x.1 * g⁻¹) * (g * ws * g⁻¹) := by group⟩
        invFun := fun x => ⟨g⁻¹ * x.1 * g, Subgroup.mem_centralizer_iff.mpr fun z hz => by
          have hzw : z = ws := hz
          rw [hzw]
          have htx : t₀ * x.1 = x.1 * t₀ := Subgroup.mem_centralizer_iff.mp x.2 t₀ rfl
          have hw_eq : ws = g⁻¹ * t₀ * g := by change w.1.1 = _; rw [← hgw]; group
          calc ws * (g⁻¹ * x.1 * g) = (g⁻¹ * t₀ * g) * (g⁻¹ * x.1 * g) := by rw [← hw_eq]
            _ = g⁻¹ * (t₀ * x.1) * g := by group
            _ = g⁻¹ * (x.1 * t₀) * g := by rw [htx]
            _ = (g⁻¹ * x.1 * g) * (g⁻¹ * t₀ * g) := by group
            _ = (g⁻¹ * x.1 * g) * ws := by rw [← hw_eq]⟩
        left_inv := fun x => by apply Subtype.ext; dsimp; group
        right_inv := fun x => by apply Subtype.ext; dsimp; group }
  rwa [← hcard_eq]

lemma not_simple_card_420 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 420) : False := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fintype S := Fintype.ofFinite S
  have h2_S : 2 ∣ Fintype.card S := by rw [← Nat.card_eq_fintype_card, hcard]; decide
  obtain ⟨t₀, ht₀⟩ := exists_prime_orderOf_dvd_card 2 h2_S
  let _ : Finite (Sylow 7 S) := finite_sylow S 7
  have h7_ge2 : 2 ≤ Nat.card (Sylow 7 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P7 : Sylow 7 S := Classical.arbitrary _
  have hP7_card : Nat.card P7 = 7 :=
    sylow_card_of_eq_pow_mul 7 1 60 (by decide) (by decide) (by decide) hcard P7
  have hP7_idx : P7.toSubgroup.index = 60 := by
    have hm := P7.toSubgroup.index_mul_card
    change P7.toSubgroup.index * Nat.card P7 = Nat.card S at hm
    rw [hP7_card, hcard] at hm; omega
  have hn7_dvd : Nat.card (Sylow 7 S) ∣ 60 := hP7_idx ▸ Sylow.card_dvd_index P7
  have hn7_mod : Nat.card (Sylow 7 S) % 7 = 1 := card_sylow_modEq_one 7 S
  have hn7_eq15 : Nat.card (Sylow 7 S) = 15 := by
    have hle := Nat.le_of_dvd (by decide) hn7_dvd
    set d7 := Nat.card (Sylow 7 S); interval_cases d7 <;> omega
  have h7_cent : 7 ∣ Nat.card (Subgroup.centralizer ({t₀} : Set S)) :=
    odd_prime_dvd_cent_inv_of_odd_sylow (u := 15) hnc (by decide) (by decide) (by decide) (by decide)
      (by omega) (by rw [hn7_eq15]; decide) ht₀
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have hP5_card : Nat.card P5 = 5 :=
    sylow_card_of_eq_pow_mul 5 1 84 (by decide) (by decide) (by decide) hcard P5
  have hP5_idx : P5.toSubgroup.index = 84 := by
    have hm := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at hm
    rw [hP5_card, hcard] at hm; omega
  have hn5_dvd : Nat.card (Sylow 5 S) ∣ 84 := hP5_idx ▸ Sylow.card_dvd_index P5
  have hn5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have hn5_cases : Nat.card (Sylow 5 S) = 6 ∨ Nat.card (Sylow 5 S) = 21 := by
    have hle := Nat.le_of_dvd (by decide) hn5_dvd
    set d5 := Nat.card (Sylow 5 S); interval_cases d5 <;> omega
  have hn5_eq21 : Nat.card (Sylow 5 S) = 21 := hn5_cases.resolve_left fun h6 => by
    let N5 := Subgroup.normalizer (P5 : Set S)
    have hidx6 : N5.index = 6 := (Sylow.card_eq_index_normalizer P5).symm.trans h6
    have hne : N5 ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hidx6; omega
    have hf := two_mul_card_dvd_index_factorial hnc N5 hne
    rw [hcard, hidx6] at hf; revert hf; decide
  have h5_cent : 5 ∣ Nat.card (Subgroup.centralizer ({t₀} : Set S)) :=
    odd_prime_dvd_cent_inv_of_odd_sylow (u := 21) hnc (by decide) (by decide) (by decide) (by decide)
      (by omega) (by rw [hn5_eq21]; decide) ht₀
  have ht0_pg : IsPGroup 2 (Subgroup.zpowers t₀) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, ht₀])
  obtain ⟨P2, ht0_P2⟩ := ht0_pg.exists_le_sylow
  have hP2_card : Nat.card P2 = 4 :=
    sylow_card_of_eq_pow_mul 2 2 105 (by decide) (by decide) (by decide) hcard P2
  have hexp2 := sylow_two_exp_two_of_card_four_mul_odd (m := 105) hnc (by decide) hcard
  have hP2_le_cent : P2.toSubgroup ≤ Subgroup.centralizer ({t₀} : Set S) := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    have hzt : z = t₀ := hz
    rw [hzt]
    have ht_mem : t₀ ∈ P2.toSubgroup := ht0_P2 (Subgroup.mem_zpowers t₀)
    have hx2 : x * x = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 P2 ⟨x, hx⟩)
    have hz2 : t₀ * t₀ = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 P2 ⟨t₀, ht_mem⟩)
    have hzx2 : (t₀ * x) * (t₀ * x) = 1 :=
      by simpa [sq] using congrArg Subtype.val (hexp2 P2 ⟨t₀ * x, P2.toSubgroup.mul_mem ht_mem hx⟩)
    have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
    have hzinv : t₀⁻¹ = t₀ := inv_eq_of_mul_eq_one_right hz2
    have hzxinv : (t₀ * x)⁻¹ = t₀ * x := inv_eq_of_mul_eq_one_right hzx2
    rw [← hzxinv, mul_inv_rev, hxinv, hzinv]
  have h4_cent : 4 ∣ Nat.card (Subgroup.centralizer ({t₀} : Set S)) :=
    hP2_card ▸ card_dvd_of_le hP2_le_cent
  let C0 := Subgroup.centralizer ({t₀} : Set S)
  have h140_cent : 140 ∣ Nat.card C0 := by
    have h20 : 20 ∣ Nat.card C0 :=
      (by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd h4_cent h5_cent
    exact (by decide : Nat.Coprime 20 7).mul_dvd_of_dvd_of_dvd h20 h7_cent
  have hC0_ne_top : C0 ≠ ⊤ := by
    intro htop
    have ht0_center : t₀ ∈ Subgroup.center S := by
      refine Subgroup.mem_center_iff.mpr fun g => ?_
      have hg : g ∈ C0 := htop ▸ Subgroup.mem_top g
      exact (Subgroup.mem_centralizer_iff.mp hg t₀ rfl).symm
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hbot | hctop
    · have ht1 : t₀ = 1 := Subgroup.mem_bot.mp (hbot ▸ ht0_center)
      rw [ht1, orderOf_one] at ht₀; omega
    · apply hnc; refine ⟨⟨fun a b => Subgroup.mem_center_iff.mp (hctop ▸ Subgroup.mem_top b) a⟩⟩
  have hC0_ge140 : 140 ≤ Nat.card C0 := Nat.le_of_dvd Nat.card_pos h140_cent
  have hC0_idx_le3 : C0.index ≤ 3 := by
    have hm := C0.index_mul_card
    rw [hcard] at hm
    by_contra hgt3
    have hge4 : 4 ≤ C0.index := by omega
    have h560 : 4 * 140 ≤ C0.index * Nat.card C0 := Nat.mul_le_mul hge4 hC0_ge140
    omega
  have hC0_idx_ge2 : 2 ≤ C0.index := by
    have hne1 : C0.index ≠ 1 := fun h1 => hC0_ne_top (Subgroup.index_eq_one.mp h1)
    have hpos : 0 < C0.index := by
      by_contra h0; have hz : C0.index = 0 := by omega
      have hm := C0.index_mul_card; rw [hz, zero_mul, hcard] at hm; omega
    omega
  have hf := two_mul_card_dvd_index_factorial hnc C0 hC0_ne_top
  rw [hcard] at hf
  set ci := C0.index
  interval_cases ci
  · revert hf; decide
  · revert hf; decide


set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_q_0 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (q : ℕ) (hq_lo : 91 ≤ q) (hq_hi : q ≤ 102)
    (hcard : Nat.card S = 4 * q) : False := by
  interval_cases q
  · exact kill_no_sylow hnc 7 1 52 7 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 23 1 16 4 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 31 1 12 3 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 47 1 8 2 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_coprime_aut hnc 2 2 95 9 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 2 7 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 97 1 4 2 97 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 7 2 8 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_coprime_aut hnc 11 1 36 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_coprime_aut hnc 5 2 16 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 101 1 4 2 101 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 17 1 24 4 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_q_1 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (q : ℕ) (hq_lo : 103 ≤ q) (hq_hi : q ≤ 114)
    (hcard : Nat.card S = 4 * q) : False := by
  interval_cases q
  · exact kill_no_sylow hnc 103 1 4 2 103 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 13 1 32 5 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_420 hnc (by omega)
  · exact kill_no_sylow hnc 53 1 8 2 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 107 1 4 2 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_frobenius_sq hnc 3 3 16 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 109 1 4 2 109 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 11 1 40 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 37 1 12 3 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 2 6 7 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 113 1 4 2 113 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 19 1 24 4 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_q_2 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (q : ℕ) (hq_lo : 115 ≤ q) (hq_hi : q ≤ 125)
    (hcard : Nat.card S = 4 * q) : False := by
  interval_cases q
  · exact kill_no_sylow hnc 23 1 20 4 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 29 1 16 4 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 13 1 36 6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 59 1 8 2 59 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 17 1 28 5 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_frobenius_sq hnc 2 5 15 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 11 2 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 61 1 8 2 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 41 1 12 3 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 31 1 16 4 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 5 3 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

theorem no_simple_between_360_and_504 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hdvd4 : 4 ∣ Nat.card S)
    (hgt360 : 360 < Nat.card S) (hlt504 : Nat.card S < 504) : False := by
  obtain ⟨q, hq⟩ := hdvd4
  by_cases h1 : q ≤ 102
  · exact kill_q_0 hnc q (by omega) h1 hq
  · by_cases h2 : q ≤ 114
    · exact kill_q_1 hnc q (by omega) h2 hq
    · exact kill_q_2 hnc q (by omega) (by omega) hq

end OMA.EvenSimple364To500

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 :=
  fun S _ _ _ hnc hdvd4 hgt360 hlt504 =>
    OMA.EvenSimple364To500.no_simple_between_360_and_504 S hnc hdvd4 hgt360 hlt504
