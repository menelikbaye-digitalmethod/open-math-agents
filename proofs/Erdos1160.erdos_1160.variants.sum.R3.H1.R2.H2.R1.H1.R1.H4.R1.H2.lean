import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H4.R1.H2`.
-/

namespace OMA.EvenSimple64To164

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma nat_card_subtype_val_ne_one {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card {x : H // x.1 ≠ 1} = Nat.card H - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype {x : H // x.1 ≠ 1} := Fintype.ofFinite _
  let e : Option {x : H // x.1 ≠ 1} ≃ H :=
    { toFun := fun o => match o with | none => 1 | some x => x.1
      invFun := fun y => if h : y.1 = 1 then none else some ⟨y, h⟩
      left_inv := fun o => by cases o with | none => simp | some x => simp [x.2]
      right_inv := fun y => by
        by_cases h : y.1 = 1
        · dsimp; rw [dif_pos h]; exact Subtype.ext h.symm
        · dsimp; rw [dif_neg h] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
  omega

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

/-- Embeddings into `alternatingGroup (Fin m)` from a subgroup `H < S` of index `m`. -/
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

lemma card_orderOf_prime_ge_sylow_mul {S : Type*} [Group S] [Finite S]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hP_card : ∀ P : Sylow p S, Nat.card P = p) :
    Nat.card (Sylow p S) * (p - 1) ≤ Nat.card {g : S // orderOf g = p} := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  let Src := Σ P : Sylow p S, {x : P // x.1 ≠ 1}
  let Dst := {g : S // orderOf g = p}
  have hord_p : ∀ (P : Sylow p S) (x : P), x.1 ≠ 1 → orderOf x.1 = p := by
    intro P x hx1
    have hdvd : orderOf x.1 ∣ p := by
      have hd0 : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
      rwa [hP_card P, ← Subgroup.orderOf_coe x] at hd0
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso; exact hx1 (orderOf_eq_one_iff.mp h1)
    · exact hp_eq
  let f (s : Src) : Dst := ⟨s.2.1.1, hord_p s.1 s.2.1 s.2.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ h
    have hg : x₁.1 = x₂.1 := congrArg Subtype.val h
    have hP_eq : P₁ = P₂ := by
      apply Sylow.ext
      have hz_le₁ : Subgroup.zpowers x₁.1 ≤ P₁.toSubgroup := Subgroup.zpowers_le.mpr x₁.2
      have hz_le₂ : Subgroup.zpowers x₁.1 ≤ P₂.toSubgroup := by
        rw [hg]; exact Subgroup.zpowers_le.mpr x₂.2
      have hz_card : Nat.card (Subgroup.zpowers x₁.1) = p := by
        rw [Nat.card_zpowers, hord_p P₁ x₁ hx₁]
      have eq_of_le_card : ∀ (H : Subgroup S), Subgroup.zpowers x₁.1 ≤ H → Nat.card H = p →
          Subgroup.zpowers x₁.1 = H := by
        intro H hle hH
        let _ : Fintype (Subgroup.zpowers x₁.1) := Fintype.ofFinite _
        let _ : Fintype H := Fintype.ofFinite _
        let inc (z : Subgroup.zpowers x₁.1) : H := ⟨z.1, hle z.2⟩
        have hinj : Function.Injective inc := fun a b hab =>
          Subtype.ext (congrArg (Subtype.val : H → S) hab)
        have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
          ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card, hH]⟩
        apply le_antisymm hle
        intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
        have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2
      exact (eq_of_le_card P₁.toSubgroup hz_le₁ (hP_card P₁)).symm.trans
        (eq_of_le_card P₂.toSubgroup hz_le₂ (hP_card P₂))
    subst hP_eq
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hg)))
  let _ : ∀ P : Sylow p S, Fintype {x : P // x.1 ≠ 1} := fun _ => Fintype.ofFinite _
  let _ : Fintype Src := Sigma.instFintype
  let _ : Fintype Dst := Fintype.ofFinite Dst
  have hcard_fib : ∀ P : Sylow p S, Fintype.card {x : P // x.1 ≠ 1} = p - 1 := by
    intro P
    rw [← Nat.card_eq_fintype_card]
    exact (nat_card_subtype_val_ne_one P.toSubgroup).trans
      (by rw [show Nat.card P.toSubgroup = p from hP_card P])
  have hSrc_card : Fintype.card Src = Nat.card (Sylow p S) * (p - 1) := by
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun P _ => hcard_fib P,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  rw [← hSrc_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf_inj

/-- Rule out order `72 = 3 ^ 2 * 8`. -/
lemma not_simple_card_72 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 72) : False := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  have h3_ge2 : 2 ≤ Nat.card (Sylow 3 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P3 : Sylow 3 S := Classical.arbitrary _
  have hP3_card : Nat.card P3 = 9 :=
    sylow_card_of_eq_pow_mul 3 2 8 (by decide) (by decide) (by decide) hcard P3
  have h3_idx : P3.toSubgroup.index = 8 := by
    have h := P3.toSubgroup.index_mul_card
    change P3.toSubgroup.index * Nat.card P3 = Nat.card S at h
    rw [hP3_card, hcard] at h; omega
  have h3_dvd : Nat.card (Sylow 3 S) ∣ 8 := h3_idx ▸ Sylow.card_dvd_index P3
  have h3_mod : Nat.card (Sylow 3 S) % 3 = 1 := card_sylow_modEq_one 3 S
  have hn3 : Nat.card (Sylow 3 S) = 4 := by
    have hle : Nat.card (Sylow 3 S) ≤ 8 := Nat.le_of_dvd (by decide) h3_dvd
    set c3 := Nat.card (Sylow 3 S)
    interval_cases c3 <;> omega
  let N3 := Subgroup.normalizer (P3 : Set S)
  have hN3_idx : N3.index = 4 := (Sylow.card_eq_index_normalizer P3).symm.trans hn3
  have hN3_ne_top : N3 ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN3_idx; omega
  have hdvd := two_mul_card_dvd_index_factorial hnc N3 hN3_ne_top
  rw [hcard, hN3_idx] at hdvd
  revert hdvd; decide

/-- Rule out order `132 = 2 ^ 2 * 3 * 11`. -/
lemma not_simple_card_132 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 132) : False := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Finite (Sylow 11 S) := finite_sylow S 11
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  let _ : Finite (Sylow 2 S) := finite_sylow S 2
  have h11_ge2 : 2 ≤ Nat.card (Sylow 11 S) := two_le_card_sylow hnc (by decide) (by omega)
  have h3_ge2 : 2 ≤ Nat.card (Sylow 3 S) := two_le_card_sylow hnc (by decide) (by omega)
  have h2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hP11_card : ∀ P : Sylow 11 S, Nat.card P = 11 := fun P =>
    sylow_card_of_eq_pow_mul 11 1 12 (by decide) (by decide) (by decide) hcard P
  have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 3 := fun P =>
    sylow_card_of_eq_pow_mul 3 1 44 (by decide) (by decide) (by decide) hcard P
  have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 4 := fun P =>
    sylow_card_of_eq_pow_mul 2 2 33 (by decide) (by decide) (by decide) hcard P
  let P11₀ : Sylow 11 S := Classical.arbitrary _
  let P3₀ : Sylow 3 S := Classical.arbitrary _
  have h11_idx : P11₀.toSubgroup.index = 12 := by
    have h := P11₀.toSubgroup.index_mul_card
    change P11₀.toSubgroup.index * Nat.card P11₀ = Nat.card S at h
    rw [hP11_card P11₀, hcard] at h; omega
  have h3_idx : P3₀.toSubgroup.index = 44 := by
    have h := P3₀.toSubgroup.index_mul_card
    change P3₀.toSubgroup.index * Nat.card P3₀ = Nat.card S at h
    rw [hP3_card P3₀, hcard] at h; omega
  have h11_dvd : Nat.card (Sylow 11 S) ∣ 12 := h11_idx ▸ Sylow.card_dvd_index P11₀
  have h3_dvd : Nat.card (Sylow 3 S) ∣ 44 := h3_idx ▸ Sylow.card_dvd_index P3₀
  have h11_mod : Nat.card (Sylow 11 S) % 11 = 1 := card_sylow_modEq_one 11 S
  have h3_mod : Nat.card (Sylow 3 S) % 3 = 1 := card_sylow_modEq_one 3 S
  have hn11 : Nat.card (Sylow 11 S) = 12 := by
    have hle : Nat.card (Sylow 11 S) ≤ 12 := Nat.le_of_dvd (by decide) h11_dvd
    set c11 := Nat.card (Sylow 11 S)
    interval_cases c11 <;> omega
  have hn3_ge4 : 4 ≤ Nat.card (Sylow 3 S) := by
    by_contra hlt4
    set c3 := Nat.card (Sylow 3 S)
    interval_cases c3 <;> omega
  have hc11 := card_orderOf_prime_ge_sylow_mul (p := 11) (by decide) hP11_card
  have hc3 := card_orderOf_prime_ge_sylow_mul (p := 3) (by decide) hP3_card
  rw [hn11] at hc11
  have : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P₁, P₂, hP12⟩ := exists_pair_ne (Sylow 2 S)
  have hnot_le : ¬ (P₂.toSubgroup ≤ P₁.toSubgroup) := by
    intro hle; apply hP12; apply Sylow.ext
    let _ : Fintype P₂.toSubgroup := Fintype.ofFinite _
    let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
    let inc (x : P₂.toSubgroup) : P₁.toSubgroup := ⟨x.1, hle x.2⟩
    have hinj : Function.Injective inc := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : P₁.toSubgroup → S) h)
    have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        show Nat.card P₂.toSubgroup = 4 from hP2_card P₂,
        show Nat.card P₁.toSubgroup = 4 from hP2_card P₁]⟩
    apply le_antisymm _ hle
    intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
    have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
  obtain ⟨y₀, hy₀P₂, hy₀_notP₁⟩ : ∃ y₀ ∈ P₂.toSubgroup, y₀ ∉ P₁.toSubgroup := by
    by_contra! hall; exact hnot_le hall
  let _ : Fintype S := Fintype.ofFinite S
  let E11 := {g : S // orderOf g = 11}
  let E3 := {g : S // orderOf g = 3}
  let _ : Fintype E11 := Fintype.ofFinite E11
  let _ : Fintype E3 := Fintype.ofFinite E3
  let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
  let emb : E11 ⊕ (E3 ⊕ (Unit ⊕ P₁.toSubgroup)) → S := fun s =>
    match s with
    | Sum.inl g => g.1
    | Sum.inr (Sum.inl g) => g.1
    | Sum.inr (Sum.inr (Sum.inl ())) => y₀
    | Sum.inr (Sum.inr (Sum.inr x)) => x.1
  have hord_dvd4 : ∀ (P : Sylow 2 S) (z : P.toSubgroup), orderOf z.1 ∣ 4 := fun P z => by
    have hd0 : orderOf z ∣ Nat.card P.toSubgroup := orderOf_dvd_natCard z
    rwa [show Nat.card P.toSubgroup = 4 from hP2_card P, ← Subgroup.orderOf_coe z] at hd0
  have hemb_inj : Function.Injective emb := by
    rintro (a | (a | (⟨⟩ | a))) (b | (b | (⟨⟩ | b))) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso; have h1 := a.2; rw [show a.1 = b.1 from h, b.2] at h1; omega
    · exfalso; have hd := hord_dvd4 P₂ ⟨y₀, hy₀P₂⟩
      change orderOf y₀ ∣ 4 at hd; rw [← show a.1 = y₀ from h, a.2] at hd; omega
    · exfalso; have hd := hord_dvd4 P₁ b
      rw [← show a.1 = b.1 from h, a.2] at hd; omega
    · exfalso; have h1 := a.2; rw [show a.1 = b.1 from h, b.2] at h1; omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
    · exfalso; have hd := hord_dvd4 P₂ ⟨y₀, hy₀P₂⟩
      change orderOf y₀ ∣ 4 at hd; rw [← show a.1 = y₀ from h, a.2] at hd; omega
    · exfalso; have hd := hord_dvd4 P₁ b
      rw [← show a.1 = b.1 from h, a.2] at hd; omega
    · exfalso; have hd := hord_dvd4 P₂ ⟨y₀, hy₀P₂⟩
      change orderOf y₀ ∣ 4 at hd; rw [show y₀ = b.1 from h, b.2] at hd; omega
    · exfalso; have hd := hord_dvd4 P₂ ⟨y₀, hy₀P₂⟩
      change orderOf y₀ ∣ 4 at hd; rw [show y₀ = b.1 from h, b.2] at hd; omega
    · rfl
    · exfalso; exact hy₀_notP₁ ((show y₀ = b.1 from h) ▸ b.2)
    · exfalso; have hd := hord_dvd4 P₁ a
      rw [show a.1 = b.1 from h, b.2] at hd; omega
    · exfalso; have hd := hord_dvd4 P₁ a
      rw [show a.1 = b.1 from h, b.2] at hd; omega
    · exfalso; exact hy₀_notP₁ ((show a.1 = y₀ from h) ▸ a.2)
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Subtype.ext h)
  have hsum := Fintype.card_le_of_injective emb hemb_inj
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    ← Nat.card_eq_fintype_card (α := E11), ← Nat.card_eq_fintype_card (α := E3),
    ← Nat.card_eq_fintype_card (α := P₁.toSubgroup), ← Nat.card_eq_fintype_card (α := S),
    show Nat.card P₁.toSubgroup = 4 from hP2_card P₁, hcard] at hsum
  have hc3_8 : 8 ≤ Nat.card E3 :=
    (Nat.mul_le_mul_right 2 hn3_ge4).trans hc3
  change 12 * 10 ≤ Nat.card E11 at hc11
  omega

/-- Rule out order `144 = 2 ^ 4 * 3 ^ 2`. -/
lemma not_simple_card_144 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 144) : False := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  let _ : Finite (Sylow 2 S) := finite_sylow S 2
  have h3_ge2 : 2 ≤ Nat.card (Sylow 3 S) := two_le_card_sylow hnc (by decide) (by omega)
  have h2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 9 := fun P =>
    sylow_card_of_eq_pow_mul 3 2 16 (by decide) (by decide) (by decide) hcard P
  have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 16 := fun P =>
    sylow_card_of_eq_pow_mul 2 4 9 (by decide) (by decide) (by decide) hcard P
  let P3₀ : Sylow 3 S := Classical.arbitrary _
  have h3_idx : P3₀.toSubgroup.index = 16 := by
    have h := P3₀.toSubgroup.index_mul_card
    change P3₀.toSubgroup.index * Nat.card P3₀ = Nat.card S at h
    rw [hP3_card P3₀, hcard] at h; omega
  have h3_dvd : Nat.card (Sylow 3 S) ∣ 16 := h3_idx ▸ Sylow.card_dvd_index P3₀
  have h3_mod : Nat.card (Sylow 3 S) % 3 = 1 := card_sylow_modEq_one 3 S
  have hn3_cases : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 16 := by
    have hle : Nat.card (Sylow 3 S) ≤ 16 := Nat.le_of_dvd (by decide) h3_dvd
    set c3 := Nat.card (Sylow 3 S)
    interval_cases c3 <;> omega
  rcases hn3_cases with hc4 | hc16
  · let N3 := Subgroup.normalizer (P3₀ : Set S)
    have hN3_idx : N3.index = 4 := (Sylow.card_eq_index_normalizer P3₀).symm.trans hc4
    have hN3_ne_top : N3 ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN3_idx; omega
    have hdvd := two_mul_card_dvd_index_factorial hnc N3 hN3_ne_top
    rw [hcard, hN3_idx] at hdvd
    revert hdvd; decide
  · by_cases hex_inter : ∃ P₁ P₂ : Sylow 3 S, P₁ ≠ P₂ ∧ P₁.toSubgroup ⊓ P₂.toSubgroup ≠ ⊥
    · obtain ⟨P₁, P₂, hne12, hI_ne_bot⟩ := hex_inter
      obtain ⟨t, ht_mem, ht_ne1⟩ : ∃ t ∈ P₁.toSubgroup ⊓ P₂.toSubgroup, t ≠ (1 : S) := by
        by_contra! hall
        exact hI_ne_bot (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
      have hcomm₁ : IsMulCommutative P₁.toSubgroup :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP3_card P₁)
      have hcomm₂ : IsMulCommutative P₂.toSubgroup :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP3_card P₂)
      let C := Subgroup.centralizer ({t} : Set S)
      have hP1_le_C : P₁.toSubgroup ≤ C := by
        intro x hx y hy; rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hcomm₁.is_comm.comm ⟨t, ht_mem.1⟩ ⟨x, hx⟩)
      have hP2_le_C : P₂.toSubgroup ≤ C := by
        intro x hx y hy; rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hcomm₂.is_comm.comm ⟨t, ht_mem.2⟩ ⟨x, hx⟩)
      have h9_dvd_C : 9 ∣ Nat.card C := by
        rw [← show Nat.card P₁.toSubgroup = 9 from hP3_card P₁]
        exact Subgroup.card_dvd_of_le hP1_le_C
      have h9_lt_C : 9 < Nat.card C := by
        by_contra hle9
        have hc9 : Nat.card C = 9 :=
          le_antisymm (by omega) (Nat.le_of_dvd Nat.card_pos h9_dvd_C)
        have eq_C : ∀ (P : Sylow 3 S), P.toSubgroup ≤ C → P.toSubgroup = C := fun P hle => by
          let _ : Fintype P.toSubgroup := Fintype.ofFinite _
          let _ : Fintype C := Fintype.ofFinite _
          let inc (x : P.toSubgroup) : C := ⟨x.1, hle x.2⟩
          have hinj : Function.Injective inc := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : C → S) h)
          have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
            ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              show Nat.card P.toSubgroup = 9 from hP3_card P, hc9]⟩
          apply le_antisymm hle
          intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
          have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
        exact hne12 (Sylow.ext ((eq_C P₁ hP1_le_C).trans (eq_C P₂ hP2_le_C).symm))
      have hC_ne_top : C ≠ ⊤ := by
        intro htop
        have ht_cent : t ∈ Subgroup.center S := by
          rw [Subgroup.mem_center_iff]; intro g
          have hgC : g ∈ C := htop ▸ Subgroup.mem_top g
          exact (hgC t rfl).symm
        have hZ_ne_bot : Subgroup.center S ≠ ⊥ :=
          fun hbot => ht_ne1 (Subgroup.mem_bot.mp (hbot ▸ ht_cent))
        have hZ_top : Subgroup.center S = ⊤ :=
          (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
            hZ_ne_bot
        exact hnc ⟨⟨fun a b => Subgroup.mem_center_iff.mp (hZ_top ▸ Subgroup.mem_top b) a⟩⟩
      have hC_dvd_144 : Nat.card C ∣ 144 := hcard ▸ C.card_subgroup_dvd_card
      have hC_lt_144 : Nat.card C < 144 := by
        by_contra hge144
        have hc144 : Nat.card C = 144 := le_antisymm (Nat.le_of_dvd (by decide) hC_dvd_144) (by omega)
        have hidx1 : C.index = 1 := by
          have hm := C.index_mul_card; rw [hc144, hcard] at hm; omega
        exact hC_ne_top (Subgroup.index_eq_one.mp hidx1)
      have hC_cases : Nat.card C = 18 ∨ Nat.card C = 36 ∨ Nat.card C = 72 := by
        set cc := Nat.card C
        interval_cases cc <;> omega
      rcases hC_cases with hc18 | hc36 | hc72
      · -- Inside `C` of order `18 = 3 ^ 2 * 2`, `Sylow 3 C` is a subsingleton!
        let _ : Finite (Sylow 3 C) := finite_sylow C 3
        let Q₀ : Sylow 3 C := Classical.arbitrary _
        have hQ₀_card : Nat.card Q₀ = 9 :=
          sylow_card_of_eq_pow_mul 3 2 2 (by decide) (by decide) (by decide) hc18 Q₀
        have hQ₀_idx : Q₀.toSubgroup.index = 2 := by
          have hm := Q₀.toSubgroup.index_mul_card
          change Q₀.toSubgroup.index * Nat.card Q₀ = Nat.card C at hm
          rw [hQ₀_card, hc18] at hm; omega
        have h_dvd2 : Nat.card (Sylow 3 C) ∣ 2 := hQ₀_idx ▸ Sylow.card_dvd_index Q₀
        have h_mod3 : Nat.card (Sylow 3 C) % 3 = 1 := card_sylow_modEq_one 3 C
        have h_le2 : Nat.card (Sylow 3 C) ≤ 2 := Nat.le_of_dvd (by decide) h_dvd2
        have hn3_C1 : Nat.card (Sylow 3 C) = 1 := by
          set sc := Nat.card (Sylow 3 C)
          interval_cases sc <;> omega
        have hsub : Subsingleton (Sylow 3 C) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        let H₁ : Subgroup C := P₁.toSubgroup.subgroupOf C
        let H₂ : Subgroup C := P₂.toSubgroup.subgroupOf C
        have hH₁_card : Nat.card H₁ = 9 := (Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hP1_le_C x.2⟩, x.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans (hP3_card P₁)
        have hH₂_card : Nat.card H₂ = 9 := (Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hP2_le_C x.2⟩, x.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans (hP3_card P₂)
        obtain ⟨S₁, hH₁_le⟩ := (IsPGroup.of_card (p := 3) (n := 2) hH₁_card).exists_le_sylow
        obtain ⟨S₂, hH₂_le⟩ := (IsPGroup.of_card (p := 3) (n := 2) hH₂_card).exists_le_sylow
        have hS_eq : S₁ = S₂ := Subsingleton.elim S₁ S₂
        have hS₁_card : Nat.card S₁ = 9 :=
          sylow_card_of_eq_pow_mul 3 2 2 (by decide) (by decide) (by decide) hc18 S₁
        have eq_S₁ : ∀ (H : Subgroup C), H ≤ S₁.toSubgroup → Nat.card H = 9 → H = S₁.toSubgroup :=
          fun H hle hHc => by
            let _ : Fintype H := Fintype.ofFinite _
            let _ : Fintype S₁.toSubgroup := Fintype.ofFinite _
            let inc (x : H) : S₁.toSubgroup := ⟨x.1, hle x.2⟩
            have hinj : Function.Injective inc := fun a b h =>
              Subtype.ext (congrArg (Subtype.val : S₁.toSubgroup → C) h)
            have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
              ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
                hHc, show Nat.card S₁.toSubgroup = 9 from hS₁_card]⟩
            apply le_antisymm hle
            intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
            have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
        have hH12 : H₁ = H₂ :=
          (eq_S₁ H₁ hH₁_le hH₁_card).trans (eq_S₁ H₂ (hS_eq ▸ hH₂_le) hH₂_card).symm
        apply hne12; apply Sylow.ext; ext g
        constructor
        · intro hg
          have hmem : (⟨g, hP1_le_C hg⟩ : C) ∈ H₂ := hH12 ▸ hg
          exact hmem
        · intro hg
          have hmem : (⟨g, hP2_le_C hg⟩ : C) ∈ H₁ := hH12.symm ▸ hg
          exact hmem
      · have hidx4 : C.index = 4 := by
          have hm := C.index_mul_card; rw [hc36, hcard] at hm; omega
        have hdvd := two_mul_card_dvd_index_factorial hnc C hC_ne_top
        rw [hcard, hidx4] at hdvd; revert hdvd; decide
      · have hidx2 : C.index = 2 := by
          have hm := C.index_mul_card; rw [hc72, hcard] at hm; omega
        have hdvd := two_mul_card_dvd_index_factorial hnc C hC_ne_top
        rw [hcard, hidx2] at hdvd; revert hdvd; decide
    · -- Pairwise trivial Sylow 3-intersections: `16 * 8 = 128` non-1 3-elements + `17` 2-elements > 144!
      have hall_triv : ∀ P₁ P₂ : Sylow 3 S, P₁ ≠ P₂ → P₁.toSubgroup ⊓ P₂.toSubgroup = ⊥ :=
        fun P₁ P₂ hne => Classical.byContradiction fun h => hex_inter ⟨P₁, P₂, hne, h⟩
      have : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨Q₁, Q₂, hQ12⟩ := exists_pair_ne (Sylow 2 S)
      have hnot_le2 : ¬ (Q₂.toSubgroup ≤ Q₁.toSubgroup) := by
        intro hle; apply hQ12; apply Sylow.ext
        let _ : Fintype Q₂.toSubgroup := Fintype.ofFinite _
        let _ : Fintype Q₁.toSubgroup := Fintype.ofFinite _
        let inc (x : Q₂.toSubgroup) : Q₁.toSubgroup := ⟨x.1, hle x.2⟩
        have hinj : Function.Injective inc := fun a b h =>
          Subtype.ext (congrArg (Subtype.val : Q₁.toSubgroup → S) h)
        have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
          ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
            show Nat.card Q₂.toSubgroup = 16 from hP2_card Q₂,
            show Nat.card Q₁.toSubgroup = 16 from hP2_card Q₁]⟩
        apply le_antisymm _ hle
        intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
        have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
      obtain ⟨y₀, hy₀Q₂, hy₀_notQ₁⟩ : ∃ y₀ ∈ Q₂.toSubgroup, y₀ ∉ Q₁.toSubgroup := by
        by_contra! hall; exact hnot_le2 hall
      let _ : Fintype S := Fintype.ofFinite S
      let _ : Fintype (Sylow 3 S) := Fintype.ofFinite _
      let _ : ∀ P : Sylow 3 S, Fintype {x : P // x.1 ≠ 1} := fun _ => Fintype.ofFinite _
      let Src3 := Σ P : Sylow 3 S, {x : P // x.1 ≠ 1}
      let _ : Fintype Src3 := Sigma.instFintype
      let _ : Fintype Q₁.toSubgroup := Fintype.ofFinite _
      have hSrc3_card : Fintype.card Src3 = 128 := by
        have hfib : ∀ P : Sylow 3 S, Fintype.card {x : P // x.1 ≠ 1} = 8 := fun P => by
          rw [← Nat.card_eq_fintype_card]
          exact (nat_card_subtype_val_ne_one P.toSubgroup).trans
            (by rw [show Nat.card P.toSubgroup = 9 from hP3_card P])
        rw [Fintype.card_sigma, Finset.sum_congr rfl fun P _ => hfib P,
          Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hc16, smul_eq_mul]
      let emb : Src3 ⊕ (Unit ⊕ Q₁.toSubgroup) → S := fun s =>
        match s with
        | Sum.inl ⟨_, x⟩ => x.1.1
        | Sum.inr (Sum.inl ()) => y₀
        | Sum.inr (Sum.inr z) => z.1
      have hord_dvd9 : ∀ (P : Sylow 3 S) (x : P), orderOf x.1 ∣ 9 := fun P x => by
        have hd0 : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
        rwa [hP3_card P, ← Subgroup.orderOf_coe x] at hd0
      have hord_dvd16 : ∀ (Q : Sylow 2 S) (z : Q.toSubgroup), orderOf z.1 ∣ 16 := fun Q z => by
        have hd0 : orderOf z ∣ Nat.card Q.toSubgroup := orderOf_dvd_natCard z
        rwa [show Nat.card Q.toSubgroup = 16 from hP2_card Q, ← Subgroup.orderOf_coe z] at hd0
      have hne_ord1 : ∀ (P : Sylow 3 S) (x : {x : P // x.1 ≠ 1}), orderOf x.1.1 ≠ 1 :=
        fun _ x h1 => x.2 (orderOf_eq_one_iff.mp h1)
      have hemb_inj : Function.Injective emb := by
        rintro (⟨P₁, x₁⟩ | (⟨⟩ | a)) (⟨P₂, x₂⟩ | (⟨⟩ | b)) h
        · by_cases hP : P₁ = P₂
          · subst hP
            exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext h))))
          · exfalso
            have hmem : x₁.1.1 ∈ P₁.toSubgroup ⊓ P₂.toSubgroup :=
              ⟨x₁.1.2, (show x₁.1.1 = x₂.1.1 from h) ▸ x₂.1.2⟩
            rw [hall_triv P₁ P₂ hP, Subgroup.mem_bot] at hmem
            exact x₁.2 hmem
        · exfalso
          have hd9 := hord_dvd9 P₁ x₁.1
          have hd16 := hord_dvd16 Q₂ ⟨y₀, hy₀Q₂⟩
          change orderOf y₀ ∣ 16 at hd16
          rw [← show x₁.1.1 = y₀ from h] at hd16
          have hd1 : orderOf x₁.1.1 ∣ 1 := Nat.dvd_gcd hd9 hd16
          exact hne_ord1 P₁ x₁ (Nat.dvd_one.mp hd1)
        · exfalso
          have hd9 := hord_dvd9 P₁ x₁.1
          have hd16 := hord_dvd16 Q₁ b
          rw [← show x₁.1.1 = b.1 from h] at hd16
          exact hne_ord1 P₁ x₁ (Nat.dvd_one.mp (Nat.dvd_gcd hd9 hd16))
        · exfalso
          have hd9 := hord_dvd9 P₂ x₂.1
          have hd16 := hord_dvd16 Q₂ ⟨y₀, hy₀Q₂⟩
          change orderOf y₀ ∣ 16 at hd16
          rw [show y₀ = x₂.1.1 from h] at hd16
          exact hne_ord1 P₂ x₂ (Nat.dvd_one.mp (Nat.dvd_gcd hd9 hd16))
        · rfl
        · exfalso; exact hy₀_notQ₁ ((show y₀ = b.1 from h) ▸ b.2)
        · exfalso
          have hd9 := hord_dvd9 P₂ x₂.1
          have hd16 := hord_dvd16 Q₁ a
          rw [show a.1 = x₂.1.1 from h] at hd16
          exact hne_ord1 P₂ x₂ (Nat.dvd_one.mp (Nat.dvd_gcd hd9 hd16))
        · exfalso; exact hy₀_notQ₁ ((show a.1 = y₀ from h) ▸ a.2)
        · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)
      have hsum := Fintype.card_le_of_injective emb hemb_inj
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, hSrc3_card,
        ← Nat.card_eq_fintype_card (α := Q₁.toSubgroup), ← Nat.card_eq_fintype_card (α := S),
        show Nat.card Q₁.toSubgroup = 16 from hP2_card Q₁, hcard] at hsum
      omega

/-- Helper: `5`-cycles `u6 = (0 1 2 3 4)` and `v6 = (1 2 3 4 5)` generate `alternatingGroup (Fin 6)`. -/
def genU6_perm : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

def genV6_perm : Equiv.Perm (Fin 6) :=
  Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5

lemma eval_perm6_eq {p q : Equiv.Perm (Fin 6)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2)
    (h3 : p 3 = q 3) (h4 : p 4 = q 4) (h5 : p 5 = q 5) : p = q :=
  Equiv.ext fun x => by
    fin_cases x
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

lemma alternatingGroup_fin6_gen_by_five_cycles :
    ∃ u v : alternatingGroup (Fin 6),
      u ^ 5 = 1 ∧ v ^ 5 = 1 ∧
      Subgroup.closure ({u, v} : Set (alternatingGroup (Fin 6))) = ⊤ := by
  have hu_alt : genU6_perm ∈ alternatingGroup (Fin 6) := by
    dsimp [genU6_perm]
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  have hv_alt : genV6_perm ∈ alternatingGroup (Fin 6) := by
    dsimp [genV6_perm]
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  let u : alternatingGroup (Fin 6) := ⟨genU6_perm, hu_alt⟩
  let v : alternatingGroup (Fin 6) := ⟨genV6_perm, hv_alt⟩
  have hu5_p : genU6_perm ^ 5 = 1 := eval_perm6_eq
    (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
  have hv5_p : genV6_perm ^ 5 = 1 := eval_perm6_eq
    (by simp [genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [genV6_perm, pow_succ, Equiv.swap_apply_def])
  refine ⟨u, v, Subtype.ext hu5_p, Subtype.ext hv5_p, ?_⟩
  let K := Subgroup.closure ({u, v} : Set (alternatingGroup (Fin 6)))
  have huK : u ∈ K := Subgroup.subset_closure (by simp)
  have hvK : v ∈ K := Subgroup.subset_closure (by simp)
  -- `w = v * u * v * u^4 * v^3` equals `(0 1)(2 3)` and fixes `5`!
  let w := v * u * v * u ^ 4 * v ^ 3
  have hwK : w ∈ K := K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hvK huK) hvK) (K.pow_mem huK 4)) (K.pow_mem hvK 3)
  have hw_eval : (w : Equiv.Perm (Fin 6)) = Equiv.swap 0 1 * Equiv.swap 2 3 := eval_perm6_eq
    (by simp [w, u, v, genU6_perm, genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [w, u, v, genU6_perm, genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [w, u, v, genU6_perm, genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [w, u, v, genU6_perm, genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [w, u, v, genU6_perm, genV6_perm, pow_succ, Equiv.swap_apply_def])
    (by simp [w, u, v, genU6_perm, genV6_perm, pow_succ, Equiv.swap_apply_def])
  -- Stabilizer of `5 : Fin 6` in `K`!
  let St : Subgroup K :=
    { carrier := {x : K | (x.1 : Equiv.Perm (Fin 6)) 5 = 5}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by
        change (a.1 : Equiv.Perm (Fin 6)) ((b.1 : Equiv.Perm (Fin 6)) 5) = 5
        rw [hb, ha]
      inv_mem' := fun {a} ha => by
        change (a.1 : Equiv.Perm (Fin 6))⁻¹ 5 = 5
        exact (a.1 : Equiv.Perm (Fin 6)).symm_apply_eq.mpr ha.symm }
  have hu_st : (⟨u, huK⟩ : K) ∈ St := by
    change genU6_perm 5 = 5
    simp [genU6_perm, Equiv.swap_apply_def]
  have hw_st : (⟨w, hwK⟩ : K) ∈ St := by
    change (w : Equiv.Perm (Fin 6)) 5 = 5
    rw [hw_eval]; simp [Equiv.swap_apply_def]
  let u_s : St := ⟨⟨u, huK⟩, hu_st⟩
  let w_s : St := ⟨⟨w, hwK⟩, hw_st⟩
  let c_s : St := u_s * w_s
  let d_s : St := u_s ^ 2 * c_s * u_s ^ 3
  let w1_s : St := c_s * d_s
  let w2_s : St := c_s * w1_s * c_s ^ 2
  have hc_eval : ((c_s : K).1 : Equiv.Perm (Fin 6)) = Equiv.swap 0 2 * Equiv.swap 2 4 := by
    have hval : ((c_s : K).1 : Equiv.Perm (Fin 6)) = genU6_perm * (w : Equiv.Perm (Fin 6)) := rfl
    rw [hval, hw_eval]
    exact eval_perm6_eq
      (by simp [genU6_perm, Equiv.swap_apply_def])
      (by simp [genU6_perm, Equiv.swap_apply_def])
      (by simp [genU6_perm, Equiv.swap_apply_def])
      (by simp [genU6_perm, Equiv.swap_apply_def])
      (by simp [genU6_perm, Equiv.swap_apply_def])
      (by simp [genU6_perm, Equiv.swap_apply_def])
  have hw1_eval : ((w1_s : K).1 : Equiv.Perm (Fin 6)) = Equiv.swap 0 2 * Equiv.swap 1 4 := by
    have hval : ((w1_s : K).1 : Equiv.Perm (Fin 6)) =
        ((c_s : K).1 : Equiv.Perm (Fin 6)) *
          (genU6_perm ^ 2 * ((c_s : K).1 : Equiv.Perm (Fin 6)) * genU6_perm ^ 3) := rfl
    rw [hval, hc_eval]
    exact eval_perm6_eq
      (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [genU6_perm, pow_succ, Equiv.swap_apply_def])
  have hw2_eval : ((w2_s : K).1 : Equiv.Perm (Fin 6)) = Equiv.swap 0 1 * Equiv.swap 2 4 := by
    have hval : ((w2_s : K).1 : Equiv.Perm (Fin 6)) =
        ((c_s : K).1 : Equiv.Perm (Fin 6)) * ((w1_s : K).1 : Equiv.Perm (Fin 6)) *
          ((c_s : K).1 : Equiv.Perm (Fin 6)) ^ 2 := rfl
    rw [hval, hc_eval, hw1_eval]
    exact eval_perm6_eq
      (by simp [pow_succ, Equiv.swap_apply_def])
      (by simp [pow_succ, Equiv.swap_apply_def])
      (by simp [pow_succ, Equiv.swap_apply_def])
      (by simp [pow_succ, Equiv.swap_apply_def])
      (by simp [pow_succ, Equiv.swap_apply_def])
      (by simp [pow_succ, Equiv.swap_apply_def])
  have hord_us : orderOf u_s = 5 := by
    rw [← Subgroup.orderOf_coe u_s, ← Subgroup.orderOf_coe (u_s : K),
      ← Subgroup.orderOf_coe ((u_s : K) : alternatingGroup (Fin 6))]
    change orderOf genU6_perm = 5
    have hne : genU6_perm ≠ 1 := fun h => by
      have h0 := Equiv.Perm.ext_iff.mp h 0; simp [genU6_perm, Equiv.swap_apply_def] at h0
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hu5_p) with h1 | h5
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h5
  have hord_cs : orderOf c_s = 3 := by
    rw [← Subgroup.orderOf_coe c_s, ← Subgroup.orderOf_coe (c_s : K),
      ← Subgroup.orderOf_coe ((c_s : K) : alternatingGroup (Fin 6))]
    have hne : ((c_s : K).1 : Equiv.Perm (Fin 6)) ≠ 1 := fun h => by
      have h0 := Equiv.Perm.ext_iff.mp h 0
      rw [hc_eval] at h0; simp [Equiv.swap_apply_def] at h0
    have hp3 : ((c_s : K).1 : Equiv.Perm (Fin 6)) ^ 3 = 1 := by
      rw [hc_eval]
      exact eval_perm6_eq
        (by simp [pow_succ, Equiv.swap_apply_def]) (by simp [pow_succ, Equiv.swap_apply_def])
        (by simp [pow_succ, Equiv.swap_apply_def]) (by simp [pow_succ, Equiv.swap_apply_def])
        (by simp [pow_succ, Equiv.swap_apply_def]) (by simp [pow_succ, Equiv.swap_apply_def])
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp3) with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h3
  have h5_st : 5 ∣ Nat.card St := hord_us ▸ orderOf_dvd_natCard u_s
  have h3_st : 3 ∣ Nat.card St := hord_cs ▸ orderOf_dvd_natCard c_s
  obtain ⟨a, b, ha2, hb2, hab, ha_ne1, hb_ne1, hab_ne⟩ :
      ∃ a b : St, a * a = 1 ∧ b * b = 1 ∧ a * b = b * a ∧ a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
    refine ⟨w1_s, w2_s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change ((w1_s : K).1 : Equiv.Perm (Fin 6)) * ((w1_s : K).1 : Equiv.Perm (Fin 6)) = 1
      rw [hw1_eval]
      exact eval_perm6_eq
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
    · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change ((w2_s : K).1 : Equiv.Perm (Fin 6)) * ((w2_s : K).1 : Equiv.Perm (Fin 6)) = 1
      rw [hw2_eval]
      exact eval_perm6_eq
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
    · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change ((w1_s : K).1 : Equiv.Perm (Fin 6)) * ((w2_s : K).1 : Equiv.Perm (Fin 6)) =
        ((w2_s : K).1 : Equiv.Perm (Fin 6)) * ((w1_s : K).1 : Equiv.Perm (Fin 6))
      rw [hw1_eval, hw2_eval]
      exact eval_perm6_eq
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
    · intro h
      have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val h))) 0
      change ((w1_s : K).1 : Equiv.Perm (Fin 6)) 0 = 0 at h0
      rw [hw1_eval] at h0; simp [Equiv.swap_apply_def] at h0
    · intro h
      have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val h))) 0
      change ((w2_s : K).1 : Equiv.Perm (Fin 6)) 0 = 0 at h0
      rw [hw2_eval] at h0; simp [Equiv.swap_apply_def] at h0
    · intro h
      have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val h))) 0
      change ((w1_s : K).1 : Equiv.Perm (Fin 6)) 0 = ((w2_s : K).1 : Equiv.Perm (Fin 6)) 0 at h0
      rw [hw1_eval, hw2_eval] at h0; simp [Equiv.swap_apply_def] at h0
  have hab2 : (a * b) * (a * b) = 1 := by
    rw [mul_assoc, ← mul_assoc b a b, ← hab, mul_assoc a b b, hb2, mul_one, ha2]
  let V4 : Subgroup St :=
    { carrier := {x : St | x = 1 ∨ x = a ∨ x = b ∨ x = a * b}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
        · left; group
        · right; left; group
        · right; right; left; group
        · right; right; right; group
        · right; left; group
        · left; exact ha2
        · right; right; right; rfl
        · right; right; left; rw [← mul_assoc, ha2, one_mul]
        · right; right; left; group
        · right; right; right; exact hab.symm
        · left; exact hb2
        · right; left; rw [← mul_assoc, ← hab, mul_assoc, hb2, mul_one]
        · right; right; right; group
        · right; right; left; rw [hab, mul_assoc, ha2, mul_one]
        · right; left; rw [mul_assoc, hb2, mul_one]
        · left; exact hab2
      inv_mem' := by
        rintro x (rfl | rfl | rfl | rfl)
        · left; exact inv_one
        · right; left; exact inv_eq_of_mul_eq_one_right ha2
        · right; right; left; exact inv_eq_of_mul_eq_one_right hb2
        · right; right; right; exact inv_eq_of_mul_eq_one_right hab2 }
  have hV4_card : Nat.card V4 = 4 := by
    let f4 : Fin 4 → V4 := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨1, Or.inl rfl⟩
      | ⟨1, _⟩ => ⟨a, Or.inr (Or.inl rfl)⟩
      | ⟨2, _⟩ => ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩
      | ⟨3, _⟩ => ⟨a * b, Or.inr (Or.inr (Or.inr rfl))⟩
    have hab_ne1 : a * b ≠ 1 := fun h => by
      have h1 : a * (a * b) = a * 1 := congrArg (a * ·) h
      rw [← mul_assoc, ha2, one_mul, mul_one] at h1; exact hab_ne h1.symm
    have ha_ne_ab : a ≠ a * b := fun h => by
      have h1 : a⁻¹ * a = a⁻¹ * (a * b) := congrArg (a⁻¹ * ·) h
      rw [inv_mul_cancel, inv_mul_cancel_left] at h1; exact hb_ne1 h1.symm
    have hb_ne_ab : b ≠ a * b := fun h => by
      have h1 : b * b⁻¹ = (a * b) * b⁻¹ := congrArg (· * b⁻¹) h
      rw [mul_inv_cancel, mul_inv_cancel_right] at h1; exact ha_ne1 h1.symm
    have hf4_inj : Function.Injective f4 := by
      intro i j h
      have hv : (f4 i).1 = (f4 j).1 := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> dsimp only [f4] at hv
      · rfl
      · exact absurd hv.symm ha_ne1
      · exact absurd hv.symm hb_ne1
      · exact absurd hv.symm hab_ne1
      · exact absurd hv ha_ne1
      · rfl
      · exact absurd hv hab_ne
      · exact absurd hv ha_ne_ab
      · exact absurd hv hb_ne1
      · exact absurd hv.symm hab_ne
      · rfl
      · exact absurd hv hb_ne_ab
      · exact absurd hv hab_ne1
      · exact absurd hv.symm ha_ne_ab
      · exact absurd hv.symm hb_ne_ab
      · rfl
    have hf4_surj : Function.Surjective f4 := by
      rintro ⟨x, rfl | rfl | rfl | rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f4 ⟨hf4_inj, hf4_surj⟩).symm).trans (Nat.card_fin 4)
  have h4_st : 4 ∣ Nat.card St := hV4_card ▸ V4.card_subgroup_dvd_card
  have h60_st : 60 ∣ Nat.card St :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4_st
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3_st h5_st)
  have h60_le_st : 60 ≤ Nat.card St := Nat.le_of_dvd Nat.card_pos h60_st
  -- Show `[K : St] = 6` via coset representatives sending `5` to `0, 1, 2, 3, 4, 5`!
  let repK : Fin 6 → K := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨u ^ 1 * v ^ 4, K.mul_mem (K.pow_mem huK 1) (K.pow_mem hvK 4)⟩
    | ⟨1, _⟩ => ⟨v ^ 1, K.pow_mem hvK 1⟩
    | ⟨2, _⟩ => ⟨v ^ 2, K.pow_mem hvK 2⟩
    | ⟨3, _⟩ => ⟨v ^ 3, K.pow_mem hvK 3⟩
    | ⟨4, _⟩ => ⟨v ^ 4, K.pow_mem hvK 4⟩
    | ⟨5, _⟩ => 1
  have hrep_at5 : ∀ i : Fin 6, ((repK i).1 : Equiv.Perm (Fin 6)) 5 = i := fun i => by
    fin_cases i <;> simp [repK, u, v, genU6_perm, genV6_perm, pow_succ, Equiv.swap_apply_def]
  have hcoset_inj : Function.Injective (fun i : Fin 6 => (QuotientGroup.mk (repK i) : K ⧸ St)) := by
    intro i j h
    have hmem : (repK i)⁻¹ * repK j ∈ St := QuotientGroup.eq.mp h
    have hfix : (((repK i)⁻¹ * repK j).1 : Equiv.Perm (Fin 6)) 5 = 5 := hmem
    have heq5 : ((repK j).1 : Equiv.Perm (Fin 6)) 5 = ((repK i).1 : Equiv.Perm (Fin 6)) 5 := by
      have h1 := congrArg ((repK i).1 : Equiv.Perm (Fin 6)) hfix
      simpa [Equiv.Perm.mul_apply] using h1
    rw [hrep_at5 i, hrep_at5 j] at heq5
    exact heq5.symm
  have h6_le_idx : 6 ≤ St.index :=
    calc 6 = Nat.card (Fin 6) := (Nat.card_fin 6).symm
      _ ≤ Nat.card (K ⧸ St) := Nat.card_le_card_of_injective _ hcoset_inj
      _ = St.index := St.index_eq_card.symm
  have h360_le_K : 360 ≤ Nat.card K := by
    have hm := St.index_mul_card
    calc 360 = 6 * 60 := rfl
      _ ≤ St.index * Nat.card St := Nat.mul_le_mul h6_le_idx h60_le_st
      _ = Nat.card K := hm
  have hcard_A6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    have h2 : 2 * Fintype.card (alternatingGroup (Fin 6)) = Fintype.card (Equiv.Perm (Fin 6)) :=
      two_mul_card_alternatingGroup
    rw [Fintype.card_perm, Fintype.card_fin] at h2
    have h720 : Nat.factorial 6 = 720 := by decide
    rw [Nat.card_eq_fintype_card]; omega
  have hK_le_360 : Nat.card K ≤ 360 :=
    Nat.le_of_dvd (by decide) (hcard_A6 ▸ K.card_subgroup_dvd_card)
  have hK_eq_360 : Nat.card K = 360 := le_antisymm hK_le_360 h360_le_K
  have hidx1 : K.index = 1 := by
    have hm := K.index_mul_card; rw [hK_eq_360, hcard_A6] at hm; omega
  exact Subgroup.index_eq_one.mp hidx1

/-- Rule out order `120 = 2 ^ 3 * 3 * 5`. -/
lemma not_simple_card_120 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 120) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have hP5_card : Nat.card P5 = 5 :=
    sylow_card_of_eq_pow_mul 5 1 24 (by decide) (by decide) (by decide) hcard P5
  have h5_idx : P5.toSubgroup.index = 24 := by
    have h := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at h
    rw [hP5_card, hcard] at h; omega
  have h5_dvd : Nat.card (Sylow 5 S) ∣ 24 := h5_idx ▸ Sylow.card_dvd_index P5
  have h5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have hn5 : Nat.card (Sylow 5 S) = 6 := by
    have hle : Nat.card (Sylow 5 S) ≤ 24 := Nat.le_of_dvd (by decide) h5_dvd
    set c5 := Nat.card (Sylow 5 S)
    interval_cases c5 <;> omega
  let N5 := Subgroup.normalizer (P5 : Set S)
  have hN5_idx : N5.index = 6 := (Sylow.card_eq_index_normalizer P5).symm.trans hn5
  have hN5_ne_top : N5 ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN5_idx; omega
  obtain ⟨φ_alt, hφ_inj⟩ := exists_inj_hom_alternating_of_index hnc N5 hN5_ne_top hN5_idx
  let G6 := alternatingGroup (Fin 6)
  let Im : Subgroup G6 := φ_alt.range
  have hIm_card : Nat.card Im = 120 :=
    (Nat.card_congr (Equiv.ofInjective φ_alt hφ_inj)).symm.trans hcard
  have hG6_card : Nat.card G6 = 360 := by
    have h2 : 2 * Fintype.card (alternatingGroup (Fin 6)) = Fintype.card (Equiv.Perm (Fin 6)) :=
      two_mul_card_alternatingGroup
    rw [Fintype.card_perm, Fintype.card_fin] at h2
    have h720 : Nat.factorial 6 = 720 := by decide
    dsimp [G6]; rw [Nat.card_eq_fintype_card]; omega
  have hIm_idx : Im.index = 3 := by
    have hm := Im.index_mul_card; rw [hIm_card, hG6_card] at hm; omega
  let ψ : G6 →* Equiv.Perm (G6 ⧸ Im) := MulAction.toPermHom G6 (G6 ⧸ Im)
  let _ : Fintype (G6 ⧸ Im) := Fintype.ofFinite _
  have hperm_card : Nat.card (Equiv.Perm (G6 ⧸ Im)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, hIm_idx]; decide
  have hker_le_Im : ψ.ker ≤ Im := by
    intro g hg
    let q1 : G6 ⧸ Im := QuotientGroup.mk 1
    have hact : ψ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg]; rfl
    have hsmul : ψ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : G6) : G6 ⧸ Im) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ Im := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv; exact inv_inv g ▸ Im.inv_mem hginv
  have hpow5_in_ker : ∀ g : G6, g ^ 5 = 1 → g ∈ ψ.ker := by
    intro g hg5
    rw [MonoidHom.mem_ker, ← orderOf_eq_one_iff]
    have hd5 : orderOf (ψ g) ∣ 5 :=
      (orderOf_map_dvd ψ g).trans (orderOf_dvd_of_pow_eq_one hg5)
    have hd6 : orderOf (ψ g) ∣ 6 := by
      have h0 := orderOf_dvd_natCard (ψ g)
      rwa [hperm_card] at h0
    exact Nat.dvd_one.mp (Nat.dvd_gcd hd5 hd6)
  obtain ⟨u, v, hu5, hv5, hgen_top⟩ := alternatingGroup_fin6_gen_by_five_cycles
  have htop_le_Im : (⊤ : Subgroup G6) ≤ Im := by
    rw [← hgen_top, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hker_le_Im (hpow5_in_ker x hu5)
    · exact hker_le_Im (hpow5_in_ker x hv5)
  have hIm_top : Im = ⊤ := top_unique htop_le_Im
  rw [hIm_top, Subgroup.card_top, hG6_card] at hIm_card
  omega

/-- **No finite nonabelian simple group has order strictly between `60` and `168` divisible by `4`**. -/
theorem not_simple_between_60_and_168 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hdvd4 : 4 ∣ Nat.card S)
    (hgt60 : 60 < Nat.card S) (hlt168 : Nat.card S < 168) : False := by
  obtain ⟨j, hj⟩ := hdvd4
  have hj16 : 16 ≤ j := by omega
  have hj41 : j < 42 := by omega
  interval_cases j
  · exact not_card_prime_pow hnc 2 6 (by decide) (by omega) -- 64
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 17 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 68
  · exact not_simple_card_72 hnc (by omega) -- 72
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 19 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 76
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 2 4 5 (by decide) (by decide) (by decide) (by decide) (by omega) -- 80
  · exact not_card_eq_pow_mul_unique_sylow hnc 7 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- 84
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 11 1 8 (by decide) (by decide) (by decide) (by decide) (by omega) -- 88
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 23 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 92
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 2 5 3 (by decide) (by decide) (by decide) (by decide) (by omega) -- 96
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 5 2 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 100
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 13 1 8 (by decide) (by decide) (by decide) (by decide) (by omega) -- 104
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 3 3 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 108
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 2 4 7 (by decide) (by decide) (by decide) (by decide) (by omega) -- 112
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 29 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 116
  · exact not_simple_card_120 hnc (by omega) -- 120
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 31 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 124
  · exact not_card_prime_pow hnc 2 7 (by decide) (by omega) -- 128
  · exact not_simple_card_132 hnc (by omega) -- 132
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 17 1 8 (by decide) (by decide) (by decide) (by decide) (by omega) -- 136
  · exact not_card_eq_pow_mul_unique_sylow hnc 7 1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- 140
  · exact not_simple_card_144 hnc (by omega) -- 144
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 37 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 148
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 19 1 8 (by decide) (by decide) (by decide) (by decide) (by omega) -- 152
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 13 1 12 (by decide) (by decide) (by decide) (by decide) (by omega) -- 156
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 2 5 5 (by decide) (by decide) (by decide) (by decide) (by omega) -- 160
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 41 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 164

end OMA.EvenSimple64To164

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1.H2 :=
  fun S _ _ _ hnc hdvd4 hgt60 hlt168 => OMA.EvenSimple64To164.not_simple_between_60_and_168 S hnc hdvd4 hgt60 hlt168
