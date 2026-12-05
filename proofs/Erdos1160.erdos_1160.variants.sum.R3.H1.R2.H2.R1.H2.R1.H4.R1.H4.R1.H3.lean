import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

namespace OMA.Order360Cole

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma conj_pow_eq {G : Type*} [Group G] (a b : G) (n : ℕ) :
    (a * b * a⁻¹) ^ n = a * b ^ n * a⁻¹ := by
  induction n with
  | zero => group
  | succ k ih => rw [pow_succ, ih, pow_succ]; group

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
  have hp_gt1 : 1 < p := hp.one_lt
  have hP_gt1 : 1 < Nat.card P := by
    rw [hcardP]
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ < p ^ (Nat.card S).factorization p := Nat.pow_lt_pow_right hp_gt1 hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot
    change Nat.card P.toSubgroup > 1 at hP_gt1
    rw [hbot, Subgroup.card_bot] at hP_gt1
    omega
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_pow : Nat.card S = p ^ (Nat.card S).factorization p := by
    change Nat.card P.toSubgroup = _ at hcardP
    rw [htop, Subgroup.card_top] at hcardP
    exact hcardP
  have hP_S : IsPGroup p S := IsPGroup.of_card hS_pow
  have hbot_lt : ⊥ < Subgroup.center S := hP_S.bot_lt_center
  have hc_top : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  exact Subgroup.mem_center_iff.mp (hc_top ▸ Subgroup.mem_top b) a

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

lemma not_normalizer_le_centralizer {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (_hp : p.Prime) [Fact p.Prime]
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
  have hP_S : IsPGroup p S := IsPGroup.of_card hS_pow
  have hbot_lt : ⊥ < Subgroup.center S := hP_S.bot_lt_center
  have hc_top : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  exact Subgroup.mem_center_iff.mp (hc_top ▸ Subgroup.mem_top b) a

/-! Section 1: Concrete `PSL₂(9) ≅ A₆` permutation model inside `Equiv.Perm (Fin 10)` -/

def mkPerm10 (f g : Fin 10 → Fin 10)
    (hfg : ∀ i : Fin 10, f (g i) = i) (hgf : ∀ i : Fin 10, g (f i) = i) :
    Equiv.Perm (Fin 10) :=
  ⟨f, g, hgf, hfg⟩

def x1_f : Fin 10 → Fin 10 := ![3, 4, 5, 6, 7, 8, 0, 1, 2, 9]
def x1_g : Fin 10 → Fin 10 := ![6, 7, 8, 0, 1, 2, 3, 4, 5, 9]

def x1_p : Equiv.Perm (Fin 10) :=
  mkPerm10 x1_f x1_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def x2_f : Fin 10 → Fin 10 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9]
def x2_g : Fin 10 → Fin 10 := ![2, 0, 1, 5, 3, 4, 8, 6, 7, 9]

def x2_p : Equiv.Perm (Fin 10) :=
  mkPerm10 x2_f x2_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def z_f : Fin 10 → Fin 10 := ![0, 6, 3, 1, 7, 4, 2, 8, 5, 9]
def z_g : Fin 10 → Fin 10 := ![0, 3, 6, 2, 5, 8, 1, 4, 7, 9]

def z_p : Equiv.Perm (Fin 10) :=
  mkPerm10 z_f z_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def p0_f : Fin 10 → Fin 10 := ![9, 1, 2, 6, 5, 4, 3, 8, 7, 0]
def p0_g : Fin 10 → Fin 10 := ![9, 1, 2, 6, 5, 4, 3, 8, 7, 0]

def p0_p : Equiv.Perm (Fin 10) :=
  mkPerm10 p0_f p0_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def bad1_f : Fin 10 → Fin 10 := ![9, 1, 2, 6, 7, 8, 3, 4, 5, 0]
def bad1_g : Fin 10 → Fin 10 := ![9, 1, 2, 6, 7, 8, 3, 4, 5, 0]

def bad1_p : Equiv.Perm (Fin 10) :=
  mkPerm10 bad1_f bad1_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def bad2_f : Fin 10 → Fin 10 := ![9, 4, 8, 5, 3, 2, 7, 1, 6, 0]
def bad2_g : Fin 10 → Fin 10 := ![9, 7, 5, 4, 1, 3, 8, 6, 2, 0]

def bad2_p : Equiv.Perm (Fin 10) :=
  mkPerm10 bad2_f bad2_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def bad3_f : Fin 10 → Fin 10 := ![9, 4, 8, 5, 6, 1, 7, 2, 3, 0]
def bad3_g : Fin 10 → Fin 10 := ![9, 5, 7, 8, 1, 3, 4, 6, 2, 0]

def bad3_p : Equiv.Perm (Fin 10) :=
  mkPerm10 bad3_f bad3_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def PSL2_9_Model : Subgroup (Equiv.Perm (Fin 10)) :=
  Subgroup.closure ({x1_p, x2_p, z_p, p0_p} : Set (Equiv.Perm (Fin 10)))

lemma psl2_9_model_two_gen :
    ∃ u v : PSL2_9_Model, Subgroup.closure ({u, v} : Set PSL2_9_Model) = ⊤ := by
  let u0 : Equiv.Perm (Fin 10) := x1_p * p0_p
  let v0 : Equiv.Perm (Fin 10) := z_p
  have hu0_mem : u0 ∈ PSL2_9_Model :=
    PSL2_9_Model.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hv0_mem : v0 ∈ PSL2_9_Model := Subgroup.subset_closure (by simp [v0])
  have hx1_eq : v0 * v0 * u0 * v0 * v0 * u0 * u0 = x1_p := by
    apply Equiv.ext; intro i; fin_cases i <;> rfl
  have hx2_eq : v0 * x1_p * (v0 * v0 * v0) = x2_p := by
    apply Equiv.ext; intro i; fin_cases i <;> rfl
  have hp0_eq : (x1_p * x1_p) * u0 = p0_p := by
    apply Equiv.ext; intro i; fin_cases i <;> rfl
  have hcl_eq : Subgroup.closure ({u0, v0} : Set (Equiv.Perm (Fin 10))) = PSL2_9_Model := by
    let K := Subgroup.closure ({u0, v0} : Set (Equiv.Perm (Fin 10)))
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hu0_mem
      · exact hv0_mem
    · unfold PSL2_9_Model
      rw [Subgroup.closure_le]
      have huK : u0 ∈ K := Subgroup.subset_closure (by simp)
      have hvK : v0 ∈ K := Subgroup.subset_closure (by simp)
      have hx1K : x1_p ∈ K := by
        rw [← hx1_eq]
        exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hvK hvK) huK) hvK) hvK) huK) huK
      have hx2K : x2_p ∈ K := by
        rw [← hx2_eq]
        exact K.mul_mem (K.mul_mem hvK hx1K) (K.mul_mem (K.mul_mem hvK hvK) hvK)
      have hp0K : p0_p ∈ K := by
        rw [← hp0_eq]
        exact K.mul_mem (K.mul_mem hx1K hx1K) huK
      rintro g (rfl | rfl | rfl | rfl)
      · exact hx1K
      · exact hx2K
      · exact hvK
      · exact hp0K
  refine ⟨⟨u0, hu0_mem⟩, ⟨v0, hv0_mem⟩, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx_cl : x.1 ∈ Subgroup.closure ({u0, v0} : Set (Equiv.Perm (Fin 10))) := by
    rw [hcl_eq]; exact x.2
  have hmap : Subgroup.map PSL2_9_Model.subtype (Subgroup.closure ({⟨u0, hu0_mem⟩, ⟨v0, hv0_mem⟩} : Set PSL2_9_Model)) =
      Subgroup.closure ({u0, v0} : Set (Equiv.Perm (Fin 10))) := by
    rw [MonoidHom.map_closure]
    congr 1; ext g; simp [eq_comm]
  rw [← hmap] at hx_cl
  obtain ⟨y, hy, hyx⟩ := hx_cl
  have hy_eq : y = x := Subtype.ext hyx
  exact hy_eq ▸ hy

/-! Classification of normalized `s ∈ P2 \ H2` on `Fin 10` -/

def cand1 (a b : Fin 10) : Fin 10 → Fin 10
  | 0 => 9
  | 1 => a
  | 6 => z_p a
  | 2 => z_p (z_p a)
  | 3 => z_p (z_p (z_p a))
  | 4 => b
  | 7 => z_p b
  | 8 => z_p (z_p b)
  | 5 => z_p (z_p (z_p b))
  | 9 => 0

def cand3 (a b : Fin 10) : Fin 10 → Fin 10
  | 0 => 9
  | 1 => a
  | 6 => (z_p ^ 3) a
  | 2 => (z_p ^ 3) ((z_p ^ 3) a)
  | 3 => (z_p ^ 3) ((z_p ^ 3) ((z_p ^ 3) a))
  | 4 => b
  | 7 => (z_p ^ 3) b
  | 8 => (z_p ^ 3) ((z_p ^ 3) b)
  | 5 => (z_p ^ 3) ((z_p ^ 3) ((z_p ^ 3) b))
  | 9 => 0

def validCand (f : Fin 10 → Fin 10) : Prop :=
  (∀ i j : Fin 10, f i = f j → i = j) ∧
  ((∀ i : Fin 10, f (f i) = i) ∨
   (∀ i : Fin 10, f (f i) = z_p i) ∨
   (∀ i : Fin 10, f (f i) = (z_p ^ 2) i) ∨
   (∀ i : Fin 10, f (f i) = (z_p ^ 3) i))

instance (f : Fin 10 → Fin 10) : Decidable (validCand f) := by
  unfold validCand; infer_instance

lemma cand1_a1_cases : ∀ b : Fin 10, validCand (cand1 1 b) → b = 4 ∨ b = 8 := by decide
lemma cand1_a4_cases : ∀ b : Fin 10, validCand (cand1 4 b) → b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 := by decide
lemma cand3_a1_cases : ∀ b : Fin 10, validCand (cand3 1 b) → b = 4 ∨ b = 5 ∨ b = 7 ∨ b = 8 := by decide
lemma cand3_a4_cases : ∀ b : Fin 10, validCand (cand3 4 b) → b = 1 ∨ b = 2 := by decide

-- Concrete odd permutations for the 8 sign = -1 cases so `decide` kills their sign in 1 line:
def odd1_14 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand1 1 4) (cand1 1 4) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd1_18 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand1 1 8) (cand1 1 8) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd1_41 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand1 4 1) (cand1 4 1) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd1_42 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand1 4 2) (cand1 8 1) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd3_14 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand3 1 4) (cand3 1 4) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd3_18 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand3 1 8) (cand3 1 8) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd3_41 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand3 4 1) (cand3 4 1) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd3_42 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand3 4 2) (cand3 8 1) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

lemma classify_normalized_s (p : Equiv.Perm (Fin 10))
    (hp9 : p 9 = 0) (hp0 : p 0 = 9) (hp1 : p 1 = 1 ∨ p 1 = 4)
    (hsq : p * p = 1 ∨ p * p = z_p ∨ p * p = z_p ^ 2 ∨ p * p = z_p ^ 3)
    (hconj : p * z_p * p⁻¹ = z_p ∨ p * z_p * p⁻¹ = z_p ^ 3)
    (hsign : Equiv.Perm.sign p = 1) :
    p = p0_p ∨ p = bad1_p ∨ p = bad2_p ∨ p = bad3_p := by
  have hsq_pt : (∀ i : Fin 10, p (p i) = i) ∨
      (∀ i : Fin 10, p (p i) = z_p i) ∨
      (∀ i : Fin 10, p (p i) = (z_p ^ 2) i) ∨
      (∀ i : Fin 10, p (p i) = (z_p ^ 3) i) := by
    rcases hsq with h | h | h | h
    · left; intro i; exact congrArg (fun g : Equiv.Perm (Fin 10) => g i) h
    · right; left; intro i; exact congrArg (fun g : Equiv.Perm (Fin 10) => g i) h
    · right; right; left; intro i; exact congrArg (fun g : Equiv.Perm (Fin 10) => g i) h
    · right; right; right; intro i; exact congrArg (fun g : Equiv.Perm (Fin 10) => g i) h
  rcases hconj with hc1 | hc3
  · have hcomm : ∀ i : Fin 10, p (z_p i) = z_p (p i) := fun i => by
      have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (p i)) hc1
      simpa using h
    have hp_eq_cand : ∀ i : Fin 10, p i = cand1 (p 1) (p 4) i := fun i => by
      have h6 : p 6 = z_p (p 1) := hcomm 1
      have h2 : p 2 = z_p (z_p (p 1)) := (hcomm 6).trans (congrArg z_p h6)
      have h3 : p 3 = z_p (z_p (z_p (p 1))) := (hcomm 2).trans (congrArg z_p h2)
      have h7 : p 7 = z_p (p 4) := hcomm 4
      have h8 : p 8 = z_p (z_p (p 4)) := (hcomm 7).trans (congrArg z_p h7)
      have h5 : p 5 = z_p (z_p (z_p (p 4))) := (hcomm 8).trans (congrArg z_p h8)
      fin_cases i
      · exact hp0
      · rfl
      · exact h2
      · exact h3
      · rfl
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact hp9
    have hfun : (p : Fin 10 → Fin 10) = cand1 (p 1) (p 4) := funext hp_eq_cand
    have hvc : validCand (cand1 (p 1) (p 4)) := by
      rw [← hfun]
      exact ⟨fun _ _ h => p.injective h, hsq_pt⟩
    rcases hp1 with ha1 | ha4
    · rw [ha1] at hvc hfun
      rcases cand1_a1_cases (p 4) hvc with hb4 | hb8
      · rw [hb4] at hfun
        have hp_odd : p = odd1_14 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb8] at hfun
        have hp_odd : p = odd1_18 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
    · rw [ha4] at hvc hfun
      rcases cand1_a4_cases (p 4) hvc with hb1 | hb2 | hb3 | hb6
      · rw [hb1] at hfun
        have hp_odd : p = odd1_41 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb2] at hfun
        have hp_odd : p = odd1_42 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb3] at hfun
        right; right; left
        apply Equiv.ext; intro i
        have hi := congrFun hfun i
        fin_cases i <;> exact hi
      · rw [hb6] at hfun
        right; right; right
        apply Equiv.ext; intro i
        have hi := congrFun hfun i
        fin_cases i <;> exact hi
  · have hcomm : ∀ i : Fin 10, p (z_p i) = (z_p ^ 3) (p i) := fun i => by
      have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (p i)) hc3
      simpa using h
    have hp_eq_cand : ∀ i : Fin 10, p i = cand3 (p 1) (p 4) i := fun i => by
      have h6 : p 6 = (z_p ^ 3) (p 1) := hcomm 1
      have h2 : p 2 = (z_p ^ 3) ((z_p ^ 3) (p 1)) := (hcomm 6).trans (congrArg (⇑(z_p ^ 3)) h6)
      have h3 : p 3 = (z_p ^ 3) ((z_p ^ 3) ((z_p ^ 3) (p 1))) := (hcomm 2).trans (congrArg (⇑(z_p ^ 3)) h2)
      have h7 : p 7 = (z_p ^ 3) (p 4) := hcomm 4
      have h8 : p 8 = (z_p ^ 3) ((z_p ^ 3) (p 4)) := (hcomm 7).trans (congrArg (⇑(z_p ^ 3)) h7)
      have h5 : p 5 = (z_p ^ 3) ((z_p ^ 3) ((z_p ^ 3) (p 4))) := (hcomm 8).trans (congrArg (⇑(z_p ^ 3)) h8)
      fin_cases i
      · exact hp0
      · rfl
      · exact h2
      · exact h3
      · rfl
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact hp9
    have hfun : (p : Fin 10 → Fin 10) = cand3 (p 1) (p 4) := funext hp_eq_cand
    have hvc : validCand (cand3 (p 1) (p 4)) := by
      rw [← hfun]
      exact ⟨fun _ _ h => p.injective h, hsq_pt⟩
    rcases hp1 with ha1 | ha4
    · rw [ha1] at hvc hfun
      rcases cand3_a1_cases (p 4) hvc with hb4 | hb5 | hb7 | hb8
      · rw [hb4] at hfun
        have hp_odd : p = odd3_14 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb5] at hfun
        left
        apply Equiv.ext; intro i
        have hi := congrFun hfun i
        fin_cases i <;> exact hi
      · rw [hb7] at hfun
        right; left
        apply Equiv.ext; intro i
        have hi := congrFun hfun i
        fin_cases i <;> exact hi
      · rw [hb8] at hfun
        have hp_odd : p = odd3_18 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
    · rw [ha4] at hvc hfun
      rcases cand3_a4_cases (p 4) hvc with hb1 | hb2
      · rw [hb1] at hfun
        have hp_odd : p = odd3_41 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb2] at hfun
        have hp_odd : p = odd3_42 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)

lemma z_orbit_norm : ∀ j : Fin 10, j ≠ 0 → j ≠ 9 →
    ∃ k : Fin 4, (z_p ^ k.val) j = 1 ∨ (z_p ^ k.val) j = 4 := by decide

lemma not_in_H2_of_at_one (w : Equiv.Perm (Fin 10))
    (h1 : w 1 ≠ 1 ∧ w 1 ≠ 6 ∧ w 1 ≠ 2 ∧ w 1 ≠ 3) :
    ¬ (w = 1 ∨ w = z_p ∨ w = z_p ^ 2 ∨ w = z_p ^ 3) := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h1.1 rfl
  · exact h1.2.1 rfl
  · exact h1.2.2.1 rfl
  · exact h1.2.2.2 rfl

-- Witness words killing `bad1_p`, `bad2_p`, `bad3_p`:
lemma bad1_word_props :
    let w := x1_p * bad1_p * x1_p * bad1_p * x1_p * bad1_p
    w 9 = 9 ∧ w 0 = 0 ∧ ¬ (w = 1 ∨ w = z_p ∨ w = z_p ^ 2 ∨ w = z_p ^ 3) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro (h | h | h | h)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 4) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)

lemma bad2_word_props :
    let w := x1_p * x1_p * bad2_p * x1_p * x2_p * bad2_p * x2_p * x2_p * bad2_p
    w 9 = 9 ∧ w 0 = 0 ∧ ¬ (w = 1 ∨ w = z_p ∨ w = z_p ^ 2 ∨ w = z_p ^ 3) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro (h | h | h | h)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 2) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)

lemma bad3_word_props :
    let w := x1_p * bad3_p * x1_p * x2_p * bad3_p * x2_p * x2_p * bad3_p
    w 9 = 9 ∧ w 0 = 0 ∧ ¬ (w = 1 ∨ w = z_p ∨ w = z_p ^ 2 ∨ w = z_p ^ 3) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro (h | h | h | h)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 2) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 2) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)

/-! Section 2: Group-Theoretic Proof of Cole's Theorem (`|S| = 360 → S ≃* PSL2_9_Model`) -/

/-- Any group of order `12` with `4` Sylow `3`-subgroups has a unique (hence normal) Sylow `2`-subgroup. -/
lemma unique_sylow2_of_card_12_sylow3_eq_4 {Q : Type*} [Group Q] [Finite Q]
    (hQ12 : Nat.card Q = 12) :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    Nat.card (Sylow 3 Q) = 4 → Subsingleton (Sylow 2 Q) := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro hn3_eq4
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Finite (Sylow 3 Q) := finite_sylow Q 3
  let _ : Fintype (Sylow 3 Q) := Fintype.ofFinite (Sylow 3 Q)
  have hP3_card : ∀ P : Sylow 3 Q, Nat.card P = 3 :=
    sylow_card_of_eq_pow_mul 3 1 4 (by decide) (by decide) (by decide) (by rw [pow_one]; exact hQ12)
  have hV2_card : ∀ V : Sylow 2 Q, Nat.card V = 4 :=
    sylow_card_of_eq_pow_mul 2 2 3 (by decide) (by decide) (by decide) hQ12
  refine ⟨fun V₀ V₁ => ?_⟩
  by_contra hneV
  have hnot_le : ¬ V₁.toSubgroup ≤ V₀.toSubgroup := fun hle =>
    hneV (Sylow.ext (subgroup_eq_of_le_of_card_eq hle ((hV2_card V₁).trans (hV2_card V₀).symm))).symm
  obtain ⟨y, hy1, hy0⟩ : ∃ y : Q, y ∈ V₁.toSubgroup ∧ y ∉ V₀.toSubgroup := by
    by_contra! hall; exact hnot_le hall
  let NonV0 := {q : Q // q ∉ V₀.toSubgroup}
  have hcard_NonV0 : Fintype.card NonV0 = 8 := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun q : Q => q ∈ V₀.toSubgroup))
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hQ12] at hsum
    have hV0_nat : Nat.card {q : Q // q ∈ V₀.toSubgroup} = 4 := hV2_card V₀
    rw [hV0_nat, Nat.card_eq_fintype_card] at hsum
    change 4 + Fintype.card NonV0 = 12 at hsum
    omega
  let Src := Σ P : Sylow 3 Q, {x : P.toSubgroup // x.1 ≠ 1}
  have hcard_Src : Fintype.card Src = 8 := by
    rw [Fintype.card_sigma]
    have hfib : ∀ P : Sylow 3 Q, Fintype.card {x : P.toSubgroup // x.1 ≠ 1} = 2 := fun P => by
      have hsum := Fintype.card_congr (Equiv.sumCompl (fun x : P.toSubgroup => x.1 = 1))
      rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = 3 from hP3_card P] at hsum
      have hone : Nat.card {x : P.toSubgroup // x.1 = 1} = 1 :=
        @Nat.card_unique _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨_, _⟩, hx⟩ ⟨⟨_, _⟩, hy⟩ => Subtype.ext (Subtype.ext (hx.trans hy.symm))⟩
      rw [hone, Nat.card_eq_fintype_card] at hsum
      change 1 + Fintype.card {x : P.toSubgroup // x.1 ≠ 1} = 3 at hsum
      omega
    have hcard4 : Fintype.card (Sylow 3 Q) = 4 := by
      rw [← Nat.card_eq_fintype_card, hn3_eq4]
    have hsum_eq : (∑ P : Sylow 3 Q, Fintype.card {x : P.toSubgroup // x.1 ≠ 1}) = ∑ _P : Sylow 3 Q, 2 :=
      Finset.sum_congr rfl fun P _ => hfib P
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, hcard4]
    rfl
  have hord3_of_src : ∀ s : Src, orderOf s.2.1.1 = 3 := fun ⟨P, ⟨x, hx_ne1⟩⟩ => by
    have hdvd : orderOf x.1 ∣ 3 := by
      have hd := orderOf_dvd_natCard x
      have ho : orderOf x = orderOf x.1 :=
        (orderOf_injective P.toSubgroup.subtype Subtype.val_injective x).symm
      have hp3 : Nat.card P.toSubgroup = 3 := hP3_card P
      rwa [ho, hp3] at hd
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hx_ne1
    · exact h3
  let f : Src → NonV0 := fun s =>
    ⟨s.2.1.1, fun hmem => by
      have hdvd4 : orderOf s.2.1.1 ∣ 4 := by
        have hd := orderOf_dvd_natCard (⟨s.2.1.1, hmem⟩ : V₀.toSubgroup)
        have ho : orderOf (⟨s.2.1.1, hmem⟩ : V₀.toSubgroup) = orderOf s.2.1.1 :=
          (orderOf_injective V₀.toSubgroup.subtype Subtype.val_injective ⟨s.2.1.1, hmem⟩).symm
        have hv0 : Nat.card V₀.toSubgroup = 4 := hV2_card V₀
        rwa [ho, hv0] at hd
      rw [hord3_of_src s] at hdvd4
      exact absurd hdvd4 (by decide)⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ hfeq
    have hval : x₁.1 = x₂.1 := congrArg Subtype.val hfeq
    have hP_eq : P₁ = P₂ := by
      have hx_inf : x₁.1 ∈ (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) :=
        ⟨x₁.2, hval ▸ x₂.2⟩
      have h3_dvd : 3 ∣ Nat.card (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) := by
        let z : (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) := ⟨x₁.1, hx_inf⟩
        have hd := orderOf_dvd_natCard z
        have ho : orderOf z = orderOf x₁.1 :=
          (orderOf_injective (P₁.toSubgroup ⊓ P₂.toSubgroup).subtype Subtype.val_injective z).symm
        rw [ho, hord3_of_src ⟨P₁, ⟨x₁, hx₁⟩⟩] at hd
        exact hd
      have hcard3 : Nat.card (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) = 3 := by
        have hdvd3 : Nat.card (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) ∣ 3 := by
          have hd := card_dvd_of_le (inf_le_left : P₁.toSubgroup ⊓ P₂.toSubgroup ≤ P₁.toSubgroup)
          have hp1 : Nat.card P₁.toSubgroup = 3 := hP3_card P₁
          rwa [hp1] at hd
        exact Nat.dvd_antisymm hdvd3 h3_dvd
      have heq1 : (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) = P₁.toSubgroup :=
        subgroup_eq_of_le_of_card_eq inf_le_left (hcard3.trans (hP3_card P₁).symm)
      have heq2 : (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) = P₂.toSubgroup :=
        subgroup_eq_of_le_of_card_eq inf_le_right (hcard3.trans (hP3_card P₂).symm)
      exact Sylow.ext (heq1.symm.trans heq2)
    subst hP_eq
    congr 1
    exact Subtype.ext (Subtype.ext hval)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, hcard_Src.trans hcard_NonV0.symm⟩
  obtain ⟨s, hs⟩ := hf_bij.2 ⟨y, hy0⟩
  have hys : s.2.1.1 = y := congrArg Subtype.val hs
  have hord_y3 : orderOf y = 3 := hys ▸ hord3_of_src s
  have hdvd4 : orderOf y ∣ 4 := by
    have hd := orderOf_dvd_natCard (⟨y, hy1⟩ : V₁.toSubgroup)
    have ho : orderOf (⟨y, hy1⟩ : V₁.toSubgroup) = orderOf y :=
      (orderOf_injective V₁.toSubgroup.subtype Subtype.val_injective ⟨y, hy1⟩).symm
    have hv1 : Nat.card V₁.toSubgroup = 4 := hV2_card V₁
    rwa [ho, hv1] at hd
  rw [hord_y3] at hdvd4
  exact absurd hdvd4 (by decide)

lemma fin10_cases (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  revert i; decide

lemma sylow3_disjoint_of_card_360 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 360)
    (hproper_le_60 : ∀ H : Subgroup S, H ≠ ⊤ → Nat.card H ≤ 60)
    [Fact (Nat.Prime 2)] [Fact (Nat.Prime 3)]
    (hP3_card : ∀ P : Sylow 3 S, Nat.card P = 9)
    (hP3_comm : ∀ (P : Sylow 3 S) (a b : P.toSubgroup), a * b = b * a)
    (Q₁ Q₂ : Sylow 3 S) (hQne : Q₁ ≠ Q₂) :
    (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup S) = ⊥ := by
  classical
  by_contra hD_ne_bot
  let D : Subgroup S := Q₁.toSubgroup ⊓ Q₂.toSubgroup
  have hD_dvd9 : Nat.card D ∣ 9 := (hP3_card Q₁) ▸ card_dvd_of_le inf_le_left
  have hD_gt1 : 1 < Nat.card D := by
    by_contra hle1
    have hc1 : Nat.card D = 1 := le_antisymm (by omega) Nat.card_pos
    exact hD_ne_bot (Subgroup.card_eq_one.mp hc1)
  have hD_ne9 : Nat.card D ≠ 9 := by
    intro hc9
    have he1 := subgroup_eq_of_le_of_card_eq inf_le_left (hc9.trans (hP3_card Q₁).symm)
    have he2 := subgroup_eq_of_le_of_card_eq inf_le_right (hc9.trans (hP3_card Q₂).symm)
    exact hQne (Sylow.ext (he1.symm.trans he2))
  have hD_card3 : Nat.card D = 3 := by
    have hle9 := Nat.le_of_dvd (by decide) hD_dvd9
    set cd := Nat.card D
    change cd ∣ 9 at hD_dvd9; change 1 < cd at hD_gt1; change cd ≠ 9 at hD_ne9; change cd ≤ 9 at hle9
    interval_cases cd <;> omega
  let C : Subgroup S := Subgroup.centralizer (D : Set S)
  have hQ1_le_C : Q₁.toSubgroup ≤ C := by
    intro g hg
    exact Subgroup.mem_centralizer_iff.mpr fun d hd =>
      congrArg Subtype.val (hP3_comm Q₁ ⟨d, hd.1⟩ ⟨g, hg⟩)
  have hQ2_le_C : Q₂.toSubgroup ≤ C := by
    intro g hg
    exact Subgroup.mem_centralizer_iff.mpr fun d hd =>
      congrArg Subtype.val (hP3_comm Q₂ ⟨d, hd.2⟩ ⟨g, hg⟩)
  have hC_ne_top : C ≠ ⊤ := by
    intro hC_top
    have hD_center : D ≤ Subgroup.center S := fun d hd =>
      Subgroup.mem_center_iff.mpr fun g =>
        (Subgroup.mem_centralizer_iff.mp (by rw [show Subgroup.centralizer (D : Set S) = C from rfl, hC_top]; trivial) d hd).symm
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hc_bot | hc_top
    · exact hD_ne_bot (le_bot_iff.mp (hc_bot ▸ hD_center))
    · apply hnc
      exact ⟨⟨fun a b => Subgroup.mem_center_iff.mp (hc_top ▸ Subgroup.mem_top b) a⟩⟩
  have hC_le60 : Nat.card C ≤ 60 := hproper_le_60 C hC_ne_top
  have h9_dvd_C : 9 ∣ Nat.card C := (hP3_card Q₁) ▸ card_dvd_of_le hQ1_le_C
  have hC_dvd_360 : Nat.card C ∣ 360 := hcard ▸ C.card_subgroup_dvd_card
  let _ : Finite (Sylow 3 C) := finite_sylow C 3
  have hn3_C_ge2 : 2 ≤ Nat.card (Sylow 3 C) := by
    by_contra hlt2
    have hsub : Subsingleton (Sylow 3 C) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨R₁, hR1⟩ := (isPGroup_subgroupOf_of_le Q₁.isPGroup' le_rfl hQ1_le_C).exists_le_sylow
    obtain ⟨R₂, hR2⟩ := (isPGroup_subgroupOf_of_le Q₂.isPGroup' le_rfl hQ2_le_C).exists_le_sylow
    have hR_eq : R₁ = R₂ := Subsingleton.elim R₁ R₂
    have hR1_dvd9 : Nat.card R₁.toSubgroup ∣ 9 := by
      obtain ⟨P_ext, hle_ext⟩ := (R₁.isPGroup'.map C.subtype).exists_le_sylow
      have hcard_map : Nat.card (R₁.toSubgroup.map C.subtype) = Nat.card R₁.toSubgroup :=
        Subgroup.card_map_of_injective C.subtype_injective
      rw [← hcard_map]
      exact (hP3_card P_ext) ▸ card_dvd_of_le hle_ext
    have hQ1C_card9 : Nat.card (Q₁.toSubgroup.subgroupOf C) = 9 :=
      (card_subgroupOf_eq hQ1_le_C).trans (hP3_card Q₁)
    have hQ2C_card9 : Nat.card (Q₂.toSubgroup.subgroupOf C) = 9 :=
      (card_subgroupOf_eq hQ2_le_C).trans (hP3_card Q₂)
    have hR1_card9 : Nat.card R₁.toSubgroup = 9 :=
      Nat.dvd_antisymm hR1_dvd9 (hQ1C_card9 ▸ card_dvd_of_le hR1)
    have heq1 : Q₁.toSubgroup.subgroupOf C = R₁.toSubgroup :=
      subgroup_eq_of_le_of_card_eq hR1 (hQ1C_card9.trans hR1_card9.symm)
    have heq2 : Q₂.toSubgroup.subgroupOf C = R₁.toSubgroup :=
      subgroup_eq_of_le_of_card_eq (hR_eq ▸ hR2) (hQ2C_card9.trans hR1_card9.symm)
    have hQ1_eq_Q2 : Q₁.toSubgroup = Q₂.toSubgroup := by
      apply le_antisymm
      · intro x hx
        have hxC : (⟨x, hQ1_le_C hx⟩ : C) ∈ Q₁.toSubgroup.subgroupOf C := hx
        rw [heq1, ← heq2] at hxC; exact hxC
      · intro x hx
        have hxC : (⟨x, hQ2_le_C hx⟩ : C) ∈ Q₂.toSubgroup.subgroupOf C := hx
        rw [heq2, ← heq1] at hxC; exact hxC
    exact hQne (Sylow.ext hQ1_eq_Q2)
  -- `9 ∣ |C|`, `|C| ≤ 60`, `|C| ∣ 360`, and `n_3(C) ≥ 2` forces `|C| = 36` and `n_3(C) = 4`
  have hC_cases : Nat.card C = 9 ∨ Nat.card C = 18 ∨ Nat.card C = 36 ∨ Nat.card C = 45 := by
    set cc := Nat.card C
    change cc ≤ 60 at hC_le60; change 9 ∣ cc at h9_dvd_C; change cc ∣ 360 at hC_dvd_360
    interval_cases cc <;> omega
  have hC_card36 : Nat.card C = 36 := by
    let R₀ : Sylow 3 C := Classical.arbitrary (Sylow 3 C)
    have hmod_C : Nat.card (Sylow 3 C) % 3 = 1 := card_sylow_modEq_one 3 C
    rcases hC_cases with hc9 | hc18 | hc36 | hc45
    · have hR0_9 := sylow_card_of_eq_pow_mul 3 2 1 (by decide) (by decide) (by decide) hc9 R₀
      have hidx1 : R₀.toSubgroup.index = 1 := by
        have hm := R₀.toSubgroup.index_mul_card
        change R₀.toSubgroup.index * Nat.card R₀ = Nat.card C at hm
        rw [hR0_9, hc9] at hm; omega
      have hdvd1 : Nat.card (Sylow 3 C) ∣ 1 := hidx1 ▸ Sylow.card_dvd_index R₀
      have := Nat.le_of_dvd (by decide) hdvd1; omega
    · have hR0_9 := sylow_card_of_eq_pow_mul 3 2 2 (by decide) (by decide) (by decide) hc18 R₀
      have hidx2 : R₀.toSubgroup.index = 2 := by
        have hm := R₀.toSubgroup.index_mul_card
        change R₀.toSubgroup.index * Nat.card R₀ = Nat.card C at hm
        rw [hR0_9, hc18] at hm; omega
      have hdvd2 : Nat.card (Sylow 3 C) ∣ 2 := hidx2 ▸ Sylow.card_dvd_index R₀
      have hle2 := Nat.le_of_dvd (by decide) hdvd2
      set n3c := Nat.card (Sylow 3 C)
      interval_cases n3c <;> omega
    · exact hc36
    · have hR0_9 := sylow_card_of_eq_pow_mul 3 2 5 (by decide) (by decide) (by decide) hc45 R₀
      have hidx5 : R₀.toSubgroup.index = 5 := by
        have hm := R₀.toSubgroup.index_mul_card
        change R₀.toSubgroup.index * Nat.card R₀ = Nat.card C at hm
        rw [hR0_9, hc45] at hm; omega
      have hdvd5 : Nat.card (Sylow 3 C) ∣ 5 := hidx5 ▸ Sylow.card_dvd_index R₀
      have hle5 := Nat.le_of_dvd (by decide) hdvd5
      set n3c := Nat.card (Sylow 3 C)
      interval_cases n3c <;> omega
  have hn3_C_eq4 : Nat.card (Sylow 3 C) = 4 := by
    let R₀ : Sylow 3 C := Classical.arbitrary (Sylow 3 C)
    have hR0_9 := sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hC_card36 R₀
    have hidx4 : R₀.toSubgroup.index = 4 := by
      have hm := R₀.toSubgroup.index_mul_card
      change R₀.toSubgroup.index * Nat.card R₀ = Nat.card C at hm
      rw [hR0_9, hC_card36] at hm; omega
    have hdvd4 : Nat.card (Sylow 3 C) ∣ 4 := hidx4 ▸ Sylow.card_dvd_index R₀
    have hmod_C : Nat.card (Sylow 3 C) % 3 = 1 := card_sylow_modEq_one 3 C
    have hle4 := Nat.le_of_dvd (by decide) hdvd4
    set n3c := Nat.card (Sylow 3 C)
    interval_cases n3c <;> omega
  -- `D_C := D.subgroupOf C` is central (hence normal) in `C` of card `3`, quotient `Q := C ⧸ D_C` has card `12`
  have hD_le_C : D ≤ C := le_trans inf_le_left hQ1_le_C
  let D_C : Subgroup C := D.subgroupOf C
  have hDC_card3 : Nat.card D_C = 3 := (card_subgroupOf_eq hD_le_C).trans hD_card3
  have hDC_central : ∀ z : C, z ∈ D_C → ∀ g : C, g * z = z * g := fun z hz g => by
    ext
    exact (Subgroup.mem_centralizer_iff.mp g.2 z.1 hz).symm
  have hDC_norm : D_C.Normal :=
    ⟨fun z hz g => by
      have hc := hDC_central z hz g
      have heq : g * z * g⁻¹ = z := by rw [hc]; group
      rwa [heq]⟩
  let Q := C ⧸ D_C
  have hQ_card12 : Nat.card Q = 12 := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup D_C
    change Nat.card C = Nat.card Q * Nat.card D_C at hm
    rw [hC_card36, hDC_card3] at hm; omega
  let mkQ : C →* Q := QuotientGroup.mk' D_C
  have hmkQ_surj : Function.Surjective mkQ := QuotientGroup.mk'_surjective D_C
  -- Helper: for any subgroup `U ≤ Q`, `Nat.card (U.comap mkQ) = Nat.card U * 3`
  have hcard_comap_mkQ : ∀ U : Subgroup Q, Nat.card (U.comap mkQ) = Nat.card U * 3 := fun U => by
    let M : Subgroup C := U.comap mkQ
    have hDC_le_M : D_C ≤ M := fun z hz => by
      change mkQ z ∈ U
      have hz0 : mkQ z = 1 := MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' D_C).symm ▸ hz)
      rw [hz0]; exact U.one_mem
    -- Use `Subgroup.card_eq_card_quotient_mul_card_subgroup (D_C.subgroupOf M)`
    let D_M : Subgroup M := D_C.subgroupOf M
    haveI : D_M.Normal := Subgroup.normal_subgroupOf
    have hDM_card3 : Nat.card D_M = 3 := (card_subgroupOf_eq hDC_le_M).trans hDC_card3
    let ψ : M →* U :=
      { toFun := fun m => ⟨mkQ m.1, m.2⟩
        map_one' := Subtype.ext (map_one mkQ)
        map_mul' := fun a b => Subtype.ext (map_mul mkQ a.1 b.1) }
    have hψ_surj : Function.Surjective ψ := fun u => by
      obtain ⟨c, hc⟩ := hmkQ_surj u.1
      exact ⟨⟨c, by change mkQ c ∈ U; rw [hc]; exact u.2⟩, Subtype.ext hc⟩
    have hψ_ker : ψ.ker = D_M := by
      ext m
      change (ψ m = 1) ↔ m.1 ∈ D_C
      rw [Subtype.ext_iff]
      change mkQ m.1 = 1 ↔ m.1 ∈ D_C
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    have hquot_eq_U : Nat.card (M ⧸ D_M) = Nat.card U := by
      rw [← hψ_ker]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup D_M
    rw [hquot_eq_U, hDM_card3] at hm
    exact hm
  -- Show `Nat.card (Sylow 3 Q) = 4`
  let _ : Finite (Sylow 3 Q) := finite_sylow Q 3
  have hn3_Q_eq4 : Nat.card (Sylow 3 Q) = 4 := by
    let U₀ : Sylow 3 Q := Classical.arbitrary (Sylow 3 Q)
    have hU0_card3 := sylow_card_of_eq_pow_mul 3 1 4 (by decide) (by decide) (by decide)
      (by rw [pow_one]; exact hQ_card12) U₀
    have hU0_idx4 : U₀.toSubgroup.index = 4 := by
      have hm := U₀.toSubgroup.index_mul_card
      change U₀.toSubgroup.index * Nat.card U₀ = Nat.card Q at hm
      rw [hU0_card3, hQ_card12] at hm; omega
    have hdvd4 : Nat.card (Sylow 3 Q) ∣ 4 := hU0_idx4 ▸ Sylow.card_dvd_index U₀
    have hmod3 : Nat.card (Sylow 3 Q) % 3 = 1 := card_sylow_modEq_one 3 Q
    have hn3_Q_ge2 : 2 ≤ Nat.card (Sylow 3 Q) := by
      by_contra hlt2
      have hsubQ : Subsingleton (Sylow 3 Q) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hU0_norm : U₀.toSubgroup.Normal := U₀.normal_of_subsingleton
      let M : Subgroup C := U₀.toSubgroup.comap mkQ
      have hM_norm : M.Normal := hU0_norm.comap mkQ
      have hM_card9 : Nat.card M = 9 := by
        change Nat.card (U₀.toSubgroup.comap mkQ) = 9
        rw [hcard_comap_mkQ U₀.toSubgroup, show Nat.card U₀.toSubgroup = 3 from hU0_card3]
      have hM_pg : IsPGroup 3 M := IsPGroup.of_card (n := 2) hM_card9
      obtain ⟨R_M, hM_le_RM⟩ := hM_pg.exists_le_sylow
      have hRM_card9 := sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hC_card36 R_M
      have hM_eq_RM : M = R_M.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hM_le_RM (hM_card9.trans hRM_card9.symm)
      have hRM_norm : R_M.toSubgroup.Normal := hM_eq_RM ▸ hM_norm
      -- Normal Sylow subgroup means `Subsingleton (Sylow 3 C)`, contradicting `hn3_C_eq4`!
      have hsubC : Subsingleton (Sylow 3 C) :=
        ⟨fun A B => by
          have hA : A = R_M := by
            obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq C R_M A
            apply Sylow.ext; ext x
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hRM_norm.conj_mem y hy c
            · intro hx; exact ⟨c⁻¹ * x * c, hRM_norm.conj_mem' x hx c, by simp [MulAut.conj_apply]; group⟩
          have hB : B = R_M := by
            obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq C R_M B
            apply Sylow.ext; ext x
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hRM_norm.conj_mem y hy c
            · intro hx; exact ⟨c⁻¹ * x * c, hRM_norm.conj_mem' x hx c, by simp [MulAut.conj_apply]; group⟩
          exact hA.trans hB.symm⟩
      have hle1 : Nat.card (Sylow 3 C) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsubC
      omega
    have hle4 := Nat.le_of_dvd (by decide) hdvd4
    set n3q := Nat.card (Sylow 3 Q)
    interval_cases n3q <;> omega
  -- Apply `unique_sylow2_of_card_12_sylow3_eq_4` to `Q`
  haveI hsub2Q : Subsingleton (Sylow 2 Q) := unique_sylow2_of_card_12_sylow3_eq_4 hQ_card12 hn3_Q_eq4
  let V₀ : Sylow 2 Q := Classical.arbitrary (Sylow 2 Q)
  have hV0_norm : V₀.toSubgroup.Normal := V₀.normal_of_subsingleton
  have hV0_card4 : Nat.card V₀ = 4 :=
    sylow_card_of_eq_pow_mul 2 2 3 (by decide) (by decide) (by decide) hQ_card12 V₀
  let K : Subgroup C := V₀.toSubgroup.comap mkQ
  have hK_norm : K.Normal := hV0_norm.comap mkQ
  have hK_card12 : Nat.card K = 12 := by rw [hcard_comap_mkQ V₀.toSubgroup]; exact congrArg (· * 3) hV0_card4
  -- In `K` (`|K| = 12`), `D_K := D_C.subgroupOf K` (`|D_K| = 3`) is central, so `W_K : Sylow 2 K` (`|W_K| = 4`) is unique!
  have hDC_le_K : D_C ≤ K := fun z hz => by
    change mkQ z ∈ V₀.toSubgroup
    have hz0 : mkQ z = 1 := MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' D_C).symm ▸ hz)
    rw [hz0]; exact V₀.toSubgroup.one_mem
  let D_K : Subgroup K := D_C.subgroupOf K
  have hDK_card3 : Nat.card D_K = 3 := (card_subgroupOf_eq hDC_le_K).trans hDC_card3
  let _ : Finite (Sylow 2 K) := finite_sylow K 2
  let W_K : Sylow 2 K := Classical.arbitrary (Sylow 2 K)
  have hWK_card4 : Nat.card W_K = 4 :=
    sylow_card_of_eq_pow_mul 2 2 3 (by decide) (by decide) (by decide) hK_card12 W_K
  have hDK_le_normWK : D_K ≤ Subgroup.normalizer (W_K : Set K) := fun d hd =>
    Subgroup.mem_normalizer_iff.mpr fun w => by
      have hc : w.1 * d.1 = d.1 * w.1 := hDC_central d.1 hd w.1
      have heq : d * w * d⁻¹ = w := by
        apply Subtype.ext
        change d.1 * w.1 * d.1⁻¹ = w.1
        rw [← hc]; group
      rw [heq]
  have hnormWK_top : Subgroup.normalizer (W_K : Set K) = ⊤ := by
    have h4_dvd : 4 ∣ Nat.card (Subgroup.normalizer (W_K : Set K)) :=
      hWK_card4 ▸ card_dvd_of_le W_K.le_normalizer
    have h3_dvd : 3 ∣ Nat.card (Subgroup.normalizer (W_K : Set K)) :=
      hDK_card3 ▸ card_dvd_of_le hDK_le_normWK
    have h12_dvd : 12 ∣ Nat.card (Subgroup.normalizer (W_K : Set K)) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4_dvd h3_dvd
    have hdvd12 : Nat.card (Subgroup.normalizer (W_K : Set K)) ∣ 12 :=
      hK_card12 ▸ (Subgroup.normalizer (W_K : Set K)).card_subgroup_dvd_card
    exact subgroup_eq_of_le_of_card_eq le_top (by
      rw [Subgroup.card_top, hK_card12]
      exact Nat.dvd_antisymm hdvd12 h12_dvd)
  have hWK_unique : ∀ U : Subgroup K, IsPGroup 2 U → Nat.card U = 4 → U = W_K.toSubgroup := by
    intro U hU_pg hU_4
    obtain ⟨T, hU_le_T⟩ := hU_pg.exists_le_sylow
    have hT_4 : Nat.card T = 4 :=
      sylow_card_of_eq_pow_mul 2 2 3 (by decide) (by decide) (by decide) hK_card12 T
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq K W_K T
    have hk_norm : k ∈ Subgroup.normalizer (W_K : Set K) := hnormWK_top ▸ Subgroup.mem_top k
    have hk_eq : k • W_K = W_K := Sylow.smul_eq_iff_mem_normalizer.mpr hk_norm
    rw [hk_eq] at hU_le_T hT_4
    exact subgroup_eq_of_le_of_card_eq hU_le_T (hU_4.trans hWK_card4.symm)
  -- Map `W_K` into `S` as `W` (`|W| = 4`), show `C ≤ N_S(W)` (`36 ∣ |N_S(W)|`) and `P2 ≤ N_S(W)` (`8 ∣ |N_S(W)|`), `72 ≤ 60`!
  let homKS : K →* S := C.subtype.comp K.subtype
  have hhomKS_inj : Function.Injective homKS := C.subtype_injective.comp K.subtype_injective
  let W : Subgroup S := W_K.toSubgroup.map homKS
  have hW_card4 : Nat.card W = 4 :=
    (Subgroup.card_map_of_injective hhomKS_inj).trans hWK_card4
  have hW_pg : IsPGroup 2 W := W_K.isPGroup'.map homKS
  have hC_le_NW : C ≤ Subgroup.normalizer (W : Set S) := by
    intro c hc
    -- Conjugate `W_K.toSubgroup` inside `K` by `c₀ := ⟨c, hc⟩ : C` (since `K ◁ C`)
    let c₀ : C := ⟨c, hc⟩
    let conjK : K ≃* K :=
      { toFun := fun k => ⟨c₀ * k.1 * c₀⁻¹, hK_norm.conj_mem k.1 k.2 c₀⟩
        invFun := fun k => ⟨c₀⁻¹ * k.1 * c₀, hK_norm.conj_mem' k.1 k.2 c₀⟩
        left_inv := fun k => by apply Subtype.ext; apply Subtype.ext; change c⁻¹ * (c * k.1.1 * c⁻¹) * c = k.1.1; group
        right_inv := fun k => by apply Subtype.ext; apply Subtype.ext; change c * (c⁻¹ * k.1.1 * c) * c⁻¹ = k.1.1; group
        map_mul' := fun a b => by apply Subtype.ext; apply Subtype.ext; change c * (a.1.1 * b.1.1) * c⁻¹ = (c * a.1.1 * c⁻¹) * (c * b.1.1 * c⁻¹); group }
    let U : Subgroup K := W_K.toSubgroup.map conjK.toMonoidHom
    have hU_pg : IsPGroup 2 U := W_K.isPGroup'.map conjK.toMonoidHom
    have hU_4 : Nat.card U = 4 :=
      (Subgroup.card_map_of_injective conjK.injective).trans hWK_card4
    have hU_eq : U = W_K.toSubgroup := hWK_unique U hU_pg hU_4
    refine Subgroup.mem_normalizer_iff.mpr fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hs
      have hcw : conjK w ∈ U := ⟨w, hw, rfl⟩
      rw [hU_eq] at hcw
      exact ⟨conjK w, hcw, rfl⟩
    · obtain ⟨w, hw, hw_eq⟩ := hs
      have hcw : conjK.symm w ∈ W_K.toSubgroup := by
        have hwU : w ∈ U := hU_eq.symm ▸ hw
        obtain ⟨w', hw', hw'_eq⟩ := hwU
        have : conjK.symm w = w' := by rw [← hw'_eq]; exact conjK.symm_apply_apply w'
        rwa [this]
      refine ⟨conjK.symm w, hcw, ?_⟩
      change c⁻¹ * (homKS w) * c = s
      rw [hw_eq]; group
  obtain ⟨P2_W, hW_le_P2W⟩ := hW_pg.exists_le_sylow
  have hP2W_card8 : Nat.card P2_W = 8 :=
    sylow_card_of_eq_pow_mul 2 3 45 (by decide) (by decide) (by decide) hcard P2_W
  let W_P2 : Subgroup P2_W.toSubgroup := W.subgroupOf P2_W.toSubgroup
  have hWP2_idx2 : W_P2.index = 2 := by
    have hm := W_P2.index_mul_card
    rw [card_subgroupOf_eq hW_le_P2W, hW_card4, show Nat.card P2_W.toSubgroup = 8 from hP2W_card8] at hm
    omega
  have hWP2_norm : W_P2.Normal := Subgroup.normal_of_index_eq_two hWP2_idx2
  have hP2W_le_NW : P2_W.toSubgroup ≤ Subgroup.normalizer (W : Set S) := by
    intro p hp
    refine Subgroup.mem_normalizer_iff.mpr fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · have hc := hWP2_norm.conj_mem ⟨s, hW_le_P2W hs⟩ hs ⟨p, hp⟩
      exact hc
    · have hp_mem : p * s * p⁻¹ ∈ P2_W.toSubgroup := hW_le_P2W hs
      have hc := hWP2_norm.conj_mem ⟨p * s * p⁻¹, hp_mem⟩ hs ⟨p, hp⟩⁻¹
      change p⁻¹ * (p * s * p⁻¹) * (p⁻¹)⁻¹ ∈ W at hc
      have heq : p⁻¹ * (p * s * p⁻¹) * (p⁻¹)⁻¹ = s := by group
      rwa [heq] at hc
  have h36_NW : 36 ∣ Nat.card (Subgroup.normalizer (W : Set S)) :=
    hC_card36 ▸ card_dvd_of_le hC_le_NW
  have h8_NW : 8 ∣ Nat.card (Subgroup.normalizer (W : Set S)) :=
    hP2W_card8 ▸ card_dvd_of_le hP2W_le_NW
  have h9_NW : 9 ∣ Nat.card (Subgroup.normalizer (W : Set S)) := dvd_trans (by decide : 9 ∣ 36) h36_NW
  have h72_NW : 72 ∣ Nat.card (Subgroup.normalizer (W : Set S)) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h8_NW h9_NW
  have hNW_ne_top : Subgroup.normalizer (W : Set S) ≠ ⊤ := by
    intro htop
    have hW_norm : W.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal W hW_norm with hbot | hWtop
    · rw [hbot, Subgroup.card_bot] at hW_card4; omega
    · rw [hWtop, Subgroup.card_top, hcard] at hW_card4; omega
  have hNW_le60 := hproper_le_60 _ hNW_ne_top
  have h72_le := Nat.le_of_dvd Nat.card_pos h72_NW
  omega

theorem order_360_embed_model (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 360) :
    Nonempty (S ≃* PSL2_9_Model) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype S := Fintype.ofFinite S
  -- Step 1: Every proper subgroup `H < S` has `H.index ≥ 6` and `Nat.card H ≤ 60`
  have hproper_le_60 : ∀ H : Subgroup S, H ≠ ⊤ → Nat.card H ≤ 60 := by
    intro H hH
    have hdvd := two_mul_card_dvd_index_factorial hnc H hH
    rw [hcard] at hdvd
    have hidx_ge6 : 6 ≤ H.index := by
      by_contra hlt6
      have hle5 : H.index ≤ 5 := by omega
      set m := H.index
      change m ≤ 5 at hle5
      change 2 * 360 ∣ m.factorial at hdvd
      interval_cases m <;> revert hdvd <;> decide
    have hm := H.index_mul_card
    rw [hcard] at hm
    nlinarith
  -- Step 2: Sylow 3-subgroups have card 9 (hence commutative), `n_3 = 10`, `|N3| = 36`
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 9 :=
    sylow_card_of_eq_pow_mul 3 2 40 (by decide) (by decide) (by decide) hcard
  have hP3_comm : ∀ (P : Sylow 3 S) (a b : P.toSubgroup), a * b = b * a := fun P =>
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP3_card P)).is_comm.comm
  let P3 : Sylow 3 S := Classical.arbitrary (Sylow 3 S)
  let N3 : Subgroup S := Subgroup.normalizer (P3 : Set S)
  have hn3_eq10 : Nat.card (Sylow 3 S) = 10 := by
    have hn3_ge2 := two_le_card_sylow hnc (by decide : Nat.Prime 3) (by rw [hcard]; decide)
    have hidx40 : P3.toSubgroup.index = 40 := by
      have hm := P3.toSubgroup.index_mul_card
      change P3.toSubgroup.index * Nat.card P3 = Nat.card S at hm
      rw [hP3_card P3, hcard] at hm; omega
    have hdvd40 : Nat.card (Sylow 3 S) ∣ 40 := hidx40 ▸ Sylow.card_dvd_index P3
    have hmod3 : Nat.card (Sylow 3 S) % 3 = 1 := card_sylow_modEq_one 3 S
    have hle40 := Nat.le_of_dvd (by decide) hdvd40
    have hcases : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 10 ∨ Nat.card (Sylow 3 S) = 40 := by
      set c := Nat.card (Sylow 3 S)
      change 2 ≤ c at hn3_ge2; change c ∣ 40 at hdvd40; change c % 3 = 1 at hmod3; change c ≤ 40 at hle40
      interval_cases c <;> omega
    rcases hcases with hc4 | hc10 | hc40
    · exfalso
      have hN3_idx4 : N3.index = 4 := (Sylow.card_eq_index_normalizer P3).symm.trans hc4
      have hne_top : N3 ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN3_idx4; omega
      have hle60 := hproper_le_60 N3 hne_top
      have hm := N3.index_mul_card; rw [hN3_idx4, hcard] at hm; omega
    · exact hc10
    · exfalso
      have hN3_idx40 : N3.index = 40 := (Sylow.card_eq_index_normalizer P3).symm.trans hc40
      have hN3_card9 : Nat.card N3 = 9 := by
        have hm := N3.index_mul_card; rw [hN3_idx40, hcard] at hm; omega
      have hN3_eq_P3 : N3 = P3.toSubgroup :=
        (subgroup_eq_of_le_of_card_eq P3.le_normalizer ((hP3_card P3).trans hN3_card9.symm)).symm
      have hNP_le : N3 ≤ Subgroup.centralizer (P3 : Set S) := by
        rw [hN3_eq_P3]
        intro g hg
        exact Subgroup.mem_centralizer_iff.mpr fun x hx =>
          congrArg Subtype.val (hP3_comm P3 ⟨x, hx⟩ ⟨g, hg⟩)
      exact not_normalizer_le_centralizer hnc (by decide) P3 (by rw [hP3_card P3]; decide) hNP_le
  have hN3_idx10 : N3.index = 10 := (Sylow.card_eq_index_normalizer P3).symm.trans hn3_eq10
  have hN3_card36 : Nat.card N3 = 36 := by
    have hm := N3.index_mul_card; rw [hN3_idx10, hcard] at hm; omega
  have hN3_ne_top : N3 ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN3_idx10; omega
  -- Step 3: Distinct Sylow 3-subgroups intersect trivially (`Q₁ ⊓ Q₂ = ⊥`)
  have hsylow3_disjoint : ∀ Q₁ Q₂ : Sylow 3 S, Q₁ ≠ Q₂ →
      (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup S) = ⊥ :=
    sylow3_disjoint_of_card_360 S hnc hcard hproper_le_60 hP3_card hP3_comm
  -- Step 4: Action on `X := S ⧸ N3` (`10` points), `P3` acts freely on `X \ {q1}`, `H2 ≤ N3` fixes `q₀ ≠ q1`
  let X := S ⧸ N3
  let _ : Fintype X := Fintype.ofFinite X
  have hcard_X : Fintype.card X = 10 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hN3_idx10]
  let q1 : X := QuotientGroup.mk 1
  have hsmul_q1_eq_iff : ∀ g : S, g • q1 = q1 ↔ g ∈ N3 := fun g => by
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : S) ↔ g ∈ N3
    rw [mul_one, QuotientGroup.eq]
    constructor
    · intro h; rw [mul_one] at h; exact inv_inv g ▸ N3.inv_mem h
    · intro h; rw [mul_one]; exact N3.inv_mem h
  have hP3_free : ∀ u : S, u ∈ P3.toSubgroup → ∀ q : X, q ≠ q1 → u • q = q → u = 1 := by
    intro u hu q hq_ne huq
    by_contra hu_ne1
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg_not_N3 : g ∉ N3 := fun hg => hq_ne (by
      rw [← hsmul_q1_eq_iff g] at hg
      change QuotientGroup.mk (g * 1) = q1 at hg
      rwa [mul_one] at hg)
    change QuotientGroup.mk (u * g) = QuotientGroup.mk g at huq
    have hconj_inv : (u * g)⁻¹ * g ∈ N3 := QuotientGroup.eq.mp huq
    have hconj_N3 : g⁻¹ * u * g ∈ N3 := by
      have h := N3.inv_mem hconj_inv
      have heq : ((u * g)⁻¹ * g)⁻¹ = g⁻¹ * u * g := by group
      rwa [heq] at h
    -- `g⁻¹ * u * g` has 9-power order in `N3` (`|N3| = 36`), and `N3 ⧸ P3_N3` has card `4`, so `g⁻¹ * u * g ∈ P3`!
    let P3_N3 : Subgroup N3 := P3.toSubgroup.subgroupOf N3
    haveI : P3_N3.Normal := Subgroup.normal_in_normalizer
    have hP3N3_card9 : Nat.card P3_N3 = 9 := (card_subgroupOf_eq P3.le_normalizer).trans (hP3_card P3)
    have hquot4 : Nat.card (N3 ⧸ P3_N3) = 4 := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup P3_N3
      rw [hN3_card36, hP3N3_card9] at hm; omega
    let wN : N3 := ⟨g⁻¹ * u * g, hconj_N3⟩
    have hu9 : u ^ 9 = 1 := by
      have h1 : (⟨u, hu⟩ : P3.toSubgroup) ^ 9 = 1 := by
        have hp := pow_card_eq_one' (x := (⟨u, hu⟩ : P3.toSubgroup))
        rwa [show Nat.card P3.toSubgroup = 9 from hP3_card P3] at hp
      exact congrArg Subtype.val h1
    have hwN9 : wN ^ 9 = 1 := by
      apply Subtype.ext
      change (g⁻¹ * u * g) ^ 9 = 1
      have hc := conj_pow_eq g⁻¹ u 9
      simp only [inv_inv] at hc
      rw [hc, hu9, mul_one, inv_mul_cancel]
    let bar_w : N3 ⧸ P3_N3 := QuotientGroup.mk' P3_N3 wN
    have hbar9 : bar_w ^ 9 = 1 := by rw [← map_pow, hwN9, map_one]
    have hbar4 : bar_w ^ 4 = 1 := by
      have hp := pow_card_eq_one' (x := bar_w)
      rwa [hquot4] at hp
    have hbar1 : bar_w = 1 := by
      calc bar_w = bar_w ^ 9 * ((bar_w ^ 4) ^ 2)⁻¹ := by group
        _ = 1 := by rw [hbar9, hbar4]; group
    have hwN_mem : wN ∈ P3_N3 := (QuotientGroup.ker_mk' P3_N3) ▸ (MonoidHom.mem_ker.mpr hbar1)
    have hconj_P3 : g⁻¹ * u * g ∈ P3.toSubgroup := hwN_mem
    have hu_gP3 : u ∈ (g • P3).toSubgroup :=
      ⟨g⁻¹ * u * g, hconj_P3, by simp [MulAut.conj_apply]; group⟩
    have hu_inf : u ∈ (P3.toSubgroup ⊓ (g • P3).toSubgroup : Subgroup S) := ⟨hu, hu_gP3⟩
    have hP3_eq : P3 = g • P3 := by
      by_contra hne
      rw [hsylow3_disjoint P3 (g • P3) hne, Subgroup.mem_bot] at hu_inf
      exact hu_ne1 hu_inf
    exact hg_not_N3 (Sylow.smul_eq_iff_mem_normalizer.mp hP3_eq.symm)
  let _ : Finite (Sylow 2 N3) := finite_sylow N3 2
  let H2_N3 : Sylow 2 N3 := Classical.arbitrary (Sylow 2 N3)
  have hH2N3_card4 : Nat.card H2_N3 = 4 :=
    sylow_card_of_eq_pow_mul 2 2 9 (by decide) (by decide) (by decide) hN3_card36 H2_N3
  let H2 : Subgroup S := H2_N3.toSubgroup.map N3.subtype
  have hH2_le_N3 : H2 ≤ N3 := by rintro _ ⟨h, _, rfl⟩; exact h.2
  have hH2_card4 : Nat.card H2 = 4 :=
    (Subgroup.card_map_of_injective N3.subtype_injective).trans hH2N3_card4
  have hH2_pg : IsPGroup 2 H2 := H2_N3.isPGroup'.map N3.subtype
  let X_compl := {q : X // q ≠ q1}
  have hcard_Xcompl : Fintype.card X_compl = 9 := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun q : X => q = q1))
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_X] at hsum
    haveI : Unique {q : X // q = q1} := ⟨⟨⟨q1, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
    have hone : Nat.card {q : X // q = q1} = 1 := Nat.card_unique
    rw [hone, Nat.card_eq_fintype_card] at hsum
    change 1 + Fintype.card X_compl = 10 at hsum
    omega
  -- `H2` acts on `X_compl`, and `9 ≡ |Fix(H2, X_compl)| [MOD 2]`, so `∃ q₀ ≠ q1` fixed by `H2`!
  let actH2 : MulAction H2 X_compl :=
    { smul := fun h q => ⟨h.1 • q.1, fun heq => q.2 (by
        have h1 : h.1⁻¹ • (h.1 • q.1) = h.1⁻¹ • q1 := congrArg (h.1⁻¹ • ·) heq
        rw [inv_smul_smul, (hsmul_q1_eq_iff h.1⁻¹).mpr (N3.inv_mem (hH2_le_N3 h.2))] at h1
        exact h1)⟩
      one_smul := fun q => Subtype.ext (one_smul S q.1)
      mul_smul := fun a b q => Subtype.ext (mul_smul a.1 b.1 q.1) }
  letI : MulAction H2 X_compl := actH2
  have hfix_mod : Nat.card X_compl ≡ Nat.card (MulAction.fixedPoints H2 X_compl) [MOD 2] :=
    hH2_pg.card_modEq_card_fixedPoints X_compl
  rw [Nat.card_eq_fintype_card, hcard_Xcompl] at hfix_mod
  have hfix_pos : 0 < Nat.card (MulAction.fixedPoints H2 X_compl) := by
    have hm : 9 % 2 = Nat.card (MulAction.fixedPoints H2 X_compl) % 2 := hfix_mod
    omega
  haveI : Nonempty (MulAction.fixedPoints H2 X_compl) := (Nat.card_pos_iff.mp hfix_pos).1
  obtain ⟨⟨⟨q₀, hq₀_ne⟩, hq₀_H2⟩⟩ := ‹Nonempty (MulAction.fixedPoints H2 X_compl)›
  have hH2_fix_q0 : ∀ h : S, h ∈ H2 → h • q₀ = q₀ := fun h hh =>
    congrArg Subtype.val (hq₀_H2 ⟨h, hh⟩)
  let orbMap : P3.toSubgroup → X_compl := fun u =>
    ⟨u.1 • q₀, fun heq => hq₀_ne (by
      have h1 : u.1⁻¹ • (u.1 • q₀) = u.1⁻¹ • q1 := congrArg (u.1⁻¹ • ·) heq
      rw [inv_smul_smul, (hsmul_q1_eq_iff u.1⁻¹).mpr (N3.inv_mem (P3.le_normalizer u.2))] at h1
      exact h1)⟩
  have horb_inj : Function.Injective orbMap := by
    intro u₁ u₂ heq
    have hsm : u₁.1 • q₀ = u₂.1 • q₀ := congrArg Subtype.val heq
    have hfix : (u₂.1⁻¹ * u₁.1) • q₀ = q₀ := by
      rw [mul_smul, hsm, inv_smul_smul]
    have hmem : u₂.1⁻¹ * u₁.1 ∈ P3.toSubgroup := P3.toSubgroup.mul_mem (P3.toSubgroup.inv_mem u₂.2) u₁.2
    have hone := hP3_free (u₂.1⁻¹ * u₁.1) hmem q₀ hq₀_ne hfix
    exact Subtype.ext (eq_of_inv_mul_eq_one hone).symm
  let _ : Fintype P3.toSubgroup := Fintype.ofFinite P3.toSubgroup
  have horb_bij : Function.Bijective orbMap := (Fintype.bijective_iff_injective_and_card orbMap).mpr
    ⟨horb_inj, by rw [← Nat.card_eq_fintype_card, show Nat.card P3.toSubgroup = 9 from hP3_card P3, hcard_Xcompl]⟩
  -- Step 5: Every involution `t' ∈ H2` inverts `P3`; `H2 = Subgroup.zpowers z` (`orderOf z = 4`)
  let φ₀ : S →* Equiv.Perm X := MulAction.toPermHom S X
  have hφ₀_inj : Function.Injective φ₀ := toPermHom_quotient_injective N3 hN3_ne_top
  have hsign_φ₀ : ∀ g : S, Equiv.Perm.sign (φ₀ g) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ₀
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    intro g
    have hg : g ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp hg
  have hinv_P3_of_invol : ∀ t' : S, t' ∈ H2 → orderOf t' = 2 →
      ∀ u : S, u ∈ P3.toSubgroup → t' * u * t'⁻¹ = u⁻¹ := by
    intro t' ht'_H2 hord_t'
    have ht'_ne1 : t' ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hord_t'; omega
    have ht'_sq : t' ^ 2 = 1 := hord_t' ▸ pow_orderOf_eq_one t'
    have ht'_mul : t' * t' = 1 := by rwa [← sq]
    have ht'_inv : t'⁻¹ = t' := inv_eq_of_mul_eq_one_right ht'_mul
    have ht'_N3 : t' ∈ N3 := hH2_le_N3 ht'_H2
    -- Subgroup `C_t ≤ P3.toSubgroup` of elements centralized by `t'`
    let C_t : Subgroup P3.toSubgroup :=
      { carrier := {u : P3.toSubgroup | t' * u.1 * t'⁻¹ = u.1}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change t' * (a.1 * b.1) * t'⁻¹ = a.1 * b.1
          calc t' * (a.1 * b.1) * t'⁻¹ = (t' * a.1 * t'⁻¹) * (t' * b.1 * t'⁻¹) := by group
            _ = a.1 * b.1 := by rw [ha, hb]
        inv_mem' := fun {a} ha => by
          change t' * a.1⁻¹ * t'⁻¹ = a.1⁻¹
          calc t' * a.1⁻¹ * t'⁻¹ = (t' * a.1 * t'⁻¹)⁻¹ := by group
            _ = a.1⁻¹ := by rw [ha] }
    -- Fixed points of `φ₀ t'` on `X` are `{q1} ⊔ orbMap '' C_t`, so `|Fix(φ₀ t')| = 1 + |C_t|`
    have hfix_compl_iff : ∀ u : P3.toSubgroup, φ₀ t' (orbMap u).1 = (orbMap u).1 ↔ u ∈ C_t := fun u => by
      change t' • (u.1 • q₀) = u.1 • q₀ ↔ t' * u.1 * t'⁻¹ = u.1
      have htu_P3 : t' * u.1 * t'⁻¹ ∈ P3.toSubgroup :=
        (Subgroup.mem_normalizer_iff.mp ht'_N3 u.1).mp u.2
      have hcalc : t' • (u.1 • q₀) = (t' * u.1 * t'⁻¹) • q₀ := by
        calc t' • (u.1 • q₀) = (t' * u.1 * t'⁻¹) • (t' • q₀) := by
              rw [mul_smul (t' * u.1) t'⁻¹, mul_smul t' u.1, inv_smul_smul]
          _ = (t' * u.1 * t'⁻¹) • q₀ := by rw [hH2_fix_q0 t' ht'_H2]
      rw [hcalc]
      constructor
      · intro h
        have heq := horb_inj (Subtype.ext h : orbMap ⟨t' * u.1 * t'⁻¹, htu_P3⟩ = orbMap u)
        exact congrArg Subtype.val heq
      · intro h; rw [h]
    let FixX := Function.fixedPoints (φ₀ t')
    have hq1_fix : q1 ∈ FixX := (hsmul_q1_eq_iff t').mpr ht'_N3
    let eFix : Unit ⊕ C_t ≃ FixX :=
      { toFun := Sum.elim (fun _ => ⟨q1, hq1_fix⟩)
          (fun u => ⟨(orbMap u.1).1, (hfix_compl_iff u.1).mpr u.2⟩)
        invFun := fun q =>
          if hq : q.1 = q1 then Sum.inl ()
          else
            let u := (Equiv.ofBijective orbMap horb_bij).symm ⟨q.1, hq⟩
            Sum.inr ⟨u, (hfix_compl_iff u).mp (by
              have hu_eq : (orbMap u).1 = q.1 :=
                congrArg Subtype.val ((Equiv.ofBijective orbMap horb_bij).apply_symm_apply ⟨q.1, hq⟩)
              rw [hu_eq]; exact q.2)⟩
        left_inv := by
          rintro (_ | ⟨u, hu⟩)
          · simp
          · have hne : (orbMap u).1 ≠ q1 := (orbMap u).2
            simp [hne]
        right_inv := fun ⟨q, hq⟩ => by
          by_cases h1 : q = q1
          · subst h1; simp
          · simp only [h1, ↓reduceDIte, Sum.elim_inr]
            apply Subtype.ext
            change Subtype.val ((Equiv.ofBijective orbMap horb_bij) ((Equiv.ofBijective orbMap horb_bij).symm ⟨q, h1⟩)) = q
            rw [Equiv.apply_symm_apply] }
    have hcard_Fix : Fintype.card FixX = 1 + Nat.card C_t := by
      rw [← Fintype.card_congr eFix, Fintype.card_sum, Fintype.card_unit, ← Nat.card_eq_fintype_card]
    have hCt_dvd9 : Nat.card C_t ∣ 9 := by
      have hd := C_t.card_subgroup_dvd_card
      rwa [show Nat.card P3.toSubgroup = 9 from hP3_card P3] at hd
    have hCt_eq1 : Nat.card C_t = 1 := by
      have hle9 := Nat.le_of_dvd (by decide) hCt_dvd9
      have hCt_cases : Nat.card C_t = 1 ∨ Nat.card C_t = 3 ∨ Nat.card C_t = 9 := by
        set cc := Nat.card C_t
        change cc ∣ 9 at hCt_dvd9; change cc ≤ 9 at hle9
        interval_cases cc <;> omega
      rcases hCt_cases with hc1 | hc3 | hc9
      · exact hc1
      · exfalso
        have hφ_sq : (φ₀ t') ^ 2 = 1 := by rw [← map_pow, ht'_sq, map_one]
        have hs := Equiv.Perm.sign_of_pow_two_eq_one hφ_sq
        rw [hcard_X, hsign_φ₀ t', hcard_Fix, hc3] at hs
        exact absurd hs (by decide)
      · exfalso
        have hFix10 : Fintype.card FixX = 10 := by rw [hcard_Fix, hc9]
        have hbij_Fix : Function.Bijective (Subtype.val : FixX → X) :=
          (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hFix10.trans hcard_X.symm⟩
        have hφ_one : φ₀ t' = 1 := Equiv.ext fun q => by
          obtain ⟨z, rfl⟩ := hbij_Fix.2 q; exact z.2
        exact ht'_ne1 (hφ₀_inj (hφ_one.trans (map_one φ₀).symm))
    have hCt_bot : C_t = ⊥ := Subgroup.card_eq_one.mp hCt_eq1
    -- For any `u ∈ P3`, `w := (t' * u * t'⁻¹) * u` lies in `C_t = ⊥`, so `t' * u * t'⁻¹ = u⁻¹`!
    intro u hu
    have htu_P3 : t' * u * t'⁻¹ ∈ P3.toSubgroup :=
      (Subgroup.mem_normalizer_iff.mp ht'_N3 u).mp hu
    let w : P3.toSubgroup := ⟨(t' * u * t'⁻¹) * u, P3.toSubgroup.mul_mem htu_P3 hu⟩
    have hw_Ct : w ∈ C_t := by
      change t' * ((t' * u * t'⁻¹) * u) * t'⁻¹ = (t' * u * t'⁻¹) * u
      have hcomm_u : u * (t' * u * t'⁻¹) = (t' * u * t'⁻¹) * u :=
        congrArg Subtype.val (hP3_comm P3 ⟨u, hu⟩ ⟨t' * u * t'⁻¹, htu_P3⟩)
      calc t' * ((t' * u * t'⁻¹) * u) * t'⁻¹
          = (t' * t') * u * (t' * t')⁻¹ * (t' * u * t'⁻¹) := by group
        _ = u * (t' * u * t'⁻¹) := by rw [ht'_mul]; group
        _ = (t' * u * t'⁻¹) * u := hcomm_u
    rw [hCt_bot, Subgroup.mem_bot] at hw_Ct
    have hmul1 : (t' * u * t'⁻¹) * u = 1 := congrArg Subtype.val hw_Ct
    exact eq_inv_of_mul_eq_one_left hmul1
  -- Show `H2` has an element `z` of order `4`
  obtain ⟨z, hz_H2, hord_z⟩ : ∃ z : S, z ∈ H2 ∧ orderOf z = 4 := by
    by_contra! hall_ne4
    have hall_invol : ∀ h : S, h ∈ H2 → h ≠ 1 → orderOf h = 2 := by
      intro h hh hh_ne1
      have hdvd4 : orderOf h ∣ 4 := by
        have hd := orderOf_dvd_natCard (⟨h, hh⟩ : H2)
        have ho : orderOf (⟨h, hh⟩ : H2) = orderOf h :=
          (orderOf_injective H2.subtype Subtype.val_injective ⟨h, hh⟩).symm
        rw [ho, hH2_card4] at hd; exact hd
      have hle4 := Nat.le_of_dvd (by decide) hdvd4
      have hne1 : orderOf h ≠ 1 := fun h1 => hh_ne1 (orderOf_eq_one_iff.mp h1)
      have hne4 : orderOf h ≠ 4 := hall_ne4 h hh
      set oh := orderOf h
      change oh ∣ 4 at hdvd4; change oh ≤ 4 at hle4; change oh ≠ 1 at hne1; change oh ≠ 4 at hne4
      interval_cases oh <;> omega
    -- `|H2| = 4` => pick two distinct nontrivial elements `t₁ ≠ t₂` in `H2`
    let _ : Fintype H2 := Fintype.ofFinite H2
    have hcard_non1 : Fintype.card {h : H2 // h.1 ≠ 1} = 3 := by
      have hsum := Fintype.card_congr (Equiv.sumCompl (fun h : H2 => h.1 = 1))
      rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hH2_card4] at hsum
      have hone : Nat.card {h : H2 // h.1 = 1} = 1 :=
        @Nat.card_unique _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨_, _⟩, hx⟩ ⟨⟨_, _⟩, hy⟩ => Subtype.ext (Subtype.ext (hx.trans hy.symm))⟩
      rw [hone, Nat.card_eq_fintype_card] at hsum
      change 1 + Fintype.card {h : H2 // h.1 ≠ 1} = 4 at hsum
      omega
    haveI : Nontrivial {h : H2 // h.1 ≠ 1} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab_ne⟩ := exists_pair_ne {h : H2 // h.1 ≠ 1}
    let t₁ : S := a.1.1
    let t₂ : S := b.1.1
    have ht1_H2 : t₁ ∈ H2 := a.1.2
    have ht2_H2 : t₂ ∈ H2 := b.1.2
    have ht1_ord2 : orderOf t₁ = 2 := hall_invol t₁ ht1_H2 a.2
    have ht2_ord2 : orderOf t₂ = 2 := hall_invol t₂ ht2_H2 b.2
    have ht2_sq : t₂ * t₂ = 1 := by rw [← sq]; exact ht2_ord2 ▸ pow_orderOf_eq_one t₂
    have ht12_ne1 : t₁ * t₂ ≠ 1 := by
      intro h12
      have heq : t₁ = t₂ := by
        calc t₁ = (t₁ * t₂) * t₂ := by rw [mul_assoc, ht2_sq, mul_one]
          _ = t₂ := by rw [h12, one_mul]
      exact hab_ne (Subtype.ext (Subtype.ext heq))
    have ht12_H2 : t₁ * t₂ ∈ H2 := H2.mul_mem ht1_H2 ht2_H2
    -- `t₁ * t₂` fixes `q1`, fixes `q₀`, and centralizes `P3`, so `φ₀ (t₁ * t₂) = 1`!
    have hφ_t12_one : φ₀ (t₁ * t₂) = 1 := Equiv.ext fun q => by
      by_cases hq1 : q = q1
      · rw [hq1]; exact (hsmul_q1_eq_iff (t₁ * t₂)).mpr (hH2_le_N3 ht12_H2)
      · obtain ⟨u, hu_eq⟩ := horb_bij.2 ⟨q, hq1⟩
        have hq_u : q = u.1 • q₀ := (congrArg Subtype.val hu_eq).symm
        rw [hq_u]
        change (t₁ * t₂) • (u.1 • q₀) = u.1 • q₀
        have hcomm_u : (t₁ * t₂) * u.1 * (t₁ * t₂)⁻¹ = u.1 := by
          have h2 := hinv_P3_of_invol t₂ ht2_H2 ht2_ord2 u.1 u.2
          have h1 := hinv_P3_of_invol t₁ ht1_H2 ht1_ord2 u.1⁻¹ (P3.toSubgroup.inv_mem u.2)
          calc (t₁ * t₂) * u.1 * (t₁ * t₂)⁻¹ = t₁ * (t₂ * u.1 * t₂⁻¹) * t₁⁻¹ := by group
            _ = t₁ * u.1⁻¹ * t₁⁻¹ := by rw [h2]
            _ = (u.1⁻¹)⁻¹ := h1
            _ = u.1 := inv_inv u.1
        calc (t₁ * t₂) • (u.1 • q₀)
            = ((t₁ * t₂) * u.1 * (t₁ * t₂)⁻¹) • ((t₁ * t₂) • q₀) := by
                rw [mul_smul ((t₁ * t₂) * u.1) (t₁ * t₂)⁻¹, mul_smul (t₁ * t₂) u.1, inv_smul_smul]
          _ = u.1 • q₀ := by rw [hcomm_u, hH2_fix_q0 (t₁ * t₂) ht12_H2]
    exact ht12_ne1 (hφ₀_inj (hφ_t12_one.trans (map_one φ₀).symm))
  have hz4 : z ^ 4 = 1 := hord_z ▸ pow_orderOf_eq_one z
  have hzpow_z : Subgroup.zpowers z = H2 :=
    subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr hz_H2)
      ((Nat.card_zpowers z).trans (hord_z.trans hH2_card4.symm))
  have hord_z2 : orderOf (z ^ 2) = 2 := by
    rw [orderOf_pow' z (by decide : 2 ≠ 0), hord_z]; rfl
  have hz2_inv_P3 : ∀ u : S, u ∈ P3.toSubgroup → z ^ 2 * u * (z ^ 2)⁻¹ = u⁻¹ :=
    hinv_P3_of_invol (z ^ 2) (H2.pow_mem hz_H2 2) hord_z2
  -- Bijection `pow4Map : Fin 4 → H2` (`i ↦ z ^ i.val`)
  let pow4Map (i : Fin 4) : H2 := ⟨z ^ i.val, H2.pow_mem hz_H2 i.val⟩
  have hpow4_inj : Function.Injective pow4Map := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    have heq : z ^ i.val = z ^ j.val := congrArg Subtype.val hij
    have hsub : z ^ (j.val - i.val) = 1 := by
      apply mul_left_cancel (a := z ^ i.val)
      rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
    have hd : 4 ∣ j.val - i.val := by
      have hd0 := orderOf_dvd_of_pow_eq_one hsub
      rwa [hord_z] at hd0
    exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega)
  let _ : Fintype H2 := Fintype.ofFinite H2
  have hpow4_bij : Function.Bijective pow4Map := (Fintype.bijective_iff_injective_and_card pow4Map).mpr
    ⟨hpow4_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hH2_card4]⟩
  have hmem_H2_cases : ∀ h : S, h ∈ H2 → h = 1 ∨ h = z ∨ h = z ^ 2 ∨ h = z ^ 3 := fun h hh => by
    obtain ⟨k, hk⟩ := hpow4_bij.2 ⟨h, hh⟩
    have heq : h = z ^ k.val := (congrArg Subtype.val hk).symm
    fin_cases k
    · left; simpa using heq
    · right; left; simpa using heq
    · right; right; left; exact heq
    · right; right; right; exact heq
  -- Step 6: `P3` has exponent `3` (`C_3 × C_3`), basis `x₁, x₂ := z * x₁ * z⁻¹`, construct `eLabel : Fin 10 ≃ X`
  have hexp3 : ∀ u : S, u ∈ P3.toSubgroup → u ^ 3 = 1 := by
    intro u hu
    by_contra hu3_ne1
    have hdvd9 : orderOf u ∣ 9 := by
      have hd := orderOf_dvd_natCard (⟨u, hu⟩ : P3.toSubgroup)
      have ho : orderOf (⟨u, hu⟩ : P3.toSubgroup) = orderOf u :=
        (orderOf_injective P3.toSubgroup.subtype Subtype.val_injective ⟨u, hu⟩).symm
      have hp3 : Nat.card P3.toSubgroup = 9 := hP3_card P3
      rwa [ho, hp3] at hd
    have hord9 : orderOf u = 9 := by
      have hle9 := Nat.le_of_dvd (by decide) hdvd9
      have hndvd3 : ¬ orderOf u ∣ 3 := fun ⟨d, hd⟩ => hu3_ne1 (by
        rw [hd, pow_mul, pow_orderOf_eq_one, one_pow])
      set ou := orderOf u
      change ou ∣ 9 at hdvd9; change ou ≤ 9 at hle9; change ¬ ou ∣ 3 at hndvd3
      interval_cases ou <;> omega
    have hu9 : u ^ 9 = 1 := hord9 ▸ pow_orderOf_eq_one u
    let pow9Map (i : Fin 9) : P3.toSubgroup := ⟨u ^ i.val, P3.toSubgroup.pow_mem hu i.val⟩
    have hpow9_inj : Function.Injective pow9Map := by
      intro i j hij
      wlog hle : i.val ≤ j.val generalizing i j
      · exact (this hij.symm (by omega)).symm
      have heq : u ^ i.val = u ^ j.val := congrArg Subtype.val hij
      have hsub : u ^ (j.val - i.val) = 1 := by
        apply mul_left_cancel (a := u ^ i.val)
        rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
      have hd : 9 ∣ j.val - i.val := by
        have hd0 := orderOf_dvd_of_pow_eq_one hsub
        rwa [hord9] at hd0
      exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega)
    have hpow9_bij : Function.Bijective pow9Map := (Fintype.bijective_iff_injective_and_card pow9Map).mpr
      ⟨hpow9_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, show Nat.card P3.toSubgroup = 9 from hP3_card P3]⟩
    have hzu_P3 : z * u * z⁻¹ ∈ P3.toSubgroup :=
      (Subgroup.mem_normalizer_iff.mp (hH2_le_N3 hz_H2) u).mp hu
    obtain ⟨r, hr⟩ := hpow9_bij.2 ⟨z * u * z⁻¹, hzu_P3⟩
    have hr_eq : z * u * z⁻¹ = u ^ r.val := (congrArg Subtype.val hr).symm
    have hz2_pow : z ^ 2 * u * (z ^ 2)⁻¹ = u ^ ((r.val * r.val) % 9) := by
      have hc2 : z ^ 2 * u * (z ^ 2)⁻¹ = u ^ (r.val * r.val) := by
        calc z ^ 2 * u * (z ^ 2)⁻¹ = z * (z * u * z⁻¹) * z⁻¹ := by rw [sq]; group
          _ = z * u ^ r.val * z⁻¹ := by rw [hr_eq]
          _ = (z * u * z⁻¹) ^ r.val := (conj_pow_eq z u r.val).symm
          _ = (u ^ r.val) ^ r.val := by rw [hr_eq]
          _ = u ^ (r.val * r.val) := (pow_mul u r.val r.val).symm
      rw [hc2]
      have hmod_eq : u ^ (r.val * r.val) = u ^ ((r.val * r.val) % 9) := by
        conv_lhs => rw [← Nat.div_add_mod (r.val * r.val) 9]
        rw [pow_add, pow_mul, hu9, one_pow, one_mul]
      exact hmod_eq
    have hz2_u8 : z ^ 2 * u * (z ^ 2)⁻¹ = u ^ 8 := by
      rw [hz2_inv_P3 u hu]
      apply mul_left_cancel (a := u)
      rw [mul_inv_cancel, ← pow_succ', hu9]
    have hfin_eq : pow9Map ⟨(r.val * r.val) % 9, Nat.mod_lt _ (by decide)⟩ = pow9Map ⟨8, by decide⟩ :=
      Subtype.ext (hz2_pow.symm.trans hz2_u8)
    have hmod8 : (r.val * r.val) % 9 = 8 := congrArg Fin.val (hpow9_inj hfin_eq)
    fin_cases r <;> revert hmod8 <;> decide
  -- Pick `1 ≠ x₁ ∈ P3` and `x₂ = z * x₁ * z⁻¹ ∈ P3` as plain free variables (not `let`s) so `group` simplifies powers
  have h3_dvd_P3_fin : 3 ∣ Fintype.card P3.toSubgroup := by
    rw [← Nat.card_eq_fintype_card, show Nat.card P3.toSubgroup = 9 from hP3_card P3]; decide
  obtain ⟨x₁_sub, hx₁_ord_sub⟩ := exists_prime_orderOf_dvd_card 3 h3_dvd_P3_fin
  obtain ⟨x₁, hx1_P3, hord_x1⟩ : ∃ x₁ : S, x₁ ∈ P3.toSubgroup ∧ orderOf x₁ = 3 :=
    ⟨x₁_sub.1, x₁_sub.2,
      (orderOf_injective P3.toSubgroup.subtype Subtype.val_injective x₁_sub).trans hx₁_ord_sub⟩
  have hx1_3 : x₁ ^ 3 = 1 := hexp3 x₁ hx1_P3
  obtain ⟨x₂, hx2_def⟩ : ∃ x₂ : S, x₂ = z * x₁ * z⁻¹ := ⟨z * x₁ * z⁻¹, rfl⟩
  have hx2_P3 : x₂ ∈ P3.toSubgroup := by
    rw [hx2_def]; exact (Subgroup.mem_normalizer_iff.mp (hH2_le_N3 hz_H2) x₁).mp hx1_P3
  have hx2_3 : x₂ ^ 3 = 1 := hexp3 x₂ hx2_P3
  have hz_x2_conj : z * x₂ * z⁻¹ = x₁ ^ 2 := by
    calc z * x₂ * z⁻¹ = z * (z * x₁ * z⁻¹) * z⁻¹ := by rw [hx2_def]
      _ = z ^ 2 * x₁ * (z ^ 2)⁻¹ := by rw [sq]; group
      _ = x₁⁻¹ := hz2_inv_P3 x₁ hx1_P3
      _ = x₁ ^ 2 := by
        apply mul_left_cancel (a := x₁)
        rw [mul_inv_cancel, ← pow_succ', hx1_3]
  have hx12_comm : x₁ * x₂ = x₂ * x₁ :=
    congrArg Subtype.val (hP3_comm P3 ⟨x₁, hx1_P3⟩ ⟨x₂, hx2_P3⟩)
  -- `x₂ ∉ {1, x₁, x₁^2}`
  have hx2_not_pow_x1 : ∀ k : Fin 3, x₂ ≠ x₁ ^ k.val := by
    intro k hk
    have hc : x₁ ^ 2 = x₁ ^ (k.val * k.val) := by
      calc x₁ ^ 2 = z * x₂ * z⁻¹ := hz_x2_conj.symm
        _ = z * x₁ ^ k.val * z⁻¹ := by rw [hk]
        _ = (z * x₁ * z⁻¹) ^ k.val := (conj_pow_eq z x₁ k.val).symm
        _ = (x₁ ^ k.val) ^ k.val := by rw [← hx2_def, hk]
        _ = x₁ ^ (k.val * k.val) := (pow_mul x₁ k.val k.val).symm
    fin_cases k
    · dsimp at hc; rw [pow_zero] at hc
      have hd0 := orderOf_dvd_of_pow_eq_one hc; rw [hord_x1] at hd0; omega
    · dsimp at hc
      have hx1_1 : x₁ = 1 := by
        apply mul_left_cancel (a := x₁)
        simpa [sq] using hc
      rw [hx1_1, orderOf_one] at hord_x1; omega
    · dsimp at hc
      have hx1_4 : x₁ ^ 4 = x₁ := by rw [show 4 = 3 + 1 from rfl, pow_add, hx1_3, one_mul, pow_one]
      rw [hx1_4] at hc
      have hx1_1 : x₁ = 1 := by
        apply mul_left_cancel (a := x₁)
        simpa [sq] using hc
      rw [hx1_1, orderOf_one] at hord_x1; omega
  -- Bijection `gridMap : Fin 9 → P3.toSubgroup` (`i ↦ x₁ ^ (i / 3) * x₂ ^ (i % 3)`)
  let gridMap : Fin 9 → P3.toSubgroup := fun i =>
    ⟨x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3),
      P3.toSubgroup.mul_mem (P3.toSubgroup.pow_mem hx1_P3 _) (P3.toSubgroup.pow_mem hx2_P3 _)⟩
  have hgrid_inj : Function.Injective gridMap := by
    intro i j hij
    have heq : x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3) = x₁ ^ (j.val / 3) * x₂ ^ (j.val % 3) :=
      congrArg Subtype.val hij
    have hmod_eq : i.val % 3 = j.val % 3 := by
      by_contra hne_b
      wlog hlt_b : i.val % 3 < j.val % 3 generalizing i j
      · exact this hij.symm heq.symm (Ne.symm hne_b) (by omega)
      have hpow_b : x₂ ^ (j.val % 3 - i.val % 3) = (x₁ ^ (j.val / 3))⁻¹ * x₁ ^ (i.val / 3) := by
        apply mul_right_cancel (b := x₂ ^ (i.val % 3))
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt_b)]
        symm
        calc (x₁ ^ (j.val / 3))⁻¹ * x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3)
            = (x₁ ^ (j.val / 3))⁻¹ * (x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3)) := by group
          _ = (x₁ ^ (j.val / 3))⁻¹ * (x₁ ^ (j.val / 3) * x₂ ^ (j.val % 3)) := by rw [heq]
          _ = x₂ ^ (j.val % 3) := by group
      -- `(x₁ ^ a₂)⁻¹ * x₁ ^ a₁` is `x₁ ^ c` for some `c : Fin 3`, while `j % 3 - i % 3 ∈ {1, 2}`!
      have hx1_pow : ∃ c : Fin 3, (x₁ ^ (j.val / 3))⁻¹ * x₁ ^ (i.val / 3) = x₁ ^ c.val := by
        have ha1 : i.val / 3 < 3 := by omega
        have ha2 : j.val / 3 < 3 := by omega
        set a1 := i.val / 3; set a2 := j.val / 3
        interval_cases a1 <;> interval_cases a2
        · exact ⟨0, by dsimp; group⟩
        · refine ⟨2, ?_⟩; dsimp; apply mul_left_cancel (a := x₁); rw [← pow_succ', hx1_3]; group
        · refine ⟨1, ?_⟩; dsimp; apply mul_left_cancel (a := x₁ ^ 2); rw [← pow_add, hx1_3]; group
        · exact ⟨1, by dsimp; group⟩
        · exact ⟨0, by dsimp; group⟩
        · refine ⟨2, ?_⟩; dsimp; apply mul_left_cancel (a := x₁ ^ 2); calc x₁ ^ 2 * ((x₁ ^ 2)⁻¹ * x₁ ^ 1) = x₁ := by group
            _ = x₁ ^ 2 * x₁ ^ 2 := by rw [← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_add, hx1_3, one_mul, pow_one]
        · exact ⟨2, by dsimp; group⟩
        · refine ⟨1, ?_⟩; dsimp; rw [show x₁ ^ 2 = x₁ * x₁ from sq x₁]; group
        · exact ⟨0, by dsimp; group⟩
      obtain ⟨c, hc⟩ := hx1_pow
      rw [hc] at hpow_b
      have hd_cases : j.val % 3 - i.val % 3 = 1 ∨ j.val % 3 - i.val % 3 = 2 := by omega
      rcases hd_cases with hd1 | hd2
      · rw [hd1, pow_one] at hpow_b
        exact hx2_not_pow_x1 c hpow_b
      · rw [hd2] at hpow_b
        have hx2_eq : x₂ = x₁ ^ ((2 * c.val) % 3) := by
          calc x₂ = x₂ ^ 4 := by rw [show 4 = 3 + 1 from rfl, pow_add, hx2_3, one_mul, pow_one]
            _ = (x₂ ^ 2) ^ 2 := by group
            _ = (x₁ ^ c.val) ^ 2 := by rw [hpow_b]
            _ = x₁ ^ (2 * c.val) := by rw [← pow_mul, mul_comm]
            _ = x₁ ^ ((2 * c.val) % 3) := by
              conv_lhs => rw [← Nat.div_add_mod (2 * c.val) 3]
              rw [pow_add, pow_mul, hx1_3, one_pow, one_mul]
        exact hx2_not_pow_x1 ⟨(2 * c.val) % 3, Nat.mod_lt _ (by decide)⟩ hx2_eq
    have hdiv_eq : i.val / 3 = j.val / 3 := by
      wlog hle_a : i.val / 3 ≤ j.val / 3 generalizing i j
      · exact (this hij.symm heq.symm hmod_eq.symm (by omega)).symm
      rw [hmod_eq] at heq
      have hx1_eq : x₁ ^ (i.val / 3) = x₁ ^ (j.val / 3) := mul_right_cancel heq
      have hsub : x₁ ^ (j.val / 3 - i.val / 3) = 1 := by
        apply mul_left_cancel (a := x₁ ^ (i.val / 3))
        rw [← pow_add, Nat.add_sub_of_le hle_a, hx1_eq, mul_one]
      have hd3 : 3 ∣ j.val / 3 - i.val / 3 := by
        have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_x1] at hd0
      have := Nat.eq_zero_of_dvd_of_lt hd3 (by omega)
      omega
    exact Fin.ext (by omega)
  have hgrid_bij : Function.Bijective gridMap := (Fintype.bijective_iff_injective_and_card gridMap).mpr
    ⟨hgrid_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, show Nat.card P3.toSubgroup = 9 from hP3_card P3]⟩
  -- Build `eLabel : Fin 10 ≃ X` (`0..8 ↦ orbMap (gridMap i)`, `9 ↦ q1`)
  let e9 : Fin 9 ≃ X_compl := (Equiv.ofBijective gridMap hgrid_bij).trans (Equiv.ofBijective orbMap horb_bij)
  let eLabel : Fin 10 ≃ X :=
    { toFun := fun i => if hi : i.val < 9 then (e9 ⟨i.val, hi⟩).1 else q1
      invFun := fun q =>
        if hq : q = q1 then 9
        else
          let j := e9.symm ⟨q, hq⟩
          ⟨j.val, by omega⟩
      left_inv := fun i => by
        by_cases hi : i.val < 9
        · simp only [hi, ↓reduceDIte]
          have hne : (e9 ⟨i.val, hi⟩).1 ≠ q1 := (e9 ⟨i.val, hi⟩).2
          simp only [hne, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hi9 : i = 9 := Fin.ext (by omega)
          subst hi9; simp
      right_inv := fun q => by
        by_cases hq : q = q1
        · subst hq; simp
        · simp only [hq, ↓reduceDIte]
          have hj : (e9.symm ⟨q, hq⟩).val < 9 := (e9.symm ⟨q, hq⟩).isLt
          simp only [hj, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply] }
  let φ : S →* Equiv.Perm (Fin 10) := (permCongrMulEquiv eLabel.symm).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (permCongrMulEquiv eLabel.symm).injective.comp hφ₀_inj
  have hsign_φ : ∀ g : S, Equiv.Perm.sign (φ g) = 1 := fun g => by
    change Equiv.Perm.sign (eLabel.symm.permCongr (φ₀ g)) = 1
    rw [Equiv.Perm.sign_permCongr]
    exact hsign_φ₀ g
  have hφ_apply_eq : ∀ (g : S) (i j : Fin 10), g • eLabel i = eLabel j → φ g i = j := fun g i j h => by
    change eLabel.symm (g • eLabel i) = j
    rw [h, eLabel.symm_apply_apply]
  have heLabel_lt9 : ∀ (i : Fin 10) (hi : i.val < 9),
      eLabel i = (x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3)) • q₀ := fun i hi => by
    change (if h : i.val < 9 then (e9 ⟨i.val, h⟩).1 else q1) = _
    simp [hi, e9, gridMap, orbMap]
  have heLabel_9 : eLabel 9 = q1 := by
    change (if h : (9 : Fin 10).val < 9 then (e9 ⟨(9 : Fin 10).val, h⟩).1 else q1) = q1
    simp
  have heLabel_ab : ∀ (i : Fin 10) (a b : ℕ),
      i.val < 9 → i.val / 3 = a → i.val % 3 = b → eLabel i = (x₁ ^ a * x₂ ^ b) • q₀ := by
    intro i a b hi ha hb
    rw [heLabel_lt9 i hi, ha, hb]
  -- Verify `φ x₁ = x1_p`, `φ x₂ = x2_p`, `φ z = z_p`
  have hφ_x1 : φ x₁ = x1_p := by
    apply Equiv.ext; intro i
    apply hφ_apply_eq
    rcases fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [heLabel_ab 0 0 0 (by decide) (by decide) (by decide), heLabel_ab (x1_p 0) 1 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one]
    · rw [heLabel_ab 1 0 1 (by decide) (by decide) (by decide), heLabel_ab (x1_p 1) 1 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one]
    · rw [heLabel_ab 2 0 2 (by decide) (by decide) (by decide), heLabel_ab (x1_p 2) 1 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one]
    · rw [heLabel_ab 3 1 0 (by decide) (by decide) (by decide), heLabel_ab (x1_p 3) 2 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one, sq]
    · rw [heLabel_ab 4 1 1 (by decide) (by decide) (by decide), heLabel_ab (x1_p 4) 2 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_one, sq, mul_assoc]
    · rw [heLabel_ab 5 1 2 (by decide) (by decide) (by decide), heLabel_ab (x1_p 5) 2 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_one, sq x₁, mul_assoc]
    · rw [heLabel_ab 6 2 0 (by decide) (by decide) (by decide), heLabel_ab (x1_p 6) 0 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_zero, mul_one, ← pow_succ', hx1_3, pow_zero, mul_one]
    · rw [heLabel_ab 7 2 1 (by decide) (by decide) (by decide), heLabel_ab (x1_p 7) 0 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [← mul_assoc, ← pow_succ', hx1_3, pow_zero]
    · rw [heLabel_ab 8 2 2 (by decide) (by decide) (by decide), heLabel_ab (x1_p 8) 0 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [← mul_assoc, ← pow_succ', hx1_3, pow_zero]
    · change x₁ • eLabel 9 = eLabel 9
      rw [heLabel_9]; exact (hsmul_q1_eq_iff x₁).mpr (P3.le_normalizer hx1_P3)
  have hx2_x1_comm : x₂ * x₁ = x₁ * x₂ := hx12_comm.symm
  have hx2_x1sq_comm : x₂ * x₁ ^ 2 = x₁ ^ 2 * x₂ := by
    rw [sq, ← mul_assoc, hx2_x1_comm, mul_assoc, hx2_x1_comm, ← mul_assoc]
  have hφ_x2 : φ x₂ = x2_p := by
    apply Equiv.ext; intro i
    apply hφ_apply_eq
    rcases fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [heLabel_ab 0 0 0 (by decide) (by decide) (by decide), heLabel_ab (x2_p 0) 0 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one]
    · rw [heLabel_ab 1 0 1 (by decide) (by decide) (by decide), heLabel_ab (x2_p 1) 0 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one, sq]
    · rw [heLabel_ab 2 0 2 (by decide) (by decide) (by decide), heLabel_ab (x2_p 2) 0 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      simp only [pow_zero, one_mul, ← pow_succ', hx2_3]
    · rw [heLabel_ab 3 1 0 (by decide) (by decide) (by decide), heLabel_ab (x2_p 3) 1 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      simp only [pow_zero, pow_one, mul_one, hx2_x1_comm]
    · rw [heLabel_ab 4 1 1 (by decide) (by decide) (by decide), heLabel_ab (x2_p 4) 1 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      simp only [pow_one, sq, ← mul_assoc, hx2_x1_comm]
    · rw [heLabel_ab 5 1 2 (by decide) (by decide) (by decide), heLabel_ab (x2_p 5) 1 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_one, pow_zero, mul_one, ← mul_assoc, hx2_x1_comm, mul_assoc, ← pow_succ', hx2_3, mul_one]
    · rw [heLabel_ab 6 2 0 (by decide) (by decide) (by decide), heLabel_ab (x2_p 6) 2 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_zero, pow_one, mul_one, hx2_x1sq_comm]
    · rw [heLabel_ab 7 2 1 (by decide) (by decide) (by decide), heLabel_ab (x2_p 7) 2 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_one, ← mul_assoc, hx2_x1sq_comm, mul_assoc, ← sq x₂]
    · rw [heLabel_ab 8 2 2 (by decide) (by decide) (by decide), heLabel_ab (x2_p 8) 2 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_zero, mul_one, ← mul_assoc, hx2_x1sq_comm, mul_assoc, ← pow_succ', hx2_3, mul_one]
    · change x₂ • eLabel 9 = eLabel 9
      rw [heLabel_9]; exact (hsmul_q1_eq_iff x₂).mpr (P3.le_normalizer hx2_P3)
  have hz_smul_grid : ∀ a b : ℕ,
      z • ((x₁ ^ a * x₂ ^ b) • q₀) = ((x₁ ^ 2) ^ b * x₂ ^ a) • q₀ := fun a b => by
    have hcomm_ab : x₂ ^ a * (x₁ ^ 2) ^ b = (x₁ ^ 2) ^ b * x₂ ^ a :=
      congrArg Subtype.val (hP3_comm P3
        ⟨x₂ ^ a, P3.toSubgroup.pow_mem hx2_P3 a⟩
        ⟨(x₁ ^ 2) ^ b, P3.toSubgroup.pow_mem (P3.toSubgroup.pow_mem hx1_P3 2) b⟩)
    calc z • ((x₁ ^ a * x₂ ^ b) • q₀)
        = (z * (x₁ ^ a * x₂ ^ b) * z⁻¹) • (z • q₀) := by
            rw [mul_smul (z * (x₁ ^ a * x₂ ^ b)) z⁻¹, mul_smul z (x₁ ^ a * x₂ ^ b), inv_smul_smul]
      _ = ((z * x₁ ^ a * z⁻¹) * (z * x₂ ^ b * z⁻¹)) • q₀ := by
          rw [hH2_fix_q0 z hz_H2]
          apply congrArg (· • q₀)
          group
      _ = ((z * x₁ * z⁻¹) ^ a * (z * x₂ * z⁻¹) ^ b) • q₀ := by
          rw [← conj_pow_eq, ← conj_pow_eq]
      _ = (x₂ ^ a * (x₁ ^ 2) ^ b) • q₀ := by rw [← hx2_def, hz_x2_conj]
      _ = ((x₁ ^ 2) ^ b * x₂ ^ a) • q₀ := by rw [hcomm_ab]
  have hx1_4_eq1 : (x₁ ^ 2) ^ 2 = x₁ ^ 1 := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hx1_3, one_mul]
  have hφ_z : φ z = z_p := by
    apply Equiv.ext; intro i
    apply hφ_apply_eq
    rcases fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [heLabel_ab 0 0 0 (by decide) (by decide) (by decide), heLabel_ab (z_p 0) 0 0 (by decide) (by decide) (by decide), hz_smul_grid 0 0]
      apply congrArg (· • q₀); simp [pow_zero]
    · rw [heLabel_ab 1 0 1 (by decide) (by decide) (by decide), heLabel_ab (z_p 1) 2 0 (by decide) (by decide) (by decide), hz_smul_grid 0 1]
      apply congrArg (· • q₀); simp [pow_one]
    · rw [heLabel_ab 2 0 2 (by decide) (by decide) (by decide), heLabel_ab (z_p 2) 1 0 (by decide) (by decide) (by decide), hz_smul_grid 0 2, hx1_4_eq1]
    · rw [heLabel_ab 3 1 0 (by decide) (by decide) (by decide), heLabel_ab (z_p 3) 0 1 (by decide) (by decide) (by decide), hz_smul_grid 1 0]
      apply congrArg (· • q₀); simp [pow_zero]
    · rw [heLabel_ab 4 1 1 (by decide) (by decide) (by decide), heLabel_ab (z_p 4) 2 1 (by decide) (by decide) (by decide), hz_smul_grid 1 1]
      apply congrArg (· • q₀); simp [pow_one]
    · rw [heLabel_ab 5 1 2 (by decide) (by decide) (by decide), heLabel_ab (z_p 5) 1 1 (by decide) (by decide) (by decide), hz_smul_grid 1 2, hx1_4_eq1]
    · rw [heLabel_ab 6 2 0 (by decide) (by decide) (by decide), heLabel_ab (z_p 6) 0 2 (by decide) (by decide) (by decide), hz_smul_grid 2 0]
      apply congrArg (· • q₀); simp [pow_zero]
    · rw [heLabel_ab 7 2 1 (by decide) (by decide) (by decide), heLabel_ab (z_p 7) 2 2 (by decide) (by decide) (by decide), hz_smul_grid 2 1]
      apply congrArg (· • q₀); simp [pow_one]
    · rw [heLabel_ab 8 2 2 (by decide) (by decide) (by decide), heLabel_ab (z_p 8) 1 2 (by decide) (by decide) (by decide), hz_smul_grid 2 2, hx1_4_eq1]
    · change z • eLabel 9 = eLabel 9
      rw [heLabel_9]; exact (hsmul_q1_eq_iff z).mpr (hH2_le_N3 hz_H2)
  -- Stabilizer lemma: if `(φ w) 9 = 9` and `(φ w) 0 = 0`, then `w ∈ H2` (`φ w ∈ {1, z_p, z_p^2, z_p^3}`)!
  have hstab_9_0 : ∀ w : S, φ w 9 = 9 → φ w 0 = 0 →
      (φ w = 1 ∨ φ w = z_p ∨ φ w = z_p ^ 2 ∨ φ w = z_p ^ 3) := by
    intro w hw9 hw0
    -- `mulMap : P3.toSubgroup × H2 → N3` is bijective (`9 * 4 = 36`)
    let mulMap : P3.toSubgroup × H2 → N3 := fun uh =>
      ⟨uh.1.1 * uh.2.1, N3.mul_mem (P3.le_normalizer uh.1.2) (hH2_le_N3 uh.2.2)⟩
    have hmul_inj : Function.Injective mulMap := by
      rintro ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ heq
      have hm : u₁.1 * h₁.1 = u₂.1 * h₂.1 := congrArg Subtype.val heq
      have hcommon : u₂.1⁻¹ * u₁.1 = h₂.1 * h₁.1⁻¹ := by
        calc u₂.1⁻¹ * u₁.1 = u₂.1⁻¹ * (u₁.1 * h₁.1) * h₁.1⁻¹ := by group
          _ = u₂.1⁻¹ * (u₂.1 * h₂.1) * h₁.1⁻¹ := by rw [hm]
          _ = h₂.1 * h₁.1⁻¹ := by group
      have memP3 : u₂.1⁻¹ * u₁.1 ∈ P3.toSubgroup := P3.toSubgroup.mul_mem (P3.toSubgroup.inv_mem u₂.2) u₁.2
      have memH2 : u₂.1⁻¹ * u₁.1 ∈ H2 := hcommon ▸ H2.mul_mem h₂.2 (H2.inv_mem h₁.2)
      have hd9 : orderOf (u₂.1⁻¹ * u₁.1) ∣ 9 := by
        have hd := orderOf_dvd_natCard (⟨u₂.1⁻¹ * u₁.1, memP3⟩ : P3.toSubgroup)
        have ho : orderOf (⟨u₂.1⁻¹ * u₁.1, memP3⟩ : P3.toSubgroup) = orderOf (u₂.1⁻¹ * u₁.1) :=
          (orderOf_injective P3.toSubgroup.subtype Subtype.val_injective _).symm
        have hp3 : Nat.card P3.toSubgroup = 9 := hP3_card P3
        rwa [ho, hp3] at hd
      have hd4 : orderOf (u₂.1⁻¹ * u₁.1) ∣ 4 := by
        have hd := orderOf_dvd_natCard (⟨u₂.1⁻¹ * u₁.1, memH2⟩ : H2)
        have ho : orderOf (⟨u₂.1⁻¹ * u₁.1, memH2⟩ : H2) = orderOf (u₂.1⁻¹ * u₁.1) :=
          (orderOf_injective H2.subtype Subtype.val_injective _).symm
        rw [ho, hH2_card4] at hd; exact hd
      have hord1 : orderOf (u₂.1⁻¹ * u₁.1) = 1 :=
        Nat.dvd_one.mp (show orderOf (u₂.1⁻¹ * u₁.1) ∣ Nat.gcd 9 4 from Nat.dvd_gcd hd9 hd4)
      have hu_eq1 : u₂.1⁻¹ * u₁.1 = 1 := orderOf_eq_one_iff.mp hord1
      have hu_eq : u₁ = u₂ := Subtype.ext (eq_of_inv_mul_eq_one hu_eq1).symm
      subst hu_eq
      rw [inv_mul_cancel] at hcommon
      have hh_eq : h₁ = h₂ := Subtype.ext (eq_of_mul_inv_eq_one hcommon.symm).symm
      exact Prod.ext rfl hh_eq
    let _ : Fintype N3 := Fintype.ofFinite N3
    have hmul_bij : Function.Bijective mulMap := (Fintype.bijective_iff_injective_and_card mulMap).mpr
      ⟨hmul_inj, by
        rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card, show Nat.card P3.toSubgroup = 9 from hP3_card P3,
          hH2_card4, hN3_card36]⟩
    have hw_q1 : w • q1 = q1 := by
      have h := congrArg eLabel hw9
      change eLabel (eLabel.symm (w • eLabel 9)) = eLabel 9 at h
      rwa [eLabel.apply_symm_apply, heLabel_9] at h
    have hw_N3 : w ∈ N3 := (hsmul_q1_eq_iff w).mp hw_q1
    have hw_q0 : w • q₀ = q₀ := by
      have h := congrArg eLabel hw0
      change eLabel (eLabel.symm (w • eLabel 0)) = eLabel 0 at h
      have he0 : eLabel 0 = q₀ := by
        rw [heLabel_lt9 0 (by decide)]; simp
      rwa [eLabel.apply_symm_apply, he0] at h
    obtain ⟨⟨u, h⟩, huh⟩ := hmul_bij.2 ⟨w, hw_N3⟩
    have hw_eq : w = u.1 * h.1 := (congrArg Subtype.val huh).symm
    have hu_q0 : u.1 • q₀ = q₀ := by
      calc u.1 • q₀ = u.1 • (h.1 • q₀) := by rw [hH2_fix_q0 h.1 h.2]
        _ = w • q₀ := by rw [← mul_smul, ← hw_eq]
        _ = q₀ := hw_q0
    have hu1 : u.1 = 1 := hP3_free u.1 u.2 q₀ hq₀_ne hu_q0
    have hw_H2 : w ∈ H2 := by rw [hw_eq, hu1, one_mul]; exact h.2
    rcases hmem_H2_cases w hw_H2 with rfl | rfl | rfl | rfl
    · left; exact map_one φ
    · right; left; exact hφ_z
    · right; right; left; rw [map_pow, hφ_z]
    · right; right; right; rw [map_pow, hφ_z]
  -- Step 7: Extend `H2` (`|H2| = 4`) to `P2 : Sylow 2 S` (`|P2| = 8`), pick `s₀ ∈ P2 \ H2`, normalize to `s`
  obtain ⟨P2, hH2_le_P2⟩ := hH2_pg.exists_le_sylow
  have hP2_card8 : Nat.card P2 = 8 :=
    sylow_card_of_eq_pow_mul 2 3 45 (by decide) (by decide) (by decide) hcard P2
  let H2_P2 : Subgroup P2.toSubgroup := H2.subgroupOf P2.toSubgroup
  have hH2P2_idx2 : H2_P2.index = 2 := by
    have hm := H2_P2.index_mul_card
    rw [card_subgroupOf_eq hH2_le_P2, hH2_card4, show Nat.card P2.toSubgroup = 8 from hP2_card8] at hm
    omega
  have hH2P2_norm : H2_P2.Normal := Subgroup.normal_of_index_eq_two hH2P2_idx2
  have hP2_norm_H2 : ∀ g : S, g ∈ P2.toSubgroup → ∀ h : S, h ∈ H2 → g * h * g⁻¹ ∈ H2 := by
    intro g hg h hh
    exact hH2P2_norm.conj_mem ⟨h, hH2_le_P2 hh⟩ hh ⟨g, hg⟩
  have hP2_sq_H2 : ∀ g : S, g ∈ P2.toSubgroup → g ^ 2 ∈ H2 := by
    intro g hg
    let bar_g : P2.toSubgroup ⧸ H2_P2 := QuotientGroup.mk' H2_P2 ⟨g, hg⟩
    have hq2 : Nat.card (P2.toSubgroup ⧸ H2_P2) = 2 := by
      rw [← Subgroup.index_eq_card, hH2P2_idx2]
    have hbar2 : bar_g ^ 2 = 1 := by
      have hp := pow_card_eq_one' (x := bar_g)
      rwa [hq2] at hp
    have hmem : (⟨g, hg⟩ : P2.toSubgroup) ^ 2 ∈ H2_P2 :=
      (QuotientGroup.ker_mk' H2_P2) ▸ (MonoidHom.mem_ker.mpr (by rwa [← map_pow] at hbar2))
    exact hmem
  have hP2_not_le_N3 : ¬ P2.toSubgroup ≤ N3 := fun hle => by
    have hd := card_dvd_of_le hle
    have hp8 : Nat.card P2.toSubgroup = 8 := hP2_card8
    rw [hp8, hN3_card36] at hd
    exact absurd hd (by decide)
  obtain ⟨s₀, hs0_P2, hs0_not_N3⟩ : ∃ s₀ : S, s₀ ∈ P2.toSubgroup ∧ s₀ ∉ N3 := by
    by_contra! hall; exact hP2_not_le_N3 hall
  -- Any `g ∈ P2` conjugating `z` sends `z` to an element of `H2` of order `4`, hence `z` or `z ^ 3`
  have hP2_conj_z : ∀ g : S, g ∈ P2.toSubgroup → g * z * g⁻¹ = z ∨ g * z * g⁻¹ = z ^ 3 := by
    intro g hg
    have hmem := hP2_norm_H2 g hg z hz_H2
    have hord_conj : orderOf (g * z * g⁻¹) = 4 := by
      have ho : orderOf ((MulAut.conj g) z) = orderOf z := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective z
      exact ho.trans hord_z
    rcases hmem_H2_cases (g * z * g⁻¹) hmem with h1 | hz1 | hz2 | hz3
    · rw [h1, orderOf_one] at hord_conj; omega
    · left; exact hz1
    · rw [hz2, hord_z2] at hord_conj; omega
    · right; exact hz3
  -- Show `(φ s₀) 9 = 0` and `(φ s₀) 0 = 9`
  have hs0_9_ne9 : φ s₀ 9 ≠ 9 := by
    intro h9
    have hc := congrArg eLabel h9
    change eLabel (eLabel.symm (s₀ • eLabel 9)) = eLabel 9 at hc
    rw [eLabel.apply_symm_apply, heLabel_9] at hc
    exact hs0_not_N3 ((hsmul_q1_eq_iff s₀).mp hc)
  have hs0_z_conj_φ : φ s₀ * z_p * (φ s₀)⁻¹ = z_p ∨ φ s₀ * z_p * (φ s₀)⁻¹ = z_p ^ 3 := by
    rcases hP2_conj_z s₀ hs0_P2 with hc1 | hc3
    · left; calc φ s₀ * z_p * (φ s₀)⁻¹ = φ (s₀ * z * s₀⁻¹) := by simp [map_mul, hφ_z]
        _ = z_p := by rw [hc1, hφ_z]
    · right; calc φ s₀ * z_p * (φ s₀)⁻¹ = φ (s₀ * z * s₀⁻¹) := by simp [map_mul, hφ_z]
        _ = z_p ^ 3 := by rw [hc3, map_pow, hφ_z]
  have hfix_zp_iff : ∀ j : Fin 10, (z_p j = j ∨ (z_p ^ 3) j = j) → j = 0 ∨ j = 9 := by decide
  have hs0_9 : φ s₀ 9 = 0 := by
    have hfix : z_p (φ s₀ 9) = φ s₀ 9 ∨ (z_p ^ 3) (φ s₀ 9) = φ s₀ 9 := by
      rcases hs0_z_conj_φ with hc1 | hc3
      · left
        have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (φ s₀ 9)) hc1.symm
        simpa [show z_p 9 = 9 from rfl] using h
      · right
        have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (φ s₀ 9)) hc3.symm
        simpa [show z_p 9 = 9 from rfl] using h
    exact (hfix_zp_iff (φ s₀ 9) hfix).resolve_right hs0_9_ne9
  have hs0_0 : φ s₀ 0 = 9 := by
    have hfix : z_p (φ s₀ 0) = φ s₀ 0 ∨ (z_p ^ 3) (φ s₀ 0) = φ s₀ 0 := by
      rcases hs0_z_conj_φ with hc1 | hc3
      · left
        have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (φ s₀ 0)) hc1.symm
        simpa [show z_p 0 = 0 from rfl] using h
      · right
        have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (φ s₀ 0)) hc3.symm
        simpa [show z_p 0 = 0 from rfl] using h
    have hne0 : φ s₀ 0 ≠ 0 := fun h0 => by
      have := (φ s₀).injective (h0.trans hs0_9.symm)
      exact absurd this (by decide)
    exact (hfix_zp_iff (φ s₀ 0) hfix).resolve_left hne0
  -- Normalize `s₀` to `s := z ^ k.val * s₀` so `(φ s) 1 = 1 ∨ (φ s) 1 = 4`
  have hs0_1_ne0 : φ s₀ 1 ≠ 0 := fun h => absurd ((φ s₀).injective (h.trans hs0_9.symm)) (by decide)
  have hs0_1_ne9 : φ s₀ 1 ≠ 9 := fun h => absurd ((φ s₀).injective (h.trans hs0_0.symm)) (by decide)
  obtain ⟨k, hk_norm⟩ := z_orbit_norm (φ s₀ 1) hs0_1_ne0 hs0_1_ne9
  let s : S := z ^ k.val * s₀
  have hs_P2 : s ∈ P2.toSubgroup :=
    P2.toSubgroup.mul_mem (P2.toSubgroup.pow_mem (hH2_le_P2 hz_H2) k.val) hs0_P2
  have hφ_s_eq : φ s = z_p ^ k.val * φ s₀ := by simp [s, map_mul, map_pow, hφ_z]
  have hs_9 : φ s 9 = 0 := by
    rw [hφ_s_eq]
    change (z_p ^ k.val) (φ s₀ 9) = 0
    rw [hs0_9]
    fin_cases k <;> rfl
  have hs_0 : φ s 0 = 9 := by
    rw [hφ_s_eq]
    change (z_p ^ k.val) (φ s₀ 0) = 9
    rw [hs0_0]
    fin_cases k <;> rfl
  have hs_1 : φ s 1 = 1 ∨ φ s 1 = 4 := by
    rw [hφ_s_eq]; exact hk_norm
  have hs_sq : φ s * φ s = 1 ∨ φ s * φ s = z_p ∨ φ s * φ s = z_p ^ 2 ∨ φ s * φ s = z_p ^ 3 := by
    have hmem := hP2_sq_H2 s hs_P2
    have hmul : φ s * φ s = φ (s ^ 2) := (map_mul φ s s).symm.trans (congrArg φ (sq s).symm)
    rw [hmul]
    rcases hmem_H2_cases (s ^ 2) hmem with h1 | hz1 | hz2 | hz3
    · left; rw [h1, map_one]
    · right; left; rw [hz1, hφ_z]
    · right; right; left; rw [hz2, map_pow, hφ_z]
    · right; right; right; rw [hz3, map_pow, hφ_z]
  have hs_conj : φ s * z_p * (φ s)⁻¹ = z_p ∨ φ s * z_p * (φ s)⁻¹ = z_p ^ 3 := by
    rcases hP2_conj_z s hs_P2 with hc1 | hc3
    · left; calc φ s * z_p * (φ s)⁻¹ = φ (s * z * s⁻¹) := by simp [map_mul, hφ_z]
        _ = z_p := by rw [hc1, hφ_z]
    · right; calc φ s * z_p * (φ s)⁻¹ = φ (s * z * s⁻¹) := by simp [map_mul, hφ_z]
        _ = z_p ^ 3 := by rw [hc3, map_pow, hφ_z]
  -- Classify `φ s`: eliminate `bad1_p, bad2_p, bad3_p` via `hstab_9_0`, leaving `φ s = p0_p`!
  have hφ_s_p0 : φ s = p0_p := by
    rcases classify_normalized_s (φ s) hs_9 hs_0 hs_1 hs_sq hs_conj (hsign_φ s) with hp0 | hb1 | hb2 | hb3
    · exact hp0
    · exfalso
      let w : S := x₁ * s * x₁ * s * x₁ * s
      have hφw : φ w = x1_p * bad1_p * x1_p * bad1_p * x1_p * bad1_p := by
        simp [w, map_mul, hφ_x1, hb1]
      obtain ⟨hw9, hw0, hnot⟩ := bad1_word_props
      have hst := hstab_9_0 w (by rw [hφw]; exact hw9) (by rw [hφw]; exact hw0)
      rw [hφw] at hst
      exact hnot hst
    · exfalso
      let w : S := x₁ * x₁ * s * x₁ * x₂ * s * x₂ * x₂ * s
      have hφw : φ w = x1_p * x1_p * bad2_p * x1_p * x2_p * bad2_p * x2_p * x2_p * bad2_p := by
        simp [w, map_mul, hφ_x1, hφ_x2, hb2]
      obtain ⟨hw9, hw0, hnot⟩ := bad2_word_props
      have hst := hstab_9_0 w (by rw [hφw]; exact hw9) (by rw [hφw]; exact hw0)
      rw [hφw] at hst
      exact hnot hst
    · exfalso
      let w : S := x₁ * s * x₁ * x₂ * s * x₂ * x₂ * s
      have hφw : φ w = x1_p * bad3_p * x1_p * x2_p * bad3_p * x2_p * x2_p * bad3_p := by
        simp [w, map_mul, hφ_x1, hφ_x2, hb3]
      obtain ⟨hw9, hw0, hnot⟩ := bad3_word_props
      have hst := hstab_9_0 w (by rw [hφw]; exact hw9) (by rw [hφw]; exact hw0)
      rw [hφw] at hst
      exact hnot hst
  -- Finally, `{x₁, x₂, z, s}` generates `S`, so `φ.range = PSL2_9_Model` and `S ≃* PSL2_9_Model`!
  have hgen_S : Subgroup.closure ({x₁, x₂, z, s} : Set S) = ⊤ := by
    let K := Subgroup.closure ({x₁, x₂, z, s} : Set S)
    by_contra hK_ne_top
    have hx1K : x₁ ∈ K := Subgroup.subset_closure (by simp)
    have hx2K : x₂ ∈ K := Subgroup.subset_closure (by simp)
    have hzK : z ∈ K := Subgroup.subset_closure (by simp)
    have hsK : s ∈ K := Subgroup.subset_closure (by simp)
    have hP3_le_K : P3.toSubgroup ≤ K := by
      intro u hu
      obtain ⟨i, hi⟩ := hgrid_bij.2 ⟨u, hu⟩
      have hu_eq : u = x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3) := (congrArg Subtype.val hi).symm
      rw [hu_eq]
      exact K.mul_mem (K.pow_mem hx1K _) (K.pow_mem hx2K _)
    have hH2_le_K : H2 ≤ K := by
      rw [← hzpow_z, Subgroup.zpowers_le]; exact hzK
    have h9_K : 9 ∣ Nat.card K := (hP3_card P3) ▸ card_dvd_of_le hP3_le_K
    have h4_K : 4 ∣ Nat.card K := hH2_card4 ▸ card_dvd_of_le hH2_le_K
    have h36_K : 36 ∣ Nat.card K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h9_K h4_K
    -- Wait: `s ∈ K` and `s ∉ N3` (`φ s 9 = 0 ≠ 9`), while `P3, H2 ≤ N3` generate a subgroup of `N3` of card 36 (`= N3`)!
    have hN3_le_K : N3 ≤ K := by
      let N3_sub : Subgroup S := P3.toSubgroup ⊔ H2
      have hsub_le_N3 : N3_sub ≤ N3 := sup_le P3.le_normalizer hH2_le_N3
      have h9_sub : 9 ∣ Nat.card N3_sub := (hP3_card P3) ▸ card_dvd_of_le le_sup_left
      have h4_sub : 4 ∣ Nat.card N3_sub := hH2_card4 ▸ card_dvd_of_le le_sup_right
      have h36_sub : 36 ∣ Nat.card N3_sub := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h9_sub h4_sub
      have hdvd_36 : Nat.card N3_sub ∣ 36 := hN3_card36 ▸ card_dvd_of_le hsub_le_N3
      have hN3_eq : N3_sub = N3 :=
        subgroup_eq_of_le_of_card_eq hsub_le_N3 ((Nat.dvd_antisymm hdvd_36 h36_sub).trans hN3_card36.symm)
      rw [← hN3_eq]
      exact sup_le hP3_le_K hH2_le_K
    have hs_not_N3 : s ∉ N3 := by
      intro hsN3
      have h9 : φ s 9 = 9 := hφ_apply_eq s 9 9 (by rw [heLabel_9]; exact (hsmul_q1_eq_iff s).mpr hsN3)
      rw [hs_9] at h9; exact absurd h9 (by decide)
    have hK_gt36 : 36 < Nat.card K := by
      by_contra hle36
      have hc36 : Nat.card K = 36 := le_antisymm (by omega) (Nat.le_of_dvd Nat.card_pos h36_K)
      have hN3_eq_K : N3 = K := subgroup_eq_of_le_of_card_eq hN3_le_K (hN3_card36.trans hc36.symm)
      exact hs_not_N3 (hN3_eq_K.symm ▸ hsK)
    have hK_le60 := hproper_le_60 K hK_ne_top
    change 36 ∣ Nat.card K at h36_K
    obtain ⟨m, hm⟩ := h36_K
    omega
  have hrange_eq : φ.range = PSL2_9_Model := by
    rw [MonoidHom.range_eq_map, ← hgen_S, MonoidHom.map_closure]
    unfold PSL2_9_Model
    congr 1; ext g
    simp [Set.mem_image, hφ_x1, hφ_x2, hφ_z, hφ_s_p0, eq_comm]
  have hS_equiv : S ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  exact ⟨hS_equiv.trans (MulEquiv.subgroupCongr hrange_eq)⟩

theorem simple_order_360_unique
    (S₁ : Type*) [Group S₁] [Finite S₁] [IsSimpleGroup S₁]
    (S₂ : Type*) [Group S₂] [Finite S₂] [IsSimpleGroup S₂]
    (hnc₁ : ¬ IsMulCommutative S₁) (hnc₂ : ¬ IsMulCommutative S₂)
    (h₁ : Nat.card S₁ = 360) (h₂ : Nat.card S₂ = 360) :
    Nonempty (S₁ ≃* S₂) := by
  obtain ⟨e₁⟩ := order_360_embed_model S₁ hnc₁ h₁
  obtain ⟨e₂⟩ := order_360_embed_model S₂ hnc₂ h₂
  exact ⟨e₁.trans e₂.symm⟩

theorem simple_order_360_two_gen
    (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 360) :
    ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤ := by
  obtain ⟨e⟩ := order_360_embed_model S hnc hcard
  obtain ⟨u, v, huv⟩ := psl2_9_model_two_gen
  refine ⟨e.symm u, e.symm v, ?_⟩
  rw [eq_top_iff]
  intro g _
  have heg : e g ∈ Subgroup.closure ({u, v} : Set PSL2_9_Model) := by
    rw [huv]; trivial
  have hmap : Subgroup.map e.symm.toMonoidHom (Subgroup.closure ({u, v} : Set PSL2_9_Model)) =
      Subgroup.closure ({e.symm u, e.symm v} : Set S) := by
    rw [MonoidHom.map_closure]; congr 1; ext x; simp [eq_comm]
  rw [← hmap]
  exact ⟨e g, heg, e.symm_apply_apply g⟩

end OMA.Order360Cole

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro S₁ S₂ _ _ _ _ _ _ hnc₁ hnc₂ h₁ h₂
  exact OMA.Order360Cole.simple_order_360_unique S₁ S₂ hnc₁ hnc₂ h₁ h₂
