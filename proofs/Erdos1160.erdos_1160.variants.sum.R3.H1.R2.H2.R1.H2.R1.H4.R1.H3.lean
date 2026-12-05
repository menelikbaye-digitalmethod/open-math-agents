import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

namespace OMA.Order168Unique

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

lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma pow_mod_eq_pow {G : Type*} [Group G] {p : ℕ} {x : G} (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, hxp, one_pow, mul_one]

/-! ### Explicit Permutations on `Fin 8` for `PSL₂(7)` and Candidate Involutions -/

def mkF8 (a0 a1 a2 a3 a4 a5 a6 a7 : Fin 8) (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

def x_p : Equiv.Perm (Fin 8) where
  toFun := mkF8 1 2 3 4 5 6 0 7
  invFun := mkF8 6 0 1 2 3 4 5 7
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def y_p : Equiv.Perm (Fin 8) where
  toFun := mkF8 0 2 4 6 1 3 5 7
  invFun := mkF8 0 4 1 5 2 6 3 7
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def y2_p : Equiv.Perm (Fin 8) where
  toFun := mkF8 0 4 1 5 2 6 3 7
  invFun := mkF8 0 2 4 6 1 3 5 7
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

lemma y_p_sq : y_p ^ 2 = y2_p := by
  apply Equiv.ext; intro i; fin_cases i <;> rfl

def mkInv8 (a0 a1 a2 a3 a4 a5 a6 a7 : Fin 8)
    (h : ∀ i : Fin 8, mkF8 a0 a1 a2 a3 a4 a5 a6 a7 (mkF8 a0 a1 a2 a3 a4 a5 a6 a7 i) = i) :
    Equiv.Perm (Fin 8) where
  toFun := mkF8 a0 a1 a2 a3 a4 a5 a6 a7
  invFun := mkF8 a0 a1 a2 a3 a4 a5 a6 a7
  left_inv := h
  right_inv := h

def t0_p : Equiv.Perm (Fin 8) := mkInv8 7 3 5 1 6 2 4 0 (by intro i; fin_cases i <;> rfl)
def t1_p : Equiv.Perm (Fin 8) := mkInv8 7 3 6 1 5 4 2 0 (by intro i; fin_cases i <;> rfl)
def t2_p : Equiv.Perm (Fin 8) := mkInv8 7 5 3 2 6 1 4 0 (by intro i; fin_cases i <;> rfl)
def t3_p : Equiv.Perm (Fin 8) := mkInv8 7 5 6 4 3 1 2 0 (by intro i; fin_cases i <;> rfl)
def t4_p : Equiv.Perm (Fin 8) := mkInv8 7 6 3 2 5 4 1 0 (by intro i; fin_cases i <;> rfl)
def t5_p : Equiv.Perm (Fin 8) := mkInv8 7 6 5 4 3 2 1 0 (by intro i; fin_cases i <;> rfl)

/-- The concrete model of `PSL₂(7)` as a subgroup of `Equiv.Perm (Fin 8)`. -/
def PSL2_7_Model : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure ({x_p, y_p, t0_p} : Set (Equiv.Perm (Fin 8)))

lemma t3_eq_conj : t3_p = y_p * t0_p * y2_p := by
  apply Equiv.ext; intro i; fin_cases i <;> rfl

lemma t4_eq_conj : t4_p = y2_p * t0_p * y_p := by
  apply Equiv.ext; intro i; fin_cases i <;> rfl

lemma t0_from_t3 : t0_p = y2_p * t3_p * y_p := by
  apply Equiv.ext; intro i; fin_cases i <;> rfl

lemma t0_from_t4 : t0_p = y_p * t4_p * y2_p := by
  apply Equiv.ext; intro i; fin_cases i <;> rfl

lemma closure_t3_eq_model :
    Subgroup.closure ({x_p, y_p, t3_p} : Set (Equiv.Perm (Fin 8))) = PSL2_7_Model := by
  have hy2 : ∀ H : Subgroup (Equiv.Perm (Fin 8)), y_p ∈ H → y2_p ∈ H := fun H hy => by
    rw [← y_p_sq]; exact H.pow_mem hy 2
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [t3_eq_conj]
      exact PSL2_7_Model.mul_mem
        (PSL2_7_Model.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
        (hy2 PSL2_7_Model (Subgroup.subset_closure (by simp)))
  · unfold PSL2_7_Model
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [t0_from_t3]
      let H := Subgroup.closure ({x_p, y_p, t3_p} : Set (Equiv.Perm (Fin 8)))
      exact H.mul_mem (H.mul_mem (hy2 H (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))

lemma closure_t4_eq_model :
    Subgroup.closure ({x_p, y_p, t4_p} : Set (Equiv.Perm (Fin 8))) = PSL2_7_Model := by
  have hy2 : ∀ H : Subgroup (Equiv.Perm (Fin 8)), y_p ∈ H → y2_p ∈ H := fun H hy => by
    rw [← y_p_sq]; exact H.pow_mem hy 2
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [t4_eq_conj]
      exact PSL2_7_Model.mul_mem
        (PSL2_7_Model.mul_mem (hy2 PSL2_7_Model (Subgroup.subset_closure (by simp)))
          (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))
  · unfold PSL2_7_Model
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [t0_from_t4]
      let H := Subgroup.closure ({x_p, y_p, t4_p} : Set (Equiv.Perm (Fin 8)))
      exact H.mul_mem (H.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) (hy2 H (Subgroup.subset_closure (by simp)))

/-- Sign of a product of three swaps of distinct pairs is `-1`, hence not `1`. -/
lemma sign_three_swaps_ne_one {a b c d e f : Fin 8}
    (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f) :
    Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d * Equiv.swap e f) ≠ 1 := by
  rw [map_mul, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd,
    Equiv.Perm.sign_swap hef]
  decide

/-- Classification of even involutions `p ∈ S₈` with `p 7 ≠ 7` normalizing `⟨y_p⟩`. -/
lemma classify_involution (p : Equiv.Perm (Fin 8))
    (hp2 : p * p = 1) (hsign : Equiv.Perm.sign p = 1) (h7 : p 7 ≠ 7)
    (hnorm : p * y_p * p = y_p ∨ p * y_p * p = y_p ^ 2) :
    p = t0_p ∨ p = t1_p ∨ p = t2_p ∨ p = t3_p ∨ p = t4_p ∨ p = t5_p := by
  have hpp : ∀ i : Fin 8, p (p i) = i := fun i => by
    change (p * p) i = (1 : Equiv.Perm (Fin 8)) i
    rw [hp2]
  -- Step 1: `p 7 = 0` and `p 0 = 7`
  have hp7_eq0 : p 7 = 0 := by
    rcases hnorm with hA | hB
    · have h1 : (p * y_p * p) (p 7) = y_p (p 7) := congrArg (fun g : Equiv.Perm (Fin 8) => g (p 7)) hA
      change p (y_p (p (p 7))) = y_p (p 7) at h1
      rw [hpp 7, show y_p 7 = 7 from rfl] at h1
      rcases hk : p 7 with ⟨k, hk_lt⟩
      interval_cases k
      · rfl
      · have hk' : p 7 = 1 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 2 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 3 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 4 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 5 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 6 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · exact absurd hk h7
    · rw [y_p_sq] at hB
      have h1 : (p * y_p * p) (p 7) = y2_p (p 7) := congrArg (fun g : Equiv.Perm (Fin 8) => g (p 7)) hB
      change p (y_p (p (p 7))) = y2_p (p 7) at h1
      rw [hpp 7, show y_p 7 = 7 from rfl] at h1
      rcases hk : p 7 with ⟨k, hk_lt⟩
      interval_cases k
      · rfl
      · have hk' : p 7 = 1 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 2 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 3 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 4 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 5 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · have hk' : p 7 = 6 := hk; rw [hk'] at h1; exact absurd h1 (by decide)
      · exact absurd hk h7
  have hp0_eq7 : p 0 = 7 := by rw [← hp7_eq0, hpp 7]
  -- Step 2: Analyze Case A (`p * y_p * p = y_p`) and Case B (`p * y_p * p = y2_p`)
  rcases hnorm with hA | hB
  · have hcomm : ∀ i : Fin 8, p (y_p i) = y_p (p i) := fun i => by
      have h1 : (p * y_p * p) (p i) = y_p (p i) := congrArg (fun g : Equiv.Perm (Fin 8) => g (p i)) hA
      change p (y_p (p (p i))) = y_p (p i) at h1
      rwa [hpp i] at h1
    have hp2_val : p 2 = y_p (p 1) := hcomm 1
    have hp4_val : p 4 = y_p (y_p (p 1)) := (hcomm 2).trans (congrArg y_p hp2_val)
    have hp6_val : p 6 = y_p (p 3) := hcomm 3
    have hp5_val : p 5 = y_p (y_p (p 3)) := (hcomm 6).trans (congrArg y_p hp6_val)
    rcases ha : p 1 with ⟨a, ha_lt⟩
    interval_cases a
    · -- p 1 = 0 => p 0 = 1, contradicts p 0 = 7
      have h := hpp 1; rw [ha] at h; change p 0 = 1 at h; rw [hp0_eq7] at h; exact absurd h (by decide)
    · -- p 1 = 1 => p 2 = 2, p 4 = 4
      have hp1 : p 1 = 1 := ha
      have hp2' : p 2 = 2 := hp2_val.trans (by rw [hp1]; rfl)
      have hp4' : p 4 = 4 := hp4_val.trans (by rw [hp1]; rfl)
      rcases hb : p 3 with ⟨b, hb_lt⟩
      interval_cases b
      · have h := p.injective (hb.trans hp7_eq0.symm); exact absurd h (by decide)
      · have h := p.injective (hb.trans hp1.symm); exact absurd h (by decide)
      · have h := p.injective (hb.trans hp2'.symm); exact absurd h (by decide)
      · -- p = swap 0 7, sign = -1
        have hp3 : p 3 = 3 := hb
        have hp6' : p 6 = 6 := hp6_val.trans (by rw [hp3]; rfl)
        have hp5' : p 5 = 5 := hp5_val.trans (by rw [hp3]; rfl)
        have hp_eq : p = Equiv.swap 0 7 := by
          apply Equiv.ext; intro i
          fin_cases i
          · exact hp0_eq7
          · exact hp1
          · exact hp2'
          · exact hp3
          · exact hp4'
          · exact hp5'
          · exact hp6'
          · exact hp7_eq0
        rw [hp_eq, Equiv.Perm.sign_swap (by decide)] at hsign
        exact absurd hsign (by decide)
      · have h := p.injective (hb.trans hp4'.symm); exact absurd h (by decide)
      · -- p 3 = 5 => p 5 = y_p (y_p 5) = 6 => p (p 3) = 6 ≠ 3
        have hp5' : p 5 = 6 := hp5_val.trans (by rw [hb]; rfl)
        have h := hpp 3; rw [hb] at h; change p 5 = 3 at h; rw [hp5'] at h; exact absurd h (by decide)
      · -- p 3 = 6 => p 6 = y_p 6 = 5 => p (p 3) = 5 ≠ 3
        have hp6' : p 6 = 5 := hp6_val.trans (by rw [hb]; rfl)
        have h := hpp 3; rw [hb] at h; change p 6 = 3 at h; rw [hp6'] at h; exact absurd h (by decide)
      · have h := p.injective (hb.trans hp0_eq7.symm); exact absurd h (by decide)
    · -- p 1 = 2 => p 2 = 4 => p (p 1) = 4 ≠ 1
      have hp2' : p 2 = 4 := hp2_val.trans (by rw [ha]; rfl)
      have h := hpp 1; rw [ha] at h; change p 2 = 1 at h; rw [hp2'] at h; exact absurd h (by decide)
    · -- p 1 = 3 => p 3 = 1 => p = t1_p
      have hp1 : p 1 = 3 := ha
      have hp3 : p 3 = 1 := by have h := hpp 1; rwa [hp1] at h
      have hp2' : p 2 = 6 := hp2_val.trans (by rw [hp1]; rfl)
      have hp4' : p 4 = 5 := hp4_val.trans (by rw [hp1]; rfl)
      have hp6' : p 6 = 2 := hp6_val.trans (by rw [hp3]; rfl)
      have hp5' : p 5 = 4 := hp5_val.trans (by rw [hp3]; rfl)
      right; left
      apply Equiv.ext; intro i
      fin_cases i
      · exact hp0_eq7
      · exact hp1
      · exact hp2'
      · exact hp3
      · exact hp4'
      · exact hp5'
      · exact hp6'
      · exact hp7_eq0
    · -- p 1 = 4 => p 4 = 2 => p (p 1) = 2 ≠ 1
      have hp4' : p 4 = 2 := hp4_val.trans (by rw [ha]; rfl)
      have h := hpp 1; rw [ha] at h; change p 4 = 1 at h; rw [hp4'] at h; exact absurd h (by decide)
    · -- p 1 = 5 => p 2 = 3 => p 3 = 2 => p = t2_p
      have hp1 : p 1 = 5 := ha
      have hp2' : p 2 = 3 := hp2_val.trans (by rw [hp1]; rfl)
      have hp4' : p 4 = 6 := hp4_val.trans (by rw [hp1]; rfl)
      have hp3 : p 3 = 2 := by have h := hpp 2; rwa [hp2'] at h
      have hp6' : p 6 = 4 := hp6_val.trans (by rw [hp3]; rfl)
      have hp5' : p 5 = 1 := hp5_val.trans (by rw [hp3]; rfl)
      right; right; left
      apply Equiv.ext; intro i
      fin_cases i
      · exact hp0_eq7
      · exact hp1
      · exact hp2'
      · exact hp3
      · exact hp4'
      · exact hp5'
      · exact hp6'
      · exact hp7_eq0
    · -- p 1 = 6 => p 4 = 3 => p 3 = 4 => p = t5_p
      have hp1 : p 1 = 6 := ha
      have hp2' : p 2 = 5 := hp2_val.trans (by rw [hp1]; rfl)
      have hp4' : p 4 = 3 := hp4_val.trans (by rw [hp1]; rfl)
      have hp3 : p 3 = 4 := by have h := hpp 4; rwa [hp4'] at h
      have hp6' : p 6 = 1 := hp6_val.trans (by rw [hp3]; rfl)
      have hp5' : p 5 = 2 := hp5_val.trans (by rw [hp3]; rfl)
      right; right; right; right; right
      apply Equiv.ext; intro i
      fin_cases i
      · exact hp0_eq7
      · exact hp1
      · exact hp2'
      · exact hp3
      · exact hp4'
      · exact hp5'
      · exact hp6'
      · exact hp7_eq0
    · have h := p.injective (ha.trans hp0_eq7.symm); exact absurd h (by decide)
  · -- Case B: `p * y_p * p = y2_p`
    rw [y_p_sq] at hB
    have hinv : ∀ i : Fin 8, p (y_p i) = y2_p (p i) := fun i => by
      have h1 : (p * y_p * p) (p i) = y2_p (p i) := congrArg (fun g : Equiv.Perm (Fin 8) => g (p i)) hB
      change p (y_p (p (p i))) = y2_p (p i) at h1
      rwa [hpp i] at h1
    have hp2_val : p 2 = y2_p (p 1) := hinv 1
    have hp4_val : p 4 = y2_p (y2_p (p 1)) := (hinv 2).trans (congrArg y2_p hp2_val)
    have hp6_val : p 6 = y2_p (p 3) := hinv 3
    have hp5_val : p 5 = y2_p (y2_p (p 3)) := (hinv 6).trans (congrArg y2_p hp6_val)
    -- Helper to refute any `p` with `p 1 ∈ {1, 2, 4}` via `sign = -1`
    have hrefute_124 : p 1 = 1 ∨ p 1 = 2 ∨ p 1 = 4 → False := by
      intro h124
      -- First show `p 3 ∈ {3, 5, 6}`
      have hb_356 : p 3 = 3 ∨ p 3 = 5 ∨ p 3 = 6 := by
        have h124_set : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 4 → p j = 1 ∨ p j = 2 ∨ p j = 4 := by
          rcases h124 with hp1 | hp1 | hp1
          · have hp2' : p 2 = 4 := hp2_val.trans (by rw [hp1]; rfl)
            have hp4' : p 4 = 2 := hp4_val.trans (by rw [hp1]; rfl)
            rintro j (rfl | rfl | rfl) <;> simp [hp1, hp2', hp4']
          · have hp2' : p 2 = 1 := hp2_val.trans (by rw [hp1]; rfl)
            have hp4' : p 4 = 4 := hp4_val.trans (by rw [hp1]; rfl)
            rintro j (rfl | rfl | rfl) <;> simp [hp1, hp2', hp4']
          · have hp2' : p 2 = 2 := hp2_val.trans (by rw [hp1]; rfl)
            have hp4' : p 4 = 1 := hp4_val.trans (by rw [hp1]; rfl)
            rintro j (rfl | rfl | rfl) <;> simp [hp1, hp2', hp4']
        rcases hb : p 3 with ⟨b, hb_lt⟩
        interval_cases b
        · exfalso; exact absurd (p.injective (hb.trans hp7_eq0.symm)) (by decide)
        · exfalso; have hb' : p 3 = 1 := hb; have h := hpp 3; rw [hb'] at h
          rcases h124_set 1 (Or.inl rfl) with e | e | e <;> (rw [e] at h; exact absurd h (by decide))
        · exfalso; have hb' : p 3 = 2 := hb; have h := hpp 3; rw [hb'] at h
          rcases h124_set 2 (Or.inr (Or.inl rfl)) with e | e | e <;> (rw [e] at h; exact absurd h (by decide))
        · exact Or.inl rfl
        · exfalso; have hb' : p 3 = 4 := hb; have h := hpp 3; rw [hb'] at h
          rcases h124_set 4 (Or.inr (Or.inr rfl)) with e | e | e <;> (rw [e] at h; exact absurd h (by decide))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exfalso; exact absurd (p.injective (hb.trans hp0_eq7.symm)) (by decide)
      -- Now each of the 3 × 3 = 9 combinations is a product of 3 disjoint swaps, so sign = -1!
      rcases h124 with hp1 | hp1 | hp1 <;> rcases hb_356 with hp3 | hp3 | hp3
      · have hp_eq : p = Equiv.swap 0 7 * Equiv.swap 2 4 * Equiv.swap 5 6 := by
          apply Equiv.ext; intro i
          have hp2' : p 2 = 4 := hp2_val.trans (by rw [hp1]; rfl)
          have hp4' : p 4 = 2 := hp4_val.trans (by rw [hp1]; rfl)
          have hp6' : p 6 = 5 := hp6_val.trans (by rw [hp3]; rfl)
          have hp5' : p 5 = 6 := hp5_val.trans (by rw [hp3]; rfl)
          fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hp0_eq7, hp1, hp2', hp3, hp4', hp5', hp6', hp7_eq0]
        exact sign_three_swaps_ne_one (by decide) (by decide) (by decide) (hp_eq ▸ hsign)
      · have hp_eq : p = Equiv.swap 0 7 * Equiv.swap 2 4 * Equiv.swap 3 5 := by
          apply Equiv.ext; intro i
          have hp2' : p 2 = 4 := hp2_val.trans (by rw [hp1]; rfl)
          have hp4' : p 4 = 2 := hp4_val.trans (by rw [hp1]; rfl)
          have hp6' : p 6 = 6 := hp6_val.trans (by rw [hp3]; rfl)
          have hp5' : p 5 = 3 := hp5_val.trans (by rw [hp3]; rfl)
          fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hp0_eq7, hp1, hp2', hp3, hp4', hp5', hp6', hp7_eq0]
        exact sign_three_swaps_ne_one (by decide) (by decide) (by decide) (hp_eq ▸ hsign)
      · have hp_eq : p = Equiv.swap 0 7 * Equiv.swap 2 4 * Equiv.swap 3 6 := by
          apply Equiv.ext; intro i
          have hp2' : p 2 = 4 := hp2_val.trans (by rw [hp1]; rfl)
          have hp4' : p 4 = 2 := hp4_val.trans (by rw [hp1]; rfl)
          have hp6' : p 6 = 3 := hp6_val.trans (by rw [hp3]; rfl)
          have hp5' : p 5 = 5 := hp5_val.trans (by rw [hp3]; rfl)
          fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hp0_eq7, hp1, hp2', hp3, hp4', hp5', hp6', hp7_eq0]
        exact sign_three_swaps_ne_one (by decide) (by decide) (by decide) (hp_eq ▸ hsign)
      · have hp_eq : p = Equiv.swap 0 7 * Equiv.swap 1 2 * Equiv.swap 5 6 := by
          apply Equiv.ext; intro i
          have hp2' : p 2 = 1 := hp2_val.trans (by rw [hp1]; rfl)
          have hp4' : p 4 = 4 := hp4_val.trans (by rw [hp1]; rfl)
          have hp6' : p 6 = 5 := hp6_val.trans (by rw [hp3]; rfl)
          have hp5' : p 5 = 6 := hp5_val.trans (by rw [hp3]; rfl)
          fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hp0_eq7, hp1, hp2', hp3, hp4', hp5', hp6', hp7_eq0]
        exact sign_three_swaps_ne_one (by decide) (by decide) (by decide) (hp_eq ▸ hsign)
      · have hp_eq : p = Equiv.swap 0 7 * Equiv.swap 1 2 * Equiv.swap 3 5 := by
          apply Equiv.ext; intro i
          have hp2' : p 2 = 1 := hp2_val.trans (by rw [hp1]; rfl)
          have hp4' : p 4 = 4 := hp4_val.trans (by rw [hp1]; rfl)
          have hp6' : p 6 = 6 := hp6_val.trans (by rw [hp3]; rfl)
          have hp5' : p 5 = 3 := hp5_val.trans (by rw [hp3]; rfl)
          fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hp0_eq7, hp1, hp2', hp3, hp4', hp5', hp6', hp7_eq0]
        exact sign_three_swaps_ne_one (by decide) (by decide) (by decide) (hp_eq ▸ hsign)
      · have hp_eq : p = Equiv.swap 0 7 * Equiv.swap 1 2 * Equiv.swap 3 6 := by
          apply Equiv.ext; intro i
          have hp2' : p 2 = 1 := hp2_val.trans (by rw [hp1]; rfl)
          have hp4' : p 4 = 4 := hp4_val.trans (by rw [hp1]; rfl)
          have hp6' : p 6 = 3 := hp6_val.trans (by rw [hp3]; rfl)
          have hp5' : p 5 = 5 := hp5_val.trans (by rw [hp3]; rfl)
          fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hp0_eq7, hp1, hp2', hp3, hp4', hp5', hp6', hp7_eq0]
        exact sign_three_swaps_ne_one (by decide) (by decide) (by decide) (hp_eq ▸ hsign)
      · have hp_eq : p = Equiv.swap 0 7 * Equiv.swap 1 4 * Equiv.swap 5 6 := by
          apply Equiv.ext; intro i
          have hp2' : p 2 = 2 := hp2_val.trans (by rw [hp1]; rfl)
          have hp4' : p 4 = 1 := hp4_val.trans (by rw [hp1]; rfl)
          have hp6' : p 6 = 5 := hp6_val.trans (by rw [hp3]; rfl)
          have hp5' : p 5 = 6 := hp5_val.trans (by rw [hp3]; rfl)
          fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hp0_eq7, hp1, hp2', hp3, hp4', hp5', hp6', hp7_eq0]
        exact sign_three_swaps_ne_one (by decide) (by decide) (by decide) (hp_eq ▸ hsign)
      · have hp_eq : p = Equiv.swap 0 7 * Equiv.swap 1 4 * Equiv.swap 3 5 := by
          apply Equiv.ext; intro i
          have hp2' : p 2 = 2 := hp2_val.trans (by rw [hp1]; rfl)
          have hp4' : p 4 = 1 := hp4_val.trans (by rw [hp1]; rfl)
          have hp6' : p 6 = 6 := hp6_val.trans (by rw [hp3]; rfl)
          have hp5' : p 5 = 3 := hp5_val.trans (by rw [hp3]; rfl)
          fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hp0_eq7, hp1, hp2', hp3, hp4', hp5', hp6', hp7_eq0]
        exact sign_three_swaps_ne_one (by decide) (by decide) (by decide) (hp_eq ▸ hsign)
      · have hp_eq : p = Equiv.swap 0 7 * Equiv.swap 1 4 * Equiv.swap 3 6 := by
          apply Equiv.ext; intro i
          have hp2' : p 2 = 2 := hp2_val.trans (by rw [hp1]; rfl)
          have hp4' : p 4 = 1 := hp4_val.trans (by rw [hp1]; rfl)
          have hp6' : p 6 = 3 := hp6_val.trans (by rw [hp3]; rfl)
          have hp5' : p 5 = 5 := hp5_val.trans (by rw [hp3]; rfl)
          fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hp0_eq7, hp1, hp2', hp3, hp4', hp5', hp6', hp7_eq0]
        exact sign_three_swaps_ne_one (by decide) (by decide) (by decide) (hp_eq ▸ hsign)
    rcases ha : p 1 with ⟨a, ha_lt⟩
    interval_cases a
    · exfalso; exact absurd (p.injective (ha.trans hp7_eq0.symm)) (by decide)
    · exfalso; exact hrefute_124 (Or.inl ha)
    · exfalso; exact hrefute_124 (Or.inr (Or.inl ha))
    · -- p 1 = 3 => p 3 = 1 => p = t0_p
      have hp1 : p 1 = 3 := ha
      have hp3 : p 3 = 1 := by have h := hpp 1; rwa [hp1] at h
      have hp2' : p 2 = 5 := hp2_val.trans (by rw [hp1]; rfl)
      have hp4' : p 4 = 6 := hp4_val.trans (by rw [hp1]; rfl)
      have hp6' : p 6 = 4 := hp6_val.trans (by rw [hp3]; rfl)
      have hp5' : p 5 = 2 := hp5_val.trans (by rw [hp3]; rfl)
      left
      apply Equiv.ext; intro i
      fin_cases i
      · exact hp0_eq7
      · exact hp1
      · exact hp2'
      · exact hp3
      · exact hp4'
      · exact hp5'
      · exact hp6'
      · exact hp7_eq0
    · exfalso; exact hrefute_124 (Or.inr (Or.inr ha))
    · -- p 1 = 5 => p 4 = 3 => p 3 = 4 => p = t3_p
      have hp1 : p 1 = 5 := ha
      have hp2' : p 2 = 6 := hp2_val.trans (by rw [hp1]; rfl)
      have hp4' : p 4 = 3 := hp4_val.trans (by rw [hp1]; rfl)
      have hp3 : p 3 = 4 := by have h := hpp 4; rwa [hp4'] at h
      have hp6' : p 6 = 2 := hp6_val.trans (by rw [hp3]; rfl)
      have hp5' : p 5 = 1 := hp5_val.trans (by rw [hp3]; rfl)
      right; right; right; left
      apply Equiv.ext; intro i
      fin_cases i
      · exact hp0_eq7
      · exact hp1
      · exact hp2'
      · exact hp3
      · exact hp4'
      · exact hp5'
      · exact hp6'
      · exact hp7_eq0
    · -- p 1 = 6 => p 2 = 3 => p 3 = 2 => p = t4_p
      have hp1 : p 1 = 6 := ha
      have hp2' : p 2 = 3 := hp2_val.trans (by rw [hp1]; rfl)
      have hp4' : p 4 = 5 := hp4_val.trans (by rw [hp1]; rfl)
      have hp3 : p 3 = 2 := by have h := hpp 2; rwa [hp2'] at h
      have hp6' : p 6 = 1 := hp6_val.trans (by rw [hp3]; rfl)
      have hp5' : p 5 = 4 := hp5_val.trans (by rw [hp3]; rfl)
      right; right; right; right; left
      apply Equiv.ext; intro i
      fin_cases i
      · exact hp0_eq7
      · exact hp1
      · exact hp2'
      · exact hp3
      · exact hp4'
      · exact hp5'
      · exact hp6'
      · exact hp7_eq0
    · exfalso; exact absurd (p.injective (ha.trans hp0_eq7.symm)) (by decide)

/-! ### Elimination of `t1_p`, `t2_p`, and `t5_p` -/

def v1_fam : Fin 8 → Equiv.Perm (Fin 8)
  | 0 => mkInv8 0 1 2 3 4 5 6 7 (by intro i; fin_cases i <;> rfl)
  | 1 => mkInv8 1 0 5 7 6 2 4 3 (by intro i; fin_cases i <;> rfl)
  | 2 => mkInv8 2 5 0 4 3 1 7 6 (by intro i; fin_cases i <;> rfl)
  | 3 => mkInv8 3 7 4 0 2 6 5 1 (by intro i; fin_cases i <;> rfl)
  | 4 => mkInv8 4 6 3 2 0 7 1 5 (by intro i; fin_cases i <;> rfl)
  | 5 => mkInv8 5 2 1 6 7 0 3 4 (by intro i; fin_cases i <;> rfl)
  | 6 => mkInv8 6 4 7 5 1 3 0 2 (by intro i; fin_cases i <;> rfl)
  | 7 => mkInv8 7 3 6 1 5 4 2 0 (by intro i; fin_cases i <;> rfl)

def v2_fam : Fin 8 → Equiv.Perm (Fin 8)
  | 0 => mkInv8 0 1 2 3 4 5 6 7 (by intro i; fin_cases i <;> rfl)
  | 1 => mkInv8 1 0 4 6 2 7 3 5 (by intro i; fin_cases i <;> rfl)
  | 2 => mkInv8 2 4 0 7 1 6 5 3 (by intro i; fin_cases i <;> rfl)
  | 3 => mkInv8 3 6 7 0 5 4 1 2 (by intro i; fin_cases i <;> rfl)
  | 4 => mkInv8 4 2 1 5 0 3 7 6 (by intro i; fin_cases i <;> rfl)
  | 5 => mkInv8 5 7 6 4 3 0 2 1 (by intro i; fin_cases i <;> rfl)
  | 6 => mkInv8 6 3 5 1 7 2 0 4 (by intro i; fin_cases i <;> rfl)
  | 7 => mkInv8 7 5 3 2 6 1 4 0 (by intro i; fin_cases i <;> rfl)

def V1_sub : Subgroup (Equiv.Perm (Fin 8)) where
  carrier := Set.range v1_fam
  one_mem' := ⟨0, by apply Equiv.ext; intro i; fin_cases i <;> rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨v1_fam a b, ?_⟩
    apply Equiv.ext; intro i; fin_cases a <;> fin_cases b <;> fin_cases i <;> rfl
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl

def V2_sub : Subgroup (Equiv.Perm (Fin 8)) where
  carrier := Set.range v2_fam
  one_mem' := ⟨0, by apply Equiv.ext; intro i; fin_cases i <;> rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨v2_fam a b, ?_⟩
    apply Equiv.ext; intro i; fin_cases a <;> fin_cases b <;> fin_cases i <;> rfl
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl

lemma conj_mem_V1 (g : Equiv.Perm (Fin 8))
    (hg : g = x_p ∨ g = y_p ∨ g = t1_p) (v : Equiv.Perm (Fin 8)) (hv : v ∈ V1_sub) :
    g * v * g⁻¹ ∈ V1_sub ∧ g⁻¹ * v * g ∈ V1_sub := by
  obtain ⟨a, rfl⟩ := hv
  rcases hg with rfl | rfl | rfl
  · exact ⟨⟨(x_p * v1_fam a * x_p⁻¹) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩,
           ⟨(x_p⁻¹ * v1_fam a * x_p) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩⟩
  · exact ⟨⟨(y_p * v1_fam a * y_p⁻¹) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩,
           ⟨(y_p⁻¹ * v1_fam a * y_p) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩⟩
  · exact ⟨⟨(t1_p * v1_fam a * t1_p⁻¹) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩,
           ⟨(t1_p⁻¹ * v1_fam a * t1_p) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩⟩

lemma conj_mem_V2 (g : Equiv.Perm (Fin 8))
    (hg : g = x_p ∨ g = y_p ∨ g = t2_p) (v : Equiv.Perm (Fin 8)) (hv : v ∈ V2_sub) :
    g * v * g⁻¹ ∈ V2_sub ∧ g⁻¹ * v * g ∈ V2_sub := by
  obtain ⟨a, rfl⟩ := hv
  rcases hg with rfl | rfl | rfl
  · exact ⟨⟨(x_p * v2_fam a * x_p⁻¹) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩,
           ⟨(x_p⁻¹ * v2_fam a * x_p) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩⟩
  · exact ⟨⟨(y_p * v2_fam a * y_p⁻¹) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩,
           ⟨(y_p⁻¹ * v2_fam a * y_p) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩⟩
  · exact ⟨⟨(t2_p * v2_fam a * t2_p⁻¹) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩,
           ⟨(t2_p⁻¹ * v2_fam a * t2_p) 0, by apply Equiv.ext; intro i; fin_cases a <;> fin_cases i <;> rfl⟩⟩

lemma normal_comap_of_closure_conj {S : Type*} [Group S] {x y t : S}
    (hgen : Subgroup.closure ({x, y, t} : Set S) = ⊤)
    (φ : S →* Equiv.Perm (Fin 8)) (V : Subgroup (Equiv.Perm (Fin 8)))
    (hconj : ∀ g : Equiv.Perm (Fin 8), (g = φ x ∨ g = φ y ∨ g = φ t) →
      ∀ v ∈ V, g * v * g⁻¹ ∈ V ∧ g⁻¹ * v * g ∈ V) :
    (V.comap φ).Normal := by
  let N : Subgroup S := V.comap φ
  let M : Subgroup S := Subgroup.normalizer (N : Set S)
  have hle : ({x, y, t} : Set S) ⊆ (M : Set S) := by
    rintro u (hu | hu | hu)
    · rw [hu, SetLike.mem_coe, Subgroup.mem_normalizer_iff]
      intro z; constructor
      · intro hz
        rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
        exact (hconj (φ x) (Or.inl rfl) (φ z) hz).1
      · intro hz
        rw [Subgroup.mem_comap, map_mul, map_mul, map_inv] at hz
        have h := (hconj (φ x) (Or.inl rfl) (φ x * φ z * (φ x)⁻¹) hz).2
        rw [Subgroup.mem_comap]
        simpa [mul_assoc] using h
    · rw [hu, SetLike.mem_coe, Subgroup.mem_normalizer_iff]
      intro z; constructor
      · intro hz
        rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
        exact (hconj (φ y) (Or.inr (Or.inl rfl)) (φ z) hz).1
      · intro hz
        rw [Subgroup.mem_comap, map_mul, map_mul, map_inv] at hz
        have h := (hconj (φ y) (Or.inr (Or.inl rfl)) (φ y * φ z * (φ y)⁻¹) hz).2
        rw [Subgroup.mem_comap]
        simpa [mul_assoc] using h
    · rw [hu, SetLike.mem_coe, Subgroup.mem_normalizer_iff]
      intro z; constructor
      · intro hz
        rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
        exact (hconj (φ t) (Or.inr (Or.inr rfl)) (φ z) hz).1
      · intro hz
        rw [Subgroup.mem_comap, map_mul, map_mul, map_inv] at hz
        have h := (hconj (φ t) (Or.inr (Or.inr rfl)) (φ t * φ z * (φ t)⁻¹) hz).2
        rw [Subgroup.mem_comap]
        simpa [mul_assoc] using h
  have hcl : Subgroup.closure ({x, y, t} : Set S) ≤ M := (Subgroup.closure_le M).mpr hle
  have hM_top : M = ⊤ := eq_top_iff.mpr (hgen ▸ hcl)
  exact Subgroup.normalizer_eq_top_iff.mp hM_top

def w5_p : Equiv.Perm (Fin 8) where
  toFun := mkF8 6 1 4 2 0 5 3 7
  invFun := mkF8 4 1 3 6 2 5 0 7
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

lemma w5_eq_prod : x_p * y_p * t5_p * x_p * t5_p * x_p * t5_p = w5_p := by
  apply Equiv.ext; intro i; fin_cases i <;> rfl

lemma w5_pow_five : w5_p ^ 5 = 1 := by
  have h2 : w5_p ^ 2 = w5_p * w5_p := sq w5_p
  have h3 : w5_p ^ 3 = w5_p ^ 2 * w5_p := pow_succ w5_p 2
  have h4 : w5_p ^ 4 = w5_p ^ 3 * w5_p := pow_succ w5_p 3
  have h5 : w5_p ^ 5 = w5_p ^ 4 * w5_p := pow_succ w5_p 4
  rw [h5, h4, h3, h2]
  apply Equiv.ext; intro i; fin_cases i <;> rfl

lemma w5_ne_one : w5_p ≠ 1 := by
  intro h
  have h0 : w5_p 0 = (1 : Equiv.Perm (Fin 8)) 0 := congrArg (fun g : Equiv.Perm (Fin 8) => g 0) h
  exact absurd h0 (by decide)

/-! ### Main Theorem: Every Simple Group of Order `168` Is Isomorphic to `PSL2_7_Model` -/

theorem iso_psl2_7_model (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 168) :
    Nonempty (S ≃* PSL2_7_Model) := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Finite (Sylow 7 S) := finite_sylow S 7
  let P7 : Sylow 7 S := Classical.arbitrary (Sylow 7 S)
  have hP7_card : Nat.card P7 = 7 :=
    sylow_card_of_eq_pow_mul 7 1 24 (by decide) (by decide) (by decide) hcard P7
  have hP7_idx : P7.toSubgroup.index = 24 := by
    have hm := P7.toSubgroup.index_mul_card
    change P7.toSubgroup.index * Nat.card P7 = Nat.card S at hm
    rw [hP7_card, hcard] at hm; omega
  -- Step 1: `n_7 = 8` and `|N7| = 21`
  have hn7_ge2 : 2 ≤ Nat.card (Sylow 7 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hn7_dvd : Nat.card (Sylow 7 S) ∣ 24 := hP7_idx ▸ Sylow.card_dvd_index P7
  have hn7_mod : Nat.card (Sylow 7 S) % 7 = 1 := card_sylow_modEq_one 7 S
  have hn7_eq8 : Nat.card (Sylow 7 S) = 8 := by
    have hle : Nat.card (Sylow 7 S) ≤ 24 := Nat.le_of_dvd (by decide) hn7_dvd
    set c := Nat.card (Sylow 7 S)
    interval_cases c <;> omega
  let N7 : Subgroup S := Subgroup.normalizer (P7 : Set S)
  have hN7_idx : N7.index = 8 := (Sylow.card_eq_index_normalizer P7).symm.trans hn7_eq8
  have hN7_card : Nat.card N7 = 21 := by
    have hm := N7.index_mul_card
    rw [hN7_idx, hcard] at hm; omega
  have hN7_ne_top : N7 ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hN7_idx; omega
  -- Step 2: By Burnside transfer, `¬ (N7 ≤ centralizer P7)`
  have hN7_not_cent : ¬ (N7 ≤ Subgroup.centralizer (P7 : Set S)) := by
    intro hNP
    let _ : P7.toSubgroup.FiniteIndex := inferInstance
    let K := (MonoidHom.transferSylow P7 hNP).ker
    have hcomp : K.IsComplement' P7 := MonoidHom.ker_transferSylow_isComplement' P7 hNP
    have hK_idx : K.index = 7 := hcomp.symm.index_eq_card.trans hP7_card
    have hK_ne_top : K ≠ ⊤ := by
      intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
    have hK_bot : K = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
    have hm := K.index_mul_card
    rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one, hcard] at hm
    omega
  -- Step 3: Generator `x` of `P7` (`orderOf x = 7`) and Sylow 3-subgroup `P3 ≤ N7` (`|P3| = 3`)
  obtain ⟨x₀, hx₀_gen⟩ := (isCyclic_of_prime_card hP7_card).exists_generator
  let x : S := x₀.1
  have hx_mem_P7 : x ∈ P7.toSubgroup := x₀.2
  have hzpow_x : Subgroup.zpowers x = P7.toSubgroup := by
    apply le_antisymm (Subgroup.zpowers_le.mpr hx_mem_P7)
    intro z hz; obtain ⟨n, hn⟩ := hx₀_gen ⟨z, hz⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hord_x : orderOf x = 7 := by
    rw [← Nat.card_zpowers, hzpow_x]; exact hP7_card
  have hx_pow7 : x ^ 7 = 1 := hord_x ▸ pow_orderOf_eq_one x
  have hx_mem_N7 : x ∈ N7 := P7.le_normalizer hx_mem_P7
  let _ : Finite (Sylow 3 N7) := finite_sylow N7 3
  let P3_N7 : Sylow 3 N7 := Classical.arbitrary (Sylow 3 N7)
  have hP3_N7_card : Nat.card P3_N7 = 3 :=
    sylow_card_of_eq_pow_mul 3 1 7 (by decide) (by decide) (by decide) hN7_card P3_N7
  let P3 : Subgroup S := P3_N7.toSubgroup.map N7.subtype
  have hP3_le_N7 : P3 ≤ N7 := by
    rintro z ⟨u, _, rfl⟩; exact u.2
  have hP3_card : Nat.card P3 = 3 := by
    have heq : Nat.card P3 = Nat.card P3_N7.toSubgroup :=
      Subgroup.card_map_of_injective N7.subtype_injective
    exact heq.trans hP3_N7_card
  obtain ⟨y₀, hy₀_gen⟩ := (isCyclic_of_prime_card hP3_card).exists_generator
  have hzpow_y₀ : Subgroup.zpowers y₀.1 = P3 := by
    apply le_antisymm (Subgroup.zpowers_le.mpr y₀.2)
    intro z hz; obtain ⟨n, hn⟩ := hy₀_gen ⟨z, hz⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hord_y₀ : orderOf y₀.1 = 3 := by
    rw [← Nat.card_zpowers, hzpow_y₀]; exact hP3_card
  have hy₀_pow3 : y₀.1 ^ 3 = 1 := hord_y₀ ▸ pow_orderOf_eq_one y₀.1
  -- Quotient `N7 ⧸ (P7.subgroupOf N7)` has card `3`
  let P7_N7 : Subgroup N7 := P7.toSubgroup.subgroupOf N7
  have hP7_N7_norm : P7_N7.Normal := Subgroup.normal_in_normalizer
  have hP7_N7_card : Nat.card P7_N7 = 7 :=
    (Nat.card_congr
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, P7.le_normalizer z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans hP7_card
  have hQ_N7_card : Nat.card (N7 ⧸ P7_N7) = 3 := by
    have hm := P7_N7.index_mul_card
    rw [Subgroup.index_eq_card, hP7_N7_card, hN7_card] at hm; omega
  -- `y₀.1` cannot commute with `x` (otherwise `N7 ≤ centralizer P7`)
  have hy₀_not_comm : y₀.1 * x ≠ x * y₀.1 := by
    intro hcomm_yx
    apply hN7_not_cent
    -- Map `P3_N7.toSubgroup →* N7 ⧸ P7_N7` is injective, hence surjective (card `3 = 3`)
    let qMap : P3_N7.toSubgroup →* (N7 ⧸ P7_N7) :=
      (QuotientGroup.mk' P7_N7).comp P3_N7.toSubgroup.subtype
    have hqMap_inj : Function.Injective qMap := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro z hz
      have hz_eq : QuotientGroup.mk (s := P7_N7) z.1 = QuotientGroup.mk 1 := MonoidHom.mem_ker.mp hz
      have hz_inv_P7 : (z.1)⁻¹ * 1 ∈ P7_N7 := QuotientGroup.eq.mp hz_eq
      have hz_P7 : z.1.1 ∈ P7.toSubgroup := by
        have h : z.1 ∈ P7_N7 := by simpa using P7_N7.inv_mem hz_inv_P7
        exact h
      have hdiv3 : orderOf z.1.1 ∣ 3 := by
        have hd : orderOf z ∣ Nat.card P3_N7.toSubgroup := orderOf_dvd_natCard z
        have heq_ord : orderOf z.1.1 = orderOf z := by
          have h1 : orderOf z.1 = orderOf z := orderOf_injective P3_N7.toSubgroup.subtype Subtype.val_injective z
          have h2 : orderOf z.1.1 = orderOf z.1 := orderOf_injective N7.subtype Subtype.val_injective z.1
          exact h2.trans h1
        rw [heq_ord]
        exact hd.trans (by rw [show Nat.card P3_N7.toSubgroup = 3 from hP3_N7_card])
      have hdiv7 : orderOf z.1.1 ∣ 7 := by
        have hd := orderOf_dvd_natCard (⟨z.1.1, hz_P7⟩ : P7.toSubgroup)
        have heq_ord : orderOf z.1.1 = orderOf (⟨z.1.1, hz_P7⟩ : P7.toSubgroup) :=
          orderOf_injective P7.toSubgroup.subtype Subtype.val_injective ⟨z.1.1, hz_P7⟩
        rw [heq_ord]
        exact hd.trans (by rw [show Nat.card P7.toSubgroup = 7 from hP7_card])
      have hord1 : orderOf z.1.1 = 1 := Nat.eq_one_of_dvd_coprimes (by decide) hdiv3 hdiv7
      have hz1 : z.1.1 = 1 := orderOf_eq_one_iff.mp hord1
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subtype.ext hz1))
    let _ : Fintype P3_N7.toSubgroup := Fintype.ofFinite _
    let _ : Fintype (N7 ⧸ P7_N7) := Fintype.ofFinite _
    have hqMap_bij : Function.Bijective qMap := (Fintype.bijective_iff_injective_and_card qMap).mpr
      ⟨hqMap_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        show Nat.card P3_N7.toSubgroup = 3 from hP3_N7_card, hQ_N7_card]⟩
    -- Every element of `N7` commutes with `x`, hence centralizes `P7 = zpowers x`
    have hcomm_x_y0 : Commute y₀.1 x := hcomm_yx
    intro g hg
    obtain ⟨z, hz⟩ := hqMap_bij.2 (QuotientGroup.mk ⟨g, hg⟩)
    have hzg_mem : (z.1)⁻¹ * (⟨g, hg⟩ : N7) ∈ P7_N7 := QuotientGroup.eq.mp hz
    have hzg_P7 : z.1.1⁻¹ * g ∈ P7.toSubgroup := hzg_mem
    rw [← hzpow_x] at hzg_P7
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hzg_P7
    have hz_P3 : z.1.1 ∈ P3 := ⟨z.1, z.2, rfl⟩
    rw [← hzpow_y₀] at hz_P3
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz_P3
    have hg_eq : g = y₀.1 ^ k * x ^ m := by
      calc g = z.1.1 * (z.1.1⁻¹ * g) := by group
        _ = z.1.1 * x ^ m := by rw [← hm]
        _ = y₀.1 ^ k * x ^ m := by rw [← hk]
    have hg_comm_x : Commute g x := by
      rw [hg_eq]
      exact (hcomm_x_y0.zpow_left k).mul_left ((Commute.refl x).zpow_left m)
    rw [Subgroup.mem_centralizer_iff]
    intro p hp
    have hp_P7 : p ∈ P7.toSubgroup := hp
    rw [← hzpow_x] at hp_P7
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hp_P7
    exact (hg_comm_x.zpow_right n).symm
  -- Bijection `Fin 7 ≃ P7.toSubgroup` via `i ↦ x ^ i.val`
  let pow7Map (i : Fin 7) : P7.toSubgroup := ⟨x ^ i.val, P7.toSubgroup.pow_mem hx_mem_P7 i.val⟩
  have hpow7_inj : Function.Injective pow7Map := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    have heq : x ^ i.val = x ^ j.val := congrArg Subtype.val hij
    have hsub : x ^ (j.val - i.val) = 1 := by
      have h1 : x ^ i.val * x ^ (j.val - i.val) = x ^ i.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
      exact mul_left_cancel h1
    have hdvd : 7 ∣ j.val - i.val := by
      have hd := orderOf_dvd_of_pow_eq_one hsub
      rwa [hord_x] at hd
    have hzero : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  let _ : Fintype P7.toSubgroup := Fintype.ofFinite _
  have hpow7_bij : Function.Bijective pow7Map := (Fintype.bijective_iff_injective_and_card pow7Map).mpr
    ⟨hpow7_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      show Nat.card P7.toSubgroup = 7 from hP7_card]⟩
  -- Step 4: Obtain `y ∈ P3` with `orderOf y = 3`, `zpowers y = P3`, and `y * x * y⁻¹ = x ^ 2`
  have hy₀_N7 : y₀.1 ∈ N7 := hP3_le_N7 y₀.2
  have hy₀x_P7 : y₀.1 * x * y₀.1⁻¹ ∈ P7.toSubgroup :=
    (Subgroup.mem_normalizer_iff.mp hy₀_N7 x).mp hx_mem_P7
  obtain ⟨r, hr⟩ := hpow7_bij.2 ⟨y₀.1 * x * y₀.1⁻¹, hy₀x_P7⟩
  have hr_eq : y₀.1 * x * y₀.1⁻¹ = x ^ r.val := (congrArg Subtype.val hr).symm
  have hconj_pow : ∀ k : ℕ, y₀.1 * x ^ k * y₀.1⁻¹ = (x ^ r.val) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc y₀.1 * x ^ (k + 1) * y₀.1⁻¹
          = (y₀.1 * x ^ k * y₀.1⁻¹) * (y₀.1 * x * y₀.1⁻¹) := by group
        _ = (x ^ r.val) ^ k * x ^ r.val := by rw [ih, hr_eq]
        _ = (x ^ r.val) ^ (k + 1) := (pow_succ _ _).symm
  have hr3_x : x ^ (r.val ^ 3) = x := by
    have h1 : y₀.1 ^ 3 * x * (y₀.1 ^ 3)⁻¹ = x := by rw [hy₀_pow3]; group
    have h2 : y₀.1 ^ 3 * x * (y₀.1 ^ 3)⁻¹ = x ^ (r.val ^ 3) := by
      calc y₀.1 ^ 3 * x * (y₀.1 ^ 3)⁻¹
          = y₀.1 * (y₀.1 * (y₀.1 * x * y₀.1⁻¹) * y₀.1⁻¹) * y₀.1⁻¹ := by simp [pow_three, mul_assoc]
        _ = y₀.1 * (y₀.1 * x ^ r.val * y₀.1⁻¹) * y₀.1⁻¹ := by rw [hr_eq]
        _ = y₀.1 * (x ^ r.val) ^ r.val * y₀.1⁻¹ := by rw [hconj_pow r.val]
        _ = y₀.1 * x ^ (r.val * r.val) * y₀.1⁻¹ := by rw [← pow_mul]
        _ = (x ^ r.val) ^ (r.val * r.val) := by rw [hconj_pow (r.val * r.val)]
        _ = x ^ (r.val ^ 3) := by rw [← pow_mul, pow_three]
    exact h2.symm.trans h1
  have hr3_mod : r.val ^ 3 % 7 = 1 := by
    have h1 : pow7Map ⟨r.val ^ 3 % 7, Nat.mod_lt _ (by decide)⟩ = pow7Map ⟨1, by decide⟩ := by
      apply Subtype.ext
      change x ^ (r.val ^ 3 % 7) = x ^ 1
      rw [pow_mod_eq_pow hx_pow7, hr3_x, pow_one]
    exact congrArg Fin.val (hpow7_inj h1)
  have hex_y : ∃ y : S, y ∈ P3 ∧ Subgroup.zpowers y = P3 ∧ orderOf y = 3 ∧ y * x * y⁻¹ = x ^ 2 := by
    fin_cases r
    · exact absurd hr3_mod (by decide)
    · exfalso; apply hy₀_not_comm
      have h1 : y₀.1 * x * y₀.1⁻¹ = x := by simpa using hr_eq
      calc y₀.1 * x = (y₀.1 * x * y₀.1⁻¹) * y₀.1 := by group
        _ = x * y₀.1 := by rw [h1]
    · exact ⟨y₀.1, y₀.2, hzpow_y₀, hord_y₀, hr_eq⟩
    · exact absurd hr3_mod (by decide)
    · refine ⟨y₀.1 ^ 2, P3.pow_mem y₀.2 2, ?_, ?_, ?_⟩
      · apply le_antisymm (Subgroup.zpowers_le.mpr (P3.pow_mem y₀.2 2))
        intro z hz
        rw [← hzpow_y₀] at hz
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have hy0_eq : y₀.1 = (y₀.1 ^ 2) ^ 2 := by
          calc y₀.1 = y₀.1 ^ 3 * y₀.1 := by rw [hy₀_pow3, one_mul]
            _ = (y₀.1 ^ 2) ^ 2 := by group
        have hzn : y₀.1 ^ n = ((y₀.1 ^ 2) ^ 2) ^ n := by rw [← hy0_eq]
        rw [hzn]
        exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2) n
      · have hne1 : y₀.1 ^ 2 ≠ 1 := by
          intro h1
          have hdvd : 3 ∣ 2 := by
            have hd := orderOf_dvd_of_pow_eq_one h1
            rwa [hord_y₀] at hd
          exact absurd hdvd (by decide)
        have hp3 : (y₀.1 ^ 2) ^ 3 = 1 := by
          calc (y₀.1 ^ 2) ^ 3 = (y₀.1 ^ 3) ^ 2 := by group
            _ = 1 := by rw [hy₀_pow3, one_pow]
        rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp3) with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hne1
        · exact h3
      · have hr4 : y₀.1 * x * y₀.1⁻¹ = x ^ 4 := hr_eq
        calc y₀.1 ^ 2 * x * (y₀.1 ^ 2)⁻¹
            = y₀.1 * (y₀.1 * x * y₀.1⁻¹) * y₀.1⁻¹ := by simp [sq, mul_assoc]
          _ = y₀.1 * x ^ 4 * y₀.1⁻¹ := by rw [hr4]
          _ = (x ^ 4) ^ 4 := hconj_pow 4
          _ = x ^ 16 := by rw [← pow_mul]
          _ = x ^ (16 % 7) := (pow_mod_eq_pow hx_pow7 16).symm
          _ = x ^ 2 := rfl
    · exact absurd hr3_mod (by decide)
    · exact absurd hr3_mod (by decide)
  obtain ⟨y, hy_P3, hzpow_y, hord_y, hyx⟩ := hex_y
  have hy_N7 : y ∈ N7 := hP3_le_N7 hy_P3
  -- Step 5: Fixed point `q₀ ≠ mk 1` of `P3` on `S ⧸ N7`
  let q1 : S ⧸ N7 := QuotientGroup.mk 1
  have hP3_fix_q1 : ∀ g : P3, g • q1 = q1 := fun g => by
    change QuotientGroup.mk (g.1 * 1) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]
    simpa using N7.inv_mem (hP3_le_N7 g.2)
  let X_compl := {q : S ⧸ N7 // q ≠ q1}
  let _ : MulAction P3 X_compl :=
    { smul := fun g q => ⟨g • q.1, fun h => q.2 (by
        have h1 : g⁻¹ • (g • q.1) = g⁻¹ • q1 := congrArg (fun z => g⁻¹ • z) h
        rw [inv_smul_smul, hP3_fix_q1 g⁻¹] at h1
        exact h1)⟩
      one_smul := fun q => Subtype.ext (one_smul P3 q.1)
      mul_smul := fun g₁ g₂ q => Subtype.ext (mul_smul g₁ g₂ q.1) }
  let _ : Fintype (S ⧸ N7) := Fintype.ofFinite _
  let _ : Fintype X_compl := Fintype.ofFinite _
  have hcard_Q8 : Fintype.card (S ⧸ N7) = 8 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hN7_idx]
  have hcard_X7 : Fintype.card X_compl = 7 := by
    have hsum : Fintype.card ({q : S ⧸ N7 // q = q1} ⊕ X_compl) = Fintype.card (S ⧸ N7) :=
      Fintype.card_congr (Equiv.sumCompl (fun q : S ⧸ N7 => q = q1))
    rw [Fintype.card_sum, Fintype.card_unique, hcard_Q8] at hsum; omega
  have hP3_pgroup : IsPGroup 3 P3 := IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hP3_card)
  have hmod_fix : Fintype.card X_compl ≡ Fintype.card (MulAction.fixedPoints P3 X_compl) [MOD 3] := by
    simpa [Nat.card_eq_fintype_card] using hP3_pgroup.card_modEq_card_fixedPoints X_compl
  have hfix_pos : 0 < Fintype.card (MulAction.fixedPoints P3 X_compl) := by
    rw [hcard_X7] at hmod_fix
    have hmod_eq : 7 % 3 = Fintype.card (MulAction.fixedPoints P3 X_compl) % 3 := hmod_fix
    omega
  obtain ⟨⟨⟨q₀, hq₀_ne⟩, hq₀_fix⟩⟩ : Nonempty (MulAction.fixedPoints P3 X_compl) :=
    Fintype.card_pos_iff.mp hfix_pos
  have hy_fix_q₀ : y • q₀ = q₀ := by
    have h := hq₀_fix ⟨y, hy_P3⟩
    exact congrArg Subtype.val h
  -- `x` does NOT fix `q₀`!
  have hx_not_fix_q₀ : x • q₀ ≠ q₀ := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
    intro hx_fix
    change QuotientGroup.mk (x * g) = QuotientGroup.mk g at hx_fix
    have hginv : (x * g)⁻¹ * g ∈ N7 := QuotientGroup.eq.mp hx_fix
    have hu_inv : g⁻¹ * x⁻¹ * g ∈ N7 := by simpa [mul_assoc] using hginv
    have hu_N7 : g⁻¹ * x * g ∈ N7 := by
      have h := N7.inv_mem hu_inv
      simpa [mul_assoc] using h
    let uN : N7 := ⟨g⁻¹ * x * g, hu_N7⟩
    let uQ : N7 ⧸ P7_N7 := QuotientGroup.mk uN
    have huQ_7 : uQ ^ 7 = 1 := by
      have hu7 : (g⁻¹ * x * g) ^ 7 = 1 := by
        have hconj7 : ∀ k : ℕ, (g⁻¹ * x * g) ^ k = g⁻¹ * x ^ k * g := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            calc (g⁻¹ * x * g) ^ (k + 1) = (g⁻¹ * x * g) ^ k * (g⁻¹ * x * g) := pow_succ _ _
              _ = (g⁻¹ * x ^ k * g) * (g⁻¹ * x * g) := by rw [ih]
              _ = g⁻¹ * x ^ (k + 1) * g := by rw [pow_succ]; group
        rw [hconj7 7, hx_pow7]; group
      have huN7 : uN ^ 7 = 1 := Subtype.ext hu7
      change QuotientGroup.mk (uN ^ 7) = QuotientGroup.mk 1
      rw [huN7]
    have huQ_3 : uQ ^ 3 = 1 := by
      have h := pow_card_eq_one' (x := uQ)
      rwa [hQ_N7_card] at h
    have huQ_1 : uQ = 1 := by
      calc uQ = uQ ^ 7 * (uQ ^ 3)⁻¹ * (uQ ^ 3)⁻¹ := by group
        _ = 1 := by rw [huQ_7, huQ_3]; group
    have hu_P7 : g⁻¹ * x * g ∈ P7.toSubgroup := by
      have heq1 : QuotientGroup.mk (s := P7_N7) uN = QuotientGroup.mk 1 := huQ_1
      have hinv1 : uN⁻¹ * 1 ∈ P7_N7 := QuotientGroup.eq.mp heq1
      have hmem1 : uN ∈ P7_N7 := by simpa using P7_N7.inv_mem hinv1
      exact hmem1
    let conjG (z : P7.toSubgroup) : P7.toSubgroup :=
      ⟨g⁻¹ * z.1 * g, by
        have hz_x : z.1 ∈ Subgroup.zpowers x := hzpow_x.symm ▸ z.2
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hz_x
        have hgn : g⁻¹ * z.1 * g = (g⁻¹ * x * g) ^ n := by
          rw [← hn]
          let φg : S →* S := MulAut.conj g⁻¹
          have hm := map_zpow φg x n
          change g⁻¹ * x ^ n * (g⁻¹)⁻¹ = (g⁻¹ * x * (g⁻¹)⁻¹) ^ n at hm
          rwa [inv_inv] at hm
        rw [hgn]
        exact P7.toSubgroup.zpow_mem hu_P7 n⟩
    have hconjG_inj : Function.Injective conjG := fun a b h => by
      have heq : g⁻¹ * a.1 * g = g⁻¹ * b.1 * g := congrArg Subtype.val h
      apply Subtype.ext
      calc a.1 = g * (g⁻¹ * a.1 * g) * g⁻¹ := by group
        _ = g * (g⁻¹ * b.1 * g) * g⁻¹ := by rw [heq]
        _ = b.1 := by group
    have hconjG_bij : Function.Bijective conjG :=
      (Fintype.bijective_iff_injective_and_card conjG).mpr ⟨hconjG_inj, rfl⟩
    have hg_N7 : g ∈ N7 := by
      change g ∈ Subgroup.normalizer (P7.toSubgroup : Set S)
      rw [Subgroup.mem_normalizer_iff]
      intro p; constructor
      · intro hp
        obtain ⟨z, hz⟩ := hconjG_bij.2 ⟨p, hp⟩
        have hzp : g⁻¹ * z.1 * g = p := congrArg Subtype.val hz
        have hgz : g * p * g⁻¹ = z.1 := by rw [← hzp]; group
        rw [hgz]; exact z.2
      · intro hp
        have h := (conjG ⟨g * p * g⁻¹, hp⟩).2
        change g⁻¹ * (g * p * g⁻¹) * g ∈ P7.toSubgroup at h
        rwa [show g⁻¹ * (g * p * g⁻¹) * g = p by group] at h
    apply hq₀_ne
    change QuotientGroup.mk g = QuotientGroup.mk 1
    rw [QuotientGroup.eq]
    simpa using N7.inv_mem hg_N7
  -- Step 6: Explicit bijection `label : Fin 8 ≃ S ⧸ N7` (`i < 7 ↦ (x ^ i.val) • q₀`, `7 ↦ q1`)
  let labelFun (i : Fin 8) : S ⧸ N7 :=
    if i.val < 7 then (x ^ i.val) • q₀ else q1
  have hlabel_lt7 : ∀ i : Fin 8, i.val < 7 → labelFun i = (x ^ i.val) • q₀ := fun i hi => if_pos hi
  have hlabel_7 : labelFun 7 = q1 := rfl
  have hlabel_inj : Function.Injective labelFun := by
    intro i j hij
    by_cases hi : i.val < 7
    · by_cases hj : j.val < 7
      · rw [hlabel_lt7 i hi, hlabel_lt7 j hj] at hij
        wlog hle : i.val ≤ j.val generalizing i j
        · exact (this hij.symm hj hi (by omega)).symm
        by_contra hne
        have hdiff_pos : 0 < j.val - i.val := by
          have : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        have hdiff_lt : j.val - i.val < 7 := by omega
        have hfix_d : (x ^ (j.val - i.val)) • q₀ = q₀ := by
          have h1 : (x ^ i.val)⁻¹ • ((x ^ i.val) • q₀) = (x ^ i.val)⁻¹ • ((x ^ j.val) • q₀) :=
            congrArg (fun q => (x ^ i.val)⁻¹ • q) hij
          rw [inv_smul_smul, ← mul_smul] at h1
          have hpow_d : (x ^ i.val)⁻¹ * x ^ j.val = x ^ (j.val - i.val) := by
            apply mul_left_cancel (a := x ^ i.val)
            calc x ^ i.val * ((x ^ i.val)⁻¹ * x ^ j.val)
                = x ^ j.val := by group
              _ = x ^ (i.val + (j.val - i.val)) := by rw [Nat.add_sub_of_le hle]
              _ = x ^ i.val * x ^ (j.val - i.val) := pow_add _ _ _
          rw [hpow_d] at h1
          exact h1.symm
        set d := j.val - i.val
        have hd_vals : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
        -- Find inverse `e` of `d` mod `7` so `(d * e) % 7 = 1`
        have hex_e : ∃ e : ℕ, (d * e) % 7 = 1 := by
          rcases hd_vals with hd | hd | hd | hd | hd | hd <;> rw [hd]
          · exact ⟨1, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨6, rfl⟩
        obtain ⟨e, he⟩ := hex_e
        have hfix_pow : ∀ m : ℕ, ((x ^ d) ^ m) • q₀ = q₀ := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            calc ((x ^ d) ^ (m + 1)) • q₀
                = ((x ^ d) ^ m * x ^ d) • q₀ := by rw [pow_succ]
              _ = (x ^ d) ^ m • ((x ^ d) • q₀) := mul_smul _ _ _
              _ = q₀ := by rw [hfix_d, ih]
        have hfix_de : ((x ^ d) ^ e) • q₀ = q₀ := hfix_pow e
        rw [← pow_mul, ← pow_mod_eq_pow hx_pow7, he, pow_one] at hfix_de
        exact hx_not_fix_q₀ hfix_de
      · have hj7 : j = 7 := Fin.ext (by omega)
        rw [hlabel_lt7 i hi, hj7, hlabel_7] at hij
        exfalso; apply hq₀_ne
        have h1 : (x ^ i.val)⁻¹ • ((x ^ i.val) • q₀) = (x ^ i.val)⁻¹ • q1 :=
          congrArg (fun q => (x ^ i.val)⁻¹ • q) hij
        rw [inv_smul_smul] at h1
        have hq1_fix : (x ^ i.val)⁻¹ • q1 = q1 := by
          change QuotientGroup.mk ((x ^ i.val)⁻¹ * 1) = QuotientGroup.mk 1
          rw [mul_one, QuotientGroup.eq]
          simpa using N7.pow_mem hx_mem_N7 i.val
        exact h1.trans hq1_fix
    · by_cases hj : j.val < 7
      · have hi7 : i = 7 := Fin.ext (by omega)
        rw [hi7, hlabel_7, hlabel_lt7 j hj] at hij
        exfalso; apply hq₀_ne
        have h1 : (x ^ j.val)⁻¹ • q1 = (x ^ j.val)⁻¹ • ((x ^ j.val) • q₀) :=
          congrArg (fun q => (x ^ j.val)⁻¹ • q) hij
        rw [inv_smul_smul] at h1
        have hq1_fix : (x ^ j.val)⁻¹ • q1 = q1 := by
          change QuotientGroup.mk ((x ^ j.val)⁻¹ * 1) = QuotientGroup.mk 1
          rw [mul_one, QuotientGroup.eq]
          simpa using N7.pow_mem hx_mem_N7 j.val
        exact h1.symm.trans hq1_fix
      · exact Fin.ext (by omega)
  have hlabel_bij : Function.Bijective labelFun :=
    (Fintype.bijective_iff_injective_and_card labelFun).mpr
      ⟨hlabel_inj, by rw [Fintype.card_fin, hcard_Q8]⟩
  let eLabel : Fin 8 ≃ S ⧸ N7 := Equiv.ofBijective labelFun hlabel_bij
  -- Step 7: Embedding `φ : S →* Equiv.Perm (Fin 8)` with `φ x = x_p`, `φ y = y_p`, and `sign (φ g) = 1`
  let φ₀ : S →* Equiv.Perm (S ⧸ N7) := MulAction.toPermHom S (S ⧸ N7)
  have hφ₀_inj : Function.Injective φ₀ := toPermHom_quotient_injective N7 hN7_ne_top
  let φ : S →* Equiv.Perm (Fin 8) := (permCongrMulEquiv eLabel.symm).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (permCongrMulEquiv eLabel.symm).injective.comp hφ₀_inj
  have hφ_spec : ∀ (g : S) (i j : Fin 8), g • eLabel i = eLabel j → φ g i = j := by
    intro g i j h
    change eLabel.symm (g • eLabel.symm.symm i) = j
    rw [Equiv.symm_symm, h, eLabel.symm_apply_apply]
  have hφ_x : φ x = x_p := by
    apply Equiv.ext; intro i
    apply hφ_spec x i (x_p i)
    change x • labelFun i = labelFun (x_p i)
    fin_cases i
    · change x • ((x ^ 0) • q₀) = (x ^ 1) • q₀; rw [← mul_smul]; group
    · change x • ((x ^ 1) • q₀) = (x ^ 2) • q₀; rw [← mul_smul]; group
    · change x • ((x ^ 2) • q₀) = (x ^ 3) • q₀; rw [← mul_smul]; group
    · change x • ((x ^ 3) • q₀) = (x ^ 4) • q₀; rw [← mul_smul]; group
    · change x • ((x ^ 4) • q₀) = (x ^ 5) • q₀; rw [← mul_smul]; group
    · change x • ((x ^ 5) • q₀) = (x ^ 6) • q₀; rw [← mul_smul]; group
    · change x • ((x ^ 6) • q₀) = (x ^ 0) • q₀
      rw [← mul_smul, show x * x ^ 6 = x ^ 7 by group, hx_pow7, pow_zero]
    · change QuotientGroup.mk (x * 1) = QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq]
      simpa using N7.inv_mem hx_mem_N7
  have hy_pow_x : ∀ k : ℕ, y * x ^ k = x ^ (2 * k) * y := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hyx' : y * x = x ^ 2 * y := by
        calc y * x = (y * x * y⁻¹) * y := by group
          _ = x ^ 2 * y := by rw [hyx]
      calc y * x ^ (k + 1) = (y * x ^ k) * x := by rw [pow_succ, mul_assoc]
        _ = x ^ (2 * k) * (y * x) := by rw [ih, mul_assoc]
        _ = x ^ (2 * k) * (x ^ 2 * y) := by rw [hyx']
        _ = x ^ (2 * (k + 1)) * y := by rw [Nat.mul_succ, pow_add, mul_assoc]
  have hy_act_lt7 : ∀ k : ℕ, y • ((x ^ k) • q₀) = (x ^ ((2 * k) % 7)) • q₀ := fun k => by
    rw [← mul_smul, hy_pow_x k, mul_smul, hy_fix_q₀, ← pow_mod_eq_pow hx_pow7]
  have hφ_y : φ y = y_p := by
    apply Equiv.ext; intro i
    apply hφ_spec y i (y_p i)
    change y • labelFun i = labelFun (y_p i)
    fin_cases i
    · exact hy_act_lt7 0
    · exact hy_act_lt7 1
    · exact hy_act_lt7 2
    · exact hy_act_lt7 3
    · exact hy_act_lt7 4
    · exact hy_act_lt7 5
    · exact hy_act_lt7 6
    · change QuotientGroup.mk (y * 1) = QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq]
      simpa using N7.inv_mem hy_N7
  have hsign_one : ∀ g : S, Equiv.Perm.sign (φ g) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    intro g
    have hg : g ∈ ψ.ker := hψ_top ▸ Subgroup.mem_top g
    exact MonoidHom.mem_ker.mp hg
  -- Step 8: Involution `t ∈ normalizer P3`
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  obtain ⟨Q3, hP3_le_Q3⟩ := hP3_pgroup.exists_le_sylow
  have hQ3_card : Nat.card Q3 = 3 :=
    sylow_card_of_eq_pow_mul 3 1 56 (by decide) (by decide) (by decide) hcard Q3
  have hP3_eq_Q3 : P3 = Q3.toSubgroup := by
    let _ : Fintype P3 := Fintype.ofFinite _
    let _ : Fintype Q3.toSubgroup := Fintype.ofFinite _
    let inc (z : P3) : Q3.toSubgroup := ⟨z.1, hP3_le_Q3 z.2⟩
    have hinj : Function.Injective inc := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : Q3.toSubgroup → S) h)
    have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hP3_card, show Nat.card Q3.toSubgroup = 3 from hQ3_card]⟩
    apply le_antisymm hP3_le_Q3
    intro z hz; obtain ⟨u, hu⟩ := hbij.2 ⟨z, hz⟩
    have huz : u.1 = z := congrArg Subtype.val hu; rw [← huz]; exact u.2
  let NP3 : Subgroup S := Subgroup.normalizer (P3 : Set S)
  have hNP3_idx_eq : NP3.index = Nat.card (Sylow 3 S) := by
    have h1 : NP3 = Subgroup.normalizer (Q3 : Set S) := by
      change Subgroup.normalizer (P3 : Set S) = Subgroup.normalizer (Q3.toSubgroup : Set S)
      rw [hP3_eq_Q3]
    rw [h1]
    exact (Sylow.card_eq_index_normalizer Q3).symm
  have hQ3_idx : Q3.toSubgroup.index = 56 := by
    have hm := Q3.toSubgroup.index_mul_card
    change Q3.toSubgroup.index * Nat.card Q3 = Nat.card S at hm
    rw [hQ3_card, hcard] at hm; omega
  have hn3_ge2 : 2 ≤ Nat.card (Sylow 3 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hn3_dvd : Nat.card (Sylow 3 S) ∣ 56 := hQ3_idx ▸ Sylow.card_dvd_index Q3
  have hn3_mod : Nat.card (Sylow 3 S) % 3 = 1 := card_sylow_modEq_one 3 S
  have h2_dvd_NP3 : 2 ∣ Nat.card NP3 := by
    have hle : Nat.card (Sylow 3 S) ≤ 56 := Nat.le_of_dvd (by decide) hn3_dvd
    have hn3_cases : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 7 ∨ Nat.card (Sylow 3 S) = 28 := by
      set c := Nat.card (Sylow 3 S)
      interval_cases c <;> omega
    rcases hn3_cases with hc4 | hc7 | hc28
    · exfalso
      have hidx4 : NP3.index = 4 := hNP3_idx_eq.trans hc4
      have hne_top : NP3 ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hidx4; omega
      have hdvd := two_mul_card_dvd_index_factorial hnc NP3 hne_top
      rw [hcard, hidx4] at hdvd
      revert hdvd; decide
    · have hm := NP3.index_mul_card
      rw [hNP3_idx_eq, hc7, hcard] at hm; omega
    · have hm := NP3.index_mul_card
      rw [hNP3_idx_eq, hc28, hcard] at hm; omega
  let _ : Fintype NP3 := Fintype.ofFinite _
  have h2_dvd_NP3_fin : 2 ∣ Fintype.card NP3 := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨t₀, ht₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_dvd_NP3_fin
  let t : S := t₀.1
  have ht_NP3 : t ∈ NP3 := t₀.2
  have hord_t : orderOf t = 2 := by
    have ho : orderOf (NP3.subtype t₀) = orderOf t₀ :=
      orderOf_injective NP3.subtype Subtype.val_injective t₀
    exact ho.trans ht₀_ord
  have ht_ne1 : t ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hord_t; omega
  have ht_sq : t * t = 1 := by rw [← sq]; exact hord_t ▸ pow_orderOf_eq_one t
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht_sq
  -- Step 9: `{x, y, t}` generates `S` (`|⟨x, y, t⟩|` is a multiple of `42` dividing `168`)
  have hgen_S : Subgroup.closure ({x, y, t} : Set S) = ⊤ := by
    let K := Subgroup.closure ({x, y, t} : Set S)
    by_contra hK_ne_top
    have hxK : x ∈ K := Subgroup.subset_closure (by simp)
    have hyK : y ∈ K := Subgroup.subset_closure (by simp)
    have htK : t ∈ K := Subgroup.subset_closure (by simp)
    have h7_K : 7 ∣ Nat.card K := by
      have h := orderOf_dvd_natCard (⟨x, hxK⟩ : K)
      have ho : orderOf (⟨x, hxK⟩ : K) = orderOf x :=
        (orderOf_injective K.subtype Subtype.val_injective ⟨x, hxK⟩).symm
      rwa [ho, hord_x] at h
    have h3_K : 3 ∣ Nat.card K := by
      have h := orderOf_dvd_natCard (⟨y, hyK⟩ : K)
      have ho : orderOf (⟨y, hyK⟩ : K) = orderOf y :=
        (orderOf_injective K.subtype Subtype.val_injective ⟨y, hyK⟩).symm
      rwa [ho, hord_y] at h
    have h2_K : 2 ∣ Nat.card K := by
      have h := orderOf_dvd_natCard (⟨t, htK⟩ : K)
      have ho : orderOf (⟨t, htK⟩ : K) = orderOf t :=
        (orderOf_injective K.subtype Subtype.val_injective ⟨t, htK⟩).symm
      rwa [ho, hord_t] at h
    have h21_K : 21 ∣ Nat.card K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3_K h7_K
    have h42_K : 42 ∣ Nat.card K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2_K h21_K
    have hK_168 : Nat.card K ∣ 168 := hcard ▸ K.card_subgroup_dvd_card
    have hK_le : Nat.card K ≤ 168 := Nat.le_of_dvd (by decide) hK_168
    have hK_cases : Nat.card K = 42 ∨ Nat.card K = 84 ∨ Nat.card K = 168 := by
      set ck := Nat.card K
      interval_cases ck <;> omega
    rcases hK_cases with hc42 | hc84 | hc168
    · have hidx4 : K.index = 4 := by have hm := K.index_mul_card; rw [hc42, hcard] at hm; omega
      have hdvd := two_mul_card_dvd_index_factorial hnc K hK_ne_top
      rw [hcard, hidx4] at hdvd; revert hdvd; decide
    · have hidx2 : K.index = 2 := by have hm := K.index_mul_card; rw [hc84, hcard] at hm; omega
      have hdvd := two_mul_card_dvd_index_factorial hnc K hK_ne_top
      rw [hcard, hidx2] at hdvd; revert hdvd; decide
    · have hidx1 : K.index = 1 := by have hm := K.index_mul_card; rw [hc168, hcard] at hm; omega
      exact hK_ne_top (Subgroup.index_eq_one.mp hidx1)
  -- Step 10: Check hypotheses of `classify_involution` for `p := φ t`
  let p : Equiv.Perm (Fin 8) := φ t
  have hp2 : p * p = 1 := by rw [← map_mul, ht_sq, map_one]
  have hp7_ne7 : p 7 ≠ 7 := by
    intro hp7
    have h1 : eLabel.symm (t • eLabel 7) = 7 := hp7
    have h2 : t • eLabel 7 = eLabel 7 := by
      have h := congrArg eLabel h1; rwa [eLabel.apply_symm_apply] at h
    change QuotientGroup.mk (t * 1) = QuotientGroup.mk 1 at h2
    rw [mul_one, QuotientGroup.eq] at h2
    have ht_N7 : t ∈ N7 := by simpa using N7.inv_mem h2
    have hdiv21 : 2 ∣ 21 := by
      have hd := orderOf_dvd_natCard (⟨t, ht_N7⟩ : N7)
      have ho : orderOf (⟨t, ht_N7⟩ : N7) = orderOf t :=
        (orderOf_injective N7.subtype Subtype.val_injective ⟨t, ht_N7⟩).symm
      rwa [ho, hord_t, hN7_card] at hd
    exact absurd hdiv21 (by decide)
  have hnorm_p : p * y_p * p = y_p ∨ p * y_p * p = y_p ^ 2 := by
    have htyt_P3 : t * y * t⁻¹ ∈ P3 :=
      (Subgroup.mem_normalizer_iff.mp ht_NP3 y).mp hy_P3
    -- Elements of `P3 = zpowers y` (`orderOf y = 3`) are `1, y, y ^ 2`
    let pow3Map (i : Fin 3) : P3 := ⟨y ^ i.val, P3.pow_mem hy_P3 i.val⟩
    have hpow3_inj : Function.Injective pow3Map := by
      intro i j hij
      wlog hle : i.val ≤ j.val generalizing i j
      · exact (this hij.symm (by omega)).symm
      have heq : y ^ i.val = y ^ j.val := congrArg Subtype.val hij
      have hsub : y ^ (j.val - i.val) = 1 := by
        have h1 : y ^ i.val * y ^ (j.val - i.val) = y ^ i.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
        exact mul_left_cancel h1
      have hdvd : 3 ∣ j.val - i.val := by
        have hd := orderOf_dvd_of_pow_eq_one hsub
        rwa [hord_y] at hd
      exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega)
    let _ : Fintype P3 := Fintype.ofFinite _
    have hpow3_bij : Function.Bijective pow3Map := (Fintype.bijective_iff_injective_and_card pow3Map).mpr
      ⟨hpow3_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hP3_card]⟩
    obtain ⟨k, hk⟩ := hpow3_bij.2 ⟨t * y * t⁻¹, htyt_P3⟩
    have hk_eq : t * y * t⁻¹ = y ^ k.val := (congrArg Subtype.val hk).symm
    fin_cases k
    · exfalso
      have hy1 : y = 1 := by
        have h1 : t * y * t⁻¹ = 1 := by simpa using hk_eq
        calc y = t⁻¹ * (t * y * t⁻¹) * t := by group
          _ = 1 := by rw [h1]; group
      rw [hy1, orderOf_one] at hord_y; omega
    · left
      calc p * y_p * p = φ t * φ y * φ t⁻¹ := by rw [hφ_y, ht_inv]
        _ = φ (t * y * t⁻¹) := by simp [map_mul]
        _ = φ y := by rw [hk_eq]; simp
        _ = y_p := hφ_y
    · right
      calc p * y_p * p = φ t * φ y * φ t⁻¹ := by rw [hφ_y, ht_inv]
        _ = φ (t * y * t⁻¹) := by simp [map_mul]
        _ = φ (y ^ 2) := by rw [hk_eq]
        _ = y_p ^ 2 := by rw [map_pow, hφ_y]
  -- Step 11: Apply `classify_involution` and handle the 6 cases!
  have hrange_eq : φ.range = Subgroup.closure ({x_p, y_p, p} : Set (Equiv.Perm (Fin 8))) := by
    have h1 : φ.range = Subgroup.map φ ⊤ := MonoidHom.range_eq_map φ
    rw [h1, ← hgen_S, MonoidHom.map_closure]
    congr 1
    ext g
    simp [Set.mem_image, hφ_x, hφ_y, p, eq_comm]
  have hS_equiv_range : S ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  rcases classify_involution p hp2 (hsign_one t) hp7_ne7 hnorm_p with hp0 | hp1 | hp2' | hp3 | hp4 | hp5
  · -- `p = t0_p` => `φ.range = PSL2_7_Model`
    have hr : φ.range = PSL2_7_Model := by rw [hrange_eq, hp0]; rfl
    exact ⟨hS_equiv_range.trans (MulEquiv.subgroupCongr hr)⟩
  · -- `p = t1_p` => `V1_sub.comap φ` is nontrivial proper normal subgroup of `S`
    exfalso
    let N : Subgroup S := V1_sub.comap φ
    have hN_norm : N.Normal := normal_comap_of_closure_conj hgen_S φ V1_sub
      (fun g hg v hv => conj_mem_V1 g (by rwa [hφ_x, hφ_y, show φ t = p from rfl, hp1] at hg) v hv)
    have hN_ne_bot : N ≠ ⊥ := by
      intro hbot
      have ht_N : t ∈ N := by
        change p ∈ V1_sub; rw [hp1]; exact ⟨7, rfl⟩
      rw [hbot, Subgroup.mem_bot] at ht_N
      exact ht_ne1 ht_N
    have hN_ne_top : N ≠ ⊤ := by
      intro htop
      have hy_N : y ∈ N := htop ▸ Subgroup.mem_top y
      have hyp_V1 : y_p ∈ V1_sub := hφ_y ▸ hy_N
      obtain ⟨a, ha⟩ := hyp_V1
      have ha0 : v1_fam a 0 = y_p 0 := congrArg (fun g : Equiv.Perm (Fin 8) => g 0) ha
      have ha1 : v1_fam a 1 = y_p 1 := congrArg (fun g : Equiv.Perm (Fin 8) => g 1) ha
      fin_cases a <;> revert ha0 ha1 <;> decide
    exact hN_ne_top ((IsSimpleGroup.eq_bot_or_eq_top_of_normal N hN_norm).resolve_left hN_ne_bot)
  · -- `p = t2_p` => `V2_sub.comap φ` is nontrivial proper normal subgroup of `S`
    exfalso
    let N : Subgroup S := V2_sub.comap φ
    have hN_norm : N.Normal := normal_comap_of_closure_conj hgen_S φ V2_sub
      (fun g hg v hv => conj_mem_V2 g (by rwa [hφ_x, hφ_y, show φ t = p from rfl, hp2'] at hg) v hv)
    have hN_ne_bot : N ≠ ⊥ := by
      intro hbot
      have ht_N : t ∈ N := by
        change p ∈ V2_sub; rw [hp2']; exact ⟨7, rfl⟩
      rw [hbot, Subgroup.mem_bot] at ht_N
      exact ht_ne1 ht_N
    have hN_ne_top : N ≠ ⊤ := by
      intro htop
      have hy_N : y ∈ N := htop ▸ Subgroup.mem_top y
      have hyp_V2 : y_p ∈ V2_sub := hφ_y ▸ hy_N
      obtain ⟨a, ha⟩ := hyp_V2
      have ha0 : v2_fam a 0 = y_p 0 := congrArg (fun g : Equiv.Perm (Fin 8) => g 0) ha
      have ha1 : v2_fam a 1 = y_p 1 := congrArg (fun g : Equiv.Perm (Fin 8) => g 1) ha
      fin_cases a <;> revert ha0 ha1 <;> decide
    exact hN_ne_top ((IsSimpleGroup.eq_bot_or_eq_top_of_normal N hN_norm).resolve_left hN_ne_bot)
  · -- `p = t3_p` => `φ.range = PSL2_7_Model`
    have hr : φ.range = PSL2_7_Model := by rw [hrange_eq, hp3, closure_t3_eq_model]
    exact ⟨hS_equiv_range.trans (MulEquiv.subgroupCongr hr)⟩
  · -- `p = t4_p` => `φ.range = PSL2_7_Model`
    have hr : φ.range = PSL2_7_Model := by rw [hrange_eq, hp4, closure_t4_eq_model]
    exact ⟨hS_equiv_range.trans (MulEquiv.subgroupCongr hr)⟩
  · -- `p = t5_p` => element `w = x * y * t * x * t * x * t` has order `5 ∤ 168`
    exfalso
    let w : S := x * y * t * x * t * x * t
    have hφw : φ w = w5_p := by
      change φ (x * y * t * x * t * x * t) = w5_p
      simp only [map_mul, hφ_x, hφ_y, show φ t = p from rfl, hp5]
      exact w5_eq_prod
    have hw_ne1 : w ≠ 1 := fun h1 => w5_ne_one (by rw [← hφw, h1, map_one])
    have hw_pow5 : w ^ 5 = 1 := hφ_inj (by rw [map_pow, hφw, w5_pow_five, map_one])
    have hord5 : orderOf w = 5 := by
      rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hw_pow5) with h1 | h5
      · exact absurd (orderOf_eq_one_iff.mp h1) hw_ne1
      · exact h5
    have hdvd5 : 5 ∣ 168 := hcard ▸ hord5 ▸ orderOf_dvd_natCard w
    exact absurd hdvd5 (by decide)

theorem simple_order_168_unique
    (S₁ S₂ : Type*) [Group S₁] [Finite S₁] [IsSimpleGroup S₁]
    [Group S₂] [Finite S₂] [IsSimpleGroup S₂]
    (hnc₁ : ¬ IsMulCommutative S₁) (hnc₂ : ¬ IsMulCommutative S₂)
    (hcard₁ : Nat.card S₁ = 168) (hcard₂ : Nat.card S₂ = 168) :
    Nonempty (S₁ ≃* S₂) := by
  obtain ⟨e₁⟩ := iso_psl2_7_model S₁ hnc₁ hcard₁
  obtain ⟨e₂⟩ := iso_psl2_7_model S₂ hnc₂ hcard₂
  exact ⟨e₁.trans e₂.symm⟩

end OMA.Order168Unique

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1.H3 :=
  fun S₁ S₂ _ _ _ _ _ _ hnc₁ hnc₂ hc₁ hc₂ =>
    OMA.Order168Unique.simple_order_168_unique S₁ S₂ hnc₁ hnc₂ hc₁ hc₂
