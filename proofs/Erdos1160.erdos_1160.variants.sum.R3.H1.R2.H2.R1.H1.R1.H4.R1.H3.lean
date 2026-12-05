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
import Mathlib.Tactic.Group

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H4.R1.H3`.
-/

namespace OMA.Order168TwoGen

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

/-- Alternating coset bound: for any proper subgroup `H < S` of a nonabelian simple group `S`,
`2 * |S| ∣ [S : H]!`. -/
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

/-- Every finite nonabelian simple group of order `168` is generated by two elements. -/
theorem simple_order_168_two_gen (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 168) :
    ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤ := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Finite (Sylow 7 S) := finite_sylow S 7
  have h7_ge2 : 2 ≤ Nat.card (Sylow 7 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hP7_card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P =>
    sylow_card_of_eq_pow_mul 7 1 24 (by decide) (by decide) (by decide) hcard P
  have : Nontrivial (Sylow 7 S) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P₁, P₂, hP12⟩ := exists_pair_ne (Sylow 7 S)
  have hcyc₁ : IsCyclic P₁ := isCyclic_of_prime_card (hP7_card P₁)
  have hcyc₂ : IsCyclic P₂ := isCyclic_of_prime_card (hP7_card P₂)
  obtain ⟨u₀, hu₀_gen⟩ := hcyc₁.exists_generator
  obtain ⟨v₀, hv₀_gen⟩ := hcyc₂.exists_generator
  let u : S := u₀.1
  let v : S := v₀.1
  have hP₁_eq : Subgroup.zpowers u = P₁.toSubgroup := by
    apply le_antisymm (Subgroup.zpowers_le.mpr u₀.2)
    intro x hx
    obtain ⟨n, hn⟩ := hu₀_gen ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  have hP₂_eq : Subgroup.zpowers v = P₂.toSubgroup := by
    apply le_antisymm (Subgroup.zpowers_le.mpr v₀.2)
    intro x hx
    obtain ⟨n, hn⟩ := hv₀_gen ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  have hv_not_P₁ : v ∉ P₁.toSubgroup := by
    intro hvP₁
    apply hP12
    apply Sylow.ext
    have hle : P₂.toSubgroup ≤ P₁.toSubgroup := by
      rw [← hP₂_eq, Subgroup.zpowers_le]; exact hvP₁
    let _ : Fintype P₂.toSubgroup := Fintype.ofFinite _
    let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
    let inc (x : P₂.toSubgroup) : P₁.toSubgroup := ⟨x.1, hle x.2⟩
    have hinj : Function.Injective inc := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : P₁.toSubgroup → S) h)
    have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        show Nat.card P₂.toSubgroup = 7 from hP7_card P₂,
        show Nat.card P₁.toSubgroup = 7 from hP7_card P₁]⟩
    apply le_antisymm _ hle
    intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
    have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
  refine ⟨u, v, ?_⟩
  let K := Subgroup.closure ({u, v} : Set S)
  by_contra hK_ne_top
  have huK : u ∈ K := Subgroup.subset_closure (by simp)
  have hvK : v ∈ K := Subgroup.subset_closure (by simp)
  have hP₁_le_K : P₁.toSubgroup ≤ K := by rw [← hP₁_eq, Subgroup.zpowers_le]; exact huK
  have hP₂_le_K : P₂.toSubgroup ≤ K := by rw [← hP₂_eq, Subgroup.zpowers_le]; exact hvK
  have h7_dvd_K : 7 ∣ Nat.card K := by
    rw [← show Nat.card P₁.toSubgroup = 7 from hP7_card P₁]
    exact Subgroup.card_dvd_of_le hP₁_le_K
  have h7_lt_K : 7 < Nat.card K := by
    by_contra hle7
    have hc7 : Nat.card K = 7 :=
      le_antisymm (by omega) (Nat.le_of_dvd Nat.card_pos h7_dvd_K)
    let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
    let _ : Fintype K := Fintype.ofFinite _
    let inc (x : P₁.toSubgroup) : K := ⟨x.1, hP₁_le_K x.2⟩
    have hinj : Function.Injective inc := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : K → S) h)
    have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        show Nat.card P₁.toSubgroup = 7 from hP7_card P₁, hc7]⟩
    obtain ⟨x, hx⟩ := hbij.2 ⟨v, hvK⟩
    have hxv : x.1 = v := congrArg Subtype.val hx
    exact hv_not_P₁ (hxv ▸ x.2)
  have hK_dvd_168 : Nat.card K ∣ 168 := hcard ▸ K.card_subgroup_dvd_card
  have hK_lt_168 : Nat.card K < 168 := by
    by_contra hge
    have hc168 : Nat.card K = 168 := le_antisymm (Nat.le_of_dvd (by decide) hK_dvd_168) (by omega)
    have hidx1 : K.index = 1 := by
      have hm := K.index_mul_card; rw [hc168, hcard] at hm; omega
    exact hK_ne_top (Subgroup.index_eq_one.mp hidx1)
  -- Check that `K` contains two distinct Sylow 7-subgroups `Q₁ ≠ Q₂` of `K`!
  have hK_has_two_syl7 : ∀ m : ℕ, m = 2 ∨ m = 3 → Nat.card K = 7 * m → False := by
    intro m hm_23 hK_card
    let _ : Finite (Sylow 7 K) := finite_sylow K 7
    let Q₀ : Sylow 7 K := Classical.arbitrary _
    have hQ₀_card : Nat.card Q₀ = 7 :=
      sylow_card_of_eq_pow_mul 7 1 m (by decide) (by omega) (by omega)
        (by rw [pow_one]; exact hK_card) Q₀
    have hQ₀_idx : Q₀.toSubgroup.index = m := by
      have hm_eq := Q₀.toSubgroup.index_mul_card
      change Q₀.toSubgroup.index * Nat.card Q₀ = Nat.card K at hm_eq
      rw [hQ₀_card, hK_card] at hm_eq; omega
    have h_dvd : Nat.card (Sylow 7 K) ∣ m := hQ₀_idx ▸ Sylow.card_dvd_index Q₀
    have h_mod : Nat.card (Sylow 7 K) % 7 = 1 := card_sylow_modEq_one 7 K
    have h_le : Nat.card (Sylow 7 K) ≤ 3 :=
      (Nat.le_of_dvd (by omega) h_dvd).trans (by omega)
    have hn7_eq1 : Nat.card (Sylow 7 K) = 1 := by
      set c := Nat.card (Sylow 7 K)
      interval_cases c <;> omega
    have hsub : Subsingleton (Sylow 7 K) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    -- Construct two distinct Sylow 7-subgroups of `K` from `P₁, P₂ ≤ K`!
    let H₁ : Subgroup K := P₁.toSubgroup.subgroupOf K
    let H₂ : Subgroup K := P₂.toSubgroup.subgroupOf K
    have hH₁_card : Nat.card H₁ = 7 := Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hP₁_le_K x.2⟩, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl } |>.trans (hP7_card P₁)
    have hH₂_card : Nat.card H₂ = 7 := Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hP₂_le_K x.2⟩, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl } |>.trans (hP7_card P₂)
    obtain ⟨S₁, hH₁_le⟩ := (IsPGroup.of_card (p := 7) (n := 1) (by rw [pow_one]; exact hH₁_card)).exists_le_sylow
    obtain ⟨S₂, hH₂_le⟩ := (IsPGroup.of_card (p := 7) (n := 1) (by rw [pow_one]; exact hH₂_card)).exists_le_sylow
    have hS_eq : S₁ = S₂ := Subsingleton.elim S₁ S₂
    have hv_in_H₂ : (⟨v, hvK⟩ : K) ∈ H₂ := by
      change v ∈ P₂.toSubgroup; rw [← hP₂_eq]; exact Subgroup.mem_zpowers v
    have hv_in_S₁ : (⟨v, hvK⟩ : K) ∈ S₁.toSubgroup := hS_eq ▸ hH₂_le hv_in_H₂
    -- Since `|H₁| = 7 = |S₁|`, `H₁ = S₁.toSubgroup`!
    have hS₁_card : Nat.card S₁ = 7 :=
      sylow_card_of_eq_pow_mul 7 1 m (by decide) (by omega) (by omega)
        (by rw [pow_one]; exact hK_card) S₁
    let _ : Fintype H₁ := Fintype.ofFinite _
    let _ : Fintype S₁.toSubgroup := Fintype.ofFinite _
    let inc (x : H₁) : S₁.toSubgroup := ⟨x.1, hH₁_le x.2⟩
    have hinj : Function.Injective inc := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : S₁.toSubgroup → K) h)
    have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hH₁_card, show Nat.card S₁.toSubgroup = 7 from hS₁_card]⟩
    obtain ⟨x, hx⟩ := hbij.2 ⟨⟨v, hvK⟩, hv_in_S₁⟩
    have hxv : x.1.1 = v := congrArg Subtype.val (congrArg Subtype.val hx)
    exact hv_not_P₁ (hxv ▸ x.2)
  -- Remaining proper divisors of `168` divisible by `7` and `> 7` are `14, 21, 28, 42, 56, 84`!
  have hK_cases : Nat.card K = 14 ∨ Nat.card K = 21 ∨ Nat.card K = 28 ∨
      Nat.card K = 42 ∨ Nat.card K = 56 ∨ Nat.card K = 84 := by
    set ck := Nat.card K
    interval_cases ck <;> omega
  rcases hK_cases with hc14 | hc21 | hc28 | hc42 | hc56 | hc84
  · exact hK_has_two_syl7 2 (Or.inl rfl) hc14
  · exact hK_has_two_syl7 3 (Or.inr rfl) hc21
  · have hidx6 : K.index = 6 := by
      have hm := K.index_mul_card; rw [hc28, hcard] at hm; omega
    have hdvd := two_mul_card_dvd_index_factorial hnc K hK_ne_top
    rw [hcard, hidx6] at hdvd
    revert hdvd; decide
  · have hidx4 : K.index = 4 := by
      have hm := K.index_mul_card; rw [hc42, hcard] at hm; omega
    have hdvd := two_mul_card_dvd_index_factorial hnc K hK_ne_top
    rw [hcard, hidx4] at hdvd
    revert hdvd; decide
  · have hidx3 : K.index = 3 := by
      have hm := K.index_mul_card; rw [hc56, hcard] at hm; omega
    have hdvd := two_mul_card_dvd_index_factorial hnc K hK_ne_top
    rw [hcard, hidx3] at hdvd
    revert hdvd; decide
  · have hidx2 : K.index = 2 := by
      have hm := K.index_mul_card; rw [hc84, hcard] at hm; omega
    have hdvd := two_mul_card_dvd_index_factorial hnc K hK_ne_top
    rw [hcard, hidx2] at hdvd
    revert hdvd; decide

end OMA.Order168TwoGen

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1.H3 :=
  fun S _ _ _ hnc hcard => OMA.Order168TwoGen.simple_order_168_two_gen S hnc hcard
