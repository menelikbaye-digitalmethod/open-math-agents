import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

namespace OMA.BrauerFowler

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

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

lemma centralizer_singleton_ne_top {S : Type*} [Group S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {x : S} (hx : x ≠ 1) :
    Subgroup.centralizer ({x} : Set S) ≠ ⊤ := by
  intro htop
  have hx_cent : x ∈ Subgroup.center S := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({x} : Set S) := htop ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_iff.mp hg x rfl).symm
  have hcent_ne_bot : Subgroup.center S ≠ ⊥ := by
    intro hbot
    exact hx (Subgroup.mem_bot.mp (hbot ▸ hx_cent))
  have hcent_top : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left hcent_ne_bot
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := hcent_top ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

/-- Brauer-Fowler Theorem (1955): for any finite nonabelian simple group `S` and any involution
`t₀ ∈ S` (`orderOf t₀ = 2`), `S` has a proper subgroup `H ≠ ⊤` of index `≤ |C_S(t₀)| ^ 2`
satisfying `2 * |S| ∣ H.index!`. -/
theorem brauer_fowler_index_bound (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (t₀ : S) (ht₀ : orderOf t₀ = 2) :
    ∃ H : Subgroup S, H ≠ ⊤ ∧
      H.index ≤ Nat.card (Subgroup.centralizer ({t₀} : Set S)) ^ 2 ∧
      2 * Nat.card S ∣ H.index.factorial := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let n := Nat.card S
  have hn_pos : 0 < n := Nat.card_pos
  have ht₀_ne1 : t₀ ≠ 1 := fun h => by rw [h, orderOf_one] at ht₀; omega
  have ht₀_sq : t₀ * t₀ = 1 := by rw [← sq]; exact ht₀ ▸ pow_orderOf_eq_one t₀
  let C₀ : Subgroup S := Subgroup.centralizer ({t₀} : Set S)
  have hC₀_ne_top : C₀ ≠ ⊤ := centralizer_singleton_ne_top hnc ht₀_ne1
  let c := Nat.card C₀
  let m := C₀.index
  have hmc : m * c = n := C₀.index_mul_card
  have hc_ge2 : 2 ≤ c := by
    have ht₀_C₀ : t₀ ∈ C₀ := Subgroup.mem_centralizer_iff.mpr (fun _ h => by rw [h])
    let tC : C₀ := ⟨t₀, ht₀_C₀⟩
    have hd : orderOf tC ∣ c := orderOf_dvd_natCard tC
    have ho : orderOf tC = orderOf t₀ :=
      (orderOf_injective C₀.subtype Subtype.val_injective tC).symm
    rw [ho, ht₀] at hd
    have hc_pos : 0 < c := Nat.card_pos
    exact Nat.le_of_dvd hc_pos hd
  by_cases hm_le : m ≤ c ^ 2
  · exact ⟨C₀, hC₀_ne_top, hm_le, two_mul_card_dvd_index_factorial hnc C₀ hC₀_ne_top⟩
  · have hm_ge : c ^ 2 + 1 ≤ m := by omega
    have hn_ge_cube : c ^ 3 + c ≤ n := by
      calc c ^ 3 + c = (c ^ 2 + 1) * c := by ring
        _ ≤ m * c := Nat.mul_le_mul_right c hm_ge
        _ = n := hmc
    -- Conjugacy class `K` of `t₀` has cardinality `m = [S : C₀]`
    let K_set : Set S := {u : S | ∃ g : S, g * t₀ * g⁻¹ = u}
    let K := ↥K_set
    let _ : Fintype (S ⧸ C₀) := Fintype.ofFinite _
    let _ : Fintype K := Fintype.ofFinite _
    let conjMap (q : S ⧸ C₀) : K :=
      Quotient.liftOn' q (fun g => ⟨g * t₀ * g⁻¹, ⟨g, rfl⟩⟩) (fun a b hab => by
        have hab' : a⁻¹ * b ∈ C₀ := QuotientGroup.leftRel_apply.mp hab
        have hcomm : t₀ * (a⁻¹ * b) = (a⁻¹ * b) * t₀ :=
          Subgroup.mem_centralizer_iff.mp hab' t₀ rfl
        apply Subtype.ext
        calc a * t₀ * a⁻¹ = a * (t₀ * (a⁻¹ * b)) * b⁻¹ := by group
          _ = a * ((a⁻¹ * b) * t₀) * b⁻¹ := by rw [hcomm]
          _ = b * t₀ * b⁻¹ := by group)
    have hconj_inj : Function.Injective conjMap := by
      intro q₁ q₂ hq
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      have heq : a * t₀ * a⁻¹ = b * t₀ * b⁻¹ := congrArg Subtype.val hq
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff.mp hz]
      calc t₀ * (a⁻¹ * b) = a⁻¹ * (a * t₀ * a⁻¹) * b := by group
        _ = a⁻¹ * (b * t₀ * b⁻¹) * b := by rw [heq]
        _ = (a⁻¹ * b) * t₀ := by group
    have hconj_surj : Function.Surjective conjMap := by
      rintro ⟨u, g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    have hcard_K : Fintype.card K = m := by
      rw [← Fintype.card_of_bijective ⟨hconj_inj, hconj_surj⟩,
        ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    have hK_sq : ∀ u : K, u.1 * u.1 = 1 := by
      rintro ⟨_, g, rfl⟩
      calc (g * t₀ * g⁻¹) * (g * t₀ * g⁻¹)
          = g * (t₀ * t₀) * g⁻¹ := by group
        _ = 1 := by rw [ht₀_sq]; group
    -- Distinct pairs in `K × K` have cardinality `m * (m - 1)`
    let Pairs := {p : K × K // p.1 ≠ p.2}
    let _ : Fintype Pairs := Fintype.ofFinite _
    have hcard_Pairs : Fintype.card Pairs = m * (m - 1) := by
      have hsum : Fintype.card ({p : K × K // p.1 = p.2} ⊕ Pairs) = Fintype.card (K × K) :=
        Fintype.card_congr (Equiv.sumCompl (fun p : K × K => p.1 = p.2))
      have hdiag : Fintype.card {p : K × K // p.1 = p.2} = Fintype.card K :=
        Fintype.card_congr
          { toFun := fun p => p.1.1
            invFun := fun u => ⟨(u, u), rfl⟩
            left_inv := fun ⟨⟨u, v⟩, huv⟩ => by
              have h : u = v := huv; subst h; rfl
            right_inv := fun _ => rfl }
      rw [Fintype.card_sum, hdiag, Fintype.card_prod, hcard_K] at hsum
      have hm1 : 1 ≤ m := by omega
      have hsub : m * (m - 1) + m = m * m := by
        have hm_le_sq : m ≤ m * m := Nat.le_mul_of_pos_left m (by omega)
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel hm_le_sq]
      omega
    -- Non-identity elements `NonId` have cardinality `n - 1`
    let NonId := {x : S // x ≠ 1}
    let _ : Fintype NonId := Fintype.ofFinite _
    have hcard_NonId : Fintype.card NonId = n - 1 := by
      have hsum : Fintype.card ({x : S // x = 1} ⊕ NonId) = Fintype.card S :=
        Fintype.card_congr (Equiv.sumCompl (fun x : S => x = 1))
      rw [Fintype.card_sum, Fintype.card_unique] at hsum
      have hcardS : Fintype.card S = n := (Nat.card_eq_fintype_card (α := S)).symm
      omega
    -- Product map `Pairs → NonId`
    let prodMap (p : Pairs) : NonId :=
      ⟨p.1.1.1 * p.1.2.1, fun h1 => p.2 (by
        apply Subtype.ext
        have hsq1 : p.1.1.1 * p.1.1.1 = 1 := hK_sq p.1.1
        exact mul_left_cancel (hsq1.trans h1.symm))⟩
    -- Pigeonhole over fibers of `prodMap`
    let fiberCard (x : NonId) : ℕ := Fintype.card {p : Pairs // prodMap p = x}
    have hsum_fibers : ∑ x : NonId, fiberCard x = m * (m - 1) := by
      have hsig : Fintype.card (Σ x : NonId, {p : Pairs // prodMap p = x}) = Fintype.card Pairs :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv prodMap)
      rw [Fintype.card_sigma, hcard_Pairs] at hsig
      exact hsig
    have hNonId_ne : (Finset.univ : Finset NonId).Nonempty :=
      ⟨⟨t₀, ht₀_ne1⟩, Finset.mem_univ _⟩
    obtain ⟨x₀, _, hx₀_sup⟩ := Finset.exists_mem_eq_sup Finset.univ hNonId_ne fiberCard
    set M := fiberCard x₀
    have hle_sup : ∀ x : NonId, fiberCard x ≤ M := fun x => by
      rw [← hx₀_sup]
      exact Finset.le_sup (f := fiberCard) (Finset.mem_univ x)
    have hPairs_le_mul : m * (m - 1) ≤ (n - 1) * M := by
      rw [← hsum_fibers, ← hcard_NonId, ← Finset.card_univ]
      calc ∑ x ∈ Finset.univ, fiberCard x
          ≤ ∑ _x ∈ (Finset.univ : Finset NonId), M := Finset.sum_le_sum fun x _ => hle_sup x
        _ = (Finset.univ : Finset NonId).card * M := by rw [Finset.sum_const, smul_eq_mul]
    -- Show `M > 0` and inject `{p : Pairs // prodMap p = x₀}` into `C_S(x₀.1)`
    have hm_ge5 : 5 ≤ m := by
      have hc2_ge4 : 4 ≤ c ^ 2 := by
        calc 4 = 2 * 2 := rfl
          _ ≤ c * c := Nat.mul_le_mul hc_ge2 hc_ge2
          _ = c ^ 2 := (sq c).symm
      omega
    have hM_pos : 0 < M := by
      by_contra hM0
      have h0 : M = 0 := by omega
      rw [h0, mul_zero] at hPairs_le_mul
      have hpos : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨q₀⟩ : Nonempty {p : Pairs // prodMap p = x₀} := Fintype.card_pos_iff.mp hM_pos
    let H : Subgroup S := Subgroup.centralizer ({x₀.1} : Set S)
    have hH_ne_top : H ≠ ⊤ := centralizer_singleton_ne_top hnc x₀.2
    let u₀ : S := q₀.1.1.1.1
    let v₀ : S := q₀.1.1.2.1
    have hu₀_sq : u₀ * u₀ = 1 := hK_sq q₀.1.1.1
    have hv₀_sq : v₀ * v₀ = 1 := hK_sq q₀.1.1.2
    have huv₀ : u₀ * v₀ = x₀.1 := congrArg Subtype.val q₀.2
    let fibToCent (q : {p : Pairs // prodMap p = x₀}) : H :=
      ⟨u₀ * q.1.1.1.1, by
        rw [Subgroup.mem_centralizer_iff]
        intro z hz; rw [Set.mem_singleton_iff.mp hz]
        let u : S := q.1.1.1.1
        let v : S := q.1.1.2.1
        have hu_sq : u * u = 1 := hK_sq q.1.1.1
        have hv_sq : v * v = 1 := hK_sq q.1.1.2
        have huv : u * v = x₀.1 := congrArg Subtype.val q.2
        have hx_inv1 : v₀ * u₀ = x₀.1⁻¹ := by
          apply mul_left_cancel (a := x₀.1)
          rw [mul_inv_cancel, ← huv₀]
          calc (u₀ * v₀) * (v₀ * u₀) = u₀ * (v₀ * v₀) * u₀ := by group
            _ = 1 := by rw [hv₀_sq, mul_one, hu₀_sq]
        have hx_inv2 : v * u = x₀.1⁻¹ := by
          apply mul_left_cancel (a := x₀.1)
          rw [mul_inv_cancel, ← huv]
          calc (u * v) * (v * u) = u * (v * v) * u := by group
            _ = 1 := by rw [hv_sq, mul_one, hu_sq]
        have hstep1 : x₀.1 * u₀ = u₀ * x₀.1⁻¹ := by
          rw [← hx_inv1, ← huv₀, mul_assoc]
        have hstep2 : x₀.1⁻¹ * u = u * x₀.1 := by
          rw [← hx_inv2, ← huv]
          calc (v * u) * u = v * (u * u) := by group
            _ = v := by rw [hu_sq, mul_one]
            _ = (u * u) * v := by rw [hu_sq, one_mul]
            _ = u * (u * v) := by group
        calc x₀.1 * (u₀ * u) = (x₀.1 * u₀) * u := (mul_assoc _ _ _).symm
          _ = (u₀ * x₀.1⁻¹) * u := by rw [hstep1]
          _ = u₀ * (x₀.1⁻¹ * u) := mul_assoc _ _ _
          _ = u₀ * (u * x₀.1) := by rw [hstep2]
          _ = (u₀ * u) * x₀.1 := (mul_assoc _ _ _).symm⟩
    have hfib_inj : Function.Injective fibToCent := by
      intro q₁ q₂ hq
      have heq_mul : u₀ * q₁.1.1.1.1 = u₀ * q₂.1.1.1.1 := congrArg Subtype.val hq
      have heq_u : q₁.1.1.1.1 = q₂.1.1.1.1 := mul_left_cancel heq_mul
      have huv₁ : q₁.1.1.1.1 * q₁.1.1.2.1 = x₀.1 := congrArg Subtype.val q₁.2
      have huv₂ : q₂.1.1.1.1 * q₂.1.1.2.1 = x₀.1 := congrArg Subtype.val q₂.2
      rw [heq_u] at huv₁
      have heq_v : q₁.1.1.2.1 = q₂.1.1.2.1 := mul_left_cancel (huv₁.trans huv₂.symm)
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext (Subtype.ext heq_u) (Subtype.ext heq_v)
    let _ : Fintype H := Fintype.ofFinite _
    have hM_le_H : M ≤ Nat.card H := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective fibToCent hfib_inj
    -- Pure `ℕ` arithmetic conclusion: `H.index ≤ c ^ 2`
    let k := Nat.card H
    let d := H.index
    have hdk : d * k = n := H.index_mul_card
    have hPairs_le_k : m * (m - 1) ≤ (n - 1) * k :=
      hPairs_le_mul.trans (Nat.mul_le_mul_left (n - 1) hM_le_H)
    have hineq1 : n * (n - c) ≤ (n - 1) * k * c ^ 2 := by
      have lhs_eq : n * (n - c) = m * (m - 1) * c ^ 2 := by
        rw [← hmc]
        cases m with
        | zero => omega
        | succ m' =>
          have hsub : (m' + 1) * c - c = m' * c := by
            rw [Nat.succ_mul, Nat.add_sub_cancel]
          rw [hsub, Nat.add_sub_cancel]
          ring
      rw [lhs_eq]
      exact Nat.mul_le_mul_right (c ^ 2) hPairs_le_k
    have hineq2 : n * (d * (n - c)) ≤ n * ((n - 1) * c ^ 2) := by
      calc n * (d * (n - c)) = d * (n * (n - c)) := by ring
        _ ≤ d * ((n - 1) * k * c ^ 2) := Nat.mul_le_mul_left d hineq1
        _ = (d * k) * ((n - 1) * c ^ 2) := by ring
        _ = n * ((n - 1) * c ^ 2) := by rw [hdk]
    have hineq3 : d * (n - c) ≤ (n - 1) * c ^ 2 :=
      Nat.le_of_mul_le_mul_left hineq2 hn_pos
    have hd_le : d ≤ c ^ 2 := by
      by_contra hd_gt
      have hd_ge : c ^ 2 + 1 ≤ d := by omega
      set r := n - c
      have hn_eq : n = r + c := by omega
      have hr_ge : c ^ 3 ≤ r := by omega
      have hc2_pos : 0 < c ^ 2 := Nat.pow_pos (by omega)
      have hlt_strict : (n - 1) * c ^ 2 < n * c ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by omega) hc2_pos
      have hge_chain : n * c ^ 2 ≤ d * r := by
        calc n * c ^ 2 = (r + c) * c ^ 2 := by rw [hn_eq]
          _ = r * c ^ 2 + c ^ 3 := by ring
          _ ≤ r * c ^ 2 + r := Nat.add_le_add_left hr_ge _
          _ = (c ^ 2 + 1) * r := by ring
          _ ≤ d * r := Nat.mul_le_mul_right r hd_ge
      omega
    exact ⟨H, hH_ne_top, hd_le, two_mul_card_dvd_index_factorial hnc H hH_ne_top⟩

end OMA.BrauerFowler

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro S _ _ _ hnc t₀ ht₀
  exact OMA.BrauerFowler.brauer_fowler_index_bound S hnc t₀ ht₀
