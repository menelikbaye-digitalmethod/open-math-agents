import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Prod

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H4.R1.H1`.
-/

namespace OMA.CayleyFourDvd

/-- Right regular representation `g ↦ (x ↦ x * g⁻¹)`. -/
def rightRegHom (S : Type*) [Group S] : S →* Equiv.Perm S where
  toFun g :=
    { toFun := fun x => x * g⁻¹
      invFun := fun x => x * g
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  map_one' := by ext x; simp
  map_mul' a b := by
    ext x
    change x * (a * b)⁻¹ = (x * b⁻¹) * a⁻¹
    rw [mul_inv_rev, mul_assoc]

/-- Product of `Equiv.swap (i, false) (i, true)` over a nodup list `l : List α` flips `b` iff `i₀ ∈ l`. -/
lemma list_prod_swap_bool_apply {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (_hn : l.Nodup) (i₀ : α) (b : Bool),
      ((l.map fun i => Equiv.swap (i, false) (i, true)).prod) (i₀, b) =
        if i₀ ∈ l then (i₀, !b) else (i₀, b)
  | [], _, _, _ => by simp
  | a :: l, hn, i₀, b => by
    obtain ⟨ha_not, hnl⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      list_prod_swap_bool_apply l hnl i₀ b]
    by_cases hi : i₀ = a
    · subst hi
      rw [if_neg ha_not, if_pos List.mem_cons_self]
      cases b <;> simp [Equiv.swap_apply_def]
    · by_cases hl : i₀ ∈ l
      · rw [if_pos hl, if_pos (List.mem_cons_of_mem a hl), Equiv.swap_apply_of_ne_of_ne] <;>
          intro h <;> exact hi (congrArg Prod.fst h)
      · have hnot : i₀ ∉ a :: l := fun h => (List.mem_cons.mp h).elim hi hl
        rw [if_neg hl, if_neg hnot, Equiv.swap_apply_of_ne_of_ne] <;>
          intro h <;> exact hi (congrArg Prod.fst h)

/-- Every even-order finite nonabelian simple group has order divisible by `4`. -/
theorem four_dvd_card_of_simple_even (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hev : Even (Nat.card S)) :
    4 ∣ Nat.card S := by
  classical
  by_contra hnot4
  let _ : Fintype S := Fintype.ofFinite S
  have h2_dvd_nat : 2 ∣ Nat.card S := even_iff_two_dvd.mp hev
  have h2_dvd : 2 ∣ Fintype.card S := by rwa [← Nat.card_eq_fintype_card]
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_dvd
  have ht_sq : t * t = 1 := by
    rw [← sq, ← ht_ord]; exact pow_orderOf_eq_one t
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht_sq
  have ht_ne1 : t ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at ht_ord; omega
  let H : Subgroup S := Subgroup.zpowers t
  have hH_card : Nat.card H = 2 := by rw [Nat.card_zpowers, ht_ord]
  have hmem_H : ∀ x : S, x ∈ H ↔ x = 1 ∨ x = t := by
    intro x
    constructor
    · intro hx
      let _ : Fintype H := Fintype.ofFinite H
      let f2 : Bool → H := fun b => if b then ⟨t, Subgroup.mem_zpowers t⟩ else 1
      have hf2_inj : Function.Injective f2 := by
        intro b₁ b₂ h
        cases b₁ <;> cases b₂ <;> dsimp [f2] at h <;> try rfl
        · exact absurd (congrArg Subtype.val h).symm ht_ne1
        · exact absurd (congrArg Subtype.val h) ht_ne1
      have hcH : Fintype.card H = 2 := by rw [← Nat.card_eq_fintype_card, hH_card]
      have hf2_bij : Function.Bijective f2 := (Fintype.bijective_iff_injective_and_card f2).mpr
        ⟨hf2_inj, (Fintype.card_bool).trans hcH.symm⟩
      obtain ⟨b, hb⟩ := hf2_bij.2 ⟨x, hx⟩
      cases b
      · left; exact (congrArg Subtype.val hb).symm
      · right; exact (congrArg Subtype.val hb).symm
    · rintro (rfl | rfl)
      · exact H.one_mem
      · exact Subgroup.mem_zpowers x
  let Q := S ⧸ H
  let _ : Fintype Q := Fintype.ofFinite Q
  let m := Fintype.card Q
  have hm_odd : Odd m := by
    have hmul := H.index_mul_card
    rw [hH_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card (α := Q)] at hmul
    change m * 2 = Nat.card S at hmul
    rw [Nat.odd_iff]
    omega
  let eQ : Fin m ≃ Q := (Fintype.equivFin Q).symm
  -- Build the coset-pair bijection `e : Fin m × Bool ≃ S`!
  let e_to (p : Fin m × Bool) : S := if p.2 then (eQ p.1).out * t else (eQ p.1).out
  have he_mk : ∀ p : Fin m × Bool, (QuotientGroup.mk (e_to p) : Q) = eQ p.1 := by
    rintro ⟨i, b⟩
    cases b
    · dsimp [e_to]; exact QuotientGroup.out_eq' (eQ i)
    · dsimp [e_to]
      have hmk : (QuotientGroup.mk ((eQ i).out * t) : Q) = QuotientGroup.mk (eQ i).out := by
        apply QuotientGroup.eq.mpr
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact H.inv_mem (Subgroup.mem_zpowers t)
      exact hmk.trans (QuotientGroup.out_eq' (eQ i))
  have he_inj : Function.Injective e_to := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hq : eQ i₁ = eQ i₂ :=
      (he_mk (i₁, b₁)).symm.trans ((congrArg QuotientGroup.mk h).trans (he_mk (i₂, b₂)))
    have hi : i₁ = i₂ := eQ.injective hq
    subst hi
    cases b₁ <;> cases b₂ <;> dsimp [e_to] at h
    · rfl
    · exfalso; exact ht_ne1 (mul_left_cancel (h.symm.trans (mul_one (eQ i₁).out).symm))
    · exfalso; exact ht_ne1 (mul_left_cancel (h.trans (mul_one (eQ i₁).out).symm))
    · rfl
  have he_surj : Function.Surjective e_to := by
    intro x
    let q : Q := QuotientGroup.mk x
    let i : Fin m := eQ.symm q
    have hiq : eQ i = q := eQ.apply_symm_apply q
    have hq : (eQ i).out⁻¹ * x ∈ H := by
      rw [hiq]; exact QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    rcases (hmem_H ((eQ i).out⁻¹ * x)).mp hq with h1 | ht_eq
    · refine ⟨(i, false), ?_⟩
      dsimp [e_to]
      calc (eQ i).out = (eQ i).out * 1 := (mul_one _).symm
        _ = (eQ i).out * ((eQ i).out⁻¹ * x) := by rw [h1]
        _ = x := mul_inv_cancel_left _ _
    · refine ⟨(i, true), ?_⟩
      dsimp [e_to]
      calc (eQ i).out * t = (eQ i).out * ((eQ i).out⁻¹ * x) := by rw [ht_eq]
        _ = x := mul_inv_cancel_left _ _
  let e : Fin m × Bool ≃ S := Equiv.ofBijective e_to ⟨he_inj, he_surj⟩
  let flipPerm : Equiv.Perm (Fin m × Bool) :=
    ((List.finRange m).map fun i => Equiv.swap (i, false) (i, true)).prod
  have hconj : e.permCongr flipPerm = rightRegHom S t := by
    ext x
    obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    dsimp [flipPerm]
    rw [list_prod_swap_bool_apply (List.finRange m) (List.nodup_finRange m) i b,
      if_pos (List.mem_finRange i)]
    cases b
    · change (eQ i).out * t = (eQ i).out * t⁻¹
      rw [ht_inv]
    · change (eQ i).out = ((eQ i).out * t) * t⁻¹
      rw [mul_assoc, mul_inv_cancel, mul_one]
  have hsign_flip : Equiv.Perm.sign flipPerm = -1 := by
    dsimp [flipPerm]
    rw [map_list_prod, List.map_map]
    have hconst : (Equiv.Perm.sign ∘ fun i : Fin m => Equiv.swap (i, false) (i, true)) =
        fun _ => (-1 : ℤˣ) := by
      funext i
      exact Equiv.Perm.sign_swap (fun h => Bool.false_ne_true (congrArg Prod.snd h))
    rw [hconst, List.map_const', List.length_finRange, List.prod_replicate]
    exact hm_odd.neg_one_pow
  have hsign_t : Equiv.Perm.sign (rightRegHom S t) = -1 := by
    rw [← hconj, Equiv.Perm.sign_permCongr, hsign_flip]
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp (rightRegHom S)
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    intro htop
    have ht_ker : t ∈ ψ.ker := htop ▸ Subgroup.mem_top t
    have h1 : ψ t = 1 := MonoidHom.mem_ker.mp ht_ker
    change Equiv.Perm.sign (rightRegHom S t) = 1 at h1
    rw [hsign_t] at h1
    revert h1; decide
  have hker_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance).resolve_right hker_ne_top
  have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  exact hnc ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩

end OMA.CayleyFourDvd

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1.H1 :=
  fun S _ _ _ hnc hev => OMA.CayleyFourDvd.four_dvd_card_of_simple_even S hnc hev
