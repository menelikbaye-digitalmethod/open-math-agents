import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

namespace M2Aut

variable {G : Type*} [Group G]

def centralLayer (G : Type*) [Group G] : Subgroup G where
  carrier := {x | x ∈ Subgroup.center G ∧ x ^ 2 = 1}
  one_mem' := ⟨Subgroup.one_mem _, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
    have hab : Commute a b := (Subgroup.mem_center_iff.mp ha b).symm
    exact ⟨Subgroup.mul_mem _ ha hb, by rw [hab.mul_pow, ha2, hb2, one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, ha2⟩
    exact ⟨Subgroup.inv_mem _ ha, by rw [inv_pow, ha2, inv_one]⟩

instance centralLayer_characteristic : (centralLayer G).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  change e x ∈ centralLayer G
  refine ⟨Subgroup.characteristic_iff_le_comap.mp
    (inferInstance : (Subgroup.center G).Characteristic) e hx.1, ?_⟩
  rw [← map_pow, hx.2, map_one]

def quotientAut (A : Subgroup G) [A.Characteristic] : MulAut G →* MulAut (G ⧸ A) where
  toFun e := QuotientGroup.congr A A e
    (Subgroup.characteristic_iff_map_eq.mp inferInstance e)
  map_one' := by
    apply MulEquiv.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g => rfl
  map_mul' e f := by
    apply MulEquiv.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g => rfl

def layerMap (A : Subgroup G) [A.Characteristic] :
    MulAut G →* MulAut A × MulAut (G ⧸ A) :=
  (MulAut.characteristic A).prod (quotientAut A)

lemma layer_injective (A : Subgroup G) [A.Characteristic]
    (ha2 : ∀ a ∈ A, a ^ 2 = 1) (p : ℕ) (hcop : Nat.Coprime 2 p)
    (H : Subgroup (MulAut G)) (hH : IsPGroup p H) :
    Function.Injective ((layerMap A).comp H.subtype) := by
  let f := (layerMap A).comp H.subtype
  have hk (s : H) (hs : f s = 1) : s = 1 := by
    have hr := congrArg Prod.fst hs
    have hq := congrArg Prod.snd hs
    change (MulAut.characteristic A) s.val = 1 at hr
    change quotientAut A s.val = 1 at hq
    have hfix (a : G) (ha : a ∈ A) : s.val a = a := by
      have h := congrArg (fun e : MulAut A => (e ⟨a, ha⟩).val) hr
      exact h
    have hs2 : s.val ^ 2 = 1 := by
      apply MulEquiv.ext
      intro g
      change s.val (s.val g) = g
      have hqg := congrArg (fun e : MulAut (G ⧸ A) => e ((QuotientGroup.mk' A) g)) hq
      change (QuotientGroup.mk' A) (s.val g) = (QuotientGroup.mk' A) g at hqg
      let a : G := g⁻¹ * s.val g
      have ha : a ∈ A := by
        apply (QuotientGroup.eq_one_iff a).mp
        change (QuotientGroup.mk' A) (g⁻¹ * s.val g) = 1
        rw [map_mul, map_inv, hqg, inv_mul_cancel]
      have he : s.val g = g * a := by dsimp [a]; group
      calc
        s.val (s.val g) = s.val (g * a) := congrArg s.val he
        _ = s.val g * a := by rw [map_mul, hfix a ha]
        _ = g * (a * a) := by rw [he, mul_assoc]
        _ = g := by rw [← pow_two, ha2 a ha, mul_one]
    have hsH : s ^ 2 = 1 := Subtype.ext hs2
    obtain ⟨k, hkp⟩ := hH s
    have hd : orderOf s ∣ Nat.gcd 2 (p ^ k) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hsH) (orderOf_dvd_of_pow_eq_one hkp)
    rw [(hcop.pow_right k).gcd_eq_one] at hd
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
  intro x y hxy
  have he : f (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  exact mul_inv_eq_one.mp (hk (x * y⁻¹) he)

end M2Aut


open scoped BigOperators

namespace M2Aut

def Pair (p r : ℕ) : Prop := (p = 3 ∧ r = 2) ∨ (p = 5 ∧ r = 4) ∨ (p = 7 ∧ r = 3)

lemma pair_prime {p r : ℕ} (h : Pair p r) : p.Prime := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma pair_odd {p r : ℕ} (h : Pair p r) : Odd p := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma period_mod {p r : ℕ} (h : Pair p r) (j : ℕ) :
    2 ^ j % p = 2 ^ (j % r) % p := by
  have hp : 1 < p := (pair_prime h).one_lt
  have ht : 2 ^ r % p = 1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  calc
    2 ^ j % p = (2 ^ (j % r) * (2 ^ r) ^ (j / r)) % p := by
      congr 1
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = 2 ^ (j % r) % p := by
      rw [Nat.mul_mod, Nat.pow_mod (2 ^ r), ht, one_pow, Nat.mod_eq_of_lt hp, mul_one, Nat.mod_mod]

lemma no_dvd {p r j : ℕ} (h : Pair p r) (hj : ¬r ∣ j) : ¬p ∣ 2 ^ j - 1 := by
  intro hd
  have hcong : 1 % p = 2 ^ j % p :=
    (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow j 2 (by decide))).mpr hd
  rw [period_mod h] at hcong
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hr := Nat.mod_lt j (by decide : 0 < 2)
    have hn : j % 2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hj
    interval_cases he : j % 2 <;> norm_num [he] at *
  · have hr := Nat.mod_lt j (by decide : 0 < 4)
    have hn : j % 4 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hj
    interval_cases he : j % 4 <;> norm_num [he] at *
  · have hr := Nat.mod_lt j (by decide : 0 < 3)
    have hn : j % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hj
    interval_cases he : j % 3 <;> norm_num [he] at *

lemma base_val {p r : ℕ} (h : Pair p r) : padicValNat p (2 ^ r - 1) = 1 := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  have hn : 2 ^ r - 1 ≠ 0 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hd : p ^ 1 ∣ 2 ^ r - 1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hnd : ¬p ^ 2 ∣ 2 ^ r - 1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hl := (padicValNat_dvd_iff_le hn).mp hd
  have hu : ¬2 ≤ padicValNat p (2 ^ r - 1) := by
    intro he
    exact hnd ((padicValNat_dvd_iff_le hn).mpr he)
  omega

lemma val_bound {p r : ℕ} (h : Pair p r) (j : ℕ) :
    padicValNat p (2 ^ j - 1) ≤ (if r ∣ j then 1 else 0) + padicValNat p j := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  by_cases hj : j = 0
  · simp [hj]
  by_cases hd : r ∣ j
  · rw [if_pos hd]
    obtain ⟨q, hq⟩ := hd
    have hr : r ≠ 0 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hq0 : q ≠ 0 := by intro hz; simp [hz] at hq; exact hj hq
    have hx : 1 < 2 ^ r := Nat.one_lt_pow hr (by decide)
    have hd0 : p ∣ 2 ^ r - 1 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hn0 : ¬p ∣ 2 ^ r := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hv := padicValNat.pow_sub_pow (pair_odd h) hx hd0 hn0 hq0
    simp only [one_pow] at hv
    rw [base_val h] at hv
    rw [hq, pow_mul, hv, padicValNat.mul hr hq0]
    omega
  · rw [if_neg hd, padicValNat.eq_zero_of_not_dvd (no_dvd h hd)]
    omega

lemma count_multiples {p r : ℕ} (h : Pair p r) (b : ℕ) :
    (∑ i ∈ Finset.range b, if r ∣ i + 1 then 1 else 0) = b / r := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs with hd
      · have : (b + 1) % _ = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
        omega
      · have : (b + 1) % _ ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hd
        omega

lemma factorial_val_sum (p b : ℕ) [Fact p.Prime] :
    padicValNat p b.factorial = ∑ i ∈ Finset.range b, padicValNat p (i + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero b),
      ih, Finset.sum_range_succ]
    omega

lemma sum_val_bound {p r : ℕ} (h : Pair p r) (b : ℕ) :
    (∑ i ∈ Finset.range b, padicValNat p (2 ^ (i + 1) - 1)) ≤ b := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  have hh := Finset.sum_le_sum (s := Finset.range b)
    (fun i _ => val_bound h (i + 1))
  rw [Finset.sum_add_distrib, count_multiples h, ← factorial_val_sum] at hh
  have hf := sub_one_mul_padicValNat_factorial (p := p) b
  have hf' : (p - 1) * padicValNat p b.factorial ≤ b := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end M2Aut

open scoped BigOperators

namespace M2Aut

lemma val_prod (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma gl_val_bound {p r : ℕ} (h : Pair p r) (b : ℕ) :
    padicValNat p (Nat.card (Matrix.GeneralLinearGroup (Fin b) (ZMod 2))) ≤ b := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  have hc : Fintype.card (ZMod 2) = 2 := by decide
  rw [Matrix.card_GL_field (𝔽 := ZMod 2) b, hc, Fin.prod_univ_eq_prod_range (fun i : ℕ => 2 ^ b - 2 ^ i) b]
  rw [val_prod]
  · have h2 : padicValNat p 2 = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    calc
      (∑ i ∈ Finset.range b, padicValNat p (2 ^ b - 2 ^ i)) =
          ∑ i ∈ Finset.range b, padicValNat p (2 ^ (b - i) - 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < b := Finset.mem_range.mp hi
        have hp : 0 < 2 ^ i := pow_pos (by decide) _
        have hx : 1 < 2 ^ (b - i) := Nat.one_lt_pow (by omega) (by decide)
        have he : 2 ^ b - 2 ^ i = 2 ^ i * (2 ^ (b - i) - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [he, padicValNat.mul (by omega) (by omega), padicValNat.pow, h2,
          mul_zero, zero_add]
      _ = ∑ i ∈ Finset.range b, padicValNat p (2 ^ (b - 1 - i + 1) - 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have he : b - i = b - 1 - i + 1 := by omega
        rw [he]
      _ = ∑ i ∈ Finset.range b, padicValNat p (2 ^ (i + 1) - 1) :=
        Finset.sum_range_reflect (fun i => padicValNat p (2 ^ (i + 1) - 1)) b
      _ ≤ b := sum_val_bound h b
  · intro i hi
    apply Nat.sub_ne_zero_of_lt
    exact Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hi)

lemma gl_pgroup_bound {p r : ℕ} (h : Pair p r) (b : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin b) (ZMod 2)))
    (hH : IsPGroup p H) : Nat.card H ≤ p ^ b := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
  have hd : p ^ k ∣ Nat.card (Matrix.GeneralLinearGroup (Fin b) (ZMod 2)) := by
    rw [← hk]
    exact Subgroup.card_subgroup_dvd_card H
  have hn : Nat.card (Matrix.GeneralLinearGroup (Fin b) (ZMod 2)) ≠ 0 :=
    Nat.card_pos.ne'
  have hle := (padicValNat_dvd_iff_le hn).mp hd
  rw [hk]
  exact Nat.pow_le_pow_right (pair_prime h).pos (hle.trans (gl_val_bound h b))

variable {G : Type*}

noncomputable def linearAut [CommGroup G]
    [Module (ZMod 2) (Additive G)] :
    MulAut G →* (Additive G ≃ₗ[ZMod 2] Additive G) where
  toFun e := { e.toAdditive with map_smul' := ZMod.map_smul e.toAdditive }
  map_one' := by ext x; rfl
  map_mul' e f := by ext x; rfl

lemma linearAut_injective [CommGroup G] [Module (ZMod 2) (Additive G)] :
    Function.Injective (linearAut (G := G)) := by
  intro e f h
  apply MulEquiv.ext
  intro x
  exact congrArg (fun z : Additive G ≃ₗ[ZMod 2] Additive G =>
    (z (Additive.ofMul x)).toMul) h

lemma elementary_bound [Group G] [Finite G] {p r : ℕ} (h : Pair p r) (b : ℕ)
    (hc : Nat.card G = 2 ^ b) (hcomm : ∀ x y : G, x * y = y * x)
    (hexp : ∀ x : G, x ^ 2 = 1) (H : Subgroup (MulAut G)) (hH : IsPGroup p H) :
    Nat.card H ≤ p ^ b := by
  classical
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule
    (fun x => by
      change Additive.ofMul (x.toMul ^ 2) = Additive.ofMul 1
      exact congrArg Additive.ofMul (hexp x.toMul))
  letI : Module.Finite (ZMod 2) (Additive G) :=
    Module.Finite.of_fg_top (Submodule.fg_def.mpr
      ⟨Set.univ, Set.toFinite _, Submodule.span_univ⟩)
  have hd : Module.finrank (ZMod 2) (Additive G) = b := by
    have he := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive G)
    have hk : Nat.card (ZMod 2) = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hk] at he
    have he' : 2 ^ Module.finrank (ZMod 2) (Additive G) = 2 ^ b :=
      he.symm.trans hc
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) he'
  let B := Module.finBasisOfFinrankEq (ZMod 2) (Additive G) hd
  let E := (Matrix.GeneralLinearGroup.toLin' B).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive G))
  let f : MulAut G →* Matrix.GeneralLinearGroup (Fin b) (ZMod 2) :=
    E.symm.toMonoidHom.comp linearAut
  have hi : Function.Injective f :=
    E.symm.injective.comp linearAut_injective
  have hh := gl_pgroup_bound h b (H.map f) (hH.map f)
  have he : Nat.card H = Nat.card (H.map f) := by
    exact Nat.card_congr (H.equivMapOfInjective f hi).toEquiv
  rw [he]
  exact hh

end M2Aut

namespace M2Aut

universe u

lemma pgroup_bound {p r : ℕ} (hp : Pair p r) (b : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = 2 ^ b →
      ∀ H : Subgroup (MulAut G), IsPGroup p H → Nat.card H ≤ p ^ b := by
  classical
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro G instG instFin hc H hH
    let A := centralLayer G
    by_cases htop : A = ⊤
    · apply elementary_bound hp b hc
      · intro x y
        have hx : x ∈ A := by rw [htop]; trivial
        exact (Subgroup.mem_center_iff.mp hx.1 y).symm
      · intro x
        have hx : x ∈ A := by rw [htop]; trivial
        exact hx.2
      · exact hH
    · letI : Fact (Nat.Prime 2) := ⟨by decide⟩
      have hG2 : IsPGroup 2 G := IsPGroup.of_card hc
      letI : Nontrivial G := by
        by_contra hn
        letI : Subsingleton G := not_nontrivial_iff_subsingleton.mp hn
        apply htop
        apply top_unique
        intro x _
        have hx : x = 1 := Subsingleton.elim _ _
        rw [hx]
        exact A.one_mem
      letI : Nontrivial (Subgroup.center G) := hG2.center_nontrivial
      have hC := hG2.to_subgroup (Subgroup.center G)
      obtain ⟨k, hk, hkc⟩ := hC.nontrivial_iff_card.mp inferInstance
      have hdC : 2 ∣ Nat.card (Subgroup.center G) := by
        rw [hkc]
        exact dvd_pow_self _ (by omega)
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdC
      have hz2 : z.val ^ 2 = 1 := by
        have he : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
        exact congrArg Subtype.val he
      have hzA : z.val ∈ A := ⟨z.property, hz2⟩
      have hzne : z.val ≠ 1 := by
        intro he
        have he' : z = 1 := Subtype.ext he
        simp [he'] at hz
      letI : Nontrivial A := ⟨⟨⟨z.val, hzA⟩, 1,
        fun he => hzne (congrArg Subtype.val he)⟩⟩
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hG2.to_subgroup A)
      obtain ⟨c, hc'⟩ := IsPGroup.iff_card.mp
        (hG2.of_surjective (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A))
      have habc : a + c = b := by
        apply Nat.pow_right_injective (by decide : 2 ≤ 2)
        change 2 ^ (a + c) = 2 ^ b
        rw [pow_add, ← ha, ← hc', mul_comm, ← Subgroup.card_eq_card_quotient_mul_card_subgroup A, hc]
      have ha0 : 0 < a := by
        have hnt : 1 < Nat.card A := Finite.one_lt_card
        rw [ha] at hnt
        by_contra hn
        have he : a = 0 := by omega
        simp [he] at hnt
      have hc0 : 0 < c := by
        by_contra hn
        have he : c = 0 := by omega
        have hi : A.index = 1 := by
          change Nat.card (G ⧸ A) = 1
          simpa [he] using hc'
        exact htop (Subgroup.index_eq_one.mp hi)
      let f := MulAut.characteristic A
      let g := quotientAut A
      let HA := H.map f
      let HQ := H.map g
      have hHA : Nat.card HA ≤ p ^ a :=
        ih a (by omega) A ha HA (hH.map f)
      have hHQ : Nat.card HQ ≤ p ^ c :=
        ih c (by omega) (G ⧸ A) hc' HQ (hH.map g)
      let d : H → HA × HQ := fun s =>
        (⟨f s.val, ⟨s.val, s.property, rfl⟩⟩, ⟨g s.val, ⟨s.val, s.property, rfl⟩⟩)
      have hcop : Nat.Coprime 2 p := by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hd : Function.Injective d := by
        intro x y hxy
        apply layer_injective A (fun a ha => ha.2) p hcop H hH
        exact Prod.ext
          (congrArg (fun s : HA × HQ => s.1.val) hxy)
          (congrArg (fun s : HA × HQ => s.2.val) hxy)
      calc
        Nat.card H ≤ Nat.card (HA × HQ) := Nat.card_le_card_of_injective d hd
        _ = Nat.card HA * Nat.card HQ := Nat.card_prod _ _
        _ ≤ p ^ a * p ^ c := Nat.mul_le_mul hHA hHQ
        _ = p ^ b := by rw [← pow_add, habc]

end M2Aut

open scoped Pointwise

namespace M2Aut

variable {X : Type*} [Group X] [Finite X]

lemma class_in_sylow (p : ℕ) [Fact p.Prime] (P : Sylow p X) (x : X) (hx : x ^ p = 1) :
    ∃ y : P, ConjClasses.mk y.val = ConjClasses.mk x := by
  classical
  have hd : Nat.card (Subgroup.zpowers x) ∣ p ^ 1 := by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one hx
  have hpg : IsPGroup p (Subgroup.zpowers x) := IsPGroup.of_card_dvd_pow hd
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  have hxQ : x ∈ Q := hQ (Subgroup.mem_zpowers x)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X P Q
  rw [← hg] at hxQ
  change x ∈ (MulAut.conj g) • (P : Subgroup X) at hxQ
  have hm : x ∈ (MulAut.conj g) • (P : Set X) := hxQ
  obtain ⟨y, hy, he⟩ := hm
  refine ⟨⟨y, hy⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
  exact isConj_iff.mpr ⟨g, he⟩

lemma class_count (p : ℕ) [Fact p.Prime] (P : Sylow p X) :
    Nat.card {c : ConjClasses X // ∃ x : X,
      ConjClasses.mk x = c ∧ x ≠ 1 ∧ x ^ p = 1} ≤ Nat.card P := by
  classical
  let C := {c : ConjClasses X // ∃ x : X,
    ConjClasses.mk x = c ∧ x ≠ 1 ∧ x ^ p = 1}
  have hf (c : C) : ∃ y : P, ConjClasses.mk y.val = c.val := by
    obtain ⟨x, he, _, hx⟩ := c.property
    obtain ⟨y, hy⟩ := class_in_sylow p P x hx
    exact ⟨y, hy.trans he⟩
  let f : C → P := fun c => Classical.choose (hf c)
  have hi : Function.Injective f := by
    intro c d hcd
    apply Subtype.ext
    calc
      c.val = ConjClasses.mk (f c).val := (Classical.choose_spec (hf c)).symm
      _ = ConjClasses.mk (f d).val := congrArg (fun y : P => ConjClasses.mk y.val) hcd
      _ = d.val := Classical.choose_spec (hf d)
  exact Nat.card_le_card_of_injective f hi

lemma final_bound {G : Type*} [Group G] [Finite G]
    (b : ℕ) (hc : Nat.card G = 2 ^ b) :
    Nat.card {c : ConjClasses (MulAut G) // ∃ x : MulAut G,
      ConjClasses.mk x = c ∧ x ≠ 1 ∧ x ^ 3 = 1} ≤ 2 ^ (3 * b) := by
  classical
  have hr : Pair 3 2 := Or.inl ⟨rfl, rfl⟩
  letI : Fact (Nat.Prime 3) := ⟨pair_prime hr⟩
  let P : Sylow 3 (MulAut G) := default
  calc
    Nat.card {c : ConjClasses (MulAut G) // ∃ x : MulAut G,
        ConjClasses.mk x = c ∧ x ≠ 1 ∧ x ^ 3 = 1} ≤ Nat.card P := class_count 3 P
    _ ≤ 3 ^ b := pgroup_bound hr b G hc P.toSubgroup P.isPGroup'
    _ ≤ 8 ^ b := Nat.pow_le_pow_left (show 3 ≤ 8 by decide) b
    _ = 2 ^ (3 * b) := (pow_mul 2 3 b).symm

end M2Aut


namespace M2Lower

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

structure Twist (B : V →+ V →+ W) where
  left : V
  right : W

namespace Twist

variable (B : V →+ V →+ W)

lemma eq_of_coords {x y : Twist B} (hl : x.left = y.left) (hr : x.right = y.right) :
    x = y := by
  cases x
  cases y
  cases hl
  cases hr
  rfl

instance : Group (Twist B) where
  mul x y := ⟨x.left + y.left, x.right + y.right + B x.left y.left⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.left, -x.right + B x.left x.left⟩
  mul_assoc x y z := by
    apply eq_of_coords
    · exact add_assoc _ _ _
    · change (x.right + y.right + B x.left y.left) + z.right +
          B (x.left + y.left) z.left =
        x.right + (y.right + z.right + B y.left z.left) + B x.left (y.left + z.left)
      simp only [map_add, AddMonoidHom.add_apply]
      abel
  one_mul x := by
    apply eq_of_coords
    · exact zero_add _
    · change 0 + x.right + B 0 x.left = x.right
      simp only [zero_add, map_zero, AddMonoidHom.zero_apply, add_zero]
  mul_one x := by
    apply eq_of_coords
    · exact add_zero _
    · change x.right + 0 + B x.left 0 = x.right
      simp only [add_zero, map_zero]
  inv_mul_cancel x := by
    apply eq_of_coords
    · exact neg_add_cancel _
    · change (-x.right + B x.left x.left) + x.right + B (-x.left) x.left = 0
      simp only [map_neg, AddMonoidHom.neg_apply]
      abel

lemma left_mul (x y : Twist B) : (x * y).left = x.left + y.left := rfl
lemma right_mul (x y : Twist B) :
    (x * y).right = x.right + y.right + B x.left y.left := rfl
lemma left_inv (x : Twist B) : (x⁻¹).left = -x.left := rfl
lemma right_inv (x : Twist B) : (x⁻¹).right = -x.right + B x.left x.left := rfl

def coordinates : Twist B ≃ V × W where
  toFun x := (x.left, x.right)
  invFun x := ⟨x.1, x.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance [Finite V] [Finite W] : Finite (Twist B) :=
  Finite.of_equiv (V × W) (coordinates B).symm

lemma card : Nat.card (Twist B) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (coordinates B), Nat.card_prod]

def projection : Twist B →* Multiplicative V where
  toFun x := Multiplicative.ofAdd x.left
  map_one' := rfl
  map_mul' := fun _ _ => rfl

lemma central (w : W) : (⟨0, w⟩ : Twist B) ∈ Subgroup.center (Twist B) := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply eq_of_coords
  · simp only [left_mul, add_zero, zero_add]
  · change x.right + w + B x.left 0 = w + x.right + B 0 x.left
    simp only [map_zero, AddMonoidHom.zero_apply, add_zero, add_comm]

open scoped commutatorElement in
lemma commutator (x y : Twist B) :
    ⁅x, y⁆ = ⟨0, B x.left y.left - B y.left x.left⟩ := by
  apply eq_of_coords
  · change ((x.left + y.left) + -x.left) + -y.left = 0
    abel
  · change (((x.right + y.right + B x.left y.left) +
          (-x.right + B x.left x.left) + B (x.left + y.left) (-x.left)) +
        (-y.right + B y.left y.left)) +
      B ((x.left + y.left) + -x.left) (-y.left) =
        B x.left y.left - B y.left x.left
    simp only [map_add, map_neg, AddMonoidHom.add_apply, AddMonoidHom.neg_apply]
    abel

lemma square (hV : ∀ v : V, v + v = 0) (hW : ∀ w : W, w + w = 0) (x : Twist B) :
    x * x = ⟨0, B x.left x.left⟩ := by
  apply eq_of_coords
  · exact hV _
  · change x.right + x.right + B x.left x.left = B x.left x.left
    rw [hW, zero_add]

end Twist
end M2Lower


open scoped BigOperators

namespace M2Lower

abbrev K := ZMod 2
abbrev Vec (d : ℕ) := Fin d → K
abbrev Positions (d : ℕ) := (j : Fin d) × Fin (j.val + 1)
abbrev Param (d s : ℕ) := Positions d → Vec s

def Full {d s : ℕ} (t : Param d s) : Prop :=
  Submodule.span K (Set.range t) = ⊤

lemma bit_cases (x : K) : x = 0 ∨ x = 1 := by
  revert x
  decide

lemma twice_zero {d : ℕ} (v : Vec d) : v + v = 0 := by
  funext i
  change v i + v i = 0
  rcases bit_cases (v i) with h | h <;> rw [h] <;> decide

lemma vec_card (d : ℕ) : Nat.card (Vec d) = 2 ^ d := by
  have h : Fintype.card K = 2 := by decide
  simp only [Vec, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, h]

def row {d : ℕ} (l : Positions d) : Fin d :=
  ⟨l.2.val, (Nat.le_of_lt_succ l.2.isLt).trans_lt l.1.isLt⟩

def column {d : ℕ} (l : Positions d) : Fin d := l.1

lemma row_le_column {d : ℕ} (l : Positions d) : (row l).val ≤ (column l).val :=
  Nat.le_of_lt_succ l.2.isLt

lemma position_injective {d : ℕ} :
    Function.Injective (fun l : Positions d => (row l, column l)) := by
  rintro ⟨j, i⟩ ⟨j', i'⟩ h
  have hj : j = j' := congrArg Prod.snd h
  subst j'
  have hi : i = i' := Fin.ext (congrArg (fun z => z.1.val) h)
  subst i'
  rfl

def pairing {d s : ℕ} (t : Param d s) (x y : Vec d) : Vec s :=
  ∑ l : Positions d, (x (row l) * y (column l)) • t l

def bilinear {d s : ℕ} (t : Param d s) : Vec d →+ Vec d →+ Vec s where
  toFun x :=
    { toFun := fun y => pairing t x y
      map_zero' := by simp [pairing]
      map_add' := by
        intro y z
        simp [pairing, mul_add, add_smul, Finset.sum_add_distrib] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    simp [pairing]
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro z
    simp [pairing, add_mul, add_smul, Finset.sum_add_distrib]

def quadratic {d s : ℕ} (t : Param d s) (x : Vec d) : Vec s :=
  bilinear t x x

def bit {d : ℕ} (i : Fin d) : Vec d := Pi.single i 1

def diagonal {d : ℕ} (i : Fin d) : Positions d :=
  ⟨i, ⟨i.val, Nat.lt_succ_self i.val⟩⟩

lemma row_diagonal {d : ℕ} (i : Fin d) : row (diagonal i) = i := rfl
lemma column_diagonal {d : ℕ} (i : Fin d) : column (diagonal i) = i := rfl

lemma pairing_bits {d s : ℕ} (t : Param d s) (i j : Fin d) (hij : i.val ≤ j.val) :
    bilinear t (bit i) (bit j) = t ⟨j, ⟨i.val, Nat.lt_succ_of_le hij⟩⟩ := by
  classical
  let l0 : Positions d := ⟨j, ⟨i.val, Nat.lt_succ_of_le hij⟩⟩
  have hr0 : row l0 = i := rfl
  have hc0 : column l0 = j := rfl
  change (∑ l : Positions d, (bit i (row l) * bit j (column l)) • t l) = t l0
  trans (bit i (row l0) * bit j (column l0)) • t l0
  · apply Finset.sum_eq_single l0
    · intro l _ hne
      by_cases hr : row l = i
      · by_cases hc : column l = j
        · exfalso
          apply hne
          exact position_injective (Prod.ext (hr.trans hr0.symm) (hc.trans hc0.symm))
        · simp [bit, hc, Ne.symm hc]
      · simp [bit, hr, Ne.symm hr]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · simp [bit, hr0, hc0]

lemma pairing_bits_below {d s : ℕ} (t : Param d s) (i j : Fin d)
    (hij : j.val < i.val) : bilinear t (bit i) (bit j) = 0 := by
  classical
  change (∑ l : Positions d, (bit i (row l) * bit j (column l)) • t l) = 0
  apply Finset.sum_eq_zero
  intro l _
  by_cases hr : row l = i
  · by_cases hc : column l = j
    · have h := row_le_column l
      rw [hr, hc] at h
      omega
    · simp [bit, hc, Ne.symm hc]
  · simp [bit, hr, Ne.symm hr]

lemma pairing_position {d s : ℕ} (t : Param d s) (l : Positions d) :
    bilinear t (bit (row l)) (bit (column l)) = t l := by
  have h := pairing_bits t (row l) (column l) (row_le_column l)
  have he : (⟨column l, ⟨(row l).val, Nat.lt_succ_of_le (row_le_column l)⟩⟩ :
      Positions d) = l := position_injective (Prod.ext rfl rfl)
  exact h.trans (congrArg t he)

theorem quadratic_injective {d s : ℕ} :
    Function.Injective (quadratic : Param d s → Vec d → Vec s) := by
  intro t u h
  have hdiag (i : Fin d) : t (diagonal i) = u (diagonal i) := by
    have hi := congrFun h (bit i)
    change bilinear t (bit i) (bit i) = bilinear u (bit i) (bit i) at hi
    rw [pairing_bits t i i le_rfl, pairing_bits u i i le_rfl] at hi
    exact hi
  funext l
  by_cases he : row l = column l
  · have hl : l = diagonal (column l) := position_injective
      (Prod.ext (he.trans (row_diagonal _).symm) (column_diagonal _).symm)
    rw [hl]
    exact hdiag _
  · have hv : (row l).val ≠ (column l).val := fun e => he (Fin.ext e)
    have hlt : (row l).val < (column l).val := by
      have hh := row_le_column l
      omega
    have hp (v : Param d s) := pairing_position v l
    have hz (v : Param d s) :=
      pairing_bits_below v (column l) (row l) hlt
    have hsum := congrFun h (bit (row l) + bit (column l))
    change bilinear t (bit (row l) + bit (column l)) (bit (row l) + bit (column l)) =
      bilinear u (bit (row l) + bit (column l)) (bit (row l) + bit (column l)) at hsum
    simp only [map_add, AddMonoidHom.add_apply, hp, hz, zero_add, add_zero, ← add_assoc,
      pairing_bits t (row l) (row l) le_rfl,
      pairing_bits u (row l) (row l) le_rfl,
      pairing_bits t (column l) (column l) le_rfl,
      pairing_bits u (column l) (column l) le_rfl] at hsum
    change (t (diagonal (row l)) + t l) + t (diagonal (column l)) =
      (u (diagonal (row l)) + u l) + u (diagonal (column l)) at hsum
    rw [hdiag, hdiag] at hsum
    exact add_left_cancel (add_right_cancel hsum)

lemma twist_square {d s : ℕ} (t : Param d s) (x : Twist (bilinear t)) :
    x * x = ⟨0, quadratic t x.left⟩ :=
  Twist.square (bilinear t) twice_zero twice_zero x

end M2Lower


open scoped commutatorElement

namespace M2Lower

def squareSubgroup (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure (Set.range (fun x : G => x * x))

lemma square_member {G : Type*} [Group G] (x : G) : x * x ∈ squareSubgroup G :=
  Subgroup.subset_closure ⟨x, rfl⟩

lemma square_map {G H : Type*} [Group G] [Group H] (f : G →* H) :
    squareSubgroup G ≤ (squareSubgroup H).comap f := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x, rfl⟩
  change f (x * x) ∈ squareSubgroup H
  rw [f.map_mul]
  exact square_member _

lemma commutator_square_member {G : Type*} [Group G] (x y : G) :
    ⁅x, y⁆ ∈ squareSubgroup G := by
  let S := squareSubgroup G
  have h := S.mul_mem (S.mul_mem (square_member x) (square_member (x⁻¹ * y)))
    (S.inv_mem (square_member y))
  have he : (x * x * ((x⁻¹ * y) * (x⁻¹ * y))) * (y * y)⁻¹ = ⁅x, y⁆ := by
    simp only [commutatorElement_def]
    group
  rwa [he] at h

lemma fiber_mul {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (B : V →+ V →+ W) (v w : W) :
    (⟨0, v⟩ : Twist B) * ⟨0, w⟩ = ⟨0, v + w⟩ := by
  apply Twist.eq_of_coords
  · simp only [Twist.left_mul, zero_add]
  · change v + w + B 0 0 = v + w
    simp only [map_zero, AddMonoidHom.zero_apply, add_zero]

theorem squares_eq_kernel {d s : ℕ} (t : Param d s) (ht : Full t) :
    squareSubgroup (Twist (bilinear t)) = (Twist.projection (bilinear t)).ker := by
  change Submodule.span K (Set.range t) = ⊤ at ht
  let G := Twist (bilinear t)
  let S := squareSubgroup G
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    change (x * x).left = 0
    exact twice_zero x.left
  · have hcoef (l : Positions d) : (⟨0, t l⟩ : G) ∈ S := by
      by_cases he : row l = column l
      · have hq : quadratic t (bit (row l)) = t l := by
          simpa only [quadratic, he] using pairing_position t l
        have h := square_member (⟨bit (row l), 0⟩ : G)
        rw [twist_square t] at h
        simpa only [hq] using h
      · have hv : (row l).val ≠ (column l).val := fun e => he (Fin.ext e)
        have hlt : (row l).val < (column l).val := by
          have hh := row_le_column l
          omega
        have h := commutator_square_member
          (⟨bit (row l), 0⟩ : G) (⟨bit (column l), 0⟩ : G)
        rw [Twist.commutator] at h
        have hp := pairing_position t l
        have hz := pairing_bits_below t (column l) (row l) hlt
        simpa only [hp, hz, sub_zero] using h
    let W' : Submodule K (Vec s) :=
      { carrier := {w | (⟨0, w⟩ : G) ∈ S}
        zero_mem' := S.one_mem
        add_mem' := by
          intro a b ha hb
          change (⟨0, a + b⟩ : G) ∈ S
          rw [← fiber_mul (bilinear t)]
          exact S.mul_mem ha hb
        smul_mem' := by
          intro c w hw
          rcases bit_cases c with hc | hc
          · rw [hc, zero_smul]
            exact S.one_mem
          · rw [hc, one_smul]
            exact hw }
    have hspan : Submodule.span K (Set.range t) ≤ W' := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      exact hcoef l
    have hall (w : Vec s) : w ∈ W' := by
      apply hspan
      rw [ht]
      trivial
    rintro ⟨v, w⟩ hv
    change v = 0 at hv
    subst v
    exact hall w

end M2Lower

namespace M2Lower

lemma iso_fiber_left {d s : ℕ} {t u : Param d s} (ht : Full t) (hu : Full u)
    (e : Twist (bilinear t) ≃* Twist (bilinear u)) (w : Vec s) :
    (e ⟨0, w⟩).left = 0 := by
  have h : (⟨0, w⟩ : Twist (bilinear t)) ∈ squareSubgroup (Twist (bilinear t)) := by
    rw [squares_eq_kernel t ht]
    rfl
  have hh := square_map e.toMonoidHom h
  rw [squares_eq_kernel u hu] at hh
  exact hh

lemma iso_left_depends {d s : ℕ} {t u : Param d s} (ht : Full t) (hu : Full u)
    (e : Twist (bilinear t) ≃* Twist (bilinear u)) (x : Twist (bilinear t)) :
    (e x).left = (e ⟨x.left, 0⟩).left := by
  have hx : x = (⟨x.left, 0⟩ : Twist (bilinear t)) * ⟨0, x.right⟩ := by
    apply Twist.eq_of_coords
    · simp only [Twist.left_mul, add_zero]
    · change x.right = 0 + x.right + bilinear t x.left 0
      simp only [zero_add, map_zero, add_zero]
  calc
    (e x).left = (e ((⟨x.left, 0⟩ : Twist (bilinear t)) * ⟨0, x.right⟩)).left :=
      congrArg (fun z => (e z).left) hx
    _ = _ := by
      rw [e.map_mul, Twist.left_mul, iso_fiber_left ht hu e, add_zero]

def isoBase {d s : ℕ} {t u : Param d s} (ht : Full t) (hu : Full u)
    (e : Twist (bilinear t) ≃* Twist (bilinear u)) : Vec d →+ Vec d where
  toFun v := (e ⟨v, 0⟩).left
  map_zero' := by
    change (e 1).left = 0
    rw [e.map_one]
    rfl
  map_add' v w := by
    have h := congrArg Twist.left (e.map_mul
      (⟨v, 0⟩ : Twist (bilinear t)) ⟨w, 0⟩)
    rw [iso_left_depends ht hu e, Twist.left_mul] at h
    exact h

def isoFiber {d s : ℕ} {t u : Param d s} (ht : Full t) (hu : Full u)
    (e : Twist (bilinear t) ≃* Twist (bilinear u)) : Vec s →+ Vec s where
  toFun w := (e ⟨0, w⟩).right
  map_zero' := by
    change (e 1).right = 0
    rw [e.map_one]
    rfl
  map_add' v w := by
    have h := congrArg Twist.right (e.map_mul
      (⟨0, v⟩ : Twist (bilinear t)) ⟨0, w⟩)
    simp only [fiber_mul, Twist.right_mul, iso_fiber_left ht hu e,
      map_zero, AddMonoidHom.zero_apply, add_zero] at h
    exact h

lemma iso_fiber_eq {d s : ℕ} {t u : Param d s} (ht : Full t) (hu : Full u)
    (e : Twist (bilinear t) ≃* Twist (bilinear u)) (w : Vec s) :
    e ⟨0, w⟩ = ⟨0, isoFiber ht hu e w⟩ :=
  Twist.eq_of_coords (bilinear u) (iso_fiber_left ht hu e w) rfl

def isoBaseEquiv {d s : ℕ} {t u : Param d s} (ht : Full t) (hu : Full u)
    (e : Twist (bilinear t) ≃* Twist (bilinear u)) : Vec d ≃+ Vec d where
  toFun := isoBase ht hu e
  invFun := isoBase hu ht e.symm
  map_add' := (isoBase ht hu e).map_add
  left_inv v := by
    change (e.symm ⟨(e ⟨v, 0⟩).left, 0⟩).left = v
    rw [← iso_left_depends hu ht e.symm (e ⟨v, 0⟩), e.symm_apply_apply]
  right_inv v := by
    change (e ⟨(e.symm ⟨v, 0⟩).left, 0⟩).left = v
    rw [← iso_left_depends ht hu e (e.symm ⟨v, 0⟩), e.apply_symm_apply]

def isoFiberEquiv {d s : ℕ} {t u : Param d s} (ht : Full t) (hu : Full u)
    (e : Twist (bilinear t) ≃* Twist (bilinear u)) : Vec s ≃+ Vec s where
  toFun := isoFiber ht hu e
  invFun := isoFiber hu ht e.symm
  map_add' := (isoFiber ht hu e).map_add
  left_inv w := by
    change (e.symm ⟨0, isoFiber ht hu e w⟩).right = w
    rw [← iso_fiber_eq ht hu e w, e.symm_apply_apply]
  right_inv w := by
    change (e ⟨0, isoFiber hu ht e.symm w⟩).right = w
    rw [← iso_fiber_eq hu ht e.symm w, e.apply_symm_apply]

lemma iso_quadratic {d s : ℕ} {t u : Param d s} (ht : Full t) (hu : Full u)
    (e : Twist (bilinear t) ≃* Twist (bilinear u)) (v : Vec d) :
    isoFiberEquiv ht hu e (quadratic t v) =
      quadratic u (isoBaseEquiv ht hu e v) := by
  have h := congrArg Twist.right (e.map_mul
    (⟨v, 0⟩ : Twist (bilinear t)) ⟨v, 0⟩)
  rw [twist_square t, twist_square u] at h
  exact h

lemma iso_targets_unique {d s : ℕ} {t u v : Param d s}
    (ht : Full t) (hu : Full u) (hv : Full v)
    (e : Twist (bilinear t) ≃* Twist (bilinear u))
    (f : Twist (bilinear t) ≃* Twist (bilinear v))
    (ha : isoBaseEquiv ht hu e = isoBaseEquiv ht hv f)
    (hb : isoFiberEquiv ht hu e = isoFiberEquiv ht hv f) : u = v := by
  apply quadratic_injective
  funext y
  obtain ⟨x, rfl⟩ := (isoBaseEquiv ht hu e).surjective y
  rw [← iso_quadratic ht hu e, ha, ← iso_quadratic ht hv f, hb]

end M2Lower


namespace M2Lower

lemma K_card : Nat.card K = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma vec_finrank (s : ℕ) : Module.finrank K (Vec s) = s := by
  simp only [Vec, Module.finrank_pi, Fintype.card_fin]

instance finite_dual (s : ℕ) : Finite (Vec s →ₗ[K] K) :=
  Finite.of_injective (fun f : Vec s →ₗ[K] K => (f : Vec s → K)) DFunLike.coe_injective

lemma dual_card (s : ℕ) : Nat.card (Vec s →ₗ[K] K) = 2 ^ s := by
  rw [Module.natCard_eq_pow_finrank (K := K), Subspace.dual_finrank_eq, vec_finrank, K_card]

def autoLinear {s : ℕ} (e : Vec s ≃+ Vec s) : Vec s →ₗ[K] Vec s where
  toFun := e
  map_add' := e.map_add
  map_smul' c v := by
    rcases bit_cases c with rfl | rfl <;> simp

lemma auto_bound (s : ℕ) : Nat.card (Vec s ≃+ Vec s) ≤ 2 ^ (s * s) := by
  classical
  let code : (Vec s ≃+ Vec s) → Fin s → Vec s :=
    fun e i => autoLinear e ((Pi.basisFun K (Fin s)) i)
  have hinj : Function.Injective code := by
    intro e f h
    have he : autoLinear e = autoLinear f :=
      (Pi.basisFun K (Fin s)).ext (fun i => congrFun h i)
    apply AddEquiv.ext
    intro v
    exact LinearMap.congr_fun he v
  have h := Nat.card_le_card_of_injective code hinj
  simpa only [Nat.card_fun, Nat.card_fin, vec_card, K_card, ← pow_mul] using h

lemma functional_surjective {s : ℕ} (f : Vec s →ₗ[K] K) (hf : f ≠ 0) :
    Function.Surjective f := by
  have hx : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hx
  have h1 : f x = 1 := (bit_cases (f x)).resolve_left hx
  intro c
  refine ⟨c • x, ?_⟩
  simp only [map_smul, h1, smul_eq_mul, mul_one]

lemma functional_kernel_card {s : ℕ} (f : Vec s →ₗ[K] K) (hf : f ≠ 0) :
    Nat.card (LinearMap.ker f) = 2 ^ (s - 1) := by
  have hr : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr (functional_surjective f hf)
  have hh := f.finrank_range_add_finrank_ker
  rw [hr, finrank_top, CommSemiring.finrank_self, vec_finrank] at hh
  have hk : Module.finrank K (LinearMap.ker f) = s - 1 := by omega
  rw [Module.natCard_eq_pow_finrank (K := K), hk, K_card]

lemma nonfull_functional {d s : ℕ} {t : Param d s} (ht : ¬ Full t) :
    ∃ f : Vec s →ₗ[K] K, f ≠ 0 ∧ ∀ l, f (t l) = 0 := by
  classical
  have hp : Submodule.span K (Set.range t) < ⊤ := lt_top_iff_ne_top.mpr ht
  obtain ⟨f, hf, hmap⟩ :=
    (Submodule.span K (Set.range t)).exists_dual_map_eq_bot_of_lt_top hp inferInstance
  refine ⟨f, hf, fun l => ?_⟩
  have h : f (t l) ∈ (Submodule.span K (Set.range t)).map f :=
    Submodule.mem_map.mpr ⟨t l, Submodule.subset_span ⟨l, rfl⟩, rfl⟩
  rw [hmap] at h
  exact h

lemma parameter_card (d s : ℕ) :
    Nat.card (Param d s) = 2 ^ (s * Fintype.card (Positions d)) := by
  rw [Nat.card_fun, vec_card, Nat.card_eq_fintype_card, ← pow_mul]

lemma bad_bound (d s : ℕ) :
    Nat.card {t : Param d s // ¬ Full t} ≤
      2 ^ s * (2 ^ (s - 1)) ^ Fintype.card (Positions d) := by
  classical
  let D := {f : Vec s →ₗ[K] K // f ≠ 0}
  letI := Fintype.ofFinite D
  have existF (t : {t : Param d s // ¬ Full t}) :
      ∃ f : D, ∀ l, f.val (t.val l) = 0 := by
    obtain ⟨f, hf, h⟩ := nonfull_functional t.property
    exact ⟨⟨f, hf⟩, h⟩
  let encode : {t : Param d s // ¬ Full t} →
      (f : D) × (Positions d → LinearMap.ker f.val) :=
    fun t => ⟨(existF t).choose,
      fun l => ⟨t.val l, (existF t).choose_spec l⟩⟩
  have hinj : Function.Injective encode := by
    intro t u h
    apply Subtype.ext
    funext l
    have hh := congrArg
      (fun z : (f : D) × (Positions d → LinearMap.ker f.val) => (z.2 l).val) h
    exact hh
  have hcard := Nat.card_le_card_of_injective encode hinj
  have hsum : Nat.card ((f : D) × (Positions d → LinearMap.ker f.val)) =
      Nat.card D * (2 ^ (s - 1)) ^ Fintype.card (Positions d) := by
    have hker (f : D) : Nat.card (LinearMap.ker f.val) = 2 ^ (s - 1) :=
      functional_kernel_card f.val f.property
    have hterm (f : D) : Nat.card (Positions d → LinearMap.ker f.val) =
        (2 ^ (s - 1)) ^ Fintype.card (Positions d) := by
      rw [Nat.card_fun, hker f, Nat.card_eq_fintype_card]
    rw [Nat.card_sigma]
    simp_rw [hterm]
    simp only [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hd : Nat.card D ≤ 2 ^ s :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (dual_card s)
  exact hcard.trans (hsum.le.trans (Nat.mul_le_mul_right _ hd))

lemma full_half (d s : ℕ) (hs : 1 ≤ s) (hk : s + 1 ≤ Fintype.card (Positions d)) :
    2 ^ (s * Fintype.card (Positions d)) ≤ 2 * Nat.card {t : Param d s // Full t} := by
  classical
  have hb := bad_bound d s
  have hexp : 1 + s + (s - 1) * Fintype.card (Positions d) ≤
      s * Fintype.card (Positions d) := by
    have hh : s - 1 + 1 = s := by omega
    have he := congrArg (fun z : ℕ => z * Fintype.card (Positions d)) hh
    nlinarith only [he, hk]
  have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
  have hbad : 2 * Nat.card {t : Param d s // ¬ Full t} ≤
      2 ^ (s * Fintype.card (Positions d)) := by
    calc
      _ ≤ 2 * (2 ^ s * (2 ^ (s - 1)) ^ Fintype.card (Positions d)) :=
        Nat.mul_le_mul_left _ hb
      _ = 2 ^ (1 + s + (s - 1) * Fintype.card (Positions d)) := by
        simp only [pow_add, pow_mul, pow_one, mul_assoc]
      _ ≤ _ := hp
  have hall : Nat.card {t : Param d s // Full t} +
      Nat.card {t : Param d s // ¬ Full t} =
        2 ^ (s * Fintype.card (Positions d)) := by
    rw [← parameter_card]
    have hle := Fintype.card_subtype_le (@Full d s)
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    omega
  omega

end M2Lower


open CategoryTheory

namespace M2Lower

def Classes (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}

def twistClass {d s : ℕ} (t : Param d s) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Twist (bilinear t)))

lemma twist_card {d s : ℕ} (t : Param d s) :
    Nat.card (Twist (bilinear t)) = 2 ^ (d + s) := by
  rw [Twist.card, vec_card, vec_card, pow_add]

lemma twistClass_mem {d s : ℕ} (t : Param d s) :
    twistClass t ∈ Classes (2 ^ (d + s)) :=
  ⟨FiniteGrp.of (Twist (bilinear t)), twist_card t, rfl⟩

lemma twistClass_iso {d s : ℕ} {t u : Param d s} (h : twistClass t = twistClass u) :
    Nonempty (Twist (bilinear t) ≃* Twist (bilinear u)) := by
  obtain ⟨e⟩ := Quotient.exact h
  exact ⟨((inducedFunctor FiniteGrp.toGrp).mapIso e).groupIsoToMulEquiv⟩

def fullClass {d s : ℕ} (t : {t : Param d s // Full t}) : Classes (2 ^ (d + s)) :=
  ⟨twistClass t.val, twistClass_mem t.val⟩

lemma class_fiber_bound {d s : ℕ} (q : Classes (2 ^ (d + s))) :
    Nat.card {t : {t : Param d s // Full t} // fullClass t = q} ≤
      2 ^ (d * d + s * s) := by
  classical
  let F := {t : {t : Param d s // Full t} // fullClass t = q}
  by_cases hn : Nonempty F
  · let a : F := Classical.choice hn
    have he (b : F) : Nonempty
        (Twist (bilinear a.val.val) ≃* Twist (bilinear b.val.val)) := by
      apply twistClass_iso
      exact congrArg Subtype.val (a.property.trans b.property.symm)
    let e (b : F) := (he b).some
    let encode : F → (Vec d ≃+ Vec d) × (Vec s ≃+ Vec s) :=
      fun b => (isoBaseEquiv a.val.property b.val.property (e b),
        isoFiberEquiv a.val.property b.val.property (e b))
    have hinj : Function.Injective encode := by
      intro b c h
      have heq : b.val.val = c.val.val := iso_targets_unique
        a.val.property b.val.property c.val.property (e b) (e c)
        (congrArg Prod.fst h) (congrArg Prod.snd h)
      exact Subtype.ext (Subtype.ext heq)
    calc
      Nat.card F ≤ Nat.card ((Vec d ≃+ Vec d) × (Vec s ≃+ Vec s)) :=
        Nat.card_le_card_of_injective encode hinj
      _ = Nat.card (Vec d ≃+ Vec d) * Nat.card (Vec s ≃+ Vec s) := Nat.card_prod _ _
      _ ≤ 2 ^ (d * d) * 2 ^ (s * s) := Nat.mul_le_mul (auto_bound d) (auto_bound s)
      _ = _ := (pow_add _ _ _).symm
  · haveI : IsEmpty F := not_nonempty_iff.mp hn
    simp only [Nat.card_of_isEmpty, zero_le]

lemma full_class_bound {d s : ℕ} (hfinite : (Classes (2 ^ (d + s))).Finite) :
    Nat.card {t : Param d s // Full t} ≤
      (Classes (2 ^ (d + s))).ncard * 2 ^ (d * d + s * s) := by
  classical
  letI : Finite (Classes (2 ^ (d + s))) := hfinite
  letI := Fintype.ofFinite (Classes (2 ^ (d + s)))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (@fullClass d s)), Nat.card_sigma]
  calc
    _ ≤ ∑ q : Classes (2 ^ (d + s)), 2 ^ (d * d + s * s) :=
      Finset.sum_le_sum (fun q _ => class_fiber_bound q)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

lemma lower_code_bound {d s : ℕ} (hs : 1 ≤ s)
    (hk : s + 1 ≤ Fintype.card (Positions d))
    (hfinite : (Classes (2 ^ (d + s))).Finite) :
    2 ^ (s * Fintype.card (Positions d)) ≤
      2 * (Classes (2 ^ (d + s))).ncard * 2 ^ (d * d + s * s) :=
  (full_half d s hs hk).trans <| by
    simpa only [mul_assoc] using Nat.mul_le_mul_left 2 (full_class_bound hfinite)

end M2Lower


open scoped BigOperators

namespace M2Lower

lemma positions_card (d : ℕ) : 2 * Fintype.card (Positions d) = d * (d + 1) := by
  classical
  have hs (n : ℕ) : 2 * (∑ i ∈ Finset.range n, (i + 1)) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith only [ih]
  have hc : Fintype.card (Positions d) = ∑ i ∈ Finset.range d, (i + 1) := by
    unfold Positions
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 1) d
  rw [hc]
  exact hs d

lemma lower_dimensions (m : ℕ) (hm : 7 ≤ m) :
    ∃ d s : ℕ, d + s = m ∧ 3 ≤ s ∧ s ≤ d ∧
      ∀ k : ℕ, 2 * k = d * (d + 1) →
        s + 1 ≤ k ∧ 2 * m ^ 3 + 27 * (d ^ 2 + s ^ 2 + 1) ≤
          27 * s * k + 12 * m ^ 2 := by
  obtain ⟨q, r, hr, heq⟩ : ∃ q r : ℕ, r < 3 ∧ m = 3 * q + 7 + r := by
    refine ⟨(m - 7) / 3, (m - 7) % 3, Nat.mod_lt _ (by decide), ?_⟩
    have h := Nat.mod_add_div (m - 7) 3
    omega
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · have he : m = 3 * q + 7 := by omega
    subst m
    refine ⟨2 * q + 4, q + 3, by omega, by omega, by omega, ?_⟩
    intro k hk
    have hks := congrArg (fun z : ℕ => (q + 3) * z) hk
    constructor
    · nlinarith only [hk, Nat.zero_le q, Nat.zero_le (q * q)]
    · nlinarith only [hks, Nat.zero_le q]
  · have he : m = 3 * q + 8 := by omega
    subst m
    refine ⟨2 * q + 5, q + 3, by omega, by omega, by omega, ?_⟩
    intro k hk
    have hks := congrArg (fun z : ℕ => (q + 3) * z) hk
    constructor
    · nlinarith only [hk, Nat.zero_le q, Nat.zero_le (q * q)]
    · nlinarith only [hks, Nat.zero_le q]
  · have he : m = 3 * q + 9 := by omega
    subst m
    refine ⟨2 * q + 5, q + 4, by omega, by omega, by omega, ?_⟩
    intro k hk
    have hks := congrArg (fun z : ℕ => (q + 4) * z) hk
    constructor
    · nlinarith only [hk, Nat.zero_le q, Nat.zero_le (q * q)]
    · nlinarith only [hks, Nat.zero_le q]

end M2Lower


namespace M2Lower

lemma classes_positive (m : ℕ) (hf : (Classes (2 ^ m)).Finite) :
    1 ≤ (Classes (2 ^ m)).ncard := by
  letI : Finite (Multiplicative (Vec m)) :=
    Finite.of_equiv (Vec m) Multiplicative.ofAdd
  have hn : (Classes (2 ^ m)).Nonempty :=
    ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0})
      (FiniteGrp.of (Multiplicative (Vec m))),
      FiniteGrp.of (Multiplicative (Vec m)), vec_card m, rfl⟩
  exact (Set.ncard_pos hf).mpr hn

lemma power_budget (R A B C D : ℕ) (hc : 2 ^ A ≤ R * 2 ^ C)
    (he : B + 27 * C ≤ 27 * A + D) :
    2 ^ B ≤ R ^ 27 * 2 ^ D := by
  have hp := Nat.pow_le_pow_left hc 27
  simp only [mul_pow, ← pow_mul] at hp
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) he
  have hh : 2 ^ B * 2 ^ (27 * C) ≤ (R ^ 27 * 2 ^ D) * 2 ^ (27 * C) := by
    calc
      _ = 2 ^ (B + 27 * C) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (27 * A + D) := hpow
      _ = 2 ^ (A * 27) * 2 ^ D := by rw [pow_add, Nat.mul_comm 27 A]
      _ ≤ (R ^ 27 * 2 ^ (C * 27)) * 2 ^ D := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [Nat.mul_comm C 27]; ring
  exact le_of_mul_le_mul_right hh (Nat.two_pow_pos (27 * C))

lemma lower_budget (R m d s k : ℕ)
    (hc : 2 ^ (s * k) ≤ 2 * R * 2 ^ (d * d + s * s))
    (he : 2 * m ^ 3 + 27 * (d ^ 2 + s ^ 2 + 1) ≤ 27 * s * k + 12 * m ^ 2) :
    2 ^ (2 * m ^ 3) ≤ R ^ 27 * 2 ^ (12 * m ^ 2) := by
  apply power_budget R (s * k) (2 * m ^ 3) (d * d + s * s + 1) (12 * m ^ 2)
  · calc
      _ ≤ 2 * R * 2 ^ (d * d + s * s) := hc
      _ = R * 2 ^ (d * d + s * s + 1) := by rw [pow_succ]; ring
  · nlinarith only [he]

lemma lower_large (m : ℕ) (hm : 7 ≤ m) (hf : (Classes (2 ^ m)).Finite) :
    2 ^ (2 * m ^ 3) ≤ (Classes (2 ^ m)).ncard ^ 27 * 2 ^ (12 * m ^ 2) := by
  obtain ⟨d, s, hds, hs, hsd, hdims⟩ := lower_dimensions m hm
  obtain ⟨hk, hbudget⟩ := hdims (Fintype.card (Positions d)) (positions_card d)
  have hc := lower_code_bound (by omega : 1 ≤ s) hk (by rwa [hds])
  rw [hds] at hc
  exact lower_budget _ m d s _ hc hbudget

theorem higman_lower (m : ℕ) (hm : 3 ≤ m) (hf : (Classes (2 ^ m)).Finite) :
    2 ^ (2 * m ^ 3) ≤ (Classes (2 ^ m)).ncard ^ 27 * 2 ^ (12 * m ^ 2) := by
  by_cases hlarge : 7 ≤ m
  · exact lower_large m hlarge hf
  · have hpos := classes_positive m hf
    have hexp : 2 * m ^ 3 ≤ 12 * m ^ 2 := by
      interval_cases m <;> norm_num at *
    calc
      _ ≤ 2 ^ (12 * m ^ 2) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ _ := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)

end M2Lower


namespace M2Lower

instance finite_group_structures (n : ℕ) : Finite (Group (Fin n)) := by
  apply Finite.of_injective (fun S : Group (Fin n) => S.mul)
  intro S T h
  exact Group.ext h

noncomputable def tableClass (n : ℕ) (S : Group (Fin n)) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) := by
  letI : Group (Fin n) := S
  exact Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Fin n))

lemma classes_all_finite (n : ℕ) : (Classes n).Finite := by
  classical
  let f : Group (Fin n) → Quotient (isIsomorphicSetoid FiniteGrp.{0}) := tableClass n
  apply (Set.finite_range f).subset
  rintro _ ⟨G, hG, rfl⟩
  change Nat.card G = n at hG
  letI : Fintype G := Fintype.ofFinite G
  let e : G ≃ Fin n := Fintype.equivFinOfCardEq (by
    simpa only [Nat.card_eq_fintype_card] using hG)
  let S : Group (Fin n) := e.symm.group
  letI : Group (Fin n) := S
  refine ⟨S, ?_⟩
  change Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Fin n)) =
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G
  apply Quotient.sound
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := (FiniteGrp.of (Fin n)).toGrp) (Y := G.toGrp)
      e.symm.mulEquiv)⟩

theorem higman_lower_tables (m : ℕ) (hm : 3 ≤ m) :
    2 ^ (2 * m ^ 3) ≤ (Classes (2 ^ m)).ncard ^ 27 * 2 ^ (12 * m ^ 2) :=
  higman_lower m hm (classes_all_finite (2 ^ m))

end M2Lower

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  constructor
  · apply Filter.eventually_atTop.2
    refine ⟨3, ?_⟩
    intro m hm
    change 2 ^ (2 * m ^ 3) ≤ (M2Lower.Classes (2 ^ m)).ncard ^ 27 * 2 ^ (12 * m ^ 2)
    exact M2Lower.higman_lower_tables m hm
  · intro G b hc
    exact @M2Aut.final_bound G _ _ b hc
