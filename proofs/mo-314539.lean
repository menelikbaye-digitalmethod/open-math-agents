import OMAStatements.S_mo_314539
import Mathlib

open OMA.S_mo_314539

namespace OMA_mo_314539

private structure ModelGroup (k : ℕ) where
  vec : Fin k → ZMod 3
  flip : Bool
  deriving DecidableEq

private def modelEquiv (k : ℕ) : ModelGroup k ≃ (Fin k → ZMod 3) × Bool where
  toFun x := (x.vec, x.flip)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (k : ℕ) : Fintype (ModelGroup k) :=
  Fintype.ofEquiv _ (modelEquiv k).symm

private lemma card_modelGroup (k : ℕ) : Fintype.card (ModelGroup k) = 2 * 3 ^ k := by
  rw [Fintype.card_congr (modelEquiv k), Fintype.card_prod, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, Fintype.card_bool, mul_comm]

private def mgMul {k : ℕ} (a b : ModelGroup k) : ModelGroup k :=
  ⟨if a.flip then a.vec - b.vec else a.vec + b.vec, xor a.flip b.flip⟩

private def mgOne {k : ℕ} : ModelGroup k := ⟨0, false⟩

private def mgInv {k : ℕ} (a : ModelGroup k) : ModelGroup k :=
  ⟨if a.flip then a.vec else -a.vec, a.flip⟩

private instance (k : ℕ) : Group (ModelGroup k) where
  mul := mgMul
  one := mgOne
  inv := mgInv
  mul_assoc a b c := by
    rcases a with ⟨va, ba⟩
    rcases b with ⟨vb, bb⟩
    rcases c with ⟨vc, bc⟩
    change mgMul (mgMul ⟨va, ba⟩ ⟨vb, bb⟩) ⟨vc, bc⟩ = mgMul ⟨va, ba⟩ (mgMul ⟨vb, bb⟩ ⟨vc, bc⟩)
    cases ba <;> cases bb <;> cases bc <;>
      simp [mgMul, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  one_mul a := by
    rcases a with ⟨va, ba⟩
    change mgMul mgOne ⟨va, ba⟩ = ⟨va, ba⟩
    cases ba <;> simp [mgMul, mgOne]
  mul_one a := by
    rcases a with ⟨va, ba⟩
    change mgMul ⟨va, ba⟩ mgOne = ⟨va, ba⟩
    cases ba <;> simp [mgMul, mgOne]
  inv_mul_cancel a := by
    rcases a with ⟨va, ba⟩
    change mgMul (mgInv ⟨va, ba⟩) ⟨va, ba⟩ = mgOne
    cases ba <;> simp [mgMul, mgOne, mgInv]

private lemma modelGroup_mul_def {k : ℕ} (a b : ModelGroup k) :
    a * b = ⟨if a.flip then a.vec - b.vec else a.vec + b.vec, xor a.flip b.flip⟩ := rfl

private lemma modelGroup_one_def {k : ℕ} : (1 : ModelGroup k) = ⟨0, false⟩ := rfl

private lemma modelGroup_inv_def {k : ℕ} (a : ModelGroup k) :
    a⁻¹ = ⟨if a.flip then a.vec else -a.vec, a.flip⟩ := rfl

private lemma zmod3_add_self_add_self (x : ZMod 3) : x + x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod3_add_self_eq_neg (x : ZMod 3) : x + x = -x := by
  fin_cases x <;> decide

private lemma modelGroup_flip_true_sq {k : ℕ} {g : ModelGroup k} (hg : g.flip = true) :
    g ^ 2 = 1 := by
  rcases g with ⟨v, b⟩
  simp only at hg
  subst hg
  rw [pow_two, modelGroup_mul_def]
  simp [modelGroup_one_def]

private lemma modelGroup_flip_true_orderOf {k : ℕ} {g : ModelGroup k} (hg : g.flip = true) :
    orderOf g = 2 := by
  apply orderOf_eq_prime (modelGroup_flip_true_sq hg)
  intro h1
  have : g.flip = false := by rw [h1]; rfl
  rw [hg] at this
  exact Bool.noConfusion this

private lemma modelGroup_flip_false_cube {k : ℕ} {g : ModelGroup k} (hg : g.flip = false) :
    g ^ 3 = 1 := by
  rcases g with ⟨v, b⟩
  simp only at hg
  subst hg
  have hv : v + v + v = 0 := funext fun i => zmod3_add_self_add_self (v i)
  calc
    (⟨v, false⟩ : ModelGroup k) ^ 3 = ⟨v, false⟩ * ⟨v, false⟩ * ⟨v, false⟩ := by
      simp [pow_succ, mul_assoc]
    _ = ⟨v + v + v, false⟩ := by simp [modelGroup_mul_def]
    _ = 1 := by simp [hv, modelGroup_one_def]

private lemma modelGroup_odd_order_flip_false {k n : ℕ} {g : ModelGroup k}
    (hg : g ^ (3 ^ n) = 1) : g.flip = false := by
  cases h : g.flip
  · rfl
  · have h2 : orderOf g = 2 := modelGroup_flip_true_orderOf h
    have hdvd : 2 ∣ 3 ^ n := h2 ▸ orderOf_dvd_of_pow_eq_one hg
    have hcop : Nat.Coprime 2 (3 ^ n) := (by decide : Nat.Coprime 2 3).pow_right n
    have h1 : 2 ∣ 1 := Nat.dvd_gcd (dvd_refl 2) hdvd |>.trans (by rw [hcop.gcd_eq_one])
    omega

private lemma modelGroup_comm_of_flip_false {k : ℕ} {x y : ModelGroup k}
    (hx : x.flip = false) (hy : y.flip = false) : x * y = y * x := by
  rcases x with ⟨vx, bx⟩
  rcases y with ⟨vy, by_⟩
  simp only at hx hy
  subst hx; subst hy
  simp [modelGroup_mul_def, add_comm]

private lemma modelGroup_conj_of_flip_true_false {k : ℕ} {s x : ModelGroup k}
    (hs : s.flip = true) (hx : x.flip = false) : s * x * s⁻¹ = x⁻¹ := by
  rcases s with ⟨vs, bs⟩
  rcases x with ⟨vx, bx⟩
  simp only at hs hx
  subst hs; subst hx
  simp [modelGroup_mul_def, modelGroup_inv_def]

private lemma isRational_modelGroup (k : ℕ) : IsRational (ModelGroup k) := by
  intro g m hm
  cases hf : g.flip
  · by_cases hv : g.vec = 0
    · have hg1 : g = 1 := by
        rcases g with ⟨v, b⟩
        simp only at hf hv
        subst hf; subst hv; rfl
      rw [hg1, one_pow]
    · have hgne : g ≠ 1 := by
        intro h1
        apply hv
        rw [h1]
        rfl
      have hord : orderOf g = 3 :=
        orderOf_eq_prime (modelGroup_flip_false_cube hf) hgne
      rw [hord] at hm
      have hmod : m % 3 = 1 ∨ m % 3 = 2 := by
        have h0 : m % 3 ≠ 0 := by
          intro h0
          have h3 : 3 ∣ m := Nat.dvd_of_mod_eq_zero h0
          have : 3 ∣ Nat.gcd m 3 := Nat.dvd_gcd h3 (dvd_refl 3)
          rw [hm.gcd_eq_one] at this
          omega
        omega
      have hpow : g ^ m = g ^ (m % 3) := by
        rw [← hord, pow_mod_orderOf]
      rw [hpow]
      rcases hmod with h1 | h2
      · rw [h1, pow_one]
      · rw [h2]
        have hsq : g ^ 2 = g⁻¹ := by
          rcases g with ⟨v, b⟩
          simp only at hf
          subst hf
          have h2v : v + v = -v := funext fun i => zmod3_add_self_eq_neg (v i)
          simp [pow_two, modelGroup_mul_def, modelGroup_inv_def, h2v]
        rw [hsq]
        have hconj : (⟨0, true⟩ : ModelGroup k) * g * (⟨0, true⟩ : ModelGroup k)⁻¹ = g⁻¹ :=
          modelGroup_conj_of_flip_true_false rfl hf
        exact (isConj_iff.2 ⟨⟨0, true⟩, hconj⟩).symm
  · have hord : orderOf g = 2 := modelGroup_flip_true_orderOf hf
    rw [hord] at hm
    have hmod : m % 2 = 1 := by
      have h0 : m % 2 ≠ 0 := by
        intro h0
        have h2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero h0
        have : 2 ∣ Nat.gcd m 2 := Nat.dvd_gcd h2 (dvd_refl 2)
        rw [hm.gcd_eq_one] at this
        omega
      omega
    have hpow : g ^ m = g := by
      calc
        g ^ m = g ^ (m % orderOf g) := (pow_mod_orderOf g m).symm
        _ = g ^ 1 := by rw [hord, hmod]
        _ = g := pow_one g
    rw [hpow]

private lemma eq_or_eq_of_card_eq_two {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2) {a b : α} (hab : a ≠ b) (x : α) : x = a ∨ x = b := by
  have hs : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  have huniv : ({a, b} : Finset α) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hs, hcard])
  have hx : x ∈ ({a, b} : Finset α) := by rw [huniv]; exact Finset.mem_univ x
  simpa using hx

private lemma nat_factorization_two_mul_three_pow (k : ℕ) :
    (2 * 3 ^ k).factorization 3 = k := by
  rw [Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply]
  have h2 : (2 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [h2, zero_add, Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
    Finsupp.single_eq_same]

private lemma classify : ∀ k : ℕ, ∀ (G : Type) [Group G] [Fintype G],
    Fintype.card G = 2 * 3 ^ k → IsRational G → Nonempty (G ≃* ModelGroup k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ _ hcard hRat
    classical
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, mul_one] at hcard
      have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨t, ht1⟩ := exists_ne (1 : G)
      have hall : ∀ g : G, g = 1 ∨ g = t :=
        eq_or_eq_of_card_eq_two hcard ht1.symm
      have htt : t * t = 1 := by
        rcases hall (t * t) with h | h
        · exact h
        · exfalso; exact ht1 (mul_left_cancel (h.trans (mul_one t).symm))
      let ψ : ModelGroup 0 ≃* G :=
        { toFun := fun x => if x.flip then t else 1
          invFun := fun g => ⟨0, decide (g ≠ 1)⟩
          left_inv := fun x => by
            rcases x with ⟨v, b⟩
            have hv : v = 0 := Subsingleton.elim _ _
            subst hv
            cases b <;> simp [ht1]
          right_inv := fun g => by
            rcases hall g with rfl | rfl <;> simp [ht1]
          map_mul' := fun x y => by
            rcases x with ⟨vx, bx⟩
            rcases y with ⟨vy, by_⟩
            cases bx <;> cases by_ <;> simp [modelGroup_mul_def, htt] }
      exact ⟨ψ.symm⟩
    · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
      let H : Subgroup G := P.toSubgroup
      have hHcard : Fintype.card H = 3 ^ k := by
        have h1 : Nat.card P = 3 ^ (Nat.card G).factorization 3 := P.card_eq_multiplicity
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard,
          nat_factorization_two_mul_three_pow] at h1
        exact h1
      have hHindex : H.index = 2 := by
        have hmul := H.card_mul_index
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hHcard, hcard] at hmul
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ k) (by linarith)
      have hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hHindex
      have hHneTop : H ≠ ⊤ := by
        intro htop
        rw [htop, Subgroup.index_top] at hHindex
        omega
      obtain ⟨t, htH⟩ : ∃ t : G, t ∉ H := by
        by_contra h
        push Not at h
        apply hHneTop
        exact (Subgroup.eq_top_iff' H).2 h
      have hQ2 : Fintype.card (G ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card]
        exact hHindex
      have ht_coset : ∀ g : G, g ∉ H → t⁻¹ * g ∈ H := by
        intro g hg
        have ht1 : (t : G ⧸ H) ≠ 1 := by
          rwa [ne_eq, QuotientGroup.eq_one_iff]
        have hg1 : (g : G ⧸ H) ≠ 1 := by
          rwa [ne_eq, QuotientGroup.eq_one_iff]
        rcases eq_or_eq_of_card_eq_two hQ2 ht1.symm (g : G ⧸ H) with h | h
        · exact absurd h hg1
        · exact QuotientGroup.eq.1 h.symm
      have hdecomp : ∀ g : G, g ∈ H ∨ ∃ h ∈ H, g = t * h := by
        intro g
        by_cases hg : g ∈ H
        · exact Or.inl hg
        · exact Or.inr ⟨t⁻¹ * g, ht_coset g hg, by group⟩
      have httH : t * t ∈ H := by
        by_contra h
        have := ht_coset (t * t) h
        simp only [inv_mul_cancel_left] at this
        exact htH this
      -- Step 2: Action of t on central elements of H
      have hcentral : ∀ z : G, z ∈ H → (∀ h ∈ H, h * z = z * h) →
          z ^ 3 = 1 ∧ t * z * t⁻¹ = z⁻¹ := by
        intro z hzH hzC
        by_cases hz1 : z = 1
        · subst hz1; simp
        · have hconj_cases : ∀ x : G, IsConj x z → x = z ∨ x = t * z * t⁻¹ := by
            intro x hx
            obtain ⟨c, hc⟩ := isConj_iff.1 hx.symm
            rw [← hc]
            rcases hdecomp c with hcH | ⟨h, hhH, rfl⟩
            · left; rw [hzC c hcH, mul_inv_cancel_right]
            · right
              calc
                t * h * z * (t * h)⁻¹ = t * (h * z * h⁻¹) * t⁻¹ := by group
                _ = t * z * t⁻¹ := by rw [hzC h hhH, mul_inv_cancel_right]
          have hz_pow : z ^ (3 ^ k) = 1 := by
            have h1 : (⟨z, hzH⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
            rw [hHcard] at h1
            exact congr_arg Subtype.val h1
          have hord_dvd : orderOf z ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hz_pow
          have hord_ne1 : orderOf z ≠ 1 := by
            rwa [ne_eq, orderOf_eq_one_iff]
          have hord_pos : 0 < orderOf z := orderOf_pos z
          have hcop2 : Nat.Coprime 2 (orderOf z) :=
            ((by decide : Nat.Coprime 2 3).pow_right k).coprime_dvd_right hord_dvd
          have hsq : z ^ 2 = t * z * t⁻¹ := by
            rcases hconj_cases (z ^ 2) (hRat z 2 hcop2) with h | h
            · exfalso
              have : z * z = z * 1 := by simpa [pow_two] using h
              exact hz1 (mul_left_cancel this)
            · exact h
          have hcopm : Nat.Coprime (orderOf z - 1) (orderOf z) := by
            have heq : orderOf z = (orderOf z - 1) + 1 := (Nat.sub_add_cancel hord_pos).symm
            rw [heq]
            exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
          have hpowm : z ^ (orderOf z - 1) = z⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
          have hinv : z⁻¹ = t * z * t⁻¹ := by
            have hconj_inv : IsConj z⁻¹ z := by
              rw [← hpowm]; exact hRat z (orderOf z - 1) hcopm
            rcases hconj_cases z⁻¹ hconj_inv with h | h
            · exfalso
              have hsq1 : z ^ 2 = 1 := by
                calc
                  z ^ 2 = z * z := pow_two z
                  _ = z⁻¹ * z := congr_arg (· * z) h.symm
                  _ = 1 := inv_mul_cancel z
              have hd2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hsq1
              have hd1 : orderOf z ∣ 1 := by
                have := Nat.dvd_gcd hd2 (dvd_refl (orderOf z))
                rwa [hcop2.gcd_eq_one] at this
              exact hord_ne1 (Nat.eq_one_of_dvd_one hd1)
            · exact h
          have hcube : z ^ 3 = 1 := by
            calc
              z ^ 3 = z ^ 2 * z := pow_succ z 2
              _ = z⁻¹ * z := by rw [hsq, ← hinv]
              _ = 1 := inv_mul_cancel z
          exact ⟨hcube, hinv.symm⟩
      -- Step 3: Z = center(H) as a normal subgroup of G, and H is abelian
      let Z : Subgroup G := (Subgroup.center H).map H.subtype
      have hZ_mem : ∀ z : G, z ∈ Z ↔ z ∈ H ∧ ∀ h ∈ H, h * z = z * h := by
        intro z
        constructor
        · rintro ⟨⟨x, hxH⟩, hxC, rfl⟩
          refine ⟨hxH, fun h hhH => ?_⟩
          have := Subgroup.mem_center_iff.1 hxC ⟨h, hhH⟩
          exact congr_arg Subtype.val this
        · rintro ⟨hzH, hzC⟩
          refine ⟨⟨z, hzH⟩, Subgroup.mem_center_iff.2 fun ⟨h, hhH⟩ => ?_, rfl⟩
          exact Subtype.ext (hzC h hhH)
      have hZ_le_H : Z ≤ H := fun z hz => (hZ_mem z).1 hz |>.1
      have hZnorm : Z.Normal := by
        constructor
        intro z hz g
        obtain ⟨hzH, hzC⟩ := (hZ_mem z).1 hz
        have htz := (hcentral z hzH hzC).2
        rcases hdecomp g with hgH | ⟨h, hhH, rfl⟩
        · rw [hzC g hgH, mul_inv_cancel_right]
          exact hz
        · have heq : t * h * z * (t * h)⁻¹ = z⁻¹ := by
            calc
              t * h * z * (t * h)⁻¹ = t * (h * z * h⁻¹) * t⁻¹ := by group
              _ = t * z * t⁻¹ := by rw [hzC h hhH, mul_inv_cancel_right]
              _ = z⁻¹ := htz
          rw [heq]
          exact Z.inv_mem hz
      have hPgrp : IsPGroup 3 H :=
        IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hHcard])
      have hHnt : Nontrivial H :=
        Fintype.one_lt_card_iff_nontrivial.1 (by
          rw [hHcard]
          have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hkpos
          omega)
      have hZnt : Nontrivial Z := by
        have hCnt : Nontrivial (Subgroup.center H) := hPgrp.center_nontrivial
        obtain ⟨x, hx1⟩ := exists_ne (1 : Subgroup.center H)
        refine ⟨⟨⟨(x.1 : G), ⟨x.1, x.2, rfl⟩⟩, 1, ?_⟩⟩
        intro heq
        apply hx1
        apply Subtype.ext
        apply Subtype.ext
        have hval : (x.1 : G) = 1 := congr_arg Subtype.val heq
        exact hval
      have hZcard_gt1 : 1 < Fintype.card Z := Fintype.one_lt_card_iff_nontrivial.2 hZnt
      have hZdvd : Fintype.card Z ∣ 3 ^ k := by
        rw [← hHcard]
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hZ_le_H
      obtain ⟨r, hrle, hZcard⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).1 hZdvd
      have hrpos : 1 ≤ r := by
        by_contra h
        have hr0 : r = 0 := by omega
        rw [hr0, pow_zero] at hZcard
        omega
      let Q := G ⧸ Z
      have hQcard : Fintype.card Q = 2 * 3 ^ (k - r) := by
        have hmul := Z.index_mul_card
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hZcard, hcard] at hmul
        have hQidx : Fintype.card Q = Z.index := by
          rw [← Nat.card_eq_fintype_card]; rfl
        rw [hQidx]
        have hpow : 2 * 3 ^ k = (2 * 3 ^ (k - r)) * 3 ^ r := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hrle]
        rw [hpow] at hmul
        exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ r) hmul
      have hQrat : IsRational Q := by
        intro q m hm
        let π : G →* Q := QuotientGroup.mk' Z
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
        change IsConj ((π g) ^ m) (π g)
        change Nat.Coprime m (orderOf (π g)) at hm
        by_cases h1 : orderOf (π g) = 1
        · have hpg1 : π g = 1 := orderOf_eq_one_iff.1 h1
          rw [hpg1, one_pow]
        · by_cases h2 : orderOf (π g) = 2
          · rw [h2] at hm
            have hmod : m % 2 = 1 := by
              have h0 : m % 2 ≠ 0 := by
                intro h0
                have hd : 2 ∣ m := Nat.dvd_of_mod_eq_zero h0
                have : 2 ∣ Nat.gcd m 2 := Nat.dvd_gcd hd (dvd_refl 2)
                rw [hm.gcd_eq_one] at this
                omega
              omega
            have hpow : (π g) ^ m = π g := by
              calc
                (π g) ^ m = (π g) ^ (m % orderOf (π g)) := (pow_mod_orderOf (π g) m).symm
                _ = (π g) ^ 1 := by rw [h2, hmod]
                _ = π g := pow_one _
            rw [hpow]
          · have hord_dvd_Q : orderOf (π g) ∣ 2 * 3 ^ (k - r) := by
              rw [← hQcard]
              exact orderOf_dvd_card
            have h3dvd : 3 ∣ orderOf (π g) := by
              by_contra h3ndvd
              have hcop3 : Nat.Coprime (orderOf (π g)) 3 :=
                ((by decide : Nat.Prime 3).coprime_iff_not_dvd.2 h3ndvd).symm
              have hcop3p : Nat.Coprime (orderOf (π g)) (3 ^ (k - r)) := hcop3.pow_right _
              have hd2 : orderOf (π g) ∣ 2 := hcop3p.dvd_of_dvd_mul_right hord_dvd_Q
              have hpos : 0 < orderOf (π g) := orderOf_pos _
              have hle : orderOf (π g) ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
              omega
            have hgmZ : g ^ orderOf (π g) ∈ Z := by
              have : π (g ^ orderOf (π g)) = 1 := by
                rw [map_pow, pow_orderOf_eq_one]
              exact (QuotientGroup.eq_one_iff _).1 this
            have hpow_g : g ^ (orderOf (π g) * 3 ^ r) = 1 := by
              rw [pow_mul]
              have h1' : (⟨g ^ orderOf (π g), hgmZ⟩ : Z) ^ Fintype.card Z = 1 := pow_card_eq_one
              rw [hZcard] at h1'
              exact congr_arg Subtype.val h1'
            have hord_g_dvd : orderOf g ∣ orderOf (π g) * 3 ^ r :=
              orderOf_dvd_of_pow_eq_one hpow_g
            have hcop_m_3 : Nat.Coprime m 3 := hm.coprime_dvd_right h3dvd
            have hcop_m_g : Nat.Coprime m (orderOf g) :=
              (hm.mul_right (hcop_m_3.pow_right r)).coprime_dvd_right hord_g_dvd
            have hconj_g : IsConj (g ^ m) g := hRat g m hcop_m_g
            obtain ⟨c, hc⟩ := isConj_iff.1 hconj_g
            exact isConj_iff.2 ⟨π c, by rw [← map_pow, ← map_mul, ← map_inv, ← map_mul, hc]⟩
      have hkr_lt : k - r < k := by omega
      obtain ⟨eQ⟩ := ih (k - r) hkr_lt Q hQcard hQrat
      let f : G →* ModelGroup (k - r) := eQ.toMonoidHom.comp (QuotientGroup.mk' Z)
      have hf_ker : ∀ x : G, f x = 1 ↔ x ∈ Z := by
        intro x
        change eQ (QuotientGroup.mk x) = 1 ↔ x ∈ Z
        rw [map_eq_one_iff _ eQ.injective, QuotientGroup.eq_one_iff]
      have hf_H : ∀ h ∈ H, (f h).flip = false := by
        intro h hhH
        have hp : h ^ (3 ^ k) = 1 := by
          have h1' : (⟨h, hhH⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
          rw [hHcard] at h1'
          exact congr_arg Subtype.val h1'
        have hfp : (f h) ^ (3 ^ k) = 1 := by rw [← map_pow, hp, map_one]
        exact modelGroup_odd_order_flip_false hfp
      have hf_t : (f t).flip = true := by
        have hf_surj : Function.Surjective f :=
          eQ.surjective.comp QuotientGroup.mk_surjective
        obtain ⟨g, hg⟩ := hf_surj ⟨0, true⟩
        rcases hdecomp g with hgH | ⟨h, hhH, rfl⟩
        · have h1 := hf_H g hgH
          rw [hg] at h1
          exact Bool.noConfusion h1
        · have hfg : (f (t * h)).flip = true := by rw [hg]
          rw [map_mul, modelGroup_mul_def] at hfg
          simp only [hf_H h hhH, Bool.xor_false] at hfg
          exact hfg
      have hHab : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
        intro x hxH y hyH
        let z := x * y * x⁻¹ * y⁻¹
        have hzZ : z ∈ Z := by
          rw [← hf_ker]
          simp only [z, map_mul, map_inv]
          rw [modelGroup_comm_of_flip_false (hf_H x hxH) (hf_H y hyH)]
          group
        have hz1Z : x * (t * x * t⁻¹) ∈ Z := by
          rw [← hf_ker]
          simp only [map_mul, map_inv]
          rw [modelGroup_conj_of_flip_true_false hf_t (hf_H x hxH), mul_inv_cancel]
        have hz2Z : y * (t * y * t⁻¹) ∈ Z := by
          rw [← hf_ker]
          simp only [map_mul, map_inv]
          rw [modelGroup_conj_of_flip_true_false hf_t (hf_H y hyH), mul_inv_cancel]
        let z₁ := x * (t * x * t⁻¹)
        let z₂ := y * (t * y * t⁻¹)
        obtain ⟨hzH, hzC⟩ := (hZ_mem z).1 hzZ
        obtain ⟨hz1H, hz1C⟩ := (hZ_mem z₁).1 hz1Z
        obtain ⟨hz2H, hz2C⟩ := (hZ_mem z₂).1 hz2Z
        have htx : t * x * t⁻¹ = x⁻¹ * z₁ := by simp [z₁]
        have hty : t * y * t⁻¹ = y⁻¹ * z₂ := by simp [z₂]
        have htz_inv : t * z * t⁻¹ = z⁻¹ := (hcentral z hzH hzC).2
        have hz_cube : z ^ 3 = 1 := (hcentral z hzH hzC).1
        have hcomm_x_y : t * z * t⁻¹ = x⁻¹ * y⁻¹ * x * y := by
          have h1 : t * z * t⁻¹ =
              (t * x * t⁻¹) * (t * y * t⁻¹) * (t * x * t⁻¹)⁻¹ * (t * y * t⁻¹)⁻¹ := by
            simp only [z]; group
          rw [h1, htx, hty]
          simp only [mul_inv_rev, inv_inv]
          have h1' : z₁ * y⁻¹ = y⁻¹ * z₁ := (hz1C y⁻¹ (H.inv_mem hyH)).symm
          have h2' : z₁ * z₂ = z₂ * z₁ := (hz1C z₂ hz2H).symm
          have h3' : z₂ * x = x * z₂ := (hz2C x hxH).symm
          calc
            x⁻¹ * z₁ * (y⁻¹ * z₂) * (z₁⁻¹ * x) * (z₂⁻¹ * y)
                = x⁻¹ * (z₁ * y⁻¹) * z₂ * z₁⁻¹ * x * z₂⁻¹ * y := by group
            _ = x⁻¹ * (y⁻¹ * z₁) * z₂ * z₁⁻¹ * x * z₂⁻¹ * y := by rw [h1']
            _ = x⁻¹ * y⁻¹ * (z₁ * z₂) * z₁⁻¹ * x * z₂⁻¹ * y := by group
            _ = x⁻¹ * y⁻¹ * (z₂ * z₁) * z₁⁻¹ * x * z₂⁻¹ * y := by rw [h2']
            _ = x⁻¹ * y⁻¹ * (z₂ * x) * z₂⁻¹ * y := by group
            _ = x⁻¹ * y⁻¹ * (x * z₂) * z₂⁻¹ * y := by rw [h3']
            _ = x⁻¹ * y⁻¹ * x * y := by group
        have hxy_eq : x⁻¹ * y⁻¹ * x * y = z := by
          have hxy : x * y = z * y * x := by simp only [z]; group
          have hyz : y⁻¹ * z = z * y⁻¹ := hzC y⁻¹ (H.inv_mem hyH)
          have hxz : x⁻¹ * z = z * x⁻¹ := hzC x⁻¹ (H.inv_mem hxH)
          calc
            x⁻¹ * y⁻¹ * x * y = x⁻¹ * y⁻¹ * (x * y) := by group
            _ = x⁻¹ * y⁻¹ * (z * y * x) := by rw [hxy]
            _ = x⁻¹ * (y⁻¹ * z) * y * x := by group
            _ = x⁻¹ * (z * y⁻¹) * y * x := by rw [hyz]
            _ = (x⁻¹ * z) * x := by group
            _ = (z * x⁻¹) * x := by rw [hxz]
            _ = z := by group
        have hz_inv_eq : z⁻¹ = z := by rw [← htz_inv, hcomm_x_y, hxy_eq]
        have hz_sq : z ^ 2 = 1 := by
          calc
            z ^ 2 = z * z := pow_two z
            _ = z⁻¹ * z := congr_arg (· * z) hz_inv_eq.symm
            _ = 1 := inv_mul_cancel z
        have hz1 : z = 1 := by
          calc
            z = z ^ 3 * (z ^ 2)⁻¹ := by group
            _ = 1 * 1⁻¹ := by rw [hz_cube, hz_sq]
            _ = 1 := by simp
        have : x * y * x⁻¹ * y⁻¹ = 1 := hz1
        calc
          x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
          _ = y * x := by rw [this, one_mul]
      -- Step 4: Construct G ≃* ModelGroup k
      have hH_all : ∀ h ∈ H, h ^ 3 = 1 ∧ t * h * t⁻¹ = h⁻¹ :=
        fun h hhH => hcentral h hhH (fun h' hh'H => hHab h' hh'H h hhH)
      have htt1 : t * t = 1 := by
        obtain ⟨hc, hi⟩ := hH_all (t * t) httH
        have hfix : t * (t * t) * t⁻¹ = t * t := by group
        have hinv : (t * t)⁻¹ = t * t := hi.symm.trans hfix
        have hsq : (t * t) ^ 2 = 1 := by
          calc
            (t * t) ^ 2 = (t * t) * (t * t) := pow_two (t * t)
            _ = (t * t)⁻¹ * (t * t) := congr_arg (· * (t * t)) hinv.symm
            _ = 1 := inv_mul_cancel (t * t)
        calc
          t * t = (t * t) ^ 3 * ((t * t) ^ 2)⁻¹ := by group
          _ = 1 * 1⁻¹ := by rw [hc, hsq]
          _ = 1 := by simp
      let hHcomm : CommGroup H :=
        { (inferInstance : Group H) with
          mul_comm := fun a b => Subtype.ext (hHab a.1 a.2 b.1 b.2) }
      have h3smul : ∀ a : Additive H, (3 : ℕ) • a = 0 := by
        intro a
        change Additive.ofMul ((Additive.toMul a) ^ 3) = Additive.ofMul 1
        congr 1
        exact Subtype.ext (hH_all (Additive.toMul a).1 (Additive.toMul a).2).1
      have hsmul_mod : ∀ (n : ℕ) (a : Additive H), (n % 3) • a = n • a := by
        intro n a
        calc
          (n % 3) • a = (n / 3) • ((3 : ℕ) • a) + (n % 3) • a := by
            rw [h3smul, smul_zero, zero_add]
          _ = (3 * (n / 3) + n % 3) • a := by rw [add_smul, mul_comm, mul_smul]
          _ = n • a := by rw [Nat.div_add_mod]
      let : Module (ZMod 3) (Additive H) :=
        { smul := fun c a => c.val • a
          one_smul := fun a => by
            change (1 : ZMod 3).val • a = a
            rw [ZMod.val_one, one_smul]
          mul_smul := fun c d a => by
            change (c * d).val • a = c.val • (d.val • a)
            rw [ZMod.val_mul, hsmul_mod, mul_smul]
          smul_zero := fun c => by
            change c.val • (0 : Additive H) = 0
            exact smul_zero _
          smul_add := fun c a b => by
            change c.val • (a + b) = c.val • a + c.val • b
            exact smul_add _ _ _
          add_smul := fun c d a => by
            change (c + d).val • a = c.val • a + d.val • a
            rw [ZMod.val_add, hsmul_mod, add_smul]
          zero_smul := fun a => by
            change (0 : ZMod 3).val • a = 0
            rw [ZMod.val_zero, zero_smul] }
      have : Module.Finite (ZMod 3) (Additive H) :=
        ⟨⟨Finset.univ, eq_top_iff.2 fun x _ =>
          Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_univ x))⟩⟩
      let d := Module.finrank (ZMod 3) (Additive H)
      let eV : Additive H ≃ₗ[ZMod 3] (Fin d → ZMod 3) :=
        (Module.finBasis (ZMod 3) (Additive H)).equivFun
      have hd : d = k := by
        have h1 : Fintype.card (Additive H) = Fintype.card (Fin d → ZMod 3) :=
          Fintype.card_congr eV.toEquiv
        have h2 : Fintype.card (Additive H) = 3 ^ k := by
          simpa [Fintype.card_congr Additive.toMul] using hHcard
        have h3 : Fintype.card (Fin d → ZMod 3) = 3 ^ d := by
          rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
        rw [h2, h3] at h1
        exact (Nat.pow_right_injective (by norm_num : 1 < 3) h1).symm
      let eFin : (Fin k → ZMod 3) ≃ₗ[ZMod 3] (Fin d → ZMod 3) :=
        LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) (finCongr hd)
      let eH : (Fin k → ZMod 3) ≃ H :=
        (eFin.trans eV.symm).toEquiv.trans Additive.toMul
      have heH_add : ∀ v w : Fin k → ZMod 3, eH (v + w) = eH v * eH w := by
        intro v w
        change Additive.toMul (eV.symm (eFin (v + w))) =
          Additive.toMul (eV.symm (eFin v)) * Additive.toMul (eV.symm (eFin w))
        rw [map_add, map_add]
        rfl
      have heH_sub : ∀ v w : Fin k → ZMod 3, eH (v - w) = eH v * (eH w)⁻¹ := by
        intro v w
        have h1 := heH_add (v - w) w
        rw [sub_add_cancel] at h1
        exact eq_mul_inv_of_mul_eq h1.symm
      let ψFun : ModelGroup k → G := fun x =>
        if x.flip then (eH x.vec : G) * t else (eH x.vec : G)
      have hψ_mul : ∀ x y : ModelGroup k, ψFun (x * y) = ψFun x * ψFun y := by
        intro x y
        rcases x with ⟨vx, bx⟩
        rcases y with ⟨vy, by_⟩
        have hty : t * (eH vy : G) = (eH vy : G)⁻¹ * t := by
          have := (hH_all (eH vy).1 (eH vy).2).2
          calc
            t * (eH vy : G) = (t * (eH vy : G) * t⁻¹) * t := by group
            _ = (eH vy : G)⁻¹ * t := by rw [this]
        cases bx <;> cases by_
        · simp only [ψFun, modelGroup_mul_def, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
          exact congr_arg Subtype.val (heH_add vx vy)
        · simp only [ψFun, modelGroup_mul_def, Bool.false_eq_true, ↓reduceIte, Bool.xor_true,
            Bool.not_false]
          rw [congr_arg Subtype.val (heH_add vx vy)]
          exact mul_assoc (eH vx : G) (eH vy : G) t
        · simp only [ψFun, modelGroup_mul_def, ↓reduceIte, Bool.xor_false]
          rw [congr_arg Subtype.val (heH_sub vx vy)]
          change (eH vx : G) * (eH vy : G)⁻¹ * t = (eH vx : G) * t * (eH vy : G)
          rw [mul_assoc, ← hty, ← mul_assoc]
        · simp only [ψFun, modelGroup_mul_def, ↓reduceIte, Bool.xor_true, Bool.not_true,
            Bool.false_eq_true]
          rw [congr_arg Subtype.val (heH_sub vx vy)]
          change (eH vx : G) * (eH vy : G)⁻¹ = (eH vx : G) * t * ((eH vy : G) * t)
          calc
            (eH vx : G) * (eH vy : G)⁻¹ = (eH vx : G) * (eH vy : G)⁻¹ * (t * t) := by
              rw [htt1, mul_one]
            _ = (eH vx : G) * ((eH vy : G)⁻¹ * t) * t := by group
            _ = (eH vx : G) * (t * (eH vy : G)) * t := by rw [← hty]
            _ = (eH vx : G) * t * ((eH vy : G) * t) := by group
      let ψHom : ModelGroup k →* G := MonoidHom.mk' ψFun hψ_mul
      have hψ_inj : Function.Injective ψHom := by
        intro x y hxy
        rcases x with ⟨vx, bx⟩
        rcases y with ⟨vy, by_⟩
        change ψFun ⟨vx, bx⟩ = ψFun ⟨vy, by_⟩ at hxy
        cases bx <;> cases by_
        · simp only [ψFun, Bool.false_eq_true, ↓reduceIte] at hxy
          have : eH vx = eH vy := Subtype.ext hxy
          rw [eH.injective this]
        · exfalso
          simp only [ψFun, Bool.false_eq_true, ↓reduceIte] at hxy
          have : t = (eH vy : G)⁻¹ * (eH vx : G) := by
            calc
              t = (eH vy : G)⁻¹ * ((eH vy : G) * t) := by group
              _ = (eH vy : G)⁻¹ * (eH vx : G) := by rw [← hxy]
          apply htH
          rw [this]
          exact H.mul_mem (H.inv_mem (eH vy).2) (eH vx).2
        · exfalso
          simp only [ψFun, Bool.false_eq_true, ↓reduceIte] at hxy
          have : t = (eH vx : G)⁻¹ * (eH vy : G) := by
            calc
              t = (eH vx : G)⁻¹ * ((eH vx : G) * t) := by group
              _ = (eH vx : G)⁻¹ * (eH vy : G) := by rw [hxy]
          apply htH
          rw [this]
          exact H.mul_mem (H.inv_mem (eH vx).2) (eH vy).2
        · simp only [ψFun, ↓reduceIte] at hxy
          have : eH vx = eH vy := Subtype.ext (mul_right_cancel hxy)
          rw [eH.injective this]
      have hψ_bij : Function.Bijective ψHom :=
        (Fintype.bijective_iff_injective_and_card ψHom).2 ⟨hψ_inj, by rw [card_modelGroup, hcard]⟩
      exact ⟨(MulEquiv.ofBijective ψHom hψ_bij).symm⟩

private lemma special_two_mul_three_pow (k : ℕ) : Special (2 * 3 ^ k) := by
  refine ⟨⟨ModelGroup k, inferInstance, inferInstance, card_modelGroup k,
    isRational_modelGroup k⟩, ?_⟩
  intro G H _ _ _ _ hG hH hGrat hHrat
  obtain ⟨eG⟩ := classify k G hG hGrat
  obtain ⟨eH⟩ := classify k H hH hHrat
  exact ⟨eG.trans eH.symm⟩

end OMA_mo_314539

theorem OMA.solution : type_of% @OMA.S_mo_314539.main := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * 3 ^ k) ?_ ?_
  · intro a b hab
    exact Nat.pow_right_injective (by norm_num : 1 < 3)
      (Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hab)
  · intro k
    exact OMA_mo_314539.special_two_mul_three_pow k
