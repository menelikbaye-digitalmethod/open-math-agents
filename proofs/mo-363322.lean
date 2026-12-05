import OMAStatements.S_mo_363322
import Mathlib

/-!
# Proof of MathOverflow #363322 (Gaschütz's splitting theorem)

For a prime `p`, a finite group `G`, an abelian normal `p`-subgroup `A ⊴ G`, and a Sylow
`p`-subgroup `P` of `G`, the short exact sequence `1 → A → G → G / A → 1` splits if and only
if `1 → A → P → P / A → 1` splits.

* `(⇒)`: Since `A ≤ P`, any section `s : G ⧸ A →* G` maps the image of `P / A` into `P`,
  directly restricting to a section `P ⧸ (A ⊓ P) →* P`.
* `(⇐)`: Given a section on `P / A` (viewed on `R = P / A ≤ Q = G / A`), we extend it to a
  right-`R`-equivariant set-theoretic section `s : Q → G`. Its 2-cocycle
  `f(x, y) = s(x) s(y) s(xy)⁻¹ ∈ A` is right-`R`-invariant in `y`, hence descends to
  `F(x) : Q ⧸ R → A`. Averaging `F(x)` over the coset space `Q ⧸ R` (whose cardinality
  `[Q : R] = [G : P]` is coprime to `|A|`) produces a 1-cochain `b : Q → A` whose coboundary
  cancels `f`, yielding a splitting homomorphism `τ(x) = b(x) * s(x) : Q →* G`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_363322.main := by
  intro p G _ _ A hAnorm P hp hAp hAcomm
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hAP : A ≤ P.toSubgroup := hAp.le_sylow_of_normal P
  let AP : Subgroup P := A.subgroupOf P.toSubgroup
  let π : G →* G ⧸ A := QuotientGroup.mk' A
  let πP : P →* P ⧸ AP := QuotientGroup.mk' AP
  -- Canonical injection `P ⧸ AP ↪ G ⧸ A`
  let ι : P ⧸ AP →* G ⧸ A :=
    QuotientGroup.lift AP (π.comp P.toSubgroup.subtype) (fun x hx => by
      change π x.1 = 1
      exact (QuotientGroup.eq_one_iff x.1).mpr hx)
  have hι_mk : ∀ x : P, ι (πP x) = π x.1 := fun _ => rfl
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective AP q
    have hx : x ∈ AP := (QuotientGroup.eq_one_iff x.1).mp hq
    exact (QuotientGroup.eq_one_iff x).mpr hx
  constructor
  · -- (⇒) Restrict a global section `s : G ⧸ A →* G` to `P ⧸ AP →* P`.
    rintro ⟨s, hs⟩
    have hs_apply : ∀ q : G ⧸ A, π (s q) = q := fun q => congrArg (fun f => f q) hs
    have hs_mem : ∀ q : P ⧸ AP, s (ι q) ∈ P.toSubgroup := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective AP q
      have hdiff : x.1⁻¹ * s (π x.1) ∈ A := by
        have h1 : π (x.1⁻¹ * s (π x.1)) = 1 := by
          rw [map_mul, map_inv, hs_apply, inv_mul_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hmul : s (π x.1) = x.1 * (x.1⁻¹ * s (π x.1)) := by group
      change s (π x.1) ∈ P.toSubgroup
      rw [hmul]
      exact P.toSubgroup.mul_mem x.2 (hAP hdiff)
    let sP : P ⧸ AP →* P := (s.comp ι).codRestrict P.toSubgroup hs_mem
    refine ⟨sP, ?_⟩
    ext x
    change πP (sP (πP x)) = πP x
    apply hι_inj
    rw [hι_mk]
    exact hs_apply (π x.1)
  · -- (⇐) Gaschütz cocycle-averaging construction.
    rintro ⟨σ, hσ⟩
    have hσ_apply : ∀ q : P ⧸ AP, πP (σ q) = q := fun q => congrArg (fun f => f q) hσ
    -- Identify `P ⧸ AP` with `R := P.map π ≤ G ⧸ A` and transport `σ` to `σ' : R →* G`.
    let R : Subgroup (G ⧸ A) := P.toSubgroup.map π
    have hι_mem : ∀ q : P ⧸ AP, ι q ∈ R := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective AP q
      exact ⟨x.1, x.2, rfl⟩
    let ιR : P ⧸ AP →* R := ι.codRestrict R hι_mem
    have hιR_bij : Function.Bijective ιR := by
      constructor
      · intro a b hab
        exact hι_inj (congrArg Subtype.val hab)
      · rintro ⟨_, ⟨x, hx, rfl⟩⟩
        exact ⟨πP ⟨x, hx⟩, Subtype.ext rfl⟩
    let e : P ⧸ AP ≃* R := MulEquiv.ofBijective ιR hιR_bij
    let σ' : R →* G := (P.toSubgroup.subtype.comp σ).comp e.symm.toMonoidHom
    have hσ'_sec : ∀ r : R, π (σ' r) = (r : G ⧸ A) := by
      intro r
      have hr : e (e.symm r) = r := e.apply_symm_apply r
      have h1 : π (σ' r) = ι (πP (σ (e.symm r))) := rfl
      rw [h1, hσ_apply]
      exact congrArg Subtype.val hr
    -- Show `R.index = P.toSubgroup.index` and `Nat.Coprime R.index (Nat.card A)`.
    have hcomap : R.comap π = P.toSubgroup := by
      ext g
      simp only [Subgroup.mem_comap, R, Subgroup.mem_map]
      constructor
      · rintro ⟨x, hx, hxg⟩
        have hdiff : x⁻¹ * g ∈ A := by
          have : π (x⁻¹ * g) = 1 := by rw [map_mul, map_inv, hxg, inv_mul_cancel]
          exact (QuotientGroup.eq_one_iff _).mp this
        have hmul : g = x * (x⁻¹ * g) := by group
        rw [hmul]
        exact P.toSubgroup.mul_mem hx (hAP hdiff)
      · intro hg
        exact ⟨g, hg, rfl⟩
    have hR_index : R.index = P.toSubgroup.index := by
      rw [← hcomap]
      exact (Subgroup.index_comap_of_surjective R (QuotientGroup.mk'_surjective A)).symm
    have hndvd : ¬ p ∣ P.toSubgroup.index := by
      intro hdiv
      have hcardG_ne : Nat.card G ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩
      have hmul := P.toSubgroup.index_mul_card
      have hcardP : Nat.card P.toSubgroup = p ^ (Nat.card G).factorization p :=
        Sylow.card_eq_multiplicity P
      rw [hcardP] at hmul
      obtain ⟨k, hk⟩ := hdiv
      rw [hk] at hmul
      have hpow : p ^ ((Nat.card G).factorization p + 1) ∣ Nat.card G := by
        refine ⟨k, ?_⟩
        calc
          Nat.card G = p * k * p ^ (Nat.card G).factorization p := hmul.symm
          _ = p ^ ((Nat.card G).factorization p + 1) * k := by rw [pow_succ]; ring
      have hle := (hp.pow_dvd_iff_le_factorization hcardG_ne).mp hpow
      omega
    have hcop_p : Nat.Coprime R.index p :=
      (hp.coprime_iff_not_dvd.mpr (hR_index ▸ hndvd)).symm
    obtain ⟨kA, hkA⟩ := IsPGroup.iff_card.mp hAp
    have hcop : Nat.Coprime R.index (Nat.card A) := by
      rw [hkA]
      exact hcop_p.pow_right kA
    -- Pick `m : ℕ` inverting `R.index` modulo `Nat.card A`.
    have : NeZero (Nat.card A) := ⟨Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩⟩
    let uZ : (ZMod (Nat.card A))ˣ := ZMod.unitOfCoprime R.index hcop
    let m : ℕ := ((uZ⁻¹ : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)).val
    have hmodeq : Nat.ModEq (Nat.card A) (m * R.index) 1 := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have hm_cast : (m : ZMod (Nat.card A)) = ((uZ⁻¹ : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)) :=
        ZMod.natCast_zmod_val _
      rw [hm_cast]
      change ((uZ⁻¹ : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)) *
          ((uZ : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    let : Fintype A := Fintype.ofFinite A
    have hpow_m : ∀ a : A, (a ^ R.index) ^ m = a := by
      intro a
      have hcard : a ^ Nat.card A = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have hmod : ∀ n : ℕ, a ^ n = a ^ (n % Nat.card A) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n (Nat.card A)]
        rw [pow_add, pow_mul, hcard, one_pow, one_mul]
      rw [← pow_mul, mul_comm, hmod (m * R.index), hmodeq, ← hmod 1, pow_one]
    -- Build a right-`R`-equivariant set-theoretic section `s : G ⧸ A → G`.
    let qR : (G ⧸ A) → (G ⧸ A) ⧸ R := QuotientGroup.mk
    let rep : (G ⧸ A) ⧸ R → G ⧸ A := Quotient.out
    have hrep : ∀ c : (G ⧸ A) ⧸ R, qR (rep c) = c := Quotient.out_eq
    let rOf : G ⧸ A → R := fun q =>
      ⟨(rep (qR q))⁻¹ * q, QuotientGroup.eq.mp (hrep (qR q))⟩
    let u : (G ⧸ A) ⧸ R → G := fun c => (QuotientGroup.mk'_surjective A (rep c)).choose
    have hu : ∀ c : (G ⧸ A) ⧸ R, π (u c) = rep c := fun c =>
      (QuotientGroup.mk'_surjective A (rep c)).choose_spec
    let s : G ⧸ A → G := fun q => u (qR q) * σ' (rOf q)
    have hs_sec : ∀ q : G ⧸ A, π (s q) = q := by
      intro q
      simp only [s, map_mul, hu, hσ'_sec, rOf]
      group
    have hs_R : ∀ (q : G ⧸ A) (r : R), s (q * (r : G ⧸ A)) = s q * σ' r := by
      intro q r
      have hqR_eq : qR (q * (r : G ⧸ A)) = qR q := by
        apply QuotientGroup.eq.mpr
        have : (q * (r : G ⧸ A))⁻¹ * q = (r : G ⧸ A)⁻¹ := by group
        rw [this]
        exact R.inv_mem r.2
      have hrOf_eq : rOf (q * (r : G ⧸ A)) = rOf q * r := by
        ext
        simp only [rOf, Subgroup.coe_mul, hqR_eq]
        group
      simp only [s, hqR_eq, hrOf_eq, map_mul, mul_assoc]
    -- Equip `A` with its `CommGroup` structure and define conjugation `conjA` and 2-cocycle `f`.
    let : CommGroup A :=
      { (inferInstance : Group A) with
        mul_comm := fun a b => Subtype.ext (hAcomm a.1 a.2 b.1 b.2) }
    let conjA : G → (A →* A) := fun g =>
      { toFun := fun a => ⟨g * a.1 * g⁻¹, hAnorm.conj_mem _ a.2 g⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    let f : G ⧸ A → G ⧸ A → A := fun x y =>
      ⟨s x * s y * (s (x * y))⁻¹, by
        have h1 : π (s x * s y * (s (x * y))⁻¹) = 1 := by
          rw [map_mul, map_mul, map_inv, hs_sec, hs_sec, hs_sec, mul_inv_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1⟩
    have hf_mul : ∀ x y : G ⧸ A, s x * s y = (f x y : G) * s (x * y) := fun x y => by
      simp only [f]
      group
    -- Right-`R`-invariance of `f x y` in `y`.
    have hf_R : ∀ (x y : G ⧸ A) (r : R), f x (y * (r : G ⧸ A)) = f x y := by
      intro x y r
      ext
      simp only [f]
      rw [hs_R y r, ← mul_assoc x y (r : G ⧸ A), hs_R (x * y) r]
      group
    -- Descend `y ↦ f x y` to `F x : (G ⧸ A) ⧸ R → A`.
    let F : G ⧸ A → (G ⧸ A) ⧸ R → A := fun x =>
      Quotient.lift (fun y => f x y) (fun y₁ y₂ hrel => by
        have hr : y₁⁻¹ * y₂ ∈ R := QuotientGroup.leftRel_apply.mp hrel
        have hy₂ : y₂ = y₁ * (⟨y₁⁻¹ * y₂, hr⟩ : R) := by group
        conv_rhs => rw [hy₂]
        exact (hf_R x y₁ ⟨y₁⁻¹ * y₂, hr⟩).symm)
    have hF_mk : ∀ x y : G ⧸ A, F x (qR y) = f x y := fun _ _ => rfl
    -- The 2-cocycle identity `f x y * f (x * y) z = conjA (s x) (f y z) * f x (y * z)`.
    have hcocycle : ∀ x y z : G ⧸ A,
        f x y * f (x * y) z = conjA (s x) (f y z) * f x (y * z) := by
      intro x y z
      apply Subtype.ext
      apply mul_right_cancel (b := s (x * y * z))
      have hL : ((f x y * f (x * y) z : A) : G) * s (x * y * z) = s x * s y * s z := by
        rw [Subgroup.coe_mul, mul_assoc, ← hf_mul (x * y) z, ← mul_assoc, ← hf_mul x y]
      have hR : ((conjA (s x) (f y z) * f x (y * z) : A) : G) * s (x * y * z) =
          s x * (s y * s z) := by
        rw [Subgroup.coe_mul, mul_assoc x y z, mul_assoc, ← hf_mul x (y * z)]
        change s x * (f y z : G) * (s x)⁻¹ * (s x * s (y * z)) = s x * (s y * s z)
        rw [hf_mul y z]
        group
      rw [hL, hR, mul_assoc]
    -- Average over the finite coset space `(G ⧸ A) ⧸ R`.
    let : Fintype ((G ⧸ A) ⧸ R) := Fintype.ofFinite _
    have hcard_qR : Fintype.card ((G ⧸ A) ⧸ R) = R.index := by
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    let c : G ⧸ A → A := fun x => ∏ w : (G ⧸ A) ⧸ R, F x w
    have havg : ∀ x y : G ⧸ A, (f x y) ^ R.index * c (x * y) = conjA (s x) (c y) * c x := by
      intro x y
      have hpt : ∀ w : (G ⧸ A) ⧸ R,
          f x y * F (x * y) w = conjA (s x) (F y w) * F x (y • w) := by
        intro w
        obtain ⟨z, rfl⟩ := Quotient.exists_rep w
        change f x y * F (x * y) (qR z) = conjA (s x) (F y (qR z)) * F x (qR (y * z))
        rw [hF_mk, hF_mk, hF_mk]
        exact hcocycle x y z
      have hprod : (∏ w : (G ⧸ A) ⧸ R, (f x y * F (x * y) w)) =
          ∏ w : (G ⧸ A) ⧸ R, (conjA (s x) (F y w) * F x (y • w)) :=
        Finset.prod_congr rfl (fun w _ => hpt w)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_qR,
        Finset.prod_mul_distrib, ← map_prod] at hprod
      have hshift : (∏ w : (G ⧸ A) ⧸ R, F x (y • w)) = ∏ w : (G ⧸ A) ⧸ R, F x w :=
        Fintype.prod_equiv (MulAction.toPerm y) (fun w => F x (y • w)) (fun w => F x w)
          (fun _ => rfl)
      rw [hshift] at hprod
      exact hprod
    -- Define the correcting 1-cochain `b x := ((c x) ^ m)⁻¹` and the splitting homomorphism `τ`.
    let b : G ⧸ A → A := fun x => ((c x) ^ m)⁻¹
    have hb_rel : ∀ x y : G ⧸ A, b x * conjA (s x) (b y) * f x y = b (x * y) := by
      intro x y
      have hpow := congrArg (fun a : A => a ^ m) (havg x y)
      rw [mul_pow, mul_pow, hpow_m, ← map_pow, mul_comm (conjA (s x) ((c y) ^ m))] at hpow
      simp only [b, map_inv]
      rw [← mul_inv, ← hpow, mul_inv, mul_comm (f x y)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    let τ : G ⧸ A →* G :=
      { toFun := fun x => (b x : G) * s x
        map_one' := by
          have h1 : (b 1 : G) * s 1 = ((b 1 : G) * s 1) * ((b 1 : G) * s 1) := by
            have hmul1 : (b 1 : G) * s 1 * ((b 1 : G) * s 1) =
                ((b 1 * conjA (s 1) (b 1) * f 1 1 : A) : G) * s (1 * 1) := by
              simp only [Subgroup.coe_mul, conjA, MonoidHom.coe_mk, OneHom.coe_mk, mul_assoc,
                ← hf_mul 1 1]
              group
            rw [hb_rel 1 1, one_mul] at hmul1
            exact hmul1.symm
          exact mul_left_cancel (a := (b 1 : G) * s 1) (by rw [mul_one]; exact h1.symm)
        map_mul' := fun x y => by
          have hmul : (b x : G) * s x * ((b y : G) * s y) =
              ((b x * conjA (s x) (b y) * f x y : A) : G) * s (x * y) := by
            simp only [Subgroup.coe_mul, conjA, MonoidHom.coe_mk, OneHom.coe_mk, mul_assoc,
              ← hf_mul x y]
            group
          rw [hmul, hb_rel x y] }
    refine ⟨τ, ?_⟩
    ext x
    change π ((b (π x) : G) * s (π x)) = π x
    have hb1 : π (b (π x) : G) = 1 := (QuotientGroup.eq_one_iff (b (π x) : G)).mpr (b (π x)).2
    rw [map_mul, hb1, one_mul, hs_sec]
