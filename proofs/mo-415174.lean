import OMAStatements.S_mo_415174

/-!
# Coprime power automorphisms of the integral center of a finite group ring

We prove that for any finite group `G` and `n : ℤ` coprime to `|G|`, `g ↦ g^n` induces a ring
automorphism of `Z(ℤ[G])` and maps conjugacy class products accordingly:
1. Characterize `Z(R[G])` as class functions using `MonoidAlgebra.induction_linear` and
   `MonoidAlgebra.coeff_single_mul_apply` / `MonoidAlgebra.coeff_mul_single_apply`.
2. Prove the Frobenius identity `w^p = mapDomain (· ^ p) w` for `w ∈ Z((ZMod p)[G])` (`|G| < p`)
   by expanding `w^p` as a sum of `List.ofFn` products over `Fin p → G`, using `List.rotate` for
   cyclic-shift conjugacy and the `AddAction (Fin p)` orbit-stabilizer theorem to cancel all
   non-constant orbits mod `p`.
3. Lift multiplicativity to `Z(ℤ[G])` via Dirichlet primes `p ≡ n (mod |G|)`, and deduce the
   conjugacy-class product containment directly from the expansion of `K_u * K_v`.
-/

namespace Mo415174

section Basic

private lemma coeff_mapDomain_equiv {R : Type*} [CommRing R] {G : Type} (e : G ≃ G)
    (z : MonoidAlgebra R G) (x : G) :
    (MonoidAlgebra.mapDomain e z).coeff x = z.coeff (e.symm x) := by
  rw [MonoidAlgebra.coeff_mapDomain]
  conv_lhs => rw [← e.apply_symm_apply x]
  exact Finsupp.mapDomain_apply e.injective z.coeff (e.symm x)

variable {G : Type} [Group G]

private lemma conj_zpow_eq (a g : G) (n : ℤ) : (a * g * a⁻¹) ^ n = a * g ^ n * a⁻¹ :=
  (map_zpow (MulAut.conj a) g n).symm

private lemma isConj_zpow {x y : G} (h : IsConj x y) (n : ℤ) : IsConj (x ^ n) (y ^ n) := by
  rw [isConj_iff] at h ⊢
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, (conj_zpow_eq a x n).symm⟩

private lemma mem_center_iff_conj {R : Type*} [CommRing R] (z : MonoidAlgebra R G) :
    z ∈ Subring.center (MonoidAlgebra R G) ↔ ∀ a g : G, z.coeff (a * g * a⁻¹) = z.coeff g := by
  rw [Subring.mem_center_iff]
  constructor
  · intro hz a g
    have h := congrArg (fun f : MonoidAlgebra R G => f.coeff (a * g)) (hz (MonoidAlgebra.single a 1))
    simpa [mul_assoc] using h.symm
  · intro hz y
    refine MonoidAlgebra.induction_linear y (by simp)
      (fun u v hu hv => by simp [add_mul, mul_add, hu, hv]) fun a r => ?_
    apply MonoidAlgebra.ext
    ext x
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply]
    rw [mul_comm, ← hz a (a⁻¹ * x), show a * (a⁻¹ * x) * a⁻¹ = x * a⁻¹ by group]

private lemma center_eq_of_isConj {R : Type*} [CommRing R] {z : MonoidAlgebra R G}
    (hz : z ∈ Subring.center (MonoidAlgebra R G)) {x y : G} (hxy : IsConj x y) :
    z.coeff x = z.coeff y := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp hxy
  exact ((mem_center_iff_conj z).mp hz a x).symm

variable [Fintype G]

private lemma zpow_eq_of_modEq {n₁ n₂ : ℤ} (h : n₁ ≡ n₂ [ZMOD (Fintype.card G : ℤ)]) (g : G) :
    g ^ n₁ = g ^ n₂ := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
  rw [show n₂ = n₁ + (Fintype.card G : ℤ) * t by linarith, zpow_add, zpow_mul, zpow_natCast,
    pow_card_eq_one, one_zpow, mul_one]

private def powEquiv (n : ℤ) (hn : Int.gcd n (Fintype.card G : ℤ) = 1) : G ≃ G := by
  let m : ℤ := Fintype.card G
  let k : ℤ := Int.gcdA n m
  have hnk : n * k ≡ 1 [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    have h1 : (Int.gcd n m : ℤ) = 1 := by exact_mod_cast hn
    exact ⟨Int.gcdB n m, by linarith [Int.gcd_eq_gcd_ab n m]⟩
  exact
    { toFun := fun g => g ^ n
      invFun := fun g => g ^ k
      left_inv := fun g => by dsimp; rw [← zpow_mul, zpow_eq_of_modEq hnk, zpow_one]
      right_inv := fun g => by
        dsimp; rw [← zpow_mul, mul_comm, zpow_eq_of_modEq hnk, zpow_one] }

private lemma isConj_powEquiv_iff {n : ℤ} (hn : Int.gcd n (Fintype.card G : ℤ) = 1) (x y : G) :
    IsConj (powEquiv n hn x) (powEquiv n hn y) ↔ IsConj x y :=
  ⟨fun h => by
    have h' : IsConj ((powEquiv n hn).symm (powEquiv n hn x))
        ((powEquiv n hn).symm (powEquiv n hn y)) := isConj_zpow h _
    simpa using h',
   fun h => isConj_zpow h n⟩

private lemma pow_eq_sum_single {R : Type*} [CommRing R] (w : MonoidAlgebra R G) (k : ℕ) :
    w ^ k = ∑ f : Fin k → G, MonoidAlgebra.single (List.ofFn f).prod (∏ i, w.coeff (f i)) := by
  induction k with
  | zero => simp [MonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ', ih]
    conv_lhs =>
      rw [show w = ∑ g : G, MonoidAlgebra.single g (w.coeff g) from by
        apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_sum]]
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => G) _ _ fun ⟨g, f⟩ => ?_
    simp [List.ofFn_succ, Fin.prod_univ_succ]

end Basic

section FrobeniusCenter

private lemma ofFn_shift_one {G : Type} {p : ℕ} [NeZero p] (f : Fin p → G) :
    List.ofFn (fun i : Fin p => f (i + 1)) = (List.ofFn f).rotate 1 := by
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  rw [List.getElem_rotate]
  simp only [List.getElem_ofFn, List.length_ofFn]
  congr 1
  ext
  simp [Fin.val_add]

private lemma isConj_prod_rotate_one {G : Type} [Group G] (l : List G) :
    IsConj l.prod (l.rotate 1).prod := by
  cases l with
  | nil => simp
  | cons a t =>
    simp only [List.rotate_cons_succ, List.rotate_zero, List.prod_cons, List.prod_append,
      List.prod_nil, mul_one, isConj_iff]
    exact ⟨a⁻¹, by group⟩

private lemma isConj_prod_shift {G : Type} [Group G] {p : ℕ} [NeZero p] (k : Fin p)
    (f : Fin p → G) : IsConj (List.ofFn f).prod (List.ofFn fun i : Fin p => f (i + k)).prod := by
  suffices ∀ (m : ℕ) (f : Fin p → G),
      IsConj (List.ofFn f).prod (List.ofFn fun i : Fin p => f (i + Fin.ofNat p m)).prod by
    have hk : Fin.ofNat p k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simpa [hk] using this k.val f
  intro m
  induction m with
  | zero => intro f; simpa using IsConj.refl (List.ofFn f).prod
  | succ m ih =>
    intro f
    have h1 : IsConj (List.ofFn f).prod (List.ofFn fun i : Fin p => f (i + 1)).prod := by
      rw [ofFn_shift_one]; exact isConj_prod_rotate_one (List.ofFn f)
    refine h1.trans ?_
    have hadd : ∀ i : Fin p, i + Fin.ofNat p m + 1 = i + Fin.ofNat p (m + 1) := fun i => by
      rw [add_assoc]
      congr 1
      exact Fin.ext (by simp [Fin.val_add])
    simpa only [hadd] using ih (fun i => f (i + 1))

private lemma center_pow_prime_eq_mapDomain {G : Type} [Group G] [Fintype G] {p : ℕ}
    [Fact p.Prime] (hp_gt : Fintype.card G < p) {w : MonoidAlgebra (ZMod p) G}
    (hw : w ∈ Subring.center (MonoidAlgebra (ZMod p) G)) :
    w ^ p = MonoidAlgebra.mapDomain (fun g : G => g ^ p) w := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := NeZero.of_pos hp.pos
  let _ : AddAction (Fin p) (Fin p → G) :=
    { vadd := fun k f i => f (i + k)
      zero_vadd := fun f => funext fun i => congrArg f (add_zero i)
      add_vadd := fun k₁ k₂ f => funext fun i => congrArg f (add_assoc i k₁ k₂).symm }
  have hcop : Int.gcd (p : ℤ) (Fintype.card G : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Fintype.card_pos hp_gt)
  let e : G ≃ G := powEquiv (p : ℤ) hcop
  have he : ∀ g : G, e g = g ^ p := fun g => zpow_natCast g p
  apply MonoidAlgebra.ext
  ext x
  let C : Finset G := Finset.univ.filter (IsConj x)
  have hC_ne : (C.card : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt
      (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl x⟩⟩)
      ((Finset.card_le_univ C).trans_lt hp_gt)
  have hlhs : (C.card : ZMod p) * (w ^ p).coeff x = ∑ y ∈ C, (w ^ p).coeff y := by
    have hwp : w ^ p ∈ Subring.center (MonoidAlgebra (ZMod p) G) := Subring.pow_mem _ hw p
    rw [Finset.sum_congr rfl fun y hy => (center_eq_of_isConj hwp (Finset.mem_filter.mp hy).2).symm,
      Finset.sum_const, nsmul_eq_mul]
  let F : (Fin p → G) → ZMod p := fun f => ∏ i : Fin p, w.coeff (f i)
  let S : Finset (Fin p → G) := Finset.univ.filter fun f => (List.ofFn f).prod ∈ C
  have hsum_eq : ∑ y ∈ C, (w ^ p).coeff y = ∑ f ∈ S, F f := by
    rw [pow_eq_sum_single w p]
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, ← Finset.sum_filter]
    rfl
  let S_const := S.filter fun f => ∀ i : Fin p, f i = f 0
  let S_nc := S.filter fun f => ¬ ∀ i : Fin p, f i = f 0
  have hnc_zero : ∑ f ∈ S_nc, F f = 0 := by
    let orb : (Fin p → G) → Finset (Fin p → G) := fun f => (AddAction.orbit (Fin p) f).toFinset
    have hshift_Snc : ∀ {f}, f ∈ S_nc → ∀ k : Fin p, k +ᵥ f ∈ S_nc := by
      intro f hf k
      simp only [S_nc, S, C, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      refine ⟨hf.1.trans (isConj_prod_shift k f), fun hc => hf.2 fun i => ?_⟩
      have h1 := hc (i - k)
      have h2 := hc (-k)
      change f (i - k + k) = f (0 + k) at h1
      change f (-k + k) = f (0 + k) at h2
      simp only [sub_add_cancel, neg_add_cancel] at h1 h2
      exact h1.trans h2.symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (t := S_nc.image orb)
      (fun f hf => Finset.mem_image_of_mem orb hf) F]
    refine Finset.sum_eq_zero fun O hO => ?_
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hO
    have hfiber : S_nc.filter (fun f => orb f = orb f₀) = orb f₀ := by
      ext f
      simp only [Finset.mem_filter, orb, Set.mem_toFinset]
      constructor
      · rintro ⟨_, hfeq⟩
        have hself : f ∈ (AddAction.orbit (Fin p) f).toFinset :=
          Set.mem_toFinset.mpr (AddAction.mem_orbit_self f)
        rw [hfeq] at hself
        exact Set.mem_toFinset.mp hself
      · intro hf
        obtain ⟨k, rfl⟩ := AddAction.mem_orbit_iff.mp hf
        refine ⟨hshift_Snc hf₀ k, Finset.ext fun g => ?_⟩
        simp only [Set.mem_toFinset, AddAction.orbit_eq_iff.mpr hf]
    rw [hfiber]
    have hconst_F : ∀ f ∈ orb f₀, F f = F f₀ := by
      intro f hf
      obtain ⟨k, rfl⟩ := AddAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hf)
      exact Fintype.prod_equiv (Equiv.addRight k) _ _ fun _ => rfl
    rw [Finset.sum_congr rfl hconst_F, Finset.sum_const, nsmul_eq_mul]
    have hne1 : (orb f₀).card ≠ 1 := by
      intro h1
      have hnc0 : ∃ i : Fin p, f₀ i ≠ f₀ 0 := by
        have := (Finset.mem_filter.mp hf₀).2
        push Not at this
        exact this
      obtain ⟨i, hi⟩ := hnc0
      have heq : i +ᵥ f₀ = f₀ := Finset.card_le_one.mp h1.le
        (i +ᵥ f₀) (Set.mem_toFinset.mpr (AddAction.mem_orbit_iff.mpr ⟨i, rfl⟩))
        f₀ (Set.mem_toFinset.mpr (AddAction.mem_orbit_self f₀))
      have h0 : f₀ (0 + i) = f₀ 0 := congrFun heq 0
      exact hi (by simpa using h0)
    have hdvd : (orb f₀).card ∣ p := by
      have hcard := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (Fin p) f₀
      rw [Fintype.card_fin] at hcard
      exact ⟨_, by simpa [orb, Set.toFinset_card] using hcard.symm⟩
    rw [(hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1]
    simp
  have hconst_eq : ∑ f ∈ S_const, F f = (C.card : ZMod p) * w.coeff (e.symm x) := by
    have hbij : ∑ f ∈ S_const, F f = ∑ y ∈ C, w.coeff (e.symm y) := by
      refine Finset.sum_bij (fun f _ => e (f 0)) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [S_const, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hfeq : f = fun _ => f 0 := funext hf.2
        rw [he, ← List.prod_replicate, ← List.ofFn_const, ← hfeq]
        exact hf.1
      · intro f₁ hf₁ f₂ hf₂ h
        funext i
        rw [(Finset.mem_filter.mp hf₁).2 i, (Finset.mem_filter.mp hf₂).2 i, e.injective h]
      · intro y hy
        refine ⟨fun _ => e.symm y, ?_, e.apply_symm_apply y⟩
        simp only [S_const, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun _ => trivial⟩
        rw [List.ofFn_const, List.prod_replicate, ← he, e.apply_symm_apply]
        exact hy
      · intro f hf
        have hF : F f = (w.coeff (f 0)) ^ p := by
          simp only [F, Finset.prod_congr rfl fun i _ => congrArg w.coeff ((Finset.mem_filter.mp hf).2 i),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hF, ZMod.pow_card, e.symm_apply_apply]
    rw [hbij, Finset.sum_congr rfl fun y hy => ?_, Finset.sum_const, nsmul_eq_mul]
    have hsymm : IsConj (e.symm x) (e.symm y) :=
      (isConj_powEquiv_iff hcop (e.symm x) (e.symm y)).mp (by
        simpa only [e, Equiv.apply_symm_apply] using (Finset.mem_filter.mp hy).2)
    exact (center_eq_of_isConj hw hsymm).symm
  have hfinal : (C.card : ZMod p) * (w ^ p).coeff x = (C.card : ZMod p) * w.coeff (e.symm x) := by
    rw [hlhs, hsum_eq, ← Finset.sum_filter_add_sum_filter_not S (fun f => ∀ i : Fin p, f i = f 0) F,
      hnc_zero, add_zero, hconst_eq]
  rw [show MonoidAlgebra.mapDomain (fun g : G => g ^ p) w = MonoidAlgebra.mapDomain e w from by
    congr 1; funext g; exact (he g).symm, coeff_mapDomain_equiv]
  exact mul_left_cancel₀ hC_ne hfinal

end FrobeniusCenter

section Main

variable {G : Type} [Group G] [Fintype G]

private lemma mapDomain_pow_mul_center {n : ℤ} (hn : Int.gcd n (Fintype.card G : ℤ) = 1)
    {z₁ z₂ : MonoidAlgebra ℤ G} (hz₁ : z₁ ∈ Subring.center (MonoidAlgebra ℤ G))
    (hz₂ : z₂ ∈ Subring.center (MonoidAlgebra ℤ G)) :
    MonoidAlgebra.mapDomain (fun g : G => g ^ n) (z₁ * z₂) =
      MonoidAlgebra.mapDomain (fun g : G => g ^ n) z₁ *
        MonoidAlgebra.mapDomain (fun g : G => g ^ n) z₂ := by
  let m : ℕ := Fintype.card G
  have hm_ne : m ≠ 0 := Fintype.card_pos.ne'
  let a : ℕ := (n % (m : ℤ)).toNat
  have ha_cast : (a : ℤ) = n % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n (Nat.cast_ne_zero.mpr hm_ne))
  have ha_cop : a.Coprime m := by
    have h1 : Int.gcd (n % (m : ℤ)) (m : ℤ) = 1 := by rwa [Int.gcd_emod]
    rwa [← ha_cast, Int.gcd_natCast_natCast] at h1
  apply MonoidAlgebra.ext
  ext x
  set d : ℤ :=
    (MonoidAlgebra.mapDomain (fun g : G => g ^ n) (z₁ * z₂)).coeff x -
      (MonoidAlgebra.mapDomain (fun g : G => g ^ n) z₁ *
        MonoidAlgebra.mapDomain (fun g : G => g ^ n) z₂).coeff x
  suffices d = 0 by linarith
  by_contra hd_ne
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max d.natAbs m) hm_ne ha_cop
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt_m : Fintype.card G < p := (le_max_right _ _).trans_lt hp_gt
  have hp_zmod : (p : ℤ) ≡ n [ZMOD (m : ℤ)] :=
    (Int.natCast_modEq_iff.mpr hp_mod).trans (ha_cast ▸ Int.mod_modEq n (m : ℤ))
  have hpow_eq : (fun g : G => g ^ n) = (fun g : G => g ^ p) :=
    funext fun g => (zpow_natCast g p).symm ▸ zpow_eq_of_modEq hp_zmod.symm g
  let red : MonoidAlgebra ℤ G →+* MonoidAlgebra (ZMod p) G :=
    MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p))
  have hred_center : ∀ {z : MonoidAlgebra ℤ G}, z ∈ Subring.center (MonoidAlgebra ℤ G) →
      red z ∈ Subring.center (MonoidAlgebra (ZMod p) G) := fun hz =>
    (mem_center_iff_conj _).mpr fun u g => by
      simp only [red, MonoidAlgebra.coeff_mapRingHom]
      rw [(mem_center_iff_conj _).mp hz u g]
  have hred_map : ∀ z : MonoidAlgebra ℤ G,
      red (MonoidAlgebra.mapDomain (fun g : G => g ^ p) z) =
        MonoidAlgebra.mapDomain (fun g : G => g ^ p) (red z) := fun z =>
    MonoidAlgebra.induction_linear z (by simp)
      (fun u v hu hv => by simp [map_add, MonoidAlgebra.mapDomain_add, hu, hv])
      fun g r => by simp [red, MonoidAlgebra.mapDomain_single]
  have hw₁ := hred_center hz₁
  have hw₂ := hred_center hz₂
  have hred_eq : red (MonoidAlgebra.mapDomain (fun g : G => g ^ n) (z₁ * z₂)) =
      red (MonoidAlgebra.mapDomain (fun g : G => g ^ n) z₁ *
        MonoidAlgebra.mapDomain (fun g : G => g ^ n) z₂) := by
    rw [hpow_eq, map_mul, hred_map, hred_map, hred_map, map_mul,
      ← center_pow_prime_eq_mapDomain hp_gt_m (Subring.mul_mem _ hw₁ hw₂),
      ← center_pow_prime_eq_mapDomain hp_gt_m hw₁,
      ← center_pow_prime_eq_mapDomain hp_gt_m hw₂]
    exact Commute.mul_pow (Subring.mem_center_iff.mp hw₁ (red z₂)).symm p
  have hd_zero : (d : ZMod p) = 0 := by
    have hcoeff := congrArg (fun f : MonoidAlgebra (ZMod p) G => f.coeff x) hred_eq
    simp only [red, MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom] at hcoeff
    rw [Int.cast_sub, hcoeff, sub_self]
  have hle : p ≤ d.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hd_ne)
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd_zero))
  exact absurd (hle.trans (le_max_left _ _)) hp_gt.not_ge

private noncomputable def centerAction (n : ℤ) (hn : Int.gcd n (Fintype.card G : ℤ) = 1) :
    OMA.S_mo_415174.IntegralCenter G ≃+* OMA.S_mo_415174.IntegralCenter G := by
  let e : G ≃ G := powEquiv n hn
  have hmem : ∀ z : MonoidAlgebra ℤ G, z ∈ Subring.center (MonoidAlgebra ℤ G) →
      MonoidAlgebra.mapDomain e z ∈ Subring.center (MonoidAlgebra ℤ G) := fun z hz =>
    (mem_center_iff_conj _).mpr fun a g => by
      rw [coeff_mapDomain_equiv, coeff_mapDomain_equiv]
      exact (congrArg z.coeff (conj_zpow_eq a g _)).trans ((mem_center_iff_conj _).mp hz a _)
  have hmem_symm : ∀ z : MonoidAlgebra ℤ G, z ∈ Subring.center (MonoidAlgebra ℤ G) →
      MonoidAlgebra.mapDomain e.symm z ∈ Subring.center (MonoidAlgebra ℤ G) := fun z hz =>
    (mem_center_iff_conj _).mpr fun a g => by
      rw [coeff_mapDomain_equiv, coeff_mapDomain_equiv, e.symm_symm]
      exact (congrArg z.coeff (conj_zpow_eq a g n)).trans ((mem_center_iff_conj _).mp hz a _)
  exact
    { toFun := fun z => ⟨MonoidAlgebra.mapDomain e z.val, hmem z.val z.property⟩
      invFun := fun z => ⟨MonoidAlgebra.mapDomain e.symm z.val, hmem_symm z.val z.property⟩
      left_inv := fun z => Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun x => by simp
      right_inv := fun z => Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun x => by simp
      map_mul' := fun z₁ z₂ => Subtype.ext (mapDomain_pow_mul_center hn z₁.property z₂.property)
      map_add' := fun z₁ z₂ => Subtype.ext (MonoidAlgebra.mapDomain_add _ z₁.val z₂.val) }

private lemma conj_product_pow {n : ℤ} (hn : Int.gcd n (Fintype.card G : ℤ) = 1) (g h : G) :
    ∃ a b : G, (g * h) ^ n = (a * g ^ n * a⁻¹) * (b * h ^ n * b⁻¹) := by
  classical
  let e : G ≃ G := powEquiv n hn
  let K : G → MonoidAlgebra ℤ G := fun u =>
    ∑ x ∈ Finset.univ.filter (IsConj u), MonoidAlgebra.single x (1 : ℤ)
  have hK_coeff : ∀ u y : G, (K u).coeff y = if IsConj u y then 1 else 0 := fun u y => by
    simp only [K, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  have hK_mem : ∀ u : G, K u ∈ Subring.center (MonoidAlgebra ℤ G) := fun u =>
    (mem_center_iff_conj _).mpr fun a y => by
      rw [hK_coeff, hK_coeff]
      exact if_congr ⟨fun h => h.trans (isConj_iff.mpr ⟨a⁻¹, by group⟩),
        fun h => h.trans (isConj_iff.mpr ⟨a, rfl⟩)⟩ rfl rfl
  have hK_map : ∀ u : G, MonoidAlgebra.mapDomain e (K u) = K (e u) := fun u => by
    apply MonoidAlgebra.ext; ext y
    rw [coeff_mapDomain_equiv, hK_coeff, hK_coeff]
    refine if_congr ?_ rfl rfl
    rw [← isConj_powEquiv_iff hn u (e.symm y)]
    change IsConj (e u) (e (e.symm y)) ↔ IsConj (e u) y
    rw [e.apply_symm_apply]
  have hcoeff_mul : ∀ u v z : G, (K u * K v).coeff z =
      ∑ x ∈ Finset.univ.filter (IsConj u),
        ∑ y ∈ Finset.univ.filter (IsConj v), if x * y = z then (1 : ℤ) else 0 := fun u v z => by
    simp only [K, Finset.sum_mul_sum, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
  have heval : (K (e g) * K (e h)).coeff (e (g * h)) = (K g * K h).coeff (g * h) := by
    have hmul : K (e g) * K (e h) = MonoidAlgebra.mapDomain e (K g * K h) := by
      rw [← hK_map g, ← hK_map h]
      exact (mapDomain_pow_mul_center hn (hK_mem g) (hK_mem h)).symm
    have := congrArg (fun f : MonoidAlgebra ℤ G => f.coeff (e (g * h))) hmul
    rwa [coeff_mapDomain_equiv, e.symm_apply_apply] at this
  have hpos : (0 : ℤ) < (K g * K h).coeff (g * h) := by
    rw [hcoeff_mul]
    refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num)
      ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl g⟩,
        Finset.sum_pos' (fun y _ => by split_ifs <;> norm_num)
          ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl h⟩, by simp⟩⟩
  rw [← heval, hcoeff_mul] at hpos
  obtain ⟨x, hx, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨y, hy, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx_ne
  obtain ⟨a, ha⟩ := isConj_iff.mp (Finset.mem_filter.mp hx).2
  obtain ⟨b, hb⟩ := isConj_iff.mp (Finset.mem_filter.mp hy).2
  refine ⟨a, b, ?_⟩
  change e (g * h) = (a * e g * a⁻¹) * (b * e h * b⁻¹)
  rw [ha, hb]
  by_contra hneq
  exact hy_ne (if_neg (Ne.symm hneq))

end Main

end Mo415174

theorem OMA.solution : type_of% @OMA.S_mo_415174.main := by
  intro G _ _ n hn
  exact ⟨⟨Mo415174.centerAction n hn, fun _ => rfl⟩, Mo415174.conj_product_pow hn⟩
