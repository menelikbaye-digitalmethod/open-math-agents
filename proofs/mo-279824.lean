import OMAStatements.S_mo_279824


namespace MO279824

open Subgroup

variable {P : Type} [Group P]

lemma comm_swap (A : Subgroup P) [hN : A.Normal] (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hcomm : ∀ g h : P, g * h * g⁻¹ * h⁻¹ ∈ A) (g h y : P) (hy : y ∈ A) :
    (g * h) * y * (g * h)⁻¹ = (h * g) * y * (h * g)⁻¹ := by
  have ht := hcomm g h
  have hw : h * g * y * (h * g)⁻¹ ∈ A := hN.conj_mem y hy (h * g)
  have e : (g * h) * y * (g * h)⁻¹ =
      (g * h * g⁻¹ * h⁻¹) * (h * g * y * (h * g)⁻¹) * (g * h * g⁻¹ * h⁻¹)⁻¹ := by group
  rw [e, hA _ ht _ hw]; group

lemma comm_conj (A : Subgroup P) [hN : A.Normal] (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hcomm : ∀ g h : P, g * h * g⁻¹ * h⁻¹ ∈ A) (c g y : P) (hy : y ∈ A) (hc : c * y = y * c) :
    c * (g * y * g⁻¹) = (g * y * g⁻¹) * c := by
  have h1 := comm_swap A hA hcomm c g y hy
  have h2 : c * y * c⁻¹ = y := by rw [hc]; group
  calc c * (g * y * g⁻¹) = ((c * g) * y * (c * g)⁻¹) * c := by group
    _ = ((g * c) * y * (g * c)⁻¹) * c := by rw [h1]
    _ = (g * (c * y * c⁻¹) * g⁻¹) * c := by group
    _ = _ := by rw [h2]

lemma average (A : Subgroup P) [hN : A.Normal] (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hcomm : ∀ g h : P, g * h * g⁻¹ * h⁻¹ ∈ A) {G : Type} [Group G] (f : P →* G)
    (H : Subgroup P) [Finite H] (hH : ∀ h ∈ H, f h = 1) (hodd : Odd (Nat.card H))
    (z : G) (hz : z * z = 1) (n : ℕ) (x : P) (hx : x ∈ A) (hxn : x ^ n = 1) (hfx : f x = z) :
    ∃ y ∈ A, y ^ n = 1 ∧ f y = z ∧ (∀ h ∈ H, h * y = y * h) ∧
      (∀ c : P, c * x = x * c → c * y = y * c) := by
  classical
  haveI : Fintype H := Fintype.ofFinite H
  letI : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (hA _ a.2 _ b.2) }
  let F : H → A := fun h => ⟨h * x * (h : P)⁻¹, hN.conj_mem x hx h⟩
  let cj : P → A →* A := fun c =>
    { toFun := fun a => ⟨c * a * c⁻¹, hN.conj_mem _ a.2 c⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp only [Subgroup.coe_mul]; group }
  have cjv : ∀ c (a : A), ((cj c a : A) : P) = c * a * c⁻¹ := fun _ _ => rfl
  have fix : ∀ (c : P) (t : A), cj c t = t → c * (t : P) = t * c := by
    intro c t ht
    have e := congrArg Subtype.val ht
    rw [cjv] at e
    calc c * (t : P) = c * t * c⁻¹ * c := by group
      _ = t * c := by rw [e]
  set y : A := ∏ h, F h with hy
  refine ⟨y, y.2, ?_, ?_, ?_, ?_⟩
  · have : y ^ n = 1 := by
      rw [hy, ← Finset.prod_pow]
      apply Finset.prod_eq_one
      intro h _
      ext
      simp [F, conj_pow, hxn]
    have := congrArg Subtype.val this
    simpa using this
  · have key : ∀ s : Finset H, f ((∏ h ∈ s, F h : A) : P) = z ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Subgroup.coe_mul, map_mul, ih,
          Finset.card_insert_of_notMem ha, pow_succ']
        simp [F, hH _ a.2, hfx]
    rw [hy, key, Finset.card_univ, ← Nat.card_eq_fintype_card]
    obtain ⟨k, hk⟩ := hodd
    rw [hk, pow_succ, pow_mul, sq, hz, one_pow, one_mul]
  · intro h0 hh0
    apply fix
    rw [hy, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨h0, hh0⟩ : H)) _ _
      (fun h => by ext; simp only [cjv, F, Equiv.coe_mulLeft, Subgroup.coe_mul]; group)
  · intro c hc
    apply fix
    rw [hy, map_prod]
    refine Finset.prod_congr rfl (fun h _ => ?_)
    ext
    rw [cjv]
    have := comm_conj A hA hcomm c h x hx hc
    simp only [F]
    rw [this]; group

lemma step (S : Subgroup P) [Finite S] (e : ℕ) (hS : ∀ y ∈ S, y ^ (2 ^ e) = 1) (g : P)
    (hg : g ^ (2 ^ e) = 1) (hpres : ∀ y ∈ S, g * y * g⁻¹ ∈ S) (hnt : ∃ y ∈ S, y ≠ 1) :
    ∃ y ∈ S, y ≠ 1 ∧ g * y = y * g := by
  classical
  let σf : S → S := fun y => ⟨g * y * g⁻¹, hpres y y.2⟩
  have hinj : Function.Injective σf := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [σf, mul_left_inj, mul_right_inj] at this
    exact Subtype.ext this
  have hbij : Function.Bijective σf := Finite.injective_iff_bijective.mp hinj
  let σ : Equiv.Perm S := Equiv.ofBijective σf hbij
  have hσpow : ∀ k : ℕ, ∀ y : S, (((σ ^ k) y : S) : P) = g ^ k * y * (g ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply]
      show g * (((σ ^ k) y : S) : P) * g⁻¹ = _
      rw [ih]; group
  have hσ : σ ^ (2 ^ e) = 1 := by
    apply Equiv.ext; intro y; apply Subtype.ext
    rw [hσpow]; simp [hg]
  let K := Subgroup.zpowers σ
  have hK : IsPGroup 2 K := by
    intro k
    refine ⟨e, ?_⟩
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp k.2
    apply Subtype.ext
    rw [SubgroupClass.coe_pow, ← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hσ, one_zpow]
    rfl
  have hSp : IsPGroup 2 S := fun y => ⟨e, Subtype.ext (by simpa using hS y y.2)⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp hSp
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, Subgroup.card_eq_one] at hn
    obtain ⟨y, hy, hy1⟩ := hnt
    rw [hn, Subgroup.mem_bot] at hy
    exact hy1 hy
  have hmod := hK.card_modEq_card_fixedPoints S
  have hstab : K ≤ MulAction.stabilizer (Equiv.Perm S) (1 : S) := by
    rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
    apply Subtype.ext
    show g * 1 * g⁻¹ = 1
    group
  have h1 : (1 : S) ∈ MulAction.fixedPoints K S := by
    intro k
    exact (MulAction.mem_stabilizer_iff).mp (hstab k.2)
  have heven : Nat.card (MulAction.fixedPoints K S) % 2 = 0 := by
    have := hmod.symm
    unfold Nat.ModEq at this
    rw [this, hn]
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simp [pow_succ]
  have hpos : 0 < Nat.card (MulAction.fixedPoints K S) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨1, h1⟩⟩, inferInstance⟩
  have hlt : 1 < Nat.card (MulAction.fixedPoints K S) := by omega
  haveI := (Finite.one_lt_card_iff_nontrivial).mp hlt
  obtain ⟨⟨y, hyfix⟩, hy1⟩ := exists_ne (⟨1, h1⟩ : MulAction.fixedPoints K S)
  refine ⟨y, y.2, ?_, ?_⟩
  · intro h
    apply hy1
    apply Subtype.ext
    exact Subtype.ext h
  · have := hyfix ⟨σ, Subgroup.mem_zpowers σ⟩
    have e2 := congrArg Subtype.val this
    change g * y * g⁻¹ = y at e2
    calc g * (y : P) = g * y * g⁻¹ * g := by group
      _ = y * g := by rw [e2]

/-- Elements of `A` of exponent dividing `n` commuting with all of `cs`. -/
def Wsub (A : Subgroup P) (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (n : ℕ) (cs : Set P) :
    Subgroup P where
  carrier := {y | y ∈ A ∧ y ^ n = 1 ∧ ∀ c ∈ cs, c * y = y * c}
  one_mem' := ⟨A.one_mem, one_pow _, fun c _ => by simp⟩
  mul_mem' := by
    rintro y w ⟨hyA, hyn, hyc⟩ ⟨hwA, hwn, hwc⟩
    refine ⟨A.mul_mem hyA hwA, ?_, fun c hc => ?_⟩
    · rw [Commute.mul_pow (hA _ hyA _ hwA), hyn, hwn, one_mul]
    · exact Commute.mul_right (hyc c hc) (hwc c hc)
  inv_mem' := by
    rintro y ⟨hyA, hyn, hyc⟩
    exact ⟨A.inv_mem hyA, by rw [inv_pow, hyn, inv_one], fun c hc => Commute.inv_right (hyc c hc)⟩

lemma Wsub_conj (A : Subgroup P) [hN : A.Normal] (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hcomm : ∀ g h : P, g * h * g⁻¹ * h⁻¹ ∈ A) (n : ℕ) (cs : Set P) (g y : P)
    (hy : y ∈ Wsub A hA n cs) : g * y * g⁻¹ ∈ Wsub A hA n cs := by
  obtain ⟨hyA, hyn, hyc⟩ := hy
  refine ⟨hN.conj_mem y hyA g, by rw [conj_pow, hyn]; group, fun c hc => ?_⟩
  exact comm_conj A hA hcomm c g y hyA (hyc c hc)

lemma two_part {G : Type} [Group G] (t : G) (h8 : t ^ 8 = 1) (e m : ℕ) (hm : Odd m)
    (ht : t ^ (2 ^ e * m) = 1) : t ^ (2 ^ e) = 1 := by
  have h1 : orderOf t ∣ 2 ^ 3 := orderOf_dvd_of_pow_eq_one (by simpa using h8)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  have h2 : orderOf t ∣ 2 ^ e * m := orderOf_dvd_of_pow_eq_one ht
  rw [hj] at h2
  have hc : Nat.Coprime (2 ^ j) m := Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr hm)
  have h3 : 2 ^ j ∣ 2 ^ e := hc.dvd_of_dvd_mul_right h2
  rw [← hj] at h3
  exact orderOf_dvd_iff_pow_eq_one.mp h3

open DihedralGroup in
lemma D4_twoGen : OMA.S_mo_279824.TwoGen (DihedralGroup 4) := by
  refine ⟨r 1, sr 0, ?_⟩
  rw [eq_top_iff]
  rintro g -
  have ha : (r 1 : DihedralGroup 4) ∈ closure {r 1, sr 0} := subset_closure (by simp)
  have hb : (sr 0 : DihedralGroup 4) ∈ closure {r 1, sr 0} := subset_closure (by simp)
  have hr : ∀ i : ZMod 4, (r i : DihedralGroup 4) ∈ closure {r 1, sr 0} := by
    intro i
    have : (r i : DihedralGroup 4) = r 1 ^ i.val := by rw [r_one_pow, ZMod.natCast_zmod_val]
    rw [this]; exact pow_mem ha _
  cases g with
  | r i => exact hr i
  | sr i =>
    have : (sr i : DihedralGroup 4) = sr 0 * r i := by rw [sr_mul_r, zero_add]
    rw [this]; exact mul_mem hb (hr i)

lemma D4_meta : OMA.S_mo_279824.Metabelian (DihedralGroup 4) := by
  unfold OMA.S_mo_279824.Metabelian
  rw [derivedSeries_succ, derivedSeries_one, commutator_eq_bot_iff_le_centralizer]
  refine le_trans ?_ (center_le_centralizer _)
  rw [commutator_def, commutator_le]
  intro g₁ h₁ g₂ h₂
  clear h₁ h₂
  rw [mem_center_iff]
  revert g₁ g₂
  decide

end MO279824

open MO279824 Subgroup in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279824.main) := by
  intro hmain
  obtain ⟨P, _, hfin, ⟨a, b, hab⟩, hmeta, hcen, f, hf⟩ :=
    hmain (DihedralGroup 4) D4_twoGen D4_meta
  classical
  haveI := hfin
  let A := commutator P
  have h2 : ⁅A, A⁆ = ⊥ := by
    have := hmeta
    unfold OMA.S_mo_279824.Metabelian at this
    rwa [derivedSeries_succ, derivedSeries_one] at this
  have hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    intro x hx y hy
    exact mem_centralizer_iff.mp ((commutator_eq_bot_iff_le_centralizer.mp h2) hy) x hx
  have hcomm : ∀ g h : P, g * h * g⁻¹ * h⁻¹ ∈ A := by
    intro g h
    have := commutator_mem_commutator (mem_top g) (mem_top h)
    rw [← _root_.commutator_def] at this
    simpa [commutatorElement_def] using this
  -- the central involution of D4 lies in the derived subgroup
  let z : DihedralGroup 4 := DihedralGroup.r 2
  have hz1 : z ≠ 1 := by decide
  have hzz : z * z = 1 := by decide
  have hzA : z ∈ commutator (DihedralGroup 4) := by
    have e1 : z = (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 *
        (DihedralGroup.r 1 : DihedralGroup 4)⁻¹ * (DihedralGroup.sr 0 : DihedralGroup 4)⁻¹ := by
      decide
    have e2 := commutator_mem_commutator (mem_top (DihedralGroup.r 1 : DihedralGroup 4))
      (mem_top (DihedralGroup.sr 0 : DihedralGroup 4))
    rw [commutatorElement_def] at e2
    rw [e1, _root_.commutator_def]
    exact e2
  have hmap : (commutator P).map f = commutator (DihedralGroup 4) := by
    rw [_root_.commutator_def, _root_.commutator_def, map_commutator, map_top_of_surjective f hf]
  rw [← hmap] at hzA
  obtain ⟨x, hx, hfx⟩ := mem_map.mp hzA
  -- orders
  have hN0 : Nat.card P ≠ 0 := Nat.card_pos.ne'
  obtain ⟨e, m, hm, hN⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  have hcop : Nat.Coprime (2 ^ e) m := Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hm)
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ e) m
  rw [hcop.gcd_eq_one] at hbez
  set u := Nat.gcdA (2 ^ e) m
  set v := Nat.gcdB (2 ^ e) m
  push_cast at hbez
  have hkill : ∀ (g : P) (k : ℤ), g ^ ((2 ^ e * m : ℕ) * k) = 1 := by
    intro g k
    rw [zpow_mul, zpow_natCast, ← hN, pow_card_eq_one', one_zpow]
  have h8 : ∀ t : DihedralGroup 4, t ^ 8 = 1 := by decide
  have hf2 : ∀ g : P, f g ^ (2 ^ e) = 1 := by
    intro g
    apply two_part (f g) (h8 _) e m hm
    rw [← map_pow, ← hN, pow_card_eq_one', map_one]
  -- odd and 2-parts of the generators
  let parts : P → P × P := fun g => (g ^ ((m : ℤ) * v), g ^ ((2 ^ e : ℤ) * u))
  have hsplit : ∀ g : P, g = (parts g).1 * (parts g).2 := by
    intro g
    simp only [parts]
    rw [← zpow_add, show (m : ℤ) * v + 2 ^ e * u = 1 by linarith, zpow_one]
  have hodd_pow : ∀ g : P, (parts g).2 ^ m = 1 := by
    intro g
    simp only [parts]
    rw [← zpow_natCast, ← zpow_mul, show (2 ^ e : ℤ) * u * m = ((2 ^ e * m : ℕ) : ℤ) * u by
      push_cast; ring]
    exact hkill g u
  have htwo_pow : ∀ g : P, (parts g).1 ^ (2 ^ e) = 1 := by
    intro g
    simp only [parts]
    rw [← zpow_natCast, ← zpow_mul, show (m : ℤ) * v * ((2 ^ e : ℕ) : ℤ) = ((2 ^ e * m : ℕ) : ℤ) * v by
      push_cast; ring]
    exact hkill g v
  have hf_odd : ∀ g : P, f (parts g).2 = 1 := by
    intro g
    simp only [parts]
    rw [map_zpow, zpow_mul, show ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, hf2, one_zpow]
  have hHodd : ∀ g : P, (∀ h ∈ zpowers (parts g).2, f h = 1) ∧ Odd (Nat.card (zpowers (parts g).2)) := by
    intro g
    refine ⟨fun h hh => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hh
      rw [map_zpow, hf_odd, one_zpow]
    · rw [Nat.card_zpowers]
      exact Odd.of_dvd_nat hm (orderOf_dvd_of_pow_eq_one (hodd_pow g))
  set ao := (parts a).2
  set a2 := (parts a).1
  set bo := (parts b).2
  set b2 := (parts b).1
  -- starting element
  have hx' : x ^ m ∈ A := pow_mem hx m
  have hx'n : (x ^ m) ^ (2 ^ e) = 1 := by
    rw [← pow_mul, mul_comm, ← hN, pow_card_eq_one']
  have hfx' : f (x ^ m) = z := by
    obtain ⟨k, hk⟩ := hm
    rw [map_pow, hfx, hk, pow_succ, pow_mul, sq, hzz, one_pow, one_mul]
  obtain ⟨y1, hy1A, hy1n, hfy1, hy1a, -⟩ :=
    average A hA hcomm f (zpowers ao) (hHodd a).1 (hHodd a).2 z hzz _ _ hx' hx'n hfx'
  obtain ⟨y2, hy2A, hy2n, hfy2, hy2b, hy2c⟩ :=
    average A hA hcomm f (zpowers bo) (hHodd b).1 (hHodd b).2 z hzz _ _ hy1A hy1n hfy1
  have hy2a : ao * y2 = y2 * ao := hy2c ao (hy1a ao (mem_zpowers ao))
  have hy2b' : bo * y2 = y2 * bo := hy2b bo (mem_zpowers bo)
  have hy2W : y2 ∈ Wsub A hA (2 ^ e) {ao, bo} := by
    refine ⟨hy2A, hy2n, fun c hc => ?_⟩
    rcases hc with rfl | rfl
    · exact hy2a
    · exact hy2b'
  have hy2ne : y2 ≠ 1 := by
    intro h; rw [h, map_one] at hfy2; exact hz1 hfy2.symm
  have hS2 : ∀ (cs : Set P), ∀ y ∈ Wsub A hA (2 ^ e) cs, y ^ (2 ^ e) = 1 := fun _ _ hy => hy.2.1
  obtain ⟨y3, hy3, hy3ne, hy3c⟩ := step (Wsub A hA (2 ^ e) {ao, bo}) e (hS2 _) a2 (htwo_pow a)
    (fun y hy => Wsub_conj A hA hcomm _ _ a2 y hy) ⟨y2, hy2W, hy2ne⟩
  have hy3W : y3 ∈ Wsub A hA (2 ^ e) {a2, ao, bo} := by
    refine ⟨hy3.1, hy3.2.1, fun c hc => ?_⟩
    rcases hc with rfl | hc
    · exact hy3c
    · exact hy3.2.2 c hc
  obtain ⟨y4, hy4, hy4ne, hy4c⟩ := step (Wsub A hA (2 ^ e) {a2, ao, bo}) e (hS2 _) b2 (htwo_pow b)
    (fun y hy => Wsub_conj A hA hcomm _ _ b2 y hy) ⟨y3, hy3W, hy3ne⟩
  have hca : a * y4 = y4 * a := by
    rw [hsplit a]
    exact Commute.mul_left (hy4.2.2 a2 (by simp)) (hy4.2.2 ao (by simp))
  have hcb : b * y4 = y4 * b := by
    rw [hsplit b]
    exact Commute.mul_left hy4c (hy4.2.2 bo (by simp))
  have hcl : closure {a, b} ≤ centralizer {y4} := by
    rw [closure_le]
    intro g hg
    rw [SetLike.mem_coe, mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    rcases hg with rfl | rfl
    · exact hca.symm
    · exact hcb.symm
  rw [hab] at hcl
  have hcen4 : y4 ∈ center P := by
    rw [mem_center_iff]
    intro g
    exact (mem_centralizer_iff.mp (hcl (mem_top g)) y4 rfl).symm
  rw [hcen, mem_bot] at hcen4
  exact hy4ne hcen4
