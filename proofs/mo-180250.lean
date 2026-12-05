import OMAStatements.S_mo_180250

open Topology Filter

namespace OMA.S_mo_180250_Proof

noncomputable section

private abbrev T := AddCircle (1 : ℝ)

private def mkT : ℝ →+ T := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

private def isDyadic4 (q : ℚ) : Prop :=
  ∃ k : ℕ, ∃ m : ℤ, q = (m : ℚ) / (4 : ℚ) ^ k

private lemma isDyadic4_zero : isDyadic4 0 :=
  ⟨0, 0, by norm_num⟩

private lemma isDyadic4_add {p q : ℚ} (hp : isDyadic4 p) (hq : isDyadic4 q) :
    isDyadic4 (p + q) := by
  rcases hp with ⟨k1, m1, rfl⟩
  rcases hq with ⟨k2, m2, rfl⟩
  refine ⟨k1 + k2, m1 * (4 : ℤ) ^ k2 + m2 * (4 : ℤ) ^ k1, ?_⟩
  push_cast
  have h1 : (4 : ℚ) ^ k1 ≠ 0 := pow_ne_zero k1 (by norm_num)
  have h2 : (4 : ℚ) ^ k2 ≠ 0 := pow_ne_zero k2 (by norm_num)
  rw [pow_add]
  field_simp [h1, h2]

private lemma isDyadic4_neg {p : ℚ} (hp : isDyadic4 p) : isDyadic4 (-p) := by
  rcases hp with ⟨k, m, rfl⟩
  refine ⟨k, -m, ?_⟩
  push_cast
  ring

private def E0Sub : AddSubgroup (ℚ × ℚ) where
  carrier := { p : ℚ × ℚ | isDyadic4 p.1 ∧ isDyadic4 p.2 ∧ ∃ z : ℤ, 3 * p.1 - p.2 = z }
  zero_mem' := ⟨isDyadic4_zero, isDyadic4_zero, 0, by norm_num⟩
  add_mem' := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨ha1, hb1, z1, hz1⟩ ⟨ha2, hb2, z2, hz2⟩
    refine ⟨isDyadic4_add ha1 ha2, isDyadic4_add hb1 hb2, z1 + z2, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]
    dsimp only at hz1 hz2 ⊢
    push_cast
    linarith
  neg_mem' := by
    rintro ⟨a, b⟩ ⟨ha, hb, z, hz⟩
    refine ⟨isDyadic4_neg ha, isDyadic4_neg hb, -z, ?_⟩
    simp only [Prod.fst_neg, Prod.snd_neg]
    dsimp only at hz ⊢
    push_cast
    linarith

private abbrev E0 := ↥E0Sub

private lemma three_dvd_one_sub_four_pow (k : ℕ) : (3 : ℤ) ∣ (1 - (4 : ℤ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨4 * c - 1, ?_⟩
    rw [pow_succ]
    linarith

private def aCoeff (k : ℕ) : ℤ := (1 - (4 : ℤ) ^ k) / 3

private lemma three_mul_aCoeff (k : ℕ) : 3 * aCoeff k = 1 - (4 : ℤ) ^ k :=
  Int.mul_ediv_cancel' (three_dvd_one_sub_four_pow k)

private def e0 : E0 :=
  ⟨(1, 0), ⟨⟨0, 1, by norm_num⟩, isDyadic4_zero, 3, by norm_num⟩⟩

private def y0 (k : ℕ) : E0 :=
  ⟨((aCoeff k : ℚ) / (4 : ℚ) ^ k, (1 : ℚ) / (4 : ℚ) ^ k), by
    refine ⟨⟨k, aCoeff k, rfl⟩, ⟨k, 1, by norm_num⟩, -1, ?_⟩
    have h3 : (3 : ℚ) * (aCoeff k : ℚ) = 1 - (4 : ℚ) ^ k := by
      exact_mod_cast three_mul_aCoeff k
    have h4 : (4 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    push_cast
    field_simp [h4]
    linarith⟩

private lemma four_pow_nsmul_y0 (k : ℕ) :
    (4 ^ k : ℕ) • y0 k = y0 0 + (aCoeff k) • e0 := by
  apply Subtype.ext
  apply Prod.ext
  · simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
      Prod.smul_fst, Prod.fst_add, y0, e0]
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    have h4 : (4 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have ha0 : aCoeff 0 = 0 := by norm_num [aCoeff]
    rw [ha0]
    push_cast
    field_simp [h4]
    ring
  · simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
      Prod.smul_snd, Prod.snd_add, y0, e0]
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    have h4 : (4 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    push_cast
    field_simp [h4]
    ring

private lemma E0_snd_eq_zero (p : E0) (hp : p.1.2 = 0) : ∃ n : ℤ, p = n • e0 := by
  rcases p.2 with ⟨⟨k, m, hm⟩, _, z, hz⟩
  rw [hp, sub_zero] at hz
  rw [hm] at hz
  have h4 : (4 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hq : (3 : ℚ) * (m : ℚ) = (z : ℚ) * (4 : ℚ) ^ k := by
    field_simp [h4] at hz
    linarith
  have hi : (3 : ℤ) * m = z * (4 : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : (4 : ℤ) ^ k ∣ (3 : ℤ) * m := ⟨z, by linarith⟩
  have hcop : IsCoprime ((4 : ℤ) ^ k) (3 : ℤ) := by
    refine IsCoprime.pow_left ?_
    exact ⟨1, -1, by norm_num⟩
  have hdvd_m : (4 : ℤ) ^ k ∣ m := hcop.dvd_of_dvd_mul_left hdvd
  rcases hdvd_m with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · simp only [AddSubgroup.coe_zsmul, Prod.smul_fst, e0]
    simp only [zsmul_eq_mul]
    rw [hm, hn]
    push_cast
    field_simp [h4]
  · simp only [AddSubgroup.coe_zsmul, Prod.smul_snd, e0]
    simp only [zsmul_eq_mul, mul_zero]
    exact hp

private lemma E0_finset_basis (S : Finset E0) :
    ∃ K : ℕ, ∀ p ∈ S, ∃ n m : ℤ, p = n • e0 + m • y0 K := by
  classical
  have hchoose : ∀ p : E0, ∃ k : ℕ, ∃ m : ℤ, p.1.2 = (m : ℚ) / (4 : ℚ) ^ k :=
    fun p => p.2.2.1
  choose kf mf hmf using hchoose
  refine ⟨S.sup kf, fun p hp => ?_⟩
  have hle : kf p ≤ S.sup kf := Finset.le_sup hp
  let K := S.sup kf
  let m' : ℤ := mf p * (4 : ℤ) ^ (K - kf p)
  have hdiff : (p - m' • y0 K).1.2 = 0 := by
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, Prod.snd_sub, Prod.smul_snd, y0]
    simp only [zsmul_eq_mul]
    rw [hmf p]
    simp only [m']
    push_cast
    have h4k : (4 : ℚ) ^ (kf p) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4K : (4 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow : (4 : ℚ) ^ K = (4 : ℚ) ^ (kf p) * (4 : ℚ) ^ (K - kf p) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow]
    field_simp [h4k]
    ring
  obtain ⟨n, hn⟩ := E0_snd_eq_zero (p - m' • y0 K) hdiff
  refine ⟨n, m', ?_⟩
  have : p = (p - m' • y0 K) + m' • y0 K := by abel
  rw [this, hn]

private def G0Sub : AddSubgroup (E0 → T) where
  carrier := { f : E0 → T | ∀ x y : E0, f (x + y) = f x + f y }
  zero_mem' := fun _ _ => by simp
  add_mem' := fun hf hg x y => by
    simp only [Pi.add_apply, hf x y, hg x y]
    abel
  neg_mem' := fun hf x y => by
    simp only [Pi.neg_apply, hf x y, neg_add]

private abbrev G0 := ↥G0Sub

private def G0.toAddMonoidHom (χ : G0) : E0 →+ T where
  toFun := χ.1
  map_zero' := by
    have h := χ.2 0 0
    simpa using h.symm
  map_add' := χ.2

private lemma isClosed_G0Sub : IsClosed (G0Sub : Set (E0 → T)) := by
  have heq : (G0Sub : Set (E0 → T)) =
      ⋂ x : E0, ⋂ y : E0, { f : E0 → T | f (x + y) = f x + f y } := by
    ext f
    simp [G0Sub]
  rw [heq]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))

private instance : CompactSpace G0 :=
  isCompact_iff_compactSpace.mp isClosed_G0Sub.isCompact

private def phiG0 (t1 t2 : ℝ) : G0 :=
  ⟨fun p : E0 => ((t1 * (p.1.1 : ℝ) + t2 * (p.1.2 : ℝ) : ℝ) : T), fun x y => by
    dsimp only
    have h1 : ((x + y).1.1 : ℝ) = (x.1.1 : ℝ) + (y.1.1 : ℝ) := by
      exact_mod_cast (rfl : (x + y).1.1 = x.1.1 + y.1.1)
    have h2 : ((x + y).1.2 : ℝ) = (x.1.2 : ℝ) + (y.1.2 : ℝ) := by
      exact_mod_cast (rfl : (x + y).1.2 = x.1.2 + y.1.2)
    rw [h1, h2]
    have hlin : t1 * ((x.1.1 : ℝ) + (y.1.1 : ℝ)) + t2 * ((x.1.2 : ℝ) + (y.1.2 : ℝ)) =
        (t1 * (x.1.1 : ℝ) + t2 * (x.1.2 : ℝ)) + (t1 * (y.1.1 : ℝ) + t2 * (y.1.2 : ℝ)) := by
      ring
    rw [hlin]
    exact mkT.map_add _ _⟩

private lemma continuous_phiG0 : Continuous (fun v : ℝ × ℝ => phiG0 v.1 v.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun p => ?_
  exact QuotientAddGroup.continuous_mk.comp
    ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))

private lemma phiG0_e0 (t1 t2 : ℝ) : (phiG0 t1 t2).1 e0 = (t1 : T) := by
  simp [phiG0, e0]

private lemma phiG0_y0 (t1 t2 : ℝ) (K : ℕ) :
    (phiG0 t1 t2).1 (y0 K) =
      ((t1 * ((aCoeff K : ℝ) / (4 : ℝ) ^ K) + t2 * (1 / (4 : ℝ) ^ K) : ℝ) : T) := by
  simp [phiG0, y0]

private lemma dense_range_phiG0 : Dense (Set.range (fun v : ℝ × ℝ => phiG0 v.1 v.2)) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨χ, hχU⟩
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨W, hW_open, rfl⟩
  rw [isOpen_pi_iff] at hW_open
  obtain ⟨S, V, hV, hVW⟩ := hW_open χ.1 hχU
  obtain ⟨K, hK⟩ := E0_finset_basis S
  obtain ⟨θ1, hθ1⟩ := QuotientAddGroup.mk_surjective (χ.1 e0)
  obtain ⟨θ2, hθ2⟩ := QuotientAddGroup.mk_surjective (χ.1 (y0 K))
  let t1 : ℝ := θ1
  let t2 : ℝ := (4 : ℝ) ^ K * θ2 - (aCoeff K : ℝ) * θ1
  have hagree_e0 : (phiG0 t1 t2).1 e0 = χ.1 e0 := by
    rw [phiG0_e0]
    exact hθ1
  have hagree_y0 : (phiG0 t1 t2).1 (y0 K) = χ.1 (y0 K) := by
    rw [phiG0_y0]
    have h4 : (4 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
    have hcalc : t1 * ((aCoeff K : ℝ) / (4 : ℝ) ^ K) + t2 * (1 / (4 : ℝ) ^ K) = θ2 := by
      simp only [t1, t2]
      field_simp [h4]
      ring
    rw [hcalc]
    exact hθ2
  have hagree_S : ∀ p ∈ S, (phiG0 t1 t2).1 p = χ.1 p := by
    intro p hp
    obtain ⟨n, m, rfl⟩ := hK p hp
    change (phiG0 t1 t2).toAddMonoidHom (n • e0 + m • y0 K) =
      χ.toAddMonoidHom (n • e0 + m • y0 K)
    simp only [map_add, map_zsmul]
    change n • (phiG0 t1 t2).1 e0 + m • (phiG0 t1 t2).1 (y0 K) =
      n • χ.1 e0 + m • χ.1 (y0 K)
    rw [hagree_e0, hagree_y0]
  refine ⟨phiG0 t1 t2, ?_, ⟨(t1, t2), rfl⟩⟩
  change (phiG0 t1 t2).1 ∈ W
  exact hVW (fun p hp => by rw [hagree_S p hp]; exact (hV p hp).2)

private instance : ConnectedSpace G0 := by
  have hconn_range : IsConnected (Set.range (fun v : ℝ × ℝ => phiG0 v.1 v.2)) :=
    isConnected_range continuous_phiG0
  have hconn_univ : IsConnected (Set.univ : Set G0) := by
    rw [← dense_range_phiG0.closure_eq]
    exact hconn_range.closure
  exact { isPreconnected_univ := hconn_univ.isPreconnected, toNonempty := ⟨0⟩ }

private def H0Set : Set G0 := { χ : G0 | χ.1 e0 = 0 }

private lemma isConnected_H0Set : IsConnected H0Set := by
  let ψ : ℝ → G0 := fun t => phiG0 0 t
  have hψ_cont : Continuous ψ :=
    continuous_phiG0.comp (continuous_const.prodMk continuous_id)
  have hrange_conn : IsConnected (Set.range ψ) := isConnected_range hψ_cont
  have hrange_sub : Set.range ψ ⊆ H0Set := by
    rintro _ ⟨t, rfl⟩
    change (phiG0 0 t).1 e0 = 0
    rw [phiG0_e0]
    rfl
  have hsub_clos : H0Set ⊆ closure (Set.range ψ) := by
    intro χ hχ
    rw [mem_closure_iff]
    intro U hU hχU
    rw [isOpen_induced_iff] at hU
    rcases hU with ⟨W, hW_open, rfl⟩
    rw [isOpen_pi_iff] at hW_open
    obtain ⟨S, V, hV, hVW⟩ := hW_open χ.1 hχU
    obtain ⟨K, hK⟩ := E0_finset_basis S
    obtain ⟨θ2, hθ2⟩ := QuotientAddGroup.mk_surjective (χ.1 (y0 K))
    let t2 : ℝ := (4 : ℝ) ^ K * θ2
    have hagree_e0 : (ψ t2).1 e0 = χ.1 e0 := by
      have h1 : (ψ t2).1 e0 = 0 := by
        change (phiG0 0 t2).1 e0 = 0
        rw [phiG0_e0]
        rfl
      rw [h1, hχ]
    have hagree_y0 : (ψ t2).1 (y0 K) = χ.1 (y0 K) := by
      change (phiG0 0 t2).1 (y0 K) = χ.1 (y0 K)
      rw [phiG0_y0]
      have h4 : (4 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
      have hcalc : (0 : ℝ) * ((aCoeff K : ℝ) / (4 : ℝ) ^ K) + t2 * (1 / (4 : ℝ) ^ K) = θ2 := by
        simp only [t2]
        field_simp [h4]
        ring
      rw [hcalc]
      exact hθ2
    have hagree_S : ∀ p ∈ S, (ψ t2).1 p = χ.1 p := by
      intro p hp
      obtain ⟨n, m, rfl⟩ := hK p hp
      change (ψ t2).toAddMonoidHom (n • e0 + m • y0 K) =
        χ.toAddMonoidHom (n • e0 + m • y0 K)
      simp only [map_add, map_zsmul]
      change n • (ψ t2).1 e0 + m • (ψ t2).1 (y0 K) = n • χ.1 e0 + m • χ.1 (y0 K)
      rw [hagree_e0, hagree_y0]
    refine ⟨ψ t2, ?_, ⟨t2, rfl⟩⟩
    change (ψ t2).1 ∈ W
    exact hVW (fun p hp => by rw [hagree_S p hp]; exact (hV p hp).2)
  exact hrange_conn.subset_closure hrange_sub hsub_clos

private abbrev G := ℕ → G0

private def piHom : G →+ (ℕ → T) where
  toFun g n := (g n).1 e0
  map_zero' := by ext n; rfl
  map_add' g1 g2 := by ext n; rfl

private lemma continuous_piHom : Continuous piHom :=
  continuous_pi fun n => (continuous_apply e0).comp (continuous_subtype_val.comp (continuous_apply n))

private lemma surjective_piHom : Function.Surjective piHom := by
  intro z
  choose θ hθ using fun n => QuotientAddGroup.mk_surjective (z n)
  refine ⟨fun n => phiG0 (θ n) 0, ?_⟩
  ext n
  change (phiG0 (θ n) 0).1 e0 = z n
  rw [phiG0_e0]
  exact hθ n

private def H : AddSubgroup G := piHom.ker

private lemma isClosed_H : IsClosed (H : Set G) := by
  change IsClosed (piHom ⁻¹' {0})
  exact isClosed_singleton.preimage continuous_piHom

private lemma isConnected_H : IsConnected (H : Set G) := by
  have heq : (H : Set G) = Set.univ.pi (fun _ : ℕ => H0Set) := by
    ext g
    simp [H, piHom, H0Set, funext_iff]
  rw [heq]
  exact isConnected_univ_pi.mpr (fun _ => isConnected_H0Set)

private def oneParamCoord (k : ℕ) : ℝ →+ G where
  toFun t n := if n = k then phiG0 t 0 else 0
  map_zero' := by
    ext n p
    split_ifs <;> simp [phiG0]
  map_add' t s := by
    ext n p
    simp only [Pi.add_apply, AddSubgroup.coe_add]
    split_ifs
    · change (((t + s) * (p.1.1 : ℝ) + 0 * (p.1.2 : ℝ) : ℝ) : T) =
        ((t * (p.1.1 : ℝ) + 0 * (p.1.2 : ℝ) : ℝ) : T) +
        ((s * (p.1.1 : ℝ) + 0 * (p.1.2 : ℝ) : ℝ) : T)
      rw [show (t + s) * (p.1.1 : ℝ) + 0 * (p.1.2 : ℝ) =
        (t * (p.1.1 : ℝ) + 0 * (p.1.2 : ℝ)) + (s * (p.1.1 : ℝ) + 0 * (p.1.2 : ℝ)) by ring]
      exact mkT.map_add _ _
    · simp

private lemma continuous_oneParamCoord (k : ℕ) : Continuous (oneParamCoord k) := by
  refine continuous_pi fun n => ?_
  by_cases hnk : n = k
  · simp only [oneParamCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos hnk]
    exact continuous_phiG0.comp (continuous_id.prodMk continuous_const)
  · simp only [oneParamCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_neg hnk]
    exact continuous_const

private lemma coe_addCircle_eq_zero_iff (r : ℝ) :
    ((r : ℝ) : T) = 0 ↔ ∃ z : ℤ, r = z := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by simpa using hz.symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by simp⟩

private lemma half_coe_ne_zero : ((1 / 2 : ℝ) : T) ≠ 0 := by
  intro h
  rw [coe_addCircle_eq_zero_iff] at h
  rcases h with ⟨z, hz⟩
  have h2 : (1 : ℝ) = 2 * (z : ℝ) := by linarith
  have hi : (1 : ℤ) = 2 * z := by exact_mod_cast h2
  omega

private lemma piHom_sum_oneParamCoord {n : ℕ} (c : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    piHom (∑ i : Fin n, oneParamCoord i.1 (c i * t)) j.1 = ((c j * t : ℝ) : T) := by
  rw [map_sum]
  simp only [Finset.sum_apply, piHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, oneParamCoord]
  rw [Finset.sum_eq_single j]
  · simp [phiG0_e0]
  · intro i _ hij
    have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
    simp [if_neg hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma isInfiniteDimensional_G : OMA.S_mo_180250.IsInfiniteDimensionalGroup G := by
  intro n
  refine ⟨fun i => oneParamCoord i.1, fun i => continuous_oneParamCoord i.1, fun c hc j => ?_⟩
  by_contra hcj
  have hval := congr_fun (congr_arg piHom (hc (1 / (2 * c j)))) j.1
  rw [piHom_sum_oneParamCoord, map_zero, Pi.zero_apply] at hval
  have hcalc : c j * (1 / (2 * c j)) = 1 / 2 := by field_simp [hcj]
  rw [hcalc] at hval
  exact half_coe_ne_zero hval

private lemma isInfiniteDimensional_quotient :
    OMA.S_mo_180250.IsInfiniteDimensionalGroup (G ⧸ H) := by
  intro n
  let qH : G →+ G ⧸ H := QuotientAddGroup.mk' H
  refine ⟨fun i => qH.comp (oneParamCoord i.1),
    fun i => QuotientAddGroup.continuous_mk.comp (continuous_oneParamCoord i.1),
    fun c hc j => ?_⟩
  by_contra hcj
  have hmem : (∑ i : Fin n, oneParamCoord i.1 (c i * (1 / (2 * c j)))) ∈ H := by
    have h0 := hc (1 / (2 * c j))
    simp only [AddMonoidHom.comp_apply] at h0
    rw [← map_sum] at h0
    exact (QuotientAddGroup.eq_zero_iff _).mp h0
  have hpi : piHom (∑ i : Fin n, oneParamCoord i.1 (c i * (1 / (2 * c j)))) = 0 := hmem
  have hval := congr_fun hpi j.1
  rw [piHom_sum_oneParamCoord, Pi.zero_apply] at hval
  have hcalc : c j * (1 / (2 * c j)) = 1 / 2 := by field_simp [hcj]
  rw [hcalc] at hval
  exact half_coe_ne_zero hval

private lemma path_lift_addCircle (γ : ℝ → T) (hγ : Continuous γ) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ((F t : ℝ) : T) = γ t := by
  classical
  let I : Set ℝ := Set.Ioo (-1 / 4 : ℝ) (1 / 4)
  let q : ℝ → T := fun r => (r : T)
  have hq_cont : Continuous q := QuotientAddGroup.continuous_mk
  have hq_open : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  have hq_inj : Set.InjOn q I := by
    intro x hx y hy hxy
    have hsub : q (x - y) = 0 := by
      change ((x - y : ℝ) : T) = 0
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hxy
    rw [coe_addCircle_eq_zero_iff] at hsub
    rcases hsub with ⟨z, hz⟩
    have hlt1 : (z : ℝ) < 1 / 2 := by linarith [hx.2, hy.1]
    have hgt1 : -(1 / 2 : ℝ) < (z : ℝ) := by linarith [hx.1, hy.2]
    have hz0 : z = 0 := by
      have h1 : z < 1 := by exact_mod_cast (by linarith : (z : ℝ) < 1)
      have h2 : (-1 : ℤ) < z := by exact_mod_cast (by linarith : (-1 : ℝ) < (z : ℝ))
      omega
    rw [hz0, Int.cast_zero] at hz
    linarith
  let W : Set T := q '' I
  have hW_open : IsOpen W := hq_open I isOpen_Ioo
  have h0W : (0 : T) ∈ W := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  let inv : T → ℝ := fun x => if hx : ∃ r ∈ I, q r = x then Classical.choose hx else 0
  have hinv_spec : ∀ x ∈ W, inv x ∈ I ∧ q (inv x) = x := by
    intro x hx
    have hx' : ∃ r ∈ I, q r = x := hx
    dsimp only [inv]
    rw [dif_pos hx']
    exact Classical.choose_spec hx'
  have hinv_left : ∀ r ∈ I, inv (q r) = r := by
    intro r hr
    have hmem : q r ∈ W := ⟨r, hr, rfl⟩
    exact hq_inj (hinv_spec (q r) hmem).1 hr (hinv_spec (q r) hmem).2
  have hinv_zero : inv 0 = 0 := by
    have : (0 : T) = q 0 := rfl
    rw [this]
    exact hinv_left 0 ⟨by norm_num, by norm_num⟩
  have hinv_cont : ContinuousOn inv W := by
    intro x hx
    obtain ⟨r, hrI, rfl⟩ := hx
    rw [ContinuousWithinAt, hinv_left r hrI]
    intro V hV
    rw [mem_nhds_iff] at hV
    obtain ⟨U0, hU0V, hU0_open, hrU0⟩ := hV
    have hU_open : IsOpen (q '' (I ∩ U0)) := hq_open _ (isOpen_Ioo.inter hU0_open)
    have hmemU : q r ∈ q '' (I ∩ U0) := ⟨r, ⟨hrI, hrU0⟩, rfl⟩
    have hmem_nw : q '' (I ∩ U0) ∈ nhdsWithin (q r) W :=
      nhdsWithin_le_nhds (hU_open.mem_nhds hmemU)
    rw [Filter.mem_map]
    refine Filter.mem_of_superset hmem_nw ?_
    rintro y ⟨s, ⟨hsI, hsU0⟩, rfl⟩
    simp only [Set.mem_preimage]
    rw [hinv_left s hsI]
    exact hU0V hsU0
  have h_sub_cont : Continuous (fun p : ℝ × ℝ => γ p.1 - γ p.2) :=
    (hγ.comp continuous_fst).sub (hγ.comp continuous_snd)
  have hcover : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ r > 0,
      ∀ s ∈ Metric.ball t r, ∀ u ∈ Metric.ball t r, γ s - γ u ∈ W := by
    intro t _
    have hmem : (fun p : ℝ × ℝ => γ p.1 - γ p.2) ⁻¹' W ∈ nhds (t, t) :=
      (hW_open.preimage h_sub_cont).mem_nhds (by simp [h0W])
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨A, hA, B, hB, hAB⟩
    rw [Metric.mem_nhds_iff] at hA hB
    rcases hA with ⟨r1, hr1, hball1⟩
    rcases hB with ⟨r2, hr2, hball2⟩
    refine ⟨min r1 r2, lt_min hr1 hr2, fun s hs u hu => ?_⟩
    have hsA : s ∈ A := hball1 (Metric.ball_subset_ball (min_le_left r1 r2) hs)
    have huB : u ∈ B := hball2 (Metric.ball_subset_ball (min_le_right r1 r2) hu)
    exact hAB (Set.mk_mem_prod hsA huB)
  choose rad hrad_pos hrad_W using hcover
  have hleb := lebesgue_number_lemma_of_metric (s := Set.Icc (0 : ℝ) 1) isCompact_Icc
    (c := fun t : Set.Icc (0 : ℝ) 1 => Metric.ball t.1 (rad t.1 t.2))
    (fun t => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos x hx)⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := hleb
  obtain ⟨M0, hM0⟩ := exists_nat_one_div_lt hδ_pos
  let M : ℕ := M0 + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_lt : 1 / (M : ℝ) < δ := by
    simpa [M] using hM0
  have hstep : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |s - u| ≤ 1 / (M : ℝ) → γ s - γ u ∈ W := by
    intro s hs u hu hdist
    obtain ⟨t, ht⟩ := hδ u hu
    have hu_mem : u ∈ Metric.ball t.1 (rad t.1 t.2) := ht (Metric.mem_ball_self hδ_pos)
    have hs_ball : s ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_le_of_lt hdist hM_lt
    have hs_mem : s ∈ Metric.ball t.1 (rad t.1 t.2) := ht hs_ball
    exact hrad_W t.1 t.2 s hs_mem u hu_mem
  have hbuild : ∀ j : ℕ, j ≤ M →
      ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 ((j : ℝ) / (M : ℝ))) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ((j : ℝ) / (M : ℝ)), q (F t) = γ t := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨r0, hr0⟩ := QuotientAddGroup.mk_surjective (γ 0)
      refine ⟨fun _ => r0, continuousOn_const, fun t ht => ?_⟩
      simp only [Nat.cast_zero, zero_div, Set.Icc_self, Set.mem_singleton_iff] at ht
      subst ht
      exact hr0
    | succ j ih =>
      intro hj_le
      obtain ⟨Fj, hFj_cont, hFj_lift⟩ := ih (Nat.le_of_succ_le hj_le)
      let a : ℝ := (j : ℝ) / (M : ℝ)
      let b : ℝ := ((j + 1 : ℕ) : ℝ) / (M : ℝ)
      have ha_nonneg : 0 ≤ a := div_nonneg (Nat.cast_nonneg j) (le_of_lt hM_pos)
      have hab : a ≤ b := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
        exact_mod_cast Nat.le_succ j
      have hb_le_one : b ≤ 1 := by
        rw [div_le_one hM_pos]
        exact_mod_cast hj_le
      have hba : b - a = 1 / (M : ℝ) := by
        simp only [a, b]
        push_cast
        field_simp [ne_of_gt hM_pos]
        ring
      let G : ℝ → ℝ := fun t => Fj a + inv (γ t - γ a)
      let F' : ℝ → ℝ := fun t => if t ≤ a then Fj t else G t
      have hW_on : ∀ t ∈ Set.Icc a b, γ t - γ a ∈ W := by
        intro t ht
        refine hstep t ⟨le_trans ha_nonneg ht.1, le_trans ht.2 hb_le_one⟩
          a ⟨ha_nonneg, le_trans hab hb_le_one⟩ ?_
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, hba]
      have hG_cont : ContinuousOn G (Set.Icc a b) := by
        refine continuousOn_const.add ?_
        exact hinv_cont.comp (hγ.sub continuous_const).continuousOn hW_on
      have hG_a : G a = Fj a := by
        simp [G, hinv_zero]
      have hF'_eq_left : Set.EqOn F' Fj (Set.Icc 0 a) := by
        intro t ht
        simp [F', if_pos ht.2]
      have hF'_eq_right : Set.EqOn F' G (Set.Icc a b) := by
        intro t ht
        by_cases hta : t ≤ a
        · have heq : t = a := le_antisymm hta ht.1
          subst heq
          simp [F', hG_a]
        · simp [F', if_neg hta]
      have hunion : Set.Icc (0 : ℝ) b = Set.Icc 0 a ∪ Set.Icc a b :=
        (Set.Icc_union_Icc_eq_Icc ha_nonneg hab).symm
      have hF'_cont : ContinuousOn F' (Set.Icc 0 b) := by
        rw [hunion]
        exact (hFj_cont.congr hF'_eq_left).union_of_isClosed
          (hG_cont.congr hF'_eq_right) isClosed_Icc isClosed_Icc
      have hF'_lift : ∀ t ∈ Set.Icc (0 : ℝ) b, q (F' t) = γ t := by
        intro t ht
        rw [hunion] at ht
        rcases ht with ht1 | ht2
        · rw [hF'_eq_left ht1]
          exact hFj_lift t ht1
        · rw [hF'_eq_right ht2]
          change q (Fj a + inv (γ t - γ a)) = γ t
          have hq_add : q (Fj a + inv (γ t - γ a)) = q (Fj a) + q (inv (γ t - γ a)) :=
            mkT.map_add _ _
          rw [hq_add, hFj_lift a ⟨ha_nonneg, le_rfl⟩, (hinv_spec _ (hW_on t ht2)).2]
          abel
      exact ⟨F', hF'_cont, hF'_lift⟩
  obtain ⟨F, hF_cont, hF_lift⟩ := hbuild M le_rfl
  rw [div_self (ne_of_gt hM_pos)] at hF_cont hF_lift
  exact ⟨F, hF_cont, hF_lift⟩

private lemma int_valued_continuousOn_Icc_const (h : ℝ → ℝ)
    (hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hint : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ z : ℤ, h t = z) :
    h 1 = h 0 := by
  by_contra hne
  obtain ⟨z0, hz0⟩ := hint 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨z1, hz1⟩ := hint 1 ⟨zero_le_one, le_rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (z1 : ℝ) + 1 / 2 ∈ Set.Icc (h 1) (h 0) := by
      have hz_lt : z1 < z0 := by exact_mod_cast (by linarith : (z1 : ℝ) < (z0 : ℝ))
      have hz_le : (z1 : ℝ) + 1 ≤ (z0 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz_lt
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem
    obtain ⟨zs, hzs⟩ := hint s hs
    have hhalf : (zs : ℝ) - (z1 : ℝ) = 1 / 2 := by linarith
    have h2 : (2 : ℝ) * ((zs - z1 : ℤ) : ℝ) = 1 := by push_cast; linarith
    have hi : (2 : ℤ) * (zs - z1) = 1 := by exact_mod_cast h2
    omega
  · have hmem : (z0 : ℝ) + 1 / 2 ∈ Set.Icc (h 0) (h 1) := by
      have hz_lt : z0 < z1 := by exact_mod_cast (by linarith : (z0 : ℝ) < (z1 : ℝ))
      have hz_le : (z0 : ℝ) + 1 ≤ (z1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz_lt
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem
    obtain ⟨zs, hzs⟩ := hint s hs
    have h2 : (2 : ℝ) * ((zs - z0 : ℤ) : ℝ) = 1 := by push_cast; linarith
    have hi : (2 : ℤ) * (zs - z0) = 1 := by exact_mod_cast h2
    omega

end

end OMA.S_mo_180250_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180250.main) := by
  intro hmain
  obtain ⟨U, hU_open, ⟨x0, hx0⟩, s, hs_cont, hs_sec⟩ :=
    hmain OMA.S_mo_180250_Proof.G OMA.S_mo_180250_Proof.H
      OMA.S_mo_180250_Proof.isClosed_H
      OMA.S_mo_180250_Proof.isConnected_H
      OMA.S_mo_180250_Proof.isInfiniteDimensional_G
      OMA.S_mo_180250_Proof.isInfiniteDimensional_quotient
  let g0 : OMA.S_mo_180250_Proof.G := s ⟨x0, hx0⟩
  have hg0 : (QuotientAddGroup.mk g0 : OMA.S_mo_180250_Proof.G ⧸ OMA.S_mo_180250_Proof.H) = x0 :=
    hs_sec ⟨x0, hx0⟩
  let U0 : Set (OMA.S_mo_180250_Proof.G ⧸ OMA.S_mo_180250_Proof.H) :=
    (fun y => x0 + y) ⁻¹' U
  have hU0_open : IsOpen U0 := hU_open.preimage (continuous_const.add continuous_id)
  have h0U0 : (0 : OMA.S_mo_180250_Proof.G ⧸ OMA.S_mo_180250_Proof.H) ∈ U0 := by
    simp [U0, hx0]
  let s0 : U0 → OMA.S_mo_180250_Proof.G := fun y => s ⟨x0 + y.1, y.2⟩ - g0
  have hs0_cont : Continuous s0 := by
    refine (hs_cont.comp ?_).sub continuous_const
    exact Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
  have hs0_sec : ∀ y : U0,
      (QuotientAddGroup.mk (s0 y) : OMA.S_mo_180250_Proof.G ⧸ OMA.S_mo_180250_Proof.H) = y.1 := by
    intro y
    change QuotientAddGroup.mk (s ⟨x0 + y.1, y.2⟩ - g0) = y.1
    rw [QuotientAddGroup.mk_sub, hs_sec ⟨x0 + y.1, y.2⟩, hg0]
    exact add_sub_cancel_left x0 y.1
  let e_add : (OMA.S_mo_180250_Proof.G ⧸ OMA.S_mo_180250_Proof.H) ≃+ (ℕ → OMA.S_mo_180250_Proof.T) :=
    QuotientAddGroup.quotientKerEquivOfSurjective OMA.S_mo_180250_Proof.piHom
      OMA.S_mo_180250_Proof.surjective_piHom
  have he_cont : Continuous e_add :=
    continuous_quot_lift _ OMA.S_mo_180250_Proof.continuous_piHom
  let e_homeo :
      (OMA.S_mo_180250_Proof.G ⧸ OMA.S_mo_180250_Proof.H) ≃ₜ (ℕ → OMA.S_mo_180250_Proof.T) :=
    he_cont.homeoOfEquivCompactToT2 (f := e_add.toEquiv)
  let V : Set (ℕ → OMA.S_mo_180250_Proof.T) := e_homeo.symm ⁻¹' U0
  have hV_open : IsOpen V := hU0_open.preimage e_homeo.symm.continuous
  have h0V : (0 : ℕ → OMA.S_mo_180250_Proof.T) ∈ V := by
    change e_homeo.symm 0 ∈ U0
    have h0 : e_homeo.symm 0 = 0 := by
      apply e_homeo.injective
      rw [e_homeo.apply_symm_apply]
      exact e_add.map_zero.symm
    rw [h0]
    exact h0U0
  rw [isOpen_pi_iff] at hV_open
  obtain ⟨I, W, hW, hWV⟩ := hV_open 0 h0V
  let N : ℕ := I.sup id + 1
  have hN_notMem : N ∉ I := by
    intro hmem
    have hle : N ≤ I.sup id := Finset.le_sup (f := id) hmem
    omega
  let γ : OMA.S_mo_180250_Proof.T → (ℕ → OMA.S_mo_180250_Proof.T) :=
    fun z n => if n = N then z else 0
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun n => ?_
    by_cases hn : n = N
    · simp only [γ, if_pos hn]; exact continuous_id
    · simp only [γ, if_neg hn]; exact continuous_const
  have hγ_mem : ∀ z : OMA.S_mo_180250_Proof.T, γ z ∈ V := by
    intro z
    refine hWV (fun n hn => ?_)
    have hne : n ≠ N := fun h => hN_notMem (h ▸ hn)
    simp only [γ, if_neg hne]
    exact (hW n hn).2
  let σ : OMA.S_mo_180250_Proof.T → OMA.S_mo_180250_Proof.G0 :=
    fun z => s0 ⟨e_homeo.symm (γ z), hγ_mem z⟩ N
  have hσ_cont : Continuous σ := by
    refine (continuous_apply N).comp (hs0_cont.comp ?_)
    exact Continuous.subtype_mk (e_homeo.symm.continuous.comp hγ_cont) _
  have hσ_e0 : ∀ z : OMA.S_mo_180250_Proof.T, (σ z).1 OMA.S_mo_180250_Proof.e0 = z := by
    intro z
    let g := s0 ⟨e_homeo.symm (γ z), hγ_mem z⟩
    have h1 : OMA.S_mo_180250_Proof.piHom g = γ z := by
      have h2 : e_add (QuotientAddGroup.mk g) = OMA.S_mo_180250_Proof.piHom g := rfl
      rw [← h2, hs0_sec ⟨e_homeo.symm (γ z), hγ_mem z⟩]
      exact e_homeo.apply_symm_apply (γ z)
    have h3 := congr_fun h1 N
    simpa [σ, g, γ, OMA.S_mo_180250_Proof.piHom] using h3
  have hlift_all : ∀ k : ℕ, ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((F t : ℝ) : OMA.S_mo_180250_Proof.T) = (σ (t : OMA.S_mo_180250_Proof.T)).1 (OMA.S_mo_180250_Proof.y0 k) := by
    intro k
    refine OMA.S_mo_180250_Proof.path_lift_addCircle
      (fun t : ℝ => (σ (t : OMA.S_mo_180250_Proof.T)).1 (OMA.S_mo_180250_Proof.y0 k)) ?_
    exact (continuous_apply (OMA.S_mo_180250_Proof.y0 k)).comp
      (continuous_subtype_val.comp (hσ_cont.comp QuotientAddGroup.continuous_mk))
  choose F hF_cont hF_lift using hlift_all
  have hdiff_int : ∀ k : ℕ, ∃ d : ℤ, F k 1 - F k 0 = (d : ℝ) := by
    intro k
    rw [← OMA.S_mo_180250_Proof.coe_addCircle_eq_zero_iff]
    rw [QuotientAddGroup.mk_sub,
      hF_lift k 1 ⟨zero_le_one, le_rfl⟩,
      hF_lift k 0 ⟨le_rfl, zero_le_one⟩]
    have h10 : ((1 : ℝ) : OMA.S_mo_180250_Proof.T) = ((0 : ℝ) : OMA.S_mo_180250_Proof.T) := by
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, sub_zero,
        OMA.S_mo_180250_Proof.coe_addCircle_eq_zero_iff]
      exact ⟨1, by norm_num⟩
    rw [h10, sub_self]
  choose d hd using hdiff_int
  have hdiv : ∀ k : ℕ, (4 : ℤ) ^ k ∣ (3 * d 0 + 1) := by
    intro k
    let hfun : ℝ → ℝ := fun t =>
      ((4 ^ k : ℕ) : ℝ) * F k t - F 0 t - (OMA.S_mo_180250_Proof.aCoeff k : ℝ) * t
    have hh_cont : ContinuousOn hfun (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.mul (hF_cont k)).sub (hF_cont 0)).sub
        (continuousOn_const.mul continuousOn_id)
    have hh_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ z : ℤ, hfun t = z := by
      intro t ht
      rw [← OMA.S_mo_180250_Proof.coe_addCircle_eq_zero_iff]
      have hq : ((hfun t : ℝ) : OMA.S_mo_180250_Proof.T) =
          (4 ^ k : ℕ) • ((F k t : ℝ) : OMA.S_mo_180250_Proof.T) -
          ((F 0 t : ℝ) : OMA.S_mo_180250_Proof.T) -
          (OMA.S_mo_180250_Proof.aCoeff k) • ((t : ℝ) : OMA.S_mo_180250_Proof.T) := by
        simp only [hfun, QuotientAddGroup.mk_sub]
        have h1 : (((4 ^ k : ℕ) : ℝ) * F k t : OMA.S_mo_180250_Proof.T) =
            (4 ^ k : ℕ) • ((F k t : ℝ) : OMA.S_mo_180250_Proof.T) := by
          rw [← nsmul_eq_mul]
          exact OMA.S_mo_180250_Proof.mkT.map_nsmul _ _
        have h2 : (((OMA.S_mo_180250_Proof.aCoeff k : ℝ) * t : ℝ) : OMA.S_mo_180250_Proof.T) =
            (OMA.S_mo_180250_Proof.aCoeff k) • ((t : ℝ) : OMA.S_mo_180250_Proof.T) := by
          rw [← zsmul_eq_mul]
          exact OMA.S_mo_180250_Proof.mkT.map_zsmul _ _
        rw [h1, h2]
      rw [hq, hF_lift k t ht, hF_lift 0 t ht]
      let hom := (σ (t : OMA.S_mo_180250_Proof.T)).toAddMonoidHom
      have hrel := congr_arg hom (OMA.S_mo_180250_Proof.four_pow_nsmul_y0 k)
      simp only [map_nsmul, map_add, map_zsmul] at hrel
      change (4 ^ k : ℕ) • (σ (t : OMA.S_mo_180250_Proof.T)).1 (OMA.S_mo_180250_Proof.y0 k) =
        (σ (t : OMA.S_mo_180250_Proof.T)).1 (OMA.S_mo_180250_Proof.y0 0) +
        (OMA.S_mo_180250_Proof.aCoeff k) • (σ (t : OMA.S_mo_180250_Proof.T)).1 OMA.S_mo_180250_Proof.e0 at hrel
      rw [hσ_e0] at hrel
      rw [hrel]
      abel
    have hconst := OMA.S_mo_180250_Proof.int_valued_continuousOn_Icc_const hfun hh_cont hh_int
    have hreal : ((4 ^ k : ℕ) : ℝ) * (F k 1 - F k 0) =
        (F 0 1 - F 0 0) + (OMA.S_mo_180250_Proof.aCoeff k : ℝ) := by
      simp only [hfun, mul_one, mul_zero, sub_zero] at hconst
      linarith
    rw [hd k, hd 0] at hreal
    have hint : (4 : ℤ) ^ k * d k = d 0 + OMA.S_mo_180250_Proof.aCoeff k := by
      exact_mod_cast hreal
    have h3 := OMA.S_mo_180250_Proof.three_mul_aCoeff k
    refine ⟨3 * d k + 1, ?_⟩
    linarith
  have hne : (3 * d 0 + 1 : ℤ) ≠ 0 := by omega
  let K := (3 * d 0 + 1).natAbs + 1
  have hdvdK : (4 : ℤ) ^ K ∣ (3 * d 0 + 1) := hdiv K
  have hle : ((4 : ℤ) ^ K).natAbs ≤ (3 * d 0 + 1).natAbs :=
    Int.natAbs_le_of_dvd_ne_zero hdvdK hne
  have h4K : ((4 : ℤ) ^ K).natAbs = 4 ^ K := by norm_cast
  rw [h4K] at hle
  have hlt : K < 4 ^ K := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    have h24 : 2 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by norm_num) K
    omega
  omega
