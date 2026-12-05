import OMAStatements.S_mo_162667
import Mathlib

namespace OMA.MO162667

section GLCard

variable (p : ℕ) [Fact p.Prime]

private lemma card_span_linearIndependent {m k : ℕ}
    (u : Fin k → (Fin m → ZMod p)) (hu : LinearIndependent (ZMod p) u) :
    Nat.card (Submodule.span (ZMod p) (Set.range u)) = p ^ k := by
  let f : (Fin k → ZMod p) → Submodule.span (ZMod p) (Set.range u) :=
    fun c => ⟨∑ i, c i • u i,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ h
      have hval : ∑ i, c₁ i • u i = ∑ i, c₂ i • u i := congrArg Subtype.val h
      have hsub : ∑ i, (c₁ i - c₂ i) • u i = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hval, sub_self]
      have h0 := Fintype.linearIndependent_iff.mp hu (fun i => c₁ i - c₂ i) hsub
      ext i
      exact sub_eq_zero.mp (h0 i)
    · rintro ⟨x, hx⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma linearIndependent_snoc_iff {m k : ℕ}
    (u : Fin k → (Fin m → ZMod p)) (w : Fin m → ZMod p) :
    LinearIndependent (ZMod p) (Fin.snoc (α := fun _ => Fin m → ZMod p) u w) ↔
      LinearIndependent (ZMod p) u ∧ w ∉ Submodule.span (ZMod p) (Set.range u) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hcomp := h.comp Fin.castSucc (Fin.castSucc_injective k)
      convert hcomp using 1
      ext i
      simp [Fin.snoc_castSucc]
    · intro hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, hc⟩ := hw
      let g : Fin (k + 1) → ZMod p := Fin.snoc (α := fun _ => ZMod p) c (-1)
      have hsum : ∑ i : Fin (k + 1),
          g i • Fin.snoc (α := fun _ => Fin m → ZMod p) u w i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp [g, Fin.snoc_castSucc, Fin.snoc_last, hc]
      have hlast := Fintype.linearIndependent_iff.mp h g hsum (Fin.last k)
      simp [g, Fin.snoc_last] at hlast
  · rintro ⟨hu, hw⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
    have hlast : g (Fin.last k) = 0 := by
      by_contra hne
      have hw_eq : w = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • u i := by
        have h1 : g (Fin.last k) • w = -(∑ i : Fin k, g i.castSucc • u i) :=
          eq_neg_of_add_eq_zero_right hg
        calc
          w = (g (Fin.last k))⁻¹ • (g (Fin.last k) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (g (Fin.last k))⁻¹ • (-(∑ i : Fin k, g i.castSucc • u i)) := by rw [h1]
          _ = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • u i := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            congr 1; ext i; rw [← neg_smul, smul_smul, neg_mul]
      apply hw
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun i => -(g (Fin.last k))⁻¹ * g i.castSucc, hw_eq.symm⟩
    rw [hlast, zero_smul, add_zero] at hg
    have hinit := Fintype.linearIndependent_iff.mp hu (fun i => g i.castSucc) hg
    intro i
    refine Fin.lastCases hlast (fun j => hinit j) i

private lemma card_linearIndependent_fin (m k : ℕ) :
    Nat.card { v : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) v } =
      ∏ i : Fin k, (p ^ m - p ^ i.val) := by
  classical
  rw [Nat.card_eq_fintype_card]
  induction k with
  | zero =>
    have h1 : Unique { v : Fin 0 → (Fin m → ZMod p) // LinearIndependent (ZMod p) v } :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨v, _⟩ => by ext i; exact Fin.elim0 i }
    simp [Fintype.card_unique]
  | succ k ih =>
    let e : { v : Fin (k + 1) → (Fin m → ZMod p) // LinearIndependent (ZMod p) v } ≃
        Σ u : { u : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) u },
          { w : Fin m → ZMod p // w ∉ Submodule.span (ZMod p) (Set.range u.val) } :=
      { toFun := fun ⟨v, hv⟩ =>
          have hsnoc : Fin.snoc (α := fun _ => Fin m → ZMod p) (Fin.init v) (v (Fin.last k)) = v :=
            Fin.snoc_init_self v
          have hpair := (linearIndependent_snoc_iff p (Fin.init v) (v (Fin.last k))).mp
            (hsnoc.symm ▸ hv)
          ⟨⟨Fin.init v, hpair.1⟩, ⟨v (Fin.last k), hpair.2⟩⟩
        invFun := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ =>
          ⟨Fin.snoc (α := fun _ => Fin m → ZMod p) u w,
            (linearIndependent_snoc_iff p u w).mpr ⟨hu, hw⟩⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨⟨u, _⟩, ⟨w, _⟩⟩ => by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last] }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfiber : ∀ u : { u : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) u },
        Fintype.card { w : Fin m → ZMod p // w ∉ Submodule.span (ZMod p) (Set.range u.val) } =
          p ^ m - p ^ k := by
      intro ⟨u, hu⟩
      have hcompl := Fintype.card_subtype_compl
        (p := fun w : Fin m → ZMod p => w ∈ Submodule.span (ZMod p) (Set.range u))
      rw [hcompl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      congr 1
      rw [← Nat.card_eq_fintype_card]
      exact card_span_linearIndependent p u hu
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih,
      Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private lemma card_GL (m : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) =
      ∏ i : Fin m, (p ^ m - p ^ i.val) := by
  classical
  rw [← card_linearIndependent_fin p m m, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hdet_iff : ∀ A : Matrix (Fin m) (Fin m) (ZMod p),
      IsUnit A.det ↔ LinearIndependent (ZMod p) A := by
    intro A
    rw [isUnit_iff_ne_zero]
    constructor
    · exact Matrix.linearIndependent_rows_of_det_ne_zero
    · intro hli hdet
      have htr : A.transpose.det = 0 := by rw [Matrix.det_transpose, hdet]
      obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr
      have hlin : ∑ i : Fin m, v i • A i = 0 := by
        ext j
        have hj := congrFun hmul j
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      have hv_zero := Fintype.linearIndependent_iff.mp hli v hlin
      exact hv0 (funext hv_zero)
  let e : Matrix.GeneralLinearGroup (Fin m) (ZMod p) ≃
      { A : Fin m → (Fin m → ZMod p) // LinearIndependent (ZMod p) A } :=
    { toFun := fun A => ⟨A.val, (hdet_iff A.val).mp ((Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit)⟩
      invFun := fun ⟨A, hA⟩ => Matrix.nonsingInvUnit A ((hdet_iff A).mpr hA)
      left_inv := fun A => Units.ext rfl
      right_inv := fun ⟨A, _⟩ => Subtype.ext rfl }
  exact Fintype.card_congr e

private lemma sum_fin_val (m : ℕ) : ∑ i : Fin m, i.val = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma factorization_card_GL (m : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p))).factorization p = m.choose 2 := by
  have hp : p.Prime := Fact.out
  rw [card_GL]
  have hfac : ∀ i : Fin m, p ^ m - p ^ i.val = p ^ i.val * (p ^ (m - i.val) - 1) := by
    intro i
    have hi : i.val ≤ m := le_of_lt i.isLt
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hi]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_val]
  set N := ∏ i : Fin m, (p ^ (m - i.val) - 1)
  have hN_pos : 0 < N := by
    apply Finset.prod_pos
    intro i _
    have h1 : 1 < p ^ (m - i.val) := one_lt_pow₀ hp.one_lt (by omega)
    omega
  have hnotdvd : ¬ p ∣ N := by
    rw [hp.prime.dvd_finsetProd_iff]
    rintro ⟨i, _, hdvd⟩
    have h1 : p ∣ p ^ (m - i.val) := dvd_pow_self p (by omega)
    have hpos : 1 ≤ p ^ (m - i.val) := Nat.one_le_pow _ _ hp.pos
    have hsub : p ^ (m - i.val) - (p ^ (m - i.val) - 1) = 1 := by omega
    have hdvd1 : p ∣ 1 := by
      rw [← hsub]
      exact Nat.dvd_sub h1 hdvd
    exact hp.not_dvd_one hdvd1
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hN_pos.ne', Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]

end GLCard

section Unitriangular

variable (p : ℕ) [Fact p.Prime]

private def IsUnitri {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod p)) : Prop :=
  (∀ i, A i i = 1) ∧ (∀ i j, i < j → A i j = 0)

private lemma isUnitri_one (m : ℕ) : IsUnitri p (1 : Matrix (Fin m) (Fin m) (ZMod p)) := by
  refine ⟨fun i => by simp, fun i j hij => by simp [ne_of_lt hij]⟩

private lemma isUnitri_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) (ZMod p)}
    (hA : IsUnitri p A) (hB : IsUnitri p B) : IsUnitri p (A * B) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1 i, hB.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hB.2 k i hlt, mul_zero]
      · rw [hA.2 i k hgt, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge i k with hik | hki
    · rw [hA.2 i k hik, zero_mul]
    · rw [hB.2 k j (lt_of_le_of_lt hki hij), mul_zero]

private lemma isUnitri_det {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod p)}
    (hA : IsUnitri p A) : A.det = 1 := by
  have hlt : A.BlockTriangular OrderDual.toDual := fun i j hij => hA.2 i j hij
  rw [Matrix.det_of_isLowerTriangular A hlt]
  simp [hA.1]

private def unitriSubmonoid (m : ℕ) : Submonoid (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) where
  carrier := { A | IsUnitri p A.val }
  one_mem' := isUnitri_one p m
  mul_mem' := fun hA hB => isUnitri_mul p hA hB

private def Unitri (m : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) :=
  { toSubmonoid := unitriSubmonoid p m
    inv_mem' := fun {A} hA => by
      have hfin : IsOfFinOrder A := isOfFinOrder_of_finite A
      have hpos : 0 < orderOf A := hfin.orderOf_pos
      have hinv : A⁻¹ = A ^ (orderOf A - 1) := by
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
      rw [hinv]
      exact (unitriSubmonoid p m).pow_mem hA _ }

private lemma card_strictLT_pairs (m : ℕ) :
    Fintype.card { ij : Fin m × Fin m // ij.2 < ij.1 } = m.choose 2 := by
  classical
  have h1 : Fintype.card { ij : Fin m × Fin m // ij.2 < ij.1 } =
      ∑ i : Fin m, Fintype.card { j : Fin m // j < i } := by
    let e : { ij : Fin m × Fin m // ij.2 < ij.1 } ≃ Σ i : Fin m, { j : Fin m // j < i } :=
      { toFun := fun ⟨⟨i, j⟩, h⟩ => ⟨i, ⟨j, h⟩⟩
        invFun := fun ⟨i, ⟨j, h⟩⟩ => ⟨⟨i, j⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [h1, ← sum_fin_val]
  congr 1
  ext i
  let e' : { j : Fin m // j < i } ≃ Fin i.val :=
    { toFun := fun ⟨j, hj⟩ => ⟨j.val, hj⟩
      invFun := fun k => ⟨⟨k.val, lt_trans k.isLt i.isLt⟩, k.isLt⟩
      left_inv := fun ⟨j, _⟩ => by ext; rfl
      right_inv := fun k => by ext; rfl }
  rw [Fintype.card_congr e', Fintype.card_fin]

private lemma card_Unitri (m : ℕ) : Nat.card (Unitri p m) = p ^ (m.choose 2) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let e : Unitri p m ≃ ({ ij : Fin m × Fin m // ij.2 < ij.1 } → ZMod p) :=
    { toFun := fun A ij => A.val.val ij.val.1 ij.val.2
      invFun := fun f =>
        let M : Matrix (Fin m) (Fin m) (ZMod p) := fun i j =>
          if h : j < i then f ⟨(i, j), h⟩ else if i = j then 1 else 0
        have hM : IsUnitri p M := by
          refine ⟨fun i => by simp [M], fun i j hij => ?_⟩
          have h1 : ¬ j < i := not_lt.mpr (le_of_lt hij)
          have h2 : i ≠ j := ne_of_lt hij
          simp [M, h1, h2]
        have hdet : IsUnit M.det := by rw [isUnitri_det p hM]; exact isUnit_one
        ⟨Matrix.nonsingInvUnit M hdet, hM⟩
      left_inv := fun ⟨A, hA⟩ => by
        ext i j
        change (if h : j < i then A.val i j else if i = j then 1 else 0) = A.val i j
        rcases lt_trichotomy j i with hlt | heq | hgt
        · simp [hlt]
        · subst heq; simp [hA.1]
        · have h1 : ¬ j < i := not_lt.mpr (le_of_lt hgt)
          have h2 : i ≠ j := ne_of_lt hgt
          simp [h1, h2, hA.2 i j hgt]
      right_inv := fun f => by
        ext ⟨⟨i, j⟩, hij⟩
        change (if h : j < i then f ⟨(i, j), h⟩ else if i = j then 1 else 0) = f ⟨(i, j), hij⟩
        simp [hij] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, card_strictLT_pairs]

private noncomputable def unitriSylow (m : ℕ) :
    Sylow p (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) :=
  Sylow.ofCard (Unitri p m) (by rw [card_Unitri, factorization_card_GL])

end Unitriangular

section Heisenberg

private structure Heis (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
deriving DecidableEq

private lemma Heis.ext {p : ℕ} {u v : Heis p} (ha : u.a = v.a) (hb : u.b = v.b)
    (hc : u.c = v.c) : u = v := by
  cases u; cases v; congr

private instance (p : ℕ) : Group (Heis p) where
  mul u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩
  one := ⟨0, 0, 0⟩
  inv u := ⟨-u.a, -u.b, -u.c + u.a * u.b⟩
  mul_assoc u v w := by
    apply Heis.ext
    · exact add_assoc u.a v.a w.a
    · exact add_assoc u.b v.b w.b
    · change (u.c + v.c + u.a * v.b) + w.c + (u.a + v.a) * w.b =
        u.c + (v.c + w.c + v.a * w.b) + u.a * (v.b + w.b)
      ring
  one_mul u := by
    apply Heis.ext
    · exact zero_add u.a
    · exact zero_add u.b
    · change 0 + u.c + 0 * u.b = u.c
      ring
  mul_one u := by
    apply Heis.ext
    · exact add_zero u.a
    · exact add_zero u.b
    · change u.c + 0 + u.a * 0 = u.c
      ring
  inv_mul_cancel u := by
    apply Heis.ext
    · exact neg_add_cancel u.a
    · exact neg_add_cancel u.b
    · change (-u.c + u.a * u.b) + u.c + (-u.a) * u.b = 0
      ring

private def heisEquivProd (p : ℕ) : Heis p ≃ ZMod p × ZMod p × ZMod p where
  toFun u := (u.a, u.b, u.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

private instance (p : ℕ) [NeZero p] : Fintype (Heis p) :=
  Fintype.ofEquiv _ (heisEquivProd p).symm

private lemma card_Heis (p : ℕ) [NeZero p] : Fintype.card (Heis p) = p ^ 3 := by
  rw [Fintype.card_congr (heisEquivProd p), Fintype.card_prod, Fintype.card_prod, ZMod.card]
  ring

private lemma prime_ne_two_of_nonabelian_exp {p : ℕ} [Fact p.Prime] {M : Type*} [Group M]
    (hexp : Monoid.exponent M = p) (hnonab : ∃ x y : M, x * y ≠ y * x) : p ≠ 2 := by
  intro hp2
  have hsq : ∀ g : M, g ^ 2 = 1 := fun g => by
    have h := Monoid.pow_exponent_eq_one g
    rwa [hexp, hp2] at h
  have hinv : ∀ g : M, g⁻¹ = g := fun g => by
    have h := hsq g
    rw [sq] at h
    exact inv_eq_of_mul_eq_one_right h
  obtain ⟨x, y, hxy⟩ := hnonab
  apply hxy
  calc
    x * y = (x * y)⁻¹ := (hinv (x * y)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv y, hinv x]

private lemma comm_of_cyclic_quot_center {G : Type*} [Group G]
    (hcyc : IsCyclic (G ⧸ Subgroup.center G)) : ∀ x y : G, x * y = y * x := by
  obtain ⟨q, hq⟩ := hcyc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hrep : ∀ x : G, ∃ k : ℤ, ∃ z ∈ Subgroup.center G, x = g ^ k * z := by
    intro x
    obtain ⟨k, hk⟩ := hq (QuotientGroup.mk (s := Subgroup.center G) x)
    have hmk : QuotientGroup.mk (s := Subgroup.center G) (g ^ k) =
        QuotientGroup.mk (s := Subgroup.center G) x := by
      simpa using hk
    have hmem : (g ^ k)⁻¹ * x ∈ Subgroup.center G := (QuotientGroup.eq).mp hmk
    exact ⟨k, (g ^ k)⁻¹ * x, hmem, by group⟩
  intro x y
  obtain ⟨k, zx, hzx, rfl⟩ := hrep x
  obtain ⟨l, zy, hzy, rfl⟩ := hrep y
  have hzx' := Subgroup.mem_center_iff.mp hzx
  have hzy' := Subgroup.mem_center_iff.mp hzy
  calc
    g ^ k * zx * (g ^ l * zy) = g ^ k * (zx * g ^ l) * zy := by group
    _ = g ^ k * (g ^ l * zx) * zy := by rw [hzx' (g ^ l)]
    _ = (g ^ k * g ^ l) * (zx * zy) := by group
    _ = (g ^ l * g ^ k) * (zy * zx) := by
      rw [← zpow_add, add_comm, zpow_add, hzx' zy]
    _ = g ^ l * (g ^ k * zy) * zx := by group
    _ = g ^ l * (zy * g ^ k) * zx := by rw [hzy' (g ^ k)]
    _ = g ^ l * zy * (g ^ k * zx) := by group

private lemma comm_of_card_sq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = p ^ 2) : ∀ x y : G, x * y = y * x := by
  have hp : p.Prime := Fact.out
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  have hnt : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact one_lt_pow₀ hp.one_lt (by omega)
  have hZnt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hZdvd : Nat.card (Subgroup.center G) ∣ p ^ 2 := by
    rw [← hcard]
    exact Subgroup.card_subgroup_dvd_card (Subgroup.center G)
  have hZgt1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hZnt
  obtain ⟨k, hk2, hZeq⟩ := (Nat.dvd_prime_pow hp).mp hZdvd
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero] at hZeq
    omega
  have hqcard : Nat.card (G ⧸ Subgroup.center G) = p ^ (2 - k) := by
    have hmul := Subgroup.card_mul_index (Subgroup.center G)
    rw [Subgroup.index_eq_card, hZeq, hcard] at hmul
    have hpow : p ^ k * p ^ (2 - k) = p ^ 2 := by rw [← pow_add, Nat.add_sub_of_le hk2]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) (hmul.trans hpow.symm)
  have hcyc : IsCyclic (G ⧸ Subgroup.center G) := by
    have hle1 : 2 - k ≤ 1 := by omega
    interval_cases (2 - k)
    · have h1 : Nat.card (G ⧸ Subgroup.center G) = 1 := by simpa using hqcard
      have : Subsingleton (G ⧸ Subgroup.center G) :=
        Finite.card_le_one_iff_subsingleton.mp h1.le
      exact isCyclic_of_subsingleton
    · have hp1 : Nat.card (G ⧸ Subgroup.center G) = p := by simpa using hqcard
      exact isCyclic_of_prime_card hp1
  exact comm_of_cyclic_quot_center hcyc

private lemma heis_iso_of_nonabelian {p : ℕ} [Fact p.Prime] {M : Type*} [Group M] [Fintype M]
    (hcard : Fintype.card M = p ^ 3) (hexp : Monoid.exponent M = p)
    (hnonab : ∃ x y : M, x * y ≠ y * x) : Nonempty (M ≃* Heis p) := by
  have hp : p.Prime := Fact.out
  have hcard' : Nat.card M = p ^ 3 := by rw [Nat.card_eq_fintype_card, hcard]
  have hpg : IsPGroup p M := IsPGroup.of_card hcard'
  have hnt : Nontrivial M := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard']
    exact one_lt_pow₀ hp.one_lt (by omega)
  have hZnt : Nontrivial (Subgroup.center M) := hpg.center_nontrivial
  have hZgt1 : 1 < Nat.card (Subgroup.center M) := Finite.one_lt_card_iff_nontrivial.mpr hZnt
  have hZdvd : Nat.card (Subgroup.center M) ∣ p ^ 3 := by
    rw [← hcard']
    exact Subgroup.card_subgroup_dvd_card (Subgroup.center M)
  obtain ⟨k, hk3, hZeq⟩ := (Nat.dvd_prime_pow hp).mp hZdvd
  have hk1 : k = 1 := by
    have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hZeq; omega
    have hk_ne3 : k ≠ 3 := by
      intro h3
      rw [h3] at hZeq
      have htop : Subgroup.center M = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (hZeq.trans hcard'.symm)
      obtain ⟨x, y, hxy⟩ := hnonab
      have hx : x ∈ Subgroup.center M := by rw [htop]; trivial
      exact hxy (Subgroup.mem_center_iff.mp hx y).symm
    have hk_ne2 : k ≠ 2 := by
      intro h2
      have hqcard : Nat.card (M ⧸ Subgroup.center M) = p := by
        have hmul := Subgroup.card_mul_index (Subgroup.center M)
        rw [Subgroup.index_eq_card, hZeq, h2, hcard'] at hmul
        have hpow : p ^ 2 * p = p ^ 3 := by ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (hmul.trans hpow.symm)
      have hcyc : IsCyclic (M ⧸ Subgroup.center M) := isCyclic_of_prime_card hqcard
      obtain ⟨x, y, hxy⟩ := hnonab
      exact hxy (comm_of_cyclic_quot_center hcyc x y)
    omega
  have hZcard : Nat.card (Subgroup.center M) = p := by simpa [hk1] using hZeq
  have hqcard : Nat.card (M ⧸ Subgroup.center M) = p ^ 2 := by
    have hmul := Subgroup.card_mul_index (Subgroup.center M)
    rw [Subgroup.index_eq_card, hZcard, hcard'] at hmul
    have hpow : p * p ^ 2 = p ^ 3 := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans hpow.symm)
  have hqcomm : ∀ a b : M ⧸ Subgroup.center M, a * b = b * a := comm_of_card_sq hqcard
  obtain ⟨x, y, hxy⟩ := hnonab
  set z : M := x⁻¹ * y⁻¹ * x * y
  have hz_center : z ∈ Subgroup.center M := by
    have hmk : QuotientGroup.mk (s := Subgroup.center M) z = 1 := by
      simp only [z, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hqcomm (QuotientGroup.mk (s := Subgroup.center M) x)⁻¹
        (QuotientGroup.mk (s := Subgroup.center M) y)⁻¹]
      group
    exact (QuotientGroup.eq_one_iff z).mp hmk
  have hz_ne1 : z ≠ 1 := by
    intro h1
    apply hxy
    calc
      x * y = y * x * (x⁻¹ * y⁻¹ * x * y) := by group
      _ = y * x * z := rfl
      _ = y * x := by rw [h1, mul_one]
  have hpow_p : ∀ g : M, g ^ p = 1 := fun g => by
    have h := Monoid.pow_exponent_eq_one g
    rwa [hexp] at h
  have hord_z : orderOf z = p := by
    have hdvd : orderOf z ∣ p := orderOf_dvd_of_pow_eq_one (hpow_p z)
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hz_ne1
    · exact hp'
  have hpow_mod : ∀ (g : M) (k : ℕ), g ^ (k % p) = g ^ k := by
    intro g k
    conv_rhs => rw [← Nat.div_add_mod k p]
    rw [pow_add, pow_mul, hpow_p g, one_pow, one_mul]
  have hz_comm : ∀ g : M, z * g = g * z := fun g => (Subgroup.mem_center_iff.mp hz_center g).symm
  have hzc : ∀ (k : ℕ) (w : M), z ^ k * w = w * z ^ k := by
    intro k w
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ, mul_assoc, hz_comm w, ← mul_assoc, ihk, mul_assoc]
  have hxy_rel : x * y = y * x * z := by
    dsimp [z]; group
  have hxy_pow_r : ∀ b : ℕ, x * y ^ b = y ^ b * x * z ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      calc
        x * y ^ (b + 1) = (x * y ^ b) * y := by rw [pow_succ, mul_assoc]
        _ = (y ^ b * x * z ^ b) * y := by rw [ih]
        _ = y ^ b * (x * y) * z ^ b := by
          rw [mul_assoc (y ^ b * x), hzc b y, ← mul_assoc, mul_assoc (y ^ b)]
        _ = y ^ b * (y * x * z) * z ^ b := by rw [hxy_rel]
        _ = y ^ (b + 1) * x * z ^ (b + 1) := by
          rw [pow_succ, pow_succ]; group
  have hxy_pow : ∀ a b : ℕ, x ^ a * y ^ b = y ^ b * x ^ a * z ^ (a * b) := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih =>
      calc
        x ^ (a + 1) * y ^ b = x ^ a * (x * y ^ b) := by rw [pow_succ, mul_assoc]
        _ = x ^ a * (y ^ b * x * z ^ b) := by rw [hxy_pow_r b]
        _ = (x ^ a * y ^ b) * x * z ^ b := by group
        _ = (y ^ b * x ^ a * z ^ (a * b)) * x * z ^ b := by rw [ih]
        _ = y ^ b * x ^ a * (z ^ (a * b) * x) * z ^ b := by group
        _ = y ^ b * x ^ a * (x * z ^ (a * b)) * z ^ b := by rw [hzc (a * b) x]
        _ = y ^ b * x ^ (a + 1) * z ^ ((a + 1) * b) := by
          rw [pow_succ, add_mul, one_mul, pow_add]; group
  have hpow_zmod_add : ∀ (g : M) (u v : ZMod p), g ^ (u + v).val = g ^ u.val * g ^ v.val := by
    intro g u v
    rw [ZMod.val_add, hpow_mod, pow_add]
  have hpow_zmod_mul : ∀ (g : M) (u v : ZMod p), g ^ (u * v).val = g ^ (u.val * v.val) := by
    intro g u v
    rw [ZMod.val_mul, hpow_mod]
  let ψ : Heis p →* M :=
    { toFun := fun u => y ^ u.b.val * x ^ u.a.val * z ^ u.c.val
      map_one' := by
        change y ^ (0 : ZMod p).val * x ^ (0 : ZMod p).val * z ^ (0 : ZMod p).val = 1
        simp
      map_mul' := fun u v => by
        change y ^ (u.b + v.b).val * x ^ (u.a + v.a).val * z ^ (u.c + v.c + u.a * v.b).val =
          (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) * (y ^ v.b.val * x ^ v.a.val * z ^ v.c.val)
        rw [hpow_zmod_add y, hpow_zmod_add x, hpow_zmod_add z, hpow_zmod_add z, hpow_zmod_mul z]
        calc
          y ^ u.b.val * y ^ v.b.val * (x ^ u.a.val * x ^ v.a.val) *
              (z ^ u.c.val * z ^ v.c.val * z ^ (u.a.val * v.b.val))
            = y ^ u.b.val * y ^ v.b.val * x ^ u.a.val *
                (x ^ v.a.val * z ^ (u.a.val * v.b.val)) * (z ^ u.c.val * z ^ v.c.val) := by
              have hzc_ord : z ^ u.c.val * z ^ v.c.val * z ^ (u.a.val * v.b.val) =
                  z ^ (u.a.val * v.b.val) * (z ^ u.c.val * z ^ v.c.val) :=
                (hzc (u.a.val * v.b.val) (z ^ u.c.val * z ^ v.c.val)).symm
              rw [hzc_ord]
              simp only [mul_assoc]
          _ = y ^ u.b.val * (y ^ v.b.val * x ^ u.a.val * z ^ (u.a.val * v.b.val)) *
                x ^ v.a.val * (z ^ u.c.val * z ^ v.c.val) := by
              rw [← hzc (u.a.val * v.b.val) (x ^ v.a.val)]
              simp only [mul_assoc]
          _ = y ^ u.b.val * (x ^ u.a.val * y ^ v.b.val) * x ^ v.a.val *
                (z ^ u.c.val * z ^ v.c.val) := by rw [← hxy_pow]
          _ = (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) *
                (y ^ v.b.val * x ^ v.a.val * z ^ v.c.val) := by
              have h1 := hzc u.c.val (y ^ v.b.val * x ^ v.a.val)
              calc
                y ^ u.b.val * (x ^ u.a.val * y ^ v.b.val) * x ^ v.a.val *
                    (z ^ u.c.val * z ^ v.c.val)
                  = y ^ u.b.val * x ^ u.a.val * ((y ^ v.b.val * x ^ v.a.val) * z ^ u.c.val) *
                      z ^ v.c.val := by simp only [mul_assoc]
                _ = y ^ u.b.val * x ^ u.a.val * (z ^ u.c.val * (y ^ v.b.val * x ^ v.a.val)) *
                      z ^ v.c.val := by rw [← h1]
                _ = _ := by simp only [mul_assoc] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro u hu
    change y ^ u.b.val * x ^ u.a.val * z ^ u.c.val = 1 at hu
    have hb0 : u.b = 0 := by
      have hcomm_x : x * (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) =
          (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) * x := by rw [hu, mul_one, one_mul]
      have hlhs : x * (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) =
          (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) * x * z ^ u.b.val := by
        calc
          x * (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val)
            = (x * y ^ u.b.val) * x ^ u.a.val * z ^ u.c.val := by simp only [mul_assoc]
          _ = (y ^ u.b.val * x * z ^ u.b.val) * x ^ u.a.val * z ^ u.c.val := by
              rw [hxy_pow_r u.b.val]
          _ = y ^ u.b.val * x * (x ^ u.a.val * z ^ u.b.val) * z ^ u.c.val := by
              rw [mul_assoc (y ^ u.b.val * x), hzc u.b.val (x ^ u.a.val)]
          _ = y ^ u.b.val * (x * x ^ u.a.val) * (z ^ u.c.val * z ^ u.b.val) := by
              have hzc2 : z ^ u.b.val * z ^ u.c.val = z ^ u.c.val * z ^ u.b.val :=
                hzc u.b.val (z ^ u.c.val)
              simp only [mul_assoc, hzc2]
          _ = y ^ u.b.val * (x ^ u.a.val * x) * (z ^ u.c.val * z ^ u.b.val) := by
              rw [← pow_succ', ← pow_succ]
          _ = (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) * x * z ^ u.b.val := by
              have h1 := hzc u.c.val x
              calc
                y ^ u.b.val * (x ^ u.a.val * x) * (z ^ u.c.val * z ^ u.b.val)
                  = y ^ u.b.val * x ^ u.a.val * (x * z ^ u.c.val) * z ^ u.b.val := by
                    simp only [mul_assoc]
                _ = y ^ u.b.val * x ^ u.a.val * (z ^ u.c.val * x) * z ^ u.b.val := by rw [← h1]
                _ = _ := by simp only [mul_assoc]
      rw [hlhs, hu, one_mul] at hcomm_x
      have hzb1 : z ^ u.b.val = 1 := mul_left_cancel (a := x) (by simpa [mul_one] using hcomm_x)
      have hdvd : p ∣ u.b.val := by
        have h := orderOf_dvd_of_pow_eq_one hzb1
        rwa [hord_z] at h
      have hv0 : u.b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd u.b.val_lt
      exact (ZMod.val_eq_zero u.b).mp hv0
    have ha0 : u.a = 0 := by
      rw [hb0, ZMod.val_zero, pow_zero, one_mul] at hu
      have hcomm_y : (x ^ u.a.val * z ^ u.c.val) * y = y * (x ^ u.a.val * z ^ u.c.val) := by
        rw [hu, mul_one, one_mul]
      have hlhs : (x ^ u.a.val * z ^ u.c.val) * y =
          y * (x ^ u.a.val * z ^ u.c.val) * z ^ u.a.val := by
        calc
          (x ^ u.a.val * z ^ u.c.val) * y = x ^ u.a.val * (z ^ u.c.val * y) := by
            simp only [mul_assoc]
          _ = x ^ u.a.val * (y * z ^ u.c.val) := by rw [hzc u.c.val y]
          _ = (x ^ u.a.val * y ^ 1) * z ^ u.c.val := by simp [mul_assoc]
          _ = (y ^ 1 * x ^ u.a.val * z ^ (u.a.val * 1)) * z ^ u.c.val := by rw [hxy_pow]
          _ = y * x ^ u.a.val * (z ^ u.a.val * z ^ u.c.val) := by simp only [pow_one, mul_one, mul_assoc]
          _ = y * (x ^ u.a.val * z ^ u.c.val) * z ^ u.a.val := by
              rw [hzc u.a.val (z ^ u.c.val)]; simp only [mul_assoc]
      rw [hlhs, hu, mul_one] at hcomm_y
      have hza1 : z ^ u.a.val = 1 := mul_left_cancel (a := y) (by simpa [mul_one] using hcomm_y)
      have hdvd : p ∣ u.a.val := by
        have h := orderOf_dvd_of_pow_eq_one hza1
        rwa [hord_z] at h
      have hv0 : u.a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd u.a.val_lt
      exact (ZMod.val_eq_zero u.a).mp hv0
    have hc0 : u.c = 0 := by
      rw [hb0, ha0] at hu
      simp only [ZMod.val_zero, pow_zero, one_mul] at hu
      have hdvd : p ∣ u.c.val := by
        have h := orderOf_dvd_of_pow_eq_one hu
        rwa [hord_z] at h
      have hv0 : u.c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd u.c.val_lt
      exact (ZMod.val_eq_zero u.c).mp hv0
    exact Heis.ext ha0 hb0 hc0
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by rw [card_Heis, hcard]⟩
  exact ⟨(MulEquiv.ofBijective ψ hψ_bij).symm⟩

end Heisenberg

section HeisExtGroup

private structure HeisExt (p n : ℕ) where
  v : Fin (n + 3) → ZMod p
deriving DecidableEq

private lemma HeisExt.ext {p n : ℕ} {u w : HeisExt p n} (h : u.v = w.v) : u = w := by
  cases u; cases w; congr

private def idx0 (n : ℕ) : Fin (n + 3) := ⟨0, by omega⟩
private def idx1 (n : ℕ) : Fin (n + 3) := ⟨1, by omega⟩
private def idxLast (n : ℕ) : Fin (n + 3) := Fin.last (n + 2)
private def idxMid {n : ℕ} (j : Fin n) : Fin (n + 3) := ⟨j.val + 2, by omega⟩

private lemma idx0_ne_last (n : ℕ) : idx0 n ≠ idxLast n := by
  intro h; have := congrArg Fin.val h; simp [idx0, idxLast] at this

private lemma idx1_ne_last (n : ℕ) : idx1 n ≠ idxLast n := by
  intro h; have := congrArg Fin.val h; simp [idx1, idxLast] at this

private lemma idx0_ne_idx1 (n : ℕ) : idx0 n ≠ idx1 n := by
  intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this

private lemma idxMid_ne_last {n : ℕ} (j : Fin n) : idxMid j ≠ idxLast n := by
  intro h; have := congrArg Fin.val h; simp [idxMid, idxLast] at this; omega

private lemma idxMid_ne_0 {n : ℕ} (j : Fin n) : idxMid j ≠ idx0 n := by
  intro h; have := congrArg Fin.val h; simp [idxMid, idx0] at this

private lemma idxMid_ne_1 {n : ℕ} (j : Fin n) : idxMid j ≠ idx1 n := by
  intro h; have := congrArg Fin.val h; simp [idxMid, idx1] at this

private instance (p n : ℕ) : Group (HeisExt p n) where
  mul u w := ⟨fun i => u.v i + w.v i + if i = idxLast n then u.v (idx0 n) * w.v (idx1 n) else 0⟩
  one := ⟨0⟩
  inv u := ⟨fun i => -u.v i + if i = idxLast n then u.v (idx0 n) * u.v (idx1 n) else 0⟩
  mul_assoc u w t := by
    apply HeisExt.ext
    ext i
    change (u.v i + w.v i + if i = idxLast n then u.v (idx0 n) * w.v (idx1 n) else 0) + t.v i +
        (if i = idxLast n then (u.v (idx0 n) + w.v (idx0 n) +
          if idx0 n = idxLast n then u.v (idx0 n) * w.v (idx1 n) else 0) * t.v (idx1 n) else 0) =
      u.v i + (w.v i + t.v i + if i = idxLast n then w.v (idx0 n) * t.v (idx1 n) else 0) +
        (if i = idxLast n then u.v (idx0 n) * (w.v (idx1 n) + t.v (idx1 n) +
          if idx1 n = idxLast n then w.v (idx0 n) * t.v (idx1 n) else 0) else 0)
    simp only [idx0_ne_last, idx1_ne_last, ↓reduceIte, add_zero]
    split_ifs <;> ring
  one_mul u := by
    apply HeisExt.ext
    ext i
    change 0 + u.v i + (if i = idxLast n then 0 * u.v (idx1 n) else 0) = u.v i
    simp
  mul_one u := by
    apply HeisExt.ext
    ext i
    change u.v i + 0 + (if i = idxLast n then u.v (idx0 n) * 0 else 0) = u.v i
    simp
  inv_mul_cancel u := by
    apply HeisExt.ext
    ext i
    change (-u.v i + if i = idxLast n then u.v (idx0 n) * u.v (idx1 n) else 0) + u.v i +
        (if i = idxLast n then (-u.v (idx0 n) +
          if idx0 n = idxLast n then u.v (idx0 n) * u.v (idx1 n) else 0) * u.v (idx1 n) else 0) = 0
    simp only [idx0_ne_last, ↓reduceIte, add_zero]
    split_ifs <;> ring

private lemma HeisExt.one_v {p n : ℕ} (i : Fin (n + 3)) : (1 : HeisExt p n).v i = 0 := rfl

private lemma HeisExt.mul_v {p n : ℕ} (u w : HeisExt p n) (i : Fin (n + 3)) :
    (u * w).v i = u.v i + w.v i + if i = idxLast n then u.v (idx0 n) * w.v (idx1 n) else 0 := rfl

private lemma HeisExt.inv_v {p n : ℕ} (u : HeisExt p n) (i : Fin (n + 3)) :
    u⁻¹.v i = -u.v i + if i = idxLast n then u.v (idx0 n) * u.v (idx1 n) else 0 := rfl

private def heisExtEquivFun (p n : ℕ) : HeisExt p n ≃ (Fin (n + 3) → ZMod p) where
  toFun := HeisExt.v
  invFun := HeisExt.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

private instance (p n : ℕ) [NeZero p] : Fintype (HeisExt p n) :=
  Fintype.ofEquiv _ (heisExtEquivFun p n).symm

private def heisProdEquiv (p n : ℕ) :
    Heis p × Multiplicative (Fin n → ZMod p) ≃* HeisExt p n where
  toFun := fun ⟨h, e⟩ =>
    ⟨fun i =>
      if h0 : i = idx0 n then h.a
      else if h1 : i = idx1 n then h.b
      else if hL : i = idxLast n then h.c
      else (Multiplicative.toAdd e) ⟨i.val - 2, by
        have hne0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        have hne1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
        have hnel : i.val ≠ n + 2 := fun hv => hL (Fin.ext hv)
        omega⟩⟩
  invFun := fun u =>
    (⟨u.v (idx0 n), u.v (idx1 n), u.v (idxLast n)⟩,
     Multiplicative.ofAdd (fun j : Fin n => u.v (idxMid j)))
  left_inv := fun ⟨h, e⟩ => by
    apply Prod.ext
    · apply Heis.ext
      · simp
      · simp [(idx0_ne_idx1 n).symm]
      · simp [(idx0_ne_last n).symm, (idx1_ne_last n).symm]
    · apply Multiplicative.toAdd.injective
      ext j
      simp only [toAdd_ofAdd, idxMid_ne_0, idxMid_ne_1, idxMid_ne_last, ↓reduceDIte]
      congr 1
  right_inv := fun u => by
    apply HeisExt.ext
    ext i
    by_cases h0 : i = idx0 n
    · subst h0; simp
    · by_cases h1 : i = idx1 n
      · subst h1; simp [h0]
      · by_cases hl : i = idxLast n
        · subst hl; simp [h0, h1]
        · simp only [h0, h1, hl, ↓reduceDIte, toAdd_ofAdd]
          congr 1
          ext
          have hne0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          have hne1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
          simp [idxMid]
          omega
  map_mul' := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ => by
    apply HeisExt.ext
    ext i
    rw [HeisExt.mul_v]
    change (if h0 : i = idx0 n then h₁.a + h₂.a
      else if h1 : i = idx1 n then h₁.b + h₂.b
      else if hL : i = idxLast n then h₁.c + h₂.c + h₁.a * h₂.b
      else (Multiplicative.toAdd e₁ + Multiplicative.toAdd e₂) _) = _
    by_cases h0 : i = idx0 n
    · subst h0; simp [idx0_ne_last]
    · by_cases h1 : i = idx1 n
      · subst h1; simp [h0, idx1_ne_last]
      · by_cases hl : i = idxLast n
        · subst hl; simp [h0, h1, (idx0_ne_idx1 n).symm]
        · simp [h0, h1, hl]

end HeisExtGroup

section Embedding

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

private lemma mulVec_single_one {ι κ R : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]
    (M : Matrix ι κ R) (j : κ) (i : ι) :
    M.mulVec (Pi.single j (1 : R)) i = M i j := by
  rw [Matrix.mulVec, dotProduct]
  simp [Pi.single_apply]

private lemma two_mul_inv_zmod (hp2 : p ≠ 2) : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ p := hp.two_le
    exact hp2 (by omega)
  exact mul_inv_cancel₀ h2ne

private def unitriApply (A : Unitri p (n + 3)) (u : HeisExt p n) : HeisExt p n :=
  ⟨fun i =>
    A.val.val.mulVec u.v i +
      if i = idxLast n then (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2
      else 0⟩

private lemma unitri_mulVec_idx0 (A : Unitri p (n + 3)) (v : Fin (n + 3) → ZMod p) :
    A.val.val.mulVec v (idx0 n) = v (idx0 n) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (idx0 n)]
  · rw [A.prop.1 (idx0 n), one_mul]
  · intro j _ hj
    have hlt : idx0 n < j := lt_of_le_of_ne (Nat.zero_le j.val) (Ne.symm hj)
    rw [A.prop.2 (idx0 n) j hlt, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma unitri_mulVec_idx1 (A : Unitri p (n + 3)) (v : Fin (n + 3) → ZMod p) :
    A.val.val.mulVec v (idx1 n) = A.val.val (idx1 n) (idx0 n) * v (idx0 n) + v (idx1 n) := by
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin (n + 3), A.val.val (idx1 n) j * v j =
      ∑ j ∈ ({idx0 n, idx1 n} : Finset (Fin (n + 3))), A.val.val (idx1 n) j * v j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hlt : idx1 n < j := by
      change 1 < j.val
      have h0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have h1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
      omega
    rw [A.prop.2 (idx1 n) j hlt, zero_mul]
  rw [hsum, Finset.sum_pair (idx0_ne_idx1 n), A.prop.1 (idx1 n), one_mul]

private lemma unitri_mul_10 (A B : Unitri p (n + 3)) :
    (A * B).val.val (idx1 n) (idx0 n) =
      A.val.val (idx1 n) (idx0 n) + B.val.val (idx1 n) (idx0 n) := by
  change (A.val.val * B.val.val) (idx1 n) (idx0 n) = _
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin (n + 3), A.val.val (idx1 n) k * B.val.val k (idx0 n) =
      ∑ k ∈ ({idx0 n, idx1 n} : Finset (Fin (n + 3))),
        A.val.val (idx1 n) k * B.val.val k (idx0 n) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hlt : idx1 n < k := by
      change 1 < k.val
      have h0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
      have h1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
      omega
    rw [A.prop.2 (idx1 n) k hlt, zero_mul]
  rw [hsum, Finset.sum_pair (idx0_ne_idx1 n), B.prop.1 (idx0 n), A.prop.1 (idx1 n),
    mul_one, one_mul]

private lemma unitri_col_last (A : Unitri p (n + 3)) (i : Fin (n + 3)) :
    A.val.val i (idxLast n) = if i = idxLast n then 1 else 0 := by
  by_cases hi : i = idxLast n
  · subst hi; simp [A.prop.1]
  · simp only [hi, ↓reduceIte]
    have hlt : i < idxLast n := lt_of_le_of_ne (Fin.le_last i) hi
    exact A.prop.2 i (idxLast n) hlt

private lemma unitriApply_mul (hp2 : p ≠ 2) (A : Unitri p (n + 3)) (u w : HeisExt p n) :
    unitriApply p n A (u * w) = unitriApply p n A u * unitriApply p n A w := by
  have h2 := two_mul_inv_zmod p hp2
  have huv : (u * w).v = u.v + w.v + (u.v (idx0 n) * w.v (idx1 n)) • Pi.single (idxLast n) 1 := by
    ext i
    rw [HeisExt.mul_v]
    by_cases hi : i = idxLast n
    · subst hi; simp
    · simp [hi]
  have hu0 : (unitriApply p n A u).v (idx0 n) = u.v (idx0 n) := by
    simp [unitriApply, idx0_ne_last, unitri_mulVec_idx0]
  have hw1 : (unitriApply p n A w).v (idx1 n) =
      A.val.val (idx1 n) (idx0 n) * w.v (idx0 n) + w.v (idx1 n) := by
    simp [unitriApply, idx1_ne_last, unitri_mulVec_idx1]
  have huw0 : (u * w).v (idx0 n) = u.v (idx0 n) + w.v (idx0 n) := by
    rw [HeisExt.mul_v]; simp [idx0_ne_last]
  apply HeisExt.ext
  ext i
  rw [HeisExt.mul_v]
  change A.val.val.mulVec (u * w).v i +
      (if i = idxLast n then (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * (u * w).v (idx0 n) ^ 2
        else 0) =
    (unitriApply p n A u).v i + (unitriApply p n A w).v i +
      (if i = idxLast n then (unitriApply p n A u).v (idx0 n) * (unitriApply p n A w).v (idx1 n)
        else 0)
  rw [huw0, hu0, hw1, huv, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hsingle : (A.val.val.mulVec (Pi.single (idxLast n) 1)) i =
      if i = idxLast n then 1 else 0 := by
    rw [mulVec_single_one, unitri_col_last]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsingle, unitriApply]
  by_cases hi : i = idxLast n
  · subst hi
    simp only [↓reduceIte, mul_one]
    have hq : (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * (u.v (idx0 n) + w.v (idx0 n)) ^ 2 =
        (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2 +
        (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * w.v (idx0 n) ^ 2 +
        A.val.val (idx1 n) (idx0 n) * u.v (idx0 n) * w.v (idx0 n) := by
      calc
        (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * (u.v (idx0 n) + w.v (idx0 n)) ^ 2
          = (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2 +
            (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * w.v (idx0 n) ^ 2 +
            ((2 : ZMod p) * (2 : ZMod p)⁻¹) * A.val.val (idx1 n) (idx0 n) *
              u.v (idx0 n) * w.v (idx0 n) := by ring
        _ = _ := by rw [h2, one_mul]
    rw [hq]
    ring
  · simp only [hi, ↓reduceIte, mul_zero, add_zero]

private lemma unitriApply_comp (A B : Unitri p (n + 3)) (u : HeisExt p n) :
    unitriApply p n (A * B) u = unitriApply p n A (unitriApply p n B u) := by
  have hBu : (unitriApply p n B u).v =
      B.val.val.mulVec u.v +
        ((2 : ZMod p)⁻¹ * B.val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2) •
          Pi.single (idxLast n) 1 := by
    ext i
    by_cases hi : i = idxLast n
    · subst hi; simp [unitriApply]
    · simp [unitriApply, hi]
  have hBu0 : (unitriApply p n B u).v (idx0 n) = u.v (idx0 n) := by
    simp [unitriApply, idx0_ne_last, unitri_mulVec_idx0]
  apply HeisExt.ext
  ext i
  change (A * B).val.val.mulVec u.v i +
      (if i = idxLast n then (2 : ZMod p)⁻¹ * (A * B).val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2
        else 0) =
    A.val.val.mulVec (unitriApply p n B u).v i +
      (if i = idxLast n then
        (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * (unitriApply p n B u).v (idx0 n) ^ 2
        else 0)
  rw [hBu0, hBu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hsingle : (A.val.val.mulVec (Pi.single (idxLast n) 1)) i =
      if i = idxLast n then 1 else 0 := by
    rw [mulVec_single_one, unitri_col_last]
  have hAB : (A * B).val.val = A.val.val * B.val.val := rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsingle]
  by_cases hi : i = idxLast n
  · subst hi
    simp only [↓reduceIte, mul_one]
    rw [unitri_mul_10, hAB]
    ring
  · simp only [hi, ↓reduceIte, mul_zero, add_zero, hAB]

private lemma unitriApply_one (u : HeisExt p n) :
    unitriApply p n 1 u = u := by
  apply HeisExt.ext
  ext i
  change (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod p)).mulVec u.v i +
      (if i = idxLast n then
        (2 : ZMod p)⁻¹ * (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod p)) (idx1 n) (idx0 n) *
          u.v (idx0 n) ^ 2
      else 0) = u.v i
  have h10 : (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod p)) (idx1 n) (idx0 n) = 0 := by
    simp [(idx0_ne_idx1 n).symm]
  rw [Matrix.one_mulVec, h10]
  simp

private def unitriHom (hp2 : p ≠ 2) : Unitri p (n + 3) →* MulAut (HeisExt p n) where
  toFun A :=
    { toFun := unitriApply p n A
      invFun := unitriApply p n A⁻¹
      left_inv := fun u => by rw [← unitriApply_comp, inv_mul_cancel, unitriApply_one]
      right_inv := fun u => by rw [← unitriApply_comp, mul_inv_cancel, unitriApply_one]
      map_mul' := unitriApply_mul p n hp2 A }
  map_one' := by ext u; exact unitriApply_one p n u
  map_mul' A B := by ext u; exact unitriApply_comp p n A B u

private lemma unitriHom_injective (hp2 : p ≠ 2) : Function.Injective (unitriHom p n hp2) := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have hfix : ∀ u : HeisExt p n, unitriApply p n A u = u := fun u => by
    have := congrArg (fun f : MulAut (HeisExt p n) => f u) hA
    exact this
  have h10 : A.val.val (idx1 n) (idx0 n) = 0 := by
    have h := congrArg (fun u : HeisExt p n => u.v (idx1 n)) (hfix ⟨Pi.single (idx0 n) 1⟩)
    simp only [unitriApply, idx1_ne_last, ↓reduceIte, add_zero, mulVec_single_one,
      Pi.single_eq_of_ne (idx0_ne_idx1 n).symm] at h
    exact h
  ext i j
  have h := congrArg (fun u : HeisExt p n => u.v i) (hfix ⟨Pi.single j 1⟩)
  simp only [unitriApply, h10, mul_zero, zero_mul, ite_self, add_zero, mulVec_single_one] at h
  change A.val.val i j = (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod p)) i j
  rw [h, Matrix.one_apply, Pi.single_apply]

end Embedding

section AutUpperBound

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

private def gen (k : Fin (n + 3)) : HeisExt p n := ⟨Pi.single k 1⟩

private lemma gen_pow_val (k : Fin (n + 3)) (m : ℕ) :
    (gen p n k ^ m).v = fun i => if i = k then (m : ZMod p) else 0 := by
  induction m with
  | zero =>
    ext i
    rw [pow_zero, HeisExt.one_v]
    simp
  | succ m ih =>
    rw [pow_succ]
    ext i
    rw [HeisExt.mul_v, ih]
    have hprod : (if idx0 n = k then (m : ZMod p) else 0) * (gen p n k).v (idx1 n) = 0 := by
      by_cases hk : idx0 n = k
      · subst hk
        simp [gen, Pi.single_eq_of_ne (idx0_ne_idx1 n).symm]
      · simp [hk]
    rw [hprod, ite_self, add_zero]
    simp only [gen, Pi.single_apply, Nat.cast_add, Nat.cast_one]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]

private lemma mem_center_heisExt_iff (u : HeisExt p n) :
    u ∈ Subgroup.center (HeisExt p n) ↔ u.v (idx0 n) = 0 ∧ u.v (idx1 n) = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hu
    have h1 := congrArg (fun x : HeisExt p n => x.v (idxLast n)) (hu (gen p n (idx1 n)))
    have h0 := congrArg (fun x : HeisExt p n => x.v (idxLast n)) (hu (gen p n (idx0 n)))
    rw [HeisExt.mul_v, HeisExt.mul_v] at h1 h0
    simp only [↓reduceIte, gen, Pi.single_eq_same, Pi.single_eq_of_ne (idx0_ne_idx1 n),
      Pi.single_eq_of_ne (idx0_ne_idx1 n).symm, Pi.single_eq_of_ne (idx0_ne_last n).symm,
      Pi.single_eq_of_ne (idx1_ne_last n).symm, zero_add, add_zero, zero_mul, mul_zero,
      mul_one, one_mul] at h1 h0
    exact ⟨by simpa using h1.symm, by simpa using h0⟩
  · rintro ⟨h0, h1⟩ w
    apply HeisExt.ext
    ext i
    rw [HeisExt.mul_v, HeisExt.mul_v]
    simp [h0, h1, add_comm]

private lemma comm_heisExt_val (x y : HeisExt p n) :
    (x * y * x⁻¹ * y⁻¹).v =
      fun i => if i = idxLast n then x.v (idx0 n) * y.v (idx1 n) - y.v (idx0 n) * x.v (idx1 n)
        else 0 := by
  ext i
  simp only [HeisExt.mul_v, HeisExt.inv_v, idx0_ne_last, idx1_ne_last, ↓reduceIte, add_zero]
  split_ifs <;> ring

private lemma aut_preserves_center (φ : MulAut (HeisExt p n)) (u : HeisExt p n) :
    u.v (idx0 n) = 0 ∧ u.v (idx1 n) = 0 →
      (φ u).v (idx0 n) = 0 ∧ (φ u).v (idx1 n) = 0 := by
  intro hu
  rw [← mem_center_heisExt_iff] at hu ⊢
  rw [Subgroup.mem_center_iff] at hu ⊢
  intro w
  calc
    w * φ u = φ (φ.symm w) * φ u := by simp
    _ = φ (φ.symm w * u) := (map_mul φ _ _).symm
    _ = φ (u * φ.symm w) := by rw [hu (φ.symm w)]
    _ = φ u * w := by simp

private lemma aut_preserves_comm (φ : MulAut (HeisExt p n)) (u : HeisExt p n) :
    (∀ i, i ≠ idxLast n → u.v i = 0) → (∀ i, i ≠ idxLast n → (φ u).v i = 0) := by
  intro hu
  let x : HeisExt p n := ⟨Pi.single (idx0 n) (u.v (idxLast n))⟩
  let y : HeisExt p n := gen p n (idx1 n)
  have hu_eq : u = x * y * x⁻¹ * y⁻¹ := by
    apply HeisExt.ext
    rw [comm_heisExt_val]
    ext i
    by_cases hi : i = idxLast n
    · subst hi
      simp [x, y, gen, Pi.single_eq_of_ne (idx0_ne_idx1 n),
        Pi.single_eq_of_ne (idx0_ne_idx1 n).symm]
    · simp [hi, hu i hi]
  rw [hu_eq, map_mul, map_mul, map_mul, map_inv, map_inv, comm_heisExt_val]
  intro i hi
  simp [hi]

private def midProd (u : HeisExt p n) : HeisExt p n :=
  ((List.finRange n).map (fun j => gen p n (idxMid j) ^ (u.v (idxMid j)).val)).prod

private lemma midProd_list_val (u : HeisExt p n) (l : List (Fin n)) (hl : l.Nodup) :
    ((l.map (fun j => gen p n (idxMid j) ^ (u.v (idxMid j)).val)).prod).v =
      fun i => if ∃ j ∈ l, idxMid j = i then u.v i else 0 := by
  induction l with
  | nil =>
    ext i
    rw [List.map_nil, List.prod_nil, HeisExt.one_v]
    simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    ext i
    rw [HeisExt.mul_v, gen_pow_val, ih hl.2]
    dsimp only
    have h0 : (if idx0 n = idxMid a then ((u.v (idxMid a)).val : ZMod p) else 0) = 0 := by
      simp [(idxMid_ne_0 a).symm]
    rw [h0, zero_mul, ite_self, add_zero]
    by_cases hia : i = idxMid a
    · subst hia
      have hnot : ¬ ∃ j ∈ t, idxMid j = idxMid a := by
        rintro ⟨j, hjt, hj⟩
        have : j = a := Fin.ext (by have := congrArg Fin.val hj; simp [idxMid] at this; omega)
        exact hl.1 (this ▸ hjt)
      simp [hnot]
    · simp [hia, Ne.symm hia]

private lemma heisExt_decomp (u : HeisExt p n) :
    u = gen p n (idx1 n) ^ (u.v (idx1 n)).val *
        gen p n (idx0 n) ^ (u.v (idx0 n)).val *
        midProd p n u *
        gen p n (idxLast n) ^ (u.v (idxLast n)).val := by
  have h10 : (gen p n (idx1 n) ^ (u.v (idx1 n)).val *
      gen p n (idx0 n) ^ (u.v (idx0 n)).val).v =
      fun k => if k = idx1 n then u.v (idx1 n) else if k = idx0 n then u.v (idx0 n) else 0 := by
    ext k
    rw [HeisExt.mul_v, gen_pow_val, gen_pow_val]
    simp only [idx0_ne_idx1, (idx0_ne_idx1 n).symm, ↓reduceIte, zero_mul, ite_self, add_zero,
      ZMod.natCast_zmod_val]
    by_cases hk1 : k = idx1 n
    · subst hk1; simp [(idx0_ne_idx1 n).symm]
    · by_cases hk0 : k = idx0 n
      · subst hk0; simp [hk1]
      · simp [hk1, hk0]
  have hmid : (midProd p n u).v =
      fun i => if ∃ j ∈ List.finRange n, idxMid j = i then u.v i else 0 :=
    midProd_list_val p n u (List.finRange n) (List.nodup_finRange n)
  have hnot1 : ¬ ∃ j ∈ List.finRange n, idxMid j = idx1 n := by
    rintro ⟨j, _, hj⟩; exact idxMid_ne_1 j hj
  have hnot0 : ¬ ∃ j ∈ List.finRange n, idxMid j = idx0 n := by
    rintro ⟨j, _, hj⟩; exact idxMid_ne_0 j hj
  have hnotL : ¬ ∃ j ∈ List.finRange n, idxMid j = idxLast n := by
    rintro ⟨j, _, hj⟩; exact idxMid_ne_last j hj
  apply HeisExt.ext
  ext i
  rw [HeisExt.mul_v, HeisExt.mul_v, h10, hmid, gen_pow_val]
  dsimp only
  simp only [hnot1, idx1_ne_last, ↓reduceIte, mul_zero, ZMod.natCast_zmod_val]
  by_cases hi1 : i = idx1 n
  · subst hi1; simp [idx1_ne_last, idxMid_ne_1]
  · by_cases hi0 : i = idx0 n
    · subst hi0; simp [hi1, idx0_ne_last, idxMid_ne_0]
    · by_cases hiL : i = idxLast n
      · subst hiL; simp [hi1, hi0, idxMid_ne_last]
      · have hex : ∃ j : Fin n, idxMid j = i := by
          have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          have hneL : i.val ≠ n + 2 := fun h => hiL (Fin.ext h)
          refine ⟨⟨i.val - 2, by omega⟩, Fin.ext ?_⟩
          simp [idxMid]; omega
        simp [hi1, hi0, hiL, hex]

private def proj2 (u : HeisExt p n) : Fin 2 → ZMod p :=
  fun i => u.v ⟨i.val, by omega⟩

private lemma proj2_mul (u w : HeisExt p n) :
    proj2 p n (u * w) = proj2 p n u + proj2 p n w := by
  ext i
  have hne : (⟨i.val, by omega⟩ : Fin (n + 3)) ≠ idxLast n := by
    intro h; have := congrArg Fin.val h; simp [idxLast] at this; omega
  simp only [proj2, HeisExt.mul_v, hne, ↓reduceIte, add_zero, Pi.add_apply]

private lemma proj2_pow (u : HeisExt p n) (m : ℕ) :
    proj2 p n (u ^ m) = (m : ZMod p) • proj2 p n u := by
  induction m with
  | zero => ext i; simp [proj2, HeisExt.one_v]
  | succ m ih =>
    rw [pow_succ, proj2_mul, ih]
    ext i
    simp [Nat.cast_add, add_mul]

private def M2 (φ : MulAut (HeisExt p n)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  fun i j => (φ (gen p n ⟨j.val, by omega⟩)).v ⟨i.val, by omega⟩

private lemma proj2_apply_aut (φ : MulAut (HeisExt p n)) (u : HeisExt p n) :
    proj2 p n (φ u) = (M2 p n φ).mulVec (proj2 p n u) := by
  have hz : ∀ j : Fin n,
      (φ (gen p n (idxMid j) ^ (u.v (idxMid j)).val)).v (idx0 n) = 0 ∧
      (φ (gen p n (idxMid j) ^ (u.v (idxMid j)).val)).v (idx1 n) = 0 := fun j => by
    apply aut_preserves_center
    rw [gen_pow_val]
    simp [(idxMid_ne_0 j).symm, (idxMid_ne_1 j).symm]
  have hprod_z : proj2 p n (φ (midProd p n u)) = 0 := by
    dsimp [midProd]
    rw [map_list_prod]
    have : ∀ l : List (Fin n),
        proj2 p n ((l.map (fun j => gen p n (idxMid j) ^ (u.v (idxMid j)).val)).map φ).prod = 0 := by
      intro l
      induction l with
      | nil => ext i; simp [proj2, HeisExt.one_v]
      | cons a t ih =>
        rw [List.map_cons, List.map_cons, List.prod_cons, proj2_mul, ih, add_zero]
        ext i
        fin_cases i
        · exact (hz a).1
        · exact (hz a).2
    exact this (List.finRange n)
  have hlast_z : proj2 p n (φ (gen p n (idxLast n) ^ (u.v (idxLast n)).val)) = 0 := by
    have h := aut_preserves_center p n φ (gen p n (idxLast n) ^ (u.v (idxLast n)).val) (by
      rw [gen_pow_val]; simp [idx0_ne_last, idx1_ne_last])
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  conv_lhs => rw [heisExt_decomp p n u]
  rw [map_mul, map_mul, map_mul, proj2_mul, proj2_mul, proj2_mul, hprod_z, hlast_z,
    add_zero, add_zero, map_pow, map_pow, proj2_pow, proj2_pow]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.natCast_zmod_val, M2, proj2,
    Fin.val_zero, Fin.val_one, idx0, idx1]
  ring

private lemma M2_one : M2 p n 1 = 1 := by
  ext i j
  simp only [M2, MulAut.one_apply, gen, Matrix.one_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (⟨i.val, by omega⟩ : Fin (n + 3)) ≠ ⟨j.val, by omega⟩ := fun h =>
      hij (Fin.ext (congrArg (Fin.val : Fin (n + 3) → ℕ) h))
    simp [hij, hne]

private lemma M2_mul (φ ψ : MulAut (HeisExt p n)) :
    M2 p n (φ * ψ) = M2 p n φ * M2 p n ψ := by
  ext i j
  have h := congrFun (proj2_apply_aut p n φ (ψ (gen p n ⟨j.val, by omega⟩))) i
  rw [proj2_apply_aut p n ψ, Matrix.mulVec_mulVec] at h
  have hj : proj2 p n (gen p n ⟨j.val, by omega⟩) = Pi.single j 1 := by
    ext k
    simp only [proj2, gen, Pi.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (⟨k.val, by omega⟩ : Fin (n + 3)) ≠ ⟨j.val, by omega⟩ := fun h =>
        hkj (Fin.ext (congrArg (Fin.val : Fin (n + 3) → ℕ) h))
      simp [hkj, hne]
  rw [hj, mulVec_single_one] at h
  exact h

private def pi2 : MulAut (HeisExt p n) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p) where
  toFun φ :=
    { val := M2 p n φ
      inv := M2 p n φ⁻¹
      val_inv := by rw [← M2_mul, mul_inv_cancel, M2_one]
      inv_val := by rw [← M2_mul, inv_mul_cancel, M2_one] }
  map_one' := Units.ext (M2_one p n)
  map_mul' φ ψ := Units.ext (M2_mul p n φ ψ)

private def projN (u : HeisExt p n) : Fin n → ZMod p :=
  fun j => u.v (idxMid j)

private lemma projN_mul (u w : HeisExt p n) :
    projN p n (u * w) = projN p n u + projN p n w := by
  ext j
  simp only [projN, HeisExt.mul_v, idxMid_ne_last, ↓reduceIte, add_zero, Pi.add_apply]

private lemma projN_pow (u : HeisExt p n) (m : ℕ) :
    projN p n (u ^ m) = (m : ZMod p) • projN p n u := by
  induction m with
  | zero => ext j; simp [projN, HeisExt.one_v]
  | succ m ih =>
    rw [pow_succ, projN_mul, ih]
    ext j
    simp [Nat.cast_add, add_mul]

private def MN (φ : MulAut (HeisExt p n)) : Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => (φ (gen p n (idxMid j))).v (idxMid i)

private lemma projN_apply_aut (φ : MulAut (HeisExt p n)) (u : HeisExt p n)
    (hu0 : u.v (idx0 n) = 0) (hu1 : u.v (idx1 n) = 0) :
    projN p n (φ u) = (MN p n φ).mulVec (projN p n u) := by
  have hlast : projN p n (φ (gen p n (idxLast n) ^ (u.v (idxLast n)).val)) = 0 := by
    have h := aut_preserves_comm p n φ (gen p n (idxLast n) ^ (u.v (idxLast n)).val) (by
      intro i hi; rw [gen_pow_val]; simp [hi])
    ext j
    exact h (idxMid j) (idxMid_ne_last j)
  conv_lhs => rw [heisExt_decomp p n u]
  rw [hu0, hu1]
  simp only [ZMod.val_zero, pow_zero, one_mul]
  rw [map_mul, projN_mul, hlast, add_zero]
  dsimp [midProd]
  rw [map_list_prod]
  have hlist : ∀ l : List (Fin n),
      projN p n ((l.map (fun j => gen p n (idxMid j) ^ (u.v (idxMid j)).val)).map φ).prod =
        (l.map (fun j => u.v (idxMid j) • projN p n (φ (gen p n (idxMid j))))).sum := by
    intro l
    induction l with
    | nil => ext i; simp [projN, HeisExt.one_v]
    | cons a t ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, projN_mul, ih,
        List.map_cons, List.sum_cons, map_pow, projN_pow, ZMod.natCast_zmod_val]
  rw [hlist (List.finRange n)]
  have hsum_eq :
      ((List.finRange n).map (fun j => u.v (idxMid j) • projN p n (φ (gen p n (idxMid j))))).sum =
      ∑ j : Fin n, u.v (idxMid j) • projN p n (φ (gen p n (idxMid j))) := by
    rw [← Fin.sum_univ_def]
  rw [hsum_eq]
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MN, projN, mul_comm]

private lemma MN_one : MN p n 1 = 1 := by
  ext i j
  simp only [MN, MulAut.one_apply, gen, Matrix.one_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : idxMid i ≠ idxMid j := fun h =>
      hij (Fin.ext (by have := congrArg Fin.val h; simp [idxMid] at this; omega))
    simp [hij, hne]

private lemma MN_mul (φ ψ : MulAut (HeisExt p n)) :
    MN p n (φ * ψ) = MN p n φ * MN p n ψ := by
  ext i j
  have hz : (ψ (gen p n (idxMid j))).v (idx0 n) = 0 ∧ (ψ (gen p n (idxMid j))).v (idx1 n) = 0 := by
    apply aut_preserves_center
    simp [gen, Pi.single_eq_of_ne (idxMid_ne_0 j).symm, Pi.single_eq_of_ne (idxMid_ne_1 j).symm]
  have h := congrFun (projN_apply_aut p n φ (ψ (gen p n (idxMid j))) hz.1 hz.2) i
  have hgj0 : (gen p n (idxMid j)).v (idx0 n) = 0 := by
    simp [gen, Pi.single_eq_of_ne (idxMid_ne_0 j).symm]
  have hgj1 : (gen p n (idxMid j)).v (idx1 n) = 0 := by
    simp [gen, Pi.single_eq_of_ne (idxMid_ne_1 j).symm]
  rw [projN_apply_aut p n ψ _ hgj0 hgj1, Matrix.mulVec_mulVec] at h
  have hj : projN p n (gen p n (idxMid j)) = Pi.single j 1 := by
    ext k
    simp only [projN, gen, Pi.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : idxMid k ≠ idxMid j := fun h =>
        hkj (Fin.ext (by have := congrArg Fin.val h; simp [idxMid] at this; omega))
      simp [hkj, hne]
  rw [hj, mulVec_single_one] at h
  exact h

private def piN : MulAut (HeisExt p n) →* Matrix.GeneralLinearGroup (Fin n) (ZMod p) where
  toFun φ :=
    { val := MN p n φ
      inv := MN p n φ⁻¹
      val_inv := by rw [← MN_mul, mul_inv_cancel, MN_one]
      inv_val := by rw [← MN_mul, inv_mul_cancel, MN_one] }
  map_one' := Units.ext (MN_one p n)
  map_mul' φ ψ := Units.ext (MN_mul p n φ ψ)

private def autProj :
    MulAut (HeisExt p n) →*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod p) ×
      Matrix.GeneralLinearGroup (Fin n) (ZMod p) :=
  (pi2 p n).prod (piN p n)

private lemma ker_autProj_card_le :
    Nat.card (autProj p n).ker ≤ p ^ (3 * n + 2) := by
  classical
  let f : (autProj p n).ker →
      (Fin (n + 1) → ZMod p) × (Fin (n + 1) → ZMod p) × (Fin n → ZMod p) :=
    fun φ =>
      (fun k => (φ.val (gen p n (idx0 n))).v ⟨k.val + 2, by omega⟩,
       fun k => (φ.val (gen p n (idx1 n))).v ⟨k.val + 2, by omega⟩,
       fun j => (φ.val (gen p n (idxMid j))).v (idxLast n))
  have hf_inj : Function.Injective f := by
    rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ hfeq
    have hφ2 : M2 p n φ = 1 := congrArg Units.val (Prod.ext_iff.mp hφ).1
    have hφN : MN p n φ = 1 := congrArg Units.val (Prod.ext_iff.mp hφ).2
    have hψ2 : M2 p n ψ = 1 := congrArg Units.val (Prod.ext_iff.mp hψ).1
    have hψN : MN p n ψ = 1 := congrArg Units.val (Prod.ext_iff.mp hψ).2
    have hgen0 : φ (gen p n (idx0 n)) = ψ (gen p n (idx0 n)) := by
      apply HeisExt.ext
      ext i
      by_cases h0 : i = idx0 n
      · subst h0
        have h1 := congrFun (congrFun hφ2 0) 0
        have h2 := congrFun (congrFun hψ2 0) 0
        simpa [M2, idx0] using h1.trans h2.symm
      · by_cases h1 : i = idx1 n
        · subst h1
          have h1' := congrFun (congrFun hφ2 1) 0
          have h2' := congrFun (congrFun hψ2 1) 0
          simpa [M2, idx0, idx1] using h1'.trans h2'.symm
        · have hge2 : 2 ≤ i.val := by
            have hn0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            have hn1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
            omega
          have hk := congrFun (Prod.ext_iff.mp hfeq).1 ⟨i.val - 2, by omega⟩
          have hi_eq : (⟨i.val - 2 + 2, by omega⟩ : Fin (n + 3)) = i := Fin.ext (by dsimp; omega)
          simpa [f, hi_eq] using hk
    have hgen1 : φ (gen p n (idx1 n)) = ψ (gen p n (idx1 n)) := by
      apply HeisExt.ext
      ext i
      by_cases h0 : i = idx0 n
      · subst h0
        have h1 := congrFun (congrFun hφ2 0) 1
        have h2 := congrFun (congrFun hψ2 0) 1
        simpa [M2, idx0, idx1] using h1.trans h2.symm
      · by_cases h1 : i = idx1 n
        · subst h1
          have h1' := congrFun (congrFun hφ2 1) 1
          have h2' := congrFun (congrFun hψ2 1) 1
          simpa [M2, idx1] using h1'.trans h2'.symm
        · have hge2 : 2 ≤ i.val := by
            have hn0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            have hn1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
            omega
          have hk := congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hfeq).2).1 ⟨i.val - 2, by omega⟩
          have hi_eq : (⟨i.val - 2 + 2, by omega⟩ : Fin (n + 3)) = i := Fin.ext (by dsimp; omega)
          simpa [f, hi_eq] using hk
    have hgenMid : ∀ j : Fin n, φ (gen p n (idxMid j)) = ψ (gen p n (idxMid j)) := by
      intro j
      have hφz := aut_preserves_center p n φ (gen p n (idxMid j)) (by
        simp [gen, Pi.single_eq_of_ne (idxMid_ne_0 j).symm,
          Pi.single_eq_of_ne (idxMid_ne_1 j).symm])
      have hψz := aut_preserves_center p n ψ (gen p n (idxMid j)) (by
        simp [gen, Pi.single_eq_of_ne (idxMid_ne_0 j).symm,
          Pi.single_eq_of_ne (idxMid_ne_1 j).symm])
      apply HeisExt.ext
      ext i
      by_cases h0 : i = idx0 n
      · subst h0; exact hφz.1.trans hψz.1.symm
      · by_cases h1 : i = idx1 n
        · subst h1; exact hφz.2.trans hψz.2.symm
        · by_cases hL : i = idxLast n
          · subst hL
            exact congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hfeq).2).2 j
          · have hi_mid : ∃ k : Fin n, idxMid k = i := by
              have hn0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
              have hn1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
              have hnL : i.val ≠ n + 2 := fun hv => hL (Fin.ext hv)
              exact ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp [idxMid]; omega)⟩
            obtain ⟨k, rfl⟩ := hi_mid
            have h1' := congrFun (congrFun hφN k) j
            have h2' := congrFun (congrFun hψN k) j
            simpa [MN] using h1'.trans h2'.symm
    have hgenLast : φ (gen p n (idxLast n)) = ψ (gen p n (idxLast n)) := by
      have hcomm : gen p n (idxLast n) =
          gen p n (idx0 n) * gen p n (idx1 n) *
          (gen p n (idx0 n))⁻¹ * (gen p n (idx1 n))⁻¹ := by
        apply HeisExt.ext
        rw [comm_heisExt_val]
        ext i
        by_cases hi : i = idxLast n
        · subst hi
          simp [gen, Pi.single_eq_of_ne (idx0_ne_idx1 n),
            Pi.single_eq_of_ne (idx0_ne_idx1 n).symm]
        · simp [gen, hi]
      rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv,
        map_mul, map_mul, map_mul, map_inv, map_inv, hgen0, hgen1]
    have hmidProd : ∀ u : HeisExt p n, φ (midProd p n u) = ψ (midProd p n u) := by
      intro u
      dsimp [midProd]
      rw [map_list_prod, map_list_prod]
      congr 1
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, map_pow, hgenMid j]
    apply Subtype.ext
    ext u
    conv_lhs => rw [heisExt_decomp p n u]
    conv_rhs => rw [heisExt_decomp p n u]
    simp only [map_mul, map_pow, hgen0, hgen1, hmidProd, hgenLast]
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card (autProj p n).ker
      ≤ Fintype.card ((Fin (n + 1) → ZMod p) × (Fin (n + 1) → ZMod p) × (Fin n → ZMod p)) := hle
    _ = p ^ (n + 1) * (p ^ (n + 1) * p ^ n) := by
        simp [Fintype.card_prod, ZMod.card]
    _ = p ^ (3 * n + 2) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega

private lemma factorization_card_aut_le :
    (Nat.card (MulAut (HeisExt p n))).factorization p ≤ (n + 3).choose 2 := by
  have hp : p.Prime := Fact.out
  have hker_pos : 0 < Nat.card (autProj p n).ker := Nat.card_pos
  have hrange_pos : 0 < Nat.card (autProj p n).range := Nat.card_pos
  have hmul : Nat.card (MulAut (HeisExt p n)) =
      Nat.card (autProj p n).ker * Nat.card (autProj p n).range := by
    have h1 := Subgroup.card_mul_index (autProj p n).ker
    have h2 : (autProj p n).ker.index = Nat.card (autProj p n).range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (autProj p n)).toEquiv
    rw [h2] at h1
    exact h1.symm
  have hker_fac : (Nat.card (autProj p n).ker).factorization p ≤ 3 * n + 2 := by
    have hpow_le : p ^ ((Nat.card (autProj p n).ker).factorization p) ≤ p ^ (3 * n + 2) :=
      le_trans (Nat.le_of_dvd hker_pos (Nat.ordProj_dvd _ p)) (ker_autProj_card_le p n)
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  have hrange_dvd : Nat.card (autProj p n).range ∣
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) *
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := by
    rw [← Nat.card_prod]
    exact Subgroup.card_subgroup_dvd_card (autProj p n).range
  have hGL2_pos : 0 < Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := Nat.card_pos
  have hGLn_pos : 0 < Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := Nat.card_pos
  have hrange_fac : (Nat.card (autProj p n).range).factorization p ≤ 1 + n.choose 2 := by
    have hdvd_fac := Nat.factorization_le_iff_dvd hrange_pos.ne'
      (mul_ne_zero hGL2_pos.ne' hGLn_pos.ne') |>.mpr hrange_dvd p
    rw [Nat.factorization_mul hGL2_pos.ne' hGLn_pos.ne', Finsupp.add_apply,
      factorization_card_GL p 2, factorization_card_GL p n] at hdvd_fac
    simpa [Nat.choose_two_right] using hdvd_fac
  rw [hmul, Nat.factorization_mul hker_pos.ne' hrange_pos.ne', Finsupp.add_apply]
  have hchoose : 3 * n + 2 + (1 + n.choose 2) = (n + 3).choose 2 := by
    have h1 : (n + 3).choose 2 = (n + 2).choose 2 + (n + 2) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h2 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h3 : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega
  omega

private lemma factorization_card_aut_eq (hp2 : p ≠ 2) :
    (Nat.card (MulAut (HeisExt p n))).factorization p = (n + 3).choose 2 := by
  have hp : p.Prime := Fact.out
  apply le_antisymm (factorization_card_aut_le p n)
  have hrange_card : Nat.card (unitriHom p n hp2).range = p ^ (n + 3).choose 2 := by
    rw [← card_Unitri p (n + 3)]
    exact Nat.card_congr
      (MulEquiv.ofBijective (unitriHom p n hp2).rangeRestrict
        ⟨fun a b h => unitriHom_injective p n hp2 (congrArg Subtype.val h),
         MonoidHom.rangeRestrict_surjective _⟩).symm.toEquiv
  have hdvd : p ^ (n + 3).choose 2 ∣ Nat.card (MulAut (HeisExt p n)) := by
    rw [← hrange_card]
    exact Subgroup.card_subgroup_dvd_card (unitriHom p n hp2).range
  have hpos : 0 < Nat.card (MulAut (HeisExt p n)) := Nat.card_pos
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hpos.ne').mpr hdvd p
  rw [hp.factorization_pow, Finsupp.single_eq_same] at hle
  exact hle

end AutUpperBound

private lemma main_proof :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ)
      (M : Type) [Group M] [Fintype M],
      Fintype.card M = p ^ 3 →
      Monoid.exponent M = p →
      (∃ x y : M, x * y ≠ y * x) →
      ∀ (S₁ : Sylow p (MulAut (M × Multiplicative (Fin n → ZMod p))))
        (S₂ : Sylow p (Matrix.GeneralLinearGroup (Fin (n + 3)) (ZMod p))),
        Nonempty (S₁ ≃* S₂) := by
  intro p hp n M _ _ hcard hexp hnonab S₁ S₂
  have hp2 : p ≠ 2 := prime_ne_two_of_nonabelian_exp hexp hnonab
  obtain ⟨eM⟩ := heis_iso_of_nonabelian hcard hexp hnonab
  let eG : M × Multiplicative (Fin n → ZMod p) ≃* HeisExt p n :=
    (eM.prodCongr (MulEquiv.refl _)).trans (heisProdEquiv p n)
  let eAut : MulAut (M × Multiplicative (Fin n → ZMod p)) ≃* MulAut (HeisExt p n) :=
    MulAut.congr eG
  have hS1_card : Nat.card (S₁.toSubgroup.map eAut.toMonoidHom) =
      p ^ (Nat.card (MulAut (HeisExt p n))).factorization p := by
    have h1 : Nat.card (S₁.toSubgroup.map eAut.toMonoidHom) = Nat.card S₁ := by
      exact Nat.card_congr (eAut.subgroupMap S₁.toSubgroup).symm.toEquiv
    rw [h1, Sylow.card_eq_multiplicity S₁, Nat.card_congr eAut.toEquiv]
  let S₁' : Sylow p (MulAut (HeisExt p n)) :=
    Sylow.ofCard (S₁.toSubgroup.map eAut.toMonoidHom) hS1_card
  have hrange_card : Nat.card (unitriHom p n hp2).range =
      p ^ (Nat.card (MulAut (HeisExt p n))).factorization p := by
    rw [factorization_card_aut_eq p n hp2, ← card_Unitri p (n + 3)]
    exact Nat.card_congr
      (MulEquiv.ofBijective (unitriHom p n hp2).rangeRestrict
        ⟨fun a b h => unitriHom_injective p n hp2 (congrArg Subtype.val h),
         MonoidHom.rangeRestrict_surjective _⟩).symm.toEquiv
  let S_aut : Sylow p (MulAut (HeisExt p n)) :=
    Sylow.ofCard (unitriHom p n hp2).range hrange_card
  let e1 : S₁ ≃* S₁' := eAut.subgroupMap S₁.toSubgroup
  let e2 : S₁' ≃* S_aut := Sylow.equiv S₁' S_aut
  let e3 : S_aut ≃* Unitri p (n + 3) :=
    (MulEquiv.ofBijective (unitriHom p n hp2).rangeRestrict
      ⟨fun a b h => unitriHom_injective p n hp2 (congrArg Subtype.val h),
       MonoidHom.rangeRestrict_surjective _⟩).symm
  let e4 : Unitri p (n + 3) ≃* S₂ := Sylow.equiv (unitriSylow p (n + 3)) S₂
  exact ⟨e1.trans (e2.trans (e3.trans e4))⟩

end OMA.MO162667

theorem OMA.solution : type_of% @OMA.S_mo_162667.main :=
  OMA.MO162667.main_proof
