import OMAStatements.S_mo_281218

/-!
Counterexample showing that an endomorphism of an infinitely generated free module
which becomes an automorphism after scalar extension along a unit-reflecting ring
extension need not be an automorphism itself.
-/

namespace MO281218

open scoped TensorProduct

abbrev R := Polynomial (Polynomial ℚ)
abbrev L := LaurentPolynomial R

noncomputable def xR : R := Polynomial.C Polynomial.X
noncomputable def yR : R := Polynomial.X

noncomputable def pL : L := LaurentPolynomial.C xR * LaurentPolynomial.T 1
noncomputable def rL : L := LaurentPolynomial.T 1
noncomputable def qL : L := LaurentPolynomial.C (xR * yR - 1) * LaurentPolynomial.T (-1)
noncomputable def sL : L := LaurentPolynomial.C yR * LaurentPolynomial.T (-1)

lemma det_L : pL * sL - qL * rL = 1 := by
  have h1 : pL * sL = LaurentPolynomial.C (xR * yR) := by
    calc
      pL * sL = LaurentPolynomial.C xR * LaurentPolynomial.C yR *
          (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
        simp only [pL, sL]; ring
      _ = LaurentPolynomial.C (xR * yR) * LaurentPolynomial.T (1 + (-1)) := by
        rw [← map_mul, ← LaurentPolynomial.T_add]
      _ = LaurentPolynomial.C (xR * yR) := by
        simp [LaurentPolynomial.T_zero]
  have h2 : qL * rL = LaurentPolynomial.C (xR * yR - 1) := by
    calc
      qL * rL = LaurentPolynomial.C (xR * yR - 1) *
          (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by
        simp only [qL, rL]; ring
      _ = LaurentPolynomial.C (xR * yR - 1) * LaurentPolynomial.T (-1 + 1) := by
        rw [← LaurentPolynomial.T_add]
      _ = LaurentPolynomial.C (xR * yR - 1) := by
        simp [LaurentPolynomial.T_zero]
  have hsub : LaurentPolynomial.C (xR * yR) - LaurentPolynomial.C (xR * yR - 1) = 1 := by
    apply LaurentPolynomial.ext
    intro k
    change (LaurentPolynomial.C (xR * yR)).coeff k - (LaurentPolynomial.C (xR * yR - 1)).coeff k =
      (1 : L).coeff k
    rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply, LaurentPolynomial.C_apply,
      LaurentPolynomial.C_apply]
    split_ifs <;> ring
  rw [h1, h2, hsub]

noncomputable def B_sub : Subring L :=
  Subring.closure {pL, qL, rL, sL}

def B : Type := B_sub

noncomputable instance : CommRing B := inferInstanceAs (CommRing B_sub)

noncomputable def B_val : B →+* L := B_sub.subtype

lemma B_val_inj : Function.Injective B_val := Subtype.val_injective

noncomputable def L_nonneg : Subring L where
  carrier := {f : L | ∀ n : ℤ, n < 0 → f.coeff n = 0}
  mul_mem' := by
    intro f g hf hg n hn
    change (f * g).coeff n = 0
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with hab
    · have hlt : a < 0 ∨ b < 0 := by omega
      rcases hlt with ha0 | hb0
      · rw [hf a ha0, zero_mul]
      · rw [hg b hb0, mul_zero]
    · rfl
  one_mem' := by
    intro n hn
    change (1 : L).coeff n = 0
    rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply, if_neg hn.ne]
  add_mem' := by
    intro f g hf hg n hn
    change (f.coeff + g.coeff) n = 0
    rw [Finsupp.add_apply, hf n hn, hg n hn, add_zero]
  zero_mem' := by
    intro n _
    change (0 : L).coeff n = 0
    simp
  neg_mem' := by
    intro f hf n hn
    change (-f.coeff) n = 0
    rw [Finsupp.neg_apply, hf n hn, neg_zero]

noncomputable def A : Subring B :=
  L_nonneg.comap B_val

noncomputable def pB : B := (⟨pL, Subring.subset_closure (by simp)⟩ : B_sub)
noncomputable def qB : B := (⟨qL, Subring.subset_closure (by simp)⟩ : B_sub)
noncomputable def rB : B := (⟨rL, Subring.subset_closure (by simp)⟩ : B_sub)
noncomputable def sB : B := (⟨sL, Subring.subset_closure (by simp)⟩ : B_sub)

lemma det_B : pB * sB - qB * rB = 1 := by
  apply B_val_inj
  change pL * sL - qL * rL = 1
  exact det_L

lemma pB_mem_A : pB ∈ A := by
  intro n hn
  change pL.coeff n = 0
  rw [pL, ← LaurentPolynomial.single_eq_C_mul_T]
  change (Finsupp.single (1 : ℤ) xR) n = 0
  rw [Finsupp.single_apply, if_neg (by omega)]

lemma rB_mem_A : rB ∈ A := by
  intro n hn
  change rL.coeff n = 0
  rw [rL, LaurentPolynomial.T_apply, if_neg (by omega)]

private lemma C_mem_L_nonneg (c : R) : LaurentPolynomial.C c ∈ L_nonneg := by
  intro n hn
  rw [LaurentPolynomial.C_apply, if_neg hn.ne]

lemma pqB_mem_A : pB * qB ∈ A := by
  change (pL * qL) ∈ L_nonneg
  have h : pL * qL = LaurentPolynomial.C (xR * (xR * yR - 1)) := by
    calc
      pL * qL = LaurentPolynomial.C xR * LaurentPolynomial.C (xR * yR - 1) *
          (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
        simp only [pL, qL]; ring
      _ = LaurentPolynomial.C (xR * (xR * yR - 1)) * LaurentPolynomial.T (1 + (-1)) := by
        rw [← map_mul, ← LaurentPolynomial.T_add]
      _ = LaurentPolynomial.C (xR * (xR * yR - 1)) := by
        simp [LaurentPolynomial.T_zero]
  rw [h]
  exact C_mem_L_nonneg _

lemma psB_mem_A : pB * sB ∈ A := by
  change (pL * sL) ∈ L_nonneg
  have h : pL * sL = LaurentPolynomial.C (xR * yR) := by
    calc
      pL * sL = LaurentPolynomial.C xR * LaurentPolynomial.C yR *
          (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
        simp only [pL, sL]; ring
      _ = LaurentPolynomial.C (xR * yR) * LaurentPolynomial.T (1 + (-1)) := by
        rw [← map_mul, ← LaurentPolynomial.T_add]
      _ = LaurentPolynomial.C (xR * yR) := by
        simp [LaurentPolynomial.T_zero]
  rw [h]
  exact C_mem_L_nonneg _

lemma rqB_mem_A : rB * qB ∈ A := by
  change (rL * qL) ∈ L_nonneg
  have h : rL * qL = LaurentPolynomial.C (xR * yR - 1) := by
    calc
      rL * qL = LaurentPolynomial.C (xR * yR - 1) *
          (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by
        simp only [rL, qL]; ring
      _ = LaurentPolynomial.C (xR * yR - 1) * LaurentPolynomial.T (-1 + 1) := by
        rw [← LaurentPolynomial.T_add]
      _ = LaurentPolynomial.C (xR * yR - 1) := by
        simp [LaurentPolynomial.T_zero]
  rw [h]
  exact C_mem_L_nonneg _

lemma rsB_mem_A : rB * sB ∈ A := by
  change (rL * sL) ∈ L_nonneg
  have h : rL * sL = LaurentPolynomial.C yR := by
    calc
      rL * sL = LaurentPolynomial.C yR *
          (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by
        simp only [rL, sL]; ring
      _ = LaurentPolynomial.C yR * LaurentPolynomial.T (-1 + 1) := by
        rw [← LaurentPolynomial.T_add]
      _ = LaurentPolynomial.C yR := by
        simp [LaurentPolynomial.T_zero]
  rw [h]
  exact C_mem_L_nonneg _

noncomputable def pA : A := ⟨pB, pB_mem_A⟩
noncomputable def rA : A := ⟨rB, rB_mem_A⟩
noncomputable def pqA : A := ⟨pB * qB, pqB_mem_A⟩
noncomputable def psA : A := ⟨pB * sB, psB_mem_A⟩
noncomputable def rqA : A := ⟨rB * qB, rqB_mem_A⟩
noncomputable def rsA : A := ⟨rB * sB, rsB_mem_A⟩

lemma sB_not_mem_A : sB ∉ A := by
  intro hs
  have hneg : sL.coeff (-1) = 0 := hs (-1) (by omega)
  have hval : sL.coeff (-1) = yR := by
    rw [sL, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (-1 : ℤ) yR) (-1) = yR
    rw [Finsupp.single_apply, if_pos rfl]
  rw [hval] at hneg
  exact Polynomial.X_ne_zero hneg

private lemma isUnit_poly_Q {u v : Polynomial ℚ} (huv : u * v = 1) :
    ∃ q : ℚ, q ≠ 0 ∧ v = Polynomial.C q := by
  have hu : u ≠ 0 := by intro h; simp [h] at huv
  have hv : v ≠ 0 := by intro h; simp [h] at huv
  have hdeg : u.natDegree + v.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hu hv, huv, Polynomial.natDegree_one]
  have hvdeg : v.natDegree = 0 := by omega
  have hvC := Polynomial.eq_C_of_natDegree_eq_zero hvdeg
  refine ⟨v.coeff 0, ?_, hvC⟩
  intro hq
  rw [hvC, hq, map_zero, mul_zero] at huv
  exact one_ne_zero huv.symm

lemma isUnit_R {c c' : R} (hcc' : c * c' = 1) :
    ∃ q : ℚ, q ≠ 0 ∧ c' = Polynomial.C (Polynomial.C q) := by
  have hc : c ≠ 0 := by intro h; simp [h] at hcc'
  have hc' : c' ≠ 0 := by intro h; simp [h] at hcc'
  have hdeg : c.natDegree + c'.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hc hc', hcc', Polynomial.natDegree_one]
  have hcdeg : c.natDegree = 0 := by omega
  have hc'deg : c'.natDegree = 0 := by omega
  have hcC := Polynomial.eq_C_of_natDegree_eq_zero hcdeg
  have hc'C := Polynomial.eq_C_of_natDegree_eq_zero hc'deg
  have h0 : c.coeff 0 * c'.coeff 0 = 1 := by
    have hmul : Polynomial.C (c.coeff 0 * c'.coeff 0) = (1 : R) := by
      rw [map_mul, ← hcC, ← hc'C, hcc']
    simpa using congrArg (fun p : R => p.coeff 0) hmul
  rcases isUnit_poly_Q h0 with ⟨q, hq, hqeq⟩
  refine ⟨q, hq, ?_⟩
  rw [hc'C, hqeq]

lemma isUnit_laurent {f g : L} (hfg : f * g = 1) :
    ∃ (c c' : R) (d : ℤ),
      c * c' = 1 ∧ f = LaurentPolynomial.C c * LaurentPolynomial.T d ∧
        g = LaurentPolynomial.C c' * LaurentPolynomial.T (-d) := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hfg
  have hg0 : g ≠ 0 := by intro h; simp [h] at hfg
  have hf_coeff : f.coeff ≠ 0 := fun h => hf0 (LaurentPolynomial.ext fun k => by simp [h])
  have hg_coeff : g.coeff ≠ 0 := fun h => hg0 (LaurentPolynomial.ext fun k => by simp [h])
  have hfsup : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_coeff
  have hgsup : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg_coeff
  let mf := f.coeff.support.min' hfsup
  let Mf := f.coeff.support.max' hfsup
  let mg := g.coeff.support.min' hgsup
  let Mg := g.coeff.support.max' hgsup
  have hmin_coeff : (f * g).coeff (mf + mg) = f.coeff mf * g.coeff mg := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single mf]
    · rw [Finsupp.sum_eq_single mg]
      · simp
      · intro b hb hne
        split_ifs with hab
        · have hle_b : mg ≤ b := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hb)
          exfalso; exact hne (by omega)
        · rfl
      · intro _; simp
    · intro a ha hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      split_ifs with hab
      · have hle_a : mf ≤ a := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr ha)
        have hle_b : mg ≤ b := Finset.min'_le _ _ hb
        exfalso; exact hne (by omega)
      · rfl
    · intro _; simp
  have hmax_coeff : (f * g).coeff (Mf + Mg) = f.coeff Mf * g.coeff Mg := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single Mf]
    · rw [Finsupp.sum_eq_single Mg]
      · simp
      · intro b hb hne
        split_ifs with hab
        · have hle_b : b ≤ Mg := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hb)
          exfalso; exact hne (by omega)
        · rfl
      · intro _; simp
    · intro a ha hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      split_ifs with hab
      · have hle_a : a ≤ Mf := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr ha)
        have hle_b : b ≤ Mg := Finset.le_max' _ _ hb
        exfalso; exact hne (by omega)
      · rfl
    · intro _; simp
  have hmf_ne : f.coeff mf ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hfsup)
  have hmg_ne : g.coeff mg ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hgsup)
  have hMf_ne : f.coeff Mf ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hfsup)
  have hMg_ne : g.coeff Mg ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hgsup)
  have hmin_ne : (f * g).coeff (mf + mg) ≠ 0 := by
    rw [hmin_coeff]
    exact mul_ne_zero hmf_ne hmg_ne
  have hmax_ne : (f * g).coeff (Mf + Mg) ≠ 0 := by
    rw [hmax_coeff]
    exact mul_ne_zero hMf_ne hMg_ne
  have h1_coeff : ∀ k : ℤ, (1 : L).coeff k = if k = 0 then 1 else 0 := by
    intro k
    rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply]
  have hmin_eq : mf + mg = 0 := by
    by_contra hne
    apply hmin_ne
    rw [hfg, h1_coeff, if_neg hne]
  have hmax_eq : Mf + Mg = 0 := by
    by_contra hne
    apply hmax_ne
    rw [hfg, h1_coeff, if_neg hne]
  have hmf_le : mf ≤ Mf := Finset.min'_le _ _ (Finset.max'_mem _ hfsup)
  have hmg_le : mg ≤ Mg := Finset.min'_le _ _ (Finset.max'_mem _ hgsup)
  have hMf_eq : Mf = mf := by omega
  have hMg_eq : Mg = -mf := by omega
  have hmg_eq : mg = -mf := by omega
  have hf_eq : f = LaurentPolynomial.C (f.coeff mf) * LaurentPolynomial.T mf := by
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    refine LaurentPolynomial.ext fun k => ?_
    change f.coeff k = (Finsupp.single mf (f.coeff mf)) k
    rw [Finsupp.single_apply]
    by_cases hk : k = mf
    · rw [if_pos hk.symm, hk]
    · rw [if_neg (Ne.symm hk)]
      by_contra hne
      have hmem : k ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
      have h1 : mf ≤ k := Finset.min'_le _ _ hmem
      have h2 : k ≤ Mf := Finset.le_max' _ _ hmem
      omega
  have hg_eq : g = LaurentPolynomial.C (g.coeff (-mf)) * LaurentPolynomial.T (-mf) := by
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    refine LaurentPolynomial.ext fun k => ?_
    change g.coeff k = (Finsupp.single (-mf) (g.coeff (-mf))) k
    rw [Finsupp.single_apply]
    by_cases hk : k = -mf
    · rw [if_pos hk.symm, hk]
    · rw [if_neg (Ne.symm hk)]
      by_contra hne
      have hmem : k ∈ g.coeff.support := Finsupp.mem_support_iff.mpr hne
      have h1 : mg ≤ k := Finset.min'_le _ _ hmem
      have h2 : k ≤ Mg := Finset.le_max' _ _ hmem
      omega
  refine ⟨f.coeff mf, g.coeff (-mf), mf, ?_, hf_eq, hg_eq⟩
  have h0 : (f * g).coeff 0 = f.coeff mf * g.coeff (-mf) := by
    calc
      (f * g).coeff 0 = (f * g).coeff (mf + mg) := by rw [hmin_eq]
      _ = f.coeff mf * g.coeff mg := hmin_coeff
      _ = f.coeff mf * g.coeff (-mf) := by rw [hmg_eq]
  rw [← h0, hfg, h1_coeff, if_pos rfl]

noncomputable def Q_nonneg : Subring (LaurentPolynomial ℚ) where
  carrier := {f : LaurentPolynomial ℚ | ∀ k : ℤ, k < 0 → f.coeff k = 0}
  mul_mem' := by
    intro f g hf hg k hk
    change (f * g).coeff k = 0
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with hab
    · have hlt : a < 0 ∨ b < 0 := by omega
      rcases hlt with ha0 | hb0
      · rw [hf a ha0, zero_mul]
      · rw [hg b hb0, mul_zero]
    · rfl
  one_mem' := by
    intro k hk
    change (1 : LaurentPolynomial ℚ).coeff k = 0
    rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply, if_neg hk.ne]
  add_mem' := by
    intro f g hf hg k hk
    change (f.coeff + g.coeff) k = 0
    rw [Finsupp.add_apply, hf k hk, hg k hk, add_zero]
  zero_mem' := by
    intro k _
    change (0 : LaurentPolynomial ℚ).coeff k = 0
    simp
  neg_mem' := by
    intro f hf k hk
    change (-f.coeff) k = 0
    rw [Finsupp.neg_apply, hf k hk, neg_zero]

noncomputable def psi_x : Polynomial ℚ →+* LaurentPolynomial ℚ :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

noncomputable def psi_R : R →+* LaurentPolynomial ℚ :=
  Polynomial.eval₂RingHom psi_x (LaurentPolynomial.T 1)

noncomputable def psi : L →+* LaurentPolynomial ℚ :=
  LaurentPolynomial.eval₂ psi_R (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit

private lemma psi_C (c : R) : psi (LaurentPolynomial.C c) = psi_R c :=
  LaurentPolynomial.eval₂_C psi_R (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit c

private lemma psi_T_nat (k : ℕ) : psi (LaurentPolynomial.T (k : ℤ)) = LaurentPolynomial.T (k : ℤ) := by
  have h := LaurentPolynomial.eval₂_T_n psi_R (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit k
  change psi (LaurentPolynomial.T (k : ℤ)) = (LaurentPolynomial.T (R := ℚ) 1) ^ k at h
  rw [h]
  clear h
  induction k with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← LaurentPolynomial.T_add, Nat.cast_add, Nat.cast_one]

private lemma psi_T_neg_nat (k : ℕ) :
    psi (LaurentPolynomial.T (-(k : ℤ))) = LaurentPolynomial.T (-(k : ℤ)) := by
  let u : (LaurentPolynomial ℚ)ˣ := (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit
  have h := LaurentPolynomial.eval₂_T_neg_n psi_R u k
  have hinv : ((u⁻¹ : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) = LaurentPolynomial.T (-1) := by
    apply (LaurentPolynomial.isUnit_T (R := ℚ) 1).mul_left_cancel
    change (u : LaurentPolynomial ℚ) * ((u⁻¹ : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) =
      LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, ← LaurentPolynomial.T_add]
    simp [LaurentPolynomial.T_zero]
  change psi (LaurentPolynomial.T (-(k : ℤ))) =
      ((u⁻¹ : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) ^ k at h
  rw [h, hinv]
  clear h
  induction k with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← LaurentPolynomial.T_add]
    congr 1; omega

private lemma psi_T1 : psi (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 :=
  psi_T_nat 1

private lemma psi_Tneg1 : psi (LaurentPolynomial.T (-1)) = LaurentPolynomial.T (-1) :=
  psi_T_neg_nat 1

lemma psi_B_mem_Q_nonneg {z : L} (hz : z ∈ B_sub) : psi z ∈ Q_nonneg := by
  have hle : B_sub ≤ Q_nonneg.comap psi := by
    refine Subring.closure_le.mpr ?_
    intro w hw
    change psi w ∈ Q_nonneg
    have hpsi_xR : psi_R xR = LaurentPolynomial.T (-1) := by
      simp [psi_R, xR, psi_x]
    have hpsi_yR : psi_R yR = LaurentPolynomial.T 1 := by
      simp [psi_R, yR]
    rcases hw with rfl | rfl | rfl | rfl
    · have hp : psi pL = 1 := by
        rw [pL, map_mul, psi_C, hpsi_xR, psi_T1, ← LaurentPolynomial.T_add]
        simp [LaurentPolynomial.T_zero]
      rw [hp]
      exact Q_nonneg.one_mem
    · have hq : psi qL = 0 := by
        rw [qL, map_mul, psi_C, map_sub, map_mul, map_one, hpsi_xR, hpsi_yR,
          ← LaurentPolynomial.T_add]
        simp [LaurentPolynomial.T_zero]
      rw [hq]
      exact Q_nonneg.zero_mem
    · have hr : psi rL = LaurentPolynomial.T 1 := by
        rw [rL]
        exact psi_T1
      rw [hr]
      intro k hk
      rw [LaurentPolynomial.T_apply, if_neg (by omega)]
    · have hs : psi sL = 1 := by
        rw [sL, map_mul, psi_C, hpsi_yR, psi_Tneg1, ← LaurentPolynomial.T_add]
        simp [LaurentPolynomial.T_zero]
      rw [hs]
      exact Q_nonneg.one_mem
  exact hle hz

lemma A_reflects_units (a : A) (ha : IsUnit (a : B)) : IsUnit a := by
  rcases ha with ⟨u, hu⟩
  let b : B := u⁻¹.val
  have hab : (a : B) * b = 1 := by
    change (a : B) * u⁻¹.val = 1
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have habL : B_val (a : B) * B_val b = 1 := by
    rw [← map_mul, hab, map_one]
  rcases isUnit_laurent habL with ⟨c, c', d, hcc', haL, hbL⟩
  have hd_nonneg : 0 ≤ d := by
    by_contra hlt
    push Not at hlt
    have hcoeff : (B_val (a : B)).coeff d = 0 := a.2 d hlt
    rw [haL, ← LaurentPolynomial.single_eq_C_mul_T] at hcoeff
    change (Finsupp.single d c) d = 0 at hcoeff
    rw [Finsupp.single_apply, if_pos rfl] at hcoeff
    rw [hcoeff, zero_mul] at hcc'
    exact one_ne_zero hcc'.symm
  rcases isUnit_R hcc' with ⟨q, hq, hc'⟩
  have hd_nonpos : d ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hneg : -d < 0 := by omega
    have hmem : psi (B_val b) ∈ Q_nonneg := psi_B_mem_Q_nonneg b.2
    have hcoeff : (psi (B_val b)).coeff (-d) = 0 := hmem (-d) hneg
    have hpsib : psi (B_val b) = LaurentPolynomial.C q * LaurentPolynomial.T (-d) := by
      rw [hbL, map_mul, psi_C, hc']
      have hpsi_c' : psi_R (Polynomial.C (Polynomial.C q)) = LaurentPolynomial.C q := by
        simp [psi_R, psi_x]
      rw [hpsi_c']
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd_nonneg
      rw [psi_T_neg_nat k]
    rw [hpsib, ← LaurentPolynomial.single_eq_C_mul_T] at hcoeff
    change (Finsupp.single (-d) q) (-d) = 0 at hcoeff
    rw [Finsupp.single_apply, if_pos rfl] at hcoeff
    exact hq hcoeff
  have hd0 : d = 0 := le_antisymm hd_nonpos hd_nonneg
  have hbA : b ∈ A := by
    change B_val b ∈ L_nonneg
    rw [hbL, hd0, neg_zero, LaurentPolynomial.T_zero, mul_one]
    exact C_mem_L_nonneg c'
  refine ⟨⟨a, ⟨b, hbA⟩, Subtype.ext hab, Subtype.ext (by rw [mul_comm]; exact hab)⟩, rfl⟩

abbrev F : Type := ℕ →₀ A

noncomputable def phi : F →ₗ[A] F :=
  Finsupp.lift F A ℕ fun n =>
    if n = 0 then
      Finsupp.single 0 pA + Finsupp.single 1 rA
    else if n % 2 = 1 then
      let k := n / 2
      Finsupp.single (2 * k) pqA + Finsupp.single (2 * k + 1) psA +
        Finsupp.single (2 * k + 2) pqA + Finsupp.single (2 * k + 3) rqA
    else
      let k := (n - 2) / 2
      Finsupp.single (2 * k) rqA + Finsupp.single (2 * k + 1) rsA +
        Finsupp.single (2 * k + 2) psA + Finsupp.single (2 * k + 3) rsA

abbrev FB : Type := ℕ →₀ B

noncomputable def D1 : FB →ₗ[B] FB :=
  Finsupp.lift FB B ℕ fun n =>
    let k := n / 2
    if n % 2 = 0 then
      Finsupp.single (2 * k) pB + Finsupp.single (2 * k + 1) rB
    else
      Finsupp.single (2 * k) qB + Finsupp.single (2 * k + 1) sB

noncomputable def D1_inv : FB →ₗ[B] FB :=
  Finsupp.lift FB B ℕ fun n =>
    let k := n / 2
    if n % 2 = 0 then
      Finsupp.single (2 * k) sB + Finsupp.single (2 * k + 1) (-rB)
    else
      Finsupp.single (2 * k) (-qB) + Finsupp.single (2 * k + 1) pB

noncomputable def D2 : FB →ₗ[B] FB :=
  Finsupp.lift FB B ℕ fun n =>
    if n = 0 then
      Finsupp.single 0 1
    else if n % 2 = 1 then
      let k := n / 2
      Finsupp.single (2 * k + 1) pB + Finsupp.single (2 * k + 2) qB
    else
      let k := (n - 2) / 2
      Finsupp.single (2 * k + 1) rB + Finsupp.single (2 * k + 2) sB

noncomputable def D2_inv : FB →ₗ[B] FB :=
  Finsupp.lift FB B ℕ fun n =>
    if n = 0 then
      Finsupp.single 0 1
    else if n % 2 = 1 then
      let k := n / 2
      Finsupp.single (2 * k + 1) sB + Finsupp.single (2 * k + 2) (-qB)
    else
      let k := (n - 2) / 2
      Finsupp.single (2 * k + 1) (-rB) + Finsupp.single (2 * k + 2) pB

private lemma lift_single_one {M R X : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : X → M) (x : X) : Finsupp.lift M R X f (Finsupp.single x 1) = f x := by
  simp

private lemma lift_single_coeff {M R X : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (f : X → M) (x : X) (r : R) : Finsupp.lift M R X f (Finsupp.single x r) = r • f x := by
  have h : Finsupp.single x r = r • Finsupp.single x (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, lift_single_one]

private lemma D1_even (k : ℕ) :
    D1 (Finsupp.single (2 * k) 1) = Finsupp.single (2 * k) pB + Finsupp.single (2 * k + 1) rB := by
  rw [D1, lift_single_one, if_pos (by omega)]
  have h : 2 * k / 2 = k := by omega
  rw [h]

private lemma D1_odd (k : ℕ) :
    D1 (Finsupp.single (2 * k + 1) 1) = Finsupp.single (2 * k) qB + Finsupp.single (2 * k + 1) sB := by
  rw [D1, lift_single_one, if_neg (by omega)]
  have h : (2 * k + 1) / 2 = k := by omega
  rw [h]

private lemma D1_inv_even (k : ℕ) :
    D1_inv (Finsupp.single (2 * k) 1) = Finsupp.single (2 * k) sB + Finsupp.single (2 * k + 1) (-rB) := by
  rw [D1_inv, lift_single_one, if_pos (by omega)]
  have h : 2 * k / 2 = k := by omega
  rw [h]

private lemma D1_inv_odd (k : ℕ) :
    D1_inv (Finsupp.single (2 * k + 1) 1) = Finsupp.single (2 * k) (-qB) + Finsupp.single (2 * k + 1) pB := by
  rw [D1_inv, lift_single_one, if_neg (by omega)]
  have h : (2 * k + 1) / 2 = k := by omega
  rw [h]

private lemma D2_zero : D2 (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [D2, lift_single_one, if_pos rfl]

private lemma D2_odd (k : ℕ) :
    D2 (Finsupp.single (2 * k + 1) 1) =
      Finsupp.single (2 * k + 1) pB + Finsupp.single (2 * k + 2) qB := by
  rw [D2, lift_single_one, if_neg (by omega), if_pos (by omega)]
  have h : (2 * k + 1) / 2 = k := by omega
  rw [h]

private lemma D2_even (k : ℕ) :
    D2 (Finsupp.single (2 * k + 2) 1) =
      Finsupp.single (2 * k + 1) rB + Finsupp.single (2 * k + 2) sB := by
  rw [D2, lift_single_one, if_neg (by omega), if_neg (by omega)]
  have h : (2 * k + 2 - 2) / 2 = k := by omega
  rw [h]

private lemma D2_inv_zero : D2_inv (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [D2_inv, lift_single_one, if_pos rfl]

private lemma D2_inv_odd (k : ℕ) :
    D2_inv (Finsupp.single (2 * k + 1) 1) =
      Finsupp.single (2 * k + 1) sB + Finsupp.single (2 * k + 2) (-qB) := by
  rw [D2_inv, lift_single_one, if_neg (by omega), if_pos (by omega)]
  have h : (2 * k + 1) / 2 = k := by omega
  rw [h]

private lemma D2_inv_even (k : ℕ) :
    D2_inv (Finsupp.single (2 * k + 2) 1) =
      Finsupp.single (2 * k + 1) (-rB) + Finsupp.single (2 * k + 2) pB := by
  rw [D2_inv, lift_single_one, if_neg (by omega), if_neg (by omega)]
  have h : (2 * k + 2 - 2) / 2 = k := by omega
  rw [h]

private lemma map_pair_single (M : FB →ₗ[B] FB) (a b : ℕ) (x y : B) :
    M (Finsupp.single a x + Finsupp.single b y) =
      x • M (Finsupp.single a 1) + y • M (Finsupp.single b 1) := by
  have ha : Finsupp.single a x = x • Finsupp.single a (1 : B) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hb : Finsupp.single b y = y • Finsupp.single b (1 : B) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [ha, hb, map_add, map_smul, map_smul]

lemma D1_comp_D1_inv : D1.comp D1_inv = LinearMap.id := by
  refine Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_
  dsimp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [D1_inv_even, map_pair_single, D1_even, D1_odd]
    ext i
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs with h1 h2
    · omega
    · linear_combination det_B
    · ring
    · ring
  · rw [D1_inv_odd, map_pair_single, D1_even, D1_odd]
    ext i
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs with h1 h2
    · omega
    · ring
    · linear_combination det_B
    · ring

lemma D1_inv_comp_D1 : D1_inv.comp D1 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_
  dsimp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [D1_even, map_pair_single, D1_inv_even, D1_inv_odd]
    ext i
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs with h1 h2
    · omega
    · linear_combination det_B
    · ring
    · ring
  · rw [D1_odd, map_pair_single, D1_inv_even, D1_inv_odd]
    ext i
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs with h1 h2
    · omega
    · ring
    · linear_combination det_B
    · ring

lemma D2_comp_D2_inv : D2.comp D2_inv = LinearMap.id := by
  refine Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_
  dsimp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
  cases n with
  | zero => rw [D2_inv_zero, D2_zero]
  | succ m =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · change D2 (D2_inv (Finsupp.single (2 * k + 1) 1)) = Finsupp.single (2 * k + 1) 1
      rw [D2_inv_odd, map_pair_single, D2_odd, D2_even]
      ext i
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with h1 h2
      · omega
      · linear_combination det_B
      · ring
      · ring
    · change D2 (D2_inv (Finsupp.single (2 * k + 2) 1)) = Finsupp.single (2 * k + 2) 1
      rw [D2_inv_even, map_pair_single, D2_odd, D2_even]
      ext i
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with h1 h2
      · omega
      · ring
      · linear_combination det_B
      · ring

lemma D2_inv_comp_D2 : D2_inv.comp D2 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_
  dsimp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
  cases n with
  | zero => rw [D2_zero, D2_inv_zero]
  | succ m =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · change D2_inv (D2 (Finsupp.single (2 * k + 1) 1)) = Finsupp.single (2 * k + 1) 1
      rw [D2_odd, map_pair_single, D2_inv_odd, D2_inv_even]
      ext i
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with h1 h2
      · omega
      · linear_combination det_B
      · ring
      · ring
    · change D2_inv (D2 (Finsupp.single (2 * k + 2) 1)) = Finsupp.single (2 * k + 2) 1
      rw [D2_even, map_pair_single, D2_inv_odd, D2_inv_even]
      ext i
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with h1 h2
      · omega
      · ring
      · linear_combination det_B
      · ring

noncomputable def eEquiv : B ⊗[A] F ≃ₗ[B] FB :=
  TensorProduct.finsuppScalarRight A B B ℕ

private lemma eEquiv_tmul_single (n : ℕ) (a : A) :
    eEquiv ((1 : B) ⊗ₜ[A] Finsupp.single n a) = Finsupp.single n (a : B) := by
  ext i
  rw [eEquiv, TensorProduct.finsuppScalarRight_apply_tmul_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs
  · exact (Algebra.smul_def a (1 : B)).trans (mul_one _)
  · exact zero_smul A (1 : B)

lemma eEquiv_comp_baseChange :
    eEquiv.toLinearMap.comp (phi.baseChange B) = (D1.comp D2).comp eEquiv.toLinearMap := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [LinearMap.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]
  | tmul b x =>
    have hsmul : b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul]
    congr 1
    clear hsmul
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
      rw [hu, hv]
    | single n a =>
      have hsmulA : (1 : B) ⊗ₜ[A] Finsupp.single n a =
          (a : B) • ((1 : B) ⊗ₜ[A] Finsupp.single n (1 : A)) := by
        have hsingle : Finsupp.single n a = a • Finsupp.single n (1 : A) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsingle, TensorProduct.tmul_smul, ← algebraMap_smul B a]
        rfl
      rw [hsmulA, map_smul, map_smul]
      congr 1
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [LinearMap.baseChange_tmul, eEquiv_tmul_single, OneMemClass.coe_one]
      change eEquiv ((1 : B) ⊗ₜ[A] phi (Finsupp.single n 1)) = D1 (D2 (Finsupp.single n 1))
      rw [phi, lift_single_one]
      cases n with
      | zero =>
        rw [if_pos rfl, D2_zero, D1_even 0]
        simp only [mul_zero, zero_add, TensorProduct.tmul_add, map_add, eEquiv_tmul_single]
        rfl
      | succ m =>
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · rw [if_neg (by omega), if_pos (by omega)]
          have hd : (2 * k + 1) / 2 = k := by omega
          have hr0 : 2 * k + 2 = 2 * (k + 1) := by omega
          rw [hd, D2_odd, map_pair_single, D1_odd k, hr0, D1_even (k + 1)]
          simp only [TensorProduct.tmul_add, map_add, eEquiv_tmul_single, smul_add,
            Finsupp.smul_single, smul_eq_mul]
          have hr1 : 2 * (k + 1) = 2 * k + 2 := by omega
          have hr2 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
          rw [hr1, hr2, mul_comm qB pB, mul_comm qB rB]
          change Finsupp.single (2 * k) (pB * qB) + Finsupp.single (2 * k + 1) (pB * sB) +
              Finsupp.single (2 * k + 2) (pB * qB) + Finsupp.single (2 * k + 3) (rB * qB) =
            (Finsupp.single (2 * k) (pB * qB) + Finsupp.single (2 * k + 1) (pB * sB)) +
              (Finsupp.single (2 * k + 2) (pB * qB) + Finsupp.single (2 * k + 3) (rB * qB))
          abel
        · have hm : 2 * k + 1 + 1 = 2 * k + 2 := by omega
          rw [hm, if_neg (by omega), if_neg (by omega)]
          have hd : (2 * k + 2 - 2) / 2 = k := by omega
          have hr0 : 2 * k + 2 = 2 * (k + 1) := by omega
          rw [hd, D2_even, map_pair_single, D1_odd k, hr0, D1_even (k + 1)]
          simp only [TensorProduct.tmul_add, map_add, eEquiv_tmul_single, smul_add,
            Finsupp.smul_single, smul_eq_mul]
          have hr1 : 2 * (k + 1) = 2 * k + 2 := by omega
          have hr2 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
          rw [hr1, hr2, mul_comm sB pB, mul_comm sB rB]
          change Finsupp.single (2 * k) (rB * qB) + Finsupp.single (2 * k + 1) (rB * sB) +
              Finsupp.single (2 * k + 2) (pB * sB) + Finsupp.single (2 * k + 3) (rB * sB) =
            (Finsupp.single (2 * k) (rB * qB) + Finsupp.single (2 * k + 1) (rB * sB)) +
              (Finsupp.single (2 * k + 2) (pB * sB) + Finsupp.single (2 * k + 3) (rB * sB))
          abel

lemma baseChange_bijective : Function.Bijective (phi.baseChange B) := by
  let inv : B ⊗[A] F →ₗ[B] B ⊗[A] F :=
    eEquiv.symm.toLinearMap.comp ((D2_inv.comp D1_inv).comp eEquiv.toLinearMap)
  rw [Function.bijective_iff_has_inverse]
  refine ⟨inv, ?_, ?_⟩
  · intro z
    apply eEquiv.injective
    have h1 := DFunLike.congr_fun eEquiv_comp_baseChange z
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, inv] at h1 ⊢
    rw [eEquiv.apply_symm_apply]
    change (D2_inv (D1_inv (eEquiv ((phi.baseChange B) z)))) = eEquiv z
    rw [h1]
    have hd1 : D1_inv (D1 (D2 (eEquiv z))) = D2 (eEquiv z) :=
      DFunLike.congr_fun D1_inv_comp_D1 (D2 (eEquiv z))
    have hd2 : D2_inv (D2 (eEquiv z)) = eEquiv z :=
      DFunLike.congr_fun D2_inv_comp_D2 (eEquiv z)
    rw [hd1, hd2]
  · intro z
    have hcomp : (eEquiv.toLinearMap.comp (phi.baseChange B)).comp inv =
        eEquiv.toLinearMap := by
      rw [eEquiv_comp_baseChange]
      apply LinearMap.ext
      intro w
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, inv]
      rw [eEquiv.apply_symm_apply]
      have hd2 : D2 (D2_inv (D1_inv (eEquiv w))) = D1_inv (eEquiv w) :=
        DFunLike.congr_fun D2_comp_D2_inv (D1_inv (eEquiv w))
      have hd1 : D1 (D1_inv (eEquiv w)) = eEquiv w :=
        DFunLike.congr_fun D1_comp_D1_inv (eEquiv w)
      rw [hd2, hd1]
    apply eEquiv.injective
    exact DFunLike.congr_fun hcomp z

lemma phi_not_bijective : ¬ Function.Bijective phi := by
  intro hbij
  rcases hbij.2 (Finsupp.single 0 1) with ⟨x, hx⟩
  have hbc : (phi.baseChange B) ((1 : B) ⊗ₜ[A] x) = (1 : B) ⊗ₜ[A] Finsupp.single 0 (1 : A) := by
    rw [LinearMap.baseChange_tmul, hx]
  have he := congrArg eEquiv hbc
  have hcomp := DFunLike.congr_fun eEquiv_comp_baseChange ((1 : B) ⊗ₜ[A] x)
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcomp
  rw [he, eEquiv_tmul_single, OneMemClass.coe_one] at hcomp
  have hinv := congrArg (fun u : FB => D2_inv (D1_inv u)) hcomp
  have hd1 : D1_inv (D1 (D2 (eEquiv ((1 : B) ⊗ₜ[A] x)))) = D2 (eEquiv ((1 : B) ⊗ₜ[A] x)) :=
    DFunLike.congr_fun D1_inv_comp_D1 (D2 (eEquiv ((1 : B) ⊗ₜ[A] x)))
  have hd2 : D2_inv (D2 (eEquiv ((1 : B) ⊗ₜ[A] x))) = eEquiv ((1 : B) ⊗ₜ[A] x) :=
    DFunLike.congr_fun D2_inv_comp_D2 (eEquiv ((1 : B) ⊗ₜ[A] x))
  rw [hd1, hd2] at hinv
  have heval := congrArg (fun u : FB => u 0) hinv
  have hlhs : (eEquiv ((1 : B) ⊗ₜ[A] x)) 0 = (x 0 : B) := by
    rw [eEquiv, TensorProduct.finsuppScalarRight_apply_tmul_apply]
    exact (Algebra.smul_def (x 0) (1 : B)).trans (mul_one _)
  have hrhs : (D2_inv (D1_inv (Finsupp.single 0 (1 : B)))) 0 = sB := by
    rw [D1_inv_even 0, mul_zero, zero_add, map_pair_single, D2_inv_zero, D2_inv_odd 0]
    simp only [mul_zero, zero_add, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    norm_num
  rw [hlhs, hrhs] at heval
  exact sB_not_mem_A (heval ▸ (x 0).2)

end MO281218

theorem OMA.solution : type_of% @OMA.S_mo_281218.main := by
  refine ⟨MO281218.B, inferInstance, MO281218.A, MO281218.A_reflects_units,
    MO281218.F, inferInstance, inferInstance, inferInstance,
    MO281218.phi, MO281218.baseChange_bijective, MO281218.phi_not_bijective⟩
