import OMAStatements.S_mo_144496


namespace OMA.X_mo_144496

open Matrix

abbrev G2 := Matrix.GeneralLinearGroup (Fin 2) ℤ

/-- upper shear by `2n` -/
def tau0 : Multiplicative ℤ →* G2 where
  toFun n := ⟨!![1, 2 * Multiplicative.toAdd n; 0, 1], !![1, -2 * Multiplicative.toAdd n; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- lower shear by `2n` -/
def tau1 : Multiplicative ℤ →* G2 where
  toFun n := ⟨!![1, 0; 2 * Multiplicative.toAdd n, 1], !![1, 0; -2 * Multiplicative.toAdd n, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

def tau : Fin 2 → (Multiplicative ℤ →* G2) := ![tau0, tau1]

def piP : G2 →* Equiv.Perm (Fin 2 → ℤ) where
  toFun g := ⟨fun v => g.val *ᵥ v, fun v => (g⁻¹).val *ᵥ v,
    fun v => by
      show (g⁻¹).val *ᵥ (g.val *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec],
    fun v => by
      show g.val *ᵥ ((g⁻¹).val *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]⟩
  map_one' := by ext v i; simp
  map_mul' a b := by
    refine Equiv.ext fun v => ?_
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, Units.val_mul,
      Matrix.mulVec_mulVec]

def gen : Fin 2 → G2 := fun i => tau i (Multiplicative.ofAdd 1)

def sigma : FreeGroup (Fin 2) →* G2 := FreeGroup.lift gen

def fpp (i : Fin 2) : FreeGroup Unit →* Equiv.Perm (Fin 2 → ℤ) :=
  (piP.comp (tau i)).comp FreeGroup.mulEquivIntOfUnique.toMonoidHom

def XX : Fin 2 → Set (Fin 2 → ℤ) := ![{v | |v 1| < |v 0|}, {v | |v 0| < |v 1|}]

theorem act0 (n : ℤ) (v : Fin 2 → ℤ) :
    piP (tau 0 (Multiplicative.ofAdd n)) v = ![v 0 + 2 * n * v 1, v 1] := by
  ext i; fin_cases i <;> simp [piP, tau, tau0] <;> ring

theorem act1 (n : ℤ) (v : Fin 2 → ℤ) :
    piP (tau 1 (Multiplicative.ofAdd n)) v = ![v 0, v 1 + 2 * n * v 0] := by
  ext i; fin_cases i <;> simp [piP, tau, tau1] <;> ring

theorem key_ineq (a b n : ℤ) (hn : n ≠ 0) (h : |a| < |b|) : |b| < |a + 2 * n * b| := by
  have h1 : 1 ≤ |n| := Int.one_le_abs hn
  have h2 : |2 * n * b| = 2 * |n| * |b| := by rw [abs_mul, abs_mul]; norm_num
  have h3 : |2 * n * b| - |a| ≤ |a + 2 * n * b| := by
    have := abs_sub_abs_le_abs_sub (2 * n * b) (-a)
    simp only [sub_neg_eq_add, abs_neg] at this
    rw [add_comm] at this
    linarith
  have h4 : 0 ≤ |b| := abs_nonneg b
  nlinarith

theorem sigma_inj : Function.Injective sigma := by
  have hcomp : piP.comp sigma =
      (Monoid.CoprodI.lift fpp).comp (@freeGroupEquivCoprodI (Fin 2)).toMonoidHom := by
    ext i
    simp [sigma, fpp, gen, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  have hinj : Function.Injective (piP.comp sigma) := by
    rw [hcomp, MonoidHom.coe_comp]
    refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
    refine Monoid.CoprodI.lift_injective_of_ping_pong fpp ?_ XX ?_ ?_ ?_
    · right
      refine ⟨0, ?_⟩
      rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
      exact Cardinal.natCast_le_aleph0
    · intro i
      fin_cases i
      · exact ⟨![1, 0], by simp [XX]⟩
      · exact ⟨![0, 1], by simp [XX]⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · show Disjoint (XX 0) (XX 1)
        rw [Set.disjoint_left]; intro v h1 h2; simp [XX] at h1 h2; linarith
      · show Disjoint (XX 1) (XX 0)
        rw [Set.disjoint_left]; intro v h1 h2; simp [XX] at h1 h2; linarith
      · exact absurd rfl hij
    · intro i j hij h hh
      set n : ℤ := Multiplicative.toAdd (FreeGroup.mulEquivIntOfUnique h) with hn
      have hn0 : n ≠ 0 := by
        intro h0
        apply hh
        apply FreeGroup.mulEquivIntOfUnique.injective
        rw [map_one]
        change FreeGroup.mulEquivIntOfUnique h = Multiplicative.ofAdd 0
        rw [← h0]; rfl
      have hf : fpp i h = piP (tau i (Multiplicative.ofAdd n)) := rfl
      rintro _ ⟨v, hv, rfl⟩
      rw [hf]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [XX] at hv ⊢
        change |v 0| < |v 1| at hv
        change piP (tau 0 (Multiplicative.ofAdd n)) v ∈ {v : Fin 2 → ℤ | |v 1| < |v 0|}
        rw [act0]
        simpa using key_ineq (v 0) (v 1) n hn0 hv
      · simp only [XX] at hv ⊢
        change |v 1| < |v 0| at hv
        change piP (tau 1 (Multiplicative.ofAdd n)) v ∈ {v : Fin 2 → ℤ | |v 0| < |v 1|}
        rw [act1]
        simpa using key_ineq (v 1) (v 0) n hn0 hv
      · exact absurd rfl hij
  rw [MonoidHom.coe_comp] at hinj
  exact Function.Injective.of_comp hinj


abbrev G4 := Matrix.GeneralLinearGroup (Fin 4) ℤ
abbrev F2 := FreeGroup (Fin 2)

def RA : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ ≃ₐ[ℤ] Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.reindexAlgEquiv ℤ ℤ (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)

def blk (p : G2 × G2) : G4 :=
  ⟨RA (Matrix.fromBlocks p.1.val 0 0 p.2.val), RA (Matrix.fromBlocks (p.1⁻¹).val 0 0 (p.2⁻¹).val),
    by rw [← map_mul, Matrix.fromBlocks_multiply]; simp,
    by rw [← map_mul, Matrix.fromBlocks_multiply]; simp⟩

def blkHom : G2 × G2 →* G4 where
  toFun := blk
  map_one' := by ext1; simp [blk]
  map_mul' p q := by
    ext1
    simp only [blk, Units.val_mul, Prod.fst_mul, Prod.snd_mul]
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp

theorem blkHom_inj : Function.Injective blkHom := by
  intro p q h
  have h1 := congrArg Units.val h
  change RA (Matrix.fromBlocks p.1.val 0 0 p.2.val) = RA (Matrix.fromBlocks q.1.val 0 0 q.2.val) at h1
  have h2 := RA.injective h1
  rw [Matrix.fromBlocks_inj] at h2
  exact Prod.ext (Units.ext h2.1) (Units.ext h2.2.2.2)

def rho : F2 × F2 →* G4 := blkHom.comp (sigma.prodMap sigma)

theorem rho_inj : Function.Injective rho := by
  intro p q h
  have := blkHom_inj h
  exact Prod.ext (sigma_inj (congrArg Prod.fst this)) (sigma_inj (congrArg Prod.snd this))

abbrev Q2 := Matrix.GeneralLinearGroup (Fin 2) ℚ

def T1 : Q2 := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def D2 : Q2 := ⟨Matrix.diagonal ![2, 1], Matrix.diagonal ![1 / 2, 1],
  by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp,
  by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def theta : F2 →* Q2 := FreeGroup.lift ![T1, D2]

def Aff (g : Q2) : Prop := g.val 1 0 = 0 ∧ g.val 1 1 = 1

theorem aff_mul {g h : Q2} (hg : Aff g) (hh : Aff h) : Aff (g * h) := by
  obtain ⟨g1, g2⟩ := hg
  obtain ⟨h1, h2⟩ := hh
  constructor <;> simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, g1, g2, h1, h2]

theorem aff_theta (w : F2) : Aff (theta w) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [Aff]
  | of i =>
    fin_cases i
    · simp [theta, Aff, T1]
    · simp [theta, Aff, D2]
  | inv_of i _ =>
    fin_cases i
    · simp only [theta, FreeGroup.lift_apply_of, map_inv]
      simp [Aff, T1]
    · simp only [theta, FreeGroup.lift_apply_of, map_inv]
      simp [Aff, D2]
  | mul u v hu hv => rw [map_mul]; exact aff_mul hu hv


def xg : F2 := FreeGroup.of 0
def yg : F2 := FreeGroup.of 1

def P : Subgroup (F2 × F2) := Subgroup.closure {(xg, 1), (1, xg), (yg, yg)}

def dth : F2 →* ℚˣ := Matrix.GeneralLinearGroup.det.comp theta

theorem theta_x : theta xg = T1 := by simp [theta, xg]

theorem P_le : P ≤ MonoidHom.eqLocus (dth.comp (MonoidHom.fst F2 F2))
    (dth.comp (MonoidHom.snd F2 F2)) := by
  rw [P, Subgroup.closure_le]
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · show dth xg = dth 1
    rw [map_one]
    ext
    simp [dth, theta_x, T1, Matrix.det_fin_two]
  · show dth 1 = dth xg
    rw [map_one]
    ext
    simp [dth, theta_x, T1, Matrix.det_fin_two]
  · rfl

theorem unip (w : F2 × F2) (hw : w ∈ P) (hc : rho w ∈ Subgroup.centralizer {rho (xg, 1)}) :
    (theta w.2).val 0 0 = 1 := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hc
  have h1 : w * (xg, 1) = (xg, 1) * w := by
    apply rho_inj
    rw [map_mul, map_mul]
    first | exact hc | exact hc.symm
  have h2 : w.1 * xg = xg * w.1 := by simpa using congrArg Prod.fst h1
  have h3 := congrArg (fun g => (theta g).val 0 1) h2
  obtain ⟨a1, a2⟩ := aff_theta w.1
  obtain ⟨b1, b2⟩ := aff_theta w.2
  simp only [map_mul, Units.val_mul, theta_x, Matrix.mul_apply, Fin.sum_univ_two] at h3
  simp only [T1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const] at h3
  have hu : (theta w.1).val 0 0 = 1 := by
    simp at h3
    linarith
  have hd := P_le hw
  have hd' : ((dth w.1 : ℚˣ) : ℚ) = ((dth w.2 : ℚˣ) : ℚ) := congrArg Units.val hd
  simp only [dth, MonoidHom.coe_comp, Function.comp_apply,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hd'
  rw [hu, a1, a2, b1, b2] at hd'
  linarith

def SN (N : ℕ) : Subgroup Q2 where
  carrier := {g | g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1 ∧ ∃ m : ℤ, g.val 0 1 * N = m}
  mul_mem' := by
    rintro g h ⟨g1, g2, g3, m, hm⟩ ⟨h1, h2, h3, k, hk⟩
    refine ⟨?_, ?_, ?_, m + k, ?_⟩ <;>
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, g1, g2, g3, h1, h2, h3]
    · ring
    · ring
    · ring
    · push_cast; rw [← hm, ← hk]; ring
  one_mem' := ⟨by simp, by simp, by simp, 0, by simp⟩
  inv_mem' := by
    rintro g ⟨g1, g2, g3, m, hm⟩
    have hinv : (g⁻¹).val = !![1, -g.val 0 1; 0, 1] := by
      apply Units.inv_eq_of_mul_eq_one_right
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, g1, g2, g3]
    refine ⟨?_, ?_, ?_, -m, ?_⟩ <;> rw [hinv] <;> simp [hm]

theorem theta_conj (N : ℕ) : (theta (yg⁻¹ ^ N * xg * yg ^ N)).val 0 1 = (1 / 2) ^ N := by
  have hy : theta yg = D2 := by simp [theta, yg]
  have hyi : (theta yg⁻¹).val = Matrix.diagonal ![1 / 2, 1] := by rw [map_inv, hy]; rfl
  simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, hyi, theta_x, hy]
  simp [D2, T1, Matrix.diagonal_pow]


theorem main_neg : ¬ (∀ (n : ℕ) (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)), H.FG →
    ∀ M ∈ H, (Subgroup.centralizer {M} ⊓ H).FG) := by
  intro hmain
  classical
  have HFG : (P.map rho).FG := by
    refine ⟨({(xg, 1), (1, xg), (yg, yg)} : Finset (F2 × F2)).image rho, ?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure]
    simp [P]
  have hM : rho (xg, 1) ∈ P.map rho :=
    Subgroup.mem_map_of_mem rho (Subgroup.subset_closure (by simp))
  obtain ⟨S, hS⟩ := hmain 4 (P.map rho) HFG (rho (xg, 1)) hM
  have hSL : ∀ s ∈ S, s ∈ Subgroup.centralizer {rho (xg, 1)} ⊓ P.map rho := fun s hs =>
    hS ▸ Subgroup.subset_closure hs
  have hpre : ∀ s ∈ S, ∃ w, w ∈ P ∧ rho w = s := fun s hs => Subgroup.mem_map.mp (hSL s hs).2
  choose! pre hpreP hpreE using hpre
  set N : ℕ := ∏ s ∈ S, ((theta (pre s).2).val 0 1).den with hNdef
  have hN : 0 < N := Finset.prod_pos (fun s _ => Rat.den_pos _)
  have hcl : Subgroup.closure ((theta.comp (MonoidHom.snd F2 F2)) '' (pre '' (S : Set G4)))
      ≤ SN N := by
    rw [Subgroup.closure_le]
    rintro _ ⟨w, ⟨s, hs, rfl⟩, rfl⟩
    have hP := hpreP s hs
    have hc : rho (pre s) ∈ Subgroup.centralizer {rho (xg, 1)} := by
      rw [hpreE s hs]; exact (hSL s hs).1
    obtain ⟨b1, b2⟩ := aff_theta (pre s).2
    refine ⟨unip (pre s) hP hc, b1, b2, ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun s => ((theta (pre s).2).val 0 1).den) hs
    refine ⟨((theta (pre s).2).val 0 1).num * k, ?_⟩
    change (theta (pre s).2).val 0 1 * (N : ℚ) = _
    rw [hNdef, hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  set e : F2 × F2 := (1, yg⁻¹ ^ N * xg * yg ^ N) with he
  have heP : e ∈ P := by
    have : e = (yg, yg)⁻¹ ^ N * (1, xg) * (yg, yg) ^ N := by
      rw [he]; ext <;> simp
    rw [this]
    have h1 : ((yg, yg) : F2 × F2) ∈ P := Subgroup.subset_closure (by simp)
    have h2 : ((1, xg) : F2 × F2) ∈ P := Subgroup.subset_closure (by simp)
    exact P.mul_mem (P.mul_mem (P.pow_mem (P.inv_mem h1) N) h2) (P.pow_mem h1 N)
  have hec : rho e ∈ Subgroup.centralizer {rho (xg, 1)} := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul]
    congr 1
    ext <;> simp [he]
  have heS : rho e ∈ Subgroup.closure (S : Set G4) :=
    hS ▸ ⟨hec, Subgroup.mem_map_of_mem rho heP⟩
  have himg : rho '' (pre '' (S : Set G4)) = S := by
    rw [Set.image_image]
    exact (Set.image_congr fun s hs => hpreE s hs).trans (Set.image_id' _)
  rw [← himg, ← MonoidHom.map_closure] at heS
  obtain ⟨w, hw, hwe⟩ := Subgroup.mem_map.mp heS
  have hwe' : w = e := rho_inj hwe
  have hmem : (theta.comp (MonoidHom.snd F2 F2)) e ∈ SN N := by
    apply hcl
    rw [← MonoidHom.map_closure, ← hwe']
    exact Subgroup.mem_map_of_mem _ hw
  obtain ⟨-, -, -, m, hm⟩ := hmem
  have h01 : (theta (yg⁻¹ ^ N * xg * yg ^ N)).val 0 1 * N = m := hm
  rw [theta_conj] at h01
  have hlt : N < 2 ^ N := Nat.lt_two_pow_self
  have hq : (N : ℚ) = m * 2 ^ N := by
    rw [← h01, mul_comm ((1 / 2 : ℚ) ^ N), mul_assoc, ← mul_pow]; norm_num
  have hz : (N : ℤ) = m * 2 ^ N := by exact_mod_cast hq
  have hlt' : (N : ℤ) < 2 ^ N := by exact_mod_cast hlt
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h2 : (0 : ℤ) < 2 ^ N := by positivity
  rcases le_or_gt m 0 with hm0 | hm0
  · nlinarith
  · nlinarith

end OMA.X_mo_144496

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144496.main) := OMA.X_mo_144496.main_neg
