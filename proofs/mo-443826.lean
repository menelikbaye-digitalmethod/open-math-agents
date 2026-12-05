import OMAStatements.S_mo_443826
import Mathlib

open Matrix Filter Topology
open scoped commutatorElement
open OMA.S_mo_443826


namespace OMA.P_mo_443826

/-- ambient derived series -/
def dser {Q : Type*} [Group Q] (R : Subgroup Q) : ℕ → Subgroup Q
  | 0 => R
  | n + 1 => ⁅dser R n, dser R n⁆

lemma dser_mono {Q : Type*} [Group Q] {R S : Subgroup Q} (h : R ≤ S) (n : ℕ) :
    dser R n ≤ dser S n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Subgroup.commutator_mono ih ih

lemma map_dser {Q Q' : Type*} [Group Q] [Group Q'] (f : Q →* Q') (R : Subgroup Q) (n : ℕ) :
    (dser R n).map f = dser (R.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Subgroup.map f ⁅dser R n, dser R n⁆ = ⁅dser (R.map f) n, dser (R.map f) n⁆
    rw [Subgroup.map_commutator, ih]

lemma map_derived {Q : Type*} [Group Q] (R : Subgroup Q) (n : ℕ) :
    (derivedSeries R n).map R.subtype = dser R n := by
  induction n with
  | zero =>
    show Subgroup.map R.subtype ⊤ = R
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ n ih =>
    show Subgroup.map R.subtype ⁅derivedSeries R n, derivedSeries R n⁆ = ⁅dser R n, dser R n⁆
    rw [Subgroup.map_commutator, ih]

lemma dser_bot_of_solvable {Q : Type*} [Group Q] (R : Subgroup Q) (h : Group.IsSolvable R) :
    ∃ n, dser R n = ⊥ := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def R).1 h
  exact ⟨n, by rw [← map_derived, hn, Subgroup.map_bot]⟩

lemma perfect_le {Q : Type*} [Group Q] (P : Subgroup Q) (h : P ≤ ⁅P, P⁆) (n : ℕ) :
    P ≤ dser P n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact h.trans (Subgroup.commutator_mono ih ih)

/-! ### SL(2, ZMod 5) -/

/-- E -/
def E5 : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 2; 0, 1], by decide⟩
/-- F -/
def F5 : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 0; 2, 1], by decide⟩
/-- t -/
def T5 : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![2, 0; 0, 3], by decide⟩
/-- t inverse -/
def T5i : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![3, 0; 0, 2], by decide⟩
/-- E inverse -/
def E5i : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 3; 0, 1], by decide⟩
/-- F inverse -/
def F5i : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 0; 3, 1], by decide⟩

lemma T5_word : T5 = F5 * E5 * E5 * E5 * F5 * F5 * F5 * E5 := by decide
lemma T5_inv : T5⁻¹ = T5i := inv_eq_of_mul_eq_one_right (by decide)
lemma E5_inv : E5⁻¹ = E5i := inv_eq_of_mul_eq_one_right (by decide)
lemma F5_inv : F5⁻¹ = F5i := inv_eq_of_mul_eq_one_right (by decide)
lemma E5_comm : E5 = ⁅T5, E5⁆ ^ 2 := by
  rw [commutatorElement_def, T5_inv, E5_inv]; decide
lemma F5_comm : F5 = ⁅T5, F5⁆ ^ 2 := by
  rw [commutatorElement_def, T5_inv, F5_inv]; decide
lemma E5_ne : E5 ≠ 1 := by decide

lemma P5_perfect : Subgroup.closure {E5, F5} ≤
    ⁅Subgroup.closure {E5, F5}, Subgroup.closure ({E5, F5} : Set _)⁆ := by
  have hE : E5 ∈ Subgroup.closure ({E5, F5} : Set _) := Subgroup.subset_closure (by simp)
  have hF : F5 ∈ Subgroup.closure ({E5, F5} : Set _) := Subgroup.subset_closure (by simp)
  have hT : T5 ∈ Subgroup.closure ({E5, F5} : Set _) := by
    rw [T5_word]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hF hE) hE) hE) hF) hF) hF) hE
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl)
  · have := pow_mem (Subgroup.commutator_mem_commutator hT hE) 2
    rwa [← E5_comm] at this
  · have := pow_mem (Subgroup.commutator_mem_commutator hT hF) 2
    rwa [← F5_comm] at this

lemma P5_not {R : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 5))}
    (h : Subgroup.closure {E5, F5} ≤ R) (n : ℕ) : dser R n ≠ ⊥ := by
  intro hb
  have h1 := (perfect_le _ P5_perfect n).trans (dser_mono h n)
  rw [hb] at h1
  exact E5_ne ((Subgroup.mem_bot).1 (h1 (Subgroup.subset_closure (by simp))))

/-! ### 2-adic congruences -/

/-- upper unitriangular mod 2 -/
def T0 (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) : Prop :=
  (2 : ℤ_[2]) ∣ A 0 0 - 1 ∧ (2 : ℤ_[2]) ∣ A 1 1 - 1 ∧ (2 : ℤ_[2]) ∣ A 1 0

lemma T0_one : T0 1 := by simp [T0]

lemma T0_mul {A B : Matrix (Fin 2) (Fin 2) ℤ_[2]} (hA : T0 A) (hB : T0 B) : T0 (A * B) := by
  obtain ⟨⟨a, ha⟩, ⟨d, hd⟩, ⟨c, hc⟩⟩ := hA
  obtain ⟨⟨a', ha'⟩, ⟨d', hd'⟩, ⟨c', hc'⟩⟩ := hB
  have e1 : A 0 0 = 1 + 2 * a := by linear_combination ha
  have e2 : A 1 1 = 1 + 2 * d := by linear_combination hd
  have e1' : B 0 0 = 1 + 2 * a' := by linear_combination ha'
  have e2' : B 1 1 = 1 + 2 * d' := by linear_combination hd'
  refine ⟨⟨a + a' + 2 * a * a' + A 0 1 * c', ?_⟩, ⟨d + d' + 2 * d * d' + c * B 0 1, ?_⟩,
    ⟨c * B 0 0 + A 1 1 * c', ?_⟩⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; rw [e1, e1', hc']; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; rw [e2, e2', hc]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; rw [hc, hc']; ring

/-- the subgroup of GL_2(Z_2) of matrices upper unitriangular mod 2 -/
def Zsub : Subgroup (GL (Fin 2) ℤ_[2]) where
  carrier := {g | T0 g.val ∧ T0 g⁻¹.val}
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact T0_mul hg hh
    · rw [_root_.mul_inv_rev, Units.val_mul]; exact T0_mul hh' hg'
  one_mem' := by
    refine ⟨?_, ?_⟩
    · exact T0_one
    · rw [inv_one]; exact T0_one
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    exact ⟨hg', by rw [inv_inv]; exact hg⟩

/-- congruent to 1 mod 2^k -/
def D (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[2], A = 1 + (2 : ℤ_[2]) ^ k • M

lemma D_sq_of_T0 {A : Matrix (Fin 2) (Fin 2) ℤ_[2]} (hA : T0 A) : D 1 (A * A) := by
  obtain ⟨⟨a, ha⟩, ⟨d, hd⟩, ⟨c, hc⟩⟩ := hA
  have e1 : A 0 0 = 1 + 2 * a := by linear_combination ha
  have e2 : A 1 1 = 1 + 2 * d := by linear_combination hd
  refine ⟨!![2 * a + 2 * a ^ 2 + A 0 1 * c, A 0 1 * (1 + a + d);
    c * (2 + 2 * a + 2 * d), 2 * d + 2 * d ^ 2 + A 0 1 * c], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, e1, e2, hc] <;> ring

lemma D_sq {k : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ_[2]} (hA : D (k + 1) A) : D (k + 2) (A * A) := by
  obtain ⟨M, rfl⟩ := hA
  refine ⟨M + (2 : ℤ_[2]) ^ k • (M * M), ?_⟩
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  module

lemma pow_D {g : GL (Fin 2) ℤ_[2]} (hg : g ∈ Zsub) (k : ℕ) :
    D (k + 1) ((g ^ (2 ^ (k + 1)) : GL (Fin 2) ℤ_[2]) : Matrix (Fin 2) (Fin 2) ℤ_[2]) := by
  induction k with
  | zero =>
    have : g ^ (2 ^ (0 + 1)) = g * g := by simp [pow_two]
    rw [this, Units.val_mul]
    exact D_sq_of_T0 hg.1
  | succ k ih =>
    have : g ^ (2 ^ (k + 1 + 1)) = g ^ (2 ^ (k + 1)) * g ^ (2 ^ (k + 1)) := by
      rw [← pow_add]; congr 1; ring
    rw [this, Units.val_mul]
    exact D_sq ih

lemma norm_two_pow (k : ℕ) (m : ℤ_[2]) : ‖(2 : ℤ_[2]) ^ k * m‖ ≤ (1 / 2 : ℝ) ^ k := by
  have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
    have := PadicInt.norm_p (p := 2)
    simpa using this
  rw [norm_mul, norm_pow, h2]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one m)

lemma tendsto_of_D (f : ℕ → Matrix (Fin 2) (Fin 2) ℤ_[2]) (h : ∀ k, D (k + 1) (f (k + 1))) :
    Tendsto f atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  choose M hM using h
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun k => (1 / 2 : ℝ) ^ (k + 1)) (fun k => ?_) ?_
  · have : f (k + 1) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j = (2 : ℤ_[2]) ^ (k + 1) * M k i j := by
      rw [hM k]; simp
    rw [this]; exact norm_two_pow _ _
  · exact (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

lemma tendsto_pow {g : GL (Fin 2) ℤ_[2]} (hg : g ∈ Zsub) :
    Tendsto (fun k : ℕ => g ^ (2 ^ k)) atTop (𝓝 1) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  have h1 : Tendsto (fun k : ℕ => ((g ^ (2 ^ k) : GL (Fin 2) ℤ_[2]) : Matrix (Fin 2) (Fin 2) ℤ_[2]))
      atTop (𝓝 1) := tendsto_of_D _ (pow_D hg)
  have h2 : Tendsto (fun k : ℕ => (((g ^ (2 ^ k))⁻¹ : GL (Fin 2) ℤ_[2]) : Matrix (Fin 2) (Fin 2) ℤ_[2]))
      atTop (𝓝 1) := by
    simpa only [inv_pow] using tendsto_of_D _ (pow_D (Zsub.inv_mem hg))
  have h3 := (MulOpposite.continuous_op.tendsto (1 : Matrix (Fin 2) (Fin 2) ℤ_[2])).comp h2
  exact h1.prodMk_nhds h3

lemma isClosed_dvd : IsClosed {x : ℤ_[2] | (2 : ℤ_[2]) ∣ x} := by
  have : {x : ℤ_[2] | (2 : ℤ_[2]) ∣ x} = Metric.ball 0 1 := by
    ext x
    have := PadicInt.norm_lt_one_iff_dvd (p := 2) x
    simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
    rw [this]; simp
  rw [this]
  exact IsUltrametricDist.isClosed_ball _ _

lemma isClosed_T0 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℤ_[2] | T0 A} := by
  have c (i j : Fin 2) : Continuous fun A : Matrix (Fin 2) (Fin 2) ℤ_[2] => A i j :=
    continuous_id.matrix_elem i j
  have h1 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℤ_[2] | (2 : ℤ_[2]) ∣ A 0 0 - 1} :=
    isClosed_dvd.preimage ((c 0 0).sub continuous_const)
  have h2 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℤ_[2] | (2 : ℤ_[2]) ∣ A 1 1 - 1} :=
    isClosed_dvd.preimage ((c 1 1).sub continuous_const)
  have h3 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℤ_[2] | (2 : ℤ_[2]) ∣ A 1 0} :=
    isClosed_dvd.preimage (c 1 0)
  exact h1.inter (h2.inter h3)

lemma isClosed_Zsub : IsClosed (Zsub : Set (GL (Fin 2) ℤ_[2])) := by
  have h1 := isClosed_T0.preimage (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℤ_[2]))
  have h2 := isClosed_T0.preimage
    ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℤ_[2])).comp continuous_inv)
  exact h1.inter h2

/-! ### the generators -/

/-- diag(1,-1) -/
noncomputable def aM : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![1, 0; 0, -1]
/-- an involution -/
noncomputable def bM : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![1, 2; 0, -1]
/-- an involution -/
noncomputable def cM : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![1, 0; 2, -1]

lemma aM_sq : aM * aM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aM, Matrix.mul_apply, Fin.sum_univ_two]
lemma bM_sq : bM * bM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bM, Matrix.mul_apply, Fin.sum_univ_two]
lemma cM_sq : cM * cM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cM, Matrix.mul_apply, Fin.sum_univ_two]

/-- a -/
noncomputable def ga : GL (Fin 2) ℤ_[2] := ⟨aM, aM, aM_sq, aM_sq⟩
/-- b -/
noncomputable def gb : GL (Fin 2) ℤ_[2] := ⟨bM, bM, bM_sq, bM_sq⟩
/-- c -/
noncomputable def gc : GL (Fin 2) ℤ_[2] := ⟨cM, cM, cM_sq, cM_sq⟩

lemma T0_aM : T0 aM :=
  ⟨by simp [aM], ⟨-1, by simp [aM]; norm_num⟩, by simp [aM]⟩
lemma T0_bM : T0 bM :=
  ⟨by simp [bM], ⟨-1, by simp [bM]; norm_num⟩, by simp [bM]⟩
lemma T0_cM : T0 cM :=
  ⟨by simp [cM], ⟨-1, by simp [cM]; norm_num⟩, by simp [cM]⟩

lemma ga_mem : ga ∈ Zsub := ⟨T0_aM, T0_aM⟩
lemma gb_mem : gb ∈ Zsub := ⟨T0_bM, T0_bM⟩
lemma gc_mem : gc ∈ Zsub := ⟨T0_cM, T0_cM⟩

lemma fin_a : IsOfFinOrder ga := isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by
  rw [pow_two]; exact Units.ext aM_sq⟩
lemma fin_b : IsOfFinOrder gb := isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by
  rw [pow_two]; exact Units.ext bM_sq⟩
lemma fin_c : IsOfFinOrder gc := isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by
  rw [pow_two]; exact Units.ext cM_sq⟩

/-- the counterexample group -/
noncomputable def G0 : Subgroup (GL (Fin 2) ℤ_[2]) := (Subgroup.closure {ga, gb, gc}).topologicalClosure

lemma gen_le : Subgroup.closure {ga, gb, gc} ≤ G0 := Subgroup.le_topologicalClosure _

lemma G0_le : G0 ≤ Zsub := by
  refine Subgroup.topologicalClosure_minimal _ ?_ isClosed_Zsub
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl | rfl)
  · exact ga_mem
  · exact gb_mem
  · exact gc_mem

lemma G0_closed : IsClosed (G0 : Set (GL (Fin 2) ℤ_[2])) := Subgroup.isClosed_topologicalClosure _

lemma tendsto_G0 (g : G0) : Tendsto (fun k : ℕ => g ^ (2 ^ k)) atTop (𝓝 1) := by
  rw [tendsto_subtype_rng]
  simpa using tendsto_pow (G0_le g.2)

lemma exists_pow_mem (H : Subgroup G0) (hH : IsOpen (H : Set G0)) (g : G0) :
    ∀ᶠ k : ℕ in atTop, g ^ (2 ^ k) ∈ H :=
  (tendsto_G0 g).eventually (hH.mem_nhds H.one_mem)

/-! ### integer matrices -/

/-- upper unipotent -/
def U (m : ℕ) : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 2 * (m : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
/-- lower unipotent -/
def V (m : ℕ) : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 2 * (m : ℤ), 1], by simp [Matrix.det_fin_two]⟩

lemma U_val (m : ℕ) : (U m).val = !![1, 2 * (m : ℤ); 0, 1] := rfl

lemma U_pow (m : ℕ) : U m = U 1 ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  | succ m ih =>
    rw [pow_succ, ← ih]
    apply Subtype.ext
    show (U (m + 1)).val = (U m).val * (U 1).val
    rw [U_val, U_val, U_val, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

lemma V_val (m : ℕ) : (V m).val = !![1, 0; 2 * (m : ℤ), 1] := rfl

lemma V_pow (m : ℕ) : V m = V 1 ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  | succ m ih =>
    rw [pow_succ, ← ih]
    apply Subtype.ext
    show (V (m + 1)).val = (V m).val * (V 1).val
    rw [V_val, V_val, V_val, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- SL(2,Z) to GL(2,Z_2) -/
noncomputable def Phi : SpecialLinearGroup (Fin 2) ℤ →* GL (Fin 2) ℤ_[2] :=
  (SpecialLinearGroup.toGL).comp (SpecialLinearGroup.map (Int.castRingHom ℤ_[2]))

/-- SL(2,Z) to SL(2,F_5) -/
def Psi : SpecialLinearGroup (Fin 2) ℤ →* SpecialLinearGroup (Fin 2) (ZMod 5) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod 5))

lemma Phi_val (A : SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    ((Phi A : GL (Fin 2) ℤ_[2]) : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j = ((A.val i j : ℤ) : ℤ_[2]) := rfl

lemma Psi_val (A : SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    (Psi A).val i j = ((A.val i j : ℤ) : ZMod 5) := rfl

lemma Phi_inj : Function.Injective Phi := by
  intro A B h
  have h' : ((Phi A : GL (Fin 2) ℤ_[2]) : Matrix (Fin 2) (Fin 2) ℤ_[2]) = (Phi B : GL (Fin 2) ℤ_[2]) := by
    rw [h]
  apply Subtype.ext; ext i j
  have := congrFun (congrFun h' i) j
  simpa [Phi_val] using this

lemma Phi_U : Phi (U 1) = ga * gb := by
  apply Units.ext; ext i j
  rw [Phi_val, U_val]
  show _ = (aM * bM) i j
  fin_cases i <;> fin_cases j <;> simp [aM, bM, Matrix.mul_apply, Fin.sum_univ_two]

lemma Phi_V : Phi (V 1) = gc * ga := by
  apply Units.ext; ext i j
  rw [Phi_val, V_val]
  show _ = (cM * aM) i j
  fin_cases i <;> fin_cases j <;> simp [aM, cM, Matrix.mul_apply, Fin.sum_univ_two]

lemma Psi_U (i : ℕ) : Psi (U (16 ^ i)) = E5 := by
  have h16 : (16 : ZMod 5) = 1 := by decide
  apply Subtype.ext; ext a b
  rw [Psi_val, U_val]
  show _ = (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) a b
  fin_cases a <;> fin_cases b <;> simp [h16]

lemma Psi_V (i : ℕ) : Psi (V (16 ^ i)) = F5 := by
  have h16 : (16 : ZMod 5) = 1 := by decide
  apply Subtype.ext; ext a b
  rw [Psi_val, V_val]
  show _ = (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) a b
  fin_cases a <;> fin_cases b <;> simp [h16]

lemma ab_mem : ga * gb ∈ G0 :=
  gen_le (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
lemma ca_mem : gc * ga ∈ G0 :=
  gen_le (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))

lemma G0_noOpenSolvable (H : Subgroup G0) (hH : IsOpen (H : Set G0)) : ¬ Group.IsSolvable H := by
  intro hs
  obtain ⟨n, hn⟩ := dser_bot_of_solvable H hs
  obtain ⟨K, hK⟩ := ((exists_pow_mem H hH ⟨_, ab_mem⟩).and
    (exists_pow_mem H hH ⟨_, ca_mem⟩)).exists_forall_of_atTop
  obtain ⟨hx, hy⟩ := hK (4 * K) (by omega)
  have e16 : 2 ^ (4 * K) = 16 ^ K := by rw [pow_mul]; norm_num
  rw [e16] at hx hy
  set H' : Subgroup (GL (Fin 2) ℤ_[2]) := H.map G0.subtype with hH'
  have hn' : dser H' n = ⊥ := by rw [hH', ← map_dser, hn, Subgroup.map_bot]
  set K' : Subgroup (SpecialLinearGroup (Fin 2) ℤ) := Subgroup.closure {U (16 ^ K), V (16 ^ K)} with hK'
  have hle : K'.map Phi ≤ H' := by
    rw [hK', Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro z (rfl | rfl)
    · refine ⟨_, hx, ?_⟩
      rw [U_pow, map_pow, map_pow, Phi_U]; rfl
    · refine ⟨_, hy, ?_⟩
      rw [V_pow, map_pow, map_pow, Phi_V]; rfl
  have h1 : dser K' n = ⊥ := by
    have := dser_mono hle n
    rw [hn', ← map_dser, le_bot_iff] at this
    exact (Subgroup.map_eq_bot_iff_of_injective _ Phi_inj).1 this
  have h2 : dser (K'.map Psi) n = ⊥ := by rw [← map_dser, h1, Subgroup.map_bot]
  refine P5_not ?_ n h2
  rw [hK', MonoidHom.map_closure, Set.image_pair, Psi_U, Psi_V]

/-! ### assembling -/

lemma G0_proP (N : Subgroup G0) (hN : N.Normal) (hO : IsOpen (N : Set G0)) :
    ∃ k : ℕ, N.index = 2 ^ k := by
  haveI : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[2]))
  haveI : CompactSpace G0 := isCompact_iff_compactSpace.1 G0_closed.isCompact
  haveI : Finite (G0 ⧸ N) := Subgroup.quotient_finite_of_isOpen N hO
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (G0 ⧸ N) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨k, hk⟩ := (exists_pow_mem N hO g).exists
      exact ⟨k, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩
  exact (IsPGroup.iff_card).1 hp

lemma G0_fg : ∃ S : Finset (GL (Fin 2) ℤ_[2]),
    closure (Subgroup.closure (S : Set (GL (Fin 2) ℤ_[2])) : Set (GL (Fin 2) ℤ_[2])) = (G0 : Set _) :=
  ⟨(Set.toFinite {ga, gb, gc}).toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

lemma G0_torsion : (G0 : Set (GL (Fin 2) ℤ_[2])) =
    closure (Subgroup.closure {g : GL (Fin 2) ℤ_[2] | g ∈ G0 ∧ IsOfFinOrder g} : Set (GL (Fin 2) ℤ_[2])) := by
  apply Set.Subset.antisymm
  · show closure (Subgroup.closure {ga, gb, gc} : Set (GL (Fin 2) ℤ_[2])) ⊆ _
    refine closure_mono (Subgroup.closure_mono ?_)
    rintro x (rfl | rfl | rfl)
    · exact ⟨gen_le (Subgroup.subset_closure (by simp)), fin_a⟩
    · exact ⟨gen_le (Subgroup.subset_closure (by simp)), fin_b⟩
    · exact ⟨gen_le (Subgroup.subset_closure (by simp)), fin_c⟩
  · refine closure_minimal ?_ G0_closed
    exact (Subgroup.closure_le G0).2 (fun g hg => hg.1)

end OMA.P_mo_443826

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443826.main) := by
  intro h
  exact (h 2).1 2 OMA.P_mo_443826.G0 OMA.P_mo_443826.G0_closed OMA.P_mo_443826.G0_proP
    OMA.P_mo_443826.G0_fg OMA.P_mo_443826.G0_noOpenSolvable OMA.P_mo_443826.G0_torsion
