import FormalConjectures.ErdosProblems.«829»

/-! Stewart's lower bound via the eleven Elkies–Rogers points, reduced
modulo eleven primes to certify independence. A quadratic logarithmic
height bound and a finite cover of the positive cube locus give the exponent. -/

namespace OMA.Stewart

open WeierstrassCurve Projective
open scoped WeierstrassCurve.Projective

abbrev Vec (F : Type*) := Fin 3 → F
def k : ℕ := 13293998056584952174157235
def W : Projective ℤ := ⟨0, 0, 0, 0, -432 * (k : ℤ)^2⟩
abbrev Wf (F : Type*) [Field F] := W.map (Int.castRingHom F)
abbrev EC (F : Type*) [Field F] := (Wf F).Point
abbrev Aff (F : Type*) [Field F] := (Wf F).toAffine.Point
abbrev castV (F : Type*) [Field F] (v : Vec ℤ) : Vec F := Int.castRingHom F ∘ v
abbrev Rep {F : Type*} [Field F] (P : EC F) (v : Vec ℤ) := P.point = ⟦castV F v⟧

abbrev Good {F : Type*} [Field F] (v : Vec F) :=
  v 2 ≠ 0 ∧ v 1^2 * v 2 = v 0^3 + ((-432*(k:ℤ)^2:ℤ):F)*v 2^3 ∧
  (3*v 0^2 ≠ 0 ∨ 2*v 1*v 2 ≠ 0)

theorem Good.nonsing {F : Type*} [Field F] {v : Vec F} (h : Good v) : (Wf F).Nonsingular v := by
  obtain ⟨_,e,n⟩ := h
  rw [nonsingular_iff, equation_iff]
  simp [W, WeierstrassCurve.map, sub_eq_zero] at *
  exact ⟨e, n.imp_right Or.inl⟩

theorem Good.affine {F : Type*} [Field F] {v : Vec F} (h : Good v) :
    (Wf F).toAffine.Nonsingular (v 0/v 2) (v 1/v 2) := (nonsingular_of_Z_ne_zero h.1).mp h.nonsing

def affineRep {F : Type*} [Field F] (v : Vec F) (h : Good v) : Aff F :=
  .some _ _ h.affine

theorem affineRep_eq {F : Type*} [Field F] (v : Vec F) (h : Good v) :
    (affineRep v h).toProjective.point = ⟦v⟧ :=
  (Quotient.sound (equiv_some_of_Z_ne_zero h.1)).symm

noncomputable abbrev toAff {F : Type*} [Field F] [DecidableEq F] := Point.toAffineAddEquiv (Wf F)

section Reduction
variable {F : Type*} [Field F]

def Red (P : EC ℚ) (A : EC F) : Prop := ∃ v, Rep P v ∧ Rep A v

theorem nonsing {P : EC F} {v : Vec ℤ} (h : Rep P v) : (Wf F).Nonsingular (castV F v) :=
  (nonsingularLift_iff _).mp (h ▸ P.nonsingular)

theorem rep_equiv {P Q : EC F} {v w : Vec ℤ} (p : Rep P v) (q : Rep Q w) :
    P = Q ↔ castV F v ≈ castV F w := by
  unfold Rep at p q
  rw [Point.ext_iff, p, q, Quotient.eq]

theorem red_unique {P : EC ℚ} {A B : EC F} (ha : Red P A) (hb : Red P B) : A = B := by
  obtain ⟨v,p,a⟩ := ha
  obtain ⟨w,q,b⟩ := hb
  have e := (rep_equiv p q).mp rfl
  have cross (i : Fin 3) (h : castV ℚ v i * castV ℚ w 2 = castV ℚ w i * castV ℚ v 2) :
      castV F v i * castV F w 2 = castV F w i * castV F v 2 := by
    change (v i : ℚ) * w 2 = (w i : ℚ) * v 2 at h
    have hi : v i * w 2 = w i * v 2 := by exact_mod_cast h
    simpa [map_mul] using congrArg (Int.castRingHom F) hi
  have x := cross 0 (X_eq_of_equiv e)
  have y := cross 1 (Y_eq_of_equiv e)
  apply (rep_equiv a b).mpr
  by_cases z : castV F v 2 = 0
  · apply equiv_of_Z_eq_zero (nonsing a) (nonsing b) z
    exact (mul_eq_zero.mp (by simpa only [z,mul_zero] using y)).resolve_left (Y_ne_zero_of_Z_eq_zero (nonsing a) z)
  · refine equiv_of_X_eq_of_Y_eq z (fun zw => ?_) x y
    exact z ((mul_eq_zero.mp (by simpa only [zw,mul_zero] using y.symm)).resolve_left
      (Y_ne_zero_of_Z_eq_zero (nonsing b) zw))

theorem rep_zero : Rep (0 : EC F) ![0,1,0] := by
  unfold Rep castV
  rw [Point.zero_point, comp_fin3]
  simp

theorem rep_neg {P : EC F} {v : Vec ℤ} (h : Rep P v) : Rep (-P) (W.neg v) := by
  unfold Rep at *
  rw [Point.neg_point, h, negMap_eq, Projective.map_neg]

theorem rep_add_ne {P Q : EC F} {v w : Vec ℤ}
    (p : Rep P v) (q : Rep Q w) (h : P ≠ Q) : Rep (P+Q) (W.addXYZ v w) := by
  have ne := h ∘ (rep_equiv p q).mpr
  unfold Rep at *
  rw [Point.add_point, p, q, addMap_eq, add_of_not_equiv ne, map_addXYZ]

theorem red_add_ne {P Q : EC ℚ} {A B : EC F}
    (p : Red P A) (q : Red Q B) (h : A ≠ B) : Red (P+Q) (A+B) := by
  have hq : P ≠ Q := fun e => h (red_unique p (e ▸ q))
  obtain ⟨v,p,a⟩ := p
  obtain ⟨w,q,b⟩ := q
  exact ⟨_,rep_add_ne p q hq,rep_add_ne a b h⟩

theorem red_neg {P : EC ℚ} {A : EC F} : Red P A → Red (-P) (-A) :=
  fun ⟨_,p,a⟩ => ⟨_,rep_neg p,rep_neg a⟩

theorem red_add {p q : EC ℚ} {a b : EC F}
    (pa : Red p a) (qb : Red q b) (ha : a ≠ -a) (hb : b ≠ -b) (hd : a ≠ b) (hn : a ≠ -b)
    {P Q : EC ℚ} {A B : EC F} (hp : Red P A) (hq : Red Q B) : Red (P+Q) (A+B) := by
  by_cases e : A = B
  · subst B
    have shift {t : EC ℚ} {s : EC F} (ht : Red t s) (hs : s ≠ -s)
        (h₁ : A ≠ s) (h₂ : A ≠ -s) : Red (P+Q) (A+A) := by
      have r := red_add_ne (red_add_ne hp ht h₁) (red_add_ne hq (red_neg ht) h₂)
        (fun e => hs (add_left_cancel e))
      convert r using 1 <;> abel
    by_cases h : A = a ∨ A = -a
    · rcases h with rfl | rfl
      · exact shift qb hb hd hn
      · exact shift qb hb (hn ∘ neg_eq_iff_eq_neg.mp) (hd ∘ neg_inj.mp)
    · exact shift pa ha (fun h' => h (.inl h')) (fun h' => h (.inr h'))
  · exact red_add_ne hp hq e

end Reduction

/- Elkies–Rogers, arXiv math/0403116, p. 10. The homogeneous formulas give
points on the cube curve, whose equations are checked directly below. -/
def source : Fin 11 → Vec ℤ := ![
  ![-120624009114599280,32750397449019677848206540,1],
  ![45456348408270240,54051934980578901525010740,1],
  ![-83343155086767576,47421280049901405707809932,1],
  ![4537059682279957560,9664253486630600945771824140,1],
  ![35630260838764707336,212680913069246095125328519284,1],
  ![447396799544485336,303941396839211550156567284,1],
  ![46899494086672080,54137274773077725376275660,1],
  ![-138658831412368575,12719819443574268333325815,1],
  ![663884243606088960,543534311011222532617111860,1],
  ![3979072871187960,53176584602621297951728140,1],
  ![1065792702118872450,576457310785324883248677855,8]
]
def vectors (i : Fin 11) : Vec ℤ :=
  let p := source i
  let t := p 0 ^ 3
  let c := k ^ 2 * p 2 ^ 3
  ![(t+64*c)*p 0, p 1*(t-128*c), t*p 2]

def prime : Fin 11 → ℕ := ![29, 41, 47, 53, 71, 83, 101, 107, 113, 131, 137]
def root : Fin 11 → ℕ := ![21, 30, 42, 31, 57, 12, 2, 36, 90, 113, 67]
def offset : Fin 11 → Fin 11 := ![1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1]
def mask : Fin 11 → ℕ := ![335, 775, 1232, 197, 255, 864, 1625, 376, 934, 1221, 2035]
def inverseMask : Fin 11 → ℕ := ![2020, 1740, 79, 1842, 1455, 1097, 1292, 687, 856, 573, 520]

instance (j : Fin 11) : Fact (prime j).Prime := ⟨by fin_cases j <;> decide⟩
abbrev K (j : Fin 11) := ZMod (prime j)

theorem goodQ : ∀ i : Fin 11, Good (castV ℚ (vectors i)) := by decide +kernel
theorem goodK : ∀ j i : Fin 11, Good (castV (K j) (vectors i)) := by decide +kernel

def ratAff (i : Fin 11) : Aff ℚ :=
  affineRep _ (goodQ i)

def points (i : Fin 11) : EC ℚ := (ratAff i).toProjective

def localPt (j i : Fin 11) : Aff (K j) :=
  affineRep _ (goodK j i)

theorem reductions (j i : Fin 11) : Red (points i) (localPt j i).toProjective :=
  ⟨vectors i, affineRep_eq _ (goodQ i), affineRep_eq _ (goodK j i)⟩

theorem goodT : ∀ j : Fin 11, Good (![root j,0,1] : Vec (K j)) := by decide +kernel

def tors (j : Fin 11) : Aff (K j) :=
  .some (root j) 0 ((nonsingular_some ..).mp (goodT j).nonsing)

theorem tors_two (j : Fin 11) : tors j + tors j = 0 := by
  apply Affine.Point.add_self_of_Y_eq
  simp [Wf, W, WeierstrassCurve.map, Affine.negY]

abbrev entry (j i : Fin 11) := (mask j).testBit i.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem table (j : Fin 11) : ∀ i : Fin 11,
    ((prime j+1)/2) • localPt j i = if entry j i then tors j else 0 := by
  fin_cases j <;> decide +kernel

theorem offsetChecks : ∀ j : Fin 11,
    let a := localPt j 0
    let b := localPt j (offset j)
    a ≠ -a ∧ b ≠ -b ∧ a ≠ b ∧ a ≠ -b := by decide +kernel

def redGroup (j : Fin 11) : AddSubgroup (EC ℚ × EC (K j)) where
  carrier := {p | Red p.1 p.2}
  zero_mem' := ⟨_,rep_zero,rep_zero⟩
  neg_mem' := red_neg
  add_mem' p q := by
    let e := (toAff (F := K j)).symm
    have red (i : Fin 11) : Red (points i) (e (localPt j i)) := reductions j i
    obtain ⟨ha,hb,hd,hn⟩ := offsetChecks j
    exact red_add (red 0) (red (offset j))
      (by simpa only [map_neg] using e.injective.ne ha)
      (by simpa only [map_neg] using e.injective.ne hb)
      (e.injective.ne hd) (by simpa only [map_neg] using e.injective.ne hn) p q

theorem reduce_sum (m : Fin 11 → ℤ) (h : ∑ i, m i • points i = 0) (j : Fin 11) :
    ∑ i, m i • localPt j i = 0 := by
  have r : (∑ i, m i • (points i,(localPt j i).toProjective)) ∈ redGroup j :=
    (redGroup j).sum_mem fun i _ => (redGroup j).zsmul_mem (reductions j i) _
  change Red _ _ at r
  rw [Prod.fst_sum, Prod.snd_sum] at r
  change Red (∑ i, m i • points i) (∑ i, m i • (localPt j i).toProjective) at r
  rw [h] at r
  have e := red_unique r ⟨_,rep_zero,rep_zero⟩
  let f : EC (K j) ≃+ Aff (K j) := toAff
  have hh := congrArg f e
  change f (∑ i, m i • f.symm (localPt j i)) = f 0 at hh
  simpa only [map_sum,map_zsmul,AddEquiv.apply_symm_apply,map_zero] using hh

theorem row_even (m : Fin 11 → ℤ) (h : ∑ i, m i • points i = 0) (j : Fin 11) :
    Even (∑ i, if entry j i then m i else 0) := by
  let z : ℤ := ∑ i, if entry j i then m i else 0
  have g : z • tors j = 0 := calc
    _ = ∑ i, (if entry j i then m i else 0) • tors j := Finset.sum_smul ..
    _ = ∑ i, ((prime j+1)/2) • (m i • localPt j i) := by
      apply Finset.sum_congr rfl
      intro i _
      have commute : ((prime j+1)/2) • (m i • localPt j i) =
          m i • ((prime j+1)/2) • localPt j i := by
        rw [← natCast_zsmul, ← natCast_zsmul]
        exact smul_comm ..
      rw [commute, table]
      split <;> simp
    _ = 0 := by rw [← Finset.smul_sum, reduce_sum m h j, smul_zero]
  by_contra bad
  have eq : z = 2*(z/2)+1 := by have := Int.even_iff.not.mp bad; omega
  rw [eq, add_zsmul, mul_zsmul, two_zsmul, ← smul_add, tors_two, smul_zero, zero_add, one_zsmul] at g
  exact Affine.Point.some_ne_zero _ g

/- The independent rows give a parity test for every coefficient. -/
open Matrix in
theorem parity (m : Fin 11 → ℤ) (h : ∑ i, m i • points i = 0) (i : Fin 11) : Even (m i) := by
  let A : Matrix (Fin 11) (Fin 11) (ZMod 2) := fun j i => if entry j i then 1 else 0
  let B : Matrix (Fin 11) (Fin 11) (ZMod 2) := fun j i => if (inverseMask j).testBit i.val then 1 else 0
  have inv : B * A = 1 := by
    funext j l
    fin_cases j <;> fin_cases l <;> decide +kernel
  let z : Fin 11 → ZMod 2 := fun i => m i
  have r : A *ᵥ z = 0 := by
    funext j
    have hr := (row_even m h j).intCast_zmod_two
    push_cast at hr
    change (∑ i, A j i * z i) = 0
    convert hr using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [A,z]
    split <;> simp_all
  have z0 : z = 0 := by rw [← one_mulVec z, ← inv, ← mulVec_mulVec, r, mulVec_zero]
  exact ZMod.intCast_eq_zero_iff_even.mp (congrFun z0 i)

theorem noncube (x : ℚ) : x^3 ≠ 432*(k:ℚ)^2 := by
  intro eq
  let d : ℕ := 432*k^2
  have h : x^3 = (d:ℚ) := by simpa [d] using eq
  have v := congrArg (padicValRat 2) h
  rw [padicValRat.pow,padicValRat.of_nat] at v
  have bounds (i : ℕ) : 2^i ∣ d ↔ i ≤ padicValNat 2 d :=
    padicValNat_dvd_iff_le_of_ne_one (by decide) (by decide)
  have lo := (bounds 4).mp (by decide)
  have hi := (bounds 5).not.mp (by decide)
  omega

theorem noTwo (P : EC ℚ) (hz : (2:ℤ) • P = 0) : P = 0 := by
  apply (toAff (F := ℚ)).injective
  rw [map_zero]
  have h := congrArg (toAff (F := ℚ)) hz
  rw [map_zsmul, map_zero, two_zsmul] at h
  generalize toAff P = A at h ⊢
  rcases A with _ | ⟨x,y,ns⟩
  · rfl
  · have p := eq_neg_of_add_eq_zero_left h
    rw [Affine.Point.neg_some, Affine.Point.some.injEq] at p
    have e := (Affine.equation_iff' ..).mp ns.1
    simp [W, WeierstrassCurve.map, Affine.negY] at p e
    exact (noncube x (by nlinarith [p])).elim

theorem independent : Function.Injective (fun n : Fin 11 → ℕ => ∑ i, n i • points i) := by
  have vanish (j : Fin 11) (n : ℕ) : ∀ m : Fin 11 → ℤ, (m j).natAbs = n →
      (∑ i, m i • points i) = 0 → m j = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m size rel
      by_contra nz
      choose w hw using parity m rel
      have w2 (i) : m i = 2*w i := by linarith [hw i]
      have rr : (2:ℤ) • (∑ i, w i • points i) = 0 := by
        rw [Finset.smul_sum]
        simpa only [w2,mul_smul] using rel
      have lt : (w j).natAbs < n := by
        rw [←size,w2,Int.natAbs_mul]
        have : w j ≠ 0 := fun e => nz (by rw [w2,e,mul_zero])
        have := Int.natAbs_pos.mpr this
        change (w j).natAbs < 2*(w j).natAbs
        omega
      exact nz (by rw [w2,ih _ lt w rfl (noTwo _ rr),mul_zero])
  intro a b eqn
  let m (i : Fin 11) : ℤ := (a i : ℤ) - b i
  have rel : (∑ i, m i • points i) = 0 := by simp [m, sub_smul, Finset.sum_sub_distrib, eqn]
  funext i
  have hv := vanish i (m i).natAbs m rfl rel
  dsimp [m] at hv
  omega


def center : Fin 3 → Aff ℚ := ![0, ratAff 2, ratAff 5]

noncomputable def signed (b : Bool) : EC ℚ ≃+ EC ℚ :=
  if b then AddEquiv.refl _ else AddEquiv.neg _

noncomputable def shift (b : Bool) (a : Fin 3) (P : EC ℚ) := signed b P + (center a).toProjective

theorem integral (P : EC ℚ) : ∃ v : Vec ℤ, Rep P v := by
  obtain ⟨v,hv⟩ : ∃ v, ⟦v⟧ = P.point := Quotient.exists_rep P.point
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose p hp using hd
  have e : castV ℚ p = ((d.val:ℤ):ℚ) • v := by
    ext i
    simpa [castV,Algebra.smul_def] using hp i
  refine ⟨p,?_⟩
  unfold Rep
  rw [← hv,e,smul_eq _ (isUnit_iff_ne_zero.mpr (by exact_mod_cast nonZeroDivisors.ne_zero d.property))]

theorem quartic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (f : V → Vec ℝ) (hf : Continuous f) (hom : ∀ s : ℝ, ∀ p, f (s • p) = s^4 • f p) :
    ∃ C : ℕ, ∀ r : ℝ, 0 < r → ∀ p, ‖p‖ ≤ r → ‖f p‖ ≤ C*r^4 := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:V) 1).bddAbove_image hf.norm.continuousOn
  obtain ⟨C,hC⟩ := exists_nat_gt K
  refine ⟨C,fun r hr p hp => ?_⟩
  have hin : r⁻¹ • p ∈ Metric.closedBall (0:V) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    simpa [hr.ne'] using mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hr.le)
  have eq : f p = r^4 • f (r⁻¹ • p) := by rw [← hom,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right ((hK (Set.mem_image_of_mem _ hin)).trans hC.le) (by positivity)

set_option maxHeartbeats 2000000 in
theorem continuousDbl : Continuous (Wf ℝ).dblXYZ := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [dblXYZ,dblX,dblY,negDblY,dblZ,negY,W,WeierstrassCurve.map,Matrix.cons_val_two] <;> fun_prop

set_option maxHeartbeats 2000000 in
theorem continuousAdd : Continuous (fun p : Vec ℝ × Vec ℝ => (Wf ℝ).addXYZ p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [addXYZ,addX,addY,negAddY,addZ,negY,W,WeierstrassCurve.map,Matrix.cons_val_two] <;> fun_prop

def Bounded (v : Vec ℤ) (H : ℕ) := ∀ i, (v i).natAbs ≤ H

theorem normBound (v : Vec ℤ) (H : ℕ) : ‖castV ℝ v‖ ≤ H ↔ Bounded v H := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg H)]
  simp only [Bounded]
  apply forall_congr'
  intro i
  change |(v i : ℝ)| ≤ (H : ℝ) ↔ _
  rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]

theorem addBound :
    ∃ C : ℕ, ∀ H : ℕ, 0 < H → ∀ {P Q : EC ℚ} {v w},
      Rep P v → Rep Q w → Bounded v H → Bounded w H →
      ∃ u, Rep (P+Q) u ∧ Bounded u (C*H^4) := by
  obtain ⟨A,ha⟩ := quartic _ continuousDbl fun s p => dblXYZ_smul p s
  obtain ⟨B,hb⟩ := quartic _ continuousAdd fun s p => by
    change (Wf ℝ).addXYZ (s • p.1) (s • p.2) = s^4 • (Wf ℝ).addXYZ p.1 p.2
    rw [addXYZ_smul]
    congr 1
    ring
  refine ⟨max A B, ?_⟩
  intro H hH P Q v w pv qw hv hw
  have hv' := (normBound ..).mpr hv
  have hw' := (normBound ..).mpr hw
  have hR : (0:ℝ) < H := by exact_mod_cast hH
  by_cases e : P = Q
  · refine ⟨W.dblXYZ v, ?_, (normBound ..).mp ?_⟩
    · have he := (rep_equiv pv qw).mp e
      unfold Rep at *
      rw [Point.add_point,pv,qw,addMap_eq,add_of_equiv he,map_dblXYZ]
    · rw [show castV ℝ (W.dblXYZ v) = _ from (map_dblXYZ (Int.castRingHom ℝ) v).symm]
      push_cast
      exact (ha H hR _ hv').trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left A B) (by positivity))
  · refine ⟨W.addXYZ v w, rep_add_ne pv qw e, (normBound ..).mp ?_⟩
    rw [show castV ℝ (W.addXYZ v w) = _ from (map_addXYZ (Int.castRingHom ℝ) v w).symm]
    push_cast
    exact (hb H hR (castV ℝ v,castV ℝ w) (max_le hv' hw')).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right A B) (by positivity))

noncomputable abbrev combo (n : Fin 11 → ℕ) := ∑ i, n i • points i

/- Split all coefficients at once. Each level uses one quartic addition
whose size bound also covers the fixed translation. -/
theorem box : ∃ B : ℕ, 2 ≤ B ∧ ∀ N : ℕ, 0 < N → ∀ n : Fin 11 → ℕ, (∀ i, n i ≤ N) →
    ∀ b a, ∃ v, Rep (shift b a (combo n)) v ∧ Bounded v (B^(N^2)) := by
  classical
  obtain ⟨C,add⟩ := addBound
  choose v hv using fun t : (Fin 11 → Fin 2) × Bool × Fin 3 =>
    integral (shift t.2.1 t.2.2 (combo fun i => (t.1 i).val))
  let size (ti : ((Fin 11 → Fin 2) × Bool × Fin 3) × Fin 3) := (v ti.1 ti.2).natAbs
  let U := Finset.univ.sup size
  let D := 2+C+U
  have hD : 1 < D := by dsimp [D]; omega
  have cv : C ≤ D := by dsimp [D]; omega
  have base (t) : Bounded (v t) D := fun i =>
    (Finset.le_sup (f := size) (Finset.mem_univ (t,i))).trans (by dsimp [D]; omega)
  have dyadic (j : ℕ) (n : Fin 11 → ℕ) (hn : ∀ i, n i ≤ 2^j) (b a) :
      ∃ p, Rep (shift b a (combo n)) p ∧ Bounded p (D^(2*4^j-1)) := by
    induction j generalizing n a with
    | zero =>
      let t (i : Fin 11) : Fin 2 := ⟨n i,by simpa using Nat.lt_succ_of_le (hn i)⟩
      exact ⟨_, hv (t,b,a), fun i => by simpa using base (t,b,a) i⟩
    | succ j ih =>
      let m (i : Fin 11) := n i / 2
      let l (i : Fin 11) := (n i + 1) / 2
      have bound (i) := hn i
      obtain ⟨p,rp,hp⟩ := ih m (fun i => by have h := bound i; rw [pow_succ] at h; dsimp [m]; omega) a
      obtain ⟨q,rq,hq⟩ := ih l (fun i => by have h := bound i; rw [pow_succ] at h; dsimp [l]; omega) 0
      obtain ⟨z,rz,hz⟩ := add _ (Nat.pow_pos (by omega : 0 < D)) rp rq hp hq
      have eq : combo m + combo l = combo n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← add_nsmul, show m i+l i=n i by dsimp [m,l]; omega]
      have eq' : shift b a (combo m) + shift b 0 (combo l) = shift b a (combo n) := by
        simp only [shift,show center 0 = 0 by rfl,Point.fromAffine_zero,add_zero,← eq,map_add]
        abel
      rw [eq'] at rz
      refine ⟨z,rz,fun i => (hz i).trans ((Nat.mul_le_mul_right _ cv).trans ?_)⟩
      rw [← pow_mul, ← pow_succ']
      apply Nat.pow_le_pow_right hD.le
      have : 0 < 4^j := by positivity
      rw [pow_succ]
      omega
  refine ⟨D^8, one_lt_pow₀ hD (by decide), fun N hN n hn b a => ?_⟩
  obtain ⟨p,rp,hp⟩ := dyadic (N.log2+1) n (fun i => (hn i).trans Nat.lt_log2_self.le) b a
  refine ⟨p,rp,fun i => (hp i).trans ?_⟩
  rw [← pow_mul]
  apply Nat.pow_le_pow_right hD.le
  have h := Nat.pow_le_pow_left (Nat.log2_self_le hN.ne') 2
  have eq : 4^N.log2 = (2^N.log2)^2 := by rw [← pow_mul,mul_comm,pow_mul]; rfl
  rw [pow_succ,eq]
  omega


abbrev OnCurve := (Wf ℚ).toAffine.Nonsingular

def scale : ℚ := 341658546
def delta : ℚ := 432*(k:ℚ)^2/scale^6

theorem scale_pos : 0 < scale := by decide
theorem delta_bounds : 48 ≤ delta ∧ delta ≤ 49 := by decide +kernel

theorem equation {x y : ℚ} (h : OnCurve x y) :
    y^2 = x^3-432*(k:ℚ)^2 := by
  have e := (Affine.equation_iff' ..).mp h.1
  simp [W,WeierstrassCurve.map] at e
  linarith only [e]

theorem scaled {x y : ℚ} (h : OnCurve x y) :
    (y/scale^3)^2 = (x/scale^2)^3 - delta := by
  unfold delta
  field_simp [scale_pos.ne']
  linear_combination equation h

abbrev coord (i : Fin 11) (j : Fin 3) := castV ℚ (vectors i) j / castV ℚ (vectors i) 2
abbrev ax (i : Fin 11) := coord i 0 / scale^2
abbrev ay (i : Fin 11) := coord i 1 / scale^3

def deficit (a x : ℚ) := (a-11/2)*x^2+(a^2+11*a)*x-2*delta-(11/2)*a^2

theorem chord_bound {x y a b : ℚ} (e : y^2=x^3-delta) (f : b^2=a^3-delta)
    (ne : x≠a) (h : deficit a x ≤ 2*b*y) : ((y-b)/(x-a))^2-x-a ≤ 11/2 := by
  rw [div_pow,sub_le_iff_le_add,sub_le_iff_le_add,div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  unfold deficit at h
  nlinarith only [e,f,h]

def testPoly (x : ℚ) := (4*x^2+169*x-555)/50

/- A rational quadratic minorant of the ordinate on [11/2, 10].
The quartic is expressed in a nonnegative Bernstein basis. -/
theorem middle {x y : ℚ} (e : y^2=x^3-delta) (yn : 0≤y) (lo : 11/2≤x) (hi : x≤10) :
    deficit (ax 2) x ≤ 2*ay 2*y := by
  have l : 0≤x-11/2 := sub_nonneg.mpr lo
  have u : 0≤10-x := sub_nonneg.mpr hi
  have p : 0 ≤ x^3-49-(testPoly x)^2 := by
    calc
      0 ≤ (191669/4100625 : ℚ)*(10-x)^4 +
          (1050932/4100625)*(x-11/2)*(10-x)^3 +
          (449353/1366875)*(x-11/2)^2*(10-x)^2 +
          (120028/820125)*(x-11/2)^3*(10-x) +
          (3404/164025)*(x-11/2)^4 := by positivity
      _ = _ := by unfold testPoly; ring
  have ylo : testPoly x ≤ y := le_of_sq_le_sq (by linarith only [p,e,delta_bounds.2]) yn
  let a := ax 2
  let b := ay 2
  let c := a-11/2-2*b*(4/50)
  have c0 : 0 ≤ 2*b*(-555/50)+2*delta+11/2*a^2 := by
    decide +kernel
  have c1 : 0 ≤ 2*b*(169/50)-(a^2+11*a)-10*c := by
    decide +kernel
  have c2 : 0 ≤ c := by decide +kernel
  have x0 : 0 ≤ x := by linarith
  have bound : 0 ≤ 2*b*testPoly x-deficit a x := by
    calc
      0 ≤ (2*b*(-555/50)+2*delta+11/2*a^2) +
          (2*b*(169/50)-(a^2+11*a)-10*c)*x + c*x*(10-x) := by positivity
      _ = _ := by unfold c deficit testPoly; ring
  exact (sub_nonneg.mp bound).trans (mul_le_mul_of_nonneg_left ylo (by decide +kernel))

theorem outer {x y : ℚ} (e : y^2=x^3-delta) (yn : 0≤y) (lo : 10≤x) :
    deficit (ax 5) x ≤ 2*ay 5*y := by
  have t : 0≤x-10 := sub_nonneg.mpr lo
  have p : 0 ≤ x^3-delta-(4*x-19/2)^2 := by
    calc
      0 ≤ (x-10)^3+14*(x-10)^2+56*(x-10)+(279/4-delta) := by
        have : 0 ≤ 279/4-delta := by linarith [delta_bounds.2]
        positivity
      _ = _ := by ring
  have ylo : 4*x-19/2 ≤ y := le_of_sq_le_sq (by linarith only [p,e]) yn
  let a := ax 5
  let b := ay 5
  have c0 : 0 ≤ 61*b-deficit a 10 := by
    decide +kernel
  have c1 : 0 ≤ 8*b-20*(a-11/2)-(a^2+11*a) := by
    decide +kernel
  have c2 : 0 ≤ 11/2-a := by decide +kernel
  have bound : 0 ≤ 2*b*(4*x-19/2)-deficit a x := by
    calc
      0 ≤ 61*b-deficit a 10 + (8*b-20*(a-11/2)-(a^2+11*a))*(x-10) +
          (11/2-a)*(x-10)^2 := by positivity
      _ = _ := by unfold deficit; ring
  exact (sub_nonneg.mp bound).trans (mul_le_mul_of_nonneg_left ylo (by decide +kernel))

def Small : Aff ℚ → Prop
  | .zero => False
  | .some x .. => x/scale^2 ≤ 11/2

theorem chord_small {x y a b : ℚ} {h : OnCurve x y}
    {f : OnCurve a b} (ne : x/scale^2 ≠ a/scale^2)
    (le : ((y/scale^3-b/scale^3)/(x/scale^2-a/scale^2))^2-x/scale^2-a/scale^2 ≤ 11/2) :
    Small (Affine.Point.some x y h + Affine.Point.some a b f) := by
  have xn : x ≠ a := fun e => ne (congrArg (fun x => x/scale^2) e)
  rw [Affine.Point.add_of_X_ne xn]
  simp only [Small,Affine.slope_of_X_ne xn,Affine.addX]
  have a1 : (Wf ℚ).a₁ = 0 := rfl
  have a2 : (Wf ℚ).a₂ = 0 := rfl
  rw [a1,a2,zero_mul,add_zero,sub_zero]
  convert le using 1
  field_simp [scale_pos.ne',sub_ne_zero.mpr ne,sub_ne_zero.mpr xn]

theorem cover_pos {x y : ℚ} (h : OnCurve x y) (yn : 0≤y) :
    ∃ i, Small (Affine.Point.some x y h + center i) := by
  by_cases hx : x/scale^2 ≤ 11/2
  · exact ⟨0, by simpa [show center 0 = 0 by rfl,Small] using hx⟩
  have yn' : 0 ≤ y/scale^3 := div_nonneg yn (pow_nonneg scale_pos.le _)
  by_cases hi : x/scale^2 ≤ 10
  · have a : (10:ℚ) < ax 2 := by decide +kernel
    have ne : x/scale^2 ≠ ax 2 := ne_of_lt (hi.trans_lt a)
    refine ⟨1, ?_⟩
    change Small (Affine.Point.some x y h + Affine.Point.some (coord 2 0) (coord 2 1) (goodQ 2).affine)
    exact chord_small ne (chord_bound (scaled h) (scaled (goodQ 2).affine) ne
      (middle (scaled h) yn' (le_of_not_ge hx) hi))
  · have a : ax 5 < (10:ℚ) := by decide +kernel
    have ne : x/scale^2 ≠ ax 5 := ne_of_gt (a.trans (lt_of_not_ge hi))
    refine ⟨2, ?_⟩
    change Small (Affine.Point.some x y h + Affine.Point.some (coord 5 0) (coord 5 1) (goodQ 5).affine)
    exact chord_small ne (chord_bound (scaled h) (scaled (goodQ 5).affine) ne
      (outer (scaled h) yn' (le_of_not_ge hi)))

theorem toAff_projective {F : Type*} [Field F] [DecidableEq F] (A : Aff F) :
    toAff A.toProjective = A := (toAff (F := F)).apply_symm_apply A

theorem cover (P : EC ℚ) (ne : P ≠ 0) : ∃ b a, Small (toAff (shift b a P)) := by
  have sh (b : Bool) (a : Fin 3) :
      toAff (shift b a P) = (if b then toAff P else -toAff P) + center a := by
    rw [shift,map_add,toAff_projective]
    cases b <;> simp [signed, map_neg]
  rcases hp : toAff P with _ | ⟨x,y,h⟩
  · exact (ne ((toAff (F := ℚ)).injective (hp.trans (map_zero toAff).symm))).elim
  by_cases y0 : 0≤y
  · obtain ⟨a,ha⟩ := cover_pos h y0
    exact ⟨true,a,by simpa only [sh,hp,if_true] using ha⟩
  · have h' : OnCurve x (-y) := by
      unfold OnCurve
      simpa [Affine.negY,W,WeierstrassCurve.map] using (Affine.nonsingular_neg x y).mpr h
    have n : -Affine.Point.some x y h = Affine.Point.some x (-y) h' := by
      simp [Affine.Point.neg_some,Affine.negY,W,WeierstrassCurve.map]
    obtain ⟨a,ha⟩ := cover_pos h' (neg_nonneg.mpr (le_of_not_ge y0))
    exact ⟨false,a,by simpa only [sh,hp,Bool.false_eq_true,if_false,n] using ha⟩

open AdditiveCombinatorics Filter

abbrev Pair := ℚ × ℚ

def fractions (x y : ℚ) : Pair :=
  ((36*(k:ℚ)+y)/(6*x),(36*(k:ℚ)-y)/(6*x))

def cubes : Aff ℚ → Pair
  | .zero => (0,0)
  | .some x y _ => fractions x y

theorem positive {x y : ℚ} (h : OnCurve x y) :
    0 < x := by
  by_contra! hn
  have np := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hn
  have kp : (0:ℚ) < 432*(k:ℚ)^2 := by norm_num [k]
  nlinarith only [np,kp,sq_nonneg y,equation h]

theorem fractions_data {x y : ℚ} (h : OnCurve x y) (small : x/scale^2≤11/2) :
    0 ≤ (fractions x y).1 ∧ 0 ≤ (fractions x y).2 ∧
      (fractions x y).1^3+(fractions x y).2^3=(k:ℚ) := by
  have xp := positive h
  have sp := pow_pos scale_pos 3
  have b := pow_le_pow_left₀ (div_nonneg xp.le (pow_nonneg scale_pos.le _)) small 3
  have q : |y/scale^3| ≤ 12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [b,scaled h,delta_bounds.1]
  have hi : 12*scale^3 ≤ 36*(k:ℚ) := by decide +kernel
  obtain ⟨l,r⟩ := abs_le.mp q
  have yl := (le_div_iff₀ sp).mp l
  have yr := (div_le_iff₀ sp).mp r
  refine ⟨div_nonneg (by linarith only [hi,yl]) (by positivity),
    div_nonneg (by linarith only [hi,yr]) (by positivity), ?_⟩
  unfold fractions
  dsimp
  field_simp [xp.ne']
  linear_combination 216*(k:ℚ)*equation h

theorem cubes_inj {A B : Aff ℚ} (a : Small A) (b : Small B) (e : cubes A = cubes B) : A = B := by
  rcases A with _ | ⟨x,y,h⟩ <;> rcases B with _ | ⟨u,v,f⟩
  all_goals try contradiction
  have hx := (positive h).ne'
  have hu := (positive f).ne'
  have e₁ : (36*(k:ℚ)+y)/(6*x) = (36*(k:ℚ)+v)/(6*u) := congrArg Prod.fst e
  have e₂ : (36*(k:ℚ)-y)/(6*x) = (36*(k:ℚ)-v)/(6*u) := congrArg Prod.snd e
  field_simp [hx,hu] at e₁ e₂
  norm_num [k] at e₁ e₂
  have xu : x=u := by linarith only [e₁,e₂]
  subst u
  have yv : y=v := mul_right_cancel₀ hx (by linarith only [e₁])
  subst v
  rfl

structure Triple where
  a : ℕ
  b : ℕ
  d : ℕ

def Triple.val (t : Triple) : Pair := ((t.a:ℚ)/t.d,(t.b:ℚ)/t.d)

/- The two fractions share the absolute value of the same integral
projective coordinate, multiplied by six. -/
theorem withDen {P : EC ℚ} {v : Vec ℤ} {H : ℕ} (rep : Rep P v)
    (h : Bounded v H) (s : Small (toAff P)) :
    ∃ t : Triple, 0<t.d ∧ t.d≤6*H ∧ t.val=cubes (toAff P) ∧
      t.val.1^3+t.val.2^3=(k:ℚ) := by
  rcases e : toAff P with _ | ⟨x,y,ns⟩
  · simp only [e,Small] at s
  have eq : P = (Affine.Point.some x y ns).toProjective :=
    (toAff (F:=ℚ)).injective (e.trans (toAff_projective _).symm)
  have q : P.point = ⟦![x,y,1]⟧ := congrArg Point.point eq
  have equiv := Quotient.eq.mp (q.symm.trans rep)
  let X : ℚ := castV ℚ v 0
  let Y : ℚ := castV ℚ v 1
  let Z : ℚ := castV ℚ v 2
  have z : Z ≠ 0 := (Z_eq_zero_of_equiv equiv).not.mp one_ne_zero
  have xx : x*Z=X := by simpa only [fin3_def_ext,mul_one] using X_eq_of_equiv equiv
  have yy : y*Z=Y := by simpa only [fin3_def_ext,mul_one] using Y_eq_of_equiv equiv
  have xp := (positive ns).ne'
  have xnz : v 0 ≠ 0 := by
    have hx : X ≠ 0 := xx ▸ mul_ne_zero xp z
    change (v 0 : ℚ) ≠ 0 at hx
    exact_mod_cast hx
  let d : ℤ := 6*v 0
  let num (c : ℤ) := 36*(k:ℤ)*v 2+c*v 1
  let t : Triple := ⟨(num 1).natAbs,(num (-1)).natAbs,d.natAbs⟩
  have dpos : 0 < t.d := Int.natAbs_pos.mpr (mul_ne_zero (by decide) xnz)
  have db : t.d ≤ 6*H := by
    change (6*v 0).natAbs ≤ 6*H
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (h 0)
  obtain ⟨fa,fb,f⟩ := fractions_data ns (by simpa only [e,Small] using s)
  have frac (c : ℤ) (hc : 0 ≤ (36*(k:ℚ)+(c:ℚ)*y)/(6*x)) :
      ((num c).natAbs:ℚ)/(d.natAbs:ℚ) = (36*(k:ℚ)+(c:ℚ)*y)/(6*x) := by
    rw [Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,←abs_div,←abs_of_nonneg hc]
    unfold num d
    push_cast
    change |(36*(k:ℚ)*Z+(c:ℚ)*Y)/(6*X)| = _
    rw [←xx,←yy]
    congr 1
    field_simp [z,xp]
  have tv : t.val = fractions x y := Prod.ext
    (by simpa [t,Triple.val,fractions] using frac 1 (by simpa [fractions] using fa))
    (by simpa [t,Triple.val,fractions,sub_eq_add_neg] using frac (-1) (by simpa [fractions,sub_eq_add_neg] using fb))
  exact ⟨t,dpos,db,tv,by simpa only [tv] using f⟩

theorem boundedCubes : ∃ B : ℕ, 2 ≤ B ∧ ∀ N : ℕ, 0<N →
    ∃ p : Fin (N^11) → Triple, Function.Injective (Triple.val ∘ p) ∧
      ∀ i, 0<(p i).d ∧ (p i).d≤B^(N^2) ∧ (p i).val.1^3+(p i).val.2^3=(k:ℚ) := by
  classical
  obtain ⟨B,hB,bb⟩ := box
  refine ⟨6*B^4,by nlinarith [Nat.le_self_pow (by decide : 4 ≠ 0) B], ?_⟩
  intro N hn
  let I := Fin 11 → Fin (2*N)
  let coeff (i : I) (j : Fin 11) := (i j).val + 1
  let point (i : I) := combo (coeff i)
  have pinj : Function.Injective point := by
    intro i j e
    have e' := independent e
    funext a
    exact Fin.ext (Nat.succ.inj (congrFun e' a))
  have nz (i : I) : point i ≠ 0 := by
    intro e
    have e' : coeff i = fun _ => 0 := independent (by simpa using e)
    have h := congrFun e' 0
    simp [coeff] at h
  choose sign area hs using fun i : I => cover (point i) (nz i)
  let tag (i : I) := (sign i,area i)
  have card : Fintype.card (Bool × Fin 3) * N^11 ≤ Fintype.card I := by
    simp [I,mul_pow]
    omega
  obtain ⟨c,hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f:=tag) card
  let S := (Finset.univ : Finset I).filter fun i => tag i = c
  have enough : N^11 ≤ Fintype.card S := by rwa [Fintype.card_coe]
  let emb : Fin (N^11) ↪ S := (Fin.castLEEmb enough).trans (Fintype.equivFin S).symm.toEmbedding
  let idx (i : Fin (N^11)) : I := (emb i).val
  let shifted (i : Fin (N^11)) := shift c.1 c.2 (point (idx i))
  have small (i : Fin (N^11)) : Small (toAff (shifted i)) := by
    have e : tag (idx i) = c := (Finset.mem_filter.mp (emb i).property).2
    simpa only [shifted,← e,tag] using hs (idx i)
  choose v hv vb using fun i : Fin (N^11) =>
    bb (2*N) (by omega) (coeff (idx i)) (fun j => ((idx i) j).isLt) c.1 c.2
  choose p pp pd pe ps using fun i : Fin (N^11) => withDen (hv i) (vb i) (small i)
  refine ⟨p, ?_, fun i => ⟨pp i,(pd i).trans ?_,ps i⟩⟩
  · intro i j e
    have f : shifted i = shifted j := (toAff (F:=ℚ)).injective
      (cubes_inj (small i) (small j) ((pe i).symm.trans (e.trans (pe j))))
    exact emb.injective (Subtype.ext (pinj ((signed c.1).injective (add_right_cancel f))))
  · rw [show (2*N)^2=4*N^2 by ring,mul_pow,←pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (pow_ne_zero _ hn.ne') 6)

theorem count {K D : ℕ} (hD : 0<D) (p : Fin K → Triple)
    (inj : Function.Injective (Triple.val ∘ p))
    (h : ∀ i, 0<(p i).d ∧ (p i).d ∣ D ∧ (p i).val.1^3+(p i).val.2^3=(k:ℚ)) :
    K ≤ sumRep Erdos829.cubes (k*D^3) := by
  classical
  let a (i : Fin K) := (p i).a*(D/(p i).d)
  let b (i : Fin K) := (p i).b*(D/(p i).d)
  have clear (i : Fin K) : ((D/(p i).d : ℕ):ℚ) = (D:ℚ)/(p i).d := by
    apply (eq_div_iff (by exact_mod_cast (h i).1.ne')).mpr
    exact_mod_cast Nat.div_mul_cancel (h i).2.1
  have ha (i) : (a i:ℚ) = (D:ℚ)*(p i).val.1 := by simp [a,clear,Triple.val,←mul_div_assoc,mul_comm]
  have hb (i) : (b i:ℚ) = (D:ℚ)*(p i).val.2 := by simp [b,clear,Triple.val,←mul_div_assoc,mul_comm]
  let f (i : Fin K) := ((a i)^3,(b i)^3)
  have add (i : Fin K) : (f i).1+(f i).2=k*D^3 := by
    have eq : (a i:ℚ)^3+(b i:ℚ)^3=(k:ℚ)*(D:ℚ)^3 := by
      rw [ha,hb,mul_pow,mul_pow,←mul_add,(h i).2.2,mul_comm]
    exact_mod_cast eq
  have fi : Function.Injective f := by
    intro i j e
    have aeq := Nat.pow_left_injective (by decide : 3 ≠ 0) (congrArg Prod.fst e)
    have beq := Nat.pow_left_injective (by decide : 3 ≠ 0) (congrArg Prod.snd e)
    have get {x y : ℕ} {u v : ℚ} (xy : x=y) (hx : (x:ℚ)=D*u) (hy : (y:ℚ)=D*v) : u=v := by
      rw [xy,hy] at hx
      exact mul_left_cancel₀ (by exact_mod_cast hD.ne') hx.symm
    exact inj (Prod.ext (get aeq (ha _) (ha _)) (get beq (hb _) (hb _)))
  rw [sumRep_def]
  simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card_of_injOn
    (s := Finset.univ) f (fun i _ => Finset.mem_filter.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (add i), ⟨a i,rfl⟩,⟨b i,rfl⟩⟩)
    (fun _ _ _ _ e => fi e)

theorem logBound {L : ℝ} {n N : ℕ} (hL : 0<L) (hn : 1≤n) (h : Real.log n ≤ L*(N:ℝ)^13) :
    (L^(11/13 : ℝ))⁻¹*(Real.log n)^(11/13 : ℝ) ≤ (N:ℝ)^11 := by
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have p := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hn)) h (by norm_num : (0:ℝ) ≤ 11/13)
  rw [Real.mul_rpow hL.le (pow_nonneg N0 13),←Real.rpow_natCast_mul N0] at p
  norm_num at p
  rwa [inv_mul_eq_div,div_le_iff₀ (Real.rpow_pos_of_pos hL _),mul_comm]

end OMA.Stewart

open OMA.Stewart AdditiveCombinatorics Filter in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @Erdos829.variants.stewart := by
  obtain ⟨B,b,pts⟩ := boundedCubes
  let L : ℝ := 106 * Real.log B
  have hL : 0 < L := mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))
  refine ⟨(L^(11/13 : ℝ))⁻¹,inv_pos.mpr (Real.rpow_pos_of_pos hL _),frequently_atTop.2 ?_⟩
  intro t
  let N := t+1
  have hn : 0<N := Nat.succ_pos _
  obtain ⟨p,inj,h⟩ := pts N hn
  let D := N*∏ i, (p i).d
  have pp : 0 < ∏ i, (p i).d := Finset.prod_pos fun i _ => (h i).1
  have hD : 0<D := Nat.mul_pos hn pp
  let n := k*D^3
  have Nn : N≤n :=
    (Nat.le_mul_of_pos_right _ pp).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) D).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < k)))
  have nBound : n ≤ B^(106*N^13) := by
    have Nb : N ≤ B^(N^2) := (N.lt_two_pow_self.le.trans (Nat.pow_le_pow_left b _)).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) N))
    have pd : ∏ i, (p i).d ≤ (B^(N^2))^(N^11) := by
      simpa using Finset.prod_le_prod' (s:=Finset.univ) (g:=fun _ : Fin (N^11) => B^(N^2))
        (fun i _ => (h i).2.1)
    have kb : k≤B^100 := (by decide : k≤2^100).trans (Nat.pow_le_pow_left b _)
    calc
      n ≤ B^100 * (B^(N^2) * (B^(N^2))^(N^11))^3 :=
        Nat.mul_le_mul kb (Nat.pow_le_pow_left (Nat.mul_le_mul Nb pd) _)
      _ = B^(100+(N^2+N^13)*3) := by
        rw [←pow_mul,←pow_add,←pow_mul,←pow_add,←pow_add N 2 11]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by omega)
        have h1 := Nat.one_le_pow 13 N hn
        have h2 := Nat.pow_le_pow_right hn (by decide : 2 ≤ 13)
        omega
  have reps := count hD p inj (fun i => ⟨(h i).1,
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (p j).d) (Finset.mem_univ i)) N,(h i).2.2⟩)
  refine ⟨n,by omega,?_⟩
  have nr : (0:ℝ) < n := by exact_mod_cast hn.trans_le Nn
  have logn := Real.log_le_log nr (show (n:ℝ) ≤ (B:ℝ)^(106*N^13) by exact_mod_cast nBound)
  rw [Real.log_pow] at logn
  have logn' : Real.log n ≤ L*(N:ℝ)^13 := by push_cast at logn; dsimp [L]; linarith
  exact (logBound hL (hn.trans_le Nn) logn').trans (by exact_mod_cast reps)
