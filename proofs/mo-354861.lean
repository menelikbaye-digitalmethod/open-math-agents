import OMAStatements.S_mo_354861

/-!
The coordinates of the geometric sums in the basis of powers of the root are
polynomials in the radicand over the prime field. Specializing the radicand
to zero gives a triangular coordinate matrix with diagonal entries one.
The actual radicand is transcendental over the prime field, since every
element algebraic over that field is a pth power in its own simple extension.
-/

namespace OMA.P_mo_354861

open Polynomial

variable {p : ℕ} [Fact p.Prime]

def residue (n : ℕ) : Fin p := ⟨n % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

noncomputable def entry (i j : Fin p) : (ZMod p)[X] :=
  if j.val = 0 then (if i.val = 0 then 1 else 0)
  else ∑ k : Fin p, if k.val ≠ 0 ∧ i = residue (j.val * k.val)
      then X ^ (j.val * k.val / p) else 0

noncomputable def coordinates : Matrix (Fin p) (Fin p) ((ZMod p)[X]) := entry

theorem eval_entry_offdiag (i j : Fin p) (hij : i < j) :
    (entry i j).eval 0 = 0 := by
  have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
  change (evalRingHom (0 : ZMod p)) (entry i j) = 0
  rw [entry, if_neg hj, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with h
  · have hlow := Nat.le_mul_of_pos_right j.val (Nat.pos_of_ne_zero h.1)
    have heq := Nat.mod_add_div (j.val * k.val) p
    have hres : i.val = j.val * k.val % p := congrArg Fin.val h.2
    have hpos : j.val * k.val / p ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero, add_zero, ← hres] at heq
      have : i.val < j.val := hij
      omega
    simp [eval_X_pow, zero_pow hpos]
  · simp

theorem eval_entry_diag (i : Fin p) : (entry i i).eval 0 = 1 := by
  by_cases hi : i.val = 0
  · simp [entry, hi]
  · change (evalRingHom (0 : ZMod p)) (entry i i) = 1
    rw [entry, if_neg hi, map_sum]
    let unitIndex : Fin p := ⟨1, (Fact.out : p.Prime).one_lt⟩
    rw [Finset.sum_eq_single unitIndex]
    · have hmod : residue i.val = i := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt i.isLt
      simp [unitIndex, hmod, Nat.div_eq_of_lt i.isLt]
    · intro k _ hk
      split_ifs with h
      · have heq := Nat.mod_add_div (i.val * k.val) p
        have hres : i.val = i.val * k.val % p := congrArg Fin.val h.2
        have hpos : i.val * k.val / p ≠ 0 := by
          intro hzero
          rw [hzero, mul_zero, add_zero, ← hres] at heq
          apply hk
          apply Fin.ext
          change k.val = 1
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi)
            (heq.symm.trans (Nat.mul_one _).symm)
        simp [eval_X_pow, zero_pow hpos]
      · simp
    · simp

theorem det_ne_zero : (coordinates (p := p)).det ≠ 0 := by
  let B := (coordinates (p := p)).map (evalRingHom (0 : ZMod p))
  have hB : B.IsLowerTriangular := by
    intro i j hij
    exact eval_entry_offdiag i j hij
  have hdet : B.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular B hB]
    apply Finset.prod_eq_one
    intro i _
    exact eval_entry_diag i
  intro hz
  have : B.det = 0 := by
    change ((evalRingHom (0 : ZMod p)).mapMatrix coordinates).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  exact zero_ne_one (this.symm.trans hdet)

theorem radicand_transcendental {F : Type} [Field F] [CharP F p]
    [Algebra (ZMod p) F] (a : F) (ha : ∀ b : F, b ^ p ≠ a) :
    Transcendental (ZMod p) a := by
  intro ha_alg
  let E := IntermediateField.adjoin (ZMod p) ({a} : Set F)
  letI : Algebra.IsAlgebraic (ZMod p) E :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic _ _).2 (by simpa using ha_alg)
  letI : CharP E p := charP_of_injective_algebraMap' (ZMod p) p
  letI : PerfectField E := Algebra.IsAlgebraic.perfectField (ZMod p)
  letI : PerfectRing E p := PerfectField.toPerfectRing p
  let aE : E := ⟨a, IntermediateField.subset_adjoin _ _ (Set.mem_singleton a)⟩
  obtain ⟨b, hb⟩ := (PerfectRing.bijective_frobenius (R := E) (p := p)).surjective aE
  exact ha (b : F) (congrArg (fun z : E => (z : F)) hb)

theorem geometric_power {K : Type} [Field K] [CharP K p] (z : K) :
    (z - 1) ^ (p - 1) = ∑ k : Fin p, z ^ k.val := by
  rw [Fin.sum_univ_eq_sum_range]
  by_cases hz : z = 1
  · subst z
    simp [Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hz)
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le,
      sub_pow_char, one_pow]

theorem coordinate_sum {F K : Type} [Field F] [Field K] [Algebra F K] [CharP K p]
    [Algebra (ZMod p) F] {a : F} {x : K} (hx : x ^ p = algebraMap F K a) (j : Fin p) :
    (∑ i : Fin p, aeval a (entry i j) • x ^ i.val) =
      if j.val = 0 then 1 else (x ^ j.val - 1) ^ (p - 1) - 1 := by
  let origin : Fin p := ⟨0, (Fact.out : p.Prime).pos⟩
  have hzero (i : Fin p) : i.val = 0 ↔ i = origin := by
    change i.val = origin.val ↔ i = origin
    exact Fin.ext_iff.symm
  by_cases hj : j.val = 0
  · simp_rw [entry, if_pos hj, hzero]
    simp only [apply_ite, map_one, map_zero, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, origin, pow_zero]
  · rw [if_neg hj, geometric_power]
    simp_rw [entry, if_neg hj, map_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    have hcalc (k : Fin p) :
        (∑ i : Fin p, aeval a (if k.val ≠ 0 ∧ i = residue (j.val * k.val)
            then (X : (ZMod p)[X]) ^ (j.val * k.val / p) else 0) • x ^ i.val) =
          (if k.val = 0 then 0 else (x ^ j.val) ^ k.val) := by
      by_cases hk : k.val = 0
      · simp [hk]
      · have hpred (i : Fin p) :
            (k.val ≠ 0 ∧ i = residue (j.val * k.val)) ↔ i = residue (j.val * k.val) :=
          and_iff_right hk
        simp only [hpred, if_neg hk, apply_ite, aeval_X_pow, map_zero, ite_smul,
          zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [Algebra.smul_def, map_pow, ← hx, ← pow_mul, mul_comm, ← pow_add, ← pow_mul]
        exact congrArg (fun n : ℕ => x ^ n) (Nat.mod_add_div (j.val * k.val) p)
    simp_rw [hcalc]
    have hsplit (k : Fin p) : (x ^ j.val) ^ k.val =
        (if k.val = 0 then 0 else (x ^ j.val) ^ k.val) + (if k = origin then 1 else 0) := by
      by_cases he : k = origin
      · subst k
        simp [origin]
      · simp only [hzero, he, if_false, add_zero]
    have hsum : (∑ k : Fin p, (x ^ j.val) ^ k.val) =
        (∑ k : Fin p, if k.val = 0 then 0 else (x ^ j.val) ^ k.val) + 1 := by
      calc
        _ = ∑ k : Fin p, ((if k.val = 0 then 0 else (x ^ j.val) ^ k.val) +
            (if k = origin then 1 else 0)) := Finset.sum_congr rfl (fun k _ => hsplit k)
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsum, add_sub_cancel_right]

end OMA.P_mo_354861

theorem OMA.solution : type_of% @OMA.S_mo_354861.main := by
  intro p hp F K _ _ _ _ a x ha hx
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP K p := charP_of_injective_algebraMap' F p
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  open Polynomial OMA.P_mo_354861 in
    have hm : (minpoly F x).natDegree = p := by
      rw [← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp ha)
        (by simp [hx]) (monic_X_pow_sub_C a hp.ne_zero), natDegree_X_pow_sub_C]
    have powLI : LinearIndependent F (fun i : Fin p => x ^ i.val) := by
      rw [← hm]
      exact linearIndependent_pow x
    let A : Matrix (Fin p) (Fin p) F := (coordinates (p := p)).map (aeval a)
    have hdet : A.det ≠ 0 := by
      intro hz
      exact det_ne_zero ((transcendental_iff.mp (radicand_transcendental a ha)) _ (by
        change (aeval a).toRingHom (coordinates (p := p)).det = 0
        rw [RingHom.map_det]
        exact hz))
    have hAI : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hdet.isUnit)
    let v : Fin p → K := fun i => if i.val = 0 then 1 else (x ^ i.val - 1) ^ (p - 1)
    let w : Fin p → K := fun j => ∑ i : Fin p, A i j • x ^ i.val
    have hw (j : Fin p) : w j = v j - (if j.val = 0 then 0 else 1) := by
      change (∑ i : Fin p, aeval a (entry i j) • x ^ i.val) = _
      rw [coordinate_sum hx]
      by_cases hj : j.val = 0 <;> simp only [v, hj, if_true, if_false, sub_zero]
    have hwLI : LinearIndependent F w := by
      refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
      have hc' : ∑ i : Fin p, (A.mulVec c i) • x ^ i.val = 0 := by
        change (∑ i : Fin p, (∑ j : Fin p, A i j * c j) • x ^ i.val) = 0
        simp_rw [Finset.sum_smul, mul_comm (A _ _), ← smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.smul_sum]
        exact hc
      have heq : A.mulVec c = 0 := funext fun i => Fintype.linearIndependent_iff.mp powLI _ hc' i
      exact congrFun (hAI (by simpa using heq : A.mulVec c = A.mulVec 0)) j
    change LinearIndependent F v
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    let origin : Fin p := ⟨0, hp.pos⟩
    have hzero (i : Fin p) : i.val = 0 ↔ i = origin := by
      change i.val = origin.val ↔ i = origin
      exact Fin.ext_iff.symm
    let extra : F := ∑ i : Fin p, if i = origin then 0 else c i
    have hcomp (i : Fin p) : v i = w i + (if i = origin then 0 else 1) := by
      simp only [hw, hzero, sub_add_cancel]
    have hwzero : w origin = 1 := by simp [hw, v, origin]
    have hrelation : ∑ i : Fin p, (c i + if i = origin then extra else 0) • w i = 0 := by
      simp_rw [hcomp, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero] at hc
      simpa [add_smul, Finset.sum_add_distrib, ite_smul, extra, hwzero, Finset.sum_smul] using hc
    have hrest (i : Fin p) (hi : i ≠ origin) : c i = 0 := by
      simpa [hi] using Fintype.linearIndependent_iff.mp hwLI _ hrelation i
    by_cases hj : j = origin
    · subst j
      have hextra : extra = 0 := Finset.sum_eq_zero fun i _ => by split_ifs with hi <;> simp [hrest, hi]
      simpa [hextra] using Fintype.linearIndependent_iff.mp hwLI _ hrelation origin
    · exact hrest j hj
