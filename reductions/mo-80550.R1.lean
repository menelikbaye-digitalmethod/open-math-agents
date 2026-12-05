import OMAStatements.S_mo_80550
import Mathlib

/-!
MathOverflow 80550, from the question communicated by William Wu.
Source https://mathoverflow.net/questions/80550/are-each-of-these-functions-injective-on-their-domains

Two unequal pairs with equal values would give a strictly nested pair of
intervals. Let i, v, r be the lengths of its left margin, inner interval,
and right margin, w their sum, and t, s the distances to the ends of the
Pascal row. Write P(h,z) = (z+1)...(z+h). Equality becomes
R_i(t) = R_r(s), where R_j(x) = P(w,x)^v / P(v,x+j)^w.
The forbidden symmetry excludes t = s. Equal margins are impossible,
and reflection allows i < r. The function R_r is strictly increasing,
approaches 1, and stays below 1. The left margin test R_i(t) < 1
has only finitely many t for each shape. Each surviving t needs just
one integer test, at the first s with R_i(t) ≤ R_r(s). All widths up to eight
are eliminated exactly, for every Pascal row.

H1 treats the ordinary rational adjacent-entry ratio. H2 treats inner
intervals of length at least two. Both ask whether the integer products
strictly cross at that candidate. The argument also gives eventual
injectivity on every fixed range of widths.
-/ 

namespace OMA.R_mo_80550_R1
open Polynomial Finset Filter Set
open OMA.S_mo_80550
open scoped Topology
noncomputable section

def H1 : Prop :=
  ∀ i r : ℕ, 0 < i → i < r → ∀ t : ℕ,
  let w := i + 1 + r
  let P (z : ℕ) := ∏ k ∈ range w, (z+k+1)
  8 < w → P t < (t+i+1)^w →
  let k := sInf {s : ℕ | P t * (s+r+1)^w ≤ P s * (t+i+1)^w}
  P t * (k+r+1)^w < P k * (t+i+1)^w

def H2 : Prop :=
  ∀ i v r : ℕ, 0 < i → 2 ≤ v → i < r → ∀ t : ℕ,
  let w := i+v+r
  let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
  8 < w → P w t ^ v < P v (t+i) ^ w →
  let k := sInf {s : ℕ | P w t ^ v * P v (s+r)^w ≤ P w s ^ v * P v (t+i)^w}
  P w t ^ v * P v (k+r)^w < P w k ^ v * P v (t+i)^w
 
section ReductionProof

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 4000 in
lemma reduction_and_fixed_width :
    (H1 → H2 → type_of% @OMA.S_mo_80550.main) ∧
    (∀ W : ℕ, ∃ N, ∀ n ≥ N, Set.InjOn (f n)
      {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 ≤ n ∧ p.1 + p.2 ≠ n ∧ p.2 - p.1 ≤ W}) ∧
    (∀ i v r : ℕ, 0 < v → i < r →
      let w := i + v + r
      let P (h z : ℕ) := ∏ k ∈ range h, (z + k + 1)
      {t : ℕ | P w t^v < P v (t+i)^w}.Finite ∧
      ∀ t : ℕ, P w t^v < P v (t+i)^w →
        ∃ s : ℕ, P w t^v * P v (s+r)^w ≤ P w s^v * P v (t+i)^w) := by
  classical
  have pow_value (n a b : ℕ) (hab : a < b) :
      f n (a,b) ^ (b-a) = (n.choose a : ℝ) / n.choose b := by
    unfold f
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n.choose a : ℝ) / n.choose b),
      Nat.cast_sub hab.le]
    have h : (b:ℝ) - a ≠ 0 := by exact_mod_cast (show (b:ℤ) - a ≠ 0 by omega)
    rw [one_div, inv_mul_cancel₀ h, Real.rpow_one]

  let w (n k : ℕ) : ℝ := Real.log ((k+1:ℝ)/(n-k))

  let M (n a b : ℕ) : ℝ :=
    ((Real.log (n.choose a)) - Real.log (n.choose b)) / ((b:ℝ)-a)

  have step (n k : ℕ) (hk : k < n) :
      Real.log (n.choose k) - Real.log (n.choose (k+1)) = w n k := by
    have h1 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk.le).ne'
    have h2 : (n.choose (k+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have h3 : (n:ℝ)-k ≠ 0 := by exact_mod_cast (show (n:ℤ) - k ≠ 0 by omega)
    dsimp only [w]
    rw [← Real.log_div h1 h2]
    congr 1
    rw [div_eq_div_iff h2 h3, ← Nat.cast_sub hk.le]
    exact_mod_cast (by simpa [mul_comm] using (Nat.choose_succ_right_eq n k).symm :
      n.choose k * (n-k) = (k+1) * n.choose (k+1))

  have w_lt {n a b : ℕ} (hab : a < b) (hbn : b < n) : w n a < w n b := by
    have h1 : (0:ℝ) < n - b := by exact_mod_cast (show (0:ℤ) < n-b by omega)
    have h2 : (0:ℝ) < n - a := by exact_mod_cast (show (0:ℤ) < n-a by omega)
    have hne : (a:ℝ) < b := by exact_mod_cast hab
    apply Real.strictMonoOn_log (div_pos (by positivity) h2) (div_pos (by positivity) h1)
    apply (div_lt_div_iff₀ h2 h1).mpr
    nlinarith [(show (0:ℝ) < (b-a)*(n+1) by positivity : (0:ℝ) < (b-a)*(n+1))]

  have telescopes {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
      (∑ i ∈ Ico a b, w n i) = Real.log (n.choose a) - Real.log (n.choose b) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hi : Finset.Ico a (b+1) = insert b (Finset.Ico a b) := by ext j; simp; omega
      rw [hi, Finset.sum_insert (by simp), ih (by omega), ← step n b (by omega)]
      ring

  have log_f (n a b : ℕ) (hab : a < b) (hbn : b ≤ n) :
      Real.log (f n (a,b)) = M n a b := by
    have h1 : 0 < (n.choose a : ℝ) := by exact_mod_cast Nat.choose_pos (hab.le.trans hbn)
    have h2 : 0 < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hbn
    simp only [f, M, Real.log_rpow (div_pos h1 h2), Real.log_div h1.ne' h2.ne']
    ring

  have consecutive_slope_lt {n a b c : ℕ} (hab : a < b) (hbc : b < c) (hcn : c ≤ n) :
      M n a b < M n b c := by
    have av1 : (∑ i ∈ Ico a b, w n i) < ∑ _i ∈ Ico a b, w n b := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.nonempty_Ico.mpr hab
      · intro i hi
        exact w_lt (Finset.mem_Ico.mp hi).2 (by omega)
    have av2 : (∑ _i ∈ Ico b c, w n b) ≤ ∑ i ∈ Ico b c, w n i := by
      apply Finset.sum_le_sum
      intro i hi
      rcases (Finset.mem_Ico.mp hi).1.eq_or_lt with e|h
      · rw [e]
      · exact (w_lt h ((Finset.mem_Ico.mp hi).2.trans_le hcn)).le
    have h1 : (0:ℝ) < b-a := by exact_mod_cast (show (0:ℤ)<b-a by omega)
    have h2 : (0:ℝ) < c-b := by exact_mod_cast (show (0:ℤ)<c-b by omega)
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab.le,
      Nat.cast_sub hbc.le, telescopes hab.le (hbc.le.trans hcn), telescopes hbc.le hcn] at av1 av2
    calc
      M n a b < w n b := (div_lt_iff₀ h1).mpr (by linarith)
      _ ≤ M n b c := (le_div_iff₀ h2).mpr (by linarith)

  have subdivide {n a b c : ℕ} (hab : a < b) (hbc : b < c) (hcn : c ≤ n) :
      M n a b < M n a c ∧ M n a c < M n b c := by
    have h1 : (0:ℝ) < b-a := by exact_mod_cast (show (0:ℤ)<b-a by omega)
    have h2 : (0:ℝ) < c-b := by exact_mod_cast (show (0:ℤ)<c-b by omega)
    have h3 : (0:ℝ) < c-a := by linarith
    have h := consecutive_slope_lt hab hbc hcn
    unfold M at *
    rw [div_lt_div_iff₀ h1 h2] at h
    exact ⟨(div_lt_div_iff₀ h1 h3).mpr (by linarith),(div_lt_div_iff₀ h3 h2).mpr (by linarith)⟩

  have endpoint_monotone {n a b c d : ℕ} (hab : a < b) (hcd : c < d) (hdn : d ≤ n)
      (hac : a ≤ c) (hbd : b ≤ d) (hdiff : (a,b) ≠ (c,d)) : f n (a,b) < f n (c,d) := by
    have h : M n a b < M n c d := by
      rcases hac.eq_or_lt with rfl|h
      · exact (subdivide hab (show b < d by by_contra! hh; exact hdiff (by congr 1; omega)) hdn).1
      rcases hbd.eq_or_lt with rfl|h'
      · exact (subdivide h hcd hdn).2
      · exact (subdivide hab h' hdn).1.trans (subdivide h hcd hdn).2
    rw [← log_f n a b hab (hbd.trans hdn), ← log_f n c d hcd hdn] at h
    have pos (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) : 0 < f n (u,v) := by
      apply Real.rpow_pos_of_pos
      exact div_pos (by exact_mod_cast Nat.choose_pos hu) (by exact_mod_cast Nat.choose_pos hv)
    exact (Real.log_lt_log_iff (pos _ _ (hab.le.trans (hbd.trans hdn)) (hbd.trans hdn))
      (pos _ _ (hcd.le.trans hdn) hdn)).mp h

  let U (i w : ℕ) : ℝ[X] := ∏ k ∈ range w, (X + C ((i:ℝ)+k+1))

  let R (i v w : ℕ) (t : ℕ) : ℝ := ((U 0 w).eval (t:ℝ))^v / ((U i v).eval (t:ℝ))^w

  have U_succ (i w : ℕ) : U i (w+1) = U i w * (X+C ((i:ℝ)+w+1)) := by simp [U,prod_range_succ]

  have U_info (i w : ℕ) : (U i w).Monic ∧ (U i w).natDegree = w ∧
      2*(U i w).nextCoeff = (w:ℝ)*(2*i+w+1) := by
    induction w with
    | zero => simp [U, nextCoeff]
    | succ w ih =>
      rcases ih with ⟨hm,hd,hc⟩
      have hf := monic_X_add_C ((i:ℝ)+w+1)
      rw [U_succ]
      refine ⟨hm.mul hf, by rw [natDegree_mul hm.ne_zero hf.ne_zero, hd, natDegree_X_add_C], ?_⟩
      rw [hm.nextCoeff_mul hf, nextCoeff_X_add_C, Nat.cast_succ]
      linarith

  have pow_next {P : ℝ[X]} (hm : P.Monic) (v : ℕ) : (P^v).nextCoeff = (v:ℝ)*P.nextCoeff := by
    induction v with
    | zero => simp [nextCoeff]
    | succ v ih => rw [pow_succ,(hm.pow v).nextCoeff_mul hm,ih,Nat.cast_succ]; ring

  have sign_of_next {A B : ℝ[X]} (ha : A.Monic) (hb : B.Monic)
      (hd : A.natDegree = B.natDegree) (hn : 0 < A.natDegree) (h : B.nextCoeff < A.nextCoeff) :
      ∀ᶠ t : ℕ in atTop, B.eval (t:ℝ) < A.eval (t:ℝ) := by
    let e := A.natDegree - 1
    have hc : (A-B).coeff e = A.nextCoeff-B.nextCoeff := by
      simp [e,nextCoeff_of_natDegree_pos hn, nextCoeff_of_natDegree_pos (hd ▸ hn), hd]
    have hdg : (A-B).natDegree ≤ e := by
      have hdeg : (A - B).degree < A.degree :=
        degree_sub_lt_left (by rw [degree_eq_natDegree ha.ne_zero, degree_eq_natDegree hb.ne_zero,hd]) ha.ne_zero (by rw [ha.leadingCoeff,hb.leadingCoeff])
      by_cases hab : A-B = 0
      · simp [hab]
      · have := (natDegree_lt_natDegree_iff hab).mpr hdeg
        dsimp [e]; omega
    have hdegree : (A-B).natDegree = e :=
      le_antisymm hdg (le_natDegree_of_ne_zero (by rw [hc]; linarith))
    have hlc : 0 < (A-B).leadingCoeff := by rw [leadingCoeff,hdegree,hc]; linarith
    obtain ⟨x,hx⟩ := (finite_setOfPred_isRoot (p := A-B) (by intro he; simp [he] at hlc)).bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt x
    filter_upwards [eventually_ge_atTop N] with t ht
    have hroot (y : ℝ) (hy : (A-B).IsRoot y) : y < (t:ℝ) :=
      (hx hy).trans_lt (hN.trans_le (by exact_mod_cast ht))
    simpa using (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hroot hlc.le)

  have U_pos (i w t : ℕ) : 0 < (U i w).eval (t : ℝ) := by
    simp [U,eval_prod]
    exact Finset.prod_pos (fun k _ => by positivity)

  have eventual_left {i v w : ℕ} (hv : 0<v) (hi : i+v≤w) (hs : 2*i+v<w) :
      ∀ᶠ t : ℕ in atTop, 1 < R i v w t := by
    obtain ⟨ha,hda,hca⟩ := U_info 0 w
    obtain ⟨hb,hdb,hcb⟩ := U_info i v
    have hw : 0<w := by omega
    have h : ∀ᶠ t : ℕ in atTop, ((U i v)^w).eval (t:ℝ) < ((U 0 w)^v).eval (t:ℝ) := by
      apply sign_of_next (ha.pow v) (hb.pow w)
      · simp [natDegree_pow, hda,hdb,Nat.mul_comm]
      · simp [natDegree_pow,hda,hw,hv]
      · rw [pow_next ha, pow_next hb]
        simp only [Nat.cast_zero, mul_zero, zero_add] at hca
        have hp : 0 < (w:ℝ)*(v:ℝ)*((w:ℝ)-(2*i+v)) := by
          apply mul_pos (by positivity)
          exact_mod_cast (show (0:ℤ)< w-(2*i+v) by omega)
        nlinarith [congrArg (fun x:ℝ=>(v:ℝ)*x) hca, congrArg (fun x:ℝ=>(w:ℝ)*x) hcb]
    filter_upwards [h] with t ht
    apply (one_lt_div (pow_pos (U_pos i v t) _)).mpr
    simpa using ht

  have eventual_right {i v w : ℕ} (hv : 0<v) (hi : i+v≤w) (hs : w<2*i+v) :
      ∀ᶠ t : ℕ in atTop, R i v w t < 1 := by
    obtain ⟨ha,hda,hca⟩ := U_info 0 w
    obtain ⟨hb,hdb,hcb⟩ := U_info i v
    have hw : 0<w := by omega
    have h : ∀ᶠ t : ℕ in atTop, ((U 0 w)^v).eval (t:ℝ) < ((U i v)^w).eval (t:ℝ) := by
      apply sign_of_next (hb.pow w) (ha.pow v)
      · simp [natDegree_pow,hda,hdb,Nat.mul_comm]
      · simp [natDegree_pow,hdb,hw,hv]
      · rw [pow_next ha,pow_next hb]
        simp only [Nat.cast_zero,mul_zero,zero_add] at hca
        have hp : 0 < (w:ℝ)*(v:ℝ)*((2*i+v)-(w:ℝ)) := by
          apply mul_pos (by positivity)
          exact_mod_cast (show (0:ℤ)< (2*i+v)-w by omega)
        nlinarith [congrArg (fun x:ℝ=>(v:ℝ)*x) hca,congrArg (fun x:ℝ=>(w:ℝ)*x) hcb]
    filter_upwards [h] with t ht
    apply (div_lt_one (pow_pos (U_pos i v t) _)).mpr
    simpa using ht

  have U_factorial (i w t : ℕ) :
      (U i w).eval (t:ℝ) * (t+i).factorial = (t+i+w).factorial := by
    induction w with
    | zero => simp [U]
    | succ w ih =>
      rw [U_succ,eval_mul,eval_add,eval_X,eval_C,← Nat.add_assoc, Nat.factorial_succ]
      push_cast
      linear_combination ((t:ℝ)+i+w+1)*ih

  have ratio_bridge (i r v t s : ℕ) (hv : 0<v) :
      f (t+i+v+r+s) (t+i,t+i+v)^v = (U i v).eval (t:ℝ)/(U r v).eval (s:ℝ) := by
    let n := t+i+v+r+s
    have h1 : t+i ≤ n := by dsimp [n]; omega
    have h2 : t+i+v ≤ n := by dsimp [n]; omega
    have hc1 : (n.choose (t+i) : ℝ) * (t+i).factorial * (s+r+v).factorial = n.factorial := by
      have hh : n-(t+i) = s+r+v := by dsimp [n]; omega
      exact_mod_cast (hh ▸ Nat.choose_mul_factorial_mul_factorial h1)
    have hc2 : (n.choose (t+i+v) : ℝ) * (t+i+v).factorial * (s+r).factorial = n.factorial := by
      have hh : n-(t+i+v) = s+r := by dsimp [n]; omega
      exact_mod_cast (hh ▸ Nat.choose_mul_factorial_mul_factorial h2)
    have hx := U_factorial i v t
    have hy := U_factorial r v s
    have hm := pow_value n (t+i) (t+i+v) (by omega)
    rw [show t+i+v-(t+i)=v by omega] at hm
    change f n (t+i,t+i+v) ^ v = _
    rw [hm,div_eq_div_iff (by exact_mod_cast (Nat.choose_pos h2).ne') (U_pos r v s).ne']
    rw [← hy] at hc1
    rw [← hx] at hc2
    have hp : (0:ℝ)< (t+i).factorial * ((s+r).factorial:ℝ) := by positivity
    apply mul_right_cancel₀ hp.ne'
    linear_combination hc1-hc2

  have shape_of_collision (i r v t s : ℕ) (hv : 0<v)
      (he : f (t+i+v+r+s) (t,t+i+v+r) = f (t+i+v+r+s) (t+i,t+i+v)) :
      R i v (i+v+r) t = R r v (i+v+r) s := by
    let w := i+v+r
    let n := t+i+v+r+s
    have hw : 0<w := by dsimp [w]; omega
    have h1 : f n (t,t+i+v+r)^w = (U 0 w).eval (t:ℝ)/(U 0 w).eval (s:ℝ) := by
      simpa only [Nat.add_zero, add_assoc,n,w] using ratio_bridge 0 0 w t s hw
    have h2 := ratio_bridge i r v t s hv
    have e : ((U 0 w).eval (t:ℝ)/(U 0 w).eval (s:ℝ))^v =
        ((U i v).eval (t:ℝ)/(U r v).eval (s:ℝ))^w := by
      rw [← h1, ← h2]
      change (f (t+i+v+r+s) (t, t+i+v+r)^w)^v = _
      rw [he,← pow_mul,Nat.mul_comm,pow_mul]
    simp only [div_pow] at e
    have e' := (div_eq_div_iff (pow_ne_zero _ (U_pos 0 w s).ne') (pow_ne_zero _ (U_pos r v s).ne')).mp e
    exact (div_eq_div_iff (pow_ne_zero _ (U_pos i v t).ne') (pow_ne_zero _ (U_pos r v s).ne')).mpr (by linarith only [e'])

  have slope_symmetric_log {A u v : ℝ} (hu : 0<u) (huv : u<v) (hv : v<A) :
      (Real.log (A+u)-Real.log (A-u))/u < (Real.log (A+v)-Real.log (A-v))/v := by
    let F (x:ℝ) := Real.log (A+x)-Real.log (A-x)
    have ha : 0<A := by linarith
    have der (x : ℝ) (hx : x∈Ico 0 A) : HasDerivAt F (2*A/(A^2-x^2)) x := by
      have hx1 : 0<A+x := by linarith [hx.1]
      have hx2 : 0<A-x := by linarith [hx.2]
      have hz : A^2-x^2≠0 := by nlinarith [mul_pos hx1 hx2]
      have h1 := (((hasDerivAt_const x A).add (hasDerivAt_id x)).log hx1.ne').sub
        (((hasDerivAt_const x A).sub (hasDerivAt_id x)).log hx2.ne')
      have hs : 2*A/(A^2-x^2) = (0+1)/(A+x)-(0-1)/(A-x) := by
        field_simp
        <;> ring
      rw [hs]
      exact h1
    have convexF : StrictConvexOn ℝ (Ico 0 A) F := by
      apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ico ..)
      · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
      · intro a ha' b hb' hab
        have h1 := interior_subset ha'
        have h2 := interior_subset hb'
        rw [(der a h1).deriv,(der b h2).deriv]
        apply div_lt_div_of_pos_left (by positivity)
        · nlinarith [mul_pos (by linarith [h2.1] : 0<A+b) (by linarith [h2.2] : 0<A-b)]
        · nlinarith [mul_pos (by linarith [h1.1] : 0<a+b) (sub_pos.mpr hab)]
    have h := convexF.slope_strict_mono_adjacent (x := 0) (y := u) (z := v)
      (show (0:ℝ)∈Ico 0 A from ⟨le_rfl,ha⟩) (show v∈Ico 0 A from ⟨by linarith,hv⟩) hu huv
    simp only [F,add_zero,sub_zero,sub_self] at h
    rw [div_lt_div_iff₀ hu (sub_pos.mpr huv)] at h
    exact (div_lt_div_iff₀ hu (by linarith)).mpr (by linarith)

  have endpoint_ratio_lt (x : ℝ) (hx : 0<x) {i v w : ℕ} (hv : 0<v) (hvw : v<w)
      (hmid : w≤2*i+v) :
      ((x+i+v)/(x+i))^w < ((x+w)/x)^v := by
    let A := x+(w:ℝ)/2
    have v' : (0:ℝ)<v := by exact_mod_cast hv
    have w' : (v:ℝ)<w := by exact_mod_cast hvw
    have mid : (w:ℝ)≤2*i+v := by exact_mod_cast hmid
    have h := slope_symmetric_log (A:=A) (u:=(v:ℝ)/2) (v:=(w:ℝ)/2) (by linarith) (by linarith) (by dsimp [A]; linarith)
    have ha0 : 0 < A-v/2 := by dsimp [A]; linarith
    have ha1 : 0 < A+v/2 := by dsimp [A]; linarith
    have hxi : 0 < x+i := by positivity
    have hxi' : 0 < x+i+v := by positivity
    have hxw : 0 < x+w := by positivity
    have hvw' : (0:ℝ)<w := by linarith
    rw [show A+(w:ℝ)/2=x+w by dsimp [A]; ring,show A-(w:ℝ)/2=x by dsimp [A]; ring,
      div_lt_div_iff₀ (by linarith : (0:ℝ)<v/2) (by linarith : (0:ℝ)<w/2)] at h
    have ratio : (x+i+v)/(x+i) ≤ (A+v/2)/(A-v/2) := by
      apply (div_le_div_iff₀ hxi ha0).mpr
      dsimp [A]
      nlinarith [mul_nonneg (show (0:ℝ)≤v by linarith) (show (0:ℝ)≤2*i+v-w by linarith)]
    have logR := Real.log_le_log (div_pos hxi' hxi) ratio
    rw [Real.log_div ha1.ne' ha0.ne'] at logR
    apply (Real.log_lt_log_iff (pow_pos (div_pos hxi' hxi) _) (pow_pos (div_pos hxw hx) _)).mp
    rw [Real.log_pow, Real.log_pow,Real.log_div hxw.ne' hx.ne']
    nlinarith [mul_le_mul_of_nonneg_left logR hvw'.le]

  have U_step (i w t : ℕ) : (U i w).eval ((t:ℝ)+1)*((t:ℝ)+i+1) =
      (U i w).eval (t:ℝ)*((t:ℝ)+i+w+1) := by
    induction w with
    | zero => simp [U]
    | succ w ih =>
      rw [U_succ]
      simp only [eval_mul,eval_add,eval_X,eval_C,Nat.cast_succ]
      linear_combination ((t:ℝ)+i+w+2)*ih

  have strictMono_shape {i v w : ℕ} (hv : 0<v) (hvw : v<w) (hmid : w≤2*i+v) :
      StrictMono (R i v w) := by
    apply strictMono_nat_of_lt_succ
    intro t
    have h := endpoint_ratio_lt ((t:ℝ)+1) (by positivity) hv hvw hmid
    have ha (i w : ℕ) : (U i w).eval ((t:ℝ)+1)/(U i w).eval (t:ℝ) =
        ((t:ℝ)+1+i+w)/((t:ℝ)+1+i) := by
      apply (div_eq_div_iff (U_pos i w t).ne' (by positivity)).mpr
      convert U_step i w t using 1 <;> ring
    rw [← ha i v, show ((t:ℝ)+1+w)/((t:ℝ)+1) = (U 0 w).eval ((t:ℝ)+1)/(U 0 w).eval (t:ℝ) by simpa using (ha 0 w).symm,
      div_pow,div_pow,div_lt_div_iff₀ (pow_pos (U_pos i v t) _) (pow_pos (U_pos 0 w t) _)] at h
    apply (div_lt_div_iff₀ (pow_pos (U_pos i v t) _) (pow_pos (U_pos i v (t+1)) _)).mpr
    simpa [R,mul_comm] using h

  have shape_decreases_in_offset {i r v w : ℕ} (hir : i<r) (hv : 0<v) (hw : 0<w) (t : ℕ) :
      R r v w t < R i v w t := by
    have h : (U i v).eval (t:ℝ) < (U r v).eval (t:ℝ) := by
      simp only [U,eval_prod,eval_add,eval_X,eval_C]
      apply Finset.prod_lt_prod_of_nonempty
      · intro k hk; positivity
      · intro k hk
        have : (i:ℝ)<r := by exact_mod_cast hir
        linarith
      · exact ⟨0,mem_range.mpr hv⟩
    exact div_lt_div_of_pos_left (pow_pos (U_pos 0 w t) _) (pow_pos (U_pos i v t) _)
      (pow_lt_pow_left₀ h (U_pos i v t).le hw.ne')

  have canonical_collision {i r v t s : ℕ} (hir : i<r) (hv : 0<v)
      (eq : R i v (i+v+r) t = R r v (i+v+r) s) :
      t<s ∧ R i v (i+v+r) t < 1 ∧ s = sInf {k : ℕ | R i v (i+v+r) t ≤ R r v (i+v+r) k} := by
    let w := i+v+r
    have hm : StrictMono (R r v w) := strictMono_shape hv (by dsimp [w]; omega) (by dsimp [w]; omega)
    have h0 := shape_decreases_in_offset (w:=w) hir hv (by dsimp [w]; omega) t
    have ht : t<s := hm.lt_iff_lt.mp (eq ▸ h0)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_right (i:=r) (w:=w) hv (by dsimp [w]; omega) (by dsimp [w]; omega))
    have hh : R r v w s < 1 := (hm.monotone (le_max_left s N)).trans_lt (hN _ (le_max_right s N))
    refine ⟨ht,eq.trans_lt hh,le_antisymm ?_ ?_⟩
    · apply le_csInf
      · exact ⟨s,eq.le⟩
      · intro k hk
        exact hm.le_iff_le.mp (eq ▸ hk)
    · apply Nat.sInf_le
      exact eq.le

  have candidate_points_finite {i r v : ℕ} (hir : i<r) (hv : 0<v) :
      {t : ℕ | R i v (i+v+r) t < 1}.Finite := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_left (i:=i) (w:=i+v+r) hv (by omega) (by omega))
    apply (Set.finite_Iio N).subset
    intro t ht
    change t<N
    by_contra! H
    exact (not_lt_of_ge (hN t H).le) ht

  have same_center {i v t s : ℕ} (hi : 0 < i) (hv : 0<v)
      (eq : R i v (i+v+i) t = R i v (i+v+i) s) : t=s :=
    (strictMono_shape hv (by omega : v < i+v+i) (by omega)).injective eq

  have U_neg_one_pos {i : ℕ} (hi : 0 < i) (v : ℕ) : 0 < (U i v).eval (-1 : ℝ) := by
    simp only [U, eval_prod]
    apply Finset.prod_pos
    intro k hk
    simp only [eval_add,eval_X,eval_C]
    have : (0:ℝ) < i := by exact_mod_cast hi
    linarith [Nat.cast_nonneg (α := ℝ) k]

  have U_neg_one_zero {w : ℕ} (hw : 0<w) : (U 0 w).eval (-1:ℝ) = 0 := by
    simp only [U,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hw : 0∈range w) (by simp)

  have fixed_ratio_finite {i v w : ℕ} (hi : 0 < i) (hv : 0<v) (hw : 0<w) {x : ℝ} (hx : x ≠ 0) :
      {s : ℕ | R i v w s = x}.Finite := by
    let P : ℝ[X] := (U 0 w)^v - C x*(U i v)^w
    have hP : P ≠ 0 := by
      intro he
      have h := congrArg (fun q : ℝ[X] => q.eval (-1:ℝ)) he
      simp [P, U_neg_one_zero hw,hv.ne', hx, (U_neg_one_pos hi v).ne'] at h
    apply ((Polynomial.finite_setOfPred_isRoot hP).preimage (f := fun n : ℕ => (n : ℝ)) (Nat.cast_injective : Function.Injective (fun i : ℕ => (i:ℝ))).injOn).subset
    intro s hs
    change R i v w s = x at hs
    have hp := (div_eq_iff (pow_ne_zero w (U_pos i v s).ne')).mp hs
    simpa [P, Polynomial.IsRoot,sub_eq_zero] using hp

  have only_near_edge (i r v : ℕ) (hi : 0 < i) (hr : 0 < r) (hv : 0 < v) :
      ∃ K, ∀ t ≥ K, ∀ s ≥ K,
        R i v (i+v+r) t = R r v (i+v+r) s → t = s := by
    rcases lt_trichotomy i r with h | e | h
    · obtain ⟨I,hI⟩ := eventually_atTop.mp (eventual_left (i := i) (w := i+v+r) hv (by omega) (by omega))
      obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventual_right (i := r) (w := i+v+r) hv (by omega) (by omega))
      refine ⟨max I J, fun t ht s hs eq => ?_⟩
      have h1 := hI t ((le_max_left ..).trans ht)
      have h2 := hJ s ((le_max_right ..).trans hs)
      linarith
    · subst r
      exact ⟨0, fun _ _ _ _ eq => same_center hi hv eq⟩
    · obtain ⟨I,hI⟩ := eventually_atTop.mp (eventual_right (i := i) (w := i+v+r) hv (by omega) (by omega))
      obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventual_left (i := r) (w := i+v+r) hv (by omega) (by omega))
      refine ⟨max I J, fun t ht s hs eq => ?_⟩
      have h1 := hI t ((le_max_left ..).trans ht)
      have h2 := hJ s ((le_max_right ..).trans hs)
      linarith

  have fixed_shape_bound (i r v : ℕ) (hi : 0 < i) (hr : 0 < r) (hv : 0 < v) :
      ∃ B, ∀ t s, t ≠ s → R i v (i+v+r) t = R r v (i+v+r) s → t+s ≤ B := by
    classical
    let w := i+v+r
    have hw : 0<w := by dsimp [w]; omega
    obtain ⟨K,hK⟩ := only_near_edge i r v hi hr hv
    have hR (q t : ℕ) : R q v w t ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (U_pos 0 w t).ne') (pow_ne_zero _ (U_pos q v t).ne')
    have H (q q' : ℕ) (hq : 0 < q) (t : ℕ) : ∃ S, ∀ s, R q v w s = R q' v w t → s ≤ S :=
      (fixed_ratio_finite hq hv hw (hR q' t)).bddAbove
    choose u hu using H i r hi
    choose z hz using H r i hr
    refine ⟨K+(range K).sup u+(range K).sup z,fun t s hn eq => ?_⟩
    by_cases ht : t<K
    · have h := (hz t s eq.symm).trans (Finset.le_sup (f := z) (mem_range.mpr ht))
      omega
    by_cases hs : s<K
    · have h := (hu s t eq).trans (Finset.le_sup (f := u) (mem_range.mpr hs))
      omega
    exact (hn (hK t (by omega) s (by omega) eq)).elim

  have actual_nested {n a b c d W : ℕ} (hac : a<c) (hcd : c<d) (hdb : d<b)
      (hbn : b≤n) (hsym : a+b≠n) (hw : b-a≤W) (he : f n (a,b) = f n (c,d))
      (L : ℕ) (hL : ∀ i r v, i≤W → r≤W → v≤W → 0 < i → 0 < r → 0 < v →
          ∀ t s, t≠s → R i v (i+v+r) t = R r v (i+v+r) s → t+s≤L) :
      n ≤ L+W := by
    let i := c-a
    let v := d-c
    let r := b-d
    let s := n-b
    have h1 : a+i+v+r+s = n := by dsimp [i,v,r,s]; omega
    have h2 : a+i+v+r=b := by dsimp [i,v,r]; omega
    have h3 : a+i=c := by dsimp [i]; omega
    have h4 : a+i+v=d := by dsimp [i,v]; omega
    have eq := shape_of_collision i r v a s (by dsimp [v]; omega) (by rw [h1,h2,h4,h3]; exact he)
    have h := hL i r v (by dsimp [i]; omega) (by dsimp [r]; omega) (by dsimp [v]; omega)
      (by dsimp [i]; omega) (by dsimp [r]; omega) (by dsimp [v]; omega) a s (by dsimp [s]; omega) eq
    dsimp [s] at h
    omega

  have eventually_injective_bounded_width (W : ℕ) :
      ∃ N, ∀ n ≥ N, Set.InjOn (f n)
        {p : ℕ×ℕ | p.1<p.2 ∧ p.2≤n ∧ p.1+p.2≠n ∧ p.2-p.1≤W} := by
    classical
    let B (i r v : ℕ) : ℕ :=
      if h : 0 < i ∧ 0 < r ∧ 0 < v then (fixed_shape_bound i r v h.1 h.2.1 h.2.2).choose else 0
    let T := range (W+1)
    let L := T.sup (fun i => T.sup (fun r => T.sup (fun v => B i r v)))
    have hL (i r v : ℕ) (hi : i≤W) (hr : r≤W) (hv : v≤W) (h1 : 0 < i) (h2 : 0 < r) (h3 : 0 < v)
        (t s : ℕ) (hne : t≠s) (eq : R i v (i+v+r) t = R r v (i+v+r) s) : t+s≤L := by
      have hm (j : ℕ) (hj : j≤W) : j∈T := mem_range.mpr (by omega)
      have h4 : t+s≤B i r v := by
        simpa [B,h1,h2,h3] using (fixed_shape_bound i r v h1 h2 h3).choose_spec t s hne eq
      exact ((h4.trans (Finset.le_sup (f := B i r) (hm v hv))).trans
        (Finset.le_sup (f := fun u => T.sup (B i u)) (hm r hr))).trans
        (Finset.le_sup (f := fun u => T.sup (fun j => T.sup (B u j))) (hm i hi))
    refine ⟨L+W+1,fun n hn => ?_⟩
    rintro ⟨a,b⟩ ⟨hab,hbn,han,hw⟩ ⟨c,d⟩ ⟨hcd,hdn,hcn,hw'⟩ he
    change f n (a,b) = f n (c,d) at he
    by_contra hne
    by_cases h1 : a≤c ∧ b≤d
    · exact (ne_of_lt (endpoint_monotone hab hcd hdn h1.1 h1.2 hne)) he
    by_cases h2 : c≤a ∧ d≤b
    · exact (ne_of_lt (endpoint_monotone hcd hab hbn h2.1 h2.2 (Ne.symm hne))) he.symm
    change a<b at hab
    change c<d at hcd
    rcases lt_or_ge a c with hac|hac
    · have hm := actual_nested hac hcd (by omega) hbn han hw he L hL
      omega
    · have hm := actual_nested (show c<a by omega) hab (by omega) hdn hcn hw' he.symm L hL
      omega

  have tendsto_shape (i v w : ℕ) : Tendsto (R i v w) atTop (𝓝 1) := by
    let A := (U 0 w)^v
    let B := (U i v)^w
    have ha : A.Monic := (U_info 0 w).1.pow v
    have hb : B.Monic := (U_info i v).1.pow w
    have hd : A.degree=B.degree := by
      rw [degree_eq_natDegree ha.ne_zero,degree_eq_natDegree hb.ne_zero]
      simp only [A,B,natDegree_pow,(U_info 0 w).2.1,(U_info i v).2.1,Nat.mul_comm v w]
    have ht := (div_tendsto_atTop_leadingCoeff_div_of_degree_eq A B hd).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun t : ℕ => ((U 0 w).eval (t:ℝ))^v / ((U i v).eval (t:ℝ))^w) atTop (𝓝 1)
    simpa [Function.comp_def,A,B,ha.leadingCoeff,hb.leadingCoeff] using ht

  have threshold_exists {i r v w t : ℕ} (h : R i v w t < 1) :
      ∃ s, R i v w t ≤ R r v w s := by
    obtain ⟨s,hs⟩ := ((tendsto_shape r v w).eventually (lt_mem_nhds h)).exists
    exact ⟨s,hs.le⟩

  have high_small (i r v k : ℕ) (hi : 0 < i) (hir : i < r) (hv : 0 < v) (hw : i+v+r≤8) :
      1 < R i v (i+v+r) (2+k) := by
    apply (one_lt_div (pow_pos (U_pos i v (2+k)) _)).mpr
    apply sub_pos.mp
    have h1 : i≤3 := by omega
    have h2 : r≤6 := by omega
    have h3 : v≤5 := by omega
    interval_cases i <;> interval_cases r <;> interval_cases v <;> try omega
    all_goals
      norm_num only [U,Finset.prod_range_succ,Finset.prod_range_zero,eval_mul,eval_add,
        eval_C,eval_X,eval_one,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,Nat.reduceAdd]
      ring_nf
      positivity

  have skip_threshold {i r v w t s k : ℕ} (mono : StrictMono (R r v w))
      (hlo : R r v w k < R i v w t) (hhi : R i v w t < R r v w (k+1)) :
      R i v w t ≠ R r v w s := by
    intro eq
    rw [eq] at hlo hhi
    have := mono.lt_iff_lt.mp hlo
    have := mono.lt_iff_lt.mp hhi
    omega


  have width_eight_shape {i r v t s : ℕ} (hi : 0 < i) (hir : i < r) (hv : 0 < v) (hw : i+v+r≤8) :
      R i v (i+v+r) t ≠ R r v (i+v+r) s := by
    intro eq
    have h := (canonical_collision hir hv eq).2.1
    have ht : t<2 := by
      by_contra! H
      have := high_small i r v (t-2) hi hir hv hw
      rw [show 2+(t-2)=t by omega] at this
      linarith
    have H := h
    have mono := strictMono_shape (i:=r) (v:=v) (w:=i+v+r) hv (by omega) (by omega)
    have h1 : i≤3 := by omega
    have h2 : r≤6 := by omega
    have h3 : v≤5 := by omega
    interval_cases i <;> interval_cases r <;> interval_cases v <;> try omega
    all_goals interval_cases t <;> norm_num [R,U,Finset.prod_range_succ] at H
    all_goals
      first
      | (apply skip_threshold (k:=240) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)
      | (apply skip_threshold (k:=19) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)
      | (apply skip_threshold (k:=7) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)
      | (apply skip_threshold (k:=54) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)
      | (apply skip_threshold (k:=11) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)

  have shape_comparison (i r v w t s : ℕ) :
      let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
      (R i v w t < 1 ↔ P w t ^ v < P v (t+i)^w) ∧
      (R i v w t ≤ R r v w s ↔ P w t^v*P v (s+r)^w ≤ P w s^v*P v (t+i)^w) ∧
      (R i v w t < R r v w s ↔ P w t^v*P v (s+r)^w < P w s^v*P v (t+i)^w) := by
    let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
    have castU (i v t : ℕ) : (U i v).eval (t:ℝ) = (P v (t+i) : ℕ) := by
      simp only [U, P, eval_prod,eval_add,eval_X,eval_C,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
      apply Finset.prod_congr rfl
      intro k hk; ring
    dsimp only
    dsimp only [R]
    rw [div_lt_one (pow_pos (U_pos i v t) _),
      div_le_div_iff₀ (pow_pos (U_pos i v t) _) (pow_pos (U_pos r v s) _),
      div_lt_div_iff₀ (pow_pos (U_pos i v t) _) (pow_pos (U_pos r v s) _)]
    simp only [castU,Nat.add_zero]
    norm_cast

  have canonical_forbidden (h1 : H1) (h2 : H2) {i r v t s : ℕ}
      (hi : 0 < i) (hir : i<r) (hv : 0<v) :
      R i v (i+v+r) t ≠ R r v (i+v+r) s := by
    intro eq
    let w := i+v+r
    let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
    obtain ⟨_,hb,hs⟩ := canonical_collision hir hv eq
    by_cases small : w ≤ 8
    · exact width_eight_shape hi hir hv small eq
    have big : 8 < w := by omega
    have hp := (shape_comparison i r v w t s).1.mp hb
    have ht : {k : ℕ | R i v w t ≤ R r v w k} =
        {k : ℕ | P w t^v*P v (k+r)^w ≤ P w k^v*P v (t+i)^w} :=
      Set.ext (fun k => (shape_comparison i r v w t k).2.1)
    change s = sInf {k : ℕ | R i v w t ≤ R r v w k} at hs
    rw [ht] at hs
    have ha : P w t^v * P v (s+r)^w < P w s^v * P v (t+i)^w := by
      by_cases hv1 : v=1
      · subst v
        have h' := h1 i r hi hir t big (by simpa [P,w] using hp)
        dsimp only at h'
        simpa [P,w,hs] using h'
      · have h' := h2 i v r hi (by omega) hir t big hp
        dsimp only at h'
        rwa [← hs] at h'
    exact (ne_of_lt ((shape_comparison i r v w t s).2.2.mpr ha)) eq

  have nested_forbidden (h1 : H1) (h2 : H2) {n a b c d : ℕ} (hac : a<c) (hcd : c<d) (hdb : d<b)
      (hbn : b≤n) (hsym : a+b≠n) : f n (a,b) ≠ f n (c,d) := by
    intro he
    let i := c-a
    let v := d-c
    let r := b-d
    let s := n-b
    have h1' : a+i+v+r+s = n := by dsimp [i,v,r,s]; omega
    have h2' : a+i+v+r=b := by dsimp [i,v,r]; omega
    have h3 : a+i=c := by dsimp [i]; omega
    have h4 : a+i+v=d := by dsimp [i,v]; omega
    have hv : 0<v := by dsimp [v]; omega
    have hi : 0 < i := by dsimp [i]; omega
    have hr : 0 < r := by dsimp [r]; omega
    have eq := shape_of_collision i r v a s hv (by rw [h1',h2',h4,h3]; exact he)
    rcases lt_trichotomy i r with h|h|h
    · exact canonical_forbidden h1 h2 hi h hv eq
    · rw [← h] at eq
      have hzero := same_center hi hv eq
      dsimp [s] at hzero; omega
    · rw [show i+v+r = r+v+i by omega] at eq
      exact canonical_forbidden h1 h2 hr h hv eq.symm

  have finite_tests (i v r : ℕ) (hv : 0 < v) (hir : i < r) :
      let w := i+v+r
      let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
      {t : ℕ | P w t^v < P v (t+i)^w}.Finite ∧
        ∀ t : ℕ, P w t^v < P v (t+i)^w →
          ∃ s : ℕ, P w t^v * P v (s+r)^w ≤ P w s^v * P v (t+i)^w := by
    let w := i+v+r
    refine ⟨(candidate_points_finite hir hv).subset (fun t ht => (shape_comparison i r v w t 0).1.mpr ht),?_⟩
    intro t ht
    obtain ⟨s,hs⟩ := threshold_exists (r:=r) ((shape_comparison i r v w t 0).1.mpr ht)
    exact ⟨s,(shape_comparison i r v w t s).2.1.mp hs⟩

  refine ⟨?_, eventually_injective_bounded_width, finite_tests⟩
  intro h1 h2 n hn
  rintro ⟨a,b⟩ ⟨hab,hbn,han⟩ ⟨c,d⟩ ⟨hcd,hdn,hcn⟩ he
  change f n (a,b) = f n (c,d) at he
  by_contra hne
  by_cases h3 : a≤c ∧ b≤d
  · exact (ne_of_lt (endpoint_monotone hab hcd hdn h3.1 h3.2 hne)) he
  by_cases h4 : c≤a ∧ d≤b
  · exact (ne_of_lt (endpoint_monotone hcd hab hbn h4.1 h4.2 (Ne.symm hne))) he.symm
  change a<b at hab
  change c<d at hcd
  rcases lt_or_ge a c with hac|hac
  · exact nested_forbidden h1 h2 hac hcd (by omega) hbn han he
  · exact nested_forbidden h1 h2 (by omega) hab (by omega) hdn hcn he.symm

end ReductionProof

theorem main : H1 → H2 → type_of% @OMA.S_mo_80550.main :=
  reduction_and_fixed_width.1

end
end OMA.R_mo_80550_R1
