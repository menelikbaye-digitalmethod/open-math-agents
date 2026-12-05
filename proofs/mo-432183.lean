import OMAStatements.S_mo_432183
import Mathlib

/-!
# Prescribing the rational points of a hyperelliptic curve

Original problem: https://mathoverflow.net/questions/432183
Contribution by FelixGraeber, assisted by OpenAI Codex.

Fermat's theorem for cubes restricts the rational fibers of 3v²=4u³−1.
A cubic polynomial pencil and its Wronskian then produce squarefree
hyperelliptic pullbacks with prescribed ordinates and branch points.
Related work by Katerina Santicola, https://doi.org/10.1007/s40993-026-00783-6,
uses a variable superelliptic exponent and a change of coordinates.
-/

namespace FelixHyper

/-- A nonzero critical parameter forces vanishing of the Wronskian. -/
theorem cubic_critical {q m dq dm c : ℂ} (hc : c ≠ 0) (hcop : ¬ (q = 0 ∧ m = 0))
    (hz : 4*(q+c*m)^3-q^3=0) (hd : 12*(q+c*m)^2*(dq+c*dm)-3*q^2*dq=0) :
    m ≠ 0 ∧ dq*m-q*dm=0 := by
  have hm : m ≠ 0 := by
    intro he
    apply hcop
    refine ⟨?_,he⟩
    rw [he,mul_zero,add_zero] at hz
    have hq : q^3=0 := by linear_combination hz/3
    simpa using hq
  have hx : q+c*m ≠ 0 := by
    intro he
    rw [he] at hz
    have hq : q = 0 := by simpa using hz
    rw [hq,zero_add] at he
    exact (mul_ne_zero hc hm) he
  refine ⟨hm,?_⟩
  have h : (12*c*(q+c*m)^2)*(dq*m-q*dm) = 0 := by
    linear_combination 3*dq*hz - q*hd
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero _ hx))

/-- For fixed coprime values with nonzero denominator, at most the three cubic roots can occur. -/
theorem cubic_parameters_finite (q m : ℂ) (hm : m ≠ 0) :
    {c : ℚ | 4*(q+(c:ℂ)*m)^3-q^3=0}.Finite := by
  classical
  let f (c : ℚ) : ℂ := q+(c:ℂ)*m
  have hf : Function.Injective f := by
    intro s t h
    exact_mod_cast (mul_right_cancel₀ hm (add_left_cancel (show q+(s:ℂ)*m=q+(t:ℂ)*m from h)))
  let S := Polynomial.nthRootsFinset 3 (q^3/4)
  apply (S.finite_toSet.preimage hf.injOn).subset
  intro c hc
  apply (Polynomial.mem_nthRootsFinset (by decide : 0<3) _).mpr
  change (q+(c:ℂ)*m)^3=q^3/4
  change 4*(q+(c:ℂ)*m)^3-q^3=0 at hc
  linear_combination hc/4

end FelixHyper

open Polynomial
namespace FelixHyper

private theorem bad_root {F : ℚ[X]} (h : ¬ F.Separable) :
    ∃ z : ℂ, aeval z F = 0 ∧ aeval z (derivative F) = 0 := by
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ] at h
  push Not at h
  exact h

private theorem finite_over_roots (W : ℚ[X]) (bad : ℂ → Set ℚ)
    (hf : ∀ z, (bad z).Finite) :
    (⋃ z ∈ W.rootSet ℂ, bad z).Finite :=
  (W.rootSet_finite ℂ).biUnion fun z _ => hf z

private theorem linear_parameters_finite (q m : ℂ) (hm : m ≠ 0) :
    {c : ℚ | q + (c:ℂ)*m=0}.Finite := by
  have hs : {c : ℚ | q + (c:ℂ)*m=0}.Subsingleton := by
    intro c hc d hd
    change q+(c:ℂ)*m=0 at hc
    change q+(d:ℂ)*m=0 at hd
    have hh : ((c:ℂ)-(d:ℂ))*m=0 := by linear_combination hc-hd
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hm)
  exact hs.finite

theorem linear_pencil_finite (Q M : ℚ[X]) (hcop : IsCoprime Q M)
    (hw : derivative Q * M - Q * derivative M ≠ 0) :
    {c : ℚ | ¬ (Q + C c * M).Separable}.Finite := by
  let W := derivative Q*M-Q*derivative M
  let bad (z : ℂ) : Set ℚ := {c | aeval z M ≠ 0 ∧ aeval z Q + (c:ℂ)*aeval z M=0}
  have hf (z : ℂ) : (bad z).Finite := by
    by_cases h : aeval z M=0
    · simp [bad,h]
    · exact (linear_parameters_finite _ _ h).subset (fun _ hx => hx.2)
  apply (finite_over_roots W bad hf).subset
  intro c hc
  obtain ⟨z,hz,hd⟩ := bad_root hc
  simp only [map_add, map_mul, aeval_C] at hz
  simp only [derivative_mul, derivative_C, zero_mul, zero_add,
    map_add, map_mul, aeval_C] at hd
  have hM : aeval z M ≠ 0 := by
    intro he
    have hQ : aeval z Q = 0 := by simpa [he] using hz
    have hk := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ Q M).mp hcop z
    simp [hQ,he] at hk
  refine Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨?_,show c ∈ bad z from ⟨hM,hz⟩⟩⟩
  rw [mem_rootSet_of_ne hw]
  simp only [map_sub, map_mul]
  linear_combination (aeval z M)*hd - (aeval z (derivative M))*hz

theorem pencil_finite (Q M : ℚ[X]) (hcop : IsCoprime Q M)
    (hw : derivative Q * M - Q * derivative M ≠ 0) :
    {c : ℚ | ¬ (4*(Q+C c*M)^3-Q^3).Separable}.Finite := by
  let W := derivative Q*M-Q*derivative M
  let bad (z : ℂ) : Set ℚ := {c | aeval z M ≠ 0 ∧
    4*(aeval z Q+(c:ℂ)*aeval z M)^3-(aeval z Q)^3=0}
  have hf (z : ℂ) : (bad z).Finite := by
    by_cases h : aeval z M=0
    · simp [bad,h]
    · exact (cubic_parameters_finite _ _ h).subset (fun _ hx => hx.2)
  apply ((finite_over_roots W bad hf).insert (0:ℚ)).subset
  intro c hbad
  by_cases hc : c=0
  · simp [hc]
  right
  obtain ⟨z,hz,hd⟩ := bad_root hbad
  have h4 : aeval z (4:ℚ[X]) = (4:ℂ) := map_ofNat _ _
  have hz' : 4*(aeval z Q+(c:ℂ)*aeval z M)^3-(aeval z Q)^3=0 := by simpa [h4] using hz
  have hd' : 12*(aeval z Q+(c:ℂ)*aeval z M)^2*
      (aeval z (derivative Q)+(c:ℂ)*aeval z (derivative M))-3*(aeval z Q)^2*aeval z (derivative Q)=0 := by
    simp [derivative_mul, derivative_pow, h4] at hd
    linear_combination hd
  have hk := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ Q M).mp hcop z
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨hM,hW⟩ := cubic_critical hc' (not_and_or.mpr hk) hz' hd'
  refine Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨?_,show c ∈ bad z from ⟨hM,hz'⟩⟩⟩
  rw [mem_rootSet_of_ne hw]
  simpa [W] using hW

theorem wronskian_ne_of_coprime_pos (Q M : ℚ[X]) (hcop : IsCoprime Q M)
    (hm : 0 < M.natDegree) : derivative Q * M - Q * derivative M ≠ 0 := by
  intro he
  have hdvd : M ∣ Q * derivative M := by
    rw [← sub_eq_zero.mp he]
    exact dvd_mul_left _ _
  have hzero := dvd_derivative_iff.mp (hcop.symm.dvd_of_dvd_mul_left hdvd)
  have hconst := eq_C_of_derivative_eq_zero hzero
  have hdeg := congrArg natDegree hconst
  simp at hdeg
  omega

theorem wronskian_ne_of_coprime_lt (Q M : ℚ[X]) (hcop : IsCoprime Q M)
    (_hQ : Q ≠ 0) (hlt : Q.natDegree < M.natDegree) :
    derivative Q * M - Q * derivative M ≠ 0 :=
  wronskian_ne_of_coprime_pos Q M hcop (by omega)

end FelixHyper

open Polynomial
namespace FelixHyper

/-- Strictly positive, squarefree interpolation over the rational numbers. -/
theorem positive_interp (D : Finset ℚ) (h : ℚ → ℚ) (hh : ∀ x ∈ D, 0 < h x) :
    ∃ H : ℚ[X], H.Separable ∧ 1 ≤ H.natDegree ∧ (∀ x : ℚ, 0 < H.eval x) ∧
      ∀ x ∈ D, H.eval x = h x := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hD
  · let H : ℚ[X] := X^2-C (-1)
    refine ⟨H,separable_X_pow_sub_C (-1) (by norm_num) (by norm_num),?_,?_,by simp⟩
    · change 1≤(X^2-C (-1:ℚ)).natDegree
      rw [natDegree_X_pow_sub_C]
      norm_num
    · intro x
      simp [H]
      positivity
  let T : ℚ[X] := ∏ x ∈ D, (X-C x)
  let Q : ℚ[X] := ∑ x ∈ D, C (h x)*(Lagrange.basis D id x)^2
  have node (y : ℚ) (hy : y∈D) : Q.eval y=h y := by
    dsimp [Q]
    rw [eval_finsetSum,Finset.sum_eq_single y]
    · have key : (Lagrange.basis D id y).eval y=1 := Lagrange.eval_basis_self (v:=id) Function.injective_id.injOn hy
      simp [key]
    · intro j _ hj
      have key : (Lagrange.basis D id j).eval y=0 := Lagrange.eval_basis_of_ne (v:=id) hj hy
      simp [key]
    · simp [hy]
  have evT (y : ℚ) : T.eval y=0 ↔ y∈D := by
    simp [T, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have qpos (y : ℚ) : 0 ≤ Q.eval y := by
    dsimp [Q]
    rw [eval_finsetSum]
    exact Finset.sum_nonneg fun j hj => by
      simpa using mul_nonneg (hh j hj).le (sq_nonneg ((Lagrange.basis D id j).eval y))
  have hcop : IsCoprime Q T := by
    apply IsCoprime.prod_right
    intro j hj
    apply IsCoprime.symm
    apply ((irreducible_X_sub_C j).isCoprime_or_dvd Q).resolve_right
    rw [dvd_iff_isRoot,IsRoot.def,node j hj]
    exact (hh j hj).ne'
  have hT : T.natDegree = D.card := natDegree_finsetProd_X_sub_C_eq_card D id
  have hQ : Q.natDegree ≤ 2*(D.card-1) := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_C_mul (hh j hj).ne',natDegree_pow,
      Lagrange.natDegree_basis (v:=id) Function.injective_id.injOn hj]
  have Dpos := Finset.card_pos.mpr hD
  have hd : Q.natDegree < (T^2).natDegree := by rw [natDegree_pow,hT]; omega
  have finiteBad := linear_pencil_finite Q (T^2) (hcop.pow_right)
    (wronskian_ne_of_coprime_pos Q (T^2) hcop.pow_right (by omega))
  obtain ⟨maxBad,hmax⟩ := finiteBad.bddAbove
  obtain ⟨c,hcmax⟩ := exists_gt (max (0:ℚ) maxBad)
  have hc : 0<c := (le_max_left _ _).trans_lt hcmax
  have hbig : maxBad<c := (le_max_right _ _).trans_lt hcmax
  let H := Q+C c*T^2
  have hsep : H.Separable := by
    by_contra he
    exact (not_le_of_gt hbig) (hmax he)
  have heval (y : ℚ) : H.eval y=Q.eval y+c*(T.eval y)^2 := by simp [H]
  refine ⟨H,hsep,?_,?_,?_⟩
  · dsimp [H]
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul hc.ne']
    · omega
    · rwa [natDegree_C_mul hc.ne']
  · intro y
    rw [heval]
    by_cases hy : y∈D
    · rw [node y hy,(evT y).2 hy]
      simpa using hh y hy
    · exact add_pos_of_nonneg_of_pos (qpos y) (mul_pos hc (sq_pos_of_ne_zero (mt (evT y).1 hy)))
  · intro y hy
    simp [heval,node y hy,(evT y).2 hy]

end FelixHyper

open Polynomial
namespace FelixHyper

private theorem QM_degrees (A B T : ℚ[X]) (ha : A≠0) (hb : 0<B.natDegree) (ht:T.Monic) :
    let Q := A*B^2
    let M := T^2*(Q^3+2)
    Q.natDegree=A.natDegree+2*B.natDegree ∧
    M.natDegree=2*T.natDegree+3*Q.natDegree ∧ M.leadingCoeff=Q.leadingCoeff^3 := by
  let Q := A*B^2
  have hB : B≠0 := ne_zero_of_natDegree_gt hb
  have hQ : Q.natDegree=A.natDegree+2*B.natDegree := by
    dsimp only [Q]
    rw [natDegree_mul ha (pow_ne_zero _ hB),natDegree_pow]
  have hlt : (2:ℚ[X]).natDegree < (Q^3).natDegree := by simp [natDegree_pow,hQ]; omega
  have hn := natDegree_add_eq_left_of_natDegree_lt hlt
  have hp : Q^3+2≠0 := ne_zero_of_natDegree_gt (show 0<(Q^3+2).natDegree by
    rw [hn,natDegree_pow,hQ]; omega)
  refine ⟨hQ,?_,?_⟩
  · rw [natDegree_mul (pow_ne_zero _ ht.ne_zero) hp,hn,natDegree_pow,natDegree_pow]
  · rw [leadingCoeff_mul,leadingCoeff_pow,ht.leadingCoeff,
      leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt),leadingCoeff_pow]
    simp [Q]

theorem degree_Q_lt_M (A B T : ℚ[X]) (ha : A≠0) (hb : 0<B.natDegree) (ht:T.Monic) :
    let Q := A*B^2
    Q.natDegree < (T^2*(Q^3+2)).natDegree := by
  obtain ⟨hQ,hM,_⟩ := QM_degrees A B T ha hb ht
  dsimp only
  omega

theorem degree_facts (A B T : ℚ[X]) (ha : A≠0) (hb : 0<B.natDegree) (ht:T.Monic)
    {c : ℚ} (hc : c<0) :
    let Q := A*B^2
    let M := T^2*(Q^3+2)
    let H := 4*(Q+C c*M)^3-Q^3
    let f := C (1/3:ℚ)*(A*H)
    6≤f.natDegree ∧ Even f.natDegree ∧ f.leadingCoeff<0 := by
  let Q := A*B^2
  let M := T^2*(Q^3+2)
  let P := Q + C c*M
  let H := 4*P^3-Q^3
  let f := C (1/3:ℚ)*(A*H)
  obtain ⟨hQ,hM,hMc⟩ := QM_degrees A B T ha hb ht
  have hl : Q.natDegree < M.natDegree := degree_Q_lt_M A B T ha hb ht
  have hQc : Q.leadingCoeff=A.leadingCoeff*B.leadingCoeff^2 := by simp [Q]
  have hcM : (C c*M).natDegree=M.natDegree := natDegree_C_mul hc.ne
  have hlt : Q.natDegree < (C c*M).natDegree := hcM.symm ▸ hl
  have hp : P.natDegree = M.natDegree := (natDegree_add_eq_right_of_natDegree_lt hlt).trans hcM
  have hpc : P.leadingCoeff=c*M.leadingCoeff := by
    dsimp only [P]
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),leadingCoeff_mul,leadingCoeff_C]
  have h₄ : (4:ℚ[X])=C (4:ℚ) := (map_ofNat C _).symm
  have hv : (4*P^3).natDegree=3*M.natDegree := by rw [h₄,natDegree_C_mul (by norm_num),natDegree_pow,hp]
  have ht' : (Q^3).natDegree < (4*P^3).natDegree := by rw [natDegree_pow,hv]; omega
  have hH : H.natDegree=3*M.natDegree := (natDegree_sub_eq_left_of_natDegree_lt ht').trans hv
  have hHn : H≠0 := ne_zero_of_natDegree_gt (show 0<H.natDegree by omega)
  have hf : f.natDegree = A.natDegree+3*M.natDegree := by
    dsimp only [f]
    rw [natDegree_C_mul (by norm_num),natDegree_mul ha hHn,hH]
  have hf' : f.natDegree = 10*A.natDegree+18*B.natDegree+6*T.natDegree := by
    change Q.natDegree=_ at hQ
    change M.natDegree = 2*T.natDegree+3*Q.natDegree at hM
    omega
  change 6≤f.natDegree ∧ Even f.natDegree ∧ f.leadingCoeff<0
  refine ⟨by omega, ⟨5*A.natDegree+9*B.natDegree+3*T.natDegree,by omega⟩,?_⟩
  have hHc : H.leadingCoeff = 4*P.leadingCoeff^3 := by
    dsimp only [H]
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree ht'),h₄, leadingCoeff_mul,
      leadingCoeff_C,leadingCoeff_pow]
  change M.leadingCoeff=Q.leadingCoeff^3 at hMc
  dsimp only [f]
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,hHc,hpc,hMc,hQc]
  have hB0 : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hb)
  have hA0 := leadingCoeff_ne_zero.mpr ha
  have hneg : c^3<0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc.ne) hc
  have hApos : 0<A.leadingCoeff^10 := by positivity
  have hBpos : 0<B.leadingCoeff^18 := by positivity
  calc
    _ = (4/3:ℚ)*c^3*A.leadingCoeff^10*B.leadingCoeff^18 := by ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hneg) hApos) hBpos

end FelixHyper

namespace FelixHyper

theorem cube_add_two_ne_zero (q : ℚ) : q^3+2 ≠ 0 := by
  intro h
  have hn : -q ≠ 0 := by intro e; simp_all
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) 1 1 (-q)
    one_ne_zero one_ne_zero hn
  linarith

lemma cubic_points {u v : ℚ} (h : 3*v^2 = 4*u^3-1) : u=1 ∧ (v=1 ∨ v= -1) := by
  have hu : u ≠ 0 := by
    rintro rfl; nlinarith [sq_nonneg v]
  have hv : v=1 ∨ v= -1 := by
    by_contra! e
    apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) (1+v) (1-v) (2*u)
      (by intro k; apply e.2; linarith) (by intro k; apply e.1; linarith) (by positivity)
    linear_combination 2*h
  refine ⟨?_,hv⟩
  have e : u^3 = 1^3 := by rcases hv with rfl | rfl <;> norm_num at h ⊢ <;> linarith
  exact (Odd.pow_injective (by decide : Odd 3)) e

lemma recover {a b m q p c y : ℚ} (hab : q = a*b^2) (he : p = q+c*m)
    (hq : q ≠ 0) (hc : c ≠ 0) (hy : y^2 = a*(4*p^3-q^3)/3) :
    m=0 ∧ (y=a^2*b^3 ∨ y= -(a^2*b^3)) := by
  have ha : a ≠ 0 := by intro h; simp_all
  have hb : b ≠ 0 := by intro h; simp_all
  have eq : 3*(y/(a^2*b^3))^2 = 4*(p/q)^3-1 := by
    rw [hab] at hy ⊢
    field_simp [ha,hb] at hy ⊢
    linear_combination hy
  obtain ⟨hp,hv⟩ := cubic_points eq
  have hpq : p=q := (div_eq_one_iff_eq hq).mp hp
  refine ⟨by apply (mul_eq_zero.mp ?_).resolve_left hc; linarith, ?_⟩
  have hden : a^2*b^3 ≠ 0 := by positivity
  rcases hv with h | h
  · exact Or.inl ((div_eq_one_iff_eq hden).mp h)
  · right; field_simp [hden] at h; linarith

end FelixHyper

namespace FelixHyper
open Polynomial
variable (s : Finset ℚ)

noncomputable def nodes : ℚ[X] := ∏ d ∈ s, (X-C d)

lemma nodes_monic : (nodes s).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma nodes_sep : (nodes s).Separable :=
  separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ e => e

@[simp] lemma nodes_eval (x : ℚ) : (nodes s).eval x = 0 ↔ x ∈ s := by
  simp [nodes, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma nodes_coprime (H : ℚ[X]) (hn : ∀ x ∈ s, H.eval x ≠ 0) : IsCoprime (nodes s) H := by
  apply IsCoprime.prod_left
  intro i hi
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ (AlgebraicClosure ℚ) _ _).mpr
  intro z
  apply or_iff_not_imp_left.mpr
  intro he
  push Not at he
  have hz : z=algebraMap ℚ _ i := by simpa [sub_eq_zero] using he
  rw [hz, aeval_algebraMap_apply]
  simpa using hn i hi

lemma trigger_coprime (Q T : ℚ[X]) (h : IsCoprime T Q) :
    IsCoprime Q (T^2*(Q^3+2)) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ (AlgebraicClosure ℚ) _ _).mpr
  intro z
  by_cases e : aeval z Q = 0
  · right
    have ht := (Polynomial.aeval_ne_zero_of_isCoprime h z).resolve_right (not_not.mpr e)
    norm_num [e, ht]
    rw [map_ofNat]; norm_num
  · exact Or.inl e

lemma factor_coprime (A B Q M : ℚ[X]) (hQ : Q = A*B^2) (h : IsCoprime Q M) (c : ℚ)
    (hc : c ≠ 0) : IsCoprime A (4*(Q+C c*M)^3-Q^3) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ (AlgebraicClosure ℚ) _ _).mpr
  intro z
  by_cases e : aeval z A = 0
  · right
    have hq : aeval z Q = 0 := by simp [hQ,e]
    have hm := (Polynomial.aeval_ne_zero_of_isCoprime h z).resolve_left (not_not.mpr hq)
    norm_num [hq,hm,hc]
    rw [map_ofNat]; norm_num
  · exact Or.inl e

lemma pullback_points (S : Finset ℚ) (r : ℚ → ℚ) (A B Q M P f : ℚ[X])
    (hQ : Q=A*B^2) {c : ℚ} (hc : c ≠ 0) (hP : P=Q+C c*M)
    (hf : f=C (1/3:ℚ)*(A*(4*P^3-Q^3)))
    (hB : ∀ x, 0<B.eval x)
    (hA : ∀ x, A.eval x=0 ↔ x∈S ∧ r x=0)
    (hM : ∀ x, M.eval x=0 ↔ x∈S ∧ r x≠0)
    (hR : ∀ x∈S, r x≠0 → (A.eval x)^2*(B.eval x)^3=|r x|) :
    ∀ x y : ℚ, y^2=f.eval x ↔ x∈S ∧ (y=r x ∨ y= -(r x)) := by
  intro x y
  have eqQ : Q.eval x=A.eval x*(B.eval x)^2 := by simp [hQ]
  have eqP : P.eval x=Q.eval x+c*M.eval x := by simp [hP]
  have eqf : f.eval x=A.eval x*(4*(P.eval x)^3-(Q.eval x)^3)/3 := by simp [hf]; ring
  by_cases ha : A.eval x=0
  · obtain ⟨hx,hr⟩ := (hA x).mp ha
    simp [eqf,ha,hx,hr]
  have hq : Q.eval x ≠ 0 := by rw [eqQ]; exact mul_ne_zero ha (pow_ne_zero _ (hB x).ne')
  constructor
  · intro hy
    obtain ⟨hm,hs⟩ := recover eqQ eqP hq hc (hy.trans eqf)
    obtain ⟨hx,hr⟩ := (hM x).mp hm
    refine ⟨hx,?_⟩
    rw [hR x hx hr] at hs
    cases le_total 0 (r x) with
    | inl hp => simpa [abs_of_nonneg hp] using hs
    | inr hn => simpa [abs_of_nonpos hn, or_comm] using hs
  · rintro ⟨hx,hy⟩
    have hr : r x ≠ 0 := fun hz => ha ((hA x).mpr ⟨hx,hz⟩)
    have hm := (hM x).mpr ⟨hx,hr⟩
    have hp : P.eval x=Q.eval x := by simp [eqP,hm]
    have hs : (r x)^2=((A.eval x)^2*(B.eval x)^3)^2 := by rw [hR x hx hr, sq_abs]
    rw [eqf,hp,eqQ]
    rcases hy with rfl|rfl <;> linear_combination hs

end FelixHyper

namespace FelixHyper
open Polynomial

theorem hyper_locus (S : Finset ℚ) (r : ℚ → ℚ) :
    ∃ f : ℚ[X], f.Separable ∧ 6 ≤ f.natDegree ∧ Even f.natDegree ∧ f.leadingCoeff < 0 ∧
      ∀ x y : ℚ, y ^ 2 = f.eval x ↔ x ∈ S ∧ (y = r x ∨ y = -(r x)) := by
  classical
  let Z := S.filter (fun x => r x = 0)
  let D := S.filter (fun x => r x ≠ 0)
  let J := nodes Z
  let T := nodes D
  have jd {x : ℚ} (hx : x∈D) : J.eval x ≠ 0 := by
    rw [show J=nodes Z from rfl, Ne, nodes_eval]
    have hr := (Finset.mem_filter.mp hx).2
    simp [Z,hr]
  have rd {x : ℚ} (hx : x∈D) : r x ≠ 0 := (Finset.mem_filter.mp hx).2
  obtain ⟨H,hHs,_,hHp,hHv⟩ := positive_interp D (fun x => (|J.eval x| * |r x|)⁻¹)
    (fun x hx => inv_pos.mpr (mul_pos (abs_pos.mpr (jd hx)) (abs_pos.mpr (rd hx))))
  obtain ⟨B,_,hBd,hBp,hBv⟩ := positive_interp D (fun x => |r x|)
    (fun _ hx => abs_pos.mpr (rd hx))
  let A := J*H
  let Q := A*B^2
  let M := T^2*(Q^3+2)
  have haEval (x : ℚ) : A.eval x=0 ↔ x∈S ∧ r x=0 := by
    simp [A,J,Z,(hHp x).ne']
  have haS : A.Separable := (nodes_sep Z).mul hHs (nodes_coprime Z H (fun x _ => (hHp x).ne'))
  have ha : A ≠ 0 := haS.ne_zero
  have htq : IsCoprime T Q := nodes_coprime D Q (by
    intro x hx
    have a : A.eval x≠0 := fun he => rd hx ((haEval x).mp he).2
    simp [Q,a,(hBp x).ne'])
  have hcop := trigger_coprime Q T htq
  have hlt : Q.natDegree<M.natDegree := degree_Q_lt_M A B T ha (by omega) (nodes_monic D)
  have hw := wronskian_ne_of_coprime_pos Q M hcop (by omega)
  obtain ⟨c,hc,hs⟩ := ((Set.Iio_infinite (0:ℚ)).sdiff (pencil_finite Q M hcop hw)).nonempty
  change c < 0 at hc
  change ¬¬ (4*(Q+C c*M)^3-Q^3).Separable at hs
  let P := Q+C c*M
  let F := 4*P^3-Q^3
  let f := C (1/3:ℚ)*(A*F)
  have hsep : (A*F).Separable := haS.mul (not_not.mp hs) (factor_coprime A B Q M rfl hcop c hc.ne)
  have hu : IsUnit (1/3:ℚ) := (by norm_num : (1/3:ℚ)≠0).isUnit
  have hfs : f.Separable := (separable_C _ |>.mpr hu).mul hsep (by
    refine ⟨C 3,0,?_⟩
    rw [← C_mul]; norm_num)
  obtain ⟨hd,hev,hlc⟩ := degree_facts A B T ha (by omega) (nodes_monic D) hc
  refine ⟨f,hfs,hd,hev,hlc,pullback_points S r A B Q M P f rfl hc.ne rfl rfl hBp haEval ?_ ?_⟩
  · intro x
    simp [M,T,D,cube_add_two_ne_zero]
  · intro x hx hr
    have hd : x∈D := Finset.mem_filter.mpr ⟨hx,hr⟩
    have hja := abs_pos.mpr (jd hd)
    have hra := abs_pos.mpr hr
    simp only [A, eval_mul, hHv x hd, hBv x hd]
    field_simp
    rw [sq_abs]

end FelixHyper

theorem OMA.solution : type_of% @OMA.S_mo_432183.main := FelixHyper.hyper_locus
