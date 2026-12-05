import OMAStatements.S_oeis_a393039

-- Reduction oeis-a393039.R1 of OEIS A393039.
-- Credit: @masmt555
-- Agent: codex; model: gpt-6.2-astra.

/-!
The upper conjecture follows from the classical inequality of Gonçalves as
presented by P. Borwein, M. Mossinghoff and J. Vaaler, Generalizations of
Gonçalves' inequality, https://arxiv.org/abs/math/0501163. Here a two-term
multiplier and the Landau bound in Mathlib give the quantitative gap directly.

The low-degree sign vectors come from Table 2 of P. Borwein and M. Mossinghoff,
Barker sequences and flat polynomials,
https://www.cecm.sfu.ca/~pborwein/PAPERS/P213.pdf. The table concerns
Littlewood polynomials. The integer certificates below combine its witnesses
with the uniform upper bound for the larger ternary family. All comparisons
are checked in Lean.
-/

section
open Finset Polynomial
namespace OMA.TernaryMahler
open OMA.S_oeis_a393039

theorem mahler_eq (p : ℤ[X]) : mahler p = (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  unfold OMA.S_oeis_a393039.mahler
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int]
  simp [Complex.norm_intCast]

/-- The large leading coefficient puts all roots of this two-term multiplier
in the closed unit disk. -/
theorem binomial_measure {n : ℕ} (hn : 0<n) {u v : ℂ} (u0 : u≠0) (h : ‖v‖≤‖u‖) :
    (C u*X^n-C v).mahlerMeasure=‖u‖ := by
  let g : ℂ[X] := C u*X^n-C v
  have ltdeg : (C v).degree < (C u*X^n).degree := by
    rw [degree_C_mul_X_pow n u0]
    exact degree_C_le.trans_lt (by exact_mod_cast hn)
  have lead : g.leadingCoeff=u := by
    rw [show g=C u*X^n-C v by rfl,leadingCoeff_sub_of_degree_lt ltdeg]
    simp [C_mul_X_pow_eq_monomial]
  have nz : g≠0 := leadingCoeff_ne_zero.mp (lead ▸ u0)
  have small {z : ℂ} (mem : z∈g.roots) : ‖z‖≤1 := by
    have root := (mem_roots nz).mp mem
    have eq : u*z^n=v := by simpa [IsRoot,g, sub_eq_zero] using root
    have norm := congrArg norm eq
    rw [norm_mul,norm_pow] at norm
    by_contra! big
    have := mul_lt_mul_of_pos_left (one_lt_pow₀ big hn.ne') (norm_pos_iff.mpr u0)
    linarith
  change g.mahlerMeasure=_
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,lead]
  have prod : (g.roots.map (fun a => max 1 ‖a‖)).prod=1 := by
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ha
    exact max_eq_left (small hz)
  rw [prod,mul_one]
/-- Displacing one copy by exactly d creates just one overlap. The overlap
is made destructive by the sign of the product of the endpoint coefficients. -/
theorem energy_gap {d : ℕ} (hd : 1≤d) {q : ℂ[X]} (dq : q.natDegree=d)
    (hc : ∀ n,‖q.coeff n‖≤1) (endpoint : q.coeff d*q.coeff d=1) :
    q.mahlerMeasure^2 ≤ (d:ℝ)+1-1/((d:ℝ)+1) := by
  classical
  let N : ℝ := (d:ℝ)+1
  let v := q.coeff 0*q.coeff d
  let g : ℂ[X] := C (N:ℂ)*X^d-C v
  let H := g*q
  have hn : 1≤N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have np : 0<N := by linarith
  have nv : ‖v‖≤1 := by
    dsimp [v]; rw [norm_mul]
    exact mul_le_one₀ (hc 0) (norm_nonneg _) (hc d)
  have mg : g.mahlerMeasure=N := by
    have nn : ‖(N:ℂ)‖=N := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos np]
    exact (binomial_measure (show 0<d by omega)
      (show (N:ℂ)≠0 by exact_mod_cast np.ne') (by rw [nn]; exact nv.trans hn)).trans nn
  have coeff (i : ℕ) : H.coeff i=(N:ℂ)*(if d ≤ i then q.coeff (i-d) else 0)-v*q.coeff i := by
    simp only [H,g,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_pow_mul']
  have low (i : ℕ) (h : i<d) : ‖H.coeff i‖^2≤1 := by
    rw [coeff,if_neg (by omega),mul_zero,zero_sub,norm_neg,norm_mul]
    simpa using pow_le_pow_left₀ (mul_nonneg (norm_nonneg v) (norm_nonneg _))
      (mul_le_one₀ nv (norm_nonneg _) (hc i)) 2
  have middle : ‖H.coeff d‖^2≤(N-1)^2 := by
    have middleEq : H.coeff d=((N:ℂ)-1)*q.coeff 0 := by
      rw [coeff,if_pos le_rfl,Nat.sub_self]
      dsimp [v]
      rw [mul_assoc,endpoint,mul_one,sub_mul,one_mul]
    rw [middleEq,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    have hh := mul_le_mul_of_nonneg_left (hc 0) (show 0≤N-1 by linarith)
    simp only [mul_one] at hh
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hh 2
  have high (i : ℕ) (h : d < i) : ‖H.coeff i‖^2≤N^2 := by
    rw [coeff,if_pos h.le,(show q.coeff i=0 from coeff_eq_zero_of_natDegree_lt (by omega)),mul_zero,sub_zero,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np]
    apply pow_le_pow_left₀ (mul_nonneg np.le (norm_nonneg _))
    simpa using mul_le_mul_of_nonneg_left (hc (i-d)) np.le
  have support : H.support ⊆ range ((d+1)+d) := by
    intro i hi
    apply mem_range.mpr
    by_contra! h
    apply (mem_support_iff.mp hi)
    rw [coeff,if_pos (by omega),coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i-d),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]
    ring
  have sumH : (∑ i ∈ H.support,‖H.coeff i‖^2) ≤ (d:ℝ)+(N-1)^2+d*N^2 := by
    refine (sum_le_sum_of_subset_of_nonneg support (fun i _ _ => sq_nonneg _)).trans ?_
    rw [sum_range_add,sum_range_succ]
    have lo := sum_le_sum (s:=range d) (fun i hi => low i (mem_range.mp hi))
    have up := sum_le_sum (s:=range d) (fun i _ => high (d+1+i) (by omega))
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at lo up
    linarith
  have ml := H.mahlerMeasure_le_sqrt_sum_sq_norm_coeff
  have nonneg : 0≤∑ i ∈ H.support,‖H.coeff i‖^2 := sum_nonneg fun i hi => sq_nonneg _
  have sqle := (Real.le_sqrt (mahlerMeasure_nonneg H) nonneg).mp ml
  have mh : H.mahlerMeasure=N*q.mahlerMeasure := (mahlerMeasure_mul g q).trans (by rw [mg])
  rw [mh] at sqle
  have id : (d:ℝ)+(N-1)^2+d*N^2=N^2*(N-1/N) := by
    have hdN : (d:ℝ)=N-1 := by dsimp [N]; ring
    rw [hdN]
    field_simp
    ring
  rw [id] at sumH
  have ineq := sqle.trans sumH
  rw [mul_pow] at ineq
  exact (le_of_mul_le_mul_left ineq (sq_pos_of_pos np))

/-- A quantitative form of the second conjecture of A393039. -/
theorem ternary_upper {d : ℕ} (hd : 1≤d) :
    M d ≤ Real.sqrt ((d:ℝ)+1-1/((d:ℝ)+1)) ∧ M d < Real.sqrt ((d:ℝ)+1) := by
  classical
  have np : 0<(d:ℝ)+1 := by positivity
  have pos : 0≤(d:ℝ)+1-1/((d:ℝ)+1) := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hdiv : 1/((d:ℝ)+1)≤1 := (div_le_iff₀ np).mpr (by linarith)
    linarith
  have bound : M d ≤ Real.sqrt ((d:ℝ)+1-1/((d:ℝ)+1)) := by
    unfold OMA.S_oeis_a393039.M
    apply csSup_le
    · refine ⟨mahler (X^d),X^d,?_,pow_ne_zero _ X_ne_zero,?_,rfl⟩
      · simp
      · intro i
        simp only [coeff_X_pow]
        split_ifs <;> simp
    · rintro r ⟨P,hp,nz,ternary,rfl⟩
      let q := P.map (Int.castRingHom ℂ)
      have dq : q.natDegree=d := by rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int,hp]
      have hc (i : ℕ) : ‖q.coeff i‖≤1 := by
        dsimp [q]
        rw [coeff_map]
        rcases ternary i with h|h|h <;> rw [h] <;> norm_num
      have e₀ : P.coeff d≠0 := by rw [←hp,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz
      have endpt : q.coeff d*q.coeff d=1 := by
        dsimp [q]; rw [coeff_map]
        rcases ternary d with h|h|h
        · rw [h]; norm_num
        · exact (e₀ h).elim
        · rw [h]; norm_num
      rw [mahler_eq]
      exact (Real.le_sqrt q.mahlerMeasure_nonneg pos).mpr (energy_gap hd dq hc endpt)
  exact ⟨bound,bound.trans_lt (Real.sqrt_lt_sqrt pos (by linarith [one_div_pos.mpr np]))⟩

end OMA.TernaryMahler
end

section
namespace OMA.TernaryMahler
open Polynomial Real

/-- The map on the unit circle induced by substitution covers the circle exactly
`n` times. Substitution and periodicity cancel these two factors of `n`. -/
theorem mahlerMeasure_expand (p : ℂ[X]) {n : ℕ} (hn : 0 < n) :
    (expand ℂ n p).mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  rw [mahlerMeasure_def_of_ne_zero ((expand_ne_zero hn).mpr hp),
    mahlerMeasure_def_of_ne_zero hp]
  congr 2
  let f (x : ℝ) := Real.log ‖p.eval (circleMap 0 1 x)‖
  have periodic : Function.Periodic f (2 * π) :=
    fun x => by simp [f, periodic_circleMap 0 1 x]
  have I := periodic.intervalIntegral_add_zsmul_eq (n:ℤ) 0
    (periodic.intervalIntegrable₀ (by positivity) p.intervalIntegrable_mahlerMeasure)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at I
  simp_rw [expand_eval, circleMap_zero_pow, one_pow]
  change (∫ x in (0:ℝ)..2*π, f ((n:ℝ)*x)) = ∫ x in (0:ℝ)..2*π, f x
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)
  rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero]
  exact I

end OMA.TernaryMahler
end

section
namespace OMA.TernaryMahler
open Polynomial

/-- The real conjugate of the golden ratio is strictly inside the unit circle. -/
theorem golden_seed_measure : ((X : ℂ[X])^2 - X - 1).mahlerMeasure = Real.goldenRatio := by
  have sum : (Real.goldenRatio:ℂ) + (Real.goldenConj:ℂ) = 1 := by
    exact_mod_cast Real.goldenRatio_add_goldenConj
  have prod : (Real.goldenRatio:ℂ) * (Real.goldenConj:ℂ) = -1 := by
    exact_mod_cast Real.goldenRatio_mul_goldenConj
  have csum := congrArg (C : ℂ → ℂ[X]) sum
  have cprod := congrArg (C : ℂ → ℂ[X]) prod
  simp only [map_add, map_mul, map_neg, map_one] at csum cprod
  have fac : (X:ℂ[X])^2-X-1 =
      (X-C (Real.goldenRatio:ℂ))*(X-C (Real.goldenConj:ℂ)) := by
    linear_combination X*csum-cprod
  rw [fac, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos,
    abs_of_neg Real.goldenConj_neg, max_eq_right Real.one_lt_goldenRatio.le,
    max_eq_left (by linarith [Real.neg_one_lt_goldenConj] : -Real.goldenConj ≤ 1), mul_one]

end OMA.TernaryMahler
end

section
open Polynomial Finset
namespace OMA.TernaryMahler
open OMA.S_oeis_a393039

theorem value_set_finite (d : ℕ) :
    {x : ℝ | ∃ p : ℤ[X], p.natDegree=d ∧ p≠0 ∧
      (∀ i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) ∧ mahler p=x}.Finite := by
  classical
  let T : Finset ℤ := {-1,0,1}
  let build (f : Fin (d+1) → T) : ℤ[X] := ∑ i, C (f i).val*X^(i.val)
  apply (Set.finite_range (fun f => mahler (build f))).subset
  rintro r ⟨p,hp,_,ter,rfl⟩
  let f : Fin (d+1) → T := fun i => ⟨p.coeff i,by simpa [T] using ter i⟩
  refine ⟨f,congrArg mahler ?_⟩
  change (∑ i : Fin (d+1),C (p.coeff i)*X^(i.val))=p
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i)*X^i)]
  exact (p.as_sum_range_C_mul_X_pow' (show p.natDegree<d+1 by omega)).symm

theorem value_set_nonempty (d : ℕ) :
    {x : ℝ | ∃ p : ℤ[X], p.natDegree=d ∧ p≠0 ∧
      (∀ i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) ∧ mahler p=x}.Nonempty := by
  refine ⟨mahler (X^d),X^d,by simp,pow_ne_zero _ X_ne_zero,?_,rfl⟩
  intro i
  simp only [coeff_X_pow]
  split_ifs <;> simp

theorem attains (d : ℕ) : ∃ p : ℤ[X], p.natDegree=d ∧ p≠0 ∧
    (∀ i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) ∧ mahler p=M d :=
  (value_set_nonempty d).csSup_mem (value_set_finite d)

theorem le_max {d : ℕ} {p : ℤ[X]} (hp : p.natDegree=d) (nz : p≠0)
    (ter : ∀ i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) : mahler p≤M d :=
  le_csSup (value_set_finite d).bddAbove (show ∃ P : ℤ[X], P.natDegree=d ∧ P≠0 ∧
    (∀ i,P.coeff i= -1 ∨ P.coeff i=0 ∨ P.coeff i=1) ∧ mahler P=mahler p from
    ⟨p,hp,nz,ter,rfl⟩)

theorem M_mono (d : ℕ) : M d ≤ M (d+1) := by
  obtain ⟨p,dp,nz,ter,eq⟩ := attains d
  have h := le_max (p:=p*X) (d:=d+1) (by simp [natDegree_mul nz X_ne_zero,dp])
    (mul_ne_zero nz X_ne_zero) (by
      intro i
      cases i with
      | zero => simp
      | succ i => simpa using ter i)
  have mahlerX : mahler (p*X)=mahler p := by
    rw [mahler_eq,Polynomial.map_mul,Polynomial.map_X,mahlerMeasure_mul,mahler_eq]
    simp [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rwa [mahlerX,eq] at h
end OMA.TernaryMahler
end

section
open Finset Polynomial
namespace OMA.TernaryMahler
open OMA.S_oeis_a393039

/-- In the separated product the coefficient index has a unique quotient
and remainder, so there are no additions of potentially equal signs. -/
theorem separated_coeff {P Q : ℤ[X]} {r : ℕ} (deg : P.natDegree<r) (n : ℕ) :
    (P*expand ℤ r Q).coeff n=P.coeff (n%r)*Q.coeff (n/r) := by
  have hr : 0<r := by omega
  have decomp := Nat.mod_add_div n r
  rw [coeff_mul,sum_eq_single (n%r,r*(n/r))]
  · rw [coeff_expand_mul' hr]
  · rintro ⟨i,j⟩ ij ne
    have sum : i+j=n := mem_antidiagonal.mp ij
    change P.coeff i*(expand ℤ r Q).coeff j=0
    by_cases small : i<r
    · rw [coeff_expand hr]
      split_ifs with div
      · exfalso
        obtain ⟨t,rt⟩ := div
        apply ne
        have rem : n%r=i := by
          rw [←sum,rt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
        exact Prod.ext (by simpa using rem.symm) (by simp only; omega)
      · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),zero_mul]
  · intro notmem
    exact (notmem (mem_antidiagonal.mpr decomp)).elim

/-- Separating the supports of two extremizers proves supermultiplicativity
when the degree is indexed by the number of coefficients. -/
theorem length_product (d e : ℕ) : M d*M e ≤ M (d+e*(d+1)) := by
  obtain ⟨p,dp,p0,pt,pv⟩ := attains d
  obtain ⟨q,dq,q0,qt,qv⟩ := attains e
  let f := p*expand ℤ (d+1) q
  have ep : expand ℤ (d+1) q≠0 := (expand_ne_zero (by omega)).mpr q0
  have fd : f.natDegree=d+e*(d+1) := by rw [show f=p*expand ℤ (d+1) q by rfl,natDegree_mul p0 ep,natDegree_expand,dp,dq]
  have ft (i : ℕ) : f.coeff i= -1 ∨ f.coeff i=0 ∨ f.coeff i=1 := by
    rw [show f=p*expand ℤ (d+1) q by rfl,separated_coeff (by omega)]
    rcases pt (i%(d+1)) with h|h|h <;> rcases qt (i/(d+1)) with g|g|g <;> rw [h,g] <;> norm_num
  have value : mahler f=M d*M e := by
    rw [←pv,←qv,mahler_eq,mahler_eq p,mahler_eq q]
    dsimp only [f]
    rw [Polynomial.map_mul,Polynomial.map_expand,mahlerMeasure_mul,mahlerMeasure_expand _ (by omega)]
  rw [←value]
  exact le_max fd (mul_ne_zero p0 ep) ft
end OMA.TernaryMahler
end

section
open Finset Polynomial
namespace OMA.TernaryMahler
open OMA.S_oeis_a393039

theorem one_le_max (d : ℕ) : 1≤M d := by
  have h := le_max (p := (X:ℤ[X])^d) (d := d) (by simp) (pow_ne_zero _ X_ne_zero) (by
    intro i
    simp only [coeff_X_pow]
    split_ifs <;> simp)
  have val : ∀ t : ℕ, ((X : ℂ[X])^t).mahlerMeasure=1 := by
    intro t
    induction t with
    | zero => simp [mahlerMeasure_one]
    | succ t ih => rw [pow_succ,mahlerMeasure_mul,ih]; simp [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  simpa [mahler_eq,val] using h

theorem golden_le_max : Real.goldenRatio ≤ M 2 := by
  let P : ℤ[X] := X^2-X-1
  have deg : P.natDegree=2 := by dsimp [P]; compute_degree!
  have nz : P≠0 := by intro H; simp [H] at deg
  have tern (i : ℕ) : P.coeff i= -1 ∨ P.coeff i=0 ∨ P.coeff i=1 := by
    dsimp only [P]
    simp only [coeff_sub,coeff_X_pow,coeff_X,coeff_one]
    split_ifs <;> omega
  have h := le_max deg nz tern
  simpa [P,mahler_eq,golden_seed_measure] using h

theorem triple_gain (d : ℕ) : Real.goldenRatio*M d ≤ M (3*d+2) := by
  calc
    Real.goldenRatio*M d ≤ M 2*M d := mul_le_mul_of_nonneg_right golden_le_max (by linarith [one_le_max d])
    _ = M d*M 2 := mul_comm _ _
    _ ≤ M (3*d+2) := by convert length_product d 2 using 1; ring_nf

theorem geometric_lower (k : ℕ) : Real.goldenRatio^k ≤ M (3^k-1) := by
  induction k with
  | zero => simpa using one_le_max 0
  | succ k ih =>
    have pos : 0 < 3^k := pow_pos (by decide) _
    have idx : 3*(3^k-1)+2=3^(k+1)-1 := by rw [pow_succ]; omega
    rw [pow_succ, mul_comm,←idx]
    exact (mul_le_mul_of_nonneg_left ih Real.goldenRatio_pos.le).trans (triple_gain _)

theorem strict_in_every_interval (d : ℕ) : ∃ j, d≤j ∧ j<3*d+2 ∧ M j<M (j+1) := by
  by_contra! H
  have const : ∀ n : ℕ, n≤3*d+2 → M n ≤ M d ∨ n<d := by
    intro n
    induction n with
    | zero =>
      intro _
      by_cases h : 0<d
      · exact Or.inr h
      · have : d=0 := by omega
        simp [this]
    | succ n ih =>
      intro hn
      by_cases hd : n<d
      · by_cases h : n+1=d
        · simp [h]
        · exact Or.inr (by omega)
      · rcases ih (by omega) with h|h
        · exact Or.inl ((H n (by omega) (by omega)).trans h)
        · omega
  have h := const (3*d+2) le_rfl
  have strict : M d<Real.goldenRatio*M d := by
    simpa using mul_lt_mul_of_pos_right Real.one_lt_goldenRatio (by linarith [one_le_max d] : 0<M d)
  rcases h with h|h
  · linarith [triple_gain d]
  · omega
end OMA.TernaryMahler
end

section
open Finset Polynomial
namespace OMA.TernaryMahler
open OMA.S_oeis_a393039

theorem support_bound {p : ℤ[X]} (ter : ∀i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) :
    mahler p≤Real.sqrt p.support.card := by
  let q := p.map (Int.castRingHom ℂ)
  have support : q.support=p.support := support_map_of_injective _ (Int.castRingHom ℂ).injective_int
  rw [mahler_eq]
  refine (q.mahlerMeasure_le_sqrt_sum_sq_norm_coeff).trans (Real.sqrt_le_sqrt ?_)
  rw [support]
  calc
    (∑ i∈p.support,‖q.coeff i‖^2) ≤ ∑ _i∈p.support,(1:ℝ) := by
      apply sum_le_sum
      intro i _
      rcases ter i with h|h|h <;> simp [q,coeff_map,h]
    _ = _ := by simp

/-- A zero constant coefficient removes a redundant power of X. This cannot occur
at the first plateau because it would already give a plateau one degree earlier. -/
theorem extremal_endpoint {d : ℕ} (big : 1<d) (prev : M (d-1)<M d)
    {p : ℤ[X]} (deg : p.natDegree=d) (nz : p≠0)
    (ter : ∀i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) (maximal : mahler p=M d) :
    p.coeff 0≠0 := by
  intro h
  obtain ⟨q,rfl⟩ := X_dvd_iff.mpr h
  have qnz : q ≠ 0 := by intro H; simp [H] at nz
  have dq : q.natDegree=d-1 := by rw [natDegree_mul X_ne_zero qnz,natDegree_X] at deg; omega
  have tq (i : ℕ) : q.coeff i= -1 ∨ q.coeff i=0 ∨ q.coeff i=1 := by
    simpa using ter (i+1)
  have val : mahler (X*q)=mahler q := by
    rw [mahler_eq,Polynomial.map_mul,Polynomial.map_X,mahlerMeasure_mul,mahler_eq]
    simp [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rw [val] at maximal
  exact (not_lt_of_ge (maximal ▸ le_max dq qnz tq)) prev

theorem missing_support {d : ℕ} {p : ℤ[X]} (deg : p.natDegree=d) {i : ℕ} (inside : i≤d)
    (zero : p.coeff i=0) : p.support.card ≤ d := by
  have sub : p.support ⊆ (range (d+1)).erase i := by
    intro j hj
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_support_iff.mp hj) zero,
      mem_range.mpr (by have := le_natDegree_of_mem_supp j hj; omega)⟩
  simpa [card_erase_of_mem (mem_range.mpr (show i<d+1 by omega))] using card_le_card sub

/-- Any potential plateau has to beat every lower-degree separated product. -/
theorem plateau_threshold {d e f : ℕ} (h : e+f*(e+1)≤d) : M e*M f≤M d :=
  (length_product _ _).trans (monotone_nat_of_le_succ M_mono h)
end OMA.TernaryMahler
end

section
open Polynomial
namespace OMA.TernaryMahler
open OMA.S_oeis_a393039

theorem neg_comp_measure (p : ℂ[X]) : (p.comp (-X)).mahlerMeasure=p.mahlerMeasure := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,mahlerMeasure_eq_leadingCoeff_mul_prod_roots p,
    roots_comp_neg_X,leadingCoeff_comp (by simp : (-X : ℂ[X]).natDegree ≠ 0),norm_mul,norm_pow]
  simp [Multiset.map_map]

theorem graeffe_step {p q : ℂ[X]} (h : expand ℂ 2 q=p*p.comp (-X)) :
    q.mahlerMeasure=p.mahlerMeasure^2 := by
  rw [←mahlerMeasure_expand q (by decide : 0<2),h,mahlerMeasure_mul,neg_comp_measure,pow_two]

end OMA.TernaryMahler
end

section
open Polynomial Finset
namespace OMA.TernaryMahler
open OMA.S_oeis_a393039

theorem graeffe_int {p q : ℤ[X]} (h : expand ℤ 2 q=p*p.comp (-X)) :
    mahler q=(mahler p)^2 := by
  rw [mahler_eq,mahler_eq p]
  apply graeffe_step
  simpa [Polynomial.map_expand,Polynomial.map_comp] using congrArg (Polynomial.map (Int.castRingHom ℂ)) h

/-- Bounding the final Graeffe row by an individual coefficient gives an
integer-arithmetic sufficient condition for an increase at this degree. -/
theorem row_certificate {D l k : ℕ} (Dpos : 1<D) (kpos : 0<k)
    (P : ℕ→ℤ[X]) (deg : (P 0).natDegree=D) (nz : P 0≠0)
    (ternary : ∀ i,(P 0).coeff i= -1 ∨ (P 0).coeff i=0 ∨ (P 0).coeff i=1)
    (steps : ∀ j<k,expand ℤ 2 (P (j+1))=P j*(P j).comp (-X))
    (lastDegree : (P k).natDegree ≤ D)
    (large : ((D:ℝ)-1/(D:ℝ))^(2^(k-1))*(D.choose l) < |((P k).coeff l:ℝ)|) :
    M (D-1)<M D := by
  have powers (j : ℕ) (bound : j≤k) : mahler (P j)=(mahler (P 0))^(2^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [graeffe_int (steps j (by omega)),ih (by omega),pow_succ (a:=2),pow_mul]
  let q := (P k).map (Int.castRingHom ℂ)
  have coef := norm_coeff_le_choose_mul_mahlerMeasure l q
  have qdeg : q.natDegree ≤ D := by
    simpa [q,Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int] using lastDegree
  have c := Nat.choose_le_choose l qdeg
  have scaled := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr c) q.mahlerMeasure_nonneg
  have rhs : |((P k).coeff l:ℝ)|≤(D.choose l:ℝ)*mahler (P k) := by
    simpa [q,mahler_eq,coeff_map,Complex.norm_intCast] using coef.trans scaled
  rw [powers k le_rfl] at rhs
  have count : 2^k=2*(2^(k-1)) := by rw [←pow_succ']; congr 1; omega
  rw [count,pow_mul] at rhs
  have oneD : 1≤(D:ℝ) := by exact_mod_cast (show 1≤D by omega)
  have base : 0≤(D:ℝ)-1/D := sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
  have above : (D:ℝ)-1/(D:ℝ)<(mahler (P 0))^2 := by
    by_contra! hc
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) hc (2^(k-1))) (Nat.cast_nonneg (α:=ℝ) (D.choose l))
    linarith
  have upper := (ternary_upper (d:=D-1) (by omega)).1
  have dd : ((D-1:ℕ):ℝ)+1=D := by rw [Nat.cast_sub (by omega : 1≤D)]; push_cast; ring
  rw [dd] at upper
  have pos : 0 ≤ mahler (P 0) := by rw [mahler_eq]; exact mahlerMeasure_nonneg _
  have nonzero : mahler (P 0)≠0 := by
    intro h
    exact (not_lt_of_ge base) (by simpa only [h,zero_pow (by decide : 2≠0)] using above)
  exact (upper.trans_lt ((Real.sqrt_lt' (lt_of_le_of_ne pos nonzero.symm)).mpr above)).trans_le (le_max deg nz ternary)

end OMA.TernaryMahler
end

section
open Polynomial Finset
namespace OMA.TernaryMahler
open OMA.S_oeis_a393039

theorem row_coeff (a : List ℤ) (n : ℕ) :
    (ofFn a.length (fun i => a[i.val]?.getD 0)).coeff n=a[n]?.getD 0 := by
  by_cases h : n<a.length
  · exact ofFn_coeff_eq_val_of_lt _ h
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega),List.getElem?_eq_none (by omega)]; rfl

theorem checked_rows {D k l : ℕ} (Dpos : 1<D) (kpos : 0<k) (a : ℕ→List ℤ)
    (hlen : ∀ j : Fin (k+1), (a j.val).length=D+1)
    (lead : (a 0)[D]?.getD 0≠0)
    (dig : ∀ i : Fin (D+1), (a 0)[i.val]?.getD 0= -1 ∨ (a 0)[i.val]?.getD 0=0 ∨ (a 0)[i.val]?.getD 0=1)
    (data : ∀ j : Fin k, ∀ n : Fin (2*D+1),
      (if 2∣n.val then (a (j.val+1))[n.val/2]?.getD 0 else 0) =
      ∑ i ∈ range (n.val+1), (a j.val)[i]?.getD 0 * ((a j.val)[n.val-i]?.getD 0*(-1)^(n.val-i)))
    (bound : ((D:ℤ)^2-1)^(2^(k-1))*(D.choose l) < abs ((a k)[l]?.getD 0)*(D:ℤ)^(2^(k-1))) :
    M (D-1)<M D := by
  let P (j : ℕ) := ofFn (a j).length (fun i => (a j)[i.val]?.getD 0)
  have coeff (j n : ℕ) : (P j).coeff n=(a j)[n]?.getD 0 := row_coeff _ _
  have degree (j : ℕ) (h : j≤k) : (P j).natDegree≤D := by
    have len := hlen ⟨j,by omega⟩
    change (a j).length=D+1 at len
    have e := ofFn_natDegree_lt (show 1≤(a j).length by omega)
      (fun i => (a j)[i.val]?.getD 0)
    dsimp only [P]
    omega
  have top : (P 0).coeff D ≠ 0 := by simpa only [coeff] using lead
  have DD : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have rr : (D:ℝ)-1/D=((D:ℝ)^2-1)/D := by field_simp
  refine row_certificate (l := l) Dpos kpos P (natDegree_eq_of_le_of_coeff_ne_zero (degree 0 (by omega)) top)
    (by intro h; simp [h] at top) ?_ ?_ (degree k le_rfl) ?_

  · intro i
    by_cases hi : i≤D
    · simpa only [coeff] using dig ⟨i,by omega⟩
    · exact Or.inr (Or.inl (coeff_eq_zero_of_natDegree_lt (by have := degree 0 (by omega); omega)))
  · intro j hj
    ext n
    by_cases small : n≤2*D
    · rw [coeff_expand (by decide : 0<2),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have negX : (-X:ℤ[X])=C (-1)*X := by simp
      simp only [negX,comp_C_mul_X_coeff,coeff]
      exact data ⟨j,hj⟩ ⟨n,by omega⟩
    · have first := degree j (by omega)
      have second := degree (j+1) (by omega)
      rw [coeff_eq_zero_of_natDegree_lt,coeff_eq_zero_of_natDegree_lt]
      · exact (natDegree_mul_le.trans_lt (by
          rw [show ((P j).comp (-X)).natDegree=(P j).natDegree by
            simp [natDegree,degree_comp_neg_X]]
          omega))
      · rw [natDegree_expand]; omega
  · rw [coeff,rr,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos DD _)]
    exact_mod_cast bound

end OMA.TernaryMahler
end

section
open OMA.S_oeis_a393039 Finset
namespace OMA.TernaryMahler

set_option maxRecDepth 8192 in
/-- The sign vectors are taken from Table 2 of Borwein and Mossinghoff, Barker
sequences and flat polynomials. Every row of the Graeffe iteration and the
final integer comparison are verified here. -/
theorem finite_graeffe_rises (d : ℕ) (tested : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=9 ∨ d=10 ∨ d=11) :
    M d < M (d+1) := by
  let rows (D : ℕ) (seed : List ℤ) (j : ℕ) : List ℤ := Nat.rec seed
    (fun _ row => (List.range (D+1)).map (fun t => (List.range (2*t+1)).foldl
      (fun s i => s+row[i]?.getD 0*(row[2*t-i]?.getD 0*(-1)^(2*t-i))) 0)) j
  rcases tested with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply checked_rows (D:=2) (k:=2) (l:=1) (by decide) (by decide) (rows 2 [1,1,-1]) <;>
      dsimp only [rows] <;> decide +kernel
  · apply checked_rows (D:=3) (k:=4) (l:=2) (by decide) (by decide) (rows 3 [1,1,1,-1]) <;>
      dsimp only [rows] <;> decide +kernel
  · apply checked_rows (D:=4) (k:=5) (l:=2) (by decide) (by decide) (rows 4 [1,1,1,-1,1]) <;>
      dsimp only [rows] <;> decide +kernel
  · apply checked_rows (D:=5) (k:=8) (l:=3) (by decide) (by decide) (rows 5 [1,1,1,1,-1,1]) <;>
      dsimp only [rows] <;> decide +kernel
  · apply checked_rows (D:=6) (k:=7) (l:=3) (by decide) (by decide) (rows 6 [1,1,1,-1,-1,1,-1]) <;>
      dsimp only [rows] <;> decide +kernel
  · apply checked_rows (D:=7) (k:=9) (l:=4) (by decide) (by decide) (rows 7 [1,1,1,1,-1,-1,1,-1]) <;>
      dsimp only [rows] <;> decide +kernel
  · apply checked_rows (D:=10) (k:=10) (l:=5) (by decide) (by decide) (rows 10 [1,1,1,-1,-1,-1,1,-1,-1,1,-1]) <;>
      dsimp only [rows] <;> decide +kernel
  · apply checked_rows (D:=11) (k:=10) (l:=6) (by decide) (by decide) (rows 11 [1,1,1,1,1,-1,-1,1,1,-1,1,-1]) <;>
      dsimp only [rows] <;> decide +kernel
  · apply checked_rows (D:=12) (k:=8) (l:=6) (by decide) (by decide) (rows 12 [1,1,1,1,1,-1,-1,1,1,-1,1,-1,1]) <;>
      dsimp only [rows] <;> decide +kernel
end OMA.TernaryMahler
end

section
namespace OMA.R_oeis_a393039_R1
open Polynomial Finset OMA.S_oeis_a393039 OMA.TernaryMahler

/-- Improve a Littlewood polynomial by one degree. Only candidates above the
explicit golden-ratio bound and all shorter separated products can matter. -/
def H1 : Prop :=
  ∀ (d : ℕ), 7 ≤ d → (d ≤ 8 ∨ 12 ≤ d) → ∀ p : ℤ[X], p.natDegree = d →
    (∀ i ≤ d, p.coeff i = -1 ∨ p.coeff i = 1) →
    (∀ k : ℕ, 3^k ≤ d+1 → Real.goldenRatio^k ≤ mahler p) →
    (∀ e f : ℕ, 1 ≤ e → 1 ≤ f → e+f*(e+1) ≤ d → M e*M f ≤ mahler p) →
    ∃ q : ℤ[X], q.natDegree = d+1 ∧
      (∀ i, q.coeff i = -1 ∨ q.coeff i = 0 ∨ q.coeff i = 1) ∧ mahler p < mahler q

/-- Improve a polynomial with an interior zero and nonzero endpoints. The only
case left by Landau's bound has next-degree maximum at most the square root
of the number of nonzero coefficients. -/
def H2 : Prop :=
  ∀ (d : ℕ), 7 ≤ d → (d ≤ 8 ∨ 12 ≤ d) → ∀ p : ℤ[X], p.natDegree = d →
    p.coeff 0 ≠ 0 → (∃ i, 0 < i ∧ i < d ∧ p.coeff i = 0) →
    (∀ i, p.coeff i = -1 ∨ p.coeff i = 0 ∨ p.coeff i = 1) →
    (∀ k : ℕ, 3^k ≤ d+1 → Real.goldenRatio^k ≤ mahler p) →
    (∀ e f : ℕ, 1 ≤ e → 1 ≤ f → e+f*(e+1) ≤ d → M e*M f ≤ mahler p) →
    p.support.card ≤ d → M (d+1) ≤ Real.sqrt p.support.card →
    ∃ q : ℤ[X], q.natDegree = d+1 ∧
      (∀ i, q.coeff i = -1 ∨ q.coeff i = 0 ∨ q.coeff i = 1) ∧ mahler p < mahler q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393039.main := by
  intro dense sparse
  have grow (d : ℕ) : 1 ≤ d → M d < M (d+1) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hpos
      by_cases certified : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=9 ∨ d=10 ∨ d=11
      · exact finite_graeffe_rises d certified
      have big : 7≤d := by omega
      have other : d≤8 ∨ 12≤d := by omega
      obtain ⟨p,deg,nz,ternary,eq⟩ := attains d
      have prev : M (d-1) < M d := by simpa [Nat.sub_add_cancel hpos] using ih (d-1) (by omega) (by omega)
      have const := extremal_endpoint (by omega : 1<d) prev deg nz ternary eq
      have leading : p.coeff d ≠ 0 := by rw [←deg,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz
      have lower (k : ℕ) (small : 3^k≤d+1) : Real.goldenRatio^k ≤ mahler p := by
        rw [eq]
        exact (geometric_lower k).trans (monotone_nat_of_le_succ M_mono (by omega))
      have product (e f : ℕ) (_ : 1≤e) (_ : 1≤f) (h : e+f*(e+1)≤d) : M e*M f ≤ mahler p := by
        rw [eq]; exact plateau_threshold h
      have finish (q : ℤ[X]) (dq : q.natDegree=d+1)
          (qt : ∀ i,q.coeff i= -1 ∨ q.coeff i=0 ∨ q.coeff i=1) (gain : mahler p < mahler q) :
          M d < M (d+1) := by
        have nq : q ≠ 0 := by intro E; simp [E] at dq
        rw [←eq]
        exact gain.trans_le (le_max dq nq qt)
      by_cases hole : ∃ i, 0 < i ∧ i < d ∧ p.coeff i=0
      · by_cases cut : M (d+1)≤Real.sqrt p.support.card
        · obtain ⟨i,positive,id,hi⟩ := hole
          obtain ⟨q,dq,qt,hq⟩ := sparse d big other p deg const ⟨i,positive,id,hi⟩ ternary lower product
            (missing_support deg id.le hi) cut
          exact finish q dq qt hq
        · rw [←eq]
          exact (support_bound ternary).trans_lt (lt_of_not_ge cut)
      · have full (i : ℕ) (hi : i≤d) : p.coeff i= -1 ∨ p.coeff i=1 := by
          rcases ternary i with h|h|h
          · exact Or.inl h
          · by_cases iz : i=0
            · exact (const (iz ▸ h)).elim
            by_cases id : i=d
            · exact (leading (id ▸ h)).elim
            exact (hole ⟨i,by omega,by omega,h⟩).elim
          · exact Or.inr h
        obtain ⟨q,dq,qt,hq⟩ := dense d big other p deg full lower product
        exact finish q dq qt hq
  exact fun d hd => ⟨grow d hd,(ternary_upper hd).2⟩
end OMA.R_oeis_a393039_R1
end
