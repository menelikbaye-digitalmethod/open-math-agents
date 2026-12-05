import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3

/-! Split the arithmetic certificate into a polynomial-quotient construction
and independent finite-prime alignment on an admissible subprogression. -/

-- Credit: @JinhyeokYun

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3_H2_R1

open Polynomial Finset Filter

/-- Interior square phase, with an error of at most one twentieth, forces
the second Kummer boundary at the actual integer. -/
theorem square_phase {n p z a b e : ℤ} (hp : 0<p) (hb : 0<b)
    (identity : b*n=(b*z+a)*p^2+e)
    (lower : 3*b≤5*a) (upper : 10*a≤9*b)
    (errlo : -(b*p^2)≤20*e) (errhi : 20*e≤b*p^2) :
    p^2≤2*(n%p^2) := by
  let r := n-z*p^2
  have rel : b*r=a*p^2+e := by dsimp [r]; nlinarith only [identity]
  have lo := mul_le_mul_of_nonneg_right lower (sq_nonneg p)
  have hi := mul_le_mul_of_nonneg_right upper (sq_nonneg p)
  have strict := mul_pos hb (sq_pos_of_pos hp)
  have rlo : p^2≤2*r := (mul_le_mul_iff_right₀ hb).mp (by nlinarith only [rel,lo,errlo,strict])
  have rhi : r<p^2 := (mul_lt_mul_iff_right₀ hb).mp (by nlinarith only [rel,hi,errhi,strict])
  have rn : 0≤r := by nlinarith only [rlo,sq_nonneg p]
  have eq : n=r+p^2*z := by dsimp [r]; ring
  calc
    p^2 ≤ 2*r := rlo
    _ = 2*(n%p^2) := by conv_rhs => rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt rn rhi]


theorem polynomial_tail (f r : ℤ[X]) (hd : r.degree<(f^2).degree) :
    ∀ᶠ t : ℕ in atTop, 20*|r.eval (t:ℤ)|≤(f.eval (t:ℤ))^2 := by
  let cast := Int.castRingHom ℝ
  have inj : Function.Injective cast := by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h
  have deg : (r.map cast).degree<((f^2).map cast).degree := by
    simpa only [degree_map_eq_of_injective inj] using hd
  have litt := Polynomial.isLittleO_atTop_of_degree_lt (r.map cast) ((f^2).map cast) deg
  have ev := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (litt.bound (by norm_num : (0:ℝ)<1/20))
  filter_upwards [ev] with t ht
  have eval_cast (P : ℤ[X]) : (P.map cast).eval (t:ℝ)=((P.eval (t:ℤ):ℤ):ℝ) := by
    have eq : (t:ℝ)=cast (t:ℤ) := by simp [cast]
    rw [eq,Polynomial.eval_map_apply]; rfl
  change ‖(r.map cast).eval (t:ℝ)‖≤1/20*‖((f^2).map cast).eval (t:ℝ)‖ at ht
  rw [eval_cast,eval_cast,Polynomial.eval_pow] at ht
  simp only [Real.norm_eq_abs,Int.cast_pow] at ht
  rw [abs_of_nonneg (sq_nonneg ((f.eval (t:ℤ):ℤ):ℝ))] at ht
  have hc : (20:ℝ)*|((r.eval (t:ℤ):ℤ):ℝ)|≤((f.eval (t:ℤ):ℤ):ℝ)^2 := by linarith
  exact_mod_cast hc

private theorem eventual_square (E f : ℤ[X]) {b a : ℤ} (V R : ℤ[X])
    (hb : 0<b) (low : 3*b≤5*a) (high : 10*a≤9*b)
    (id : C b*E=f^2*V+R) (deg : R.degree<(f^2).degree)
    (res : ∀ t : ℕ, V.eval (t:ℤ)%b=a) :
    ∀ᶠ t : ℕ in atTop, 0≤E.eval (t:ℤ) → 0<f.eval (t:ℤ) →
      (f.eval (t:ℤ)).natAbs^2≤2*((E.eval (t:ℤ)).natAbs%(f.eval (t:ℤ)).natAbs^2) := by
  filter_upwards [polynomial_tail f R deg] with t err
  intro en fp
  have pos : 1≤b := by omega
  have absR := abs_le.mp (show |R.eval (t:ℤ)|≤|R.eval (t:ℤ)| by rfl)
  have mul := mul_le_mul_of_nonneg_right pos (sq_nonneg (f.eval (t:ℤ)))
  have div := Int.emod_add_mul_ediv (V.eval (t:ℤ)) b
  rw [res t] at div
  have eid := congrArg (Polynomial.eval (t:ℤ)) id
  simp only [eval_mul,eval_C,eval_add,eval_pow] at eid
  have alg : b*E.eval (t:ℤ)=(b*(V.eval (t:ℤ)/b)+a)*(f.eval (t:ℤ))^2+R.eval (t:ℤ) := by
    rw [show b*(V.eval (t:ℤ)/b)+a=V.eval (t:ℤ) by omega,eid]; ring
  have sq := square_phase fp hb alg low high
    (by nlinarith only [err,absR.1,mul]) (by nlinarith only [err,absR.2,mul])
  have ce := Int.natAbs_of_nonneg en
  have cf := Int.natAbs_of_nonneg fp.le
  exact_mod_cast (show ((f.eval (t:ℤ)).natAbs:ℤ)^2≤
    2*(((E.eval (t:ℤ)).natAbs:ℤ)%((f.eval (t:ℤ)).natAbs:ℤ)^2) by simpa [ce,cf] using sq)

/-- A polynomial identity for each candidate leaves a remainder of smaller degree.
The quotient always lies in a fixed upper-half residue class. -/
def H1 : Prop := ∀ L d : ℕ, 19≤L → 0<d →
  ∃ (E : ℤ[X]) (fs : Finset ℤ[X]) (K T : ℕ), 0<E.natDegree ∧ 0<K ∧
    (∀ f∈fs, BunyakovskyCondition f) ∧ SchinzelCondition fs ∧
    (∀ t≥T, let n := (E.eval (t:ℤ)).natAbs
            let U := fs.image (fun f => (f.eval (t:ℤ)).natAbs)
            (L:ℤ)≤E.eval (t:ℤ) ∧ d∣n+1 ∧ n.descFactorial L∣K*U.prod id ∧
            ∀ f∈fs, (K:ℤ)<f.eval (t:ℤ)) ∧
    ∀ f∈fs, ∃ (b a : ℤ) (V R : ℤ[X]), 0<b ∧ 3*b≤5*a ∧ 10*a≤9*b ∧
      C b*E=f^2*V+R ∧ R.degree<(f^2).degree ∧ ∀ t : ℕ, V.eval (t:ℤ)%b=a

/-- On one affine progression an admissible family stays admissible and the
fixed prime divisors of an arbitrary fixed integer have enough carries. -/
def H2 : Prop := ∀ (E : ℤ[X]) (fs : Finset ℤ[X]) (K : ℕ), 0<E.natDegree → 0<K →
  (∀ f∈fs, BunyakovskyCondition f) → SchinzelCondition fs →
  ∃ m a : ℕ, 0 < m ∧
    (let A : ℤ[X] := C (m:ℤ)*X+C (a:ℤ)
     let gs := fs.image (fun f => f.comp A)
     (∀ g∈gs, BunyakovskyCondition g) ∧ SchinzelCondition gs ∧
     ∀ (t p : ℕ), p∈K.primeFactors → K.factorization p≤
       (E.eval ((m*t+a:ℕ):ℤ)).natAbs.centralBinom.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H2 := by
  classical
  intro h1 h2 L d hL hd
  obtain ⟨E,fs,K,T,dE,hK,bun,adm,base,ident⟩ := h1 L d hL hd
  obtain ⟨m,a,hm,gbun,gadm,localp⟩ := h2 E fs K dE hK bun adm
  let A : ℤ[X] := C (m:ℤ)*X+C (a:ℤ)
  let gs := fs.image (fun f => f.comp A)
  have phase (f : ℤ[X]) (hf : f∈fs) : ∀ᶠ t : ℕ in atTop, 0≤E.eval (t:ℤ) → 0<f.eval (t:ℤ) →
      (f.eval (t:ℤ)).natAbs^2≤2*((E.eval (t:ℤ)).natAbs%(f.eval (t:ℤ)).natAbs^2) := by
    obtain ⟨b,c,V,R,hb,lo,hi,eq,deg,res⟩ := ident f hf
    exact eventual_square E f V R hb lo hi eq deg res
  obtain ⟨T',hT'⟩ := eventually_atTop.mp ((eventually_all_finset fs).2 phase)
  refine ⟨E.comp A,gs,K,max T T',?_,hK,gbun,gadm,?_⟩
  · rw [Polynomial.natDegree_comp,show A.natDegree=1 from Polynomial.natDegree_linear (by exact_mod_cast hm.ne')]
    simpa
  intro t ht
  let s := m*t+a
  have ts : t ≤ s := by dsimp [s]; nlinarith only [Nat.mul_le_mul_right t (show 1 ≤ m by omega)]
  have evalA (g : ℤ[X]) : (g.comp A).eval (t:ℤ)=g.eval (s:ℤ) := by simp [Polynomial.eval_comp,A,s]
  have image : gs.image (fun g => (g.eval (t:ℤ)).natAbs)=fs.image (fun f => (f.eval (s:ℤ)).natAbs) := by
    ext u; simp [gs,evalA]
  dsimp only
  rw [evalA,image]
  obtain ⟨nlarge,align,cover,large⟩ := base s ((le_max_left _ _).trans (ht.trans ts))
  have sT : T' ≤ s := (le_max_right _ _).trans (ht.trans ts)
  have en : 0≤E.eval (s:ℤ) := by omega
  have ce := Int.natAbs_of_nonneg en
  refine ⟨by exact_mod_cast (show (L:ℤ)≤((E.eval (s:ℤ)).natAbs:ℤ) by simpa [ce] using nlarge),
    align,cover,(fun p hp _ => localp t p hp),?_⟩
  intro u hu
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
  have positive : 0<f.eval (s:ℤ) := by have := large f hf; omega
  have cf := Int.natAbs_of_nonneg positive.le
  exact ⟨by exact_mod_cast (show (K:ℤ)<((f.eval (s:ℤ)).natAbs:ℤ) by simpa [cf] using large f hf),
    hT' s sT f hf en positive⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3_H2_R1
