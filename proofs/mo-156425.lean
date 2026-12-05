import OMAStatements.S_mo_156425

/-! Formal branches and coefficients for MO 156425. Contributor: @thomasharvey94. -/

namespace OMA.S_mo_156425
open PowerSeries
noncomputable section

private def T : Series := rescale (3:ℚ) (PowerSeries.map (Nat.castRingHom ℚ) catalanSeries)
private def Q : Series := (1-4*X*T)*T^2
private abbrev two (f:Series) := expand 2 (by decide) f

private theorem core : T^2*(3*X)+1=T := by
  have h:=congrArg (fun f:PowerSeries ℕ=>rescale (3:ℚ) (PowerSeries.map (Nat.castRingHom ℚ) f))
    catalanSeries_sq_mul_X_add_one
  simpa [T,rescale_X,map_ofNat] using h

private theorem tc (n:ℕ) : coeff n T=(3:ℚ)^n*(catalan n:ℚ) := by simp [T]
private theorem t0 : constantCoeff T=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,tc];simp

private theorem q_alg : 3*Q=4*T-T^2 := by
  unfold Q;linear_combination -4*T*core
private theorem q0 : constantCoeff Q=1 := by simp [Q,t0]

private theorem catalan_ratio (n:ℕ) :
    ((n:ℚ)+2)*(catalan (n+1):ℚ)=2*(2*n+1)*(catalan n:ℚ) := by
  have a:=succ_mul_catalan_eq_centralBinom n
  have b:=succ_mul_catalan_eq_centralBinom (n+1)
  have c:=Nat.succ_mul_centralBinom_succ n
  rw [←a,←b] at c
  have hc : ((n:ℚ)+1)*(((n:ℚ)+1+1)*(catalan (n+1):ℚ))=
      2*(2*(n:ℚ)+1)*(((n:ℚ)+1)*(catalan n:ℚ)):=by exact_mod_cast c
  apply mul_left_cancel₀ (show (n:ℚ)+1≠0 by positivity)
  linear_combination hc

private theorem qcoeff (n:ℕ) :
    coeff n Q=2*(3:ℚ)^n*((2*n).choose n:ℚ)/(((n:ℚ)+1)*(n+2)) := by
  have h1 : 3*(T^2*X)=T-1 := by linear_combination core
  have hw:=congrArg (coeff (n+1)) h1
  have h3 : (3:Series)=C (3:ℚ):=(map_ofNat C 3).symm
  rw [h3,coeff_C_mul,coeff_succ_mul_X,map_sub,tc,coeff_one,if_neg (by omega),sub_zero,pow_succ (3:ℚ) n] at hw
  have ts : coeff n (T^2)=(3:ℚ)^n*(catalan (n+1):ℚ):=by linarith
  have h:=congrArg (coeff n) q_alg
  rw [h3,coeff_C_mul,map_sub,show (4:Series)=C (4:ℚ) from (map_ofNat C 4).symm,coeff_C_mul,tc,ts] at h
  have cn : (((2*n).choose n:ℕ):ℚ)=((n:ℚ)+1)*(catalan n:ℚ) := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom n).symm
  have hh : coeff n Q*((n:ℚ)+2)=2*3^n*(catalan n:ℚ) := by
    linear_combination ((n:ℚ)+2)/3*h - (3:ℚ)^n/3*(catalan_ratio n)
  rw [cn]
  have a:(n:ℚ)+1≠0:=by positivity
  have b:(n:ℚ)+2≠0:=by positivity
  apply (eq_div_iff (mul_ne_zero a b)).mpr
  linear_combination ((n:ℚ)+1)*hh

private theorem no_radical : ¬∃A:Series,A^2*(1-3*X)=X := by
  rintro ⟨A,h⟩
  have h0:=congrArg constantCoeff h
  simp at h0
  obtain ⟨B,rfl⟩:=X_dvd_iff.mpr h0
  have he : X*(X*B^2*(1-3*X))=X*(1:Series) := by linear_combination h
  have he':=mul_left_cancel₀ X_ne_zero he
  have :=congrArg constantCoeff he'
  simp at this

private theorem regular_unique {u l:Series} (hu:constantCoeff u=0) (hl:constantCoeff l=0)
    (eq:u*(1-3*u)=l*(1-3*l)) : u=l := by
  have pair:(u-l)*(1-3*(u+l))=0:=by linear_combination eq
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp pair).resolve_right
  intro h;have e:=congrArg constantCoeff h;simp [hu,hl] at e

theorem result : type_of% @main := by
  let B:=two T
  let L:Series:=X^2*B
  let M:=two Q
  let l:=T-1
  let m:=Q-1
  have g : B^2*(3*X^2)+1=B := by
    have base:=congrArg (fun f:Series=>two f) core
    simpa [B,map_ofNat] using base
  have l0:constantCoeff L=0:=by simp [L]
  have K : B*(1-3*L)=1:=by dsimp only [L];linear_combination -g
  have first:L*(1-3*L)=X^2:=by dsimp only [L];linear_combination X^2*K
  have Mform:M=(1-4*L)*B^2:=by simp only [M,Q,B,L,map_mul,map_pow,map_sub,map_one,expand_X,map_ofNat];ring
  have second:M*(1-3*L)^2=1-4*L:=by
    rw [Mform,show (1-4*L)*B^2*(1-3*L)^2=(1-4*L)*(B*(1-3*L))^2 by ring,K];ring
  have nz:L≠0:=by intro h;rw [h,zero_mul] at first;exact (pow_ne_zero 2 X_ne_zero) first.symm
  refine ⟨no_radical,L,M,l,m,⟨l0,first,second⟩,?_,nz,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro U V ⟨u0,u1,u2⟩
    obtain rfl:=regular_unique u0 l0 (u1.trans first.symm)
    refine ⟨rfl,mul_right_cancel₀ ?_ (u2.trans second.symm)⟩
    apply pow_ne_zero;intro h;have eq:=congrArg constantCoeff h;simp [u0] at eq
  · intro U;constructor
    · rintro ⟨S,hu,hs⟩
      have h0:constantCoeff U=0:=by simp [hu]
      have f:U*(U*(1-3*U)-X^2)=0:=by rw [hu] at hs ⊢;linear_combination X^2*hs
      rcases mul_eq_zero.mp f with h|h
      · exact Or.inl h
      · exact Or.inr (regular_unique h0 l0 ((sub_eq_zero.mp h).trans first.symm))
    · rintro (rfl|rfl)
      · exact ⟨0,by simp,by simp⟩
      · refine ⟨X*B,by dsimp [L];ring,?_⟩
        calc (X*B)^2*(1-3*L)=L*(B*(1-3*L)) := by dsimp only [L];ring
             _=L:=by rw [K,mul_one]
  · simp [M,q0]
  · simp [l,t0]
  · simp [m,q0]
  · dsimp [l];linear_combination -core
  · dsimp [l,m];linear_combination q_alg
  · simp [M,m]
  · intro n;constructor
    · simpa [M] using qcoeff n
    · exact coeff_expand_of_not_dvd 2 (by decide) Q (by omega)

end
end OMA.S_mo_156425



theorem OMA.solution : type_of% @OMA.S_mo_156425.main :=
  OMA.S_mo_156425.result
