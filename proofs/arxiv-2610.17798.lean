import OMAStatements.S_arxiv_2610_17798
noncomputable section
namespace OMA.P_arxiv_2610_17798
open OMA.S_arxiv_2610_17798
section TitsRep
variable {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
def px (M : CoxeterMatrix I) (i j : I) : ℝ :=
  if M i j=0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))
lemma qb (M : CoxeterMatrix I) (i : I) : px M i i=1:=by
  simp [px]
lemma z5 (M : CoxeterMatrix I) (i j : I) :
    px M i j=px M j i:=by
  simp [px,M.symmetric i j]
lemma j1 (M : CoxeterMatrix I) {i j : I} (h : i≠j) :
    px M i j ≤ 0:=by
  unfold px
  split_ifs with h0
  · norm_num
  · have hm : 2 ≤ M i j:=by
      have hne1 : M i j≠1:=M.off_diagonal i j h;omega
    have h1 : (2 : ℝ) ≤ (M i j : ℝ):=by exact_mod_cast hm
    have hpos : (0 : ℝ) < (M i j : ℝ):=by linarith
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 2:=by
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h1
    have hnn : 0 ≤ Real.pi / (M i j : ℝ):=div_nonneg Real.pi_pos.le hpos.le;have hcos : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith,hle⟩
    linarith
def p4 (M : CoxeterMatrix I) (u v : I →₀ ℝ) : ℝ :=
  u.sum fun i a=>v.sum fun j b=>a*b*px M i j
lemma pp (M : CoxeterMatrix I) (i j : I) (a b : ℝ) :
    p4 M (Finsupp.single i a) (Finsupp.single j b)=a*b*px M i j:=by
  simp [p4]
lemma j2 (M : CoxeterMatrix I) (u : I →₀ ℝ) (j : I) :
    p4 M u (Finsupp.single j 1)=u.sum fun i a=>a*px M i j:=by
  simp [p4]
lemma qd (M : CoxeterMatrix I) (u v : I →₀ ℝ) :
    p4 M u v=p4 M v u:=by
  unfold p4;rw [Finsupp.sum_comm];refine Finsupp.sum_congr fun j _=>Finsupp.sum_congr fun i _=>?_;rw [z5];ring
lemma pt (M : CoxeterMatrix I) (u₁ u₂ v : I →₀ ℝ) :
    p4 M (u₁+u₂) v=p4 M u₁ v+p4 M u₂ v:=by
  unfold p4;rw [Finsupp.sum_add_index']
  · intro i;simp
  · intro i a b
    rw [← Finsupp.sum_add];refine Finsupp.sum_congr fun j _=>?_;ring
lemma ph (M : CoxeterMatrix I) (c : ℝ) (u v : I →₀ ℝ) :
    p4 M (c • u) v=c*p4 M u v:=by
  unfold p4;rw [Finsupp.sum_smul_index' (by intro i;simp)]
  rw [Finsupp.mul_sum];refine Finsupp.sum_congr fun i _=>?_;rw [Finsupp.mul_sum];refine Finsupp.sum_congr fun j _=>?_;ring
lemma ro (M : CoxeterMatrix I) (u v₁ v₂ : I →₀ ℝ) :
    p4 M u (v₁+v₂)=p4 M u v₁+p4 M u v₂:=by
  rw [qd,pt,qd,qd M v₂ u]
lemma po (M : CoxeterMatrix I) (c : ℝ) (u v : I →₀ ℝ) :
    p4 M u (c • v)=c*p4 M u v:=by
  rw [qd,ph,qd]
def za (M : CoxeterMatrix I) (i : I) : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ) where
  toFun v:=v - (2*p4 M v (Finsupp.single i 1)) • Finsupp.single i 1
  map_add' u v:=by
    rw [pt,mul_add,add_smul];abel
  map_smul' c v:=by
    rw [ph];simp only [RingHom.id_apply,smul_sub,smul_smul];congr 2;ring
lemma wl (M : CoxeterMatrix I) (i : I) (v : I →₀ ℝ) :
    za M i v=v - (2*p4 M v (Finsupp.single i 1)) • Finsupp.single i 1 :=
  rfl
lemma zd (M : CoxeterMatrix I) (i : I) (v : I →₀ ℝ) :
    za M i (za M i v)=v:=by
  simp only [wl,sub_eq_add_neg,← neg_smul]
  rw [pt,ph,pp,
    qb]
  simp only [mul_one];rw [add_assoc,← add_smul];have h0 : -(2*p4 M v (Finsupp.single i 1)) +
      -(2*(p4 M v (Finsupp.single i 1) +
        -(2*p4 M v (Finsupp.single i 1))))=0:=by ring
  rw [h0,zero_smul,add_zero]
def pj (M : CoxeterMatrix I) (i : I) : (I →₀ ℝ) ≃ₗ[ℝ] (I →₀ ℝ) :=
  LinearEquiv.ofLinearMap (za M i) (za M i)
    (LinearMap.ext (zd M i))
    (LinearMap.ext (zd M i))
lemma pw (M : CoxeterMatrix I) (i : I) (v : I →₀ ℝ) :
    pj M i v=v - (2*p4 M v (Finsupp.single i 1)) • Finsupp.single i 1 :=
  rfl
lemma zp (M : CoxeterMatrix I) (i : I) (u v : I →₀ ℝ) :
    p4 M (pj M i u) (pj M i v)=p4 M u v:=by
  simp only [pw,sub_eq_add_neg,← neg_smul]
  rw [pt,ro,ro,
    ph,po,ph,
    po,pp,qb,
    qd M (Finsupp.single i 1) v]
  ring
lemma ry (M : CoxeterMatrix I) (i j : I) (hm : M i j≠0) :
    (pj M i*pj M j) ^ M i j=1:=by
  by_cases hij : i=j
  · subst hij
    rw [M.diagonal i,pow_one];apply LinearEquiv.ext;intro v;exact zd M i v
  · set m:=M i j with hm_def
    have hm2 : 2 ≤ m:=by
      have hne1 : m≠1:=M.off_diagonal i j hij;omega
    set θ : ℝ:=Real.pi / (m : ℝ);have hθ_pos : 0 < θ:=div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < m))
    have hθ_lt : θ < Real.pi:=by
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < m))]
      have : (1 : ℝ) < (m : ℝ):=by exact_mod_cast (by omega : 1 < m)
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt;have hB_ij : px M i j=-Real.cos θ:=by
      unfold px;rw [if_neg hm]
    have hB_ji : px M j i=-Real.cos θ:=by rw [z5,hB_ij]
    have h_ei_ej : ∀ k : ℕ,
        ((pj M i*pj M j) ^ k) (Finsupp.single i 1) =
          (Real.sin ((2*k+1 : ℝ)*θ) / Real.sin θ) • Finsupp.single i 1 +
          (Real.sin ((2*k : ℝ)*θ) / Real.sin θ) • Finsupp.single j 1 ∧
        ((pj M i*pj M j) ^ k) (Finsupp.single j 1) =
          (-(Real.sin ((2*k : ℝ)*θ) / Real.sin θ)) • Finsupp.single i 1 +
          (-(Real.sin ((2*k - 1 : ℝ)*θ) / Real.sin θ)) • Finsupp.single j 1:=by
      intro k
      induction k with
      | zero =>
        constructor
        · simp [div_self hsin_pos.ne']
        · simp only [Nat.cast_zero,mul_zero,zero_mul,Real.sin_zero,zero_div,neg_zero,
            zero_smul,zero_add,zero_sub,neg_one_mul,Real.sin_neg,neg_div,neg_neg,
            div_self hsin_pos.ne',one_smul]
          rfl
      | succ k ih =>
        have hstep_i : (pj M i*pj M j) (Finsupp.single i 1) =
            (4*Real.cos θ ^ 2 - 1) • Finsupp.single i 1 +
            (2*Real.cos θ) • Finsupp.single j 1:=by
          simp only [LinearEquiv.mul_apply,pw,pp,
            hB_ij,one_mul,mul_one,sub_eq_add_neg,← neg_smul]
          rw [pt,ph,pp,
            pp,qb,hB_ji]
          simp only [one_mul,mul_one];rw [add_assoc,add_comm ((-(2*-Real.cos θ)) • Finsupp.single j 1),← add_assoc];congr 1
          · nth_rw 1 [← one_smul ℝ (Finsupp.single i 1)]
            rw [← add_smul];congr 1;ring
          · congr 1;ring
        have hstep_j : (pj M i*pj M j) (Finsupp.single j 1) =
            (-(2*Real.cos θ)) • Finsupp.single i 1+(-1 : ℝ) • Finsupp.single j 1:=by
          simp only [LinearEquiv.mul_apply,pw,pp,
            qb,mul_one,sub_eq_add_neg,← neg_smul]
          rw [pt,ph,pp,
            hB_ji]
          simp only [one_mul,mul_one];have h1 : Finsupp.single j (1 : ℝ)+(-(2 : ℝ)) • Finsupp.single j 1 =
              (-1 : ℝ) • Finsupp.single j 1:=by
            nth_rw 1 [← one_smul ℝ (Finsupp.single j 1)]
            rw [← add_smul];congr 1;norm_num
          rw [h1,add_comm];congr 1;congr 1;ring
        constructor
        · rw [pow_succ',LinearEquiv.mul_apply,ih.1,map_add,map_smul,map_smul,hstep_i,hstep_j]
          simp only [smul_add,smul_smul];rw [add_add_add_comm,← add_smul,← add_smul];have hA : Real.sin ((2*(k : ℝ)+1)*θ) / Real.sin θ*(4*Real.cos θ ^ 2 - 1) +
              Real.sin (2*(k : ℝ)*θ) / Real.sin θ*-(2*Real.cos θ) =
              Real.sin ((2*((k+1 : ℕ) : ℝ)+1)*θ) / Real.sin θ:=by
            field_simp [hsin_pos.ne']
            push_cast
            have h1 : θ*(2*((k : ℝ)+1)+1)=(2*(k : ℝ)+1)*θ+2*θ:=by ring
            have h2 : (2*(k : ℝ)+1)*θ=2*(k : ℝ)*θ+θ:=by ring
            rw [h1,Real.sin_add,Real.sin_two_mul,Real.cos_two_mul,h2,
              Real.sin_add,Real.cos_add]
            have hsc:=Real.sin_sq_add_cos_sq θ
            linear_combination
              (2*Real.sin (2*(k : ℝ)*θ)*Real.cos θ)*hsc
          have hB : Real.sin ((2*(k : ℝ)+1)*θ) / Real.sin θ*(2*Real.cos θ) +
              Real.sin (2*(k : ℝ)*θ) / Real.sin θ*-1 =
              Real.sin (2*((k+1 : ℕ) : ℝ)*θ) / Real.sin θ:=by
            field_simp [hsin_pos.ne']
            push_cast
            have h1 : 2*θ*((k : ℝ)+1)=(2*(k : ℝ)+1)*θ+θ:=by ring
            have h2 : 2*(k : ℝ)*θ=(2*(k : ℝ)+1)*θ - θ:=by ring
            rw [h1,h2,Real.sin_add,Real.sin_sub];ring
          rw [hA,hB]
        · rw [pow_succ',LinearEquiv.mul_apply,ih.2,map_add,map_smul,map_smul,hstep_i,hstep_j]
          simp only [smul_add,smul_smul];rw [add_add_add_comm,← add_smul,← add_smul];have hA : -(Real.sin (2*(k : ℝ)*θ) / Real.sin θ)*(4*Real.cos θ ^ 2 - 1) +
              -(Real.sin ((2*(k : ℝ) - 1)*θ) / Real.sin θ)*-(2*Real.cos θ) =
              -(Real.sin (2*((k+1 : ℕ) : ℝ)*θ) / Real.sin θ):=by
            field_simp [hsin_pos.ne']
            push_cast
            have h1 : 2*θ*((k : ℝ)+1)=2*(k : ℝ)*θ+2*θ:=by ring
            have h2 : θ*(2*(k : ℝ) - 1)=2*(k : ℝ)*θ - θ:=by ring
            rw [h1,h2,Real.sin_add,Real.sin_sub,Real.sin_two_mul,Real.cos_two_mul];ring
          have hB : -(Real.sin (2*(k : ℝ)*θ) / Real.sin θ)*(2*Real.cos θ) +
              -(Real.sin ((2*(k : ℝ) - 1)*θ) / Real.sin θ)*-1 =
              -(Real.sin ((2*((k+1 : ℕ) : ℝ) - 1)*θ) / Real.sin θ):=by
            field_simp [hsin_pos.ne']
            push_cast
            have h1 : θ*(2*((k : ℝ)+1) - 1)=2*(k : ℝ)*θ+θ:=by ring
            have h2 : θ*(2*(k : ℝ) - 1)=2*(k : ℝ)*θ - θ:=by ring
            rw [h1,h2,Real.sin_add,Real.sin_sub];ring
          rw [hA,hB]
    have h_on_i : ((pj M i*pj M j) ^ m) (Finsupp.single i 1) =
        Finsupp.single i 1:=by
      have h:=(h_ei_ej m).1;have h2m : (2*(m : ℝ))*θ=2*Real.pi:=by
        dsimp [θ];field_simp [show (m : ℝ)≠0 by exact_mod_cast hm]
      have h2m1 : (2*(m : ℝ)+1)*θ=2*Real.pi+θ:=by
        dsimp [θ];field_simp [show (m : ℝ)≠0 by exact_mod_cast hm]
      rw [h2m,h2m1,Real.sin_two_pi,zero_div,zero_smul,add_zero,
        add_comm (2*Real.pi),Real.sin_add_two_pi,div_self hsin_pos.ne',one_smul] at h
      exact h
    have h_on_j : ((pj M i*pj M j) ^ m) (Finsupp.single j 1) =
        Finsupp.single j 1:=by
      have h:=(h_ei_ej m).2;have h2m : (2*(m : ℝ))*θ=2*Real.pi:=by
        dsimp [θ];field_simp [show (m : ℝ)≠0 by exact_mod_cast hm]
      have h2m1 : (2*(m : ℝ) - 1)*θ=2*Real.pi - θ:=by
        dsimp [θ];field_simp [show (m : ℝ)≠0 by exact_mod_cast hm]
      rw [h2m,h2m1,Real.sin_two_pi,zero_div,neg_zero,zero_smul,zero_add,
        Real.sin_two_pi_sub,neg_div,neg_neg,div_self hsin_pos.ne',one_smul] at h
      exact h
    apply LinearEquiv.ext;intro v;change ((pj M i*pj M j) ^ m) v=v;set bi:=p4 M v (Finsupp.single i 1);set bj:=p4 M v (Finsupp.single j 1);set det : ℝ:=Real.sin θ ^ 2;have hdet : det≠0:=pow_ne_zero 2 hsin_pos.ne';set a : ℝ:=(bi+Real.cos θ*bj) / det;set b : ℝ:=(Real.cos θ*bi+bj) / det;set w : I →₀ ℝ:=v - a • Finsupp.single i 1 - b • Finsupp.single j 1;have hwi : p4 M w (Finsupp.single i 1)=0:=by
      simp only [w,sub_eq_add_neg,← neg_smul]
      rw [pt,pt,ph,
        ph,pp,pp,
        qb,hB_ji]
      dsimp [a,b,bi,bj,det];have hsc:=Real.sin_sq_add_cos_sq θ
      field_simp [hsin_pos.ne']
      linear_combination (p4 M v (Finsupp.single i 1))*hsc
    have hwj : p4 M w (Finsupp.single j 1)=0:=by
      simp only [w,sub_eq_add_neg,← neg_smul]
      rw [pt,pt,ph,
        ph,pp,pp,
        qb,hB_ij]
      dsimp [a,b,bi,bj,det];have hsc:=Real.sin_sq_add_cos_sq θ
      field_simp [hsin_pos.ne']
      linear_combination (p4 M v (Finsupp.single j 1))*hsc
    have hfix_w : (pj M i*pj M j) w=w:=by
      simp only [LinearEquiv.mul_apply,pw,hwj,mul_zero,zero_smul,sub_zero,hwi]
    have hfix_wm : ((pj M i*pj M j) ^ m) w=w:=by
      clear h_on_i h_on_j h_ei_ej
      induction m with
      | zero=>simp
      | succ k ihk=>rw [pow_succ',LinearEquiv.mul_apply,ihk,hfix_w]
    have hv : v=w+a • Finsupp.single i 1+b • Finsupp.single j 1:=by
      dsimp [w];abel
    conv_lhs=>rw [hv]
    rw [map_add,map_add,map_smul,map_smul,hfix_wm,h_on_i,h_on_j,← hv]
def p1 : W →* ((I →₀ ℝ) ≃ₗ[ℝ] (I →₀ ℝ)) :=
  cs.lift ⟨pj M,fun i j=>by
    by_cases h0 : M i j=0
    · simp [h0]
    · exact ry M i j h0⟩
lemma qr (i : I) : p1 cs (cs.simple i)=pj M i :=
  cs.lift_apply_simple _ i
lemma pn (w : W) (u v : I →₀ ℝ) :
    p4 M (p1 cs w u) (p1 cs w v)=p4 M u v:=by
  induction w using cs.simple_induction_left with
  | one=>simp
  | mul_simple_left i w ih =>
    rw [map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,qr,
      zp,ih]
def IsPosVec (v : I →₀ ℝ) : Prop :=
  v≠0∧∀ i : I,0 ≤ v i
lemma zx (i : I) : IsPosVec (Finsupp.single i (1 : ℝ)):=by
  refine ⟨Finsupp.single_ne_zero.mpr one_ne_zero,fun j=>?_⟩
  classical
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num
lemma wr {u v : I →₀ ℝ} {a b : ℝ}
    (hu : IsPosVec u) (hv : IsPosVec v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a∨0 < b) :
    IsPosVec (a • u+b • v):=by
  have hnn : ∀ i,0 ≤ (a • u+b • v) i:=fun i=>by
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul];exact add_nonneg (mul_nonneg ha (hu.2 i)) (mul_nonneg hb (hv.2 i))
  refine ⟨fun h0=>?_,hnn⟩;rcases hab with ha' | hb'
  · apply hu.1
    ext i;have hi : a*u i+b*v i=0:=by
      have:=congr_arg (fun f : I →₀ ℝ=>f i) h0;simpa [Finsupp.add_apply,Finsupp.smul_apply] using this
    have h1 : 0 ≤ a*u i:=mul_nonneg ha (hu.2 i);have h2 : 0 ≤ b*v i:=mul_nonneg hb (hv.2 i);have h3 : a*u i=0:=by linarith
    exact (mul_eq_zero.mp h3).resolve_left ha'.ne'
  · apply hv.1
    ext i;have hi : a*u i+b*v i=0:=by
      have:=congr_arg (fun f : I →₀ ℝ=>f i) h0;simpa [Finsupp.add_apply,Finsupp.smul_apply] using this
    have h1 : 0 ≤ a*u i:=mul_nonneg ha (hu.2 i);have h2 : 0 ≤ b*v i:=mul_nonneg hb (hv.2 i);have h3 : b*v i=0:=by linarith
    exact (mul_eq_zero.mp h3).resolve_left hb'.ne'
lemma IsPosVec.not_neg {v : I →₀ ℝ} (h : IsPosVec v) : ¬ IsPosVec (-v):=by
  intro hneg;apply h.1;ext i;have h1:=h.2 i;have h2:=hneg.2 i;simp only [Finsupp.neg_apply,Left.nonneg_neg_iff] at h2;exact le_antisymm h2 h1
def q3 (i j : I) : ℕ → W
  | 0=>1
  | k+1=>q3 j i k*cs.simple j
lemma wq (i j : I) (k : ℕ) : cs.length (q3 cs i j k) ≤ k:=by
  induction k generalizing i j with
  | zero=>simp [q3]
  | succ k ih =>
    calc cs.length (q3 cs j i k*cs.simple j)
      _ ≤ cs.length (q3 cs j i k)+cs.length (cs.simple j):=cs.length_mul_le _ _
      _ ≤ k+1:=by rw [cs.length_simple];exact Nat.add_le_add_right (ih j i) 1
lemma w8 (i j : I) (k : ℕ) :
    q3 cs i j (k+1)*cs.simple j=q3 cs j i k:=by
  simp [q3,mul_assoc,cs.simple_mul_simple_self]
lemma wy (i j : I) :
    q3 cs i j (M i j)=q3 cs j i (M i j):=by
  have h_eq : ∀ (a b : I) (k : ℕ),
      q3 cs a b k=cs.wordProd (CoxeterSystem.alternatingWord a b k):=by
    intro a b k
    induction k generalizing a b with
    | zero=>simp [q3,CoxeterSystem.alternatingWord]
    | succ k ih =>
      rw [q3,ih b a,CoxeterSystem.alternatingWord_succ,cs.wordProd_concat]
  rw [h_eq,h_eq];have h1 : CoxeterSystem.alternatingWord i j (M i j)=CoxeterSystem.braidWord M i j:=rfl;have h2 : CoxeterSystem.alternatingWord j i (M i j)=CoxeterSystem.braidWord M j i:=by
    rw [M.symmetric i j]
  rw [h1,h2];exact cs.wordProd_braidWord_eq i j
def r1 (c : ℝ) : ℕ → ℝ
  | 0=>0
  | 1=>1
  | k+2=>2*c*r1 c (k+1) - r1 c k
lemma wz (k : ℕ) : r1 1 k=(k : ℝ):=by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0=>simp [r1]
    | 1=>simp [r1]
    | k+2 =>
      rw [r1,ih (k+1) (by omega),ih k (by omega)]
      push_cast;ring
lemma j0 {θ : ℝ} (hsin : Real.sin θ≠0) (k : ℕ) :
    r1 (Real.cos θ) k=Real.sin ((k : ℝ)*θ) / Real.sin θ:=by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0=>simp [r1]
    | 1=>simp [r1,div_self hsin]
    | k+2 =>
      rw [r1,ih (k+1) (by omega),ih k (by omega)]
      field_simp [hsin]
      push_cast
      have h1 : θ*((k : ℝ)+2)=((k : ℝ)+1)*θ+θ:=by ring
      have h2 : θ*(k : ℝ)=((k : ℝ)+1)*θ - θ:=by ring
      rw [h1,h2,Real.sin_add,Real.sin_sub];ring
def qw (i j : I) : ℕ → W
  | 0=>1
  | k+1=>cs.simple i*qw j i k
lemma wm (i j : I) (k : ℕ) :
    q3 cs i j k=if Even k then qw cs i j k else qw cs j i k:=by
  induction k generalizing i j with
  | zero=>simp [q3,qw]
  | succ k ih =>
    rw [q3,ih j i];by_cases hk : Even k
    · have hodd : ¬ Even (k+1):=by simpa [Nat.even_add_one] using hk
      rw [if_pos hk,if_neg hodd];clear ih hodd;rcases hk with ⟨r,hr⟩;subst hr
      induction r generalizing i j with
      | zero=>simp [qw]
      | succ r ihr =>
        have h2 : (r+1)+(r+1)=r+r+2:=by omega
        rw [h2,qw,qw,qw,qw,mul_assoc,mul_assoc,ihr i j]
    · have hev : Even (k+1):=by simpa [Nat.even_add_one] using hk
      rw [if_neg hk,if_pos hev];clear ih hev;obtain ⟨r,hr⟩ : ∃ r,k=r+r+1:=by
        obtain ⟨r,hr⟩:=Nat.not_even_iff_odd.mp hk;exact ⟨r,by omega⟩
      subst hr
      induction r generalizing i j with
      | zero=>simp [qw]
      | succ r ihr =>
        have h2 : (r+1)+(r+1)+1=(r+r+1)+2:=by omega
        rw [h2,qw,qw,qw,qw,mul_assoc,mul_assoc];congr 2;exact ihr i j (by simp [Nat.even_add_one])
lemma zt (i j : I) (k : ℕ) :
    let c:=-px M i j
    p1 cs (qw cs i j k) (Finsupp.single (if Even k then i else j) 1) =
      r1 c (k+1) • Finsupp.single i 1+r1 c k • Finsupp.single j 1:=by
  intro c;have hL : ∀ (n : ℕ) (a b : I),-px M a b=c →
      p1 cs (qw cs a b n) (Finsupp.single (if Even n then a else b) 1) =
        r1 c (n+1) • Finsupp.single a 1+r1 c n • Finsupp.single b 1:=by
    intro n
    induction n with
    | zero =>
      intro a b _;simp [qw,r1]
    | succ n ih =>
      intro a b hcab;have hba : -px M b a=c:=by rw [z5,hcab]
      have hif : (if Even (n+1) then a else b)=(if Even n then b else a):=by
        by_cases hn : Even n <;> simp [Nat.even_add_one,hn]
      rw [hif,qw,map_mul,LinearEquiv.mul_apply,qr,ih b a hba]
      rw [map_add,map_smul,map_smul,pw,pw,
        pp,pp,qb]
      have hBa : px M b a=-c:=by linarith
      rw [hBa];simp only [one_mul,mul_one,sub_eq_add_neg,← neg_smul,smul_add,smul_smul]
      rw [add_assoc,add_comm (r1 c n • Finsupp.single a 1),← add_assoc,← add_smul,
        add_assoc,← add_smul,add_comm]
      congr 1;congr 1;rw [r1];ring
  exact hL k i j rfl
lemma wj (i j : I) (hij : i≠j) (k : ℕ)
    (hk : M i j=0∨k < M i j) :
    ∃ a b : ℝ,0 ≤ a∧0 ≤ b∧(0 < a∨0 < b) ∧
      p1 cs (q3 cs i j k) (Finsupp.single i 1) =
        a • Finsupp.single i 1+b • Finsupp.single j 1:=by
  set c:=-px M i j;have hc_pos : 0 ≤ r1 c k∧0 ≤ r1 c (k+1) ∧
      (0 < r1 c k∨0 < r1 c (k+1)):=by
    by_cases h0 : M i j=0
    · have hc1 : c=1:=by simp [c,px,h0]
      rw [hc1,wz,wz];exact ⟨Nat.cast_nonneg k,by positivity,Or.inr (by positivity)⟩
    · have hkm : k < M i j:=hk.resolve_left h0
      have hm2 : 2 ≤ M i j:=by
        have hne1 : M i j≠1:=M.off_diagonal i j hij;omega
      set θ : ℝ:=Real.pi / (M i j : ℝ);have hθ_pos : 0 < θ:=div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < M i j))
      have hθ_lt : θ < Real.pi:=by
        rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < M i j))]
        have : (1 : ℝ) < (M i j : ℝ):=by exact_mod_cast (by omega : 1 < M i j)
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt;have hc_cos : c=Real.cos θ:=by
        dsimp [c,px,θ];rw [if_neg h0];ring
      rw [hc_cos,j0 hsin_pos.ne',j0 hsin_pos.ne'];have hnn : ∀ n : ℕ,n ≤ M i j → 0 ≤ Real.sin ((n : ℝ)*θ) / Real.sin θ:=fun n hn=>by
        apply div_nonneg _ hsin_pos.le;apply Real.sin_nonneg_of_mem_Icc;refine ⟨by positivity,?_⟩
        dsimp [θ];rw [mul_div_assoc',div_le_iff₀ (by exact_mod_cast (by omega : 0 < M i j))]
        have hle : (n : ℝ) ≤ (M i j : ℝ):=by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      have hpos : ∀ n : ℕ,0 < n → n < M i j → 0 < Real.sin ((n : ℝ)*θ) / Real.sin θ :=
        fun n hn0 hnm=>by
          apply div_pos _ hsin_pos;apply Real.sin_pos_of_pos_of_lt_pi
          · have : (0 : ℝ) < (n : ℝ):=by exact_mod_cast hn0
            exact mul_pos this hθ_pos
          · dsimp [θ]
            rw [mul_div_assoc',div_lt_iff₀ (by exact_mod_cast (by omega : 0 < M i j))]
            have hlt : (n : ℝ) < (M i j : ℝ):=by exact_mod_cast hnm
            nlinarith [Real.pi_pos]
      refine ⟨hnn k hkm.le,hnn (k+1) hkm,?_⟩;by_cases hk0 : k=0
      · subst hk0;right;exact hpos 1 (by omega) (by omega)
      · left;exact hpos k (by omega) hkm
  rw [wm];by_cases hev : Even k
  · rw [if_pos hev]
    have h:=zt cs i j k;rw [if_pos hev] at h;exact ⟨r1 c (k+1),r1 c k,hc_pos.2.1,hc_pos.1,hc_pos.2.2.symm,h⟩
  · rw [if_neg hev]
    have h:=zt cs j i k;rw [if_neg hev] at h;have hsym : -px M j i=c:=by simp [c,z5]
    dsimp only at h;rw [hsym,add_comm] at h;exact ⟨r1 c k,r1 c (k+1),hc_pos.1,hc_pos.2.1,hc_pos.2.2,h⟩
lemma w9 {w : W} {i j : I}
    (hi : cs.length w < cs.length (w*cs.simple i))
    (hj : cs.length (w*cs.simple j) < cs.length w) :
    ∃ (u : W) (k : ℕ),0 < k∧cs.length u+k=cs.length w ∧
      w=u*q3 cs i j k ∧
      cs.length u < cs.length (u*cs.simple i) ∧
      cs.length u < cs.length (u*cs.simple j) ∧
      (M i j=0∨k < M i j):=by
  have hij : i≠j:=by rintro rfl;omega
  suffices hmain : ∀ n : ℕ,∀ (w : W) (i j : I),cs.length w=n →
      cs.length w < cs.length (w*cs.simple i) →
      cs.length (w*cs.simple j) < cs.length w →
      ∃ (u : W) (k : ℕ),0 < k∧cs.length u+k=cs.length w ∧
        w=u*q3 cs i j k ∧
        cs.length u < cs.length (u*cs.simple i) ∧
        cs.length u < cs.length (u*cs.simple j) by
    obtain ⟨u,k,hk0,hlen,hwu,hui,huj⟩:=hmain (cs.length w) w i j rfl hi hj;refine ⟨u,k,hk0,hlen,hwu,hui,huj,?_⟩;by_cases h0 : M i j=0
    · exact Or.inl h0
    · right
      by_contra hge;push Not at hge;have hkm : M i j ≤ k:=hge;have hshort : cs.length (q3 cs i j k) < k:=by
        have h_eq : ∀ (a b : I) (r : ℕ),
            q3 cs a b r=cs.wordProd (CoxeterSystem.alternatingWord a b r):=by
          intro a b r
          induction r generalizing a b with
          | zero=>simp [q3,CoxeterSystem.alternatingWord]
          | succ r ih =>
            rw [q3,ih b a,CoxeterSystem.alternatingWord_succ,cs.wordProd_concat]
        have h_eq_k:=h_eq i j k;have hle:=cs.length_wordProd_le (CoxeterSystem.alternatingWord i j k);have hlen_w : (CoxeterSystem.alternatingWord i j k).length=k :=
          CoxeterSystem.length_alternatingWord i j k
        rw [hlen_w,← h_eq_k] at hle;by_cases hgt : M i j < k
        · have hnotred:=cs.not_isReduced_alternatingWord i j h0 hgt
          rw [CoxeterSystem.IsReduced,hlen_w,← h_eq_k] at hnotred;omega
        · exfalso
          have hkeq : k=M i j:=by omega
          subst hkeq;have hbraid : q3 cs i j (M i j)=q3 cs j i (M i j) :=
            wy cs i j
          have hm1 : M i j=(M i j - 1)+1:=by omega
          have hws : w*cs.simple i=u*q3 cs i j (M i j - 1):=by
            rw [hwu,hbraid,mul_assoc]
            conv_lhs=>rw [hm1]
            rw [w8]
          have hlen_ws : cs.length (w*cs.simple i) ≤ cs.length u+(M i j - 1):=by
            rw [hws]
            calc cs.length (u*q3 cs i j (M i j - 1))
              _ ≤ cs.length u+cs.length (q3 cs i j (M i j - 1)):=cs.length_mul_le _ _
              _ ≤ cs.length u+(M i j - 1):=Nat.add_le_add_left (wq cs _ _ _) _
          omega
      have hlen_w : cs.length w ≤ cs.length u+cs.length (q3 cs i j k):=by
        rw [hwu];exact cs.length_mul_le _ _
      omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w i j hwn hi hj;set w':=w*cs.simple j;have hw'_len : cs.length w'+1=cs.length w:=by
      have h1:=cs.length_mul_simple w j;have hj' : cs.length w' < cs.length w:=hj;rcases h1 with h1 | h1
      · change cs.length w'=cs.length w+1 at h1;omega
      · change cs.length w'+1=cs.length w at h1;exact h1
    have hw'j : cs.length w' < cs.length (w'*cs.simple j):=by
      have : w'*cs.simple j=w:=cs.simple_mul_simple_cancel_right j;rw [this];omega
    by_cases hw'i : cs.length w' < cs.length (w'*cs.simple i)
    · refine ⟨w',1,by omega,hw'_len,?_,hw'i,hw'j⟩
      simp [q3,w',cs.simple_mul_simple_cancel_right]
    · have hw'i_lt : cs.length (w'*cs.simple i) < cs.length w':=by
        rcases cs.length_mul_simple w' i with h1 | h1 <;> omega
      obtain ⟨u,k,hk0,hlen,hw'u,huj,hui⟩ :=
        ih (cs.length w') (by omega) w' j i rfl hw'j hw'i_lt
      refine ⟨u,k+1,by omega,by omega,?_,hui,huj⟩
      calc w=w'*cs.simple j:=(cs.simple_mul_simple_cancel_right j).symm
        _=(u*q3 cs j i k)*cs.simple j:=by rw [hw'u]
        _=u*(q3 cs j i k*cs.simple j):=mul_assoc _ _ _
        _=u*q3 cs i j (k+1):=rfl
theorem rp (w : W) (i : I)
    (h : cs.length w < cs.length (w*cs.simple i)) :
    IsPosVec (p1 cs w (Finsupp.single i 1)):=by
  suffices hmain : ∀ n : ℕ,∀ (w : W) (i : I),cs.length w=n →
      cs.length w < cs.length (w*cs.simple i) →
      IsPosVec (p1 cs w (Finsupp.single i 1)) from
    hmain (cs.length w) w i rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w i hwn hi;by_cases hw1 : w=1
    · subst hw1;simpa using zx i
    · obtain ⟨j,hj⟩:=cs.exists_rightDescent_of_ne_one hw1
      have hij : i≠j:=by rintro rfl;exact lt_asymm hi hj
      obtain ⟨u,k,hk0,hlen,hwu,hui,huj,hkm⟩ :=
        w9 cs hi hj
      have hu_i : IsPosVec (p1 cs u (Finsupp.single i 1)) :=
        ih (cs.length u) (by omega) u i rfl hui
      have hu_j : IsPosVec (p1 cs u (Finsupp.single j 1)) :=
        ih (cs.length u) (by omega) u j rfl huj
      obtain ⟨a,b,ha,hb,hab,hform⟩:=wj cs i j hij k hkm;rw [hwu,map_mul,LinearEquiv.mul_apply,hform,map_add,map_smul,map_smul];exact wr hu_i hu_j ha hb hab
theorem rq (w : W) (i : I)
    (h : cs.length (w*cs.simple i) < cs.length w) :
    IsPosVec (-p1 cs w (Finsupp.single i 1)):=by
  set w':=w*cs.simple i;have hlt : cs.length w' < cs.length (w'*cs.simple i):=by
    rw [show w'*cs.simple i=w from cs.simple_mul_simple_cancel_right i];exact h
  have hpos:=rp cs w' i hlt;have heq : -p1 cs w (Finsupp.single i 1)=p1 cs w' (Finsupp.single i 1):=by
    have hsi : pj M i (Finsupp.single i 1)=-Finsupp.single i 1:=by
      simp only [pw,pp,qb,mul_one];ext k;simp only [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.neg_apply,smul_eq_mul];ring
    dsimp [w'];rw [map_mul,LinearEquiv.mul_apply,qr,hsi,map_neg]
  rw [heq];exact hpos
theorem re : Function.Injective (p1 cs):=by
  intro w₁ w₂ h
  suffices h1 : ∀ w : W,p1 cs w=1 → w=1 by
    have : p1 cs (w₁⁻¹*w₂)=1:=by rw [map_mul,map_inv,h,inv_mul_cancel]
    have h2:=h1 (w₁⁻¹*w₂) this;exact (inv_mul_eq_one.mp h2)
  intro w hw;by_contra hne;obtain ⟨i,hi⟩:=cs.exists_rightDescent_of_ne_one hne;have hneg:=rq cs w i hi;rw [hw] at hneg;exact (zx i).not_neg hneg
lemma we {i : I} {v : I →₀ ℝ}
    (hv : IsPosVec v) (hneg : IsPosVec (-pj M i v)) :
    ∃ c : ℝ,0 < c∧v=c • Finsupp.single i 1:=by
  have hzero : ∀ j : I,j≠i → v j=0:=by
    intro j hji;have h1:=hv.2 j;have h2:=hneg.2 j
    simp only [pw,Finsupp.neg_apply,Finsupp.sub_apply,Finsupp.smul_apply,
      Left.nonneg_neg_iff] at h2
    rw [Finsupp.single_eq_of_ne hji,smul_zero,sub_zero] at h2;linarith
  have hveq : v=v i • Finsupp.single i 1:=by
    ext j;by_cases hji : j=i
    · subst hji;simp
    · simp only [hzero j hji,Finsupp.smul_apply,Finsupp.single_eq_of_ne hji,smul_zero]
  have hvi_pos : 0 < v i:=by
    have hnn:=hv.2 i;rcases eq_or_lt_of_le hnn with h0 | hlt
    · exfalso;apply hv.1;rw [hveq,← h0,zero_smul]
    · exact hlt
  exact ⟨v i,hvi_pos,hveq⟩
lemma rv (u : W) (i : I) (v : I →₀ ℝ) :
    p1 cs (u*cs.simple i*u⁻¹) v =
      v - (2*p4 M v (p1 cs u (Finsupp.single i 1))) •
        p1 cs u (Finsupp.single i 1):=by
  rw [map_mul,map_mul,map_inv,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
    qr,pw,map_sub,map_smul]
  have hinv : (p1 cs u) ((p1 cs u)⁻¹ v)=v:=by
    change (p1 cs u*(p1 cs u)⁻¹) v=v;rw [mul_inv_cancel];rfl
  have hform : p4 M ((p1 cs u)⁻¹ v) (Finsupp.single i 1) =
      p4 M v (p1 cs u (Finsupp.single i 1)):=by
    rw [← pn cs u ((p1 cs u)⁻¹ v) (Finsupp.single i 1),hinv]
  rw [hinv,hform]
lemma rz {t : W} (ht : cs.IsReflection t) :
    ∃! α : I →₀ ℝ,IsPosVec α∧p4 M α α=1 ∧
      ∀ v : I →₀ ℝ,p1 cs t v=v - (2*p4 M v α) • α:=by
  rcases ht with ⟨u,i,rfl⟩;set β:=p1 cs u (Finsupp.single i 1);have hBβ : p4 M β β=1:=by
    rw [pn,pp,qb];norm_num
  have hpos_or : IsPosVec β∨IsPosVec (-β):=by
    rcases cs.length_mul_simple u i with h1 | h1
    · left;exact rp cs u i (by omega)
    · right;exact rq cs u i (by omega)
  have hex : ∃ α : I →₀ ℝ,IsPosVec α∧p4 M α α=1 ∧
      ∀ v : I →₀ ℝ,p1 cs (u*cs.simple i*u⁻¹) v =
        v - (2*p4 M v α) • α:=by
    rcases hpos_or with hβ | hβ
    · exact ⟨β,hβ,hBβ,rv cs u i⟩
    · refine ⟨-β,hβ,?_,fun v=>?_⟩
      · rw [show -β=(-1 : ℝ) • β by simp,ph,po,hBβ]
        ring
      · rw [rv,show -β=(-1 : ℝ) • β by simp,po,smul_smul]
        congr 2;ring
  rcases hex with ⟨α,hα_pos,hα_norm,hα_act⟩;refine ⟨α,⟨hα_pos,hα_norm,hα_act⟩,fun α' ⟨hα'_pos,hα'_norm,hα'_act⟩=>?_⟩;have heq:=(hα_act α').symm.trans (hα'_act α');rw [hα'_norm] at heq;have hsub : (2*p4 M α' α) • α=(2 : ℝ) • α':=by
    have h1 : α' - (2*p4 M α' α) • α=α' - ((2 : ℝ)*1) • α':=heq;have h2 : (2*p4 M α' α) • α=((2 : ℝ)*1) • α':=sub_right_inj.mp h1;simpa only [mul_one] using h2
  have hα'_eq : α'=(p4 M α' α) • α:=by
    have : (2 : ℝ) • α'=(2 : ℝ) • (p4 M α' α • α):=by
      rw [smul_smul,← hsub]
    exact smul_right_injective (I →₀ ℝ) (by norm_num : (2 : ℝ)≠0) this
  have hsq : (p4 M α' α) ^ 2=1:=by
    have:=hα'_norm;rw [hα'_eq,ph,po,hα_norm] at this;nlinarith
  have hpm : p4 M α' α=1∨p4 M α' α=-1:=by
    rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> [exact Or.inl h1;exact Or.inr h1]
  rcases hpm with h1 | h1
  · rw [hα'_eq,h1,one_smul]
  · exfalso
    rw [hα'_eq,h1,neg_one_smul] at hα'_pos;exact hα_pos.not_neg hα'_pos
def p0 (t : W) : I →₀ ℝ :=
  open scoped Classical in
  if h : cs.IsReflection t then (rz cs h).choose else 0
lemma p6 {t : W} (ht : cs.IsReflection t) :
    IsPosVec (p0 cs t)∧p4 M (p0 cs t) (p0 cs t)=1 ∧
      ∀ v : I →₀ ℝ,p1 cs t v=v - (2*p4 M v (p0 cs t)) • p0 cs t:=by
  simp only [p0,dif_pos ht];exact (rz cs ht).choose_spec.1
lemma q8 {t : W} (ht : cs.IsReflection t) {α : I →₀ ℝ}
    (hpos : IsPosVec α) (hnorm : p4 M α α=1)
    (hact : ∀ v : I →₀ ℝ,p1 cs t v=v - (2*p4 M v α) • α) :
    α=p0 cs t:=by
  simp only [p0,dif_pos ht];exact (rz cs ht).choose_spec.2 α ⟨hpos,hnorm,hact⟩
lemma q6 (i : I) : p0 cs (cs.simple i)=Finsupp.single i 1:=by
  symm;apply q8 cs (cs.isReflection_simple i) (zx i)
  · rw [pp,qb];norm_num
  · intro v;rw [qr,pw]
lemma zq {t₁ t₂ : W} (h₁ : cs.IsReflection t₁) (h₂ : cs.IsReflection t₂)
    (heq : p0 cs t₁=p0 cs t₂) : t₁=t₂:=by
  apply re cs;apply LinearEquiv.ext;intro v;rw [(p6 cs h₁).2.2 v,(p6 cs h₂).2.2 v,heq]
lemma pg (w : W) {t : W} (ht : cs.IsReflection t) :
    IsPosVec (p1 cs w (p0 cs t))∨IsPosVec (-p1 cs w (p0 cs t)):=by
  have hconj : cs.IsReflection (w*t*w⁻¹):=ht.conj w;have hact : ∀ v : I →₀ ℝ,p1 cs (w*t*w⁻¹) v =
      v - (2*p4 M v (p1 cs w (p0 cs t))) •
        p1 cs w (p0 cs t):=by
    intro v
    rw [map_mul,map_mul,map_inv,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
      (p6 cs ht).2.2,map_sub,map_smul]
    have hinv : (p1 cs w) ((p1 cs w)⁻¹ v)=v:=by
      change (p1 cs w*(p1 cs w)⁻¹) v=v;rw [mul_inv_cancel];rfl
    have hform : p4 M ((p1 cs w)⁻¹ v) (p0 cs t) =
        p4 M v (p1 cs w (p0 cs t)):=by
      rw [← pn cs w ((p1 cs w)⁻¹ v) (p0 cs t),hinv]
    rw [hinv,hform]
  set α:=p0 cs (w*t*w⁻¹);set β:=p1 cs w (p0 cs t);have hα:=p6 cs hconj;have hBβ : p4 M β β=1:=by
    rw [pn,(p6 cs ht).2.1]
  have heq:=(hα.2.2 β).symm.trans (hact β);rw [hBβ] at heq;have hsub : (2*p4 M β α) • α=(2 : ℝ) • β:=by
    have:=sub_right_inj.mp heq;simpa using this
  have hβ_eq : β=(p4 M β α) • α:=by
    have : (2 : ℝ) • β=(2 : ℝ) • (p4 M β α • α):=by rw [smul_smul,← hsub]
    exact smul_right_injective (I →₀ ℝ) (by norm_num : (2 : ℝ)≠0) this
  have hsq : (p4 M β α) ^ 2=1:=by
    have:=hBβ;rw [hβ_eq,ph,po,hα.2.1] at this;nlinarith
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left;rw [hβ_eq,h1,one_smul];exact hα.1
  · right;rw [hβ_eq,h1,neg_one_smul,neg_neg];exact hα.1
theorem z0 (ω : List I) {t : W} (ht : cs.IsReflection t)
    (hneg : IsPosVec (-p1 cs (cs.wordProd ω) (p0 cs t))) :
    ∃ j < ω.length,cs.wordProd ω*t=cs.wordProd (ω.eraseIdx j):=by
  induction ω with
  | nil =>
    exfalso;simp only [cs.wordProd_nil,map_one,LinearEquiv.coe_one,id_eq] at hneg;exact (p6 cs ht).1.not_neg hneg
  | cons i ω' ih =>
    rw [cs.wordProd_cons,map_mul,LinearEquiv.mul_apply,qr] at hneg;rcases pg cs (cs.wordProd ω') ht with hpos' | hneg'
    · obtain ⟨c,hc,hveq⟩:=we hpos' hneg
      have hc1 : c=1:=by
        have h1 : p4 M (p1 cs (cs.wordProd ω') (p0 cs t))
            (p1 cs (cs.wordProd ω') (p0 cs t))=1:=by
          rw [pn,(p6 cs ht).2.1]
        rw [hveq,ph,po,pp,
          qb] at h1
        have hsq : c ^ 2=1:=by nlinarith
        rcases sq_eq_one_iff.mp hsq with h | h
        · exact h
        · linarith
      rw [hc1,one_smul] at hveq;have ht_eq : t=(cs.wordProd ω')⁻¹*cs.simple i*cs.wordProd ω':=by
        have hconj : cs.IsReflection ((cs.wordProd ω')⁻¹*cs.simple i*cs.wordProd ω'):=by
          simpa using (cs.isReflection_simple i).conj (cs.wordProd ω')⁻¹
        apply zq cs ht hconj;apply q8 cs hconj (p6 cs ht).1 (p6 cs ht).2.1;intro v;have h:=rv cs (cs.wordProd ω')⁻¹ i v;simp only [inv_inv] at h;have hroot : p1 cs (cs.wordProd ω')⁻¹ (Finsupp.single i 1)=p0 cs t:=by
          rw [← hveq,map_inv];change ((p1 cs (cs.wordProd ω'))⁻¹*p1 cs (cs.wordProd ω')) (p0 cs t)=_;rw [inv_mul_cancel];rfl
        rw [hroot] at h;exact h
      refine ⟨0,by simp,?_⟩
      simp only [List.eraseIdx_zero,List.tail_cons,cs.wordProd_cons,ht_eq]
      group
      rw [cs.simple_mul_simple_self,one_mul]
    · obtain ⟨j,hj,heq⟩:=ih hneg'
      refine ⟨j+1,by simp [hj],?_⟩
      simp only [List.eraseIdx_cons_succ,cs.wordProd_cons,mul_assoc,heq]
theorem q2 (w : W) {t : W} (ht : cs.IsReflection t) :
    cs.length (w*t) < cs.length w↔IsPosVec (-p1 cs w (p0 cs t)):=by
  constructor
  · intro hlt
    by_contra hnotneg;have hpos : IsPosVec (p1 cs w (p0 cs t)) :=
      (pg cs w ht).resolve_right hnotneg
    set w':=w*t;have hneg' : IsPosVec (-p1 cs w' (p0 cs t)):=by
      have ht_neg : p1 cs t (p0 cs t)=-p0 cs t:=by
        rw [(p6 cs ht).2.2,(p6 cs ht).2.1];ext k;simp [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.neg_apply];ring
      dsimp [w'];rw [map_mul,LinearEquiv.mul_apply,ht_neg,map_neg,neg_neg];exact hpos
    obtain ⟨ω',hred',hw'⟩:=cs.exists_isReduced w';rw [hw'] at hneg';obtain ⟨j,hj,heq⟩:=z0 cs ω' ht hneg';rw [← hw'] at heq;have hw_eq : w=cs.wordProd (ω'.eraseIdx j):=by
      have : w'*t=w:=by dsimp [w'];rw [mul_assoc,ht.mul_self,mul_one]
      rw [← this,heq]
    have hle : cs.length w ≤ (ω'.eraseIdx j).length:=by
      rw [hw_eq];exact cs.length_wordProd_le _
    have hlen_er : (ω'.eraseIdx j).length+1=ω'.length:=List.length_eraseIdx_add_one hj;have hred_eq : cs.length w'=ω'.length:=by rw [hw'];exact hred'
    omega
  · intro hneg
    obtain ⟨ω,hred,hw⟩:=cs.exists_isReduced w;rw [hw] at hneg;obtain ⟨j,hj,heq⟩:=z0 cs ω ht hneg;rw [← hw] at heq;rw [heq]
    calc cs.length (cs.wordProd (ω.eraseIdx j))
      _ ≤ (ω.eraseIdx j).length:=cs.length_wordProd_le _
      _ < ω.length:=by have:=List.length_eraseIdx_add_one hj;omega
      _=cs.length w:=by rw [hw];exact hred.symm
theorem zy (ω : List I) {t : W} (ht : cs.IsReflection t)
    (hlt : cs.length (cs.wordProd ω*t) < cs.length (cs.wordProd ω)) :
    ∃ j < ω.length,cs.wordProd ω*t=cs.wordProd (ω.eraseIdx j) :=
  z0 cs ω ht ((q2 cs (cs.wordProd ω) ht).mp hlt)
end TitsRep
section BruhatOrder
variable {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
lemma rt (ω : List I) :
    ∃ u : List I,cs.IsReduced u∧u.Sublist ω∧cs.wordProd u=cs.wordProd ω:=by
  induction hn : ω.length using Nat.strong_induction_on generalizing ω with
  | h n ih =>
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω,hred,List.Sublist.refl _,rfl⟩
    ·
      have hlt : cs.length (cs.wordProd ω) < ω.length :=
        lt_of_le_of_ne (cs.length_wordProd_le ω) hred
      have hex : ∃ k < ω.length,cs.length (cs.wordProd (ω.take (k+1))) < k+1:=by
        refine ⟨ω.length - 1,by omega,?_⟩
        have h1 : ω.length - 1+1=ω.length:=by omega
        rw [h1,List.take_length];exact hlt
      classical
      set k:=Nat.find hex;have hk_spec:=Nat.find_spec hex;have hk_lt : k < ω.length:=hk_spec.1;have hk_notred : cs.length (cs.wordProd (ω.take (k+1))) < k+1:=hk_spec.2;have hk_prev : cs.length (cs.wordProd (ω.take k))=k:=by
        cases hkeq : k with
        | zero=>simp
        | succ m =>
          have hm : ¬ cs.length (cs.wordProd (ω.take (m+1))) < m+1:=by
            intro hlt';have hmlt : m < Nat.find hex:=by omega
            exact Nat.find_min hex hmlt ⟨by omega,hlt'⟩
          have hle:=cs.length_wordProd_le (ω.take (m+1));rw [List.length_take_of_le (by omega)] at hle
          omega
      have htake_eq : ω.take (k+1)=(ω.take k).concat (ω[k]'hk_lt):=by
        rw [List.take_succ_eq_append_getElem hk_lt,List.concat_eq_append]
      have hdesc : cs.length (cs.wordProd (ω.take k)*cs.simple (ω[k]'hk_lt)) <
          cs.length (cs.wordProd (ω.take k)):=by
        rw [← cs.wordProd_concat,← htake_eq];have hpar:=cs.length_mul_simple (cs.wordProd (ω.take k)) (ω[k]'hk_lt);rw [← cs.wordProd_concat,← htake_eq,hk_prev] at hpar;rcases hpar with h1 | h1 <;> omega
      obtain ⟨j,hj,heq⟩:=zy cs (ω.take k) (cs.isReflection_simple (ω[k]'hk_lt)) hdesc;have hj_lt_k : j < k:=by
        rw [List.length_take_of_le hk_lt.le] at hj;exact hj
      set ω':=(ω.take k).eraseIdx j ++ ω.drop (k+1);have hsub : ω'.Sublist ω:=by
        have h1 : ω=ω.take k ++ [ω[k]'hk_lt] ++ ω.drop (k+1):=by
          rw [← List.take_succ_eq_append_getElem hk_lt,List.take_append_drop]
        rw [h1];have h2 : ((ω.take k).eraseIdx j).Sublist (ω.take k):=List.eraseIdx_sublist _ _;have h3 : (ω.take k).Sublist (ω.take k ++ [ω[k]'hk_lt]):=List.sublist_append_left _ _;exact (h2.trans h3).append (List.Sublist.refl _)
      have hprod : cs.wordProd ω'=cs.wordProd ω:=by
        have h1 : ω=ω.take (k+1) ++ ω.drop (k+1):=(List.take_append_drop (k+1) ω).symm
        conv_rhs=>rw [h1,cs.wordProd_append,htake_eq,cs.wordProd_concat]
        dsimp [ω'];rw [cs.wordProd_append,← heq]
      have hlen' : ω'.length < n:=by
        dsimp [ω']
        rw [List.length_append,List.length_eraseIdx_of_lt hj,List.length_take_of_le hk_lt.le,
          List.length_drop]
        omega
      obtain ⟨u,hured,husub,huprod⟩:=ih ω'.length hlen' ω' rfl;exact ⟨u,hured,husub.trans hsub,huprod.trans hprod⟩
def ql (u v : W) : Prop :=
  ∃ t : W,cs.IsReflection t∧v=u*t∧cs.length u < cs.length v
lemma j7 {ω : List I} (hred : cs.IsReduced ω) {j : ℕ} (hj : j < ω.length) :
    ql cs (cs.wordProd (ω.eraseIdx j)) (cs.wordProd ω):=by
  set t:=(cs.rightInvSeq ω).getD j 1;have ht_mem : t ∈ cs.rightInvSeq ω:=by
    have hlen : (cs.rightInvSeq ω).length=ω.length:=by simp
    dsimp [t];rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have ht : cs.IsReflection t:=cs.isReflection_of_mem_rightInvSeq ω ht_mem;have heq : cs.wordProd ω*t=cs.wordProd (ω.eraseIdx j) :=
    cs.wordProd_mul_getD_rightInvSeq ω j
  refine ⟨t,ht,?_,?_⟩
  · rw [← heq,mul_assoc,ht.mul_self,mul_one]
  · calc cs.length (cs.wordProd (ω.eraseIdx j))
      _ ≤ (ω.eraseIdx j).length:=cs.length_wordProd_le _
      _ < ω.length:=by have:=List.length_eraseIdx_add_one hj;omega
      _=cs.length (cs.wordProd ω):=hred.symm
lemma zr {a : I} {x y : W}
    (h : Relation.ReflTransGen (ql cs) x y)
    (hy : cs.length y < cs.length (cs.simple a*y)) :
    Relation.ReflTransGen (ql cs) (cs.simple a*x) (cs.simple a*y):=by
  have hstep_left : ∀ w : W,cs.length w < cs.length (cs.simple a*w) →
      ql cs w (cs.simple a*w):=fun w hw=>by
    set t:=w⁻¹*cs.simple a*w;have ht : cs.IsReflection t:=by
      simpa [t] using (cs.isReflection_simple a).conj w⁻¹
    refine ⟨t,ht,?_,hw⟩;simp [t,mul_assoc]
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl=>exact Relation.ReflTransGen.refl
  | @head u z hstep hzy ih =>
    have hy_step : ql cs y (cs.simple a*y):=hstep_left y hy;by_cases hz : cs.length z < cs.length (cs.simple a*z)
    · have hih:=ih
      rcases hstep with ⟨t,ht,rfl,huz⟩;have hlen_au : cs.length (cs.simple a*u) < cs.length (cs.simple a*(u*t)):=by
        rcases cs.length_simple_mul u a with h1 | h1 <;>
          rcases cs.length_simple_mul (u*t) a with h2 | h2 <;> omega
      have hstep' : ql cs (cs.simple a*u) (cs.simple a*(u*t)) :=
        ⟨t,ht,(mul_assoc _ _ _).symm,hlen_au⟩
      exact Relation.ReflTransGen.head hstep' hih
    ·
      have hz_lt : cs.length (cs.simple a*z) < cs.length z:=by
        rcases cs.length_simple_mul z a with h1 | h1 <;> omega
      have hzy_ay : Relation.ReflTransGen (ql cs) z (cs.simple a*y) :=
        hzy.tail hy_step
      have hsaz_ay : Relation.ReflTransGen (ql cs) (cs.simple a*z) (cs.simple a*y):=by
        have hstep_az : ql cs (cs.simple a*z) z:=by
          have:=hstep_left (cs.simple a*z) (by rw [cs.simple_mul_simple_cancel_left];exact hz_lt)
          rwa [cs.simple_mul_simple_cancel_left] at this
        exact Relation.ReflTransGen.head hstep_az hzy_ay
      rcases hstep with ⟨t,ht,rfl,huz⟩;by_cases hau : cs.length (cs.simple a*u) < cs.length u
      · have hstep_au : ql cs (cs.simple a*u) u:=by
          have:=hstep_left (cs.simple a*u) (by rw [cs.simple_mul_simple_cancel_left];exact hau)
          rwa [cs.simple_mul_simple_cancel_left] at this
        exact Relation.ReflTransGen.head hstep_au
          (Relation.ReflTransGen.head ⟨t,ht,rfl,huz⟩ hzy_ay)
      · have hau_gt : cs.length u < cs.length (cs.simple a*u):=by
          rcases cs.length_simple_mul u a with h1 | h1 <;> omega
        by_cases hcmp : cs.length (cs.simple a*u) < cs.length (cs.simple a*(u*t))
        · have hstep' : ql cs (cs.simple a*u) (cs.simple a*(u*t)) :=
            ⟨t,ht,(mul_assoc _ _ _).symm,hcmp⟩
          exact Relation.ReflTransGen.head hstep' hsaz_ay
        ·
          have hlt' : cs.length (cs.simple a*u*t) < cs.length (cs.simple a*u):=by
            have hne:=ht.length_mul_left_ne (cs.simple a*u);rw [mul_assoc];rw [mul_assoc] at hne;omega
          obtain ⟨ω,hred,hu_eq⟩:=cs.exists_isReduced u;have haw_prod : cs.wordProd (a :: ω)=cs.simple a*u:=by
            rw [cs.wordProd_cons,← hu_eq]
          rw [← haw_prod] at hlt';obtain ⟨j,hj,heq⟩:=zy cs (a :: ω) ht hlt';cases j with
          | zero =>
            simp only [List.eraseIdx_zero,List.tail_cons,haw_prod] at heq;have hsau_eq : cs.simple a*u=u*t:=by
              have h1 : cs.simple a*u*t=u:=by rw [heq,← hu_eq]
              calc cs.simple a*u=cs.simple a*u*t*t:=by
                    rw [mul_assoc,ht.mul_self,mul_one]
                _=u*t:=by rw [h1]
            rw [hsau_eq];exact hzy_ay
          | succ j' =>
            exfalso;simp only [List.eraseIdx_cons_succ,cs.wordProd_cons,mul_assoc] at heq;rw [← hu_eq] at heq;have hut : u*t=cs.wordProd (ω.eraseIdx j'):=mul_left_cancel heq;have hj' : j' < ω.length:=by simp at hj;omega
            have hlen_ut : cs.length (u*t) < cs.length u:=by
              rw [hut]
              calc cs.length (cs.wordProd (ω.eraseIdx j'))
                _ ≤ (ω.eraseIdx j').length:=cs.length_wordProd_le _
                _ < ω.length:=by have:=List.length_eraseIdx_add_one hj';omega
                _=cs.length u:=by rw [hu_eq];exact hred.symm
            omega
lemma zz {x y : W} (h : ql cs x y)
    {v : List I} (hv : cs.wordProd v=y) :
    ∃ j < v.length,cs.wordProd (v.eraseIdx j)=x:=by
  rcases h with ⟨t,ht,hy,hlt⟩;have hxt : y*t=x:=by rw [hy,mul_assoc,ht.mul_self,mul_one]
  have hlt' : cs.length (cs.wordProd v*t) < cs.length (cs.wordProd v):=by
    rw [hv,hxt];exact hlt
  obtain ⟨j,hj,heq⟩:=zy cs v ht hlt';exact ⟨j,hj,by rw [← heq,hv,hxt]⟩
lemma r9 {x y : W}
    (h : Relation.ReflTransGen (ql cs) x y) {v : List I} (hv : cs.wordProd v=y) :
    ∃ u : List I,u.Sublist v∧cs.wordProd u=x:=by
  induction h using Relation.ReflTransGen.head_induction_on generalizing v with
  | refl=>exact ⟨v,List.Sublist.refl _,hv⟩
  | @head a b hstep _ ih =>
    obtain ⟨u_b,hub_sub,hub_prod⟩:=ih hv;obtain ⟨j,hj,heq⟩:=zz cs hstep hub_prod;exact ⟨u_b.eraseIdx j,(List.eraseIdx_sublist _ _).trans hub_sub,heq⟩
lemma qy {u v : List I}
    (hv : cs.IsReduced v) (hsub : u.Sublist v) :
    Relation.ReflTransGen (ql cs) (cs.wordProd u) (cs.wordProd v):=by
  induction hsub with
  | slnil=>exact Relation.ReflTransGen.refl
  | @cons l₁ l₂ a h ih =>
    have hl₂ : cs.IsReduced l₂:=by
      have h1:=hv.drop 1;simpa using h1
    have hlt : cs.length (cs.wordProd l₂) < cs.length (cs.simple a*cs.wordProd l₂):=by
      rw [← cs.wordProd_cons,hv.eq,hl₂.eq];simp
    have hstep : ql cs (cs.wordProd l₂) (cs.simple a*cs.wordProd l₂):=by
      set t:=(cs.wordProd l₂)⁻¹*cs.simple a*cs.wordProd l₂;have ht : cs.IsReflection t:=by
        simpa [t] using (cs.isReflection_simple a).conj (cs.wordProd l₂)⁻¹
      exact ⟨t,ht,by simp [t,mul_assoc],hlt⟩
    rw [cs.wordProd_cons];exact (ih hl₂).tail hstep
  | @cons_cons l₁ l₂ a h ih =>
    have hl₂ : cs.IsReduced l₂:=by
      have h1:=hv.drop 1;simpa using h1
    have hlt : cs.length (cs.wordProd l₂) < cs.length (cs.simple a*cs.wordProd l₂):=by
      rw [← cs.wordProd_cons,hv.eq,hl₂.eq];simp
    rw [cs.wordProd_cons,cs.wordProd_cons];exact zr cs (ih hl₂) hlt
theorem pr (x y : W) :
    BruhatLE cs x y↔Relation.ReflTransGen (ql cs) x y:=by
  constructor
  · rintro ⟨u,v,_,hv,rfl,rfl,hsub⟩
    exact qy cs hv hsub
  · intro h
    obtain ⟨v,hv,hy⟩:=cs.exists_isReduced y;obtain ⟨u,husub,huprod⟩:=r9 cs h hy.symm;obtain ⟨u',hu'red,hu'sub,hu'prod⟩:=rt cs u;exact ⟨u',v,hu'red,hv,hu'prod.trans huprod,hy.symm,hu'sub.trans husub⟩
theorem q5 {x y : W} {v : List I}
    (hv : cs.IsReduced v) (hy : cs.wordProd v=y) :
    BruhatLE cs x y↔∃ u : List I,u.Sublist v∧cs.wordProd u=x:=by
  rw [pr];constructor
  · intro h;exact r9 cs h hy
  · rintro ⟨u,husub,rfl⟩
    rw [← hy];exact qy cs hv husub
lemma p7 (x : W) : BruhatLE cs x x:=by
  rw [pr]
lemma p2 {x y z : W} (hxy : BruhatLE cs x y) (hyz : BruhatLE cs y z) :
    BruhatLE cs x z:=by
  rw [pr] at hxy hyz ⊢;exact hxy.trans hyz
lemma pa {x y : W} (h : BruhatLE cs x y) : cs.length x ≤ cs.length y:=by
  rw [pr] at h
  induction h with
  | refl=>exact le_rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨_,_,_,hlt⟩;omega
lemma p9 {x y : W} (h : BruhatLE cs x y)
    (hlen : cs.length x=cs.length y) : x=y:=by
  rw [pr] at h
  induction h with
  | refl=>rfl
  | tail hab hbc _ =>
    rcases hbc with ⟨_,_,_,hlt⟩;have hle:=pa cs ((pr cs _ _).mpr hab);omega
lemma j8 {x y : W} (hxy : BruhatLE cs x y) (hyx : BruhatLE cs y x) : x=y :=
  p9 cs hxy
    (le_antisymm (pa cs hxy) (pa cs hyx))
lemma py {x y : W} (h : BruhatLE cs x y) (hne : x≠y) :
    cs.length x < cs.length y:=by
  have hle:=pa cs h;rcases eq_or_lt_of_le hle with heq | hlt
  · exact absurd (p9 cs h heq) hne
  · exact hlt
lemma qz {x y : W} (h : ql cs x y) : BruhatLE cs x y :=
  (pr cs x y).mpr (Relation.ReflTransGen.single h)
lemma pc {w : W} {i : I}
    (h : cs.length w < cs.length (w*cs.simple i)) : BruhatLE cs w (w*cs.simple i) :=
  qz cs ⟨cs.simple i,cs.isReflection_simple i,rfl,h⟩
lemma rr {w : W} {i : I}
    (h : cs.length w < cs.length (cs.simple i*w)) : BruhatLE cs w (cs.simple i*w):=by
  set t:=w⁻¹*cs.simple i*w;have ht : cs.IsReflection t:=by simpa [t] using (cs.isReflection_simple i).conj w⁻¹
  exact qz cs ⟨t,ht,by simp [t,mul_assoc],h⟩
theorem p8 {u v : W} {i : I} (huv : BruhatLE cs u v)
    (hv : cs.length (v*cs.simple i) < cs.length v)
    (hu : cs.length u < cs.length (u*cs.simple i)) :
    BruhatLE cs u (v*cs.simple i)∧BruhatLE cs (u*cs.simple i) v:=by
  obtain ⟨ω,hred,hvs⟩:=cs.exists_isReduced (v*cs.simple i);have hωi_prod : cs.wordProd (ω.concat i)=v:=by
    rw [cs.wordProd_concat,← hvs,cs.simple_mul_simple_cancel_right]
  have hωi_red : cs.IsReduced (ω.concat i):=by
    rw [CoxeterSystem.IsReduced,hωi_prod,List.length_concat];have h1:=cs.length_mul_simple v i;have h2 : cs.length (v*cs.simple i)=ω.length:=by rw [hvs];exact hred
    rcases h1 with h1 | h1 <;> omega
  obtain ⟨u',hu'sub,hu'prod⟩ :=
    (q5 cs hωi_red hωi_prod).mp huv
  obtain ⟨u_r,hur_red,hur_sub,hur_prod⟩:=rt cs u';have hur_sub' : u_r.Sublist (ω ++ [i]):=by
    rw [← List.concat_eq_append];exact hur_sub.trans hu'sub
  obtain ⟨r₁,r₂,hreq,hr₁sub,hr₂sub⟩:=List.sublist_append_iff.mp hur_sub';have hr₂_cases : r₂=[]∨r₂=[i]:=by
    cases hr₂sub with
    | cons _ h=>cases h;exact Or.inl rfl
    | cons_cons _ h=>cases h;exact Or.inr rfl
  rcases hr₂_cases with rfl | rfl
  · simp only [List.append_nil] at hreq
    rw [← hreq] at hr₁sub;have hr₁_prod : cs.wordProd u_r=u:=hur_prod.trans hu'prod;constructor
    · exact (q5 cs hred hvs.symm).mpr ⟨u_r,hr₁sub,hr₁_prod⟩
    · refine (q5 cs hωi_red hωi_prod).mpr ⟨u_r.concat i,?_,?_⟩
      · rw [List.concat_eq_append,List.concat_eq_append]
        exact hr₁sub.append (List.Sublist.refl _)
      · rw [cs.wordProd_concat,hr₁_prod]
  · exfalso
    have hu_eq : u=cs.wordProd r₁*cs.simple i:=by
      rw [← hu'prod,← hur_prod,hreq,cs.wordProd_append,cs.wordProd_singleton]
    have hus : u*cs.simple i=cs.wordProd r₁:=by
      rw [hu_eq,cs.simple_mul_simple_cancel_right]
    have hlen_us : cs.length (u*cs.simple i) ≤ r₁.length:=by
      rw [hus];exact cs.length_wordProd_le r₁
    have hlen_u : cs.length u=r₁.length+1:=by
      rw [← hu'prod,← hur_prod,hur_red.eq,hreq,List.length_append];simp
    omega
theorem zu {u v : W} {i : I} (huv : BruhatLE cs u v)
    (hv : cs.length (cs.simple i*v) < cs.length v)
    (hu : cs.length u < cs.length (cs.simple i*u)) :
    BruhatLE cs u (cs.simple i*v)∧BruhatLE cs (cs.simple i*u) v:=by
  obtain ⟨ω,hred,hvs⟩:=cs.exists_isReduced (cs.simple i*v);have hiω_prod : cs.wordProd (i :: ω)=v:=by
    rw [cs.wordProd_cons,← hvs,cs.simple_mul_simple_cancel_left]
  have hiω_red : cs.IsReduced (i :: ω):=by
    rw [CoxeterSystem.IsReduced,hiω_prod,List.length_cons];have h1:=cs.length_simple_mul v i;have h2 : cs.length (cs.simple i*v)=ω.length:=by rw [hvs];exact hred
    rcases h1 with h1 | h1 <;> omega
  obtain ⟨u',hu'sub,hu'prod⟩ :=
    (q5 cs hiω_red hiω_prod).mp huv
  obtain ⟨u_r,hur_red,hur_sub,hur_prod⟩:=rt cs u';have hur_sub' : u_r.Sublist (i :: ω):=hur_sub.trans hu'sub;cases hur_sub' with
  | cons _ hsub =>
    have hur_prod' : cs.wordProd u_r=u:=hur_prod.trans hu'prod;constructor
    · exact (q5 cs hred hvs.symm).mpr ⟨u_r,hsub,hur_prod'⟩
    · refine (q5 cs hiω_red hiω_prod).mpr ⟨i :: u_r,hsub.cons_cons i,?_⟩
      rw [cs.wordProd_cons,hur_prod']
  | cons_cons _ hsub =>
    exfalso
    rename_i r₁
    have hu_eq : u=cs.simple i*cs.wordProd r₁:=by
      rw [← hu'prod,← hur_prod,cs.wordProd_cons]
    have hsu : cs.simple i*u=cs.wordProd r₁:=by
      rw [hu_eq,cs.simple_mul_simple_cancel_left]
    have hlen_su : cs.length (cs.simple i*u) ≤ r₁.length:=by
      rw [hsu];exact cs.length_wordProd_le r₁
    have hlen_u : cs.length u=r₁.length+1:=by
      rw [← hu'prod,← hur_prod,hur_red.eq,List.length_cons]
    omega
def p3 (u v : W) : Prop :=
  BruhatLE cs u v∧cs.length v=cs.length u+1
lemma pl (u v : W) :
    p3 cs u v↔∃ t : W,cs.IsReflection t∧v=u*t∧cs.length v=cs.length u+1:=by
  constructor
  · rintro ⟨huv,hlen⟩
    rw [pr] at huv;cases huv with
    | refl=>omega
    | tail hab hbv =>
      rename_i b
      rcases hbv with ⟨t,ht,rfl,hlt⟩;have hle:=pa cs ((pr cs u b).mpr hab);have hub_len : cs.length u=cs.length b:=by omega
      have hub_eq : u=b:=p9 cs
        ((pr cs u b).mpr hab) hub_len
      subst hub_eq;exact ⟨t,ht,rfl,hlen⟩
  · rintro ⟨t,ht,rfl,hlen⟩
    exact ⟨qz cs ⟨t,ht,rfl,by omega⟩,hlen⟩
lemma rh {w : W} {i : I}
    (h : cs.length w < cs.length (w*cs.simple i)) : p3 cs w (w*cs.simple i):=by
  refine ⟨pc cs h,?_⟩;rcases cs.length_mul_simple w i with h1 | h1 <;> omega
lemma j5 {w : W} {i : I}
    (h : cs.length w < cs.length (cs.simple i*w)) : p3 cs w (cs.simple i*w):=by
  refine ⟨rr cs h,?_⟩;rcases cs.length_simple_mul w i with h1 | h1 <;> omega
theorem qf {u v : W} (huv : BruhatLE cs u v) (hne : u≠v) :
    ∃ w : W,BruhatLE cs u w∧p3 cs w v:=by
  induction hn : cs.length v using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    have hlt : cs.length u < cs.length v:=py cs huv hne;have hv_ne : v≠1:=by
      intro h1;subst h1;simp at hlt
    obtain ⟨i,hi⟩:=cs.exists_rightDescent_of_ne_one hv_ne;have hvs : cs.length (v*cs.simple i) < cs.length v:=by
      rw [CoxeterSystem.IsRightDescent] at hi;exact hi
    have hvs_len : cs.length (v*cs.simple i)+1=cs.length v:=by
      rcases cs.length_mul_simple v i with h1 | h1 <;> omega
    by_cases hu : cs.length u < cs.length (u*cs.simple i)
    · have ⟨h1,_⟩:=p8 cs huv hvs hu
      exact ⟨v*cs.simple i,h1,pc cs
        (by rw [cs.simple_mul_simple_cancel_right];exact hvs) |> fun h=>by
          rw [cs.simple_mul_simple_cancel_right] at h;exact ⟨h,by omega⟩⟩
    · have hus : cs.length (u*cs.simple i) < cs.length u:=by
        rcases cs.length_mul_simple u i with h1 | h1 <;> omega
      have hus_len : cs.length (u*cs.simple i)+1=cs.length u:=by
        rcases cs.length_mul_simple u i with h1 | h1 <;> omega
      have hus_lt : cs.length (u*cs.simple i) < cs.length ((u*cs.simple i)*cs.simple i):=by
        rw [cs.simple_mul_simple_cancel_right];exact hus
      have hus_le_v : BruhatLE cs (u*cs.simple i) v :=
        p2 cs (by
          have h:=pc cs hus_lt
          rwa [cs.simple_mul_simple_cancel_right] at h) huv
      have ⟨hus_le_vs,_⟩:=p8 cs hus_le_v hvs hus_lt;have hus_ne_vs : u*cs.simple i≠v*cs.simple i:=by
        intro heq;apply hne
        calc u=u*cs.simple i*cs.simple i:=by rw [cs.simple_mul_simple_cancel_right]
          _=v*cs.simple i*cs.simple i:=by rw [heq]
          _=v:=by rw [cs.simple_mul_simple_cancel_right]
      obtain ⟨w',huw',hw'v⟩:=ih (cs.length (v*cs.simple i)) (by omega) hus_le_vs hus_ne_vs rfl
      by_cases hw' : cs.length w' < cs.length (w'*cs.simple i)
      · have hw'_len : cs.length (w'*cs.simple i)=cs.length w'+1:=by
          rcases cs.length_mul_simple w' i with h1 | h1 <;> omega
        have hws_le_v : BruhatLE cs (w'*cs.simple i) v:=by
          have hw'le_v : BruhatLE cs w' v:=p2 cs hw'v.1
            (by have h:=pc cs (by rw [cs.simple_mul_simple_cancel_right];exact hvs)
                rwa [cs.simple_mul_simple_cancel_right] at h)
          exact (p8 cs hw'le_v hvs hw').2
        have hu_le_ws : BruhatLE cs u (w'*cs.simple i):=by
          have h1 : BruhatLE cs (u*cs.simple i) (w'*cs.simple i) :=
            p2 cs huw' (pc cs hw')
          have h2 : cs.length ((w'*cs.simple i)*cs.simple i) < cs.length (w'*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hw'
          have h3:=(p8 cs h1 h2 hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h3
        exact ⟨w'*cs.simple i,hu_le_ws,hws_le_v,by have:=hw'v.2;omega⟩
      ·
        have hw's : cs.length (w'*cs.simple i) < cs.length w':=by
          rcases cs.length_mul_simple w' i with h1 | h1 <;> omega
        have hu_le_w' : BruhatLE cs u w':=by
          have h:=(p8 cs huw' hw's hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h
        have hu_le_vs : BruhatLE cs u (v*cs.simple i):=p2 cs hu_le_w' hw'v.1
        exact ⟨v*cs.simple i,hu_le_vs,by
          have h:=pc cs (by rw [cs.simple_mul_simple_cancel_right];exact hvs)
          rwa [cs.simple_mul_simple_cancel_right] at h,by omega⟩
theorem wv {u v : W} (huv : BruhatLE cs u v) (hne : u≠v) :
    ∃ w : W,p3 cs u w∧BruhatLE cs w v:=by
  induction hn : cs.length v - cs.length u using Nat.strong_induction_on generalizing v with
  | h n ih =>
    have hlt:=py cs huv hne;by_cases h1 : cs.length v=cs.length u+1
    · exact ⟨v,⟨huv,h1⟩,p7 cs v⟩
    · obtain ⟨w,huw,hwv⟩:=qf cs huv hne
      have huw_ne : u≠w:=by
        intro heq;subst heq;have:=hwv.2;omega
      have hlen_w : cs.length w < cs.length v:=by have:=hwv.2;omega
      obtain ⟨z,huz,hzw⟩:=ih (cs.length w - cs.length u) (by omega) huw huw_ne rfl
      exact ⟨z,huz,p2 cs hzw hwv.1⟩
theorem wg {u v : W} (huv : BruhatLE cs u v) (hlen : cs.length v=cs.length u+2) :
    ∃ a b : W,a≠b ∧
      ∀ w : W,(BruhatLE cs u w∧u≠w∧BruhatLE cs w v∧w≠v)↔w=a∨w=b:=by
  induction hn : cs.length v using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    have hv_ne : v≠1:=by intro h1;subst h1;simp at hlen
    obtain ⟨i,hi⟩:=cs.exists_rightDescent_of_ne_one hv_ne;have hvs : cs.length (v*cs.simple i) < cs.length v:=by
      rw [CoxeterSystem.IsRightDescent] at hi;exact hi
    have hvs_len : cs.length (v*cs.simple i)=cs.length u+1:=by
      rcases cs.length_mul_simple v i with h1 | h1 <;> omega
    have hvs_le_v : BruhatLE cs (v*cs.simple i) v:=by
      have h:=pc cs (by rw [cs.simple_mul_simple_cancel_right];exact hvs)
      rwa [cs.simple_mul_simple_cancel_right] at h
    by_cases hu : cs.length u < cs.length (u*cs.simple i)
    ·
      have hus_len : cs.length (u*cs.simple i)=cs.length u+1:=by
        rcases cs.length_mul_simple u i with h1 | h1 <;> omega
      have ⟨hu_vs,hus_v⟩:=p8 cs huv hvs hu;have hab : u*cs.simple i≠v*cs.simple i:=by
        intro heq;have hv_eq : v=u:=by
          calc v=v*cs.simple i*cs.simple i:=by rw [cs.simple_mul_simple_cancel_right]
            _=u*cs.simple i*cs.simple i:=by rw [heq]
            _=u:=by rw [cs.simple_mul_simple_cancel_right]
        subst hv_eq;omega
      refine ⟨u*cs.simple i,v*cs.simple i,hab,fun w=>?_⟩;constructor
      · rintro ⟨huw,huw_ne,hwv,hwv_ne⟩
        have hw_len : cs.length w=cs.length u+1:=by
          have h1:=py cs huw huw_ne;have h2:=py cs hwv hwv_ne;omega
        by_cases hw : cs.length w < cs.length (w*cs.simple i)
        · right
          have hw_vs:=(p8 cs hwv hvs hw).1;exact p9 cs hw_vs (by omega)
        · left
          have hws : cs.length (w*cs.simple i) < cs.length w:=by
            rcases cs.length_mul_simple w i with h1 | h1 <;> omega
          have hus_w:=(p8 cs huw hws hu).2;exact (p9 cs hus_w (by omega)).symm
      · rintro (rfl | rfl)
        · exact ⟨pc cs hu,fun h=>by rw [← h] at hus_len;omega,
            hus_v,fun h=>by rw [h] at hus_len;omega⟩
        · exact ⟨hu_vs,fun h=>by rw [← h] at hvs_len;omega,
            hvs_le_v,fun h=>by rw [h] at hvs_len;omega⟩
    ·
      have hus : cs.length (u*cs.simple i) < cs.length u:=by
        rcases cs.length_mul_simple u i with h1 | h1 <;> omega
      have hus_len : cs.length (u*cs.simple i)+1=cs.length u:=by
        rcases cs.length_mul_simple u i with h1 | h1 <;> omega
      have hus_lt : cs.length (u*cs.simple i) < cs.length ((u*cs.simple i)*cs.simple i):=by
        rw [cs.simple_mul_simple_cancel_right];exact hus
      have hus_le_u : BruhatLE cs (u*cs.simple i) u:=by
        have h:=pc cs hus_lt;rwa [cs.simple_mul_simple_cancel_right] at h
      have hus_le_vs : BruhatLE cs (u*cs.simple i) (v*cs.simple i) :=
        (p8 cs (p2 cs hus_le_u huv) hvs hus_lt).1
      obtain ⟨a',b',ha'b',hmem'⟩:=ih (cs.length (v*cs.simple i)) (by omega)
        hus_le_vs (by omega) rfl
      have hu_mem : BruhatLE cs (u*cs.simple i) u∧u*cs.simple i≠u ∧
          BruhatLE cs u (v*cs.simple i)∧u≠v*cs.simple i → u=a'∨u=b' :=
        (hmem' u).mp
      by_cases hu_vs : BruhatLE cs u (v*cs.simple i)
      ·
        have hu_ab : u=a'∨u=b':=hu_mem ⟨hus_le_u,fun h=>by rw [h] at hus_len;omega,
          hu_vs,fun h=>by rw [h] at hvs_len;omega⟩
        have hex_c : ∃ c' : W,c'≠u ∧
            (∀ w',(BruhatLE cs (u*cs.simple i) w'∧u*cs.simple i≠w' ∧
              BruhatLE cs w' (v*cs.simple i)∧w'≠v*cs.simple i)↔w'=u∨w'=c'):=by
          rcases hu_ab with rfl | rfl
          · exact ⟨b',ha'b'.symm,hmem'⟩
          · exact ⟨a',ha'b',fun w'=>by rw [hmem' w',or_comm]⟩
        obtain ⟨c',hc'u,hmem_c⟩:=hex_c;have hc'_spec:=(hmem_c c').mpr (Or.inr rfl);have hc'_len : cs.length c'=cs.length u:=by
          have h1:=py cs hc'_spec.1 hc'_spec.2.1;have h2:=py cs hc'_spec.2.2.1 hc'_spec.2.2.2;omega
        have hc'_lt : cs.length c' < cs.length (c'*cs.simple i):=by
          by_contra hnot;have hc's : cs.length (c'*cs.simple i) < cs.length c':=by
            rcases cs.length_mul_simple c' i with h1 | h1 <;> omega
          have hu_le_c' : BruhatLE cs u c':=by
            have h:=(p8 cs hc'_spec.1 hc's hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h
          exact hc'u (p9 cs hu_le_c' hc'_len.symm).symm
        have hc's_len : cs.length (c'*cs.simple i)=cs.length u+1:=by
          rcases cs.length_mul_simple c' i with h1 | h1 <;> omega
        have hc's_v : BruhatLE cs (c'*cs.simple i) v :=
          (p8 cs (p2 cs hc'_spec.2.2.1 hvs_le_v) hvs hc'_lt).2
        have hu_c's : BruhatLE cs u (c'*cs.simple i):=by
          have h1:=p2 cs hc'_spec.1 (pc cs hc'_lt);have h2 : cs.length ((c'*cs.simple i)*cs.simple i) < cs.length (c'*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hc'_lt
          have h3:=(p8 cs h1 h2 hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h3
        have hne_ab : v*cs.simple i≠c'*cs.simple i:=by
          intro heq;have hvc : v=c':=by
            calc v=v*cs.simple i*cs.simple i:=by rw [cs.simple_mul_simple_cancel_right]
              _=c'*cs.simple i*cs.simple i:=by rw [heq]
              _=c':=by rw [cs.simple_mul_simple_cancel_right]
          rw [hvc] at hlen;omega
        refine ⟨v*cs.simple i,c'*cs.simple i,hne_ab,fun w=>?_⟩;constructor
        · rintro ⟨huw,huw_ne,hwv,hwv_ne⟩
          have hw_len : cs.length w=cs.length u+1:=by
            have h1:=py cs huw huw_ne;have h2:=py cs hwv hwv_ne;omega
          by_cases hw : cs.length w < cs.length (w*cs.simple i)
          · left
            have hw_vs:=(p8 cs hwv hvs hw).1;exact p9 cs hw_vs (by omega)
          · right
            have hws : cs.length (w*cs.simple i) < cs.length w:=by
              rcases cs.length_mul_simple w i with h1 | h1 <;> omega
            have hws_len : cs.length (w*cs.simple i)=cs.length u:=by
              rcases cs.length_mul_simple w i with h1 | h1 <;> omega
            have hws_lt : cs.length (w*cs.simple i) < cs.length ((w*cs.simple i)*cs.simple i):=by
              rw [cs.simple_mul_simple_cancel_right];exact hws
            have hus_ws : BruhatLE cs (u*cs.simple i) (w*cs.simple i) :=
              (p8 cs (p2 cs hus_le_u huw) hws hus_lt).1
            have hws_vs : BruhatLE cs (w*cs.simple i) (v*cs.simple i):=by
              have h1:=p2 cs (by
                have h:=pc cs hws_lt
                rwa [cs.simple_mul_simple_cancel_right] at h) hwv
              exact (p8 cs h1 hvs hws_lt).1
            have hmem_ws:=(hmem_c (w*cs.simple i)).mp
              ⟨hus_ws,fun h=>by rw [h] at hus_len;omega,
               hws_vs,fun h=>by rw [h] at hws_len;omega⟩
            rcases hmem_ws with heq | heq
            · exfalso
              have h1 : w=u*cs.simple i:=by
                calc w=w*cs.simple i*cs.simple i:=by rw [cs.simple_mul_simple_cancel_right]
                  _=u*cs.simple i:=by rw [heq]
              rw [h1] at hw_len;omega
            · calc w=w*cs.simple i*cs.simple i:=by rw [cs.simple_mul_simple_cancel_right]
                _=c'*cs.simple i:=by rw [heq]
        · rintro (rfl | rfl)
          · exact ⟨hu_vs,fun h=>by rw [← h] at hvs_len;omega,
              hvs_le_v,fun h=>by rw [h] at hvs_len;omega⟩
          · exact ⟨hu_c's,fun h=>by rw [← h] at hc's_len;omega,
              hc's_v,fun h=>by rw [h] at hc's_len;omega⟩
      ·
        have ha'_spec:=(hmem' a').mpr (Or.inl rfl);have hb'_spec:=(hmem' b').mpr (Or.inr rfl);have ha'_len : cs.length a'=cs.length u:=by
          have h1:=py cs ha'_spec.1 ha'_spec.2.1;have h2:=py cs ha'_spec.2.2.1 ha'_spec.2.2.2;omega
        have hb'_len : cs.length b'=cs.length u:=by
          have h1:=py cs hb'_spec.1 hb'_spec.2.1;have h2:=py cs hb'_spec.2.2.1 hb'_spec.2.2.2;omega
        have ha'_lt : cs.length a' < cs.length (a'*cs.simple i):=by
          by_contra hnot;have has : cs.length (a'*cs.simple i) < cs.length a':=by
            rcases cs.length_mul_simple a' i with h1 | h1 <;> omega
          have hu_le_a' : BruhatLE cs u a':=by
            have h:=(p8 cs ha'_spec.1 has hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h
          exact hu_vs (p2 cs hu_le_a' ha'_spec.2.2.1)
        have hb'_lt : cs.length b' < cs.length (b'*cs.simple i):=by
          by_contra hnot;have hbs : cs.length (b'*cs.simple i) < cs.length b':=by
            rcases cs.length_mul_simple b' i with h1 | h1 <;> omega
          have hu_le_b' : BruhatLE cs u b':=by
            have h:=(p8 cs hb'_spec.1 hbs hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h
          exact hu_vs (p2 cs hu_le_b' hb'_spec.2.2.1)
        have ha's_len : cs.length (a'*cs.simple i)=cs.length u+1:=by
          rcases cs.length_mul_simple a' i with h1 | h1 <;> omega
        have hb's_len : cs.length (b'*cs.simple i)=cs.length u+1:=by
          rcases cs.length_mul_simple b' i with h1 | h1 <;> omega
        have hne_ab : a'*cs.simple i≠b'*cs.simple i:=by
          intro heq;apply ha'b'
          calc a'=a'*cs.simple i*cs.simple i:=by rw [cs.simple_mul_simple_cancel_right]
            _=b'*cs.simple i*cs.simple i:=by rw [heq]
            _=b':=by rw [cs.simple_mul_simple_cancel_right]
        have hu_a's : BruhatLE cs u (a'*cs.simple i):=by
          have h1:=p2 cs ha'_spec.1 (pc cs ha'_lt);have h2 : cs.length ((a'*cs.simple i)*cs.simple i) < cs.length (a'*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact ha'_lt
          have h3:=(p8 cs h1 h2 hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h3
        have hu_b's : BruhatLE cs u (b'*cs.simple i):=by
          have h1:=p2 cs hb'_spec.1 (pc cs hb'_lt);have h2 : cs.length ((b'*cs.simple i)*cs.simple i) < cs.length (b'*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hb'_lt
          have h3:=(p8 cs h1 h2 hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h3
        have ha's_v : BruhatLE cs (a'*cs.simple i) v :=
          (p8 cs (p2 cs ha'_spec.2.2.1 hvs_le_v) hvs ha'_lt).2
        have hb's_v : BruhatLE cs (b'*cs.simple i) v :=
          (p8 cs (p2 cs hb'_spec.2.2.1 hvs_le_v) hvs hb'_lt).2
        refine ⟨a'*cs.simple i,b'*cs.simple i,hne_ab,fun w=>?_⟩;constructor
        · rintro ⟨huw,huw_ne,hwv,hwv_ne⟩
          have hw_len : cs.length w=cs.length u+1:=by
            have h1:=py cs huw huw_ne;have h2:=py cs hwv hwv_ne;omega
          have hws : cs.length (w*cs.simple i) < cs.length w:=by
            by_contra hnot;have hw_lt : cs.length w < cs.length (w*cs.simple i):=by
              rcases cs.length_mul_simple w i with h1 | h1 <;> omega
            exact hu_vs (p2 cs huw (p8 cs hwv hvs hw_lt).1)
          have hws_len : cs.length (w*cs.simple i)=cs.length u:=by
            rcases cs.length_mul_simple w i with h1 | h1 <;> omega
          have hws_lt : cs.length (w*cs.simple i) < cs.length ((w*cs.simple i)*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hws
          have hus_ws : BruhatLE cs (u*cs.simple i) (w*cs.simple i) :=
            (p8 cs (p2 cs hus_le_u huw) hws hus_lt).1
          have hws_vs : BruhatLE cs (w*cs.simple i) (v*cs.simple i):=by
            have h1:=p2 cs (by
              have h:=pc cs hws_lt
              rwa [cs.simple_mul_simple_cancel_right] at h) hwv
            exact (p8 cs h1 hvs hws_lt).1
          have hmem_ws:=(hmem' (w*cs.simple i)).mp
            ⟨hus_ws,fun h=>by rw [h] at hus_len;omega,
             hws_vs,fun h=>by rw [h] at hws_len;omega⟩
          rcases hmem_ws with heq | heq
          · left;calc w=w*cs.simple i*cs.simple i:=by rw [cs.simple_mul_simple_cancel_right]
              _=a'*cs.simple i:=by rw [heq]
          · right;calc w=w*cs.simple i*cs.simple i:=by rw [cs.simple_mul_simple_cancel_right]
              _=b'*cs.simple i:=by rw [heq]
        · rintro (rfl | rfl)
          · exact ⟨hu_a's,fun h=>by rw [← h] at ha's_len;omega,
              ha's_v,fun h=>by rw [h] at ha's_len;omega⟩
          · exact ⟨hu_b's,fun h=>by rw [← h] at hb's_len;omega,
              hb's_v,fun h=>by rw [h] at hb's_len;omega⟩
theorem ra (x y : W) : Set.Finite {z : W | BruhatLE cs x z∧BruhatLE cs z y}:=by
  obtain ⟨v,hv,hy⟩:=cs.exists_isReduced y;have hsub : {z : W | BruhatLE cs x z∧BruhatLE cs z y} ⊆
      cs.wordProd '' {u : List I | u.Sublist v}:=by
    rintro z ⟨_,hzy⟩;obtain ⟨u,husub,huprod⟩:=(q5 cs hv hy.symm).mp hzy;exact ⟨u,husub,huprod⟩
  refine Set.Finite.subset (Set.Finite.image cs.wordProd ?_) hsub;have hfin : {u : List I | u.Sublist v} ⊆ {u : List I | u ∈ v.sublists}:=by
    intro u hu;exact List.mem_sublists.mpr hu
  exact (List.finite_toSet v.sublists).subset hfin
end BruhatOrder
section LatticeAndNoLongEdge
variable {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
lemma qs {x y u v : W} (hlat : HasMeetsAndJoins cs x y)
    (hxu : BruhatLE cs x u) (huv : BruhatLE cs u v) (hvy : BruhatLE cs v y) :
    HasMeetsAndJoins cs u v:=by
  intro a b
  let a' : Interval cs x y:=⟨a.val,p2 cs hxu a.2.1,p2 cs a.2.2 hvy⟩
  let b' : Interval cs x y:=⟨b.val,p2 cs hxu b.2.1,p2 cs b.2.2 hvy⟩
  obtain ⟨⟨l,hla,hlb,hlmax⟩,⟨m,ham,hbm,hmmin⟩⟩:=hlat a' b';have hu_le_l : BruhatLE cs u l.val :=
    hlmax ⟨u,hxu,p2 cs huv hvy⟩ a.2.1 b.2.1
  have hl_le_v : BruhatLE cs l.val v:=p2 cs hla a.2.2;have hu_le_m : BruhatLE cs u m.val:=p2 cs a.2.1 ham;have hm_le_v : BruhatLE cs m.val v :=
    hmmin ⟨v,p2 cs hxu huv,hvy⟩ a.2.2 b.2.2
  refine ⟨⟨⟨l.val,hu_le_l,hl_le_v⟩,hla,hlb,fun z hza hzb =>
      hlmax ⟨z.val,p2 cs hxu z.2.1,p2 cs z.2.2 hvy⟩ hza hzb⟩,
    ⟨⟨m.val,hu_le_m,hm_le_v⟩,ham,hbm,fun z haz hbz =>
      hmmin ⟨z.val,p2 cs hxu z.2.1,p2 cs z.2.2 hvy⟩ haz hbz⟩⟩
def rb (x y : W) : Prop :=
  ∀ u t : W,cs.IsReflection t → BruhatLE cs x u → BruhatLE cs (u*t) y →
    cs.length u < cs.length (u*t) → cs.length (u*t)=cs.length u+1
lemma wd {x y u v : W} (hnle : rb cs x y)
    (hxu : BruhatLE cs x u) (hvy : BruhatLE cs v y) : rb cs u v:=by
  intro w t ht huw hwt hlt;exact hnle w t ht (p2 cs hxu huw) (p2 cs hwt hvy) hlt
lemma rc {x y u : W} {i : I}
    (hnle : rb cs x y)
    (hys : cs.length (y*cs.simple i) < cs.length y)
    (hu_ys : BruhatLE cs u (y*cs.simple i))
    (hus : cs.length (u*cs.simple i) < cs.length u) :
    ¬ BruhatLE cs x (u*cs.simple i):=by
  intro hx_us;have hex : ∃ n : ℕ,∃ w : W,cs.length w=n∧BruhatLE cs u w ∧
      BruhatLE cs w (y*cs.simple i)∧cs.length w < cs.length (w*cs.simple i):=by
    refine ⟨cs.length (y*cs.simple i),y*cs.simple i,rfl,hu_ys,p7 cs _,?_⟩;rw [cs.simple_mul_simple_cancel_right];exact hys
  classical
  set m:=Nat.find hex;obtain ⟨w,hw_len,huw,hw_ys,hw_lt⟩:=Nat.find_spec hex;have huw_ne : u≠w:=by
    intro heq;subst heq;omega
  obtain ⟨w',huw',hw'w⟩:=qf cs huw huw_ne;obtain ⟨q,hq,hw_eq,hw_len_eq⟩:=(pl cs w' w).mp hw'w;have hw'_len_lt : cs.length w' < m:=by omega
  have hw's : cs.length (w'*cs.simple i) < cs.length w':=by
    by_contra hnot;have hw'_lt : cs.length w' < cs.length (w'*cs.simple i):=by
      rcases cs.length_mul_simple w' i with h1 | h1 <;> omega
    exact Nat.find_min hex hw'_len_lt
      ⟨w',rfl,huw',p2 cs hw'w.1 hw_ys,hw'_lt⟩
  have hw's_len : cs.length (w'*cs.simple i)+1=cs.length w':=by
    rcases cs.length_mul_simple w' i with h1 | h1 <;> omega
  have hws_len : cs.length (w*cs.simple i)=cs.length w+1:=by
    rcases cs.length_mul_simple w i with h1 | h1 <;> omega
  have hus_lt : cs.length (u*cs.simple i) < cs.length ((u*cs.simple i)*cs.simple i):=by
    rw [cs.simple_mul_simple_cancel_right];exact hus
  have hus_le_u : BruhatLE cs (u*cs.simple i) u:=by
    have h:=pc cs hus_lt;rwa [cs.simple_mul_simple_cancel_right] at h
  have hus_le_w's : BruhatLE cs (u*cs.simple i) (w'*cs.simple i) :=
    (p8 cs (p2 cs hus_le_u huw') hw's hus_lt).1
  have hx_w's : BruhatLE cs x (w'*cs.simple i):=p2 cs hx_us hus_le_w's;have hys_le_y : BruhatLE cs (y*cs.simple i) y:=by
    have h:=pc cs (by rw [cs.simple_mul_simple_cancel_right];exact hys)
    rwa [cs.simple_mul_simple_cancel_right] at h
  have hws_le_y : BruhatLE cs (w*cs.simple i) y :=
    (p8 cs (p2 cs hw_ys hys_le_y) hys hw_lt).2
  set r:=cs.simple i*q*cs.simple i;have hr : cs.IsReflection r:=by
    have h:=hq.conj (cs.simple i);rwa [cs.inv_simple] at h
  have hws_eq : w*cs.simple i=(w'*cs.simple i)*r:=by
    dsimp [r];rw [hw_eq];group;rw [cs.simple_mul_simple_cancel_right]
  have h3:=hnle (w'*cs.simple i) r hr hx_w's (by rw [← hws_eq];exact hws_le_y)
    (by rw [← hws_eq];omega)
  rw [← hws_eq] at h3;omega
lemma wx {x y u : W} {i : I}
    (hnle : rb cs x y)
    (hsy : cs.length (cs.simple i*y) < cs.length y)
    (hu_sy : BruhatLE cs u (cs.simple i*y))
    (hsu : cs.length (cs.simple i*u) < cs.length u) :
    ¬ BruhatLE cs x (cs.simple i*u):=by
  intro hx_su;have hex : ∃ n : ℕ,∃ w : W,cs.length w=n∧BruhatLE cs u w ∧
      BruhatLE cs w (cs.simple i*y)∧cs.length w < cs.length (cs.simple i*w):=by
    refine ⟨cs.length (cs.simple i*y),cs.simple i*y,rfl,hu_sy,p7 cs _,?_⟩;rw [cs.simple_mul_simple_cancel_left];exact hsy
  classical
  set m:=Nat.find hex;obtain ⟨w,hw_len,huw,hw_sy,hw_lt⟩:=Nat.find_spec hex;have huw_ne : u≠w:=by intro heq;subst heq;omega
  obtain ⟨w',huw',hw'w⟩:=qf cs huw huw_ne;obtain ⟨q,hq,hw_eq,hw_len_eq⟩:=(pl cs w' w).mp hw'w;have hw'_len_lt : cs.length w' < m:=by omega
  have hsw' : cs.length (cs.simple i*w') < cs.length w':=by
    by_contra hnot;have hw'_lt : cs.length w' < cs.length (cs.simple i*w'):=by
      rcases cs.length_simple_mul w' i with h1 | h1 <;> omega
    exact Nat.find_min hex hw'_len_lt
      ⟨w',rfl,huw',p2 cs hw'w.1 hw_sy,hw'_lt⟩
  have hsw'_len : cs.length (cs.simple i*w')+1=cs.length w':=by
    rcases cs.length_simple_mul w' i with h1 | h1 <;> omega
  have hsw_len : cs.length (cs.simple i*w)=cs.length w+1:=by
    rcases cs.length_simple_mul w i with h1 | h1 <;> omega
  have hsu_lt : cs.length (cs.simple i*u) < cs.length (cs.simple i*(cs.simple i*u)):=by
    rw [cs.simple_mul_simple_cancel_left];exact hsu
  have hsu_le_u : BruhatLE cs (cs.simple i*u) u:=by
    have h:=rr cs hsu_lt;rwa [cs.simple_mul_simple_cancel_left] at h
  have hsu_le_sw' : BruhatLE cs (cs.simple i*u) (cs.simple i*w') :=
    (zu cs (p2 cs hsu_le_u huw') hsw' hsu_lt).1
  have hx_sw' : BruhatLE cs x (cs.simple i*w'):=p2 cs hx_su hsu_le_sw';have hsy_le_y : BruhatLE cs (cs.simple i*y) y:=by
    have h:=rr cs (by rw [cs.simple_mul_simple_cancel_left];exact hsy)
    rwa [cs.simple_mul_simple_cancel_left] at h
  have hsw_le_y : BruhatLE cs (cs.simple i*w) y :=
    (zu cs (p2 cs hw_sy hsy_le_y) hsy hw_lt).2
  have hsw_eq : cs.simple i*w=(cs.simple i*w')*q:=by
    rw [hw_eq,mul_assoc]
  have h3:=hnle (cs.simple i*w') q hq hx_sw' (by rw [← hsw_eq];exact hsw_le_y)
    (by rw [← hsw_eq];omega)
  rw [← hsw_eq] at h3;omega
theorem wh {x y : W} {i : I}
    (hnle : rb cs x y)
    (hxs : cs.length (x*cs.simple i) < cs.length x)
    (hys : cs.length (y*cs.simple i) < cs.length y) :
    rb cs (x*cs.simple i) (y*cs.simple i):=by
  have hxs_lt : cs.length (x*cs.simple i) < cs.length ((x*cs.simple i)*cs.simple i):=by
    rw [cs.simple_mul_simple_cancel_right];exact hxs
  have hys_le_y : BruhatLE cs (y*cs.simple i) y:=by
    have h:=pc cs (by rw [cs.simple_mul_simple_cancel_right];exact hys)
    rwa [cs.simple_mul_simple_cancel_right] at h
  intro u t ht hxs_u hut_ys hlt;by_contra hne;have hge2 : cs.length (u*t) ≥ cs.length u+2:=by omega
  by_cases hu : cs.length u < cs.length (u*cs.simple i)
  · have hus_len : cs.length (u*cs.simple i)=cs.length u+1:=by
      rcases cs.length_mul_simple u i with h1 | h1 <;> omega
    have hx_us : BruhatLE cs x (u*cs.simple i):=by
      have h1:=p2 cs hxs_u (pc cs hu);have h2 : cs.length ((u*cs.simple i)*cs.simple i) < cs.length (u*cs.simple i):=by
        rw [cs.simple_mul_simple_cancel_right];exact hu
      have h3:=(p8 cs h1 h2 hxs_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h3
    by_cases hut : cs.length (u*t) < cs.length ((u*t)*cs.simple i)
    ·
      have huts_len : cs.length ((u*t)*cs.simple i)=cs.length (u*t)+1:=by
        rcases cs.length_mul_simple (u*t) i with h1 | h1 <;> omega
      have huts_le_y : BruhatLE cs ((u*t)*cs.simple i) y :=
        (p8 cs (p2 cs hut_ys hys_le_y) hys hut).2
      set r:=cs.simple i*t*cs.simple i;have hr : cs.IsReflection r:=by
        have h:=ht.conj (cs.simple i);rwa [cs.inv_simple] at h
      have heq : (u*t)*cs.simple i=(u*cs.simple i)*r:=by
        dsimp [r];group;rw [cs.simple_mul_simple_cancel_right]
      have h3:=hnle (u*cs.simple i) r hr hx_us (by rw [← heq];exact huts_le_y)
        (by rw [← heq];omega)
      rw [← heq] at h3;omega
    ·
      have huts : cs.length ((u*t)*cs.simple i) < cs.length (u*t):=by
        rcases cs.length_mul_simple (u*t) i with h1 | h1 <;> omega
      have hu_lt_ut : BruhatLE cs u (u*t):=qz cs ⟨t,ht,rfl,hlt⟩;have hus_le_ut : BruhatLE cs (u*cs.simple i) (u*t) :=
        (p8 cs hu_lt_ut huts hu).2
      have hus_le_uts : BruhatLE cs (u*cs.simple i) ((u*t)*cs.simple i):=by
        set r:=cs.simple i*t*cs.simple i;have hr : cs.IsReflection r:=by
          have h:=ht.conj (cs.simple i);rwa [cs.inv_simple] at h
        have heq : (u*t)*cs.simple i=(u*cs.simple i)*r:=by
          dsimp [r];group;rw [cs.simple_mul_simple_cancel_right]
        have huts_len : cs.length ((u*t)*cs.simple i)+1=cs.length (u*t):=by
          rcases cs.length_mul_simple (u*t) i with h1 | h1 <;> omega
        by_cases hgt2 : cs.length (u*t)=cs.length u+2
        ·
          exfalso;have hpar:=ht.length_mul_left_ne u;have hne_r:=hr.length_mul_left_ne (u*cs.simple i);rw [← heq] at hne_r;omega
        · exact qz cs ⟨r,hr,heq,by omega⟩
      exact rc cs hnle hys hut_ys huts
        (p2 cs hx_us hus_le_uts)
  ·
    have hus : cs.length (u*cs.simple i) < cs.length u:=by
      rcases cs.length_mul_simple u i with h1 | h1 <;> omega
    have hx_u : BruhatLE cs x u:=by
      have h:=(p8 cs hxs_u hus hxs_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h
    have h3:=hnle u t ht hx_u (p2 cs hut_ys hys_le_y) hlt;omega
end LatticeAndNoLongEdge
section RootSections
variable {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
lemma qm (M : CoxeterMatrix I) (i : I) (v : I →₀ ℝ) :
    pj M i (pj M i v)=v:=by
  have h:=ry M i i (by rw [M.diagonal];omega)
  rw [M.diagonal,pow_one] at h;have h2 : (pj M i*pj M i) v=(1 : (I →₀ ℝ) ≃ₗ[ℝ] (I →₀ ℝ)) v:=by rw [h]
  exact h2
lemma z7 (M : CoxeterMatrix I) (i : I) :
    pj M i (Finsupp.single i 1)=-(Finsupp.single i 1):=by
  rw [pw,pp,qb];ext k;simp only [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.neg_apply,smul_eq_mul];ring
def rk (M : CoxeterMatrix I) (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (i : I) :
    Equiv.Perm (I →₀ ℝ) where
  toFun v:=pj M i v+ζ (Finsupp.single i 1) • Finsupp.single i 1
  invFun v:=pj M i v+ζ (Finsupp.single i 1) • Finsupp.single i 1
  left_inv v:=by
    simp only [map_add,map_smul,qm,z7,smul_neg];abel
  right_inv v:=by
    simp only [map_add,map_smul,qm,z7,smul_neg];abel
lemma ri (M : CoxeterMatrix I) (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (i : I) (v : I →₀ ℝ) :
    rk M ζ i v=pj M i v+ζ (Finsupp.single i 1) • Finsupp.single i 1:=rfl
lemma wn (M : CoxeterMatrix I) (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (i : I) :
    rk M ζ i*rk M ζ i=1:=by
  ext v
  simp only [Equiv.Perm.mul_apply,Equiv.Perm.one_apply,ri,
    map_add,map_smul,qm,z7,smul_neg]
  abel
lemma wa (M : CoxeterMatrix I) (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ)
    (i j : I) (hm : M i j≠0) :
    (rk M ζ i*rk M ζ j) ^ (M i j)=1:=by
  by_cases hij : i=j
  · subst hij
    rw [M.diagonal i,pow_one];exact wn M ζ i
  · have hne1 : M i j≠1:=M.off_diagonal i j hij
    have hm2 : 2 ≤ M i j:=by omega
    set c:=px M i j;have hc_eq : c=-Real.cos (Real.pi / (M i j : ℝ)):=by
      simp only [c,px,hm,↓reduceIte]
    have hsin_pos : 0 < Real.sin (Real.pi / (M i j : ℝ)):=by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have h2 : (1 : ℝ) < (M i j : ℝ):=by exact_mod_cast (show 1 < M i j by omega)
        exact div_lt_self Real.pi_pos h2
    have hd_ne : 1 - c ^ 2≠0:=by
      rw [hc_eq,neg_sq];have : 1 - Real.cos (Real.pi / (M i j : ℝ)) ^ 2 =
          Real.sin (Real.pi / (M i j : ℝ)) ^ 2:=by
        linarith [Real.sin_sq_add_cos_sq (Real.pi / (M i j : ℝ))]
      rw [this];exact pow_ne_zero 2 hsin_pos.ne'
    set d:=1 - c ^ 2;set zi:=ζ (Finsupp.single i 1);set zj:=ζ (Finsupp.single j 1);set p : I →₀ ℝ :=
      ((zi - c*zj) / (2*d)) • Finsupp.single i 1 +
      ((zj - c*zi) / (2*d)) • Finsupp.single j 1
    have hBi : 2*p4 M p (Finsupp.single i 1)=zi:=by
      have h1 : p4 M (Finsupp.single i 1) (Finsupp.single i 1)=1:=by
        simp [p4,px]
      have h2 : p4 M (Finsupp.single j 1) (Finsupp.single i 1)=c:=by
        simp [p4,c,px,M.symmetric j i]
      simp only [p,pt,ph,h1,h2]
      field_simp [hd_ne]
      ring
    have hBj : 2*p4 M p (Finsupp.single j 1)=zj:=by
      have h1 : p4 M (Finsupp.single i 1) (Finsupp.single j 1)=c:=by
        simp [p4,c]
      have h2 : p4 M (Finsupp.single j 1) (Finsupp.single j 1)=1:=by
        simp [p4,px]
      simp only [p,pt,ph,h1,h2]
      field_simp [hd_ne]
      ring
    have hconj : ∀ k ∈ ({i,j} : Set I),∀ v : I →₀ ℝ,
        rk M ζ k v=pj M k (v - p)+p:=by
      intro k hk v;have hBk : 2*p4 M p (Finsupp.single k 1)=ζ (Finsupp.single k 1):=by
        rcases hk with rfl | rfl
        · exact hBi
        · exact hBj
      rw [ri,map_sub];have hsp : pj M k p=p - ζ (Finsupp.single k 1) • Finsupp.single k 1:=by
        simp only [pw,hBk]
      rw [hsp];abel
    have hpow : ∀ n : ℕ,∀ v : I →₀ ℝ,
        ((rk M ζ i*rk M ζ j) ^ n) v =
        ((pj M i*pj M j) ^ n) (v - p)+p:=by
      intro n
      induction n with
      | zero=>intro v;simp
      | succ n ih =>
        intro v;rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih];rw [hconj j (by simp),hconj i (by simp)]
        simp only [add_sub_cancel_right];rw [pow_succ',LinearEquiv.mul_apply,LinearEquiv.mul_apply]
    ext v;rw [hpow (M i j) v,ry M i j hm]
    simp
def rf (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) : W →* Equiv.Perm (I →₀ ℝ) :=
  cs.lift ⟨rk M ζ,fun i j=>by
    by_cases h0 : M i j=0
    · simp [h0]
    · exact wa M ζ i j h0⟩
lemma zs (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (i : I) :
    rf cs ζ (cs.simple i)=rk M ζ i :=
  cs.lift_apply_simple _ i
lemma ru (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (w : W) (v : I →₀ ℝ) :
    rf cs ζ w v=p1 cs w v+rf cs ζ w 0:=by
  induction w using cs.simple_induction_left generalizing v with
  | one=>simp
  | mul_simple_left w i ih =>
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,LinearEquiv.mul_apply];rw [ih v,zs,ri,ri];rw [map_add,qr];abel
def qc (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (w : W) : I →₀ ℝ :=
  rf cs ζ w⁻¹ 0
lemma j3 (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) : qc cs ζ 1=0:=by
  simp [qc]
lemma wo (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (w : W) (i : I) :
    qc cs ζ (w*cs.simple i) =
      pj M i (qc cs ζ w)+ζ (Finsupp.single i 1) • Finsupp.single i 1:=by
  simp only [qc,mul_inv_rev,cs.inv_simple,map_mul,Equiv.Perm.mul_apply,
    zs,ri]
lemma wc (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (w : W) (v : I →₀ ℝ) :
    ζ (p1 cs w v)=ζ v - 2*p4 M (qc cs ζ w) v:=by
  induction w using cs.simple_induction_right generalizing v with
  | one=>simp [j3,p4]
  | mul_simple_right w i ih =>
    rw [map_mul,LinearEquiv.mul_apply,ih (p1 cs (cs.simple i) v)];rw [qr,pw,map_sub,map_smul,smul_eq_mul];rw [wo,pt,ph];have h1 : p4 M (pj M i (qc cs ζ w)) v =
        p4 M (qc cs ζ w) (pj M i v):=by
      have hinv:=zp M i (qc cs ζ w) (pj M i v);rwa [qm] at hinv
    have h2 : p4 M (Finsupp.single i 1) v=p4 M v (Finsupp.single i 1) :=
      qd M _ _
    rw [h1,h2,pw];ring
lemma wp (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) {t : W} (ht : cs.IsReflection t) :
    rf cs ζ t 0=ζ (p0 cs t) • p0 cs t:=by
  obtain ⟨u,i,rfl⟩:=ht;have h0 : p1 cs u (qc cs ζ u)+rf cs ζ u 0=0:=by
    have h:=ru cs ζ u (qc cs ζ u)
    rw [qc,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,
      Equiv.Perm.one_apply] at h
    exact h.symm
  have hstep : rf cs ζ (u*cs.simple i*u⁻¹) 0 =
      ζ (p1 cs u (Finsupp.single i 1)) • p1 cs u (Finsupp.single i 1):=by
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply];change rf cs ζ u (rf cs ζ (cs.simple i) (qc cs ζ u))=_;rw [zs,ri,ru];rw [pw,map_add,map_sub,map_smul,map_smul];rw [wc];have : p1 cs u (qc cs ζ u) -
        (2*p4 M (qc cs ζ u) (Finsupp.single i 1)) •
          p1 cs u (Finsupp.single i 1) +
        ζ (Finsupp.single i 1) • p1 cs u (Finsupp.single i 1)+rf cs ζ u 0 =
      (p1 cs u (qc cs ζ u)+rf cs ζ u 0) +
        (ζ (Finsupp.single i 1) - 2*p4 M (qc cs ζ u) (Finsupp.single i 1)) •
          p1 cs u (Finsupp.single i 1):=by
      rw [sub_smul];abel
    rw [this,h0,zero_add]
  rw [hstep];have hconj : cs.IsReflection (u*cs.simple i*u⁻¹):=(cs.isReflection_simple i).conj u;have hsign : p1 cs u (Finsupp.single i 1)=p0 cs (u*cs.simple i*u⁻¹) ∨
      p1 cs u (Finsupp.single i 1)=-p0 cs (u*cs.simple i*u⁻¹):=by
    have hnorm : p4 M (p1 cs u (Finsupp.single i 1))
        (p1 cs u (Finsupp.single i 1))=1:=by
      rw [pn,pp,qb];norm_num
    have hact : ∀ v : I →₀ ℝ,p1 cs (u*cs.simple i*u⁻¹) v =
        v - (2*p4 M v (p1 cs u (Finsupp.single i 1))) •
          p1 cs u (Finsupp.single i 1):=rv cs u i
    rcases pg cs u (cs.isReflection_simple i) with hpos | hneg
    · rw [q6] at hpos
      left;exact q8 cs hconj hpos hnorm hact
    · rw [q6] at hneg
      right
      have hneg_r : ∀ a b : I →₀ ℝ,p4 M a (-b)=-p4 M a b:=by
        intro a b;rw [← neg_one_smul ℝ b,po];ring
      have hneg_l : ∀ a b : I →₀ ℝ,p4 M (-a) b=-p4 M a b:=by
        intro a b;rw [← neg_one_smul ℝ a,ph];ring
      have hact' : ∀ v : I →₀ ℝ,p1 cs (u*cs.simple i*u⁻¹) v =
          v - (2*p4 M v (-p1 cs u (Finsupp.single i 1))) •
            (-p1 cs u (Finsupp.single i 1)):=by
        intro v;rw [hact v,hneg_r,mul_neg,neg_smul,smul_neg,neg_neg]
      have hnorm' : p4 M (-p1 cs u (Finsupp.single i 1))
          (-p1 cs u (Finsupp.single i 1))=1:=by
        rw [hneg_l,hneg_r,neg_neg,hnorm]
      have:=q8 cs hconj hneg hnorm' hact';exact neg_eq_iff_eq_neg.mp this
  rcases hsign with h | h
  · rw [h]
  · rw [h,map_neg,neg_smul,smul_neg,neg_neg]
theorem w5 (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (w : W) {t : W} (ht : cs.IsReflection t) :
    qc cs ζ (w*t) - qc cs ζ w =
      ζ (p1 cs w (p0 cs t)) • p0 cs t:=by
  have ht_inv : t⁻¹=t:=ht.inv;have h1 : qc cs ζ (w*t)=rf cs ζ t (qc cs ζ w):=by
    simp only [qc,mul_inv_rev,ht_inv,map_mul,Equiv.Perm.mul_apply]
  rw [h1,ru,wp cs ζ ht,
    (p6 cs ht).2.2,wc]
  rw [sub_smul];abel
def posEta : (I →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun _=>LinearMap.id
lemma j9 (i : I) : posEta (Finsupp.single i (1 : ℝ))=1:=by
  simp [posEta]
lemma pb {v : I →₀ ℝ} (hv : IsPosVec v) : 0 < posEta v:=by
  obtain ⟨h0,hge⟩:=hv;have hne : v.support.Nonempty:=Finsupp.support_nonempty_iff.mpr h0;obtain ⟨i,hi⟩:=hne;have hvi : 0 < v i:=lt_of_le_of_ne (hge i) (Ne.symm (Finsupp.mem_support_iff.mp hi));rw [posEta,Finsupp.lsum_apply,Finsupp.sum]
  calc (0 : ℝ) < v i:=hvi
    _ ≤ ∑ j ∈ v.support,v j :=
      Finset.single_le_sum (fun j _=>hge j) hi
def pm {x y : W} (hxy : BruhatLE cs x y) :
    Submodule ℝ (Interval cs x y → (I →₀ ℝ)) where
  carrier:={φ | φ ⟨x,p7 cs x,hxy⟩=0 ∧
    ∀ (u v : Interval cs x y) (t : W),cs.IsReflection t → v.val=u.val*t →
      cs.length v.val=cs.length u.val+1 →
      ∃ c : ℝ,φ v - φ u=c • p0 cs t}
  add_mem':=by
    rintro φ ψ ⟨hφx,hφe⟩ ⟨hψx,hψe⟩;refine ⟨by simp [hφx,hψx],fun u v t ht huv hlen=>?_⟩
    obtain ⟨c₁,hc₁⟩:=hφe u v t ht huv hlen;obtain ⟨c₂,hc₂⟩:=hψe u v t ht huv hlen;refine ⟨c₁+c₂,?_⟩;simp only [Pi.add_apply,add_smul]
    calc (φ v+ψ v) - (φ u+ψ u)=(φ v - φ u)+(ψ v - ψ u):=by abel
      _=c₁ • p0 cs t+c₂ • p0 cs t:=by rw [hc₁,hc₂]
  zero_mem':=⟨rfl,fun _ _ _ _ _ _=>⟨0,by simp⟩⟩
  smul_mem':=by
    rintro r φ ⟨hφx,hφe⟩;refine ⟨by simp [hφx],fun u v t ht huv hlen=>?_⟩
    obtain ⟨c,hc⟩:=hφe u v t ht huv hlen;refine ⟨r*c,?_⟩;simp only [Pi.smul_apply,mul_smul,← smul_sub,hc]
lemma qu {x y : W} (hxy : BruhatLE cs x y)
    (u v : Interval cs x y) (hcov : p3 cs u.val v.val) (φ : pm cs hxy) :
    ∃ c : ℝ,φ.val v - φ.val u=c • p0 cs (u.val⁻¹*v.val):=by
  obtain ⟨t,ht,hv,_⟩:=(pl cs u.val v.val).mp hcov;have hteq : u.val⁻¹*v.val=t:=by rw [hv,inv_mul_cancel_left]
  rw [hteq];exact φ.2.2 u v t ht hv hcov.2
noncomputable def pk {x y : W} (hxy : BruhatLE cs x y)
    (u v : Interval cs x y) (hcov : p3 cs u.val v.val) :
    pm cs hxy →ₗ[ℝ] ℝ:=by
  have hne : p0 cs (u.val⁻¹*v.val)≠0:=by
    obtain ⟨t,ht,hv,_⟩:=(pl cs u.val v.val).mp hcov;have hteq : u.val⁻¹*v.val=t:=by rw [hv,inv_mul_cancel_left]
    rw [hteq];exact (p6 cs ht).1.1
  exact
    { toFun:=fun φ=>(qu cs hxy u v hcov φ).choose
      map_add':=fun φ ψ=>by
        apply smul_left_injective ℝ hne;dsimp only;have h1:=(qu cs hxy u v hcov (φ+ψ)).choose_spec;have h2:=(qu cs hxy u v hcov φ).choose_spec;have h3:=(qu cs hxy u v hcov ψ).choose_spec;rw [← h1,add_smul,← h2,← h3];change (φ.val v+ψ.val v) - (φ.val u+ψ.val u)=(φ.val v - φ.val u)+(ψ.val v - ψ.val u);abel
      map_smul':=fun r φ=>by
        apply smul_left_injective ℝ hne;dsimp only;have h1:=(qu cs hxy u v hcov (r • φ)).choose_spec;have h2:=(qu cs hxy u v hcov φ).choose_spec;rw [← h1,RingHom.id_apply,smul_eq_mul,mul_smul,← h2]
        exact (smul_sub r (φ.val v) (φ.val u)).symm }
lemma q9 {x y : W} (hxy : BruhatLE cs x y)
    (u v : Interval cs x y) (hcov : p3 cs u.val v.val) (φ : pm cs hxy) :
    φ.val v - φ.val u=pk cs hxy u v hcov φ • p0 cs (u.val⁻¹*v.val) :=
  (qu cs hxy u v hcov φ).choose_spec
lemma zv {x y : W} (hxy : BruhatLE cs x y)
    (u v : Interval cs x y) (hcov : p3 cs u.val v.val) (φ : pm cs hxy)
    {c : ℝ} (hc : φ.val v - φ.val u=c • p0 cs (u.val⁻¹*v.val)) :
    pk cs hxy u v hcov φ=c:=by
  obtain ⟨t,ht,hv,_⟩:=(pl cs u.val v.val).mp hcov;have hteq : u.val⁻¹*v.val=t:=by rw [hv,inv_mul_cancel_left]
  have hne : p0 cs (u.val⁻¹*v.val)≠0:=by rw [hteq];exact (p6 cs ht).1.1
  exact smul_left_injective ℝ hne ((q9 cs hxy u v hcov φ).symm.trans hc)
def rn {x y : W} (hxy : BruhatLE cs x y) (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) :
    pm cs hxy :=
  ⟨fun w=>qc cs ζ w.val - qc cs ζ x,by
    refine ⟨sub_self _,fun u v t ht huv _=>?_⟩;refine ⟨ζ (p1 cs u.val (p0 cs t)),?_⟩;rw [sub_sub_sub_cancel_right,huv]
    exact w5 cs ζ u.val ht⟩
lemma qk {x y : W} (hxy : BruhatLE cs x y) (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ)
    (u v : Interval cs x y) (hcov : p3 cs u.val v.val) :
    pk cs hxy u v hcov (rn cs hxy ζ) =
      ζ (p1 cs u.val (p0 cs (u.val⁻¹*v.val))):=by
  obtain ⟨t,ht,hv,_⟩:=(pl cs u.val v.val).mp hcov;have hteq : u.val⁻¹*v.val=t:=by rw [hv,inv_mul_cancel_left]
  apply zv;change (qc cs ζ v.val - qc cs ζ x) - (qc cs ζ u.val - qc cs ζ x)=_;rw [sub_sub_sub_cancel_right,hteq,hv];exact w5 cs ζ u.val ht
lemma j6 {x y : W} (hxy : BruhatLE cs x y)
    (u v : Interval cs x y) (hcov : p3 cs u.val v.val) :
    0 < pk cs hxy u v hcov (rn cs hxy posEta):=by
  rw [qk];obtain ⟨t,ht,hv,hlen⟩:=(pl cs u.val v.val).mp hcov;have hteq : u.val⁻¹*v.val=t:=by rw [hv,inv_mul_cancel_left]
  rw [hteq];apply pb;rcases pg cs u.val ht with hpos | hneg
  · exact hpos
  · exfalso
    have hlt:=(q2 cs u.val ht).mpr hneg;rw [← hv] at hlt;omega
lemma pq {t₁ t₂ : W} (h₁ : cs.IsReflection t₁)
    (h₂ : cs.IsReflection t₂) (hne : t₁≠t₂) {c₁ c₂ : ℝ}
    (h : c₁ • p0 cs t₁+c₂ • p0 cs t₂=0) : c₁=0∧c₂=0:=by
  have hα₁:=p6 cs h₁;have hα₂:=p6 cs h₂;by_cases hc₁ : c₁=0
  · subst hc₁
    simp only [zero_smul,zero_add] at h;exact ⟨rfl,(smul_eq_zero.mp h).resolve_right hα₂.1.1⟩
  · exfalso
    have heq : p0 cs t₁=(-c₂ / c₁) • p0 cs t₂:=by
      have hsub : c₁ • p0 cs t₁=(-c₂) • p0 cs t₂:=by
        rw [neg_smul,eq_neg_iff_add_eq_zero];exact h
      calc p0 cs t₁=c₁⁻¹ • (c₁ • p0 cs t₁):=by rw [inv_smul_smul₀ hc₁]
        _=c₁⁻¹ • ((-c₂) • p0 cs t₂):=by rw [hsub]
        _=(-c₂ / c₁) • p0 cs t₂:=by rw [smul_smul];congr 1;ring
    have hsq : (-c₂ / c₁) ^ 2=1:=by
      have hB:=hα₁.2.1;rw [heq,ph,po,hα₂.2.1] at hB;nlinarith
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · rw [hpos,one_smul] at heq
      exact hne (zq cs h₁ h₂ heq)
    · rw [hneg,neg_one_smul] at heq
      have hneg_pos : IsPosVec (-p0 cs t₂):=by rw [← heq];exact hα₁.1
      exact hα₂.1.not_neg hneg_pos
lemma wi {x y : W} (hxy : BruhatLE cs x y) (φ : pm cs hxy)
    {u a b v : Interval cs x y}
    (hua : p3 cs u.val a.val) (hav : p3 cs a.val v.val)
    (hub : p3 cs u.val b.val) (hbv : p3 cs b.val v.val)
    (h1 : φ.val a=φ.val u) (h2 : φ.val v=φ.val a) :
    φ.val b=φ.val u:=by
  have hvu : φ.val v - φ.val u=0:=by rw [h2,h1,sub_self]
  obtain ⟨t₃,ht₃,hb_eq,_⟩:=(pl cs u.val b.val).mp hub;obtain ⟨t₄,ht₄,hv_eq,_⟩:=(pl cs b.val v.val).mp hbv;have ht₃_eq : u.val⁻¹*b.val=t₃:=by rw [hb_eq,inv_mul_cancel_left]
  have ht₄_eq : b.val⁻¹*v.val=t₄:=by rw [hv_eq,inv_mul_cancel_left]
  have ht_ne : t₃≠t₄:=by
    intro heq;subst heq;have hvu_eq : v.val=u.val:=by rw [hv_eq,hb_eq,mul_assoc,ht₃.mul_self,mul_one]
    have hlen : cs.length v.val=cs.length u.val+2:=by have:=hua.2;have:=hav.2;omega
    rw [hvu_eq] at hlen;omega
  have hsum : pk cs hxy u b hub φ • p0 cs t₃ +
      pk cs hxy b v hbv φ • p0 cs t₄=0:=by
    rw [← ht₃_eq,← ht₄_eq,← q9,← q9]
    calc (φ.val b - φ.val u)+(φ.val v - φ.val b)=φ.val v - φ.val u:=by abel
      _=0:=hvu
  have hzero:=(pq cs ht₃ ht₄ ht_ne hsum).1;have hbu:=q9 cs hxy u b hub φ;rw [ht₃_eq,hzero,zero_smul] at hbu;exact sub_eq_zero.mp hbu
structure MaxChain (x y : W) (n : ℕ) where
  pts : Fin (n+1) → W
  bot : pts 0=x
  top : pts ⟨n,Nat.lt_succ_self n⟩=y
  cov : ∀ k : Fin n,p3 cs (pts k.castSucc) (pts k.succ)
lemma MaxChain.mem_interval {x y : W} {n : ℕ} (C : MaxChain cs x y n) (k : Fin (n+1)) :
    BruhatLE cs x (C.pts k)∧BruhatLE cs (C.pts k) y:=by
  have hle : ∀ {a b : Fin (n+1)},a ≤ b → BruhatLE cs (C.pts a) (C.pts b):=by
    intro a b hab;obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hab
    induction d generalizing a with
    | zero =>
      have : a=b:=Fin.ext (by omega)
      subst this;exact p7 cs _
    | succ d ih =>
      have ha1 : a.val+1 < n+1:=by omega
      have hcov:=C.cov ⟨a.val,by omega⟩
      have hnext : BruhatLE cs (C.pts ⟨a.val+1,ha1⟩) (C.pts b) :=
        ih (a:=⟨a.val+1,ha1⟩) (by change a.val+1 ≤ b.val;omega) (by change b.val=a.val+1+d;omega)
      exact p2 cs hcov.1 hnext
  have hbot : BruhatLE cs x (C.pts k):=by
    have h:=hle (Fin.zero_le k);rwa [C.bot] at h
  have htop : BruhatLE cs (C.pts k) y:=by
    have h:=hle (Fin.le_last k);have hlast : Fin.last n=⟨n,Nat.lt_succ_self n⟩:=rfl;rw [hlast,C.top] at h;exact h
  exact ⟨hbot,htop⟩
lemma MaxChain.length_pts {x y : W} {n : ℕ} (C : MaxChain cs x y n) (k : Fin (n+1)) :
    cs.length (C.pts k)=cs.length x+k.val:=by
  rcases k with ⟨k,hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0,hk⟩ : Fin (n+1))=0:=rfl;rw [h0,C.bot];simp
  | succ k ih =>
    have hcov:=C.cov ⟨k,by omega⟩
    have hih:=ih (by omega)
    have h2:=hcov.2;have hcs : (⟨k,by omega⟩ : Fin n).castSucc=⟨k,by omega⟩:=rfl
    have hsc : (⟨k,by omega⟩ : Fin n).succ=⟨k+1,hk⟩:=rfl
    rw [hcs,hsc] at h2;dsimp at hih ⊢;omega
lemma MaxChain.ext {x y : W} {n : ℕ} {C₁ C₂ : MaxChain cs x y n}
    (h : ∀ k,C₁.pts k=C₂.pts k) : C₁=C₂:=by
  cases C₁;cases C₂;congr;ext k;exact h k
lemma q4 {x y : W} (hxy : BruhatLE cs x y) :
    Nonempty (MaxChain cs x y (cs.length y - cs.length x)):=by
  generalize hn : cs.length y - cs.length x=n
  induction n generalizing x y with
  | zero =>
    have hle:=pa cs hxy;have heq : x=y:=p9 cs hxy (by omega)
    subst heq;exact ⟨⟨fun _=>x,rfl,rfl,fun k=>Fin.elim0 k⟩⟩
  | succ n ih =>
    have hne : x≠y:=by intro h;subst h;omega
    obtain ⟨w,hxw,hwy⟩:=qf cs hxy hne;have hw_len : cs.length w - cs.length x=n:=by
      have:=pa cs hxw;have:=hwy.2;omega
    obtain ⟨C⟩:=ih hxw hw_len;refine ⟨⟨fun k=>if h : k.val ≤ n then C.pts ⟨k.val,by omega⟩ else y,?_,?_,?_⟩⟩
    · simp [C.bot]
    · simp
    · intro k
      by_cases hk : k.val < n
      · have h1 : k.val ≤ n:=by omega
        have h2 : k.val+1 ≤ n:=by omega
        simpa [Fin.castSucc,Fin.succ,h1,h2] using C.cov ⟨k.val,hk⟩
      · have hkeq : k.val=n:=by omega
        have h1 : k.val ≤ n:=by omega
        have h2 : ¬ (k.val+1 ≤ n):=by omega
        have hpt : C.pts ⟨k.val,by omega⟩=w:=by
          have : (⟨k.val,by omega⟩ : Fin (n+1))=⟨n,Nat.lt_succ_self n⟩:=Fin.ext hkeq
          rw [this,C.top]
        simpa [Fin.castSucc,Fin.succ,h1,h2,hpt] using hwy
def MaxChain.append {x w y : W} {n₁ n₂ : ℕ}
    (C₁ : MaxChain cs x w n₁) (C₂ : MaxChain cs w y n₂) :
    MaxChain cs x y (n₁+n₂) where
  pts k:=if h : k.val ≤ n₁ then C₁.pts ⟨k.val,by omega⟩ else C₂.pts ⟨k.val - n₁,by omega⟩
  bot:=by simp [C₁.bot]
  top:=by
    by_cases h : n₁+n₂ ≤ n₁
    · have hn₂ : n₂=0:=by omega
      subst hn₂;simp only [add_zero,le_refl,↓reduceDIte];have hwy : w=y:=C₂.bot.symm.trans C₂.top;rw [C₁.top,hwy]
    · simp only [h,↓reduceDIte,Nat.add_sub_cancel_left]
      exact C₂.top
  cov k:=by
    by_cases h1 : k.val < n₁
    · have ha : k.val ≤ n₁:=by omega
      have hb : k.val+1 ≤ n₁:=by omega
      simpa [Fin.castSucc,Fin.succ,ha,hb] using C₁.cov ⟨k.val,h1⟩
    · by_cases h2 : k.val=n₁
      · have ha : k.val ≤ n₁:=by omega
        have hb : ¬ (k.val+1 ≤ n₁):=by omega
        have hpt1 : C₁.pts ⟨k.val,by omega⟩=w:=by
          have : (⟨k.val,by omega⟩ : Fin (n₁+1))=⟨n₁,Nat.lt_succ_self n₁⟩:=Fin.ext h2
          rw [this,C₁.top]
        have hcov0:=C₂.cov ⟨0,by omega⟩
        have hcs0 : (⟨0,by omega⟩ : Fin n₂).castSucc=0:=rfl
        rw [hcs0,C₂.bot] at hcov0;have hpt2 : (⟨k.val+1 - n₁,by omega⟩ : Fin (n₂+1))=(⟨0,by omega⟩ : Fin n₂).succ:=by
          ext;simp [h2]
        simpa [Fin.castSucc,Fin.succ,ha,hb,hpt1,hpt2] using hcov0
      · have ha : ¬ (k.val ≤ n₁):=by omega
        have hb : ¬ (k.val+1 ≤ n₁):=by omega
        have hcov:=C₂.cov ⟨k.val - n₁,by omega⟩
        have hcs : (⟨k.val - n₁,by omega⟩ : Fin n₂).castSucc=⟨k.val - n₁,by omega⟩:=rfl
        have hsc : (⟨k.val - n₁,by omega⟩ : Fin n₂).succ=⟨k.val+1 - n₁,by omega⟩:=by
          ext;simp;omega
        rw [hcs,hsc] at hcov;simpa [Fin.castSucc,Fin.succ,ha,hb] using hcov
def q7 {x y : W} {n : ℕ} (C₁ C₂ : MaxChain cs x y n) : Prop :=
  ∃ k : Fin (n+1),∀ j : Fin (n+1),j≠k → C₁.pts j=C₂.pts j
lemma wu {x y : W} {n : ℕ} {C₁ C₂ : MaxChain cs x y n}
    (h : q7 cs C₁ C₂) : q7 cs C₂ C₁:=by
  obtain ⟨k,hk⟩:=h;exact ⟨k,fun j hj=>(hk j hj).symm⟩
lemma r3 {x y : W} {n : ℕ} {C₁ C₂ : MaxChain cs x y n}
    (h : Relation.ReflTransGen (q7 cs) C₁ C₂) :
    Relation.ReflTransGen (q7 cs) C₂ C₁:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hstep ih=>exact Relation.ReflTransGen.head (wu cs hstep) ih
lemma zn {x y : W} (hxy : BruhatLE cs x y)
    (φ : pm cs hxy) {n : ℕ} {C₁ C₂ : MaxChain cs x y n}
    (hflip : q7 cs C₁ C₂)
    (hzero : ∀ j : Fin (n+1),φ.val ⟨C₁.pts j,C₁.mem_interval cs j⟩=0) :
    ∀ j : Fin (n+1),φ.val ⟨C₂.pts j,C₂.mem_interval cs j⟩=0:=by
  obtain ⟨k,hk⟩:=hflip;intro j;by_cases hjk : j=k
  · subst hjk
    by_cases hk0 : j.val=0
    · have hpt : C₂.pts j=x:=by
        have : j=0:=Fin.ext hk0;rw [this,C₂.bot]
      have hsub : (⟨C₂.pts j,C₂.mem_interval cs j⟩ : Interval cs x y) =
          ⟨x,p7 cs x,hxy⟩:=Subtype.ext hpt
      rw [hsub];exact φ.2.1
    · by_cases hkn : j.val=n
      · have hpt : C₂.pts j=C₁.pts j:=by
          have : j=⟨n,Nat.lt_succ_self n⟩:=Fin.ext hkn;rw [this,C₂.top,C₁.top]
        have hsub : (⟨C₂.pts j,C₂.mem_interval cs j⟩ : Interval cs x y) =
            ⟨C₁.pts j,C₁.mem_interval cs j⟩:=Subtype.ext hpt
        rw [hsub];exact hzero j
      ·
        let jp : Fin (n+1):=⟨j.val - 1,by omega⟩
        let js : Fin (n+1):=⟨j.val+1,by omega⟩
        have hjp_ne : jp≠j:=by intro h;have:=congrArg Fin.val h;dsimp [jp] at this;omega
        have hjs_ne : js≠j:=by intro h;have:=congrArg Fin.val h;dsimp [js] at this;omega
        have hjp_eq : C₁.pts jp=C₂.pts jp:=hk jp hjp_ne;have hjs_eq : C₁.pts js=C₂.pts js:=hk js hjs_ne
        let u : Interval cs x y:=⟨C₁.pts jp,C₁.mem_interval cs jp⟩
        let a : Interval cs x y:=⟨C₁.pts j,C₁.mem_interval cs j⟩
        let b : Interval cs x y:=⟨C₂.pts j,C₂.mem_interval cs j⟩
        let v : Interval cs x y:=⟨C₁.pts js,C₁.mem_interval cs js⟩
        have hjp_cs : (⟨j.val - 1,by omega⟩ : Fin n).castSucc=jp:=Fin.ext rfl
        have hjp_sc : (⟨j.val - 1,by omega⟩ : Fin n).succ=j:=Fin.ext (by simp;omega)
        have hj_cs : (⟨j.val,by omega⟩ : Fin n).castSucc=j:=Fin.ext rfl
        have hj_sc : (⟨j.val,by omega⟩ : Fin n).succ=js:=Fin.ext rfl
        have hua : p3 cs u.val a.val:=by
          have:=C₁.cov ⟨j.val - 1,by omega⟩;rwa [hjp_cs,hjp_sc] at this
        have hav : p3 cs a.val v.val:=by
          have:=C₁.cov ⟨j.val,by omega⟩;rwa [hj_cs,hj_sc] at this
        have hub : p3 cs u.val b.val:=by
          have:=C₂.cov ⟨j.val - 1,by omega⟩;rw [hjp_cs,hjp_sc] at this
          dsimp [u,b];rwa [hjp_eq]
        have hbv : p3 cs b.val v.val:=by
          have:=C₂.cov ⟨j.val,by omega⟩;rw [hj_cs,hj_sc] at this
          dsimp [b,v];rwa [hjs_eq]
        have h1 : φ.val a=φ.val u:=by rw [hzero j,hzero jp]
        have h2 : φ.val v=φ.val a:=by rw [hzero js,hzero j]
        have hbu:=wi cs hxy φ hua hav hub hbv h1 h2;rw [hbu];exact hzero jp
  · have hsub : (⟨C₂.pts j,C₂.mem_interval cs j⟩ : Interval cs x y) =
        ⟨C₁.pts j,C₁.mem_interval cs j⟩:=Subtype.ext (hk j hjk).symm
    rw [hsub];exact hzero j
def MaxChain.snoc {x w y : W} {n : ℕ} (C : MaxChain cs x w n) (hwy : p3 cs w y) :
    MaxChain cs x y (n+1) where
  pts k:=if h : k.val ≤ n then C.pts ⟨k.val,by omega⟩ else y
  bot:=by simp [C.bot]
  top:=by simp
  cov k:=by
    by_cases hk : k.val < n
    · have h1 : k.val ≤ n:=by omega
      have h2 : k.val+1 ≤ n:=by omega
      simpa [Fin.castSucc,Fin.succ,h1,h2] using C.cov ⟨k.val,hk⟩
    · have hkeq : k.val=n:=by omega
      have h1 : k.val ≤ n:=by omega
      have h2 : ¬ (k.val+1 ≤ n):=by omega
      have hpt : C.pts ⟨k.val,by omega⟩=w:=by
        have : (⟨k.val,by omega⟩ : Fin (n+1))=⟨n,Nat.lt_succ_self n⟩:=Fin.ext hkeq
        rw [this,C.top]
      simpa [Fin.castSucc,Fin.succ,h1,h2,hpt] using hwy
lemma w0 {x w y : W} {n : ℕ} (hwy : p3 cs w y)
    {C₁ C₂ : MaxChain cs x w n}
    (h : Relation.ReflTransGen (q7 cs) C₁ C₂) :
    Relation.ReflTransGen (q7 cs) (C₁.snoc cs hwy) (C₂.snoc cs hwy):=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    apply Relation.ReflTransGen.tail ih;obtain ⟨k,hk⟩:=hstep;refine ⟨k.castSucc,fun j hj=>?_⟩;dsimp [MaxChain.snoc]
    split_ifs with h1
    · refine hk ⟨j.val,by omega⟩ fun heq=>hj ?_
      exact Fin.ext (by have:=congrArg Fin.val heq;simpa using this)
    · rfl
lemma q0 {x y : W} {n : ℕ} {i : I}
    (hys : cs.length (y*cs.simple i) < cs.length y)
    (C : MaxChain cs x y (n+1))
    (hex : ∃ m : Fin (n+2),cs.length (C.pts m) < cs.length (C.pts m*cs.simple i)) :
    ∃ C' : MaxChain cs x y (n+1),
      Relation.ReflTransGen (q7 cs) C C' ∧
      C'.pts ⟨n,by omega⟩=y*cs.simple i:=by
  classical
  have hmax : ∀ d : ℕ,∀ C : MaxChain cs x y (n+1),
      ∀ m : Fin (n+2),cs.length (C.pts m) < cs.length (C.pts m*cs.simple i) →
      (∀ j : Fin (n+2),m < j → cs.length (C.pts j*cs.simple i) < cs.length (C.pts j)) →
      n - m.val ≤ d →
      ∃ C' : MaxChain cs x y (n+1),
        Relation.ReflTransGen (q7 cs) C C' ∧
        C'.pts ⟨n,by omega⟩=y*cs.simple i:=by
    intro d
    induction d with
    | zero =>
      intro C m hm _ hd;have hm_lt : m.val < n+1:=by
        by_contra hge;have hmeq : m=⟨n+1,Nat.lt_succ_self (n+1)⟩:=Fin.ext (by have:=m.isLt;dsimp;omega)
        rw [hmeq,C.top] at hm;omega
      have hmeq : m=⟨n,by omega⟩:=Fin.ext (by dsimp;omega)
      rw [hmeq] at hm;have hcov:=C.cov ⟨n,Nat.lt_succ_self n⟩;have hcs : (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)).castSucc=⟨n,by omega⟩:=rfl
      have htop : C.pts (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)).succ=y:=C.top;rw [hcs,htop] at hcov;have hle:=(p8 cs hcov.1 hys hm).1;have hys_len : cs.length (y*cs.simple i)+1=cs.length y:=by
        rcases cs.length_mul_simple y i with h1 | h1 <;> omega
      have heq : C.pts ⟨n,by omega⟩=y*cs.simple i :=
        p9 cs hle (by have:=hcov.2;omega)
      exact ⟨C,Relation.ReflTransGen.refl,heq⟩
    | succ d ih =>
      intro C m hm hgt hd;by_cases hmn : m.val=n
      · exact ih C m hm hgt (by omega)
      · have hm_lt : m.val < n:=by
          have : m.val < n+1:=by
            by_contra hge;have hmeq : m=⟨n+1,Nat.lt_succ_self (n+1)⟩:=Fin.ext (by have:=m.isLt;dsimp;omega)
            rw [hmeq,C.top] at hm;omega
          omega
        let m1 : Fin (n+2):=⟨m.val+1,by omega⟩
        let m2 : Fin (n+2):=⟨m.val+2,by omega⟩
        have hm1_desc : cs.length (C.pts m1*cs.simple i) < cs.length (C.pts m1) :=
          hgt m1 (by show m.val < m.val+1;omega)
        have hm2_desc : cs.length (C.pts m2*cs.simple i) < cs.length (C.pts m2) :=
          hgt m2 (by show m.val < m.val+2;omega)
        have hcov1 : p3 cs (C.pts m) (C.pts m1):=C.cov ⟨m.val,by omega⟩
        have hcov2 : p3 cs (C.pts m1) (C.pts m2):=C.cov ⟨m.val+1,by omega⟩
        have hm2s_len : cs.length (C.pts m2*cs.simple i)+1=cs.length (C.pts m2):=by
          rcases cs.length_mul_simple (C.pts m2) i with h1 | h1 <;> omega
        have hnew_cov1 : p3 cs (C.pts m) (C.pts m2*cs.simple i):=by
          refine ⟨(p8 cs (p2 cs hcov1.1 hcov2.1) hm2_desc hm).1,?_⟩;have:=hcov1.2;have:=hcov2.2;omega
        have hnew_cov2 : p3 cs (C.pts m2*cs.simple i) (C.pts m2):=by
          have h:=rh cs (w:=C.pts m2*cs.simple i) (i:=i)
            (by rw [cs.simple_mul_simple_cancel_right];exact hm2_desc)
          rwa [cs.simple_mul_simple_cancel_right] at h
        let C1 : MaxChain cs x y (n+1) :=
          { pts:=fun j=>if j=m1 then C.pts m2*cs.simple i else C.pts j
            bot:=by
              have h0 : (0 : Fin (n+2))≠m1:=by
                intro h;have:=congrArg Fin.val h;dsimp [m1] at this;omega
              simp [h0,C.bot]
            top:=by
              have ht : (⟨n+1,Nat.lt_succ_self (n+1)⟩ : Fin (n+2))≠m1:=by
                intro h;have:=congrArg Fin.val h;dsimp [m1] at this;omega
              simp [ht,C.top]
            cov:=fun k=>by
              by_cases hk1 : k.castSucc=m1
              · have hk2 : k.succ≠m1:=by
                  intro h;have:=congrArg Fin.val hk1;have:=congrArg Fin.val h;simp only [Fin.val_castSucc,Fin.val_succ] at *;omega
                have hks : k.succ=m2:=by
                  ext;have:=congrArg Fin.val hk1;dsimp [m1,m2] at *;omega
                simp only [hk1,hk2,↓reduceIte];rw [hks];exact hnew_cov2
              · by_cases hk2 : k.succ=m1
                · have hkc : k.castSucc=m:=by
                    ext;have:=congrArg Fin.val hk2;dsimp [m1] at *;omega
                  simp only [hk1,hk2,↓reduceIte];rw [hkc];exact hnew_cov1
                · simp only [hk1,hk2,↓reduceIte];exact C.cov k }
        have hflip : q7 cs C C1:=⟨m1,fun j hj=>by simp [C1,hj]⟩
        have hm1_asc : cs.length (C1.pts m1) < cs.length (C1.pts m1*cs.simple i):=by
          simp only [C1,↓reduceIte,cs.simple_mul_simple_cancel_right];exact hm2_desc
        have hgt1 : ∀ j : Fin (n+2),m1 < j →
            cs.length (C1.pts j*cs.simple i) < cs.length (C1.pts j):=by
          intro j hj;have hne : j≠m1:=ne_of_gt hj;simp only [C1,hne,↓reduceIte];exact hgt j (lt_trans (by show m.val < m.val+1;omega) hj)
        obtain ⟨C',hpath,hpen⟩:=ih C1 m1 hm1_asc hgt1 (by dsimp [m1];omega)
        exact ⟨C',Relation.ReflTransGen.head hflip hpath,hpen⟩
  let S : Finset (Fin (n+2)) :=
    Finset.univ.filter fun m=>cs.length (C.pts m) < cs.length (C.pts m*cs.simple i)
  have hS : S.Nonempty:=by
    obtain ⟨m,hm⟩:=hex;exact ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ m,hm⟩⟩
  let m:=S.max' hS
  have hm : cs.length (C.pts m) < cs.length (C.pts m*cs.simple i) :=
    (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hgt : ∀ j : Fin (n+2),m < j →
      cs.length (C.pts j*cs.simple i) < cs.length (C.pts j):=by
    intro j hj;have hnot : ¬ (cs.length (C.pts j) < cs.length (C.pts j*cs.simple i)):=by
      intro hlt;have hjS : j ∈ S:=Finset.mem_filter.mpr ⟨Finset.mem_univ j,hlt⟩;exact not_le_of_gt hj (S.le_max' j hjS)
    rcases cs.length_mul_simple (C.pts j) i with h1 | h1 <;> omega
  exact hmax (n - m.val) C m hm hgt le_rfl
theorem zb {x y : W} {n : ℕ} (C₁ C₂ : MaxChain cs x y n) :
    Relation.ReflTransGen (q7 cs) C₁ C₂:=by
  induction hlen : cs.length y using Nat.strong_induction_on generalizing x y n with
  | h L ih =>
    cases n with
    | zero =>
      have heq : C₁=C₂:=by
        apply MaxChain.ext;intro k;have hk : k=0:=Fin.ext (by omega)
        rw [hk,C₁.bot,C₂.bot]
      rw [heq]
    | succ n =>
      have hy_ne : y≠1:=by
        intro h1;subst h1;have:=C₁.length_pts cs ⟨n+1,Nat.lt_succ_self (n+1)⟩;rw [C₁.top] at this;simp at this
      obtain ⟨i,hi⟩:=cs.exists_rightDescent_of_ne_one hy_ne;have hys : cs.length (y*cs.simple i) < cs.length y:=by
        rw [CoxeterSystem.IsRightDescent] at hi;exact hi
      have hys_cov : p3 cs (y*cs.simple i) y:=by
        have h:=rh cs (w:=y*cs.simple i) (i:=i)
          (by rw [cs.simple_mul_simple_cancel_right];exact hys)
        rwa [cs.simple_mul_simple_cancel_right] at h
      have hconn_ys : ∀ D₁ D₂ : MaxChain cs x y (n+1),
          D₁.pts ⟨n,by omega⟩=y*cs.simple i →
          D₂.pts ⟨n,by omega⟩=y*cs.simple i →
          Relation.ReflTransGen (q7 cs) D₁ D₂:=by
        intro D₁ D₂ hD₁ hD₂
        let E₁ : MaxChain cs x (y*cs.simple i) n :=
          { pts:=fun k=>D₁.pts k.castSucc
            bot:=D₁.bot
            top:=hD₁
            cov:=fun k=>D₁.cov k.castSucc }
        let E₂ : MaxChain cs x (y*cs.simple i) n :=
          { pts:=fun k=>D₂.pts k.castSucc
            bot:=D₂.bot
            top:=hD₂
            cov:=fun k=>D₂.cov k.castSucc }
        have hE:=ih (cs.length (y*cs.simple i)) (by omega) E₁ E₂ rfl
        have hsnoc:=w0 cs hys_cov hE;have hD₁_eq : E₁.snoc cs hys_cov=D₁:=by
          apply MaxChain.ext;intro k;dsimp [MaxChain.snoc,E₁]
          split_ifs with h
          · rfl
          · have hk : k=⟨n+1,Nat.lt_succ_self (n+1)⟩:=Fin.ext (by have:=k.isLt;dsimp;omega)
            rw [hk,D₁.top]
        have hD₂_eq : E₂.snoc cs hys_cov=D₂:=by
          apply MaxChain.ext;intro k;dsimp [MaxChain.snoc,E₂]
          split_ifs with h
          · rfl
          · have hk : k=⟨n+1,Nat.lt_succ_self (n+1)⟩:=Fin.ext (by have:=k.isLt;dsimp;omega)
            rw [hk,D₂.top]
        rwa [hD₁_eq,hD₂_eq] at hsnoc
      by_cases hx : cs.length x < cs.length (x*cs.simple i)
      ·
        obtain ⟨C₁',h1,hp1⟩:=q0 cs hys C₁
          ⟨0,by rw [C₁.bot];exact hx⟩
        obtain ⟨C₂',h2,hp2⟩:=q0 cs hys C₂
          ⟨0,by rw [C₂.bot];exact hx⟩
        exact h1.trans ((hconn_ys C₁' C₂' hp1 hp2).trans (r3 cs h2))
      ·
        have hxs : cs.length (x*cs.simple i) < cs.length x:=by
          rcases cs.length_mul_simple x i with h1 | h1 <;> omega
        let hmul_chain : ∀ C : MaxChain cs x y (n+1),
            (∀ j : Fin (n+2),cs.length (C.pts j*cs.simple i) < cs.length (C.pts j)) →
            MaxChain cs (x*cs.simple i) (y*cs.simple i) (n+1):=fun C hall =>
          { pts:=fun k=>C.pts k*cs.simple i
            bot:=by rw [C.bot]
            top:=by rw [C.top]
            cov:=fun k=>by
              have hcov:=C.cov k;have h1:=hall k.castSucc;have h2:=hall k.succ;have h1_len : cs.length (C.pts k.castSucc*cs.simple i)+1=cs.length (C.pts k.castSucc):=by
                rcases cs.length_mul_simple (C.pts k.castSucc) i with ha | ha <;> omega
              have h2_len : cs.length (C.pts k.succ*cs.simple i)+1=cs.length (C.pts k.succ):=by
                rcases cs.length_mul_simple (C.pts k.succ) i with ha | ha <;> omega
              have h1_lt : cs.length (C.pts k.castSucc*cs.simple i) <
                  cs.length (C.pts k.castSucc*cs.simple i*cs.simple i):=by
                rw [cs.simple_mul_simple_cancel_right];exact h1
              have hle1 : BruhatLE cs (C.pts k.castSucc*cs.simple i) (C.pts k.succ) :=
                p2 cs (by
                  have h:=pc cs h1_lt
                  rwa [cs.simple_mul_simple_cancel_right] at h) hcov.1
              exact ⟨(p8 cs hle1 h2 h1_lt).1,by have:=hcov.2;omega⟩ }
        have hlift_path : ∀ E₁ E₂ : MaxChain cs (x*cs.simple i) (y*cs.simple i) (n+1),
            Relation.ReflTransGen (q7 cs) E₁ E₂ →
            ∀ D₁ : MaxChain cs x y (n+1),
            (∀ j : Fin (n+2),D₁.pts j*cs.simple i=E₁.pts j) →
            (∀ j : Fin (n+2),cs.length (D₁.pts j*cs.simple i) < cs.length (D₁.pts j)) →
            (∃ D₂ : MaxChain cs x y (n+1),
              Relation.ReflTransGen (q7 cs) D₁ D₂ ∧
              (∀ j : Fin (n+2),D₂.pts j*cs.simple i=E₂.pts j) ∧
              (∀ j : Fin (n+2),cs.length (D₂.pts j*cs.simple i) < cs.length (D₂.pts j))) ∨
            (∃ D' : MaxChain cs x y (n+1),
              Relation.ReflTransGen (q7 cs) D₁ D' ∧
              D'.pts ⟨n,by omega⟩=y*cs.simple i):=by
          intro E₁ E₂ hpath
          induction hpath with
          | refl =>
            intro D₁ hD₁ hdesc₁;exact Or.inl ⟨D₁,Relation.ReflTransGen.refl,hD₁,hdesc₁⟩
          | @tail Ea Eb _ hstep ihp =>
            intro D₁ hD₁ hdesc₁;rcases ihp D₁ hD₁ hdesc₁ with ⟨Da,hpatha,hDa,hdesca⟩ | hreach
            · obtain ⟨k,hk⟩:=hstep
              by_cases hkb : cs.length (Eb.pts k) < cs.length (Eb.pts k*cs.simple i)
              ·
                let Db : MaxChain cs x y (n+1) :=
                  { pts:=fun j=>if j=k then Eb.pts k*cs.simple i else Da.pts j
                    bot:=by
                      split_ifs with h0
                      · subst h0;rw [Eb.bot,cs.simple_mul_simple_cancel_right]
                      · exact Da.bot
                    top:=by
                      split_ifs with ht
                      · rw [← ht,Eb.top,cs.simple_mul_simple_cancel_right]
                      · exact Da.top
                    cov:=fun m=>by
                      have hm_cov:=Eb.cov m;have hpt_eq : ∀ j : Fin (n+2),
                          (if j=k then Eb.pts k*cs.simple i else Da.pts j)=Eb.pts j*cs.simple i:=by
                        intro j
                        split_ifs with hj
                        · subst hj;rfl
                        · rw [← hk j hj,← hDa j,cs.simple_mul_simple_cancel_right]
                      rw [hpt_eq m.castSucc,hpt_eq m.succ];have h1_asc : cs.length (Eb.pts m.castSucc) < cs.length (Eb.pts m.castSucc*cs.simple i):=by
                        by_cases hm1 : m.castSucc=k
                        · subst hm1;exact hkb
                        · rw [← hk m.castSucc hm1,← hDa m.castSucc,cs.simple_mul_simple_cancel_right]
                          exact hdesca m.castSucc
                      have h2_asc : cs.length (Eb.pts m.succ) < cs.length (Eb.pts m.succ*cs.simple i):=by
                        by_cases hm2 : m.succ=k
                        · subst hm2;exact hkb
                        · rw [← hk m.succ hm2,← hDa m.succ,cs.simple_mul_simple_cancel_right]
                          exact hdesca m.succ
                      have h1_len : cs.length (Eb.pts m.castSucc*cs.simple i)=cs.length (Eb.pts m.castSucc)+1:=by
                        rcases cs.length_mul_simple (Eb.pts m.castSucc) i with ha | ha <;> omega
                      have h2_len : cs.length (Eb.pts m.succ*cs.simple i)=cs.length (Eb.pts m.succ)+1:=by
                        rcases cs.length_mul_simple (Eb.pts m.succ) i with ha | ha <;> omega
                      have h2_desc : cs.length (Eb.pts m.succ*cs.simple i*cs.simple i) <
                          cs.length (Eb.pts m.succ*cs.simple i):=by
                        rw [cs.simple_mul_simple_cancel_right];exact h2_asc
                      have hle:=p2 cs hm_cov.1 (pc cs h2_asc)
                      exact ⟨(p8 cs hle h2_desc h1_asc).2,by have:=hm_cov.2;omega⟩ }
                have hflip : q7 cs Da Db:=⟨k,fun j hj=>by simp [Db,hj]⟩
                left
                refine ⟨Db,hpatha.tail hflip,fun j=>?_,fun j=>?_⟩
                · dsimp [Db];split_ifs with hj
                  · subst hj;rw [cs.simple_mul_simple_cancel_right]
                  · rw [hDa j,hk j hj]
                · dsimp [Db];split_ifs with hj
                  · subst hj;rw [cs.simple_mul_simple_cancel_right];exact hkb
                  · exact hdesca j
              ·
                have hk0 : k.val≠0:=by
                  intro h0;have : k=0:=Fin.ext h0;subst this;rw [Eb.bot,cs.simple_mul_simple_cancel_right] at hkb;exact hkb hxs
                have hkn : k.val≠n+1:=by
                  intro hn1;have : k=⟨n+1,Nat.lt_succ_self (n+1)⟩:=Fin.ext hn1;subst this;rw [Eb.top,cs.simple_mul_simple_cancel_right] at hkb;exact hkb hys
                have hkb_desc : cs.length (Eb.pts k*cs.simple i) < cs.length (Eb.pts k):=by
                  rcases cs.length_mul_simple (Eb.pts k) i with ha | ha <;> omega
                let kp : Fin (n+2):=⟨k.val - 1,by omega⟩
                let ks : Fin (n+2):=⟨k.val+1,by omega⟩
                have hkp_ne : kp≠k:=by intro h;have:=congrArg Fin.val h;dsimp [kp] at this;omega
                have hks_ne : ks≠k:=by intro h;have:=congrArg Fin.val h;dsimp [ks] at this;omega
                have hkp_asc : cs.length (Eb.pts kp) < cs.length (Eb.pts kp*cs.simple i):=by
                  rw [← hk kp hkp_ne,← hDa kp,cs.simple_mul_simple_cancel_right];exact hdesca kp
                have hkp_cs : (⟨k.val - 1,by omega⟩ : Fin (n+1)).castSucc=kp:=Fin.ext rfl
                have hkp_sc : (⟨k.val - 1,by omega⟩ : Fin (n+1)).succ=k :=
                  Fin.ext (by simp;omega)
                have hk_cs : (⟨k.val,by omega⟩ : Fin (n+1)).castSucc=k:=Fin.ext rfl
                have hk_sc : (⟨k.val,by omega⟩ : Fin (n+1)).succ=ks:=Fin.ext rfl
                have hcov_pk : p3 cs (Eb.pts kp) (Eb.pts k):=by
                  have:=Eb.cov ⟨k.val - 1,by omega⟩;rwa [hkp_cs,hkp_sc] at this
                have hcov_ks : p3 cs (Eb.pts k) (Eb.pts ks):=by
                  have:=Eb.cov ⟨k.val,by omega⟩;rwa [hk_cs,hk_sc] at this
                have hkp_eq : Da.pts kp=Eb.pts k:=by
                  have hle:=(p8 cs hcov_pk.1 hkb_desc hkp_asc).2;have hlen1 : cs.length (Eb.pts kp*cs.simple i)=cs.length (Eb.pts kp)+1:=by
                    rcases cs.length_mul_simple (Eb.pts kp) i with ha | ha <;> omega
                  have heq:=p9 cs hle (by have:=hcov_pk.2;omega)
                  rw [← hk kp hkp_ne,← hDa kp,cs.simple_mul_simple_cancel_right] at heq;exact heq
                have hnew_cov1 : p3 cs (Da.pts kp) (Da.pts ks*cs.simple i):=by
                  rw [hkp_eq,hDa ks,hk ks hks_ne];exact hcov_ks
                have hnew_cov2 : p3 cs (Da.pts ks*cs.simple i) (Da.pts ks):=by
                  have h:=rh cs (w:=Da.pts ks*cs.simple i) (i:=i)
                    (by rw [cs.simple_mul_simple_cancel_right];exact hdesca ks)
                  rwa [cs.simple_mul_simple_cancel_right] at h
                let Dmid : MaxChain cs x y (n+1) :=
                  { pts:=fun j=>if j=k then Da.pts ks*cs.simple i else Da.pts j
                    bot:=by
                      have h0 : (0 : Fin (n+2))≠k:=fun h=>hk0 (congrArg Fin.val h).symm;simp [h0,Da.bot]
                    top:=by
                      have ht : (⟨n+1,Nat.lt_succ_self (n+1)⟩ : Fin (n+2))≠k :=
                        fun h=>hkn (congrArg Fin.val h).symm
                      simp [ht,Da.top]
                    cov:=fun m=>by
                      by_cases hm1 : m.castSucc=k
                      · have hm2 : m.succ≠k:=by
                          intro h;have:=congrArg Fin.val hm1;have:=congrArg Fin.val h;simp only [Fin.val_castSucc,Fin.val_succ] at *;omega
                        have hms : m.succ=ks:=by
                          ext;have:=congrArg Fin.val hm1;dsimp [ks] at *;omega
                        simp only [hm1,hm2,↓reduceIte];rw [hms];exact hnew_cov2
                      · by_cases hm2 : m.succ=k
                        · have hmc : m.castSucc=kp:=by
                            ext;have:=congrArg Fin.val hm2;dsimp [kp] at *;omega
                          simp only [hm1,hm2,↓reduceIte];rw [hmc];exact hnew_cov1
                        · simp only [hm1,hm2,↓reduceIte];exact Da.cov m }
                have hflip : q7 cs Da Dmid:=⟨k,fun j hj=>by simp [Dmid,hj]⟩
                have hk_asc : cs.length (Dmid.pts k) < cs.length (Dmid.pts k*cs.simple i):=by
                  simp only [Dmid,↓reduceIte,cs.simple_mul_simple_cancel_right];exact hdesca ks
                obtain ⟨D',hpath',hpen'⟩ :=
                  q0 cs hys Dmid ⟨k,hk_asc⟩
                exact Or.inr ⟨D',(hpatha.tail hflip).trans hpath',hpen'⟩
            · exact Or.inr hreach
        have hdesc_reach : ∀ C : MaxChain cs x y (n+1),
            (∀ j : Fin (n+2),cs.length (C.pts j*cs.simple i) < cs.length (C.pts j)) →
            BruhatLE cs x (y*cs.simple i) →
            ∃ C' : MaxChain cs x y (n+1),
              Relation.ReflTransGen (q7 cs) C C' ∧
              C'.pts ⟨n,by omega⟩=y*cs.simple i:=by
          intro C hdesc hx_ys;obtain ⟨Ex⟩:=q4 cs hx_ys;have hEx_len : cs.length (y*cs.simple i) - cs.length x=n:=by
            have htop_len:=C.length_pts cs ⟨n+1,Nat.lt_succ_self (n+1)⟩;rw [C.top] at htop_len;dsimp at htop_len;have hys_len : cs.length (y*cs.simple i)+1=cs.length y:=by
              rcases cs.length_mul_simple y i with ha | ha <;> omega
            omega
          let Ex' : MaxChain cs x (y*cs.simple i) n:=hEx_len ▸ Ex
          have hxs_cov : p3 cs (x*cs.simple i) x:=by
            have h:=rh cs (w:=x*cs.simple i) (i:=i)
              (by rw [cs.simple_mul_simple_cancel_right];exact hxs)
            rwa [cs.simple_mul_simple_cancel_right] at h
          let E_target : MaxChain cs (x*cs.simple i) (y*cs.simple i) (n+1) :=
            { pts:=fun k=>if h : k.val=0 then x*cs.simple i else Ex'.pts ⟨k.val - 1,by omega⟩
              bot:=by simp
              top:=by simp [Ex'.top]
              cov:=fun k=>by
                by_cases hk0 : k.val=0
                · have h1 : k.castSucc.val=0:=hk0
                  have h2 : k.succ.val≠0:=by simp
                  simp only [h1,h2,↓reduceDIte];have h0 : (⟨k.succ.val - 1,by omega⟩ : Fin (n+1))=0:=by
                    ext;simp [hk0]
                  rw [h0,Ex'.bot];exact hxs_cov
                · have h1 : k.castSucc.val≠0:=hk0
                  have h2 : k.succ.val≠0:=by simp
                  simp only [h1,h2,↓reduceDIte];have hcov:=Ex'.cov ⟨k.val - 1,by omega⟩
                  have hcs : (⟨k.val - 1,by omega⟩ : Fin n).castSucc =
                      ⟨k.castSucc.val - 1,by omega⟩:=Fin.ext rfl
                  have hsc : (⟨k.val - 1,by omega⟩ : Fin n).succ =
                      ⟨k.succ.val - 1,by omega⟩:=Fin.ext (by simp;omega)
                  rwa [hcs,hsc] at hcov }
          have hpathE:=ih (cs.length (y*cs.simple i)) (by omega)
            (hmul_chain C hdesc) E_target rfl
          rcases hlift_path (hmul_chain C hdesc) E_target hpathE C (fun _=>by rfl) hdesc with
            ⟨D₂,_,hD₂,hdescD₂⟩ | ⟨D₂',hp2',hpen2'⟩
          · exfalso
            have h1eq:=hD₂ ⟨1,by omega⟩
            have hEt1 : E_target.pts ⟨1,by omega⟩=x:=by
              simp only [E_target,one_ne_zero,↓reduceDIte,Nat.sub_self];exact Ex'.bot
            rw [hEt1] at h1eq;have hD2_len : cs.length (D₂.pts ⟨1,by omega⟩)=cs.length x+1 :=
              D₂.length_pts cs ⟨1,by omega⟩
            have hD2_eq : D₂.pts ⟨1,by omega⟩=x*cs.simple i:=by
              calc D₂.pts ⟨1,by omega⟩=D₂.pts ⟨1,by omega⟩*cs.simple i*cs.simple i:=by
                    rw [cs.simple_mul_simple_cancel_right]
                _=x*cs.simple i:=by rw [h1eq]
            rw [hD2_eq] at hD2_len;omega
          · exact ⟨D₂',hp2',hpen2'⟩
        by_cases h1 : ∃ m : Fin (n+2),cs.length (C₁.pts m) < cs.length (C₁.pts m*cs.simple i)
        · obtain ⟨C₁',hp1,hpen1⟩:=q0 cs hys C₁ h1
          by_cases h2 : ∃ m : Fin (n+2),cs.length (C₂.pts m) < cs.length (C₂.pts m*cs.simple i)
          · obtain ⟨C₂',hp2,hpen2⟩:=q0 cs hys C₂ h2
            exact hp1.trans ((hconn_ys C₁' C₂' hpen1 hpen2).trans (r3 cs hp2))
          · have hdesc2 : ∀ j : Fin (n+2),cs.length (C₂.pts j*cs.simple i) < cs.length (C₂.pts j):=by
              intro j;have hnot : ¬ (cs.length (C₂.pts j) < cs.length (C₂.pts j*cs.simple i)) :=
                fun hlt=>h2 ⟨j,hlt⟩
              rcases cs.length_mul_simple (C₂.pts j) i with ha | ha <;> omega
            have hx_ys : BruhatLE cs x (y*cs.simple i):=by
              rw [← hpen1];exact (C₁'.mem_interval cs ⟨n,by omega⟩).1
            obtain ⟨C₂',hp2,hpen2⟩:=hdesc_reach C₂ hdesc2 hx_ys;exact hp1.trans ((hconn_ys C₁' C₂' hpen1 hpen2).trans (r3 cs hp2))
        · have hdesc1 : ∀ j : Fin (n+2),cs.length (C₁.pts j*cs.simple i) < cs.length (C₁.pts j):=by
            intro j;have hnot : ¬ (cs.length (C₁.pts j) < cs.length (C₁.pts j*cs.simple i)) :=
              fun hlt=>h1 ⟨j,hlt⟩
            rcases cs.length_mul_simple (C₁.pts j) i with ha | ha <;> omega
          by_cases h2 : ∃ m : Fin (n+2),cs.length (C₂.pts m) < cs.length (C₂.pts m*cs.simple i)
          · obtain ⟨C₂',hp2,hpen2⟩:=q0 cs hys C₂ h2
            have hx_ys : BruhatLE cs x (y*cs.simple i):=by
              rw [← hpen2];exact (C₂'.mem_interval cs ⟨n,by omega⟩).1
            obtain ⟨C₁',hp1,hpen1⟩:=hdesc_reach C₁ hdesc1 hx_ys;exact hp1.trans ((hconn_ys C₁' C₂' hpen1 hpen2).trans (r3 cs hp2))
          · have hdesc2 : ∀ j : Fin (n+2),cs.length (C₂.pts j*cs.simple i) < cs.length (C₂.pts j):=by
              intro j;have hnot : ¬ (cs.length (C₂.pts j) < cs.length (C₂.pts j*cs.simple i)) :=
                fun hlt=>h2 ⟨j,hlt⟩
              rcases cs.length_mul_simple (C₂.pts j) i with ha | ha <;> omega
            have hpathE:=ih (cs.length (y*cs.simple i)) (by omega)
              (hmul_chain C₁ hdesc1) (hmul_chain C₂ hdesc2) rfl
            rcases hlift_path (hmul_chain C₁ hdesc1) (hmul_chain C₂ hdesc2) hpathE C₁ (fun _=>by rfl) hdesc1 with
              ⟨D₂,hp12,hD₂,_⟩ | ⟨D₁',hp1',hpen1'⟩
            · have hD2_eq : D₂=C₂:=by
                apply MaxChain.ext;intro j;have hj:=hD₂ j;change D₂.pts j*cs.simple i=C₂.pts j*cs.simple i at hj
                calc D₂.pts j=D₂.pts j*cs.simple i*cs.simple i:=by rw [cs.simple_mul_simple_cancel_right]
                  _=C₂.pts j*cs.simple i*cs.simple i:=by rw [hj]
                  _=C₂.pts j:=by rw [cs.simple_mul_simple_cancel_right]
              rwa [hD2_eq] at hp12
            · have hx_ys : BruhatLE cs x (y*cs.simple i):=by
                rw [← hpen1'];exact (D₁'.mem_interval cs ⟨n,by omega⟩).1
              obtain ⟨D₂',hp2',hpen2'⟩:=hdesc_reach C₂ hdesc2 hx_ys;exact hp1'.trans ((hconn_ys D₁' D₂' hpen1' hpen2').trans (r3 cs hp2'))
noncomputable def r4 {x y : W} (hxy : BruhatLE cs x y) {n : ℕ} (C : MaxChain cs x y n) :
    pm cs hxy →ₗ[ℝ] (Fin n → ℝ) where
  toFun φ k:=pk cs hxy ⟨C.pts k.castSucc,C.mem_interval cs k.castSucc⟩
    ⟨C.pts k.succ,C.mem_interval cs k.succ⟩ (C.cov k) φ
  map_add' φ ψ:=by ext k;simp
  map_smul' r φ:=by ext k;simp
theorem qj {x y : W} (hxy : BruhatLE cs x y) {n : ℕ} (C : MaxChain cs x y n) :
    Function.Injective (r4 cs hxy C):=by
  rw [injective_iff_map_eq_zero];intro φ hφ;have hC_zero : ∀ j : Fin (n+1),φ.val ⟨C.pts j,C.mem_interval cs j⟩=0:=by
    rintro ⟨j,hj⟩
    induction j with
    | zero =>
      have hsub : (⟨C.pts ⟨0,hj⟩,C.mem_interval cs ⟨0,hj⟩⟩ : Interval cs x y) =
          ⟨x,p7 cs x,hxy⟩:=Subtype.ext C.bot
      rw [hsub];exact φ.2.1
    | succ j ih =>
      have hprev:=ih (by omega)
      have hlam : pk cs hxy ⟨C.pts ⟨j,by omega⟩,C.mem_interval cs ⟨j,by omega⟩⟩
          ⟨C.pts ⟨j+1,hj⟩,C.mem_interval cs ⟨j+1,hj⟩⟩ (C.cov ⟨j,by omega⟩) φ=0 :=
        congrFun hφ ⟨j,by omega⟩
      have hspec:=q9 cs hxy ⟨C.pts ⟨j,by omega⟩,C.mem_interval cs ⟨j,by omega⟩⟩
        ⟨C.pts ⟨j+1,hj⟩,C.mem_interval cs ⟨j+1,hj⟩⟩ (C.cov ⟨j,by omega⟩) φ
      rw [hlam,zero_smul,hprev,sub_zero] at hspec;exact hspec
  apply Subtype.ext
  funext w
  obtain ⟨C₁⟩:=q4 cs w.2.1;obtain ⟨C₂⟩:=q4 cs w.2.2;have hn_eq : (cs.length w.val - cs.length x)+(cs.length y - cs.length w.val)=n:=by
    have h1:=pa cs w.2.1;have h2:=pa cs w.2.2;have h3:=C.length_pts cs ⟨n,Nat.lt_succ_self n⟩;rw [C.top] at h3;dsimp at h3;omega
  let C' : MaxChain cs x y n:=hn_eq ▸ (C₁.append cs C₂)
  have hpath:=zb cs C C';have hC'_zero : ∀ j : Fin (n+1),φ.val ⟨C'.pts j,C'.mem_interval cs j⟩=0:=by
    have hgen : ∀ D : MaxChain cs x y n,Relation.ReflTransGen (q7 cs) C D →
        ∀ j : Fin (n+1),φ.val ⟨D.pts j,D.mem_interval cs j⟩=0:=by
      intro D hp
      induction hp with
      | refl=>exact hC_zero
      | tail _ hstep ih=>exact zn cs hxy φ hstep ih
    exact hgen C' hpath
  have hw_pt : C'.pts ⟨cs.length w.val - cs.length x,by omega⟩=w.val:=by
    have h_app : (C₁.append cs C₂).pts ⟨cs.length w.val - cs.length x,by omega⟩=w.val:=by
      simp [MaxChain.append,C₁.top]
    dsimp [C'];cases hn_eq;exact h_app
  have hsub : w=⟨C'.pts ⟨cs.length w.val - cs.length x,by omega⟩,
      C'.mem_interval cs ⟨cs.length w.val - cs.length x,by omega⟩⟩:=Subtype.ext hw_pt.symm
  rw [hsub];exact hC'_zero ⟨cs.length w.val - cs.length x,by omega⟩
lemma r5 {x y : W} (hxy : BruhatLE cs x y) :
    Module.Finite ℝ (pm cs hxy) ∧
    Module.finrank ℝ (pm cs hxy) ≤ cs.length y - cs.length x:=by
  obtain ⟨C⟩:=q4 cs hxy;have hinj:=qj cs hxy C;have : Module.Finite ℝ (pm cs hxy) :=
    Module.Finite.of_injective (r4 cs hxy C) hinj
  have hle : Module.finrank ℝ (pm cs hxy) ≤
      Module.finrank ℝ (Fin (cs.length y - cs.length x) → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle;exact ⟨this,hle⟩
lemma qh (i : I) {t : W} (ht : cs.IsReflection t) :
    ∃ σ : ℝ,pj M i (p0 cs (cs.simple i*t*cs.simple i))=σ • p0 cs t:=by
  have ht' : cs.IsReflection (cs.simple i*t*cs.simple i):=by
    have hconj:=ht.conj (cs.simple i);rwa [cs.inv_simple] at hconj
  have hs : pj M i=p1 cs (cs.simple i):=(qr cs i).symm;rw [hs];set v:=p1 cs (cs.simple i) (p0 cs (cs.simple i*t*cs.simple i));have hspec:=p6 cs ht';have hv_norm : p4 M v v=1:=by
    dsimp [v];rw [pn];exact hspec.2.1
  have hv_act : ∀ z : I →₀ ℝ,p1 cs t z=z - (2*p4 M z v) • v:=by
    intro z;have hconj : t=cs.simple i*(cs.simple i*t*cs.simple i)*cs.simple i:=by
      simp [mul_assoc,cs.simple_mul_simple_self]
    have h1 : p1 cs t z =
        p1 cs (cs.simple i) (p1 cs (cs.simple i*t*cs.simple i) (p1 cs (cs.simple i) z)):=by
      conv_lhs=>rw [hconj]
      simp [map_mul]
    rw [h1,hspec.2.2];simp only [map_sub,map_smul];have hinv : p1 cs (cs.simple i) (p1 cs (cs.simple i) z)=z:=by
      have : p1 cs (cs.simple i)*p1 cs (cs.simple i)=1:=by
        rw [← map_mul,cs.simple_mul_simple_self,map_one]
      exact LinearEquiv.congr_fun this z
    rw [hinv];have hform : p4 M (p1 cs (cs.simple i) z) (p0 cs (cs.simple i*t*cs.simple i)) =
        p4 M z v:=by
      calc p4 M (p1 cs (cs.simple i) z) (p0 cs (cs.simple i*t*cs.simple i))
         =p4 M (p1 cs (cs.simple i) (p1 cs (cs.simple i) z))
              (p1 cs (cs.simple i) (p0 cs (cs.simple i*t*cs.simple i))) :=
            (pn cs (cs.simple i) _ _).symm
        _=p4 M z v:=by rw [hinv]
    rw [hform]
  rcases pg cs (cs.simple i) ht' with hpos | hneg
  · have heq : v=p0 cs t:=q8 cs ht hpos hv_norm hv_act
    exact ⟨1,by rw [one_smul];exact heq⟩
  · have hneg_norm : p4 M (-v) (-v)=1:=by
      rw [← neg_one_smul ℝ v,ph,po];ring_nf;exact hv_norm
    have hneg_act : ∀ z : I →₀ ℝ,p1 cs t z=z - (2*p4 M z (-v)) • (-v):=by
      intro z;rw [hv_act z,← neg_one_smul ℝ v,po];congr 1;rw [smul_smul];congr 1;ring
    have heq : -v=p0 cs t:=q8 cs ht hneg hneg_norm hneg_act;exact ⟨-1,by rw [neg_one_smul,← heq,neg_neg]⟩
lemma qt {u v : W} {i : I}
    (hcov : p3 cs u v)
    (hu : cs.length (u*cs.simple i) < cs.length u)
    (hv : cs.length (v*cs.simple i) < cs.length v) :
    p3 cs (u*cs.simple i) (v*cs.simple i):=by
  have hu_len : cs.length (u*cs.simple i)+1=cs.length u:=by
    rcases cs.length_mul_simple u i with h1 | h1 <;> omega
  have hv_len : cs.length (v*cs.simple i)+1=cs.length v:=by
    rcases cs.length_mul_simple v i with h1 | h1 <;> omega
  have hu_lt : cs.length (u*cs.simple i) < cs.length (u*cs.simple i*cs.simple i):=by
    rw [cs.simple_mul_simple_cancel_right];exact hu
  have hle1 : BruhatLE cs (u*cs.simple i) v :=
    p2 cs (by
      have h:=pc cs hu_lt
      rwa [cs.simple_mul_simple_cancel_right] at h) hcov.1
  exact ⟨(p8 cs hle1 hv hu_lt).1,by have:=hcov.2;omega⟩
theorem zf {x y : W} (hxy : BruhatLE cs x y)
    (hnle : rb cs x y) :
    Module.finrank ℝ (pm cs hxy)=cs.length y - cs.length x:=by
  classical
  suffices hge : cs.length y - cs.length x ≤ Module.finrank ℝ (pm cs hxy) by
    have hle_rank:=(r5 cs hxy).2;omega
  induction hlen : cs.length y using Nat.strong_induction_on generalizing x y with
  | h L ih =>
    by_cases hxy_eq : x=y
    · subst hxy_eq;rw [← hlen];simp
    · have hy_ne : y≠1:=by
        intro h1;subst h1;have:=pa cs hxy;have hxl : cs.length x=0:=by rw [cs.length_one] at this;omega
        exact hxy_eq (p9 cs hxy (by rw [cs.length_one,hxl]))
      obtain ⟨i,hi⟩:=cs.exists_rightDescent_of_ne_one hy_ne;have hys : cs.length (y*cs.simple i) < cs.length y:=by
        rw [CoxeterSystem.IsRightDescent] at hi;exact hi
      have hys_len : cs.length (y*cs.simple i)+1=cs.length y:=by
        rcases cs.length_mul_simple y i with h1 | h1 <;> omega
      by_cases hxs : cs.length x < cs.length (x*cs.simple i)
      ·
        have hx_ys : BruhatLE cs x (y*cs.simple i):=(p8 cs hxy hys hxs).1;have hnle_lo : rb cs x (y*cs.simple i) :=
          wd cs hnle (p7 cs x)
            (by have h:=pc cs (w:=y*cs.simple i) (i:=i)
                  (by rw [cs.simple_mul_simple_cancel_right];exact hys)
                rwa [cs.simple_mul_simple_cancel_right] at h)
        have hih:=ih (cs.length (y*cs.simple i)) (by omega) hx_ys hnle_lo rfl
        have : Module.Finite ℝ (pm cs hx_ys):=(r5 cs hx_ys).1;have : Module.Finite ℝ (pm cs hxy):=(r5 cs hxy).1;have hws_mem : ∀ w : Interval cs x y,¬ BruhatLE cs w.val (y*cs.simple i) →
            cs.length (w.val*cs.simple i) < cs.length w.val ∧
            BruhatLE cs x (w.val*cs.simple i)∧BruhatLE cs (w.val*cs.simple i) (y*cs.simple i):=by
          intro w hnot;have hwd : cs.length (w.val*cs.simple i) < cs.length w.val:=by
            by_contra hge_w;have hwa : cs.length w.val < cs.length (w.val*cs.simple i):=by
              rcases cs.length_mul_simple w.val i with h1 | h1 <;> omega
            exact hnot (p8 cs w.2.2 hys hwa).1
          have h1 : BruhatLE cs x (w.val*cs.simple i):=(p8 cs w.2.1 hwd hxs).1;have hw_lt : cs.length (w.val*cs.simple i) < cs.length (w.val*cs.simple i*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hwd
          have h2 : BruhatLE cs (w.val*cs.simple i) (y*cs.simple i) :=
            (p8 cs (p2 cs (by
              have h:=pc cs hw_lt
              rwa [cs.simple_mul_simple_cancel_right] at h) w.2.2) hys hw_lt).1
          exact ⟨hwd,h1,h2⟩
        let extFun : (pm cs hx_ys × ℝ) → (Interval cs x y → (I →₀ ℝ)) :=
          fun p w =>
            if h : BruhatLE cs w.val (y*cs.simple i) then
              p.1.val ⟨w.val,w.2.1,h⟩
            else
              pj M i (p.1.val ⟨w.val*cs.simple i,(hws_mem w h).2⟩) +
                p.2 • Finsupp.single i 1
        have hext_mem : ∀ p : pm cs hx_ys × ℝ,extFun p ∈ pm cs hxy:=by
          intro ⟨φ₀,c⟩;refine ⟨?_,?_⟩
          · dsimp [extFun];rw [dif_pos hx_ys];exact φ₀.2.1
          · intro u v t ht huv hlen_uv
            have hcov_uv : p3 cs u.val v.val :=
              (pl cs u.val v.val).mpr ⟨t,ht,huv,hlen_uv⟩
            by_cases hu : BruhatLE cs u.val (y*cs.simple i)
            · by_cases hv : BruhatLE cs v.val (y*cs.simple i)
              · dsimp [extFun];rw [dif_pos hu,dif_pos hv]
                exact φ₀.2.2 ⟨u.val,u.2.1,hu⟩ ⟨v.val,v.2.1,hv⟩ t ht huv hlen_uv
              ·
                have hvd:=(hws_mem v hv).1;have huv_s : u.val=v.val*cs.simple i:=by
                  by_contra hne_vs;have hud : cs.length (u.val*cs.simple i) < cs.length u.val:=by
                    by_contra hge_u;have hua : cs.length u.val < cs.length (u.val*cs.simple i):=by
                      rcases cs.length_mul_simple u.val i with h1 | h1 <;> omega
                    have hle:=(p8 cs hcov_uv.1 hvd hua).1;have hv_len : cs.length (v.val*cs.simple i)+1=cs.length v.val:=by
                      rcases cs.length_mul_simple v.val i with h1 | h1 <;> omega
                    exact hne_vs (p9 cs hle (by omega))
                  have hxu_s : BruhatLE cs x (u.val*cs.simple i) :=
                    (p8 cs u.2.1 hud hxs).1
                  exact rc cs hnle hys hu hud hxu_s
                have ht_eq : t=cs.simple i:=by
                  have h1 : u.val*t=u.val*cs.simple i:=by
                    rw [← huv,huv_s,cs.simple_mul_simple_cancel_right]
                  exact mul_left_cancel h1
                subst ht_eq;dsimp [extFun];rw [dif_pos hu,dif_neg hv];have hsub_eq : (⟨v.val*cs.simple i,(hws_mem v hv).2⟩ : Interval cs x (y*cs.simple i)) =
                    ⟨u.val,u.2.1,hu⟩:=Subtype.ext huv_s.symm
                rw [hsub_eq,q6,pw];refine ⟨c - 2*p4 M (φ₀.val ⟨u.val,u.2.1,hu⟩) (Finsupp.single i 1),?_⟩;rw [sub_smul];abel
            ·
              have hv : ¬ BruhatLE cs v.val (y*cs.simple i) :=
                fun h=>hu (p2 cs hcov_uv.1 h)
              dsimp [extFun];rw [dif_neg hu,dif_neg hv];have hud:=(hws_mem u hu).1;have hvd:=(hws_mem v hv).1;have hcov_s:=qt cs hcov_uv hud hvd;have ht' : cs.IsReflection (cs.simple i*t*cs.simple i):=by
                have h:=ht.conj (cs.simple i);rwa [cs.inv_simple] at h
              have hv_eq : v.val*cs.simple i=(u.val*cs.simple i)*(cs.simple i*t*cs.simple i):=by
                rw [huv];simp [mul_assoc]
              obtain ⟨c₀,hc₀⟩:=φ₀.2.2
                ⟨u.val*cs.simple i,(hws_mem u hu).2⟩
                ⟨v.val*cs.simple i,(hws_mem v hv).2⟩
                (cs.simple i*t*cs.simple i) ht' hv_eq hcov_s.2
              obtain ⟨σ,hσ⟩:=qh cs i ht;refine ⟨c₀*σ,?_⟩
              calc pj M i (φ₀.val ⟨v.val*cs.simple i,(hws_mem v hv).2⟩) +
                      c • Finsupp.single i 1 -
                    (pj M i (φ₀.val ⟨u.val*cs.simple i,(hws_mem u hu).2⟩) +
                      c • Finsupp.single i 1)
                 =pj M i (φ₀.val ⟨v.val*cs.simple i,(hws_mem v hv).2⟩ -
                      φ₀.val ⟨u.val*cs.simple i,(hws_mem u hu).2⟩):=by
                    rw [map_sub];abel
                _=pj M i (c₀ • p0 cs (cs.simple i*t*cs.simple i)):=by rw [hc₀]
                _=c₀ • pj M i (p0 cs (cs.simple i*t*cs.simple i)):=map_smul _ _ _
                _=(c₀*σ) • p0 cs t:=by rw [hσ,mul_smul]
        let extMap : (pm cs hx_ys × ℝ) →ₗ[ℝ] pm cs hxy :=
          { toFun:=fun p=>⟨extFun p,hext_mem p⟩
            map_add':=fun p q=>by
              apply Subtype.ext;funext w;dsimp [extFun]
              split_ifs with h
              · rfl
              · simp only [map_add,add_smul]
                abel
            map_smul':=fun r p=>by
              apply Subtype.ext;funext w;dsimp [extFun]
              split_ifs with h
              · rfl
              · simp only [map_smul,smul_add,smul_smul] }
        have hext_inj : Function.Injective extMap:=by
          rw [injective_iff_map_eq_zero];intro ⟨φ₀,c⟩ h0;have hφ₀ : φ₀=0:=by
            apply Subtype.ext;funext w;have hw_y : BruhatLE cs w.val y :=
              p2 cs w.2.2 (by
                have h:=pc cs (w:=y*cs.simple i) (i:=i)
                  (by rw [cs.simple_mul_simple_cancel_right];exact hys)
                rwa [cs.simple_mul_simple_cancel_right] at h)
            have hval:=congrFun (congrArg Subtype.val h0) ⟨w.val,w.2.1,hw_y⟩;dsimp [extMap,extFun] at hval;rw [dif_pos w.2.2] at hval;exact hval
          have hc : c=0:=by
            have hy_not : ¬ BruhatLE cs y (y*cs.simple i):=by
              intro h;have:=pa cs h;omega
            have hval:=congrFun (congrArg Subtype.val h0) ⟨y,hxy,p7 cs y⟩;dsimp [extMap,extFun] at hval;rw [dif_neg hy_not,hφ₀] at hval;simp only [Submodule.coe_zero,Pi.zero_apply,map_zero,zero_add] at hval;have h1:=congrArg (fun f : I →₀ ℝ=>f i) hval;simpa using h1
          exact Prod.ext hφ₀ hc
        have hfin:=LinearMap.finrank_le_finrank_of_injective hext_inj;have : Module.Free ℝ (pm cs hx_ys):=by
          convert Module.Free.of_divisionRing ℝ (pm cs hx_ys)
        rw [Module.finrank_prod,Module.finrank_self ℝ] at hfin;have hxy_len : cs.length x < cs.length y:=by
          have:=pa cs hxy;by_contra hge_l;exact hxy_eq (p9 cs hxy (by omega))
        omega
      ·
        have hxs_desc : cs.length (x*cs.simple i) < cs.length x:=by
          rcases cs.length_mul_simple x i with h1 | h1 <;> omega
        have hxs_len : cs.length (x*cs.simple i)+1=cs.length x:=by
          rcases cs.length_mul_simple x i with h1 | h1 <;> omega
        have hxs_ys : BruhatLE cs (x*cs.simple i) (y*cs.simple i):=by
          have h1 : cs.length (x*cs.simple i) < cs.length (x*cs.simple i*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hxs_desc
          have h2 : BruhatLE cs (x*cs.simple i) y :=
            p2 cs (by
              have h:=pc cs h1
              rwa [cs.simple_mul_simple_cancel_right] at h) hxy
          exact (p8 cs h2 hys h1).1
        have hnle_s : rb cs (x*cs.simple i) (y*cs.simple i) :=
          wh cs hnle hxs_desc hys
        have hih:=ih (cs.length (y*cs.simple i)) (by omega) hxs_ys hnle_s rfl
        have : Module.Finite ℝ (pm cs hxs_ys):=(r5 cs hxs_ys).1;have : Module.Finite ℝ (pm cs hxy):=(r5 cs hxy).1;have hxs_le_x : BruhatLE cs (x*cs.simple i) x:=by
          have h:=pc cs (w:=x*cs.simple i) (i:=i)
            (by rw [cs.simple_mul_simple_cancel_right];exact hxs_desc)
          rwa [cs.simple_mul_simple_cancel_right] at h
        have hws_mem : ∀ w : Interval cs x y,cs.length (w.val*cs.simple i) < cs.length w.val →
            BruhatLE cs (x*cs.simple i) (w.val*cs.simple i) ∧
            BruhatLE cs (w.val*cs.simple i) (y*cs.simple i):=by
          intro w hwd;have hx_lt : cs.length (x*cs.simple i) < cs.length (x*cs.simple i*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hxs_desc
          have h1 : BruhatLE cs (x*cs.simple i) (w.val*cs.simple i) :=
            (p8 cs (p2 cs hxs_le_x w.2.1) hwd hx_lt).1
          have hw_lt : cs.length (w.val*cs.simple i) < cs.length (w.val*cs.simple i*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hwd
          have h2 : BruhatLE cs (w.val*cs.simple i) (y*cs.simple i) :=
            (p8 cs (p2 cs (by
              have h:=pc cs hw_lt
              rwa [cs.simple_mul_simple_cancel_right] at h) w.2.2) hys hw_lt).1
          exact ⟨h1,h2⟩
        have hnot_ys_desc : ∀ w : Interval cs x y,¬ BruhatLE cs w.val (y*cs.simple i) →
            cs.length (w.val*cs.simple i) < cs.length w.val:=by
          intro w hnot;by_contra hge_w;have hwa : cs.length w.val < cs.length (w.val*cs.simple i):=by
            rcases cs.length_mul_simple w.val i with h1 | h1 <;> omega
          exact hnot (p8 cs w.2.2 hys hwa).1
        have hagree : ∀ (ψ : pm cs hxs_ys) (hx_ys : BruhatLE cs x (y*cs.simple i))
            (u : Interval cs x y) (hu_ys : BruhatLE cs u.val (y*cs.simple i))
            (hud : cs.length (u.val*cs.simple i) < cs.length u.val),
            ψ.val ⟨u.val,p2 cs hxs_le_x u.2.1,hu_ys⟩ -
              ψ.val ⟨x,hxs_le_x,hx_ys⟩ =
            pj M i (ψ.val ⟨u.val*cs.simple i,hws_mem u hud⟩):=by
          intro ψ hx_ys u hu_ys hud
          suffices ∀ (M_len : ℕ) (uw : W) (huw1 : BruhatLE cs x uw) (huw2 : BruhatLE cs uw y)
              (hu_ys : BruhatLE cs uw (y*cs.simple i))
              (hud : cs.length (uw*cs.simple i) < cs.length uw),
              cs.length uw=M_len →
              ψ.val ⟨uw,p2 cs hxs_le_x huw1,hu_ys⟩ -
                ψ.val ⟨x,hxs_le_x,hx_ys⟩ =
              pj M i (ψ.val ⟨uw*cs.simple i,hws_mem ⟨uw,huw1,huw2⟩ hud⟩) by
            exact this (cs.length u.val) u.val u.2.1 u.2.2 hu_ys hud rfl
          intro M_len
          induction M_len using Nat.strong_induction_on with
          | h M_len ihu =>
            intro uw huw1 huw2 hu_ys hud hlu
            let u : Interval cs x y:=⟨uw,huw1,huw2⟩
            by_cases hux : uw=x
            · have hsub1 : (⟨uw,p2 cs hxs_le_x huw1,hu_ys⟩ :
                  Interval cs (x*cs.simple i) (y*cs.simple i))=⟨x,hxs_le_x,hx_ys⟩ :=
                Subtype.ext hux
              have hsub2 : (⟨uw*cs.simple i,hws_mem u hud⟩ :
                  Interval cs (x*cs.simple i) (y*cs.simple i)) =
                  ⟨x*cs.simple i,p7 cs _,hxs_ys⟩ :=
                Subtype.ext (by dsimp only;rw [hux])
              rw [hsub1,hsub2,sub_self,ψ.2.1,map_zero]
            · obtain ⟨v,hxv,hvu⟩:=qf cs huw1 (Ne.symm hux)
              have hv_ys : BruhatLE cs v (y*cs.simple i):=p2 cs hvu.1 hu_ys;have hv_y : BruhatLE cs v y:=p2 cs hvu.1 huw2;have hvd : cs.length (v*cs.simple i) < cs.length v:=by
                by_contra hge_v;have hva : cs.length v < cs.length (v*cs.simple i):=by
                  rcases cs.length_mul_simple v i with h1 | h1 <;> omega
                have hle:=(p8 cs hvu.1 hud hva).1;have hu_len : cs.length (uw*cs.simple i)+1=cs.length uw:=by
                  rcases cs.length_mul_simple uw i with h1 | h1 <;> omega
                have hv_eq : v=uw*cs.simple i :=
                  p9 cs hle (by have:=hvu.2;omega)
                rw [hv_eq] at hxv;exact rc cs hnle hys hu_ys hud hxv
              have hih_v:=ihu (cs.length v) (by have:=hvu.2;omega) v hxv hv_y hv_ys hvd rfl
              set Du:=ψ.val ⟨uw,p2 cs hxs_le_x huw1,hu_ys⟩ -
                  ψ.val ⟨x,hxs_le_x,hx_ys⟩ -
                  pj M i (ψ.val ⟨uw*cs.simple i,hws_mem u hud⟩)
              have hxs_cov : p3 cs (x*cs.simple i) x:=⟨hxs_le_x,hxs_len.symm⟩;have hus_cov : p3 cs (uw*cs.simple i) uw:=by
                have hu_len : cs.length (uw*cs.simple i)+1=cs.length uw:=by
                  rcases cs.length_mul_simple uw i with h1 | h1 <;> omega
                exact ⟨by
                  have h:=pc cs (w:=uw*cs.simple i) (i:=i)
                    (by rw [cs.simple_mul_simple_cancel_right];exact hud)
                  rwa [cs.simple_mul_simple_cancel_right] at h,hu_len.symm⟩
              obtain ⟨cu,hcu⟩:=ψ.2.2
                ⟨uw*cs.simple i,hws_mem u hud⟩
                ⟨uw,p2 cs hxs_le_x huw1,hu_ys⟩
                (cs.simple i) (cs.isReflection_simple i)
                (by rw [cs.simple_mul_simple_cancel_right]) hus_cov.2
              obtain ⟨cx,hcx⟩:=ψ.2.2
                ⟨x*cs.simple i,p7 cs _,hxs_ys⟩
                ⟨x,hxs_le_x,hx_ys⟩
                (cs.simple i) (cs.isReflection_simple i)
                (by rw [cs.simple_mul_simple_cancel_right]) hxs_cov.2
              rw [ψ.2.1,sub_zero] at hcx;have hDu_s : ∃ c₁ : ℝ,Du=c₁ • p0 cs (cs.simple i):=by
                refine ⟨cu - cx+2*p4 M (ψ.val ⟨uw*cs.simple i,hws_mem u hud⟩)
                    (Finsupp.single i 1),?_⟩
                dsimp [Du];rw [pw,q6];have hcu' : ψ.val ⟨uw,p2 cs hxs_le_x huw1,hu_ys⟩ =
                    ψ.val ⟨uw*cs.simple i,hws_mem u hud⟩+cu • Finsupp.single i 1:=by
                  rw [q6] at hcu;rw [← hcu];abel
                rw [hcu',hcx,q6,add_smul,sub_smul];abel
              obtain ⟨t,ht,huv_t,hlen_vu⟩:=(pl cs v uw).mp hvu;have ht_ne : t≠cs.simple i:=by
                intro hts;subst hts;rw [huv_t] at hud;rw [cs.simple_mul_simple_cancel_right] at hud;omega
              have hcov_s:=qt cs hvu hvd hud;have ht' : cs.IsReflection (cs.simple i*t*cs.simple i):=by
                have h:=ht.conj (cs.simple i);rwa [cs.inv_simple] at h
              have hv_eq : uw*cs.simple i=(v*cs.simple i)*(cs.simple i*t*cs.simple i):=by
                rw [huv_t];simp [mul_assoc]
              obtain ⟨ct,hct⟩:=ψ.2.2
                ⟨v,p2 cs hxs_le_x hxv,hv_ys⟩
                ⟨uw,p2 cs hxs_le_x huw1,hu_ys⟩
                t ht huv_t hlen_vu
              obtain ⟨ct',hct'⟩:=ψ.2.2
                ⟨v*cs.simple i,hws_mem ⟨v,hxv,hv_y⟩ hvd⟩
                ⟨uw*cs.simple i,hws_mem u hud⟩
                (cs.simple i*t*cs.simple i) ht' hv_eq hcov_s.2
              obtain ⟨σ,hσ⟩:=qh cs i ht;have hDu_t : ∃ c₂ : ℝ,Du=c₂ • p0 cs t:=by
                refine ⟨ct - ct'*σ,?_⟩;have hDv0 : ψ.val ⟨v,p2 cs hxs_le_x hxv,hv_ys⟩ -
                    ψ.val ⟨x,hxs_le_x,hx_ys⟩ -
                    pj M i (ψ.val ⟨v*cs.simple i,hws_mem ⟨v,hxv,hv_y⟩ hvd⟩)=0 :=
                  sub_eq_zero.mpr hih_v
                have hdiff : Du=(ψ.val ⟨uw,p2 cs hxs_le_x huw1,hu_ys⟩ -
                    ψ.val ⟨v,p2 cs hxs_le_x hxv,hv_ys⟩) -
                    pj M i (ψ.val ⟨uw*cs.simple i,hws_mem u hud⟩ -
                    ψ.val ⟨v*cs.simple i,hws_mem ⟨v,hxv,hv_y⟩ hvd⟩):=by
                  rw [map_sub]
                  calc Du=Du - 0:=(sub_zero Du).symm
                    _=Du - (ψ.val ⟨v,p2 cs hxs_le_x hxv,hv_ys⟩ -
                        ψ.val ⟨x,hxs_le_x,hx_ys⟩ -
                        pj M i (ψ.val ⟨v*cs.simple i,hws_mem ⟨v,hxv,hv_y⟩ hvd⟩)):=by
                      rw [hDv0]
                    _=_:=by dsimp [Du];abel
                rw [hdiff,hct,hct',map_smul,hσ,smul_smul,sub_smul]
              obtain ⟨c₁,hc₁⟩:=hDu_s;obtain ⟨c₂,hc₂⟩:=hDu_t;have hlin : c₁ • p0 cs (cs.simple i)+(-c₂) • p0 cs t=0:=by
                rw [← hc₁,neg_smul,← hc₂,add_neg_cancel]
              have hc10:=(pq cs (cs.isReflection_simple i) ht
                ht_ne.symm hlin).1
              have hDu0 : Du=0:=by rw [hc₁,hc10,zero_smul]
              exact sub_eq_zero.mp hDu0
        let liftFun : pm cs hxs_ys → (Interval cs x y → (I →₀ ℝ)) :=
          fun ψ w =>
            if h : BruhatLE cs w.val (y*cs.simple i) then
              ψ.val ⟨w.val,p2 cs hxs_le_x w.2.1,h⟩ -
                ψ.val ⟨x,hxs_le_x,p2 cs w.2.1 h⟩
            else
              pj M i (ψ.val ⟨w.val*cs.simple i,hws_mem w (hnot_ys_desc w h)⟩)
        have hlift_mem : ∀ ψ : pm cs hxs_ys,liftFun ψ ∈ pm cs hxy:=by
          intro ψ;refine ⟨?_,?_⟩
          · dsimp [liftFun]
            split_ifs with hx_ys
            · exact sub_self _
            · have hsub : (⟨x*cs.simple i,hws_mem ⟨x,p7 cs x,hxy⟩
                  (hnot_ys_desc ⟨x,p7 cs x,hxy⟩ hx_ys)⟩ :
                  Interval cs (x*cs.simple i) (y*cs.simple i)) =
                  ⟨x*cs.simple i,p7 cs _,hxs_ys⟩:=rfl
              rw [hsub,ψ.2.1,map_zero]
          · intro u v t ht huv hlen_uv
            have hcov_uv : p3 cs u.val v.val :=
              (pl cs u.val v.val).mpr ⟨t,ht,huv,hlen_uv⟩
            by_cases hu : BruhatLE cs u.val (y*cs.simple i)
            · by_cases hv : BruhatLE cs v.val (y*cs.simple i)
              · dsimp [liftFun];rw [dif_pos hu,dif_pos hv]
                obtain ⟨c,hc⟩:=ψ.2.2
                  ⟨u.val,p2 cs hxs_le_x u.2.1,hu⟩
                  ⟨v.val,p2 cs hxs_le_x v.2.1,hv⟩
                  t ht huv hlen_uv
                refine ⟨c,?_⟩;rw [← hc];abel
              ·
                have hx_ys : BruhatLE cs x (y*cs.simple i):=p2 cs u.2.1 hu;have hvd:=hnot_ys_desc v hv;by_cases huv_s : u.val=v.val*cs.simple i
                ·
                  have ht_eq : t=cs.simple i:=by
                    have h1 : u.val*t=u.val*cs.simple i:=by
                      rw [← huv,huv_s,cs.simple_mul_simple_cancel_right]
                    exact mul_left_cancel h1
                  subst ht_eq;dsimp [liftFun];rw [dif_pos hu,dif_neg hv]
                  have hsub_eq : (⟨v.val*cs.simple i,hws_mem v hvd⟩ :
                      Interval cs (x*cs.simple i) (y*cs.simple i)) =
                      ⟨u.val,p2 cs hxs_le_x u.2.1,hu⟩:=Subtype.ext huv_s.symm
                  rw [hsub_eq,pw,q6];obtain ⟨cx,hcx⟩:=ψ.2.2
                    ⟨x*cs.simple i,p7 cs _,hxs_ys⟩
                    ⟨x,hxs_le_x,hx_ys⟩
                    (cs.simple i) (cs.isReflection_simple i)
                    (by rw [cs.simple_mul_simple_cancel_right]) hxs_len.symm
                  rw [ψ.2.1,sub_zero,q6] at hcx
                  refine ⟨cx - 2*p4 M
                      (ψ.val ⟨u.val,p2 cs hxs_le_x u.2.1,hu⟩)
                      (Finsupp.single i 1),?_⟩
                  rw [hcx,sub_smul];abel
                ·
                  have hud : cs.length (u.val*cs.simple i) < cs.length u.val:=by
                    by_contra hge_u;have hua : cs.length u.val < cs.length (u.val*cs.simple i):=by
                      rcases cs.length_mul_simple u.val i with h1 | h1 <;> omega
                    have hle:=(p8 cs hcov_uv.1 hvd hua).1;have hv_len : cs.length (v.val*cs.simple i)+1=cs.length v.val:=by
                      rcases cs.length_mul_simple v.val i with h1 | h1 <;> omega
                    exact huv_s (p9 cs hle (by omega))
                  dsimp [liftFun];rw [dif_pos hu,dif_neg hv];rw [hagree ψ hx_ys u hu hud];have hcov_s:=qt cs hcov_uv hud hvd;have ht' : cs.IsReflection (cs.simple i*t*cs.simple i):=by
                    have h:=ht.conj (cs.simple i);rwa [cs.inv_simple] at h
                  have hv_eq : v.val*cs.simple i=(u.val*cs.simple i)*(cs.simple i*t*cs.simple i):=by
                    rw [huv];simp [mul_assoc]
                  obtain ⟨c₀,hc₀⟩:=ψ.2.2
                    ⟨u.val*cs.simple i,hws_mem u hud⟩
                    ⟨v.val*cs.simple i,hws_mem v hvd⟩
                    (cs.simple i*t*cs.simple i) ht' hv_eq hcov_s.2
                  obtain ⟨σ,hσ⟩:=qh cs i ht;refine ⟨c₀*σ,?_⟩;rw [← map_sub,hc₀,map_smul,hσ,mul_smul]
            ·
              have hv : ¬ BruhatLE cs v.val (y*cs.simple i) :=
                fun h=>hu (p2 cs hcov_uv.1 h)
              dsimp [liftFun];rw [dif_neg hu,dif_neg hv];have hud:=hnot_ys_desc u hu;have hvd:=hnot_ys_desc v hv;have hcov_s:=qt cs hcov_uv hud hvd;have ht' : cs.IsReflection (cs.simple i*t*cs.simple i):=by
                have h:=ht.conj (cs.simple i);rwa [cs.inv_simple] at h
              have hv_eq : v.val*cs.simple i=(u.val*cs.simple i)*(cs.simple i*t*cs.simple i):=by
                rw [huv];simp [mul_assoc]
              obtain ⟨c₀,hc₀⟩:=ψ.2.2
                ⟨u.val*cs.simple i,hws_mem u hud⟩
                ⟨v.val*cs.simple i,hws_mem v hvd⟩
                (cs.simple i*t*cs.simple i) ht' hv_eq hcov_s.2
              obtain ⟨σ,hσ⟩:=qh cs i ht;refine ⟨c₀*σ,?_⟩;rw [← map_sub,hc₀,map_smul,hσ,mul_smul]
        let liftMap : pm cs hxs_ys →ₗ[ℝ] pm cs hxy :=
          { toFun:=fun ψ=>⟨liftFun ψ,hlift_mem ψ⟩
            map_add':=fun ψ₁ ψ₂=>by
              apply Subtype.ext;funext w;dsimp [liftFun]
              split_ifs with h
              · change (ψ₁.val _+ψ₂.val _) - (ψ₁.val _+ψ₂.val _) =
                    (ψ₁.val _ - ψ₁.val _)+(ψ₂.val _ - ψ₂.val _)
                abel
              · exact map_add (pj M i) _ _
            map_smul':=fun r ψ=>by
              apply Subtype.ext;funext w;dsimp [liftFun]
              split_ifs with h
              · exact (smul_sub r _ _).symm
              · exact map_smul (pj M i) r _ }
        have hlift_inj : Function.Injective liftMap:=by
          rw [injective_iff_map_eq_zero];intro ψ h0;by_cases hx_ys : BruhatLE cs x (y*cs.simple i)
          ·
            obtain ⟨C₀⟩:=q4 cs hx_ys;have hxs_cov : p3 cs (x*cs.simple i) x:=⟨hxs_le_x,hxs_len.symm⟩
            let C' : MaxChain cs (x*cs.simple i) (y*cs.simple i)
                ((cs.length (y*cs.simple i) - cs.length x)+1) :=
              { pts:=fun k=>if h : k.val=0 then x*cs.simple i else C₀.pts ⟨k.val - 1,by omega⟩
                bot:=by simp
                top:=by simp [C₀.top]
                cov:=fun k=>by
                  by_cases hk0 : k.val=0
                  · have h1 : k.castSucc.val=0:=hk0
                    have h2 : k.succ.val≠0:=by simp
                    simp only [h1,h2,↓reduceDIte]
                    have h0' : (⟨k.succ.val - 1,by omega⟩ :
                        Fin (cs.length (y*cs.simple i) - cs.length x+1))=0:=by
                      ext;simp [hk0]
                    rw [h0',C₀.bot];exact hxs_cov
                  · have h1 : k.castSucc.val≠0:=hk0
                    have h2 : k.succ.val≠0:=by simp
                    simp only [h1,h2,↓reduceDIte];have hcov:=C₀.cov ⟨k.val - 1,by omega⟩
                    have hcs : (⟨k.val - 1,by omega⟩ :
                        Fin (cs.length (y*cs.simple i) - cs.length x)).castSucc =
                        ⟨k.castSucc.val - 1,by omega⟩:=Fin.ext rfl
                    have hsc : (⟨k.val - 1,by omega⟩ :
                        Fin (cs.length (y*cs.simple i) - cs.length x)).succ =
                        ⟨k.succ.val - 1,by omega⟩:=Fin.ext (by simp;omega)
                    rwa [hcs,hsc] at hcov }
            have hy_not : ¬ BruhatLE cs y (y*cs.simple i):=by
              intro h;have:=pa cs h;omega
            have hys_zero : ψ.val ⟨y*cs.simple i,hxs_ys,p7 cs _⟩=0:=by
              have hval:=congrFun (congrArg Subtype.val h0) ⟨y,hxy,p7 cs y⟩;dsimp [liftMap,liftFun] at hval;rw [dif_neg hy_not] at hval;exact (pj M i).injective (by rw [map_zero];exact hval)
            have hx_zero : ψ.val ⟨x,hxs_le_x,hx_ys⟩=0:=by
              have hys_y : BruhatLE cs (y*cs.simple i) y:=by
                have h:=pc cs (w:=y*cs.simple i) (i:=i)
                  (by rw [cs.simple_mul_simple_cancel_right];exact hys)
                rwa [cs.simple_mul_simple_cancel_right] at h
              have hval:=congrFun (congrArg Subtype.val h0) ⟨y*cs.simple i,hx_ys,hys_y⟩;dsimp [liftMap,liftFun] at hval;rw [dif_pos (p7 cs _),hys_zero,zero_sub,neg_eq_zero] at hval;exact hval
            have hlo_zero : ∀ w : Interval cs x (y*cs.simple i),
                ψ.val ⟨w.val,p2 cs hxs_le_x w.2.1,w.2.2⟩=0:=by
              intro w;have hw_y : BruhatLE cs w.val y :=
                p2 cs w.2.2 (by
                  have h:=pc cs (w:=y*cs.simple i) (i:=i)
                    (by rw [cs.simple_mul_simple_cancel_right];exact hys)
                  rwa [cs.simple_mul_simple_cancel_right] at h)
              have hval:=congrFun (congrArg Subtype.val h0) ⟨w.val,w.2.1,hw_y⟩;dsimp [liftMap,liftFun] at hval;rw [dif_pos w.2.2,hx_zero,sub_zero] at hval;exact hval
            apply qj cs hxs_ys C';rw [map_zero];ext k;have hspec:=q9 cs hxs_ys
              ⟨C'.pts k.castSucc,C'.mem_interval cs k.castSucc⟩
              ⟨C'.pts k.succ,C'.mem_interval cs k.succ⟩ (C'.cov k) ψ
            have hpt0 : ∀ j : Fin ((cs.length (y*cs.simple i) - cs.length x+1)+1),
                ψ.val ⟨C'.pts j,C'.mem_interval cs j⟩=0:=by
              intro j;by_cases hj : j.val=0
              · have hj0 : j=0:=Fin.ext hj
                subst hj0
                have hsub : (⟨C'.pts 0,C'.mem_interval cs 0⟩ :
                    Interval cs (x*cs.simple i) (y*cs.simple i)) =
                    ⟨x*cs.simple i,p7 cs _,hxs_ys⟩:=Subtype.ext C'.bot
                rw [hsub];exact ψ.2.1
              · have hpt : C'.pts j=C₀.pts ⟨j.val - 1,by omega⟩:=by
                  simp [C',hj]
                have hmem:=C₀.mem_interval cs ⟨j.val - 1,by omega⟩
                have hsub : (⟨C'.pts j,C'.mem_interval cs j⟩ :
                    Interval cs (x*cs.simple i) (y*cs.simple i)) =
                    ⟨C₀.pts ⟨j.val - 1,by omega⟩,p2 cs hxs_le_x hmem.1,hmem.2⟩ :=
                  Subtype.ext hpt
                rw [hsub];exact hlo_zero ⟨C₀.pts ⟨j.val - 1,by omega⟩,hmem⟩
            rw [hpt0 k.succ,hpt0 k.castSucc,sub_self] at hspec;have hne : p0 cs ((C'.pts k.castSucc)⁻¹*C'.pts k.succ)≠0:=by
              obtain ⟨t,ht,hvt,_⟩:=(pl cs _ _).mp (C'.cov k);have hteq : (C'.pts k.castSucc)⁻¹*C'.pts k.succ=t:=by
                rw [hvt,inv_mul_cancel_left]
              rw [hteq];exact (p6 cs ht).1.1
            exact (smul_eq_zero.mp hspec.symm).resolve_right hne
          ·
            apply Subtype.ext;funext z;have hza : cs.length z.val < cs.length (z.val*cs.simple i):=by
              by_contra hge_z;have hzd : cs.length (z.val*cs.simple i) < cs.length z.val:=by
                rcases cs.length_mul_simple z.val i with h1 | h1 <;> omega
              have hx_lt : cs.length (x*cs.simple i) < cs.length (x*cs.simple i*cs.simple i):=by
                rw [cs.simple_mul_simple_cancel_right];exact hxs_desc
              have hxz : BruhatLE cs x z.val:=by
                have h:=(p8 cs z.2.1 hzd hx_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h
              exact hx_ys (p2 cs hxz z.2.2)
            have hzs_x : BruhatLE cs x (z.val*cs.simple i):=by
              have hzs_desc : cs.length (z.val*cs.simple i*cs.simple i) < cs.length (z.val*cs.simple i):=by
                rw [cs.simple_mul_simple_cancel_right];exact hza
              have hx_lt : cs.length (x*cs.simple i) < cs.length (x*cs.simple i*cs.simple i):=by
                rw [cs.simple_mul_simple_cancel_right];exact hxs_desc
              have h:=(p8 cs
                (p2 cs z.2.1 (pc cs hza)) hzs_desc hx_lt).2
              rwa [cs.simple_mul_simple_cancel_right] at h
            have hzs_y : BruhatLE cs (z.val*cs.simple i) y:=by
              have hys_y : BruhatLE cs (y*cs.simple i) y:=by
                have h:=pc cs (w:=y*cs.simple i) (i:=i)
                  (by rw [cs.simple_mul_simple_cancel_right];exact hys)
                rwa [cs.simple_mul_simple_cancel_right] at h
              exact (p8 cs (p2 cs z.2.2 hys_y) hys hza).2
            have hzs_not : ¬ BruhatLE cs (z.val*cs.simple i) (y*cs.simple i) :=
              fun h=>hx_ys (p2 cs hzs_x h)
            have hval:=congrFun (congrArg Subtype.val h0) ⟨z.val*cs.simple i,hzs_x,hzs_y⟩;dsimp [liftMap,liftFun] at hval;rw [dif_neg hzs_not] at hval
            have hsub : (⟨z.val*cs.simple i*cs.simple i,
                hws_mem ⟨z.val*cs.simple i,hzs_x,hzs_y⟩
                  (hnot_ys_desc ⟨z.val*cs.simple i,hzs_x,hzs_y⟩ hzs_not)⟩ :
                Interval cs (x*cs.simple i) (y*cs.simple i))=z :=
              Subtype.ext (by dsimp only;exact cs.simple_mul_simple_cancel_right (w:=z.val) i)
            rw [hsub] at hval;exact (pj M i).injective (by rw [hval];simp)
        have hfin:=LinearMap.finrank_le_finrank_of_injective hlift_inj;omega
theorem r0 {x y : W} (hxy : BruhatLE cs x y)
    (hnle : rb cs x y) {n : ℕ} (C : MaxChain cs x y n) :
    Function.Bijective (r4 cs hxy C):=by
  have : Module.Finite ℝ (pm cs hxy):=(r5 cs hxy).1;have hn_eq : cs.length y - cs.length x=n:=by
    have h1:=C.length_pts cs ⟨n,Nat.lt_succ_self n⟩;rw [C.top] at h1;dsimp at h1;omega
  have hfr : Module.finrank ℝ (pm cs hxy)=Module.finrank ℝ (Fin n → ℝ):=by
    rw [zf cs hxy hnle,Module.finrank_fin_fun,hn_eq]
  have hsurj : Function.Surjective (r4 cs hxy C):=by
    rw [← LinearMap.range_eq_top];apply Submodule.eq_top_of_finrank_eq;rw [LinearMap.finrank_range_of_inj (qj cs hxy C),hfr]
  exact ⟨qj cs hxy C,hsurj⟩
end RootSections
section DihedralAndNoLongEdge
variable {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
def qv (x y : W) : Prop :=
  ∀ u t : W,cs.IsReflection t → BruhatLE cs x u → BruhatLE cs (u*t) y →
    cs.length (u*t)≠cs.length u+3
lemma w1 {x y u v : W} (h3 : qv cs x y)
    (hxu : BruhatLE cs x u) (hvy : BruhatLE cs v y) : qv cs u v:=by
  intro w t ht huw hwt;exact h3 w t ht (p2 cs hxu huw) (p2 cs hwt hvy)
lemma w2 {x y u : W} {i : I}
    (h3 : qv cs x y)
    (hys : cs.length (y*cs.simple i) < cs.length y)
    (hu_ys : BruhatLE cs u (y*cs.simple i))
    (hus : cs.length (u*cs.simple i) < cs.length u) :
    ¬ BruhatLE cs x (u*cs.simple i):=by
  intro hx_us;have hex : ∃ n : ℕ,∃ w : W,cs.length w=n∧BruhatLE cs u w ∧
      BruhatLE cs w (y*cs.simple i)∧cs.length w < cs.length (w*cs.simple i):=by
    refine ⟨cs.length (y*cs.simple i),y*cs.simple i,rfl,hu_ys,p7 cs _,?_⟩;rw [cs.simple_mul_simple_cancel_right];exact hys
  classical
  set m:=Nat.find hex;obtain ⟨w,hw_len,huw,hw_ys,hw_lt⟩:=Nat.find_spec hex;have huw_ne : u≠w:=by intro heq;subst heq;omega
  obtain ⟨w',huw',hw'w⟩:=qf cs huw huw_ne;obtain ⟨q,hq,hw_eq,hw_len_eq⟩:=(pl cs w' w).mp hw'w;have hw'_len_lt : cs.length w' < m:=by omega
  have hw's : cs.length (w'*cs.simple i) < cs.length w':=by
    by_contra hnot;have hw'_lt : cs.length w' < cs.length (w'*cs.simple i):=by
      rcases cs.length_mul_simple w' i with h1 | h1 <;> omega
    exact Nat.find_min hex hw'_len_lt
      ⟨w',rfl,huw',p2 cs hw'w.1 hw_ys,hw'_lt⟩
  have h1 : BruhatLE cs (u*cs.simple i) (w'*cs.simple i):=by
    have hu_lt : cs.length (u*cs.simple i) < cs.length (u*cs.simple i*cs.simple i):=by
      rw [cs.simple_mul_simple_cancel_right];exact hus
    have h_us_w' : BruhatLE cs (u*cs.simple i) w' :=
      p2 cs (by
        have h:=pc cs hu_lt
        rwa [cs.simple_mul_simple_cancel_right] at h) huw'
    exact (p8 cs h_us_w' hw's hu_lt).1
  have h_ws_y : BruhatLE cs (w*cs.simple i) y:=by
    have h_ys_y : BruhatLE cs (y*cs.simple i) y:=by
      have h:=pc cs (w:=y*cs.simple i) (i:=i)
        (by rw [cs.simple_mul_simple_cancel_right];exact hys)
      rwa [cs.simple_mul_simple_cancel_right] at h
    exact (p8 cs (p2 cs hw_ys h_ys_y) hys hw_lt).2
  have hq' : cs.IsReflection (cs.simple i*q*cs.simple i):=by
    have h:=hq.conj (cs.simple i);rwa [cs.inv_simple] at h
  have hmul : w'*cs.simple i*(cs.simple i*q*cs.simple i)=w*cs.simple i:=by
    rw [hw_eq];simp [mul_assoc]
  have hw's_len : cs.length (w'*cs.simple i)+1=cs.length w':=by
    rcases cs.length_mul_simple w' i with h1 | h1 <;> omega
  have hws_len : cs.length (w*cs.simple i)=cs.length w+1:=by
    rcases cs.length_mul_simple w i with h1 | h1 <;> omega
  have hbad:=h3 (w'*cs.simple i) (cs.simple i*q*cs.simple i) hq'
    (p2 cs hx_us h1) (by rw [hmul];exact h_ws_y)
  rw [hmul] at hbad;omega
lemma rs (w : W) (i : I) :
    cs.length (w*cs.simple i) % 2=(cs.length w+1) % 2:=by
  rcases cs.length_mul_simple w i with h | h <;> omega
lemma qg (u : W) {t : W} (ht : cs.IsReflection t) :
    cs.length (u*t) % 2=(cs.length u+1) % 2:=by
  have hmul : ∀ (a b : W),cs.length (a*b) % 2=(cs.length a+cs.length b) % 2:=by
    intro a b
    induction b using cs.simple_induction_right generalizing a with
    | one=>simp [cs.length_one]
    | mul_simple_right b i ih =>
      have h1:=rs cs (a*b) i;have h2:=rs cs b i;have h3:=ih a;rw [← mul_assoc];omega
  obtain ⟨w,i,rfl⟩:=ht;have hlen_inv : cs.length w⁻¹=cs.length w:=cs.length_inv w;have h1:=hmul u (w*cs.simple i*w⁻¹);have h2:=hmul (w*cs.simple i) w⁻¹;have h3:=rs cs w i;omega
theorem zk {u t : W} (ht : cs.IsReflection t)
    (hlong : cs.length u+3 ≤ cs.length (u*t)) :
    ∃ a r : W,cs.IsReflection r∧BruhatLE cs u a∧BruhatLE cs (a*r) (u*t) ∧
      cs.length (a*r)=cs.length a+3:=by
  by_contra hnone;have h3 : qv cs u (u*t):=by
    intro a r hr hua har hlen;exact hnone ⟨a,r,hr,hua,har,hlen⟩
  clear hnone
  suffices ∀ (L : ℕ) (u t : W),cs.length (u*t)=L → cs.IsReflection t →
      cs.length u+3 ≤ cs.length (u*t) → qv cs u (u*t) → False by
    exact this (cs.length (u*t)) u t rfl ht hlong h3
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u t hL ht hlong h3;by_cases heq3 : cs.length (u*t)=cs.length u+3
    · exact h3 u t ht (p7 cs u) (p7 cs (u*t)) heq3
    ·
      have hpar : cs.length (u*t)≠cs.length u+4:=by
        have hodd:=qg cs u ht;omega
      have hge5 : cs.length u+5 ≤ cs.length (u*t):=by omega
      have hv_ne : u*t≠1:=by
        intro h1;rw [h1,cs.length_one] at hge5;omega
      obtain ⟨i,hi⟩:=cs.exists_rightDescent_of_ne_one hv_ne;have hvs : cs.length (u*t*cs.simple i) < cs.length (u*t):=by
        rw [CoxeterSystem.IsRightDescent] at hi;exact hi
      have hvs_len : cs.length (u*t*cs.simple i)+1=cs.length (u*t):=by
        rcases cs.length_mul_simple (u*t) i with h1 | h1 <;> omega
      have ht' : cs.IsReflection (cs.simple i*t*cs.simple i):=by
        have h:=ht.conj (cs.simple i);rwa [cs.inv_simple] at h
      have hmul : (u*cs.simple i)*(cs.simple i*t*cs.simple i)=u*t*cs.simple i:=by
        simp [mul_assoc]
      have huv_le : BruhatLE cs u (u*t) :=
        pr cs u (u*t) |>.mpr
          (Relation.ReflTransGen.single ⟨t,ht,rfl,by omega⟩)
      by_cases hus : cs.length u < cs.length (u*cs.simple i)
      ·
        have hus_len : cs.length (u*cs.simple i)=cs.length u+1:=by
          rcases cs.length_mul_simple u i with h1 | h1 <;> omega
        have hu_us : BruhatLE cs u (u*cs.simple i):=pc cs hus;have hvs_v : BruhatLE cs (u*t*cs.simple i) (u*t):=by
          have h:=pc cs (w:=u*t*cs.simple i) (i:=i)
            (by rw [cs.simple_mul_simple_cancel_right];exact hvs)
          rwa [cs.simple_mul_simple_cancel_right] at h
        have h3_sub : qv cs (u*cs.simple i) (u*t*cs.simple i) :=
          w1 cs h3 hu_us hvs_v
        exact ih (cs.length (u*t*cs.simple i)) (by omega)
          (u*cs.simple i) (cs.simple i*t*cs.simple i)
          (by rw [hmul]) ht' (by rw [hmul];omega) (by rw [hmul];exact h3_sub)
      ·
        have hus_desc : cs.length (u*cs.simple i) < cs.length u:=by
          rcases cs.length_mul_simple u i with h1 | h1 <;> omega
        have hus_len : cs.length (u*cs.simple i)+1=cs.length u:=by
          rcases cs.length_mul_simple u i with h1 | h1 <;> omega
        have hnot3 : ¬ qv cs (u*cs.simple i) (u*t*cs.simple i):=by
          intro h3_s;exact ih (cs.length (u*t*cs.simple i)) (by omega)
            (u*cs.simple i) (cs.simple i*t*cs.simple i)
            (by rw [hmul]) ht' (by rw [hmul];omega) (by rw [hmul];exact h3_s)
        unfold qv at hnot3;push Not at hnot3;obtain ⟨a,r,hr,hus_a,har_vs,hlen_ar⟩:=hnot3;have hus_lt : cs.length (u*cs.simple i) < cs.length (u*cs.simple i*cs.simple i):=by
          rw [cs.simple_mul_simple_cancel_right];exact hus_desc
        have hvs_v : BruhatLE cs (u*t*cs.simple i) (u*t):=by
          have h:=pc cs (w:=u*t*cs.simple i) (i:=i)
            (by rw [cs.simple_mul_simple_cancel_right];exact hvs)
          rwa [cs.simple_mul_simple_cancel_right] at h
        by_cases has : cs.length (a*cs.simple i) < cs.length a
        ·
          have hu_a : BruhatLE cs u a:=by
            have h:=(p8 cs hus_a has hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h
          exact h3 a r hr hu_a (p2 cs har_vs hvs_v) hlen_ar
        ·
          have ha_lt : cs.length a < cs.length (a*cs.simple i):=by
            rcases cs.length_mul_simple a i with h1 | h1 <;> omega
          have ha_len : cs.length (a*cs.simple i)=cs.length a+1:=by
            rcases cs.length_mul_simple a i with h1 | h1 <;> omega
          have hu_as : BruhatLE cs u (a*cs.simple i):=by
            have h1:=p2 cs hus_a (pc cs ha_lt);have h2 : cs.length (a*cs.simple i*cs.simple i) < cs.length (a*cs.simple i):=by
              rw [cs.simple_mul_simple_cancel_right];exact ha_lt
            have h3':=(p8 cs h1 h2 hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h3'
          by_cases hars : cs.length (a*r*cs.simple i) < cs.length (a*r)
          ·
            have hars_len : cs.length (a*r*cs.simple i)+1=cs.length (a*r):=by
              rcases cs.length_mul_simple (a*r) i with h1 | h1 <;> omega
            have hr' : cs.IsReflection (cs.simple i*r*cs.simple i):=by
              have h:=hr.conj (cs.simple i);rwa [cs.inv_simple] at h
            have hmul_r : (a*cs.simple i)*(cs.simple i*r*cs.simple i)=a*r*cs.simple i:=by
              simp [mul_assoc]
            have has_ars : BruhatLE cs (a*cs.simple i) (a*r*cs.simple i) :=
              ((pl cs (a*cs.simple i) (a*r*cs.simple i)).mpr
                ⟨cs.simple i*r*cs.simple i,hr',hmul_r.symm,by omega⟩).1
            exact w2 cs h3 hvs har_vs hars (p2 cs hu_as has_ars)
          ·
            have har_lt : cs.length (a*r) < cs.length (a*r*cs.simple i):=by
              rcases cs.length_mul_simple (a*r) i with h1 | h1 <;> omega
            have har_len : cs.length (a*r*cs.simple i)=cs.length (a*r)+1:=by
              rcases cs.length_mul_simple (a*r) i with h1 | h1 <;> omega
            have hars_v : BruhatLE cs (a*r*cs.simple i) (u*t) :=
              (p8 cs (p2 cs har_vs hvs_v) hvs har_lt).2
            have hr' : cs.IsReflection (cs.simple i*r*cs.simple i):=by
              have h:=hr.conj (cs.simple i);rwa [cs.inv_simple] at h
            have hmul_r : (a*cs.simple i)*(cs.simple i*r*cs.simple i)=a*r*cs.simple i:=by
              simp [mul_assoc]
            exact h3 (a*cs.simple i) (cs.simple i*r*cs.simple i) hr'
              hu_as (by rw [hmul_r];exact hars_v) (by rw [hmul_r];omega)
theorem z9 {u t : W} (ht : cs.IsReflection t)
    (hlen3 : cs.length (u*t)=cs.length u+3) :
    ∃ (w₁ w₂ : W) (V : Submodule ℝ (I →₀ ℝ)),
      Module.Finite ℝ V∧Module.finrank ℝ V ≤ 2 ∧
      p3 cs u w₁∧p3 cs w₁ w₂∧p3 cs w₂ (u*t) ∧
      p0 cs (u⁻¹*w₁) ∈ V∧p0 cs (w₁⁻¹*w₂) ∈ V ∧
      p0 cs (w₂⁻¹*(u*t)) ∈ V:=by
  suffices ∀ (L : ℕ) (u t : W),cs.length (u*t)=L → cs.IsReflection t →
      cs.length (u*t)=cs.length u+3 →
      ∃ (w₁ w₂ : W) (V : Submodule ℝ (I →₀ ℝ)),
        Module.Finite ℝ V∧Module.finrank ℝ V ≤ 2 ∧
        p3 cs u w₁∧p3 cs w₁ w₂∧p3 cs w₂ (u*t) ∧
        p0 cs (u⁻¹*w₁) ∈ V∧p0 cs (w₁⁻¹*w₂) ∈ V ∧
        p0 cs (w₂⁻¹*(u*t)) ∈ V by
    exact this (cs.length (u*t)) u t rfl ht hlen3
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u t hL ht hlen3;have hv_ne : u*t≠1:=by
      intro h1;rw [h1,cs.length_one] at hlen3;omega
    obtain ⟨i,hi⟩:=cs.exists_rightDescent_of_ne_one hv_ne;have hvs : cs.length (u*t*cs.simple i) < cs.length (u*t):=by
      rw [CoxeterSystem.IsRightDescent] at hi;exact hi
    have hvs_len : cs.length (u*t*cs.simple i)+1=cs.length (u*t):=by
      rcases cs.length_mul_simple (u*t) i with h1 | h1 <;> omega
    have ht' : cs.IsReflection (cs.simple i*t*cs.simple i):=by
      have h:=ht.conj (cs.simple i);rwa [cs.inv_simple] at h
    have hmul : (u*cs.simple i)*(cs.simple i*t*cs.simple i)=u*t*cs.simple i:=by
      simp [mul_assoc]
    by_cases hus : cs.length u < cs.length (u*cs.simple i)
    ·
      have hus_len : cs.length (u*cs.simple i)=cs.length u+1:=by
        rcases cs.length_mul_simple u i with h1 | h1 <;> omega
      let V : Submodule ℝ (I →₀ ℝ) :=
        Submodule.span ℝ {p0 cs (cs.simple i),p0 cs t}
      have hfiniteV : Module.Finite ℝ V :=
        Module.Finite.span_of_finite ℝ (Set.toFinite _)
      have hfinV : Module.finrank ℝ V ≤ 2:=by
        classical
        have hle:=finrank_span_le_card (R:=ℝ)
          ({p0 cs (cs.simple i),p0 cs t} : Set (I →₀ ℝ))
        have hcard : ({p0 cs (cs.simple i),p0 cs t} : Set (I →₀ ℝ)).toFinset.card ≤ 2:=by
          rw [Set.toFinset_insert,Set.toFinset_singleton];exact (Finset.card_insert_le _ _).trans (by simp)
        exact hle.trans hcard
      have hcov1 : p3 cs u (u*cs.simple i) :=
        ⟨pc cs hus,hus_len⟩
      have hcov2 : p3 cs (u*cs.simple i) (u*t*cs.simple i) :=
        (pl cs _ _).mpr ⟨cs.simple i*t*cs.simple i,ht',hmul.symm,by omega⟩
      have hcov3 : p3 cs (u*t*cs.simple i) (u*t) :=
        ⟨by have h:=pc cs (w:=u*t*cs.simple i) (i:=i)
              (by rw [cs.simple_mul_simple_cancel_right];exact hvs)
            rwa [cs.simple_mul_simple_cancel_right] at h,hvs_len.symm⟩
      have hαs_mem : p0 cs (cs.simple i) ∈ V:=Submodule.subset_span (by simp)
      have hαt_mem : p0 cs t ∈ V:=Submodule.subset_span (by simp)
      have hαt'_mem : p0 cs (cs.simple i*t*cs.simple i) ∈ V:=by
        obtain ⟨σ,hσ⟩:=qh cs i ht;have hinv : p0 cs (cs.simple i*t*cs.simple i) =
            pj M i (σ • p0 cs t):=by
          rw [← hσ,qm]
        rw [hinv,map_smul,pw,← q6 cs i];exact V.smul_mem σ (V.sub_mem hαt_mem (V.smul_mem _ hαs_mem))
      refine ⟨u*cs.simple i,u*t*cs.simple i,V,hfiniteV,hfinV,hcov1,hcov2,hcov3,?_,?_,?_⟩
      · simpa [inv_mul_cancel_left] using hαs_mem
      · have h2eq : (u*cs.simple i)⁻¹*(u*t*cs.simple i)=cs.simple i*t*cs.simple i:=by
          rw [← hmul,inv_mul_cancel_left]
        rw [h2eq];exact hαt'_mem
      · have h3eq : (u*t*cs.simple i)⁻¹*(u*t)=cs.simple i:=by
          simp [mul_assoc,cs.inv_simple]
        rw [h3eq];exact hαs_mem
    ·
      have hus_desc : cs.length (u*cs.simple i) < cs.length u:=by
        rcases cs.length_mul_simple u i with h1 | h1 <;> omega
      have hus_len : cs.length (u*cs.simple i)+1=cs.length u:=by
        rcases cs.length_mul_simple u i with h1 | h1 <;> omega
      obtain ⟨w₁,w₂,V',hfiniteV',hfinV',hc1,hc2,hc3,hr1,hr2,hr3⟩ :=
        ih (cs.length (u*t*cs.simple i)) (by omega)
          (u*cs.simple i) (cs.simple i*t*cs.simple i)
          (by rw [hmul]) ht' (by rw [hmul];omega)
      rw [hmul] at hc3 hr3;have hvs_cov : p3 cs (u*t*cs.simple i) (u*t) :=
        ⟨by have h:=pc cs (w:=u*t*cs.simple i) (i:=i)
              (by rw [cs.simple_mul_simple_cancel_right];exact hvs)
            rwa [cs.simple_mul_simple_cancel_right] at h,hvs_len.symm⟩
      have hvs_eq : (u*t*cs.simple i)⁻¹*(u*t)=cs.simple i:=by
        simp [mul_assoc,cs.inv_simple]
      by_cases hw1s : cs.length (w₁*cs.simple i) < cs.length w₁
      ·
        have hus_lt : cs.length (u*cs.simple i) < cs.length (u*cs.simple i*cs.simple i):=by
          rw [cs.simple_mul_simple_cancel_right];exact hus_desc
        have hu_le_w1 : BruhatLE cs u w₁:=by
          have h:=(p8 cs hc1.1 hw1s hus_lt).2;rwa [cs.simple_mul_simple_cancel_right] at h
        have hw1_eq : w₁=u :=
          (p9 cs hu_le_w1 (by have:=hc1.2;omega)).symm
        have hαs_mem : p0 cs (cs.simple i) ∈ V':=by
          have h1eq : (u*cs.simple i)⁻¹*w₁=cs.simple i:=by
            rw [hw1_eq];simp [mul_assoc,cs.inv_simple]
          rwa [h1eq] at hr1
        refine ⟨w₂,u*t*cs.simple i,V',hfiniteV',hfinV',hw1_eq ▸ hc2,hc3,hvs_cov,?_,hr3,?_⟩
        · rwa [← hw1_eq]
        · rw [hvs_eq];exact hαs_mem
      ·
        have hw1_lt : cs.length w₁ < cs.length (w₁*cs.simple i):=by
          rcases cs.length_mul_simple w₁ i with h1 | h1 <;> omega
        have hw1_len : cs.length (w₁*cs.simple i)=cs.length w₁+1:=by
          rcases cs.length_mul_simple w₁ i with h1 | h1 <;> omega
        by_cases hw2s : cs.length (w₂*cs.simple i) < cs.length w₂
        ·
          have hw2_eq : w₂=w₁*cs.simple i:=by
            have h:=(p8 cs hc2.1 hw2s hw1_lt).2;exact (p9 cs h (by have:=hc2.2;omega)).symm
          have hαs_mem : p0 cs (cs.simple i) ∈ V':=by
            have h2eq : w₁⁻¹*w₂=cs.simple i:=by rw [hw2_eq,inv_mul_cancel_left]
            rwa [h2eq] at hr2
          obtain ⟨r₁,hr₁_refl,hw1_eq_r1,_⟩:=(pl cs _ _).mp hc1;have hr1_eq : (u*cs.simple i)⁻¹*w₁=r₁:=by rw [hw1_eq_r1,inv_mul_cancel_left]
          have hr1_mem : p0 cs r₁ ∈ V':=by rwa [hr1_eq] at hr1
          have hr1'_refl : cs.IsReflection (cs.simple i*r₁*cs.simple i):=by
            have h:=hr₁_refl.conj (cs.simple i);rwa [cs.inv_simple] at h
          have hu_w2_eq : w₂=u*(cs.simple i*r₁*cs.simple i):=by
            rw [hw2_eq,hw1_eq_r1];simp [mul_assoc]
          have hcov_u_w2 : p3 cs u w₂ :=
            (pl cs u w₂).mpr ⟨cs.simple i*r₁*cs.simple i,hr1'_refl,hu_w2_eq,
              by have:=hc1.2;have:=hc2.2;omega⟩
          have hr1'_mem : p0 cs (cs.simple i*r₁*cs.simple i) ∈ V':=by
            obtain ⟨σ,hσ⟩:=qh cs i hr₁_refl;have hinv : p0 cs (cs.simple i*r₁*cs.simple i) =
                pj M i (σ • p0 cs r₁):=by
              rw [← hσ,qm]
            rw [hinv,map_smul,pw,← q6 cs i];exact V'.smul_mem σ (V'.sub_mem hr1_mem (V'.smul_mem _ hαs_mem))
          refine ⟨w₂,u*t*cs.simple i,V',hfiniteV',hfinV',hcov_u_w2,hc3,hvs_cov,?_,hr3,?_⟩
          · have : u⁻¹*w₂=cs.simple i*r₁*cs.simple i:=by
              rw [hu_w2_eq,inv_mul_cancel_left]
            rw [this];exact hr1'_mem
          · rw [hvs_eq];exact hαs_mem
        ·
          have hw2_lt : cs.length w₂ < cs.length (w₂*cs.simple i):=by
            rcases cs.length_mul_simple w₂ i with h1 | h1 <;> omega
          have hw2_len : cs.length (w₂*cs.simple i)=cs.length w₂+1:=by
            rcases cs.length_mul_simple w₂ i with h1 | h1 <;> omega
          let V : Submodule ℝ (I →₀ ℝ):=V'.map (pj M i).toLinearMap
          have hfiniteV : Module.Finite ℝ V:=by
            have:=hfiniteV';exact Module.Finite.equiv (V'.equivMapOfInjective (pj M i).toLinearMap (pj M i).injective)
          have hfinV : Module.finrank ℝ V ≤ 2:=by
            have h1 : Module.finrank ℝ V=Module.finrank ℝ V' :=
              LinearEquiv.finrank_map_eq (pj M i) V'
            omega
          have hconj_cov : ∀ {a b : W},p3 cs a b →
              cs.length a < cs.length (a*cs.simple i) →
              cs.length b < cs.length (b*cs.simple i) →
              p3 cs (a*cs.simple i) (b*cs.simple i) ∧
              (p0 cs (a⁻¹*b) ∈ V' →
                p0 cs ((a*cs.simple i)⁻¹*(b*cs.simple i)) ∈ V):=by
            intro a b hcab ha_lt hb_lt;obtain ⟨r,hr_refl,hbeq,hblen⟩:=(pl cs a b).mp hcab;have ha_l : cs.length (a*cs.simple i)=cs.length a+1:=by
              rcases cs.length_mul_simple a i with h1 | h1 <;> omega
            have hb_l : cs.length (b*cs.simple i)=cs.length b+1:=by
              rcases cs.length_mul_simple b i with h1 | h1 <;> omega
            have hr' : cs.IsReflection (cs.simple i*r*cs.simple i):=by
              have h:=hr_refl.conj (cs.simple i);rwa [cs.inv_simple] at h
            have hbeq' : b*cs.simple i=(a*cs.simple i)*(cs.simple i*r*cs.simple i):=by
              rw [hbeq];simp [mul_assoc]
            refine ⟨(pl cs _ _).mpr ⟨cs.simple i*r*cs.simple i,hr',hbeq',by omega⟩,?_⟩
            intro hmem;have hab_eq : a⁻¹*b=r:=by rw [hbeq,inv_mul_cancel_left]
            have hab'_eq : (a*cs.simple i)⁻¹*(b*cs.simple i)=cs.simple i*r*cs.simple i:=by
              rw [hbeq',inv_mul_cancel_left]
            rw [hab_eq] at hmem;rw [hab'_eq];obtain ⟨σ,hσ⟩:=qh cs i hr_refl;have hinv : p0 cs (cs.simple i*r*cs.simple i) =
                pj M i (σ • p0 cs r):=by
              rw [← hσ,qm]
            rw [hinv];exact ⟨σ • p0 cs r,V'.smul_mem σ hmem,rfl⟩
          have hus_lt : cs.length (u*cs.simple i) < cs.length (u*cs.simple i*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hus_desc
          have hvs_lt : cs.length (u*t*cs.simple i) < cs.length (u*t*cs.simple i*cs.simple i):=by
            rw [cs.simple_mul_simple_cancel_right];exact hvs
          obtain ⟨hc1',hm1'⟩:=hconj_cov hc1 hus_lt hw1_lt;obtain ⟨hc2',hm2'⟩:=hconj_cov hc2 hw1_lt hw2_lt;obtain ⟨hc3',hm3'⟩:=hconj_cov hc3 hw2_lt hvs_lt;rw [cs.simple_mul_simple_cancel_right] at hc1' hc3';have h1mem : p0 cs (u⁻¹*(w₁*cs.simple i)) ∈ V:=by
            have:=hm1' hr1;rwa [cs.simple_mul_simple_cancel_right] at this
          have h3mem : p0 cs ((w₂*cs.simple i)⁻¹*(u*t)) ∈ V:=by
            have:=hm3' hr3;rwa [cs.simple_mul_simple_cancel_right] at this
          exact ⟨w₁*cs.simple i,w₂*cs.simple i,V,hfiniteV,hfinV,hc1',hc2',hc3',
            h1mem,hm2' hr2,h3mem⟩
lemma qo {r q : W} (hr : cs.IsReflection r) (hq : cs.IsReflection q) :
    p1 cs r (p0 cs q)=p0 cs (r*q*r) ∨
    p1 cs r (p0 cs q)=-p0 cs (r*q*r):=by
  have hr_inv : r⁻¹=r:=hr.inv;have hqr : cs.IsReflection (r*q*r):=by
    have h:=hq.conj r;rwa [hr_inv] at h
  have hform : p4 M (p1 cs r (p0 cs q)) (p1 cs r (p0 cs q))=1:=by
    rw [pn];exact (p6 cs hq).2.1
  have hact : ∀ v : I →₀ ℝ,p1 cs (r*q*r) v =
      v - (2*p4 M v (p1 cs r (p0 cs q))) • p1 cs r (p0 cs q):=by
    intro v;have h1 : p1 cs (r*q*r) v=p1 cs r (p1 cs q (p1 cs r v)):=by
      simp [map_mul]
    rw [h1,(p6 cs hq).2.2,map_sub,map_smul];have hrr : p1 cs r (p1 cs r v)=v:=by
      calc p1 cs r (p1 cs r v)=p1 cs (r*r) v:=by simp [map_mul]
        _=v:=by rw [hr.mul_self,map_one];rfl
    rw [hrr];have hc : p4 M (p1 cs r v) (p0 cs q) =
        p4 M v (p1 cs r (p0 cs q)):=by
      calc p4 M (p1 cs r v) (p0 cs q)
         =p4 M (p1 cs r (p1 cs r v)) (p1 cs r (p0 cs q)) :=
            (pn cs r _ _).symm
        _=p4 M v (p1 cs r (p0 cs q)):=by rw [hrr]
    rw [hc]
  rcases pg cs r hq with hpos | hneg
  · left
    exact q8 cs hqr hpos hform hact
  · right
    have hform' : p4 M (-p1 cs r (p0 cs q)) (-p1 cs r (p0 cs q))=1:=by
      rw [← neg_one_smul ℝ (p1 cs r (p0 cs q)),
          ph,po,hform];ring
    have hact' : ∀ v : I →₀ ℝ,p1 cs (r*q*r) v =
        v - (2*p4 M v (-p1 cs r (p0 cs q))) • (-p1 cs r (p0 cs q)):=by
      intro v
      rw [hact v,← neg_one_smul ℝ (p1 cs r (p0 cs q)),
          po,smul_smul];ring_nf
    have heq:=q8 cs hqr hneg hform' hact';rw [← heq,neg_neg]
lemma ws {r q : W} (hr : cs.IsReflection r) (hq : cs.IsReflection q)
    (heq : p0 cs r=p0 cs q) : r=q:=by
  apply re cs;ext v;rw [(p6 cs hr).2.2,(p6 cs hq).2.2,heq]
lemma rx {r q : W} (hr : cs.IsReflection r) (hq : cs.IsReflection q)
    {c : ℝ} (hc : p0 cs r=c • p0 cs q) : r=q:=by
  have h1 : p4 M (p0 cs r) (p0 cs r)=1:=(p6 cs hr).2.1;have h2 : p4 M (p0 cs q) (p0 cs q)=1:=(p6 cs hq).2.1;rw [hc,ph,po,h2] at h1;have hc_sq : c=1∨c=-1:=mul_self_eq_one_iff.mp (by linarith)
  rcases hc_sq with rfl | rfl
  · rw [one_smul] at hc;exact ws cs hr hq hc
  · rw [neg_one_smul] at hc
    exfalso;exact (p6 cs hr).1.not_neg (by rw [hc,neg_neg];exact (p6 cs hq).1)
lemma pf (z : W) {t : W} (ht : cs.IsReflection t) :
    cs.length (z*t) < cs.length z↔posEta (p1 cs z (p0 cs t)) < 0:=by
  rw [q2 cs z ht];constructor
  · intro hneg
    have hpos:=pb hneg;rw [map_neg] at hpos;linarith
  · intro hlt
    rcases pg cs z ht with hpos | hneg
    · exfalso;have:=pb hpos;linarith
    · exact hneg
def z1 (r₁ r₂ : W) (b : Bool) : W:=if b then r₁ else r₂
def qp (r₁ r₂ : W) (b : Bool) (n : ℕ) : W :=
  (Nat.rec (motive:=fun _=>Bool → W) (fun _=>1)
    (fun _ ih c=>ih (!c)*z1 r₁ r₂ c) n) b
lemma wt (r₁ r₂ : W) (b : Bool) : qp r₁ r₂ b 0=1:=rfl
lemma z6 (r₁ r₂ : W) (b : Bool) (n : ℕ) :
    qp r₁ r₂ b (n+1)=qp r₁ r₂ (!b) n*z1 r₁ r₂ b:=rfl
structure DihedralCosetData (u : W) (V : Submodule ℝ (I →₀ ℝ)) where
  w₀ : W
  r₁ : W
  r₂ : W
  ψ : V → ℝ
  hψ_add : ∀ x y : V,ψ (x+y)=ψ x+ψ y
  hψ_smul : ∀ (a : ℝ) (x : V),ψ (a • x)=a*ψ x
  hr₁ : cs.IsReflection r₁∧p0 cs r₁ ∈ V
  hr₂ : cs.IsReflection r₂∧p0 cs r₂ ∈ V
  hr₁_ne_r₂ : r₁≠r₂
  hslope_min : ∀ {t : W} (ht : cs.IsReflection t∧p0 cs t ∈ V),
    ψ ⟨p0 cs r₁,hr₁.2⟩ / posEta (p0 cs r₁) ≤
    ψ ⟨p0 cs t,ht.2⟩ / posEta (p0 cs t)
  hslope_max : ∀ {t : W} (ht : cs.IsReflection t∧p0 cs t ∈ V),
    ψ ⟨p0 cs t,ht.2⟩ / posEta (p0 cs t) ≤
    ψ ⟨p0 cs r₂,hr₂.2⟩ / posEta (p0 cs r₂)
  hslope_inj : ∀ {r q : W} (hr : cs.IsReflection r∧p0 cs r ∈ V)
    (hq : cs.IsReflection q∧p0 cs q ∈ V),
    ψ ⟨p0 cs r,hr.2⟩ / posEta (p0 cs r) =
    ψ ⟨p0 cs q,hq.2⟩ / posEta (p0 cs q) → r=q
  hnonneg_comb : ∀ {t : W},(cs.IsReflection t∧p0 cs t ∈ V) →
    ∃ a b : ℝ,0 ≤ a∧0 ≤ b∧p0 cs t=a • p0 cs r₁+b • p0 cs r₂
  htits_V : ∀ {t : W},(cs.IsReflection t∧p0 cs t ∈ V) → ∀ x ∈ V,p1 cs t x ∈ V
  hconj_TV : ∀ {r q : W},(cs.IsReflection r∧p0 cs r ∈ V) →
    (cs.IsReflection q∧p0 cs q ∈ V) → cs.IsReflection (r*q*r)∧p0 cs (r*q*r) ∈ V
  hinvV_fin : ∀ z : W,{ t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length (z*t) < cs.length z }.Finite
  hinvV_w0 : { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length (w₀*t) < cs.length w₀ }=∅
  hpos_w0 : ∀ {t : W},(cs.IsReflection t∧p0 cs t ∈ V) → cs.length w₀ < cs.length (w₀*t)
  hu_WV : ∃ gu ∈ Subgroup.closure { t : W | cs.IsReflection t∧p0 cs t ∈ V },u=w₀*gu
  hinvV_mul_out : ∀ z : W,∀ {r : W},(r=r₁∨r=r₂) →
    r ∉ { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length (z*t) < cs.length z } →
    r ∈ { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length ((z*r)*t) < cs.length (z*r) } ∧
    { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length ((z*r)*t) < cs.length (z*r) }.ncard =
      { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length (z*t) < cs.length z }.ncard+1
  hinvV_all_of_both : ∀ z : W,
    r₁ ∈ { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length (z*t) < cs.length z } →
    r₂ ∈ { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length (z*t) < cs.length z } →
    { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length (z*t) < cs.length z } =
      { t : W | cs.IsReflection t∧p0 cs t ∈ V }
  hlen_of_ncard_lt : ∀ (n : ℕ) (z t : W),
    { q : W | (cs.IsReflection q∧p0 cs q ∈ V)∧cs.length (z*q) < cs.length z }.ncard=n →
    (cs.IsReflection t∧p0 cs t ∈ V) →
    { q : W | (cs.IsReflection q∧p0 cs q ∈ V)∧cs.length (z*q) < cs.length z }.ncard <
    { q : W | (cs.IsReflection q∧p0 cs q ∈ V)∧cs.length ((z*t)*q) < cs.length (z*t) }.ncard →
    cs.length z < cs.length (z*t)
  hncard_lt : ∀ {g t : W},
    g ∈ Subgroup.closure { q : W | cs.IsReflection q∧p0 cs q ∈ V } →
    (cs.IsReflection t∧p0 cs t ∈ V) →
    cs.length (w₀*g) < cs.length (w₀*g*t) →
    { q : W | (cs.IsReflection q∧p0 cs q ∈ V)∧cs.length ((w₀*g)*q) < cs.length (w₀*g) }.ncard <
    { q : W | (cs.IsReflection q∧p0 cs q ∈ V)∧cs.length ((w₀*g*t)*q) < cs.length (w₀*g*t) }.ncard
  hrepr : ∀ (k : ℕ) (g : W),
    g ∈ Subgroup.closure { q : W | cs.IsReflection q∧p0 cs q ∈ V } →
    { q : W | (cs.IsReflection q∧p0 cs q ∈ V)∧cs.length ((w₀*g)*q) < cs.length (w₀*g) }.ncard=k →
    ∃ b : Bool,w₀*g=w₀*qp r₁ r₂ b k
  halt_step_TV : ∀ (j : ℕ) (b b' : Bool),
    cs.IsReflection ((qp r₁ r₂ b j)⁻¹*qp r₁ r₂ b' (j+1)) ∧
    p0 cs ((qp r₁ r₂ b j)⁻¹*qp r₁ r₂ b' (j+1)) ∈ V
set_option maxHeartbeats 1200000 in
theorem zg {u : W} {V : Submodule ℝ (I →₀ ℝ)}
    (hfiniteV : Module.Finite ℝ V) (hfinV : Module.finrank ℝ V ≤ 2)
    {t₁ t₂ : W} (ht₁ : cs.IsReflection t₁) (ht₂ : cs.IsReflection t₂)
    (ht₁_mem : p0 cs t₁ ∈ V) (ht₂_mem : p0 cs t₂ ∈ V)
    (ht₁_ne_t₂ : t₁≠t₂) :
    Nonempty (DihedralCosetData cs u V):=by
  classical
  let T_V : Set W:={ t : W | cs.IsReflection t∧p0 cs t ∈ V }
  let W_V : Subgroup W:=Subgroup.closure T_V
  let invV : W → Set W:=fun z=>{ t : W | t ∈ T_V∧cs.length (z*t) < cs.length z }
  have ht₁_TV : t₁ ∈ T_V:=⟨ht₁,ht₁_mem⟩;have ht₂_TV : t₂ ∈ T_V:=⟨ht₂,ht₂_mem⟩;have htits_V : ∀ {t : W},t ∈ T_V → ∀ x ∈ V,p1 cs t x ∈ V:=by
    intro t ht x hx;rw [(p6 cs ht.1).2.2];exact V.sub_mem hx (V.smul_mem _ ht.2)
  have hconj_TV : ∀ {r q : W},r ∈ T_V → q ∈ T_V → r*q*r ∈ T_V:=by
    intro r q hr hq;have hr_inv : r⁻¹=r:=hr.1.inv;have hqr : cs.IsReflection (r*q*r):=by
      have h:=hq.1.conj r;rwa [hr_inv] at h
    refine ⟨hqr,?_⟩;have hmem : p1 cs r (p0 cs q) ∈ V:=htits_V hr _ hq.2;rcases qo cs hr.1 hq.1 with h1 | h2
    · rwa [← h1]
    · have : p0 cs (r*q*r)=-p1 cs r (p0 cs q):=by rw [h2,neg_neg]
      rw [this];exact V.neg_mem hmem
  have hinvV_fin : ∀ z : W,(invV z).Finite:=by
    intro z;have hsub : (fun t=>z*t) '' invV z ⊆ Subtype.val '' (Set.univ : Set (Interval cs 1 z)):=by
      rintro w ⟨t,⟨ht,hlt⟩,rfl⟩;have h1w : BruhatLE cs 1 (z*t):=by
        obtain ⟨w,hw,hweq⟩:=cs.exists_isReduced (z*t);have hnil : cs.IsReduced ([] : List I):=by simp [CoxeterSystem.IsReduced,cs.length_one]
        exact ⟨[],w,hnil,hw,by simp,hweq.symm,List.nil_sublist _⟩
      have hzt_t : (z*t)*t=z:=by rw [mul_assoc,ht.1.mul_self,mul_one]
      have hle : BruhatLE cs (z*t) z :=
        (pr cs (z*t) z).mpr
          (Relation.ReflTransGen.single ⟨t,ht.1,hzt_t.symm,by omega⟩)
      exact ⟨⟨z*t,h1w,hle⟩,Set.mem_univ _,rfl⟩
    have : Finite (Interval cs 1 z):=ra cs 1 z;have hfin_int : (Subtype.val '' (Set.univ : Set (Interval cs 1 z))).Finite :=
      Set.finite_univ.image Subtype.val
    exact (hfin_int.subset hsub).of_finite_image (fun a _ b _ hab=>mul_left_cancel hab)
  let η : V →ₗ[ℝ] ℝ:=posEta.comp V.subtype
  have hη_pos : ∀ {t : W} (ht : t ∈ T_V),0 < η ⟨p0 cs t,ht.2⟩:=by
    intro t ht;exact pb (p6 cs ht.1).1
  let e₁ : V:=⟨p0 cs t₁,ht₁_mem⟩
  let e₂ : V:=⟨p0 cs t₂,ht₂_mem⟩
  have hη_e₁ : 0 < η e₁:=hη_pos ht₁_TV
  let e₀ : V:=e₂ - (η e₂ / η e₁) • e₁
  have hη_e₀ : η e₀=0:=by
    have hcoe : (e₀ : I →₀ ℝ)=(e₂ : I →₀ ℝ) - (η e₂ / η e₁) • (e₁ : I →₀ ℝ):=rfl;change posEta (e₀ : I →₀ ℝ)=0;rw [hcoe,map_sub,map_smul,smul_eq_mul];change η e₂ - (η e₂ / η e₁)*η e₁=0
    field_simp [ne_of_gt hη_e₁];ring
  have he₀_ne : e₀≠0:=by
    intro h0;have hsub : e₂=(η e₂ / η e₁) • e₁:=sub_eq_zero.mp h0;have hval : p0 cs t₂=(η e₂ / η e₁) • p0 cs t₁:=congrArg Subtype.val hsub;exact ht₁_ne_t₂ (rx cs ht₂ ht₁ hval).symm
  have he₀_e₁_indep : ∀ a b : ℝ,a • e₁+b • e₀=0 → a=0∧b=0:=by
    intro a b hab;have hη_ab : η (a • e₁+b • e₀)=0:=by rw [hab,map_zero]
    rw [map_add,map_smul,map_smul,hη_e₀,smul_zero,add_zero,smul_eq_mul] at hη_ab;have ha : a=0:=(mul_eq_zero.mp hη_ab).resolve_right (ne_of_gt hη_e₁);rw [ha,zero_smul,zero_add] at hab;have hb : b=0:=(smul_eq_zero.mp hab).resolve_right he₀_ne;exact ⟨ha,hb⟩
  have hspan_V : Submodule.span ℝ ({(e₁ : I →₀ ℝ),(e₀ : I →₀ ℝ)} : Set (I →₀ ℝ))=V:=by
    have:=hfiniteV;have hsub : Submodule.span ℝ ({(e₁ : I →₀ ℝ),(e₀ : I →₀ ℝ)} : Set (I →₀ ℝ)) ≤ V:=by
      rw [Submodule.span_le];rintro x (rfl | rfl)
      · exact e₁.2
      · exact e₀.2
    have hle : Module.finrank ℝ (Submodule.span ℝ ({(e₁ : I →₀ ℝ),(e₀ : I →₀ ℝ)} : Set (I →₀ ℝ))) ≤
        Module.finrank ℝ V:=Submodule.finrank_mono hsub
    have hli : LinearIndependent ℝ ![(e₁ : I →₀ ℝ),(e₀ : I →₀ ℝ)]:=by
      rw [Fintype.linearIndependent_iff];intro g hg;have hsum : g 0 • e₁+g 1 • e₀=0:=Subtype.ext (by simpa [Fin.sum_univ_two] using hg)
      have ⟨h0,h1⟩:=he₀_e₁_indep (g 0) (g 1) hsum;intro k;fin_cases k <;> assumption
    have hfr2 : Module.finrank ℝ (Submodule.span ℝ ({(e₁ : I →₀ ℝ),(e₀ : I →₀ ℝ)} : Set (I →₀ ℝ)))=2:=by
      have hr : Set.range ![(e₁ : I →₀ ℝ),(e₀ : I →₀ ℝ)]=({(e₁ : I →₀ ℝ),(e₀ : I →₀ ℝ)} : Set (I →₀ ℝ)):=by
        ext x;simp only [Set.mem_range,Fin.exists_fin_two,Matrix.cons_val_zero,
          Matrix.cons_val_one,Matrix.cons_val_fin_one,Set.mem_insert_iff,Set.mem_singleton_iff,
          eq_comm]
      rw [← hr,finrank_span_eq_card hli,Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  have hex_coord : ∀ v : V,∃ c : ℝ,v=(η v / η e₁) • e₁+c • e₀:=by
    intro v;have hmem : (v : I →₀ ℝ) ∈ Submodule.span ℝ ({(e₁ : I →₀ ℝ),(e₀ : I →₀ ℝ)} : Set (I →₀ ℝ)):=by
      rw [hspan_V];exact v.2
    rw [Submodule.mem_span_pair] at hmem;obtain ⟨a,b,hab⟩:=hmem;have habV : a • e₁+b • e₀=v:=Subtype.ext hab;have hη_v : η v=a*η e₁:=by
      rw [← habV,map_add,map_smul,map_smul,hη_e₀,smul_zero,add_zero,smul_eq_mul]
    have ha : a=η v / η e₁:=by rw [hη_v];field_simp [ne_of_gt hη_e₁]
    exact ⟨b,by rw [← ha,habV]⟩
  let ψ : V → ℝ:=fun v=>(hex_coord v).choose
  have hdecomp : ∀ v : V,v=(η v / η e₁) • e₁+ψ v • e₀:=fun v=>(hex_coord v).choose_spec;have hψ_add : ∀ u v : V,ψ (u+v)=ψ u+ψ v:=by
    intro u v;have h1:=hdecomp (u+v);have h2:=hdecomp u;have h3:=hdecomp v;have hsub : (0 : ℝ) • e₁+(ψ (u+v) - (ψ u+ψ v)) • e₀=0:=by
      have hη_uv : η (u+v) / η e₁=η u / η e₁+η v / η e₁:=by
        rw [map_add,add_div]
      calc (0 : ℝ) • e₁+(ψ (u+v) - (ψ u+ψ v)) • e₀
         =((η (u+v) / η e₁) • e₁+ψ (u+v) • e₀) -
              (((η u / η e₁) • e₁+ψ u • e₀)+((η v / η e₁) • e₁+ψ v • e₀)):=by
            rw [hη_uv];module
        _=(u+v) - (u+v):=congrArg₂ (· - ·) h1.symm (congrArg₂ (·+·) h2.symm h3.symm)
        _=0:=Subtype.ext (sub_self _)
    have:=(he₀_e₁_indep 0 (ψ (u+v) - (ψ u+ψ v)) hsub).2;linarith
  have hψ_smul : ∀ (a : ℝ) (v : V),ψ (a • v)=a*ψ v:=by
    intro a v;have h1:=hdecomp (a • v);have h2:=hdecomp v;have hsub : (0 : ℝ) • e₁+(ψ (a • v) - a*ψ v) • e₀=0:=by
      have hη_av : η (a • v) / η e₁=a*(η v / η e₁):=by
        rw [map_smul,smul_eq_mul,mul_div_assoc]
      calc (0 : ℝ) • e₁+(ψ (a • v) - a*ψ v) • e₀
         =((η (a • v) / η e₁) • e₁+ψ (a • v) • e₀) -
              a • ((η v / η e₁) • e₁+ψ v • e₀):=by
            rw [hη_av];module
        _=a • v - a • v:=congrArg₂ (· - ·) h1.symm (congrArg (a • ·) h2.symm)
        _=0:=Subtype.ext (sub_self _)
    have:=(he₀_e₁_indep 0 (ψ (a • v) - a*ψ v) hsub).2;linarith
  let slope : ∀ t : W,t ∈ T_V → ℝ:=fun t ht=>ψ ⟨p0 cs t,ht.2⟩ / η ⟨p0 cs t,ht.2⟩
  have hslope_inj : ∀ {r q : W} (hr : r ∈ T_V) (hq : q ∈ T_V),
      slope r hr=slope q hq → r=q:=by
    intro r q hr hq hsl;have hηr : 0 < η ⟨p0 cs r,hr.2⟩:=hη_pos hr;have hηq : 0 < η ⟨p0 cs q,hq.2⟩:=hη_pos hq;have hc_eq : (⟨p0 cs r,hr.2⟩ : V) =
        (η ⟨p0 cs r,hr.2⟩ / η ⟨p0 cs q,hq.2⟩) • (⟨p0 cs q,hq.2⟩ : V):=by
      conv_lhs=>rw [hdecomp ⟨p0 cs r,hr.2⟩]
      conv_rhs=>arg 2;rw [hdecomp ⟨p0 cs q,hq.2⟩]
      rw [smul_add,smul_smul,smul_smul];congr 1
      · congr 1;field_simp [ne_of_gt hηq,ne_of_gt hη_e₁]
      · congr 1
        have h1 : ψ ⟨p0 cs r,hr.2⟩ / η ⟨p0 cs r,hr.2⟩ =
            ψ ⟨p0 cs q,hq.2⟩ / η ⟨p0 cs q,hq.2⟩:=hsl
        have h2 : ψ ⟨p0 cs r,hr.2⟩*η ⟨p0 cs q,hq.2⟩ =
            ψ ⟨p0 cs q,hq.2⟩*η ⟨p0 cs r,hr.2⟩:=by
          have:=(div_eq_div_iff (ne_of_gt hηr) (ne_of_gt hηq)).mp h1;linarith
        rw [div_mul_eq_mul_div,mul_comm,← h2,mul_div_cancel_right₀ _ (ne_of_gt hηq)]
    exact rx cs hr.1 hq.1 (congrArg Subtype.val hc_eq)
  have hhalf : ∀ (z : W),∃ a b : ℝ,∀ {t : W} (ht : t ∈ T_V),
      (t ∈ invV z↔a+b*slope t ht < 0)∧(t ∉ invV z↔0 < a+b*slope t ht):=by
    intro z
    let f : V →ₗ[ℝ] ℝ:=(posEta.comp (p1 cs z).toLinearMap).comp V.subtype
    refine ⟨f e₁ / η e₁,f e₀,fun {t} ht=>?_⟩;have hηt : 0 < η ⟨p0 cs t,ht.2⟩:=hη_pos ht;have hft : f ⟨p0 cs t,ht.2⟩ =
        (f e₁ / η e₁+f e₀*slope t ht)*η ⟨p0 cs t,ht.2⟩:=by
      conv_lhs=>rw [hdecomp ⟨p0 cs t,ht.2⟩]
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];dsimp only [slope]
      field_simp [ne_of_gt hηt,ne_of_gt hη_e₁]
    have hlt_iff : t ∈ invV z↔f ⟨p0 cs t,ht.2⟩ < 0:=by
      change (t ∈ T_V∧cs.length (z*t) < cs.length z)↔posEta (p1 cs z (p0 cs t)) < 0;rw [and_iff_right ht,pf cs z ht.1]
    have hne0 : f ⟨p0 cs t,ht.2⟩≠0:=by
      change posEta (p1 cs z (p0 cs t))≠0;rcases pg cs z ht.1 with hpos | hneg
      · exact ne_of_gt (pb hpos)
      · have:=pb hneg;rw [map_neg] at this;linarith
    constructor
    · rw [hlt_iff,hft];exact ⟨fun h=>by nlinarith,fun h=>by nlinarith⟩
    · rw [hlt_iff,not_lt,hft]
      constructor
      · intro hge
        have hpos : 0 < f ⟨p0 cs t,ht.2⟩:=lt_of_le_of_ne (by rw [hft];exact hge) hne0.symm
        rw [hft] at hpos;nlinarith
      · intro hpos;nlinarith
  have hex_w0 : ∃ n : ℕ,∃ w : W,cs.length w=n∧∃ g ∈ W_V,w=u*g :=
    ⟨cs.length u,u,rfl,1,W_V.one_mem,(mul_one u).symm⟩
  let m₀:=Nat.find hex_w0
  obtain ⟨w₀,hw₀_len,g₀,hg₀_WV,hw₀_eq⟩:=Nat.find_spec hex_w0;have hinvV_w0 : invV w₀=∅:=by
    ext t;simp only [Set.mem_empty_iff_false,iff_false];rintro ⟨ht,hlt⟩;have hg' : g₀*t ∈ W_V:=W_V.mul_mem hg₀_WV (Subgroup.subset_closure ht);exact Nat.find_min hex_w0 (by omega : cs.length (w₀*t) < m₀)
      ⟨w₀*t,rfl,g₀*t,hg',by rw [hw₀_eq,mul_assoc]⟩
  have hpos_w0 : ∀ {t : W},t ∈ T_V → cs.length w₀ < cs.length (w₀*t):=by
    intro t ht;have hnot : t ∉ invV w₀:=by rw [hinvV_w0];simp
    have hge : ¬ cs.length (w₀*t) < cs.length w₀:=fun h=>hnot ⟨ht,h⟩;have hne : cs.length (w₀*t)≠cs.length w₀:=by
      have hmod:=qg cs w₀ ht.1;omega
    omega
  have hex_min_slope : ∀ {S : Set W} (hsub : S ⊆ T_V),S.Finite → S.Nonempty →
      ∃ r,∃ hr : r ∈ S,∀ q (hq : q ∈ S),slope r (hsub hr) ≤ slope q (hsub hq):=by
    intro S hsub hfin hne;have hne_fin : hfin.toFinset.Nonempty:=by
      obtain ⟨x,hx⟩:=hne;exact ⟨x,hfin.mem_toFinset.mpr hx⟩
    let f : W → ℝ:=fun w=>if hw : w ∈ T_V then slope w hw else 0
    obtain ⟨r,hr_mem,hr_min⟩:=hfin.toFinset.exists_min_image f hne_fin;have hrS : r ∈ S:=hfin.mem_toFinset.mp hr_mem;refine ⟨r,hrS,fun q hq=>?_⟩;have hle:=hr_min q (hfin.mem_toFinset.mpr hq);simpa [f,hsub hrS,hsub hq] using hle
  have hex_max_slope : ∀ {S : Set W} (hsub : S ⊆ T_V),S.Finite → S.Nonempty →
      ∃ r,∃ hr : r ∈ S,∀ q (hq : q ∈ S),slope q (hsub hq) ≤ slope r (hsub hr):=by
    intro S hsub hfin hne;have hne_fin : hfin.toFinset.Nonempty:=by
      obtain ⟨x,hx⟩:=hne;exact ⟨x,hfin.mem_toFinset.mpr hx⟩
    let f : W → ℝ:=fun w=>if hw : w ∈ T_V then slope w hw else 0
    obtain ⟨r,hr_mem,hr_max⟩:=hfin.toFinset.exists_max_image f hne_fin;have hrS : r ∈ S:=hfin.mem_toFinset.mp hr_mem;refine ⟨r,hrS,fun q hq=>?_⟩;have hle:=hr_max q (hfin.mem_toFinset.mpr hq);simpa [f,hsub hrS,hsub hq] using hle
  have hrefl_sign_of_extreme : ∀ {r : W} (hr : r ∈ T_V),
      ((∀ q (hq : q ∈ T_V),slope r hr ≤ slope q hq) ∨
       (∀ q (hq : q ∈ T_V),slope q hq ≤ slope r hr)) →
      ∀ {q : W} (hq : q ∈ T_V),q≠r → p1 cs r (p0 cs q)=p0 cs (r*q*r):=by
    intro r hr hext q hq hqr;rcases qo cs hr.1 hq.1 with hpos | hneg
    · exact hpos
    · exfalso
      have hq' : r*q*r ∈ T_V:=hconj_TV hr hq;have hq'_ne : r*q*r≠r:=by
        intro heq;have : q=r:=by
          calc q=r*(r*q*r)*r:=by
                simp only [mul_assoc,hr.1.mul_self,mul_one];rw [← mul_assoc,hr.1.mul_self,one_mul]
            _=r*r*r:=by rw [heq]
            _=r:=by rw [hr.1.mul_self,one_mul]
        exact hqr this
      have hsum : p0 cs q+p0 cs (r*q*r) =
          (2*p4 M (p0 cs q) (p0 cs r)) • p0 cs r:=by
        have hact:=(p6 cs hr.1).2.2 (p0 cs q);rw [hneg] at hact
        calc p0 cs q+p0 cs (r*q*r)
           =p0 cs q - (-p0 cs (r*q*r)):=by abel
          _=p0 cs q - (p0 cs q - (2*p4 M (p0 cs q) (p0 cs r)) • p0 cs r):=by
            rw [hact]
          _=(2*p4 M (p0 cs q) (p0 cs r)) • p0 cs r:=by abel
      have hsumV : (⟨p0 cs q,hq.2⟩ : V)+⟨p0 cs (r*q*r),hq'.2⟩ =
          (2*p4 M (p0 cs q) (p0 cs r)) • ⟨p0 cs r,hr.2⟩ :=
        Subtype.ext hsum
      have hη_eq : η ⟨p0 cs q,hq.2⟩+η ⟨p0 cs (r*q*r),hq'.2⟩ =
          (2*p4 M (p0 cs q) (p0 cs r))*η ⟨p0 cs r,hr.2⟩:=by
        have:=congrArg η hsumV;rw [map_add,map_smul,smul_eq_mul] at this;exact this
      have hψ_eq : ψ ⟨p0 cs q,hq.2⟩+ψ ⟨p0 cs (r*q*r),hq'.2⟩ =
          (2*p4 M (p0 cs q) (p0 cs r))*ψ ⟨p0 cs r,hr.2⟩:=by
        have:=congrArg ψ hsumV;rw [hψ_add,hψ_smul] at this;exact this
      have hηq:=hη_pos hq;have hηq':=hη_pos hq';have hηr:=hη_pos hr;have hconv : η ⟨p0 cs q,hq.2⟩*slope q hq +
          η ⟨p0 cs (r*q*r),hq'.2⟩*slope (r*q*r) hq' =
          (η ⟨p0 cs q,hq.2⟩+η ⟨p0 cs (r*q*r),hq'.2⟩)*slope r hr:=by
        dsimp only [slope];have h1 : η ⟨p0 cs q,hq.2⟩*(ψ ⟨p0 cs q,hq.2⟩ / η ⟨p0 cs q,hq.2⟩) =
            ψ ⟨p0 cs q,hq.2⟩:=mul_div_cancel₀ _ (ne_of_gt hηq)
        have h2 : η ⟨p0 cs (r*q*r),hq'.2⟩ *
            (ψ ⟨p0 cs (r*q*r),hq'.2⟩ / η ⟨p0 cs (r*q*r),hq'.2⟩) =
            ψ ⟨p0 cs (r*q*r),hq'.2⟩:=mul_div_cancel₀ _ (ne_of_gt hηq')
        rw [h1,h2,hψ_eq,hη_eq]
        field_simp [ne_of_gt hηr]
      rcases hext with hmin | hmax
      · have hlt1 : slope r hr < slope q hq :=
          lt_of_le_of_ne (hmin q hq) (fun h=>hqr (hslope_inj hr hq h).symm)
        have hlt2 : slope r hr < slope (r*q*r) hq' :=
          lt_of_le_of_ne (hmin (r*q*r) hq') (fun h=>hq'_ne (hslope_inj hr hq' h).symm)
        nlinarith
      · have hlt1 : slope q hq < slope r hr :=
          lt_of_le_of_ne (hmax q hq) (fun h=>hqr (hslope_inj hq hr h))
        have hlt2 : slope (r*q*r) hq' < slope r hr :=
          lt_of_le_of_ne (hmax (r*q*r) hq') (fun h=>hq'_ne (hslope_inj hq' hr h))
        nlinarith
  have hex_r1_or_r2 : (∃ r₁ : W,∃ hr₁ : r₁ ∈ T_V,∀ q (hq : q ∈ T_V),slope r₁ hr₁ ≤ slope q hq) ∨
      (∃ r₂ : W,∃ hr₂ : r₂ ∈ T_V,∀ q (hq : q ∈ T_V),slope q hq ≤ slope r₂ hr₂):=by
    have ht1_in : t₁ ∈ invV (w₀*t₁):=by
      refine ⟨ht₁_TV,?_⟩;rw [mul_assoc,ht₁.mul_self,mul_one];exact hpos_w0 ht₁_TV
    obtain ⟨a,b,hab⟩:=hhalf (w₀*t₁);by_cases hb : 0 < b
    · left
      obtain ⟨r₁,hr₁_in,hr₁_min⟩:=hex_min_slope (fun _ h=>h.1) (hinvV_fin (w₀*t₁)) ⟨t₁,ht1_in⟩;refine ⟨r₁,hr₁_in.1,fun q hq=>?_⟩;by_cases hqin : q ∈ invV (w₀*t₁)
      · exact hr₁_min q hqin
      · have h1:=(hab hr₁_in.1).1.mp hr₁_in
        have h2:=(hab hq).2.mp hqin;nlinarith
    · by_cases hb' : b < 0
      · right
        obtain ⟨r₂,hr₂_in,hr₂_max⟩:=hex_max_slope (fun _ h=>h.1) (hinvV_fin (w₀*t₁)) ⟨t₁,ht1_in⟩;refine ⟨r₂,hr₂_in.1,fun q hq=>?_⟩;by_cases hqin : q ∈ invV (w₀*t₁)
        · exact hr₂_max q hqin
        · have h1:=(hab hr₂_in.1).1.mp hr₂_in
          have h2:=(hab hq).2.mp hqin;nlinarith
      · have hb0 : b=0:=by linarith
        left
        have hall : ∀ q ∈ T_V,q ∈ invV (w₀*t₁):=by
          intro q hq;have h1:=(hab ht₁_TV).1.mp ht1_in;rw [hb0,zero_mul,add_zero] at h1;exact (hab hq).1.mpr (by rw [hb0,zero_mul,add_zero];exact h1)
        obtain ⟨r₁,hr₁_in,hr₁_min⟩:=hex_min_slope (fun _ h=>h.1) (hinvV_fin (w₀*t₁)) ⟨t₁,ht1_in⟩;exact ⟨r₁,hr₁_in.1,fun q hq=>hr₁_min q (hall q hq)⟩
  have hex_both : ∃ (r₁ r₂ : W) (hr₁ : r₁ ∈ T_V) (hr₂ : r₂ ∈ T_V),
      (∀ q (hq : q ∈ T_V),slope r₁ hr₁ ≤ slope q hq) ∧
      (∀ q (hq : q ∈ T_V),slope q hq ≤ slope r₂ hr₂):=by
    have hother : ∀ r ∈ T_V,∃ q ∈ T_V,q≠r:=fun r _ =>
      if h : t₁=r then ⟨t₂,ht₂_TV,by rw [← h];exact ht₁_ne_t₂.symm⟩
      else ⟨t₁,ht₁_TV,h⟩
    rcases hex_r1_or_r2 with ⟨r₁,hr₁,hmin⟩ | ⟨r₂,hr₂,hmax⟩
    ·
      obtain ⟨q,hq,hqr₁⟩:=hother r₁ hr₁;have hq_in : q ∈ invV (w₀*q):=by
        refine ⟨hq,?_⟩;rw [mul_assoc,hq.1.mul_self,mul_one];exact hpos_w0 hq
      have hex_z : ∃ z : W,r₁ ∉ invV z∧(invV z).Nonempty:=by
        by_cases hr1_in : r₁ ∈ invV (w₀*q)
        · refine ⟨w₀*q*r₁,?_,?_⟩
          · intro hbad
            have h1:=(pf cs (w₀*q) hr₁.1).mp hr1_in.2;have h2:=(pf cs (w₀*q*r₁) hr₁.1).mp hbad.2;have hneg : p1 cs (w₀*q*r₁) (p0 cs r₁) =
                -p1 cs (w₀*q) (p0 cs r₁):=by
              have hself : p1 cs r₁ (p0 cs r₁)=-p0 cs r₁:=by
                rw [(p6 cs hr₁.1).2.2,(p6 cs hr₁.1).2.1];module
              rw [map_mul];change p1 cs (w₀*q) (p1 cs r₁ (p0 cs r₁))=_;rw [hself,map_neg]
            rw [hneg,map_neg] at h2;linarith
          · refine ⟨r₁*q*r₁,hconj_TV hr₁ hq,?_⟩
            rw [pf cs _ (hconj_TV hr₁ hq).1];have hsign:=hrefl_sign_of_extreme hr₁ (Or.inl hmin) hq hqr₁;have hsign' : p1 cs r₁ (p0 cs (r₁*q*r₁))=p0 cs q:=by
              rw [← hsign];have : r₁*r₁=1:=hr₁.1.mul_self
              calc p1 cs r₁ (p1 cs r₁ (p0 cs q))
                 =p1 cs (r₁*r₁) (p0 cs q):=by simp [map_mul]
                _=p0 cs q:=by rw [this,map_one];rfl
            have hcalc : p1 cs (w₀*q*r₁) (p0 cs (r₁*q*r₁)) =
                -p1 cs w₀ (p0 cs q):=by
              have hself : p1 cs q (p0 cs q)=-p0 cs q:=by
                rw [(p6 cs hq.1).2.2,(p6 cs hq.1).2.1];module
              rw [map_mul,map_mul];change p1 cs w₀ (p1 cs q (p1 cs r₁ (p0 cs (r₁*q*r₁))))=_;rw [hsign',hself,map_neg]
            rw [hcalc,map_neg];have hpos' : 0 < posEta (p1 cs w₀ (p0 cs q)):=by
              rcases pg cs w₀ hq.1 with hp | hn
              · exact pb hp
              · exfalso;have:=pb hn;rw [map_neg] at this
                have:=(pf cs w₀ hq.1).mpr (by linarith)
                have:=hpos_w0 hq;omega
            linarith
        · exact ⟨w₀*q,hr1_in,⟨q,hq_in⟩⟩
      obtain ⟨z,hr1_out,q₀,hq₀_in⟩:=hex_z;obtain ⟨a,b,hab⟩:=hhalf z;have hb_neg : b < 0:=by
        have h1:=(hab hr₁).2.mp hr1_out;have h2:=(hab hq₀_in.1).1.mp hq₀_in;have hle:=hmin q₀ hq₀_in.1;nlinarith
      obtain ⟨r₂,hr₂_in,hr₂_max⟩:=hex_max_slope (fun _ h=>h.1) (hinvV_fin z) ⟨q₀,hq₀_in⟩;refine ⟨r₁,r₂,hr₁,hr₂_in.1,hmin,fun q' hq'=>?_⟩;by_cases hqin : q' ∈ invV z
      · exact hr₂_max q' hqin
      · have h1:=(hab hr₂_in.1).1.mp hr₂_in
        have h2:=(hab hq').2.mp hqin;nlinarith
    ·
      obtain ⟨q,hq,hqr₂⟩:=hother r₂ hr₂;have hq_in : q ∈ invV (w₀*q):=by
        refine ⟨hq,?_⟩;rw [mul_assoc,hq.1.mul_self,mul_one];exact hpos_w0 hq
      have hex_z : ∃ z : W,r₂ ∉ invV z∧(invV z).Nonempty:=by
        by_cases hr2_in : r₂ ∈ invV (w₀*q)
        · refine ⟨w₀*q*r₂,?_,?_⟩
          · intro hbad
            have h1:=(pf cs (w₀*q) hr₂.1).mp hr2_in.2;have h2:=(pf cs (w₀*q*r₂) hr₂.1).mp hbad.2;have hneg : p1 cs (w₀*q*r₂) (p0 cs r₂) =
                -p1 cs (w₀*q) (p0 cs r₂):=by
              have hself : p1 cs r₂ (p0 cs r₂)=-p0 cs r₂:=by
                rw [(p6 cs hr₂.1).2.2,(p6 cs hr₂.1).2.1];module
              rw [map_mul];change p1 cs (w₀*q) (p1 cs r₂ (p0 cs r₂))=_;rw [hself,map_neg]
            rw [hneg,map_neg] at h2;linarith
          · refine ⟨r₂*q*r₂,hconj_TV hr₂ hq,?_⟩
            rw [pf cs _ (hconj_TV hr₂ hq).1];have hsign:=hrefl_sign_of_extreme hr₂ (Or.inr hmax) hq hqr₂;have hsign' : p1 cs r₂ (p0 cs (r₂*q*r₂))=p0 cs q:=by
              rw [← hsign];have : r₂*r₂=1:=hr₂.1.mul_self
              calc p1 cs r₂ (p1 cs r₂ (p0 cs q))
                 =p1 cs (r₂*r₂) (p0 cs q):=by simp [map_mul]
                _=p0 cs q:=by rw [this,map_one];rfl
            have hcalc : p1 cs (w₀*q*r₂) (p0 cs (r₂*q*r₂)) =
                -p1 cs w₀ (p0 cs q):=by
              have hself : p1 cs q (p0 cs q)=-p0 cs q:=by
                rw [(p6 cs hq.1).2.2,(p6 cs hq.1).2.1];module
              rw [map_mul,map_mul];change p1 cs w₀ (p1 cs q (p1 cs r₂ (p0 cs (r₂*q*r₂))))=_;rw [hsign',hself,map_neg]
            rw [hcalc,map_neg];have hpos' : 0 < posEta (p1 cs w₀ (p0 cs q)):=by
              rcases pg cs w₀ hq.1 with hp | hn
              · exact pb hp
              · exfalso;have:=pb hn;rw [map_neg] at this
                have hlt:=(pf cs w₀ hq.1).mpr (by linarith)
                have:=hpos_w0 hq;omega
            linarith
        · exact ⟨w₀*q,hr2_in,⟨q,hq_in⟩⟩
      obtain ⟨z,hr2_out,q₀,hq₀_in⟩:=hex_z;obtain ⟨a,b,hab⟩:=hhalf z;have hb_pos : 0 < b:=by
        have h1:=(hab hr₂).2.mp hr2_out;have h2:=(hab hq₀_in.1).1.mp hq₀_in;have hle:=hmax q₀ hq₀_in.1;nlinarith
      obtain ⟨r₁,hr₁_in,hr₁_min⟩:=hex_min_slope (fun _ h=>h.1) (hinvV_fin z) ⟨q₀,hq₀_in⟩;refine ⟨r₁,r₂,hr₁_in.1,hr₂,fun q' hq'=>?_,hmax⟩;by_cases hqin : q' ∈ invV z
      · exact hr₁_min q' hqin
      · have h1:=(hab hr₁_in.1).1.mp hr₁_in
        have h2:=(hab hq').2.mp hqin;nlinarith
  obtain ⟨r₁,r₂,hr₁,hr₂,hmin_r1,hmax_r2⟩:=hex_both;have hr₁_ne_r₂ : r₁≠r₂:=by
    intro heq;have h1:=hmin_r1 t₁ ht₁_TV;have h2:=hmax_r2 t₁ ht₁_TV;have h3:=hmin_r1 t₂ ht₂_TV;have h4:=hmax_r2 t₂ ht₂_TV;subst heq;have hsl : slope t₁ ht₁_TV=slope t₂ ht₂_TV:=by linarith
    exact ht₁_ne_t₂ (hslope_inj ht₁_TV ht₂_TV hsl)
  have hgen_sign : ∀ {r : W},r=r₁∨r=r₂ →
      ∀ {q : W},q ∈ T_V → q≠r → p1 cs r (p0 cs q)=p0 cs (r*q*r):=by
    intro r hr q hq hqr;rcases hr with rfl | rfl
    · exact hrefl_sign_of_extreme hr₁ (Or.inl hmin_r1) hq hqr
    · exact hrefl_sign_of_extreme hr₂ (Or.inr hmax_r2) hq hqr
  have hgen_TV : ∀ {r : W},r=r₁∨r=r₂ → r ∈ T_V:=by
    rintro r (rfl | rfl) <;> assumption
  have hinvV_contains_gen : ∀ z : W,(invV z).Nonempty → r₁ ∈ invV z∨r₂ ∈ invV z:=by
    intro z ⟨q,hq⟩;obtain ⟨a,b,hab⟩:=hhalf z;have hq_lt:=(hab hq.1).1.mp hq;by_cases hb : 0 ≤ b
    · left;exact (hab hr₁).1.mpr (by have:=hmin_r1 q hq.1;nlinarith)
    · right;exact (hab hr₂).1.mpr (by have:=hmax_r2 q hq.1;nlinarith)
  have hinvV_all_of_both : ∀ z : W,r₁ ∈ invV z → r₂ ∈ invV z → invV z=T_V:=by
    intro z h1 h2;obtain ⟨a,b,hab⟩:=hhalf z;have h1lt:=(hab hr₁).1.mp h1;have h2lt:=(hab hr₂).1.mp h2;ext q;constructor
    · exact fun h=>h.1
    · intro hq
      have hlo:=hmin_r1 q hq;have hhi:=hmax_r2 q hq
      exact (hab hq).1.mpr (by
        by_cases hb : 0 ≤ b <;> nlinarith)
  have hinvV_mul_in : ∀ (z : W) {r : W} (hr : r=r₁∨r=r₂),r ∈ invV z →
      invV (z*r)=(fun q=>r*q*r) '' (invV z \ {r}) ∧
      (invV (z*r)).ncard+1=(invV z).ncard:=by
    intro z r hr hrin;have hrTV:=hgen_TV hr;have heq : invV (z*r)=(fun q=>r*q*r) '' (invV z \ {r}):=by
      ext q;constructor
      · intro hq
        have hqr : q≠r:=by
          intro h;subst q;have h1:=(pf cs z hrTV.1).mp hrin.2;have h2:=(pf cs (z*r) hrTV.1).mp hq.2;have hneg : p1 cs (z*r) (p0 cs r)=-p1 cs z (p0 cs r):=by
            have hself : p1 cs r (p0 cs r)=-p0 cs r:=by
              rw [(p6 cs hrTV.1).2.2,(p6 cs hrTV.1).2.1];module
            rw [map_mul];change p1 cs z (p1 cs r (p0 cs r))=_;rw [hself,map_neg]
          rw [hneg,map_neg] at h2;linarith
        refine ⟨r*q*r,⟨⟨hconj_TV hrTV hq.1,?_⟩,?_⟩,?_⟩
        · rw [pf cs z (hconj_TV hrTV hq.1).1]
          have hsign:=hgen_sign hr hq.1 hqr;have h2:=(pf cs (z*r) hq.1.1).mp hq.2;rw [map_mul] at h2;simp only [LinearEquiv.mul_apply] at h2;rwa [hsign] at h2
        · intro heq'
          apply hqr
          calc q=r*(r*q*r)*r:=by
                simp only [mul_assoc,hrTV.1.mul_self,mul_one];rw [← mul_assoc,hrTV.1.mul_self,one_mul]
            _=r*r*r:=by rw [heq']
            _=r:=by rw [hrTV.1.mul_self,one_mul]
        · simp only [mul_assoc,hrTV.1.mul_self,mul_one]
          rw [← mul_assoc,hrTV.1.mul_self,one_mul]
      · rintro ⟨q',⟨hq'in,hq'ne⟩,rfl⟩
        refine ⟨hconj_TV hrTV hq'in.1,?_⟩;rw [pf cs (z*r) (hconj_TV hrTV hq'in.1).1];have hsign:=hgen_sign hr hq'in.1 hq'ne;have hsign' : p1 cs r (p0 cs (r*q'*r))=p0 cs q':=by
          rw [← hsign]
          calc p1 cs r (p1 cs r (p0 cs q'))
             =p1 cs (r*r) (p0 cs q'):=by simp [map_mul]
            _=p0 cs q':=by rw [hrTV.1.mul_self,map_one];rfl
        rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hsign'];exact (pf cs z hq'in.1.1).mp hq'in.2
    refine ⟨heq,?_⟩;rw [heq];have hinj : Function.Injective (fun q=>r*q*r):=fun a b hab=>by
      have:=congrArg (fun x=>r*x*r) hab;simpa [mul_assoc,hrTV.1.mul_self] using this
    rw [Set.ncard_image_of_injective _ hinj,Set.ncard_sdiff_singleton_of_mem hrin];have hpos : 0 < (invV z).ncard:=(Set.ncard_pos (hinvV_fin z)).mpr ⟨r,hrin⟩;omega
  have hinvV_mul_out : ∀ (z : W) {r : W} (hr : r=r₁∨r=r₂),r ∉ invV z →
      r ∈ invV (z*r)∧(invV (z*r)).ncard=(invV z).ncard+1:=by
    intro z r hr hrout;have hrTV:=hgen_TV hr;have hrin' : r ∈ invV (z*r):=by
      refine ⟨hrTV,?_⟩;rw [mul_assoc,hrTV.1.mul_self,mul_one];have hge : ¬ cs.length (z*r) < cs.length z:=fun h=>hrout ⟨hrTV,h⟩;have hne : cs.length (z*r)≠cs.length z:=by
        have:=qg cs z hrTV.1;omega
      omega
    have hback:=(hinvV_mul_in (z*r) hr hrin').2;rw [mul_assoc,hrTV.1.mul_self,mul_one] at hback;exact ⟨hrin',hback.symm⟩
  have hlen_of_ncard_lt : ∀ (k' : ℕ) (z' t : W),(invV z').ncard=k' → t ∈ T_V →
      (invV z').ncard < (invV (z'*t)).ncard → cs.length z' < cs.length (z'*t):=by
    intro k'
    induction k' with
    | zero =>
      intro z' t hk' ht hlt;have hemp : invV z'=∅:=(Set.ncard_eq_zero (hinvV_fin z')).mp hk';have hnot : t ∉ invV z':=by rw [hemp];simp
      have hge : ¬ cs.length (z'*t) < cs.length z':=fun h=>hnot ⟨ht,h⟩;have hne : cs.length (z'*t)≠cs.length z':=by
        have:=qg cs z' ht.1;omega
      omega
    | succ k' ih =>
      intro z' t hk' ht hlt;have hne : (invV z').Nonempty:=(Set.ncard_pos (hinvV_fin z')).mp (by omega)
      have hgen : ∃ r : W,(r=r₁∨r=r₂)∧r ∈ invV z':=by
        rcases hinvV_contains_gen z' hne with h1 | h2
        · exact ⟨r₁,Or.inl rfl,h1⟩
        · exact ⟨r₂,Or.inr rfl,h2⟩
      obtain ⟨r,hr,hrin⟩:=hgen;have hrTV:=hgen_TV hr;have htr : t≠r:=by
        intro heq;subst heq;have hdrop:=(hinvV_mul_in z' hr hrin).2;omega
      have hnc_z'r : (invV (z'*r)).ncard=k':=by
        have:=(hinvV_mul_in z' hr hrin).2;omega
      have hnc_ztr : (invV (z'*r)).ncard < (invV (z'*r*(r*t*r))).ncard:=by
        have heq : z'*r*(r*t*r)=(z'*t)*r:=by
          calc z'*r*(r*t*r)=z'*(r*r)*t*r:=by simp [mul_assoc]
            _=z'*t*r:=by rw [hrTV.1.mul_self,mul_one]
        rw [heq];by_cases hrin2 : r ∈ invV (z'*t)
        · have:=(hinvV_mul_in (z'*t) hr hrin2).2;omega
        · have:=(hinvV_mul_out (z'*t) hr hrin2).2;omega
      have hstep:=ih (z'*r) (r*t*r) hnc_z'r (hconj_TV hrTV ht) hnc_ztr;have hsign:=hgen_sign hr ht htr;have hsign' : p1 cs r (p0 cs (r*t*r))=p0 cs t:=by
        rw [← hsign]
        calc p1 cs r (p1 cs r (p0 cs t))
           =p1 cs (r*r) (p0 cs t):=by simp [map_mul]
          _=p0 cs t:=by rw [hrTV.1.mul_self,map_one];rfl
      have heq_eta : posEta (p1 cs (z'*r) (p0 cs (r*t*r))) =
          posEta (p1 cs z' (p0 cs t)):=by
        rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hsign']
      have hnot_lt : ¬ cs.length (z'*t) < cs.length z':=by
        intro hbad;have h1:=(pf cs z' ht.1).mp hbad;rw [← heq_eta] at h1;have h2:=(pf cs (z'*r) (hconj_TV hrTV ht).1).mpr h1;omega
      have hne_len : cs.length (z'*t)≠cs.length z':=by
        have:=qg cs z' ht.1;omega
      omega
  have hTV_sub_gen : ∀ t ∈ T_V,t ∈ Subgroup.closure ({r₁,r₂} : Set W):=by
    suffices ∀ (k : ℕ) (t : W),t ∈ T_V → (invV (w₀*t)).ncard=k →
        t ∈ Subgroup.closure ({r₁,r₂} : Set W) by
      intro t ht;exact this (invV (w₀*t)).ncard t ht rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t ht hk;have ht_in : t ∈ invV (w₀*t):=by
        refine ⟨ht,?_⟩;rw [mul_assoc,ht.1.mul_self,mul_one];exact hpos_w0 ht
      have hgen : ∃ r : W,(r=r₁∨r=r₂)∧r ∈ invV (w₀*t):=by
        rcases hinvV_contains_gen (w₀*t) ⟨t,ht_in⟩ with h1 | h2
        · exact ⟨r₁,Or.inl rfl,h1⟩
        · exact ⟨r₂,Or.inr rfl,h2⟩
      obtain ⟨r,hr,hrin⟩:=hgen;have hrTV:=hgen_TV hr;have hr_mem : r ∈ Subgroup.closure ({r₁,r₂} : Set W) :=
        Subgroup.subset_closure (by rcases hr with rfl | rfl <;> simp)
      by_cases htr : t=r
      · rwa [htr]
      ·
        have ht'_TV : r*t*r ∈ T_V:=hconj_TV hrTV ht;have hsub : (fun q=>r*q*r) '' invV (w₀*(r*t*r)) ⊆ invV (w₀*t) \ {r}:=by
          rintro q' ⟨q,hq_in,rfl⟩;have hqr : q≠r:=by
            intro h;subst q;have h1:=(pf cs (w₀*t) hrTV.1).mp hrin.2;have h2:=(pf cs (w₀*(r*t*r)) hrTV.1).mp hq_in.2;have htr_ne : t*r*t≠r:=by
              intro hcomm;have hsign_tr : p1 cs t (p0 cs r)=p0 cs (t*r*t) ∨
                  p1 cs t (p0 cs r)=-p0 cs (t*r*t) :=
                qo cs ht.1 hrTV.1
              rcases hsign_tr with hp | hn
              · rw [hcomm] at hp
                have hpos : 0 < posEta (p1 cs w₀ (p0 cs r)):=by
                  rcases pg cs w₀ hrTV.1 with h' | h'
                  · exact pb h'
                  · exfalso;have:=pb h';rw [map_neg] at this
                    have:=(pf cs w₀ hrTV.1).mpr (by linarith)
                    have:=hpos_w0 hrTV;omega
                rw [map_mul] at h1;simp only [LinearEquiv.mul_apply] at h1;rw [hp] at h1;linarith
              · rw [hcomm] at hn
                have hact:=(p6 cs ht.1).2.2 (p0 cs r);rw [hn] at hact;have hsmul : p0 cs r=p4 M (p0 cs r) (p0 cs t) • p0 cs t:=by
                  have h2α : (2 : ℝ) • p0 cs r =
                      (2*p4 M (p0 cs r) (p0 cs t)) • p0 cs t:=by
                    calc (2 : ℝ) • p0 cs r=p0 cs r - (-p0 cs r):=by module
                      _=p0 cs r - (p0 cs r - (2*p4 M (p0 cs r) (p0 cs t)) • p0 cs t):=by
                        rw [← hact]
                      _=(2*p4 M (p0 cs r) (p0 cs t)) • p0 cs t:=by abel
                  have hhalf2:=congrArg ((2⁻¹ : ℝ) • ·) h2α;simpa [smul_smul] using hhalf2
                exact htr (rx cs hrTV.1 ht.1 hsmul).symm
            have htar : p1 cs t (p0 cs r)=-p0 cs (t*r*t):=by
              rcases qo cs ht.1 hrTV.1 with hp | hn
              · exfalso
                rw [map_mul] at h1;simp only [LinearEquiv.mul_apply] at h1;rw [hp] at h1;have hpos : 0 < posEta (p1 cs w₀ (p0 cs (t*r*t))):=by
                  rcases pg cs w₀ (hconj_TV ht hrTV).1 with h' | h'
                  · exact pb h'
                  · exfalso;have:=pb h';rw [map_neg] at this
                    have:=(pf cs w₀ (hconj_TV ht hrTV).1).mpr (by linarith)
                    have:=hpos_w0 (hconj_TV ht hrTV);omega
                linarith
              · exact hn
            have hr_ar : p1 cs r (p0 cs r)=-p0 cs r:=by
              rw [(p6 cs hrTV.1).2.2,(p6 cs hrTV.1).2.1];module
            have hcalc : p1 cs (w₀*(r*t*r)) (p0 cs r) =
                p1 cs w₀ (p0 cs (r*(t*r*t)*r)):=by
              rw [map_mul,map_mul,map_mul];simp only [LinearEquiv.mul_apply];rw [hr_ar,map_neg,htar,neg_neg,hgen_sign hr (hconj_TV ht hrTV) htr_ne]
            rw [hcalc] at h2;have hpos : 0 < posEta (p1 cs w₀ (p0 cs (r*(t*r*t)*r))):=by
              have hTV':=hconj_TV hrTV (hconj_TV ht hrTV);rcases pg cs w₀ hTV'.1 with h' | h'
              · exact pb h'
              · exfalso;have:=pb h';rw [map_neg] at this
                have:=(pf cs w₀ hTV'.1).mpr (by linarith)
                have:=hpos_w0 hTV';omega
            linarith
          have hq'_ne : r*q*r≠r:=by
            intro h;apply hqr
            calc q=r*(r*q*r)*r:=by
                  simp only [mul_assoc,hrTV.1.mul_self,mul_one];rw [← mul_assoc,hrTV.1.mul_self,one_mul]
              _=r*r*r:=by rw [h]
              _=r:=by rw [hrTV.1.mul_self,one_mul]
          refine ⟨⟨hconj_TV hrTV hq_in.1,?_⟩,hq'_ne⟩;rw [pf cs (w₀*t) (hconj_TV hrTV hq_in.1).1];have h2:=(pf cs (w₀*(r*t*r)) hq_in.1.1).mp hq_in.2;have hsign:=hgen_sign hr hq_in.1 hqr;rw [map_mul,map_mul,map_mul] at h2;simp only [LinearEquiv.mul_apply] at h2;rw [hsign] at h2;have hq'_TV:=hconj_TV hrTV hq_in.1;rcases qo cs ht.1 hq'_TV.1 with hp | hn
          · exfalso
            rw [hp] at h2;have htq'_ne : t*(r*q*r)*t≠r:=by
              intro h;have hq'_eq : r*q*r=t*r*t:=by
                calc r*q*r=t*(t*(r*q*r)*t)*t:=by
                      calc r*q*r=(t*t)*(r*q*r)*(t*t):=by
                            rw [ht.1.mul_self,one_mul,mul_one]
                        _=t*(t*(r*q*r)*t)*t:=by simp [mul_assoc]
                  _=t*r*t:=by rw [h]
              have htar : p1 cs t (p0 cs r)=p0 cs (t*r*t):=by
                rw [← hq'_eq]
                calc p1 cs t (p0 cs r)
                   =p1 cs t (p1 cs t (p0 cs (r*q*r))):=by
                      rw [hp,h]
                  _=p1 cs (t*t) (p0 cs (r*q*r)):=by simp [map_mul]
                  _=p0 cs (r*q*r):=by rw [ht.1.mul_self,map_one];rfl
              have h1:=(pf cs (w₀*t) hrTV.1).mp hrin.2;rw [map_mul] at h1;simp only [LinearEquiv.mul_apply] at h1;rw [htar] at h1;have hpos : 0 < posEta (p1 cs w₀ (p0 cs (t*r*t))):=by
                rcases pg cs w₀ (hconj_TV ht hrTV).1 with h' | h'
                · exact pb h'
                · exfalso;have:=pb h';rw [map_neg] at this
                  have:=(pf cs w₀ (hconj_TV ht hrTV).1).mpr (by linarith)
                  have:=hpos_w0 (hconj_TV ht hrTV);omega
              linarith
            rw [hgen_sign hr (hconj_TV ht hq'_TV) htq'_ne] at h2;have hTV':=hconj_TV hrTV (hconj_TV ht hq'_TV);have hpos : 0 < posEta (p1 cs w₀ (p0 cs (r*(t*(r*q*r)*t)*r))):=by
              rcases pg cs w₀ hTV'.1 with h' | h'
              · exact pb h'
              · exfalso;have:=pb h';rw [map_neg] at this
                have:=(pf cs w₀ hTV'.1).mpr (by linarith)
                have:=hpos_w0 hTV';omega
            linarith
          · rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hn,map_neg,map_neg]
            have hpos : 0 < posEta (p1 cs w₀ (p0 cs (t*(r*q*r)*t))):=by
              rcases pg cs w₀ (hconj_TV ht hq'_TV).1 with h' | h'
              · exact pb h'
              · exfalso;have:=pb h';rw [map_neg] at this
                have:=(pf cs w₀ (hconj_TV ht hq'_TV).1).mpr (by linarith)
                have:=hpos_w0 (hconj_TV ht hq'_TV);omega
            linarith
        have hinj : Function.Injective (fun q=>r*q*r):=fun a b hab=>by
          have:=congrArg (fun x=>r*x*r) hab;simpa [mul_assoc,hrTV.1.mul_self] using this
        have hlt_nc : (invV (w₀*(r*t*r))).ncard < k:=by
          have h1 : (invV (w₀*(r*t*r))).ncard =
              ((fun q=>r*q*r) '' invV (w₀*(r*t*r))).ncard :=
            (Set.ncard_image_of_injective _ hinj).symm
          have h2 : ((fun q=>r*q*r) '' invV (w₀*(r*t*r))).ncard ≤
              (invV (w₀*t) \ {r}).ncard :=
            Set.ncard_le_ncard hsub ((hinvV_fin (w₀*t)).sdiff)
          have h3:=Set.ncard_sdiff_singleton_of_mem hrin;have hpos : 0 < (invV (w₀*t)).ncard:=(Set.ncard_pos (hinvV_fin (w₀*t))).mpr ⟨r,hrin⟩;omega
        have ht'_mem:=ih (invV (w₀*(r*t*r))).ncard hlt_nc (r*t*r) ht'_TV rfl;have ht_eq : t=r*(r*t*r)*r:=by
          simp only [mul_assoc,hrTV.1.mul_self,mul_one];rw [← mul_assoc,hrTV.1.mul_self,one_mul]
        rw [ht_eq];exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hr_mem ht'_mem) hr_mem
  have hWV_le : W_V ≤ Subgroup.closure ({r₁,r₂} : Set W) :=
    (Subgroup.closure_le _).mpr hTV_sub_gen
  let gen : Bool → W:=fun b=>if b then r₁ else r₂
  have hgen_or : ∀ b,gen b=r₁∨gen b=r₂:=by intro b;cases b <;> simp [gen]
  have hgen_TV' : ∀ b,gen b ∈ T_V:=fun b=>hgen_TV (hgen_or b)
  let altW : Bool → ℕ → W:=fun b n =>
    (Nat.rec (motive:=fun _=>Bool → W) (fun _=>1) (fun _ ih c=>ih (!c)*gen c) n) b
  have haltW_zero : ∀ b,altW b 0=1:=fun _=>rfl;have haltW_succ : ∀ b n,altW b (n+1)=altW (!b) n*gen b:=fun _ _=>rfl;have hconj_r1_zpow : ∀ n : ℤ,r₁*(r₁*r₂) ^ n*r₁=(r₁*r₂) ^ (-n):=by
    have hstep1 : r₁*(r₁*r₂)*r₁=(r₁*r₂)⁻¹:=by
      rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv,← mul_assoc,hr₁.1.mul_self,one_mul]
    have hstep2 : r₁*(r₁*r₂)⁻¹*r₁=r₁*r₂:=by
      rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv,mul_assoc,mul_assoc,hr₁.1.mul_self,mul_one]
    intro n
    induction n using Int.induction_on with
    | zero=>simp [hr₁.1.mul_self]
    | succ n ih =>
      calc r₁*(r₁*r₂) ^ ((n : ℤ)+1)*r₁
         =(r₁*(r₁*r₂) ^ (n : ℤ)*r₁)*(r₁*(r₁*r₂)*r₁):=by
            rw [zpow_add_one]
            calc r₁*((r₁*r₂) ^ (n : ℤ)*(r₁*r₂))*r₁
               =r₁*(r₁*r₂) ^ (n : ℤ)*(r₁*r₁)*(r₁*r₂)*r₁:=by
                  rw [hr₁.1.mul_self,mul_one];simp [mul_assoc]
              _=(r₁*(r₁*r₂) ^ (n : ℤ)*r₁)*(r₁*(r₁*r₂)*r₁):=by simp [mul_assoc]
        _=(r₁*r₂) ^ (-(n : ℤ))*(r₁*r₂)⁻¹:=by rw [ih,hstep1]
        _=(r₁*r₂) ^ (-((n : ℤ)+1)):=by
            rw [neg_add,zpow_add,zpow_neg_one]
    | pred n ih =>
      calc r₁*(r₁*r₂) ^ (-(n : ℤ) - 1)*r₁
         =(r₁*(r₁*r₂) ^ (-(n : ℤ))*r₁)*(r₁*(r₁*r₂)⁻¹*r₁):=by
            rw [zpow_sub_one]
            calc r₁*((r₁*r₂) ^ (-(n : ℤ))*(r₁*r₂)⁻¹)*r₁
               =r₁*(r₁*r₂) ^ (-(n : ℤ))*(r₁*r₁)*(r₁*r₂)⁻¹*r₁:=by
                  rw [hr₁.1.mul_self,mul_one];simp [mul_assoc]
              _=(r₁*(r₁*r₂) ^ (-(n : ℤ))*r₁)*(r₁*(r₁*r₂)⁻¹*r₁):=by simp [mul_assoc]
        _=(r₁*r₂) ^ (-(-(n : ℤ)))*(r₁*r₂):=by rw [ih,hstep2]
        _=(r₁*r₂) ^ (-(-(n : ℤ) - 1)):=by
            have : -(-(n : ℤ) - 1)=-(-(n : ℤ))+1:=by omega
            rw [this,zpow_add_one]
  have hdihedral_elem : ∀ g ∈ Subgroup.closure ({r₁,r₂} : Set W),
      ∃ k : ℤ,g=(r₁*r₂) ^ k∨g=(r₁*r₂) ^ k*r₁:=by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · rw [hx];exact ⟨0,Or.inr (by simp)⟩
      · rw [hx];refine ⟨-1,Or.inr ?_⟩
        have hinv : (r₁*r₂)⁻¹=r₂*r₁:=by
          rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv]
        rw [zpow_neg_one,hinv,mul_assoc,hr₁.1.mul_self,mul_one]
    | one=>exact ⟨0,Or.inl (by simp)⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨k,rfl | rfl⟩:=ihx <;> obtain ⟨m,rfl | rfl⟩:=ihy
      · exact ⟨k+m,Or.inl (by rw [zpow_add])⟩
      · exact ⟨k+m,Or.inr (by rw [zpow_add,mul_assoc])⟩
      · refine ⟨k - m,Or.inr ?_⟩
        have hm : r₁*(r₁*r₂) ^ m=(r₁*r₂) ^ (-m)*r₁:=by
          calc r₁*(r₁*r₂) ^ m=(r₁*(r₁*r₂) ^ m*r₁)*r₁:=by
                rw [mul_assoc,hr₁.1.mul_self,mul_one]
            _=(r₁*r₂) ^ (-m)*r₁:=by rw [hconj_r1_zpow m]
        rw [mul_assoc,hm,← mul_assoc,← zpow_add,sub_eq_add_neg]
      · refine ⟨k - m,Or.inl ?_⟩
        calc (r₁*r₂) ^ k*r₁*((r₁*r₂) ^ m*r₁)
           =(r₁*r₂) ^ k*(r₁*(r₁*r₂) ^ m*r₁):=by simp [mul_assoc]
          _=(r₁*r₂) ^ k*(r₁*r₂) ^ (-m):=by rw [hconj_r1_zpow m]
          _=(r₁*r₂) ^ (k - m):=by rw [← zpow_add,sub_eq_add_neg]
    | inv x _ ihx =>
      obtain ⟨k,rfl | rfl⟩:=ihx
      · exact ⟨-k,Or.inl (by rw [zpow_neg])⟩
      · refine ⟨k,Or.inr ?_⟩
        rw [mul_inv_rev,hr₁.1.inv,← zpow_neg]
        calc r₁*(r₁*r₂) ^ (-k)=(r₁*(r₁*r₂) ^ (-k)*r₁)*r₁:=by
              rw [mul_assoc,hr₁.1.mul_self,mul_one]
          _=(r₁*r₂) ^ k*r₁:=by rw [hconj_r1_zpow (-k),neg_neg]
  have heq_one_of_invV_empty : ∀ g ∈ W_V,invV (w₀*g)=∅ → g=1:=by
    intro g hg hemp;have hg_pos : ∀ {t : W},t ∈ T_V → IsPosVec (p1 cs g (p0 cs t)):=by
      intro t ht;rcases pg cs g ht.1 with hpos | hneg
      · exact hpos
      · exfalso
        have hgt_TV : g*t*g⁻¹ ∈ T_V:=by
          have hconj_g : ∀ h ∈ W_V,(∀ q ∈ T_V,h*q*h⁻¹ ∈ T_V)∧(∀ q ∈ T_V,h⁻¹*q*h ∈ T_V):=by
            intro h hh
            induction hh using Subgroup.closure_induction with
            | mem x hx =>
              refine ⟨fun q hq=>by rw [hx.1.inv];exact hconj_TV hx hq,
                fun q hq=>by rw [hx.1.inv];exact hconj_TV hx hq⟩
            | one=>exact ⟨fun q hq=>by simpa using hq,fun q hq=>by simpa using hq⟩
            | mul x y _ _ ihx ihy =>
              refine ⟨fun q hq=>?_,fun q hq=>?_⟩
              · have : x*y*q*(x*y)⁻¹=x*(y*q*y⁻¹)*x⁻¹:=by
                  rw [mul_inv_rev];simp [mul_assoc]
                rw [this];exact ihx.1 _ (ihy.1 _ hq)
              · have : (x*y)⁻¹*q*(x*y)=y⁻¹*(x⁻¹*q*x)*y:=by
                  rw [mul_inv_rev];simp [mul_assoc]
                rw [this];exact ihy.2 _ (ihx.2 _ hq)
            | inv x _ ihx=>exact ⟨fun q hq=>by simpa using ihx.2 q hq,fun q hq=>by simpa using ihx.1 q hq⟩
          exact (hconj_g g hg).1 t ht
        have hg_eq : p1 cs g (p0 cs t)=-p0 cs (g*t*g⁻¹):=by
          have hform : p4 M (-p1 cs g (p0 cs t)) (-p1 cs g (p0 cs t))=1:=by
            rw [← neg_one_smul ℝ (p1 cs g (p0 cs t)),
                ph,po,pn]
            rw [(p6 cs ht.1).2.1];ring
          have hact : ∀ v : I →₀ ℝ,p1 cs (g*t*g⁻¹) v =
              v - (2*p4 M v (-p1 cs g (p0 cs t))) • (-p1 cs g (p0 cs t)):=by
            intro v;have h1 : p1 cs (g*t*g⁻¹) v=p1 cs g (p1 cs t (p1 cs g⁻¹ v)):=by
              simp only [LinearEquiv.mul_apply,map_mul]
            rw [h1,(p6 cs ht.1).2.2,map_sub,map_smul];have hgg : p1 cs g (p1 cs g⁻¹ v)=v:=by
              calc p1 cs g (p1 cs g⁻¹ v)=p1 cs (g*g⁻¹) v:=by simp
                _=v:=by rw [mul_inv_cancel,map_one];rfl
            rw [hgg];have hc : p4 M (p1 cs g⁻¹ v) (p0 cs t) =
                p4 M v (p1 cs g (p0 cs t)):=by
              calc p4 M (p1 cs g⁻¹ v) (p0 cs t)
                 =p4 M (p1 cs g (p1 cs g⁻¹ v)) (p1 cs g (p0 cs t)) :=
                    (pn cs g _ _).symm
                _=p4 M v (p1 cs g (p0 cs t)):=by rw [hgg]
            rw [hc,← neg_one_smul ℝ (p1 cs g (p0 cs t)),po,smul_smul];ring_nf
          have heq:=q8 cs hgt_TV.1 hneg hform hact;rw [← heq,neg_neg]
        have hlt : posEta (p1 cs (w₀*g) (p0 cs t)) < 0:=by
          rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hg_eq,map_neg,map_neg];have hpos : 0 < posEta (p1 cs w₀ (p0 cs (g*t*g⁻¹))):=by
            rcases pg cs w₀ hgt_TV.1 with h' | h'
            · exact pb h'
            · exfalso;have:=pb h';rw [map_neg] at this
              have:=(pf cs w₀ hgt_TV.1).mpr (by linarith)
              have:=hpos_w0 hgt_TV;omega
          linarith
        have hmem : t ∈ invV (w₀*g) :=
          ⟨ht,(pf cs (w₀*g) ht.1).mpr hlt⟩
        rw [hemp] at hmem;exact hmem
    obtain ⟨k,rfl | rfl⟩:=hdihedral_elem g (hWV_le hg)
    ·
      by_cases hk0 : k=0
      · rw [hk0,zpow_zero]
      ·
        let c : ℝ:=p4 M (p0 cs r₁) (p0 cs r₂)
        have hc_le0 : c ≤ 0:=by
          by_contra hc_pos;push Not at hc_pos;have hsign:=hrefl_sign_of_extreme hr₁ (Or.inl hmin_r1) hr₂ hr₁_ne_r₂.symm;have hact:=(p6 cs hr₁.1).2.2 (p0 cs r₂);rw [hsign] at hact;have hsym : p4 M (p0 cs r₂) (p0 cs r₁)=c:=qd M _ _;rw [hsym] at hact;have hq':=hconj_TV hr₁ hr₂;have hq'_ne : r₁*r₂*r₁≠r₂:=by
            intro h;rw [h] at hact;have h0 : (2*c) • p0 cs r₁=0:=by
              have:=sub_eq_self.mp hact.symm;simpa using this
            have hα1_ne : p0 cs r₁≠0:=(p6 cs hr₁.1).1.1;have : 2*c=0:=(smul_eq_zero.mp h0).resolve_right hα1_ne;linarith
          have hsumV : (⟨p0 cs r₂,hr₂.2⟩ : V) =
              ⟨p0 cs (r₁*r₂*r₁),hq'.2⟩+(2*c) • ⟨p0 cs r₁,hr₁.2⟩ :=
            Subtype.ext (by change p0 cs r₂=p0 cs (r₁*r₂*r₁)+(2*c) • p0 cs r₁;rw [hact];abel)
          have hη_eq : η ⟨p0 cs r₂,hr₂.2⟩ =
              η ⟨p0 cs (r₁*r₂*r₁),hq'.2⟩+(2*c)*η ⟨p0 cs r₁,hr₁.2⟩:=by
            have:=congrArg η hsumV;rw [map_add,map_smul,smul_eq_mul] at this;exact this
          have hψ_eq : ψ ⟨p0 cs r₂,hr₂.2⟩ =
              ψ ⟨p0 cs (r₁*r₂*r₁),hq'.2⟩+(2*c)*ψ ⟨p0 cs r₁,hr₁.2⟩:=by
            have:=congrArg ψ hsumV;rw [hψ_add,hψ_smul] at this;exact this
          have hη1:=hη_pos hr₁;have hη2:=hη_pos hr₂;have hηq':=hη_pos hq';have hlt1 : slope r₁ hr₁ < slope r₂ hr₂ :=
            lt_of_le_of_ne (hmin_r1 r₂ hr₂) (fun h=>hr₁_ne_r₂ (hslope_inj hr₁ hr₂ h))
          have hlt2 : slope (r₁*r₂*r₁) hq' < slope r₂ hr₂ :=
            lt_of_le_of_ne (hmax_r2 (r₁*r₂*r₁) hq') (fun h=>hq'_ne (hslope_inj hq' hr₂ h))
          have h1 : η ⟨p0 cs r₂,hr₂.2⟩*slope r₂ hr₂=ψ ⟨p0 cs r₂,hr₂.2⟩ :=
            mul_div_cancel₀ _ (ne_of_gt hη2)
          have h2 : η ⟨p0 cs (r₁*r₂*r₁),hq'.2⟩*slope (r₁*r₂*r₁) hq' =
              ψ ⟨p0 cs (r₁*r₂*r₁),hq'.2⟩:=mul_div_cancel₀ _ (ne_of_gt hηq')
          have h3 : η ⟨p0 cs r₁,hr₁.2⟩*slope r₁ hr₁=ψ ⟨p0 cs r₁,hr₁.2⟩ :=
            mul_div_cancel₀ _ (ne_of_gt hη1)
          have h2c_pos : 0 < 2*c:=by linarith
          have ha : η ⟨p0 cs (r₁*r₂*r₁),hq'.2⟩*slope (r₁*r₂*r₁) hq' <
              η ⟨p0 cs (r₁*r₂*r₁),hq'.2⟩*slope r₂ hr₂:=mul_lt_mul_of_pos_left hlt2 hηq'
          have hb : (2*c*η ⟨p0 cs r₁,hr₁.2⟩)*slope r₁ hr₁ <
              (2*c*η ⟨p0 cs r₁,hr₁.2⟩)*slope r₂ hr₂:=mul_lt_mul_of_pos_left hlt1 (mul_pos h2c_pos hη1)
          have hc : η ⟨p0 cs r₂,hr₂.2⟩*slope r₂ hr₂ =
              η ⟨p0 cs (r₁*r₂*r₁),hq'.2⟩*slope r₂ hr₂ +
              (2*c*η ⟨p0 cs r₁,hr₁.2⟩)*slope r₂ hr₂:=by
            rw [hη_eq];ring
          have h3' : 2*c*η ⟨p0 cs r₁,hr₁.2⟩*slope r₁ hr₁=2*c*ψ ⟨p0 cs r₁,hr₁.2⟩:=by
            rw [mul_assoc,h3]
          linarith
        by_cases hc_le_neg1 : c ≤ -1
        ·
          have hneg_pow : ∀ m : ℕ,1 ≤ m →
              ∃ a b : ℝ,0 < b∧b < a ∧
                p1 cs ((r₁*r₂) ^ m) (p0 cs r₂)=-(a • p0 cs r₁+b • p0 cs r₂):=by
            intro m hm
            induction m with
            | zero=>omega
            | succ m ih =>
              have hr1_1 : p1 cs r₁ (p0 cs r₁)=-p0 cs r₁:=by
                rw [(p6 cs hr₁.1).2.2,(p6 cs hr₁.1).2.1];module
              have hr1_2 : p1 cs r₁ (p0 cs r₂)=p0 cs r₂ - (2*c) • p0 cs r₁:=by
                rw [(p6 cs hr₁.1).2.2,qd]
              have hr2_1 : p1 cs r₂ (p0 cs r₁)=p0 cs r₁ - (2*c) • p0 cs r₂:=by
                rw [(p6 cs hr₂.1).2.2]
              have hr2_2 : p1 cs r₂ (p0 cs r₂)=-p0 cs r₂:=by
                rw [(p6 cs hr₂.1).2.2,(p6 cs hr₂.1).2.1];module
              have hstep_1 : p1 cs (r₁*r₂) (p0 cs r₁) =
                  (4*c ^ 2 - 1) • p0 cs r₁+(-2*c) • p0 cs r₂:=by
                rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hr2_1,map_sub,map_smul,hr1_1,hr1_2];module
              have hstep_2 : p1 cs (r₁*r₂) (p0 cs r₂) =
                  (2*c) • p0 cs r₁ - p0 cs r₂:=by
                rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hr2_2,map_neg,hr1_2];module
              rcases m with _ | m
              · refine ⟨-2*c,1,by norm_num,by linarith,?_⟩
                rw [pow_one,hstep_2];module
              · obtain ⟨a,b,hb,hba,hprev⟩:=ih (by omega)
                refine ⟨(4*c ^ 2 - 1)*a+2*c*b,(-2*c)*a - b,by nlinarith,
                  by nlinarith [sq_nonneg (c+1),mul_nonneg (show 0 ≤ -2*c - 2 by linarith) (show 0 ≤ a - b by linarith)],?_⟩
                rw [pow_succ',map_mul];simp only [LinearEquiv.mul_apply];rw [hprev,map_neg,map_add,map_smul,map_smul,hstep_1,hstep_2];module
          have hneg_pow_inv : ∀ m : ℕ,1 ≤ m →
              ∃ a b : ℝ,0 < b∧b < a ∧
                p1 cs ((r₂*r₁) ^ m) (p0 cs r₁)=-(a • p0 cs r₂+b • p0 cs r₁):=by
            intro m hm
            induction m with
            | zero=>omega
            | succ m ih =>
              have hr1_1 : p1 cs r₁ (p0 cs r₁)=-p0 cs r₁:=by
                rw [(p6 cs hr₁.1).2.2,(p6 cs hr₁.1).2.1];module
              have hr1_2 : p1 cs r₁ (p0 cs r₂)=p0 cs r₂ - (2*c) • p0 cs r₁:=by
                rw [(p6 cs hr₁.1).2.2,qd]
              have hr2_1 : p1 cs r₂ (p0 cs r₁)=p0 cs r₁ - (2*c) • p0 cs r₂:=by
                rw [(p6 cs hr₂.1).2.2]
              have hr2_2 : p1 cs r₂ (p0 cs r₂)=-p0 cs r₂:=by
                rw [(p6 cs hr₂.1).2.2,(p6 cs hr₂.1).2.1];module
              have hstep_2 : p1 cs (r₂*r₁) (p0 cs r₂) =
                  (4*c ^ 2 - 1) • p0 cs r₂+(-2*c) • p0 cs r₁:=by
                rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hr1_2,map_sub,map_smul,hr2_2,hr2_1];module
              have hstep_1 : p1 cs (r₂*r₁) (p0 cs r₁) =
                  (2*c) • p0 cs r₂ - p0 cs r₁:=by
                rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hr1_1,map_neg,hr2_1];module
              rcases m with _ | m
              · refine ⟨-2*c,1,by norm_num,by linarith,?_⟩
                rw [pow_one,hstep_1];module
              · obtain ⟨a,b,hb,hba,hprev⟩:=ih (by omega)
                refine ⟨(4*c ^ 2 - 1)*a+2*c*b,(-2*c)*a - b,by nlinarith,
                  by nlinarith [sq_nonneg (c+1),mul_nonneg (show 0 ≤ -2*c - 2 by linarith) (show 0 ≤ a - b by linarith)],?_⟩
                rw [pow_succ',map_mul];simp only [LinearEquiv.mul_apply];rw [hprev,map_neg,map_add,map_smul,map_smul,hstep_2,hstep_1];module
          exfalso;rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
          ·
            let m : ℕ:=(-k).toNat
            have hm : 1 ≤ m:=by omega
            have hpow : (r₁*r₂) ^ k=(r₂*r₁) ^ m:=by
              have hk_eq : k=-(m : ℤ):=by omega
              rw [hk_eq,zpow_neg,zpow_natCast,← inv_pow,mul_inv_rev,hr₁.1.inv,hr₂.1.inv]
            obtain ⟨a,b,hb,hba,heq⟩:=hneg_pow_inv m hm;have hpos:=hg_pos hr₁;rw [hpow,heq] at hpos;have h1:=pb hpos;rw [map_neg,map_add,map_smul,map_smul] at h1;have hη1:=hη_pos hr₁;have hη2:=hη_pos hr₂;change -(a*η ⟨p0 cs r₂,hr₂.2⟩+b*η ⟨p0 cs r₁,hr₁.2⟩) > 0 at h1;nlinarith
          ·
            let m : ℕ:=k.toNat
            have hm : 1 ≤ m:=by omega
            have hpow : (r₁*r₂) ^ k=(r₁*r₂) ^ m:=by
              have hk_eq : k=(m : ℤ):=by omega
              rw [hk_eq,zpow_natCast]
            obtain ⟨a,b,hb,hba,heq⟩:=hneg_pow m hm;have hpos:=hg_pos hr₂;rw [hpow,heq] at hpos;have h1:=pb hpos;rw [map_neg,map_add,map_smul,map_smul] at h1;have hη1:=hη_pos hr₁;have hη2:=hη_pos hr₂;change -(a*η ⟨p0 cs r₁,hr₁.2⟩+b*η ⟨p0 cs r₂,hr₂.2⟩) > 0 at h1;nlinarith
        ·
          have hc_gt : -1 < c:=by linarith
          have hcone : ∀ {t : W} (ht : t ∈ T_V),
              ∃ p q : ℝ,0 ≤ p∧0 ≤ q ∧
                p0 cs t=p • p0 cs r₁+q • p0 cs r₂:=by
            intro t ht;have hlt : slope r₁ hr₁ < slope r₂ hr₂ :=
              lt_of_le_of_ne (hmin_r1 r₂ hr₂) (fun h=>hr₁_ne_r₂ (hslope_inj hr₁ hr₂ h))
            have hlo:=hmin_r1 t ht;have hhi:=hmax_r2 t ht;have hη1:=hη_pos hr₁;have hη2:=hη_pos hr₂;have hηt:=hη_pos ht
            let p : ℝ:=η ⟨p0 cs t,ht.2⟩*(slope r₂ hr₂ - slope t ht) /
                (η ⟨p0 cs r₁,hr₁.2⟩*(slope r₂ hr₂ - slope r₁ hr₁))
            let q : ℝ:=η ⟨p0 cs t,ht.2⟩*(slope t ht - slope r₁ hr₁) /
                (η ⟨p0 cs r₂,hr₂.2⟩*(slope r₂ hr₂ - slope r₁ hr₁))
            refine ⟨p,q,div_nonneg (mul_nonneg (le_of_lt hηt) (by linarith))
                (mul_nonneg (le_of_lt hη1) (by linarith)),
              div_nonneg (mul_nonneg (le_of_lt hηt) (by linarith))
                (mul_nonneg (le_of_lt hη2) (by linarith)),?_⟩
            have hη_match : η ⟨p0 cs t,ht.2⟩ =
                p*η ⟨p0 cs r₁,hr₁.2⟩+q*η ⟨p0 cs r₂,hr₂.2⟩:=by
              dsimp only [p,q];have hne1 : η ⟨p0 cs r₁,hr₁.2⟩≠0:=ne_of_gt hη1;have hne2 : η ⟨p0 cs r₂,hr₂.2⟩≠0:=ne_of_gt hη2;have hned : slope r₂ hr₂ - slope r₁ hr₁≠0:=by linarith
              field_simp;ring
            have hψ_match : ψ ⟨p0 cs t,ht.2⟩ =
                p*ψ ⟨p0 cs r₁,hr₁.2⟩+q*ψ ⟨p0 cs r₂,hr₂.2⟩:=by
              have ht_ψ : ψ ⟨p0 cs t,ht.2⟩=η ⟨p0 cs t,ht.2⟩*slope t ht:=by
                dsimp only [slope];field_simp [ne_of_gt hηt]
              have h1_ψ : ψ ⟨p0 cs r₁,hr₁.2⟩=η ⟨p0 cs r₁,hr₁.2⟩*slope r₁ hr₁:=by
                dsimp only [slope];field_simp [ne_of_gt hη1]
              have h2_ψ : ψ ⟨p0 cs r₂,hr₂.2⟩=η ⟨p0 cs r₂,hr₂.2⟩*slope r₂ hr₂:=by
                dsimp only [slope];field_simp [ne_of_gt hη2]
              rw [ht_ψ,h1_ψ,h2_ψ];dsimp only [p,q];have hne1 : η ⟨p0 cs r₁,hr₁.2⟩≠0:=ne_of_gt hη1;have hne2 : η ⟨p0 cs r₂,hr₂.2⟩≠0:=ne_of_gt hη2;have hned : slope r₂ hr₂ - slope r₁ hr₁≠0:=by linarith
              field_simp;ring
            have hV_eq : (⟨p0 cs t,ht.2⟩ : V) =
                p • ⟨p0 cs r₁,hr₁.2⟩+q • ⟨p0 cs r₂,hr₂.2⟩:=by
              rw [hdecomp ⟨p0 cs t,ht.2⟩,hdecomp (p • ⟨p0 cs r₁,hr₁.2⟩+q • ⟨p0 cs r₂,hr₂.2⟩)];rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← hη_match];rw [hψ_add,hψ_smul,hψ_smul,← hψ_match]
            exact congrArg Subtype.val hV_eq
          have hg_conj_TV : ∀ {q : W},q ∈ T_V →
              ((r₁*r₂) ^ k)*q*((r₁*r₂) ^ k)⁻¹ ∈ T_V:=by
            have hstep : ∀ {q : W},q ∈ T_V → (r₁*r₂)*q*(r₁*r₂)⁻¹ ∈ T_V:=by
              intro q hq;have : (r₁*r₂)*q*(r₁*r₂)⁻¹=r₁*(r₂*q*r₂)*r₁:=by
                rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv];simp [mul_assoc]
              rw [this];exact hconj_TV hr₁ (hconj_TV hr₂ hq)
            have hstep_inv : ∀ {q : W},q ∈ T_V → (r₁*r₂)⁻¹*q*(r₁*r₂) ∈ T_V:=by
              intro q hq;have : (r₁*r₂)⁻¹*q*(r₁*r₂)=r₂*(r₁*q*r₁)*r₂:=by
                rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv];simp [mul_assoc]
              rw [this];exact hconj_TV hr₂ (hconj_TV hr₁ hq)
            have hnat : ∀ (n : ℕ) {q : W},q ∈ T_V → (r₁*r₂) ^ n*q*((r₁*r₂) ^ n)⁻¹ ∈ T_V:=by
              intro n;induction n with
              | zero=>intro q hq;simpa using hq
              | succ n ih =>
                intro q hq;have : (r₁*r₂) ^ (n+1)*q*((r₁*r₂) ^ (n+1))⁻¹ =
                    (r₁*r₂)*((r₁*r₂) ^ n*q*((r₁*r₂) ^ n)⁻¹)*(r₁*r₂)⁻¹:=by
                  rw [pow_succ',mul_inv_rev];simp [mul_assoc]
                rw [this];exact hstep (ih hq)
            have hnat_inv : ∀ (n : ℕ) {q : W},q ∈ T_V → ((r₁*r₂) ^ n)⁻¹*q*(r₁*r₂) ^ n ∈ T_V:=by
              intro n;induction n with
              | zero=>intro q hq;simpa using hq
              | succ n ih =>
                intro q hq;have : ((r₁*r₂) ^ (n+1))⁻¹*q*(r₁*r₂) ^ (n+1) =
                    (r₁*r₂)⁻¹*(((r₁*r₂) ^ n)⁻¹*q*(r₁*r₂) ^ n)*(r₁*r₂):=by
                  rw [pow_succ,mul_inv_rev];simp [mul_assoc]
                rw [this];exact hstep_inv (ih hq)
            intro q hq;rcases Int.eq_nat_or_neg k with ⟨n,rfl | rfl⟩
            · simpa using hnat n hq
            · simpa using hnat_inv n hq
          have hg_eq_root : ∀ {q : W} (hq : q ∈ T_V),
              p1 cs ((r₁*r₂) ^ k) (p0 cs q) =
                p0 cs (((r₁*r₂) ^ k)*q*((r₁*r₂) ^ k)⁻¹):=by
            intro q hq;have hpos:=hg_pos hq;have hq':=hg_conj_TV hq;have hform : p4 M (p1 cs ((r₁*r₂) ^ k) (p0 cs q))
                (p1 cs ((r₁*r₂) ^ k) (p0 cs q))=1:=by
              rw [pn];exact (p6 cs hq.1).2.1
            have hact : ∀ v : I →₀ ℝ,p1 cs (((r₁*r₂) ^ k)*q*((r₁*r₂) ^ k)⁻¹) v =
                v - (2*p4 M v (p1 cs ((r₁*r₂) ^ k) (p0 cs q))) •
                  p1 cs ((r₁*r₂) ^ k) (p0 cs q):=by
              intro v;have h1 : p1 cs (((r₁*r₂) ^ k)*q*((r₁*r₂) ^ k)⁻¹) v =
                  p1 cs ((r₁*r₂) ^ k) (p1 cs q (p1 cs ((r₁*r₂) ^ k)⁻¹ v)):=by
                simp [map_mul]
              rw [h1,(p6 cs hq.1).2.2,map_sub,map_smul];have hgg : p1 cs ((r₁*r₂) ^ k) (p1 cs ((r₁*r₂) ^ k)⁻¹ v)=v:=by
                calc p1 cs ((r₁*r₂) ^ k) (p1 cs ((r₁*r₂) ^ k)⁻¹ v)
                   =p1 cs (((r₁*r₂) ^ k)*((r₁*r₂) ^ k)⁻¹) v:=by simp [map_mul]
                  _=v:=by rw [mul_inv_cancel,map_one];rfl
              rw [hgg];have hc' : p4 M (p1 cs ((r₁*r₂) ^ k)⁻¹ v) (p0 cs q) =
                  p4 M v (p1 cs ((r₁*r₂) ^ k) (p0 cs q)):=by
                calc p4 M (p1 cs ((r₁*r₂) ^ k)⁻¹ v) (p0 cs q)
                   =p4 M (p1 cs ((r₁*r₂) ^ k) (p1 cs ((r₁*r₂) ^ k)⁻¹ v))
                        (p1 cs ((r₁*r₂) ^ k) (p0 cs q)) :=
                      (pn cs ((r₁*r₂) ^ k) _ _).symm
                  _=p4 M v (p1 cs ((r₁*r₂) ^ k) (p0 cs q)):=by rw [hgg]
              rw [hc']
            exact q8 cs hq'.1 hpos hform hact
          obtain ⟨p₁,q₁,hp1,hq1,hg1⟩:=hcone (hg_conj_TV hr₁);obtain ⟨p₂,q₂,hp2,hq2,hg2⟩:=hcone (hg_conj_TV hr₂);rw [← hg_eq_root hr₁] at hg1;rw [← hg_eq_root hr₂] at hg2;have hdet_one : p₁*q₂ - q₁*p₂=1:=by
            have hdet_step : ∀ (n : ℤ),∃ a₁ b₁ a₂ b₂ : ℝ,
                p1 cs ((r₁*r₂) ^ n) (p0 cs r₁)=a₁ • p0 cs r₁+b₁ • p0 cs r₂ ∧
                p1 cs ((r₁*r₂) ^ n) (p0 cs r₂)=a₂ • p0 cs r₁+b₂ • p0 cs r₂ ∧
                a₁*b₂ - b₁*a₂=1:=by
              have hr1_self : p1 cs r₁ (p0 cs r₁)=-p0 cs r₁:=by
                rw [(p6 cs hr₁.1).2.2,(p6 cs hr₁.1).2.1];module
              have hr2_self : p1 cs r₂ (p0 cs r₂)=-p0 cs r₂:=by
                rw [(p6 cs hr₂.1).2.2,(p6 cs hr₂.1).2.1];module
              have hr1_2 : p1 cs r₁ (p0 cs r₂)=p0 cs r₂ - (2*c) • p0 cs r₁:=by
                rw [(p6 cs hr₁.1).2.2,qd]
              have hr2_1 : p1 cs r₂ (p0 cs r₁)=p0 cs r₁ - (2*c) • p0 cs r₂:=by
                rw [(p6 cs hr₂.1).2.2]
              have hstep_1 : p1 cs (r₁*r₂) (p0 cs r₁) =
                  (4*c ^ 2 - 1) • p0 cs r₁+(-2*c) • p0 cs r₂:=by
                rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hr2_1,map_sub,map_smul,hr1_self,hr1_2];module
              have hstep_2 : p1 cs (r₁*r₂) (p0 cs r₂) =
                  (2*c) • p0 cs r₁+(-1 : ℝ) • p0 cs r₂:=by
                rw [map_mul];simp only [LinearEquiv.mul_apply];rw [hr2_self,map_neg,hr1_2];module
              have hstep_1' : p1 cs (r₁*r₂)⁻¹ (p0 cs r₁) =
                  (-1 : ℝ) • p0 cs r₁+(2*c) • p0 cs r₂:=by
                rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv,map_mul];simp only [LinearEquiv.mul_apply];rw [hr1_self,map_neg,hr2_1];module
              have hstep_2' : p1 cs (r₁*r₂)⁻¹ (p0 cs r₂) =
                  (-2*c) • p0 cs r₁+(4*c ^ 2 - 1) • p0 cs r₂:=by
                rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv,map_mul];simp only [LinearEquiv.mul_apply];rw [hr1_2,map_sub,map_smul,hr2_self,hr2_1];module
              intro n
              induction n using Int.induction_on with
              | zero=>exact ⟨1,0,0,1,by simp,by simp,by norm_num⟩
              | succ n ih =>
                obtain ⟨a₁,b₁,a₂,b₂,h1,h2,hd⟩:=ih
                refine ⟨(4*c ^ 2 - 1)*a₁+(2*c)*b₁,(-2*c)*a₁+(-1)*b₁,
                  (4*c ^ 2 - 1)*a₂+(2*c)*b₂,(-2*c)*a₂+(-1)*b₂,?_,?_,by nlinarith⟩
                · rw [add_comm (n : ℤ) 1,zpow_add,zpow_one,map_mul];simp only [LinearEquiv.mul_apply]
                  rw [h1,map_add,map_smul,map_smul,hstep_1,hstep_2];module
                · rw [add_comm (n : ℤ) 1,zpow_add,zpow_one,map_mul];simp only [LinearEquiv.mul_apply]
                  rw [h2,map_add,map_smul,map_smul,hstep_1,hstep_2];module
              | pred n ih =>
                obtain ⟨a₁,b₁,a₂,b₂,h1,h2,hd⟩:=ih
                refine ⟨(-1)*a₁+(-2*c)*b₁,(2*c)*a₁+(4*c ^ 2 - 1)*b₁,
                  (-1)*a₂+(-2*c)*b₂,(2*c)*a₂+(4*c ^ 2 - 1)*b₂,?_,?_,by nlinarith⟩
                · rw [show -(n : ℤ) - 1=(-1 : ℤ)+-(n : ℤ) by omega,zpow_add,zpow_neg_one,map_mul]
                  simp only [LinearEquiv.mul_apply];rw [h1,map_add,map_smul,map_smul,hstep_1',hstep_2'];module
                · rw [show -(n : ℤ) - 1=(-1 : ℤ)+-(n : ℤ) by omega,zpow_add,zpow_neg_one,map_mul]
                  simp only [LinearEquiv.mul_apply];rw [h2,map_add,map_smul,map_smul,hstep_1',hstep_2'];module
            obtain ⟨a₁,b₁,a₂,b₂,ha1,ha2,hdet⟩:=hdet_step k;have hindep12 : ∀ u₁ u₂ : ℝ,u₁ • p0 cs r₁+u₂ • p0 cs r₂=0 → u₁=0∧u₂=0:=by
              intro u₁ u₂ hu;by_cases hu1 : u₁=0
              · rw [hu1,zero_smul,zero_add] at hu
                exact ⟨hu1,(smul_eq_zero.mp hu).resolve_right (p6 cs hr₂.1).1.1⟩
              · exfalso
                have hsm : p0 cs r₁=(-u₂ / u₁) • p0 cs r₂:=by
                  have h1 : u₁ • p0 cs r₁=(-u₂) • p0 cs r₂:=by
                    calc u₁ • p0 cs r₁=u₁ • p0 cs r₁+u₂ • p0 cs r₂ - u₂ • p0 cs r₂:=by abel
                      _=0 - u₂ • p0 cs r₂:=by rw [hu]
                      _=(-u₂) • p0 cs r₂:=by module
                  have h2:=congrArg (u₁⁻¹ • ·) h1;simpa [smul_smul,inv_mul_cancel₀ hu1,div_eq_inv_mul] using h2
                exact hr₁_ne_r₂ (rx cs hr₁.1 hr₂.1 hsm)
            have h1_diff : (p₁ - a₁) • p0 cs r₁+(q₁ - b₁) • p0 cs r₂=0:=by
              calc (p₁ - a₁) • p0 cs r₁+(q₁ - b₁) • p0 cs r₂
                 =(p₁ • p0 cs r₁+q₁ • p0 cs r₂) -
                    (a₁ • p0 cs r₁+b₁ • p0 cs r₂):=by module
                _=0:=by rw [← hg1,← ha1,sub_self]
            have h2_diff : (p₂ - a₂) • p0 cs r₁+(q₂ - b₂) • p0 cs r₂=0:=by
              calc (p₂ - a₂) • p0 cs r₁+(q₂ - b₂) • p0 cs r₂
                 =(p₂ • p0 cs r₁+q₂ • p0 cs r₂) -
                    (a₂ • p0 cs r₁+b₂ • p0 cs r₂):=by module
                _=0:=by rw [← hg2,← ha2,sub_self]
            have ⟨hp1_eq,hq1_eq⟩:=hindep12 _ _ h1_diff;have ⟨hp2_eq,hq2_eq⟩:=hindep12 _ _ h2_diff;nlinarith
          have hB12 : p₁*p₂+q₁*q₂+c*(p₁*q₂+q₁*p₂)=c:=by
            have h:=pn cs ((r₁*r₂) ^ k) (p0 cs r₁) (p0 cs r₂);rw [hg1,hg2] at h
            rw [pt,ro,ro,
                ph,po,
                ph,po,
                ph,po,
                ph,po,
                (p6 cs hr₁.1).2.1,(p6 cs hr₂.1).2.1,
                qd M (p0 cs r₂) (p0 cs r₁)] at h
            change p₁*(p₂*1)+p₁*(q₂*c)+(q₁*(p₂*c)+q₁*(q₂*1))=c at h;linarith
          have hqp0 : q₁*p₂=0:=by
            by_contra hne;have hpos : 0 < q₁*p₂:=lt_of_le_of_ne (mul_nonneg hq1 hp2) (Ne.symm hne);have h1 : p₁*p₂+q₁*q₂=-2*c*(q₁*p₂):=by nlinarith
            have h2 : (p₁*p₂+q₁*q₂) ^ 2 ≥ 4*(p₁*q₂)*(q₁*p₂):=by
              nlinarith [sq_nonneg (p₁*p₂ - q₁*q₂)]
            have hc2 : c ^ 2 < 1:=by nlinarith
            have h3 : (p₁*p₂+q₁*q₂) ^ 2=4*c ^ 2*(q₁*p₂) ^ 2:=by
              rw [h1];ring
            nlinarith [sq_pos_of_pos hpos]
          have hp2_0 : p₂=0:=by
            rcases mul_eq_zero.mp hqp0 with hq1_0 | hp2_0
            · rw [hq1_0,zero_mul] at hB12 hdet_one
              have hp1_ne : p₁≠0:=by intro h;rw [h,zero_mul] at hdet_one;linarith
              have : p₁*p₂=0:=by nlinarith
              exact (mul_eq_zero.mp this).resolve_left hp1_ne
            · exact hp2_0
          have hq1_0 : q₁=0:=by
            rw [hp2_0,mul_zero] at hB12 hdet_one;have hq2_ne : q₂≠0:=by intro h;rw [h,mul_zero] at hdet_one;linarith
            have : q₁*q₂=0:=by nlinarith
            exact (mul_eq_zero.mp this).resolve_right hq2_ne
          have hp1_1 : p₁=1:=by
            have h:=pn cs ((r₁*r₂) ^ k) (p0 cs r₁) (p0 cs r₁)
            rw [hg1,hq1_0,zero_smul,add_zero,ph,po,
                (p6 cs hr₁.1).2.1] at h
            nlinarith
          have hq2_1 : q₂=1:=by nlinarith
          have hfix1 : p1 cs ((r₁*r₂) ^ k) (p0 cs r₁)=p0 cs r₁:=by
            rw [hg1,hp1_1,hq1_0];simp
          have hfix2 : p1 cs ((r₁*r₂) ^ k) (p0 cs r₂)=p0 cs r₂:=by
            rw [hg2,hp2_0,hq2_1];simp
          apply re cs;apply LinearEquiv.ext;intro v;rw [map_one];change p1 cs ((r₁*r₂) ^ k) v=v;have hdiff_V : ∀ (n : ℤ),p1 cs ((r₁*r₂) ^ n) v - v ∈ V:=by
            have hstep_V : ∀ w : I →₀ ℝ,p1 cs (r₁*r₂) w - w ∈ V:=by
              intro w;rw [map_mul];simp only [LinearEquiv.mul_apply]
              rw [(p6 cs hr₂.1).2.2,map_sub,map_smul,
                  (p6 cs hr₁.1).2.2,(p6 cs hr₁.1).2.2]
              have : w - (2*p4 M w (p0 cs r₁)) • p0 cs r₁ -
                  (2*p4 M w (p0 cs r₂)) •
                    (p0 cs r₂ - (2*p4 M (p0 cs r₂) (p0 cs r₁)) • p0 cs r₁) - w =
                  (-(2*p4 M w (p0 cs r₁))) • p0 cs r₁ -
                  (2*p4 M w (p0 cs r₂)) •
                    (p0 cs r₂ - (2*p4 M (p0 cs r₂) (p0 cs r₁)) • p0 cs r₁):=by module
              rw [this];exact V.sub_mem (V.smul_mem _ hr₁.2) (V.smul_mem _ (V.sub_mem hr₂.2 (V.smul_mem _ hr₁.2)))
            have hstep_V' : ∀ w : I →₀ ℝ,p1 cs (r₁*r₂)⁻¹ w - w ∈ V:=by
              intro w;rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv,map_mul];simp only [LinearEquiv.mul_apply]
              rw [(p6 cs hr₁.1).2.2,map_sub,map_smul,
                  (p6 cs hr₂.1).2.2,(p6 cs hr₂.1).2.2]
              have : w - (2*p4 M w (p0 cs r₂)) • p0 cs r₂ -
                  (2*p4 M w (p0 cs r₁)) •
                    (p0 cs r₁ - (2*p4 M (p0 cs r₁) (p0 cs r₂)) • p0 cs r₂) - w =
                  (-(2*p4 M w (p0 cs r₂))) • p0 cs r₂ -
                  (2*p4 M w (p0 cs r₁)) •
                    (p0 cs r₁ - (2*p4 M (p0 cs r₁) (p0 cs r₂)) • p0 cs r₂):=by module
              rw [this];exact V.sub_mem (V.smul_mem _ hr₂.2) (V.smul_mem _ (V.sub_mem hr₁.2 (V.smul_mem _ hr₂.2)))
            intro n
            induction n using Int.induction_on with
            | zero=>simp
            | succ n ih =>
              rw [add_comm (n : ℤ) 1,zpow_add,zpow_one,map_mul];simp only [LinearEquiv.mul_apply];have : p1 cs (r₁*r₂) (p1 cs ((r₁*r₂) ^ (n : ℤ)) v) - v =
                  (p1 cs (r₁*r₂) (p1 cs ((r₁*r₂) ^ (n : ℤ)) v) - p1 cs ((r₁*r₂) ^ (n : ℤ)) v) +
                  (p1 cs ((r₁*r₂) ^ (n : ℤ)) v - v):=by abel
              rw [this];exact V.add_mem (hstep_V _) ih
            | pred n ih =>
              rw [show -(n : ℤ) - 1=(-1 : ℤ)+-(n : ℤ) by omega,zpow_add,zpow_neg_one,map_mul]
              simp only [LinearEquiv.mul_apply];have : p1 cs (r₁*r₂)⁻¹ (p1 cs ((r₁*r₂) ^ (-(n : ℤ))) v) - v =
                  (p1 cs (r₁*r₂)⁻¹ (p1 cs ((r₁*r₂) ^ (-(n : ℤ))) v) - p1 cs ((r₁*r₂) ^ (-(n : ℤ))) v) +
                  (p1 cs ((r₁*r₂) ^ (-(n : ℤ))) v - v):=by abel
              rw [this];exact V.add_mem (hstep_V' _) ih
          have hspan12 : ∀ w ∈ V,∃ x y : ℝ,w=x • p0 cs r₁+y • p0 cs r₂:=by
            intro w hw;have hlt : slope r₁ hr₁ < slope r₂ hr₂ :=
              lt_of_le_of_ne (hmin_r1 r₂ hr₂) (fun h=>hr₁_ne_r₂ (hslope_inj hr₁ hr₂ h))
            have hη1:=hη_pos hr₁;have hη2:=hη_pos hr₂
            let x : ℝ:=(η ⟨w,hw⟩*slope r₂ hr₂ - ψ ⟨w,hw⟩) /
                (η ⟨p0 cs r₁,hr₁.2⟩*(slope r₂ hr₂ - slope r₁ hr₁))
            let y : ℝ:=(ψ ⟨w,hw⟩ - η ⟨w,hw⟩*slope r₁ hr₁) /
                (η ⟨p0 cs r₂,hr₂.2⟩*(slope r₂ hr₂ - slope r₁ hr₁))
            refine ⟨x,y,?_⟩;have hne1 : η ⟨p0 cs r₁,hr₁.2⟩≠0:=ne_of_gt hη1;have hne2 : η ⟨p0 cs r₂,hr₂.2⟩≠0:=ne_of_gt hη2;have hned : slope r₂ hr₂ - slope r₁ hr₁≠0:=by linarith
            have h1_ψ : ψ ⟨p0 cs r₁,hr₁.2⟩=η ⟨p0 cs r₁,hr₁.2⟩*slope r₁ hr₁:=by
              dsimp only [slope];field_simp [hne1]
            have h2_ψ : ψ ⟨p0 cs r₂,hr₂.2⟩=η ⟨p0 cs r₂,hr₂.2⟩*slope r₂ hr₂:=by
              dsimp only [slope];field_simp [hne2]
            have hη_eq : η ⟨w,hw⟩=x*η ⟨p0 cs r₁,hr₁.2⟩+y*η ⟨p0 cs r₂,hr₂.2⟩:=by
              dsimp only [x,y];field_simp;ring
            have hψ_eq : ψ ⟨w,hw⟩=x*ψ ⟨p0 cs r₁,hr₁.2⟩+y*ψ ⟨p0 cs r₂,hr₂.2⟩:=by
              rw [h1_ψ,h2_ψ];dsimp only [x,y];field_simp;ring
            have hV_eq : (⟨w,hw⟩ : V)=x • ⟨p0 cs r₁,hr₁.2⟩+y • ⟨p0 cs r₂,hr₂.2⟩:=by
              rw [hdecomp ⟨w,hw⟩,hdecomp (x • ⟨p0 cs r₁,hr₁.2⟩+y • ⟨p0 cs r₂,hr₂.2⟩)];rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← hη_eq];rw [hψ_add,hψ_smul,hψ_smul,← hψ_eq]
            exact congrArg Subtype.val hV_eq
          obtain ⟨x,y,hxy_eq⟩:=hspan12 _ (hdiff_V k);have hB_zero1 : p4 M (p1 cs ((r₁*r₂) ^ k) v - v) (p0 cs r₁)=0:=by
            rw [sub_eq_add_neg,pt,← neg_one_smul ℝ v,ph];have:=pn cs ((r₁*r₂) ^ k) v (p0 cs r₁);rw [hfix1] at this;linarith
          have hB_zero2 : p4 M (p1 cs ((r₁*r₂) ^ k) v - v) (p0 cs r₂)=0:=by
            rw [sub_eq_add_neg,pt,← neg_one_smul ℝ v,ph];have:=pn cs ((r₁*r₂) ^ k) v (p0 cs r₂);rw [hfix2] at this;linarith
          rw [hxy_eq,pt,ph,ph,
              (p6 cs hr₁.1).2.1,qd M (p0 cs r₂) (p0 cs r₁)] at hB_zero1
          rw [hxy_eq,pt,ph,ph,
              (p6 cs hr₂.1).2.1] at hB_zero2
          change x*1+y*c=0 at hB_zero1;change x*c+y*1=0 at hB_zero2;have hc2 : c ^ 2 < 1:=by nlinarith
          have hx0 : x=0:=by nlinarith [sq_nonneg x]
          have hy0 : y=0:=by nlinarith
          rw [hx0,hy0,zero_smul,zero_smul,add_zero] at hxy_eq;exact sub_eq_zero.mp hxy_eq
    ·
      exfalso;have hrefl_g : (r₁*r₂) ^ k*r₁ ∈ T_V:=by
        have hstep : ∀ {q : W},q ∈ T_V → (r₁*r₂)*q*(r₁*r₂)⁻¹ ∈ T_V:=by
          intro q hq;have : (r₁*r₂)*q*(r₁*r₂)⁻¹=r₁*(r₂*q*r₂)*r₁:=by
            rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv];simp [mul_assoc]
          rw [this];exact hconj_TV hr₁ (hconj_TV hr₂ hq)
        have hstep_inv : ∀ {q : W},q ∈ T_V → (r₁*r₂)⁻¹*q*(r₁*r₂) ∈ T_V:=by
          intro q hq;have : (r₁*r₂)⁻¹*q*(r₁*r₂)=r₂*(r₁*q*r₁)*r₂:=by
            rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv];simp [mul_assoc]
          rw [this];exact hconj_TV hr₂ (hconj_TV hr₁ hq)
        have hconj_pow : ∀ (m : ℤ),(r₁*r₂) ^ m*r₁ =
            (r₁*r₂) ^ (m / 2)*(if m % 2=0 then r₁ else r₁*r₂*r₁)*((r₁*r₂) ^ (m / 2))⁻¹:=by
          intro m;have hinv_r1 : r₁*((r₁*r₂) ^ (m / 2))⁻¹=(r₁*r₂) ^ (m / 2)*r₁:=by
            have h1 : r₁*(r₁*r₂)*r₁=(r₁*r₂)⁻¹:=by
              rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv,← mul_assoc,hr₁.1.mul_self,one_mul]
            have h2 : r₁*(r₁*r₂) ^ (-(m / 2))*r₁=(r₁*r₂) ^ (m / 2):=by
              rw [hconj_r1_zpow,neg_neg]
            rw [← zpow_neg]
            calc r₁*(r₁*r₂) ^ (-(m / 2))=(r₁*(r₁*r₂) ^ (-(m / 2))*r₁)*r₁:=by
                  rw [mul_assoc,hr₁.1.mul_self,mul_one]
              _=(r₁*r₂) ^ (m / 2)*r₁:=by rw [h2]
          split_ifs with hmod
          · have hm : m=m / 2+m / 2:=by omega
            calc (r₁*r₂) ^ m*r₁=(r₁*r₂) ^ (m / 2)*((r₁*r₂) ^ (m / 2)*r₁):=by
                  conv_lhs=>arg 1;arg 2;rw [hm]
                  rw [zpow_add,mul_assoc]
              _=(r₁*r₂) ^ (m / 2)*(r₁*((r₁*r₂) ^ (m / 2))⁻¹) :=
                  congrArg ((r₁*r₂) ^ (m / 2)*·) hinv_r1.symm
              _=(r₁*r₂) ^ (m / 2)*r₁*((r₁*r₂) ^ (m / 2))⁻¹:=by simp [mul_assoc]
          · have hm : m=m / 2+1+m / 2:=by omega
            have hinv_r2 : (r₁*r₂*r₁)*((r₁*r₂) ^ (m / 2))⁻¹ =
                (r₁*r₂)*(r₁*r₂) ^ (m / 2)*r₁:=by
              calc (r₁*r₂*r₁)*((r₁*r₂) ^ (m / 2))⁻¹
                 =(r₁*r₂)*(r₁*((r₁*r₂) ^ (m / 2))⁻¹):=by simp [mul_assoc]
                _=(r₁*r₂)*((r₁*r₂) ^ (m / 2)*r₁):=by rw [hinv_r1]
                _=(r₁*r₂)*(r₁*r₂) ^ (m / 2)*r₁:=by simp [mul_assoc]
            calc (r₁*r₂) ^ m*r₁=(r₁*r₂) ^ (m / 2)*((r₁*r₂)*(r₁*r₂) ^ (m / 2)*r₁):=by
                  conv_lhs=>arg 1;arg 2;rw [hm]
                  rw [zpow_add,zpow_add,zpow_one];simp [mul_assoc]
              _=(r₁*r₂) ^ (m / 2)*((r₁*r₂*r₁)*((r₁*r₂) ^ (m / 2))⁻¹) :=
                  congrArg ((r₁*r₂) ^ (m / 2)*·) hinv_r2.symm
              _=(r₁*r₂) ^ (m / 2)*(r₁*r₂*r₁)*((r₁*r₂) ^ (m / 2))⁻¹:=by simp [mul_assoc]
        have hbase : (if k % 2=0 then r₁ else r₁*r₂*r₁) ∈ T_V:=by
          split_ifs
          · exact hr₁
          · exact hconj_TV hr₁ hr₂
        have hconj_n : ∀ (n : ℤ) {q : W},q ∈ T_V → (r₁*r₂) ^ n*q*((r₁*r₂) ^ n)⁻¹ ∈ T_V:=by
          intro n;induction n using Int.induction_on with
          | zero=>intro q hq;simpa using hq
          | succ n ih =>
            intro q hq;have : (r₁*r₂) ^ ((n : ℤ)+1)*q*((r₁*r₂) ^ ((n : ℤ)+1))⁻¹ =
                (r₁*r₂)*((r₁*r₂) ^ (n : ℤ)*q*((r₁*r₂) ^ (n : ℤ))⁻¹)*(r₁*r₂)⁻¹:=by
              rw [add_comm (n : ℤ) 1,zpow_add,zpow_one,mul_inv_rev];simp [mul_assoc]
            rw [this];exact hstep (ih hq)
          | pred n ih =>
            intro q hq;have : (r₁*r₂) ^ (-(n : ℤ) - 1)*q*((r₁*r₂) ^ (-(n : ℤ) - 1))⁻¹ =
                (r₁*r₂)⁻¹*((r₁*r₂) ^ (-(n : ℤ))*q*((r₁*r₂) ^ (-(n : ℤ)))⁻¹)*(r₁*r₂):=by
              rw [show -(n : ℤ) - 1=(-1 : ℤ)+-(n : ℤ) by omega,zpow_add,zpow_neg_one]
              simp only [mul_inv_rev,inv_inv,mul_assoc]
            rw [this];exact hstep_inv (ih hq)
        rw [hconj_pow k];exact hconj_n (k / 2) hbase
      have hpos:=hg_pos hrefl_g;have hneg : p1 cs ((r₁*r₂) ^ k*r₁) (p0 cs ((r₁*r₂) ^ k*r₁)) =
          -p0 cs ((r₁*r₂) ^ k*r₁):=by
        rw [(p6 cs hrefl_g.1).2.2,(p6 cs hrefl_g.1).2.1];module
      rw [hneg] at hpos;exact (p6 cs hrefl_g.1).1.not_neg hpos
  have hrepr : ∀ (k : ℕ) (g : W),g ∈ W_V → (invV (w₀*g)).ncard=k →
      ∃ b : Bool,w₀*g=w₀*altW b k:=by
    intro k
    induction k with
    | zero =>
      intro g hg hk;have hemp : invV (w₀*g)=∅:=(Set.ncard_eq_zero (hinvV_fin (w₀*g))).mp hk;exact ⟨true,by rw [heq_one_of_invV_empty g hg hemp,haltW_zero]⟩
    | succ k ih =>
      intro g hg hk;have hne : (invV (w₀*g)).Nonempty:=(Set.ncard_pos (hinvV_fin (w₀*g))).mp (by omega)
      have hgen : ∃ b : Bool,gen b ∈ invV (w₀*g):=by
        rcases hinvV_contains_gen (w₀*g) hne with h1 | h2
        · exact ⟨true,h1⟩
        · exact ⟨false,h2⟩
      obtain ⟨b,hb_in⟩:=hgen;have hgr_WV : g*gen b ∈ W_V:=W_V.mul_mem hg (Subgroup.subset_closure (hgen_TV' b));have hnc : (invV (w₀*(g*gen b))).ncard=k:=by
        rw [← mul_assoc];have:=(hinvV_mul_in (w₀*g) (hgen_or b) hb_in).2;omega
      obtain ⟨b',hb'⟩:=ih (g*gen b) hgr_WV hnc;rcases k with _ | k'
      · refine ⟨b,?_⟩
        rw [haltW_succ,haltW_zero,one_mul];have h1 : w₀*g*gen b=w₀:=by
          rw [mul_assoc,hb',haltW_zero,mul_one]
        calc w₀*g=(w₀*g*gen b)*gen b:=by
              rw [mul_assoc,(hgen_TV' b).1.mul_self,mul_one]
          _=w₀*gen b:=by rw [h1]
      · by_cases hbb' : b'=!b
        · refine ⟨b,?_⟩
          rw [haltW_succ b (k'+1),← mul_assoc,← hbb',← hb',← mul_assoc,mul_assoc (w₀*g),
              (hgen_TV' b).1.mul_self,mul_one]
        · exfalso
          have hbeq : b'=b:=by cases b <;> cases b' <;> tauto
          rw [hbeq,haltW_succ,← mul_assoc] at hb';have hcancel : w₀*g=w₀*altW (!b) k':=by
            have hmul:=congrArg (·*gen b) hb'
            rw [mul_assoc (w₀*g),(hgen_TV' b).1.mul_self,mul_one,
                mul_assoc w₀,mul_assoc (altW (!b) k'),(hgen_TV' b).1.mul_self,mul_one] at hmul
            exact hmul
          have hnc_le : ∀ (m : ℕ) (c : Bool),(invV (w₀*altW c m)).ncard ≤ m:=by
            intro m;induction m with
            | zero=>intro c;rw [haltW_zero,mul_one,hinvV_w0];simp
            | succ m ihm =>
              intro c;rw [haltW_succ,← mul_assoc];by_cases hin : gen c ∈ invV (w₀*altW (!c) m)
              · have:=(hinvV_mul_in _ (hgen_or c) hin).2;have:=ihm (!c);omega
              · have:=(hinvV_mul_out _ (hgen_or c) hin).2;have:=ihm (!c);omega
          have:=hnc_le k' (!b);rw [← hcancel] at this;omega
  have hparity_alt : ∀ (m : ℕ) (b : Bool),
      cs.length (w₀*altW b m) % 2=(cs.length w₀+m) % 2:=by
    intro m;induction m with
    | zero=>intro b;rw [haltW_zero,mul_one];simp
    | succ m ihm =>
      intro b;rw [haltW_succ,← mul_assoc,qg cs _ (hgen_TV' b).1];have:=ihm (!b);omega
  have hparity_WV : ∀ g ∈ W_V,cs.length (w₀*g) % 2=(cs.length w₀+(invV (w₀*g)).ncard) % 2:=by
    intro g hg;obtain ⟨b,hb⟩:=hrepr (invV (w₀*g)).ncard g hg rfl
    conv_lhs=>rw [hb]
    exact hparity_alt _ b
  have hncard_lt : ∀ {g t : W},g ∈ W_V → t ∈ T_V →
      cs.length (w₀*g) < cs.length (w₀*g*t) →
      (invV (w₀*g)).ncard < (invV (w₀*g*t)).ncard:=by
    intro g t hg ht hlt;by_contra hge;push Not at hge;rcases lt_or_eq_of_le hge with hlt' | heq
    · have hback:=hlen_of_ncard_lt (invV (w₀*g*t)).ncard (w₀*g*t) t rfl ht
        (by rw [mul_assoc (w₀*g),ht.1.mul_self,mul_one];exact hlt')
      rw [mul_assoc (w₀*g),ht.1.mul_self,mul_one] at hback;omega
    · have h1:=hparity_WV g hg
      have h2:=hparity_WV (g*t) (W_V.mul_mem hg (Subgroup.subset_closure ht));rw [← mul_assoc] at h2;have h3:=qg cs (w₀*g) ht.1;omega
  have hu_WV : ∃ gu ∈ W_V,u=w₀*gu :=
    ⟨g₀⁻¹,W_V.inv_mem hg₀_WV,by rw [hw₀_eq,mul_assoc,mul_inv_cancel,mul_one]⟩
  have halt_step_TV : ∀ (j : ℕ) (b b' : Bool),(altW b j)⁻¹*altW b' (j+1) ∈ T_V:=by
    intro j b b';have hpar_alt : ∀ (m : ℕ) (c : Bool),
        ∃ n : ℤ,(m % 2=0∧altW c m=(r₁*r₂) ^ n) ∨
                 (m % 2=1∧altW c m=(r₁*r₂) ^ n*r₁):=by
      intro m;induction m with
      | zero=>intro c;exact ⟨0,Or.inl ⟨rfl,by simp [haltW_zero]⟩⟩
      | succ m ihm =>
        intro c;obtain ⟨n,⟨he,h1⟩ | ⟨ho,h1⟩⟩:=ihm (!c)
        · rw [haltW_succ,h1]
          cases c
          · refine ⟨n - 1,Or.inr ⟨by omega,?_⟩⟩
            have hr2_eq : r₂=(r₁*r₂)⁻¹*r₁:=by
              rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv,mul_assoc,hr₁.1.mul_self,mul_one]
            calc (r₁*r₂) ^ n*gen false=(r₁*r₂) ^ n*((r₁*r₂)⁻¹*r₁) :=
                  congrArg ((r₁*r₂) ^ n*·) hr2_eq
              _=(r₁*r₂) ^ (n - 1)*r₁:=by rw [← mul_assoc,← zpow_sub_one]
          · exact ⟨n,Or.inr ⟨by omega,rfl⟩⟩
        · rw [haltW_succ,h1]
          cases c
          · refine ⟨n+1,Or.inl ⟨by omega,?_⟩⟩
            rw [show gen false=r₂ from rfl,mul_assoc,← zpow_add_one]
          · refine ⟨n,Or.inl ⟨by omega,?_⟩⟩
            rw [show gen true=r₁ from rfl,mul_assoc,hr₁.1.mul_self,mul_one]
    have hodd_TV : ∀ n : ℤ,(r₁*r₂) ^ n*r₁ ∈ T_V:=by
      have hstep : ∀ {q : W},q ∈ T_V → (r₁*r₂)*q*(r₁*r₂)⁻¹ ∈ T_V:=by
        intro q hq;have : (r₁*r₂)*q*(r₁*r₂)⁻¹=r₁*(r₂*q*r₂)*r₁:=by
          rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv];simp [mul_assoc]
        rw [this];exact hconj_TV hr₁ (hconj_TV hr₂ hq)
      have hstep_inv : ∀ {q : W},q ∈ T_V → (r₁*r₂)⁻¹*q*(r₁*r₂) ∈ T_V:=by
        intro q hq;have : (r₁*r₂)⁻¹*q*(r₁*r₂)=r₂*(r₁*q*r₁)*r₂:=by
          rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv];simp [mul_assoc]
        rw [this];exact hconj_TV hr₂ (hconj_TV hr₁ hq)
      have hconj_n : ∀ (m : ℤ) {q : W},q ∈ T_V → (r₁*r₂) ^ m*q*((r₁*r₂) ^ m)⁻¹ ∈ T_V:=by
        intro m;induction m using Int.induction_on with
        | zero=>intro q hq;simpa using hq
        | succ m ih =>
          intro q hq;have : (r₁*r₂) ^ ((m : ℤ)+1)*q*((r₁*r₂) ^ ((m : ℤ)+1))⁻¹ =
              (r₁*r₂)*((r₁*r₂) ^ (m : ℤ)*q*((r₁*r₂) ^ (m : ℤ))⁻¹)*(r₁*r₂)⁻¹:=by
            rw [add_comm (m : ℤ) 1,zpow_add,zpow_one,mul_inv_rev];simp [mul_assoc]
          rw [this];exact hstep (ih hq)
        | pred m ih =>
          intro q hq;have : (r₁*r₂) ^ (-(m : ℤ) - 1)*q*((r₁*r₂) ^ (-(m : ℤ) - 1))⁻¹ =
              (r₁*r₂)⁻¹*((r₁*r₂) ^ (-(m : ℤ))*q*((r₁*r₂) ^ (-(m : ℤ)))⁻¹)*(r₁*r₂):=by
            rw [show -(m : ℤ) - 1=(-1 : ℤ)+-(m : ℤ) by omega,zpow_add,zpow_neg_one]
            simp only [mul_inv_rev,inv_inv,mul_assoc]
          rw [this];exact hstep_inv (ih hq)
      intro n;have hinv_r1 : r₁*((r₁*r₂) ^ (n / 2))⁻¹=(r₁*r₂) ^ (n / 2)*r₁:=by
        have h2 : r₁*(r₁*r₂) ^ (-(n / 2))*r₁=(r₁*r₂) ^ (n / 2):=by
          rw [hconj_r1_zpow,neg_neg]
        rw [← zpow_neg]
        calc r₁*(r₁*r₂) ^ (-(n / 2))=(r₁*(r₁*r₂) ^ (-(n / 2))*r₁)*r₁:=by
              rw [mul_assoc,hr₁.1.mul_self,mul_one]
          _=(r₁*r₂) ^ (n / 2)*r₁:=by rw [h2]
      by_cases hmod : n % 2=0
      · have hn : n=n / 2+n / 2:=by omega
        have heq : (r₁*r₂) ^ n*r₁=(r₁*r₂) ^ (n / 2)*r₁*((r₁*r₂) ^ (n / 2))⁻¹:=by
          calc (r₁*r₂) ^ n*r₁=(r₁*r₂) ^ (n / 2)*((r₁*r₂) ^ (n / 2)*r₁):=by
                conv_lhs=>arg 1;arg 2;rw [hn]
                rw [zpow_add,mul_assoc]
            _=(r₁*r₂) ^ (n / 2)*(r₁*((r₁*r₂) ^ (n / 2))⁻¹) :=
                congrArg ((r₁*r₂) ^ (n / 2)*·) hinv_r1.symm
            _=(r₁*r₂) ^ (n / 2)*r₁*((r₁*r₂) ^ (n / 2))⁻¹:=by simp [mul_assoc]
        rw [heq];exact hconj_n (n / 2) hr₁
      · have hn : n=n / 2+1+n / 2:=by omega
        have heq : (r₁*r₂) ^ n*r₁=(r₁*r₂) ^ (n / 2)*(r₁*r₂*r₁)*((r₁*r₂) ^ (n / 2))⁻¹:=by
          calc (r₁*r₂) ^ n*r₁=(r₁*r₂) ^ (n / 2)*((r₁*r₂)*((r₁*r₂) ^ (n / 2)*r₁)):=by
                conv_lhs=>arg 1;arg 2;rw [hn]
                rw [zpow_add,zpow_add,zpow_one];simp [mul_assoc]
            _=(r₁*r₂) ^ (n / 2)*((r₁*r₂)*(r₁*((r₁*r₂) ^ (n / 2))⁻¹)):=by rw [← hinv_r1]
            _=(r₁*r₂) ^ (n / 2)*(r₁*r₂*r₁)*((r₁*r₂) ^ (n / 2))⁻¹:=by simp [mul_assoc]
        rw [heq];exact hconj_n (n / 2) (hconj_TV hr₁ hr₂)
    obtain ⟨n₁,⟨he1,h1⟩ | ⟨ho1,h1⟩⟩:=hpar_alt j b
    · obtain ⟨n₂,⟨he2,_⟩ | ⟨ho2,h2⟩⟩:=hpar_alt (j+1) b'
      · omega
      · rw [h1,h2,← zpow_neg,← mul_assoc,← zpow_add];exact hodd_TV (-n₁+n₂)
    · obtain ⟨n₂,⟨he2,h2⟩ | ⟨ho2,_⟩⟩:=hpar_alt (j+1) b'
      · rw [h1,h2,mul_inv_rev,hr₁.1.inv,← zpow_neg,mul_assoc]
        have hconj_pow : ∀ m : ℤ,r₁*(r₁*r₂) ^ m=(r₁*r₂) ^ (-m)*r₁:=by
          have h1' : r₁*(r₁*r₂)*r₁=(r₁*r₂)⁻¹:=by
            rw [mul_inv_rev,hr₁.1.inv,hr₂.1.inv,← mul_assoc,hr₁.1.mul_self,one_mul]
          intro m;have h2' : r₁*(r₁*r₂) ^ m*r₁=(r₁*r₂) ^ (-m):=by
            exact hconj_r1_zpow _
          calc r₁*(r₁*r₂) ^ m=(r₁*(r₁*r₂) ^ m*r₁)*r₁:=by
                rw [mul_assoc,hr₁.1.mul_self,mul_one]
            _=(r₁*r₂) ^ (-m)*r₁:=by rw [h2']
        rw [← zpow_add,hconj_pow];exact hodd_TV (-(-n₁+n₂))
      · omega
  have hnonneg_comb : ∀ {t : W} (ht : t ∈ T_V),
      ∃ a b : ℝ,0 ≤ a∧0 ≤ b∧p0 cs t=a • p0 cs r₁+b • p0 cs r₂:=by
    intro t ht;have hη1 : 0 < η ⟨p0 cs r₁,hr₁.2⟩:=hη_pos hr₁;have hη2 : 0 < η ⟨p0 cs r₂,hr₂.2⟩:=hη_pos hr₂;have hηt : 0 < η ⟨p0 cs t,ht.2⟩:=hη_pos ht;have hs1 : slope r₁ hr₁ ≤ slope t ht:=hmin_r1 t ht;have hs2 : slope t ht ≤ slope r₂ hr₂:=hmax_r2 t ht;have hs12 : slope r₁ hr₁ < slope r₂ hr₂:=lt_of_le_of_ne (hmin_r1 r₂ hr₂)
      (fun h=>hr₁_ne_r₂ (hslope_inj hr₁ hr₂ h))
    let a : ℝ:=(η ⟨p0 cs t,ht.2⟩*(slope r₂ hr₂ - slope t ht)) /
      (η ⟨p0 cs r₁,hr₁.2⟩*(slope r₂ hr₂ - slope r₁ hr₁))
    let b : ℝ:=(η ⟨p0 cs t,ht.2⟩*(slope t ht - slope r₁ hr₁)) /
      (η ⟨p0 cs r₂,hr₂.2⟩*(slope r₂ hr₂ - slope r₁ hr₁))
    have ha0 : 0 ≤ a:=div_nonneg (mul_nonneg (le_of_lt hηt) (by linarith))
      (mul_nonneg (le_of_lt hη1) (by linarith))
    have hb0 : 0 ≤ b:=div_nonneg (mul_nonneg (le_of_lt hηt) (by linarith))
      (mul_nonneg (le_of_lt hη2) (by linarith))
    refine ⟨a,b,ha0,hb0,?_⟩;have hVeq : (⟨p0 cs t,ht.2⟩ : V) =
        a • (⟨p0 cs r₁,hr₁.2⟩ : V)+b • (⟨p0 cs r₂,hr₂.2⟩ : V):=by
      have hd1:=hdecomp ⟨p0 cs r₁,hr₁.2⟩;have hd2:=hdecomp ⟨p0 cs r₂,hr₂.2⟩;have hdt:=hdecomp ⟨p0 cs t,ht.2⟩;rw [hdt,hd1,hd2,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul];have hη_sum : a*(η ⟨p0 cs r₁,hr₁.2⟩ / η e₁)+b*(η ⟨p0 cs r₂,hr₂.2⟩ / η e₁) =
          η ⟨p0 cs t,ht.2⟩ / η e₁:=by
        dsimp only [a,b];have hden : slope r₂ hr₂ - slope r₁ hr₁≠0:=by linarith
        field_simp [ne_of_gt hη1,ne_of_gt hη2,ne_of_gt hη_e₁,hden];ring
      have hψ_sum : a*ψ ⟨p0 cs r₁,hr₁.2⟩+b*ψ ⟨p0 cs r₂,hr₂.2⟩ =
          ψ ⟨p0 cs t,ht.2⟩:=by
        dsimp only [a,b];have h1 : ψ ⟨p0 cs r₁,hr₁.2⟩=η ⟨p0 cs r₁,hr₁.2⟩*slope r₁ hr₁:=by
          dsimp only [slope];field_simp [ne_of_gt hη1]
        have h2 : ψ ⟨p0 cs r₂,hr₂.2⟩=η ⟨p0 cs r₂,hr₂.2⟩*slope r₂ hr₂:=by
          dsimp only [slope];field_simp [ne_of_gt hη2]
        have h3 : ψ ⟨p0 cs t,ht.2⟩=η ⟨p0 cs t,ht.2⟩*slope t ht:=by
          dsimp only [slope];field_simp [ne_of_gt hηt]
        rw [h1,h2,h3];have hden : slope r₂ hr₂ - slope r₁ hr₁≠0:=by linarith
        field_simp [ne_of_gt hη1,ne_of_gt hη2,hden];ring
      calc (η ⟨p0 cs t,ht.2⟩ / η e₁) • e₁+ψ ⟨p0 cs t,ht.2⟩ • e₀
         =(a*(η ⟨p0 cs r₁,hr₁.2⟩ / η e₁)+b*(η ⟨p0 cs r₂,hr₂.2⟩ / η e₁)) • e₁ +
            (a*ψ ⟨p0 cs r₁,hr₁.2⟩+b*ψ ⟨p0 cs r₂,hr₂.2⟩) • e₀:=by
              rw [hη_sum,hψ_sum]
        _=(a*(η ⟨p0 cs r₁,hr₁.2⟩ / η e₁)) • e₁+(a*ψ ⟨p0 cs r₁,hr₁.2⟩) • e₀ +
            ((b*(η ⟨p0 cs r₂,hr₂.2⟩ / η e₁)) • e₁+(b*ψ ⟨p0 cs r₂,hr₂.2⟩) • e₀):=by
              module
    exact congrArg Subtype.val hVeq
  exact ⟨⟨w₀,r₁,r₂,ψ,hψ_add,hψ_smul,hr₁,hr₂,hr₁_ne_r₂,
    fun ht=>hmin_r1 _ ht,fun ht=>hmax_r2 _ ht,fun hr hq=>hslope_inj hr hq,
    hnonneg_comb,htits_V,hconj_TV,hinvV_fin,hinvV_w0,hpos_w0,hu_WV,
    hinvV_mul_out,hinvV_all_of_both,hlen_of_ncard_lt,hncard_lt,hrepr,halt_step_TV⟩⟩
theorem rg {u w₁ w₂ v : W} {V : Submodule ℝ (I →₀ ℝ)}
    (hfiniteV : Module.Finite ℝ V) (hfinV : Module.finrank ℝ V ≤ 2)
    (hc1 : p3 cs u w₁) (hc2 : p3 cs w₁ w₂) (hc3 : p3 cs w₂ v)
    (hr1 : p0 cs (u⁻¹*w₁) ∈ V) (hr2 : p0 cs (w₁⁻¹*w₂) ∈ V)
    (hr3 : p0 cs (w₂⁻¹*v) ∈ V) :
    ¬ HasMeetsAndJoins cs u v:=by
  classical
  intro hlat;obtain ⟨t₁,ht₁,hw₁_eq,_⟩:=(pl cs u w₁).mp hc1;obtain ⟨t₂,ht₂,hw₂_eq,_⟩:=(pl cs w₁ w₂).mp hc2;obtain ⟨t₃,ht₃,hv_eq,_⟩:=(pl cs w₂ v).mp hc3;have ht₁_mem : p0 cs t₁ ∈ V:=by
    have : u⁻¹*w₁=t₁:=by rw [hw₁_eq,inv_mul_cancel_left]
    rwa [← this]
  have ht₂_mem : p0 cs t₂ ∈ V:=by
    have : w₁⁻¹*w₂=t₂:=by rw [hw₂_eq,inv_mul_cancel_left]
    rwa [← this]
  have ht₃_mem : p0 cs t₃ ∈ V:=by
    have : w₂⁻¹*v=t₃:=by rw [hv_eq,inv_mul_cancel_left]
    rwa [← this]
  have ht₁_ne_t₂ : t₁≠t₂:=by
    intro heq;have hlen1 : cs.length (w₁*t₁)=cs.length u:=by
      rw [hw₁_eq,mul_assoc,ht₁.mul_self,mul_one]
    have hlen2 : cs.length (w₁*t₂)=cs.length w₂:=by rw [← hw₂_eq]
    rw [heq] at hlen1;have:=hc1.2;have:=hc2.2;omega
  obtain ⟨D⟩:=zg cs (u:=u) hfiniteV hfinV ht₁ ht₂ ht₁_mem ht₂_mem ht₁_ne_t₂
  let T_V : Set W:={ t : W | cs.IsReflection t∧p0 cs t ∈ V }
  let W_V : Subgroup W:=Subgroup.closure T_V
  let invV : W → Set W:=fun z =>
    { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length (z*t) < cs.length z }
  let w₀:=D.w₀;let r₁:=D.r₁;let r₂:=D.r₂
  let gen:=z1 r₁ r₂;let altW:=qp r₁ r₂
  have hgen_or : ∀ b,gen b=r₁∨gen b=r₂:=by intro b;cases b <;> simp [gen,z1]
  have haltW_zero : ∀ b,altW b 0=1:=fun _=>rfl;have haltW_succ : ∀ b n,altW b (n+1)=altW (!b) n*gen b:=fun _ _=>rfl;have ht₁_TV : t₁ ∈ T_V:=⟨ht₁,ht₁_mem⟩;have ht₂_TV : t₂ ∈ T_V:=⟨ht₂,ht₂_mem⟩;have ht₃_TV : t₃ ∈ T_V:=⟨ht₃,ht₃_mem⟩;have hinvV_fin : ∀ z : W,(invV z).Finite:=D.hinvV_fin;have hinvV_w0 : invV w₀=∅:=D.hinvV_w0;have hinvV_mul_out : ∀ z : W,∀ {r : W},(r=r₁∨r=r₂) → r ∉ invV z →
      r ∈ invV (z*r)∧(invV (z*r)).ncard=(invV z).ncard+1:=D.hinvV_mul_out
  have hinvV_all_of_both : ∀ z : W,r₁ ∈ invV z → r₂ ∈ invV z → invV z=T_V:=D.hinvV_all_of_both;have hlen_of_ncard_lt : ∀ (n : ℕ) (z t : W),(invV z).ncard=n → t ∈ T_V →
      (invV z).ncard < (invV (z*t)).ncard → cs.length z < cs.length (z*t):=D.hlen_of_ncard_lt
  have hncard_lt : ∀ {g t : W},g ∈ W_V → t ∈ T_V →
      cs.length (w₀*g) < cs.length (w₀*g*t) →
      (invV (w₀*g)).ncard < (invV (w₀*g*t)).ncard:=D.hncard_lt
  have hrepr : ∀ (k : ℕ) (g : W),g ∈ W_V → (invV (w₀*g)).ncard=k →
      ∃ b : Bool,w₀*g=w₀*altW b k:=D.hrepr
  have halt_step_TV : ∀ (j : ℕ) (b b' : Bool),(altW b j)⁻¹*altW b' (j+1) ∈ T_V:=D.halt_step_TV;obtain ⟨gu,hgu,hu_eq⟩:=D.hu_WV;have hgw1 : gu*t₁ ∈ W_V:=W_V.mul_mem hgu (Subgroup.subset_closure ht₁_TV);have hgw2 : gu*t₁*t₂ ∈ W_V:=W_V.mul_mem hgw1 (Subgroup.subset_closure ht₂_TV);have hgv : gu*t₁*t₂*t₃ ∈ W_V:=W_V.mul_mem hgw2 (Subgroup.subset_closure ht₃_TV);have hw1_w0 : w₁=w₀*(gu*t₁):=by rw [hw₁_eq,hu_eq,mul_assoc]
  have hw2_w0 : w₂=w₀*(gu*t₁*t₂):=by rw [hw₂_eq,hw1_w0,mul_assoc]
  have hv_w0 : v=w₀*(gu*t₁*t₂*t₃):=by rw [hv_eq,hw2_w0,mul_assoc]
  let k:=(invV u).ncard
  have hk1 : k < (invV w₁).ncard:=by
    have hlt:=hncard_lt hgu ht₁_TV (by rw [← hu_eq,← hw₁_eq];have:=hc1.2;omega)
    rwa [← hu_eq,← hw₁_eq] at hlt
  have hk2 : (invV w₁).ncard < (invV w₂).ncard:=by
    have hlt:=hncard_lt hgw1 ht₂_TV (by rw [← hw1_w0,← hw₂_eq];have:=hc2.2;omega)
    rwa [← hw1_w0,← hw₂_eq] at hlt
  have hk3 : (invV w₂).ncard < (invV v).ncard:=by
    have hlt:=hncard_lt hgw2 ht₃_TV (by rw [← hw2_w0,← hv_eq];have:=hc3.2;omega)
    rwa [← hw2_w0,← hv_eq] at hlt
  have hkv : k+3 ≤ (invV v).ncard:=by omega
  have halt_ncard : ∀ (j : ℕ),j ≤ k+2 → ∀ b : Bool,
      (invV (w₀*altW b j)).ncard=j∧(1 ≤ j → gen b ∈ invV (w₀*altW b j)∧gen (!b) ∉ invV (w₀*altW b j)):=by
    intro j
    induction j with
    | zero =>
      intro _ b;refine ⟨by rw [haltW_zero,mul_one,hinvV_w0];simp,fun h=>by omega⟩
    | succ j ih =>
      intro hj b;obtain ⟨hprev_nc,hprev_mem⟩:=ih (by omega) (!b)
      have hnot_in : gen b ∉ invV (w₀*altW (!b) j):=by
        rcases j with _ | j'
        · rw [haltW_zero,mul_one,hinvV_w0];simp
        · have:=(hprev_mem (by omega)).2
          simpa using this
      rw [haltW_succ,← mul_assoc];obtain ⟨hin,hnc⟩:=hinvV_mul_out (w₀*altW (!b) j) (hgen_or b) hnot_in;refine ⟨by omega,fun _=>⟨hin,?_⟩⟩
      intro hboth;have hall : invV (w₀*altW (!b) j*gen b)=T_V:=by
        cases b
        · exact hinvV_all_of_both _ hboth hin
        · exact hinvV_all_of_both _ hin hboth
      have hTV_fin : T_V.Finite:=by rw [← hall];exact hinvV_fin _
      have hv_le : (invV v).ncard ≤ T_V.ncard:=Set.ncard_le_ncard (fun _ h=>h.1) hTV_fin;rw [← hall] at hv_le;omega
  let a₁:=w₀*altW true (k+1)
  let a₂:=w₀*altW false (k+1)
  let c₁:=w₀*altW true (k+2)
  let c₂:=w₀*altW false (k+2)
  have ha_ne : a₁≠a₂:=by
    intro heq;have h1:=(halt_ncard (k+1) (by omega) true).2 (by omega)
    have h2:=(halt_ncard (k+1) (by omega) false).2 (by omega)
    change w₀*altW true (k+1)=w₀*altW false (k+1) at heq;rw [heq] at h1;exact h2.2 h1.1
  have hc_ne : c₁≠c₂:=by
    intro heq;have h1:=(halt_ncard (k+2) (by omega) true).2 (by omega)
    have h2:=(halt_ncard (k+2) (by omega) false).2 (by omega)
    change w₀*altW true (k+2)=w₀*altW false (k+2) at heq;rw [heq] at h1;exact h2.2 h1.1
  have halt_bruhat : ∀ {j : ℕ} (hj : j+1 ≤ k+2) (b b' : Bool),
      BruhatLE cs (w₀*altW b j) (w₀*altW b' (j+1)) ∧
      cs.length (w₀*altW b j) < cs.length (w₀*altW b' (j+1)):=by
    intro j hj b b'
    let t:=(altW b j)⁻¹*altW b' (j+1)
    have ht : t ∈ T_V:=halt_step_TV j b b';have hmul_eq : (w₀*altW b j)*t=w₀*altW b' (j+1):=by
      simp only [t,mul_assoc,mul_inv_cancel_left]
    have hlt_nc : (invV (w₀*altW b j)).ncard < (invV ((w₀*altW b j)*t)).ncard:=by
      rw [hmul_eq,(halt_ncard j (by omega) b).1,(halt_ncard (j+1) hj b').1];omega
    have hlt_len : cs.length (w₀*altW b j) < cs.length (w₀*altW b' (j+1)):=by
      rw [← hmul_eq];exact hlen_of_ncard_lt _ _ t rfl ht hlt_nc
    refine ⟨(pr cs _ _).mpr
      (Relation.ReflTransGen.single ⟨t,ht.1,hmul_eq.symm,hlt_len⟩),hlt_len⟩
  obtain ⟨bu,hbu⟩:=hrepr k gu hgu (by rw [← hu_eq])
  rw [← hu_eq] at hbu;have hu_a1:=halt_bruhat (j:=k) (by omega) bu true
  have hu_a2:=halt_bruhat (j:=k) (by omega) bu false
  rw [← hbu] at hu_a1 hu_a2;have ha1_c1:=halt_bruhat (j:=k+1) (by omega) true true |> fun h=>by simpa only [show k+1+1=k+2 from rfl] using h
  have ha1_c2:=halt_bruhat (j:=k+1) (by omega) true false |> fun h=>by simpa only [show k+1+1=k+2 from rfl] using h
  have ha2_c1:=halt_bruhat (j:=k+1) (by omega) false true |> fun h=>by simpa only [show k+1+1=k+2 from rfl] using h
  have ha2_c2:=halt_bruhat (j:=k+1) (by omega) false false |> fun h=>by simpa only [show k+1+1=k+2 from rfl] using h
  obtain ⟨bv,hbv⟩:=hrepr (invV v).ncard (gu*t₁*t₂*t₃) hgv (by rw [← hv_w0])
  rw [← hv_w0] at hbv;have hc_lt_v : ∀ b : Bool,BruhatLE cs (w₀*altW b (k+2)) v ∧
      cs.length (w₀*altW b (k+2)) < cs.length v:=by
    intro b;have halt_ncard_v : ∀ (j : ℕ),j ≤ (invV v).ncard → ∀ c : Bool,
        (invV (w₀*altW c j)).ncard=j ∧
        (1 ≤ j → j < (invV v).ncard → gen c ∈ invV (w₀*altW c j)∧gen (!c) ∉ invV (w₀*altW c j)):=by
      intro j;induction j with
      | zero=>intro _ c;exact ⟨by rw [haltW_zero,mul_one,hinvV_w0];simp,fun h _=>by omega⟩
      | succ j ih =>
        intro hj c;obtain ⟨hprev_nc,hprev_mem⟩:=ih (by omega) (!c)
        have hnot_in : gen c ∉ invV (w₀*altW (!c) j):=by
          rcases j with _ | j'
          · rw [haltW_zero,mul_one,hinvV_w0];simp
          · have:=(hprev_mem (by omega) (by omega)).2;simpa using this
        rw [haltW_succ,← mul_assoc];obtain ⟨hin,hnc⟩:=hinvV_mul_out (w₀*altW (!c) j) (hgen_or c) hnot_in;refine ⟨by omega,fun _ hlt=>⟨hin,?_⟩⟩
        intro hboth;have hall : invV (w₀*altW (!c) j*gen c)=T_V:=by
          cases c
          · exact hinvV_all_of_both _ hboth hin
          · exact hinvV_all_of_both _ hin hboth
        have hTV_fin : T_V.Finite:=by rw [← hall];exact hinvV_fin _
        have hv_le : (invV v).ncard ≤ T_V.ncard:=Set.ncard_le_ncard (fun _ h=>h.1) hTV_fin;rw [← hall] at hv_le;omega
    have hstep_up : ∀ (j : ℕ) (hj : j+1 ≤ (invV v).ncard) (c c' : Bool),
        BruhatLE cs (w₀*altW c j) (w₀*altW c' (j+1)) ∧
        cs.length (w₀*altW c j) < cs.length (w₀*altW c' (j+1)):=by
      intro j hj c c'
      let t:=(altW c j)⁻¹*altW c' (j+1)
      have ht : t ∈ T_V:=halt_step_TV j c c';have hmul_eq : (w₀*altW c j)*t=w₀*altW c' (j+1):=by
        simp only [t,mul_assoc,mul_inv_cancel_left]
      have hlt_nc : (invV (w₀*altW c j)).ncard < (invV ((w₀*altW c j)*t)).ncard:=by
        rw [hmul_eq,(halt_ncard_v j (by omega) c).1,(halt_ncard_v (j+1) hj c').1];omega
      have hlt_len : cs.length (w₀*altW c j) < cs.length (w₀*altW c' (j+1)):=by
        rw [← hmul_eq];exact hlen_of_ncard_lt _ _ t rfl ht hlt_nc
      refine ⟨(pr cs _ _).mpr
        (Relation.ReflTransGen.single ⟨t,ht.1,hmul_eq.symm,hlt_len⟩),hlt_len⟩
    have hchain_up : ∀ (d : ℕ) (hd : k+2+d+1 ≤ (invV v).ncard) (c' : Bool),
        BruhatLE cs (w₀*altW b (k+2)) (w₀*altW c' (k+2+d+1)) ∧
        cs.length (w₀*altW b (k+2)) < cs.length (w₀*altW c' (k+2+d+1)):=by
      intro d;induction d with
      | zero=>intro hd c';exact hstep_up (k+2) hd b c'
      | succ d ihd =>
        intro hd c';obtain ⟨hle1,hlt1⟩:=ihd (by omega) true
        obtain ⟨hle2,hlt2⟩:=hstep_up (k+2+d+1) (by omega) true c'
        exact ⟨p2 cs hle1 hle2,lt_trans hlt1 hlt2⟩
    have hres:=hchain_up ((invV v).ncard - (k+3)) (by omega) bv
    have heq_idx : k+2+((invV v).ncard - (k+3))+1=(invV v).ncard:=by omega
    rw [heq_idx,← hbv] at hres;exact hres
  have hc1_v:=hc_lt_v true;have hc2_v:=hc_lt_v false;have hlen_v : cs.length v=cs.length u+3:=by
    have:=hc1.2;have:=hc2.2;have:=hc3.2;omega
  have hlen_a1 : cs.length a₁=cs.length u+1:=by
    have:=hu_a1.2;have:=ha1_c1.2;have:=hc1_v.2;dsimp only [a₁,c₁] at *;omega
  have hlen_a2 : cs.length a₂=cs.length u+1:=by
    have:=hu_a2.2;have:=ha2_c1.2;have:=hc1_v.2;dsimp only [a₂,c₁] at *;omega
  have hlen_c1 : cs.length c₁=cs.length u+2:=by
    have:=hu_a1.2;have:=ha1_c1.2;have:=hc1_v.2;dsimp only [a₁,c₁] at *;omega
  have hlen_c2 : cs.length c₂=cs.length u+2:=by
    have:=hu_a1.2;have:=ha1_c2.2;have:=hc2_v.2;dsimp only [a₁,c₂] at *;omega
  let a1_int : Interval cs u v:=⟨a₁,hu_a1.1,p2 cs ha1_c1.1 hc1_v.1⟩
  let a2_int : Interval cs u v:=⟨a₂,hu_a2.1,p2 cs ha2_c1.1 hc1_v.1⟩
  let c1_int : Interval cs u v:=⟨c₁,p2 cs hu_a1.1 ha1_c1.1,hc1_v.1⟩
  let c2_int : Interval cs u v:=⟨c₂,p2 cs hu_a1.1 ha1_c2.1,hc2_v.1⟩
  obtain ⟨_,⟨m,ha1_m,ha2_m,hm_min⟩⟩:=hlat a1_int a2_int;have hm_c1 : BruhatLE cs m.val c₁:=hm_min c1_int ha1_c1.1 ha2_c1.1;have hm_c2 : BruhatLE cs m.val c₂:=hm_min c2_int ha1_c2.1 ha2_c2.1;have hm_le_c1 : cs.length m.val ≤ cs.length c₁:=pa cs hm_c1;have ha1_le_m : cs.length a₁ ≤ cs.length m.val:=pa cs ha1_m;have hm_ne_a1 : m.val≠a₁:=by
    intro heq;change BruhatLE cs a₂ m.val at ha2_m;rw [heq] at ha2_m;exact ha_ne (p9 cs ha2_m (by omega)).symm
  have ha1_lt_m : cs.length a₁ < cs.length m.val:=by
    rcases lt_or_eq_of_le ha1_le_m with h | h
    · exact h
    · exfalso;exact hm_ne_a1 (p9 cs ha1_m h).symm
  have hm_eq_c1 : m.val=c₁:=p9 cs hm_c1 (by omega)
  have hm_eq_c2 : m.val=c₂:=p9 cs hm_c2 (by omega)
  exact hc_ne (hm_eq_c1.symm.trans hm_eq_c2)
theorem rd {x y : W}
    (hlat : HasMeetsAndJoins cs x y) : rb cs x y:=by
  intro u t ht hxu huty hlt;by_contra hne1;have hpar:=qg cs u ht;have hge3 : cs.length u+3 ≤ cs.length (u*t):=by omega
  obtain ⟨a,r,hr,hua,har,hlen3⟩:=zk cs ht hge3;obtain ⟨w₁,w₂,V,hfiniteV,hfinV,hc1,hc2,hc3,hr1,hr2,hr3⟩ :=
    z9 cs hr hlen3
  have hsub_lat : HasMeetsAndJoins cs a (a*r) :=
    qs cs hlat
      (p2 cs hxu hua)
      ((pr cs a (a*r)).mpr
        (Relation.ReflTransGen.single ⟨r,hr,rfl,by omega⟩))
      (p2 cs har huty)
  exact rg cs hfiniteV hfinV hc1 hc2 hc3 hr1 hr2 hr3 hsub_lat
end DihedralAndNoLongEdge
section Lemma31And36
variable {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
lemma qe {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {v : Fin k → E} (hli : LinearIndependent ℝ v) (c : Fin k → ℝ) :
    ∃ ζ : E →ₗ[ℝ] ℝ,∀ j : Fin k,ζ (v j)=c j:=by
  classical
  let U : Submodule ℝ E:=Submodule.span ℝ (Set.range v)
  let b : Module.Basis (Fin k) ℝ U:=Module.Basis.span hli
  let ζ₀ : U →ₗ[ℝ] ℝ:=b.constr ℝ c
  obtain ⟨U',hcompl⟩:=Submodule.exists_isCompl U
  let π : E →ₗ[ℝ] U:=Submodule.projectionOnto U U' hcompl
  refine ⟨ζ₀.comp π,fun j=>?_⟩;have hmem : v j ∈ U:=Submodule.subset_span ⟨j,rfl⟩;have hproj : π (v j)=⟨v j,hmem⟩:=Submodule.projectionOnto_apply_left hcompl ⟨v j,hmem⟩;have hbj : b j=⟨v j,hmem⟩:=Module.Basis.span_apply hli j;simp only [LinearMap.comp_apply,hproj,← hbj,ζ₀,Module.Basis.constr_basis]
def qn (b : Bool) (n : ℕ) : Bool:=if n % 2=1 then b else !b
lemma z2 (r₁ r₂ : W) (b : Bool) (n : ℕ) :
    qp r₁ r₂ b (n+1) =
      z1 r₁ r₂ (qn b (n+1))*qp r₁ r₂ b n:=by
  induction n generalizing b with
  | zero =>
    simp [z6,wt,qn]
  | succ n ih =>
    rw [z6,ih (!b),mul_assoc,← z6];congr 2;dsimp only [qn]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · omega
set_option maxHeartbeats 800000 in
theorem r6 {u a b v : W}
    (hua : p3 cs u a) (hav : p3 cs a v)
    (hub : p3 cs u b) (hbv : p3 cs b v) (hab : a≠b) :
    ∃ κ τ : ℝ,0 < τ ∧
      p1 cs u (p0 cs (u⁻¹*b)) =
        κ • p1 cs u (p0 cs (u⁻¹*a)) +
        τ • p1 cs a (p0 cs (a⁻¹*v)) ∧
      ∀ {x y : W} (hxy : BruhatLE cs x y) (u' a' b' v' : Interval cs x y)
        (hu' : u'.val=u) (ha' : a'.val=a) (hb' : b'.val=b) (hv' : v'.val=v)
        (φ : pm cs hxy),
        pk cs hxy u' b' (by rw [hu',hb'];exact hub) φ =
          κ*pk cs hxy u' a' (by rw [hu',ha'];exact hua) φ +
          τ*pk cs hxy a' v' (by rw [ha',hv'];exact hav) φ:=by
  classical
  obtain ⟨t₁,ht₁,ha_eq,_⟩:=(pl cs u a).mp hua;obtain ⟨t₂,ht₂,hb_eq,_⟩:=(pl cs u b).mp hub;obtain ⟨t₃,ht₃,hv_a,_⟩:=(pl cs a v).mp hav;obtain ⟨t₄,ht₄,hv_b,_⟩:=(pl cs b v).mp hbv;have ht₁_eq : u⁻¹*a=t₁:=by rw [ha_eq,inv_mul_cancel_left]
  have ht₂_eq : u⁻¹*b=t₂:=by rw [hb_eq,inv_mul_cancel_left]
  have ht₃_eq : a⁻¹*v=t₃:=by rw [hv_a,inv_mul_cancel_left]
  have ht₄_eq : b⁻¹*v=t₄:=by rw [hv_b,inv_mul_cancel_left]
  have ht₁_ne_t₂ : t₁≠t₂:=fun h=>hab (by rw [ha_eq,hb_eq,h])
  have ht₂_ne_t₄ : t₂≠t₄:=by
    intro h;have hv_eq_u : v=u:=by rw [hv_b,hb_eq,mul_assoc,h,ht₄.mul_self,mul_one]
    have:=hub.2;have:=hbv.2;rw [hv_eq_u] at this;omega
  have hli24 : LinearIndependent ℝ ![p0 cs t₂,p0 cs t₄]:=by
    rw [Fintype.linearIndependent_iff];intro g hg;have hsum : g 0 • p0 cs t₂+g 1 • p0 cs t₄=0:=by
      simpa [Fin.sum_univ_two] using hg
    have ⟨h0,h1⟩:=pq cs ht₂ ht₄ ht₂_ne_t₄ hsum;intro j;fin_cases j <;> assumption
  obtain ⟨ξ,hξ⟩:=qe hli24 ![1,0];have hξ2 : ξ (p0 cs t₂)=1:=hξ 0;have hξ4 : ξ (p0 cs t₄)=0:=hξ 1
  let κ : ℝ:=ξ (p0 cs t₁)
  let τ : ℝ:=ξ (p0 cs t₃)
  have hrel_sec : ∀ {x y : W} (hxy : BruhatLE cs x y) (u' a' b' v' : Interval cs x y)
      (hu' : u'.val=u) (ha' : a'.val=a) (hb' : b'.val=b) (hv' : v'.val=v)
      (φ : pm cs hxy),
      pk cs hxy u' b' (by rw [hu',hb'];exact hub) φ =
        κ*pk cs hxy u' a' (by rw [hu',ha'];exact hua) φ +
        τ*pk cs hxy a' v' (by rw [ha',hv'];exact hav) φ:=by
    intro x y hxy u' a' b' v' hu' ha' hb' hv' φ;have h1:=q9 cs hxy u' a' (by rw [hu',ha'];exact hua) φ
    have h2:=q9 cs hxy a' v' (by rw [ha',hv'];exact hav) φ
    have h3:=q9 cs hxy u' b' (by rw [hu',hb'];exact hub) φ
    have h4:=q9 cs hxy b' v' (by rw [hb',hv'];exact hbv) φ
    have hsum_eq :
        pk cs hxy u' a' (by rw [hu',ha'];exact hua) φ • p0 cs t₁ +
        pk cs hxy a' v' (by rw [ha',hv'];exact hav) φ • p0 cs t₃ =
        pk cs hxy u' b' (by rw [hu',hb'];exact hub) φ • p0 cs t₂ +
        pk cs hxy b' v' (by rw [hb',hv'];exact hbv) φ • p0 cs t₄:=by
      have heq1 : u'.val⁻¹*a'.val=t₁:=by rw [hu',ha',ht₁_eq]
      have heq2 : a'.val⁻¹*v'.val=t₃:=by rw [ha',hv',ht₃_eq]
      have heq3 : u'.val⁻¹*b'.val=t₂:=by rw [hu',hb',ht₂_eq]
      have heq4 : b'.val⁻¹*v'.val=t₄:=by rw [hb',hv',ht₄_eq]
      rw [← heq1,← heq2,← heq3,← heq4,← h1,← h2,← h3,← h4];abel
    have hξ_eq:=congrArg ξ hsum_eq;simp only [map_add,map_smul,smul_eq_mul,hξ2,hξ4,mul_one,mul_zero,add_zero] at hξ_eq;dsimp only [κ,τ];linarith
  have huv : BruhatLE cs u v:=p2 cs hua.1 hav.1;have hvec : p1 cs u (p0 cs t₂) =
      κ • p1 cs u (p0 cs t₁)+τ • p1 cs a (p0 cs t₃):=by
    ext i
    let u' : Interval cs u v:=⟨u,p7 cs u,huv⟩
    let a' : Interval cs u v:=⟨a,hua.1,hav.1⟩
    let b' : Interval cs u v:=⟨b,hub.1,hbv.1⟩
    let v' : Interval cs u v:=⟨v,huv,p7 cs v⟩
    have h:=hrel_sec huv u' a' b' v' rfl rfl rfl rfl (rn cs huv (Finsupp.lapply i));simp only [qk,Finsupp.lapply_apply] at h;have he1 : u'.val⁻¹*a'.val=t₁:=ht₁_eq;have he2 : a'.val⁻¹*v'.val=t₃:=ht₃_eq;have he3 : u'.val⁻¹*b'.val=t₂:=ht₂_eq;rw [he1,he2,he3] at h;simpa [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using h
  have hvec_u : p0 cs t₂=κ • p0 cs t₁+τ • p1 cs t₁ (p0 cs t₃):=by
    have h:=congrArg (p1 cs u⁻¹) hvec;have hu_inv : ∀ w : I →₀ ℝ,p1 cs u⁻¹ (p1 cs u w)=w:=by
      intro w;rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one];rfl
    have ha_inv : p1 cs u⁻¹ (p1 cs a (p0 cs t₃))=p1 cs t₁ (p0 cs t₃):=by
      rw [ha_eq,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_left]
    rw [map_add,map_smul,map_smul,hu_inv,hu_inv,ha_inv] at h;exact h
  have hτ_ne : τ≠0:=by
    intro h0;rw [h0,zero_smul,add_zero] at hvec_u;have hsum : (-κ) • p0 cs t₁+(1 : ℝ) • p0 cs t₂=0:=by
      rw [hvec_u];module
    have:=(pq cs ht₁ ht₂ ht₁_ne_t₂ hsum).2;norm_num at this
  let V : Submodule ℝ (I →₀ ℝ):=Submodule.span ℝ ({p0 cs t₁,p0 cs t₂} : Set (I →₀ ℝ))
  have hfiniteV : Module.Finite ℝ V :=
    Module.Finite.span_of_finite ℝ (Set.toFinite _)
  have hfinV : Module.finrank ℝ V ≤ 2:=by
    have hle:=@finrank_span_le_card ℝ (I →₀ ℝ) _ _ _ _ ({p0 cs t₁,p0 cs t₂} : Set (I →₀ ℝ));have hcard : ({p0 cs t₁,p0 cs t₂} : Set (I →₀ ℝ)).toFinset.card ≤ 2:=by
      simpa using Finset.card_le_two (a:=p0 cs t₁) (b:=p0 cs t₂)
    exact hle.trans hcard
  have ht₁_mem : p0 cs t₁ ∈ V:=Submodule.subset_span (by simp)
  have ht₂_mem : p0 cs t₂ ∈ V:=Submodule.subset_span (by simp)
  have ht₃_mem : p0 cs t₃ ∈ V:=by
    have h1:=congrArg (p1 cs t₁) hvec_u;have ht1_self : p1 cs t₁ (p0 cs t₁)=-p0 cs t₁:=by
      rw [(p6 cs ht₁).2.2,(p6 cs ht₁).2.1];module
    have ht1_inv : p1 cs t₁ (p1 cs t₁ (p0 cs t₃))=p0 cs t₃:=by
      rw [← LinearEquiv.mul_apply,← map_mul,ht₁.mul_self,map_one];rfl
    rw [map_add,map_smul,map_smul,ht1_self,ht1_inv] at h1;have ht1_t2 : p1 cs t₁ (p0 cs t₂) ∈ V:=by
      rw [(p6 cs ht₁).2.2];exact V.sub_mem ht₂_mem (V.smul_mem _ ht₁_mem)
    have hτ_mem : τ • p0 cs t₃ ∈ V:=by
      have : τ • p0 cs t₃=p1 cs t₁ (p0 cs t₂)+κ • p0 cs t₁:=by
        rw [h1];module
      rw [this];exact V.add_mem ht1_t2 (V.smul_mem _ ht₁_mem)
    have : p0 cs t₃=τ⁻¹ • (τ • p0 cs t₃):=by rw [inv_smul_smul₀ hτ_ne]
    rw [this];exact V.smul_mem _ hτ_mem
  obtain ⟨D⟩:=zg cs (u:=u) hfiniteV hfinV ht₁ ht₂ ht₁_mem ht₂_mem ht₁_ne_t₂
  let T_V : Set W:={ t : W | cs.IsReflection t∧p0 cs t ∈ V }
  let W_V : Subgroup W:=Subgroup.closure T_V
  let invV : W → Set W:=fun z =>
    { t : W | (cs.IsReflection t∧p0 cs t ∈ V)∧cs.length (z*t) < cs.length z }
  let w₀:=D.w₀;let r₁:=D.r₁;let r₂:=D.r₂
  let gen:=z1 r₁ r₂;let altW:=qp r₁ r₂
  have hgen_or : ∀ c,gen c=r₁∨gen c=r₂:=by intro c;cases c <;> simp [gen,z1]
  have haltW_zero : ∀ b,altW b 0=1:=fun _=>rfl;have haltW_succ : ∀ b n,altW b (n+1)=altW (!b) n*gen b:=fun _ _=>rfl;have hinvV_w0 : invV w₀=∅:=D.hinvV_w0;have hinvV_mul_out : ∀ z : W,∀ {r : W},(r=r₁∨r=r₂) → r ∉ invV z →
      r ∈ invV (z*r)∧(invV (z*r)).ncard=(invV z).ncard+1:=D.hinvV_mul_out
  have hinvV_all_of_both : ∀ z : W,r₁ ∈ invV z → r₂ ∈ invV z → invV z=T_V:=D.hinvV_all_of_both;have hinvV_fin : ∀ z : W,(invV z).Finite:=D.hinvV_fin;have hgen_TV : ∀ c,gen c ∈ T_V:=by
    intro c;cases c
    · exact D.hr₂
    · exact D.hr₁
  have ht₁_TV : t₁ ∈ T_V:=⟨ht₁,ht₁_mem⟩;have ht₂_TV : t₂ ∈ T_V:=⟨ht₂,ht₂_mem⟩;have ht₃_TV : t₃ ∈ T_V:=⟨ht₃,ht₃_mem⟩;obtain ⟨gu,hgu,hu_eq⟩:=D.hu_WV;have hga : gu*t₁ ∈ W_V:=W_V.mul_mem hgu (Subgroup.subset_closure ht₁_TV);have hgb : gu*t₂ ∈ W_V:=W_V.mul_mem hgu (Subgroup.subset_closure ht₂_TV);have hgv : gu*t₁*t₃ ∈ W_V:=W_V.mul_mem hga (Subgroup.subset_closure ht₃_TV);have ha_w0 : a=w₀*(gu*t₁):=by rw [ha_eq,hu_eq,mul_assoc]
  have hb_w0 : b=w₀*(gu*t₂):=by rw [hb_eq,hu_eq,mul_assoc]
  have hv_w0 : v=w₀*(gu*t₁*t₃):=by rw [hv_a,ha_w0,mul_assoc]
  let k:=(invV u).ncard
  have hka : k < (invV a).ncard:=by
    have hlt:=D.hncard_lt hgu ht₁_TV (by rw [← hu_eq,← ha_eq];have:=hua.2;omega)
    rwa [← hu_eq,← ha_eq] at hlt
  have hkb : k < (invV b).ncard:=by
    have hlt:=D.hncard_lt hgu ht₂_TV (by rw [← hu_eq,← hb_eq];have:=hub.2;omega)
    rwa [← hu_eq,← hb_eq] at hlt
  have hav_nc : (invV a).ncard < (invV v).ncard:=by
    have hlt:=D.hncard_lt hga ht₃_TV (by rw [← ha_w0,← hv_a];have:=hav.2;omega)
    rwa [← ha_w0,← hv_a] at hlt
  have halt_ncard_v : ∀ (j : ℕ),j ≤ (invV v).ncard → ∀ c : Bool,
      (invV (w₀*altW c j)).ncard=j ∧
      (1 ≤ j → j < (invV v).ncard → gen c ∈ invV (w₀*altW c j)∧gen (!c) ∉ invV (w₀*altW c j)):=by
    intro j;induction j with
    | zero=>intro _ c;exact ⟨by rw [haltW_zero,mul_one,hinvV_w0];simp,fun h _=>by omega⟩
    | succ j ih =>
      intro hj c;obtain ⟨hprev_nc,hprev_mem⟩:=ih (by omega) (!c)
      have hnot_in : gen c ∉ invV (w₀*altW (!c) j):=by
        rcases j with _ | j'
        · rw [haltW_zero,mul_one,hinvV_w0];simp
        · have:=(hprev_mem (by omega) (by omega)).2;simpa using this
      rw [haltW_succ,← mul_assoc];obtain ⟨hin,hnc⟩:=hinvV_mul_out (w₀*altW (!c) j) (hgen_or c) hnot_in;refine ⟨by omega,fun _ hlt=>⟨hin,?_⟩⟩
      intro hboth;have hall : invV (w₀*altW (!c) j*gen c)=T_V:=by
        cases c
        · exact hinvV_all_of_both _ hboth hin
        · exact hinvV_all_of_both _ hin hboth
      have hTV_fin : T_V.Finite:=by rw [← hall];exact hinvV_fin _
      have hv_le : (invV v).ncard ≤ T_V.ncard:=Set.ncard_le_ncard (fun _ h=>h.1) hTV_fin;rw [← hall] at hv_le;omega
  have hstep_len : ∀ (j : ℕ),j+1 ≤ (invV v).ncard → ∀ c c' : Bool,
      cs.length (w₀*altW c j) < cs.length (w₀*altW c' (j+1)):=by
    intro j hj c c'
    let t:=(altW c j)⁻¹*altW c' (j+1)
    have ht : t ∈ T_V:=D.halt_step_TV j c c';have hmul : (w₀*altW c j)*t=w₀*altW c' (j+1):=by simp [t,mul_assoc]
    have hlt_nc : (invV (w₀*altW c j)).ncard < (invV ((w₀*altW c j)*t)).ncard:=by
      rw [hmul,(halt_ncard_v j (by omega) c).1,(halt_ncard_v (j+1) hj c').1];omega
    rw [← hmul];exact D.hlen_of_ncard_lt _ _ t rfl ht hlt_nc
  have hchain_len : ∀ (d : ℕ),1 ≤ d → ∀ (m : ℕ),m+d ≤ (invV v).ncard → ∀ c₁ c₂ : Bool,
      cs.length (w₀*altW c₁ m)+d ≤ cs.length (w₀*altW c₂ (m+d)):=by
    intro d hd
    induction d with
    | zero=>omega
    | succ d ih =>
      intro m hm c₁ c₂;rcases d with _ | d'
      · exact Nat.succ_le_of_lt (hstep_len m (by omega) c₁ c₂)
      · have h1:=ih (by omega) m (by omega) c₁ true
        have h2:=hstep_len (m+(d'+1)) (by omega) true c₂
        have : m+(d'+1+1)=m+(d'+1)+1:=by omega
        rw [this];omega
  obtain ⟨bu,hbu⟩:=D.hrepr k gu hgu (by rw [← hu_eq])
  rw [← hu_eq] at hbu;obtain ⟨ba,hba⟩:=D.hrepr (invV a).ncard (gu*t₁) hga (by rw [← ha_w0])
  rw [← ha_w0] at hba;obtain ⟨bb,hbb⟩:=D.hrepr (invV b).ncard (gu*t₂) hgb (by rw [← hb_w0])
  rw [← hb_w0] at hbb;obtain ⟨bv,hbv_eq⟩:=D.hrepr (invV v).ncard (gu*t₁*t₃) hgv (by rw [← hv_w0])
  rw [← hv_w0] at hbv_eq;have hlen_v : cs.length v=cs.length u+2:=by have:=hua.2;have:=hav.2;omega
  have hkv_eq : (invV v).ncard=k+2:=by
    have h1:=hchain_len ((invV v).ncard - k) (by omega) k (by omega) bu bv
    have heq : k+((invV v).ncard - k)=(invV v).ncard:=by omega
    rw [heq] at h1;change cs.length (w₀*altW bu k)+_ ≤ cs.length (w₀*altW bv (invV v).ncard) at h1;rw [← hbu,← hbv_eq] at h1;omega
  have hka_eq : (invV a).ncard=k+1:=by omega
  have hkb_eq : (invV b).ncard=k+1:=by
    have ht₄_mem : p0 cs t₄ ∈ V:=by
      obtain ⟨ξ₄,hξ₄⟩:=qe hli24 ![0,1];have hξ₄2 : ξ₄ (p0 cs t₂)=0:=hξ₄ 0;have hξ₄4 : ξ₄ (p0 cs t₄)=1:=hξ₄ 1;have hvec4 : p1 cs b (p0 cs t₄) =
          ξ₄ (p0 cs t₁) • p1 cs u (p0 cs t₁) +
          ξ₄ (p0 cs t₃) • p1 cs a (p0 cs t₃):=by
        ext i
        let u' : Interval cs u v:=⟨u,p7 cs u,huv⟩
        let a' : Interval cs u v:=⟨a,hua.1,hav.1⟩
        let b' : Interval cs u v:=⟨b,hub.1,hbv.1⟩
        let v' : Interval cs u v:=⟨v,huv,p7 cs v⟩
        let φ:=rn cs huv (Finsupp.lapply i)
        have h1:=q9 cs huv u' a' hua φ;have h2:=q9 cs huv a' v' hav φ;have h3:=q9 cs huv u' b' hub φ;have h4:=q9 cs huv b' v' hbv φ;have hsum_eq :
            pk cs huv u' a' hua φ • p0 cs t₁ +
            pk cs huv a' v' hav φ • p0 cs t₃ =
            pk cs huv u' b' hub φ • p0 cs t₂ +
            pk cs huv b' v' hbv φ • p0 cs t₄:=by
          rw [← ht₁_eq,← ht₂_eq,← ht₃_eq,← ht₄_eq];change pk cs huv u' a' hua φ • p0 cs (u'.val⁻¹*a'.val) +
              pk cs huv a' v' hav φ • p0 cs (a'.val⁻¹*v'.val) =
              pk cs huv u' b' hub φ • p0 cs (u'.val⁻¹*b'.val) +
              pk cs huv b' v' hbv φ • p0 cs (b'.val⁻¹*v'.val)
          rw [← h1,← h2,← h3,← h4];abel
        have hξ_eq:=congrArg ξ₄ hsum_eq;simp only [map_add,map_smul,smul_eq_mul,hξ₄2,hξ₄4,mul_one,mul_zero,zero_add] at hξ_eq;simp only [φ,qk,Finsupp.lapply_apply] at hξ_eq;change (p1 cs u (p0 cs (u⁻¹*a))) i*ξ₄ (p0 cs t₁) +
            (p1 cs a (p0 cs (a⁻¹*v))) i*ξ₄ (p0 cs t₃) =
            (p1 cs b (p0 cs (b⁻¹*v))) i at hξ_eq
        rw [ht₁_eq,ht₃_eq,ht₄_eq] at hξ_eq;simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul];linarith
      have h4_b:=congrArg (p1 cs b⁻¹) hvec4;have hb_inv_b : p1 cs b⁻¹ (p1 cs b (p0 cs t₄))=p0 cs t₄:=by
        rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one];rfl
      have hb_inv_u : ∀ w,p1 cs b⁻¹ (p1 cs u w)=p1 cs t₂ w:=by
        intro w;rw [hb_eq,mul_inv_rev,ht₂.inv,← LinearEquiv.mul_apply,← map_mul,
          mul_assoc,inv_mul_cancel,mul_one]
      have hb_inv_a : p1 cs b⁻¹ (p1 cs a (p0 cs t₃)) =
          p1 cs t₂ (p1 cs t₁ (p0 cs t₃)):=by
        rw [ha_eq,hb_eq,mul_inv_rev,ht₂.inv,← LinearEquiv.mul_apply,← map_mul,
          mul_assoc,inv_mul_cancel_left,map_mul,LinearEquiv.mul_apply]
      rw [map_add,map_smul,map_smul,hb_inv_b,hb_inv_u,hb_inv_a] at h4_b;rw [h4_b];exact V.add_mem (V.smul_mem _ (D.htits_V ht₂_TV _ ht₁_mem))
        (V.smul_mem _ (D.htits_V ht₂_TV _ (D.htits_V ht₁_TV _ ht₃_mem)))
    have hbv_nc : (invV b).ncard < (invV v).ncard:=by
      have hlt:=D.hncard_lt hgb ⟨ht₄,ht₄_mem⟩ (by rw [← hb_w0,← hv_b];have:=hbv.2;omega)
      rwa [← hb_w0,← hv_b] at hlt
    omega
  rw [hka_eq] at hba;rw [hkb_eq] at hbb;rw [hkv_eq] at hbv_eq;have hba_ne_bb : ba≠bb:=by
    intro h;rw [h] at hba;exact hab (hba.trans hbb.symm)
  have hconj_WV_TV : ∀ {g : W},g ∈ W_V →
      (∀ {t : W},t ∈ T_V → g*t*g⁻¹ ∈ T_V)∧(∀ {t : W},t ∈ T_V → g⁻¹*t*g ∈ T_V):=by
    intro g hg;refine Subgroup.closure_induction
      (p:=fun g _=>(∀ {t : W},t ∈ T_V → g*t*g⁻¹ ∈ T_V) ∧
        (∀ {t : W},t ∈ T_V → g⁻¹*t*g ∈ T_V))
      (fun r hr=>⟨fun ht=>by rw [hr.1.inv];exact D.hconj_TV hr ht,
        fun ht=>by rw [hr.1.inv];exact D.hconj_TV hr ht⟩)
      ⟨fun ht=>by simpa using ht,fun ht=>by simpa using ht⟩
      (fun g₁ g₂ _ _ ih₁ ih₂ =>
        ⟨fun {t} ht=>by
          have : (g₁*g₂)*t*(g₁*g₂)⁻¹=g₁*(g₂*t*g₂⁻¹)*g₁⁻¹:=by
            simp [mul_assoc]
          rw [this];exact ih₁.1 (ih₂.1 ht),
         fun {t} ht=>by
          have : (g₁*g₂)⁻¹*t*(g₁*g₂)=g₂⁻¹*(g₁⁻¹*t*g₁)*g₂:=by
            simp [mul_assoc]
          rw [this];exact ih₂.2 (ih₁.2 ht)⟩)
      (fun g₁ _ ih=>⟨fun ht=>by simpa using ih.2 ht,fun ht=>by simpa using ih.1 ht⟩) hg
  have htits_conj_pos : ∀ {g t : W},g ∈ W_V → t ∈ T_V →
      cs.length (w₀*g) < cs.length (w₀*g*t) →
      p1 cs g (p0 cs t)=p0 cs (g*t*g⁻¹):=by
    intro g t hg ht hlt;have hgt : g*t*g⁻¹ ∈ T_V:=(hconj_WV_TV hg).1 ht;have hpos_wg : IsPosVec (p1 cs (w₀*g) (p0 cs t)):=by
      rcases pg cs (w₀*g) ht.1 with h | h
      · exact h
      · exfalso;have:=(q2 cs (w₀*g) ht.1).mpr h;omega
    have hpos_w0_gt : IsPosVec (p1 cs w₀ (p0 cs (g*t*g⁻¹))):=by
      rcases pg cs w₀ hgt.1 with h | h
      · exact h
      · exfalso
        have h1:=(q2 cs w₀ hgt.1).mpr h;have h2:=D.hpos_w0 hgt;exact absurd (lt_trans h1 h2) (lt_irrefl _)
    have hform : p4 M (p1 cs g (p0 cs t)) (p1 cs g (p0 cs t))=1:=by
      rw [pn,(p6 cs ht.1).2.1]
    have hact : ∀ x : I →₀ ℝ,p1 cs (g*t*g⁻¹) x =
        x - (2*p4 M x (p1 cs g (p0 cs t))) • p1 cs g (p0 cs t):=by
      intro x;have h1 : p1 cs (g*t*g⁻¹) x=p1 cs g (p1 cs t (p1 cs g⁻¹ x)):=by
        simp only [LinearEquiv.mul_apply,map_mul]
      have hgg : p1 cs g (p1 cs g⁻¹ x)=x:=by
        rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl
      rw [h1,(p6 cs ht.1).2.2,map_sub,map_smul,hgg];have hc : p4 M (p1 cs g⁻¹ x) (p0 cs t) =
          p4 M x (p1 cs g (p0 cs t)):=by
        rw [← pn cs g,hgg]
      rw [hc]
    rcases pg cs g ht.1 with hpos | hneg
    · exact q8 cs hgt.1 hpos hform hact
    · exfalso
      have hform' : p4 M (-p1 cs g (p0 cs t)) (-p1 cs g (p0 cs t))=1:=by
        rw [← neg_one_smul ℝ,ph,po,hform];ring
      have hact' : ∀ x,p1 cs (g*t*g⁻¹) x =
          x - (2*p4 M x (-p1 cs g (p0 cs t))) • (-p1 cs g (p0 cs t)):=by
        intro x;rw [hact x,← neg_one_smul ℝ (p1 cs g (p0 cs t)),
          po,smul_smul];ring_nf
      have heq:=q8 cs hgt.1 hneg hform' hact';have hneg_w0 : p1 cs (w₀*g) (p0 cs t)=-p1 cs w₀ (p0 cs (g*t*g⁻¹)):=by
        rw [map_mul,LinearEquiv.mul_apply,← heq,map_neg,neg_neg]
      rw [hneg_w0] at hpos_wg;exact hpos_w0_gt.not_neg hpos_wg
  let g:=altW bu k
  have hgu_eq_g : gu=g:=mul_left_cancel (hu_eq.symm.trans hbu);have hg_WV : g ∈ W_V:=hgu_eq_g ▸ hgu;have ha_g : g*t₁=altW ba (k+1) :=
    mul_left_cancel (a:=w₀) (by rw [← hgu_eq_g,← ha_w0];exact hba)
  have hb_g : g*t₂=altW bb (k+1) :=
    mul_left_cancel (a:=w₀) (by rw [← hgu_eq_g,← hb_w0];exact hbb)
  have hv_g : g*t₁*t₃=altW bv (k+2) :=
    mul_left_cancel (a:=w₀) (by rw [← hgu_eq_g,← hv_w0];exact hbv_eq)
  let q₁:=g*t₁*g⁻¹
  let q₂:=g*t₂*g⁻¹
  let q₃:=(g*t₁)*t₃*(g*t₁)⁻¹
  have hq₁_TV : q₁ ∈ T_V:=(hconj_WV_TV hg_WV).1 ht₁_TV;have hq₂_TV : q₂ ∈ T_V:=(hconj_WV_TV hg_WV).1 ht₂_TV;have hq₃_TV : q₃ ∈ T_V:=(hconj_WV_TV (hgu_eq_g ▸ hga)).1 ht₃_TV;have hq_rel : p0 cs q₂=κ • p0 cs q₁+τ • p0 cs q₃:=by
    have h1 : p1 cs g (p0 cs t₁)=p0 cs q₁ :=
      htits_conj_pos hg_WV ht₁_TV (by rw [← hgu_eq_g,← hu_eq,← ha_eq];have:=hua.2;omega)
    have h2 : p1 cs g (p0 cs t₂)=p0 cs q₂ :=
      htits_conj_pos hg_WV ht₂_TV (by rw [← hgu_eq_g,← hu_eq,← hb_eq];have:=hub.2;omega)
    have h3 : p1 cs (g*t₁) (p0 cs t₃)=p0 cs q₃ :=
      htits_conj_pos (hgu_eq_g ▸ hga) ht₃_TV (by rw [← hgu_eq_g,← ha_w0,← hv_a];have:=hav.2;omega)
    have h:=congrArg (p1 cs g) hvec_u;rw [map_add,map_smul,map_smul,← LinearEquiv.mul_apply,← map_mul,h1,h2,h3] at h;exact h
  have hq₁_ne_q₂ : q₁≠q₂:=by
    intro h;have : t₁=t₂:=by
      have h1:=congrArg (fun z=>g⁻¹*z*g) h;simp only [q₁,q₂,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] at h1;exact h1
    exact ht₁_ne_t₂ this
  have hq₁_ne_q₃ : q₁≠q₃:=by
    intro h;have hv_eq_u : v=u:=by
      have h1 : altW bv (k+2)=q₃*altW ba (k+1):=by
        dsimp only [q₃];rw [← hv_g,ha_g];simp [mul_assoc]
      have h2 : altW ba (k+1)=q₁*g:=by dsimp only [q₁];rw [← ha_g];simp [mul_assoc]
      rw [hv_w0,hu_eq,hgu_eq_g,hv_g,h1,← h,h2,← mul_assoc q₁,
        hq₁_TV.1.mul_self,one_mul]
    rw [hv_eq_u] at hlen_v;omega
  have hτ_pos : 0 < τ:=by
    by_cases hba_bu : ba=bu
    ·
      have hq₁_gen : q₁=gen (qn bu (k+1)):=by
        dsimp only [q₁];rw [ha_g,hba_bu];dsimp only [altW,g,gen];rw [z2,mul_inv_cancel_right]
      let slope : ∀ t : W,t ∈ T_V → ℝ:=fun t ht=>D.ψ ⟨p0 cs t,ht.2⟩ / posEta (p0 cs t)
      have hη1 : 0 < posEta (p0 cs q₁):=pb (p6 cs hq₁_TV.1).1;have hη2 : 0 < posEta (p0 cs q₂):=pb (p6 cs hq₂_TV.1).1;have hη3 : 0 < posEta (p0 cs q₃):=pb (p6 cs hq₃_TV.1).1;have hη_rel : posEta (p0 cs q₂)=κ*posEta (p0 cs q₁)+τ*posEta (p0 cs q₃):=by
        have h:=congrArg posEta hq_rel;simp only [map_add,map_smul,smul_eq_mul] at h;exact h
      have hψ_rel : D.ψ ⟨p0 cs q₂,hq₂_TV.2⟩ =
          κ*D.ψ ⟨p0 cs q₁,hq₁_TV.2⟩+τ*D.ψ ⟨p0 cs q₃,hq₃_TV.2⟩:=by
        have hV : (⟨p0 cs q₂,hq₂_TV.2⟩ : V) =
            κ • (⟨p0 cs q₁,hq₁_TV.2⟩ : V)+τ • (⟨p0 cs q₃,hq₃_TV.2⟩ : V) :=
          Subtype.ext hq_rel
        rw [hV,D.hψ_add,D.hψ_smul,D.hψ_smul]
      have hslope_eq : posEta (p0 cs q₂)*(slope q₂ hq₂_TV - slope q₁ hq₁_TV) =
          τ*(posEta (p0 cs q₃)*(slope q₃ hq₃_TV - slope q₁ hq₁_TV)):=by
        have hs1 : posEta (p0 cs q₁)*slope q₁ hq₁_TV=D.ψ ⟨p0 cs q₁,hq₁_TV.2⟩:=by
          dsimp only [slope];field_simp [ne_of_gt hη1]
        have hs2 : posEta (p0 cs q₂)*slope q₂ hq₂_TV=D.ψ ⟨p0 cs q₂,hq₂_TV.2⟩:=by
          dsimp only [slope];field_simp [ne_of_gt hη2]
        have hs3 : posEta (p0 cs q₃)*slope q₃ hq₃_TV=D.ψ ⟨p0 cs q₃,hq₃_TV.2⟩:=by
          dsimp only [slope];field_simp [ne_of_gt hη3]
        have hsub : posEta (p0 cs q₂)*slope q₂ hq₂_TV - posEta (p0 cs q₂)*slope q₁ hq₁_TV =
            τ*(posEta (p0 cs q₃)*slope q₃ hq₃_TV - posEta (p0 cs q₃)*slope q₁ hq₁_TV):=by
          rw [hs2,hs3,hψ_rel,hη_rel];have h1' : κ*posEta (p0 cs q₁)*slope q₁ hq₁_TV=κ*D.ψ ⟨p0 cs q₁,hq₁_TV.2⟩:=by
            rw [mul_assoc,hs1]
          linarith
        linarith
      cases hc : qn bu (k+1)
      ·
        have hq₁_r2 : q₁=r₂:=by rw [hq₁_gen,hc];rfl
        have hs_q2 : slope q₂ hq₂_TV < slope q₁ hq₁_TV:=by
          have hle : slope q₂ hq₂_TV ≤ slope r₂ D.hr₂:=D.hslope_max hq₂_TV;have hne : slope q₂ hq₂_TV≠slope q₁ hq₁_TV:=fun h=>hq₁_ne_q₂ (D.hslope_inj hq₁_TV hq₂_TV h.symm);have heq : slope q₁ hq₁_TV=slope r₂ D.hr₂:=by simp only [slope,hq₁_r2]
          rw [heq] at hne ⊢;exact lt_of_le_of_ne hle hne
        have hs_q3 : slope q₃ hq₃_TV < slope q₁ hq₁_TV:=by
          have hle : slope q₃ hq₃_TV ≤ slope r₂ D.hr₂:=D.hslope_max hq₃_TV;have hne : slope q₃ hq₃_TV≠slope q₁ hq₁_TV:=fun h=>hq₁_ne_q₃ (D.hslope_inj hq₁_TV hq₃_TV h.symm);have heq : slope q₁ hq₁_TV=slope r₂ D.hr₂:=by simp only [slope,hq₁_r2]
          rw [heq] at hne ⊢;exact lt_of_le_of_ne hle hne
        have hL : posEta (p0 cs q₂)*(slope q₂ hq₂_TV - slope q₁ hq₁_TV) < 0 :=
          mul_neg_of_pos_of_neg hη2 (by linarith)
        have hR : posEta (p0 cs q₃)*(slope q₃ hq₃_TV - slope q₁ hq₁_TV) < 0 :=
          mul_neg_of_pos_of_neg hη3 (by linarith)
        nlinarith
      ·
        have hq₁_r1 : q₁=r₁:=by rw [hq₁_gen,hc];rfl
        have hs_q2 : slope q₁ hq₁_TV < slope q₂ hq₂_TV:=by
          have hle : slope r₁ D.hr₁ ≤ slope q₂ hq₂_TV:=D.hslope_min hq₂_TV;have hne : slope q₁ hq₁_TV≠slope q₂ hq₂_TV:=fun h=>hq₁_ne_q₂ (D.hslope_inj hq₁_TV hq₂_TV h);have heq : slope q₁ hq₁_TV=slope r₁ D.hr₁:=by simp only [slope,hq₁_r1]
          rw [heq] at hne ⊢;exact lt_of_le_of_ne hle hne
        have hs_q3 : slope q₁ hq₁_TV < slope q₃ hq₃_TV:=by
          have hle : slope r₁ D.hr₁ ≤ slope q₃ hq₃_TV:=D.hslope_min hq₃_TV;have hne : slope q₁ hq₁_TV≠slope q₃ hq₃_TV:=fun h=>hq₁_ne_q₃ (D.hslope_inj hq₁_TV hq₃_TV h);have heq : slope q₁ hq₁_TV=slope r₁ D.hr₁:=by simp only [slope,hq₁_r1]
          rw [heq] at hne ⊢;exact lt_of_le_of_ne hle hne
        have hL : 0 < posEta (p0 cs q₂)*(slope q₂ hq₂_TV - slope q₁ hq₁_TV) :=
          mul_pos hη2 (by linarith)
        have hR : 0 < posEta (p0 cs q₃)*(slope q₃ hq₃_TV - slope q₁ hq₁_TV) :=
          mul_pos hη3 (by linarith)
        nlinarith
    ·
      have hba_eq : ba=!bu:=by cases ba <;> cases bu <;> first | rfl | exact absurd rfl hba_bu
      have hbb_eq : bb=bu:=by
        cases bb <;> cases bu <;> first | rfl | exact absurd hba_eq hba_ne_bb
      by_cases hbv_bu : bv=!bu
      ·
        have hq₂_gen : q₂=gen (qn bu (k+1)):=by
          dsimp only [q₂];rw [hb_g,hbb_eq];dsimp only [altW,g,gen];rw [z2,mul_inv_cancel_right]
        have hq₃_gen : q₃=gen (qn (!bu) (k+2)):=by
          dsimp only [q₃];rw [hv_g,ha_g,hbv_bu,hba_eq];dsimp only [altW,gen];rw [z2,mul_inv_cancel_right]
        have hlg_eq : qn (!bu) (k+2)=qn bu (k+1):=by
          dsimp only [qn];split_ifs with h1 h2
          · omega
          · rfl
          · simp
          · omega
        have hq₃_eq_q₂ : q₃=q₂:=by rw [hq₃_gen,hlg_eq,← hq₂_gen]
        rw [hq₃_eq_q₂] at hq_rel;have hsum : κ • p0 cs q₁+(τ - 1) • p0 cs q₂=0:=by
          rw [sub_smul,one_smul];calc κ • p0 cs q₁+(τ • p0 cs q₂ - p0 cs q₂)
             =(κ • p0 cs q₁+τ • p0 cs q₂) - p0 cs q₂:=by abel
            _=p0 cs q₂ - p0 cs q₂:=by rw [← hq_rel]
            _=0:=sub_self _
        have hτ1:=(pq cs hq₁_TV.1 hq₂_TV.1 hq₁_ne_q₂ hsum).2;linarith
      ·
        have hbv_eq' : bv=bu:=by cases bv <;> cases bu <;> first | rfl | exact absurd rfl hbv_bu
        have ht₁_gen : t₁=gen (!bu):=by
          have h1 : g*t₁=g*gen (!bu):=by
            rw [ha_g,hba_eq];dsimp only [altW,g,gen];rw [z6,Bool.not_not]
          exact mul_left_cancel h1
        have ht₃_gen : t₃=gen bu:=by
          have h1 : (g*t₁)*t₃=(g*t₁)*gen bu:=by
            rw [hv_g,hbv_eq',haltW_succ,← hba_eq,← ha_g]
          exact mul_left_cancel h1
        have h13 : p0 cs t₂ =
            (κ - 2*τ*p4 M (p0 cs t₃) (p0 cs t₁)) • p0 cs t₁ +
            τ • p0 cs t₃:=by
          rw [hvec_u,(p6 cs ht₁).2.2];module
        obtain ⟨c₁,c₂,hc₁,hc₂,hcomb⟩:=D.hnonneg_comb ht₂_TV;have hτ_nonneg : 0 ≤ τ:=by
          cases bu
          ·
            have ht1r1 : t₁=D.r₁:=ht₁_gen;have ht3r2 : t₃=D.r₂:=ht₃_gen;rw [← ht1r1,← ht3r2] at hcomb;have hdiff : ((κ - 2*τ*p4 M (p0 cs t₃) (p0 cs t₁)) - c₁) • p0 cs t₁ +
                (τ - c₂) • p0 cs t₃=0:=by
              calc _=((κ - 2*τ*p4 M (p0 cs t₃) (p0 cs t₁)) • p0 cs t₁ +
                  τ • p0 cs t₃) - (c₁ • p0 cs t₁+c₂ • p0 cs t₃):=by module
                _=p0 cs t₂ - p0 cs t₂:=by rw [← h13,← hcomb]
                _=0:=sub_self _
            have hne13 : t₁≠t₃:=by rw [ht1r1,ht3r2];exact D.hr₁_ne_r₂
            have:=(pq cs ht₁ ht₃ hne13 hdiff).2;linarith
          ·
            have ht1r2 : t₁=D.r₂:=ht₁_gen;have ht3r1 : t₃=D.r₁:=ht₃_gen;rw [← ht3r1,← ht1r2] at hcomb;have hdiff : ((κ - 2*τ*p4 M (p0 cs t₃) (p0 cs t₁)) - c₂) • p0 cs t₁ +
                (τ - c₁) • p0 cs t₃=0:=by
              calc _=((κ - 2*τ*p4 M (p0 cs t₃) (p0 cs t₁)) • p0 cs t₁ +
                  τ • p0 cs t₃) - (c₁ • p0 cs t₃+c₂ • p0 cs t₁):=by module
                _=p0 cs t₂ - p0 cs t₂:=by rw [← h13,← hcomb]
                _=0:=sub_self _
            have hne13 : t₁≠t₃:=by rw [ht1r2,ht3r1];exact D.hr₁_ne_r₂.symm
            have:=(pq cs ht₁ ht₃ hne13 hdiff).2;linarith
        exact lt_of_le_of_ne hτ_nonneg hτ_ne.symm
  exact ⟨κ,τ,hτ_pos,by rw [ht₁_eq,ht₂_eq,ht₃_eq];exact hvec,hrel_sec⟩
theorem w6 {u a b v : W}
    (hua : p3 cs u a) (hav : p3 cs a v)
    (hub : p3 cs u b) (hbv : p3 cs b v) (hab : a≠b)
    (η' ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ)
    (hη_α : 0 < η' (p1 cs u (p0 cs (u⁻¹*a))))
    (hη_β : 0 < η' (p1 cs u (p0 cs (u⁻¹*b))))
    (hη_γ : 0 < η' (p1 cs a (p0 cs (a⁻¹*v))))
    (hη_δ : 0 < η' (p1 cs b (p0 cs (b⁻¹*v)))) :
    let α:=p1 cs u (p0 cs (u⁻¹*a))
    let β:=p1 cs u (p0 cs (u⁻¹*b))
    let γ:=p1 cs a (p0 cs (a⁻¹*v))
    let δ:=p1 cs b (p0 cs (b⁻¹*v))
    (ζ α / η' α < ζ β / η' β↔ζ α / η' α < ζ γ / η' γ) ∧
    (ζ β / η' β < ζ α / η' α↔ζ β / η' β < ζ δ / η' δ):=by
  have half : ∀ {u a b v : W}
      (hua : p3 cs u a) (hav : p3 cs a v)
      (hub : p3 cs u b) (hbv : p3 cs b v) (hab : a≠b)
      (hη_α : 0 < η' (p1 cs u (p0 cs (u⁻¹*a))))
      (hη_β : 0 < η' (p1 cs u (p0 cs (u⁻¹*b))))
      (hη_γ : 0 < η' (p1 cs a (p0 cs (a⁻¹*v)))),
      ζ (p1 cs u (p0 cs (u⁻¹*a))) / η' (p1 cs u (p0 cs (u⁻¹*a))) <
        ζ (p1 cs u (p0 cs (u⁻¹*b))) / η' (p1 cs u (p0 cs (u⁻¹*b))) ↔
      ζ (p1 cs u (p0 cs (u⁻¹*a))) / η' (p1 cs u (p0 cs (u⁻¹*a))) <
        ζ (p1 cs a (p0 cs (a⁻¹*v))) / η' (p1 cs a (p0 cs (a⁻¹*v))):=by
    intro u a b v hua hav hub hbv hab hη_α hη_β hη_γ;obtain ⟨κ,τ,hτ,hvec,_⟩:=r6 cs hua hav hub hbv hab;set α:=p1 cs u (p0 cs (u⁻¹*a));set β:=p1 cs u (p0 cs (u⁻¹*b));set γ:=p1 cs a (p0 cs (a⁻¹*v));have hη_eq : η' β=κ*η' α+τ*η' γ:=by
      have h:=congrArg η' hvec;simp only [map_add,map_smul,smul_eq_mul] at h;exact h
    have hζ_eq : ζ β=κ*ζ α+τ*ζ γ:=by
      have h:=congrArg ζ hvec;simp only [map_add,map_smul,smul_eq_mul] at h;exact h
    have hrel : η' β*(ζ β / η' β - ζ α / η' α)=τ*(η' γ*(ζ γ / η' γ - ζ α / η' α)):=by
      have h1 : η' α*(ζ α / η' α)=ζ α:=by field_simp [ne_of_gt hη_α]
      have h2 : η' β*(ζ β / η' β)=ζ β:=by field_simp [ne_of_gt hη_β]
      have h3 : η' γ*(ζ γ / η' γ)=ζ γ:=by field_simp [ne_of_gt hη_γ]
      have hsub : η' β*(ζ β / η' β) - η' β*(ζ α / η' α) =
          τ*(η' γ*(ζ γ / η' γ) - η' γ*(ζ α / η' α)):=by
        rw [h2,h3,hζ_eq,hη_eq];have h1' : κ*η' α*(ζ α / η' α)=κ*ζ α:=by rw [mul_assoc,h1]
        linarith
      linarith
    constructor <;> intro hlt
    · have hL : 0 < η' β*(ζ β / η' β - ζ α / η' α):=mul_pos hη_β (by linarith)
      have hR : 0 < η' γ*(ζ γ / η' γ - ζ α / η' α):=by nlinarith
      nlinarith
    · have hR : 0 < τ*(η' γ*(ζ γ / η' γ - ζ α / η' α)) :=
        mul_pos hτ (mul_pos hη_γ (by linarith))
      nlinarith
  exact ⟨half hua hav hub hbv hab hη_α hη_β hη_γ,
    half hub hbv hua hav hab.symm hη_β hη_α hη_δ⟩
set_option maxHeartbeats 800000 in
theorem zc {u v : W}
    (huv : BruhatLE cs u v) (hlat : HasMeetsAndJoins cs u v)
    (h1 : 1 ≤ cs.length v - cs.length u) (h3 : cs.length v - cs.length u ≤ 3)
    (φ : pm cs huv) :
    ∃ ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ,φ=rn cs huv ζ:=by
  classical
  set n:=cs.length v - cs.length u;obtain ⟨C⟩:=q4 cs huv
  let β : Fin n → (I →₀ ℝ):=fun k =>
    p1 cs (C.pts k.castSucc) (p0 cs ((C.pts k.castSucc)⁻¹*C.pts k.succ))
  have hli : LinearIndependent ℝ β:=by
    have hn_cases : n=1∨n=2∨n=3:=by omega
    rcases hn_cases with hn1 | hn2 | hn3
    ·
      rw [Fintype.linearIndependent_iff];intro g hg k;have hk0 : k=⟨0,by omega⟩:=Fin.ext (by omega)
      subst hk0;have hsum : g ⟨0,by omega⟩ • β ⟨0,by omega⟩=0:=by
        have : ∑ j : Fin n,g j • β j=g ⟨0,by omega⟩ • β ⟨0,by omega⟩:=by
          rw [Finset.sum_eq_single ⟨0,by omega⟩]
          · intro j _ hj;exfalso;exact hj (Fin.ext (by omega))
          · intro h;exact absurd (Finset.mem_univ _) h
        rwa [← this]
      obtain ⟨t,ht,hteq,_⟩:=(pl cs _ _).mp (C.cov ⟨0,by omega⟩)
      have ht' : (C.pts (⟨0,by omega⟩ : Fin n).castSucc)⁻¹*C.pts (⟨0,by omega⟩ : Fin n).succ=t:=by
        rw [hteq,inv_mul_cancel_left]
      have hne : β ⟨0,by omega⟩≠0:=by
        dsimp only [β];rw [ht'];intro h0;have:=(p1 cs _).injective (h0.trans (map_zero _).symm);exact (p6 cs ht).1.1 this
      exact (smul_eq_zero.mp hsum).resolve_right hne
    ·
      rw [Fintype.linearIndependent_iff];intro g hg;have h0_lt : 0 < n:=by omega
      have h1_lt : 1 < n:=by omega
      let i0 : Fin n:=⟨0,h0_lt⟩
      let i1 : Fin n:=⟨1,h1_lt⟩
      have hsum : g i0 • β i0+g i1 • β i1=0:=by
        have hfin : (Finset.univ : Finset (Fin n))={i0,i1}:=by
          ext j;simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff];have hj:=j.isLt;rcases (by omega : j.val=0∨j.val=1) with h | h
          · left;exact Fin.ext h
          · right;exact Fin.ext h
        rw [hfin,Finset.sum_pair (by intro h;have:=congrArg Fin.val h;simp [i0,i1] at this)] at hg
        exact hg
      obtain ⟨t₁,ht₁,h1_eq,_⟩:=(pl cs _ _).mp (C.cov i0);obtain ⟨t₂,ht₂,h2_eq,_⟩:=(pl cs _ _).mp (C.cov i1);have ht₁_eq : (C.pts i0.castSucc)⁻¹*C.pts i0.succ=t₁:=by rw [h1_eq,inv_mul_cancel_left]
      have ht₂_eq : (C.pts i1.castSucc)⁻¹*C.pts i1.succ=t₂:=by rw [h2_eq,inv_mul_cancel_left]
      have hpts_eq : C.pts i1.castSucc=C.pts i0.succ:=congrArg C.pts (Fin.ext rfl);have ht_ne : t₁≠t₂:=by
        intro h;have hback : C.pts i1.succ=C.pts i0.castSucc:=by
          rw [h2_eq,hpts_eq,h1_eq,mul_assoc,← h,ht₁.mul_self,mul_one]
        have hl1:=(C.cov i0).2;have hl2:=(C.cov i1).2;rw [hback,hpts_eq] at hl2;omega
      have h0' : p1 cs (C.pts i0.succ)⁻¹ (β i0)=-p0 cs t₁:=by
        dsimp only [β];rw [ht₁_eq,h1_eq,mul_inv_rev,ht₁.inv,← LinearEquiv.mul_apply,
          ← map_mul,mul_assoc,inv_mul_cancel,mul_one,(p6 cs ht₁).2.2,
          (p6 cs ht₁).2.1];module
      have h1' : p1 cs (C.pts i0.succ)⁻¹ (β i1)=p0 cs t₂:=by
        dsimp only [β];rw [ht₂_eq,hpts_eq,← LinearEquiv.mul_apply,← map_mul,
          inv_mul_cancel,map_one];rfl
      have hsum':=congrArg (p1 cs (C.pts i0.succ)⁻¹) hsum;rw [map_add,map_smul,map_smul,map_zero,h0',h1',smul_neg,← neg_smul] at hsum';have ⟨h0z,h1z⟩:=pq cs ht₁ ht₂ ht_ne hsum';intro k;have hk:=k.isLt;rcases (by omega : k.val=0∨k.val=1) with h | h
      · have : k=i0:=Fin.ext h;rw [this];linarith
      · have : k=i1:=Fin.ext h;rw [this];exact h1z
    ·
      by_contra hnotli
      let U : Submodule ℝ (I →₀ ℝ):=Submodule.span ℝ (Set.range β)
      have hfiniteU : Module.Finite ℝ U:=Module.Finite.span_of_finite ℝ (Set.finite_range β);have hfinU_le2 : Module.finrank ℝ U ≤ 2:=by
        have hle3 : Module.finrank ℝ U ≤ 3:=by
          have h1:=@finrank_span_le_card ℝ (I →₀ ℝ) _ _ _ _ (Set.range β);have h2 : (Set.range β).toFinset.card ≤ 3:=by
            rw [Set.toFinset_range];exact (Finset.card_image_le).trans (by rw [Finset.card_univ,Fintype.card_fin];omega)
          exact h1.trans h2
        have hne3 : Module.finrank ℝ U≠3:=by
          intro h3eq
          exact hnotli (linearIndependent_iff_card_eq_finrank_span.mpr (by
            rw [Fintype.card_fin];exact hn3.trans h3eq.symm))
        omega
      let V : Submodule ℝ (I →₀ ℝ):=U.map (p1 cs u⁻¹).toLinearMap
      have hfiniteV : Module.Finite ℝ V :=
        Module.Finite.equiv (U.equivMapOfInjective (p1 cs u⁻¹).toLinearMap (p1 cs u⁻¹).injective)
      have hfinV : Module.finrank ℝ V ≤ 2:=by
        have h:=LinearEquiv.finrank_map_eq (p1 cs u⁻¹) U;change Module.finrank ℝ (Submodule.map (p1 cs u⁻¹).toLinearMap U) ≤ 2;rw [h];exact hfinU_le2
      let i0 : Fin n:=⟨0,by omega⟩
      let i1 : Fin n:=⟨1,by omega⟩
      let i2 : Fin n:=⟨2,by omega⟩
      let w₁:=C.pts i0.succ
      let w₂:=C.pts i1.succ
      have h0_eq : C.pts i0.castSucc=u:=C.bot;have h1_eq : C.pts i1.castSucc=w₁:=congrArg C.pts (Fin.ext rfl);have h2_eq : C.pts i2.castSucc=w₂:=congrArg C.pts (Fin.ext rfl);have h3_eq : C.pts i2.succ=v:=by
        have : i2.succ=⟨n,Nat.lt_succ_self n⟩:=Fin.ext (by simp [i2,hn3])
        rw [this];exact C.top
      have hc1 : p3 cs u w₁:=by have h:=C.cov i0;rwa [h0_eq] at h
      have hc2 : p3 cs w₁ w₂:=by have h:=C.cov i1;rwa [h1_eq] at h
      have hc3 : p3 cs w₂ v:=by have h:=C.cov i2;rwa [h2_eq,h3_eq] at h
      obtain ⟨t₁,ht₁,hw₁_eq,_⟩:=(pl cs u w₁).mp hc1;obtain ⟨t₂,ht₂,hw₂_eq,_⟩:=(pl cs w₁ w₂).mp hc2;obtain ⟨t₃,ht₃,hv_eq,_⟩:=(pl cs w₂ v).mp hc3;have ht₁_eq : u⁻¹*w₁=t₁:=by rw [hw₁_eq,inv_mul_cancel_left]
      have ht₂_eq : w₁⁻¹*w₂=t₂:=by rw [hw₂_eq,inv_mul_cancel_left]
      have ht₃_eq : w₂⁻¹*v=t₃:=by rw [hv_eq,inv_mul_cancel_left]
      have hr1 : p0 cs t₁ ∈ V:=by
        refine ⟨β i0,Submodule.subset_span ⟨i0,rfl⟩,?_⟩;dsimp only [β];rw [h0_eq,ht₁_eq];change p1 cs u⁻¹ (p1 cs u (p0 cs t₁))=p0 cs t₁;rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one];rfl
      have ht1_V : ∀ x ∈ V,p1 cs t₁ x ∈ V:=by
        intro x hx;rw [(p6 cs ht₁).2.2];exact V.sub_mem hx (V.smul_mem _ hr1)
      have hr2 : p0 cs t₂ ∈ V:=by
        have hmem : p1 cs t₁ (p0 cs t₂) ∈ V:=by
          refine ⟨β i1,Submodule.subset_span ⟨i1,rfl⟩,?_⟩;dsimp only [β];rw [h1_eq,ht₂_eq,hw₁_eq];change p1 cs u⁻¹ (p1 cs (u*t₁) (p0 cs t₂))=_;rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_left]
        have hback:=ht1_V _ hmem;rw [← LinearEquiv.mul_apply,← map_mul,ht₁.mul_self,map_one] at hback;exact hback
      have ht2_V : ∀ x ∈ V,p1 cs t₂ x ∈ V:=by
        intro x hx;rw [(p6 cs ht₂).2.2];exact V.sub_mem hx (V.smul_mem _ hr2)
      have hr3 : p0 cs t₃ ∈ V:=by
        have hmem : p1 cs t₁ (p1 cs t₂ (p0 cs t₃)) ∈ V:=by
          refine ⟨β i2,Submodule.subset_span ⟨i2,rfl⟩,?_⟩;dsimp only [β];rw [h2_eq,h3_eq,ht₃_eq,hw₂_eq,hw₁_eq];change p1 cs u⁻¹ (p1 cs (u*t₁*t₂) (p0 cs t₃))=_
          rw [← LinearEquiv.mul_apply,← map_mul,mul_assoc,inv_mul_cancel_left,
            map_mul,LinearEquiv.mul_apply]
        have h1:=ht1_V _ hmem;rw [← LinearEquiv.mul_apply,← map_mul,ht₁.mul_self,map_one] at h1;change p1 cs t₂ (p0 cs t₃) ∈ V at h1;have h2:=ht2_V _ h1;rw [← LinearEquiv.mul_apply,← map_mul,ht₂.mul_self,map_one] at h2;exact h2
      exact rg cs hfiniteV hfinV hc1 hc2 hc3
        (by rwa [ht₁_eq]) (by rwa [ht₂_eq]) (by rwa [ht₃_eq]) hlat
  obtain ⟨ζ,hζ⟩:=qe hli (r4 cs huv C φ);refine ⟨ζ,qj cs huv C ?_⟩;ext k;have h1 : r4 cs huv C (rn cs huv ζ) k=ζ (β k):=by
    exact qk cs huv ζ _ _ (C.cov k)
  rw [h1,hζ k]
end Lemma31And36
section Lemma37And35
variable {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
lemma ze {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset (E →ₗ[ℝ] ℝ)) (hS : ∀ f ∈ S,f≠0) :
    ∃ x : E,∀ f ∈ S,f x≠0:=by
  classical
  induction S using Finset.induction_on with
  | empty=>exact ⟨0,by simp⟩
  | @insert g S hg ih =>
    obtain ⟨x,hx⟩:=ih (fun f hf=>hS f (Finset.mem_insert_of_mem hf));by_cases hgx : g x≠0
    · refine ⟨x,fun f hf=>?_⟩
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact hgx
      · exact hx f hf'
    · push Not at hgx
      have hg_ne : g≠0:=hS g (Finset.mem_insert_self g S);have ⟨y,hy⟩ : ∃ y : E,g y≠0:=by
        by_contra hall;push Not at hall;exact hg_ne (LinearMap.ext hall)
      let bad : Finset ℝ:=insert 0 (S.image (fun f=>-(f x) / (f y)))
      have ⟨t,ht⟩ : ∃ t : ℝ,t ∉ bad:=Infinite.exists_notMem_finset bad;have ht0 : t≠0:=fun h=>ht (h ▸ Finset.mem_insert_self 0 _);refine ⟨x+t • y,fun f hf=>?_⟩;rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [map_add,map_smul,smul_eq_mul,hgx,zero_add]
        exact mul_ne_zero ht0 hy
      · simp only [map_add,map_smul,smul_eq_mul]
        intro h0;by_cases hfy : f y=0
        · rw [hfy,mul_zero,add_zero] at h0;exact hx f hf' h0
        · have ht_eq : t=-(f x) / (f y):=by
            field_simp [hfy];linarith
          exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f,hf',ht_eq.symm⟩))
noncomputable def pe (u v : W) : I →₀ ℝ :=
  p1 cs u (p0 cs (u⁻¹*v))
noncomputable def p5 (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (α : I →₀ ℝ) : ℝ :=
  ζ α / posEta α
def r2 (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) {u v : W} {n : ℕ} (C : MaxChain cs u v n) : Prop :=
  ∀ (k : ℕ) (hk : k+1 < n),
    p5 ζ (pe cs (C.pts ⟨k,by omega⟩) (C.pts ⟨k+1,by omega⟩)) <
    p5 ζ (pe cs (C.pts ⟨k+1,by omega⟩) (C.pts ⟨k+2,by omega⟩))
def z8 (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (v : W) : Prop :=
  ∀ (w₁ w₂ t₁ t₂ : W),BruhatLE cs w₁ v → BruhatLE cs w₂ v →
    cs.IsReflection t₁ → cs.IsReflection t₂ →
    cs.length w₁ < cs.length (w₁*t₁) → cs.length w₂ < cs.length (w₂*t₂) →
    BruhatLE cs (w₁*t₁) v → BruhatLE cs (w₂*t₂) v →
    p1 cs w₁ (p0 cs t₁)≠p1 cs w₂ (p0 cs t₂) →
    p5 ζ (p1 cs w₁ (p0 cs t₁)) ≠
    p5 ζ (p1 cs w₂ (p0 cs t₂))
lemma w3 {ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ} {v' v : W}
    (hgen : z8 cs ζ v) (hle : BruhatLE cs v' v) :
    z8 cs ζ v' :=
  fun w₁ w₂ t₁ t₂ h1 h2 ht₁ ht₂ hl1 hl2 h1' h2' =>
    hgen w₁ w₂ t₁ t₂ (p2 cs h1 hle) (p2 cs h2 hle)
      ht₁ ht₂ hl1 hl2 (p2 cs h1' hle) (p2 cs h2' hle)
lemma zo (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (v : W)
    (P : Finset ((I →₀ ℝ) × (I →₀ ℝ)))
    (hP : ∀ p ∈ P,IsPosVec p.1∧IsPosVec p.2∧p5 ζ p.1 < p5 ζ p.2) :
    ∃ ζ' : (I →₀ ℝ) →ₗ[ℝ] ℝ,z8 cs ζ' v ∧
      ∀ p ∈ P,p5 ζ' p.1 < p5 ζ' p.2:=by
  classical
  have h1le : ∀ w : W,BruhatLE cs 1 w:=fun w=>by
    obtain ⟨ω,hred,hprod⟩:=cs.exists_isReduced w;exact ⟨[],ω,by simp [CoxeterSystem.IsReduced],hred,cs.wordProd_nil,hprod.symm,List.nil_sublist _⟩
  have hfin_int : {w : W | BruhatLE cs w v}.Finite:=by
    have hsub : {w : W | BruhatLE cs w v} ⊆ {w : W | BruhatLE cs 1 w∧BruhatLE cs w v} :=
      fun w hw=>⟨h1le w,hw⟩
    exact (ra cs 1 v).subset hsub
  let Wv : Finset W:=hfin_int.toFinset
  let R : Finset (I →₀ ℝ) :=
    (Wv ×ˢ Wv).filter (fun p=>cs.IsReflection (p.1⁻¹*p.2)∧cs.length p.1 < cs.length p.2)
      |>.image (fun p=>p1 cs p.1 (p0 cs (p.1⁻¹*p.2)))
  have hR_pos : ∀ α ∈ R,IsPosVec α:=by
    intro α hα;obtain ⟨⟨w₁,w₂⟩,hmem,rfl⟩:=Finset.mem_image.mp hα;obtain ⟨_,hrefl,hlt⟩:=Finset.mem_filter.mp hmem;rcases pg cs w₁ hrefl with hp | hn
    · exact hp
    · exfalso
      have hlt_len:=(q2 cs w₁ hrefl).mpr hn;have hw : w₁*(w₁⁻¹*w₂)=w₂:=mul_inv_cancel_left w₁ w₂;rw [hw] at hlt_len;have hlt' : cs.length w₁ < cs.length w₂:=hlt;omega
  have hR_ne_prop : ∀ α ∈ R,∀ β ∈ R,α≠β →
      ∃ ξ : (I →₀ ℝ) →ₗ[ℝ] ℝ,posEta β*ξ α - posEta α*ξ β≠0:=by
    intro α hα β hβ hne;have hroot : ∀ γ ∈ R,∃ q : W,cs.IsReflection q∧γ=p0 cs q:=by
      intro γ hγ;obtain ⟨⟨w₁,w₂⟩,hmem,rfl⟩:=Finset.mem_image.mp hγ;obtain ⟨_,hrefl,hlt⟩:=Finset.mem_filter.mp hmem;have hpos : IsPosVec (p1 cs w₁ (p0 cs (w₁⁻¹*w₂))):=hR_pos _ hγ;have hconj : cs.IsReflection (w₁*(w₁⁻¹*w₂)*w₁⁻¹):=by
        obtain ⟨u,i,hu⟩:=hrefl;exact ⟨w₁*u,i,by rw [hu];group⟩
      refine ⟨w₁*(w₁⁻¹*w₂)*w₁⁻¹,hconj,?_⟩;have hform : p4 M (p1 cs w₁ (p0 cs (w₁⁻¹*w₂)))
          (p1 cs w₁ (p0 cs (w₁⁻¹*w₂)))=1:=by
        rw [pn,(p6 cs hrefl).2.1]
      have hact : ∀ x : I →₀ ℝ,p1 cs (w₁*(w₁⁻¹*w₂)*w₁⁻¹) x =
          x - (2*p4 M x (p1 cs w₁ (p0 cs (w₁⁻¹*w₂)))) •
            p1 cs w₁ (p0 cs (w₁⁻¹*w₂)):=by
        intro x;have h1 : p1 cs (w₁*(w₁⁻¹*w₂)*w₁⁻¹) x =
            p1 cs w₁ (p1 cs (w₁⁻¹*w₂) (p1 cs w₁⁻¹ x)):=by
          simp only [LinearEquiv.mul_apply,map_mul]
        have hww : p1 cs w₁ (p1 cs w₁⁻¹ x)=x:=by
          rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl
        rw [h1,(p6 cs hrefl).2.2,map_sub,map_smul,hww];have hc : p4 M (p1 cs w₁⁻¹ x) (p0 cs (w₁⁻¹*w₂)) =
            p4 M x (p1 cs w₁ (p0 cs (w₁⁻¹*w₂))):=by
          rw [← pn cs w₁,hww]
        rw [hc]
      exact q8 cs hconj hpos hform hact
    obtain ⟨q₁,hq₁,rfl⟩:=hroot α hα;obtain ⟨q₂,hq₂,rfl⟩:=hroot β hβ;have hq_ne : q₁≠q₂:=fun h=>hne (by rw [h])
    have hli : LinearIndependent ℝ ![p0 cs q₁,p0 cs q₂]:=by
      rw [Fintype.linearIndependent_iff];intro g hg;have hlin : g 0 • p0 cs q₁+g 1 • p0 cs q₂=0:=by
        simpa [Fin.sum_univ_two] using hg
      have ⟨h0,h1⟩:=pq cs hq₁ hq₂ hq_ne hlin;intro j;fin_cases j
      · exact h0
      · exact h1
    obtain ⟨ξ,hξ⟩:=qe hli ![1,0];refine ⟨ξ,?_⟩;have h1 : ξ (p0 cs q₁)=1:=hξ 0;have h2 : ξ (p0 cs q₂)=0:=hξ 1;rw [h1,h2,mul_one,mul_zero,sub_zero];exact ne_of_gt (pb (p6 cs hq₂).1)
  let pairs : Finset ((I →₀ ℝ) × (I →₀ ℝ)):=(R ×ˢ R).filter (fun p=>p.1≠p.2)
  let evalDiff : (I →₀ ℝ) × (I →₀ ℝ) → (((I →₀ ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ):=fun p =>
    { toFun:=fun ξ=>posEta p.2*ξ p.1 - posEta p.1*ξ p.2
      map_add':=fun ξ₁ ξ₂=>by simp;ring
      map_smul':=fun c ξ=>by simp;ring }
  let F : Finset (((I →₀ ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ):=pairs.image evalDiff
  have hF_ne : ∀ f ∈ F,f≠0:=by
    intro f hf;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hf;obtain ⟨hpR,hpne⟩:=Finset.mem_filter.mp hp;obtain ⟨ξ,hξ⟩:=hR_ne_prop p.1 (Finset.mem_product.mp hpR).1 p.2 (Finset.mem_product.mp hpR).2 hpne;intro h0;exact hξ (by have:=LinearMap.congr_fun h0 ξ;simpa [evalDiff] using this)
  obtain ⟨ξ₀,hξ₀⟩:=ze F hF_ne
  let badEps : Finset ℝ :=
    insert 0 (pairs.image (fun p=>-(evalDiff p ζ) / (evalDiff p ξ₀)))
  have hbound : ∃ δ : ℝ,0 < δ ∧
      ∀ p ∈ P,∀ ε : ℝ,0 < ε → ε < δ →
        p5 (ζ+ε • ξ₀) p.1 < p5 (ζ+ε • ξ₀) p.2:=by
    have hP_each : ∀ p ∈ P,∃ δp : ℝ,0 < δp ∧
        ∀ ε : ℝ,0 < ε → ε < δp → p5 (ζ+ε • ξ₀) p.1 < p5 (ζ+ε • ξ₀) p.2:=by
      intro p hp;obtain ⟨hp1,hp2,hlt⟩:=hP p hp;have hη1 : 0 < posEta p.1:=pb hp1;have hη2 : 0 < posEta p.2:=pb hp2
      let gap : ℝ:=p5 ζ p.2 - p5 ζ p.1
      let diff : ℝ:=|p5 ξ₀ p.1 - p5 ξ₀ p.2|+1
      refine ⟨gap / diff,div_pos (by linarith) (by positivity),fun ε hε0 hεlt=>?_⟩
      have h1 : p5 (ζ+ε • ξ₀) p.1=p5 ζ p.1+ε*p5 ξ₀ p.1:=by
        simp only [p5,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul];ring
      have h2 : p5 (ζ+ε • ξ₀) p.2=p5 ζ p.2+ε*p5 ξ₀ p.2:=by
        simp only [p5,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul];ring
      rw [h1,h2];have hdiff_pos : 0 < diff:=by positivity
      have hmul : ε*diff < gap:=(lt_div_iff₀ hdiff_pos).mp hεlt;have habs : p5 ξ₀ p.1 - p5 ξ₀ p.2 ≤ |p5 ξ₀ p.1 - p5 ξ₀ p.2|:=le_abs_self _;nlinarith
    by_cases hPne : P.Nonempty
    · choose δf hδf using hP_each
      let Sδ : Finset ℝ:=P.attach.image (fun ⟨p,hp⟩=>δf p hp)
      have hSδ_ne : Sδ.Nonempty:=by
        obtain ⟨p,hp⟩:=hPne;exact ⟨δf p hp,Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,rfl⟩⟩
      let δ:=Sδ.min' hSδ_ne
      have hδ_pos : 0 < δ:=by
        obtain ⟨⟨p,hp⟩,_,heq⟩:=Finset.mem_image.mp (Finset.min'_mem Sδ hSδ_ne);change 0 < Sδ.min' hSδ_ne;rw [← heq];exact (hδf p hp).1
      refine ⟨δ,hδ_pos,fun p hp ε hε0 hεlt=>?_⟩;have hle : δ ≤ δf p hp:=Finset.min'_le Sδ _ (Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,rfl⟩);exact (hδf p hp).2 ε hε0 (lt_of_lt_of_le hεlt hle)
    · rw [Finset.not_nonempty_iff_eq_empty] at hPne
      exact ⟨1,zero_lt_one,fun p hp=>by rw [hPne] at hp;exact absurd hp (Finset.notMem_empty _)⟩
  obtain ⟨δ,hδ_pos,hδ_spec⟩:=hbound;have ⟨ε,hε0,hεlt,hε_notbad⟩ : ∃ ε : ℝ,0 < ε∧ε < δ∧ε ∉ badEps:=by
    let posBad:=badEps.filter (fun x=>0 < x∧x < δ)
    by_cases hne : posBad.Nonempty
    · let m:=posBad.min' hne
      have hm_mem : m ∈ posBad:=Finset.min'_mem posBad hne;have hm_pos : 0 < m:=(Finset.mem_filter.mp hm_mem).2.1;have hm_lt : m < δ:=(Finset.mem_filter.mp hm_mem).2.2;refine ⟨m / 2,by linarith,by linarith,fun hbad=>?_⟩
      have hle : m ≤ m / 2:=Finset.min'_le posBad (m / 2)
        (Finset.mem_filter.mpr ⟨hbad,by linarith,by linarith⟩)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨δ / 2,by linarith,by linarith,fun hbad=>?_⟩
      have : δ / 2 ∈ posBad:=Finset.mem_filter.mpr ⟨hbad,by linarith,by linarith⟩
      rw [hne] at this;exact Finset.notMem_empty _ this
  refine ⟨ζ+ε • ξ₀,?_,fun p hp=>hδ_spec p hp ε hε0 hεlt⟩;intro w₁ w₂ t₁ t₂ hw1 hw2 ht₁ ht₂ hl1 hl2 hw1' hw2' hne;have hmem1 : p1 cs w₁ (p0 cs t₁) ∈ R:=by
    refine Finset.mem_image.mpr ⟨(w₁,w₁*t₁),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hfin_int.mem_toFinset.mpr hw1,hfin_int.mem_toFinset.mpr hw1'⟩,?_,hl1⟩,?_⟩
    · rwa [inv_mul_cancel_left]
    · rw [inv_mul_cancel_left]
  have hmem2 : p1 cs w₂ (p0 cs t₂) ∈ R:=by
    refine Finset.mem_image.mpr ⟨(w₂,w₂*t₂),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hfin_int.mem_toFinset.mpr hw2,hfin_int.mem_toFinset.mpr hw2'⟩,?_,hl2⟩,?_⟩
    · rwa [inv_mul_cancel_left]
    · rw [inv_mul_cancel_left]
  have hp_mem : (p1 cs w₁ (p0 cs t₁),p1 cs w₂ (p0 cs t₂)) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem1,hmem2⟩,hne⟩
  have hξ_ne : evalDiff (p1 cs w₁ (p0 cs t₁),p1 cs w₂ (p0 cs t₂)) ξ₀≠0 :=
    hξ₀ _ (Finset.mem_image.mpr ⟨_,hp_mem,rfl⟩)
  intro heq;have hη1 : 0 < posEta (p1 cs w₁ (p0 cs t₁)):=pb (hR_pos _ hmem1);have hη2 : 0 < posEta (p1 cs w₂ (p0 cs t₂)):=pb (hR_pos _ hmem2);have hdiff0 : evalDiff (p1 cs w₁ (p0 cs t₁),p1 cs w₂ (p0 cs t₂)) (ζ+ε • ξ₀)=0:=by
    dsimp only [p5] at heq;have hmul:=(div_eq_div_iff (ne_of_gt hη1) (ne_of_gt hη2)).mp heq;change posEta (p1 cs w₂ (p0 cs t₂))*(ζ+ε • ξ₀) (p1 cs w₁ (p0 cs t₁)) -
      posEta (p1 cs w₁ (p0 cs t₁))*(ζ+ε • ξ₀) (p1 cs w₂ (p0 cs t₂))=0
    linarith
  rw [map_add,map_smul,smul_eq_mul] at hdiff0;have hε_eq : ε=-(evalDiff (p1 cs w₁ (p0 cs t₁),p1 cs w₂ (p0 cs t₂)) ζ) /
      (evalDiff (p1 cs w₁ (p0 cs t₁),p1 cs w₂ (p0 cs t₂)) ξ₀):=by
    field_simp [hξ_ne];linarith
  exact hε_notbad (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hp_mem,hε_eq.symm⟩))
lemma q1 (ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ) (i : I) {w w' : W}
    (hcov : p3 cs w w') (_hne_s : w'≠w*cs.simple i) :
    let s:=cs.simple i
    let ρ : W → (I →₀ ℝ):=fun z =>
      if cs.length z < cs.length (z*s) then p1 cs z (Finsupp.single i 1)
      else -(p1 cs z (Finsupp.single i 1))
    let β:=pe cs w w'
    ((cs.length w < cs.length (w*s)↔cs.length w' < cs.length (w'*s)) →
      (p5 ζ β < p5 ζ (ρ w)↔p5 ζ β < p5 ζ (ρ w')) ∧
      (p5 ζ (ρ w) < p5 ζ β↔p5 ζ (ρ w') < p5 ζ β)) ∧
    ((¬ (cs.length w < cs.length (w*s)↔cs.length w' < cs.length (w'*s))) →
      (p5 ζ β < p5 ζ (ρ w)↔p5 ζ (ρ w') < p5 ζ β) ∧
      (p5 ζ (ρ w) < p5 ζ β↔p5 ζ β < p5 ζ (ρ w'))):=by
  intro s ρ β;obtain ⟨r,hr,hw'_eq,_⟩:=(pl cs w w').mp hcov;have hr_eq : w⁻¹*w'=r:=by rw [hw'_eq,inv_mul_cancel_left]
  have hβ_eq : β=p1 cs w (p0 cs r):=by dsimp only [β,pe];rw [hr_eq]
  have hpos_ρ : ∀ z : W,IsPosVec (ρ z):=by
    intro z;dsimp only [ρ];have hs : cs.IsReflection s:=cs.isReflection_simple i;have hsr : p0 cs s=Finsupp.single i 1:=q6 cs i
    split_ifs with h
    · rcases pg cs z hs with hp | hn
      · rwa [hsr] at hp
      · exfalso;have:=(q2 cs z hs).mpr hn;omega
    · rcases pg cs z hs with hp | hn
      · exfalso
        have hlen_s : cs.length (z*s)=cs.length z+1∨cs.length (z*s)+1=cs.length z :=
          cs.length_mul_simple z i
        have hlt2 : cs.length (z*s) < cs.length z:=by omega
        have hneg:=(q2 cs z hs).mp hlt2;have hpos_ne:=hp.1;obtain ⟨j,hj⟩ : ∃ j,(p1 cs z (p0 cs s)) j≠0:=by
          by_contra hall;push Not at hall;exact hpos_ne (Finsupp.ext hall)
        have hge : 0 ≤ (p1 cs z (p0 cs s)) j:=hp.2 j;have hle : 0 ≤ (-p1 cs z (p0 cs s)) j:=hneg.2 j;simp only [Finsupp.coe_neg,Pi.neg_apply] at hle;exact hj (by linarith)
      · rwa [hsr] at hn
  have hηw : 0 < posEta (ρ w):=pb (hpos_ρ w);have hηw' : 0 < posEta (ρ w'):=pb (hpos_ρ w');have hpos_β : IsPosVec β:=by
    rw [hβ_eq];rcases pg cs w hr with hp | hn
    · exact hp
    · exfalso;have:=(q2 cs w hr).mpr hn;rw [← hw'_eq] at this;have:=hcov.2;omega
  have hηβ : 0 < posEta β:=pb hpos_β
  let c : ℝ:=2*p4 M (Finsupp.single i 1) (p0 cs r)
  have hstep : p1 cs w' (Finsupp.single i 1)=p1 cs w (Finsupp.single i 1) - c • β:=by
    rw [hw'_eq,map_mul,LinearEquiv.mul_apply,(p6 cs hr).2.2,map_sub,map_smul,hβ_eq]
  have halg_same : ∀ (v₁ v₂ : I →₀ ℝ) (d : ℝ),0 < posEta v₁ → 0 < posEta v₂ →
      v₂=v₁+d • β →
      (p5 ζ β < p5 ζ v₁↔p5 ζ β < p5 ζ v₂) ∧
      (p5 ζ v₁ < p5 ζ β↔p5 ζ v₂ < p5 ζ β):=by
    intro v₁ v₂ d h1 h2 hv;have hη_eq : posEta v₂=posEta v₁+d*posEta β:=by
      have h:=congrArg posEta hv;simp only [map_add,map_smul,smul_eq_mul] at h;exact h
    have hζ_eq : ζ v₂=ζ v₁+d*ζ β:=by
      have h:=congrArg ζ hv;simp only [map_add,map_smul,smul_eq_mul] at h;exact h
    have hid : posEta v₂*(p5 ζ v₂ - p5 ζ β) =
        posEta v₁*(p5 ζ v₁ - p5 ζ β):=by
      have hs1 : posEta v₁*p5 ζ v₁=ζ v₁:=by dsimp only [p5];field_simp [ne_of_gt h1]
      have hs2 : posEta v₂*p5 ζ v₂=ζ v₂:=by dsimp only [p5];field_simp [ne_of_gt h2]
      have hsβ : posEta β*p5 ζ β=ζ β:=by dsimp only [p5];field_simp [ne_of_gt hηβ]
      have hsub : posEta v₂*p5 ζ v₂ - posEta v₂*p5 ζ β =
          posEta v₁*p5 ζ v₁ - posEta v₁*p5 ζ β:=by
        rw [hs1,hs2,hζ_eq,hη_eq];have : d*posEta β*p5 ζ β=d*ζ β:=by rw [mul_assoc,hsβ]
        linarith
      linarith
    constructor <;> (constructor <;> intro hlt <;> nlinarith)
  have halg_opp : ∀ (v₁ v₂ : I →₀ ℝ) (d : ℝ),0 < posEta v₁ → 0 < posEta v₂ →
      v₂=-v₁+d • β →
      (p5 ζ β < p5 ζ v₁↔p5 ζ v₂ < p5 ζ β) ∧
      (p5 ζ v₁ < p5 ζ β↔p5 ζ β < p5 ζ v₂):=by
    intro v₁ v₂ d h1 h2 hv;have hη_eq : posEta v₂=-posEta v₁+d*posEta β:=by
      have h:=congrArg posEta hv;simp only [map_add,map_neg,map_smul,smul_eq_mul] at h;exact h
    have hζ_eq : ζ v₂=-ζ v₁+d*ζ β:=by
      have h:=congrArg ζ hv;simp only [map_add,map_neg,map_smul,smul_eq_mul] at h;exact h
    have hid : posEta v₂*(p5 ζ v₂ - p5 ζ β) =
        -(posEta v₁*(p5 ζ v₁ - p5 ζ β)):=by
      have hs1 : posEta v₁*p5 ζ v₁=ζ v₁:=by dsimp only [p5];field_simp [ne_of_gt h1]
      have hs2 : posEta v₂*p5 ζ v₂=ζ v₂:=by dsimp only [p5];field_simp [ne_of_gt h2]
      have hsβ : posEta β*p5 ζ β=ζ β:=by dsimp only [p5];field_simp [ne_of_gt hηβ]
      have hsub : posEta v₂*p5 ζ v₂ - posEta v₂*p5 ζ β =
          -(posEta v₁*p5 ζ v₁ - posEta v₁*p5 ζ β):=by
        rw [hs1,hs2,hζ_eq,hη_eq];have : d*posEta β*p5 ζ β=d*ζ β:=by rw [mul_assoc,hsβ]
        linarith
      linarith
    constructor <;> (constructor <;> intro hlt <;> nlinarith)
  constructor
  · intro hiff
    by_cases hw : cs.length w < cs.length (w*s)
    · have hw' : cs.length w' < cs.length (w'*s):=hiff.mp hw
      have hρw : ρ w=p1 cs w (Finsupp.single i 1):=if_pos hw;have hρw' : ρ w'=p1 cs w' (Finsupp.single i 1):=if_pos hw';exact halg_same (ρ w) (ρ w') (-c) hηw hηw' (by rw [hρw,hρw',hstep,neg_smul,sub_eq_add_neg])
    · have hw' : ¬ cs.length w' < cs.length (w'*s):=fun h=>hw (hiff.mpr h)
      have hρw : ρ w=-p1 cs w (Finsupp.single i 1):=if_neg hw;have hρw' : ρ w'=-p1 cs w' (Finsupp.single i 1):=if_neg hw';exact halg_same (ρ w) (ρ w') c hηw hηw' (by rw [hρw,hρw',hstep];abel)
  · intro hniff
    by_cases hw : cs.length w < cs.length (w*s)
    · have hw' : ¬ cs.length w' < cs.length (w'*s):=fun h=>hniff ⟨fun _=>h,fun _=>hw⟩
      have hρw : ρ w=p1 cs w (Finsupp.single i 1):=if_pos hw;have hρw' : ρ w'=-p1 cs w' (Finsupp.single i 1):=if_neg hw';exact halg_opp (ρ w) (ρ w') c hηw hηw' (by rw [hρw,hρw',hstep];abel)
    · have hw' : cs.length w' < cs.length (w'*s):=by
        by_contra h;exact hniff ⟨fun h1=>absurd h1 hw,fun h1=>absurd h1 h⟩
      have hρw : ρ w=-p1 cs w (Finsupp.single i 1):=if_neg hw;have hρw' : ρ w'=p1 cs w' (Finsupp.single i 1):=if_pos hw';exact halg_opp (ρ w) (ρ w') (-c) hηw hηw' (by rw [hρw,hρw',hstep,neg_smul];abel)
lemma qi (i : I) {w w' : W}
    (hcov : p3 cs w w') (hne : w'≠w*cs.simple i)
    (heq_len : cs.length (w'*cs.simple i)=cs.length (w*cs.simple i)+1) :
    p3 cs (w*cs.simple i) (w'*cs.simple i) ∧
    pe cs (w*cs.simple i) (w'*cs.simple i)=pe cs w w':=by
  obtain ⟨r,hr,hw'_eq,_⟩:=(pl cs w w').mp hcov;have hr_ne : r≠cs.simple i:=fun h=>hne (by rw [hw'_eq,h])
  have hconj : cs.IsReflection (cs.simple i*r*cs.simple i):=by
    have h:=hr.conj (cs.simple i);rwa [(cs.isReflection_simple i).inv] at h
  have hmul : w'*cs.simple i=(w*cs.simple i)*(cs.simple i*r*cs.simple i):=by
    rw [hw'_eq]
    calc w*r*cs.simple i=w*((cs.simple i*cs.simple i)*r)*cs.simple i:=by
          rw [cs.simple_mul_simple_self,one_mul]
      _=(w*cs.simple i)*(cs.simple i*r*cs.simple i):=by
          simp only [mul_assoc]
  have hcov' : p3 cs (w*cs.simple i) (w'*cs.simple i) :=
    (pl cs _ _).mpr ⟨cs.simple i*r*cs.simple i,hconj,hmul,heq_len⟩
  refine ⟨hcov',?_⟩;dsimp only [pe];have h1 : w⁻¹*w'=r:=by rw [hw'_eq,inv_mul_cancel_left]
  have h2 : (w*cs.simple i)⁻¹*(w'*cs.simple i)=cs.simple i*r*cs.simple i:=by
    rw [hmul,inv_mul_cancel_left]
  rw [h1,h2];have hpos_sr : IsPosVec (p1 cs (cs.simple i) (p0 cs r)):=by
    rcases pg cs (cs.simple i) hr with hp | hn
    · exact hp
    · exfalso
      have hlt:=(q2 cs (cs.simple i) hr).mpr hn;rw [cs.length_simple] at hlt;have h0 : cs.length (cs.simple i*r)=0:=by omega
      have h1' : cs.simple i*r=1:=cs.length_eq_zero_iff.mp h0;have : r=cs.simple i:=by
        have:=congrArg (cs.simple i*·) h1';simp [← mul_assoc,cs.simple_mul_simple_self] at this;exact this
      exact hr_ne this
  have hroot_eq : p1 cs (cs.simple i) (p0 cs r)=p0 cs (cs.simple i*r*cs.simple i):=by
    have hform : p4 M (p1 cs (cs.simple i) (p0 cs r))
        (p1 cs (cs.simple i) (p0 cs r))=1:=by
      rw [pn,(p6 cs hr).2.1]
    have hact : ∀ x : I →₀ ℝ,p1 cs (cs.simple i*r*cs.simple i) x =
        x - (2*p4 M x (p1 cs (cs.simple i) (p0 cs r))) •
          p1 cs (cs.simple i) (p0 cs r):=by
      intro x;have ha : p1 cs (cs.simple i*r*cs.simple i) x =
          p1 cs (cs.simple i) (p1 cs r (p1 cs (cs.simple i) x)):=by
        simp only [LinearEquiv.mul_apply,map_mul]
      have hss : p1 cs (cs.simple i) (p1 cs (cs.simple i) x)=x:=by
        rw [← LinearEquiv.mul_apply,← map_mul,cs.simple_mul_simple_self,map_one];rfl
      rw [ha,(p6 cs hr).2.2,map_sub,map_smul,hss];have hc : p4 M (p1 cs (cs.simple i) x) (p0 cs r) =
          p4 M x (p1 cs (cs.simple i) (p0 cs r)):=by
        rw [← pn cs (cs.simple i),hss]
      rw [hc]
    exact q8 cs hconj hpos_sr hform hact
  rw [← hroot_eq,map_mul,LinearEquiv.mul_apply];have hss : p1 cs (cs.simple i) (p1 cs (cs.simple i) (p0 cs r))=p0 cs r:=by
    rw [← LinearEquiv.mul_apply,← map_mul,cs.simple_mul_simple_self,map_one];rfl
  rw [hss]
lemma pz (i : I) {w w' : W}
    (hcov : p3 cs w w') (hne : w'≠w*cs.simple i) :
    cs.length (w*cs.simple i) < cs.length (w'*cs.simple i):=by
  have h1:=cs.length_mul_simple w i;have h2:=cs.length_mul_simple w' i;have hc:=hcov.2;rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · omega
  ·
    have hle : BruhatLE cs w (w'*cs.simple i) :=
      (p8 cs hcov.1 (by omega) (by omega)).1
    have heq : w=w'*cs.simple i:=p9 cs hle (by omega)
    exfalso;apply hne;rw [heq,mul_assoc,cs.simple_mul_simple_self,mul_one]
  · omega
  · omega
set_option maxHeartbeats 800000 in
theorem zw {ζ : (I →₀ ℝ) →ₗ[ℝ] ℝ} :
    ∀ (L : ℕ) {u v : W} {n : ℕ},cs.length v=L →
      BruhatLE cs u v → n=cs.length v - cs.length u → n ≤ 3 →
      z8 cs ζ v →
      ∀ (C₁ C₂ : MaxChain cs u v n),r2 cs ζ C₁ → r2 cs ζ C₂ → C₁=C₂:=by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u v n hLv huv hn hn3 hgen C₁ C₂ hinc1 hinc2;have hlen_le : cs.length u ≤ cs.length v:=pa cs huv;rcases (by omega : n=0∨n=1∨n=2∨n=3) with rfl | rfl | rfl | rfl
    ·
      apply MaxChain.ext;intro k;fin_cases k;exact C₁.bot.trans C₂.bot.symm
    ·
      apply MaxChain.ext;intro k;fin_cases k
      · exact C₁.bot.trans C₂.bot.symm
      · exact C₁.top.trans C₂.top.symm
    ·
      apply MaxChain.ext;intro k;fin_cases k
      · exact C₁.bot.trans C₂.bot.symm
      ·
        by_contra hne;have h0_1 : C₁.pts 0=u:=C₁.bot;have h2_1 : C₁.pts 2=v:=C₁.top;have h0_2 : C₂.pts 0=u:=C₂.bot;have h2_2 : C₂.pts 2=v:=C₂.top;have hua : p3 cs u (C₁.pts 1):=by
          have h:=C₁.cov 0;change p3 cs (C₁.pts 0) (C₁.pts 1) at h;rwa [h0_1] at h
        have hav : p3 cs (C₁.pts 1) v:=by
          have h:=C₁.cov 1;change p3 cs (C₁.pts 1) (C₁.pts 2) at h;rwa [h2_1] at h
        have hub : p3 cs u (C₂.pts 1):=by
          have h:=C₂.cov 0;change p3 cs (C₂.pts 0) (C₂.pts 1) at h;rwa [h0_2] at h
        have hbv : p3 cs (C₂.pts 1) v:=by
          have h:=C₂.cov 1;change p3 cs (C₂.pts 1) (C₂.pts 2) at h;rwa [h2_2] at h
        have hpos_cov : ∀ {a b : W},p3 cs a b → 0 < posEta (pe cs a b):=by
          intro a b hcov;obtain ⟨t,ht,hbeq,_⟩:=(pl cs a b).mp hcov;have ht_eq : a⁻¹*b=t:=by rw [hbeq,inv_mul_cancel_left]
          dsimp only [pe];rw [ht_eq];apply pb;rcases pg cs a ht with hp | hn
          · exact hp
          · exfalso;have:=(q2 cs a ht).mpr hn;rw [← hbeq] at this;have:=hcov.2;omega
        have hori:=w6 cs hua hav hub hbv hne posEta ζ
          (hpos_cov hua) (hpos_cov hub) (hpos_cov hav) (hpos_cov hbv)
        have hi1 : p5 ζ (pe cs u (C₁.pts 1)) < p5 ζ (pe cs (C₁.pts 1) v):=by
          have h:=hinc1 0 (by omega)
          change p5 ζ (pe cs (C₁.pts 0) (C₁.pts 1)) < p5 ζ (pe cs (C₁.pts 1) (C₁.pts 2)) at h;rwa [h0_1,h2_1] at h
        have hi2 : p5 ζ (pe cs u (C₂.pts 1)) < p5 ζ (pe cs (C₂.pts 1) v):=by
          have h:=hinc2 0 (by omega)
          change p5 ζ (pe cs (C₂.pts 0) (C₂.pts 1)) < p5 ζ (pe cs (C₂.pts 1) (C₂.pts 2)) at h;rwa [h0_2,h2_2] at h
        have h12:=hori.1.mpr hi1;have h21:=hori.2.mpr hi2;linarith
      · exact C₁.top.trans C₂.top.symm
    ·
      have hv_ne1 : v≠1:=by
        intro h;rw [h,cs.length_one] at hn;omega
      have ⟨i,hvs_lt⟩ : ∃ i : I,cs.length (v*cs.simple i) < cs.length v:=by
        obtain ⟨ω,hred,hprod⟩:=cs.exists_isReduced v;have hne : ω≠[]:=by
          intro h0;rw [h0,cs.wordProd_nil] at hprod;exact hv_ne1 hprod
        let i:=ω.getLast hne
        refine ⟨i,?_⟩;have hsplit : ω=ω.dropLast ++ [i]:=(List.dropLast_append_getLast hne).symm;have hvs : v*cs.simple i=cs.wordProd ω.dropLast:=by
          calc v*cs.simple i=cs.wordProd ω*cs.simple i:=by rw [hprod]
            _=cs.wordProd (ω.dropLast ++ [i])*cs.simple i:=by rw [← hsplit]
            _=cs.wordProd ω.dropLast*cs.simple i*cs.simple i:=by
                  rw [cs.wordProd_append,cs.wordProd_singleton]
            _=cs.wordProd ω.dropLast:=cs.simple_mul_simple_cancel_right _
        have hle:=cs.length_wordProd_le ω.dropLast;rw [← hvs] at hle;have hlen_v : cs.length v=ω.length:=by rw [hprod];exact hred
        have hlen_dl : ω.dropLast.length=ω.length - 1:=List.length_dropLast;have hpos_len : 0 < ω.length:=List.length_pos_of_ne_nil hne;omega
      set s:=cs.simple i;have hs_sq : s*s=1:=cs.simple_mul_simple_self i;have hmul_s : ∀ z : W,cs.length (z*s)=cs.length z+1∨cs.length (z*s)+1=cs.length z :=
        fun z=>cs.length_mul_simple z i
      have hvs_len : cs.length (v*s)=cs.length v - 1:=by
        have:=hmul_s v;omega
      have hvs_cov : p3 cs (v*s) v :=
        (pl cs _ _).mpr ⟨s,cs.isReflection_simple i,by rw [mul_assoc,cs.simple_mul_simple_self,mul_one],by omega⟩
      have hgen_vs : z8 cs ζ (v*s):=w3 cs hgen hvs_cov.1
      let ρ : W → (I →₀ ℝ):=fun z =>
        if cs.length z < cs.length (z*s) then p1 cs z (Finsupp.single i 1)
        else -(p1 cs z (Finsupp.single i 1))
      have hρ_is_leftRoot : ∀ {z : W},BruhatLE cs z v →
          ∃ w₀ : W,BruhatLE cs w₀ v∧cs.length w₀ < cs.length (w₀*s) ∧
            BruhatLE cs (w₀*s) v∧ρ z=p1 cs w₀ (p0 cs s):=by
        intro z hz;have hsr : p0 cs s=Finsupp.single i 1:=q6 cs i;by_cases hzs : cs.length z < cs.length (z*s)
        · have hzsv : BruhatLE cs (z*s) v:=(p8 cs hz hvs_lt hzs).2
          exact ⟨z,hz,hzs,hzsv,by simp only [ρ,if_pos hzs,hsr]⟩
        · have hzs_lt : cs.length (z*s) < cs.length z:=by
            have:=hmul_s z;omega
          have hzsv : BruhatLE cs (z*s) v:=p2 cs
            ((pl cs (z*s) z).mpr ⟨s,cs.isReflection_simple i,
              by rw [mul_assoc,cs.simple_mul_simple_self,mul_one],by have:=hmul_s z;omega⟩).1 hz
          refine ⟨z*s,hzsv,by rw [mul_assoc,cs.simple_mul_simple_self,mul_one];exact hzs_lt,
            by rw [mul_assoc,cs.simple_mul_simple_self,mul_one];exact hz,?_⟩
          simp only [ρ,if_neg hzs,hsr]
          rw [map_mul,LinearEquiv.mul_apply,← hsr,(p6 cs (cs.isReflection_simple i)).2.2,
            (p6 cs (cs.isReflection_simple i)).2.1,map_sub,map_smul];module
      have hρ_ne_edge : ∀ {z w₁ w₂ : W},BruhatLE cs z v → p3 cs w₁ w₂ → BruhatLE cs w₂ v →
          (z=w₁ → w₂≠w₁*s) → (z=w₂ → w₂≠w₁*s) →
          (z=w₁∨z=w₂) →
          p5 ζ (ρ z)≠p5 ζ (pe cs w₁ w₂):=by
        intro z w₁ w₂ hz hcov hw₂ hne1 hne2 hor;obtain ⟨w₀,hw₀v,hw₀_lt,hw₀sv,hρ_eq⟩:=hρ_is_leftRoot hz;obtain ⟨r,hr,hw₂_eq,_⟩:=(pl cs w₁ w₂).mp hcov;have hr_eq : w₁⁻¹*w₂=r:=by rw [hw₂_eq,inv_mul_cancel_left]
        rw [hρ_eq];dsimp only [pe];rw [hr_eq];apply hgen w₀ w₁ s r hw₀v (p2 cs hcov.1 hw₂) (cs.isReflection_simple i) hr
          hw₀_lt (by rw [← hw₂_eq];have:=hcov.2;omega) hw₀sv (by rw [← hw₂_eq];exact hw₂)
        intro heq;have hrefl_eq : w₀*s*w₀⁻¹=w₁*r*w₁⁻¹:=by
          have hact : ∀ (a t : W) (ht : cs.IsReflection t),∀ x,
              p1 cs (a*t*a⁻¹) x =
                x - (2*p4 M x (p1 cs a (p0 cs t))) • p1 cs a (p0 cs t):=by
            intro a t ht x;have h1 : p1 cs (a*t*a⁻¹) x=p1 cs a (p1 cs t (p1 cs a⁻¹ x)):=by
              simp only [LinearEquiv.mul_apply,map_mul]
            have haa : p1 cs a (p1 cs a⁻¹ x)=x:=by
              rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl
            rw [h1,(p6 cs ht).2.2,map_sub,map_smul,haa];have hc : p4 M (p1 cs a⁻¹ x) (p0 cs t) =
                p4 M x (p1 cs a (p0 cs t)):=by
              rw [← pn cs a,haa]
            rw [hc]
          apply re cs;ext x;rw [hact w₀ s (cs.isReflection_simple i) x,hact w₁ r hr x,heq]
        have hz_conj : z*s*z⁻¹=w₀*s*w₀⁻¹:=by
          have hsr : p0 cs s=Finsupp.single i 1:=q6 cs i;have hpm : p1 cs z (p0 cs s)=p1 cs w₀ (p0 cs s) ∨
              p1 cs z (p0 cs s)=-p1 cs w₀ (p0 cs s):=by
            rw [← hρ_eq];dsimp only [ρ];rw [hsr];split_ifs
            · exact Or.inl rfl
            · exact Or.inr (by simp)
          apply re cs;ext x;have hact : ∀ (a : W),p1 cs (a*s*a⁻¹) x =
              x - (2*p4 M x (p1 cs a (p0 cs s))) • p1 cs a (p0 cs s):=by
            intro a;have h1 : p1 cs (a*s*a⁻¹) x=p1 cs a (p1 cs s (p1 cs a⁻¹ x)):=by
              simp only [LinearEquiv.mul_apply,map_mul]
            have haa : p1 cs a (p1 cs a⁻¹ x)=x:=by
              rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl
            rw [h1,(p6 cs (cs.isReflection_simple i)).2.2,map_sub,map_smul,haa];have hc : p4 M (p1 cs a⁻¹ x) (p0 cs s) =
                p4 M x (p1 cs a (p0 cs s)):=by
              rw [← pn cs a,haa]
            rw [hc]
          rw [hact z,hact w₀];rcases hpm with h | h
          · rw [h]
          · rw [h,← neg_one_smul ℝ (p1 cs w₀ (p0 cs s)),po,smul_smul];ring_nf
        have hzs : z*s*z⁻¹=w₁*r*w₁⁻¹:=hz_conj.trans hrefl_eq;rcases hor with rfl | rfl
        ·
          have hsr' : s=r:=by
            have:=congrArg (fun a=>z⁻¹*a*z) hzs;simpa [mul_assoc] using this
          exact hne1 rfl (by rw [hw₂_eq,hsr'])
        ·
          have hsr' : s=r:=by
            rw [hw₂_eq] at hzs;have h1:=congrArg (fun a=>(w₁*r)⁻¹*a*(w₁*r)) hzs
            calc s=(w₁*r)⁻¹*((w₁*r)*s*(w₁*r)⁻¹)*(w₁*r):=by group
              _=(w₁*r)⁻¹*(w₁*r*w₁⁻¹)*(w₁*r):=h1
              _=r:=by group
          exact hne2 rfl (by rw [hw₂_eq,hsr'])
      have hshift_no_s : ∀ (C : MaxChain cs u v 3),r2 cs ζ C →
          (∀ k : Fin 3,C.pts k.succ≠C.pts k.castSucc*s) →
          cs.length (u*s) < cs.length u →
          ∃ C' : MaxChain cs (u*s) (v*s) 3,r2 cs ζ C' ∧
            (∀ j : Fin 4,C'.pts j=C.pts j*s) ∧
            (∀ k : Fin 3,C'.pts k.succ≠C'.pts k.castSucc*s):=by
        intro C hinc hnos hus_lt;have hus_len : cs.length (u*s)=cs.length u - 1:=by
          have:=hmul_s u;omega
        have hstep_lt : ∀ k : Fin 3,cs.length (C.pts k.castSucc*s) < cs.length (C.pts k.succ*s) :=
          fun k=>pz cs i (C.cov k) (hnos k)
        have h0_len : cs.length (C.pts 0*s)=cs.length u - 1:=by rw [C.bot,hus_len]
        have h3_len : cs.length (C.pts 3*s)=cs.length u+2:=by
          have htop : C.pts 3=v:=C.top;rw [htop,hvs_len];omega
        have h1_lt : cs.length (C.pts 0*s) < cs.length (C.pts 1*s):=hstep_lt 0;have h2_lt : cs.length (C.pts 1*s) < cs.length (C.pts 2*s):=hstep_lt 1;have h3_lt : cs.length (C.pts 2*s) < cs.length (C.pts 3*s):=hstep_lt 2;have hstep_eq : ∀ k : Fin 3,cs.length (C.pts k.succ*s)=cs.length (C.pts k.castSucc*s)+1:=by
          intro k;fin_cases k
          · change cs.length (C.pts 1*s)=cs.length (C.pts 0*s)+1;omega
          · change cs.length (C.pts 2*s)=cs.length (C.pts 1*s)+1;omega
          · change cs.length (C.pts 3*s)=cs.length (C.pts 2*s)+1;omega
        let C' : MaxChain cs (u*s) (v*s) 3 :=
          { pts:=fun j=>C.pts j*s
            bot:=by rw [C.bot]
            top:=by rw [C.top]
            cov:=fun k=>(qi cs i (C.cov k) (hnos k) (hstep_eq k)).1 }
        refine ⟨C',?_,fun _=>rfl,?_⟩
        · intro k hk
          have h1:=(qi cs i (C.cov ⟨k,by omega⟩) (hnos ⟨k,by omega⟩) (hstep_eq ⟨k,by omega⟩)).2
          have h2:=(qi cs i (C.cov ⟨k+1,by omega⟩) (hnos ⟨k+1,by omega⟩) (hstep_eq ⟨k+1,by omega⟩)).2
          change p5 ζ (pe cs (C.pts (⟨k,by omega⟩ : Fin 3).castSucc*s) (C.pts (⟨k,by omega⟩ : Fin 3).succ*s)) <
            p5 ζ (pe cs (C.pts (⟨k+1,by omega⟩ : Fin 3).castSucc*s) (C.pts (⟨k+1,by omega⟩ : Fin 3).succ*s))
          rw [h1,h2];exact hinc k hk
        · intro k heq
          apply hnos k;have h1 : C.pts k.succ*s=C.pts k.castSucc*s*s:=heq;have h2:=congrArg (·*s) h1;simpa only [mul_assoc,hs_sq,mul_one] using h2
      have hdelete_last_s : ∀ (C : MaxChain cs u v 3),r2 cs ζ C →
          (∃ k : Fin 3,C.pts k.succ=C.pts k.castSucc*s) →
          ∃ (j₀ : Fin 3) (η : MaxChain cs u (v*s) 2),
            r2 cs ζ η ∧
            (∀ m : Fin 3,m.val ≤ j₀.val → η.pts m=C.pts ⟨m.val,by omega⟩) ∧
            (∀ m : Fin 3,j₀.val ≤ m.val → η.pts m=C.pts ⟨m.val+1,by omega⟩*s) ∧
            (∀ k : Fin 2,j₀.val ≤ k.val → η.pts k.succ≠η.pts k.castSucc*s) ∧
            cs.length (η.pts j₀) < cs.length (η.pts j₀*s) ∧
            (∀ (hj : 0 < j₀.val),p5 ζ (pe cs (η.pts ⟨j₀.val - 1,by omega⟩) (η.pts j₀)) <
              p5 ζ (ρ (η.pts j₀))) ∧
            (∀ (hj : j₀.val < 2),p5 ζ (ρ (η.pts j₀)) <
              p5 ζ (pe cs (η.pts j₀) (η.pts ⟨j₀.val+1,by omega⟩))):=by
        intro C hinc ⟨k_ex,hk_ex⟩;have hex_last : ∃ j₀ : Fin 3,C.pts j₀.succ=C.pts j₀.castSucc*s ∧
            ∀ k : Fin 3,j₀.val < k.val → C.pts k.succ≠C.pts k.castSucc*s:=by
          by_cases h2 : C.pts (2 : Fin 3).succ=C.pts (2 : Fin 3).castSucc*s
          · exact ⟨2,h2,fun k hk=>by omega⟩
          · by_cases h1 : C.pts (1 : Fin 3).succ=C.pts (1 : Fin 3).castSucc*s
            · exact ⟨1,h1,fun k hk=>by
                have hk2 : k=2:=Fin.ext (by omega);rw [hk2];exact h2⟩
            · have hk0 : k_ex=0:=by
                fin_cases k_ex
                · rfl
                · exact absurd hk_ex h1
                · exact absurd hk_ex h2
              exact ⟨0,hk0 ▸ hk_ex,fun k hk=>by
                fin_cases k
                · simp at hk
                · exact h1
                · exact h2⟩
        obtain ⟨j₀,hj₀_eq,hj₀_last⟩:=hex_last;have hpts_len : ∀ j : Fin 4,cs.length (C.pts j)=cs.length u+j.val:=by
          intro j;have:=C.length_pts cs j;exact this
        have hj₀_len_s : cs.length (C.pts j₀.succ*s)=cs.length u+j₀.val:=by
          rw [hj₀_eq,mul_assoc,cs.simple_mul_simple_self,mul_one,hpts_len j₀.castSucc];rfl
        have h3s : cs.length (C.pts 3*s)=cs.length u+2:=by
          have htop : C.pts 3=v:=C.top;rw [htop,hvs_len];omega
        have hstep_after : ∀ k : Fin 3,j₀.val < k.val →
            cs.length (C.pts k.succ*s)=cs.length (C.pts k.castSucc*s)+1:=by
          intro k hk;fin_cases j₀ <;> fin_cases k <;> simp at hk
          · have hlt1 : cs.length (C.pts 1*s) < cs.length (C.pts 2*s) :=
              pz cs i (C.cov 1) (hj₀_last 1 (by decide))
            have hlt2 : cs.length (C.pts 2*s) < cs.length (C.pts 3*s) :=
              pz cs i (C.cov 2) (hj₀_last 2 (by decide))
            have h1s : cs.length (C.pts 1*s)=cs.length u:=by simpa using hj₀_len_s
            change cs.length (C.pts 2*s)=cs.length (C.pts 1*s)+1;omega
          · have hlt1 : cs.length (C.pts 1*s) < cs.length (C.pts 2*s) :=
              pz cs i (C.cov 1) (hj₀_last 1 (by decide))
            have hlt2 : cs.length (C.pts 2*s) < cs.length (C.pts 3*s) :=
              pz cs i (C.cov 2) (hj₀_last 2 (by decide))
            have h1s : cs.length (C.pts 1*s)=cs.length u:=by simpa using hj₀_len_s
            change cs.length (C.pts 3*s)=cs.length (C.pts 2*s)+1;omega
          · have hlt2 : cs.length (C.pts 2*s) < cs.length (C.pts 3*s) :=
              pz cs i (C.cov 2) (hj₀_last 2 (by decide))
            have h2s : cs.length (C.pts 2*s)=cs.length u+1:=by simpa using hj₀_len_s
            change cs.length (C.pts 3*s)=cs.length (C.pts 2*s)+1;omega
        let pts_η : Fin 3 → W:=fun m =>
          if m.val ≤ j₀.val then C.pts ⟨m.val,by omega⟩ else C.pts ⟨m.val+1,by omega⟩*s
        have hη_le : ∀ m : Fin 3,m.val ≤ j₀.val → pts_η m=C.pts ⟨m.val,by omega⟩ :=
          fun m hm=>if_pos hm
        have hη_ge : ∀ m : Fin 3,j₀.val ≤ m.val → pts_η m=C.pts ⟨m.val+1,by omega⟩*s:=by
          intro m hm;by_cases hlt : m.val ≤ j₀.val
          · have heq : m.val=j₀.val:=by omega
            simp only [pts_η,if_pos hlt];have h1 : (⟨m.val,by omega⟩ : Fin 4)=j₀.castSucc:=Fin.ext heq
            have h2 : (⟨m.val+1,by omega⟩ : Fin 4)=j₀.succ:=Fin.ext (by simp [heq])
            rw [h1,h2,hj₀_eq,mul_assoc,cs.simple_mul_simple_self,mul_one]
          · exact if_neg hlt
        have hη_cov : ∀ k : Fin 2,p3 cs (pts_η k.castSucc) (pts_η k.succ) ∧
            pe cs (pts_η k.castSucc) (pts_η k.succ) =
              if k.val < j₀.val then pe cs (C.pts ⟨k.val,by omega⟩) (C.pts ⟨k.val+1,by omega⟩)
              else pe cs (C.pts ⟨k.val+1,by omega⟩) (C.pts ⟨k.val+2,by omega⟩):=by
          intro k;by_cases hk : k.val < j₀.val
          · rw [hη_le k.castSucc (by simp;omega),hη_le k.succ (by simp;omega),if_pos hk]
            exact ⟨C.cov ⟨k.val,by omega⟩,rfl⟩
          · rw [hη_ge k.castSucc (by simp;omega),hη_ge k.succ (by simp;omega),if_neg hk]
            have hcov_k:=C.cov ⟨k.val+1,by omega⟩
            have hne_k:=hj₀_last ⟨k.val+1,by omega⟩ (by simp;omega)
            have hlen_k:=hstep_after ⟨k.val+1,by omega⟩ (by simp;omega)
            exact qi cs i hcov_k hne_k hlen_k
        let η : MaxChain cs u (v*s) 2 :=
          { pts:=pts_η
            bot:=by rw [hη_le 0 (by simp)];exact C.bot
            top:=by
              change pts_η 2=v*s;rw [hη_ge 2 (by simp;omega)]
              exact congrArg (·*s) C.top
            cov:=fun k=>(hη_cov k).1 }
        refine ⟨j₀,η,?_,hη_le,hη_ge,?_,?_,?_,?_⟩
        ·
          intro k hk;have hk0 : k=0:=by omega
          subst hk0;have h0:=(hη_cov 0).2;have h1:=(hη_cov 1).2;change p5 ζ (pe cs (pts_η (0 : Fin 2).castSucc) (pts_η (0 : Fin 2).succ)) <
            p5 ζ (pe cs (pts_η (1 : Fin 2).castSucc) (pts_η (1 : Fin 2).succ))
          rw [h0,h1];fin_cases j₀
          · simp only [Fin.val_zero,lt_self_iff_false,↓reduceIte,Nat.not_lt_zero]
            exact hinc 1 (by omega)
          · simp only [Fin.val_one,↓reduceIte,lt_self_iff_false]
            exact lt_trans (hinc 0 (by omega)) (hinc 1 (by omega))
          · simpa using hinc 0 (by omega)
        ·
          intro k hk heq;change pts_η k.succ=pts_η k.castSucc*s at heq;rw [hη_ge k.castSucc hk,hη_ge k.succ (by simp;omega)] at heq
          apply hj₀_last ⟨k.val+1,by omega⟩ (by simp;omega)
          have h1:=congrArg (·*s) heq;simp only [mul_assoc,hs_sq,mul_one] at h1;exact h1
        ·
          change cs.length (pts_η j₀) < cs.length (pts_η j₀*s);rw [hη_le j₀ (le_refl _)];have h1 : C.pts ⟨j₀.val,by omega⟩*s=C.pts j₀.succ:=hj₀_eq.symm
          rw [h1,hpts_len j₀.succ,hpts_len ⟨j₀.val,by omega⟩];simp
        ·
          intro hj;have hρ_eq : ρ (η.pts j₀)=pe cs (C.pts j₀.castSucc) (C.pts j₀.succ):=by
            have hlt : cs.length (C.pts j₀.castSucc) < cs.length (C.pts j₀.castSucc*s):=by
              rw [← hj₀_eq,hpts_len j₀.succ,hpts_len j₀.castSucc];simp
            have hpt : η.pts j₀=C.pts j₀.castSucc:=hη_le j₀ (le_refl _);rw [hpt];dsimp only [ρ,pe];rw [if_pos hlt,hj₀_eq,inv_mul_cancel_left,q6]
          rw [hρ_eq];have hcov_prev:=(hη_cov ⟨j₀.val - 1,by omega⟩).2
          have hlt_prev : (⟨j₀.val - 1,by omega⟩ : Fin 2).val < j₀.val:=by simp;omega
          rw [if_pos hlt_prev] at hcov_prev;have h1 : (⟨j₀.val - 1,by omega⟩ : Fin 2).castSucc=⟨j₀.val - 1,by omega⟩:=rfl
          have h2 : (⟨j₀.val - 1,by omega⟩ : Fin 2).succ=j₀:=Fin.ext (by simp;omega)
          have hgoal : p5 ζ (pe cs (pts_η (⟨j₀.val - 1,by omega⟩ : Fin 2).castSucc)
              (pts_η (⟨j₀.val - 1,by omega⟩ : Fin 2).succ)) <
              p5 ζ (pe cs (C.pts j₀.castSucc) (C.pts j₀.succ)):=by
            rw [hcov_prev];have hinc_p:=hinc (j₀.val - 1) (by omega)
            have h0 : (⟨j₀.val - 1,by omega⟩ : Fin 4)=⟨(⟨j₀.val - 1,by omega⟩ : Fin 2).val,by omega⟩:=rfl
            have ha : (⟨j₀.val - 1+1,by omega⟩ : Fin 4)=j₀.castSucc:=Fin.ext (by simp;omega)
            have hb : (⟨j₀.val - 1+2,by omega⟩ : Fin 4)=j₀.succ:=Fin.ext (by simp;omega)
            have ha' : (⟨(⟨j₀.val - 1,by omega⟩ : Fin 2).val+1,by omega⟩ : Fin 4)=j₀.castSucc :=
              Fin.ext (by simp;omega)
            rw [ha'];rwa [ha,hb] at hinc_p
          simpa only [h1,h2] using hgoal
        ·
          intro hj;have hρ_eq : ρ (η.pts j₀)=pe cs (C.pts j₀.castSucc) (C.pts j₀.succ):=by
            have hlt : cs.length (C.pts j₀.castSucc) < cs.length (C.pts j₀.castSucc*s):=by
              rw [← hj₀_eq,hpts_len j₀.succ,hpts_len j₀.castSucc];simp
            have hpt : η.pts j₀=C.pts j₀.castSucc:=hη_le j₀ (le_refl _);rw [hpt];dsimp only [ρ,pe];rw [if_pos hlt,hj₀_eq,inv_mul_cancel_left,q6]
          rw [hρ_eq];have hcov_next:=(hη_cov ⟨j₀.val,by omega⟩).2
          rw [if_neg (by simp)] at hcov_next
          change _ < p5 ζ (pe cs (pts_η (⟨j₀.val,by omega⟩ : Fin 2).castSucc)
            (pts_η (⟨j₀.val,by omega⟩ : Fin 2).succ))
          rw [hcov_next];exact hinc j₀.val (by omega)
      have hno_two_valid_plus : ∀ (η : MaxChain cs u (v*s) 2),r2 cs ζ η →
          ∀ (j₁ j₂ : Fin 3),
          j₁.val < j₂.val →
          (∀ k : Fin 2,j₁.val ≤ k.val → η.pts k.succ≠η.pts k.castSucc*s) →
          cs.length (η.pts j₁) < cs.length (η.pts j₁*s) →
          cs.length (η.pts j₂) < cs.length (η.pts j₂*s) →
          (∀ (hj : 0 < j₂.val),p5 ζ (pe cs (η.pts ⟨j₂.val - 1,by omega⟩) (η.pts j₂)) <
            p5 ζ (ρ (η.pts j₂))) →
          (∀ (hj : j₁.val < 2),p5 ζ (ρ (η.pts j₁)) <
            p5 ζ (pe cs (η.pts j₁) (η.pts ⟨j₁.val+1,by omega⟩))) →
          False:=by
        intro η hinc_η j₁ j₂ hlt hnos hj₁_pos hj₂_pos hj₂_lo hj₁_hi;have hη_le_v : ∀ m : Fin 3,BruhatLE cs (η.pts m) v :=
          fun m=>p2 cs (η.mem_interval cs m).2 hvs_cov.1
        fin_cases j₁ <;> fin_cases j₂ <;> simp at hlt
        ·
          have h01_ne:=hnos 0 (by simp)
          have htr:=(q1 cs ζ i (η.cov 0) h01_ne).1 ⟨fun _=>hj₂_pos,fun _=>hj₁_pos⟩;have h1 : p5 ζ (ρ (η.pts 0)) < p5 ζ (pe cs (η.pts 0) (η.pts 1)):=hj₁_hi (by simp)
          have h2 : p5 ζ (pe cs (η.pts 0) (η.pts 1)) < p5 ζ (ρ (η.pts 1)):=hj₂_lo (by simp)
          have h1' : p5 ζ (ρ (η.pts 1)) < p5 ζ (pe cs (η.pts 0) (η.pts 1)):=htr.2.mp h1;linarith
        ·
          have h01_ne:=hnos 0 (by simp)
          have h12_ne:=hnos 1 (by simp)
          have h1_lt : p5 ζ (ρ (η.pts 0)) < p5 ζ (pe cs (η.pts 0) (η.pts 1)):=hj₁_hi (by simp)
          have h2_gt : p5 ζ (pe cs (η.pts 1) (η.pts 2)) < p5 ζ (ρ (η.pts 2)):=hj₂_lo (by simp)
          by_cases h1_pos : cs.length (η.pts 1) < cs.length (η.pts 1*s)
          · have htr01:=(q1 cs ζ i (η.cov 0) h01_ne).1
              ⟨fun _=>h1_pos,fun _=>hj₁_pos⟩
            have htr12:=(q1 cs ζ i (η.cov 1) h12_ne).1
              ⟨fun _=>hj₂_pos,fun _=>h1_pos⟩
            have hρ1_lt_β0 : p5 ζ (ρ (η.pts 1)) < p5 ζ (pe cs (η.pts 0) (η.pts 1)):=htr01.2.mp h1_lt;have hβ1_lt_ρ1 : p5 ζ (pe cs (η.pts 1) (η.pts 2)) < p5 ζ (ρ (η.pts 1)):=htr12.1.mpr h2_gt;have hβ0_lt_β1 : p5 ζ (pe cs (η.pts 0) (η.pts 1)) <
                p5 ζ (pe cs (η.pts 1) (η.pts 2)):=hinc_η 0 (by decide)
            linarith
          · have h1_s_lt : cs.length (η.pts 1*s) < cs.length (η.pts 1):=by
              have:=hmul_s (η.pts 1);omega
            have hle : BruhatLE cs (η.pts 0) (η.pts 1*s) :=
              (p8 cs (η.cov 0).1 h1_s_lt hj₁_pos).1
            have hcov0_len : cs.length (η.pts 1)=cs.length (η.pts 0)+1:=(η.cov 0).2;have heq : η.pts 0=η.pts 1*s :=
              p9 cs hle (by have:=hmul_s (η.pts 1);omega)
            exact h01_ne (by change η.pts 1=η.pts 0*s;rw [heq,mul_assoc,cs.simple_mul_simple_self,mul_one])
        ·
          have h12_ne:=hnos 1 (by simp)
          have htr:=(q1 cs ζ i (η.cov 1) h12_ne).1 ⟨fun _=>hj₂_pos,fun _=>hj₁_pos⟩;have h1 : p5 ζ (ρ (η.pts 1)) < p5 ζ (pe cs (η.pts 1) (η.pts 2)):=hj₁_hi (by simp)
          have h2 : p5 ζ (pe cs (η.pts 1) (η.pts 2)) < p5 ζ (ρ (η.pts 2)):=hj₂_lo (by simp)
          have h1' : p5 ζ (ρ (η.pts 2)) < p5 ζ (pe cs (η.pts 1) (η.pts 2)):=htr.2.mp h1;linarith
      by_cases hus : cs.length u < cs.length (u*s)
      ·
        have hhas_s : ∀ (C : MaxChain cs u v 3),∃ k : Fin 3,C.pts k.succ=C.pts k.castSucc*s:=by
          intro C;by_contra hno;push Not at hno;have h1 : cs.length (C.pts 0*s) < cs.length (C.pts 1*s):=pz cs i (C.cov 0) (hno 0);have h2 : cs.length (C.pts 1*s) < cs.length (C.pts 2*s):=pz cs i (C.cov 1) (hno 1);have h3 : cs.length (C.pts 2*s) < cs.length (C.pts 3*s):=pz cs i (C.cov 2) (hno 2);have h0_len : cs.length (C.pts 0*s)=cs.length u+1:=by
            rw [C.bot];have:=hmul_s u;omega
          have h3_len : cs.length (C.pts 3*s)=cs.length u+2:=by
            have htop : C.pts 3=v:=C.top;rw [htop,hvs_len];omega
          omega
        obtain ⟨j₁,η₁,hinc_η1,hle1,hge1,hnos1,hj1_pos,hj1_lo,hj1_hi⟩ :=
          hdelete_last_s C₁ hinc1 (hhas_s C₁)
        obtain ⟨j₂,η₂,hinc_η2,hle2,hge2,hnos2,hj2_pos,hj2_lo,hj2_hi⟩ :=
          hdelete_last_s C₂ hinc2 (hhas_s C₂)
        have hη_eq : η₁=η₂:=ih (cs.length (v*s)) (by omega) rfl
          (p8 cs huv hvs_lt hus).1 (by omega) (by omega) hgen_vs η₁ η₂ hinc_η1 hinc_η2
        subst hη_eq;have hj_eq : j₁=j₂:=by
          by_contra hne;rcases lt_or_gt_of_ne (fun h=>hne (Fin.ext h)) with hlt | hgt
          · exact hno_two_valid_plus η₁ hinc_η1 j₁ j₂ hlt hnos1 hj1_pos hj2_pos hj2_lo hj1_hi
          · exact hno_two_valid_plus η₁ hinc_η1 j₂ j₁ hgt hnos2 hj2_pos hj1_pos hj1_lo hj2_hi
        subst hj_eq;apply MaxChain.ext;intro m;by_cases hm : m.val ≤ j₁.val
        · exact (hle1 ⟨m.val,by omega⟩ hm).symm.trans (hle2 ⟨m.val,by omega⟩ hm)
        · have hm' : j₁.val ≤ m.val - 1:=by omega
          have h1:=hge1 ⟨m.val - 1,by omega⟩ hm'
          have h2:=hge2 ⟨m.val - 1,by omega⟩ hm'
          have heq_m : (⟨m.val - 1+1,by omega⟩ : Fin 4)=m:=Fin.ext (by simp;omega)
          rw [heq_m] at h1 h2;exact mul_right_cancel (h1.symm.trans h2)
      ·
        have hus_lt : cs.length (u*s) < cs.length u:=by
          have:=hmul_s u;omega
        have hus_len : cs.length (u*s)=cs.length u - 1:=by
          have:=hmul_s u;omega
        have hus_vs_le : BruhatLE cs (u*s) (v*s):=by
          have hus_le_u : BruhatLE cs (u*s) u:=by
            have h1:=pc cs (w:=u*s) (i:=i)
              (by rw [mul_assoc,cs.simple_mul_simple_self,mul_one];exact hus_lt)
            rwa [mul_assoc,cs.simple_mul_simple_self,mul_one] at h1
          exact (p8 cs (p2 cs hus_le_u huv) hvs_lt
            (by rw [mul_assoc,cs.simple_mul_simple_self,mul_one];exact hus_lt)).1
        have hcontra_one_s : ∀ (Ca Cb : MaxChain cs u v 3),r2 cs ζ Ca → r2 cs ζ Cb →
            (∃ k : Fin 3,Ca.pts k.succ=Ca.pts k.castSucc*s) →
            (∀ k : Fin 3,Cb.pts k.succ≠Cb.pts k.castSucc*s) → False:=by
          intro Ca Cb hinca hincb hsa hnosb;obtain ⟨Cb',hincb',_,hnosb'⟩:=hshift_no_s Cb hincb hnosb hus_lt;obtain ⟨j₁,η₁,hinc_η1,hle1,hge1,hnos1,hj1_pos,hj1_lo,hj1_hi⟩ :=
            hdelete_last_s Ca hinca hsa
          have hj1_ne0 : j₁≠0:=by
            intro h0;rw [h0,η₁.bot] at hj1_pos;omega
          have hη1_nos : ∀ k : Fin 2,η₁.pts k.succ≠η₁.pts k.castSucc*s:=by
            intro k heq;have hlt_s : cs.length (η₁.pts k.succ*s) < cs.length (η₁.pts k.succ):=by
              have hcov_k:=(η₁.cov k).2;rw [heq] at hcov_k ⊢;rw [mul_assoc,hs_sq,mul_one];omega
            fin_cases k
            · have h0:=congrArg cs.length heq
              have hbot : η₁.pts 0=u:=η₁.bot;have hcov0:=(η₁.cov 0).2;change cs.length (η₁.pts 1)=cs.length (η₁.pts 0)+1 at hcov0;change cs.length (η₁.pts 1)=cs.length (η₁.pts 0*s) at h0;rw [hbot] at h0 hcov0;omega
            · have htop : η₁.pts 2=v*s:=η₁.top
              change cs.length (η₁.pts 2*s) < cs.length (η₁.pts 2) at hlt_s;rw [htop,mul_assoc,hs_sq,mul_one] at hlt_s;omega
          have hη1_valid_minus : ∃ m₀ : Fin 3,∃ hm0_lt : m₀.val < j₁.val,
              cs.length (η₁.pts m₀*s) < cs.length (η₁.pts m₀) ∧
              (∀ (hm : 0 < m₀.val),p5 ζ (pe cs (η₁.pts ⟨m₀.val - 1,by omega⟩) (η₁.pts m₀)) <
                p5 ζ (ρ (η₁.pts m₀))) ∧
              (p5 ζ (ρ (η₁.pts m₀)) <
                p5 ζ (pe cs (η₁.pts m₀) (η₁.pts ⟨m₀.val+1,by have:=j₁.isLt;omega⟩))):=by
            have hη1_le_v : ∀ m : Fin 3,BruhatLE cs (η₁.pts m) v :=
              fun m=>p2 cs (η₁.mem_interval cs m).2 hvs_cov.1
            fin_cases j₁
            · exact absurd rfl hj1_ne0
            · refine ⟨0,by decide,by rw [η₁.bot];exact hus_lt,fun h=>by simp at h,?_⟩
              have hbot : η₁.pts 0=u:=η₁.bot;have htr:=(q1 cs ζ i (η₁.cov 0) (hη1_nos 0)).2
                (by change ¬ (cs.length (η₁.pts 0) < cs.length (η₁.pts 0*s)↔_);rw [hbot];intro h;exact hus (h.mpr hj1_pos))
              have hlo1 : p5 ζ (pe cs (η₁.pts 0) (η₁.pts 1)) < p5 ζ (ρ (η₁.pts 1)):=hj1_lo (by simp)
              exact htr.2.mpr hlo1
            · by_cases h1_pos : cs.length (η₁.pts 1) < cs.length (η₁.pts 1*s)
              · have htr12:=(q1 cs ζ i (η₁.cov 1) (hη1_nos 1)).1
                  ⟨fun _=>hj1_pos,fun _=>h1_pos⟩
                have hlo2 : p5 ζ (pe cs (η₁.pts 1) (η₁.pts 2)) < p5 ζ (ρ (η₁.pts 2)):=hj1_lo (by simp)
                have hρ1_gt_β1 : p5 ζ (pe cs (η₁.pts 1) (η₁.pts 2)) < p5 ζ (ρ (η₁.pts 1)) :=
                  htr12.1.mpr hlo2
                have hβ0_lt_β1 : p5 ζ (pe cs (η₁.pts 0) (η₁.pts 1)) <
                    p5 ζ (pe cs (η₁.pts 1) (η₁.pts 2)):=hinc_η1 0 (by decide)
                have hbot : η₁.pts 0=u:=η₁.bot;have htr01:=(q1 cs ζ i (η₁.cov 0) (hη1_nos 0)).2
                  (by change ¬ (cs.length (η₁.pts 0) < cs.length (η₁.pts 0*s)↔_);rw [hbot];intro h;exact hus (h.mpr h1_pos))
                refine ⟨0,by decide,by rw [η₁.bot];exact hus_lt,fun h=>by simp at h,?_⟩
                exact htr01.2.mpr (lt_trans hβ0_lt_β1 hρ1_gt_β1)
              · have h1_lt : cs.length (η₁.pts 1*s) < cs.length (η₁.pts 1):=by
                  have:=hmul_s (η₁.pts 1);omega
                have htr12:=(q1 cs ζ i (η₁.cov 1) (hη1_nos 1)).2
                  (by intro h;exact h1_pos (h.mpr hj1_pos))
                have hlo2 : p5 ζ (pe cs (η₁.pts 1) (η₁.pts 2)) < p5 ζ (ρ (η₁.pts 2)):=hj1_lo (by simp)
                have hρ1_lt_β1 : p5 ζ (ρ (η₁.pts 1)) < p5 ζ (pe cs (η₁.pts 1) (η₁.pts 2)) :=
                  htr12.2.mpr hlo2
                have hne01:=hρ_ne_edge (hη1_le_v 1) (η₁.cov 0) (hη1_le_v 1)
                  (fun _=>hη1_nos 0) (fun _=>hη1_nos 0) (Or.inr rfl)
                rcases lt_or_gt_of_ne hne01 with hlt01 | hgt01
                · have hbot : η₁.pts 0=u:=η₁.bot
                  have htr01:=(q1 cs ζ i (η₁.cov 0) (hη1_nos 0)).1
                    (by change (cs.length (η₁.pts 0) < cs.length (η₁.pts 0*s)↔_);rw [hbot];exact ⟨fun h=>absurd h hus,fun h=>absurd h h1_pos⟩)
                  exact ⟨0,by decide,by rw [η₁.bot];exact hus_lt,fun h=>by simp at h,htr01.2.mpr hlt01⟩
                · exact ⟨1,by decide,h1_lt,fun _=>hgt01,hρ1_lt_β1⟩
          obtain ⟨m₀,hm0_lt,hm0_neg,hm0_lo,hm0_hi⟩:=hη1_valid_minus;have hm0_len : cs.length (η₁.pts m₀*s)=cs.length (η₁.pts m₀) - 1:=by
            have:=hmul_s (η₁.pts m₀);omega
          have hpts_η1_len : ∀ m : Fin 3,cs.length (η₁.pts m)=cs.length u+m.val :=
            fun m=>η₁.length_pts cs m
          have hpre_len : ∀ k : Fin 2,k.val < m₀.val →
              cs.length (η₁.pts k.succ*s)=cs.length (η₁.pts k.castSucc*s)+1:=by
            intro k hk;have hk0 : k=0:=Fin.ext (by omega)
            have hm1 : m₀=1:=Fin.ext (by omega)
            subst hk0;subst hm1;have h0s : cs.length (η₁.pts 0*s)=cs.length u - 1:=by rw [η₁.bot,hus_len]
            have h1s : cs.length (η₁.pts 1*s)=cs.length u:=by
              rw [hm0_len,hpts_η1_len 1];simp
            change cs.length (η₁.pts 1*s)=cs.length (η₁.pts 0*s)+1;omega
          let pts_δ : Fin 4 → W:=fun m =>
            if hle : m.val ≤ m₀.val then η₁.pts ⟨m.val,by omega⟩*s
            else η₁.pts ⟨m.val - 1,by omega⟩
          have hδ_cov : ∀ k : Fin 3,p3 cs (pts_δ k.castSucc) (pts_δ k.succ) ∧
              pe cs (pts_δ k.castSucc) (pts_δ k.succ) =
                if hk1 : k.val < m₀.val then pe cs (η₁.pts ⟨k.val,by omega⟩) (η₁.pts ⟨k.val+1,by omega⟩)
                else if k.val=m₀.val then ρ (η₁.pts m₀)
                else pe cs (η₁.pts ⟨k.val - 1,by omega⟩) (η₁.pts ⟨k.val,by omega⟩):=by
            intro k;by_cases h1 : k.val < m₀.val
            · simp only [pts_δ,dif_pos (by simp;omega : k.castSucc.val ≤ m₀.val),
                dif_pos (by simp;omega : k.succ.val ≤ m₀.val),dif_pos h1]
              exact qi cs i (η₁.cov ⟨k.val,by omega⟩)
                (hη1_nos ⟨k.val,by omega⟩) (hpre_len ⟨k.val,by omega⟩ h1)
            · by_cases h2 : k.val=m₀.val
              · simp only [pts_δ,dif_pos (by simp;omega : k.castSucc.val ≤ m₀.val),
                  dif_neg (by simp;omega : ¬ k.succ.val ≤ m₀.val),dif_neg h1,if_pos h2]
                have heq1 : (⟨k.castSucc.val,by simp⟩ : Fin 3)=m₀:=Fin.ext (by simp [h2])
                have heq2 : (⟨k.succ.val - 1,by simp⟩ : Fin 3)=m₀:=Fin.ext (by simp [h2])
                rw [heq1,heq2];have hcov_s : p3 cs (η₁.pts m₀*s) (η₁.pts m₀) :=
                  (pl cs _ _).mpr ⟨s,cs.isReflection_simple i,
                    by rw [mul_assoc,cs.simple_mul_simple_self,mul_one],by have:=hmul_s (η₁.pts m₀);omega⟩
                refine ⟨hcov_s,?_⟩;dsimp only [pe,ρ];have hnot : ¬ cs.length (η₁.pts m₀) < cs.length (η₁.pts m₀*s):=by omega
                rw [if_neg hnot,mul_inv_rev,(cs.isReflection_simple i).inv,mul_assoc,inv_mul_cancel,mul_one];have hsr : p0 cs s=Finsupp.single i 1:=q6 cs i
                rw [map_mul,LinearEquiv.mul_apply,(p6 cs (cs.isReflection_simple i)).2.2,
                  (p6 cs (cs.isReflection_simple i)).2.1,map_sub,map_smul,hsr];module
              · simp only [pts_δ,dif_neg (by simp;omega : ¬ k.castSucc.val ≤ m₀.val),
                  dif_neg (by simp;omega : ¬ k.succ.val ≤ m₀.val),dif_neg h1,if_neg h2]
                have heq1 : (⟨k.castSucc.val - 1,by omega⟩ : Fin 3)=(⟨k.val - 1,by omega⟩ : Fin 2).castSucc :=
                  Fin.ext (by simp)
                have heq2 : (⟨k.succ.val - 1,by omega⟩ : Fin 3)=(⟨k.val - 1,by omega⟩ : Fin 2).succ :=
                  Fin.ext (by simp;omega)
                rw [heq1,heq2];refine ⟨η₁.cov ⟨k.val - 1,by omega⟩,?_⟩
                have heq3 : (⟨k.val - 1,by omega⟩ : Fin 2).succ=(⟨k.val,by omega⟩ : Fin 3) :=
                  Fin.ext (by simp;omega)
                rw [heq3];rfl
          let δ : MaxChain cs (u*s) (v*s) 3 :=
            { pts:=pts_δ
              bot:=by simp only [pts_δ,Fin.val_zero,Nat.zero_le,↓reduceDIte];exact congrArg (·*s) η₁.bot
              top:=by
                change pts_δ 3=v*s;have h3not : ¬ (3 : Fin 4).val ≤ m₀.val:=by have:=m₀.isLt;simp
                simp only [pts_δ,dif_neg h3not];exact η₁.top
              cov:=fun k=>(hδ_cov k).1 }
          have hinc_δ : r2 cs ζ δ:=by
            intro k hk;have h1:=(hδ_cov ⟨k,by omega⟩).2
            have h2:=(hδ_cov ⟨k+1,by omega⟩).2
            change p5 ζ (pe cs (pts_δ (⟨k,by omega⟩ : Fin 3).castSucc) (pts_δ (⟨k,by omega⟩ : Fin 3).succ)) <
              p5 ζ (pe cs (pts_δ (⟨k+1,by omega⟩ : Fin 3).castSucc) (pts_δ (⟨k+1,by omega⟩ : Fin 3).succ))
            rw [h1,h2];fin_cases m₀
            · rcases (by omega : k=0∨k=1) with rfl | rfl
              · simpa using hm0_hi
              · simpa using hinc_η1 0 (by decide)
            · rcases (by omega : k=0∨k=1) with rfl | rfl
              · simpa using hm0_lo (by decide)
              · simpa using hm0_hi
            · exact absurd hm0_lt (by have:=j₁.isLt;simp at *;omega)
          have hδ_eq : δ=Cb':=ih (cs.length (v*s)) (by omega) rfl hus_vs_le
            (by omega) (by omega) hgen_vs δ Cb' hinc_δ hincb'
          have hδ_s : δ.pts m₀.succ=δ.pts m₀.castSucc*s:=by
            change pts_δ m₀.succ=pts_δ m₀.castSucc*s
            simp only [pts_δ,dif_neg (by simp : ¬ m₀.succ.val ≤ m₀.val),
              dif_pos (by simp : m₀.castSucc.val ≤ m₀.val)]
            have heq1 : (⟨m₀.succ.val - 1,by simp⟩ : Fin 3)=m₀:=Fin.ext (by simp)
            have heq2 : (⟨m₀.castSucc.val,by simp⟩ : Fin 3)=m₀:=Fin.ext (by simp)
            rw [heq1,heq2,mul_assoc,hs_sq,mul_one]
          rw [hδ_eq] at hδ_s;exact hnosb' m₀ hδ_s
        by_cases hs1 : ∃ k : Fin 3,C₁.pts k.succ=C₁.pts k.castSucc*s
        · by_cases hs2 : ∃ k : Fin 3,C₂.pts k.succ=C₂.pts k.castSucc*s
          ·
            obtain ⟨j₁,η₁,hinc_η1,hle1,hge1,hnos1,hj1_pos,hj1_lo,hj1_hi⟩ :=
              hdelete_last_s C₁ hinc1 hs1
            obtain ⟨j₂,η₂,hinc_η2,hle2,hge2,hnos2,hj2_pos,hj2_lo,hj2_hi⟩ :=
              hdelete_last_s C₂ hinc2 hs2
            have hη_eq : η₁=η₂:=ih (cs.length (v*s)) (by omega) rfl
              (η₁.mem_interval cs 0 |>.2 |> fun h=>by rwa [η₁.bot] at h) (by omega) (by omega) hgen_vs η₁ η₂ hinc_η1 hinc_η2
            subst hη_eq;have hj_eq : j₁=j₂:=by
              by_contra hne;rcases lt_or_gt_of_ne (fun h=>hne (Fin.ext h)) with hlt | hgt
              · exact hno_two_valid_plus η₁ hinc_η1 j₁ j₂ hlt hnos1 hj1_pos hj2_pos hj2_lo hj1_hi
              · exact hno_two_valid_plus η₁ hinc_η1 j₂ j₁ hgt hnos2 hj2_pos hj1_pos hj1_lo hj2_hi
            subst hj_eq;apply MaxChain.ext;intro m;by_cases hm : m.val ≤ j₁.val
            · exact (hle1 ⟨m.val,by omega⟩ hm).symm.trans (hle2 ⟨m.val,by omega⟩ hm)
            · have hm' : j₁.val ≤ m.val - 1:=by omega
              have h1:=hge1 ⟨m.val - 1,by omega⟩ hm'
              have h2:=hge2 ⟨m.val - 1,by omega⟩ hm'
              have heq_m : (⟨m.val - 1+1,by omega⟩ : Fin 4)=m:=Fin.ext (by simp;omega)
              rw [heq_m] at h1 h2;exact mul_right_cancel (h1.symm.trans h2)
          · push Not at hs2;exact absurd (hcontra_one_s C₁ C₂ hinc1 hinc2 hs1 hs2) id
        · by_cases hs2 : ∃ k : Fin 3,C₂.pts k.succ=C₂.pts k.castSucc*s
          · push Not at hs1;exact absurd (hcontra_one_s C₂ C₁ hinc2 hinc1 hs2 hs1) id
          ·
            push Not at hs1 hs2;obtain ⟨C₁',hinc1',hpts1',_⟩:=hshift_no_s C₁ hinc1 hs1 hus_lt;obtain ⟨C₂',hinc2',hpts2',_⟩:=hshift_no_s C₂ hinc2 hs2 hus_lt;have hEq' : C₁'=C₂':=ih (cs.length (v*s)) (by omega) rfl hus_vs_le
              (by omega) (by omega) hgen_vs C₁' C₂' hinc1' hinc2'
            apply MaxChain.ext;intro j;have h1:=hpts1' j;have h2:=hpts2' j;rw [hEq'] at h1;exact mul_right_cancel (h1.symm.trans h2)
def qx {x y u v : W} (hxy : BruhatLE cs x y) (huv : BruhatLE cs u v)
    (hxu : BruhatLE cs x u) (hvy : BruhatLE cs v y) :
    pm cs hxy →ₗ[ℝ] pm cs huv where
  toFun φ :=
    ⟨fun z=>φ.val ⟨z.val,p2 cs hxu z.prop.1,p2 cs z.prop.2 hvy⟩ -
        φ.val ⟨u,hxu,p2 cs huv hvy⟩,
      ⟨by simp,fun a b t ht hmul hlen=>by
        obtain ⟨c,hc⟩:=φ.prop.2
          ⟨a.val,p2 cs hxu a.prop.1,p2 cs a.prop.2 hvy⟩
          ⟨b.val,p2 cs hxu b.prop.1,p2 cs b.prop.2 hvy⟩
          t ht hmul hlen
        exact ⟨c,by dsimp only;rw [sub_sub_sub_cancel_right];exact hc⟩⟩⟩
  map_add' φ ψ:=by
    apply Subtype.ext;funext z;change (φ.val _+ψ.val _) - (φ.val _+ψ.val _)=(φ.val _ - φ.val _)+(ψ.val _ - ψ.val _)
    module
  map_smul' r φ:=by
    apply Subtype.ext;funext z;change r • φ.val _ - r • φ.val _=r • (φ.val _ - φ.val _);rw [smul_sub]
lemma ps {x y u v : W} (hxy : BruhatLE cs x y) (huv : BruhatLE cs u v)
    (hxu : BruhatLE cs x u) (hvy : BruhatLE cs v y)
    (φ : pm cs hxy) (a b : Interval cs u v) (hcov : p3 cs a.val b.val) :
    pk cs huv a b hcov (qx cs hxy huv hxu hvy φ) =
    pk cs hxy
      ⟨a.val,p2 cs hxu a.prop.1,p2 cs a.prop.2 hvy⟩
      ⟨b.val,p2 cs hxu b.prop.1,p2 cs b.prop.2 hvy⟩ hcov φ:=by
  apply zv cs huv a b hcov;change (φ.val _ - φ.val _) - (φ.val _ - φ.val _)=_;rw [sub_sub_sub_cancel_right];exact q9 cs hxy
    ⟨a.val,p2 cs hxu a.prop.1,p2 cs a.prop.2 hvy⟩
    ⟨b.val,p2 cs hxu b.prop.1,p2 cs b.prop.2 hvy⟩ hcov φ
noncomputable def pd {x y : W} (hxy : BruhatLE cs x y) (φ : pm cs hxy)
    (u v : Interval cs x y) (hcov : p3 cs u.val v.val) : ℝ :=
  pk cs hxy u v hcov φ / posEta (pe cs u.val v.val)
lemma rj {x y : W} (hxy : BruhatLE cs x y) {u₁ v₁ u₂ v₂ : Interval cs x y}
    (h1 : p3 cs u₁.val v₁.val) (h2 : p3 cs u₂.val v₂.val)
    (hu : u₁.val=u₂.val) (hv : v₁.val=v₂.val) (φ : pm cs hxy) :
    pk cs hxy u₁ v₁ h1 φ=pk cs hxy u₂ v₂ h2 φ:=by
  have h1' : u₁=u₂:=Subtype.ext hu;have h2' : v₁=v₂:=Subtype.ext hv;subst h1';subst h2';rfl
lemma qa {x y : W} (hxy : BruhatLE cs x y) (φ : pm cs hxy)
    {u₁ v₁ u₂ v₂ : Interval cs x y}
    (h1 : p3 cs u₁.val v₁.val) (h2 : p3 cs u₂.val v₂.val)
    (hu : u₁.val=u₂.val) (hv : v₁.val=v₂.val) :
    pd cs hxy φ u₁ v₁ h1=pd cs hxy φ u₂ v₂ h2:=by
  have h1' : u₁=u₂:=Subtype.ext hu;have h2' : v₁=v₂:=Subtype.ext hv;subst h1';subst h2';rfl
lemma pu {u v : W} (hcov : p3 cs u v) :
    IsPosVec (pe cs u v):=by
  obtain ⟨t,ht,hmul,hlen⟩:=(pl cs u v).mp hcov;have ht_eq : u⁻¹*v=t:=by rw [hmul,inv_mul_cancel_left]
  dsimp only [pe];rw [ht_eq];rcases pg cs u ht with hp | hn
  · exact hp
  · exfalso
    have hlt:=(q2 cs u ht).mpr hn;rw [← hmul] at hlt;omega
lemma rl {u a v : W} (hua : p3 cs u a) (hav : p3 cs a v) :
    pe cs u a≠pe cs a v:=by
  obtain ⟨t₁,ht₁,ha_eq,_⟩:=(pl cs u a).mp hua;obtain ⟨t₂,ht₂,hv_eq,_⟩:=(pl cs a v).mp hav;have h1 : u⁻¹*a=t₁:=by rw [ha_eq,inv_mul_cancel_left]
  have h2 : a⁻¹*v=t₂:=by rw [hv_eq,inv_mul_cancel_left]
  dsimp only [pe];rw [h1,h2];intro heq;have hact : ∀ (w t : W) (ht : cs.IsReflection t),∀ x,
      p1 cs (w*t*w⁻¹) x =
        x - (2*p4 M x (p1 cs w (p0 cs t))) • p1 cs w (p0 cs t):=by
    intro w t ht x;have ha : p1 cs (w*t*w⁻¹) x=p1 cs w (p1 cs t (p1 cs w⁻¹ x)):=by
      simp only [LinearEquiv.mul_apply,map_mul]
    have hww : p1 cs w (p1 cs w⁻¹ x)=x:=by
      rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl
    rw [ha,(p6 cs ht).2.2,map_sub,map_smul,hww];have hc : p4 M (p1 cs w⁻¹ x) (p0 cs t) =
        p4 M x (p1 cs w (p0 cs t)):=by
      rw [← pn cs w,hww]
    rw [hc]
  have hrefl : u*t₁*u⁻¹=a*t₂*a⁻¹:=by
    apply re cs;ext x;rw [hact u t₁ ht₁ x,hact a t₂ ht₂ x,heq]
  have hleft : u*t₁*u⁻¹=a*t₁*a⁻¹:=by
    rw [ha_eq,mul_inv_rev,ht₁.inv]
    calc u*t₁*u⁻¹=u*(t₁*(t₁*t₁))*u⁻¹:=by rw [ht₁.mul_self,mul_one]
      _=u*t₁*t₁*(t₁*u⁻¹):=by simp only [mul_assoc]
  rw [hleft] at hrefl;have ht12 : t₁=t₂:=by
    have:=congrArg (fun g=>a⁻¹*g*a) hrefl;simpa [mul_assoc] using this
  have hvu : v=u:=by rw [hv_eq,← ht12,ha_eq,mul_assoc,ht₁.mul_self,mul_one]
  have hlen1:=hua.2;have hlen2:=hav.2;rw [hvu] at hlen2;omega
def w7 {x y : W} (hxy : BruhatLE cs x y) (φ : pm cs hxy) : Prop :=
  ∀ (u₁ v₁ u₂ v₂ : Interval cs x y) (h1 : p3 cs u₁.val v₁.val)
    (h2 : p3 cs u₂.val v₂.val),
    pe cs u₁.val v₁.val≠pe cs u₂.val v₂.val →
    pd cs hxy φ u₁ v₁ h1≠pd cs hxy φ u₂ v₂ h2
lemma zl {x y : W} (hxy : BruhatLE cs x y)
    (φ : pm cs hxy)
    (P : Finset ((Interval cs x y × Interval cs x y) × (Interval cs x y × Interval cs x y)))
    (hP : ∀ p ∈ P,∃ (h1 : p3 cs p.1.1.val p.1.2.val) (h2 : p3 cs p.2.1.val p.2.2.val),
      pd cs hxy φ p.1.1 p.1.2 h1 < pd cs hxy φ p.2.1 p.2.2 h2) :
    ∃ φ' : pm cs hxy,w7 cs hxy φ' ∧
      ∀ p ∈ P,∀ (h1 : p3 cs p.1.1.val p.1.2.val) (h2 : p3 cs p.2.1.val p.2.2.val),
        pd cs hxy φ' p.1.1 p.1.2 h1 < pd cs hxy φ' p.2.1 p.2.2 h2:=by
  classical
  have : Fintype (Interval cs x y):=(ra cs x y).fintype
  let Edges:={e : Interval cs x y × Interval cs x y // p3 cs e.1.val e.2.val}
  have : Fintype Edges:=Subtype.fintype _
  let pairs : Finset (Edges × Edges) :=
    Finset.univ.filter (fun p=>pe cs p.1.val.1.val p.1.val.2.val ≠
      pe cs p.2.val.1.val p.2.val.2.val)
  let evalDiff : Edges × Edges → (pm cs hxy →ₗ[ℝ] ℝ):=fun p =>
    posEta (pe cs p.2.val.1.val p.2.val.2.val) •
      pk cs hxy p.1.val.1 p.1.val.2 p.1.prop -
    posEta (pe cs p.1.val.1.val p.1.val.2.val) •
      pk cs hxy p.2.val.1 p.2.val.2 p.2.prop
  let F : Finset (pm cs hxy →ₗ[ℝ] ℝ):=pairs.image evalDiff
  have hF_ne : ∀ f ∈ F,f≠0:=by
    intro f hf;obtain ⟨⟨e₁,e₂⟩,hp,rfl⟩:=Finset.mem_image.mp hf;have hne : pe cs e₁.val.1.val e₁.val.2.val≠pe cs e₂.val.1.val e₂.val.2.val :=
      (Finset.mem_filter.mp hp).2
    have hroot : ∀ e : Edges,∃ q : W,cs.IsReflection q∧pe cs e.val.1.val e.val.2.val=p0 cs q:=by
      intro e;obtain ⟨t,ht,hmul,_⟩:=(pl cs e.val.1.val e.val.2.val).mp e.prop;have ht_eq : e.val.1.val⁻¹*e.val.2.val=t:=by rw [hmul,inv_mul_cancel_left]
      have hpos : IsPosVec (p1 cs e.val.1.val (p0 cs t)):=by
        have hp:=pu cs e.prop;dsimp only [pe] at hp;rwa [ht_eq] at hp
      have hconj : cs.IsReflection (e.val.1.val*t*e.val.1.val⁻¹):=ht.conj e.val.1.val;refine ⟨e.val.1.val*t*e.val.1.val⁻¹,hconj,?_⟩;dsimp only [pe];rw [ht_eq];have hform : p4 M (p1 cs e.val.1.val (p0 cs t))
          (p1 cs e.val.1.val (p0 cs t))=1:=by
        rw [pn,(p6 cs ht).2.1]
      have hact : ∀ z : I →₀ ℝ,p1 cs (e.val.1.val*t*e.val.1.val⁻¹) z =
          z - (2*p4 M z (p1 cs e.val.1.val (p0 cs t))) •
            p1 cs e.val.1.val (p0 cs t):=by
        intro z;have h1 : p1 cs (e.val.1.val*t*e.val.1.val⁻¹) z =
            p1 cs e.val.1.val (p1 cs t (p1 cs e.val.1.val⁻¹ z)):=by
          simp only [LinearEquiv.mul_apply,map_mul]
        have hww : p1 cs e.val.1.val (p1 cs e.val.1.val⁻¹ z)=z:=by
          rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl
        rw [h1,(p6 cs ht).2.2,map_sub,map_smul,hww];have hc : p4 M (p1 cs e.val.1.val⁻¹ z) (p0 cs t) =
            p4 M z (p1 cs e.val.1.val (p0 cs t)):=by
          rw [← pn cs e.val.1.val,hww]
        rw [hc]
      exact q8 cs hconj hpos hform hact
    obtain ⟨q₁,hq₁,heq₁⟩:=hroot e₁;obtain ⟨q₂,hq₂,heq₂⟩:=hroot e₂;have hq_ne : q₁≠q₂:=fun h=>hne (by rw [heq₁,heq₂,h])
    have hli : LinearIndependent ℝ ![p0 cs q₁,p0 cs q₂]:=by
      rw [Fintype.linearIndependent_iff];intro g hg;have hlin : g 0 • p0 cs q₁+g 1 • p0 cs q₂=0:=by
        simpa [Fin.sum_univ_two] using hg
      have ⟨h0,h1⟩:=pq cs hq₁ hq₂ hq_ne hlin;intro j;fin_cases j
      · exact h0
      · exact h1
    obtain ⟨ξ,hξ⟩:=qe hli ![1,0];intro h0;have hev:=LinearMap.congr_fun h0 (rn cs hxy ξ)
    simp only [evalDiff,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.zero_apply,qk] at hev
    change posEta (pe cs e₂.val.1.val e₂.val.2.val)*ξ (pe cs e₁.val.1.val e₁.val.2.val) -
      posEta (pe cs e₁.val.1.val e₁.val.2.val)*ξ (pe cs e₂.val.1.val e₂.val.2.val)=0 at hev
    rw [heq₁,heq₂] at hev;have h1 : ξ (p0 cs q₁)=1:=hξ 0;have h2 : ξ (p0 cs q₂)=0:=hξ 1;rw [h1,h2,mul_one,mul_zero,sub_zero] at hev;exact ne_of_gt (pb (p6 cs hq₂).1) hev
  obtain ⟨ψ₀,hψ₀⟩:=@ze (pm cs hxy) _ _ F hF_ne
  let badEps : Finset ℝ :=
    insert 0 (pairs.image (fun p=>-(evalDiff p φ) / (evalDiff p ψ₀)))
  have hbound : ∃ δ : ℝ,0 < δ ∧
      ∀ p ∈ P,∀ (h1 : p3 cs p.1.1.val p.1.2.val) (h2 : p3 cs p.2.1.val p.2.2.val),
        ∀ ε : ℝ,0 < ε → ε < δ →
          pd cs hxy (φ+ε • ψ₀) p.1.1 p.1.2 h1 <
          pd cs hxy (φ+ε • ψ₀) p.2.1 p.2.2 h2:=by
    have hP_each : ∀ p ∈ P,∃ δp : ℝ,0 < δp ∧
        ∀ (h1 : p3 cs p.1.1.val p.1.2.val) (h2 : p3 cs p.2.1.val p.2.2.val),
        ∀ ε : ℝ,0 < ε → ε < δp →
          pd cs hxy (φ+ε • ψ₀) p.1.1 p.1.2 h1 <
          pd cs hxy (φ+ε • ψ₀) p.2.1 p.2.2 h2:=by
      intro p hp;obtain ⟨h1,h2,hlt⟩:=hP p hp
      let gap : ℝ:=pd cs hxy φ p.2.1 p.2.2 h2 - pd cs hxy φ p.1.1 p.1.2 h1
      let diff : ℝ:=|pd cs hxy ψ₀ p.1.1 p.1.2 h1 - pd cs hxy ψ₀ p.2.1 p.2.2 h2|+1
      refine ⟨gap / diff,div_pos (by linarith) (by positivity),fun h1' h2' ε hε0 hεlt=>?_⟩
      have ha : pd cs hxy (φ+ε • ψ₀) p.1.1 p.1.2 h1' =
          pd cs hxy φ p.1.1 p.1.2 h1+ε*pd cs hxy ψ₀ p.1.1 p.1.2 h1:=by
        simp only [pd,map_add,map_smul,smul_eq_mul];ring
      have hb : pd cs hxy (φ+ε • ψ₀) p.2.1 p.2.2 h2' =
          pd cs hxy φ p.2.1 p.2.2 h2+ε*pd cs hxy ψ₀ p.2.1 p.2.2 h2:=by
        simp only [pd,map_add,map_smul,smul_eq_mul];ring
      rw [ha,hb];have hdiff_pos : 0 < diff:=by positivity
      have hmul : ε*diff < gap:=(lt_div_iff₀ hdiff_pos).mp hεlt;have habs : pd cs hxy ψ₀ p.1.1 p.1.2 h1 - pd cs hxy ψ₀ p.2.1 p.2.2 h2 ≤
          |pd cs hxy ψ₀ p.1.1 p.1.2 h1 - pd cs hxy ψ₀ p.2.1 p.2.2 h2|:=le_abs_self _
      nlinarith
    by_cases hPne : P.Nonempty
    · choose δf hδf using hP_each
      let Sδ : Finset ℝ:=P.attach.image (fun ⟨p,hp⟩=>δf p hp)
      have hSδ_ne : Sδ.Nonempty:=by
        obtain ⟨p,hp⟩:=hPne;exact ⟨δf p hp,Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,rfl⟩⟩
      let δ:=Sδ.min' hSδ_ne
      have hδ_pos : 0 < δ:=by
        obtain ⟨⟨p,hp⟩,_,heq⟩:=Finset.mem_image.mp (Finset.min'_mem Sδ hSδ_ne);change 0 < Sδ.min' hSδ_ne;rw [← heq];exact (hδf p hp).1
      refine ⟨δ,hδ_pos,fun p hp h1 h2 ε hε0 hεlt=>?_⟩;have hle : δ ≤ δf p hp:=Finset.min'_le Sδ _ (Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,rfl⟩);exact (hδf p hp).2 h1 h2 ε hε0 (lt_of_lt_of_le hεlt hle)
    · rw [Finset.not_nonempty_iff_eq_empty] at hPne
      exact ⟨1,zero_lt_one,fun p hp=>by simp [hPne] at hp⟩
  obtain ⟨δ,hδ_pos,hδ_prop⟩:=hbound;have hex_eps : ∃ ε : ℝ,0 < ε∧ε < δ∧ε ∉ badEps:=by
    by_contra hall;push Not at hall;have hinf : (Set.Ioo (0 : ℝ) δ).Infinite:=Set.Ioo_infinite hδ_pos;exact hinf (badEps.finite_toSet.subset (fun ε hε=>hall ε hε.1 hε.2))
  obtain ⟨ε,hε0,hεlt,hε_notbad⟩:=hex_eps;refine ⟨φ+ε • ψ₀,?_,fun p hp h1 h2=>hδ_prop p hp h1 h2 ε hε0 hεlt⟩;intro u₁ v₁ u₂ v₂ h1 h2 hne heq
  let e₁ : Edges:=⟨(u₁,v₁),h1⟩
  let e₂ : Edges:=⟨(u₂,v₂),h2⟩
  have hmem_p : (e₁,e₂) ∈ pairs:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩;have hη1 : 0 < posEta (pe cs u₁.val v₁.val):=pb (pu cs h1);have hη2 : 0 < posEta (pe cs u₂.val v₂.val):=pb (pu cs h2);have hdiff0 : evalDiff (e₁,e₂) (φ+ε • ψ₀)=0:=by
    dsimp only [pd] at heq;have hmul:=(div_eq_div_iff (ne_of_gt hη1) (ne_of_gt hη2)).mp heq;simp only [evalDiff,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul];linarith
  have hne_ψ : evalDiff (e₁,e₂) ψ₀≠0 :=
    hψ₀ (evalDiff (e₁,e₂)) (Finset.mem_image.mpr ⟨(e₁,e₂),hmem_p,rfl⟩)
  rw [map_add,map_smul,smul_eq_mul] at hdiff0;have hε_eq : ε=-(evalDiff (e₁,e₂) φ) / (evalDiff (e₁,e₂) ψ₀):=by
    rw [eq_div_iff hne_ψ];linarith
  exact hε_notbad (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(e₁,e₂),hmem_p,hε_eq.symm⟩))
lemma j4 {α : Type*} {R : α → α → Prop}
    (hwf : WellFounded (fun b a=>R a b))
    (hloc : ∀ a b c,R a b → R a c →
      ∃ d,Relation.ReflTransGen R b d∧Relation.ReflTransGen R c d) :
    (∀ a,∃ t,Relation.ReflTransGen R a t∧∀ u,¬ R t u) ∧
    (∀ a t₁ t₂,Relation.ReflTransGen R a t₁ → (∀ u,¬ R t₁ u) →
      Relation.ReflTransGen R a t₂ → (∀ u,¬ R t₂ u) → t₁=t₂) ∧
    (∀ a b t₁ t₂,Relation.EqvGen R a b →
      Relation.ReflTransGen R a t₁ → (∀ u,¬ R t₁ u) →
      Relation.ReflTransGen R b t₂ → (∀ u,¬ R t₂ u) → t₁=t₂):=by
  have hex : ∀ a,∃ t,Relation.ReflTransGen R a t∧∀ u,¬ R t u:=by
    intro a;induction a using hwf.induction with
    | h a ih =>
      by_cases h : ∃ b,R a b
      · obtain ⟨b,hab⟩:=h
        obtain ⟨t,hbt,ht⟩:=ih b hab;exact ⟨t,Relation.ReflTransGen.head hab hbt,ht⟩
      · push Not at h
        exact ⟨a,Relation.ReflTransGen.refl,h⟩
  have huniq : ∀ a t₁ t₂,Relation.ReflTransGen R a t₁ → (∀ u,¬ R t₁ u) →
      Relation.ReflTransGen R a t₂ → (∀ u,¬ R t₂ u) → t₁=t₂:=by
    intro a;induction a using hwf.induction with
    | h a ih =>
      intro t₁ t₂ h1 ht1 h2 ht2;cases h1 using Relation.ReflTransGen.head_induction_on with
      | refl =>
        cases h2 using Relation.ReflTransGen.head_induction_on with
        | refl=>rfl
        | head hab _=>exact absurd hab (ht1 _)
      | head hab₁ hb₁t₁ =>
        cases h2 using Relation.ReflTransGen.head_induction_on with
        | refl=>exact absurd hab₁ (ht2 _)
        | head hab₂ hb₂t₂ =>
          obtain ⟨d,hbd₁,hbd₂⟩:=hloc a _ _ hab₁ hab₂;obtain ⟨t,hdt,ht⟩:=hex d;have h1' : t₁=t:=ih _ hab₁ t₁ t hb₁t₁ ht1 (hbd₁.trans hdt) ht;have h2' : t₂=t:=ih _ hab₂ t₂ t hb₂t₂ ht2 (hbd₂.trans hdt) ht;exact h1'.trans h2'.symm
  refine ⟨hex,huniq,?_⟩;intro a b t₁ t₂ heqv
  induction heqv generalizing t₁ t₂ with
  | rel x y hxy =>
    intro h1 ht1 h2 ht2;exact huniq x t₁ t₂ h1 ht1 (Relation.ReflTransGen.head hxy h2) ht2
  | refl x =>
    intro h1 ht1 h2 ht2;exact huniq x t₁ t₂ h1 ht1 h2 ht2
  | symm x y _ ih =>
    intro h1 ht1 h2 ht2;exact (ih t₂ t₁ h2 ht2 h1 ht1).symm
  | trans x y z _ _ ih1 ih2 =>
    intro h1 ht1 h2 ht2;obtain ⟨ty,hty,hty_nf⟩:=hex y;exact (ih1 t₁ ty h1 ht1 hty hty_nf).trans (ih2 ty t₂ hty hty_nf h2 ht2)
def r7 (x y a b : W) : Prop :=
  p3 cs x a∧BruhatLE cs a y∧p3 cs x b∧BruhatLE cs b y ∧
  a≠b∧∃ z : W,p3 cs a z∧p3 cs b z∧BruhatLE cs z y
lemma z3 {x y : W} (hxy : BruhatLE cs x y) (φ : pm cs hxy)
    {u a b v : Interval cs x y}
    (hua : p3 cs u.val a.val) (hav : p3 cs a.val v.val)
    (hub : p3 cs u.val b.val) (hbv : p3 cs b.val v.val) (hab : a.val≠b.val) :
    (pd cs hxy φ u a hua < pd cs hxy φ u b hub ↔
      pd cs hxy φ u a hua < pd cs hxy φ a v hav) ∧
    (pd cs hxy φ u b hub < pd cs hxy φ u a hua ↔
      pd cs hxy φ u b hub < pd cs hxy φ b v hbv):=by
  have half : ∀ {u a b v : Interval cs x y}
      (hua : p3 cs u.val a.val) (hav : p3 cs a.val v.val)
      (hub : p3 cs u.val b.val) (hbv : p3 cs b.val v.val) (hab : a.val≠b.val),
      pd cs hxy φ u a hua < pd cs hxy φ u b hub ↔
      pd cs hxy φ u a hua < pd cs hxy φ a v hav:=by
    intro u a b v hua hav hub hbv hab;obtain ⟨κ,τ,hτ,hroot,hlam⟩:=r6 cs hua hav hub hbv hab;have hlam':=hlam hxy u a b v rfl rfl rfl rfl φ;have hη_α : 0 < posEta (pe cs u.val a.val):=pb (pu cs hua);have hη_β : 0 < posEta (pe cs u.val b.val):=pb (pu cs hub);have hη_γ : 0 < posEta (pe cs a.val v.val):=pb (pu cs hav);have hη_rel : posEta (pe cs u.val b.val) =
        κ*posEta (pe cs u.val a.val)+τ*posEta (pe cs a.val v.val):=by
      have:=congrArg posEta hroot;dsimp only [pe];simpa only [map_add,map_smul,smul_eq_mul] using this
    dsimp only [pd];rw [div_lt_div_iff₀ hη_α hη_β,div_lt_div_iff₀ hη_α hη_γ,hlam',hη_rel];constructor <;> intro h <;> nlinarith
  exact ⟨half hua hav hub hbv hab,half hub hbv hua hav hab.symm⟩
lemma r8 {u a v : W} (hua : p3 cs u a) (hav : p3 cs a v) :
    ∃ b : W,b≠a∧p3 cs u b∧p3 cs b v:=by
  have huv : BruhatLE cs u v:=p2 cs hua.1 hav.1;have hlen : cs.length v=cs.length u+2:=by have:=hua.2;have:=hav.2;omega
  obtain ⟨w₁,w₂,hne,hall⟩:=wg cs huv hlen;have hmem : ∀ w,p3 cs u w → p3 cs w v → w=w₁∨w=w₂:=fun w huw hwv =>
    (hall w).mp ⟨huw.1,fun h=>by rw [← h] at huw;have:=huw.2;omega,
      hwv.1,fun h=>by rw [h] at hwv;have:=hwv.2;omega⟩
  have hcov_of : ∀ w,w=w₁∨w=w₂ → p3 cs u w∧p3 cs w v:=by
    intro w hw;obtain ⟨huw,hne1,hwv,hne2⟩:=(hall w).mpr hw;have h1:=pa cs huw;have h2:=pa cs hwv;have h1' : cs.length u≠cs.length w:=fun heq=>hne1 (p9 cs huw heq);have h2' : cs.length w≠cs.length v:=fun heq=>hne2 (p9 cs hwv heq);exact ⟨⟨huw,by omega⟩,⟨hwv,by omega⟩⟩
  rcases hmem a hua hav with rfl | rfl
  · exact ⟨w₂,hne.symm,hcov_of w₂ (Or.inr rfl)⟩
  · exact ⟨w₁,hne,hcov_of w₁ (Or.inl rfl)⟩
lemma wb {u a b v : W} (hua : p3 cs u a) (hav : p3 cs a v)
    (hub : p3 cs u b) (hbv : p3 cs b v) (hab : a≠b)
    (w : W) (huw : p3 cs u w) (hwv : p3 cs w v) : w=a∨w=b:=by
  have huv : BruhatLE cs u v:=p2 cs hua.1 hav.1;have hlen : cs.length v=cs.length u+2:=by have:=hua.2;have:=hav.2;omega
  obtain ⟨w₁,w₂,_,hall⟩:=wg cs huv hlen;have hmem : ∀ z,p3 cs u z → p3 cs z v → z=w₁∨z=w₂:=fun z huz hzv =>
    (hall z).mp ⟨huz.1,fun h=>by rw [← h] at huz;have:=huz.2;omega,
      hzv.1,fun h=>by rw [h] at hzv;have:=hzv.2;omega⟩
  rcases hmem a hua hav with rfl | rfl <;> rcases hmem b hub hbv with rfl | rfl
  · exact absurd rfl hab
  · exact hmem w huw hwv
  · exact (hmem w huw hwv).symm
  · exact absurd rfl hab
set_option maxHeartbeats 1200000 in
theorem z4 {x y : W} (hxy : BruhatLE cs x y)
    (hlat : HasMeetsAndJoins cs x y) (φ : pm cs hxy) (t : ℝ) :
    (∀ (a b : Interval cs x y) (ha : p3 cs x a.val) (hb : p3 cs x b.val),
      pd cs hxy φ ⟨x,p7 cs x,hxy⟩ a ha < t →
      pd cs hxy φ ⟨x,p7 cs x,hxy⟩ b hb < t →
      Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
        ∃ (hu : p3 cs x u) (hv : p3 cs x v)
          (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
          pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu < t ∧
          pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨v,hv.1,hvy⟩ hv < t) a.val b.val) ∧
    (∀ (a b : Interval cs x y) (ha : p3 cs x a.val) (hb : p3 cs x b.val),
      pd cs hxy φ ⟨x,p7 cs x,hxy⟩ a ha ≤ t →
      pd cs hxy φ ⟨x,p7 cs x,hxy⟩ b hb ≤ t →
      Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
        ∃ (hu : p3 cs x u) (hv : p3 cs x v)
          (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
          pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu ≤ t ∧
          pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨v,hv.1,hvy⟩ hv ≤ t) a.val b.val):=by
  classical
  have hgeneric : ∀ (ψ : pm cs hxy),w7 cs hxy ψ →
      ∀ (a b : Interval cs x y) (ha : p3 cs x a.val) (hb : p3 cs x b.val),
        ∃ a₀ : Interval cs x y,∃ ha₀ : p3 cs x a₀.val,
          Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
            ∃ (hu : p3 cs x u) (hv : p3 cs x v)
              (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
              pd cs hxy ψ ⟨x,p7 cs x,hxy⟩ ⟨v,hv.1,hvy⟩ hv <
              pd cs hxy ψ ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu) a.val a₀.val ∧
          Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
            ∃ (hu : p3 cs x u) (hv : p3 cs x v)
              (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
              pd cs hxy ψ ⟨x,p7 cs x,hxy⟩ ⟨v,hv.1,hvy⟩ hv <
              pd cs hxy ψ ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu) b.val a₀.val:=by
    intro ψ hgen a b ha hb;set n:=cs.length y - cs.length x;have hn_pos : 0 < n:=by
      have h1:=ha.2;have h2:=pa cs a.prop.2;omega
    let chainSlopes : MaxChain cs x y n → Fin n → ℝ:=fun C k =>
      pd cs hxy ψ
        ⟨C.pts k.castSucc,C.mem_interval cs k.castSucc⟩
        ⟨C.pts k.succ,C.mem_interval cs k.succ⟩ (C.cov k)
    let DescentFlip : MaxChain cs x y n → MaxChain cs x y n → Prop:=fun C₁ C₂ =>
      ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
        C₁.pts ⟨k,by omega⟩≠C₂.pts ⟨k,by omega⟩ ∧
        (∀ j : Fin (n+1),j.val≠k → C₁.pts j=C₂.pts j) ∧
        chainSlopes C₁ ⟨k,hkn⟩ < chainSlopes C₁ ⟨k - 1,by omega⟩
    have hdesc_lex : ∀ C₁ C₂,DescentFlip C₁ C₂ →
        ∃ m : Fin n,(∀ j : Fin n,j < m → chainSlopes C₂ j=chainSlopes C₁ j) ∧
          chainSlopes C₂ m < chainSlopes C₁ m:=by
      intro C₁ C₂ ⟨k,hk1,hkn,hne,hsame,hdec⟩;refine ⟨⟨k - 1,by omega⟩,fun j hj=>?_,?_⟩
      · have hj1 : j.castSucc.val≠k:=by simp;have:=Fin.lt_def.mp hj;dsimp at this;omega
        have hj2 : j.succ.val≠k:=by simp;have:=Fin.lt_def.mp hj;dsimp at this;omega
        have hp1:=(hsame j.castSucc hj1).symm;have hp2:=(hsame j.succ hj2).symm;exact qa cs hxy ψ _ _ hp1 hp2
      ·
        let u' : Interval cs x y:=⟨C₁.pts ⟨k - 1,by omega⟩,C₁.mem_interval cs _⟩
        let a' : Interval cs x y:=⟨C₁.pts ⟨k,by omega⟩,C₁.mem_interval cs _⟩
        let b' : Interval cs x y:=⟨C₂.pts ⟨k,by omega⟩,C₂.mem_interval cs _⟩
        let v' : Interval cs x y:=⟨C₁.pts ⟨k+1,by omega⟩,C₁.mem_interval cs _⟩
        have hsame_u : C₂.pts ⟨k - 1,by omega⟩=u'.val:=(hsame ⟨k - 1,by omega⟩ (by simp;omega)).symm
        have hsame_v : C₂.pts ⟨k+1,by omega⟩=v'.val:=(hsame ⟨k+1,by omega⟩ (by simp)).symm
        have hua : p3 cs u'.val a'.val:=by
          have:=C₁.cov ⟨k - 1,by omega⟩
          have h1 : (⟨k - 1,by omega⟩ : Fin n).castSucc=⟨k - 1,by omega⟩:=rfl
          have h2 : (⟨k - 1,by omega⟩ : Fin n).succ=⟨k,by omega⟩:=Fin.ext (by simp;omega)
          rwa [h1,h2] at this
        have hav : p3 cs a'.val v'.val:=by
          have:=C₁.cov ⟨k,hkn⟩;have h1 : (⟨k,hkn⟩ : Fin n).castSucc=⟨k,by omega⟩:=rfl
          have h2 : (⟨k,hkn⟩ : Fin n).succ=⟨k+1,by omega⟩:=Fin.ext (by simp)
          rwa [h1,h2] at this
        have hub : p3 cs u'.val b'.val:=by
          have:=C₂.cov ⟨k - 1,by omega⟩
          have h1 : (⟨k - 1,by omega⟩ : Fin n).castSucc=⟨k - 1,by omega⟩:=rfl
          have h2 : (⟨k - 1,by omega⟩ : Fin n).succ=⟨k,by omega⟩:=Fin.ext (by simp;omega)
          rw [h1,h2,hsame_u] at this;exact this
        have hbv : p3 cs b'.val v'.val:=by
          have:=C₂.cov ⟨k,hkn⟩;have h1 : (⟨k,hkn⟩ : Fin n).castSucc=⟨k,by omega⟩:=rfl
          have h2 : (⟨k,hkn⟩ : Fin n).succ=⟨k+1,by omega⟩:=Fin.ext (by simp)
          rw [h1,h2,hsame_v] at this;exact this
        have hori:=(z3 cs hxy ψ hua hav hub hbv hne).1;have hne_ab : pd cs hxy ψ u' a' hua≠pd cs hxy ψ u' b' hub:=by
          apply hgen u' a' u' b' hua hub;intro heq;have h1 : p0 cs (u'.val⁻¹*a'.val)=p0 cs (u'.val⁻¹*b'.val) :=
            (p1 cs u'.val).injective heq
          obtain ⟨ta,hta,haeq,_⟩:=(pl cs u'.val a'.val).mp hua;obtain ⟨tb,htb,hbeq,_⟩:=(pl cs u'.val b'.val).mp hub;rw [haeq,hbeq,inv_mul_cancel_left,inv_mul_cancel_left] at h1;have htab : ta=tb:=by
            by_contra hne_t;have hlin : (1 : ℝ) • p0 cs ta+(-1 : ℝ) • p0 cs tb=0:=by
              rw [h1];module
            have:=(pq cs hta htb hne_t hlin).1;norm_num at this
          exact hne (show a'.val=b'.val by rw [haeq,hbeq,htab])
        have hdec' : pd cs hxy ψ a' v' hav < pd cs hxy ψ u' a' hua:=by
          have he1 : pd cs hxy ψ a' v' hav=chainSlopes C₁ ⟨k,hkn⟩ :=
            qa cs hxy ψ _ _ rfl (congrArg C₁.pts (Fin.ext (by simp)))
          have he2 : pd cs hxy ψ u' a' hua=chainSlopes C₁ ⟨k - 1,by omega⟩ :=
            qa cs hxy ψ _ _ rfl (congrArg C₁.pts (Fin.ext (by simp;omega)))
          rw [he1,he2];exact hdec
        have hlt_ba : pd cs hxy ψ u' b' hub < pd cs hxy ψ u' a' hua:=by
          rcases lt_or_gt_of_ne hne_ab with hlt | hgt
          · exfalso;linarith [hori.mp hlt]
          · exact hgt
        have hl1 : chainSlopes C₂ ⟨k - 1,by omega⟩=pd cs hxy ψ u' b' hub :=
          qa cs hxy ψ _ _ hsame_u (congrArg C₂.pts (Fin.ext (by simp;omega)))
        have hl2 : chainSlopes C₁ ⟨k - 1,by omega⟩=pd cs hxy ψ u' a' hua :=
          qa cs hxy ψ _ _ rfl (congrArg C₁.pts (Fin.ext (by simp;omega)))
        rw [hl1,hl2];exact hlt_ba
    have hfin_chains : Finite (MaxChain cs x y n):=by
      have : Fintype (Interval cs x y):=(ra cs x y).fintype
      refine Finite.of_injective (fun C : MaxChain cs x y n=>fun j : Fin (n+1) =>
        (⟨C.pts j,C.mem_interval cs j⟩ : Interval cs x y)) ?_
      intro C₁ C₂ h;apply MaxChain.ext;intro j;exact congrArg Subtype.val (congrFun h j)
    let lexLt : MaxChain cs x y n → MaxChain cs x y n → Prop:=fun C₂ C₁ =>
      ∃ m : Fin n,(∀ j : Fin n,j < m → chainSlopes C₂ j=chainSlopes C₁ j) ∧
        chainSlopes C₂ m < chainSlopes C₁ m
    have hlex_irrefl : ∀ C,¬ lexLt C C:=by
      rintro C ⟨m,_,hm⟩;exact lt_irrefl _ hm
    have hlex_trans : ∀ C₃ C₂ C₁,lexLt C₃ C₂ → lexLt C₂ C₁ → lexLt C₃ C₁:=by
      rintro C₃ C₂ C₁ ⟨m₁,h1eq,h1lt⟩ ⟨m₂,h2eq,h2lt⟩;rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · refine ⟨m₁,fun j hj=>(h1eq j hj).trans (h2eq j (lt_trans hj hlt)),?_⟩
        rw [← h2eq m₁ hlt];exact h1lt
      · exact ⟨m₁,fun j hj=>(h1eq j hj).trans (h2eq j hj),lt_trans h1lt h2lt⟩
      · refine ⟨m₂,fun j hj=>(h1eq j (lt_trans hj hgt)).trans (h2eq j hj),?_⟩
        rw [h1eq m₂ hgt];exact h2lt
    have hwf_lex : WellFounded lexLt:=by
      have : Fintype (MaxChain cs x y n):=Fintype.ofFinite _;refine WellFounded.intro (fun C=>?_);have hcard : ∀ (k : ℕ) (C : MaxChain cs x y n),
          (Finset.univ.filter (fun C'=>lexLt C' C)).card ≤ k → Acc lexLt C:=by
        intro k;induction k with
        | zero =>
          intro C h0;refine Acc.intro C (fun C' hlt=>?_);have hmem : C' ∈ Finset.univ.filter (fun C'=>lexLt C' C) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
          have hpos : 0 < (Finset.univ.filter (fun C'=>lexLt C' C)).card :=
            Finset.card_pos.mpr ⟨C',hmem⟩
          omega
        | succ k ih =>
          intro C hle;refine Acc.intro C (fun C' hlt=>ih C' ?_);have hss : Finset.univ.filter (fun C''=>lexLt C'' C') ⊂
              Finset.univ.filter (fun C''=>lexLt C'' C):=by
            rw [Finset.ssubset_iff_subset_ne];refine ⟨fun C'' h=>?_,fun heq=>?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlex_trans C'' C' C (Finset.mem_filter.mp h).2 hlt⟩
            · have hmem : C' ∈ Finset.univ.filter (fun C''=>lexLt C'' C) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
              rw [← heq] at hmem;exact hlex_irrefl C' (Finset.mem_filter.mp hmem).2
          have:=Finset.card_lt_card hss;omega
      exact hcard (Finset.univ.filter (fun C'=>lexLt C' C)).card C (le_refl _)
    have hwf_desc : WellFounded (fun C₂ C₁=>DescentFlip C₁ C₂) :=
      Subrelation.wf (fun h=>hdesc_lex _ _ h) hwf_lex
    have huniq_rank3 : ∀ {u v : W} (huv : BruhatLE cs u v) (hxu : BruhatLE cs x u)
        (hvy : BruhatLE cs v y) (hr3 : cs.length v - cs.length u=3)
        (D₁ D₂ : MaxChain cs u v 3),
        (∀ (k : ℕ) (hk : k+1 < 3),
          pd cs hxy ψ ⟨D₁.pts ⟨k,by omega⟩,p2 cs hxu (D₁.mem_interval cs _).1,
              p2 cs (D₁.mem_interval cs _).2 hvy⟩
            ⟨D₁.pts ⟨k+1,by omega⟩,p2 cs hxu (D₁.mem_interval cs _).1,
              p2 cs (D₁.mem_interval cs _).2 hvy⟩ (D₁.cov ⟨k,by omega⟩) <
          pd cs hxy ψ ⟨D₁.pts ⟨k+1,by omega⟩,p2 cs hxu (D₁.mem_interval cs _).1,
              p2 cs (D₁.mem_interval cs _).2 hvy⟩
            ⟨D₁.pts ⟨k+2,by omega⟩,p2 cs hxu (D₁.mem_interval cs _).1,
              p2 cs (D₁.mem_interval cs _).2 hvy⟩ (D₁.cov ⟨k+1,by omega⟩)) →
        (∀ (k : ℕ) (hk : k+1 < 3),
          pd cs hxy ψ ⟨D₂.pts ⟨k,by omega⟩,p2 cs hxu (D₂.mem_interval cs _).1,
              p2 cs (D₂.mem_interval cs _).2 hvy⟩
            ⟨D₂.pts ⟨k+1,by omega⟩,p2 cs hxu (D₂.mem_interval cs _).1,
              p2 cs (D₂.mem_interval cs _).2 hvy⟩ (D₂.cov ⟨k,by omega⟩) <
          pd cs hxy ψ ⟨D₂.pts ⟨k+1,by omega⟩,p2 cs hxu (D₂.mem_interval cs _).1,
              p2 cs (D₂.mem_interval cs _).2 hvy⟩
            ⟨D₂.pts ⟨k+2,by omega⟩,p2 cs hxu (D₂.mem_interval cs _).1,
              p2 cs (D₂.mem_interval cs _).2 hvy⟩ (D₂.cov ⟨k+1,by omega⟩)) →
        D₁=D₂:=by
      intro u v huv hxu hvy hr3 D₁ D₂ hinc1 hinc2;have hlat_uv : HasMeetsAndJoins cs u v:=qs cs hlat hxu huv hvy;obtain ⟨ζ,hζ⟩:=zc cs huv hlat_uv (by omega) (by omega)
        (qx cs hxy huv hxu hvy ψ)
      have hslope_eq : ∀ (D : MaxChain cs u v 3) (k : Fin 3),
          pd cs hxy ψ
            ⟨D.pts k.castSucc,p2 cs hxu (D.mem_interval cs _).1,
              p2 cs (D.mem_interval cs _).2 hvy⟩
            ⟨D.pts k.succ,p2 cs hxu (D.mem_interval cs _).1,
              p2 cs (D.mem_interval cs _).2 hvy⟩ (D.cov k) =
          p5 ζ (pe cs (D.pts k.castSucc) (D.pts k.succ)):=by
        intro D k;dsimp only [pd,p5]
        rw [← ps cs hxy huv hxu hvy ψ
          ⟨D.pts k.castSucc,D.mem_interval cs _⟩ ⟨D.pts k.succ,D.mem_interval cs _⟩ (D.cov k),
          hζ,qk]
        rfl
      let P4 : Finset ((I →₀ ℝ) × (I →₀ ℝ)) :=
        {(pe cs (D₁.pts 0) (D₁.pts 1),pe cs (D₁.pts 1) (D₁.pts 2)),
         (pe cs (D₁.pts 1) (D₁.pts 2),pe cs (D₁.pts 2) (D₁.pts 3)),
         (pe cs (D₂.pts 0) (D₂.pts 1),pe cs (D₂.pts 1) (D₂.pts 2)),
         (pe cs (D₂.pts 1) (D₂.pts 2),pe cs (D₂.pts 2) (D₂.pts 3))}
      have hP4 : ∀ p ∈ P4,IsPosVec p.1∧IsPosVec p.2∧p5 ζ p.1 < p5 ζ p.2:=by
        intro p hp;simp only [P4,Finset.mem_insert,Finset.mem_singleton] at hp;have hs10 : p5 ζ (pe cs (D₁.pts 0) (D₁.pts 1))=_:=(hslope_eq D₁ 0).symm;have hs11 : p5 ζ (pe cs (D₁.pts 1) (D₁.pts 2))=_:=(hslope_eq D₁ 1).symm;have hs12 : p5 ζ (pe cs (D₁.pts 2) (D₁.pts 3))=_:=(hslope_eq D₁ 2).symm;have hs20 : p5 ζ (pe cs (D₂.pts 0) (D₂.pts 1))=_:=(hslope_eq D₂ 0).symm;have hs21 : p5 ζ (pe cs (D₂.pts 1) (D₂.pts 2))=_:=(hslope_eq D₂ 1).symm;have hs22 : p5 ζ (pe cs (D₂.pts 2) (D₂.pts 3))=_:=(hslope_eq D₂ 2).symm;rcases hp with rfl | rfl | rfl | rfl
        · refine ⟨pu cs (D₁.cov 0),pu cs (D₁.cov 1),?_⟩
          dsimp only;rw [hs10,hs11];exact hinc1 0 (by decide)
        · refine ⟨pu cs (D₁.cov 1),pu cs (D₁.cov 2),?_⟩
          dsimp only;rw [hs11,hs12];exact hinc1 1 (by decide)
        · refine ⟨pu cs (D₂.cov 0),pu cs (D₂.cov 1),?_⟩
          dsimp only;rw [hs20,hs21];exact hinc2 0 (by decide)
        · refine ⟨pu cs (D₂.cov 1),pu cs (D₂.cov 2),?_⟩
          dsimp only;rw [hs21,hs22];exact hinc2 1 (by decide)
      obtain ⟨ζ',hgen',hpres'⟩:=zo cs ζ v P4 hP4;have hinc1' : r2 cs ζ' D₁:=by
        intro k hk;rcases (by omega : k=0∨k=1) with rfl | rfl
        · exact hpres' (pe cs (D₁.pts 0) (D₁.pts 1),pe cs (D₁.pts 1) (D₁.pts 2)) (by simp [P4])
        · exact hpres' (pe cs (D₁.pts 1) (D₁.pts 2),pe cs (D₁.pts 2) (D₁.pts 3)) (by simp [P4])
      have hinc2' : r2 cs ζ' D₂:=by
        intro k hk;rcases (by omega : k=0∨k=1) with rfl | rfl
        · exact hpres' (pe cs (D₂.pts 0) (D₂.pts 1),pe cs (D₂.pts 1) (D₂.pts 2)) (by simp [P4])
        · exact hpres' (pe cs (D₂.pts 1) (D₂.pts 2),pe cs (D₂.pts 2) (D₂.pts 3)) (by simp [P4])
      exact zw cs (cs.length v) rfl huv hr3.symm (le_refl 3)
        hgen' D₁ D₂ hinc1' hinc2'
    have hloc : ∀ C C₁ C₂,DescentFlip C C₁ → DescentFlip C C₂ →
        ∃ D,Relation.ReflTransGen DescentFlip C₁ D∧Relation.ReflTransGen DescentFlip C₂ D:=by
      intro C C₁ C₂ ⟨k₁,hk1_1,hk1_n,hne1,hsame1,hdec1⟩ ⟨k₂,hk2_1,hk2_n,hne2,hsame2,hdec2⟩;by_cases heq_k : k₁=k₂
      ·
        subst heq_k;have hCeq : C₁=C₂:=by
          apply MaxChain.ext;intro j;by_cases hj : j.val=k₁
          · have hj' : j=⟨k₁,by omega⟩:=Fin.ext hj;rw [hj']
            have hcov_u1 : p3 cs (C.pts ⟨k₁ - 1,by omega⟩) (C₁.pts ⟨k₁,by omega⟩):=by
              have:=C₁.cov ⟨k₁ - 1,by omega⟩
              have ha : (⟨k₁ - 1,by omega⟩ : Fin n).castSucc=⟨k₁ - 1,by omega⟩:=rfl
              have hb : (⟨k₁ - 1,by omega⟩ : Fin n).succ=⟨k₁,by omega⟩:=Fin.ext (by simp;omega)
              rw [ha,hb,← hsame1 ⟨k₁ - 1,by omega⟩ (by simp;omega)] at this;exact this
            have hcov_1v : p3 cs (C₁.pts ⟨k₁,by omega⟩) (C.pts ⟨k₁+1,by omega⟩):=by
              have:=C₁.cov ⟨k₁,hk1_n⟩;have ha : (⟨k₁,hk1_n⟩ : Fin n).castSucc=⟨k₁,by omega⟩:=rfl
              have hb : (⟨k₁,hk1_n⟩ : Fin n).succ=⟨k₁+1,by omega⟩:=Fin.ext (by simp)
              rw [ha,hb,← hsame1 ⟨k₁+1,by omega⟩ (by simp)] at this;exact this
            have hcov_u2 : p3 cs (C.pts ⟨k₁ - 1,by omega⟩) (C₂.pts ⟨k₁,by omega⟩):=by
              have:=C₂.cov ⟨k₁ - 1,by omega⟩
              have ha : (⟨k₁ - 1,by omega⟩ : Fin n).castSucc=⟨k₁ - 1,by omega⟩:=rfl
              have hb : (⟨k₁ - 1,by omega⟩ : Fin n).succ=⟨k₁,by omega⟩:=Fin.ext (by simp;omega)
              rw [ha,hb,← hsame2 ⟨k₁ - 1,by omega⟩ (by simp;omega)] at this;exact this
            have hcov_2v : p3 cs (C₂.pts ⟨k₁,by omega⟩) (C.pts ⟨k₁+1,by omega⟩):=by
              have:=C₂.cov ⟨k₁,hk1_n⟩;have ha : (⟨k₁,hk1_n⟩ : Fin n).castSucc=⟨k₁,by omega⟩:=rfl
              have hb : (⟨k₁,hk1_n⟩ : Fin n).succ=⟨k₁+1,by omega⟩:=Fin.ext (by simp)
              rw [ha,hb,← hsame2 ⟨k₁+1,by omega⟩ (by simp)] at this;exact this
            have hcov_uC : p3 cs (C.pts ⟨k₁ - 1,by omega⟩) (C.pts ⟨k₁,by omega⟩):=by
              have:=C.cov ⟨k₁ - 1,by omega⟩
              have ha : (⟨k₁ - 1,by omega⟩ : Fin n).castSucc=⟨k₁ - 1,by omega⟩:=rfl
              have hb : (⟨k₁ - 1,by omega⟩ : Fin n).succ=⟨k₁,by omega⟩:=Fin.ext (by simp;omega)
              rwa [ha,hb] at this
            have hcov_Cv : p3 cs (C.pts ⟨k₁,by omega⟩) (C.pts ⟨k₁+1,by omega⟩):=by
              have:=C.cov ⟨k₁,hk1_n⟩;have ha : (⟨k₁,hk1_n⟩ : Fin n).castSucc=⟨k₁,by omega⟩:=rfl
              have hb : (⟨k₁,hk1_n⟩ : Fin n).succ=⟨k₁+1,by omega⟩:=Fin.ext (by simp)
              rwa [ha,hb] at this
            have h3:=wb cs hcov_uC hcov_Cv hcov_u1 hcov_1v hne1
              (C₂.pts ⟨k₁,by omega⟩) hcov_u2 hcov_2v
            exact (h3.resolve_left hne2.symm).symm
          · exact (hsame1 j hj).symm.trans (hsame2 j hj)
        exact ⟨C₁,Relation.ReflTransGen.refl,hCeq ▸ Relation.ReflTransGen.refl⟩
      · by_cases hadj : k₁+1=k₂∨k₂+1=k₁
        ·
          let m:=min k₁ k₂ - 1
          have hm_bound : m+3 ≤ n:=by omega
          have hk1_in : k₁=m+1∨k₁=m+2:=by omega
          have hk2_in : k₂=m+1∨k₂=m+2:=by omega
          let LocalFlip : MaxChain cs x y n → MaxChain cs x y n → Prop:=fun A B =>
            ∃ (k : ℕ) (hk : k=m+1∨k=m+2),
              A.pts ⟨k,by omega⟩≠B.pts ⟨k,by omega⟩ ∧
              (∀ j : Fin (n+1),j.val≠k → A.pts j=B.pts j) ∧
              chainSlopes A ⟨k,by omega⟩ < chainSlopes A ⟨k - 1,by omega⟩
          have hloc_sub : ∀ A B,LocalFlip A B → DescentFlip A B:=by
            rintro A B ⟨k,hk,hne,hs,hd⟩;exact ⟨k,by omega,by omega,hne,hs,hd⟩
          have hwf_loc : WellFounded (fun B A=>LocalFlip A B) :=
            Subrelation.wf (fun h=>hloc_sub _ _ h) hwf_desc
          have hloc_norm : ∀ A : MaxChain cs x y n,
              ∃ T : MaxChain cs x y n,
                Relation.ReflTransGen LocalFlip A T ∧
                (∀ j : Fin (n+1),j.val≠m+1 → j.val≠m+2 → A.pts j=T.pts j) ∧
                (chainSlopes T ⟨m,by omega⟩ < chainSlopes T ⟨m+1,by omega⟩) ∧
                (chainSlopes T ⟨m+1,by omega⟩ < chainSlopes T ⟨m+2,by omega⟩):=by
            intro A;induction A using hwf_loc.induction with
            | h A ih =>
              have hne_m01 : chainSlopes A ⟨m,by omega⟩≠chainSlopes A ⟨m+1,by omega⟩:=by
                apply hgen _ _ _ _ (A.cov ⟨m,by omega⟩) (A.cov ⟨m+1,by omega⟩)
                have hcov0:=A.cov ⟨m,by omega⟩
                have hcov1:=A.cov ⟨m+1,by omega⟩
                exact rl cs hcov0 hcov1
              have hne_m12 : chainSlopes A ⟨m+1,by omega⟩≠chainSlopes A ⟨m+2,by omega⟩:=by
                apply hgen _ _ _ _ (A.cov ⟨m+1,by omega⟩) (A.cov ⟨m+2,by omega⟩)
                exact rl cs (A.cov ⟨m+1,by omega⟩) (A.cov ⟨m+2,by omega⟩)
              by_cases hd1 : chainSlopes A ⟨m+1,by omega⟩ < chainSlopes A ⟨m,by omega⟩
              ·
                obtain ⟨w',hw'_ne,hcov_a,hcov_b⟩ :=
                  r8 cs (A.cov ⟨m,by omega⟩) (A.cov ⟨m+1,by omega⟩)
                let B : MaxChain cs x y n :=
                  { pts:=fun j=>if j.val=m+1 then w' else A.pts j
                    bot:=by simp [A.bot]
                    top:=by
                      have hne_top : (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)).val≠m+1:=by simp;omega
                      simp [hne_top,A.top]
                    cov:=fun j=>by
                      by_cases hj1 : j.val=m
                      · have ha : j.castSucc.val≠m+1:=by simp;omega
                        have hb : j.succ.val=m+1:=by simp;omega
                        rw [if_neg ha,if_pos hb];have hsub : (⟨m,by omega⟩ : Fin n)=j:=Fin.ext hj1.symm
                        rw [← hsub];exact hcov_a
                      · by_cases hj2 : j.val=m+1
                        · have ha : j.castSucc.val=m+1:=by simp;omega
                          have hb : j.succ.val≠m+1:=by simp;omega
                          rw [if_pos ha,if_neg hb];have hsub : (⟨m+1,by omega⟩ : Fin n)=j:=Fin.ext hj2.symm
                          rw [← hsub];exact hcov_b
                        · have ha : j.castSucc.val≠m+1:=by simp;omega
                          have hb : j.succ.val≠m+1:=by simp;omega
                          rw [if_neg ha,if_neg hb]
                          exact A.cov j }
                have hAB : LocalFlip A B:=by
                  refine ⟨m+1,Or.inl rfl,?_,fun j hj=>by simp [B,hj],hd1⟩
                  simp only [B,↓reduceIte];exact hw'_ne.symm
                obtain ⟨T,hBT,hpres,h1,h2⟩:=ih B hAB;refine ⟨T,Relation.ReflTransGen.head hAB hBT,fun j hj1 hj2=>?_,h1,h2⟩;rw [← hpres j hj1 hj2];simp [B,hj1]
              · by_cases hd2 : chainSlopes A ⟨m+2,by omega⟩ < chainSlopes A ⟨m+1,by omega⟩
                ·
                  obtain ⟨w',hw'_ne,hcov_a,hcov_b⟩ :=
                    r8 cs (A.cov ⟨m+1,by omega⟩) (A.cov ⟨m+2,by omega⟩)
                  let B : MaxChain cs x y n :=
                    { pts:=fun j=>if j.val=m+2 then w' else A.pts j
                      bot:=by simp [A.bot]
                      top:=by
                        have hne_top : (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)).val≠m+2:=by simp;omega
                        simp [hne_top,A.top]
                      cov:=fun j=>by
                        by_cases hj1 : j.val=m+1
                        · have ha : j.castSucc.val≠m+2:=by simp;omega
                          have hb : j.succ.val=m+2:=by simp;omega
                          rw [if_neg ha,if_pos hb];have hsub : (⟨m+1,by omega⟩ : Fin n)=j:=Fin.ext hj1.symm
                          rw [← hsub];exact hcov_a
                        · by_cases hj2 : j.val=m+2
                          · have ha : j.castSucc.val=m+2:=by simp;omega
                            have hb : j.succ.val≠m+2:=by simp;omega
                            rw [if_pos ha,if_neg hb];have hsub : (⟨m+2,by omega⟩ : Fin n)=j:=Fin.ext hj2.symm
                            rw [← hsub];exact hcov_b
                          · have ha : j.castSucc.val≠m+2:=by simp;omega
                            have hb : j.succ.val≠m+2:=by simp;omega
                            rw [if_neg ha,if_neg hb]
                            exact A.cov j }
                  have hAB : LocalFlip A B:=by
                    refine ⟨m+2,Or.inr rfl,?_,fun j hj=>by simp [B,hj],hd2⟩
                    simp only [B,↓reduceIte];exact hw'_ne.symm
                  obtain ⟨T,hBT,hpres,h1,h2⟩:=ih B hAB;refine ⟨T,Relation.ReflTransGen.head hAB hBT,fun j hj1 hj2=>?_,h1,h2⟩;rw [← hpres j hj1 hj2];simp [B,hj2]
                · exact ⟨A,Relation.ReflTransGen.refl,fun _ _ _=>rfl,
                    lt_of_le_of_ne (not_lt.mp hd1) hne_m01,
                    lt_of_le_of_ne (not_lt.mp hd2) hne_m12⟩
          obtain ⟨T₁,h1T,hpres1,ht1_01,ht1_12⟩:=hloc_norm C₁;obtain ⟨T₂,h2T,hpres2,ht2_01,ht2_12⟩:=hloc_norm C₂;have hT_out : ∀ j : Fin (n+1),j.val≠m+1 → j.val≠m+2 → T₁.pts j=C.pts j∧T₂.pts j=C.pts j:=by
            intro j hj1 hj2
            exact ⟨(hpres1 j hj1 hj2).symm.trans (hsame1 j (by omega)).symm,
              (hpres2 j hj1 hj2).symm.trans (hsame2 j (by omega)).symm⟩
          have hsub_u : T₁.pts ⟨m,by omega⟩=C.pts ⟨m,by omega⟩:=(hT_out ⟨m,by omega⟩ (by simp) (by simp)).1
          have hsub_v : T₁.pts ⟨m+3,by omega⟩=C.pts ⟨m+3,by omega⟩:=(hT_out ⟨m+3,by omega⟩ (by simp) (by simp)).1
          have hsub_u2 : T₂.pts ⟨m,by omega⟩=C.pts ⟨m,by omega⟩:=(hT_out ⟨m,by omega⟩ (by simp) (by simp)).2
          have hsub_v2 : T₂.pts ⟨m+3,by omega⟩=C.pts ⟨m+3,by omega⟩:=(hT_out ⟨m+3,by omega⟩ (by simp) (by simp)).2
          let D₁ : MaxChain cs (C.pts ⟨m,by omega⟩) (C.pts ⟨m+3,by omega⟩) 3 :=
            { pts:=fun j=>T₁.pts ⟨m+j.val,by omega⟩
              bot:=by simp [hsub_u]
              top:=by simp [hsub_v]
              cov:=fun k=>T₁.cov ⟨m+k.val,by omega⟩ }
          let D₂ : MaxChain cs (C.pts ⟨m,by omega⟩) (C.pts ⟨m+3,by omega⟩) 3 :=
            { pts:=fun j=>T₂.pts ⟨m+j.val,by omega⟩
              bot:=by simp [hsub_u2]
              top:=by simp [hsub_v2]
              cov:=fun k=>T₂.cov ⟨m+k.val,by omega⟩ }
          have huv : BruhatLE cs (C.pts ⟨m,by omega⟩) (C.pts ⟨m+3,by omega⟩):=by
            have:=(D₁.mem_interval cs ⟨3,by omega⟩).1
            rwa [D₁.top] at this
          have hr3 : cs.length (C.pts ⟨m+3,by omega⟩) - cs.length (C.pts ⟨m,by omega⟩)=3:=by
            have h1:=C.length_pts cs ⟨m,by omega⟩
            have h2:=C.length_pts cs ⟨m+3,by omega⟩
            simp at h1 h2;omega
          have hD_eq : D₁=D₂:=huniq_rank3 huv (C.mem_interval cs _).1 (C.mem_interval cs _).2 hr3 D₁ D₂
            (fun k hk=>by
              rcases (by omega : k=0∨k=1) with rfl | rfl
              · exact ht1_01
              · exact ht1_12)
            (fun k hk=>by
              rcases (by omega : k=0∨k=1) with rfl | rfl
              · exact ht2_01
              · exact ht2_12)
          have hT_eq : T₁=T₂:=by
            apply MaxChain.ext;intro j;by_cases hj1 : j.val=m+1
            · have:=congrArg (fun D : MaxChain cs _ _ 3=>D.pts 1) hD_eq
              have hj' : j=⟨m+1,by omega⟩:=Fin.ext hj1;rw [hj'];exact this
            · by_cases hj2 : j.val=m+2
              · have:=congrArg (fun D : MaxChain cs _ _ 3=>D.pts 2) hD_eq
                have hj' : j=⟨m+2,by omega⟩:=Fin.ext hj2;rw [hj'];exact this
              · exact (hT_out j hj1 hj2).1.trans (hT_out j hj1 hj2).2.symm
          have hmono : ∀ {A B},Relation.ReflTransGen LocalFlip A B →
              Relation.ReflTransGen DescentFlip A B :=
            fun h=>h.trans_induction_on (fun _=>.refl) (fun h=>.single (hloc_sub _ _ h))
              (fun _ _ ih1 ih2=>ih1.trans ih2)
          exact ⟨T₁,hmono h1T,hT_eq ▸ hmono h2T⟩
        ·
          have hsep : k₁+1 < k₂∨k₂+1 < k₁:=by omega
          let D : MaxChain cs x y n :=
            { pts:=fun j=>if j.val=k₁ then C₁.pts j else if j.val=k₂ then C₂.pts j else C.pts j
              bot:=by
                have h1 : (0 : Fin (n+1)).val≠k₁:=by simp;omega
                have h2 : (0 : Fin (n+1)).val≠k₂:=by simp;omega
                rw [if_neg h1,if_neg h2,C.bot]
              top:=by
                have h1 : (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)).val≠k₁:=by simp;omega
                have h2 : (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)).val≠k₂:=by simp;omega
                rw [if_neg h1,if_neg h2,C.top]
              cov:=fun j=>by
                by_cases h1 : j.val=k₁ - 1
                · have ha : j.castSucc.val≠k₁:=by simp;omega
                  have hb : j.castSucc.val≠k₂:=by simp;omega
                  have hc : j.succ.val=k₁:=by simp;omega
                  rw [if_neg ha,if_neg hb,if_pos hc,hsame1 j.castSucc ha];exact C₁.cov j
                · by_cases h2 : j.val=k₁
                  · have ha : j.castSucc.val=k₁:=by simp;omega
                    have hb : j.succ.val≠k₁:=by simp;omega
                    have hc : j.succ.val≠k₂:=by simp;omega
                    rw [if_pos ha,if_neg hb,if_neg hc,hsame1 j.succ hb];exact C₁.cov j
                  · by_cases h3 : j.val=k₂ - 1
                    · have ha : j.castSucc.val≠k₁:=by simp;omega
                      have hb : j.castSucc.val≠k₂:=by simp;omega
                      have hc : j.succ.val≠k₁:=by simp;omega
                      have hd : j.succ.val=k₂:=by simp;omega
                      rw [if_neg ha,if_neg hb,if_neg hc,if_pos hd,hsame2 j.castSucc hb];exact C₂.cov j
                    · by_cases h4 : j.val=k₂
                      · have ha : j.castSucc.val≠k₁:=by simp;omega
                        have hb : j.castSucc.val=k₂:=by simp;omega
                        have hc : j.succ.val≠k₁:=by simp;omega
                        have hd : j.succ.val≠k₂:=by simp;omega
                        rw [if_neg ha,if_pos hb,if_neg hc,if_neg hd,hsame2 j.succ hd];exact C₂.cov j
                      · have ha : j.castSucc.val≠k₁:=by simp;omega
                        have hb : j.castSucc.val≠k₂:=by simp;omega
                        have hc : j.succ.val≠k₁:=by simp;omega
                        have hd : j.succ.val≠k₂:=by simp;omega
                        rw [if_neg ha,if_neg hb,if_neg hc,if_neg hd]
                        exact C.cov j }
          have hC1D : DescentFlip C₁ D:=by
            refine ⟨k₂,hk2_1,hk2_n,?_,fun j hj=>?_,?_⟩
            · dsimp only [D]
              rw [if_neg (show k₂≠k₁ by omega),if_pos rfl,← hsame1 ⟨k₂,by omega⟩ (by simp;omega)]
              exact hne2
            · by_cases hj1 : j.val=k₁
              · simp [D,hj1]
              · simp [D,hj1,hj,hsame1 j hj1]
            · have heq_e1 : chainSlopes C₁ ⟨k₂ - 1,by omega⟩=chainSlopes C ⟨k₂ - 1,by omega⟩ :=
                qa cs hxy ψ _ _
                  (hsame1 (⟨k₂ - 1,by omega⟩ : Fin n).castSucc (by simp;omega)).symm
                  (hsame1 (⟨k₂ - 1,by omega⟩ : Fin n).succ (by simp;omega)).symm
              have heq_e2 : chainSlopes C₁ ⟨k₂,hk2_n⟩=chainSlopes C ⟨k₂,hk2_n⟩ :=
                qa cs hxy ψ _ _
                  (hsame1 (⟨k₂,hk2_n⟩ : Fin n).castSucc (by simp;omega)).symm
                  (hsame1 (⟨k₂,hk2_n⟩ : Fin n).succ (by simp;omega)).symm
              rw [heq_e1,heq_e2];exact hdec2
          have hC2D : DescentFlip C₂ D:=by
            refine ⟨k₁,hk1_1,hk1_n,?_,fun j hj=>?_,?_⟩
            · simp only [D,↓reduceIte]
              rw [← hsame2 ⟨k₁,by omega⟩ (by simp;omega)];exact hne1
            · by_cases hj2 : j.val=k₂
              · dsimp only [D];rw [if_neg hj,if_pos hj2]
              · simp [D,hj,hj2,hsame2 j hj2]
            · have heq_e1 : chainSlopes C₂ ⟨k₁ - 1,by omega⟩=chainSlopes C ⟨k₁ - 1,by omega⟩ :=
                qa cs hxy ψ _ _
                  (hsame2 (⟨k₁ - 1,by omega⟩ : Fin n).castSucc (by simp;omega)).symm
                  (hsame2 (⟨k₁ - 1,by omega⟩ : Fin n).succ (by simp;omega)).symm
              have heq_e2 : chainSlopes C₂ ⟨k₁,hk1_n⟩=chainSlopes C ⟨k₁,hk1_n⟩ :=
                qa cs hxy ψ _ _
                  (hsame2 (⟨k₁,hk1_n⟩ : Fin n).castSucc (by simp;omega)).symm
                  (hsame2 (⟨k₁,hk1_n⟩ : Fin n).succ (by simp;omega)).symm
              rw [heq_e1,heq_e2];exact hdec1
          exact ⟨D,Relation.ReflTransGen.single hC1D,Relation.ReflTransGen.single hC2D⟩
    obtain ⟨hnew_ex,_,hnew_eqv⟩:=j4 hwf_desc hloc;have hdiam_to_eqv : ∀ C₁ C₂ : MaxChain cs x y n,q7 cs C₁ C₂ →
        Relation.EqvGen DescentFlip C₁ C₂:=by
      intro C₁ C₂ ⟨kFin,hsameFin⟩;by_cases hCeq : C₁.pts kFin=C₂.pts kFin
      · have hEq : C₁=C₂:=by
          apply MaxChain.ext;intro j;by_cases hjk : j=kFin
          · subst hjk;exact hCeq
          · exact hsameFin j hjk
        rw [hEq];exact Relation.EqvGen.refl _
      let k:=kFin.val
      have hk0 : k≠0:=by
        intro h0;apply hCeq;have hk' : kFin=0:=Fin.ext h0;rw [hk',C₁.bot,C₂.bot]
      have hkn_ne : k≠n:=by
        intro hn;apply hCeq;have hk' : kFin=⟨n,Nat.lt_succ_self n⟩:=Fin.ext hn;rw [hk',C₁.top,C₂.top]
      have hk1 : 1 ≤ k:=by omega
      have hkn : k < n:=by have:=kFin.isLt;omega
      have hne : C₁.pts ⟨k,by omega⟩≠C₂.pts ⟨k,by omega⟩:=hCeq
      have hsame : ∀ j : Fin (n+1),j.val≠k → C₁.pts j=C₂.pts j :=
        fun j hj=>hsameFin j (fun heq=>hj (congrArg Fin.val heq))
      have hne_s : chainSlopes C₁ ⟨k - 1,by omega⟩≠chainSlopes C₁ ⟨k,hkn⟩:=by
        apply hgen _ _ _ _ (C₁.cov ⟨k - 1,by omega⟩) (C₁.cov ⟨k,hkn⟩)
        have hcov1:=C₁.cov ⟨k - 1,by omega⟩
        have hcov2:=C₁.cov ⟨k,hkn⟩;have hmid : (⟨k - 1,by omega⟩ : Fin n).succ=(⟨k,hkn⟩ : Fin n).castSucc :=
          Fin.ext (by simp;omega)
        rw [hmid] at hcov1;dsimp only;rw [hmid];exact rl cs hcov1 hcov2
      rcases lt_or_gt_of_ne hne_s with hinc | hdec
      ·
        have hdec2 : chainSlopes C₂ ⟨k,hkn⟩ < chainSlopes C₂ ⟨k - 1,by omega⟩:=by
          let u' : Interval cs x y:=⟨C₁.pts ⟨k - 1,by omega⟩,C₁.mem_interval cs _⟩
          let a' : Interval cs x y:=⟨C₁.pts ⟨k,by omega⟩,C₁.mem_interval cs _⟩
          let b' : Interval cs x y:=⟨C₂.pts ⟨k,by omega⟩,C₂.mem_interval cs _⟩
          let v' : Interval cs x y:=⟨C₁.pts ⟨k+1,by omega⟩,C₁.mem_interval cs _⟩
          have hsu : C₂.pts ⟨k - 1,by omega⟩=u'.val:=(hsame ⟨k - 1,by omega⟩ (by simp;omega)).symm
          have hsv : C₂.pts ⟨k+1,by omega⟩=v'.val:=(hsame ⟨k+1,by omega⟩ (by simp)).symm
          have hua : p3 cs u'.val a'.val:=by
            have:=C₁.cov ⟨k - 1,by omega⟩
            have h1 : (⟨k - 1,by omega⟩ : Fin n).castSucc=⟨k - 1,by omega⟩:=rfl
            have h2 : (⟨k - 1,by omega⟩ : Fin n).succ=⟨k,by omega⟩:=Fin.ext (by simp;omega)
            rwa [h1,h2] at this
          have hav : p3 cs a'.val v'.val:=by
            have:=C₁.cov ⟨k,hkn⟩;have h1 : (⟨k,hkn⟩ : Fin n).castSucc=⟨k,by omega⟩:=rfl
            have h2 : (⟨k,hkn⟩ : Fin n).succ=⟨k+1,by omega⟩:=Fin.ext (by simp)
            rwa [h1,h2] at this
          have hub : p3 cs u'.val b'.val:=by
            have:=C₂.cov ⟨k - 1,by omega⟩
            have h1 : (⟨k - 1,by omega⟩ : Fin n).castSucc=⟨k - 1,by omega⟩:=rfl
            have h2 : (⟨k - 1,by omega⟩ : Fin n).succ=⟨k,by omega⟩:=Fin.ext (by simp;omega)
            rw [h1,h2,hsu] at this;exact this
          have hbv : p3 cs b'.val v'.val:=by
            have:=C₂.cov ⟨k,hkn⟩;have h1 : (⟨k,hkn⟩ : Fin n).castSucc=⟨k,by omega⟩:=rfl
            have h2 : (⟨k,hkn⟩ : Fin n).succ=⟨k+1,by omega⟩:=Fin.ext (by simp)
            rw [h1,h2,hsv] at this;exact this
          have hori:=z3 cs hxy ψ hua hav hub hbv hne;have hinc' : pd cs hxy ψ u' a' hua < pd cs hxy ψ a' v' hav:=by
            have he1 : pd cs hxy ψ u' a' hua=chainSlopes C₁ ⟨k - 1,by omega⟩ :=
              qa cs hxy ψ _ _ rfl (congrArg C₁.pts (Fin.ext (by simp;omega)))
            have he2 : pd cs hxy ψ a' v' hav=chainSlopes C₁ ⟨k,hkn⟩ :=
              qa cs hxy ψ _ _ rfl (congrArg C₁.pts (Fin.ext (by simp)))
            rw [he1,he2];exact hinc
          have hlt_ab : pd cs hxy ψ u' a' hua < pd cs hxy ψ u' b' hub:=hori.1.mpr hinc';have hne_2 : pd cs hxy ψ u' b' hub≠pd cs hxy ψ b' v' hbv :=
            hgen u' b' b' v' hub hbv (rl cs hub hbv)
          have hdec_2 : pd cs hxy ψ b' v' hbv < pd cs hxy ψ u' b' hub:=by
            rcases lt_or_gt_of_ne hne_2 with hlt | hgt
            · exfalso;linarith [hori.2.mpr hlt]
            · exact hgt
          have hl1 : chainSlopes C₂ ⟨k,hkn⟩=pd cs hxy ψ b' v' hbv :=
            qa cs hxy ψ _ _ rfl (by convert hsv using 2;exact Fin.ext (by simp))
          have hl2 : chainSlopes C₂ ⟨k - 1,by omega⟩=pd cs hxy ψ u' b' hub :=
            qa cs hxy ψ _ _ hsu (congrArg C₂.pts (Fin.ext (by simp;omega)))
          rw [hl1,hl2];exact hdec_2
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨k,hk1,hkn,hne.symm,fun j hj=>(hsame j hj).symm,hdec2⟩)
      · exact Relation.EqvGen.rel _ _ ⟨k,hk1,hkn,hne,hsame,hdec⟩
    have hna : cs.length y - cs.length a.val=n - 1:=by
      have:=ha.2;have:=pa cs a.prop.2;omega
    have hnb : cs.length y - cs.length b.val=n - 1:=by
      have:=hb.2;have:=pa cs b.prop.2;omega
    obtain ⟨Ca_tail⟩:=q4 cs a.prop.2;obtain ⟨Cb_tail⟩:=q4 cs b.prop.2
    let Ca : MaxChain cs x y n :=
      { pts:=fun j=>if hj : j.val=0 then x else Ca_tail.pts ⟨j.val - 1,by omega⟩
        bot:=by simp
        top:=by
          have hne0 : (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)).val≠0:=by simp;omega
          simp only [hne0,↓reduceDIte];have heq : (⟨n - 1,by omega⟩ : Fin (cs.length y - cs.length a.val+1)) =
              ⟨cs.length y - cs.length a.val,Nat.lt_succ_self _⟩:=Fin.ext (by simp;omega)
          rw [heq];exact Ca_tail.top
        cov:=fun k=>by
          by_cases hk0 : k.val=0
          · simp only [Fin.val_castSucc,hk0,↓reduceDIte,Fin.val_succ,Nat.add_eq_zero_iff,
              one_ne_zero,and_false,Nat.add_sub_cancel]
            have h0 : (⟨0,by omega⟩ : Fin (cs.length y - cs.length a.val+1))=0:=rfl
            rw [h0,Ca_tail.bot];exact ha
          · simp only [Fin.val_castSucc,hk0,↓reduceDIte,Fin.val_succ,Nat.add_eq_zero_iff,
              one_ne_zero,and_false]
            have hc:=Ca_tail.cov ⟨k.val - 1,by omega⟩
            have h1 : (⟨k.val - 1,by omega⟩ : Fin (cs.length y - cs.length a.val)).castSucc =
                ⟨k.val - 1,by omega⟩:=rfl
            have h2 : (⟨k.val - 1,by omega⟩ : Fin (cs.length y - cs.length a.val)).succ =
                ⟨k.val+1 - 1,by omega⟩:=Fin.ext (by simp;omega)
            rwa [h1,h2] at hc }
    let Cb : MaxChain cs x y n :=
      { pts:=fun j=>if hj : j.val=0 then x else Cb_tail.pts ⟨j.val - 1,by omega⟩
        bot:=by simp
        top:=by
          have hne0 : (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)).val≠0:=by simp;omega
          simp only [hne0,↓reduceDIte];have heq : (⟨n - 1,by omega⟩ : Fin (cs.length y - cs.length b.val+1)) =
              ⟨cs.length y - cs.length b.val,Nat.lt_succ_self _⟩:=Fin.ext (by simp;omega)
          rw [heq];exact Cb_tail.top
        cov:=fun k=>by
          by_cases hk0 : k.val=0
          · simp only [Fin.val_castSucc,hk0,↓reduceDIte,Fin.val_succ,Nat.add_eq_zero_iff,
              one_ne_zero,and_false,Nat.add_sub_cancel]
            have h0 : (⟨0,by omega⟩ : Fin (cs.length y - cs.length b.val+1))=0:=rfl
            rw [h0,Cb_tail.bot];exact hb
          · simp only [Fin.val_castSucc,hk0,↓reduceDIte,Fin.val_succ,Nat.add_eq_zero_iff,
              one_ne_zero,and_false]
            have hc:=Cb_tail.cov ⟨k.val - 1,by omega⟩
            have h1 : (⟨k.val - 1,by omega⟩ : Fin (cs.length y - cs.length b.val)).castSucc =
                ⟨k.val - 1,by omega⟩:=rfl
            have h2 : (⟨k.val - 1,by omega⟩ : Fin (cs.length y - cs.length b.val)).succ =
                ⟨k.val+1 - 1,by omega⟩:=Fin.ext (by simp;omega)
            rwa [h1,h2] at hc }
    obtain ⟨Ta,hCaTa,hTa_nf⟩:=hnew_ex Ca;obtain ⟨Tb,hCbTb,hTb_nf⟩:=hnew_ex Cb;have hconn:=zb cs Ca Cb;have hconn_eqv : ∀ {A B : MaxChain cs x y n},Relation.ReflTransGen (q7 cs) A B →
        Relation.EqvGen DescentFlip A B :=
      fun h=>h.trans_induction_on (fun _=>.refl _) (fun hs=>hdiam_to_eqv _ _ hs)
        (fun _ _ i1 i2=>i1.trans _ _ _ i2)
    have heqv_ab : Relation.EqvGen DescentFlip Ca Cb:=hconn_eqv hconn;have hT_eq : Ta=Tb:=hnew_eqv Ca Cb Ta Tb heqv_ab hCaTa hTa_nf hCbTb hTb_nf;have hpath : ∀ C₁ C₂ : MaxChain cs x y n,Relation.ReflTransGen DescentFlip C₁ C₂ →
        Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
          ∃ (hu : p3 cs x u) (hv : p3 cs x v)
            (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
            pd cs hxy ψ ⟨x,p7 cs x,hxy⟩ ⟨v,hv.1,hvy⟩ hv <
            pd cs hxy ψ ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu)
          (C₁.pts ⟨1,by omega⟩) (C₂.pts ⟨1,by omega⟩):=by
      intro C₁ C₂ hrt
      induction hrt with
      | refl=>exact Relation.ReflTransGen.refl
      | @tail D₁ D₂ _ hstep ih =>
        obtain ⟨k,hk1,hkn,hne,hsame,hdec⟩:=hstep;by_cases hk : k=1
        · subst hk
          have hcov1 : p3 cs x (D₁.pts ⟨1,by omega⟩):=by
            have:=D₁.cov ⟨0,by omega⟩;rw [show (⟨0,by omega⟩ : Fin n).castSucc=0 from rfl,D₁.bot] at this;exact this
          have hcov2 : p3 cs x (D₂.pts ⟨1,by omega⟩):=by
            have:=D₂.cov ⟨0,by omega⟩;rw [show (⟨0,by omega⟩ : Fin n).castSucc=0 from rfl,D₂.bot] at this;exact this
          have hcov1z : p3 cs (D₁.pts ⟨1,by omega⟩) (D₁.pts ⟨2,by omega⟩):=D₁.cov ⟨1,hkn⟩
          have hcov2z : p3 cs (D₂.pts ⟨1,by omega⟩) (D₁.pts ⟨2,by omega⟩):=by
            have:=D₂.cov ⟨1,hkn⟩;have h2:=(hsame ⟨2,by omega⟩ (by simp)).symm
            have hs : (⟨1,hkn⟩ : Fin n).succ=⟨2,by omega⟩:=Fin.ext (by simp)
            rw [hs,h2] at this;exact this
          have hadj : r7 cs x y (D₁.pts ⟨1,by omega⟩) (D₂.pts ⟨1,by omega⟩) :=
            ⟨hcov1,(D₁.mem_interval cs _).2,hcov2,(D₂.mem_interval cs _).2,hne,
              D₁.pts ⟨2,by omega⟩,hcov1z,hcov2z,(D₁.mem_interval cs _).2⟩
          obtain ⟨m,hmeq,hmlt⟩:=hdesc_lex D₁ D₂ ⟨1,hk1,hkn,hne,hsame,hdec⟩;have hm0 : m=⟨0,by omega⟩:=by
            by_contra hm_ne;have h0lt : (⟨0,by omega⟩ : Fin n) < m:=by
              rw [Fin.lt_def];dsimp;exact Nat.pos_of_ne_zero (fun h0=>hm_ne (Fin.ext h0))
            have heq0:=hmeq ⟨0,by omega⟩ h0lt
            have hne_lr : pe cs (D₂.pts ⟨0,by omega⟩) (D₂.pts ⟨1,by omega⟩) ≠
                pe cs (D₁.pts ⟨0,by omega⟩) (D₁.pts ⟨1,by omega⟩):=by
              rw [show D₂.pts ⟨0,by omega⟩=x from D₂.bot,show D₁.pts ⟨0,by omega⟩=x from D₁.bot]
              intro heq_r;have h1:=(p1 cs x).injective heq_r;obtain ⟨t₁,ht₁,he1,_⟩:=(pl cs x _).mp hcov1;obtain ⟨t₂,ht₂,he2,_⟩:=(pl cs x _).mp hcov2;rw [he1,he2,inv_mul_cancel_left,inv_mul_cancel_left] at h1;have ht12 : t₂=t₁:=by
                by_contra hnt;have hlin : (1 : ℝ) • p0 cs t₂+(-1 : ℝ) • p0 cs t₁=0:=by rw [h1];module
                have:=(pq cs ht₂ ht₁ hnt hlin).1;norm_num at this
              exact hne (by rw [he1,he2,ht12])
            exact hgen _ _ _ _ (D₂.cov ⟨0,by omega⟩) (D₁.cov ⟨0,by omega⟩) hne_lr heq0
          rw [hm0] at hmlt;have hlt_a : pd cs hxy ψ ⟨x,p7 cs x,hxy⟩
              ⟨D₂.pts ⟨1,by omega⟩,hcov2.1,(D₂.mem_interval cs _).2⟩ hcov2 <
              pd cs hxy ψ ⟨x,p7 cs x,hxy⟩
              ⟨D₁.pts ⟨1,by omega⟩,hcov1.1,(D₁.mem_interval cs _).2⟩ hcov1:=by
            have he2 : pd cs hxy ψ ⟨x,p7 cs x,hxy⟩
                ⟨D₂.pts ⟨1,by omega⟩,hcov2.1,(D₂.mem_interval cs _).2⟩ hcov2 =
                chainSlopes D₂ ⟨0,by omega⟩ :=
              qa cs hxy ψ _ _ D₂.bot.symm (congrArg D₂.pts (Fin.ext (by simp)))
            have he1 : pd cs hxy ψ ⟨x,p7 cs x,hxy⟩
                ⟨D₁.pts ⟨1,by omega⟩,hcov1.1,(D₁.mem_interval cs _).2⟩ hcov1 =
                chainSlopes D₁ ⟨0,by omega⟩ :=
              qa cs hxy ψ _ _ D₁.bot.symm (congrArg D₁.pts (Fin.ext (by simp)))
            rw [he2,he1];exact hmlt
          exact ih.tail ⟨hadj,hcov1,hcov2,(D₁.mem_interval cs _).2,(D₂.mem_interval cs _).2,hlt_a⟩
        · rw [← hsame ⟨1,by omega⟩ (by simp;omega)];exact ih
    have hCa1 : Ca.pts ⟨1,by omega⟩=a.val:=by
      simp only [Ca,Nat.one_ne_zero,↓reduceDIte,Nat.sub_self];exact Ca_tail.bot
    have hCb1 : Cb.pts ⟨1,by omega⟩=b.val:=by
      simp only [Cb,Nat.one_ne_zero,↓reduceDIte,Nat.sub_self];exact Cb_tail.bot
    have hTa1_cov : p3 cs x (Ta.pts ⟨1,by omega⟩):=by
      have:=Ta.cov ⟨0,by omega⟩;rw [show (⟨0,by omega⟩ : Fin n).castSucc=0 from rfl,Ta.bot] at this;exact this
    refine ⟨⟨Ta.pts ⟨1,by omega⟩,Ta.mem_interval cs _⟩,hTa1_cov,?_,?_⟩
    · rw [← hCa1];exact hpath Ca Ta hCaTa
    · rw [← hCb1,hT_eq];exact hpath Cb Tb hCbTb
  have hmain : ∀ (strict : Bool),
      ∀ (a b : Interval cs x y) (ha : p3 cs x a.val) (hb : p3 cs x b.val),
        (if strict then pd cs hxy φ ⟨x,p7 cs x,hxy⟩ a ha < t
         else pd cs hxy φ ⟨x,p7 cs x,hxy⟩ a ha ≤ t) →
        (if strict then pd cs hxy φ ⟨x,p7 cs x,hxy⟩ b hb < t
         else pd cs hxy φ ⟨x,p7 cs x,hxy⟩ b hb ≤ t) →
        Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
          ∃ (hu : p3 cs x u) (hv : p3 cs x v)
            (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
            (if strict then pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu < t
             else pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu ≤ t) ∧
            (if strict then pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨v,hv.1,hvy⟩ hv < t
             else pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨v,hv.1,hvy⟩ hv ≤ t)) a.val b.val:=by
    intro strict a b ha hb ha_sel hb_sel;have : Fintype (Interval cs x y):=(ra cs x y).fintype
    let x0 : Interval cs x y:=⟨x,p7 cs x,hxy⟩
    let Sel (z : Interval cs x y) (hz : p3 cs x z.val) : Prop :=
      if strict then pd cs hxy φ x0 z hz < t else pd cs hxy φ x0 z hz ≤ t
    let P : Finset ((Interval cs x y × Interval cs x y) × (Interval cs x y × Interval cs x y)) :=
      Finset.univ.filter (fun p=>p.1.1=x0∧p.2.1=x0 ∧
        ∃ (h1 : p3 cs x p.1.2.val) (h2 : p3 cs x p.2.2.val),
          Sel p.1.2 h1∧¬ Sel p.2.2 h2)
    have hP : ∀ p ∈ P,∃ (h1 : p3 cs p.1.1.val p.1.2.val) (h2 : p3 cs p.2.1.val p.2.2.val),
        pd cs hxy φ p.1.1 p.1.2 h1 < pd cs hxy φ p.2.1 p.2.2 h2:=by
      intro p hp;obtain ⟨_,hp1,hp2,h1,h2,hs1,hns2⟩:=Finset.mem_filter.mp hp;rw [hp1,hp2];refine ⟨h1,h2,?_⟩;cases strict <;> simp only [Sel,Bool.false_eq_true,↓reduceIte] at hs1 hns2 <;> linarith
    obtain ⟨ψ,hgen_ψ,hpres_ψ⟩:=zl cs hxy φ P hP;obtain ⟨a₀,ha₀,hpa,hpb⟩:=hgeneric ψ hgen_ψ a b ha hb;have hstay : ∀ u v : W,
        Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
          ∃ (hu : p3 cs x u) (hv : p3 cs x v)
            (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
            pd cs hxy ψ x0 ⟨v,hv.1,hvy⟩ hv <
            pd cs hxy ψ x0 ⟨u,hu.1,huy⟩ hu) u v →
        (∃ (hu : p3 cs x u) (huy : BruhatLE cs u y),Sel ⟨u,hu.1,huy⟩ hu) →
        Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
          ∃ (hu : p3 cs x u) (hv : p3 cs x v)
            (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
            Sel ⟨u,hu.1,huy⟩ hu∧Sel ⟨v,hv.1,hvy⟩ hv) u v ∧
        (∃ (hv : p3 cs x v) (hvy : BruhatLE cs v y),Sel ⟨v,hv.1,hvy⟩ hv):=by
      intro u v hrt
      induction hrt with
      | refl=>intro hu;exact ⟨Relation.ReflTransGen.refl,hu⟩
      | @tail w z _ hstep ih =>
        intro hu;obtain ⟨hpath_w,hw_cov,hw_y,hw_sel⟩:=ih hu;obtain ⟨hadj,hw_cov',hz_cov,hw_y',hz_y,hlt_ψ⟩:=hstep;have hz_sel : Sel ⟨z,hz_cov.1,hz_y⟩ hz_cov:=by
          by_contra hns;have hmem : ((x0,⟨w,hw_cov.1,hw_y⟩),(x0,⟨z,hz_cov.1,hz_y⟩)) ∈ P :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl,hw_cov,hz_cov,hw_sel,hns⟩
          have hlt_opp:=hpres_ψ _ hmem hw_cov hz_cov;linarith
        exact ⟨hpath_w.tail ⟨hadj,hw_cov,hz_cov,hw_y,hz_y,hw_sel,hz_sel⟩,hz_cov,hz_y,hz_sel⟩
    have hpath_a:=(hstay a.val a₀.val hpa ⟨ha,a.prop.2,ha_sel⟩).1;have hpath_b:=(hstay b.val a₀.val hpb ⟨hb,b.prop.2,hb_sel⟩).1;have hsymm : ∀ u v,
        (r7 cs x y u v∧∃ (hu : p3 cs x u) (hv : p3 cs x v)
          (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
          Sel ⟨u,hu.1,huy⟩ hu∧Sel ⟨v,hv.1,hvy⟩ hv) →
        (r7 cs x y v u∧∃ (hv : p3 cs x v) (hu : p3 cs x u)
          (hvy : BruhatLE cs v y) (huy : BruhatLE cs u y),
          Sel ⟨v,hv.1,hvy⟩ hv∧Sel ⟨u,hu.1,huy⟩ hu):=by
      rintro u v ⟨⟨h1,h2,h3,h4,hne,z,hz1,hz2,hzy⟩,hu,hv,huy,hvy,hsu,hsv⟩;exact ⟨⟨h3,h4,h1,h2,hne.symm,z,hz2,hz1,hzy⟩,hv,hu,hvy,huy,hsv,hsu⟩
    have hrev : ∀ {u v : W},Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
        ∃ (hu : p3 cs x u) (hv : p3 cs x v)
          (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
          Sel ⟨u,hu.1,huy⟩ hu∧Sel ⟨v,hv.1,hvy⟩ hv) u v →
        Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
        ∃ (hu : p3 cs x u) (hv : p3 cs x v)
          (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
          Sel ⟨u,hu.1,huy⟩ hu∧Sel ⟨v,hv.1,hvy⟩ hv) v u :=
      fun h=>h.trans_induction_on (fun _=>.refl) (fun hs=>.single (hsymm _ _ hs))
        (fun _ _ i1 i2=>i2.trans i1)
    exact hpath_a.trans (hrev hpath_b)
  exact ⟨fun a b ha hb h1 h2=>by simpa using hmain true a b ha hb (by simpa using h1) (by simpa using h2),
         fun a b ha hb h1 h2=>by simpa using hmain false a b ha hb (by simpa using h1) (by simpa using h2)⟩
noncomputable def pv {x y : W} (hxy : BruhatLE cs x y) (hlat : HasMeetsAndJoins cs x y)
    (c : W) (hxc : BruhatLE cs x c) (hcy : p3 cs c y) : pm cs hxy:=by
  classical
  let C_xc : MaxChain cs x c (cs.length c - cs.length x):=(q4 cs hxc).some
  let C : MaxChain cs x y (cs.length c - cs.length x+1):=C_xc.snoc cs hcy
  have hbij:=r0 cs hxy (rd cs hlat) C;exact (Equiv.ofBijective _ hbij).symm (fun k=>if k.val=cs.length c - cs.length x then 1 else 0)
lemma qq {x y : W} (hxy : BruhatLE cs x y) (hlat : HasMeetsAndJoins cs x y)
    (c : W) (hxc : BruhatLE cs x c) (hcy : p3 cs c y) :
    (∀ (u v : Interval cs x y) (hcov : p3 cs u.val v.val),
      BruhatLE cs v.val c → pk cs hxy u v hcov (pv cs hxy hlat c hxc hcy)=0) ∧
    pk cs hxy ⟨c,hxc,hcy.1⟩ ⟨y,hxy,p7 cs y⟩ hcy
      (pv cs hxy hlat c hxc hcy)=1:=by
  classical
  let C_xc : MaxChain cs x c (cs.length c - cs.length x):=(q4 cs hxc).some
  let C : MaxChain cs x y (cs.length c - cs.length x+1):=C_xc.snoc cs hcy
  have hbij:=r0 cs hxy (rd cs hlat) C;have heval : r4 cs hxy C (pv cs hxy hlat c hxc hcy) =
      fun k=>if k.val=cs.length c - cs.length x then 1 else 0:=by
    dsimp only [pv];exact (Equiv.ofBijective _ hbij).apply_symm_apply _
  have hrest0 : qx cs hxy hxc (p7 cs x) hcy.1
      (pv cs hxy hlat c hxc hcy)=0:=by
    apply qj cs hxc C_xc;rw [map_zero];ext k;dsimp only [r4,LinearMap.coe_mk,AddHom.coe_mk];rw [ps];have hk_eq:=congrFun heval k.castSucc;have hk_ne : k.castSucc.val≠cs.length c - cs.length x:=by
      simp;exact ne_of_lt k.isLt
    rw [if_neg hk_ne] at hk_eq;have h1 : C_xc.pts k.castSucc=C.pts k.castSucc.castSucc:=by
      dsimp only [C,MaxChain.snoc];rw [dif_pos (by simp)];rfl
    have h2 : C_xc.pts k.succ=C.pts k.castSucc.succ:=by
      dsimp only [C,MaxChain.snoc];rw [dif_pos (by simp)];rfl
    exact (rj cs hxy (C_xc.cov k) (C.cov k.castSucc) h1 h2
      (pv cs hxy hlat c hxc hcy)).trans hk_eq
  refine ⟨fun u v hcov hvc=>?_,?_⟩
  · have huc : BruhatLE cs u.val c:=p2 cs hcov.1 hvc
    have:=ps cs hxy hxc (p7 cs x) hcy.1
      (pv cs hxy hlat c hxc hcy) ⟨u.val,u.prop.1,huc⟩ ⟨v.val,v.prop.1,hvc⟩ hcov
    rw [hrest0,map_zero] at this;exact this.symm
  · have hlast:=congrFun heval ⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩
    simp only [↓reduceIte] at hlast;have h1 : c=C.pts (⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩ : Fin _).castSucc:=by
      dsimp only [C,MaxChain.snoc];rw [dif_pos (by simp)];exact C_xc.top.symm
    have h2 : y=C.pts (⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩ : Fin _).succ:=by
      dsimp only [C,MaxChain.snoc];rw [dif_neg (by simp)]
    exact (rj cs hxy hcy (C.cov ⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩) h1 h2
      (pv cs hxy hlat c hxc hcy)).trans hlast
lemma wk {x y : W} (hxy : BruhatLE cs x y) (hlat : HasMeetsAndJoins cs x y)
    (c : W) (hxc : BruhatLE cs x c) (hcy : p3 cs c y) (φ : pm cs hxy)
    (hvan : ∀ (u v : Interval cs x y) (hcov : p3 cs u.val v.val),
      BruhatLE cs v.val c → pk cs hxy u v hcov φ=0)
    (hone : pk cs hxy ⟨c,hxc,hcy.1⟩ ⟨y,hxy,p7 cs y⟩ hcy φ=1) :
    φ=pv cs hxy hlat c hxc hcy:=by
  classical
  obtain ⟨C_xc⟩:=q4 cs hxc
  let C : MaxChain cs x y (cs.length c - cs.length x+1):=C_xc.snoc cs hcy
  apply qj cs hxy C;ext k;have hspec:=qq cs hxy hlat c hxc hcy;by_cases hk : k.val < cs.length c - cs.length x
  · have hvc : BruhatLE cs (C.pts k.succ) c:=by
      have h1 : C.pts k.succ=C_xc.pts ⟨k.val+1,by omega⟩:=by
        dsimp only [C,MaxChain.snoc];rw [dif_pos (by simp;omega)];rfl
      rw [h1];exact (C_xc.mem_interval cs _).2
    dsimp only [r4,LinearMap.coe_mk,AddHom.coe_mk];rw [hvan _ _ (C.cov k) hvc,hspec.1 _ _ (C.cov k) hvc]
  · have hk_eq : k=⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩:=by
      have hlt:=k.isLt;exact Fin.ext (by dsimp;omega)
    subst hk_eq;dsimp only [r4,LinearMap.coe_mk,AddHom.coe_mk];have h1 : C.pts (⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩ : Fin _).castSucc=c:=by
      dsimp only [C,MaxChain.snoc];rw [dif_pos (by simp)];exact C_xc.top
    have h2 : C.pts (⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩ : Fin _).succ=y:=by
      dsimp only [C,MaxChain.snoc];rw [dif_neg (by simp)]
    have hl:=rj cs hxy
      (u₁:=⟨C.pts (⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩ : Fin _).castSucc,C.mem_interval cs _⟩)
      (v₁:=⟨C.pts (⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩ : Fin _).succ,C.mem_interval cs _⟩)
      (u₂:=⟨c,hxc,hcy.1⟩) (v₂:=⟨y,hxy,p7 cs y⟩)
      (C.cov ⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩) hcy h1 h2 φ
    have hr:=rj cs hxy
      (u₁:=⟨C.pts (⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩ : Fin _).castSucc,C.mem_interval cs _⟩)
      (v₁:=⟨C.pts (⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩ : Fin _).succ,C.mem_interval cs _⟩)
      (u₂:=⟨c,hxc,hcy.1⟩) (v₂:=⟨y,hxy,p7 cs y⟩)
      (C.cov ⟨cs.length c - cs.length x,Nat.lt_succ_self _⟩) hcy h1 h2
      (pv cs hxy hlat c hxc hcy)
    rw [hl,hr,hone,hspec.2]
theorem rm :
    ∀ (n : ℕ) {x y : W} (hxy : BruhatLE cs x y) (hlat : HasMeetsAndJoins cs x y),
      cs.length y - cs.length x=n →
      ∀ (c : W) (hxc : BruhatLE cs x c) (hcy : p3 cs c y)
        (a : W) (hxa : p3 cs x a) (hay : BruhatLE cs a y),
        (BruhatLE cs a c →
          pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨a,hxa.1,hay⟩ hxa
            (pv cs hxy hlat c hxc hcy)=0) ∧
        (¬ BruhatLE cs a c →
          0 < pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨a,hxa.1,hay⟩ hxa
            (pv cs hxy hlat c hxc hcy)):=by
  intro n
  induction n with
  | zero =>
    intro x y hxy _ hn c hxc hcy;have:=hcy.2;have:=pa cs hxc;omega
  | succ m ih =>
    intro x y hxy hlat hn c hxc hcy a hxa hay;refine ⟨fun hac=>(qq cs hxy hlat c hxc hcy).1 _ _ hxa hac,fun hnac=>?_⟩;by_cases hm0 : m=0
    ·
      have hcx : x=c:=p9 cs hxc (by have:=hcy.2;omega)
      have hay' : a=y:=p9 cs hay (by have:=hxa.2;omega)
      subst hcx;subst hay';rw [(qq cs hxy hlat x hxc hcy).2];exact zero_lt_one
    ·
      have hxc_len : 1 ≤ cs.length c - cs.length x:=by have:=hcy.2;omega
      obtain ⟨C_xc⟩:=q4 cs hxc
      let b0 : W:=C_xc.pts ⟨1,by omega⟩
      have hxb0 : p3 cs x b0:=by
        have:=C_xc.cov ⟨0,by omega⟩
        rw [show (⟨0,by omega⟩ : Fin _).castSucc=0 from rfl,C_xc.bot] at this;exact this
      have hb0c : BruhatLE cs b0 c:=(C_xc.mem_interval cs _).2;have hb0y : BruhatLE cs b0 y:=p2 cs hb0c hcy.1;have hstep_pos : ∀ (u v : W) (hxu : p3 cs x u) (huy : BruhatLE cs u y)
          (hxv : p3 cs x v) (hvy : BruhatLE cs v y),
          r7 cs x y u v → BruhatLE cs u c → ¬ BruhatLE cs v c →
          0 < pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨v,hxv.1,hvy⟩ hxv
            (pv cs hxy hlat c hxc hcy):=by
        intro u v hxu huy hxv hvy ⟨_,_,_,_,huv_ne,z,huz,hvz,hzy⟩ huc hnvc;have hnz_c : ¬ BruhatLE cs z c:=fun hzc=>hnvc (p2 cs hvz.1 hzc);have hlat_uy : HasMeetsAndJoins cs u y:=qs cs hlat hxu.1 huy (p7 cs y);have hrest_eq : qx cs hxy huy hxu.1 (p7 cs y)
            (pv cs hxy hlat c hxc hcy) =
            pv cs huy hlat_uy c huc hcy:=by
          apply wk cs huy hlat_uy c huc hcy
          · intro p q hcov hqc
            rw [ps];exact (qq cs hxy hlat c hxc hcy).1 _ _ hcov hqc
          · rw [ps]
            exact (qq cs hxy hlat c hxc hcy).2
        have hlen_uy : cs.length y - cs.length u=m:=by
          have:=hxu.2;have:=pa cs huy;omega
        have huz_pos : 0 < pk cs huy ⟨u,p7 cs u,huy⟩ ⟨z,huz.1,hzy⟩ huz
            (pv cs huy hlat_uy c huc hcy) :=
          (ih huy hlat_uy hlen_uy c huc hcy z huz hzy).2 hnz_c
        rw [← hrest_eq,ps] at huz_pos;obtain ⟨κ,τ,hτ,_,hlam⟩:=r6 cs hxu huz hxv hvz huv_ne;have hrel:=hlam hxy ⟨x,p7 cs x,hxy⟩ ⟨u,hxu.1,huy⟩ ⟨v,hxv.1,hvy⟩
          ⟨z,p2 cs hxu.1 huz.1,hzy⟩ rfl rfl rfl rfl
          (pv cs hxy hlat c hxc hcy)
        have hu0 : pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨u,hxu.1,huy⟩ hxu
            (pv cs hxy hlat c hxc hcy)=0 :=
          (qq cs hxy hlat c hxc hcy).1 _ _ hxu huc
        rw [hu0,mul_zero,zero_add] at hrel;rw [hrel];exact mul_pos hτ huz_pos
      by_contra hle0;push Not at hle0;have hslope_b0 : pd cs hxy (pv cs hxy hlat c hxc hcy)
          ⟨x,p7 cs x,hxy⟩ ⟨b0,hxb0.1,hb0y⟩ hxb0 ≤ 0:=by
        dsimp only [pd];rw [(qq cs hxy hlat c hxc hcy).1 _ _ hxb0 hb0c,zero_div]
      have hslope_a : pd cs hxy (pv cs hxy hlat c hxc hcy)
          ⟨x,p7 cs x,hxy⟩ ⟨a,hxa.1,hay⟩ hxa ≤ 0:=by
        dsimp only [pd];exact div_nonpos_of_nonpos_of_nonneg hle0 (le_of_lt (pb (pu cs hxa)))
      have hpath:=(z4 cs hxy hlat (pv cs hxy hlat c hxc hcy) 0).2
        ⟨b0,hxb0.1,hb0y⟩ ⟨a,hxa.1,hay⟩ hxb0 hxa hslope_b0 hslope_a
      have hcontra : ∀ u v : W,
          Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
            ∃ (hu : p3 cs x u) (hv : p3 cs x v)
              (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
              pd cs hxy (pv cs hxy hlat c hxc hcy)
                ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu ≤ 0 ∧
              pd cs hxy (pv cs hxy hlat c hxc hcy)
                ⟨x,p7 cs x,hxy⟩ ⟨v,hv.1,hvy⟩ hv ≤ 0) u v →
          BruhatLE cs u c → BruhatLE cs v c:=by
        intro u v hrt
        induction hrt with
        | refl=>exact id
        | @tail w z _ hstep ih =>
          intro huc;have hwc:=ih huc;by_contra hnzc;obtain ⟨hadj,hw_cov,hz_cov,hwy,hzy,_,hz_le0⟩:=hstep;have hpos:=hstep_pos w z hw_cov hwy hz_cov hzy hadj hwc hnzc;dsimp only [pd] at hz_le0;have hη_pos : 0 < posEta (pe cs x z):=pb (pu cs hz_cov);have hdiv_pos : 0 < pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨z,hz_cov.1,hzy⟩ hz_cov
              (pv cs hxy hlat c hxc hcy) / posEta (pe cs x z):=div_pos hpos hη_pos
          linarith
      exact hnac (hcontra b0 a hpath hb0c)
end Lemma37And35
section Theorem11
variable {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
lemma w4 {x y : W} (hlat : HasMeetsAndJoins cs x y) :
    ∀ (k : ℕ) {z w : W},BruhatLE cs x z → BruhatLE cs z y →
      BruhatLE cs x w → BruhatLE cs w y → cs.length z - cs.length x=k →
      (∀ a : W,p3 cs x a → BruhatLE cs a z → BruhatLE cs a w) →
      BruhatLE cs z w:=by
  intro k;induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z w hxz hzy hxw hwy hlen hall;by_cases hk0 : k=0
    · have hzx : z=x:=(p9 cs hxz
        (by have:=pa cs hxz;omega)).symm
      rw [hzx];exact hxw
    · by_cases hk1 : k=1
      · exact hall z ⟨hxz,by have:=pa cs hxz;omega⟩ (p7 cs z)
      · obtain ⟨C⟩:=q4 cs hxz
        have hk2 : 2 ≤ cs.length z - cs.length x:=by omega
        set u:=C.pts ⟨cs.length z - cs.length x - 2,by omega⟩
        set z₁:=C.pts ⟨cs.length z - cs.length x - 1,by omega⟩
        have huz1 : p3 cs u z₁:=by
          have:=C.cov ⟨cs.length z - cs.length x - 2,by omega⟩
          have h1 : (⟨cs.length z - cs.length x - 2,by omega⟩ : Fin (cs.length z - cs.length x)).castSucc =
              ⟨cs.length z - cs.length x - 2,by omega⟩:=rfl
          have h2 : (⟨cs.length z - cs.length x - 2,by omega⟩ : Fin (cs.length z - cs.length x)).succ =
              ⟨cs.length z - cs.length x - 1,by omega⟩:=Fin.ext (by simp;omega)
          rwa [h1,h2] at this
        have hz1z : p3 cs z₁ z:=by
          have:=C.cov ⟨cs.length z - cs.length x - 1,by omega⟩
          have h1 : (⟨cs.length z - cs.length x - 1,by omega⟩ : Fin (cs.length z - cs.length x)).castSucc =
              ⟨cs.length z - cs.length x - 1,by omega⟩:=rfl
          have h2 : (⟨cs.length z - cs.length x - 1,by omega⟩ : Fin (cs.length z - cs.length x)).succ =
              ⟨cs.length z - cs.length x,Nat.lt_succ_self _⟩:=Fin.ext (by simp;omega)
          rw [h1,h2,C.top] at this;exact this
        obtain ⟨z₂,hz₂_ne,huz2,hz2z⟩:=r8 cs huz1 hz1z;have hxz1 : BruhatLE cs x z₁:=(C.mem_interval cs _).1;have hxz2 : BruhatLE cs x z₂:=p2 cs (C.mem_interval cs _).1 huz2.1;have hz1w : BruhatLE cs z₁ w:=ih (cs.length z₁ - cs.length x)
          (by have:=hz1z.2;have:=pa cs hxz1;omega)
          hxz1 (p2 cs hz1z.1 hzy) hxw hwy rfl
          (fun a ha haz1=>hall a ha (p2 cs haz1 hz1z.1))
        have hz2w : BruhatLE cs z₂ w:=ih (cs.length z₂ - cs.length x)
          (by have:=hz2z.2;have:=pa cs hxz2;omega)
          hxz2 (p2 cs hz2z.1 hzy) hxw hwy rfl
          (fun a ha haz2=>hall a ha (p2 cs haz2 hz2z.1))
        obtain ⟨_,⟨j,hj1,hj2,hjmin⟩⟩:=hlat
          ⟨z₁,hxz1,p2 cs hz1z.1 hzy⟩ ⟨z₂,hxz2,p2 cs hz2z.1 hzy⟩
        have hjz : BruhatLE cs j.val z:=hjmin ⟨z,hxz,hzy⟩ hz1z.1 hz2z.1;have hjw : BruhatLE cs j.val w:=hjmin ⟨w,hxw,hwy⟩ hz1w hz2w;have hjeq : j.val=z:=by
          have hl1 : cs.length z₁ ≤ cs.length j.val:=pa cs hj1;have hl2 : cs.length z₂ ≤ cs.length j.val:=pa cs hj2;have hlz : cs.length j.val ≤ cs.length z:=pa cs hjz;have hlen1:=hz1z.2;have hlen2:=hz2z.2;by_cases hlen_eq : cs.length j.val=cs.length z
          · exact p9 cs hjz hlen_eq
          · exfalso
            have hj_eq1 : z₁=j.val:=p9 cs hj1 (by omega)
            have hj_eq2 : z₂=j.val:=p9 cs hj2 (by omega)
            exact hz₂_ne (hj_eq2.trans hj_eq1.symm)
        rw [← hjeq];exact hjw
lemma ww {x y : W} (hlat : HasMeetsAndJoins cs x y) :
    ∀ (k : ℕ) {z w : W},BruhatLE cs x z → BruhatLE cs z y →
      BruhatLE cs x w → BruhatLE cs w y → cs.length y - cs.length z=k →
      (∀ c : W,BruhatLE cs z c → p3 cs c y → BruhatLE cs w c) →
      BruhatLE cs w z:=by
  intro k;induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z w hxz hzy hxw hwy hlen hall;by_cases hk0 : k=0
    · have hzy_eq : z=y:=p9 cs hzy
        (by have:=pa cs hzy;omega)
      rw [hzy_eq];exact hwy
    · by_cases hk1 : k=1
      · exact hall z (p7 cs z) ⟨hzy,by have:=pa cs hzy;omega⟩
      · obtain ⟨C⟩:=q4 cs hzy
        have hk2 : 2 ≤ cs.length y - cs.length z:=by omega
        set z₁:=C.pts ⟨1,by omega⟩
        set v:=C.pts ⟨2,by omega⟩
        have hzz1 : p3 cs z z₁:=by
          have:=C.cov ⟨0,by omega⟩
          have h1 : (⟨0,by omega⟩ : Fin (cs.length y - cs.length z)).castSucc=0:=rfl
          have h2 : (⟨0,by omega⟩ : Fin (cs.length y - cs.length z)).succ=⟨1,by omega⟩:=Fin.ext (by simp)
          rw [h1,h2,C.bot] at this;exact this
        have hz1v : p3 cs z₁ v:=by
          have:=C.cov ⟨1,by omega⟩
          have h1 : (⟨1,by omega⟩ : Fin (cs.length y - cs.length z)).castSucc=⟨1,by omega⟩:=rfl
          have h2 : (⟨1,by omega⟩ : Fin (cs.length y - cs.length z)).succ=⟨2,by omega⟩:=Fin.ext (by simp)
          rwa [h1,h2] at this
        obtain ⟨z₂,hz₂_ne,hzz2,hz2v⟩:=r8 cs hzz1 hz1v;have hz1y : BruhatLE cs z₁ y:=(C.mem_interval cs _).2;have hz2y : BruhatLE cs z₂ y:=p2 cs hz2v.1 (C.mem_interval cs _).2;have hwz1 : BruhatLE cs w z₁:=ih (cs.length y - cs.length z₁)
          (by have:=hzz1.2;have:=pa cs hz1y;omega)
          (p2 cs hxz hzz1.1) hz1y hxw hwy rfl
          (fun c hz1c hcy=>hall c (p2 cs hzz1.1 hz1c) hcy)
        have hwz2 : BruhatLE cs w z₂:=ih (cs.length y - cs.length z₂)
          (by have:=hzz2.2;have:=pa cs hz2y;omega)
          (p2 cs hxz hzz2.1) hz2y hxw hwy rfl
          (fun c hz2c hcy=>hall c (p2 cs hzz2.1 hz2c) hcy)
        obtain ⟨⟨m,hm1,hm2,hmmax⟩,_⟩:=hlat
          ⟨z₁,p2 cs hxz hzz1.1,hz1y⟩ ⟨z₂,p2 cs hxz hzz2.1,hz2y⟩
        have hzm : BruhatLE cs z m.val:=hmmax ⟨z,hxz,hzy⟩ hzz1.1 hzz2.1;have hwm : BruhatLE cs w m.val:=hmmax ⟨w,hxw,hwy⟩ hwz1 hwz2;have hmeq : m.val=z:=by
          have hl1 : cs.length z ≤ cs.length m.val:=pa cs hzm;have hl2 : cs.length m.val ≤ cs.length z₁:=pa cs hm1;have hl3 : cs.length m.val ≤ cs.length z₂:=pa cs hm2;have hlen1:=hzz1.2;have hlen2:=hzz2.2;by_cases hlen_eq : cs.length z=cs.length m.val
          · exact (p9 cs hzm hlen_eq).symm
          · exfalso
            have hm_eq1 : m.val=z₁:=p9 cs hm1 (by omega)
            have hm_eq2 : m.val=z₂:=p9 cs hm2 (by omega)
            exact hz₂_ne (hm_eq2.symm.trans hm_eq1)
        rw [← hmeq];exact hwm
theorem zh :
    ∀ (n : ℕ) {x y : W} (hxy : BruhatLE cs x y),HasMeetsAndJoins cs x y →
      cs.length y - cs.length x=n →
      ∀ (φ : pm cs hxy),
        (∀ (a : W) (ha : p3 cs x a) (hay : BruhatLE cs a y),
          0 ≤ pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨a,ha.1,hay⟩ ha φ) →
        ∃ (z : Interval cs x y),
          (∀ (u v : Interval cs x y) (hcov : p3 cs u.val v.val),
            BruhatLE cs v.val z.val → pk cs hxy u v hcov φ=0) ∧
          (∀ (a : W) (ha : p3 cs x a) (hay : BruhatLE cs a y),
            pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨a,ha.1,hay⟩ ha φ=0 ↔
              BruhatLE cs a z.val):=by
  classical
  intro n;induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hxy hlat hn φ hnonneg;have : Fintype (Interval cs x y):=(ra cs x y).fintype
    let VanSet : Finset (Interval cs x y) :=
      Finset.univ.filter (fun m =>
        ∀ (u v : Interval cs x y) (hcov : p3 cs u.val v.val),
          BruhatLE cs v.val m.val → pk cs hxy u v hcov φ=0)
    have hx_mem : ⟨x,p7 cs x,hxy⟩ ∈ VanSet:=by
      simp only [VanSet,Finset.mem_filter,Finset.mem_univ,true_and];intro u v hcov hvx;have h1:=pa cs u.prop.1;have h2:=hcov.2;have h3:=pa cs hvx;omega
    obtain ⟨m,hm_mem,hm_max⟩:=Finset.exists_max_image VanSet (fun z=>cs.length z.val) ⟨_,hx_mem⟩;have hm_van : ∀ (u v : Interval cs x y) (hcov : p3 cs u.val v.val),
        BruhatLE cs v.val m.val → pk cs hxy u v hcov φ=0 :=
      (Finset.mem_filter.mp hm_mem).2
    refine ⟨m,hm_van,fun a ha hay=>⟨fun hzero=>?_,fun ham=>hm_van _ _ ha ham⟩⟩;by_contra hnam;by_cases hmx : m.val=x
    ·
      have ha_mem : (⟨a,ha.1,hay⟩ : Interval cs x y) ∈ VanSet:=by
        simp only [VanSet,Finset.mem_filter,Finset.mem_univ,true_and];intro u v hcov hva;have hu_eq : u.val=x:=p9 cs u.prop.1
          (by have:=pa cs u.prop.1;have:=hcov.2
              have:=pa cs hva;have:=ha.2;omega) |>.symm
        have hv_eq : v.val=a:=p9 cs hva
          (by have:=pa cs u.prop.1;have:=hcov.2
              have:=pa cs hva;have:=ha.2;omega)
        rw [rj cs hxy (u₂:=⟨x,p7 cs x,hxy⟩) (v₂:=⟨a,ha.1,hay⟩) hcov ha hu_eq hv_eq φ];exact hzero
      have hle:=hm_max ⟨a,ha.1,hay⟩ ha_mem;dsimp only at hle;rw [hmx] at hle;have:=ha.2;omega
    ·
      obtain ⟨C_xm⟩:=q4 cs m.prop.1;have hlen_m : 0 < cs.length m.val - cs.length x:=by
        have h1:=pa cs m.prop.1;have h2 : cs.length x≠cs.length m.val:=fun heq =>
          hmx (p9 cs m.prop.1 heq).symm
        omega
      let b₀:=C_xm.pts ⟨1,by omega⟩
      have hxb₀ : p3 cs x b₀:=by
        have:=C_xm.cov ⟨0,by omega⟩
        have h1 : (⟨0,by omega⟩ : Fin _).castSucc=0:=rfl
        have h2 : (⟨0,by omega⟩ : Fin _).succ=⟨1,by omega⟩:=Fin.ext (by simp)
        rw [h1,h2,C_xm.bot] at this;exact this
      have hb₀m : BruhatLE cs b₀ m.val:=(C_xm.mem_interval cs _).2;have hb₀y : BruhatLE cs b₀ y:=p2 cs hb₀m m.prop.2;have hsb₀ : pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨b₀,hxb₀.1,hb₀y⟩ hxb₀ ≤ 0:=by
        dsimp only [pd];rw [hm_van _ _ hxb₀ hb₀m,zero_div]
      have hsa : pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨a,ha.1,hay⟩ ha ≤ 0:=by
        dsimp only [pd];rw [hzero,zero_div]
      have hpath:=(z4 cs hxy hlat φ 0).2
        ⟨b₀,hxb₀.1,hb₀y⟩ ⟨a,ha.1,hay⟩ hxb₀ ha hsb₀ hsa
      have hex_edge : ∃ (u w : W),r7 cs x y u w∧BruhatLE cs u m.val∧¬ BruhatLE cs w m.val ∧
          ∃ (hu : p3 cs x u) (hw : p3 cs x w)
            (huy : BruhatLE cs u y) (hwy : BruhatLE cs w y),
            pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu φ=0 ∧
            pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨w,hw.1,hwy⟩ hw φ=0:=by
        by_contra hno;push Not at hno;have hstay : ∀ p q : W,
            Relation.ReflTransGen (fun u v=>r7 cs x y u v ∧
              ∃ (hu : p3 cs x u) (hv : p3 cs x v)
                (huy : BruhatLE cs u y) (hvy : BruhatLE cs v y),
                pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu ≤ 0 ∧
                pd cs hxy φ ⟨x,p7 cs x,hxy⟩ ⟨v,hv.1,hvy⟩ hv ≤ 0) p q →
            BruhatLE cs p m.val → BruhatLE cs q m.val:=by
          intro p q hrt;induction hrt with
          | refl=>exact id
          | @tail u w _ hstep ih_p =>
            intro hpm;have hum:=ih_p hpm;by_contra hnwm;obtain ⟨hadj,hu,hw,huy,hwy,hsu,hsw⟩:=hstep;have hηu : 0 < posEta (pe cs x u):=pb (pu cs hu);have hηw : 0 < posEta (pe cs x w):=pb (pu cs hw);have hlu0 : pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu φ=0:=by
              have h1:=hnonneg u hu huy;have h2 : pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ hu φ ≤ 0:=by
                dsimp only [pd] at hsu;exact (div_nonpos_iff.mp hsu).resolve_left (by push Not;exact fun _=>hηu) |>.1
              linarith
            have hlw0 : pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨w,hw.1,hwy⟩ hw φ=0:=by
              have h1:=hnonneg w hw hwy;have h2 : pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨w,hw.1,hwy⟩ hw φ ≤ 0:=by
                dsimp only [pd] at hsw;exact (div_nonpos_iff.mp hsw).resolve_left (by push Not;exact fun _=>hηw) |>.1
              linarith
            exact hno u w hadj hum hnwm hu hw huy hwy hlu0 hlw0
        exact hnam (hstay b₀ a hpath hb₀m)
      obtain ⟨u,w,⟨_,_,_,_,huw_ne,q,huq,hwq,hqy⟩,hum,hnwm,hu,hw,huy,hwy,hlu0,hlw0⟩:=hex_edge
      let ψ:=qx cs hxy huy hu.1 (p7 cs y) φ
      have hlat_uy : HasMeetsAndJoins cs u y:=qs cs hlat hu.1 huy (p7 cs y);have hψ_nonneg : ∀ (r : W) (hr : p3 cs u r) (hry : BruhatLE cs r y),
          0 ≤ pk cs huy ⟨u,p7 cs u,huy⟩ ⟨r,hr.1,hry⟩ hr ψ:=by
        intro r hr hry;rw [ps];obtain ⟨b,hb_ne,hxb,hbr⟩:=r8 cs hu hr;have hby : BruhatLE cs b y:=p2 cs hbr.1 hry;obtain ⟨κ,τ,hτ,_,hlam⟩:=r6 cs hu hr hxb hbr hb_ne.symm;have hrel:=hlam hxy ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ ⟨b,hxb.1,hby⟩
          ⟨r,p2 cs hu.1 hr.1,hry⟩ rfl rfl rfl rfl φ
        rw [hlu0,mul_zero,zero_add] at hrel;have hb_nn:=hnonneg b hxb hby;nlinarith
      obtain ⟨m',hm'_van,hm'_iff⟩:=ih (cs.length y - cs.length u)
        (by have:=hu.2;have:=pa cs huy;omega)
        huy hlat_uy rfl ψ hψ_nonneg
      have hq_le : BruhatLE cs q m'.val:=by
        apply (hm'_iff q huq hqy).mp;rw [ps];obtain ⟨κ,τ,hτ,_,hlam⟩:=r6 cs hu huq hw hwq huw_ne;have hrel:=hlam hxy ⟨x,p7 cs x,hxy⟩ ⟨u,hu.1,huy⟩ ⟨w,hw.1,hwy⟩
          ⟨q,p2 cs hu.1 huq.1,hqy⟩ rfl rfl rfl rfl φ
        rw [hlu0,hlw0,mul_zero,zero_add] at hrel;nlinarith
      have hm_le : BruhatLE cs m.val m'.val:=by
        apply w4 cs hlat_uy (cs.length m.val - cs.length u) hum m.prop.2 m'.prop.1 m'.prop.2 rfl;intro r hur hrm;apply (hm'_iff r hur (p2 cs hrm m.prop.2)).mp;rw [ps];exact hm_van ⟨u,hu.1,huy⟩ ⟨r,p2 cs hu.1 hur.1,p2 cs hrm m.prop.2⟩ hur hrm
      have hm_ne_m' : m.val≠m'.val:=fun heq =>
        hnwm (heq ▸ p2 cs hwq.1 hq_le)
      have hm'_mem : (⟨m'.val,p2 cs hu.1 m'.prop.1,m'.prop.2⟩ : Interval cs x y) ∈ VanSet:=by
        simp only [VanSet,Finset.mem_filter,Finset.mem_univ,true_and];have hrest0 : qx cs hxy (p2 cs hu.1 m'.prop.1)
            (p7 cs x) m'.prop.2 φ=0:=by
          obtain ⟨C_um'⟩:=q4 cs m'.prop.1
          let n':=cs.length m'.val - cs.length u
          let C_xm' : MaxChain cs x m'.val (n'+1) :=
            { pts:=fun j=>if hj : j.val=0 then x else C_um'.pts ⟨j.val - 1,by omega⟩
              bot:=by simp
              top:=by dsimp only;rw [dif_neg (by simp)];exact C_um'.top
              cov:=fun k=>by
                by_cases hk0 : k.val=0
                · have ha : k.castSucc.val=0:=by simp [hk0]
                  have hb : k.succ.val≠0:=by simp
                  rw [dif_pos ha,dif_neg hb];have heq : (⟨k.succ.val - 1,by omega⟩ : Fin (n'+1))=0:=Fin.ext (by simp [hk0])
                  rw [heq,C_um'.bot];exact hu
                · have ha : k.castSucc.val≠0:=by simp [hk0]
                  have hb : k.succ.val≠0:=by simp
                  rw [dif_neg ha,dif_neg hb];have hc:=C_um'.cov ⟨k.val - 1,by omega⟩
                  have h1 : (⟨k.val - 1,by omega⟩ : Fin n').castSucc=⟨k.castSucc.val - 1,by omega⟩ :=
                    Fin.ext (by simp)
                  have h2 : (⟨k.val - 1,by omega⟩ : Fin n').succ=⟨k.succ.val - 1,by omega⟩ :=
                    Fin.ext (by simp;omega)
                  rwa [h1,h2] at hc }
          apply qj cs (p2 cs hu.1 m'.prop.1) C_xm';rw [map_zero];ext k;dsimp only [r4,LinearMap.coe_mk,AddHom.coe_mk];rw [ps];by_cases hk0 : k.val=0
          · have h1 : C_xm'.pts k.castSucc=x:=by
              dsimp only [C_xm'];rw [dif_pos (by simp [hk0])]
            have h2 : C_xm'.pts k.succ=u:=by
              dsimp only [C_xm'];rw [dif_neg (by simp)]
              have heq : (⟨k.succ.val - 1,by omega⟩ : Fin (n'+1))=0:=Fin.ext (by simp [hk0])
              rw [heq,C_um'.bot]
            rw [rj cs hxy (u₂:=⟨x,p7 cs x,hxy⟩) (v₂:=⟨u,hu.1,huy⟩) (C_xm'.cov k) hu h1 h2 φ];exact hlu0
          · have hu_le : BruhatLE cs u (C_xm'.pts k.castSucc):=by
              dsimp only [C_xm'];rw [dif_neg (by simp [hk0])];exact (C_um'.mem_interval cs _).1
            have hv_le : BruhatLE cs (C_xm'.pts k.succ) m'.val:=by
              dsimp only [C_xm'];rw [dif_neg (by simp)];exact (C_um'.mem_interval cs _).2
            have hv_u : BruhatLE cs u (C_xm'.pts k.succ):=p2 cs hu_le (C_xm'.cov k).1;have:=hm'_van ⟨C_xm'.pts k.castSucc,hu_le,p2 cs (C_xm'.cov k).1 (p2 cs hv_le m'.prop.2)⟩
              ⟨C_xm'.pts k.succ,hv_u,p2 cs hv_le m'.prop.2⟩ (C_xm'.cov k) hv_le
            rw [ps] at this;exact this
        intro a₁ b₁ hcov hb₁m';have:=ps cs hxy (p2 cs hu.1 m'.prop.1)
          (p7 cs x) m'.prop.2 φ
          ⟨a₁.val,a₁.prop.1,p2 cs hcov.1 hb₁m'⟩ ⟨b₁.val,b₁.prop.1,hb₁m'⟩ hcov
        rw [hrest0,map_zero] at this;exact this.symm
      have hle_max:=hm_max ⟨m'.val,p2 cs hu.1 m'.prop.1,m'.prop.2⟩ hm'_mem;dsimp only at hle_max;have hle_len:=pa cs hm_le;have hne_len : cs.length m.val≠cs.length m'.val :=
        fun heq=>hm_ne_m' (p9 cs hm_le heq)
      omega
lemma zm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset E) (l : E →ₗ[ℝ] ℝ) (M : ℝ) (hM : ∀ p ∈ S,l p ≤ M) :
    {w ∈ convexHull ℝ (S : Set E) | l w=M} =
      convexHull ℝ ((S.filter (fun p=>l p=M) : Finset E) : Set E):=by
  classical
  ext w;constructor
  · rintro ⟨hw,hlw⟩
    rw [Finset.convexHull_eq] at hw ⊢;obtain ⟨c,hc_nn,hc_sum,rfl⟩:=hw;have hsum0 : ∑ p ∈ S,c p*(M - l p)=0:=by
      have hl_cm : l (S.centerMass c id)=∑ p ∈ S,c p*l p:=by
        rw [S.centerMass_eq_of_sum_1 id hc_sum,map_sum];congr 1;ext p;simp [smul_eq_mul]
      have h1 : ∑ p ∈ S,c p*(M - l p)=(∑ p ∈ S,c p)*M - ∑ p ∈ S,c p*l p:=by
        rw [Finset.sum_mul,← Finset.sum_sub_distrib];congr 1;ext p;ring
      rw [h1,hc_sum,one_mul,← hl_cm,hlw,sub_self]
    have hterm0 : ∀ p ∈ S,c p*(M - l p)=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p hp=>mul_nonneg (hc_nn p hp) (sub_nonneg.mpr (hM p hp)))).mp hsum0
    have hc_out : ∀ p ∈ S,l p≠M → c p=0:=by
      intro p hp hne;have hpos : 0 < M - l p:=sub_pos.mpr (lt_of_le_of_ne (hM p hp) hne);exact (mul_eq_zero.mp (hterm0 p hp)).resolve_right (ne_of_gt hpos)
    refine ⟨c,fun p hp=>hc_nn p (Finset.mem_filter.mp hp).1,?_,?_⟩
    · rw [← hc_sum]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hnot =>
        hc_out p hp (fun heq=>hnot (Finset.mem_filter.mpr ⟨hp,heq⟩)))
    · have hsum_filt : ∑ p ∈ S.filter (fun p=>l p=M),c p=1:=by
        rw [← hc_sum]
        exact Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hnot =>
          hc_out p hp (fun heq=>hnot (Finset.mem_filter.mpr ⟨hp,heq⟩)))
      rw [(S.filter (fun p=>l p=M)).centerMass_eq_of_sum_1 id hsum_filt,
        S.centerMass_eq_of_sum_1 id hc_sum]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hnot=>by
        rw [hc_out p hp (fun heq=>hnot (Finset.mem_filter.mpr ⟨hp,heq⟩)),zero_smul])
  · intro hw
    refine ⟨convexHull_mono (by exact_mod_cast Finset.filter_subset (fun p=>l p=M) S) hw,?_⟩
    rw [Finset.convexHull_eq] at hw;obtain ⟨c,_,hc_sum,rfl⟩:=hw;rw [(S.filter (fun p=>l p=M)).centerMass_eq_of_sum_1 id hc_sum,map_sum]
    calc ∑ p ∈ S.filter (fun p=>l p=M),l (c p • p)
       =∑ p ∈ S.filter (fun p=>l p=M),c p*M:=by
          apply Finset.sum_congr rfl;intro p hp;rw [map_smul,smul_eq_mul,(Finset.mem_filter.mp hp).2]
      _=(∑ p ∈ S.filter (fun p=>l p=M),c p)*M:=(Finset.sum_mul _ _ _).symm
      _=M:=by rw [hc_sum,one_mul]
set_option maxHeartbeats 1200000 in
theorem main_proof :
    ∀ (I W : Type) [Group W] (M : CoxeterMatrix I) (cs : CoxeterSystem M W) (x y : W),
      BruhatLE cs x y → x≠y → HasMeetsAndJoins cs x y →
        let d:=cs.length y - cs.length x - 1
        ∃ (v : Finset (Fin d → ℝ)),v.Nonempty ∧
          let P:=convexHull ℝ (v : Set (Fin d → ℝ))
          affineSpan ℝ P=⊤ ∧
          ∃ e : Interval cs x y ≃ Face P,
            ∀ a b : Interval cs x y,BruhatLE cs a.val b.val↔(e a).val ⊆ (e b).val:=by
  classical
  intro I W _ M cs x y hxy hne hlat;set n:=cs.length y - cs.length x;have hn_pos : 1 ≤ n:=by
    have h1:=pa cs hxy;have h2 : cs.length x≠cs.length y:=fun heq=>hne (p9 cs hxy heq);omega
  set d:=n - 1;set V:=pm cs hxy;obtain ⟨C₀⟩:=q4 cs hxy;have hbij₀:=r0 cs hxy (rd cs hlat) C₀
  let eV : V ≃ₗ[ℝ] (Fin n → ℝ):=LinearEquiv.ofBijective (r4 cs hxy C₀) hbij₀
  have : Module.Finite ℝ V:=Module.Finite.equiv eV.symm;have hfinrank_V : Module.finrank ℝ V=n:=by
    rw [eV.finrank_eq,Module.finrank_fin_fun]
  let θ : V:=rn cs hxy posEta
  let a₀ : W:=C₀.pts ⟨1,by omega⟩
  have hxa₀ : p3 cs x a₀:=by
    have:=C₀.cov ⟨0,by omega⟩
    have h1 : (⟨0,by omega⟩ : Fin n).castSucc=0:=rfl
    have h2 : (⟨0,by omega⟩ : Fin n).succ=⟨1,by omega⟩:=Fin.ext (by simp)
    rw [h1,h2,C₀.bot] at this;exact this
  have ha₀y : BruhatLE cs a₀ y:=(C₀.mem_interval cs _).2;have hθ_pos : ∀ (a : W) (ha : p3 cs x a) (hay : BruhatLE cs a y),
      0 < pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨a,ha.1,hay⟩ ha θ:=by
    intro a ha hay;rw [qk];exact pb (pu cs ha)
  let μ₀ : Module.Dual ℝ V :=
    (pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨a₀,hxa₀.1,ha₀y⟩ hxa₀ θ)⁻¹ •
      pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨a₀,hxa₀.1,ha₀y⟩ hxa₀
  have hμ₀_θ : μ₀ θ=1:=by
    simp only [μ₀,LinearMap.smul_apply,smul_eq_mul];exact inv_mul_cancel₀ (ne_of_gt (hθ_pos a₀ hxa₀ ha₀y))
  let evalθ : Module.Dual ℝ V →ₗ[ℝ] ℝ :=
    { toFun:=fun μ=>μ θ
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
  have hevalθ_surj : Function.Surjective evalθ:=fun r =>
    ⟨r • μ₀,by simp [evalθ,hμ₀_θ]⟩
  let K : Submodule ℝ (Module.Dual ℝ V):=LinearMap.ker evalθ
  have : Module.Finite ℝ (Module.Dual ℝ V):=Module.Finite.equiv eV.dualMap;have hfinrank_dual : Module.finrank ℝ (Module.Dual ℝ V)=n:=by
    rw [eV.dualMap.symm.finrank_eq,Subspace.dual_finrank_eq,Module.finrank_fin_fun]
  have hfinrank_K : Module.finrank ℝ K=d:=by
    have h:=LinearMap.finrank_range_add_finrank_ker evalθ;rw [LinearMap.range_eq_top.mpr hevalθ_surj,finrank_top,Module.finrank_self,hfinrank_dual] at h;change 1+Module.finrank ℝ K=n at h;omega
  have : Module.Free ℝ K:=Module.Free.of_divisionRing ℝ K
  let eK : K ≃ₗ[ℝ] (Fin d → ℝ):=(Module.finBasisOfFinrankEq ℝ K hfinrank_K).equivFun
  let projK : Module.Dual ℝ V →ₗ[ℝ] K :=
    { toFun:=fun μ=>⟨μ - μ θ • μ₀,by
        simp only [K,LinearMap.mem_ker,evalθ,LinearMap.coe_mk,AddHom.coe_mk,
          LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hμ₀_θ,mul_one,sub_self]⟩
      map_add':=fun μ₁ μ₂=>by
        apply Subtype.ext;ext φ;simp [add_smul];ring
      map_smul':=fun r μ=>by
        apply Subtype.ext;ext φ;simp [mul_smul];ring }
  let π : Module.Dual ℝ V →ₗ[ℝ] (Fin d → ℝ):=eK.toLinearMap.comp projK
  let liftAff : (Fin d → ℝ) → Module.Dual ℝ V:=fun w=>(eK.symm w : Module.Dual ℝ V)+μ₀
  have hlift_θ : ∀ w,liftAff w θ=1:=fun w=>by
    have h0 : (eK.symm w : Module.Dual ℝ V) θ=0:=(eK.symm w).prop;simp [liftAff,h0,hμ₀_θ]
  have hπ_lift : ∀ w,π (liftAff w)=w:=fun w=>by
    have h1 : projK (liftAff w)=eK.symm w:=by
      apply Subtype.ext;change (eK.symm w : Module.Dual ℝ V)+μ₀ - liftAff w θ • μ₀=(eK.symm w : Module.Dual ℝ V);rw [hlift_θ,one_smul,add_sub_cancel_right]
    simp [π,h1]
  have hlift_π : ∀ μ : Module.Dual ℝ V,μ θ=1 → liftAff (π μ)=μ:=fun μ hμ=>by
    change (eK.symm (eK (projK μ)) : Module.Dual ℝ V)+μ₀=μ;rw [eK.symm_apply_apply];change μ - μ θ • μ₀+μ₀=μ;rw [hμ,one_smul,sub_add_cancel]
  have haff_to_sec : ∀ (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      ∃ φ : V,∀ μ : Module.Dual ℝ V,μ θ=1 → μ φ=c - f (π μ):=by
    intro f c
    let Ψ : Module.Dual ℝ (Module.Dual ℝ V):=c • evalθ - f.comp π
    let φ : V:=eV.symm (fun i=>Ψ (eV.dualMap (LinearMap.proj i)))
    refine ⟨φ,fun μ hμ=>?_⟩;have hμ_decomp : μ=∑ i : Fin n,μ (eV.symm (Pi.single i 1)) • eV.dualMap (LinearMap.proj i):=by
      ext v;have hv : eV v=∑ i : Fin n,(eV v i) • Pi.single i (1 : ℝ):=by
        ext j;simp [Finset.sum_apply,Pi.single_apply]
      have hv' : v=∑ i : Fin n,(eV v i) • eV.symm (Pi.single i 1):=by
        apply eV.injective;rw [map_sum];refine hv.trans (Finset.sum_congr rfl fun i _=>?_);rw [map_smul,eV.apply_symm_apply]
      conv_lhs=>rw [hv']
      rw [map_sum,LinearMap.sum_apply];apply Finset.sum_congr rfl;intro i _;simp [LinearMap.smul_apply,smul_eq_mul,LinearEquiv.dualMap_apply,mul_comm]
    have hφ_decomp : φ=∑ i : Fin n,Ψ (eV.dualMap (LinearMap.proj i)) • eV.symm (Pi.single i 1):=by
      apply eV.injective;rw [eV.apply_symm_apply,map_sum];ext j;simp [Finset.sum_apply,Pi.single_apply]
    have h1 : μ φ=Ψ μ:=by
      conv_lhs=>rw [hφ_decomp,map_sum]
      conv_rhs=>rw [hμ_decomp,map_sum]
      apply Finset.sum_congr rfl;intro i _;rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    simpa [Ψ,evalθ,hμ] using h1
  let secToLin : V → ((Fin d → ℝ) →L[ℝ] ℝ):=fun φ =>
    LinearMap.toContinuousLinearMap
      { toFun:=fun w=>-((eK.symm w : Module.Dual ℝ V) φ)
        map_add':=fun w₁ w₂=>by simp [map_add];ring
        map_smul':=fun r w=>by simp [map_smul] }
  have hsecToLin_eq : ∀ (φ : V) (μ : Module.Dual ℝ V),μ θ=1 →
      secToLin φ (π μ)=μ₀ φ - μ φ:=by
    intro φ μ hμ;have h1 : (eK.symm (π μ) : Module.Dual ℝ V)=μ - μ₀:=by
      have:=hlift_π μ hμ;dsimp only [liftAff] at this;exact eq_sub_of_add_eq this
    change -((eK.symm (π μ) : Module.Dual ℝ V) φ)=μ₀ φ - μ φ;rw [h1];simp
  have : Fintype (Interval cs x y):=(ra cs x y).fintype
  let Atoms : Finset (Interval cs x y):=Finset.univ.filter (fun a=>p3 cs x a.val)
  let pAtom : (a : Interval cs x y) → p3 cs x a.val → Module.Dual ℝ V:=fun a ha =>
    (pk cs hxy ⟨x,p7 cs x,hxy⟩ a ha θ)⁻¹ •
      pk cs hxy ⟨x,p7 cs x,hxy⟩ a ha
  have hpAtom_θ : ∀ (a : Interval cs x y) (ha : p3 cs x a.val),pAtom a ha θ=1:=by
    intro a ha;simp only [pAtom,LinearMap.smul_apply,smul_eq_mul];exact inv_mul_cancel₀ (ne_of_gt (hθ_pos a.val ha a.prop.2))
  let qAtom : Interval cs x y → (Fin d → ℝ):=fun a =>
    if ha : p3 cs x a.val then π (pAtom a ha) else 0
  let v : Finset (Fin d → ℝ):=Atoms.image qAtom
  have hv_nonempty : v.Nonempty:=by
    refine ⟨qAtom ⟨a₀,hxa₀.1,ha₀y⟩,Finset.mem_image_of_mem qAtom ?_⟩;simp [Atoms,hxa₀]
  let P : Set (Fin d → ℝ):=convexHull ℝ (v : Set (Fin d → ℝ))
  have hspan : affineSpan ℝ P=⊤:=by
    have hP_ne : P.Nonempty:=(Finset.coe_nonempty.mpr hv_nonempty).mono (subset_convexHull ℝ _);have hS_ne : ((affineSpan ℝ P : AffineSubspace ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)).Nonempty :=
      hP_ne.mono (subset_affineSpan ℝ P)
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hS_ne];by_contra hlt_top;have hlt : (affineSpan ℝ P).direction < ⊤:=lt_top_iff_ne_top.mpr hlt_top;obtain ⟨f,hf_ne,hf_ker⟩:=Submodule.exists_le_ker_of_lt_top _ hlt
    let q₀:=qAtom ⟨a₀,hxa₀.1,ha₀y⟩
    have hq₀_mem : q₀ ∈ affineSpan ℝ P:=subset_affineSpan ℝ P (subset_convexHull ℝ _ (Finset.mem_image_of_mem _ (by simp [Atoms,hxa₀])))
    have hf_const : ∀ q ∈ v,f q=f q₀:=by
      intro q hq;have hq_mem : q ∈ affineSpan ℝ P:=subset_affineSpan ℝ P (subset_convexHull ℝ _ hq);have hsub : q - q₀ ∈ (affineSpan ℝ P).direction:=AffineSubspace.vsub_mem_direction hq_mem hq₀_mem;have h0 : f (q - q₀)=0:=hf_ker hsub;rw [map_sub] at h0;linarith
    obtain ⟨φ,hφ⟩:=haff_to_sec f (f q₀);have hφ_zero_atoms : ∀ (a : W) (ha : p3 cs x a) (hay : BruhatLE cs a y),
        pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨a,ha.1,hay⟩ ha φ=0:=by
      intro a ha hay;have hq_mem : qAtom ⟨a,ha.1,hay⟩ ∈ v:=Finset.mem_image_of_mem _ (by simp [Atoms,ha])
      have h1:=hφ (pAtom ⟨a,ha.1,hay⟩ ha) (hpAtom_θ ⟨a,ha.1,hay⟩ ha);have h2 : π (pAtom ⟨a,ha.1,hay⟩ ha)=qAtom ⟨a,ha.1,hay⟩:=by simp [qAtom,ha]
      rw [h2,hf_const _ hq_mem,sub_self] at h1;simp only [pAtom,LinearMap.smul_apply,smul_eq_mul] at h1;exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (ne_of_gt (hθ_pos a ha hay)))
    obtain ⟨z,hz_van,hz_iff⟩:=zh cs n hxy hlat rfl φ
      (fun a ha hay=>le_of_eq (hφ_zero_atoms a ha hay).symm)
    have hzy_eq : y=z.val:=by
      have hyz : BruhatLE cs y z.val:=w4 cs hlat n hxy (p7 cs y) z.prop.1 z.prop.2 rfl
        (fun a ha hay=>(hz_iff a ha hay).mp (hφ_zero_atoms a ha hay))
      exact (p9 cs z.prop.2
        (le_antisymm (pa cs z.prop.2) (pa cs hyz))).symm
    have hφ0 : φ=0:=by
      apply qj cs hxy C₀;rw [map_zero];ext k;dsimp only [r4,LinearMap.coe_mk,AddHom.coe_mk];exact hz_van _ _ (C₀.cov k) (hzy_eq ▸ (C₀.mem_interval cs _).2)
    apply hf_ne;apply LinearMap.ext;intro w;have h1 : (0 : ℝ)=f q₀ - f w:=by simpa [hφ0,hπ_lift] using hφ (liftAff w) (hlift_θ w)
    have h2 : (0 : ℝ)=f q₀:=by simpa [hφ0,hπ_lift] using hφ (liftAff 0) (hlift_θ 0)
    change f w=0;linarith
  let faceSet : Interval cs x y → Set (Fin d → ℝ):=fun z =>
    convexHull ℝ (((Atoms.filter (fun a=>BruhatLE cs a.val z.val)).image qAtom : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
  let Coatoms : Finset (Interval cs x y):=Finset.univ.filter (fun c=>p3 cs c.val y)
  let secOf : Interval cs x y → V:=fun z =>
    ∑ c ∈ Coatoms.filter (fun c=>BruhatLE cs z.val c.val),
      if hc : p3 cs c.val y then pv cs hxy hlat c.val c.prop.1 hc else 0
  have hsecOf_nn : ∀ (z : Interval cs x y) (a : Interval cs x y) (ha : p3 cs x a.val),
      0 ≤ pk cs hxy ⟨x,p7 cs x,hxy⟩ a ha (secOf z):=by
    intro z a ha;dsimp only [secOf];rw [map_sum];apply Finset.sum_nonneg;intro c hc;have hcy : p3 cs c.val y:=(Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2;rw [dif_pos hcy];have hpos:=rm cs n hxy hlat rfl c.val c.prop.1 hcy a.val ha a.prop.2;by_cases hac : BruhatLE cs a.val c.val
    · rw [hpos.1 hac]
    · exact le_of_lt (hpos.2 hac)
  have hsecOf_zero_iff : ∀ (z : Interval cs x y) (a : Interval cs x y) (ha : p3 cs x a.val),
      pk cs hxy ⟨x,p7 cs x,hxy⟩ a ha (secOf z)=0↔BruhatLE cs a.val z.val:=by
    intro z a ha;dsimp only [secOf];rw [map_sum]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun c hc=>by
      have hcy : p3 cs c.val y:=(Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2;rw [dif_pos hcy];have hpos:=rm cs n hxy hlat rfl c.val c.prop.1 hcy a.val ha a.prop.2;by_cases hac : BruhatLE cs a.val c.val
      · rw [hpos.1 hac]
      · exact le_of_lt (hpos.2 hac))]
    constructor
    · intro hall
      apply ww cs hlat (cs.length y - cs.length z.val) z.prop.1 z.prop.2 a.prop.1 a.prop.2 rfl;intro c hzc hcy;have hc_mem : ⟨c,p2 cs z.prop.1 hzc,hcy.1⟩ ∈ Coatoms.filter (fun c=>BruhatLE cs z.val c.val):=by
        simp [Coatoms,hcy,hzc]
      have h0:=hall ⟨c,p2 cs z.prop.1 hzc,hcy.1⟩ hc_mem;rw [dif_pos hcy] at h0;by_contra hnac;have hpos:=(rm cs n hxy hlat rfl c (p2 cs z.prop.1 hzc) hcy a.val ha a.prop.2).2 hnac;linarith
    · intro haz c hc
      have hcy : p3 cs c.val y:=(Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2;have hzc : BruhatLE cs z.val c.val:=(Finset.mem_filter.mp hc).2;rw [dif_pos hcy];exact (rm cs n hxy hlat rfl c.val c.prop.1 hcy a.val ha a.prop.2).1
        (p2 cs haz hzc)
  have hface_eq_of_sec : ∀ (z : Interval cs x y) (φ : V),
      (∀ (a : Interval cs x y) (ha : p3 cs x a.val),
        0 ≤ pk cs hxy ⟨x,p7 cs x,hxy⟩ a ha φ) →
      (∀ (a : Interval cs x y) (ha : p3 cs x a.val),
        pk cs hxy ⟨x,p7 cs x,hxy⟩ a ha φ=0↔BruhatLE cs a.val z.val) →
      {w ∈ P | secToLin φ w=μ₀ φ}=faceSet z:=by
    intro z φ hnn hiff;have hle_M : ∀ q ∈ v,(secToLin φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) q ≤ μ₀ φ:=by
      intro q hq;obtain ⟨a,ha_mem,rfl⟩:=Finset.mem_image.mp hq;have ha : p3 cs x a.val:=(Finset.mem_filter.mp ha_mem).2;have hq_eq : qAtom a=π (pAtom a ha):=by simp [qAtom,ha]
      change secToLin φ (qAtom a) ≤ μ₀ φ;rw [hq_eq,hsecToLin_eq φ (pAtom a ha) (hpAtom_θ a ha)];have hp_nn : 0 ≤ pAtom a ha φ:=by
        simp only [pAtom,LinearMap.smul_apply,smul_eq_mul];exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hθ_pos a.val ha a.prop.2))) (hnn a ha)
      linarith
    have hfilt_eq : v.filter (fun q=>(secToLin φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) q=μ₀ φ) =
        (Atoms.filter (fun a=>BruhatLE cs a.val z.val)).image qAtom:=by
      ext q;simp only [Finset.mem_filter,Finset.mem_image,v];constructor
      · rintro ⟨⟨a,ha_mem,rfl⟩,heq⟩
        have ha : p3 cs x a.val:=(Finset.mem_filter.mp ha_mem).2;have hq_eq : qAtom a=π (pAtom a ha):=by simp [qAtom,ha]
        change secToLin φ (qAtom a)=μ₀ φ at heq;rw [hq_eq,hsecToLin_eq φ (pAtom a ha) (hpAtom_θ a ha)] at heq;have hp0 : pAtom a ha φ=0:=by linarith
        simp only [pAtom,LinearMap.smul_apply,smul_eq_mul] at hp0;have hl0:=(mul_eq_zero.mp hp0).resolve_left (inv_ne_zero (ne_of_gt (hθ_pos a.val ha a.prop.2)));exact ⟨a,⟨ha_mem,(hiff a ha).mp hl0⟩,rfl⟩
      · rintro ⟨a,⟨ha_mem,haz⟩,rfl⟩
        refine ⟨⟨a,ha_mem,rfl⟩,?_⟩;have ha : p3 cs x a.val:=(Finset.mem_filter.mp ha_mem).2;have hq_eq : qAtom a=π (pAtom a ha):=by simp [qAtom,ha]
        change secToLin φ (qAtom a)=μ₀ φ;rw [hq_eq,hsecToLin_eq φ (pAtom a ha) (hpAtom_θ a ha)];have hl0 : pk cs hxy ⟨x,p7 cs x,hxy⟩ a ha φ=0:=(hiff a ha).mpr haz;simp [pAtom,hl0]
    have hconv:=zm v (secToLin φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (μ₀ φ) hle_M;rw [hfilt_eq] at hconv;exact hconv
  have hface_exposed : ∀ z : Interval cs x y,IsExposed ℝ P (faceSet z):=by
    intro z hne_F;refine ⟨secToLin (secOf z),?_⟩;have hle_P : ∀ w ∈ P,secToLin (secOf z) w ≤ μ₀ (secOf z):=by
      intro w hw;dsimp only [P] at hw;rw [Finset.convexHull_eq] at hw;obtain ⟨c,hc_nn,hc_sum,rfl⟩:=hw;rw [v.centerMass_eq_of_sum_1 id hc_sum,map_sum]
      calc ∑ q ∈ v,secToLin (secOf z) (c q • q)
          ≤ ∑ q ∈ v,c q*μ₀ (secOf z):=by
            apply Finset.sum_le_sum;intro q hq;rw [map_smul,smul_eq_mul];apply mul_le_mul_of_nonneg_left _ (hc_nn q hq);obtain ⟨a,ha_mem,rfl⟩:=Finset.mem_image.mp hq;have ha : p3 cs x a.val:=(Finset.mem_filter.mp ha_mem).2;have hq_eq : qAtom a=π (pAtom a ha):=by simp [qAtom,ha]
            rw [hq_eq,hsecToLin_eq (secOf z) (pAtom a ha) (hpAtom_θ a ha)];have hp_nn : 0 ≤ pAtom a ha (secOf z):=by
              simp only [pAtom,LinearMap.smul_apply,smul_eq_mul];exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hθ_pos a.val ha a.prop.2))) (hsecOf_nn z a ha)
            linarith
        _=(∑ q ∈ v,c q)*μ₀ (secOf z):=(Finset.sum_mul _ _ _).symm
        _=μ₀ (secOf z):=by rw [hc_sum,one_mul]
    have heq:=hface_eq_of_sec z (secOf z) (hsecOf_nn z) (hsecOf_zero_iff z);obtain ⟨w₀,hw₀⟩:=hne_F;rw [← heq] at hw₀;ext w;rw [← heq];simp only [Set.mem_ofPred_eq];constructor
    · rintro ⟨hwP,hlw⟩;exact ⟨hwP,fun y' hy'=>hlw.symm ▸ hle_P y' hy'⟩
    · rintro ⟨hwP,hmax⟩
      exact ⟨hwP,le_antisymm (hle_P w hwP) (hw₀.2 ▸ hmax w₀ hw₀.1)⟩
  have hface_order : ∀ z₁ z₂ : Interval cs x y,BruhatLE cs z₁.val z₂.val↔faceSet z₁ ⊆ faceSet z₂:=by
    intro z₁ z₂;constructor
    · intro h12
      apply convexHull_mono;have hsub : Atoms.filter (fun a=>BruhatLE cs a.val z₁.val) ⊆
          Atoms.filter (fun a=>BruhatLE cs a.val z₂.val):=fun a ha=>by
        simp only [Finset.mem_filter] at ha ⊢;exact ⟨ha.1,p2 cs ha.2 h12⟩
      exact_mod_cast Finset.image_subset_image hsub
    · intro hsub
      apply w4 cs hlat (cs.length z₁.val - cs.length x) z₁.prop.1 z₁.prop.2 z₂.prop.1 z₂.prop.2 rfl;intro a ha haz₁
      let aI : Interval cs x y:=⟨a,ha.1,p2 cs haz₁ z₁.prop.2⟩
      have hq_in1 : qAtom aI ∈ faceSet z₁ :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem qAtom
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,haz₁⟩)))
      have hq_in2 : qAtom aI ∈ faceSet z₂:=hsub hq_in1;rw [← hface_eq_of_sec z₂ (secOf z₂) (hsecOf_nn z₂) (hsecOf_zero_iff z₂)] at hq_in2;have hl_eq:=hq_in2.2;have hq_eq : qAtom aI=π (pAtom aI ha):=by dsimp only [qAtom];rw [dif_pos ha]
      rw [hq_eq,hsecToLin_eq (secOf z₂) (pAtom aI ha) (hpAtom_θ aI ha)] at hl_eq;have hp0 : pAtom aI ha (secOf z₂)=0:=by linarith
      simp only [pAtom,LinearMap.smul_apply,smul_eq_mul] at hp0;have hl0:=(mul_eq_zero.mp hp0).resolve_left (inv_ne_zero (ne_of_gt (hθ_pos a ha aI.prop.2)));exact (hsecOf_zero_iff z₂ aI ha).mp hl0
  let toFace : Interval cs x y → Face P:=fun z=>⟨faceSet z,hface_exposed z⟩
  have htoFace_inj : Function.Injective toFace:=by
    intro z₁ z₂ heq;have hval : faceSet z₁=faceSet z₂:=congrArg Subtype.val heq;have h12 : BruhatLE cs z₁.val z₂.val:=(hface_order z₁ z₂).mpr (le_of_eq hval);have h21 : BruhatLE cs z₂.val z₁.val:=(hface_order z₂ z₁).mpr (le_of_eq hval.symm)
    exact Subtype.ext (p9 cs h12
      (le_antisymm (pa cs h12) (pa cs h21)))
  have htoFace_surj : Function.Surjective toFace:=by
    intro ⟨F,hF_exp⟩;by_cases hF_empty : F=∅
    · refine ⟨⟨x,p7 cs x,hxy⟩,Subtype.ext ?_⟩
      change faceSet ⟨x,p7 cs x,hxy⟩=F;rw [hF_empty];have hempty : Atoms.filter (fun a=>BruhatLE cs a.val x)=∅:=by
        rw [Finset.filter_eq_empty_iff];intro a ha_mem hax;have ha : p3 cs x a.val:=(Finset.mem_filter.mp ha_mem).2;have h1:=ha.2;have h2:=pa cs hax;omega
      simp only [faceSet,hempty,Finset.image_empty,Finset.coe_empty,convexHull_empty]
    · have hF_ne : F.Nonempty:=Set.nonempty_iff_ne_empty.mpr hF_empty
      obtain ⟨l,hl_eq⟩:=hF_exp hF_ne;obtain ⟨q_max,hq_max_mem,hq_max_ge⟩:=Finset.exists_max_image v (fun q=>l q) hv_nonempty
      let M_val:=l q_max
      have hle_M : ∀ w ∈ P,l w ≤ M_val:=by
        intro w hw;dsimp only [P] at hw;rw [Finset.convexHull_eq] at hw;obtain ⟨c,hc_nn,hc_sum,rfl⟩:=hw;rw [v.centerMass_eq_of_sum_1 id hc_sum,map_sum]
        calc ∑ q ∈ v,l (c q • q)
            ≤ ∑ q ∈ v,c q*M_val:=by
              apply Finset.sum_le_sum;intro q hq;rw [map_smul,smul_eq_mul];exact mul_le_mul_of_nonneg_left (hq_max_ge q hq) (hc_nn q hq)
          _=(∑ q ∈ v,c q)*M_val:=(Finset.sum_mul _ _ _).symm
          _=M_val:=by rw [hc_sum,one_mul]
      have hF_eq_M : F={w ∈ P | l w=M_val}:=by
        ext w;rw [hl_eq];simp only [Set.mem_ofPred_eq];constructor
        · rintro ⟨hwP,hmax⟩
          exact ⟨hwP,le_antisymm (hle_M w hwP) (hmax q_max (subset_convexHull ℝ _ hq_max_mem))⟩
        · rintro ⟨hwP,hlw⟩
          exact ⟨hwP,fun y' hy'=>hlw.symm ▸ hle_M y' hy'⟩
      obtain ⟨φ,hφ⟩:=haff_to_sec (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) M_val;have hφ_nn : ∀ (a : W) (ha : p3 cs x a) (hay : BruhatLE cs a y),
          0 ≤ pk cs hxy ⟨x,p7 cs x,hxy⟩ ⟨a,ha.1,hay⟩ ha φ:=by
        intro a ha hay;have hq_mem : qAtom ⟨a,ha.1,hay⟩ ∈ v:=Finset.mem_image_of_mem _ (by simp [Atoms,ha])
        have h1:=hφ (pAtom ⟨a,ha.1,hay⟩ ha) (hpAtom_θ ⟨a,ha.1,hay⟩ ha);have h2 : π (pAtom ⟨a,ha.1,hay⟩ ha)=qAtom ⟨a,ha.1,hay⟩:=by simp [qAtom,ha]
        rw [h2] at h1;have hp_nn : 0 ≤ pAtom ⟨a,ha.1,hay⟩ ha φ:=by
          rw [h1];exact sub_nonneg.mpr (hq_max_ge _ hq_mem)
        simp only [pAtom,LinearMap.smul_apply,smul_eq_mul] at hp_nn;have hθp:=hθ_pos a ha hay;nlinarith [inv_pos.mpr hθp]
      obtain ⟨z,_,hz_iff⟩:=zh cs n hxy hlat rfl φ hφ_nn;refine ⟨z,Subtype.ext ?_⟩;change faceSet z=F;rw [hF_eq_M];have hconv:=zm v (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) M_val (fun q hq=>hq_max_ge q hq);have hfilt : v.filter (fun q=>(l : (Fin d → ℝ) →ₗ[ℝ] ℝ) q=M_val) =
          (Atoms.filter (fun a=>BruhatLE cs a.val z.val)).image qAtom:=by
        ext q;simp only [Finset.mem_filter,Finset.mem_image,v];constructor
        · rintro ⟨⟨a,ha_mem,rfl⟩,hle⟩
          have ha : p3 cs x a.val:=(Finset.mem_filter.mp ha_mem).2;have h1:=hφ (pAtom a ha) (hpAtom_θ a ha);have h2 : π (pAtom a ha)=qAtom a:=by simp [qAtom,ha]
          rw [h2] at h1;have hp0 : pAtom a ha φ=0:=by
            rw [h1];change M_val - l (qAtom a)=0;linarith [show l (qAtom a)=M_val from hle]
          simp only [pAtom,LinearMap.smul_apply,smul_eq_mul] at hp0;have hl0:=(mul_eq_zero.mp hp0).resolve_left (inv_ne_zero (ne_of_gt (hθ_pos a.val ha a.prop.2)));exact ⟨a,⟨ha_mem,(hz_iff a.val ha a.prop.2).mp hl0⟩,rfl⟩
        · rintro ⟨a,⟨ha_mem,haz⟩,rfl⟩
          refine ⟨⟨a,ha_mem,rfl⟩,?_⟩;have ha : p3 cs x a.val:=(Finset.mem_filter.mp ha_mem).2;have h1:=hφ (pAtom a ha) (hpAtom_θ a ha);have h2 : π (pAtom a ha)=qAtom a:=by simp [qAtom,ha]
          rw [h2] at h1;have hl0:=(hz_iff a.val ha a.prop.2).mpr haz;have hp0 : pAtom a ha φ=0:=by simp [pAtom,hl0]
          rw [hp0] at h1;have h1' : (0 : ℝ)=M_val - l (qAtom a):=h1;change l (qAtom a)=M_val;linarith
      rw [hfilt] at hconv;exact hconv.symm
  exact ⟨v,hv_nonempty,hspan,Equiv.ofBijective toFace ⟨htoFace_inj,htoFace_surj⟩,hface_order⟩
end Theorem11
end OMA.P_arxiv_2610_17798
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_17798.main :=
  OMA.P_arxiv_2610_17798.main_proof
