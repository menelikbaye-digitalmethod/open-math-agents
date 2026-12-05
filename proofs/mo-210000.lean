import OMAStatements.S_mo_210000

/- The coordinates are the coefficients of H, E, F in the split three-dimensional Lie algebra. -/
namespace VermaExample
noncomputable section
open Polynomial LieModule
open scoped TensorProduct

abbrev L := Fin 3 → ℂ
def bracket (x y : L) : L :=
  ![x 1 * y 2 - x 2 * y 1, 2*(x 0*y 1-x 1*y 0), 2*(x 2*y 0-x 0*y 2)]

local instance sl : LieRing L where
  bracket := bracket
  add_lie x y z := by funext i; fin_cases i <;> simp [bracket] <;> ring
  lie_add x y z := by funext i; fin_cases i <;> simp [bracket] <;> ring
  lie_self x := by funext i; fin_cases i <;> simp [bracket] <;> ring
  leibniz_lie x y z := by funext i; fin_cases i <;> simp [bracket] <;> ring

local instance : LieAlgebra ℂ L where
  lie_smul t x y := by
    change bracket x (t • y) = t • bracket x y
    funext i; fin_cases i <;> simp [bracket] <;> ring

def H : L := ![1,0,0]
def E : L := ![0,1,0]
def F : L := ![0,0,1]

theorem sltriple : IsSl2Triple H E F where
  h_ne_zero := by intro h; have : (1:ℂ) = 0 := congrFun h 0; exact one_ne_zero this
  lie_e_f := by change bracket E F = H; funext i; fin_cases i <;> norm_num [bracket,E,F,H] <;> rfl
  lie_h_e_nsmul := by change bracket H E = _; funext i; fin_cases i <;> norm_num [bracket,E,H] <;> rfl
  lie_h_f_nsmul := by change bracket H F = _; funext i; fin_cases i <;> norm_num [bracket,F,H] <;> rfl

theorem coords (x : L) : x = x 0 • H + x 1 • E + x 2 • F := by
  funext i; fin_cases i <;> simp [H,E,F]

theorem cancel_mem {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
    (N : LieSubmodule ℂ L M) {c : ℂ} {x : M} (hc : c ≠ 0) (hx : c • x ∈ N) : x ∈ N := by
  simpa [smul_smul,hc] using N.smul_mem c⁻¹ hx

theorem simple_sl : LieAlgebra.IsSimple ℂ L where
  non_abelian h := sltriple.h_ne_zero (sltriple.lie_e_f.symm.trans (h.trivial E F))
  eq_bot_or_eq_top N := by
    by_cases hn : N = ⊥
    · exact Or.inl hn
    right
    obtain ⟨x,hx,hne⟩ : ∃ x ∈ N, x ≠ 0 := by
      by_contra! no
      exact hn ((LieSubmodule.eq_bot_iff N).mpr no)
    have ee : ⁅E,⁅E,x⁆⁆ = (-2*x 2) • E := by
      change bracket E (bracket E x) = _
      funext i; fin_cases i <;> simp [bracket,E]
    have ff : ⁅F,⁅F,x⁆⁆ = (-2*x 1) • F := by
      change bracket F (bracket F x) = _
      funext i; fin_cases i <;> simp [bracket,F]
    have either : E ∈ N ∨ F ∈ N := by
      by_cases h2 : x 2 = 0
      · by_cases h1 : x 1 = 0
        · have h0 : x 0 ≠ 0 := fun h0 => hne (by rw [coords x,h0,h1,h2]; simp)
          have he : ⁅E,x⁆ = (-2*x 0) • E := by
            change bracket E x = _
            funext i; fin_cases i <;> simp [bracket,E,h2]
          exact Or.inl (cancel_mem N (mul_ne_zero (by norm_num) h0) (he ▸ N.lie_mem (x := E) hx))
        · exact Or.inr (cancel_mem N (mul_ne_zero (by norm_num) h1) (ff ▸ N.lie_mem (x := F) (N.lie_mem hx)))
      · exact Or.inl (cancel_mem N (mul_ne_zero (by norm_num) h2) (ee ▸ N.lie_mem (x := E) (N.lie_mem hx)))
    have hh : H ∈ N := by
      rcases either with h | h
      · rw [← sltriple.lie_e_f,← lie_skew E F]
        exact N.neg_mem (N.lie_mem h)
      · rw [← sltriple.lie_e_f]
        exact N.lie_mem h
    have he : E ∈ N := by
      apply cancel_mem N (c := (-2 : ℂ)) (by norm_num)
      have he : ⁅E,H⁆ = (-2 : ℂ) • E := by rw [← lie_skew E H,sltriple.lie_h_e_smul ℂ,neg_smul]
      rw [← he]; exact N.lie_mem hh
    have hf : F ∈ N := by
      apply cancel_mem N (c := (2 : ℂ)) (by norm_num)
      have hf : ⁅F,H⁆ = (2 : ℂ) • F := by rw [← lie_skew F H,sltriple.lie_lie_smul_f ℂ,neg_neg]
      rw [← hf]; exact N.lie_mem hh
    apply top_unique
    intro y _
    rw [coords y]
    exact N.add_mem (N.add_mem (N.smul_mem _ hh) (N.smul_mem _ he)) (N.smul_mem _ hf)

/- On polynomials, F multiplies by X and E lowers the degree. -/
def M (_ : ℂ) := Polynomial ℂ
  deriving CommRing, Algebra ℂ, Nontrivial

def act (a : ℂ) (x : L) (p : Polynomial ℂ) : Polynomial ℂ :=
  C (x 0) * (C a * p - 2 * X * derivative p) +
  C (x 1) * (C a * derivative p - X * derivative (derivative p)) + C (x 2) * X * p

theorem act_add_left (a : ℂ) (x y : L) (p : Polynomial ℂ) :
    act a (x+y) p = act a x p + act a y p := by simp [act]; ring

theorem act_add_right (a : ℂ) (x : L) (p q : Polynomial ℂ) :
    act a x (p+q) = act a x p + act a x q := by simp [act]; ring

set_option maxHeartbeats 3000000 in
theorem act_leibniz (a : ℂ) (x y : L) (p : Polynomial ℂ) :
    act a x (act a y p) = act a (bracket x y) p + act a y (act a x p) := by
  simp [act,bracket,derivative_mul]
  rw [show C (2 : ℂ) = (2 : Polynomial ℂ) from map_ofNat C 2]
  ring

local instance modRing (a : ℂ) : LieRingModule L (M a) where
  bracket := act a
  add_lie := act_add_left a
  lie_add := act_add_right a
  leibniz_lie := act_leibniz a

theorem act_smul_left (a r : ℂ) (x : L) (p : Polynomial ℂ) :
    act a (r • x) p = r • act a x p := by simp [act,smul_eq_C_mul]; ring

theorem act_smul_right (a r : ℂ) (x : L) (p : Polynomial ℂ) :
    act a x (r • p) = r • act a x p := by simp [act,smul_eq_C_mul,derivative_mul]; ring

local instance modLie (a : ℂ) : LieModule ℂ L (M a) where
  smul_lie := act_smul_left a
  lie_smul := act_smul_right a

def v (a : ℂ) (i : ℕ) : M a := (X ^ i : Polynomial ℂ)

theorem lower_zero (a : ℂ) : ⁅E, v a 0⁆ = 0 := by
  change act a E (X ^ 0) = 0
  simp [act,E]

theorem raise_v (a : ℂ) (n : ℕ) : ⁅F,v a n⁆ = v a (n+1) := by
  change act a F (X ^ n) = X ^ (n+1)
  simp [act,F,pow_succ']

theorem v_string (a : ℂ) (n : ℕ) :
    (toEnd ℂ L (M a) F ^ n) (v a 0) = v a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, toEnd_apply_apply, raise_v]

theorem vprim (a : ℂ) : sltriple.HasPrimitiveVectorWith (v a 0) a where
  ne_zero := by change (X ^ 0 : Polynomial ℂ) ≠ 0; simp
  lie_h := by
    change act a H (X ^ 0) = a • (X ^ 0 : Polynomial ℂ)
    simp [act,H,Polynomial.smul_eq_C_mul]
  lie_e := lower_zero a

theorem lower_succ (a : ℂ) (n : ℕ) :
    ⁅E,v a (n+1)⁆ = ((n+1 : ℂ)*(a-n)) • v a n := by
  simpa only [v_string] using (vprim a).lie_e_pow_succ_toEnd_f n

theorem weight_v (a : ℂ) (n : ℕ) : ⁅H,v a n⁆ = (a-2*n) • v a n := by
  simpa only [v_string] using (vprim a).lie_h_pow_toEnd_f n

theorem mul_mem (a : ℂ) (N : LieSubmodule ℂ L (M a)) {p : Polynomial ℂ} (hp : (p : M a) ∈ N)
    (q : Polynomial ℂ) : ((q * p : Polynomial ℂ) : M a) ∈ N := by
  induction q using Polynomial.induction_on' with
  | add r s hr hs => rw [add_mul]; exact N.add_mem hr hs
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul]
    apply N.smul_mem
    induction i with
    | zero => rw [pow_zero,one_mul]; exact hp
    | succ n ih =>
      have hh := N.lie_mem (x := F) ih
      change act a F (X ^ n * p) ∈ N at hh
      rw [pow_succ',mul_assoc]
      change ((X * (X ^ n * p) : Polynomial ℂ) : M a) ∈ N
      have eq : act a F (X ^ n * p) = X * (X ^ n * p) := by simp [act,F]
      rw [eq] at hh; exact hh

theorem indecomp (P Q : LieSubmodule ℂ L (M 0)) (h : IsCompl P Q) : P = ⊥ ∨ Q = ⊥ := by
  by_contra! hh
  obtain ⟨p,hp,hp0⟩ : ∃ p ∈ P, p ≠ 0 := by
    by_contra! no; exact hh.1 ((LieSubmodule.eq_bot_iff P).mpr no)
  obtain ⟨q,hq,hq0⟩ : ∃ q ∈ Q, q ≠ 0 := by
    by_contra! no; exact hh.2 ((LieSubmodule.eq_bot_iff Q).mpr no)
  have hboth : (p*q : Polynomial ℂ) ∈ P ⊓ Q :=
    ⟨mul_comm (p : Polynomial ℂ) q ▸ mul_mem 0 P hp q, mul_mem 0 Q hq p⟩
  rw [h.inf_eq_bot] at hboth
  exact mul_ne_zero (M₀ := Polynomial ℂ) hp0 hq0 hboth

theorem reducible : ∃ P : LieSubmodule ℂ L (M 0), P ≠ ⊥ ∧ P ≠ ⊤ := by
  let P : LieSubmodule ℂ L (M 0) := {
    toSubmodule := LinearMap.ker (Polynomial.lcoeff ℂ 0)
    lie_mem := by
      intro x p hp
      change Polynomial ℂ at p
      change coeff p 0 = 0 at hp
      change coeff (act 0 x p) 0 = 0
      simp [act,coeff_mul] }
  refine ⟨P,?_,?_⟩
  · intro hb
    have hm : (X : Polynomial ℂ) ∈ P := by change coeff X 0 = 0; simp
    rw [hb] at hm
    exact X_ne_zero hm
  · intro ht
    have hm : (1 : Polynomial ℂ) ∈ P := ht ▸ trivial
    change (1 : Polynomial ℂ).coeff 0 = 0 at hm
    simp at hm
theorem lower_coeff (a : ℂ) (p : Polynomial ℂ) (i : ℕ) :
    (act a E p).coeff i = ((i:ℂ)+1)*(a-i)*p.coeff (i+1) := by
  cases i with
  | zero => simp [act,E,coeff_derivative]
  | succ n => simp [act,E,coeff_derivative,coeff_X_mul,Nat.cast_succ]; ring

/- For a nonintegral highest weight every nonconstant leading term survives application of E. -/
theorem simple_M (a : ℂ) (ha : ∀ n : ℕ, a ≠ (n : ℂ)) :
    IsSimpleOrder (LieSubmodule ℂ L (M a)) where
  eq_bot_or_eq_top N := by
    by_cases h : N = ⊥
    · exact Or.inl h
    right
    have one_of : ∀ d (p : Polynomial ℂ), p.natDegree = d → p ≠ 0 →
        (p : M a) ∈ N → (1 : M a) ∈ N := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro p hd hp hm
        have hlead := (leadingCoeff_ne_zero.mpr hp)
        rw [← coeff_natDegree, hd] at hlead
        cases d with
        | zero =>
          apply cancel_mem N hlead
          change p.coeff 0 • (1 : Polynomial ℂ) ∈ N
          rw [smul_eq_C_mul,mul_one, ← eq_C_of_natDegree_eq_zero hd]
          exact hm
        | succ d =>
          let q := act a E p
          have hq : q.coeff d ≠ 0 := by
            dsimp [q]; rw [lower_coeff]
            exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero d) (sub_ne_zero.mpr (ha d))) hlead
          have hdq : q.natDegree ≤ d := by
            apply natDegree_le_iff_coeff_eq_zero.mpr
            intro i hi; dsimp [q]; rw [lower_coeff,coeff_eq_zero_of_natDegree_lt (show p.natDegree < i+1 by omega),mul_zero]
          apply ih q.natDegree (by omega) q rfl
          · exact fun h0 => hq (by simp [h0])
          · exact N.lie_mem (x := E) hm
    have ex : ∃ p ∈ N, p ≠ 0 := by
      by_contra! no; exact h ((LieSubmodule.eq_bot_iff N).mpr no)
    obtain ⟨p,hp,hp0⟩ := ex
    have h1 := one_of _ p rfl hp0 hp
    apply top_unique; intro q _
    have hx := mul_mem a N (p := (1 : Polynomial ℂ)) h1 q
    exact (congrArg (fun x : Polynomial ℂ => (x : M a) ∈ N) (mul_one (q : Polynomial ℂ))).mp hx

theorem monomial_ind {a : ℂ} {P : M a → Prop}
    (add : ∀ p q, P p → P q → P (p+q))
    (basis : ∀ c : ℂ, ∀ n, P (c • v a n)) (p : M a) : P p := by
  change Polynomial ℂ at p
  induction p using Polynomial.induction_on' with
  | add r s hr hs => exact add r s hr hs
  | monomial i c =>
    have eq : (c • v a i : M a) = monomial i c := by
      change c • (X^i : Polynomial ℂ) = monomial i c
      rw [smul_eq_C_mul,C_mul_X_pow_eq_monomial]
    rw [← eq]; exact basis c i

section Strings
variable {T : Type*} [AddCommGroup T] [Module ℂ T] [LieRingModule L T] [LieModule ℂ L T]

def str (w : T) (n : ℕ) : T := (toEnd ℂ L T F ^ n) w

def send (a : ℂ) (w : T) : M a →ₗ[ℂ] T :=
  (Polynomial.basisMonomials ℂ).constr ℂ (str w)

theorem send_v (a : ℂ) (w : T) (n : ℕ) : send a w (v a n) = str w n := by
  change ((Polynomial.basisMonomials ℂ).constr ℂ (str w)) (X ^ n) = str w n
  have h := (Polynomial.basisMonomials ℂ).constr_basis ℂ (str w) n
  rw [Polynomial.coe_basisMonomials] at h
  simpa only [← C_mul_X_pow_eq_monomial,map_one,one_mul] using h

theorem send_basis_lie {a : ℂ} {w : T} (hw : sltriple.HasPrimitiveVectorWith w a)
    (x : L) (n : ℕ) : send a w ⁅x,v a n⁆ = ⁅x,send a w (v a n)⁆ := by
  have he : send a w ⁅E,v a n⁆ = ⁅E,str w n⁆ := by
    cases n with
    | zero => rw [lower_zero,map_zero]; exact hw.lie_e.symm
    | succ k =>
      rw [lower_succ,map_smul,send_v]
      exact (hw.lie_e_pow_succ_toEnd_f k).symm
  have hh : send a w ⁅H,v a n⁆ = ⁅H,str w n⁆ := by
    rw [weight_v,map_smul,send_v]; exact (hw.lie_h_pow_toEnd_f n).symm
  have hf : send a w ⁅F,v a n⁆ = ⁅F,str w n⁆ := by
    rw [raise_v,send_v]; exact (hw.lie_f_pow_toEnd_f n).symm
  rw [coords x]
  simp only [add_lie,smul_lie,map_smul,map_add,he,hh,hf,send_v]

def sendHom {a : ℂ} {w : T} (hw : sltriple.HasPrimitiveVectorWith w a) :
    M a →ₗ⁅ℂ,L⁆ T where
  toLinearMap := send a w
  map_lie' := by
    intro x p
    change send a w ⁅x,p⁆ = ⁅x,send a w p⁆
    induction p using monomial_ind with
    | add r s hr hs => simp only [lie_add,map_add,hr,hs]
    | basis c n => simp only [lie_smul,map_smul,send_basis_lie hw]

theorem range_atom {a : ℂ} {w : T} (hw : sltriple.HasPrimitiveVectorWith w a)
    (ha : ∀ n : ℕ, a ≠ (n : ℂ)) : IsAtom (sendHom hw).range := by
  let f := sendHom hw
  have hf (n : ℕ) : f (v a n) = str w n := send_v a w n
  constructor
  · intro heq
    have hw' : w ∈ f.range := (f.mem_range w).mpr ⟨v a 0,hf 0⟩
    change f.range = ⊥ at heq
    rw [heq] at hw'
    exact hw.ne_zero hw'
  · intro N hN
    change N < f.range at hN
    rcases (simple_M a ha).eq_bot_or_eq_top (N.comap f) with hb | ht
    · apply (LieSubmodule.eq_bot_iff N).mpr
      intro z hz
      obtain ⟨p,rfl⟩ := (f.mem_range z).mp (hN.le hz)
      have hm : p ∈ N.comap f := hz
      rw [hb] at hm
      have h0 : p = 0 := hm
      rw [h0,map_zero]
    · exfalso
      apply hN.not_ge
      intro z hz
      obtain ⟨p,rfl⟩ := (f.mem_range z).mp hz
      apply LieSubmodule.mem_comap.mp
      rw [ht]; trivial

theorem str_mem_atoms {a : ℂ} {w : T} (hw : sltriple.HasPrimitiveVectorWith w a)
    (ha : ∀ n : ℕ, a ≠ (n : ℂ)) (n : ℕ) :
    str w n ∈ sSup {P : LieSubmodule ℂ L T | IsAtom P} := by
  apply (le_sSup (s := {P : LieSubmodule ℂ L T | IsAtom P}) (a := (sendHom hw).range) (range_atom hw ha))
  exact ((sendHom hw).mem_range _).mpr ⟨v a n,send_v a w n⟩

end Strings

def wt (d : ℕ) : ℂ := 1/2 - 2*d

theorem nonint (j n : ℕ) : wt j ≠ (n : ℂ) := by
  intro h
  unfold wt at h
  have he : (1 : ℂ) = 4 * j + 2 * n := by linear_combination 2*h
  have hn : (1 : ℕ) = 4 * j + 2 * n := by exact_mod_cast he
  omega

section Levels
variable (T : Type*) [AddCommGroup T] [Module ℂ T] [LieRingModule L T] [LieModule ℂ L T]

/- Level d is spanned by length-k strings based at primitive vectors of weight wt j, with j+k=d. -/
def level (d : ℕ) : Submodule ℂ T := Submodule.span ℂ
  {z | ∃ (j k : ℕ) (w : T), j+k=d ∧ sltriple.HasPrimitiveVectorWith w (wt j) ∧ z=str w k}

variable {T}
theorem level_str {d j k : ℕ} {w : T} (hd : j+k=d) (hw : sltriple.HasPrimitiveVectorWith w (wt j)) :
    str w k ∈ level T d :=
  Submodule.subset_span ⟨j,k,w,hd,hw,rfl⟩

theorem level_prim {d : ℕ} {z : T} (hh : ⁅H,z⁆ = wt d • z) (he : ⁅E,z⁆ = 0) : z ∈ level T d := by
  by_cases hz : z = 0
  · rw [hz]; exact (level T d).zero_mem
  · exact level_str (j := d) (k := 0) (by omega) ⟨hz,hh,he⟩

theorem level_weight {d : ℕ} {z : T} (hz : z ∈ level T d) : ⁅H,z⁆ = wt d • z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,k,w,rfl,hw,rfl⟩ := hx
    have h : wt j - 2*k = wt (j+k) := by simp [wt,Nat.cast_add]; ring
    rw [← h]; exact hw.lie_h_pow_toEnd_f k
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add,hx,hy,smul_add]
  | smul c x _ hx => rw [lie_smul,hx,smul_comm]

theorem level_lift {d : ℕ} {z : T} (hz : z ∈ level T d) :
    ∃ y ∈ level T (d+1), ⁅E,y⁆ = z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,k,w,hjk,hw,rfl⟩ := hx
    let c : ℂ := ((k:ℂ)+1)*(wt j - k)
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (sub_ne_zero.mpr (nonint j k))
    refine ⟨c⁻¹ • str w (k+1), (level T (d+1)).smul_mem _ (level_str (by omega) hw), ?_⟩
    rw [lie_smul,show ⁅E,str w (k+1)⁆ = c • str w k from hw.lie_e_pow_succ_toEnd_f k,smul_smul,inv_mul_cancel₀ hc,one_smul]
  | zero => exact ⟨0,(level T _).zero_mem,lie_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,rfl⟩ := hx; obtain ⟨v,hv,rfl⟩ := hy
    exact ⟨u+v,(level T _).add_mem hu hv,lie_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    exact ⟨c • u,(level T _).smul_mem _ hu,lie_smul _ _ _⟩

theorem level_step {d : ℕ} {z : T} (hh : ⁅H,z⁆ = wt (d+1) • z)
    (he : ⁅E,z⁆ ∈ level T d) : z ∈ level T (d+1) := by
  obtain ⟨y,hy,hey⟩ := level_lift he
  have hdiff : z-y ∈ level T (d+1) := level_prim (by rw [lie_sub,hh,level_weight hy,smul_sub])
    (by rw [lie_sub,hey,sub_self])
  simpa only [sub_add_cancel] using (level T (d+1)).add_mem hdiff hy

theorem level_atoms {d : ℕ} {z : T} (hz : z ∈ level T d) :
    z ∈ sSup {P : LieSubmodule ℂ L T | IsAtom P} := by
  let N := sSup {P : LieSubmodule ℂ L T | IsAtom P}
  change z ∈ N
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,k,w,_,hw,rfl⟩ := hx; exact str_mem_atoms hw (nonint j) k
  | zero => exact N.zero_mem
  | add x y _ _ hx hy => exact N.add_mem hx hy
  | smul c x _ hx => exact N.smul_mem _ hx

end Levels
abbrev A := M (wt 0)
abbrev B := M 0
abbrev T := A ⊗[ℂ] B

theorem pure_weight (i j : ℕ) : ⁅H, v (wt 0) i ⊗ₜ[ℂ] v 0 j⁆ =
    wt (i+j) • (v (wt 0) i ⊗ₜ[ℂ] v 0 j) := by
  rw [TensorProduct.LieModule.lie_tmul_right,weight_v,weight_v,← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul,← add_smul]
  congr 1
  simp [wt,Nat.cast_add]; ring

theorem pure_level (d : ℕ) : ∀ i j, i+j=d →
    v (wt 0) i ⊗ₜ[ℂ] v 0 j ∈ level T d := by
  induction d with
  | zero =>
    intro i j hd
    obtain rfl : i=0 := by omega
    obtain rfl : j=0 := by omega
    apply level_prim (pure_weight 0 0)
    simp [TensorProduct.LieModule.lie_tmul_right,lower_zero]
  | succ d ih =>
    intro i j hd
    apply level_step (hd ▸ pure_weight i j)
    rw [TensorProduct.LieModule.lie_tmul_right]
    apply (level T d).add_mem
    · cases i with
      | zero => rw [lower_zero,TensorProduct.zero_tmul]; exact (level T d).zero_mem
      | succ i =>
        rw [lower_succ,← TensorProduct.smul_tmul']
        exact (level T d).smul_mem _ (ih i j (by omega))
    · cases j with
      | zero => rw [lower_zero,TensorProduct.tmul_zero]; exact (level T d).zero_mem
      | succ j =>
        rw [lower_succ,TensorProduct.tmul_smul]
        exact (level T d).smul_mem _ (ih i j (by omega))

theorem tensor_atoms : sSup {P : LieSubmodule ℂ L T | IsAtom P} = ⊤ := by
  let N := sSup {P : LieSubmodule ℂ L T | IsAtom P}
  apply top_unique
  intro z hz
  clear hz
  change z ∈ N
  induction z using TensorProduct.induction_on with
  | zero => exact N.zero_mem
  | add z t hz ht => exact N.add_mem hz ht
  | tmul p q =>
    induction p using monomial_ind with
    | add p r hp hr => rw [TensorProduct.add_tmul]; exact N.add_mem hp hr
    | basis c i =>
      rw [← TensorProduct.smul_tmul']
      apply N.smul_mem
      induction q using monomial_ind with
      | add q r hq hr => rw [TensorProduct.tmul_add]; exact N.add_mem hq hr
      | basis e j =>
        rw [TensorProduct.tmul_smul]
        exact N.smul_mem _ (level_atoms (pure_level (i+j) i j rfl))

theorem verma_example : type_of% @OMA.S_mo_210000.main := by
  let _ : LieAlgebra.IsSimple ℂ L := simple_sl
  refine ⟨ℂ, inferInstance, L, sl, inferInstance, inferInstance, inferInstance, inferInstance,
    A, B, inferInstance, inferInstance, inferInstance, inferInstance,
    modRing (wt 0), modRing 0, modLie (wt 0), modLie 0, inferInstance,
    simple_M (wt 0) (nonint 0), reducible, indecomp, tensor_atoms⟩

end
end VermaExample


theorem OMA.solution : type_of% @OMA.S_mo_210000.main := by
  exact VermaExample.verma_example
