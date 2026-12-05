import OMAStatements.S_mo_457138

/-! Real-rootedness by a polynomial differential recurrence with a second variable.
The weighted product rule recovers the stated binomial convolution.
Strict half-plane preservation follows from the logarithmic derivative. -/
open Polynomial
namespace Ferroni

noncomputable section
/-- Weighted differentiation of a polynomial in the auxiliary variable. -/
def L (h w : ℂ) (f : ℂ[X]) : ℂ[X] :=
  (1+C h*X-X^2)*derivative f - C w*X*f

def jet (h w : ℂ) (f : ℂ[X]) : ℕ → ℂ[X]
  | 0 => f
  | n+1 => L h (w+n) (jet h w f n)

private lemma L_add (h w : ℂ) (f g : ℂ[X]) : L h w (f+g) = L h w f + L h w g := by
  simp only [L,map_add]; ring

private lemma L_const (h w a : ℂ) (f : ℂ[X]) : L h w (C a*f) = C a*L h w f := by
  simp only [L,derivative_mul,derivative_C,zero_mul,zero_add]; ring

private lemma L_prod (h u v : ℂ) (f g : ℂ[X]) :
    L h (u+v) (f*g) = L h u f*g + f*L h v g := by
  simp only [L,derivative_mul,map_add]; ring

private lemma L_sum {ι : Type*} (h w : ℂ) (s : Finset ι) (f : ι → ℂ[X]) :
    L h w (∑ i ∈ s, f i) = ∑ i ∈ s, L h w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L]
  | insert i s hi ih => simp [hi,L_add,ih]

private lemma jet_shift (h w : ℂ) (f : ℂ[X]) (n : ℕ) :
    jet h w f (n+1) = jet h (w+1) (L h w f) n := by
  induction n with
  | zero => simp [jet]
  | succ n ih => rw [jet,ih,jet]; push_cast; congr 1; ring

private lemma jet_const (h w a : ℂ) (f : ℂ[X]) (n : ℕ) :
    jet h w (C a*f) n = C a*jet h w f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jet,ih,L_const,← jet]

private lemma jet_add (h w : ℂ) (f g : ℂ[X]) (n : ℕ) :
    jet h w (f+g) n = jet h w f n + jet h w g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jet,ih,L_add,← jet,← jet]

private lemma jet_prod (h u v : ℂ) (f g : ℂ[X]) (n : ℕ) :
    jet h (u+v) (f*g) n = ∑ j ∈ Finset.range (n+1),
      C (n.choose j : ℂ)*jet h u f j * jet h v g (n-j) := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    rw [jet,ih,L_sum]
    have step (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
        L h (u+v+n) (C (n.choose j : ℂ)*jet h u f j*jet h v g (n-j)) =
          C (n.choose j : ℂ)*jet h u f (j+1)*jet h v g (n-j) +
          C (n.choose j : ℂ)*jet h u f j*jet h v g (n+1-j) := by
      have hj' : j≤n := by simpa using hj
      have hw : u+v+(n:ℂ) = (u+j)+(v+((n-j:ℕ):ℂ)) := by rw [Nat.cast_sub hj']; ring
      rw [mul_assoc,L_const,hw,L_prod]
      rw [show n+1-j=(n-j)+1 by omega,jet,jet]; ring
    rw [Finset.sum_congr rfl step,Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (n := n+1) (f := fun j => C ((n+1).choose j : ℂ)*jet h u f j*jet h v g (n+1-j))]
    simp only [Nat.choose_zero_right,Nat.cast_one,map_one,one_mul,Nat.sub_zero,Nat.add_sub_add_right]
    simp_rw [Nat.choose_succ_succ,Nat.cast_add,map_add,add_mul,Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (n:=n) (f := fun j => C (n.choose j : ℂ)*jet h u f j*jet h v g (n+1-j)),
        Finset.sum_range_succ (n:=n) (f := fun j => C (n.choose (j+1) : ℂ)*jet h u f (j+1)*jet h v g (n-j))]
    simp only [Nat.choose_succ_self,Nat.cast_zero,map_zero,zero_mul,add_zero,Nat.choose_zero_right,Nat.cast_one,map_one,one_mul,Nat.sub_zero,Nat.add_sub_add_right]
    abel

open OMA.S_mo_457138
private def B (h : ℂ) (n : ℕ) := jet h (-1) 1 n
private def b (h : ℂ) (n : ℕ) := (B h n).eval 0

private lemma B_one (h : ℂ) : B h 1 = X := by simp [B,jet,L]
private lemma B_two (h : ℂ) : B h 2 = 1+C h*X-X^2 := by
  norm_num [B,jet,L]
private lemma B_shift (h : ℂ) (n : ℕ) : B h (n+1) = jet h 0 X n := by
  rw [B,jet_shift]; simp [L]
private lemma jet_zero (h w : ℂ) (n : ℕ) : jet h w 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [jet,ih,L]
private lemma jet_one (h : ℂ) (n : ℕ) : jet h 0 1 (n+1) = 0 := by
  rw [jet_shift]; simp [L,jet_zero]

private lemma square_jet (h : ℂ) (k : ℕ) :
    jet h (-2) 1 (k+3) = C (2*h)*B h (k+2) := by
  rw [jet_shift,jet_shift]
  have hbase : L h (-2+1) (L h (-2) 1) = C 2*(1+C h*X) := by
    norm_num [L,derivative_mul,Polynomial.C_ofNat]; ring
  rw [hbase]; norm_num
  rw [jet_const,jet_add,jet_one,jet_const,B_shift]; simp [mul_assoc]

private def inner (n : ℕ) (v : ℕ → ℂ) := ∑ j : Fin n,
  if 2 ≤ j.val ∧ j.val+2 ≤ n then (n.choose j.val : ℂ)*v j.val*v (n-j.val) else 0

private lemma b_rec (h : ℂ) (k : ℕ) :
    2*b h (k+3)+inner (k+3) (b h) = 2*h*b h (k+2) := by
  let n := k+3
  have hjet := congrArg (Polynomial.eval 0) (jet_prod h (-1) (-1) 1 1 n)
  simp only [show (-1:ℂ)+ -1 = -2 by norm_num,one_mul] at hjet
  rw [show n=k+3 from rfl,square_jet] at hjet
  simp only [eval_mul,eval_C,eval_finsetSum] at hjet
  change 2*h*b h (k+2) = ∑ j ∈ Finset.range (n+1), (n.choose j : ℂ)*b h j*b h (n-j) at hjet
  rw [Finset.sum_range_succ] at hjet
  have hb0 : b h 0=1 := by simp [b,B,jet]
  have hb1 : b h 1=0 := by simp [b,B_one]
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,hb0,mul_one] at hjet
  have split (j : ℕ) (hj : j ∈ Finset.range n) :
      (n.choose j : ℂ)*b h j*b h (n-j) = (if j=0 then b h n else 0) +
      (if 2≤j ∧ j+2≤n then (n.choose j : ℂ)*b h j*b h (n-j) else 0) := by
    have hj' := Finset.mem_range.mp hj
    split_ifs with hz ha ha
    · omega
    · subst j; simp [hb0]
    · simp
    · rcases (show j=1 ∨ n-j=1 by omega) with hh|hh <;> simp [hh,hb1]
  rw [Finset.sum_congr rfl split,Finset.sum_add_distrib] at hjet
  simp only [Finset.sum_ite_eq',Finset.mem_range,show 0<n by dsimp [n]; omega,if_true] at hjet
  unfold inner
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if 2≤j ∧ j+2≤n then (n.choose j:ℂ)*b h j*b h (n-j) else 0)]
  change 2*b h n + _ = _
  linear_combination -hjet

private def ev (t : ℂ) (n : ℕ) := (p n).eval₂ (algebraMap ℝ ℂ) t

private lemma ev_rec (t : ℂ) (n : ℕ) (hn : 3 ≤ n) :
    ev t n = ev t (n-1) + (t/2)*inner n (ev t) := by
  unfold ev; conv_lhs => rw [p, dif_neg (by omega)]
  simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_finsetSum,inner]
  simp [apply_ite,eval₂_mul] <;> first | left; ring | ring

private lemma L_degree_pos (h : ℂ) (k : ℕ) {f : ℂ[X]} (hd : 0 < f.natDegree) :
    0 < (L h k f).natDegree := by
  obtain ⟨d,hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  change f.natDegree = d+1 at hd'
  have h0 : f.coeff (d+1) ≠ 0 := by rw [← hd']; exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hd)
  have hh : f.derivative.natDegree < d+1 := by rw [← hd']; exact natDegree_derivative_lt (by omega)
  have he : L h k f = f.derivative + C h*(f.derivative*X) - f.derivative*X^2 - C (k:ℂ)*(f*X) := by unfold L; ring
  have hc : (L h k f).coeff (d+2) = -((d:ℂ)+1+k)*f.coeff (d+1) := by
    rw [he]; simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X,coeff_mul_X_pow,coeff_eq_zero_of_natDegree_lt (show f.derivative.natDegree < d+2 by omega),coeff_eq_zero_of_natDegree_lt hh,coeff_derivative]; push_cast; ring
  have hn : (L h k f).coeff (d+2) ≠ 0 := by rw [hc]; apply mul_ne_zero _ h0; apply neg_ne_zero.mpr; exact_mod_cast (show d+1+k ≠ 0 by omega)
  have := le_natDegree_of_ne_zero hn; omega

private lemma log_im_neg {f : ℂ[X]} (hd : 0<f.natDegree)
    (hs : ∀ x : ℂ, 0≤x.im → f.eval x ≠ 0) {x : ℂ} (hx : 0≤x.im) :
    (f.derivative.eval x / f.eval x).im < 0 := by
  rw [(IsAlgClosed.splits f).eval_derivative_div_eval_of_ne_zero (hs x hx)]
  have hr : f.roots ≠ 0 := (IsAlgClosed.splits f).roots_ne_zero (by simpa using hd.ne')
  have hterm (v : ℂ) (hv : v ∈ f.roots) : (1 / (x-v)).im < 0 := by
    have hv' : v.im < 0 := by
      by_contra! hh; exact hs v hh (isRoot_of_mem_roots hv)
    have hpos : 0 < (x-v).im := by simpa using sub_pos.mpr (lt_of_lt_of_le hv' hx)
    have hn : x-v ≠ 0 := by rintro h; simp [h] at hpos
    rw [one_div,Complex.inv_im]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (Complex.normSq_pos.mpr hn)
  generalize heq : f.roots = s at hr hterm ⊢
  clear heq
  induction s using Multiset.induction with
  | empty => contradiction
  | cons v s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Complex.add_im]
    have hv := hterm v (Multiset.mem_cons_self _ _)
    by_cases h : s=0
    · simpa [h] using hv
    · have ht := ih h (fun z hz => hterm z (Multiset.mem_cons_of_mem hz)); linarith

private lemma L_stable (h : ℂ) (hh : h.im < 0) (k : ℕ) (hk : 0<k)
    {f : ℂ[X]} (hd : 0<f.natDegree) (hs : ∀ x : ℂ, 0 ≤ x.im → f.eval x ≠ 0)
    (x : ℂ) (hx : 0 ≤ x.im) : (L h k f).eval x ≠ 0 := by
  intro he
  have hl := log_im_neg hd hs hx
  simp only [L,eval_sub,eval_mul,eval_add,eval_one,eval_C,eval_X,eval_pow] at he
  by_cases hx0 : x=0
  · subst x; simp at he; simp [he] at hl
  let b : ℂ := x⁻¹+h-x
  have hb : b.im < 0 := by
    change x⁻¹.im + h.im - x.im < 0; rw [Complex.inv_im]
    have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (Complex.normSq_nonneg x); linarith
  have hb0 : b≠0 := by rintro e; simp [e] at hb
  have hv : x*b=1+h*x-x^2 := by dsimp [b]; field_simp
  have hh' : f.derivative.eval x / f.eval x = (k:ℂ)/b := by
    apply (div_eq_div_iff (hs x hx) hb0).mpr
    apply mul_left_cancel₀ hx0
    linear_combination (norm := ring_nf) he + (f.derivative.eval x)*hv
  have hpos : 0 < ((k:ℂ)/b).im := by
    rw [div_eq_mul_inv,Complex.mul_im,Complex.inv_im]; simp only [Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
    exact mul_pos (by exact_mod_cast hk) (div_pos (neg_pos.mpr hb) (Complex.normSq_pos.mpr hb0))
  rw [hh'] at hl; linarith

private lemma all_stable (h : ℂ) (hh : h.im < 0) (k : ℕ) :
    0 < (B h (k+2)).natDegree ∧ ∀ x : ℂ, 0≤x.im → (B h (k+2)).eval x ≠ 0 := by
  induction k with
  | zero =>
    rw [Nat.zero_add,B_two]
    constructor
    · have hc : ((1+C h*X-X^2 : ℂ[X]).coeff 2) ≠ 0 := by simp [coeff_sub,coeff_add,coeff_one]
      have := le_natDegree_of_ne_zero hc; omega
    · intro x hx he
      simp only [eval_sub,eval_add,eval_one,eval_mul,eval_C,eval_X,eval_pow] at he
      have hx0 : x≠0 := by rintro rfl; simp at he
      have hz : x⁻¹+h-x=0 := by field_simp; linear_combination he
      have hi := congrArg Complex.im hz
      simp only [Complex.sub_im,Complex.add_im,Complex.inv_im,Complex.zero_im] at hi
      have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (Complex.normSq_nonneg x); linarith
  | succ k ih =>
    change 0 < (L h (-1+(k+2:ℕ)) (B h (k+2))).natDegree ∧ _
    have hw : (-1:ℂ)+(k+2:ℕ)=(k+1:ℕ) := by push_cast; ring
    change _ ∧ ∀ x : ℂ, 0≤x.im → (L h (-1+(k+2:ℕ)) (B h (k+2))).eval x ≠ 0
    rw [hw]; exact ⟨L_degree_pos h _ ih.1, L_stable h hh _ (by omega) ih.1 ih.2⟩

private lemma scale (h t : ℂ) (ht : t*h^2 = -1) (n : ℕ) (hn : 2≤n) :
    h^n*ev t n = h^2*b h n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n; · omega
    rcases n with _|n; · omega
    rcases n with _|k
    · simp [ev,p,b,B_two]
    let n := k+3
    change h^n*ev t n = h^2*b h n
    have hsum : h^n * inner n (ev t) = h^4 * inner n (b h) := by
      unfold inner; rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; split_ifs with hj
      · have hsub : j.val+(n-j.val)=n := by omega
        calc
          _ = (n.choose j.val:ℂ)*(h^j.val*ev t j.val)*(h^(n-j.val)*ev t (n-j.val)) := by rw [show h^n=h^j.val*h^(n-j.val) by rw [← pow_add,hsub]]; ring
          _ = _ := by rw [ih j.val (by change _<n; omega) hj.1,ih (n-j.val) (by change _<n; omega) (by omega)]; ring
      · ring
    have hprev := ih (k+2) (by omega) (by omega)
    have hpow : h^n = h*h^(k+2) := pow_succ' h _
    have hp : h^n * ev t (n-1) = h^3*b h (k+2) := by
      rw [show n-1=k+2 from rfl,hpow, mul_assoc,hprev]; ring
    have hb := b_rec h k
    change 2*b h n + inner n (b h) = 2*h*b h (k+2) at hb
    rw [ev_rec t n (by dsimp [n]; omega),mul_add,hp,show h^n*(t/2*inner n (ev t)) = t/2*(h^n*inner n (ev t)) by ring,hsum]
    linear_combination (norm := ring_nf) -(h^2/2)*hb + (h^2*inner n (b h)/2)*ht

private lemma lower_param {t : ℂ} (ht : t.im ≠ 0) : ∃ h : ℂ, h.im < 0 ∧ t*h^2 = -1 := by
  have ht0 : t≠0 := by rintro rfl; simp at ht
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-(t⁻¹)) (by decide : 0 < 2)
  have hvim : v.im ≠ 0 := by
    intro e
    have hvi := congrArg Complex.im hv
    simp only [pow_two,Complex.mul_im,e,mul_zero,zero_mul,add_zero,Complex.neg_im,Complex.inv_im] at hvi
    have hn := Complex.normSq_pos.mpr ht0
    apply ht; field_simp at hvi; linarith
  have he : t*v^2 = -1 := by rw [hv]; simp [ht0]
  rcases lt_or_gt_of_ne hvim with hl|hg
  · exact ⟨v,hl,he⟩
  · exact ⟨-v,by simpa, by simpa using he⟩

end
end Ferroni
open Ferroni OMA.S_mo_457138 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_457138.main := by
  intro n hn
  by_cases he : n=1
  · subst n; simp [p]
  obtain ⟨k,hk⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  apply Polynomial.splits_iff_card_roots.mp
  apply Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
  intro t ht
  have ez : ev t n = 0 := by simpa only [ev,← Polynomial.eval_map,Polynomial.IsRoot] using (Polynomial.isRoot_of_mem_roots ht)
  by_cases hr : t.im=0
  · exact ⟨t.re,Complex.ext (by simp) (by simpa using hr.symm)⟩
  obtain ⟨h,hh,heq⟩ := lower_param hr
  have h0 : h≠0 := by rintro rfl; simp at hh
  have hs := scale h t heq n (by omega)
  rw [ez,mul_zero] at hs
  have hb := (all_stable h hh k).2 0 (by simp)
  exact False.elim ((mul_ne_zero (pow_ne_zero _ h0) (by simpa only [hk,b] using hb : b h n ≠ 0)) hs.symm)
