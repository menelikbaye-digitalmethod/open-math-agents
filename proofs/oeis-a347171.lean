import OMAStatements.S_oeis_a347171

-- Problem: oeis-a347171
-- Credit: @bdolan02
/-!
# Real roots of the Rudin–Shapiro weight polynomials

Doche and Mendès France gave the polynomial recurrence and conjectured the root count.
The proof below derives their recurrence from the registered binary digits. On the
interval between the two characteristic discriminant zeros it counts integer multiples
of pi crossed by a phase. On either exterior interval it uses real characteristic roots.
Kevin Ryde contributed the OEIS entry. Sudharsan Rajendiran is credited on the registered statement.

* C. Doche and M. Mendès France, An Exercise on the Average Number of Real Zeros of Random
  Real Polynomials, More Sets, Graphs and Numbers (2006), pp. 79–92, especially p. 87.
* OEIS A347171, https://oeis.org/A347171
* Registered statement, https://github.com/lefttosolve2/open-math-agents/pull/68629
-/

noncomputable section


namespace RS
open OMA.S_oeis_a347171 Finset Polynomial

def pairBit (j i : ℕ) : Prop := j.testBit i = true ∧ j.testBit (i+1) = true
instance (j i) : Decidable (pairBit j i) := inferInstanceAs (Decidable (_ ∧ _))

lemma pair_sum (j m : ℕ) (h : j < 2^m) :
    (∑ i ∈ range m, if pairBit j i then 1 else 0) = r j := by
  have bound (i) (hi : m ≤ i) : ¬pairBit j i := by
    have : j < 2^i := h.trans_le (Nat.pow_le_pow_right (by decide) hi)
    simp [pairBit, Nat.testBit_eq_false_of_lt this]
  have bound' (i) (hi : j + 1 ≤ i) : ¬ pairBit j i := by
    have : j < 2^i := lt_of_lt_of_le (show j < 2^j from Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [pairBit, Nat.testBit_eq_false_of_lt this]
  change _ = ((range (j+1)).filter (pairBit j)).card
  rw [Finset.card_filter]
  rcases le_total m (j+1) with le|le
  · apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono le) <;> simp_all [Finset.mem_range]
  · symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono le) <;> simp_all [Finset.mem_range]

lemma r_bit (j : ℕ) (b : Bool) :
    r (Nat.bit b j) = r j + (if b && j.testBit 0 then 1 else 0) := by
  let m := j+1
  have hj : j < 2^m := (show j < 2^j from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [m];omega))
  have hb : Nat.bit b j < 2^(m+1) := by
    cases b <;> simp [Nat.bit, pow_succ] <;> omega
  rw [← pair_sum _ (m+1) hb, ← pair_sum _ m hj, sum_range_succ']
  have shift (i : ℕ) : pairBit (Nat.bit b j) (i+1) ↔ pairBit j i := by
    simp only [pairBit,Nat.testBit_bit_succ]
  have start : pairBit (Nat.bit b j) 0 ↔ (b && j.testBit 0) = true := by
    simp only [pairBit,Nat.testBit_bit_zero,Nat.testBit_bit_succ,Bool.and_eq_true]
  simp only [shift,start]


lemma wt_bit (j : ℕ) (b : Bool) : wt (Nat.bit b j) = wt j + b.toNat := by
  cases b
  · cases j with
    | zero => rfl
    | succ j =>
      have e := Nat.digits_add 2 (by decide) 0 (j+1) (by decide) (Or.inr (by omega))
      simpa [wt, Nat.bit, two_mul] using congrArg List.sum e
  · have e := Nat.digits_add 2 (by decide) 1 j (by decide) (Or.inl (by decide))
    simpa [wt,Nat.bit,two_mul,add_comm,add_left_comm,add_assoc] using congrArg List.sum e

def term (x : ℝ) (j : ℕ) : ℝ := (grs j : ℝ)*x^wt j
def signed (j : ℕ) : ℝ := if j.testBit 0 then -1 else 1

lemma term_bit (x : ℝ) (j : ℕ) :
    term x (2*j) = term x j ∧ term x (2*j+1) = x * signed j * term x j := by
  have one := r_bit j true
  have zero := r_bit j false
  have a := wt_bit j true
  have b := wt_bit j false
  cases e : j.testBit 0 <;>
    simp [e,Nat.bit,two_mul] at one zero a b <;>
    simp [term,grs,signed,e,two_mul,one,zero,a,b,pow_succ] <;> ring

lemma evens_odds (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (2*m), f i = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

def alt (n : ℕ) (x : ℝ) := ∑ j ∈ range (2^n), signed j * term x j

lemma double_sum (n : ℕ) (x : ℝ) :
    (P (n+1)).eval x = (P n).eval x + x * alt n x ∧
      alt (n+1) x = (P n).eval x - x * alt n x := by
  have bits (j : ℕ) : signed (2*j) = 1 ∧ signed (2*j+1) = -1 := by
    simp [signed, Nat.add_mod]
  have pe (k : ℕ) : (P k).eval x = ∑ j ∈ range (2^k), term x j := by
    simp only [P,term,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  simp only [pe,alt,pow_succ']
  rw [evens_odds, evens_odds, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro i _
  · rw [(term_bit x i).1,(term_bit x i).2]; ring
  · rw [(term_bit x i).1,(term_bit x i).2,(bits i).1,(bits i).2]; ring

lemma row_rec (n : ℕ) (x : ℝ) :
    (P (n+2)).eval x = (1-x)*(P (n+1)).eval x + 2*x*(P n).eval x := by
  rw [(double_sum (n+1) x).1,(double_sum n x).2,(double_sum n x).1];ring

end RS


namespace RS
open Real Set
def rt : ℝ := √2
lemma rt_sq : rt^2 = 2 := Real.sq_sqrt (by norm_num)
lemma rt_pos : 0 < rt := Real.sqrt_pos.mpr (by norm_num)
lemma one_lt_rt : 1 < rt := by nlinarith [rt_sq,rt_pos]
lemma rt_lt_two : rt < 2 := by nlinarith [rt_sq,rt_pos]

def angle (t : ℝ) := arctan (sin t / (rt + cos t))
def phase (n : ℕ) (t : ℝ) := ((n : ℝ)+2)*angle t - t

lemma den_pos (t : ℝ) : 0 < rt + cos t := by linarith [one_lt_rt,neg_one_le_cos t]
lemma phase_den (t : ℝ) : 0 < 3 + 2*rt*cos t := by
  nlinarith [mul_nonneg rt_pos.le (show 0 ≤ 1 + cos t by linarith [neg_one_le_cos t]), rt_sq,
    sq_nonneg (rt-1), show 2*rt < 3 by nlinarith [rt_sq,sq_nonneg (rt-3/2),rt_pos,rt_lt_two]]

lemma angle_deriv (t : ℝ) : HasDerivAt angle ((rt * cos t + 1)/(3+2*rt*cos t)) t := by
  have h := ((hasDerivAt_sin t).div ((hasDerivAt_const t rt).add (hasDerivAt_cos t)) (den_pos t).ne').arctan
  convert h using 1
  · rfl
  · change _ = 1 / (1+(sin t/(rt+cos t))^2) *
        ((cos t*(rt+cos t)-sin t*(0 + -sin t))/(rt+cos t)^2)
    have d := (den_pos t).ne'
    have g := (phase_den t).ne'
    have ident : (rt+cos t)^2+(sin t)^2 = 3+2*rt*cos t := by
      nlinarith [sin_sq_add_cos_sq t,rt_sq]
    have num : cos t*(rt+cos t)-sin t*(0 + -sin t) = rt*cos t+1 := by
      nlinarith [sin_sq_add_cos_sq t]
    rw [num,div_pow,show 1+sin t^2/(rt+cos t)^2 = (3+2*rt*cos t)/(rt+cos t)^2 by
      rw [←ident,add_div,div_self (pow_ne_zero 2 d)]]
    field_simp [d,g]

lemma phase_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (phase n) (((n:ℝ)*rt*cos t + (n:ℝ)-1)/(3+2*rt*cos t)) t := by
  have h : ((n:ℝ)*rt*cos t + (n:ℝ)-1)/(3+2*rt*cos t) =
      ((n:ℝ)+2)*((rt*cos t+1)/(3+2*rt*cos t))-1 := by
    apply (eq_sub_iff_add_eq).mpr
    rw [div_add_one (phase_den t).ne',mul_div_assoc',div_left_inj' (phase_den t).ne']
    ring
  rw [h]
  exact ((angle_deriv t).const_mul ((n:ℝ)+2)).sub (hasDerivAt_id t)

lemma phase_cont (n : ℕ) : Continuous (phase n) :=
  continuous_iff_continuousAt.mpr fun t => (phase_deriv n t).continuousAt
@[simp] lemma phase_zero (n : ℕ) : phase n 0 = 0 := by simp [phase,angle]
@[simp] lemma phase_pi (n : ℕ) : phase n π = -π := by simp [phase,angle]

lemma sin_sub_cos_bound (t : ℝ) : sin t - cos t ≤ rt := by
  nlinarith [sq_nonneg (sin t + cos t),sin_sq_add_cos_sq t,rt_pos,rt_sq,
    sq_nonneg (sin t-cos t-rt)]

lemma angle_le (t : ℝ) : angle t ≤ π/4 := by
  rw [angle,←arctan_one,arctan_le_arctan_iff,div_le_iff₀ (den_pos t)]
  linarith [sin_sub_cos_bound t]

lemma angle_three : angle (π-π/4) = π/4 := by
  rw [angle,sin_pi_sub,cos_pi_sub,sin_pi_div_four,cos_pi_div_four]
  change arctan (rt/2 / (rt + -(rt/2))) = π/4
  rw [show rt/2 / (rt + -(rt/2))=1 by rw [show rt + -(rt/2)=rt/2 by ring,div_self (by linarith [rt_pos])],arctan_one]

def peak (n : ℕ) : ℝ := arccos ((1-(n:ℝ))/((n:ℝ)*rt))

lemma peak_info {n : ℕ} (hn : 2 ≤ n) :
    π/2 < peak n ∧ peak n < π - π/4 ∧
    (n:ℝ)*rt*cos (peak n) = 1-(n:ℝ) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have prod : 0<(n:ℝ)*rt := mul_pos (by linarith) rt_pos
  have lb : -(rt/2) < (1-(n:ℝ))/((n:ℝ)*rt) := by
    rw [lt_div_iff₀ prod]
    nlinarith [congrArg (fun x : ℝ => (n:ℝ)*x) rt_sq]
  have low : -1 < (1-(n:ℝ))/((n:ℝ)*rt) := by linarith [rt_lt_two]
  have neg : (1-(n:ℝ))/((n:ℝ)*rt) < 0 := div_neg_of_neg_of_pos (by linarith) prod
  have co : cos (peak n) = (1-(n:ℝ))/((n:ℝ)*rt) := cos_arccos low.le (by linarith)
  have pm : peak n ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  refine ⟨?_,?_,?_⟩
  · apply (strictAntiOn_cos.lt_iff_gt pm (show π/2 ∈ Icc 0 π from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)).mp
    simpa [co] using neg
  · apply (strictAntiOn_cos.lt_iff_gt (show π-π/4 ∈ Icc 0 π from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩) pm).mp
    simpa [co,cos_pi_sub,cos_pi_div_four,rt] using lb
  · rw [co,mul_div_cancel₀ _ prod.ne']

lemma phase_shape {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (phase n) (Icc 0 (peak n)) ∧
    StrictAntiOn (phase n) (Icc (peak n) π) ∧
    ((n:ℝ)-1)*π/4 < phase n (peak n) ∧ phase n (peak n) < (n:ℝ)*π/4 := by
  obtain ⟨left,right,eq⟩ := peak_info hn
  have p0 : 0 < peak n := by linarith [pi_pos]
  have pp : peak n < π := by linarith [pi_pos]
  have fac : 0 < (n:ℝ)*rt := mul_pos (by exact_mod_cast (show 0<n by omega)) rt_pos
  have inc : StrictMonoOn (phase n) (Icc 0 (peak n)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (phase_cont _).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have c := strictAntiOn_cos (show t ∈ Icc 0 π from ⟨ht.1.le,ht.2.le.trans pp.le⟩) ⟨p0.le,pp.le⟩ ht.2
    rw [(phase_deriv n t).deriv]
    exact div_pos (by linarith [mul_lt_mul_of_pos_left c fac]) (phase_den t)
  have dec : StrictAntiOn (phase n) (Icc (peak n) π) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (phase_cont _).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have c := strictAntiOn_cos ⟨p0.le,pp.le⟩ (show t ∈ Icc 0 π from ⟨p0.le.trans ht.1.le,ht.2.le⟩) ht.1
    rw [(phase_deriv n t).deriv]
    exact div_neg_of_neg_of_pos (by linarith [mul_lt_mul_of_pos_left c fac]) (phase_den t)
  refine ⟨inc,dec,?_,?_⟩
  · have h := dec ⟨le_rfl,pp.le⟩ ⟨right.le,by linarith [pi_pos]⟩ right
    unfold phase at h ⊢
    rw [angle_three] at h
    linarith
  · unfold phase
    have h := mul_le_mul_of_nonneg_left (angle_le (peak n)) (show 0≤(n:ℝ)+2 by positivity)
    linarith

end RS


namespace RS
open Real Set

def wave : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 2
  | n+2, x => (1-x)*wave (n+1) x + 2*x*wave n x

def outside (t : ℝ) := -3 - √2*(t + 1/t)
def low : ℝ := -3-2*√2
def high : ℝ := -3+2*√2

lemma wave_param {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    (t^2-1)*wave k (outside t) =
      t^2*(2+√2/t)^k - (2+√2*t)^k := by
  have rt : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have m : (2+√2/t)^2 = (1-outside t)*(2+√2/t) + 2*outside t := by
    unfold outside; field_simp [ht]; ring_nf;rw [rt];ring
  have p : (2+√2*t)^2 = (1-outside t)*(2+√2*t) + 2*outside t := by
    unfold outside; field_simp [ht]; ring_nf;rw [rt];ring
  induction k using Nat.twoStepInduction with
  | zero => simp [wave]
  | one => simp [wave]; field_simp [ht];ring
  | more k ih ih' =>
    rw [wave,mul_add,show (t^2-1)*((1-outside t)*wave (k+1) (outside t)) =
        (1-outside t)*((t^2-1)*wave (k+1) (outside t)) by ring,
      show (t^2-1)*(2*outside t*wave k (outside t)) = 2*outside t*((t^2-1)*wave k (outside t)) by ring,ih,ih']
    rw [pow_add _ k 2,pow_add _ k 2,m,p]
    simp only [pow_succ];ring

lemma wave_double {x b : ℝ} (a : 1-x=2*b) (c : 2*x= -b^2) (k : ℕ) :
    b * wave k x = b^k*(b+k*(2-b)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [wave]
  | one => simp [wave]
  | more k ih ih' =>
    rw [wave,a,c,show b*(2*b*wave (k+1) x + -b^2*wave k x) =
      2*b*(b*wave (k+1) x) - b^2*(b*wave k x) by ring,ih',ih]
    push_cast;ring

lemma endpoints {n : ℕ} (hn : 2≤n) :
    wave (n+2) low ≠ 0 ∧ wave (n+2) high ≠ 0 := by
  have sp : (0:ℝ)<√2 := by positivity
  have sq : (√2 : ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have lt : (1:ℝ)<√2 := by nlinarith
  have hi : (√2:ℝ)<2 := by nlinarith
  have nn : (2:ℝ)≤n := by exact_mod_cast hn
  have f := wave_double (x:=low) (b:=2+√2) (by unfold low;ring) (by unfold low;nlinarith) (n+2)
  have g := wave_double (x:=high) (b:=2-√2) (by unfold high;ring) (by unfold high;nlinarith) (n+2)
  constructor
  · intro z
    rw [z,mul_zero] at f
    have h := (mul_eq_zero.mp f.symm).resolve_left (pow_ne_zero _ (by positivity))
    push_cast at h
    nlinarith [mul_le_mul_of_nonneg_right nn sp.le]
  · intro z
    rw [z,mul_zero] at g
    have h := (mul_eq_zero.mp g.symm).resolve_left (pow_ne_zero _ (by linarith))
    push_cast at h
    nlinarith [mul_nonneg (by positivity : 0≤(n:ℝ)) sp.le]

lemma outside_cover {y : ℝ} (hy : 2<y) : ∃ t : ℝ, 1<t ∧ t+1/t=y := by
  let t := (y+√(y^2-4))/2
  have a : 0≤y^2-4 := by nlinarith [sq_nonneg (y-2)]
  have b := Real.sq_sqrt a
  have h : 1<t := by dsimp [t];linarith [Real.sqrt_nonneg (y^2-4)]
  refine ⟨t,h,?_⟩
  field_simp [show t≠0 by linarith]
  dsimp [t];nlinarith

lemma cover_low {x : ℝ} (hx : x<low) : ∃ t : ℝ, 1<t ∧ x=outside t := by
  have sp : (0:ℝ)<√2 := by positivity
  obtain ⟨t,ht,eq⟩ := outside_cover (y:=(-3-x)/√2) (by rw [lt_div_iff₀ sp];unfold low at hx;linarith)
  refine ⟨t,ht,?_⟩;unfold outside;rw [eq];field_simp;ring
lemma cover_high {x : ℝ} (hx : high<x) : ∃ t : ℝ, 1<t ∧ x=outside (-t) := by
  have sp : (0:ℝ)<√2 := by positivity
  obtain ⟨t,ht,eq⟩ := outside_cover (y:=(x+3)/√2) (by rw [lt_div_iff₀ sp];unfold high at hx;linarith)
  refine ⟨t,ht,?_⟩;unfold outside
  rw [show -t + 1 / -t = -(t+1/t) by ring,eq];field_simp;ring

lemma pos_ratio {t : ℝ} (ht : 1<t) (r : ℕ) :
    (2+√2*t)^(r+4) > t^2*(2+√2/t)^(r+4) := by
  have h : 0<t := by linarith
  have sq : (√2 : ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have s : (0:ℝ)<√2 := by positivity
  let u := (2+√2*t)/(2+√2/t)
  have v : 0 < 2+√2/t := by positivity
  have f : u^2 > t := by
    have t1 : 0<(t-1)*(t^2+(2*√2-1)*t+1) := by
      have : (1:ℝ)<√2 := by nlinarith
      exact mul_pos (sub_pos.mpr ht) (by nlinarith [mul_pos (show 0 < 2*√2-1 by linarith) h, sq_nonneg t])
    dsimp [u];rw [div_pow, gt_iff_lt,lt_div_iff₀ (sq_pos_of_pos v)]
    field_simp [h.ne']
    nlinarith [mul_pos h t1,congrArg (fun x : ℝ => x*t^2) sq,
      congrArg (fun x : ℝ => x*t^4) sq]
  have u0 : 0<u := by dsimp [u];positivity
  have u1 : 1<u := by nlinarith
  have f4 : t^2 < u^4 := by nlinarith [mul_self_lt_mul_self h.le f, pow_succ u 3]
  have fk : t^2 < u^(r+4) := f4.trans_le (pow_le_pow_right₀ u1.le (by omega))
  dsimp [u] at fk
  rwa [div_pow,lt_div_iff₀ (pow_pos v _)] at fk

lemma no_low {n : ℕ} (hn : 2≤n) {x : ℝ} (hx : x<low) : wave (n+2) x ≠ 0 := by
  obtain ⟨t,ht,rfl⟩ := cover_low hx
  have p := wave_param (by linarith : t≠0) (n+2)
  obtain ⟨r,rr⟩ : ∃ r, n+2=r+4 := ⟨n-2,by omega⟩
  rw [rr] at p ⊢
  intro z
  rw [z,mul_zero] at p
  linarith [pos_ratio ht r]

end RS


namespace RS
open Real Set

private lemma sqrtFacts : 1 < (√2 : ℝ) ∧ √2 < 3/2 ∧ (√2:ℝ)^2=2 := by
  have s := Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
  have p : (0:ℝ)<√2 := by positivity
  exact ⟨by nlinarith,by nlinarith,s⟩

def frac (t : ℝ) := (t-√2)/(√2*t-1)
def gauge (n : ℕ) (t : ℝ) := t^n*(frac t)^(n+2)

lemma frac_den {t : ℝ} (ht : 1 ≤ t) : 0 < √2*t-1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sqrtFacts.1.le.trans' zero_le_one),sqrtFacts.1]

lemma upper_small {n : ℕ} {t : ℝ} (ht : 1<t) (hs : t≤√2) :
    wave (n+2) (outside (-t)) ≠ 0 := by
  have tp : 0<t := by linarith
  obtain ⟨r1,r2,rs⟩ := sqrtFacts
  have pos : 0 < 2-√2/t := by rw [sub_pos,div_lt_iff₀ tp]; linarith [sqrtFacts.2.1]
  have nn : 0 ≤ 2-√2*t := by nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ)≤√2)]
  have less : 2-√2*t < 2-√2/t := by
    suffices √2/t < √2*t by linarith
    rw [div_lt_iff₀ tp]; nlinarith [mul_pos (by positivity : (0:ℝ)<√2) (show 0 < t^2-1 by nlinarith)]
  have h := wave_param (by linarith : -t≠0) (n+2)
  simp only [even_two.neg_pow,div_neg,mul_neg,←sub_eq_add_neg] at h
  intro z;rw [z,mul_zero] at h
  have le := pow_le_pow_left₀ nn less.le (n+2)
  have lt := mul_lt_mul_of_pos_right (by nlinarith : 1 < t^2) (pow_pos pos (n+2))
  linarith

lemma upper_iff {n : ℕ} {t : ℝ} (ht : √2<t) :
    wave (n+2) (outside (-t)) = 0 ↔ Even n ∧ gauge n t = 1 := by
  have sf := sqrtFacts
  have h1 : 1<t := sf.1.trans ht
  have tp : 0<t := by linarith
  have pp : 0 < 2-√2/t := by rw [sub_pos,div_lt_iff₀ tp]; linarith [sqrtFacts.2.1]
  have fp : 0 < frac t := div_pos (sub_pos.mpr ht) (frac_den h1.le)
  have den := (frac_den h1.le).ne'
  have e : 2-√2*t = -(t*frac t)*(2-√2/t) := by
    unfold frac;field_simp [tp.ne',den]; nlinarith [sf.2.2,congrArg (fun z : ℝ => z*t^2) sf.2.2]
  have h := wave_param (by linarith : -t≠0) (n+2)
  simp only [even_two.neg_pow,div_neg,mul_neg,←sub_eq_add_neg] at h
  rw [e,mul_pow] at h
  have eq : wave (n+2) (outside (-t)) = 0 ↔ (-(t*frac t))^(n+2)=t^2 := by
    have nu : t^2-1 ≠ 0 := by nlinarith
    have nv := (pow_pos pp (n+2)).ne'
    constructor
    · intro hz;rw [hz,mul_zero] at h
      exact mul_right_cancel₀ nv (by linarith)
    · intro he;rw [he,sub_self] at h;exact (mul_eq_zero.mp h).resolve_left nu
  rw [eq]
  rcases Nat.even_or_odd n with he|ho
  · have hk : Even (n+2) := he.add even_two
    rw [hk.neg_pow, and_iff_right he, mul_pow]
    unfold gauge
    rw [show t^(n+2)*(frac t)^(n+2) = (t^n*(frac t)^(n+2))*t^2 by ring]
    exact ⟨fun h => mul_right_cancel₀ (pow_ne_zero 2 tp.ne') (by simpa using h),
           fun h => by rw [h,one_mul]⟩
  · have hk := ho.add_even even_two
    rw [hk.neg_pow]
    have p := pow_pos (mul_pos tp fp) (n+2)
    simp [Nat.not_even_iff_odd.mpr ho, show -(t*frac t)^(n+2)≠t^2 by nlinarith [sq_nonneg t]]

lemma gauge_strict (n : ℕ) : StrictMonoOn (gauge n) (Ici (√2)) := by
  intro x hx y hy lt
  change √2 ≤ x at hx
  change √2 ≤ y at hy
  have xl := sqrtFacts.1.le.trans hx
  have yl := sqrtFacts.1.le.trans hy
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one xl
  have yp : 0 < y := xp.trans lt
  have fx : 0 ≤ frac x := div_nonneg (sub_nonneg.mpr hx) (frac_den xl).le
  have fxy : frac x < frac y := by
    rw [frac,frac,div_lt_div_iff₀ (frac_den xl) (frac_den yl)]
    nlinarith [congrArg (fun a : ℝ => a*x) sqrtFacts.2.2, congrArg (fun a : ℝ => a*y) sqrtFacts.2.2]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xp.le lt.le n) (pow_nonneg fx _))
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ fxy fx (by omega : n+2≠0)) (pow_pos yp _))

lemma gauge_exists {n : ℕ} (hn : 2≤n) : ∃! t, √2<t ∧ gauge n t=1 := by
  have sf := sqrtFacts
  have le : (√2:ℝ)≤10 := by linarith [sf.2.1]
  have hc : ContinuousOn (gauge n) (Icc (√2) 10) := by
    have hd : ∀ t ∈ Icc (√2:ℝ) 10, √2*t-1 ≠ 0 := fun _ ht => (frac_den (sf.1.le.trans ht.1)).ne'
    have num : ContinuousOn (fun t : ℝ => t-√2) (Icc (√2:ℝ) 10) :=
      continuousOn_id.sub continuousOn_const
    have den : ContinuousOn (fun t : ℝ => √2*t-1) (Icc (√2:ℝ) 10) :=
      (continuousOn_const.mul continuousOn_id).sub continuousOn_const
    exact (continuousOn_id.pow n).mul ((num.div den hd).pow (n+2))
  have at0 : gauge n (√2) = 0 := by simp [gauge,frac]
  have f : (1/2:ℝ) < frac 10 := by
    rw [frac,lt_div_iff₀ (frac_den (by norm_num : 1≤(10:ℝ)))];linarith [sf.2.1]
  have p : 1 ≤ 10*frac 10 := by linarith
  have f2 : (1/2:ℝ)^2 ≤ (frac 10)^2 := pow_le_pow_left₀ (by norm_num) f.le 2
  have f4 : (1/2:ℝ)^4 ≤ (frac 10)^4 := pow_le_pow_left₀ (by norm_num) f.le 4
  have big : 1 ≤ gauge n 10 := by
    unfold gauge;rw [pow_add,←mul_assoc,←mul_pow]
    have le := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p hn) (sq_nonneg (frac 10))
    nlinarith
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc le hc (show 1 ∈ Icc (gauge n (√2)) (gauge n 10) by rw [at0];exact ⟨by norm_num,big⟩)
  have st : √2<t := lt_of_le_of_ne ht.1 (fun e => by rw [←e,at0] at eq;norm_num at eq)
  exact ⟨t,⟨st,eq⟩,fun z hz => (gauge_strict n).injOn hz.1.le st.le (hz.2.trans eq.symm)⟩

lemma high_outside {t : ℝ} (ht : 1<t) : high < outside (-t) := by
  have tp : 0<t := by linarith
  have h : 2 < t+1/t := by
    have : 2 - t < 1/t := (lt_div_iff₀ tp).mpr (by nlinarith [sq_pos_of_pos (sub_pos.mpr ht)])
    linarith
  unfold high outside
  simp only [div_neg]
  nlinarith [mul_pos (by positivity : (0:ℝ)<√2) (sub_pos.mpr h)]

lemma upper_roots {n : ℕ} (hn : 2≤n) :
    (Even n → ∃! y, high<y ∧ wave (n+2) y=0) ∧
    (Odd n → ∀ y, high<y → wave (n+2) y ≠ 0) := by
  have classify {y} (hy : high<y) (hz : wave (n+2) y=0) :
      ∃ t, √2<t ∧ gauge n t=1 ∧ y=outside (-t) ∧ Even n := by
    obtain ⟨t,h1,rfl⟩ := cover_high hy
    have st : √2<t := lt_of_not_ge (fun h => upper_small h1 h hz)
    obtain ⟨he,eq⟩ := (upper_iff st).mp hz
    exact ⟨t,st,eq,rfl,he⟩
  constructor
  · intro e
    obtain ⟨t,⟨ht,eq⟩,uniq⟩ := gauge_exists hn
    refine ⟨outside (-t),⟨high_outside (sqrtFacts.1.trans ht),(upper_iff ht).mpr ⟨e,eq⟩⟩,?_⟩
    rintro y ⟨hy,hz⟩
    obtain ⟨u,hu,gu,rfl,_⟩ := classify hy hz
    rw [uniq u ⟨hu,gu⟩]
  · intro o y hy hz
    obtain ⟨_,_,_,_,e⟩ := classify hy hz
    exact (Nat.not_even_iff_odd.mpr o) e

end RS


namespace RS
open Real Set

def band (t : ℝ) := -3-2*rt*cos t
def amp (t : ℝ) := rt*(rt+cos t)/cos (angle t)

lemma amp_pos (t : ℝ) : 0<amp t :=
  div_pos (mul_pos rt_pos (den_pos t)) (cos_arctan_pos _)

lemma amp_trig (t : ℝ) : amp t*cos (angle t)=rt*(rt+cos t) ∧
    amp t*sin (angle t)=rt*sin t := by
  have c : 0 < cos (angle t) := cos_arctan_pos _
  have p : amp t*cos (angle t)=rt*(rt+cos t) := by
    unfold amp;field_simp [c.ne']
  have q : sin (angle t)/cos (angle t) = sin t/(rt+cos t) := by
    rw [← tan_eq_sin_div_cos,angle,tan_arctan]
  have cross := (div_eq_div_iff c.ne' (den_pos t).ne').mp q
  refine ⟨p,?_⟩
  unfold amp
  field_simp [c.ne'];linear_combination rt*cross

lemma amp_char (t : ℝ) :
    2*amp t*cos (angle t)=1-band t ∧ 2*band t= -(amp t)^2 := by
  obtain ⟨hs,hc⟩ := amp_trig t
  constructor
  · unfold band; nlinarith [rt_sq]
  · have e : (amp t)^2 = (rt*(rt+cos t))^2 + (rt*sin t)^2 := by
      rw [← hs,← hc, mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq, mul_one]
    rw [e];unfold band
    linear_combination (rt^2)*(sin_sq_add_cos_sq t) + (rt^2 + 2*rt*cos t + 3)*rt_sq

lemma sinusoid (k : ℕ) (t : ℝ) :
    wave k (band t) * sin t = -(amp t)^k * sin ((k:ℝ)*angle t - t) := by
  have ⟨c,s⟩ := amp_trig t
  have ⟨p,q⟩ := amp_char t
  induction k using Nat.twoStepInduction with
  | zero => simp [wave]
  | one =>
    simp only [wave,Nat.cast_one,one_mul,pow_one,sin_sub]
    linear_combination cos t*s - sin t*c - sin t*rt_sq
  | more k h0 h1 =>
    have trig (z : ℝ) : sin (z+2*angle t) = 2*cos (angle t)*sin (z+angle t)-sin z := by
      rw [sin_add,sin_two_mul,cos_two_mul,sin_add];ring
    rw [wave,add_mul,mul_assoc,mul_assoc,h1,h0,←p,q]
    push_cast
    rw [show ((k:ℝ)+2)*angle t-t = ((k:ℝ)*angle t-t)+2*angle t by ring,trig,
      show ((k:ℝ)+1)*angle t-t = ((k:ℝ)*angle t-t)+angle t by ring]
    ring

lemma band_zero {n : ℕ} {t : ℝ} (ht : t ∈ Ioo 0 π) :
    wave (n+2) (band t)=0 ↔ sin (phase n t)=0 := by
  have h := sinusoid (n+2) t
  have s := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have p := (pow_pos (amp_pos t) (n+2)).ne'
  push_cast at h
  change _ ↔ sin (((n:ℝ)+2)*angle t-t)=0
  constructor
  · intro hz;rw [hz,zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr p)
  · intro hz;rw [hz,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right s

lemma band_strict : StrictMonoOn band (Icc 0 π) := by
  intro u hu v hv lt
  have h := strictAntiOn_cos hu hv lt
  unfold band
  nlinarith [mul_pos rt_pos (sub_pos.mpr h)]

lemma band_image : band '' Ioo 0 π = Ioo low high := by
  have hc : Continuous band := by unfold band;fun_prop
  convert hc.continuousOn.image_Ioo_of_strictMonoOn pi_pos.le band_strict using 1
  simp [band,low,high,rt]

end RS


namespace RS
open Real Set

def zerosOn (f : ℝ → ℝ) (s : Set ℝ) := {t | t ∈ s ∧ sin (f t) = 0}

private noncomputable def level (x : ℝ) : ℤ :=
  if h : sin x=0 then (sin_eq_zero_iff.mp h).choose else 0

private lemma level_spec {x : ℝ} (hx : sin x=0) : (level x : ℝ)*π=x := by
  simp only [level,dif_pos hx]
  exact (sin_eq_zero_iff.mp hx).choose_spec

private lemma level_eq {k : ℤ} {x : ℝ} (h : (k:ℝ)*π=x) : level x=k := by
  have hz : sin x=0 := sin_eq_zero_iff.mpr ⟨k,h⟩
  exact_mod_cast (mul_right_cancel₀ pi_ne_zero ((level_spec hz).trans h.symm) : (level x : ℝ)=k)

private lemma count_levels {f : ℝ → ℝ} {I : Set ℝ} {K : Set ℤ}
    (hi : InjOn f I) (sur : ∀ j : ℤ, (j:ℝ)*π ∈ f '' I ↔ j∈K) (fin : K.Finite) :
    (zerosOn f I).Finite ∧ (zerosOn f I).ncard=K.ncard := by
  have bij : BijOn (fun t => level (f t)) (zerosOn f I) K := by
    refine ⟨?_,?_,?_⟩
    · intro t ht
      exact (sur _).mp ⟨t,ht.1,(level_spec ht.2).symm⟩
    · intro a ha b hb h
      change level (f a) = level (f b) at h
      apply hi ha.1 hb.1
      rw [←level_spec ha.2,←level_spec hb.2,h]
    · intro k hk
      obtain ⟨t,ht,e⟩ := (sur k).mpr hk
      exact ⟨t,⟨ht,sin_eq_zero_iff.mpr ⟨k,e.symm⟩⟩,level_eq e.symm⟩
  exact ⟨bij.finite_iff_finite.mpr fin,bij.ncard_eq⟩

lemma phase_count {n : ℕ} (hn : 2≤n) :
    (zerosOn (phase n) (Ioo 0 π)).ncard = 1 + 2*((n-1)/4) := by
  let m := (n-1)/4
  let p := peak n
  let f := phase n
  obtain ⟨inc,dec,lo,hi⟩ := phase_shape hn
  obtain ⟨ph,ph',_⟩ := peak_info hn
  have p0 : 0<p := by dsimp [p];linarith [pi_pos]
  have pp : p<π := by dsimp [p];linarith [pi_pos]
  have bot : (m:ℝ)*π < f p := by
    have b : 4*m+1 ≤ n := by dsimp [m];omega
    have bb : 4*(m:ℝ)+1≤n := by exact_mod_cast b
    have h := mul_le_mul_of_nonneg_right bb pi_pos.le
    dsimp [f,p];linarith
  have top : f p < ((m:ℝ)+1)*π := by
    have b : n ≤ 4*(m+1) := by dsimp [m];omega
    have bb : (n:ℝ) ≤ 4*((m:ℝ)+1) := by exact_mod_cast b
    have h := mul_le_mul_of_nonneg_right bb pi_pos.le
    dsimp [f,p];linarith
  have upper (k : ℤ) : (k:ℝ)*π < f p ↔ k≤(m:ℤ) := by
    constructor
    · intro hk
      by_contra! bad
      have b : (m:ℤ)+1 ≤ k := by omega
      have bb : (m:ℝ)+1 ≤ k := by exact_mod_cast b
      exact ((hk.trans top).not_ge (mul_le_mul_of_nonneg_right bb pi_pos.le))
    · intro h
      have h' : (k:ℝ) ≤ m := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_right h' pi_pos.le).trans_lt bot
  have pk : sin (f p) ≠ 0 := by
    intro h
    obtain ⟨k,e⟩ := sin_eq_zero_iff.mp h
    have h₁ : (m:ℝ) < k := (lt_of_mul_lt_mul_right (bot.trans_eq e.symm) pi_pos.le)
    have h₂ : (k:ℝ) < (m:ℝ)+1 := lt_of_mul_lt_mul_right (e.trans_lt top) pi_pos.le
    have x : (m:ℤ)<k := by exact_mod_cast h₁
    have y : k<(m:ℤ)+1 := by exact_mod_cast h₂
    omega
  have left : f '' Ioo 0 p = Ioo 0 (f p) := by
    simpa [f,p] using (phase_cont n).continuousOn.image_Ioo_of_strictMonoOn p0.le inc
  have right : f '' Ioo p π = Ioo (-π) (f p) := by
    simpa [f,p] using (phase_cont n).continuousOn.image_Ioo_of_strictAntiOn pp.le dec
  have s1 (k : ℤ) : (k:ℝ)*π ∈ f '' Ioo 0 p ↔ k∈Icc (1:ℤ) (m:ℤ) := by
    rw [left,mem_Ioo,mem_Icc,upper]
    have eq : 0 < (k:ℝ)*π ↔ (1:ℤ) ≤ k := by
      rw [mul_pos_iff_of_pos_right pi_pos]
      exact_mod_cast (show (0:ℤ)<k ↔ 1≤k by omega)
    rw [eq]
  have s2 (k : ℤ) : (k:ℝ)*π ∈ f '' Ioo p π ↔ k∈Icc (0:ℤ) (m:ℤ) := by
    rw [right,mem_Ioo,mem_Icc,upper]
    have eq : -π < (k:ℝ)*π ↔ (0:ℤ) ≤ k := by
      rw [show -π=(-1)*π by ring,mul_lt_mul_iff_left₀ pi_pos]
      exact_mod_cast (show (-1:ℤ)<k ↔ 0≤k by omega)
    rw [eq]
  obtain ⟨fa,ca⟩ := count_levels (inc.injOn.mono Ioo_subset_Icc_self) s1 (finite_Icc ..)
  obtain ⟨fb,cb⟩ := count_levels (dec.injOn.mono Ioo_subset_Icc_self) s2 (finite_Icc ..)
  have u : zerosOn f (Ioo 0 π)=zerosOn f (Ioo 0 p) ∪ zerosOn f (Ioo p π) := by
    ext t
    change (0<t ∧ t<π) ∧ sin (f t)=0 ↔ ((0<t ∧ t<p) ∧ sin (f t)=0) ∨ ((p<t ∧ t<π) ∧ sin (f t)=0)
    rcases lt_trichotomy t p with h|rfl|h <;> grind
  have dis : Disjoint (zerosOn f (Ioo 0 p)) (zerosOn f (Ioo p π)) := by
    rw [Set.disjoint_left]
    exact fun _ ha hb => ha.1.2.not_gt hb.1.1
  change (zerosOn f (Ioo 0 π)).ncard=1+2*m
  rw [u, ncard_union_eq dis fa fb,ca,cb,←Finset.coe_Icc,←Finset.coe_Icc,ncard_coe_finset,ncard_coe_finset,Int.card_Icc,Int.card_Icc]
  omega

end RS


namespace RS
open Real Set Polynomial OMA.S_oeis_a347171

lemma P_init : P 0 = 1 ∧ P 1 = X+C 1 := by
  have g0 : grs 0=1 := by decide
  have w0 : wt 0=0 := by decide
  have g1 : grs 1=1 := by decide
  have w1 : wt 1=1 := by decide
  norm_num [P,Finset.sum_range_succ,g0,g1,w0,w1,add_comm]

lemma wave_eval (n : ℕ) (y : ℝ) : wave (n+2) y=2*(P n).eval y := by
  induction n using Nat.twoStepInduction with
  | zero => rw [P_init.1];simp [wave];ring
  | one => rw [P_init.2];norm_num [wave];ring
  | more n h h' => rw [wave,h',h,row_rec];ring

lemma P_ne (n : ℕ) : P n ≠ 0 := by
  have z (k : ℕ) : (P k).eval 0=1 := by
    induction k using Nat.twoStepInduction with
    | zero => simp [P_init.1]
    | one => simp [P_init.2]
    | more k h h' => simp [row_rec k 0,h']
  intro h
  have := z n
  simp [h] at this

theorem root_count (n : ℕ) : (P n).roots.toFinset.card = A285869 n := by
  classical
  rcases n with _|n
  · simp [P_init.1,A285869]
  rcases n with _|n
  · rw [P_init.2,roots_X_add_C];norm_num [A285869]
  generalize hn : n+2 = k
  have hk : 2≤k := by omega
  let allR : Set ℝ := ↑(P k).roots.toFinset
  let mid : Set ℝ := {y | y∈Ioo low high ∧ wave (k+2) y=0}
  let extR : Set ℝ := {y | high<y ∧ wave (k+2) y=0}
  have all_spec (y : ℝ) : y∈allR ↔ wave (k+2) y=0 := by
    change y ∈ (P k).roots.toFinset ↔ _
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (P_ne k),IsRoot.def,wave_eval]
    simp
  have fromBand : mid=band '' zerosOn (phase k) (Ioo 0 π) := by
    ext y
    constructor
    · rintro ⟨hy,hz⟩
      obtain ⟨t,ht,rfl⟩ := (show y∈band '' Ioo 0 π by rwa [band_image])
      exact ⟨t,⟨ht,(band_zero ht).mp hz⟩,rfl⟩
    · rintro ⟨t,⟨ht,hz⟩,rfl⟩
      exact ⟨band_image ▸ (show band t ∈ band '' Ioo 0 π from ⟨t,ht,rfl⟩),(band_zero ht).mpr hz⟩
  have mid_count : mid.ncard = 1+2*((k-1)/4) := by
    rw [fromBand,(band_strict.injOn.mono (fun t ht => Ioo_subset_Icc_self ht.1)).ncard_image]
    exact phase_count hk
  have both : allR=mid∪extR := by
    ext y
    rw [all_spec]
    change _ ↔ (y∈Ioo low high ∧ _) ∨ high<y ∧ _
    constructor
    · intro hz
      have gt : low<y := by
        rcases lt_trichotomy y low with h|rfl|h
        · exact False.elim (no_low hk h hz)
        · exact False.elim ((endpoints hk).1 hz)
        · exact h
      rcases lt_trichotomy y high with h|rfl|h
      · exact Or.inl ⟨⟨gt,h⟩,hz⟩
      · exact False.elim ((endpoints hk).2 hz)
      · exact Or.inr ⟨h,hz⟩
    · rintro (h|h) <;> exact h.2
  have all_fin : allR.Finite := Finset.finite_toSet _
  have mfin : mid.Finite := all_fin.subset (by rw [both];exact subset_union_left)
  have efin : extR.Finite := all_fin.subset (by rw [both];exact subset_union_right)
  have dis : Disjoint mid extR := Set.disjoint_left.mpr fun _ hm he => hm.1.2.not_gt he.1
  have size : allR.ncard=1+2*((k-1)/4)+extR.ncard := by
    rw [both, ncard_union_eq dis mfin efin,mid_count]
  change (P k).roots.toFinset.card=A285869 k
  rw [←Set.ncard_coe_finset]
  change allR.ncard=_
  rw [size]
  rcases Nat.even_or_odd k with he|ho
  · obtain ⟨t,ht,unique⟩ := (upper_roots hk).1 he
    have e : extR = {t} := by
      ext y
      exact ⟨fun h => unique y h,fun h => (show y=t from h) ▸ ht⟩
    have mod := Nat.even_iff.mp he
    simp only [e,ncard_singleton,A285869,if_pos mod]
    omega
  · have e : extR=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun y hy => (upper_roots hk).2 ho y hy.1 hy.2
    have mod : ¬ k%2=0 := fun h => (Nat.not_even_iff_odd.mpr ho) (Nat.even_iff.mpr h)
    simp only [e,ncard_empty,add_zero,A285869,if_neg mod]
    omega

end RS

theorem OMA.solution : type_of% @OMA.S_oeis_a347171.main := RS.root_count
