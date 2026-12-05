import OMAStatements.S_oeis_a111497

namespace HilliardDefs

noncomputable def summand (k : ℕ) (t : ℝ) : ℝ :=
  t ^ (k + 1) / ((k + 1).factorial : ℝ) / (k + 1)

noncomputable def primitive (t : ℝ) : ℝ := Real.log t + ∑' k, summand k t

noncomputable def li (offset : Bool) (t : ℝ) : ℝ :=
  primitive t + if offset then -primitive (Real.log 2) else Real.eulerMascheroniConstant

noncomputable def a (offset : Bool) (n : ℕ) : ℤ :=
  ⌊(10 : ℝ) ^ n / li offset ((n : ℝ) * Real.log 10) - 1⌋

end HilliardDefs

namespace HilliardSeries
open HilliardDefs Set

private noncomputable def slopeTerm (k : ℕ) (t : ℝ) := t^k / ((k+1).factorial : ℝ)

theorem sum_term (t : ℝ) : Summable fun k => summand k t := by
  apply ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial |t|)).of_norm_bounded
  intro k
  simp only [summand,Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (by positivity : (0:ℝ)≤(k+1).factorial),
    abs_of_nonneg (by positivity : (0:ℝ)≤(k:ℝ)+1)]
  exact div_le_self (by positivity) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)

private theorem slope_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun k => slopeTerm k t) ((Real.exp t-1)/t) := by
  have hh : HasSum (fun k : ℕ => t^k/(k.factorial:ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  have hs := (hasSum_nat_add_iff' 1).mpr hh
  have hd := hs.div_const t
  have he (k : ℕ) : t^(k+1)/(k+1).factorial/t = slopeTerm k t := by
    simp only [slopeTerm,pow_succ]; field_simp
  simpa only [he,Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] using hd

private theorem slope_term (k : ℕ) (y : ℝ) : HasDerivAt (summand k) (slopeTerm k y) y := by
  have hh := (((hasDerivAt_pow (k+1) y).div_const ((k+1).factorial:ℝ)).div_const ((k:ℝ)+1))
  apply hh.congr_deriv
  simp only [slopeTerm,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp

theorem derivative (offset : Bool) {t : ℝ} (ht : 0<t) :
    HasDerivAt (li offset) (Real.exp t/t) t := by
  let R := t+1
  have hr : 0<R := by dsimp [R]; linarith
  have hder := hasDerivAt_tsum_of_isPreconnected (u := fun k : ℕ => R^k/(k.factorial:ℝ))
    (Real.summable_pow_div_factorial R) (t := Ioo (-R) R) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => slope_term k y) (fun k y hy => by
      simp only [slopeTerm,Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (by positivity : (0:ℝ)≤(k+1).factorial)]
      apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) ((abs_lt.mpr hy).le) _)
        (by positivity)
      exact_mod_cast Nat.factorial_le (show k ≤ k+1 by omega))
    (y₀ := 0) (show (0:ℝ) ∈ Ioo (-R) R by constructor <;> linarith) (sum_term 0)
    (y := t) (show t ∈ Ioo (-R) R by dsimp [R]; constructor <;> linarith)
  rw [(slope_sum ht).tsum_eq] at hder
  have hd := ((Real.hasDerivAt_log ht.ne').add hder).add_const
    (if offset then -primitive (Real.log 2) else Real.eulerMascheroniConstant)
  apply hd.congr_deriv
  field_simp
  ring

theorem integral_def (x : ℝ) (hx : 2 ≤ x) :
    li true (Real.log x) = ∫ u in (2:ℝ)..x, 1 / Real.log u := by
  have hp (u : ℝ) (hu : u ∈ Set.uIcc 2 x) : 1<u := by
    rw [Set.uIcc_of_le hx] at hu; linarith [hu.1]
  have hder (u : ℝ) (hu : u ∈ Set.uIcc 2 x) :
      HasDerivAt (fun z => li true (Real.log z)) (1/Real.log u) u := by
    have hh := hp u hu
    have hu' : 0<u := by linarith
    apply ((derivative true (Real.log_pos hh)).comp u (Real.hasDerivAt_log hu'.ne')).congr_deriv
    rw [Real.exp_log hu']; field_simp
  have hcont : ContinuousOn (fun u : ℝ => 1/Real.log u) (Set.uIcc 2 x) := by
    apply continuousOn_const.div
    · exact Real.continuousOn_log.mono fun u hu => by exact ne_of_gt (by linarith [hp u hu])
    · exact fun u hu => (Real.log_pos (hp u hu)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  simp [li]

end HilliardSeries

namespace HilliardNumerics
open HilliardDefs Finset

private theorem positiveTerm (k : ℕ) {t : ℝ} (ht : 0≤t) : 0 ≤ summand k t := by
  unfold summand; positivity

private theorem monoTerm (k : ℕ) {t u : ℝ} (ht : 0≤t) (htu : t≤u) :
    summand k t ≤ summand k u := by
  unfold summand; gcongr

private theorem halve {k : ℕ} (hk : 32 ≤ k) {t : ℝ} (ht : 0≤t) (hT : t≤10) :
    summand (k+1) t ≤ (1/2)*summand k t := by
  have hr : t/((k:ℝ)+2) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : (32:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hf : ((k:ℝ)+1)/((k:ℝ)+2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr; linarith
  calc
    _ = (t/((k:ℝ)+2))*((((k:ℝ)+1)/((k:ℝ)+2))*summand k t) := by
      simp only [summand,Nat.factorial_succ (k+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        pow_succ t (k+1)]
      field_simp
      ring
    _ ≤ (1/2)*(1*summand k t) := by
      have hp := positiveTerm k ht
      gcongr
    _ = _ := by ring

noncomputable def partialSum (t : ℝ) := ∑ k ∈ range 32, summand k t

private theorem partial_mono {t u : ℝ} (ht : 0≤t) (htu : t≤u) : partialSum t ≤ partialSum u :=
  sum_le_sum fun k _ => monoTerm k ht htu

theorem boundSeries {t : ℝ} (ht : 0≤t) (hT : t≤10) :
    partialSum t ≤ ∑' k, summand k t ∧ (∑' k, summand k t) ≤ partialSum t + 1/100 := by
  have hs := HilliardSeries.sum_term t
  have hsplit := hs.sum_add_tsum_nat_add 32
  have head : summand 32 t ≤ 1/200 := by
    apply (monoTerm 32 ht hT).trans
    norm_num [summand,Nat.factorial]
  have ht' (k : ℕ) : summand (k+32) t ≤ (1/200)*(1/2)^k := by
    induction k with
    | zero => simpa using head
    | succ k ih =>
      have hh := halve (k := k+32) (by omega) ht hT
      change summand (k+32+1) t ≤ _
      rw [pow_succ]
      linarith
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2<1)
  have hsum := hg.mul_left (1/200)
  have htail := ((summable_nat_add_iff 32).mpr hs).tsum_le_tsum ht' hsum.summable
  rw [hsum.tsum_eq] at htail
  have hp : 0 ≤ ∑' k, summand (k+32) t := tsum_nonneg (fun _ => positiveTerm _ ht)
  unfold partialSum
  norm_num at htail
  constructor <;> linarith

theorem log_dec : 2.3025 ≤ Real.log 10 ∧ Real.log 10 ≤ 2.3027 := by
  rw [Real.log_ten_eq]
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_five_gt_d9,Real.log_five_lt_d9]

/-- Enclose the logarithm by its tangent bounds after dividing by a power of two. -/
private theorem anchor {t l u : ℝ} (hl : 0<l) (hl' : l≤t) (hu : t≤u) (k : ℕ) :
    k*Real.log 2+1-(2:ℝ)^k/l ≤ Real.log t ∧
    Real.log t ≤ k*Real.log 2+u/(2:ℝ)^k-1 := by
  have hp := lt_of_lt_of_le hl hl'
  have hq : 0 < t / (2:ℝ)^k := by positivity
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  have hhi := Real.log_le_sub_one_of_pos hq
  rw [Real.log_div hp.ne' (by positivity),Real.log_pow] at hlo hhi
  rw [inv_div] at hlo
  have hr : (2:ℝ)^k/t ≤ (2:ℝ)^k/l := by gcongr
  have hs : t/(2:ℝ)^k ≤ u/(2:ℝ)^k := by gcongr
  constructor <;> linarith

theorem enclose {l t u : ℝ} (k : ℕ) (hl : 0<l) (h1 : l≤t) (h2 : t≤u) (hu : u≤10) :
    partialSum l+k*0.6931+1-(2:ℝ)^k/l ≤ primitive t ∧
    primitive t ≤ partialSum u+k*0.6932+u/(2:ℝ)^k-1+1/100 := by
  have ht := hl.le.trans h1
  have hs := boundSeries ht (h2.trans hu)
  have ha := anchor hl h1 h2 k
  have hlo := partial_mono hl.le h1
  have hhi := partial_mono ht h2
  have hb : (k:ℝ)*0.6931 ≤ k*Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
  have hc : (k:ℝ)*Real.log 2 ≤ k*0.6932 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  unfold primitive
  constructor <;> linarith

end HilliardNumerics

namespace HilliardSeeds
open HilliardDefs HilliardNumerics Finset

private def qSum (t : ℚ) : ℚ :=
  ∑ k ∈ range 32, t^(k+1) / ((k+1).factorial:ℚ) / (k+1)

private theorem castSum (t : ℚ) : (qSum t:ℝ)=partialSum t := by
  simp [qSum,partialSum,summand]

/-- The only calculations used in the enclosures are sums of 32 rational
terms and the tangent bounds for the logarithm. -/
private theorem box (k : ℕ) (l u A B : ℚ) {t : ℝ}
    (hl : 0<l) (ht : (l:ℝ)≤t) (hT : t≤(u:ℝ)) (hu : u≤10)
    (hc : A ≤ qSum l+k*(6931/10000)+1-2^k/l ∧
      qSum u+k*(6932/10000)+u/2^k-1+1/100 ≤ B) :
    (A:ℝ) ≤ primitive t ∧ primitive t ≤ (B:ℝ) := by
  have hb := enclose k (by exact_mod_cast hl) ht hT (by exact_mod_cast hu)
  have h1 := (Rat.cast_le (K := ℝ)).mpr hc.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr hc.2
  push_cast at h1 h2
  rw [castSum] at h1 h2
  constructor <;> linarith

private theorem pbase : (19/50) ≤ primitive (Real.log 2) ∧ primitive (Real.log 2) ≤ (27/50) := by
  have hh := box 0 (6931/10000) (1733/2500) (19/50) (27/50) (t := Real.log 2) (by norm_num)
    (by norm_num; linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]) (by norm_num; linarith [Real.log_two_gt_d9,Real.log_two_lt_d9])
    (by norm_num) (by decide +kernel)
  norm_num at hh ⊢
  exact hh

private theorem p1 : (557/100) ≤ primitive (1*Real.log 10) ∧ primitive (1*Real.log 10) ≤ (281/50) := by
  have hh := box 1 (921/400) (23027/10000) (557/100) (281/50) (t := 1*Real.log 10) (by norm_num)
    (by norm_num; linarith [log_dec]) (by norm_num; linarith [log_dec])
    (by norm_num) (by decide +kernel)
  norm_num at hh ⊢
  exact hh

private theorem p2 : (59/2) ≤ primitive (2*Real.log 10) ∧ primitive (2*Real.log 10) ≤ (148/5) := by
  have hh := box 2 (921/200) (23027/5000) (59/2) (148/5) (t := 2*Real.log 10) (by norm_num)
    (by norm_num; linarith [log_dec]) (by norm_num; linarith [log_dec])
    (by norm_num) (by decide +kernel)
  norm_num at hh ⊢
  exact hh

private theorem p3 : (1769/10) ≤ primitive (3*Real.log 10) ∧ primitive (3*Real.log 10) ≤ (886/5) := by
  have hh := box 3 (2763/400) (69081/10000) (1769/10) (886/5) (t := 3*Real.log 10) (by norm_num)
    (by norm_num; linarith [log_dec]) (by norm_num; linarith [log_dec])
    (by norm_num) (by decide +kernel)
  norm_num at hh ⊢
  exact hh

private theorem p4 : 1244 ≤ primitive (4*Real.log 10) ∧ primitive (4*Real.log 10) ≤ 1248 := by
  have hh := box 3 (921/100) (23027/2500) 1244 1248 (t := 4*Real.log 10) (by norm_num)
    (by norm_num; linarith [log_dec]) (by norm_num; linarith [log_dec])
    (by norm_num) (by decide +kernel)
  norm_num at hh ⊢
  exact hh

private theorem values (b : Bool) :
    (5 < li b (1*Real.log 10) ∧ li b (1*Real.log 10) < 7) ∧
    (28 < li b (2*Real.log 10) ∧ li b (2*Real.log 10) < 31) ∧
    (176 < li b (3*Real.log 10) ∧ li b (3*Real.log 10) < 179) ∧
    (1243 < li b (4*Real.log 10) ∧ li b (4*Real.log 10) < 1249) := by
  have hb := pbase; have ha := p1; have hh := p2; have ht := p3; have hf := p4
  have hg := Real.one_half_lt_eulerMascheroniConstant
  have hg' := Real.eulerMascheroniConstant_lt_two_thirds
  cases b <;> simp only [li,Bool.false_eq_true,if_false,if_true] <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem strip (b : Bool) :
    Real.exp (4*Real.log 10)/(4*Real.log 10-1) ≤ li b (4*Real.log 10) ∧
    li b (4*Real.log 10) ≤ Real.exp (4*Real.log 10)/(4*Real.log 10-5/4) := by
  have hh := (values b).2.2.2
  have ht := log_dec
  have he : Real.exp (4*Real.log 10) = 10000 := by
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num, Real.exp_nat_mul,Real.exp_log (by norm_num)]
    norm_num
  rw [he]
  constructor
  · apply (div_le_iff₀ (by linarith : 0 < 4*Real.log 10-1)).mpr
    calc
      _ ≤ 1243*(4*Real.log 10-1) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hh.1.le (by linarith)
  · apply (le_div_iff₀ (by linarith : 0 < 4*Real.log 10-5/4)).mpr
    calc
      _ ≤ 1249*(4*Real.log 10-5/4) := mul_le_mul_of_nonneg_right hh.2.le (by linarith)
      _ ≤ _ := by linarith

private theorem floor_from {x y : ℝ} {k : ℤ} (hy : 0<y)
    (h1 : ((k:ℝ)+1)*y ≤ x) (h2 : x < ((k:ℝ)+2)*y) : ⌊x/y-1⌋=k := by
  rw [Int.floor_eq_iff]
  have b1 := (le_div_iff₀ hy).mpr h1
  have b2 := (div_lt_iff₀ hy).mpr h2
  constructor <;> linarith

theorem seed (b : Bool) (n : ℕ) (hn : 1≤n) (hN : n≤4) :
    a b n = if n=1 then 0 else if n=2 then 2 else if n=3 then 4 else 7 := by
  obtain ⟨h1,h2,h3,h4⟩ := values b
  interval_cases n <;> unfold a <;> norm_num only [reduceIte,Nat.cast_ofNat,one_pow,one_mul] <;>
    apply floor_from <;> norm_num at * <;> linarith

end HilliardSeeds


namespace HilliardBounds

open Real Set

noncomputable def term (L : ℝ → ℝ) (n : ℕ) : ℤ :=
  ⌊(10:ℝ)^n / L ((n:ℝ)*log 10)-1⌋

private noncomputable def J (a t : ℝ) := exp t / (t-a)

private theorem derivJ {a t : ℝ} (h : a < t) :
    HasDerivAt (J a) (exp t*(t-a-1)/(t-a)^2) t := by
  unfold J
  have hh := (hasDerivAt_exp t).fun_div ((hasDerivAt_id t).sub_const a) (sub_ne_zero.mpr h.ne')
  simpa only [id_eq, mul_one, show exp t*(t-a)-exp t=exp t*(t-a-1) by ring] using hh

private theorem staysNonneg {f g : ℝ → ℝ} {a t : ℝ} (ht : a ≤ t) (hi : 0 ≤ f a)
    (hg : ∀ x, a ≤ x → HasDerivAt f (g x) x ∧ 0 ≤ g x) : 0 ≤ f t := by
  rcases ht.eq_or_lt with e|h
  · simpa [← e] using hi
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun x hx => (hg x hx.1).1.continuousAt.continuousWithinAt)
    (fun x hx => (hg x hx.1.le).1)
  have heq := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
  have := mul_nonneg (hg x hx.1.le).2 (sub_nonneg.mpr h.le)
  linarith

private theorem barriers {L : ℝ → ℝ} {T : ℝ} (hT : 9 < T)
    (hL : ∀ {t}, 0<t → HasDerivAt L (exp t/t) t)
    (hi : J 1 T ≤ L T ∧ L T ≤ J (5/4) T) {t : ℝ} (ht : T ≤ t) :
    J 1 t ≤ L t ∧ L t ≤ J (5/4) t := by
  constructor
  · apply sub_nonneg.mp
    apply staysNonneg (f:=fun x => L x - J 1 x) ht (sub_nonneg.mpr hi.1)
    intro x hx
    refine ⟨(hL (by linarith)).sub (derivJ (a:=1) (by linarith)),?_⟩
    have h1 : 0 < x := by linarith
    have h2 : 0 < x-1 := by linarith
    field_simp
    nlinarith [exp_pos x]
  · apply sub_nonneg.mp
    apply staysNonneg (f:=fun x => J (5/4) x-L x) ht (sub_nonneg.mpr hi.2)
    intro x hx
    refine ⟨(derivJ (a:=5/4) (by linarith)).sub (hL (by linarith)),?_⟩
    have h1 : 0 < x := by linarith
    have h2 : 0 < x-5/4 := by linarith
    have ident (a : ℝ) (ha : a<x) :
        exp x*(x-a-1)/(x-a)^2-exp x/x = exp x*((a-1)*x-a^2)/(x*(x-a)^2) := by
      field_simp [sub_ne_zero.mpr ha.ne',h1.ne']; ring
    rw [ident _ (by linarith)]
    exact div_nonneg (mul_nonneg (exp_pos _).le (by linarith)) (by positivity)

private theorem floorStep {a b : ℝ} (lo : 2 ≤ b-a) (hi : b-a ≤ 3) :
    ⌊b⌋-⌊a⌋=2 ∨ ⌊b⌋-⌊a⌋=3 := by
  have hl := Int.floor_mono (show a+2 ≤ b by linarith)
  have hh := Int.floor_mono (show b ≤ a+3 by linarith)
  rw [Int.floor_add_ofNat] at hl hh
  omega

theorem finish (L : ℝ → ℝ) (hL : ∀ {t}, 0<t → HasDerivAt L (exp t/t) t)
    (hlog : 23/10 < log 10 ∧ log 10 < 231/100)
    (hstrip : exp (4*log 10)/(4*log 10-1) ≤ L (4*log 10) ∧
      L (4*log 10) ≤ exp (4*log 10)/(4*log 10-5/4))
    (hseed : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      term L n = (if n=1 then 0 else if n=2 then 2 else if n=3 then 4 else 7)) :
    ∀ n : ℕ, 1 ≤ n → term L (n+1)-term L n=2 ∨ term L (n+1)-term L n=3 := by
  intro n hn
  by_cases sm : n<4
  · have h1 := hseed n hn (by omega)
    have h2 := hseed (n+1) (by omega) (by omega)
    interval_cases n <;> norm_num at * <;> omega
  let T : ℝ := 4*log 10
  let F := fun t : ℝ => exp t / L t
  let a : ℝ := n*log 10
  let b : ℝ := (n+1:ℕ)*log 10
  have hd : b-a = log 10 := by dsimp [a,b]; push_cast; ring
  have hT : 9<T := by dsimp [T]; linarith [hlog.1]
  have ha : T ≤ a := by
    dsimp [a,T]; apply mul_le_mul_of_nonneg_right _ (by linarith [hlog.1]); exact_mod_cast (show 4≤n by omega)
  have hab : a < b := by linarith [hlog.1]
  have fd (t : ℝ) (ht : T ≤ t) :
      HasDerivAt F ((t-F t)*(1-(t-F t)/t)) t ∧
      7/8 ≤ (t-F t)*(1-(t-F t)/t) ∧ (t-F t)*(1-(t-F t)/t) ≤ 5/4 := by
    obtain ⟨h1,h2⟩ := barriers hT hL hstrip ht
    unfold J at h1 h2
    have tt : 0<t := by linarith
    have t1 : 0<t-1 := by linarith
    have t2 : 0<t-5/4 := by linarith
    have hp : 0<L t := lt_of_lt_of_le (div_pos (exp_pos _) t1) h1
    have low : 1 ≤ t-F t := by
      have h := (div_le_iff₀ t1).mp h1
      have : F t ≤ t-1 := (div_le_iff₀ hp).mpr (by linarith)
      linarith
    have high : t-F t ≤ 5/4 := by
      have h := (le_div_iff₀ t2).mp h2
      have : t-5/4 ≤ F t := (le_div_iff₀ hp).mpr (by linarith)
      linarith
    constructor
    · have eqd : (exp t*L t-exp t*(exp t/t))/(L t)^2 = (t-F t)*(1-(t-F t)/t) := by
        dsimp [F]; field_simp; ring
      rw [← eqd]
      exact (hasDerivAt_exp t).fun_div (hL tt) hp.ne'
    constructor
    · field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr low) (show 0 ≤ t-(t-F t)-1 by linarith)]
    · field_simp
      nlinarith [sq_nonneg (t-F t), mul_nonneg (show 0 ≤ 5/4-(t-F t) by linarith) tt.le]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F (fun t => (t-F t)*(1-(t-F t)/t)) hab
    (fun x hx => (fd x (ha.trans hx.1)).1.continuousAt.continuousWithinAt)
    (fun x hx => (fd x (ha.trans hx.1.le)).1)
  have hb := (fd c (ha.trans hc.1.le)).2
  rw [he,hd] at hb
  have hl := (le_div_iff₀ (show 0 < log 10 by linarith [hlog.1])).mp hb.1
  have hu := (div_le_iff₀ (show 0 < log 10 by linarith [hlog.1])).mp hb.2
  have eqterm (i : ℕ) : term L i = ⌊F ((i:ℝ)*log 10)-1⌋ := by
    simp only [term,F,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<10)]
  rw [eqterm,eqterm]
  change ⌊F b-1⌋-⌊F a-1⌋=2 ∨ ⌊F b-1⌋-⌊F a-1⌋=3
  apply floorStep <;> linarith [hlog.1,hlog.2]

end HilliardBounds

namespace OMA.P_oeis_a111497

open OMA.S_oeis_a111497

private lemma level_eq (k : ℕ) (hk : 1 ≤ k) : level k = HilliardDefs.a true k := by
  unfold level logIntegral HilliardDefs.a
  dsimp only
  have hx : (2 : ℝ) ≤ (10 : ℝ) ^ k := by
    have h10 : (10 : ℝ) ^ (1 : ℕ) ≤ (10 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk
    linarith [show (10 : ℝ) ^ (1 : ℕ) = 10 by norm_num]
  rw [← HilliardSeries.integral_def ((10 : ℝ) ^ k) hx, Real.log_pow]

lemma main_proof : Set.image a (Set.Ici 1) = ({2, 3} : Set ℤ) := by
  have hr := HilliardSeeds.seed true
  have hstep := HilliardBounds.finish _ (HilliardSeries.derivative true)
    (by constructor <;> linarith [HilliardNumerics.log_dec]) (HilliardSeeds.strip true) hr
  have h1 : level 1 = 0 := by rw [level_eq 1 (by omega)]; simpa using hr 1 (by omega) (by omega)
  have h2 : level 2 = 2 := by rw [level_eq 2 (by omega)]; simpa using hr 2 (by omega) (by omega)
  have h3 : level 3 = 4 := by rw [level_eq 3 (by omega)]; simpa using hr 3 (by omega) (by omega)
  have h4 : level 4 = 7 := by rw [level_eq 4 (by omega)]; simpa using hr 4 (by omega) (by omega)
  ext z
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    unfold a
    rw [level_eq (2 * n) (by omega), level_eq (2 * n - 1) (by omega)]
    have heq : 2 * n = (2 * n - 1) + 1 := by omega
    rw [heq]
    exact hstep (2 * n - 1) (by omega)
  · rintro (rfl | rfl)
    · refine ⟨1, le_rfl, ?_⟩
      unfold a
      simp [h1, h2]
    · refine ⟨2, by omega, ?_⟩
      unfold a
      simp [h3, h4]

end OMA.P_oeis_a111497

theorem OMA.solution : type_of% @OMA.S_oeis_a111497.main :=
  OMA.P_oeis_a111497.main_proof
