import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1
import Mathlib

/-! A bounded positive rational tail is impossible along an infinite dyadic prime chain. -/
namespace Dyadic

theorem aperiodic (f m : ℕ → ℕ) (pr : ∀ j, (f j).Prime) (inc : StrictMono f)
    (edge : ∀ j, f (j+1)+1=m j*f j) (M : ℕ) (bound : ∀ j, m j ≤ M)
    (N d : ℕ) (hd : 0<d) : ∃ j ≥ N, m (j+d) ≠ m j := by
  classical
  by_contra! per
  let s := N+M+1
  let p := f s
  have pp : p.Prime := pr s
  let : Fact p.Prime := ⟨pp⟩
  have big : M < p := by have := inc.id_le s; dsimp [p,s] at *; omega
  have mulper (i k : ℕ) : m (s+i+k*d)=m (s+i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,per _ (by dsimp [s]; omega),ih]
  have nz (i : ℕ) : (m i : ZMod p) ≠ 0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff ..).mp h
    have pos : 0 < m i := by
      by_contra! z
      have e := edge i
      rw [show m i=0 by omega,zero_mul] at e
      omega
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd pos dv)) ((bound i).trans_lt big)
  let g := fun i : ℕ => (f (s+i) : ZMod p)
  have step (i : ℕ) : g (i+1)+1=(m (s+i):ZMod p)*g i := by
    have e := congrArg (Nat.cast : ℕ → ZMod p) (edge (s+i))
    simpa [g,Nat.add_assoc] using e
  have rewind (k a : ℕ) : g a = g (a+k*d) → g 0 = g (k*d) := by
    induction a with
    | zero => simp
    | succ a ih =>
      intro eq
      apply ih
      have e := step a
      have e' := step (a+k*d)
      rw [←Nat.add_assoc,mulper] at e'
      rw [show a+1+k*d = a+k*d+1 by omega] at eq
      exact mul_left_cancel₀ (nz (s+a)) (e.symm.trans ((congrArg (fun x : ZMod p => x+1) eq).trans e'))
  obtain ⟨i,j,ne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => g (i*d))
  wlog lt : i<j generalizing i j
  · exact this j i ne.symm he.symm (by omega)
  let k := j-i
  have off : i*d+k*d=j*d := by rw [←Nat.add_mul]; congr 1; dsimp [k]; omega
  have hz := rewind k (i*d) (by rwa [off])
  have base : g 0=0 := by
    change (f (s+0) : ZMod p)=0
    rw [Nat.add_zero]
    exact (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
  have eqn := (ZMod.natCast_eq_zero_iff (f (s+k*d)) p).mp (hz.symm.trans base)
  have eqprime := (Nat.prime_dvd_prime_iff_eq pp (pr _)).mp eqn
  have pos : 0 < k*d := Nat.mul_pos (by dsimp [k]; omega) hd
  exact (inc (show s<s+k*d by omega)).ne eqprime

theorem no_rational_tail (f t u : ℕ → ℕ) (d : ℕ)
    (prime : ∀ i, (f i).Prime) (inc : StrictMono f)
    (step : ∀ i, f (i+1)+1=2^(t i)*f i)
    (bounds : ∀ i, 0 < u i ∧ u i ≤ d)
    (carry : ∀ i, 2^(t i)*u i=d+u (i+1)) : False := by
  have det (i j : ℕ) (he : u i = u j) : t i = t j := by
    have forbid (i j : ℕ) (he : u i = u j) (lt : t i < t j) : False := by
      have powers : 2^(t i+1) ≤ (2:ℕ)^t j := Nat.pow_le_pow_right (by decide) lt
      have h := Nat.mul_le_mul_right (u i) powers
      rw [pow_succ] at h
      have e1 := carry i
      have e2 := carry j
      rw [← he] at e2
      have b1 := bounds (i+1)
      have b2 := bounds (j+1)
      nlinarith only [h,e1,e2,b1.1,b2.2]
    by_contra! neg
    rcases lt_or_gt_of_ne neg with h | h
    · exact forbid i j he h
    · exact forbid j i he.symm h
  let a (i : ℕ) : Fin (d+1) := ⟨u i,by have := bounds i; omega⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite a
  wlog lt : i < j generalizing i j
  · exact this j i hne.symm he.symm (by omega)
  have first : u i = u j := congrArg Fin.val he
  have per (k : ℕ) : u (i+k)=u (j+k) := by
    induction k with
    | zero => simpa using first
    | succ k ih =>
      have e := carry (i+k)
      rw [det (i+k) (j+k) ih,ih,carry] at e
      simpa only [← Nat.add_assoc] using (Nat.add_left_cancel e).symm
  have cap (i : ℕ) : 2^t i ≤ 2*d := by
    have h := Nat.mul_le_mul_left (2^t i) (bounds i).1
    rw [Nat.mul_one,carry] at h
    have := (bounds (i+1)).2
    omega
  obtain ⟨k,hk,ne⟩ := aperiodic f (fun j => 2^t j) prime inc step (2*d) cap i (j-i) (by omega)
  have h := det (i+(k-i)) (j+(k-i)) (per (k-i))
  rw [show i+(k-i)=k by omega,show j+(k-i)=k+(j-i) by omega] at h
  exact ne (congrArg (fun v : ℕ => 2^v) h.symm)

-- Approximation from below along arbitrarily long finite prime chains.
def Alive (p : ℕ) (z : ℚ) : Prop :=
  ∀ (K : ℕ) (ε : ℚ), 0 < ε → ∃ (f t : ℕ → ℕ) (y : ℕ → ℚ),
    f 0 = p ∧ (∀ i ≤ K, (f i).Prime ∧ 0 < y i ∧ y i ≤ 1) ∧
    (∀ i < K, f i < f (i+1) ∧ f (i+1)+1 = 2^(t i)*f i ∧
      2^(t i)*y i = 1+y (i+1)) ∧ y 0 ≤ z ∧ z-y 0 < ε

theorem next_digit (y : ℚ) (hy : 0 < y) (a b : ℕ)
    (ha : 1 < 2^a*y ∧ 2^a*y ≤ 2) (hb : 1 < 2^b*y ∧ 2^b*y ≤ 2) : a=b := by
  have no (a b : ℕ) (ha : 1 < 2^a*y) (hb : 2^b*y ≤ 2) (lt : a < b) : False := by
    have powle : (2:ℚ)^(a+1) ≤ 2^b := pow_le_pow_right₀ (by norm_num) lt
    have := mul_le_mul_of_nonneg_right powle hy.le
    rw [pow_succ] at this
    linarith only [ha,hb,this]
  rcases lt_trichotomy a b with lt | eq | gt
  · exact (no a b ha.1 hb.2 lt).elim
  · exact eq
  · exact (no b a hb.1 ha.2 gt).elim

theorem alive_next (p u d : ℕ) (hu : 0 < u) (hud : u ≤ d)
    (live : Alive p ((u:ℚ)/d)) :
    ∃ t q v : ℕ, q+1=2^t*p ∧ p<q ∧ 2^t*u=d+v ∧ 0<v ∧ v≤d ∧ Alive q ((v:ℚ)/d) := by
  have ud : (0:ℚ)<u := by exact_mod_cast hu
  have dd : (0:ℚ)<d := by exact_mod_cast hu.trans_le hud
  let z := (u:ℚ)/d
  have zp : 0<z := div_pos ud dd
  have zu : z≤1 := (div_le_one dd).mpr (by exact_mod_cast hud)
  obtain ⟨t,ht1,ht2⟩ := exists_nat_pow_near (x := 2/z) (y := (2:ℚ))
    ((le_div_iff₀ zp).mpr (by linarith)) (by norm_num)
  let m : ℚ := 2^t
  have mp : 0 < m := by dsimp [m]; positivity
  have upper : m*z ≤ 2 := (le_div_iff₀ zp).mp ht1
  have lower : 1 < m*z := by
    have := (div_lt_iff₀ zp).mp ht2
    rw [pow_succ] at this
    dsimp [m]
    linarith
  have natU : 2^t*u ≤ 2*d := by
    have h : (2:ℚ)^t*u ≤ 2*d := by dsimp [z,m] at upper; rwa [mul_div_assoc',div_le_iff₀ dd] at upper
    exact_mod_cast h
  have natL : d < 2^t*u := by
    have h : (d:ℚ) < (2:ℚ)^t*u := by
      dsimp [z,m] at lower
      rw [mul_div_assoc',lt_div_iff₀ dd] at lower
      linarith only [lower]
    exact_mod_cast h
  let v := 2^t*u-d
  let q := 2^t*p-1
  have pay : 2^t*u=d+v := by dsimp [v]; omega
  have vz : (v:ℚ)/d=m*z-1 := by
    have e : (2:ℚ)^t*u=d+v := by exact_mod_cast pay
    dsimp [m,z]
    field_simp
    linarith
  let δ := (m*z-1)/(2*m)
  have dp : 0<δ := div_pos (by linarith) (by positivity)
  have recover (f t' : ℕ → ℕ) (y : ℕ → ℚ) (K : ℕ)
      (bounds : ∀ i ≤ K+1, (f i).Prime ∧ 0 < y i ∧ y i ≤ 1)
      (step : ∀ i < K+1, f i < f (i+1) ∧ f (i+1)+1=2^(t' i)*f i ∧
        2^(t' i)*y i=1+y (i+1)) (low : y 0 ≤ z) (near : z-y 0 < δ) :
      t' 0=t := by
    have s := (step 0 (by omega)).2.2
    have by1 := (bounds 1 (by omega)).2
    have below := mul_le_mul_of_nonneg_left low mp.le
    have close : (z-y 0)*(2*m) < m*z-1 := (lt_div_iff₀ (by positivity : 0<2*m)).mp near
    apply next_digit (y 0) (bounds 0 (by omega)).2.1
    · simp only [Nat.zero_add] at s
      constructor <;> linarith
    · change 1 < m*y 0 ∧ m*y 0 ≤ 2
      constructor <;> nlinarith only [close,lower,below,upper]
  obtain ⟨f,t',y,fp,bounds,step,low,near⟩ := live 1 δ dp
  have eq := recover f t' y 0 bounds step low near
  obtain ⟨inc,edge,_⟩ := step 0 (by decide)
  simp only [Nat.zero_add,eq,fp] at inc edge
  have fq : f 1=q := by dsimp [q]; omega
  refine ⟨t,q,v,by omega,by omega,pay,by dsimp [v]; omega,by dsimp [v]; omega,?_⟩
  intro K ε epos
  obtain ⟨F,T,Y,hF,hb,hs,hy,hnear⟩ := live (K+1) (min δ (ε/m)) (lt_min dp (div_pos epos mp))
  have hT := recover F T Y K hb hs hy (hnear.trans_le (min_le_left ..))
  have h0 := hs 0 (by omega)
  simp only [Nat.zero_add,hF,hT] at h0
  refine ⟨fun i => F (i+1),fun i => T (i+1),fun i => Y (i+1),by dsimp [q]; omega,
    fun i h => hb _ (by omega),fun i h => hs _ (by omega),?_,?_⟩
  · rw [vz]; have := mul_le_mul_of_nonneg_left hy mp.le
    have e : m*Y 0=1+Y 1 := h0.2.2
    linarith
  · rw [vz]
    have e := (lt_div_iff₀ mp).mp (hnear.trans_le (min_le_right ..))
    have he : m*Y 0=1+Y 1 := h0.2.2
    linarith

theorem no_alive (p : ℕ) (z : ℚ) (live : Alive p z) : False := by
  classical
  have zp : 0 < z := by
    obtain ⟨f,t,y,_,b,_,low,_⟩ := live 0 1 (by norm_num)
    exact (b 0 le_rfl).2.1.trans_le low
  have zu : z ≤ 1 := by
    by_contra! bigger
    obtain ⟨f,t,y,_,b,_,_,near⟩ := live 0 (z-1) (by linarith)
    have := (b 0 le_rfl).2.2
    linarith
  let d := z.den
  let u := z.num.natAbs
  have dd : 0 < (d:ℚ) := by exact_mod_cast z.pos
  have repr : (u:ℚ)/d=z := by
    have h := z.num_div_den
    have eq : (u:ℤ)=z.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr zp).le
    have e : (u:ℚ)=(z.num:ℚ) := by exact_mod_cast eq
    rwa [e]
  have up : 0 < u := by by_contra! h; simp [show u=0 by omega] at repr; linarith
  have ud : u ≤ d := by
    have h := (div_le_one dd).mp (repr ▸ zu : (u:ℚ)/d ≤ 1)
    exact_mod_cast h
  let State := {s : ℕ × ℕ // 0<s.2 ∧ s.2≤d ∧ Alive s.1 ((s.2:ℚ)/d)}
  have start : State := ⟨(p,u),up,ud,by simpa only [repr] using live⟩
  have adv (s : State) : ∃ t : ℕ, ∃ w : State, w.val.1+1=2^t*s.val.1 ∧
      s.val.1<w.val.1 ∧ 2^t*s.val.2=d+w.val.2 := by
    obtain ⟨t,q,v,hq,lt,pay,vp,vd,hv⟩ := alive_next s.val.1 s.val.2 d s.property.1 s.property.2.1 s.property.2.2
    exact ⟨t,⟨(q,v),vp,vd,hv⟩,hq,lt,pay⟩
  choose digit next h using adv
  let orbit (i : ℕ) := next^[i] start
  have st (i : ℕ) : orbit (i+1)=next (orbit i) := Function.iterate_succ_apply' .. 
  let F (i : ℕ) := (orbit i).val.1
  let U (i : ℕ) := (orbit i).val.2
  let T (i : ℕ) := digit (orbit i)
  apply no_rational_tail F T U d
  · intro i
    obtain ⟨f,t,y,hf,b,_⟩ := (orbit i).property.2.2 0 1 (by norm_num)
    change ((orbit i).val.1).Prime
    rw [←hf]
    exact (b 0 le_rfl).1
  · apply strictMono_nat_of_lt_succ
    intro i
    simpa only [F,st] using (h (orbit i)).2.1
  · intro i
    simpa only [F,T,st] using (h (orbit i)).1
  · exact fun i => ⟨(orbit i).property.1,(orbit i).property.2.1⟩
  · intro i
    simpa only [U,T,st] using (h (orbit i)).2.2

open Finset Filter Topology

theorem finite_coordinates (f t : ℕ → ℕ) (k : ℕ) (hp : ∀ i ≤ k, 1 < f i)
    (he : ∀ i < k, f i < f (i+1) ∧ f (i+1)+1=2^t i*f i) (w : ℚ)
    (hbal : w * (∏ i ∈ range (k+1), (1+1/(f i : ℚ)))=2) :
    ∃ y : ℕ → ℚ, y 0=f 0-(f 0+1:ℚ)*w/2 ∧
      (∀ i ≤ k, 0 ≤ y i ∧ y i < 1 ∧ (i<k → 0<y i)) ∧
      (∀ i < k, (2:ℚ)^t i*y i=1+y (i+1)) := by
  let m (i : ℕ) : ℚ := ∏ j ∈ range i,(2:ℚ)^(t j)
  have mp (i : ℕ) : 0 < m i := prod_pos (fun _ _ => by positivity)
  have ms (i : ℕ) : m (i+1)=m i * 2^(t i) := prod_range_succ ..
  have castedge (i : ℕ) (hi : i<k) : (f (i+1):ℚ)+1=2^t i*f i := by exact_mod_cast (he i hi).2
  have fp (i : ℕ) (hi : i≤k) : 0<(f i:ℚ) := by exact_mod_cast Nat.zero_lt_of_lt (hp i hi)
  have tel (i : ℕ) (hi : i ≤ k) :
      (∏ j ∈ range (i+1),(1+1/(f j : ℚ))) * f i = (f 0+1:ℚ)*m i := by
    induction i with
    | zero =>
      simp [m]
      field_simp [(fp 0 hi).ne']
    | succ i ih =>
      have e := ih (by omega)
      rw [prod_range_succ,ms]
      have hpos := fp (i+1) hi
      have h : (1+1/(f (i+1):ℚ)) * f (i+1) = (2:ℚ)^(t i)*f i := by
        rw [←castedge i (by omega)]
        field_simp
      calc _ = (∏ j ∈ range (i+1),(1+1/(f j : ℚ))) * ((1+1/(f (i+1):ℚ))*f (i+1)) := by ring
           _ = _ := by rw [h]; linear_combination (2:ℚ)^(t i)*e
  let a := (f 0+1:ℚ)*w/2
  let y (i : ℕ) := (f i:ℚ)-m i*a
  have last : y k=0 := by
    have h := tel k le_rfl
    dsimp [y,a]
    linear_combination w/2*h - (f k:ℚ)/2 * hbal
  have step (i : ℕ) (hi : i<k) : (2:ℚ)^t i*y i=1+y (i+1) := by
    dsimp [y]
    rw [ms]
    linear_combination -(castedge i hi)
  refine ⟨y,by simp [y,m,a],?_,step⟩
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => simp [last]
  | of_succ i h ih =>
    have ht : 0<t i := by
      by_contra! z
      have s := he i h
      simp [show t i=0 by omega] at s
      omega
    have hpow : 2 ≤ (2:ℚ)^t i := by simpa using (pow_le_pow_right₀ (a:=(2:ℚ)) (by norm_num) ht)
    have v := step i h
    have pos : 0<y i := by
      by_contra! neg
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℚ)≤2^t i) neg,ih.1,v]
    have lt : y i<1 := by
      by_contra! high
      have := mul_le_mul_of_nonneg_left high (by positivity : (0:ℚ)≤2^t i)
      linarith [ih.2.1]
    exact ⟨pos.le,lt,fun _ => pos⟩

theorem component_limit (l : Ultrafilter ℕ) (x : ℕ → ℕ) : ∃ w : ℚ,
    (∀ᶠ i in l, w ≤ 1+1/(x i:ℚ)) ∧ Tendsto (fun i => 1+1/(x i:ℚ)) l (𝓝 w) := by
  classical
  by_cases small : ∃ a : ℕ, ∀ᶠ i in l, x i=a
  · obtain ⟨a,ha⟩ := small
    have he : (fun i => 1+1/(x i:ℚ)) =ᶠ[l] (fun _ => 1+1/(a:ℚ)) := ha.mono (fun i h => by simp [h])
    exact ⟨_,he.mono (fun _ h => h.ge),tendsto_const_nhds.congr' he.symm⟩
  · have top : Tendsto x l atTop := by
      apply tendsto_atTop.mpr
      intro K
      have ev : ∀ᶠ i in l, ∀ j ∈ range K, x i ≠ j :=
        (Filter.eventually_all_finset _).mpr (fun j _ => l.eventually_not.mpr (fun h => small ⟨j,h⟩))
      exact ev.mono fun i hi => by by_contra! lt; exact hi _ (mem_range.mpr lt) rfl
    refine ⟨1,Eventually.of_forall (fun i => le_add_of_nonneg_right (by positivity)),?_⟩
    simpa using (tendsto_const_nhds (x := (1:ℚ))).add (tendsto_one_div_atTop_nhds_zero_nat.comp top)

-- With only B exterior components the length of a dyadic prime chain is
-- uniformly bounded; no bound on the sizes of those components is assumed.
theorem bounded_exterior (B : ℕ) : ∃ K : ℕ, ∀ (k : ℕ) (f t : ℕ → ℕ) (x : Fin B → ℕ),
    (∀ i ≤ k, (f i).Prime) →
    (∀ i < k, f i < f (i+1) ∧ f (i+1)+1=2^(t i)*f i) →
    (∏ j, (1+1/(x j:ℚ))) * (∏ i ∈ range (k+1), (1+1/(f i:ℚ)))=2 → k ≤ K := by
  classical
  by_contra! h
  choose k f t x prime step bal big using h
  let l := hyperfilter ℕ
  let w (n : ℕ) : ℚ := ∏ j, (1+1/(x n j:ℚ))
  choose c below conv using fun j : Fin B => component_limit l (fun n => x n j)
  let W := ∏ j, c j
  have pos (j : Fin B) : 0 ≤ c j := ge_of_tendsto' (conv j) fun _ => by positivity
  have lower : ∀ᶠ n in l, W ≤ w n := by
    have ev := (Filter.eventually_all_finset (univ : Finset (Fin B))).mpr (fun j _ => below j)
    exact ev.mono fun n hn => prod_le_prod (fun j _ => pos j) (fun j hj => hn j hj)
  have lim : Tendsto w l (𝓝 W) := tendsto_finsetProd _ (fun j _ => conv j)
  choose y yz bound pay using fun n => finite_coordinates (f n) (t n) (k n)
    (fun i hi => (prime n i hi).one_lt) (step n) (w n) (bal n)
  have wlt (n : ℕ) : w n < 2 := by
    have p0 := (bound n 0 (by omega)).1
    have eq := yz n
    by_contra! ge
    have z := mul_le_mul_of_nonneg_left ge (show (0:ℚ)≤f n 0+1 by positivity)
    linarith
  have Wlt : W < 2 := by obtain ⟨n,hn⟩ := lower.exists; exact hn.trans_lt (wlt n)
  let e := (2-W)/2
  have ep : 0 < e := by dsimp [e]; linarith
  have ev : ∀ᶠ n in l, w n < W+e := lim.eventually_lt_const (by linarith)
  obtain ⟨L,hL⟩ := exists_nat_gt (4/e)
  have bounded : ∀ᶠ n in l, f n 0 < L := by
    filter_upwards [ev] with n hn
    have up := (bound n 0 (by omega)).2.1
    have rel := yz n
    have w2 := wlt n
    have prod := mul_le_mul_of_nonneg_left hn.le (show (0:ℚ)≤f n 0 by positivity)
    have small : (f n 0:ℚ) * e < 4 := by dsimp [e] at *; nlinarith only [prod,up,rel,w2]
    exact_mod_cast ((lt_div_iff₀ ep).mpr small).trans hL
  obtain ⟨p,hp⟩ : ∃ p : ℕ, ∀ᶠ n in l, f n 0=p := by
    by_contra! no
    have avoid : ∀ᶠ n in l, ∀ j∈range L, f n 0≠j :=
      (Filter.eventually_all_finset _).mpr (fun j _ => no j)
    obtain ⟨n,a,b⟩ := (bounded.and avoid).exists
    exact b _ (mem_range.mpr a) rfl
  let z := (p:ℚ)-((p:ℚ)+1)*W/2
  apply no_alive p z
  intro K ε he
  have posp : 0 < (p:ℚ)+1 := by positivity
  have close : ∀ᶠ n in l, w n < W+ε/((p:ℚ)+1) :=
    lim.eventually_lt_const (lt_add_of_pos_right _ (div_pos he posp))
  have long : ∀ᶠ n in l, K≤n := Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  obtain ⟨n,hroot,hlo,hnear,hlen⟩ := (hp.and (lower.and (close.and long))).exists
  have Klt : K < k n := hlen.trans_lt (big n)
  refine ⟨f n,t n,y n,hroot,?_,?_,?_,?_⟩
  · intro i hi
    have b := bound n i (hi.trans Klt.le)
    exact ⟨prime n i (hi.trans Klt.le),b.2.2 (hi.trans_lt Klt),b.2.1.le⟩
  · intro i hi
    have b := step n i (hi.trans Klt)
    exact ⟨b.1,b.2,pay n i (hi.trans Klt)⟩
  · rw [yz,hroot]
    dsimp [z]
    have := mul_le_mul_of_nonneg_left hlo posp.le
    linarith
  · rw [yz,hroot]
    dsimp [z]
    have diff : w n - W < ε/((p:ℚ)+1) := by linarith
    have := (lt_div_iff₀ posp).mp diff
    nlinarith only [this,he]

end Dyadic
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1.H1 := Dyadic.bounded_exterior
