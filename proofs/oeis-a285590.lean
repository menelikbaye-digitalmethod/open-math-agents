import OMAStatements.S_oeis_a285590
namespace Compression
open OMA.S_oeis_a285590 Filter
private abbrev W := List Bool

private def enc (f : Bool → Bool → W) (p : Bool) : W → W
  | [] => []
  | a::w => f p a ++ enc f a w

private def block (p a : Bool) : W :=
  if a then (if p then [true,false] else [false,true,false]) else [true]

private def adj (b p : Bool) : W → ℕ
  | [] => 0
  | a::w => (if p=b ∧ a=b then 1 else 0) + adj b a w

private lemma sig_enc (p : Bool) (w : W) :
    enc (fun _ ↦ tile) p w=w.flatMap tile := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => simp [enc,ih]

private lemma compression (p : Bool) (w : W) :
    compress (if p then some false else none) (w.flatMap tile)=enc block p w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    cases p <;> cases a <;>
      simp [enc,block,tile,compress] at * <;> tauto

private lemma image_data (p : Bool) (w : W) :
    (w.flatMap tile).length=2*w.length+2*w.count true ∧
    (w.flatMap tile).count true=2*w.length ∧
    adj false (!p) (w.flatMap tile)=adj true p w ∧
    adj true (!p) (w.flatMap tile)=w.length+adj false p w ∧
    (enc block p w).count true=w.length ∧
    (enc block p w).count false+adj true p w=2*w.count true := by
  induction w generalizing p with
  | nil => simp [enc,adj]
  | cons a w ih =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih a
    cases p <;> cases a <;>
      simp [tile,adj,block,enc] at * <;> omega

private lemma cut (f : Bool → Bool → W) (B : ℕ) (hf : ∀ p a, (f p a).length≤B)
    (p : Bool) (w : W) (n : ℕ) : ∃ v : W, v <+: w ∧ ∃ r : W,
      (enc f p w).take n=enc f p v ++ r ∧ r.length≤B := by
  induction w generalizing p n with
  | nil => exact ⟨[],⟨[],rfl⟩,[],by simp [enc],by simp⟩
  | cons a w ih =>
    by_cases h : n≤(f p a).length
    · refine ⟨[],⟨a::w,rfl⟩,(f p a).take n,?_,?_⟩
      · simp [enc,List.take_append_of_le_length h]
      · exact (List.length_take_le' _ _).trans (hf p a)
    · obtain ⟨v,⟨s,hs⟩,r,he,hr⟩ := ih a (n-(f p a).length)
      refine ⟨a::v,⟨s,by simp [hs]⟩,r,?_,hr⟩
      rw [enc,List.take_append,List.take_of_length_le (by omega),he,enc,List.append_assoc]

private lemma adj_tail (b p : Bool) (w r : W) :
    adj b p w ≤ adj b p (w++r) ∧ adj b p (w++r)≤adj b p w+r.length := by
  have bound (u : W) (q : Bool) : adj b q u ≤ u.length := by
    induction u generalizing q with
    | nil => simp [adj]
    | cons x u ih => specialize ih x; simp [adj]; split <;> omega
  induction w generalizing p with
  | nil => simpa [adj] using bound r p
  | cons x w ih => specialize ih x; simp [adj] at *; omega

private lemma binary_count (w : W) : w.count false+w.count true=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp only [List.length_cons,List.count_cons_self,List.count_cons_of_ne (by decide : false≠true),List.count_cons_of_ne (by decide : true≠false)] <;> omega

private noncomputable def q : ℝ := (Real.sqrt 5-1)/2
private noncomputable def a : ℝ := 1-2*Real.sqrt 5/5
private noncomputable def b : ℝ := 3*Real.sqrt 5/5-1
private noncomputable def t : ℝ := 2*Real.sqrt 5/5

private lemma constants :
    0≤q ∧ q≤5/8 ∧ 0≤a ∧ a≤1 ∧ 0≤b ∧ b≤1 ∧
    q^2+q=1 ∧ (2+2*q)*a=b ∧ (2+2*q)*b=1+a ∧ 2*q-b=t ∧ 0<t ∧ t≤1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have p := Real.sqrt_nonneg 5
  dsimp [q,a,b,t]
  have lo : 2 ≤ Real.sqrt 5 := by nlinarith
  have hi : Real.sqrt 5 ≤ 9/4 := by apply le_of_sq_le_sq _ (by norm_num); nlinarith
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

private def Good (p : Bool) (w : W) : Prop :=
  |(w.count true:ℝ)-q*w.length| ≤ 100*Real.sqrt w.length ∧
  |(adj false p w:ℝ)-a*w.length| ≤ 1000*Real.sqrt w.length ∧
  |(adj true p w:ℝ)-b*w.length| ≤ 1000*Real.sqrt w.length

private lemma shrink (x y : ℝ) (hx : 0≤x) (hy : 2*x≤y) :
    Real.sqrt x≤(72/100)*Real.sqrt y := by
  have hy' : 0≤y := by linarith
  have H : (Real.sqrt x)^2 ≤ ((72/100)*Real.sqrt y)^2 := by
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy']
  apply le_of_sq_le_sq H
  positivity

private lemma tail_error (c m e : ℝ) (hc : 0≤c) (hC : c≤1)
    (hm : 0 ≤ m) (hM : m≤4) (he : 0≤e) (hE : e≤4) : |e-c*m|≤8 := by
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg hc hm,mul_nonneg (sub_nonneg.mpr hC) hm]

private lemma extend_good (p : Bool) (v r : W) (hr : r.length≤4) (hv : Good (!p) v) :
    Good p (v.flatMap tile ++ r) := by
  let w := v.flatMap tile ++ r
  change Good p w
  by_cases h0 : w.length=0
  · have hw : w=[] := List.length_eq_zero_iff.mp h0
    rw [hw]; simp [Good,adj]
  have hlen : 1≤Real.sqrt w.length := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show 1≤w.length by omega)
  obtain ⟨hq,hQ,ha,hA,hb,hB,hq2,hae,hbe,_,_,_⟩ := constants
  obtain ⟨hL,hO,h0,h1,_,_⟩ := image_data (!p) v
  simp only [Bool.not_not] at h0 h1
  have L : (w.length:ℝ)=2*v.length+2*v.count true+r.length := by
    dsimp [w]; exact_mod_cast (by rw [List.length_append,hL] :
      (v.flatMap tile++r).length=2*v.length+2*v.count true+r.length)
  have S := shrink (v.length:ℝ) w.length (by positivity) (by linarith [show (0:ℝ)≤v.count true by positivity,show (0:ℝ)≤r.length by positivity])
  have R : (r.length:ℝ)≤4 := by exact_mod_cast hr
  have E (c z z' : ℝ) (hc : 0≤c) (hC : c≤1) (hl : z'≤z) (hu : z≤z'+r.length) :
      |(z-c*w.length) - (z'-c*(2*v.length+2*v.count true))| ≤ 8 := by
    rw [show z-c*w.length-(z'-c*(2*v.length+2*v.count true)) =
      (z-z')-c*r.length by rw [L]; ring]
    exact tail_error c _ _ hc hC (by positivity) R (by linarith) (by linarith)
  have H₀ := adj_tail false p (v.flatMap tile) r
  have H₁ := adj_tail true p (v.flatMap tile) r
  have U₀ := E a (adj false p w) (adj true (!p) v) ha hA
    (by rw [←h0]; exact_mod_cast H₀.1) (by rw [←h0]; exact_mod_cast H₀.2)
  have U₁ := E b (adj true p w) ((v.length:ℝ)+adj false (!p) v) hb hB
    (by exact_mod_cast (h1 ▸ H₁.1)) (by exact_mod_cast (h1 ▸ H₁.2))
  have hwO : w.count true=2*v.length+r.count true := by simp [w,hO]
  have U := E q (w.count true) (2*(v.length:ℝ)) hq (by linarith)
    (by rw [hwO]; push_cast; linarith [show (0:ℝ)≤r.count true by positivity]) (by rw [hwO]; push_cast; have h := List.count_le_length (a:=true) (l:=r); exact_mod_cast (by omega : 2*v.length+r.count true≤2*v.length+r.length))
  obtain ⟨hv₁,hv₂,hv₃⟩ := hv
  have D (c k : ℝ) (hc : 0≤c) (hC : c≤k) :
      |c*((v.count true:ℝ)-q*v.length)| ≤ k*(100*((72/100)*Real.sqrt w.length)) := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul hC (hv₁.trans (by linarith)) (abs_nonneg _) (hc.trans hC)
  have transE (x y K : ℝ) (h : |x-y|≤8) (hy : |y|≤K) : |x|≤K+8 := by
    calc |x| = |x-y+y| := by ring_nf
         _ ≤ |x-y|+|y| := abs_add_le _ _
         _ ≤ K+8 := by linarith
  constructor
  · apply (transE _ _ _ U ?_).trans (by linarith : (5/4:ℝ)*(100*((72/100)*Real.sqrt w.length))+8 ≤ 100*Real.sqrt w.length)
    rw [show 2*(v.length:ℝ)-q*(2*v.length+2*v.count true) =
        -(2*q*((v.count true:ℝ)-q*v.length)) by linear_combination -2*(v.length:ℝ)*hq2]
    rw [abs_neg]; exact D _ _ (by linarith) (by linarith)
  constructor
  · have I : (adj true (!p) v:ℝ)-a*(2*v.length+2*v.count true)=
        ((adj true (!p) v:ℝ)-b*v.length) - 2*a*((v.count true:ℝ)-q*v.length) := by
        linear_combination -(v.length:ℝ)*hae
    rw [I] at U₀
    exact (transE _ _ _ U₀ ((abs_sub _ _).trans
      (add_le_add hv₃ (D _ 2 (by linarith) (by linarith))))).trans (by linarith)
  · have I : ((v.length:ℝ)+adj false (!p) v)-b*(2*v.length+2*v.count true)=
        ((adj false (!p) v:ℝ)-a*v.length) - 2*b*((v.count true:ℝ)-q*v.length) := by
        linear_combination -(v.length:ℝ)*hbe
    rw [I] at U₁
    exact (transE _ _ _ U₁ ((abs_sub _ _).trans
      (add_le_add hv₂ (D _ 2 (by linarith) (by linarith))))).trans (by linarith)

private lemma all_good (k : ℕ) (n : ℕ) (p : Bool) : Good p ((iter k).take n) := by
  induction k generalizing n p with
  | zero =>
    cases n with
    | zero => simp [iter,Good,adj]
    | succ n =>
      obtain ⟨hq,hQ,ha,hA,hb,hB,_⟩ := constants
      cases p <;> simp [iter,Good,adj,abs_le] <;> constructor <;> (repeat' constructor) <;> linarith
  | succ k ih =>
    obtain ⟨v,⟨s,hs⟩,r,he,hr⟩ := cut (fun _ ↦ tile) 4 (by intro p a; cases a <;> decide) false (iter k) n
    simp only [sig_enc] at he
    rw [iter,he]
    apply extend_good _ _ _ hr
    have hv := ih v.length (!p)
    rw [←hs,List.take_append_length] at hv
    exact hv

private lemma all_prefixes (k m : ℕ) (hm : m ≤ (word k).length) :
    |(((word k).take m).count false:ℝ)-t*((word k).take m).count true| ≤
      1200*Real.sqrt m+6 := by
  let u := iter (2*k+1)
  have Wk : word k=enc block false u := by
    change compress none ((iter (2*k+1)).flatMap tile)=_
    exact compression false u
  obtain ⟨v,⟨s,hs⟩,r,he,hr⟩ := cut block 3 (by intro p x; cases p <;> cases x <;> decide) false u m
  rw [Wk] at hm ⊢
  rw [he]
  have H := all_good (2*k+1) v.length false
  change Good false (u.take v.length) at H
  rw [←hs,List.take_append_length] at H
  obtain ⟨H₁,_,H₃⟩ := H
  obtain ⟨_,_,_,_,one,zero⟩ := image_data false v
  obtain ⟨_,_,_,_,_,_,_,_,_,ht,ht₀,ht₁⟩ := constants
  have hz : ((enc block false v).count false:ℝ)+(adj true false v:ℝ)=2*(v.count true:ℝ) := by exact_mod_cast zero
  have I : ((enc block false v++r).count false:ℝ)-t*(enc block false v++r).count true =
    2*((v.count true:ℝ)-q*v.length)-((adj true false v:ℝ)-b*v.length)+
      ((r.count false:ℝ)-t*r.count true) := by
    simp only [List.count_append,Nat.cast_add,one]; linear_combination hz + (v.length:ℝ)*ht
  have bound (d : Bool) : (r.count d:ℝ)≤3 := by exact_mod_cast ((List.count_le_length).trans hr : r.count d≤3)
  have small : |(r.count false:ℝ)-t*r.count true|≤6 := by
    rw [abs_le]; constructor <;> nlinarith [bound false,bound true,
        mul_nonneg ht₀.le (show (0:ℝ)≤r.count true by positivity),
        mul_nonneg (sub_nonneg.mpr ht₁) (show (0:ℝ)≤r.count true by positivity),
        show (0:ℝ)≤r.count false by positivity]
  have Lv : v.length≤ m := by
    have hv : (enc block false v).count true≤(enc block false v++r).length :=
      List.count_le_length.trans (by simp)
    rw [one,←he,List.length_take,Nat.min_eq_left hm] at hv
    exact hv
  rw [I]
  have htwo : |2*((v.count true:ℝ)-q*v.length)| ≤ 2*(100*Real.sqrt v.length) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have M := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add htwo H₃)) small)
  linarith [Real.sqrt_le_sqrt (show (v.length:ℝ)≤ m by exact_mod_cast Lv)]

private lemma long (k : ℕ) : k+1≤(iter k).length := by
  induction k with
  | zero => decide
  | succ k ih => rw [iter,(image_data false (iter k)).1]; omega

private lemma count_cut (d : Bool) (w : W) (n : ℕ) (hn : n≤w.count d) :
    ∃ m ≤ w.length, (w.take m).count d=n := by
  induction w generalizing n with
  | nil => simp_all
  | cons x w ih =>
    cases n with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ n =>
      by_cases h : x=d
      · subst x
        have hh : n≤w.count d := by simpa [List.count_cons] using hn
        obtain ⟨m,hm,he⟩ := ih n hh
        exact ⟨m+1,by simpa,by simp [he]⟩
      · have hh : n+1≤w.count d := by simpa [List.count_cons,h,Ne.symm h] using hn
        obtain ⟨m,hm,he⟩ := ih (n+1) hh
        exact ⟨m+1,by simpa,by simp [he,h]⟩

private lemma many_zero (p : Bool) (w : W) : w.count true≤(enc block p w).count false := by
  induction w generalizing p with
  | nil => simp [enc]
  | cons x w ih => specialize ih x; cases p <;> cases x <;> simp [enc,block] at * <;> omega

private lemma position_spec (d : Bool) (n : ℕ) :
    ∃ k, pos d n≤(word k).length ∧ ((word k).take (pos d n)).count d=n := by
  apply Nat.sInf_mem (s:={m : ℕ | ∃ k, m ≤ (word k).length ∧ ((word k).take m).count d=n})
  have Wn : word n=enc block false (iter (2*n+1)) := compression false _
  have H : n≤(word n).count d := by
    rw [Wn]
    cases d with
    | false =>
      apply le_trans _ (many_zero _ _)
      rw [iter,(image_data false (iter (2*n))).2.1]
      have := long (2*n); omega
    | true => rw [(image_data false _).2.2.2.2.1]; have := long (2*n+1); omega
  obtain ⟨m,hm,he⟩ := count_cut _ _ n H
  exact ⟨m,n,hm,he⟩

private noncomputable def weight (d : Bool) : ℝ := if d then 1 else t

private lemma position_est (d : Bool) (n : ℕ) :
    n≤pos d n ∧ |(1+t)*n-weight d*pos d n|≤1200*Real.sqrt (pos d n)+6 := by
  obtain ⟨k,hm,he⟩ := position_spec d n
  let w := (word k).take (pos d n)
  have H := all_prefixes k (pos d n) hm
  have hL : w.length=pos d n := by simp [w,Nat.min_eq_left hm]
  have h : w.count d=n := he
  have hP : (w.count false:ℝ)+(w.count true:ℝ)=pos d n := by exact_mod_cast ((binary_count w).trans hL)
  constructor
  · calc n = w.count d := h.symm
         _ ≤ w.length := List.count_le_length
         _ = pos d n := hL
  · change |(w.count false:ℝ)-t*w.count true|≤_ at H
    have h' : (w.count d:ℝ)=n := by exact_mod_cast h
    cases d with
    | false =>
      rw [show weight false=t by rfl,show (1+t)*(n:ℝ)-t*pos false n =
        (w.count false:ℝ)-t*w.count true by linear_combination -(1+t)*h' + t*hP]
      exact H
    | true =>
      rw [show weight true=1 by rfl,one_mul,show (1+t)*(n:ℝ)-pos true n =
        -((w.count false:ℝ)-t*w.count true) by linear_combination -(1+t)*h' + hP,abs_neg]
      exact H

private lemma reciprocal (d : Bool) : Tendsto (fun n : ℕ ↦ (pos d n:ℝ)/n) atTop
    (nhds ((1+t)/weight d)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ht,_⟩ := constants
  have hd : 0<weight d := by cases d <;> simp [weight,ht]
  have H : Tendsto (fun n : ℕ ↦ (1+t)*n/(pos d n:ℝ)) atTop (nhds (weight d)) := by
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨N,hN⟩ := exists_nat_gt ((1206/e+1)^2)
    refine ⟨N,fun n hn ↦ ?_⟩
    obtain ⟨hnm,hE⟩ := position_est d n
    let M : ℝ := pos d n
    have hMN : (N:ℝ)≤ M := by dsimp [M]; exact_mod_cast hn.trans hnm
    have he0 : 0≤1206/e := by positivity
    have hm0 : 0≤ M := by dsimp [M]; positivity
    have hS := Real.sqrt_nonneg M
    have hS2 := Real.sq_sqrt hm0
    have hlarge : 1206/e+1<Real.sqrt M := by
      by_contra! hbad
      nlinarith [mul_self_le_mul_self hS hbad]
    have hM : 0<M := by nlinarith
    rw [Real.dist_eq,show (1+t)*(n:ℝ)/(pos d n:ℝ)-weight d =
       ((1+t)*n-weight d*M)/M by change (1+t)*n/M-weight d=((1+t)*n-weight d*M)/M; field_simp [hM.ne'],abs_div,abs_of_pos hM,div_lt_iff₀ hM]
    change |(1+t)*(n:ℝ)-weight d*M|≤1200*Real.sqrt M+6 at hE
    have E : 1206<e*Real.sqrt M := by
      have := (div_lt_iff₀ he).mp (show 1206/e<Real.sqrt M by linarith)
      linarith
    nlinarith [mul_lt_mul_of_pos_right E (by linarith : 0<Real.sqrt M)]
  have J := (tendsto_const_nhds (x:=1+t) (f:=atTop (α:=ℕ))).div H hd.ne'
  apply J.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have mp : (0:ℝ)<pos d n := by exact_mod_cast (show 0<pos d n by have := (position_est d n).1; omega)
  change (1+t)/((1+t)*n/(pos d n:ℝ))=(pos d n:ℝ)/n
  field_simp [ne_of_gt (show 0<1+t by linarith)]

theorem result : OMA.S_oeis_a285590.Statement := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have sp : 0<Real.sqrt 5 := by positivity
  have S : Real.sqrt (5/4)=Real.sqrt 5/2 := by rw [Real.sqrt_div (by norm_num)]; norm_num
  have T : Real.sqrt (4/5)=2*Real.sqrt 5/5 := by
    rw [Real.sqrt_div (by norm_num)]; norm_num
    field_simp; nlinarith
  constructor
  · convert reciprocal false using 2
    rw [S]; simp [weight,t]; field_simp; nlinarith
  · convert reciprocal true using 2
    rw [T]; simp [weight,t]

end Compression

theorem OMA.solution : type_of% @OMA.S_oeis_a285590.main := Compression.result
