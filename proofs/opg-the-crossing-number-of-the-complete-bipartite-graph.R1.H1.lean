import OMAReductions.R_opg_the_crossing_number_of_the_complete_bipartite_graph_R1

/-!
The vertices on each coordinate axis alternate between the two rays.
The edge with indices i and j lies on Uᵢ x + Vⱼ y = 1, where the absolute
values of the coefficients are i+1 and Tʲ. Two independent edges meet
precisely when they lie in the same quadrant with opposite index orders.
Choosing T larger than m+1 prevents triple crossings. Three distinct
powers would force the consecutive gaps along one coordinate to grow
faster than is possible among the m integer coefficients on the other.
-/

namespace BipDrawing

noncomputable section

private abbrev Plane := ℝ × ℝ

private def seg (u v : ℝ) (t : unitInterval) : Plane := ((1-t.val)/u, t.val/v)

private theorem mem_seg {u v : ℝ} (hu : u  ≠  0) (hv : v  ≠  0) (p : Plane) :
    p ∈ Set.range (seg u v) ↔ 0  ≤  u*p.1 ∧ 0  ≤  v*p.2 ∧ u*p.1 + v*p.2 = 1 := by
  constructor
  · rintro ⟨t,rfl⟩
    dsimp only [seg]
    have hx : u*((1-(t:ℝ))/u) = 1-t := by field_simp
    have hy : v*((t:ℝ)/v) = t := by field_simp
    rw [hx,hy]
    exact ⟨sub_nonneg.mpr t.2.2,t.2.1,by ring⟩
  · rintro ⟨hx,hy,h⟩
    refine ⟨⟨v*p.2,hy,by linarith⟩, Prod.ext ?_ ?_⟩ <;> dsimp [seg]
    · apply (div_eq_iff hu).mpr
      linarith [mul_comm u p.1]
    · field_simp

private def sg (i : ℕ) : ℝ := if i%2=0 then 1 else -1
private def U (i : ℕ) : ℝ := sg i * ((i:ℝ)+1)
private def V (T j : ℕ) : ℝ := sg j * (T:ℝ)^j

private theorem abs_sg (i : ℕ) : |sg i| = 1 := by unfold sg; split <;> norm_num
private theorem sg_sq (i : ℕ) : sg i * sg i = 1 := by unfold sg; split <;> norm_num
private theorem abs_U (i : ℕ) : |U i| = (i:ℝ)+1 := by simp [U,abs_mul,abs_sg,abs_of_nonneg (by positivity : 0  ≤  (i:ℝ)+1)]
private theorem abs_V (T j : ℕ) : |V T j| = (T:ℝ)^j := by simp [V,abs_mul,abs_sg]
private theorem U_ne (i : ℕ) : U i  ≠  0 := by intro h; have := abs_U i; rw [h,abs_zero] at this; linarith [Nat.cast_nonneg (α:=ℝ) i]
private theorem V_ne {T : ℕ} (hT : 1 < T) (j : ℕ) : V T j  ≠  0 := by
  intro h
  have a := abs_V T j
  rw [h,abs_zero] at a
  have ht : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  exact (ne_of_gt (pow_pos ht j)) a.symm
private theorem inj_U : Function.Injective U := by
  intro i j h; have a := congrArg abs h; rw [abs_U,abs_U] at a; exact_mod_cast (by linarith : (i:ℝ) = j)
private theorem inj_V {T : ℕ} (hT : 1 < T) : Function.Injective (V T) := by
  intro i j h; have a := congrArg abs h; rw [abs_V,abs_V] at a
  exact (Nat.pow_right_injective hT) (by exact_mod_cast a)

private theorem xaxis {T i j : ℕ} (ht : 1 < T) (x : ℝ) :
    (x,0) ∈ Set.range (seg (U i) (V T j)) ↔ x = 1/U i := by
  rw [mem_seg (U_ne _) (V_ne ht _)]; simp only [mul_zero,le_refl,add_zero,true_and]
  constructor
  · intro h; apply (eq_div_iff (U_ne _)).mpr; linarith [mul_comm (U i) x]
  · rintro rfl
    have q : U i*(1/U i)=1 := by field_simp [U_ne]
    exact ⟨q.ge.trans' (by norm_num),q⟩

private theorem yaxis {T i j : ℕ} (ht : 1 < T) (y : ℝ) :
    (0,y) ∈ Set.range (seg (U i) (V T j)) ↔ y = 1/V T j := by
  rw [mem_seg (U_ne _) (V_ne ht _)]; simp only [mul_zero,le_refl,zero_add,true_and]
  constructor
  · intro h; apply (eq_div_iff (V_ne ht _)).mpr; linarith [mul_comm (V T j) y]
  · rintro rfl
    have q : V T j*(1/V T j)=1 := by field_simp [V_ne ht]
    exact ⟨q.ge.trans' (by norm_num),q⟩

private theorem weight_line {T i j : ℕ} (ht : 1 < T) {p : Plane}
    (hp : p ∈ Set.range (seg (U i) (V T j))) :
    ((i:ℝ)+1)*|p.1| + (T:ℝ)^j*|p.2|=1 := by
  obtain ⟨hx,hy,he⟩ := (mem_seg (U_ne _) (V_ne ht _) _).mp hp
  rw [←abs_U i,←abs_V T j,←abs_mul,←abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]; exact he

private theorem same_parity {i k : ℕ} {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x  ≠  0)
    (hi : 0  ≤  (sg i*a)*x) (hk : 0  ≤  (sg k*b)*x) : i%2=k%2 := by
  by_contra h; unfold sg at hi hk
  split at hi <;> split at hk <;> first | omega | skip
  all_goals
    simp only [one_mul,neg_mul] at hi hk
    rcases hx.lt_or_gt with g|g
    all_goals first | linarith [mul_neg_of_pos_of_neg ha g] | linarith [mul_neg_of_pos_of_neg hb g] | linarith [mul_pos ha g] | linarith [mul_pos hb g]

private theorem positive_cross {a b a' b' : ℝ} (ha : 0 < a) (hb' : 0 < b')
    (haa : a < a') (hbb : b'<b) : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ a*x+b*y=1 ∧ a'*x+b'*y=1 := by
  have hD : 0 < a'*b-a*b' := by nlinarith [mul_pos ha (sub_pos.mpr hbb),mul_pos (sub_pos.mpr haa) (lt_trans hb' hbb)]
  refine ⟨(b-b')/(a'*b-a*b'),(a'-a)/(a'*b-a*b'),div_pos (sub_pos.mpr hbb) hD,div_pos (sub_pos.mpr haa) hD,?_,?_⟩ <;> rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_eq_iff hD.ne'] <;> ring

private def draw (T i j : ℕ) := seg (U i) (V T j)

private theorem cross_forward {T i k j l : ℕ} (hT : 1 < T) (hik : i < k) (hjl : l < j)
    (hp : i%2=k%2) (hq : j%2=l%2) : (Set.range (draw T i j) ∩ Set.range (draw T k l)).Nonempty := by
  have base : (1:ℝ) < T := by exact_mod_cast hT
  have powPos : 0 < (T:ℝ)^l := by positivity
  obtain ⟨x,y,hx,hy,h1,h2⟩ := positive_cross (a:=(i:ℝ)+1) (a':=(k:ℝ)+1) (by positivity) powPos
    (by exact_mod_cast (by omega : i+1 < k+1)) ((pow_right_strictMono₀ base) hjl)
  have sp : sg k = sg i := by simp [sg,hp]
  have sq : sg l = sg j := by simp [sg,hq]
  have pair (a b : ℝ) (n : ℕ) : (sg n*a)*(sg n*b)=a*b := by rw [mul_mul_mul_comm,sg_sq,one_mul]
  refine ⟨(sg i*x,sg j*y),?_,?_⟩ <;> rw [draw,mem_seg (U_ne _) (V_ne hT _)] <;>
    dsimp only [U,V,Prod.fst,Prod.snd] <;> simp only [sp,sq,pair] <;> exact ⟨by positivity,by positivity,by assumption⟩
private theorem distinct_y {T i k j l : ℕ} (hT : 1 < T) {p : Plane}
    (h : p ∈ Set.range (draw T i j)) (h' : p ∈ Set.range (draw T k l)) (hik : i ≠ k) : p.2  ≠  0 := by
  intro hy
  have pp : p=(p.1,0) := Prod.ext rfl hy
  rw [pp,draw,xaxis hT] at h h'
  exact hik (inj_U (by simpa [one_div] using h.symm.trans h'))

private theorem distinct_x {T i k j l : ℕ} (hT : 1 < T) {p : Plane}
    (h : p ∈ Set.range (draw T i j)) (h' : p ∈ Set.range (draw T k l)) (hjl : j ≠ l) : p.1  ≠  0 := by
  intro hx
  have pp : p=(0,p.2) := Prod.ext hx rfl
  rw [pp,draw,yaxis hT] at h h'
  exact hjl (inj_V hT (by simpa [one_div] using h.symm.trans h'))

private theorem cross_iff {T i k j l : ℕ} (hT : 1 < T) (hik : i ≠ k) (hjl : j ≠ l) :
    (Set.range (draw T i j) ∩ Set.range (draw T k l)).Nonempty ↔
      i%2=k%2 ∧ j%2=l%2 ∧ ((i < k ∧ l < j) ∨ (k < i ∧ j < l)) := by
  constructor
  · rintro ⟨p,h,h'⟩
    have hx := distinct_x hT h h' hjl
    have hy := distinct_y hT h h' hik
    have r := (mem_seg (U_ne _) (V_ne hT _) p).mp h
    have s := (mem_seg (U_ne _) (V_ne hT _) p).mp h'
    have tpos : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
    refine ⟨same_parity (by positivity) (by positivity) hx r.1 s.1,
      same_parity (pow_pos tpos j) (pow_pos tpos l) hy r.2.1 s.2.1,?_⟩
    have he := weight_line hT h
    have he' := weight_line hT h'
    have hv : 1 < (T:ℝ) := by exact_mod_cast hT
    rcases lt_or_gt_of_ne hik with h1|h1 <;> rcases lt_or_gt_of_ne hjl with h2|h2
    · exfalso
      have aa : (i:ℝ) < k := by exact_mod_cast h1
      linarith [mul_lt_mul_of_pos_right aa (abs_pos.mpr hx),mul_lt_mul_of_pos_right (pow_right_strictMono₀ hv h2) (abs_pos.mpr hy), add_mul (i:ℝ) 1 |p.1|,add_mul (k:ℝ) 1 |p.1|]
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h1,h2⟩
    · exfalso
      have aa : (k:ℝ) < i := by exact_mod_cast h1
      linarith [mul_lt_mul_of_pos_right aa (abs_pos.mpr hx),mul_lt_mul_of_pos_right (pow_right_strictMono₀ hv h2) (abs_pos.mpr hy), add_mul (i:ℝ) 1 |p.1|,add_mul (k:ℝ) 1 |p.1|]
  · rintro ⟨hp,hq,h|h⟩
    · exact cross_forward hT h.1 h.2 hp hq
    · rcases cross_forward hT h.1 h.2 hp.symm hq.symm with ⟨p,ha,hb⟩
      exact ⟨p,hb,ha⟩

private theorem unique_meet {u v w z : ℝ} (hu : u  ≠  w) {p q : Plane}
    (p1 : u*p.1+v*p.2=1) (p2 : w*p.1+z*p.2=1)
    (q1 : u*q.1+v*q.2=1) (q2 : w*q.1+z*q.2=1) : p=q := by
  have he (x y : ℝ) (h1 : u*x+v*y=1) (h2 : w*x+z*y=1) : (u*z-w*v)*y=u-w := by
    linear_combination u*h2-w*h1
  have hp := he _ _ p1 p2
  have hq := he _ _ q1 q2
  have hn : u*z-w*v  ≠  0 := by intro e; rw [e,zero_mul] at hp; exact hu (by linarith)
  have hy : p.2=q.2 := mul_left_cancel₀ hn (hp.trans hq.symm)
  have hux : u*p.1=u*q.1 := by rw [hy] at p1; linarith
  have hw : w*p.1=w*q.1 := by rw [hy] at p2; linarith
  by_cases h : u=0
  · have hn : w ≠ 0 := by simpa [h,ne_comm] using hu
    exact Prod.ext (mul_left_cancel₀ hn hw) hy
  · exact Prod.ext (mul_left_cancel₀ h hux) hy

private theorem same_u {T i j l : ℕ} (ht : 1 < T) (hjl : j ≠ l) :
    Set.range (draw T i j) ∩ Set.range (draw T i l) = {(1/U i,0)} := by
  ext p
  constructor
  · rintro ⟨h,h'⟩
    have h1 := ((mem_seg (U_ne _) (V_ne ht _) _).mp h).2.2
    have h2 := ((mem_seg (U_ne _) (V_ne ht _) _).mp h').2.2
    have hy : p.2=0 := (mul_eq_zero.mp (show (V T j-V T l)*p.2=0 by linarith [sub_mul (V T j) (V T l) p.2])).resolve_left (sub_ne_zero.mpr (fun e => hjl (inj_V ht e)))
    have he : p=(p.1,0) := Prod.ext rfl hy
    rw [he,draw,xaxis ht] at h
    exact Prod.ext h hy
  · rintro rfl
    exact ⟨(xaxis ht _).mpr rfl,(xaxis ht _).mpr rfl⟩

private theorem same_v {T i k j : ℕ} (ht : 1 < T) (hik : i ≠ k) :
    Set.range (draw T i j) ∩ Set.range (draw T k j) = {(0,1/V T j)} := by
  ext p
  constructor
  · rintro ⟨h,h'⟩
    have h1 := ((mem_seg (U_ne _) (V_ne ht _) _).mp h).2.2
    have h2 := ((mem_seg (U_ne _) (V_ne ht _) _).mp h').2.2
    have hx : p.1=0 := (mul_eq_zero.mp (show (U i-U k)*p.1=0 by linarith [sub_mul (U i) (U k) p.1])).resolve_left (sub_ne_zero.mpr (fun e => hik (inj_U e)))
    have he : p=(0,p.2) := Prod.ext hx rfl
    rw [he,draw,yaxis ht] at h
    exact Prod.ext hx h
  · rintro rfl
    exact ⟨(yaxis ht _).mpr rfl,(yaxis ht _).mpr rfl⟩

private theorem no_middle {m T i₁ i₂ i₃ j₁ j₂ j₃ : ℕ} (hm : m+1 < T) (hi₂ : i₂ < m)
    (ha : j₁ < j₂) (hb : j₂ < j₃) {p : Plane} (hy : p.2 ≠ 0)
    (h₁ : p ∈ Set.range (draw T i₁ j₁)) (h₂ : p ∈ Set.range (draw T i₂ j₂)) (h₃ : p ∈ Set.range (draw T i₃ j₃)) : False := by
  have ht : 1 < T := by omega
  have hT : (1:ℝ) < T := by exact_mod_cast ht
  have l₁ := weight_line ht h₁
  have l₂ := weight_line ht h₂
  have l₃ := weight_line ht h₃
  let x := |p.1|
  let y := |p.2|
  change ((i₁:ℝ)+1)*x+(T:ℝ)^j₁*y=1 at l₁
  change ((i₂:ℝ)+1)*x+(T:ℝ)^j₂*y=1 at l₂
  change ((i₃:ℝ)+1)*x+(T:ℝ)^j₃*y=1 at l₃
  have ypos : 0 < y := abs_pos.mpr hy
  have xpos : 0 ≤ x := abs_nonneg _
  have ppos := mul_lt_mul_of_pos_right (pow_right_strictMono₀ hT ha) ypos
  have decr : i₂ < i₁ := by
    by_contra! h
    have hh : (i₁:ℝ)+1  ≤  i₂+1 := by exact_mod_cast Nat.add_le_add_right h 1
    linarith [mul_le_mul_of_nonneg_right hh xpos]
  have gap₁ : (1:ℝ) ≤ i₁-i₂ := by
    have h : (i₂:ℝ)+1 ≤ i₁ := by exact_mod_cast decr
    linarith
  have A : x  ≤  ((T:ℝ)^j₂-(T:ℝ)^j₁)*y := by nlinarith [mul_nonneg (sub_nonneg.mpr gap₁) xpos]
  have mm : ((i₂:ℝ)-i₃) ≤ m := by
    have h : (i₂:ℝ) ≤ m := by exact_mod_cast hi₂.le
    linarith [Nat.cast_nonneg (α:=ℝ) i₃]
  have B : ((T:ℝ)^j₃-(T:ℝ)^j₂)*y  ≤  (m:ℝ)*x := by nlinarith [mul_nonneg (sub_nonneg.mpr mm) xpos]
  have C : (T:ℝ)^j₂*T  ≤  (T:ℝ)^j₃ := by rw [←pow_succ]; exact (pow_right_strictMono₀ hT).monotone hb
  have D : (m:ℝ)+1 < T := by exact_mod_cast hm
  have e : (0:ℝ) < (T:ℝ)^j₂ := pow_pos (by linarith) _
  have e' : 0 ≤ (m:ℝ)*(T:ℝ)^j₁ := by positivity
  have d : (m:ℝ)*((T:ℝ)^j₂-(T:ℝ)^j₁) < (T:ℝ)^j₃-(T:ℝ)^j₂ := by nlinarith [mul_lt_mul_of_pos_left D e]
  have := mul_lt_mul_of_pos_right d ypos
  nlinarith [mul_le_mul_of_nonneg_left A (Nat.cast_nonneg (α:=ℝ) m)]
/-- Pairs of vertices, in increasing order, that lie on the same ray. -/
private def sidePairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1.val < p.2.val ∧ p.1.val%2=p.2.val%2

private def halfEquiv (m : ℕ) : (sidePairs m : Type) ≃ (Σ k : Fin m, Fin (k.val/2)) where
  toFun p := ⟨p.val.2, p.val.1.val/2, by
    have h := (Finset.mem_filter.mp p.property).2
    omega⟩
  invFun p := ⟨(⟨2*p.2.val+p.1.val%2,by have := p.2.isLt; have := p.1.isLt; omega⟩,p.1), by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩ <;> dsimp <;> have := p.2.isLt <;> omega⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext
      have h := (Finset.mem_filter.mp p.property).2
      dsimp; omega
    · rfl
  right_inv p := by
    obtain ⟨k,t⟩ := p
    apply congrArg (Sigma.mk k)
    apply Fin.ext
    dsimp; omega

private theorem sum_halves (m : ℕ) : (∑ k : Fin m, k.val/2) = m/2*((m-1)/2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    cases m with
    | zero => decide
    | succ k =>
      have a : (k+2)/2=k/2+1 := by omega
      simp only [Nat.add_sub_cancel,a]
      ring

private theorem side_card (m : ℕ) : (sidePairs m).card = m/2*((m-1)/2) := by
  have h := Fintype.card_congr (halfEquiv m)
  simpa only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_fin,sum_halves] using h

private def oriented {m n : ℕ} (q : (Fin m × Fin n) × (Fin m × Fin n)) : Prop :=
  q.1.1.val%2=q.2.1.val%2 ∧ q.1.2.val%2=q.2.2.val%2 ∧
    ((q.1.1.val < q.2.1.val ∧ q.2.2.val < q.1.2.val) ∨ (q.2.1.val < q.1.1.val ∧ q.1.2.val < q.2.2.val))

private def edgeSet (m n : ℕ) : Finset ((Fin m × Fin n) × (Fin m × Fin n)) :=
  Finset.univ.filter fun q => @decide (oriented q) (by unfold oriented; infer_instance)

private theorem in_edgeSet {m n : ℕ} (q : (Fin m × Fin n) × (Fin m × Fin n)) :
    q ∈ edgeSet m n ↔ oriented q := by simp [edgeSet]

private def edgeEquiv (m n : ℕ) : ↥(edgeSet m n) ≃ Bool × ↥(sidePairs m) × ↥(sidePairs n) where
  toFun q := by
    have h := (in_edgeSet _).mp q.property
    by_cases t : q.val.1.1.val < q.val.2.1.val
    · exact (false,⟨(q.val.1.1,q.val.2.1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,h.1⟩⟩,
        ⟨(q.val.2.2,q.val.1.2),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only; rcases h.2.2 with z|z <;> omega,h.2.1.symm⟩⟩)
    · exact (true,⟨(q.val.2.1,q.val.1.1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only; rcases h.2.2 with z|z <;> omega,h.1.symm⟩⟩,
        ⟨(q.val.1.2,q.val.2.2),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only; rcases h.2.2 with z|z <;> omega,h.2.1⟩⟩)
  invFun q :=
    let p := q.2.1
    let s := q.2.2
    let h := (Finset.mem_filter.mp p.property).2
    let j := (Finset.mem_filter.mp s.property).2
    if q.1 then
      ⟨((p.val.2,s.val.1),(p.val.1,s.val.2)),(in_edgeSet _).mpr ⟨h.2.symm,j.2,Or.inr ⟨h.1,j.1⟩⟩⟩
    else
      ⟨((p.val.1,s.val.2),(p.val.2,s.val.1)),(in_edgeSet _).mpr ⟨h.2,j.2.symm,Or.inl ⟨h.1,j.1⟩⟩⟩
  left_inv q := by
    apply Subtype.ext
    by_cases ht : q.val.1.1.val < q.val.2.1.val <;> simp [ht]
  right_inv q := by
    rcases q with ⟨b,p,s⟩
    have h := (Finset.mem_filter.mp p.property).2.1
    have hn := not_lt_of_ge h.le
    cases b <;> simp [h,hn]

private theorem edge_card (m n : ℕ) : (edgeSet m n).card = 2*(m/2*((m-1)/2))*(n/2*((n-1)/2)) := by
  have h := Fintype.card_congr (edgeEquiv m n)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,side_card,mul_assoc] using h
private def liftPlane (p : Plane) : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1,p.2]

private theorem lift_inj : Function.Injective liftPlane := by
  intro p q h
  have h' := (EuclideanSpace.equiv (Fin 2) ℝ).symm.injective h
  exact Prod.ext (congrFun h' 0) (congrFun h' 1)

private theorem lift_cont : Continuous liftPlane := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private def vertex {m n : ℕ} (T : ℕ) : Fin m ⊕ Fin n → Plane :=
  Sum.elim (fun i => (1/U i.val,0)) (fun j => (0,1/V T j.val))

private theorem vertex_inj {m n T : ℕ} (ht : 1 < T) : Function.Injective (vertex (m:=m) (n:=n) T) := by
  rintro (i|j) (k|l) h
  · apply congrArg Sum.inl; apply Fin.ext; apply inj_U
    simpa [vertex,one_div] using congrArg Prod.fst h
  · exfalso; simpa [vertex,U_ne] using congrArg Prod.fst h
  · exfalso; simpa [vertex,U_ne] using congrArg Prod.fst h.symm
  · apply congrArg Sum.inr; apply Fin.ext; apply inj_V ht
    simpa [vertex,one_div] using congrArg Prod.snd h

private def arc {m n : ℕ} (T : ℕ) (e : Fin m × Fin n) := liftPlane ∘ draw T e.1.val e.2.val

private theorem lift_mem {m n T : ℕ} (e : Fin m × Fin n) (p : Plane) :
    liftPlane p ∈ Set.range (arc T e) ↔ p ∈ Set.range (draw T e.1.val e.2.val) := by
  constructor
  · rintro ⟨t,h⟩; exact ⟨t,lift_inj h⟩
  · rintro ⟨t,rfl⟩; exact ⟨t,rfl⟩

private theorem lift_inter {m n T : ℕ} (e f : Fin m × Fin n) :
    Set.range (arc T e) ∩ Set.range (arc T f) = liftPlane '' (Set.range (draw T e.1.val e.2.val) ∩ Set.range (draw T f.1.val f.2.val)) := by
  ext p
  constructor
  · rintro ⟨⟨t,rfl⟩,h⟩
    exact ⟨_,⟨⟨t,rfl⟩,(lift_mem f _).mp h⟩,rfl⟩
  · rintro ⟨q,⟨h,h'⟩,rfl⟩
    exact ⟨(lift_mem e q).mpr h,(lift_mem f q).mpr h'⟩

private theorem middle_cases {a b c : ℕ} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by omega

private theorem triple {m n T : ℕ} (hT : m+1 < T) (e f g : Fin m × Fin n) {p : Plane}
    (h₀ : p ∉ Set.range (vertex (m:=m) (n:=n) T))
    (he : p ∈ Set.range (draw T e.1.val e.2.val)) (hf : p ∈ Set.range (draw T f.1.val f.2.val))
    (hg : p ∈ Set.range (draw T g.1.val g.2.val)) : e=f ∨ e=g ∨ f=g := by
  have ht : 1 < T := by omega
  have hy : p.2 ≠ 0 := by
    intro z
    have hh : p=(p.1,0) := Prod.ext rfl z
    rw [hh,draw,xaxis ht] at he
    exact h₀ ⟨Sum.inl e.1,(Prod.ext he z).symm⟩
  have getEq (a b : Fin m × Fin n) (h₁ : p ∈ Set.range (draw T a.1.val a.2.val))
      (h₂ : p ∈ Set.range (draw T b.1.val b.2.val)) (eq : a.2.val=b.2.val) : a=b := by
    have ej : a.2=b.2 := Fin.ext eq
    apply Prod.ext _ ej
    by_contra h
    have ii : a.1.val ≠ b.1.val := fun h' => h (Fin.ext h')
    have h₂' : p ∈ Set.range (draw T b.1.val a.2.val) := by simpa [ej] using h₂
    have hm : p ∈ Set.range (draw T a.1.val a.2.val) ∩ Set.range (draw T b.1.val a.2.val) := ⟨h₁,h₂'⟩
    rw [same_v ht ii,Set.mem_singleton_iff] at hm
    exact h₀ ⟨Sum.inr a.2,hm.symm⟩
  by_cases ef : e.2.val=f.2.val
  · exact Or.inl (getEq e f he hf ef)
  by_cases eg : e.2.val=g.2.val
  · exact Or.inr (Or.inl (getEq e g he hg eg))
  by_cases fg : f.2.val=g.2.val
  · exact Or.inr (Or.inr (getEq f g hf hg fg))
  exfalso
  rcases middle_cases ef fg eg with h|h|h|h|h|h
  · exact no_middle hT f.1.isLt h.1 h.2 hy he hf hg
  · exact no_middle hT g.1.isLt h.1 h.2 hy he hg hf
  · exact no_middle hT e.1.isLt h.1 h.2 hy hf he hg
  · exact no_middle hT g.1.isLt h.1 h.2 hy hf hg he
  · exact no_middle hT e.1.isLt h.1 h.2 hy hg he hf
  · exact no_middle hT f.1.isLt h.1 h.2 hy hg hf he

end
end BipDrawing

open BipDrawing in
private theorem drawingProof : OMA.R_opg_the_crossing_number_of_the_complete_bipartite_graph_R1.H1 := by
  classical
  intro m n _
  let T := m+3
  have ht : 1 < T := by dsimp [T]; omega
  change ∃ _ _, _
  refine ⟨liftPlane ∘ vertex T,arc T,lift_inj.comp (vertex_inj ht),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    apply lift_cont.comp
    unfold draw seg
    fun_prop
  · intro e t s h
    have hh := congrArg Prod.snd (lift_inj h)
    apply Subtype.ext
    exact (div_left_inj' (V_ne ht _)).mp hh
  · intro e; apply congrArg liftPlane; simp [draw,seg,vertex]
  · intro e; apply congrArg liftPlane; simp [draw,seg,vertex]
  · intro e v he hf
    change liftPlane (vertex T v) ∉ Set.range (arc T e)
    rw [lift_mem]; cases v with
    | inl i =>
      intro h
      have r := (xaxis ht _).mp h
      exact he (congrArg Sum.inl (Fin.ext (inj_U (by simpa [one_div] using r))))
    | inr i =>
      intro h
      have r := (yaxis ht _).mp h
      exact hf (congrArg Sum.inr (Fin.ext (inj_V ht (by simpa [one_div] using r))))
  · intro e f hne hi
    have hj : e.2.val ≠ f.2.val := fun h => hne (Prod.ext hi (Fin.ext h))
    rw [lift_inter,←hi,same_u ht hj,Set.image_singleton]; rfl
  · intro e f hne hj
    have hi : e.1.val ≠ f.1.val := fun h => hne (Prod.ext (Fin.ext h) hj)
    rw [lift_inter,←hj,same_v ht hi,Set.image_singleton]; rfl
  · intro e f hn
    have hi : U e.1.val  ≠  U f.1.val := fun h => hn (Or.inl (Fin.ext (inj_U h)))
    rw [lift_inter]
    apply Set.Subsingleton.image
    rintro p ⟨h₁,h₂⟩ q ⟨h₃,h₄⟩
    exact unique_meet hi ((mem_seg (U_ne _) (V_ne ht _) _).mp h₁).2.2
      ((mem_seg (U_ne _) (V_ne ht _) _).mp h₂).2.2 ((mem_seg (U_ne _) (V_ne ht _) _).mp h₃).2.2
      ((mem_seg (U_ne _) (V_ne ht _) _).mp h₄).2.2
  · rintro p hpos e f g ⟨t,rfl⟩ hf hg
    apply triple (T:=T) (by dsimp [T]; omega) e f g _ ⟨t,rfl⟩ ((lift_mem f _).mp hf) ((lift_mem g _).mp hg)
    rintro ⟨v,h⟩
    exact hpos ⟨v,congrArg liftPlane h⟩
  · have hset : (Finset.univ.filter fun q : (Fin m × Fin n) × (Fin m × Fin n) =>
          ¬ (q.1.1=q.2.1 ∨ q.1.2=q.2.2) ∧ (Set.range (arc T q.1) ∩ Set.range (arc T q.2)).Nonempty) = edgeSet m n := by
      ext q
      rw [Finset.mem_filter, in_edgeSet, lift_inter, Set.image_nonempty]
      simp only [Finset.mem_univ,true_and,not_or,oriented]
      constructor
      · rintro ⟨⟨hi,hj⟩,hr⟩
        exact (cross_iff ht (fun a => hi (Fin.ext a)) (fun a => hj (Fin.ext a))).mp hr
      · rintro h
        have hi : q.1.1.val ≠ q.2.1.val := by rcases h.2.2 with v|v <;> omega
        have hj : q.1.2.val ≠ q.2.2.val := by rcases h.2.2 with v|v <;> omega
        exact ⟨⟨fun e => hi (congrArg Fin.val e),fun e => hj (congrArg Fin.val e)⟩,(cross_iff ht hi hj).mpr h⟩
    rw [hset,edge_card]
    rw [show 2*(m/2*((m-1)/2))*(n/2*((n-1)/2))=(m/2*((m-1)/2)*(n/2)*((n-1)/2))*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_complete_bipartite_graph_R1.H1 := drawingProof
