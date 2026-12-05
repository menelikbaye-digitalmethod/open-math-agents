import OMAStatements.S_mo_264845

namespace OMA.S_mo_264845

open Set
open scoped BigOperators

private def turn {d : ℕ} (i j : Fin d) (v : E d) : E d :=
  WithLp.toLp 2 fun k => if k=i then v j else if k=j then -(v i) else v k

private def developed {d : ℕ} (i j : Fin d) (x : E d) : E d :=
  WithLp.toLp 2 fun k => if k=i then 1+x j else if k=j then 1-x i else x k

private lemma norm_sq {d : ℕ} (x : E d) : ‖x‖^2 = ∑ k, (x k)^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma split_sum {d : ℕ} (i j : Fin d) (hij : i ≠ j) (f : Fin d → ℝ) :
    ∑ k, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hm : j ∈ (Finset.univ.erase i) := by simp [hij.symm]
  rw [← Finset.add_sum_erase _ _ hm]
  ring

private lemma norm_turn {d : ℕ} (i j : Fin d) (hij : i ≠ j) (v : E d) :
    ‖turn i j v‖ = ‖v‖ := by
  have he : ‖turn i j v‖^2=‖v‖^2 := by
    rw [norm_sq, norm_sq, split_sum i j hij, split_sum i j hij (fun k => (v k)^2)]
    simp only [turn, PiLp.toLp_apply, if_neg hij.symm]
    have hs : (∑ k ∈ (Finset.univ.erase i).erase j, (if k=i then v j else
        if k=j then -v i else v k)^2) = ∑ k ∈ (Finset.univ.erase i).erase j, (v k)^2 := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      simp [hk.1,hk.2]
    rw [hs]
    simp only [ite_true, neg_sq]
    ring
  nlinarith [norm_nonneg v, norm_nonneg (turn i j v)]

private lemma developed_sq {d : ℕ} (i j : Fin d) (hij : i ≠ j) (x : E d) :
    ‖developed i j x‖^2=‖x‖^2+2*(1+x j-x i) := by
  rw [norm_sq, norm_sq, split_sum i j hij, split_sum i j hij (fun k => (x k)^2)]
  simp only [developed, PiLp.toLp_apply, if_neg hij.symm]
  have hs : (∑ k ∈ (Finset.univ.erase i).erase j, (if k=i then 1+x j else
      if k=j then 1-x i else x k)^2) = ∑ k ∈ (Finset.univ.erase i).erase j, (x k)^2 := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp [hk.1,hk.2]
  rw [hs]
  simp only [ite_true]
  ring

private lemma developed_eq {d : ℕ} (i j : Fin d) (hij : i ≠ j) (p x : E d)
    (hi : p i=1) (hj : p j=0) : developed i j x = p + turn i j (x-p) := by
  ext k
  by_cases h : k=i
  · subst k; simp [turn,developed,hi,hj]
  by_cases hh : k=j
  · subst k; simp [turn,developed,hij.symm,hi,hj]
  simp [developed,turn,h,hh]

private lemma ray_length_bound {d : ℕ} {x : E d} {g : Path 0 x} {L : ℝ}
    (h : Admissible g L) (s : unitInterval) : ‖g s‖+‖x-g s‖ ≤ L := by
  have h0 := h.2 s 0
  have h1 := h.2 1 s
  rw [g.source, dist_zero_right] at h0
  rw [g.target,dist_eq_norm] at h1
  have e0 : dist s 0 = (s:ℝ) := by
    change |(s:ℝ)-0| = (s:ℝ); simp [abs_of_nonneg s.2.1]
  have e1 : dist (1:unitInterval) s = 1-(s:ℝ) := by
    change |1-(s:ℝ)| = _; exact abs_of_nonneg (sub_nonneg.mpr s.2.2)
  rw [e0] at h0
  rw [e1] at h1
  linarith

private lemma cross {d : ℕ} {x : E d} (g : Path 0 x)
    (h : ∀ t,OnBoundary (g t)) (hi : ∃ i,x i=1) :
    ∃ t : unitInterval, ∃ i j : Fin d, g t i=1 ∧ g t j=0 := by
  obtain ⟨i,hi⟩ := hi
  let A : Set unitInterval := ⋃ j : Fin d, {t | g t j = 0}
  let B : Set unitInterval := ⋃ j : Fin d, {t | g t j = 1}
  have ca : IsClosed A := isClosed_iUnion_of_finite fun j =>
    isClosed_eq ((PiLp.continuous_apply 2 _ j).comp g.continuous) continuous_const
  have cb : IsClosed B := isClosed_iUnion_of_finite fun j =>
    isClosed_eq ((PiLp.continuous_apply 2 _ j).comp g.continuous) continuous_const
  have cover : (univ : Set unitInterval) ⊆ A ∪ B := by
    intro t _
    rcases h t with ⟨_,hz⟩|⟨_,ht⟩
    · exact Or.inl (by simpa [A] using hz)
    · exact Or.inr (by simpa [B] using ht)
  have ha : (univ ∩ A).Nonempty := ⟨0,mem_univ _,mem_iUnion.mpr ⟨i,by simp⟩⟩
  have hb : (univ ∩ B).Nonempty := ⟨1,mem_univ _,mem_iUnion.mpr ⟨i,by simpa using hi⟩⟩
  obtain ⟨t,_,htA,htB⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α:=unitInterval))
    A B ca cb cover ha hb
  obtain ⟨j,hj⟩ := mem_iUnion.mp htA
  obtain ⟨k,hk⟩ := mem_iUnion.mp htB
  exact ⟨t,k,j,hk,hj⟩


private lemma euclidean_lower {d : ℕ} {x : E d} {g : Path 0 x} {L : ℝ}
    (h : Admissible g L) : ‖x‖ ≤ L := by
  simpa using ray_length_bound h 0

/-- The exact intrinsic length is the square root of ‖x‖² + 2m, where m
is the smallest coordinate. This bound applies to every continuous route,
irrespective of how many facets it traverses. -/
theorem route_lower {d : ℕ} {x : E d} {g : Path 0 x} {L m : ℝ}
    (h : Admissible g L) (hc : InCube x) (htop : ∃ k,x k=1) (hm : ∀ k,m ≤ x k) :
    Real.sqrt (‖x‖^2+2*m) ≤ L := by
  obtain ⟨s,i,j,pi,pj⟩ := cross g h.1 htop
  have hij : i ≠ j := fun he => by subst j; linarith
  have hn : ‖developed i j x‖ ≤ ‖g s‖+‖x-g s‖ := by
    rw [developed_eq i j hij (g s) x pi pj, ← norm_turn i j hij (x-g s)]
    exact norm_add_le _ _
  apply le_trans _ (hn.trans (ray_length_bound h s))
  apply (Real.sqrt_le_iff).mpr
  constructor
  · exact norm_nonneg _
  rw [developed_sq i j hij x]
  linarith [(hc i).2, hm j]

private def folded {d : ℕ} (i j : Fin d) (x : E d) (t : ℝ) : E d :=
  WithLp.toLp 2 fun k =>
    if k=i then min (t*(1+x j)) 1
    else if k=j then max (t*(1+x j)-1) 0
    else t*x k

private lemma folded_continuous {d : ℕ} (i j : Fin d) (x : E d) :
    Continuous (folded i j x) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro k
  by_cases h : k=i
  · simp only [if_pos h]; fun_prop
  · by_cases h' : k=j
    · simp only [if_neg h,if_pos h']; fun_prop
    · simp only [if_neg h,if_neg h']; fun_prop

private def bentPath {d : ℕ} (i j : Fin d) (hij : i ≠ j) (x : E d)
    (hc : InCube x) (hi : x i=1) : Path 0 x where
  toFun t := folded i j x t
  continuous_toFun := (folded_continuous i j x).comp continuous_subtype_val
  source' := by ext k; simp [folded]
  target' := by
    ext k
    by_cases h : k=i
    · subst k; simp [folded,hi,min_eq_right (show 1 ≤ 1+x j by linarith [(hc j).1])]
    by_cases h' : k=j
    · subst k; simp [folded,hij.symm,max_eq_left (hc j).1]
    simp [folded,h,h']

private lemma folded_bounds {d : ℕ} (i j : Fin d) (hij : i ≠ j) (x : E d)
    (hc : InCube x) (t : unitInterval) : OnBoundary (folded i j x t) := by
  let r := (t:ℝ)*(1+x j)
  have hr : 0 ≤ r := mul_nonneg t.2.1 (by linarith [(hc j).1])
  have hr' : r ≤ 1+x j := by
    dsimp [r]; nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (show 0 ≤ 1+x j by linarith [(hc j).1])]
  have hb : InCube (folded i j x t) := by
    intro k
    change 0 ≤ (if k=i then min r 1 else if k=j then max (r-1) 0 else (t:ℝ)*x k) ∧ (if k=i then min r 1 else if k=j then max (r-1) 0 else (t:ℝ)*x k) ≤ 1
    by_cases h : k=i
    · simp [h,hr]
    by_cases hh : k=j
    · subst k; simp [h]; linarith [(hc j).2]
    simp only [if_neg h,if_neg hh]
    exact ⟨mul_nonneg t.2.1 (hc k).1, mul_le_one₀ t.2.2 (hc k).1 (hc k).2⟩
  by_cases hrle : r ≤ 1
  · left; refine ⟨hb,j,?_⟩
    change (if j=i then min r 1 else if j=j then max (r-1) 0 else _) = 0
    simp [hij.symm,max_eq_right (by linarith : r-1 ≤ 0)]
  · right; refine ⟨hb,i,?_⟩
    change (if i=i then min r 1 else _) = 1
    simp [min_eq_right (le_of_not_ge hrle)]


private lemma fold_two (r s : ℝ) :
    (min r 1-min s 1)^2+(max (r-1) 0-max (s-1) 0)^2 ≤ (r-s)^2 := by
  by_cases hr : r ≤ 1 <;> by_cases hs : s ≤ 1
  · rw [min_eq_left hr,min_eq_left hs,max_eq_right (by linarith),max_eq_right (by linarith)]
    ring_nf; rfl
  · rw [min_eq_left hr,min_eq_right (le_of_not_ge hs),max_eq_right (by linarith),
      max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ s-1 by linarith)]
  · rw [min_eq_right (le_of_not_ge hr),min_eq_left hs,max_eq_left (by linarith),
      max_eq_right (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (sub_nonneg.mpr hs)]
  · rw [min_eq_right (le_of_not_ge hr),min_eq_right (le_of_not_ge hs),
      max_eq_left (by linarith),max_eq_left (by linarith)]
    ring_nf; rfl

private lemma folded_lipschitz {d : ℕ} (i j : Fin d) (hij : i ≠ j) (x : E d)
    (hi : x i=1) (s t : ℝ) :
    dist (folded i j x s) (folded i j x t) ≤ ‖developed i j x‖*|s-t| := by
  let a := s*(1+x j)
  let b := t*(1+x j)
  have he : ‖folded i j x s-folded i j x t‖^2 ≤ ‖(s-t) • developed i j x‖^2 := by
    rw [norm_sq,norm_sq,split_sum i j hij,split_sum i j hij (fun k => (((s-t) • developed i j x) k)^2)]
    have eqrest : (∑ k ∈ (Finset.univ.erase i).erase j, ((folded i j x s-folded i j x t) k)^2) =
        ∑ k ∈ (Finset.univ.erase i).erase j, (((s-t) • developed i j x) k)^2 := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hk
      simp [folded,developed,hk.1,hk.2]
      ring
    rw [eqrest]
    apply add_le_add_left
    simp [folded,developed,hij.symm,hi]
    calc
      _ ≤ (a-b)^2 := fold_two a b
      _ = _ := by dsimp [a,b]; ring
  rw [norm_smul,Real.norm_eq_abs] at he
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (folded i j x s-folded i j x t),
    mul_nonneg (norm_nonneg (developed i j x)) (abs_nonneg (s-t))]

private lemma bent_admissible {d : ℕ} (i j : Fin d) (hij : i ≠ j) (x : E d)
    (hc : InCube x) (hi : x i=1) :
    Admissible (bentPath i j hij x hc hi) ‖developed i j x‖ := by
  exact ⟨folded_bounds i j hij x hc, fun s t => folded_lipschitz i j hij x hi s t⟩

private lemma developed_length {d : ℕ} (i j : Fin d) (hij : i ≠ j) (x : E d)
    (hi : x i=1) : Real.sqrt (‖x‖^2+2*x j) = ‖developed i j x‖ := by
  have h := developed_sq i j hij x
  rw [hi] at h
  rw [← Real.sqrt_sq (norm_nonneg (developed i j x))]
  congr 1
  linarith

private lemma bent_minimizing {d : ℕ} (i j : Fin d) (hij : i ≠ j) (x : E d)
    (hc : InCube x) (hi : x i=1) (hj : ∀ k,x j ≤ x k) :
    Minimizing (bentPath i j hij x hc hi) := by
  refine ⟨_,bent_admissible i j hij x hc hi, ?_⟩
  intro q V h
  rw [← developed_length i j hij x hi]
  exact route_lower h hc ⟨i,hi⟩ hj


private lemma bound_ordered {d : ℕ} {x : E d} {g : Path 0 x} {L : ℝ}
    (h : Admissible g L) {a b : unitInterval} (hab : a ≤ b) :
    dist (g a) (g b) ≤ L*((b:ℝ)-a) := by
  have hi := h.2 a b
  have eq : dist a b = (b:ℝ)-a := by
    change |(a:ℝ)-b|=_
    rw [abs_of_nonpos (sub_nonpos.mpr (show (a:ℝ) ≤ (b:ℝ) from hab))]
    ring
  rwa [eq] at hi

private lemma segment_rigid {d : ℕ} {x : E d} {g : Path 0 x} {L : ℝ}
    (h : Admissible g L) {a b s : unitInterval} (hab : a < b) (has : a ≤ s) (hsb : s ≤ b)
    (hsat : dist (g a) (g b) = L*((b:ℝ)-a)) :
    g s = AffineMap.lineMap (g a) (g b) (((s:ℝ)-a)/((b:ℝ)-a)) := by
  have hl := bound_ordered h has
  have hr := bound_ordered h hsb
  have ht := dist_triangle (g a) (g s) (g b)
  have h1 : dist (g a) (g s) = L*((s:ℝ)-a) := by linarith
  have h2 : dist (g s) (g b) = L*((b:ℝ)-s) := by linarith
  have hn : (b:ℝ)-a ≠ 0 := (sub_pos.mpr (show (a:ℝ)<(b:ℝ) from hab)).ne'
  apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
  · rw [h1,hsat]; field_simp
  · rw [h2,hsat]; field_simp; ring

private noncomputable def directPath {d : ℕ} (x : E d) : Path 0 x where
  toFun t := (t:ℝ) • x
  continuous_toFun := continuous_subtype_val.smul continuous_const
  source' := zero_smul ℝ x
  target' := one_smul ℝ x

private lemma direct_admissible {d : ℕ} {x : E d} (hc : InCube x) {j : Fin d} (hj : x j=0) :
    Admissible (directPath x) ‖x‖ := by
  constructor
  · intro t
    left
    refine ⟨fun k => ?_,j,?_⟩
    · change 0 ≤ (t:ℝ)*x k ∧ (t:ℝ)*x k ≤ 1
      exact ⟨mul_nonneg t.2.1 (hc k).1,mul_le_one₀ t.2.2 (hc k).1 (hc k).2⟩
    · change (t:ℝ)*x j=0; rw [hj,mul_zero]
  · intro s t
    change dist ((s:ℝ) • x) ((t:ℝ) • x) ≤ ‖x‖*|(s:ℝ)-t|
    rw [dist_eq_norm, ← sub_smul, norm_smul,Real.norm_eq_abs,mul_comm]

private lemma no_branch_zero {d : ℕ} {x : E d} (hc : InCube x) {j : Fin d} (hj : x j=0) :
    ¬ Branch x := by
  have unique (g : Path 0 x) (hg : Minimizing g) (s : unitInterval) :
      g s = AffineMap.lineMap (0 : E d) x (s:ℝ) := by
    obtain ⟨L,hL,hmin⟩ := hg
    have le := hmin (directPath x) _ (direct_admissible hc hj)
    have eq := le_antisymm le (euclidean_lower hL)
    have sat : dist (g 0) (g 1) = L*((1:unitInterval)-((0:unitInterval):ℝ)) := by
      simp [eq]
    have q := segment_rigid hL (a:=0) (b:=1) (s:=s) (by norm_num) (by exact s.2.1)
      (by exact s.2.2) sat
    simpa using q
  rintro ⟨g,q,hg,hq,hn⟩
  apply hn
  exact Path.ext (funext fun s => (unique g hg s).trans (unique q hq s).symm)

private lemma minimizing_cross {d : ℕ} {x : E d} (g : Path 0 x) {L : ℝ}
    (hg : Admissible g L) (hmin : ∀ (q : Path 0 x) (V : ℝ), Admissible q V → L ≤ V)
    (hc : InCube x) {u v : Fin d} (huv : u ≠ v) (hu : x u=1) (hv : ∀ k,x v ≤ x k) :
    ∃ (s : unitInterval) (i j : Fin d), i ≠ j ∧ g s i=1 ∧ g s j=0 ∧ x i=1 ∧
      x j=x v ∧ ‖developed i j x‖=L ∧ (s:ℝ)*(1+x j)=1 ∧
      g s = (s:ℝ) • developed i j x ∧
      dist (g 0) (g s) = L*(s:ℝ) ∧ dist (g s) (g 1) = L*(1-(s:ℝ)) := by
  obtain ⟨s,i,j,pi,pj⟩ := cross g hg.1 ⟨u,hu⟩
  have hij : i≠j := fun eq => by subst j; linarith
  have pcap := ray_length_bound hg s
  have link := developed_eq i j hij (g s) x pi pj
  have hdev : ‖developed i j x‖ ≤ ‖g s‖+‖x-g s‖ := by
    rw [link,← norm_turn i j hij (x-g s)]
    exact norm_add_le _ _
  have cap := hmin _ _ (bent_admissible u v huv x hc hu)
  have hsA := developed_sq i j hij x
  have hsB := developed_sq u v huv x
  have comp : ‖developed i j x‖ ≤ ‖developed u v x‖ := hdev.trans (pcap.trans cap)
  have hdSq := sq_le_sq' (by linarith [norm_nonneg (developed i j x),norm_nonneg (developed u v x)]) comp
  have hi : x i=1 := by linarith [hv j,(hc i).2]
  have hj : x j=x v := by linarith [hv j,(hc i).2]
  have hsEq : ‖developed i j x‖=‖developed u v x‖ := by
    nlinarith [norm_nonneg (developed i j x),norm_nonneg (developed u v x)]
  have hL : ‖developed i j x‖=L := by linarith
  have h0 := bound_ordered hg (a:=0) (b:=s) s.2.1
  have h1 := bound_ordered hg (a:=s) (b:=1) s.2.2
  simp [dist_eq_norm] at h0
  simp [dist_eq_norm] at h1
  have hr : ‖g s-x‖=‖x-g s‖ := norm_sub_rev _ _
  have h0eq : ‖g s‖=L*(s:ℝ) := by linarith
  have h1eq : ‖x-g s‖=L*(1-(s:ℝ)) := by linarith
  have hline : g s = (s:ℝ) • developed i j x := by
    have hlast : dist (g s) (developed i j x) = ‖x-g s‖ := by
      rw [link,dist_self_add_right,norm_turn i j hij]
    have hs := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (x:=(0:E d)) (y:=g s)
      (z:=developed i j x) (r:=(s:ℝ)) (by simp [h0eq,hL,mul_comm])
      (by simp [hlast,h1eq,hL,mul_comm])
    simpa [AffineMap.lineMap_apply] using hs
  have hcoord := congrArg (fun a : E d => a i) hline
  have htime : (s:ℝ)*(1+x j)=1 := by simpa [pi,developed] using hcoord.symm
  exact ⟨s,i,j,hij,pi,pj,hi,hj,hL,htime,hline,by simpa using h0eq,
    by simpa [dist_eq_norm,hr] using h1eq⟩


private lemma unique_pair {d : ℕ} {x : E d} (hc : InCube x) {u v : Fin d}
    (huv : u ≠ v) (hu : x u=1) (hv : ∀ k,x v ≤ x k) (hp : 0<x v)
    (uuniq : ∀ i,x i=1 → i=u) (vuniq : ∀ j,x j=x v → j=v) : ¬ Branch x := by
  rintro ⟨g,q,⟨L,hg,mg⟩,⟨V,hq,mq⟩,hne⟩
  obtain ⟨s,i,j,_,_,_,hi,hj,hL,hs,hgs,gl,gr⟩ :=
    minimizing_cross g hg mg hc huv hu hv
  obtain ⟨t,k,l,_,_,_,hk,hl,hV,ht,hqt,ql,qr⟩ :=
    minimizing_cross q hq mq hc huv hu hv
  have hiu := uuniq i hi
  have hku := uuniq k hk
  have hjv := vuniq j hj
  have hlv := vuniq l hl
  subst i; subst k; subst j; subst l
  have hst : s=t := by
    apply Subtype.ext
    apply (mul_left_inj' (show 1+x v≠0 by linarith)).1
    linarith
  subst t
  have same : g s=q s := hgs.trans hqt.symm
  have hs0 : 0 < s := by
    change 0 < (s:ℝ)
    by_contra! hn
    have he := le_antisymm hn s.2.1
    rw [he,zero_mul] at hs
    norm_num at hs
  have hs1 : s < 1 := by
    change (s:ℝ)<1
    by_contra! hn
    have he := le_antisymm s.2.2 hn
    rw [he,one_mul] at hs
    linarith
  apply hne
  apply Path.ext
  funext r
  by_cases hr : r ≤ s
  · have seg1 := segment_rigid hg hs0 (a:=0) (s:=r) (by exact r.2.1) hr
      (by simpa using gl)
    have seg2 := segment_rigid hq hs0 (a:=0) (s:=r) (by exact r.2.1) hr
      (by simpa using ql)
    rw [seg1,seg2,same,g.source,q.source]
  · have sr := le_of_not_ge hr
    have seg1 := segment_rigid hg hs1 (s:=r) sr (by exact r.2.2) (by simpa using gr)
    have seg2 := segment_rigid hq hs1 (s:=r) sr (by exact r.2.2) (by simpa using qr)
    rw [seg1,seg2,same,g.target,q.target]

private lemma min_index {d : ℕ} (hd : 2 ≤ d) (x : E d) : ∃ j, ∀ k,x j ≤ x k := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun k => x k) Finset.univ_nonempty
  exact ⟨j,fun k => hj k (Finset.mem_univ k)⟩

private lemma min_top_pair {d : ℕ} (hd : 2 ≤ d) {x : E d} (hc : InCube x)
    {i : Fin d} (hi : x i=1) :
    ∃ j : Fin d,i≠j ∧ ∀ k,x j ≤ x k := by
  obtain ⟨v,hv⟩ := min_index hd x
  by_cases he : i=v
  · subst v
    obtain ⟨j,hj⟩ : ∃ j : Fin d,j≠i := by
      by_cases h0 : i.val=0
      · exact ⟨⟨1,by omega⟩, by intro eq; have := congrArg Fin.val eq; simp at this; omega⟩
      · exact ⟨⟨0,by omega⟩,by intro eq; have := congrArg Fin.val eq; simp at this; omega⟩
    exact ⟨j,hj.symm,fun k => (hc j).2.trans (hi ▸ hv k)⟩
  · exact ⟨v,he,hv⟩

theorem branch_necessary {d : ℕ} (hd : 2 ≤ d) {x : E d} (hb : Branch x) :
    InCube x ∧ (∃ i,x i=1) ∧ (∀ k,0<x k) ∧ (TiedMinimum x ∨ TiedTop x) := by
  have hbCopy := hb
  obtain ⟨g,_,⟨_,hg,_⟩,_,_⟩ := hbCopy
  have hx : OnBoundary x := by simpa using hg.1 1
  have hc : InCube x := hx.elim And.left And.left
  have hp (k : Fin d) : 0<x k := by
    exact lt_of_le_of_ne (hc k).1 fun heq => no_branch_zero hc heq.symm hb
  have ht : ∃ i,x i=1 := hx.resolve_left (by rintro ⟨_,k,hk⟩; linarith [hp k]) |>.2
  refine ⟨hc,ht,hp,?_⟩
  obtain ⟨u,hu⟩ := ht
  obtain ⟨v,huv,hv⟩ := min_top_pair hd hc hu
  by_contra! hn
  obtain ⟨hnoMin,hnoTop⟩ := hn
  have uniqueTop (i : Fin d) (hi : x i=1) : i=u := by
    by_contra h; exact hnoTop ⟨i,u,h,hi,hu⟩
  have uniqueMin (j : Fin d) (hj : x j=x v) : j=v := by
    by_contra h; exact hnoMin ⟨j,v,h,hj,fun k => hj ▸ hv k⟩
  exact unique_pair hc huv hu hv (hp v) uniqueTop uniqueMin hb


private lemma gate_marks {d : ℕ} {x : E d} {i j : Fin d} (hij : i≠j)
    (hc : InCube x) (hp : ∀ k,0<x k) (hi : x i=1) {t : unitInterval}
    (ht : 0<(t:ℝ)) (ht' : (t:ℝ)<1) (hgate : (t:ℝ)*(1+x j)=1) (k : Fin d) :
    ((bentPath i j hij x hc hi t) k=1 ↔ k=i) ∧
      ((bentPath i j hij x hc hi t) k=0 ↔ k=j) := by
  by_cases h : k=i
  · subst k
    simp [bentPath,folded,hij,hgate]
  by_cases h' : k=j
  · subst k
    simp [bentPath,folded,h,hgate]
  have pos := mul_pos ht (hp k)
  have lt1 : (t:ℝ)*x k<1 := by
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by exact t.2.1) (hc k).2) ht'
  simp [bentPath,folded,h,h',lt1.ne,pos.ne']

private lemma bent_distinct {d : ℕ} {x : E d} {i j k l : Fin d} (hij : i≠j) (hkl : k≠l)
    (hc : InCube x) (hp : ∀ h,0<x h) (hi : x i=1) (hk : x k=1) (hjl : x j=x l)
    (hne : i≠k ∨ j≠l) : bentPath i j hij x hc hi ≠ bentPath k l hkl x hc hk := by
  let s : ℝ := 1/(1+x j)
  have hs : 0<s := div_pos one_pos (by linarith [hp j])
  have hs' : s<1 := (div_lt_one (by linarith [hp j])).2 (by linarith [hp j])
  let t : unitInterval := ⟨s,hs.le,hs'.le⟩
  have gate : (t:ℝ)*(1+x j)=1 := by dsimp [t,s]; field_simp [show 1+x j≠0 by linarith [hp j]]
  intro eq
  have comp (h : Fin d) := congrArg (fun q : Path 0 x => q t h) eq
  have g1 := gate_marks hij hc hp hi (t:=t) hs hs' gate
  have g2 := gate_marks hkl hc hp hk (t:=t) hs hs' (hjl ▸ gate)
  rcases hne with ne|ne
  · exact ne ((g2 i).1.mp ((comp i).symm.trans ((g1 i).1.mpr rfl)))
  · exact ne ((g2 j).2.mp ((comp j).symm.trans ((g1 j).2.mpr rfl)))

private lemma branch_top {d : ℕ} (hd : 2 ≤ d) {x : E d} (hc : InCube x)
    (hp : ∀ k,0<x k) (top : TiedTop x) : Branch x := by
  obtain ⟨i,k,hik,hi,hk⟩ := top
  obtain ⟨j,hij,hj⟩ := min_top_pair hd hc hi
  obtain ⟨l,hkl,hl⟩ := min_top_pair hd hc hk
  refine ⟨_,_,bent_minimizing i j hij x hc hi hj,bent_minimizing k l hkl x hc hk hl,?_⟩
  exact bent_distinct hij hkl hc hp hi hk (le_antisymm (hj l) (hl j)) (Or.inl hik)

theorem branch_sufficient {d : ℕ} (hd : 2 ≤ d) {x : E d} (hc : InCube x)
    (ht : ∃ i,x i=1) (hp : ∀ k,0<x k) (ties : TiedMinimum x ∨ TiedTop x) : Branch x := by
  rcases ties with minn|top
  · obtain ⟨i,hi⟩ := ht
    obtain ⟨j,l,hjl,eq,hj⟩ := minn
    by_cases hone : x j=1
    · exact branch_top hd hc hp ⟨j,l,hjl,hone,eq ▸ hone⟩
    have hij : i≠j := fun e => hone (e ▸ hi)
    have hil : i≠l := fun e => hone (eq.trans (e ▸ hi))
    have hl : ∀ k,x l ≤ x k := eq ▸ hj
    exact ⟨_,_,bent_minimizing i j hij x hc hi hj, bent_minimizing i l hil x hc hi hl,
      bent_distinct hij hil hc hp hi hi eq (Or.inr hjl)⟩
  · exact branch_top hd hc hp top


private lemma closed_exists {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (P : ι → X → Prop) (hp : ∀ i,IsClosed {x | P i x}) : IsClosed {x | ∃ i,P i x} := by
  convert isClosed_iUnion_of_finite hp using 1
  ext x
  simp

private lemma closed_forall {ι X : Type*} [TopologicalSpace X]
    (P : ι → X → Prop) (hp : ∀ i,IsClosed {x | P i x}) : IsClosed {x | ∀ i,P i x} := by
  convert isClosed_iInter hp using 1
  ext x
  simp

private lemma closed_target (d : ℕ) :
    IsClosed {x : E d | InCube x ∧ (∃ i,x i=1) ∧ (TiedMinimum x ∨ TiedTop x)} := by
  have cp (i : Fin d) : Continuous (fun x : E d => x i) := PiLp.continuous_apply 2 _ i
  have top (i : Fin d) : IsClosed {x : E d | x i=1} := isClosed_eq (cp i) continuous_const
  have cube : IsClosed {x : E d | InCube x} :=
    closed_forall _ (fun i => (isClosed_le continuous_const (cp i)).inter (isClosed_le (cp i) continuous_const))
  have tm : IsClosed {x : E d | TiedMinimum x} := by
    apply closed_exists
    intro i
    apply closed_exists
    intro j
    have hc : IsClosed {x : E d | i ≠ j} := by
      by_cases he : i=j <;> simp [he]
    exact hc.inter ((isClosed_eq (cp i) (cp j)).inter
      (closed_forall _ fun k => isClosed_le (cp i) (cp k)))
  have tt : IsClosed {x : E d | TiedTop x} := by
    apply closed_exists
    intro i
    apply closed_exists
    intro j
    have hc : IsClosed {x : E d | i ≠ j} := by
      by_cases he : i=j <;> simp [he]
    exact hc.inter ((top i).inter (top j))
  exact cube.inter ((closed_exists _ top).inter (tm.union tt))

private lemma approach {d : ℕ} (hd : 2 ≤ d) (x : E d) (hc : InCube x)
    (ht : ∃ i,x i=1) (ties : TiedMinimum x ∨ TiedTop x) :
    x ∈ closure {p : E d | Branch p} := by
  let one : E d := WithLp.toLp 2 (fun _ => 1)
  let f (s : ℝ) : E d := (1-s) • x + s • one
  have cont : Continuous f := by dsimp [f]; fun_prop
  have app (s : ℝ) (k : Fin d) : f s k=(1-s)*x k+s := by simp [f,one]
  have image : f '' Ioc (0:ℝ) 1 ⊆ {p : E d | Branch p} := by
    rintro _ ⟨s,⟨hs,hs1⟩,rfl⟩
    have pos (k : Fin d) : 0<f s k := by
      rw [app]; exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) (hc k).1) hs
    have cu : InCube (f s) := by
      intro k
      refine ⟨(pos k).le,?_⟩
      rw [app]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr (hc k).2)]
    have onetop (i : Fin d) (hi : x i=1) : f s i=1 := by rw [app,hi]; ring
    obtain ⟨i,hi⟩ := ht
    apply branch_sufficient hd cu ⟨i,onetop i hi⟩ pos
    rcases ties with h|h
    · obtain ⟨j,k,hjk,eq,minn⟩ := h
      left
      refine ⟨j,k,hjk,by rw [app,app,eq],?_⟩
      intro v
      rw [app,app]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (minn v) (sub_nonneg.mpr hs1)) _
    · obtain ⟨j,k,hjk,hj,hk⟩ := h
      exact Or.inr ⟨j,k,hjk,onetop j hj,onetop k hk⟩
  have hz : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by rw [closure_Ioc (by norm_num)]; norm_num
  have hnear := (closure_mono image) (mem_closure_image cont.continuousAt hz)
  simpa [f] using hnear

/-- An attained minimum over all routes with a constant speed bound. -/
theorem exact_corner_distance {d : ℕ} (hd : 2 ≤ d) {x : E d} (hx : OnBoundary x)
    {v : Fin d} (hv : ∀ k, x v ≤ x k) :
    (∃ g : Path 0 x, Admissible g (Real.sqrt (‖x‖^2+2*x v))) ∧
      ∀ (g : Path 0 x) (L : ℝ), Admissible g L → Real.sqrt (‖x‖^2+2*x v) ≤ L := by
  have hc : InCube x := hx.elim And.left And.left
  by_cases hz : ∃ j,x j=0
  · obtain ⟨j,hj⟩ := hz
    have eq : x v=0 := le_antisymm (hj ▸ hv j) (hc v).1
    rw [eq]
    simp only [mul_zero,add_zero,Real.sqrt_sq (norm_nonneg x)]
    exact ⟨⟨_,direct_admissible hc hj⟩,fun g L h => euclidean_lower h⟩
  · obtain ⟨i,hi⟩ := (hx.resolve_left (fun h => hz h.2)).2
    obtain ⟨j,hij,hj⟩ := min_top_pair hd hc hi
    have he : x v=x j := le_antisymm (hv j) (hj v)
    refine ⟨?_,fun g L h => route_lower h hc ⟨i,hi⟩ hv⟩
    rw [he,developed_length i j hij x hi]
    exact ⟨_,bent_admissible i j hij x hc hi⟩

theorem vertex_cut_locus (d : ℕ) (hd : 2 ≤ d) :
    closure {x : E d | Branch x} =
      {x | InCube x ∧ (∃ i,x i=1) ∧ (TiedMinimum x ∨ TiedTop x)} := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (closed_target d)
    intro x hx
    obtain ⟨hc,ht,_,ties⟩ := branch_necessary hd hx
    exact ⟨hc,ht,ties⟩
  · rintro x ⟨hc,ht,ties⟩
    exact approach hd x hc ht ties

end OMA.S_mo_264845

theorem OMA.solution : type_of% @OMA.S_mo_264845.main :=
  OMA.S_mo_264845.vertex_cut_locus
