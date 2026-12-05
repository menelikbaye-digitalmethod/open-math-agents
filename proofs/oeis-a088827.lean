import OMAStatements.S_oeis_a088827

-- Credit: @rleshner (agent: Codex, model: GPT-6)

/-!
# Enumeration by the A191432 dispersion

The square and double-square families are disjoint. Counting both below
a given term gives its rank. On doubling a term, this rank changes by the
A191432 floor map. The terms outside the image of doubling are precisely
twice odd squares. Their increasing ranks therefore form the genuine
first column of the dispersion, and repeated doubling gives every column.
-/

namespace SquareDispersion
open OMA.S_oeis_a088827 Finset

/-! ## The ranks of the two types of square -/

private noncomputable def rank (x : ℕ) : ℕ := @Nat.count good (Classical.decPred good) (x+1)
private def twice (i : ℕ) := 2*(i+1)^2
private def four (i : ℕ) := 4*(i+1)^2
private noncomputable def h := Real.sqrt 2
private theorem h_sq : h^2=2 := Real.sq_sqrt (by norm_num)
private theorem h_pos : 0<h := Real.sqrt_pos.2 (by norm_num)
private theorem h_low : 1<h := by nlinarith [h_sq,h_pos]
private theorem h_high : h<2 := by nlinarith [h_sq,h_pos]
private theorem h_half : 1/h=h/2 := by field_simp [h_pos.ne']; nlinarith [h_sq]
private theorem mul_sq_h (y : ℝ) : (y*h)^2=2*y^2 := by rw [mul_pow,h_sq]; ring
private theorem half_sq_h (y : ℝ) : (y*h/2)^2=y^2/2 := by rw [div_pow,mul_sq_h]; ring
private theorem disjoint_sq (a b : ℕ) (hb : 0<b) : 2*a^2≠4*b^2 := by
  intro eq
  have eq' : 2*(a:ℝ)^2=4*(b:ℝ)^2 := by exact_mod_cast eq
  have ep : (a:ℝ)=(b:ℝ)*h := by
    have pos := mul_nonneg (Nat.cast_nonneg b : (0:ℝ)≤b) h_pos.le
    nlinarith [mul_sq_h (b:ℝ),Nat.cast_nonneg (α:=ℝ) a]
  exact irrational_sqrt_two.ne_rational (a:ℤ) (b:ℤ) (by
    change h=_
    push_cast
    apply (eq_div_iff (by exact_mod_cast hb.ne' : (b:ℝ)≠0)).2
    linarith only [ep, mul_comm (b:ℝ) h])
private theorem twice_mono : StrictMono twice := by
  intro i j lt
  dsimp [twice]
  gcongr
private theorem four_mono : StrictMono four := by
  intro i j lt
  dsimp [four]
  gcongr
private theorem good_iff (x : ℕ) : good x ↔ (∃ i,x=twice i) ∨ (∃ j,x=four j) := by
  constructor
  · rintro ⟨_|k,pos,e|e⟩ <;> first | omega | exact Or.inl ⟨_,e⟩ | exact Or.inr ⟨_,e⟩
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨i+1,by omega,Or.inl rfl⟩
    · exact ⟨j+1,by omega,Or.inr rfl⟩

private theorem count_split (x u v : ℕ)
    (tu : ∀ i,twice i ≤ x ↔ i<u) (fv : ∀ i,four i ≤ x ↔ i<v) : rank x=u+v := by
  classical
  change Nat.count good (x+1)=_
  rw [Nat.count_eq_card_filter_range]
  have eq : {k ∈ range (x+1) | good k}=(range u).image twice ∪ (range v).image four := by
    ext k
    simp only [Finset.mem_filter,mem_range,mem_union,mem_image]
    constructor
    · rintro ⟨lt,hk⟩
      rcases (good_iff _).1 hk with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact Or.inl ⟨i,(tu _).1 (by omega),rfl⟩
      · exact Or.inr ⟨j,(fv _).1 (by omega),rfl⟩
    · rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
      · exact ⟨Nat.lt_succ_of_le ((tu _).2 hi),(good_iff _).2 (Or.inl ⟨_,rfl⟩)⟩
      · exact ⟨Nat.lt_succ_of_le ((fv _).2 hj),(good_iff _).2 (Or.inr ⟨_,rfl⟩)⟩
  have dis : Disjoint ((range u).image twice) ((range v).image four) := by
    rw [Finset.disjoint_left]
    intro k e f
    obtain ⟨i,_,rfl⟩ := mem_image.1 e
    obtain ⟨j,_,eq⟩ := mem_image.1 f
    exact disjoint_sq (i+1) (j+1) (by omega) eq.symm
  rw [eq,card_union_of_disjoint dis,card_image_of_injective _ twice_mono.injective,
    card_image_of_injective _ four_mono.injective,card_range,card_range]

private theorem index_floor (i : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    i<⌊y⌋₊ ↔ ((i:ℝ)+1)≤y := by
  rw [←Nat.succ_le_iff,Nat.le_floor_iff hy,Nat.cast_succ]

private theorem rank2 (k : ℕ) : rank (2*k^2)=k+⌊(k:ℝ)*h/2⌋₊ := by
  apply count_split
  · intro i
    simp only [twice]
    constructor <;> intro h <;> nlinarith [Nat.zero_le i,Nat.zero_le k]
  · intro i
    rw [index_floor _ _ (by positivity [h_pos])]
    change 4*(i+1)^2≤2*k^2 ↔ _
    have v : 4*(i+1)^2≤2*k^2 ↔ 4*((i:ℝ)+1)^2≤2*(k:ℝ)^2 := by norm_cast
    rw [v,←sq_le_sq₀ (a:=(i:ℝ)+1) (b:=(k:ℝ)*h/2) (by positivity) (by positivity [h_pos]),half_sq_h]
    constructor <;> intro h <;> linarith

private theorem rank4 (k : ℕ) : rank (4*k^2)=⌊(k:ℝ)*h⌋₊+k := by
  apply count_split
  · intro i
    rw [index_floor _ _ (by positivity [h_pos])]
    change 2*(i+1)^2≤4*k^2 ↔ _
    have v : 2*(i+1)^2≤4*k^2 ↔ 2*((i:ℝ)+1)^2≤4*(k:ℝ)^2 := by norm_cast
    rw [v,←sq_le_sq₀ (a:=(i:ℝ)+1) (b:=(k:ℝ)*h) (by positivity) (by positivity [h_pos]),mul_sq_h]
    constructor <;> intro h <;> linarith
  · intro i
    simp only [four]
    constructor <;> intro h <;> nlinarith [Nat.zero_le i,Nat.zero_le k]

/-! ## Doubling conjugates the rank to the floor map -/

/-- The step on a double of a square records which half of the unit
interval contains the fractional part of k sqrt(2)/2. -/
private theorem step2 (k : ℕ) :
    step (k+⌊(k:ℝ)*h/2⌋₊)=⌊(k:ℝ)*h⌋₊+k := by
  let y := (k:ℝ)*h
  let q := ⌊y/2⌋₊
  let p := ⌊y⌋₊
  have y0 : 0≤y := by dsimp [y]; positivity [h_pos]
  have ql : (q:ℝ)≤y/2 := Nat.floor_le (by positivity)
  have qu : y/2<(q:ℝ)+1 := Nat.lt_floor_add_one _
  have pl : (p:ℝ)≤y := Nat.floor_le y0
  have pu : y<(p:ℝ)+1 := Nat.lt_floor_add_one _
  have low : 2*q≤p := by exact_mod_cast (show 2*(q:ℝ) ≤ (p:ℝ) from by
    by_contra! e
    have e' : p+1 ≤ 2*q := by exact Nat.succ_le_of_lt (by exact_mod_cast e)
    have e'' : (p:ℝ)+1 ≤ 2*(q:ℝ) := by exact_mod_cast e'
    linarith)
  have high : p<2*q+2 := by exact_mod_cast (show (p:ℝ)<2*(q:ℝ)+2 by linarith)
  have yy : y*h=2*(k:ℝ) := by dsimp [y]; linear_combination (k:ℝ)*h_sq
  change ⌊((k+q:ℕ):ℝ)*h+1/h⌋₊=p+k
  rw [Nat.floor_eq_iff (by positivity [h_pos]),h_half]
  push_cast
  have slope : 0<1-h/2 := by linarith [h_high]
  by_cases e : p=2*q
  · have ep : (p:ℝ)=2*(q:ℝ) := by exact_mod_cast e
    have lo := mul_nonneg (show 0≤y-2*(q:ℝ) by linarith) slope.le
    have hi := mul_pos (show 0<1-(y-2*(q:ℝ)) by linarith) slope
    constructor <;> nlinarith only [lo,hi,h_pos,ep,yy,show y=(k:ℝ)*h from rfl]
  · have ep : (p:ℝ)=2*(q:ℝ)+1 := by exact_mod_cast (show p=2*q+1 by omega)
    have lo := mul_nonneg (show 0≤y-(p:ℝ) by linarith) slope.le
    have hi := mul_pos (show 0<1-(y-(p:ℝ)) by linarith) slope
    constructor <;> nlinarith only [lo,hi,h_pos,ep,yy,
      show y=(k:ℝ)*h from rfl,congrArg (fun z : ℝ => z*h) ep]

private theorem step4 (k : ℕ) :
    step (⌊(k:ℝ)*h⌋₊+k)=2*k+⌊(k:ℝ)*h⌋₊ := by
  let y := (k:ℝ)*h
  let p := ⌊y⌋₊
  have y0 : 0≤y := by dsimp [y]; positivity [h_pos]
  have pl : (p:ℝ)≤y := Nat.floor_le y0
  have pu : y<(p:ℝ)+1 := Nat.lt_floor_add_one _
  have yy : y*h=2*(k:ℝ) := by dsimp [y]; linear_combination (k:ℝ)*h_sq
  change ⌊((p+k:ℕ):ℝ)*h+1/h⌋₊=2*k+p
  rw [Nat.floor_eq_iff (by positivity [h_pos]),h_half]
  push_cast
  have lo := mul_nonneg (show 0≤y-(p:ℝ) by linarith) (show 0≤h-1 by linarith [h_low])
  have hi := mul_pos (show 0<1-(y-(p:ℝ)) by linarith) (show 0<h-1 by linarith [h_low])
  constructor <;> nlinarith only [lo,hi,h_high,yy,show y=(k:ℝ)*h from rfl]

private theorem rank_double {x : ℕ} (gx : good x) : rank (2*x)=step (rank x) := by
  obtain ⟨k,_,rfl|rfl⟩ := gx
  · rw [show 2*(2*k^2)=4*k^2 by ring,rank4,rank2,step2]
  · rw [show 2*(4*k^2)=2*(2*k)^2 by ring,rank2,rank4,step4]
    push_cast
    rw [show 2*(k:ℝ)*h/2=k*h by ring]

/-! ## The increasing positive complement and all its iterates -/

private theorem infinite_good : (Set.ofPred good).Infinite := by
  apply (Set.infinite_range_of_injective twice_mono.injective).mono
  rintro _ ⟨i,rfl⟩
  exact (good_iff _).2 (Or.inl ⟨i,rfl⟩)

private theorem rank_at {x : ℕ} (gx : good x) : a (rank x)=x := by
  classical
  change Nat.nth good (Nat.count good (x+1)-1)=x
  rw [Nat.count_succ,if_pos gx,Nat.add_sub_cancel,Nat.nth_count gx]

private theorem at_rank (n : ℕ) (hn : 0<n) : rank (a n)=n := by
  classical
  change Nat.count good (Nat.nth good (n-1)+1)=n
  rw [Nat.count_nth_succ_of_infinite infinite_good]; omega
private theorem at_good (n : ℕ) : good (a n) := Nat.nth_mem_of_infinite infinite_good _
private theorem rank_pos {x : ℕ} (gx : good x) : 0<rank x := by
  classical
  change 0<Nat.count good (x+1)
  rw [Nat.count_succ,if_pos gx]; omega
private theorem rank_lt {x y : ℕ} (xy : x<y) (gy : good y) : rank x<rank y := by
  classical
  change Nat.count good (x+1)<Nat.count good (y+1)
  have h := Nat.count_monotone good (show x+1≤y by omega)
  rw [Nat.count_succ good y,if_pos gy]
  omega
private theorem doubled {x : ℕ} (gx : good x) : good (2*x) := by
  obtain ⟨k,h,rfl|rfl⟩ := gx
  · exact ⟨k,h,Or.inr (by ring)⟩
  · exact ⟨2*k,by omega,Or.inl (by ring)⟩
private def seed (r : ℕ) := 2*(2*r+1)^2
private theorem seed_good (r : ℕ) : good (seed r) := ⟨_,by omega,Or.inl rfl⟩
private theorem seed_mono : StrictMono seed := by
  intro i j lt
  dsimp [seed]
  gcongr
private theorem seed_nondouble (r y : ℕ) (gy : good y) : seed r≠2*y := by
  have hy : 2∣y := by
    obtain ⟨k,_,rfl|rfl⟩ := gy
    · exact dvd_mul_right .. 
    · exact ⟨2*k^2,by ring⟩
  obtain ⟨k,rfl⟩ := hy
  dsimp [seed]
  intro e
  have eq : (2*r+1)^2=2*k := by omega
  have id : (2*r+1)^2=2*(2*r^2+2*r)+1 := by ring
  omega
private theorem decompose {x : ℕ} (gx : good x) :
    (∃ r,x=seed r) ∨ ∃ y,good y ∧ x=2*y := by
  obtain ⟨k,h,rfl|rfl⟩ := gx
  · by_cases e : k%2=0
    · let t := k/2
      have kt : k=2*t := by dsimp [t]; omega
      exact Or.inr ⟨4*t^2,⟨t,by omega,Or.inr rfl⟩,by rw [kt]; ring⟩
    · exact Or.inl ⟨k/2,by dsimp [seed]; rw [show 2*(k/2)+1=k by omega]⟩
  · exact Or.inr ⟨2*k^2,⟨k,h,Or.inl rfl⟩,by ring⟩

private noncomputable def seedIndex (r : ℕ) := rank (seed r)
private theorem seed_index (r : ℕ) : start (seedIndex r) := by
  refine ⟨rank_pos (seed_good r),?_⟩
  rintro ⟨n,hn,eq⟩
  have ag := at_good n
  have de := rank_double ag
  rw [at_rank n hn] at de
  have same : rank (2*a n)=rank (seed r) := de.trans eq
  have v := congrArg a same
  rw [rank_at (doubled ag),rank_at (seed_good r)] at v
  exact seed_nondouble _ _ ag v.symm
private theorem seed_complete {n : ℕ} (st : start n) : ∃ r,seedIndex r=n := by
  have h := at_rank n st.1
  obtain ⟨r,e⟩|⟨y,gy,e⟩ := decompose (at_good n)
  · exact ⟨r,by unfold seedIndex; rw [←e,h]⟩
  · have k := rank_double gy
    rw [←e,h] at k
    exact (st.2 ⟨rank y,rank_pos gy,k.symm⟩).elim
private theorem seedIndex_mono : StrictMono seedIndex := fun _ j ij =>
  rank_lt (seed_mono ij) (seed_good j)
private theorem first_col (r : ℕ) : Nat.nth start r=seedIndex r := by
  have inf : (Set.ofPred start).Infinite := by
    apply (Set.infinite_range_of_injective seedIndex_mono.injective).mono
    rintro _ ⟨i,rfl⟩; exact seed_index i
  have all (i : ℕ) : ∀ hf : (Set.ofPred start).Finite,i<hf.toFinset.card := fun hf => (inf hf).elim
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn seedIndex _ _ _ (all r)
  · intro n hn
    obtain ⟨i,e⟩ := seed_complete hn
    exact ⟨i,all i,e⟩
  · exact fun i _ => seed_index i
  · exact fun i _ j _ h => seedIndex_mono h

private theorem index_gen (r c : ℕ) :
    good (2^c*seed r) ∧ entry r c=rank (2^c*seed r) := by
  induction c with
  | zero => simpa [entry,seedIndex] using And.intro (seed_good r) (first_col r)
  | succ c ih =>
    rw [show 2^(c+1)*seed r=2*(2^c*seed r) by ring]
    refine ⟨doubled ih.1,?_⟩
    change step^[c+1] _=_
    rw [Function.iterate_succ_apply']
    change step (entry r c)=_
    rw [ih.2,rank_double ih.1]

private theorem finish (r c : ℕ) : a (entry r c)=(2*r+1)^2*2^(c+1) := by
  obtain ⟨g,e⟩ := index_gen r c
  rw [e,rank_at g]
  dsimp [seed]; ring

end SquareDispersion

theorem OMA.solution : type_of% @OMA.S_oeis_a088827.main := SquareDispersion.finish
