import OMAStatements.S_mo_423971
-- Credit: @RGerhardt-Pressmind
open OMA.S_mo_423971

private theorem absMove (t : ℝ) (h : |t|≤1/2) :
    |t - (if 0≤t then 1 else -1)| = 1-|t| := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  split_ifs with h0
  · rw [abs_of_nonpos (by linarith : t-1≤0),abs_of_nonneg h0];ring
  · rw [abs_of_nonneg (by linarith : 0≤t- -1),abs_of_neg (by linarith : t<0)];ring

private theorem flipColor (p : Z) (k : I) (d : ℤ) (hd : d=1 ∨ d= -1) :
    colour (fun i => p i + if i=k then d else 0) = 1-colour p := by
  rcases hd with rfl|rfl <;> fin_cases k <;> simp [colour] <;> omega

private theorem coverage (x : V) (b : ℤ) (hb : b=0 ∨ b=1) :
    ∃ p : Z, colour p=b ∧ cell p x := by
  let p : Z := fun i => round (x i)
  let t : V := fun i => x i - (p i : ℝ)
  have bd (i : I) : |t i|≤1/2 := abs_sub_round _
  by_cases col : colour p=b
  · exact ⟨p,col,fun i j _ => by linarith [bd i,bd j]⟩
  obtain ⟨k,_, biggest⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i => |t i|) Finset.univ_nonempty
  have maxT (j : I) : |t j|≤|t k| := biggest j (Finset.mem_univ _)
  let d : ℤ := if 0≤t k then 1 else -1
  have hd : d=1 ∨ d= -1 := by dsimp [d];split <;> simp
  let q : Z := fun i => p i + if i=k then d else 0
  have hcol : colour q=1-colour p := flipColor p k d hd
  refine ⟨q,?_,?_⟩
  · rw [hcol]; have c0 : 0≤colour p ∧ colour p<2 := by unfold colour;omega
    omega
  · have other {j : I} (hj : j≠k) : |x j-(q j : ℝ)|=|t j| := by simp [q,t,hj]
    have changed : |x k-(q k : ℝ)|=1-|t k| := by
      have move := absMove (t k) (bd k)
      simpa [q,d,t,sub_sub,Int.cast_ite] using move
    intro i j ij
    by_cases hi : i=k
    · subst i; rw [changed,other (Ne.symm ij)];linarith [maxT j]
    by_cases hj : j=k
    · subst j;rw [other hi,changed];linarith [maxT i]
    rw [other hi,other hj];linarith [bd i,bd j]

private theorem diffCore {p q : Z} {x : V} (hp : core p x) (hq : core q x)
    (i j : I) (hij : i≠j) : |q i-p i|+|q j-p j| < 2 := by
  have one (k : I) : |(q k : ℝ)-(p k : ℝ)|≤|x k-(p k : ℝ)|+|x k-(q k : ℝ)| := by
    calc
      _ ≤ |(q k : ℝ)-x k|+|x k-(p k : ℝ)| := abs_sub_le _ _ _
      _ = _ := by rw [abs_sub_comm (q k : ℝ)];ring
  have hh : |(q i : ℝ)-(p i : ℝ)|+|(q j : ℝ)-(p j : ℝ)|<2 := by
    linarith [one i,one j,hp i j hij,hq i j hij]
  exact_mod_cast hh

private theorem neighbor {p q : Z} (hh : ∃ x : V, core p x ∧ core q x) :
    p=q ∨ step p q := by
  obtain ⟨x,hp,hq⟩ := hh
  have h01 := diffCore hp hq 0 1 (by decide)
  have h02 := diffCore hp hq 0 2 (by decide)
  have h12 := diffCore hp hq 1 2 (by decide)
  by_cases h0 : q 0=p 0
  · by_cases h1 : q 1=p 1
    · by_cases h2 : q 2=p 2
      · left;funext i;fin_cases i <;> symm <;> assumption
      · right;refine ⟨2,?_,?_⟩
        · rw [h0,sub_self,abs_zero,zero_add] at h02
          have := abs_pos.mpr (sub_ne_zero.mpr h2);omega
        · intro j hj;fin_cases j <;> first | assumption | contradiction
    · right; refine ⟨1,?_,?_⟩
      · rw [h0,sub_self,abs_zero,zero_add] at h01
        have := abs_pos.mpr (sub_ne_zero.mpr h1);omega
      · intro j hj
        have pos := abs_pos.mpr (sub_ne_zero.mpr h1)
        have eq : |q 2-p 2|=0 := by have := abs_nonneg (q 2-p 2);omega
        have h2 := sub_eq_zero.mp (abs_eq_zero.mp eq)
        fin_cases j <;> first | assumption | contradiction
  · right;refine ⟨0,?_,?_⟩
    · have := abs_nonneg (q 1-p 1);have := abs_pos.mpr (sub_ne_zero.mpr h0);omega
    · intro j hj
      have pos := abs_pos.mpr (sub_ne_zero.mpr h0)
      have eq1 : |q 1-p 1|=0 := by have := abs_nonneg (q 1-p 1);omega
      have eq2 : |q 2-p 2|=0 := by have := abs_nonneg (q 2-p 2);omega
      have h1 := sub_eq_zero.mp (abs_eq_zero.mp eq1)
      have h2 := sub_eq_zero.mp (abs_eq_zero.mp eq2)
      fin_cases j <;> first | assumption | contradiction

private theorem stdCell (x : V) : cell origin x ∧ cell east x ↔ bipyramid x := by
  have char (p : Z) : cell p x ↔
      |x 0-(p 0:ℝ)|+|x 1-(p 1:ℝ)|≤1 ∧ |x 0-(p 0:ℝ)|+|x 2-(p 2:ℝ)|≤1 ∧
          |x 1-(p 1:ℝ)|+|x 2-(p 2:ℝ)|≤1 := by
    constructor
    · intro h;exact ⟨h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide)⟩
    · rintro ⟨h1,h2,h3⟩ i j hj;fin_cases i <;> fin_cases j <;> first | contradiction | assumption | rw [add_comm];assumption
  rw [char,char]
  simp only [origin,east,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Matrix.cons_val_two,Int.cast_zero,Int.cast_one,sub_zero,bipyramid,le_min_iff]
  have eastLast : (Matrix.vecHead (Matrix.vecTail ![0,0]) : ℤ) = 0 := rfl
  simp only [eastLast,Int.cast_zero,sub_zero]
  constructor
  · rintro ⟨⟨a,b,_⟩,c,d,_⟩
    have h := le_abs_self (x 0); have k := neg_le_abs (x 0-1)
    exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    have x0 : 0≤x 0 := (abs_nonneg _).trans a
    have x1 : x 0≤1 := by linarith [abs_nonneg (x 1)]
    rw [abs_of_nonneg x0,abs_of_nonpos (by linarith : x 0-1≤0)]
    exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩

private theorem frameWorks (p q : Z) (hstep : step p q) :
    ∃ (σ : I ≃ I) (s : ℝ), (s=1 ∨ s= -1) ∧
      ∀ x : V, (cell p x ∧ cell q x) ↔ bipyramid (frame p x σ s) := by
  obtain ⟨k,dk,others⟩ := hstep
  let σ : I ≃ I := Equiv.swap 0 k
  have sk : σ 0=k := Equiv.swap_apply_left _ _
  let d : ℝ := ((q k - p k : ℤ) : ℝ)
  have da : |d|=1 := by dsimp [d]; exact_mod_cast dk
  have ds : d=1 ∨ d= -1 := eq_or_eq_neg_of_abs_eq (by simpa using da)
  refine ⟨σ,d,ds,?_⟩
  intro x
  let y := frame p x σ d
  have at0 (i : I) : |y i - ((origin i : ℤ) : ℝ)| = |x (σ i)-(p (σ i):ℝ)| := by
    by_cases h : i=0 <;> simp [y,frame,origin,h,abs_mul,da]
  have at1 (i : I) : |y i - ((east i : ℤ) : ℝ)| = |x (σ i)-(q (σ i):ℝ)| := by
    by_cases hi : i=0
    · subst i
      have hdiff : (q k:ℝ)-(p k:ℝ)=d := by dsimp [d];push_cast;rfl
      rcases ds with h|h
      · simp [y,frame,east,sk,h]; congr 1;linarith
      · simp [y,frame,east,sk,h]
        rw [← abs_neg (x k - (q k:ℝ))];congr 1;linarith
    · have neq : σ i≠k := fun eq => hi (σ.injective (eq.trans sk.symm))
      have e : east i=0 := by fin_cases i <;> simp_all [east]
      simp [y,frame,hi,e,others _ neq]
  have transport (a b : Z) (hh : ∀ i, |y i-(a i:ℝ)|=|x (σ i)-(b (σ i):ℝ)|) :
      cell a y ↔ cell b x := by
    constructor
    · intro ha i j hij
      have h := ha (σ.symm i) (σ.symm j) (fun e => hij (σ.symm.injective e))
      simpa only [hh,Equiv.apply_symm_apply] using h
    · intro hb i j hij
      simpa only [hh] using hb (σ i) (σ j) (fun e => hij (σ.injective e))
  rw [← stdCell, transport origin p at0,transport east q at1]

theorem OMA.solution : type_of% @OMA.S_mo_423971.main := by
  refine ⟨coverage,fun _ _ h => neighbor h,?_,?_,stdCell,frameWorks,by norm_num⟩
  · rintro p q ⟨k,hk,hrest⟩
    let d := q k-p k
    have ds : d=1 ∨ d= -1 := eq_or_eq_neg_of_abs_eq (by simpa using hk)
    have hq : q=fun i => p i + if i=k then d else 0 := by
      funext i;by_cases hi : i=k <;> simp [hi,d,hrest]
    constructor
    · rw [hq,flipColor p k d ds];omega
    · let x : V := fun j => ((p j : ℝ)+(q j : ℝ))/2
      have bound (j : I) : |x j-(p j:ℝ)|≤1/2 ∧ |x j-(q j:ℝ)|≤1/2 := by
        by_cases hj : j=k
        · subst j;have dd : |(q k:ℝ)-(p k:ℝ)|=1 := by exact_mod_cast hk
          have eq : (q k:ℝ)-(p k:ℝ)=1 ∨ (q k:ℝ)-(p k:ℝ)= -1 :=
            eq_or_eq_neg_of_abs_eq (by simpa using dd)
          rcases eq with e|e <;> simp [x,abs_le] <;> constructor <;> constructor <;> linarith
        · simp [x,hrest j hj,abs_le] <;> constructor <;> linarith
      have zero {j : I} (hj : j≠k) : x j=(p j:ℝ) ∧ x j=(q j:ℝ) := by
        simp [x,hrest j hj] <;> ring
      refine ⟨x,?_,?_⟩ <;> intro i j hij <;> by_cases hi : i=k
      · subst i;rw [(zero (Ne.symm hij)).1,sub_self,abs_zero,add_zero];linarith [(bound k).1]
      · rw [(zero hi).1,sub_self,abs_zero,zero_add];linarith [(bound j).1]
      · subst i;rw [(zero (Ne.symm hij)).2,sub_self,abs_zero,add_zero];linarith [(bound k).2]
      · rw [(zero hi).2,sub_self,abs_zero,zero_add];linarith [(bound j).2]
  · intro p
    have perm : ∀ p : Z, ∀ x : V, cell (turnZ p) (turnV x) ↔ cell p x := by
      intro q x
      let σ : I ≃ I := Equiv.swap 0 1
      have h (i : I) : |turnV x i - (turnZ q i:ℝ)| = |x (σ i) - (q (σ i):ℝ)| := by
        fin_cases i <;> simp [turnV,turnZ,σ,Equiv.swap_apply_def,abs_sub_comm] <;> ring_nf <;> simp [abs_sub_comm]
      constructor
      · intro hc i j hij
        have z := hc (σ.symm i) (σ.symm j) (fun e => hij (σ.symm.injective e))
        simpa only [h,Equiv.apply_symm_apply] using z
      · intro hc i j hij
        simpa only [h] using hc (σ i) (σ j) (fun e => hij (σ.injective e))
    exact ⟨by simp [colour,turnZ]; omega,perm p⟩
