import OMAStatements.S_oeis_a253547
namespace StarExpansion
open OMA.S_oeis_a253547 Finset PowerSeries
private def U (k x y : ℤ) : Prop :=
  -k≤x ∧ x≤k ∧ -k≤y ∧ y≤k ∧ -k≤x+y ∧ x+y≤k-1
private def D (k x y : ℤ) : Prop :=
  -k≤x ∧ x≤k-1 ∧ -k≤y ∧ y≤k-1 ∧ -k≤x+y ∧ x+y≤k-2
private def rootCell (x y : ℤ) := x=0 ∧ y=0
private def d2 (x y : ℤ) := D 2 x y ∧ openEdge x y

private def Profile (k : ℕ) (u d : Region) : Prop :=
  (∀ x y, (stage k).1 x y ↔ u x y) ∧ (∀ x y, (stage k).2 x y ↔ d x y)

private theorem advance {k u d u' d'} (h : Profile k u d)
    (hu : ∀ x y, (u x y ∨ (openEdge x y ∧ d x y) ∨ d (x-1) y ∨ d x (y-1)) ↔ u' x y)
    (hd : ∀ x y, (d x y ∨ (openEdge x y ∧ u x y) ∨ u (x+1) y ∨ u x (y+1)) ↔ d' x y) :
    Profile (k+1) u' d' := by
  constructor
  · intro x y; simp only [stage,OMA.S_oeis_a253547.expand,h.1,h.2]; exact hu x y
  · intro x y; simp only [stage,OMA.S_oeis_a253547.expand,h.1,h.2]; exact hd x y

private theorem p0 : Profile 0 rootCell (fun _ _ => False) := ⟨by intros; rfl,by intros; rfl⟩
private theorem p1 : Profile 1 rootCell (D 1) := by
  apply advance p0
  · intro x y; simp [rootCell]
  · intro x y; simp [D,rootCell,openEdge]; omega
private theorem p2 : Profile 2 (U 1) (D 1) := by
  apply advance p1 <;> intro x y <;> dsimp [U,D,rootCell,openEdge] <;> omega
private theorem p3 : Profile 3 (U 1) d2 := by
  apply advance p2 <;> intro x y <;> dsimp [U,D,d2,openEdge] <;> omega
private theorem p4 : Profile 4 (U 2) d2 := by
  apply advance p3 <;> intro x y <;> dsimp [U,D,d2,openEdge] <;> omega
private theorem p5 : Profile 5 (U 2) (D 3) := by
  apply advance p4 <;> intro x y <;> dsimp [U,D,d2,openEdge] <;> omega

private theorem growing (k : ℕ) :
    Profile (2*k+5) (U (k+2)) (D (k+3)) ∧
    Profile (2*k+6) (U (k+3)) (D (k+3)) := by
  have oddStep (j : ℕ) (u : Profile (2*j+5) (U (j+2)) (D (j+3))) :
      Profile (2*j+6) (U (j+3)) (D (j+3)) := by
    apply advance u <;> intro x y <;> dsimp [U,D,openEdge] <;> omega
  induction k with
  | zero => exact ⟨p5, oddStep 0 p5⟩
  | succ k ih =>
    have e : Profile (2*(k+1)+5) (U ((k+1:ℕ)+2)) (D ((k+1:ℕ)+3)) := by
      rw [show 2*(k+1)+5=2*k+6+1 by omega]
      apply advance ih.2 <;> intro x y <;> dsimp [U,D,openEdge] <;> omega
    exact ⟨e,oddStep _ e⟩

private theorem star_profile {k u d} (H : Profile k u d) (x y : ℤ) :
    star k (x,y) ↔ u x y ∧ u (x-1) y ∧ u x (y-1) ∧
     d (x-1) (y-1) ∧ d (x-1) y ∧ d x (y-1) := by
  change ((stage k).1 x y ∧ (stage k).1 (x-1) y ∧ (stage k).1 x (y-1) ∧
     (stage k).2 (x-1) (y-1) ∧ (stage k).2 (x-1) y ∧ (stage k).2 x (y-1)) ↔ _
  simp only [H.1,H.2]

private def Region6 (b t l h x y : ℤ) : Prop :=
  b≤x ∧ x≤t ∧ b≤y ∧ y≤t ∧ l≤x+y ∧ x+y≤h

private theorem evenStar (k : ℕ) (x y : ℤ) :
    star (2*k+5) (x,y) ↔ Region6 (-1-k) (k+2) (-1-k) (k+1) x y := by
  rw [star_profile (growing k).1]; unfold U D Region6; omega
private theorem oddStar (k : ℕ) (x y : ℤ) :
    star (2*k+6) (x,y) ↔ Region6 (-2-k) (k+2) (-1-k) (k+2) x y := by
  rw [star_profile (growing k).2]; unfold U D Region6; omega

private noncomputable def sq (b t : ℤ) : Finset (ℤ×ℤ) := Icc b t ×ˢ Icc b t
private noncomputable def polygon (b t j h : ℤ) : Finset (ℤ×ℤ) :=
  (sq b t).filter fun p => 2*b+j ≤ p.1+p.2 ∧ p.1+p.2 ≤ 2*t-h

private lemma lowCount (b t j : ℤ) (_hj : 0≤j) (hw : j≤t-b) :
    ((sq b t).filter fun p => p.1+p.2 < 2*b+j).card = ((j+1).toNat).choose 2 := by
  let f : (ℤ×ℤ) → ℤ×ℤ := fun p => (p.1-b,b+j-p.2)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,y⟩ ⟨u,v⟩ e
      have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      dsimp [f] at ex ey
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · rintro ⟨x,y⟩; exact ⟨(b+x,b+j-y),Prod.ext (by dsimp [f]; omega) (by dsimp [f]; omega)⟩
  calc
    _ = (((Icc 0 j) ×ˢ (Icc 0 j)).filter fun p => p.1<p.2).card := by
      apply card_bijective f bij
      rintro ⟨x,y⟩
      simp only [sq,f,mem_filter,mem_product,mem_Icc]
      omega
    _ = _ := by rw [card_product_filter_lt, Int.card_Icc]; congr 2; omega

private lemma highCount (b t h : ℤ) (hh : 0≤h) (hw : h≤t-b) :
    ((sq b t).filter fun p => 2*t-h < p.1+p.2).card = ((h+1).toNat).choose 2 := by
  let f : (ℤ×ℤ) → ℤ×ℤ := fun p => (b+t-p.1,b+t-p.2)
  have inv : Function.Involutive f := by rintro ⟨x,y⟩; exact Prod.ext (by dsimp [f]; omega) (by dsimp [f]; omega)
  rw [← lowCount b t h hh hw]
  apply card_bijective f inv.bijective
  rintro ⟨x,y⟩
  simp only [sq,f,mem_filter,mem_product,mem_Icc]
  omega

private theorem polyCount (b t j h : ℤ) (hj : 0≤j) (hh : 0≤h)
    (hjw : j≤t-b) (hhw : h≤t-b) :
    2*((polygon b t j h).card:ℚ) =
      2*((t:ℚ)-b+1)^2-((j:ℚ)+1)*j-((h:ℚ)+1)*h := by
  let low := (sq b t).filter fun p => p.1+p.2 < 2*b+j
  let high := (sq b t).filter fun p => 2*t-h < p.1+p.2
  let middle := polygon b t j h
  have dh : Disjoint low high := by
    rw [disjoint_left]; rintro ⟨x,y⟩ h1 h2
    simp only [low,high,mem_filter] at h1 h2; omega
  have dm : Disjoint (low ∪ high) middle := by
    rw [disjoint_left]; rintro ⟨x,y⟩ h1 h2
    simp only [low,high,middle,polygon,mem_filter,mem_union] at h1 h2; omega
  have cover : (low ∪ high) ∪ middle = sq b t := by
    ext ⟨x,y⟩
    by_cases hm : (x,y) ∈ sq b t
    · simp [low,high,middle,polygon,hm]; omega
    · simp [low,high,middle,polygon,hm]
  have cardEq := congrArg Finset.card cover
  rw [card_union_of_disjoint dm,card_union_of_disjoint dh] at cardEq
  change ((sq b t).filter _).card + ((sq b t).filter _).card + (polygon b t j h).card = _ at cardEq
  rw [lowCount _ _ _ hj hjw,highCount _ _ _ hh hhw] at cardEq
  simp only [sq,card_product,Int.card_Icc] at cardEq
  have E := congrArg (fun k : ℕ => (k:ℚ)) cardEq
  push_cast [Nat.cast_choose_two] at E
  have castNonneg (x : ℤ) (hx : 0≤x) : ((x.toNat:ℕ):ℚ)=(x:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hx
  rw [castNonneg _ (by omega),castNonneg _ (by omega),castNonneg _ (by omega)] at E
  push_cast at E
  linarith

private lemma countFrom {k : ℕ} {s : Finset (ℤ×ℤ)}
    (H : ∀ x y, star k (x,y) ↔ (x,y)∈s) : a (k+1) = s.card := by
  have e : {p : ℤ×ℤ | star k p} = (s : Set (ℤ×ℤ)) := by ext ⟨x,y⟩; exact H x y
  simp [a,e]

private theorem firsts : a 0=0 ∧ a 1=0 ∧ a 2=0 ∧ a 3=0 ∧ a 4=1 ∧ a 5=3 := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · have H := @countFrom 0 ∅ (by intro x y; rw [star_profile p0]; simp)
    simpa using H
  · have H := @countFrom 1 ∅ (by intro x y; rw [star_profile p1]; simp [rootCell,D]; omega)
    simpa using H
  · have H := @countFrom 2 ∅ (by intro x y; rw [star_profile p2]; simp [U,D]; omega)
    simpa using H
  · have H := @countFrom 3 {(0,0)} (by intro x y; rw [star_profile p3]; simp [U,D,d2,openEdge]; omega)
    simpa using H
  · have H := @countFrom 4 {(-1,1),(0,0),(1,-1)} (by intro x y; rw [star_profile p4]; simp [U,D,d2,openEdge]; omega)
    norm_num at H ⊢
    exact H

private theorem evenVal (k : ℕ) : a (2*k+6)=3*(k:ℚ)^2+11*k+9 := by
  have e := @countFrom (2*k+5) (polygon (-1-k) (k+2) (k+1) (k+3)) (by
    intro x y; rw [evenStar]; simp only [Region6,polygon,sq,mem_filter,mem_product,mem_Icc]; omega)
  have h := polyCount (-1-k) (k+2) (k+1) (k+3) (by omega) (by omega) (by omega) (by omega)
  change a (2*k+6) = _ at e
  rw [← e] at h
  push_cast at h
  linarith

private theorem oddVal (k : ℕ) : a (2*k+7)=3*(k:ℚ)^2+14*k+16 := by
  have e := @countFrom (2*k+6) (polygon (-2-k) (k+2) (k+3) (k+2)) (by
    intro x y; rw [oddStar]; simp only [Region6,polygon,sq,mem_filter,mem_product,mem_Icc]; omega)
  have h := polyCount (-2-k) (k+2) (k+3) (k+2) (by omega) (by omega) (by omega) (by omega)
  change a (2*k+7) = _ at e
  rw [← e] at h
  push_cast at h
  linarith

private theorem closed (n : ℕ) (hn : 6≤n) :
    8*a n = 27-3*(-1:ℚ)^n-28*n+6*n^2 := by
  obtain ⟨k,h⟩ : ∃ k, n=2*k+6 ∨ n=2*k+7 := ⟨(n-6)/2,by omega⟩
  rcases h with rfl|rfl
  · rw [evenVal,pow_add,pow_mul]
    norm_num
    ring
  · rw [oddVal,pow_add,pow_mul]
    norm_num
    ring

private theorem recurrence (n : ℕ) (hn : 10≤n) :
    a n = 2*a (n-1)-2*a (n-3)+a (n-4) := by
  obtain ⟨t,rfl⟩ : ∃t, n=t+10 := ⟨n-10,by omega⟩
  have h0 := closed (t+10) (by omega)
  have h1 := closed (t+9) (by omega)
  have h3 := closed (t+7) (by omega)
  have h4 := closed (t+6) (by omega)
  norm_num [pow_add] at h0 h1 h3 h4
  rw [show t+10-1=t+9 by omega,show t+10-3=t+7 by omega,show t+10-4=t+6 by omega]
  linear_combination (h0-2*h1+2*h3-h4)/8

private lemma gf : (X-1)^3*(X+1)*series = -(X^4)*(2*X^5-4*X^4+3*X^2+X+1) := by
  have E : series - C 2*(X^1*series) + C 2*(X^3*series) - X^4*series =
      C 2*X^9 - C 4*X^8 + C 3*X^6 + X^5 + X^4 := by
    apply PowerSeries.ext
    intro n
    simp only [map_sub,map_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,series,coeff_mk]
    by_cases h : 10≤n
    · simp only [if_pos (show 1≤n by omega),if_pos (show 3≤n by omega),if_pos (show 4≤n by omega),
        if_neg (show n≠9 by omega),if_neg (show n≠8 by omega),if_neg (show n≠6 by omega),
        if_neg (show n≠5 by omega),if_neg (show n≠4 by omega)]
      linarith [recurrence n h]
    · rcases firsts with ⟨h0,h1,h2,h3,h4,h5⟩
      have h6 : a 6=9 := by simpa using evenVal 0
      have h7 : a 7=16 := by simpa using oddVal 0
      have h8 : a 8=23 := by convert evenVal 1 using 1; norm_num
      have h9 : a 9=33 := by convert oddVal 1 using 1; norm_num
      interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  simp only [map_ofNat] at E
  linear_combination -E

theorem result : Statement := ⟨closed,recurrence,gf⟩

end StarExpansion

theorem OMA.solution : type_of% @OMA.S_oeis_a253547.main := StarExpansion.result
