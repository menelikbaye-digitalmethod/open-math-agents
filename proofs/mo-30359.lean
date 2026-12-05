import OMAStatements.S_mo_30359

namespace GroupDual
open OMA.S_mo_30359
variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem shiftSum {K : Type*} [AddCommMonoid K] (f : G → K) (x : G) :
    ∑ y, f (x+y) = ∑ y, f y := Equiv.sum_comp (Equiv.addLeft x) f

private theorem sumDefect {K : Type*} [Field K] (w : G → K) (x : G) :
    ∑ y, defect w x y = (Fintype.card G : K) * w x := by
  simp [defect,Finset.sum_sub_distrib,Finset.sum_add_distrib,shiftSum,nsmul_eq_mul]

private theorem repRec {b : Table G} {w : G → ℚ} (h : ∀ x y, defect w x y=b x y) :
    w=recover b := by
  funext x
  unfold recover
  simp_rw [←h]
  rw [sumDefect]; field_simp

private theorem recRep (b : Table G) (h : cocycle b) :
    recover b 0=0 ∧ ∀ x y, defect (recover b) x y = b x y := by
  constructor
  · simp [recover,h.1]
  · intro x y
    have H (z : G) : (b x y : ℚ) + b (x+y) z = b y z + b x (y+z) := by exact_mod_cast h.2 x y z
    have S := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => H z)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at S
    rw [shiftSum (fun k => (b x k : ℚ)) y] at S
    unfold defect recover
    field_simp
    linarith

private theorem repCoc {b : Table G} {w : G → ℚ} (hw : w 0=0) (h : ∀ x y, defect w x y=b x y) : cocycle b := by
  constructor
  · intro x
    have := h 0 x
    simpa [defect,hw] using this.symm
  · intro x y z
    have H : (b x y : ℚ) + b (x+y) z = b y z + b x (y+z) := by
      simp only [←h,defect,add_assoc]; ring
    exact_mod_cast H

private theorem weightRec (b : Table G) (h : cocycle b) : weight (recover b) :=
  ⟨(recRep b h).1,fun x y => ⟨b x y,(recRep b h).2 x y⟩⟩

private theorem dadd {K : Type*} [AddCommGroup K] (u v : G → K) (x y : G) :
    defect (u+v) x y=defect u x y+defect v x y := by simp [defect]; abel

private theorem codeZero {b : Table G} (h : cocycle b) : recover b=0 ↔ b=0 := by
  constructor
  · intro H
    funext x y
    have d := (recRep b h).2 x y
    simpa [H,defect] using d.symm
  · rintro rfl; funext x; simp [recover]

private theorem boundedAtom (b : Table G) (hb : cocycle b) :
    atom (recover b) ↔ b≠0 ∧ ∀ e : (x y : G) → Fin (b x y+1),
        cocycle (fun x y => (e x y).val) →
        (∀ x y, (e x y).val=0) ∨ ∀ x y, (e x y).val=b x y := by
  constructor
  · intro H
    refine ⟨(codeZero hb).not.mp H.2.1,?_⟩
    intro e he
    let a : Table G := fun x y => (e x y).val
    have le (x y : G) : a x y ≤ b x y := Nat.le_of_lt_succ (e x y).isLt
    let c : Table G := fun x y => b x y-a x y
    have plus (x y : G) : a x y+c x y=b x y := by dsimp [c]; have := le x y; omega
    have hc : cocycle c := by
      constructor
      · intro x; simp [c,hb.1]
      · intro x y z
        have A := hb.2 x y z; have B := he.2 x y z
        change a x y + a (x+y) z=a y z + a x (y+z) at B
        have := plus x y; have := plus (x+y) z; have :=plus y z; have :=plus x (y+z); omega
    have eq : recover a + recover c = recover b := by
      apply repRec; intro x y
      rw [dadd,(recRep a he).2,(recRep c hc).2]; exact_mod_cast plus x y
    rcases H.2.2 _ _ (weightRec a he) (weightRec c hc) eq with A|C
    · left; intro x y; exact congrFun (congrFun ((codeZero he).mp A) x) y
    · right; intro x y
      have hc0 := congrFun (congrFun ((codeZero hc).mp C) x) y
      change c x y=0 at hc0; simpa [hc0] using plus x y
  · rintro ⟨nb,H⟩
    refine ⟨weightRec b hb,(codeZero hb).not.mpr nb,?_⟩
    intro u v hu hv eq
    choose a ha using hu.2
    choose c hc using hv.2
    have plus (x y : G) : a x y+c x y=b x y := by
      have D := (recRep b hb).2 x y
      rw [←eq,dadd,ha,hc] at D; exact_mod_cast D
    let e (x y : G) : Fin (b x y+1) := ⟨a x y,by have := plus x y; omega⟩
    rcases H e (repCoc hu.1 ha) with A|A
    · left; rw [repRec ha,codeZero (repCoc hu.1 ha)]
      exact funext fun x => funext fun y => A x y
    · right; rw [repRec hc,codeZero (repCoc hv.1 hc)]
      funext x y
      have E : a x y=b x y := A x y
      have := plus x y
      change c x y=0; omega

private theorem dsmul (t : ℝ) (w : G → ℝ) (x y : G) :
    defect (t•w) x y = t*defect w x y := by simp [defect,mul_sub,mul_add]

private theorem positiveRow (w : G → ℝ) (hw : cone w) (nw : w≠0) : ∃ x y, 0<defect w x y := by
  by_contra! H
  apply nw; funext x
  have E (y : G) : defect w x y=0 := le_antisymm (H x y) (hw.2 x y)
  have S := sumDefect w x
  simpa [E,Fintype.card_ne_zero] using S.symm

private theorem extremals (w : G → ℝ) (hw : cone w) (nw : w≠0) :
    extreme w ↔ ∀ z : G → ℝ, z 0=0 → (∀ x y, defect w x y=0 → defect z x y=0) →
      ∃ t : ℝ, z=t•w := by
  constructor
  · intro H z hz tight
    classical
    let B : ℝ := ∑ p : G×G, |defect z p.1 p.2| / defect w p.1 p.2
    have nn (p : G×G) : 0 ≤ |defect z p.1 p.2| / defect w p.1 p.2 := div_nonneg (abs_nonneg _) (hw.2 _ _)
    have hB : 0≤B := Finset.sum_nonneg fun p _ => nn p
    have bound (x y : G) : |defect z x y| ≤ (B+1)*defect w x y := by
      rcases (hw.2 x y).eq_or_lt with h|h
      · simp [h.symm,tight x y h.symm]
      · have L : |defect z x y| / defect w x y ≤ B :=
          Finset.single_le_sum (f:=fun p : G×G => |defect z p.1 p.2| / defect w p.1 p.2)
            (fun p _ => nn p) (Finset.mem_univ (x,y))
        have := (div_le_iff₀ h).mp L; nlinarith
    let t := (2*(B+1))⁻¹
    have ht : 0<t := by dsimp [t]; positivity
    have sc : t*(B+1)=(1/2:ℝ) := by dsimp [t]; field_simp
    let u : G → ℝ := fun x => w x/2+t*z x
    let v : G → ℝ := fun x => w x/2-t*z x
    have small (x y : G) : |t*defect z x y| ≤ defect w x y/2 := by
      rw [abs_mul,abs_of_pos ht]
      calc
        _ ≤ t*((B+1)*defect w x y) := mul_le_mul_of_nonneg_left (bound x y) ht.le
        _ = _ := by rw [←mul_assoc,sc]; ring
    have cu : cone u := by
      refine ⟨by simp [u,hw.1,hz],?_⟩
      intro x y; have h := (abs_le.mp (small x y)).1
      unfold defect at *; dsimp [u]; linarith
    have cv : cone v := by
      refine ⟨by simp [v,hw.1,hz],?_⟩
      intro x y; have h := (abs_le.mp (small x y)).2
      unfold defect at *; dsimp [v]; linarith
    obtain ⟨k,_,hu⟩ := H.2.2 u v cu cv (by funext x; change (w x/2+t*z x)+(w x/2-t*z x)=_; ring)
    refine ⟨(k-1/2)/t,?_⟩; funext x
    have A := congrFun hu x
    change w x/2+t*z x=k*w x at A
    change z x=(k-1/2)/t*w x
    field_simp; nlinarith
  · intro H
    refine ⟨hw,nw,?_⟩
    intro u v hu hv eq
    obtain ⟨t,rfl⟩ := H u hu.1 (by
      intro x y h
      rw [←eq,dadd] at h; linarith [hu.2 x y,hv.2 x y])
    obtain ⟨x,y,h⟩ := positiveRow w hw nw
    refine ⟨t,?_,rfl⟩
    have e := hu.2 x y; rw [dsmul] at e
    exact nonneg_of_mul_nonneg_left e h

private theorem fourWeight (w : Fin 4 → ℚ) (hw : w 0=0)
    (a b c d : ℕ) (ha : w 1+w 1-w 2=a) (hb : w 3+w 3-w 2=b)
    (hc : w 1+w 2-w 3=c) (hd : w 2+w 3-w 1=d) : weight w := by
  refine ⟨hw,?_⟩
  intro x y
  fin_cases x <;> fin_cases y
  · refine ⟨0,?_⟩; change w 0+w 0-w 0 = (0 : ℕ); push_cast; linarith
  · refine ⟨0,?_⟩; change w 0+w 1-w 1 = (0 : ℕ); push_cast; linarith
  · refine ⟨0,?_⟩; change w 0+w 2-w 2 = (0 : ℕ); push_cast; linarith
  · refine ⟨0,?_⟩; change w 0+w 3-w 3 = (0 : ℕ); push_cast; linarith
  · refine ⟨0,?_⟩; change w 1+w 0-w 1 = (0 : ℕ); push_cast; linarith
  · refine ⟨a,?_⟩; change w 1+w 1-w 2 = (a : ℕ); push_cast; linarith
  · refine ⟨c,?_⟩; change w 1+w 2-w 3 = (c : ℕ); push_cast; linarith
  · refine ⟨a+d,?_⟩; change w 1+w 3-w 0 = (a+d : ℕ); push_cast; linarith
  · refine ⟨0,?_⟩; change w 2+w 0-w 2 = (0 : ℕ); push_cast; linarith
  · refine ⟨c,?_⟩; change w 2+w 1-w 3 = (c : ℕ); push_cast; linarith
  · refine ⟨c+d,?_⟩; change w 2+w 2-w 0 = (c+d : ℕ); push_cast; linarith
  · refine ⟨d,?_⟩; change w 2+w 3-w 1 = (d : ℕ); push_cast; linarith
  · refine ⟨0,?_⟩; change w 3+w 0-w 3 = (0 : ℕ); push_cast; linarith
  · refine ⟨a+d,?_⟩; change w 3+w 1-w 0 = (a+d : ℕ); push_cast; linarith
  · refine ⟨d,?_⟩; change w 3+w 2-w 1 = (d : ℕ); push_cast; linarith
  · refine ⟨b,?_⟩; change w 3+w 3-w 2 = (b : ℕ); push_cast; linarith

private theorem genWeight (i : Fin 4) : weight (cyclicFour i) := by
  have E : ∀ (i x y : Fin 4), defect (cyclicFour i) x y =
      (⌊defect (cyclicFour i) x y⌋₊ : ℚ) := by decide +kernel
  exact ⟨by fin_cases i <;> rfl,fun x y => ⟨_,E i x y⟩⟩

private theorem fourCoordinates {w : Fin 4 → ℚ} (h : weight w) :
    ∃ a b c d : ℕ, w 1+w 1-w 2=a ∧ w 3+w 3-w 2=b ∧
                   w 1+w 2-w 3=c ∧ w 2+w 3-w 1=d := by
  obtain ⟨a,ha⟩ := h.2 1 1; obtain ⟨b,hb⟩ := h.2 3 3
  obtain ⟨c,hc⟩ := h.2 1 2; obtain ⟨d,hd⟩ := h.2 2 3
  exact ⟨a,b,c,d,ha,hb,hc,hd⟩

private theorem massLower {w : Fin 4 → ℚ} (h : weight w) (nw : w≠0) : 1 ≤ w 1+w 3 := by
  obtain ⟨a,b,c,d,A,B,C,D⟩ := fourCoordinates h
  by_contra! L
  have h1 : (a+d : ℕ)<1 := by exact_mod_cast (show (a:ℚ)+d<1 by linarith)
  have h2 : (b+c : ℕ)<1 := by exact_mod_cast (show (b:ℚ)+c<1 by linarith)
  have ea : a=0 := by omega
  have eb : b=0 := by omega
  have ec : c=0 := by omega
  have ed : d=0 := by omega
  apply nw; funext i; fin_cases i <;> simp_all <;> linarith [h.1]

private theorem takeOne {w : Fin 4 → ℚ} (h : weight w) (nw : w≠0) :
    ∃ i : Fin 4, weight (w-cyclicFour i) := by
  obtain ⟨a,b,c,d,A,B,C,D⟩ := fourCoordinates h
  have mass := massLower h nw
  have L : 1 ≤ a+d := by exact_mod_cast (show (1:ℚ)≤a+d by linarith)
  have R : 1 ≤ b+c := by exact_mod_cast (show (1:ℚ)≤b+c by linarith)
  have h0 := h.1
  by_cases ha : 0<a <;> by_cases hb : 0<b
  · refine ⟨1,fourWeight _ (by simpa [cyclicFour] using h0) (a-1) (b-1) c d ?_ ?_ ?_ ?_⟩
    all_goals norm_num [cyclicFour,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b)] <;> linarith
  · have hc : 1≤c := by omega
    refine ⟨3,fourWeight _ (by simpa [cyclicFour] using h0) (a-1) b (c-1) d ?_ ?_ ?_ ?_⟩
    all_goals norm_num [cyclicFour,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub hc] <;> linarith
  · have hd : 1≤d := by omega
    refine ⟨0,fourWeight _ (by simpa [cyclicFour] using h0) a (b-1) c (d-1) ?_ ?_ ?_ ?_⟩
    all_goals norm_num [cyclicFour,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Nat.cast_sub (by omega : 1≤b),Nat.cast_sub hd] <;> linarith
  · have hd : 1≤d := by omega
    have hc : 1≤c := by omega
    refine ⟨2,fourWeight _ (by simpa [cyclicFour] using h0) a b (c-1) (d-1) ?_ ?_ ?_ ?_⟩
    all_goals norm_num [cyclicFour,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Nat.cast_sub hc,Nat.cast_sub hd] <;> linarith

private theorem cyclicAtoms (w : Fin 4 → ℚ) : atom w ↔ ∃ i, w=cyclicFour i := by
  constructor
  · intro H
    obtain ⟨i,rem⟩ := takeOne H.1 H.2.1
    rcases H.2.2 _ _ (genWeight i) rem (by abel) with e|e
    · have h : ∀ i : Fin 4, cyclicFour i 1≠0 := by decide +kernel
      exact False.elim (h i (congrFun e 1))
    · exact ⟨i,sub_eq_zero.mp e⟩
  · rintro ⟨i,rfl⟩
    have h : ∀ i : Fin 4, cyclicFour i 1≠0 := by decide +kernel
    refine ⟨genWeight i,fun e => h i (congrFun e 1),?_⟩
    intro u v hu hv eq
    by_contra! H
    have A := massLower hu H.1; have B := massLower hv H.2
    have E := congrFun eq 1; have F := congrFun eq 3
    have V : ∀ i : Fin 4, cyclicFour i 1+cyclicFour i 3=1 := by decide +kernel
    change u 1+v 1=_ at E; change u 3+v 3=_ at F
    linarith [V i]

end GroupDual

open OMA.S_mo_30359 GroupDual in
theorem OMA.solution : type_of% @OMA.S_mo_30359.main := by
  refine ⟨?_,fun G _ _ w hw nw => extremals w hw nw,cyclicAtoms⟩
  intro G _ _ b
  refine ⟨⟨?_,?_⟩,boundedAtom b⟩
  · intro h
    exact ⟨recover b,recRep b h,fun w hw => repRec hw.2⟩
  · rintro ⟨w,hw,_⟩
    exact repCoc hw.1 hw.2
