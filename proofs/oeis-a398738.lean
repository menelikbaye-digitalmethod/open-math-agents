import OMAStatements.S_oeis_a398738

/-!
# Infinitely many breaks of the quadratic runs of OEIS A398738

Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.
Alper Ferudun proposed the conjecture and proved a positive-slope run-ending criterion
in OEIS A398738, Additional comments §4, https://oeis.org/A398738/a398738_3.txt .

The construction is well-defined because all sufficiently tall points are admissible.
A crossing of an earlier point by the prolongations of successive secants forces a
quadratic run to end, including when its initial slope is nonpositive. A circle through
the fifth and sixth graph points ensures strict increase at any sufficiently high point.
A finite search on eleven increasing points then gives a uniform linear lower bound.

If a quadratic tail were permanent, let e be the last index outside it. Its first
secant must support the whole prefix. For arbitrarily large n with n-e prime,
lowering the height by n-e avoids each line through two earlier points. It also
avoids every prior circumcircle: secants of a triple with large second index
are strictly ordered, while fixed pairs are handled by the monic circle equation.
The lower point is positive and contradicts the minimum in the greedy definition.
-/


namespace Parabola398738
open OMA.S_oeis_a398738 Filter
open scoped Filter
private theorem line_tail (p q : ℤ × ℤ) (x : ℤ) (h : p.1 < q.1) :
    ∀ᶠ k : ℕ in atTop, orient p q (x,k) ≠ 0 := by
  let b := orient p q (x,0)
  have eqn (k : ℕ) : orient p q (x,k) = (q.1-p.1)*(k:ℤ)+b := by
    dsimp [orient,b]
    ring
  filter_upwards [eventually_gt_atTop b.natAbs] with k hk
  have hkb : (b.natAbs:ℤ) < k := by exact_mod_cast hk
  have hbk : -b ≤ (b.natAbs:ℤ) := by simpa using (Int.le_natAbs (a := -b))
  rw [eqn]
  have hm := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ q.1-p.1 by omega) (show 0 ≤ (k:ℤ) by positivity)
  omega

private theorem incirc_poly (p q r : ℤ × ℤ) (x k : ℤ) :
    incirc p q r (x,k) = -orient p q r*k^2 +
      (incirc p q r (x,1)-incirc p q r (x,0)+orient p q r)*k + incirc p q r (x,0) := by
  simp [incirc,orient,Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private theorem circle_tail (p q r : ℤ × ℤ) (x : ℤ) (h : orient p q r ≠ 0) :
    ∀ᶠ k : ℕ in atTop, orient p q r * incirc p q r (x,k) < 0 := by
  let a := orient p q r
  let b := a*(incirc p q r (x,1)-incirc p q r (x,0)+a)
  let c := a*incirc p q r (x,0)
  have ha : 1 ≤ a^2 := by have := sq_pos_of_ne_zero h; change 0 < a^2 at this; omega
  filter_upwards [eventually_gt_atTop (b.natAbs+c.natAbs+1)] with k hk
  have hb := (Int.le_natAbs (a := b))
  have hc := (Int.le_natAbs (a := c))
  have hk' : (b.natAbs : ℤ) + (c.natAbs : ℤ) + 1 < k := by exact_mod_cast hk
  have hb' : b ≤ (k:ℤ)-1 := by omega
  have hc' : c < (k:ℤ) := by omega
  have h1 := mul_le_mul_of_nonneg_right hb' (show 0 ≤ (k:ℤ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right ha (sq_nonneg (k:ℤ))
  rw [incirc_poly]
  change a * (-a * (k:ℤ)^2 + _ * k + _) < 0
  dsimp only [b,c] at h1 hc'
  nlinarith only [h1,h2,hc']

private def Regular (l : List ℕ) : Prop :=
  ∀ i j m, i < j → j < m → m < l.length → orient (pt l i) (pt l j) (pt l m) ≠ 0

private theorem admissible_tail (l : List ℕ) (hl : Regular l) :
    ∀ᶠ k : ℕ in atTop, Admissible l k := by
  have lines (i j : Fin l.length) :
      ∀ᶠ k : ℕ in atTop, i < j → orient (pt l i) (pt l j) ((l.length+1:ℕ),k) ≠ 0 := by
    by_cases hij : i < j
    · apply (line_tail _ _ _ ?_).mono (fun _ hk _ => hk)
      simp only [pt, Nat.cast_add, Nat.cast_one, add_lt_add_iff_right, Nat.cast_lt]
      exact hij
    · exact .of_forall (by simp [hij])
  have circles (i j m : Fin l.length) :
      ∀ᶠ k : ℕ in atTop, i < j → j < m →
        orient (pt l i) (pt l j) (pt l m) * incirc (pt l i) (pt l j) (pt l m) ((l.length+1:ℕ),k) < 0 := by
    by_cases hij : i < j
    · by_cases hjm : j < m
      · exact (circle_tail _ _ _ _ (hl _ _ _ hij hjm m.isLt)).mono (fun _ hk _ _ => hk)
      · exact .of_forall (by simp [hjm])
    · exact .of_forall (by simp [hij])
  have h₁ := eventually_all.2 (fun i => eventually_all.2 (lines i))
  have h₂ := eventually_all.2 (fun i => eventually_all.2 (fun j => eventually_all.2 (circles i j)))
  filter_upwards [h₁,h₂] with k hL hC
  exact ⟨fun i j hij hj => hL ⟨i,by omega⟩ ⟨j,hj⟩ hij,
    fun i j m hij hjm hm => hC ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨m,hm⟩ hij hjm⟩

private noncomputable def nextK (l : List ℕ) := sInf {k : ℕ | 1 ≤ k ∧ Admissible l k}

private theorem nextK_spec (l : List ℕ) (hl : Regular l) : 1 ≤ nextK l ∧ Admissible l (nextK l) := by
  apply Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ Admissible l k})
  exact ((eventually_ge_atTop 1).and (admissible_tail l hl)).exists

private theorem pt_old (l : List ℕ) (k i : ℕ) (h : i < l.length) :
    pt (l++[k]) i = pt l i := by simp only [pt,List.getD_append _ _ _ _ h]

private theorem pt_new (l : List ℕ) (k : ℕ) :
    pt (l++[k]) l.length = (↑(l.length+1:ℕ),(k:ℤ)) := by
  simp [pt]

private theorem append_regular {l : List ℕ} {k : ℕ} (hl : Regular l)
    (hk : Admissible l k) : Regular (l++[k]) := by
  intro i j m hij hjm hm
  simp only [List.length_append,List.length_singleton] at hm
  have hj : j < l.length := by omega
  rw [pt_old _ _ _ (by omega), pt_old _ _ _ hj]
  rcases lt_or_ge m l.length with hm'|hm'
  · rw [pt_old _ _ _ hm']; exact hl _ _ _ hij hjm hm'
  · obtain rfl : m = l.length := by omega
    rw [pt_new]; exact hk.1 i j hij hj

private theorem tab_regular (N : ℕ) : Regular (tab N) := by
  induction N with
  | zero => intro i j m _ _ hm; simp [tab] at hm
  | succ N ih => exact append_regular ih (nextK_spec _ ih).2

@[simp] theorem tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab,ih]

private theorem a_next (n : ℕ) : a (n+1) = nextK (tab n) := by
  simp [a,tab,nextK]

private theorem stable (n i : ℕ) (h : i < n) :
    (tab n).getD i 0 = a (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_ge i n with h'|h'
    · rw [tab,List.getD_append _ _ _ _ (by simpa using h')]; exact ih h'
    · obtain rfl : i=n := by omega
      simp [a]

noncomputable def P (i : ℕ) : ℤ × ℤ := ((i:ℤ),(a i:ℤ))

private theorem pt_agrees {n i : ℕ} (h : i<n) : pt (tab n) i = P (i+1) := by
  simp only [pt,P,stable n i h]

theorem positive (i : ℕ) : 1 ≤ a (i+1) := by
  rw [a_next]; exact (nextK_spec _ (tab_regular _)).1

theorem noncollinear {i j n : ℕ} (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j<n) :
    orient (P i) (P j) (P n) ≠ 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have hk := (nextK_spec _ (tab_regular n)).2.1 i j (by omega) (by simpa using (show j<n by omega))
  rw [pt_agrees (by omega),pt_agrees (by omega),tab_length,← a_next] at hk
  exact hk

theorem outside {i j m n : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjm : j < m) (hmn : m < n) :
    orient (P i) (P j) (P m) * incirc (P i) (P j) (P m) (P n) < 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have hk := (nextK_spec _ (tab_regular n)).2.2 i j m (by omega) (by omega)
    (by simpa using (show m < n by omega))
  rw [pt_agrees (by omega),pt_agrees (by omega),pt_agrees (by omega),tab_length,← a_next] at hk
  exact hk

theorem least_height {N k : ℕ} (hk : 1 ≤ k)
    (line : ∀ i j, 1 ≤ i → i < j → j ≤ N →
        orient (P i) (P j) ((N:ℤ)+1,k) ≠ 0)
    (circle : ∀ i j m, 1 ≤ i → i < j → j < m → m ≤ N →
        orient (P i) (P j) (P m)*incirc (P i) (P j) (P m) ((N:ℤ)+1,k) < 0) :
    a (N+1) ≤ k := by
  rw [a_next]
  apply Nat.sInf_le (s := {v : ℕ | 1 ≤ v ∧ Admissible (tab N) v})
  refine ⟨hk,?_,?_⟩
  · intro i j hij hj
    rw [tab_length] at hj
    rw [pt_agrees (by omega),pt_agrees hj,tab_length,Nat.cast_add,Nat.cast_one]
    exact line _ _ (by omega) (by omega) (by omega)
  · intro i j m hij hjm hm
    rw [tab_length] at hm
    rw [pt_agrees (by omega),pt_agrees (by omega),pt_agrees hm,tab_length,Nat.cast_add,Nat.cast_one]
    exact circle _ _ _ (by omega) (by omega) (by omega) (by omega)


def crossingPower (h v R : ℤ) : ℤ :=
  h*(h+1)*(1+v^2) - 2*h*v*R + R^2 - (2*v^2+4*v+3)*R

theorem crossing_orient (x y h v R : ℤ) :
    orient (x-h,y-h*v+R) (x,y) (x+1,y+v) = R := by
  simp [orient]
  ring

theorem crossing_incircle (x y h v R : ℤ) :
    incirc (x-h,y-h*v+R) (x,y) (x+1,y+v) (x+2,y+2*v+1) = crossingPower h v R := by
  simp [incirc,crossingPower,Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

theorem crossing_nonnegative {h v R : ℤ} (hR : 1 ≤ R) (hh : R < h)
    (exc : ¬ (v=1 ∧ h=R+1 ∧ (R=2 ∨ R=3))) : 0 ≤ crossingPower h v R := by
  let t := h-R-1
  have ht : 0 ≤ t := by dsimp [t]; omega
  have hR' : 0 ≤ R-1 := by omega
  by_cases hv : 2 ≤ v
  · let w := v-2
    have hw : 0 ≤ w := by dsimp [w]; omega
    have eqn : crossingPower h v R =
        2*(R-2)^2+2+(6*R+15)*t+5*t^2
        +(2*R*(R-1)+8+(6*R+12)*t+4*t^2)*w
        +(R^2+R+2+(2*R+3)*t+t^2)*w^2 := by dsimp [crossingPower,w,t]; ring
    rw [eqn]
    positivity
  by_cases hv' : v=1
  · subst v
    have eqn : crossingPower h 1 R = (R-1)*(R-4) + (2*R+6)*t + 2*t^2 := by
      dsimp [crossingPower,t]; ring
    rw [eqn]
    by_cases hr4 : 4 ≤ R
    · have : 0 ≤ R-4 := by omega
      positivity
    by_cases hr1 : R=1
    · subst R
      simp
      positivity
    have hR23 : R=2 ∨ R=3 := by omega
    have ht1 : 1 ≤ t := by dsimp [t]; omega
    rcases hR23 with rfl|rfl <;> nlinarith [sq_nonneg t]
  · have hv0 : v ≤ 0 := by omega
    have hw : 0 ≤ -v := by omega
    have eqn : crossingPower h v R =
          (2*R^2+2+(2*R+3)*t+t^2)
          + (2*h+4)*R*(-v) + (R^2+R+2+(2*R+3)*t+t^2)*v^2 := by
      dsimp [crossingPower,t]; ring
    rw [eqn]
    have : 0 ≤ h := by omega
    positivity


noncomputable def z (n : ℕ) : ℤ := a n
noncomputable def slope (n : ℕ) : ℤ := z (n+1) - z n
noncomputable def gap (e n : ℕ) : ℤ := z e - z n + ((n:ℤ)-e)*slope n

private theorem gap_step (e n : ℕ) (h : slope (n+1) = slope n + 1) :
    gap e (n+1) = gap e n + ((n:ℤ)+1-e) := by
  simp only [gap,h,Nat.cast_add,Nat.cast_one]
  unfold slope
  ring

private theorem crossing_excluded {e j : ℕ} (he : 1 ≤ e) (hej : e < j)
    (hprev : slope (j+1) = slope j + 1) (hnext : slope (j+2) = slope (j+1) + 1)
    (hneg : gap e j < 0) : gap e (j+1) < 0 := by
  let x : ℤ := j+1
  let y := z (j+1)
  let v := slope (j+1)
  let h : ℤ := x-e
  let R := gap e (j+1)
  have step := gap_step e j hprev
  have hRh : R < h := by dsimp [R,h,x]; omega
  have E : P e = (x-h,y-h*v+R) := by
    ext <;> simp [P,h,x,R,gap,y,v,z]
  have Q : P (j+1) = (x,y) := by simp [P,x,y,z]
  have U : P (j+2) = (x+1,y+v) := by simp [P,x,y,v,slope,z,Nat.cast_add]; ring
  have D : P (j+3) = (x+2,y+2*v+1) := by
    apply Prod.ext
    · simp [P,x]; ring
    · change z (j+3) = z (j+1)+2*slope (j+1)+1
      dsimp [slope] at hnext ⊢
      linarith
  have A : P j = (x-1,y-v+1) := by
    apply Prod.ext
    · simp [P,x]
    · change z j = z (j+1) - slope (j+1) + 1
      dsimp [slope] at hprev ⊢
      linarith
  change R < 0
  by_contra! hR
  by_cases h0 : R = 0
  · have hn := noncollinear he (show e < j+1 by omega) (show j+1 < j+2 by omega)
    rw [E,Q,U,crossing_orient,h0] at hn
    contradiction
  have hR1 : 1 ≤ R := by omega
  by_cases exc : v=1 ∧ h=R+1 ∧ (R=2 ∨ R=3)
  · obtain ⟨hv,hh,hr|hr⟩ := exc
    · have hn := noncollinear he hej (show j < j+2 by omega)
      rw [E,A,U,hh,hv,hr] at hn
      apply hn
      dsimp [orient]
      ring
    · have hn := outside he hej (show j < j+2 by omega) (show j+2 < j+3 by omega)
      rw [E,A,U,D,hh,hv,hr] at hn
      simp [orient,incirc,Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hn
      ring_nf at hn
      omega
  · have hn := outside he (show e < j+1 by omega) (show j+1 < j+2 by omega) (show j+2 < j+3 by omega)
    rw [E,Q,U,D,crossing_orient,crossing_incircle] at hn
    exact (not_lt_of_ge (mul_nonneg (by omega : 0 ≤ R) (crossing_nonnegative hR1 hRh exc))) hn

/-- If an earlier point is below the secant at s, even a falling or horizontal
initial secant cannot begin a permanent run of unit second differences. -/
theorem run_must_break {e s : ℕ} (he : 1 ≤ e) (hes : e < s) (hbelow : gap e s < 0) :
    ∃ j ≥ s, slope (j+1) ≠ slope j + 1 := by
  by_contra! hall
  have extend (t : ℕ) : gap e (s+t) < 0 ∧ gap e s + (t:ℤ) ≤ gap e (s+t) := by
    induction t with
    | zero => simp [hbelow]
    | succ t ih =>
      have h1 := hall (s+t) (by omega)
      have h2 := hall (s+t+1) (by omega)
      have hneg := crossing_excluded he (show e < s+t by omega) h1 h2 ih.1
      have hg := gap_step e (s+t) h1
      refine ⟨hneg,?_⟩
      change gap e s + ((t+1:ℕ):ℤ) ≤ gap e (s+t+1)
      rw [Nat.cast_add,Nat.cast_one]
      rw [Nat.cast_add] at hg
      omega
  obtain ⟨t,ht⟩ := exists_nat_gt (-gap e s)
  have hb := extend t
  omega

end Parabola398738

namespace Parabola398738
open OMA.S_oeis_a398738

private def bounded (l : List ℕ) (k : ℕ) : Prop :=
    (∀ i j : Fin l.length, i < j → orient (pt l i) (pt l j) ((l.length+1:ℕ),k) ≠ 0) ∧
    ∀ i j m : Fin l.length, i < j → j < m →
      orient (pt l i) (pt l j) (pt l m) * incirc (pt l i) (pt l j) (pt l m) ((l.length+1:ℕ),k) < 0
private instance (l : List ℕ) (k : ℕ) : Decidable (bounded l k) := by unfold bounded; infer_instance

private theorem admissible_iff (l : List ℕ) (k : ℕ) : Admissible l k ↔ bounded l k := by
  constructor
  · intro h
    exact ⟨fun i j hij => h.1 _ _ hij j.isLt, fun i j m hij hjm => h.2 _ _ _ hij hjm m.isLt⟩
  · intro h
    exact ⟨fun i j hij hj => h.1 ⟨i,by omega⟩ ⟨j,hj⟩ hij,
      fun i j m hij hjm hm => h.2 ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨m,hm⟩ hij hjm⟩

private theorem certify (l : List ℕ) (k : ℕ)
    (h : 1 ≤ k ∧ bounded l k) (hm : ∀ t : Fin k, ¬ (1 ≤ t.val ∧ bounded l t.val)) :
    sInf {v : ℕ | 1 ≤ v ∧ Admissible l v} = k := by
  let s := {v : ℕ | 1 ≤ v ∧ Admissible l v}
  have hk : k ∈ s := ⟨h.1, (admissible_iff _ _).2 h.2⟩
  apply le_antisymm (Nat.sInf_le hk)
  by_contra! hlt
  have hs : sInf s ∈ s := Nat.sInf_mem ⟨k,hk⟩
  exact hm ⟨_,hlt⟩ ⟨hs.1,(admissible_iff _ _).1 hs.2⟩

private theorem tab0 : tab 0 = [] := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab1 : tab 1 = [1] := by
  rw [tab,tab0,certify _ 1 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab2 : tab 2 = [1, 1] := by
  rw [tab,tab1,certify _ 1 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab3 : tab 3 = [1, 1, 2] := by
  rw [tab,tab2,certify _ 2 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab4 : tab 4 = [1, 1, 2, 2] := by
  rw [tab,tab3,certify _ 2 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab5 : tab 5 = [1, 1, 2, 2, 6] := by
  rw [tab,tab4,certify _ 6 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab6 : tab 6 = [1, 1, 2, 2, 6, 4] := by
  rw [tab,tab5,certify _ 4 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab7 : tab 7 = [1, 1, 2, 2, 6, 4, 41] := by
  rw [tab,tab6,certify _ 41 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab8 : tab 8 = [1, 1, 2, 2, 6, 4, 41, 43] := by
  rw [tab,tab7,certify _ 43 (by decide) (by decide)]
  rfl
theorem finite_run_break : slope 7 ≠ slope 6 + 1 := by
  unfold slope z a
  norm_num [tab6,tab7,tab8,List.getD]

end Parabola398738
namespace Parabola398738
open OMA.S_oeis_a398738
theorem initial_height : z 1 = 1 := by norm_num [z,a,tab1,List.getD]
end Parabola398738
namespace Parabola398738
open OMA.S_oeis_a398738
theorem z_prefix : [z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8] = [0,1,1,2,2,6,4,41,43] := by
  norm_num [z,a,tab0,tab1,tab2,tab3,tab4,tab5,tab6,tab7,tab8,List.getD]
end Parabola398738
namespace Parabola398738
open OMA.S_oeis_a398738
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab9 : tab 9 = [1, 1, 2, 2, 6, 4, 41, 43, 46] := by
  rw [tab,tab8,certify _ 46 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab10 : tab 10 = [1, 1, 2, 2, 6, 4, 41, 43, 46, 50] := by
  rw [tab,tab9,certify _ 50 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab11 : tab 11 = [1, 1, 2, 2, 6, 4, 41, 43, 46, 50, 55] := by
  rw [tab,tab10,certify _ 55 (by decide) (by decide)]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem tab12 : tab 12 = [1, 1, 2, 2, 6, 4, 41, 43, 46, 50, 55, 62] := by
  rw [tab,tab11,certify _ 62 (by decide) (by decide)]
  rfl
theorem start_heights : z 7=41 ∧ z 8=43 ∧ z 9=46 ∧ z 10=50 ∧ z 11=55 ∧ z 12=62 := by
  norm_num [z,a,tab7,tab8,tab9,tab10,tab11,tab12,List.getD]
end Parabola398738

namespace Parabola398738

noncomputable def secantSlope (i j : ℕ) : ℚ :=
  ((z j : ℚ) - z i) / ((j : ℚ) - i)

private theorem slope_identity (b c : ℤ) {i j : ℕ} (hij : i < j)
    (hj : 2*z j=(j:ℤ)^2+b*j+c) :
    ((j:ℚ)-i) * (2*secantSlope i j-((i:ℚ)+j+b)) =
      -((2*z i - ((i:ℤ)^2+b*i+c) : ℤ):ℚ) := by
  have hd : (j:ℚ)-i ≠ 0 := by
    have : (i:ℚ) < j := by exact_mod_cast hij
    linarith
  have hq : 2*(z j:ℚ)=(j:ℚ)^2+(b:ℚ)*j+c := by exact_mod_cast hj
  push_cast
  unfold secantSlope
  field_simp [hd]
  nlinarith only [hq]

private theorem monotone_of_secant {C : ℤ} {i j : ℕ} (hC : 0≤C) (hij : i<j)
    (h : (C:ℚ) ≤ secantSlope i j) : z i ≤ z j := by
  have hd : 0 < (j:ℚ)-i := by
    have : (i:ℚ) < j := by exact_mod_cast hij
    linarith
  have hq := (le_div_iff₀ hd).mp h
  have hCq : 0 ≤ (C:ℚ) := by exact_mod_cast hC
  have : (z i:ℚ) ≤ z j := by linarith [mul_nonneg hCq hd.le]
  exact_mod_cast this

/-- Far along a quadratic tail, both secants have slope at least any prescribed
nonnegative constant, and the second strictly exceeds the first. The first
point may belong to the exceptional prefix: its height error contributes at
most one to twice the slope once the second point is sufficiently far away. -/
theorem late_secant_slopes {s : ℕ} {b c C : ℤ}
    (tail : ∀ n ≥ s, 2*z n=(n:ℤ)^2+b*n+c) (hC : 0 ≤ C) :
    ∃ J, ∀ i j k N : ℕ, J ≤ j → i < j → j < k → k ≤ N →
      (C:ℚ) ≤ secantSlope i j ∧ secantSlope i j < secantSlope j k ∧
      z i ≤ z j ∧ z j ≤ z k ∧ z k ≤ z N := by
  let err (i : ℕ) : ℤ := 2*z i - ((i:ℤ)^2+b*i+c)
  let H := ∑ i ∈ Finset.range s, (err i).natAbs
  have herr {i : ℕ} (hi : i < s) : (err i).natAbs ≤ H := by
    exact Finset.single_le_sum (f := fun n => (err n).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  let J := s + H + (2*C-b+1).natAbs
  have hJs : s ≤ J := by dsimp [J]; omega
  have hJb : 2*C-b+1 ≤ (J:ℤ) := by
    have ha := (Int.le_natAbs (a := 2*C-b+1))
    dsimp only [J]
    rw [Nat.cast_add, Nat.cast_add]
    omega
  have approx {i j : ℕ} (hj : J ≤ j) (hij : i < j) :
      (i:ℚ)+j+b-1 ≤ 2*secantSlope i j ∧
      2*secantSlope i j ≤ (i:ℚ)+j+b+1 := by
    have hd : 0 < (j:ℚ)-i := by
      have : (i:ℚ) < j := by exact_mod_cast hij
      linarith
    have he : (err i).natAbs ≤ j-i := by
      by_cases hi : s ≤ i
      · simp [err,tail i hi]
      · have hi' : i<s := by omega
        have := herr hi'
        dsimp [J] at hj
        omega
    have hu := (Int.le_natAbs (a := err i))
    have hl : -err i ≤ ((err i).natAbs:ℤ) := by simpa using (Int.le_natAbs (a := -err i))
    have hz : ((err i).natAbs:ℤ) ≤ (j:ℤ)-i := by
      rw [← Int.ofNat_sub (show i ≤ j by omega)]
      exact_mod_cast he
    have huq : (err i:ℚ) ≤ (j:ℚ)-i := by exact_mod_cast (le_trans hu hz)
    have hlq : -(err i:ℚ) ≤ (j:ℚ)-i := by exact_mod_cast (le_trans hl hz)
    have hid := slope_identity b c hij (tail j (hJs.trans hj))
    change _ = -(err i:ℚ) at hid
    constructor
    · have hlow : ((j:ℚ)-i)*(-1) ≤ ((j:ℚ)-i)*(2*secantSlope i j-((i:ℚ)+j+b)) := by linarith only [huq,hid]
      have := le_of_mul_le_mul_left hlow hd
      linarith
    · have hhigh : ((j:ℚ)-i)*(2*secantSlope i j-((i:ℚ)+j+b)) ≤ ((j:ℚ)-i)*1 := by linarith only [hlq,hid]
      have := le_of_mul_le_mul_left hhigh hd
      linarith
  have lower {i j : ℕ} (hj : J≤j) (hij : i<j) : (C:ℚ) ≤ secantSlope i j := by
    have ha := (approx hj hij).1
    have hq : 2*(C:ℚ)-b+1 ≤ (j:ℚ) := by exact_mod_cast (show 2*C-b+1≤(j:ℤ) by omega)
    have hi : (0:ℚ) ≤ i := Nat.cast_nonneg _
    linarith
  refine ⟨J,fun i j k N hj hij hjk hkN => ?_⟩
  have hl := lower hj hij
  have hJk : J ≤ k := by omega
  have heq := slope_identity b c hjk (tail k (by omega))
  rw [tail j (by omega), sub_self] at heq
  simp only [Int.cast_zero,neg_zero,mul_eq_zero] at heq
  have hkj : (k:ℚ)-j ≠ 0 := by
    have : (j:ℚ) < k := by exact_mod_cast hjk
    linarith
  have h23 := heq.resolve_left hkj
  have hgap : (i:ℚ)+1 < k := by exact_mod_cast (show i+1<k by omega)
  refine ⟨hl,?_,monotone_of_secant hC hij hl,monotone_of_secant hC hjk (lower hJk hjk),?_⟩
  · have := (approx hj hij).2
    linarith
  · rcases hkN.eq_or_lt with rfl|hlt
    · rfl
    · exact monotone_of_secant hC hlt (lower (by omega) hlt)

end Parabola398738

namespace Parabola398738
open OMA.S_oeis_a398738 Filter

theorem circle_fit {x₁ x₂ x₃ y₁ y₂ y₃ m s : ℚ}
    (h₁ : y₂-y₁=m*(x₂-x₁)) (h₂ : y₃-y₂=s*(x₃-x₂)) (unequal : s≠m) :
    ∃ U D W : ℚ, x₁^2+y₁^2+U*x₁-D*y₁+W=0 ∧ x₂^2+y₂^2+U*x₂-D*y₂+W=0 ∧
      x₃^2+y₃^2+U*x₃-D*y₃+W=0 ∧
      U=m*(D-y₁-y₂)-x₁-x₂ ∧
      (s-m)*(D-y₂-y₃) = x₃-x₁+m*(y₃-y₁) := by
  let R:ℚ := (x₃-x₁+m*(y₃-y₁))/(s-m)
  let D:=y₂+y₃+R
  let U:=m*(D-y₁-y₂)-x₁-x₂
  let W:= -(x₁^2+y₁^2+U*x₁-D*y₁)
  have hr : (s-m)*(D-y₂-y₃)=x₃-x₁+m*(y₃-y₁) := by
    dsimp [D,R]; field_simp [sub_ne_zero.mpr unequal]; ring
  have hu : U=m*(D-y₁-y₂)-x₁-x₂ := rfl
  have hu' : U=s*(D-y₂-y₃)-x₂-x₃ := by rw [hu]; linear_combination -hr
  have p₁ : x₁^2+y₁^2+U*x₁-D*y₁+W=0 := by dsimp [W]; ring
  have p₂ : x₂^2+y₂^2+U*x₂-D*y₂+W=0 := by
    linear_combination p₁ + (y₂+y₁-D)*h₁+(x₂-x₁)*hu
  have p₃ : x₃^2+y₃^2+U*x₃-D*y₃+W=0 := by
    linear_combination p₂+(y₃+y₂-D)*h₂+(x₃-x₂)*hu'
  exact ⟨U,D,W,p₁,p₂,p₃,hu,hr⟩

theorem circle_det_eq (p q r x : ℤ × ℤ) (U D W : ℚ)
    (hp : (p.1:ℚ)^2+(p.2:ℚ)^2+U*p.1-D*p.2+W=0)
    (hq : (q.1:ℚ)^2+(q.2:ℚ)^2+U*q.1-D*q.2+W=0)
    (hr : (r.1:ℚ)^2+(r.2:ℚ)^2+U*r.1-D*r.2+W=0) :
    (incirc p q r x : ℚ) = -(orient p q r : ℚ)*((x.1:ℚ)^2+(x.2:ℚ)^2+U*x.1-D*x.2+W) := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩; rcases r with ⟨e,f⟩; rcases x with ⟨g,h⟩
  simp [incirc,orient,Matrix.det_fin_three] at *
  linear_combination
    (((c:ℚ)-g)*(f-h)-((d:ℚ)-h)*(e-g))*hp +
    (((b:ℚ)-h)*(e-g)-((a:ℚ)-g)*(f-h))*hq +
    (((a:ℚ)-g)*(d-h)-((b:ℚ)-h)*(c-g))*hr

theorem circle_move {p q r : ℤ×ℤ} {X Y C : ℤ} {U D W : ℚ}
    (hn : orient p q r ≠ 0)
    (old : orient p q r * incirc p q r (X,Y)   ≤   0)
    (hp : (p.1:ℚ)^2+(p.2:ℚ)^2+U*p.1-D*p.2+W=0)
    (hq : (q.1:ℚ)^2+(q.2:ℚ)^2+U*q.1-D*q.2+W=0)
    (hr : (r.1:ℚ)^2+(r.2:ℚ)^2+U*r.1-D*r.2+W=0)
    (dir : 0   ≤   2*(X:ℚ)+U+(C:ℚ)*(2*Y-D)) :
    orient p q r * incirc p q r (X+1,Y+C) < 0 := by
  have o : (orient p q r:ℚ)≠0 := by exact_mod_cast hn
  have w : (orient p q r:ℚ)*(incirc p q r (X,Y):ℚ)  ≤  0 := by exact_mod_cast old
  rw [circle_det_eq p q r _ U D W hp hq hr] at w
  dsimp only at w
  have sq : 0<(orient p q r:ℚ)^2 := sq_pos_of_ne_zero o
  have ly : 0  ≤  (X:ℚ)^2+(Y:ℚ)^2+U*X-D*Y+W := by
    by_contra! hh
    have := mul_neg_of_pos_of_neg sq hh
    linarith [show (orient p q r:ℚ)*(-(orient p q r:ℚ)*((X:ℚ)^2+(Y:ℚ)^2+U*X-D*Y+W)) =
      -(orient p q r:ℚ)^2*((X:ℚ)^2+(Y:ℚ)^2+U*X-D*Y+W) by ring]
  have ny : 0<((X:ℚ)+1)^2+((Y:ℚ)+C)^2+U*(X+1)-D*(Y+C)+W := by
    nlinarith [sq_nonneg (C:ℚ)]
  have h : (orient p q r:ℚ)*(incirc p q r (X+1,Y+C):ℚ)<0 := by
    rw [circle_det_eq p q r _ U D W hp hq hr]
    dsimp only
    push_cast
    have ht:=mul_pos sq ny
    nlinarith only [ht]
  exact_mod_cast h

theorem circle_convex_derivative {x₁ x₂ x₃ y₁ y₂ y₃ X Y C U D m s : ℚ}
    (xx : x₁  ≤  x₂) (xxx : x₂  ≤  x₃) (lx : x₃  ≤  X)
    (yy : y₁  ≤  y₂) (yyy : y₂  ≤  y₃) (ly : y₃  ≤  Y)
    (hc : 0  ≤  C) (cm : C  ≤  m) (ms : m<s)
    (hu : U=m*(D-y₁-y₂)-x₁-x₂) (hd : (s-m)*(D-y₂-y₃)=x₃-x₁+m*(y₃-y₁)) :
    0   ≤   2*X+U+C*(2*Y-D) := by
  have mm : 0  ≤  m := hc.trans cm
  have hR : 0  ≤  D-y₂-y₃ := by
    by_contra! bad
    have neg := mul_neg_of_pos_of_neg (by linarith : 0<s-m) bad
    nlinarith [mul_nonneg mm (by linarith : 0  ≤  y₃-y₁)]
  rw [hu]
  nlinarith [mul_nonneg (by linarith : 0  ≤  m-C) hR,
    mul_nonneg mm (by linarith : 0  ≤  y₃-y₁), mul_nonneg hc (by linarith : 0  ≤  2*Y-y₂-y₃)]

theorem project_secant {i j : ℕ} (h : i<j) :
    (z j:ℚ)-z i=secantSlope i j*((j:ℚ)-i) := by
  have hq : (i:ℚ)<j := by exact_mod_cast h
  unfold secantSlope
  field_simp [sub_ne_zero.mpr hq.ne']

theorem geometry_of_ne {i j k : ℕ} (ij : i<j) (jk : j<k)
    (hne : secantSlope j k ≠ secantSlope i j) :
    ∃ U D W : ℚ,
      (i:ℚ)^2+(z i:ℚ)^2+U*i-D*z i+W=0 ∧ (j:ℚ)^2+(z j:ℚ)^2+U*j-D*z j+W=0 ∧
      (k:ℚ)^2+(z k:ℚ)^2+U*k-D*z k+W=0 ∧
      U=secantSlope i j*(D-z i-z j)-i-j ∧
      (secantSlope j k-secantSlope i j)*(D-z j-z k)=(k:ℚ)-i+secantSlope i j*(z k-z i) :=
  circle_fit (project_secant ij) (project_secant jk) hne

theorem incirc_previous {i j k N : ℕ} (hi : 1 ≤ i) (ij : i<j) (jk : j<k) (kn : k ≤ N) :
    orient (P i) (P j) (P k) * incirc (P i) (P j) (P k) ((N:ℤ),z N)  ≤  0 := by
  rcases kn.eq_or_lt with rfl|hk
  · simp [incirc,P,z,Matrix.det_fin_three]
  · exact (outside hi ij jk hk).le

theorem move_from_coefficients {i j k N : ℕ} {c : ℤ} (hi : 1 ≤ i) (ij : i<j) (jk : j<k)
    (kn : k ≤ N) {U D W : ℚ}
    (hp : (i:ℚ)^2+(z i:ℚ)^2+U*i-D*z i+W=0) (hq : (j:ℚ)^2+(z j:ℚ)^2+U*j-D*z j+W=0)
    (hr : (k:ℚ)^2+(z k:ℚ)^2+U*k-D*z k+W=0)
    (dir : 0 ≤ 2*(N:ℚ)+U+(c:ℚ)*(2*z N-D)) :
    orient (P i) (P j) (P k)*incirc (P i) (P j) (P k) ((N:ℤ)+1,z N+c)<0 := by
  apply circle_move (noncollinear hi ij jk) (incirc_previous hi ij jk kn) (U:=U) (D:=D) (W:=W)
  all_goals simpa [P,z] using (by assumption)

theorem circle_convex_slice {i j k N : ℕ} {c : ℤ} (hi : 1 ≤ i) (ij : i<j) (jk : j<k) (kn : k ≤ N)
    (hc : 0 ≤ c) (hm : (c:ℚ) ≤ secantSlope i j) (hs : secantSlope i j<secantSlope j k)
    (hij : z i ≤ z j) (hjk : z j ≤ z k) (hkn : z k ≤ z N) :
    orient (P i) (P j) (P k)*incirc (P i) (P j) (P k) ((N:ℤ)+1,z N+c)<0 := by
  obtain ⟨U,D,W,h₁,h₂,h₃,hu,hd⟩:=geometry_of_ne ij jk hs.ne'
  apply move_from_coefficients hi ij jk kn h₁ h₂ h₃
  exact circle_convex_derivative (by exact_mod_cast ij.le) (by exact_mod_cast jk.le)
    (by exact_mod_cast kn) (by exact_mod_cast hij) (by exact_mod_cast hjk) (by exact_mod_cast hkn)
    (by exact_mod_cast hc) hm hs hu hd

end Parabola398738

namespace Parabola398738
open OMA.S_oeis_a398738 Filter
open scoped Filter

private theorem positive_horner {a : ℚ} (ha : 0 < a) (b c d e : ℚ) :
    (∀ᶠ k : ℕ in atTop, 0 < (a*k+b)*k+c) ∧
    (∀ᶠ k : ℕ in atTop, 0 < (((a*k+b)*k+c)*k+d)*k+e) := by
  have nt : Tendsto (fun k : ℕ => (k:ℚ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lift (f : ℕ→ℚ) (hf : Tendsto f atTop atTop) (v : ℚ) :
      Tendsto (fun k : ℕ => f k*k+v) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hf.atTop_mul_atTop₀ nt)
  have t₁ : Tendsto (fun k : ℕ => a*k+b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_const_mul_atTop_of_pos ha).mpr nt)
  have t₂ := lift _ t₁ c
  have t₄ := lift _ (lift _ t₂ d) e
  exact ⟨t₂.eventually (eventually_gt_atTop 0),t₄.eventually (eventually_gt_atTop 0)⟩

theorem fixed_pair_polynomials (x₁ x₂ y₁ y₂ m C b c : ℚ) (hc : 0 < m+C) :
    ∀ᶠ k : ℕ in atTop, let t:ℚ:=k; let v:=(t^2+b*t+c)/2
      0 < v-y₂-m*(t-x₂) ∧
      0 < (2*t-x₁-x₂+(m+C)*v-m*y₁-C*y₂)*(v-y₂-m*(t-x₂))+
        (m-C)*(t-x₁+m*(v-y₁))*(t-x₂) := by
  let A := (m+C)/2
  let B := 2+(m+C)*b/2
  let E := -x₁-x₂+(m+C)*c/2-m*y₁-C*y₂
  let F := b/2-m
  let G := c/2-y₂+m*x₂
  let H := m/2
  let I := 1+m*b/2
  let J := -x₁+m*(c/2-y₁)
  let W := m-C
  have ha : 0 < A/2 := by dsimp [A]; linarith
  have hquad := (positive_horner (by norm_num : (0:ℚ) < 1/2) F G 0 0).1
  have hquart := (positive_horner ha
    (A*F+B/2+W*H)
    (A*G+B*F+E/2+W*(I-H*x₂))
    (B*G+E*F+W*(J-I*x₂))
    (E*G-W*J*x₂)).2
  filter_upwards [hquad,hquart] with k hq hr
  dsimp only
  constructor
  · convert hq using 1; dsimp [F,G]; ring
  · convert hr using 1; dsimp [A,B,E,F,G,H,I,J,W]; ring

theorem fixed_pair_far {s i j : ℕ} {b c C : ℤ} (hi : 1  ≤  i) (ij : i < j)
    (tail : ∀ n ≥ s, 2*z n=(n:ℤ)^2+b*n+c) (hC : 0 ≤ C)
    (hpos : 0 < secantSlope i j+(C:ℚ)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ N ≥ k,
      orient (P i) (P j) (P k)*incirc (P i) (P j) (P k) ((N:ℤ)+1,z N+C) < 0 := by
  let m:=secantSlope i j
  obtain ⟨J,hJ⟩:=late_secant_slopes tail hC
  have hpoly := fixed_pair_polynomials (i:ℚ) (j:ℚ) (z i) (z j) m C b c hpos
  rw [eventually_atTop] at hpoly
  obtain ⟨K,hK⟩:=hpoly
  refine ⟨max (max K J) (max s (j+1)),?_⟩
  intro k hk N kn
  have kK : K  ≤  k := by omega
  have sk : s  ≤  k := by omega
  have jk : j < k := by omega
  have qjk : 0 < (k:ℚ)-j := sub_pos.mpr (by exact_mod_cast jk)
  have tailk : 2*(z k:ℚ)=(k:ℚ)^2+(b:ℚ)*k+c := by exact_mod_cast tail _ sk
  have zv : ((k:ℚ)^2+(b:ℚ)*k+c)/2=(z k:ℚ) := by linarith
  have h:=hK k kK
  dsimp only at h
  rw [zv] at h
  let t := secantSlope j k
  have qt : t*((k:ℚ)-j)=(z k:ℚ)-z j := (project_secant jk).symm
  have gt : m < t := by
    by_contra! bad
    have w:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) qjk.le
    nlinarith [h.1]
  obtain ⟨U,D,W,wp,wq,wr,hu,hd⟩:=geometry_of_ne ij jk gt.ne'
  apply move_from_coefficients hi ij jk kn wp wq wr
  have denom : 0 < (t-m)*((k:ℚ)-j) := mul_pos (sub_pos.mpr gt) qjk
  have val : ((z k:ℚ)-z j-m*((k:ℚ)-j))=(t-m)*((k:ℚ)-j) := by linear_combination -qt
  have eqn :
      (2*(k:ℚ)+U+(C:ℚ)*(2*z k-D))*((t-m)*((k:ℚ)-j)) =
      (2*(k:ℚ)-i-j+(m+C)*z k-m*z i-(C:ℚ)*z j)*((z k:ℚ)-z j-m*((k:ℚ)-j))+
        (m-C)*((k:ℚ)-i+m*(z k-z i))*((k:ℚ)-j) := by
    rw [val]
    change U=m*(D-z i-z j)-i-j at hu
    change (t-m)*(D-z j-z k)=(k:ℚ)-i+m*(z k-z i) at hd
    linear_combination (t-m)*((k:ℚ)-j)*hu+(m-C)*((k:ℚ)-j)*hd
  have base : 0 < 2*(k:ℚ)+U+(C:ℚ)*(2*z k-D) :=
    pos_of_mul_pos_left (eqn.symm ▸ h.2) denom.le
  have rising : z k  ≤  z N := by
    rcases kn.eq_or_lt with rfl|hlt
    · exact le_rfl
    · exact (hJ 0 k N N (by omega) (by omega) hlt le_rfl).2.2.2.1
  have yd : (z k:ℚ)  ≤  z N := by exact_mod_cast rising
  have xd : (k:ℚ)  ≤  N := by exact_mod_cast kn
  have c0 : (0:ℚ)  ≤  C := by exact_mod_cast hC
  nlinarith [mul_nonneg c0 (sub_nonneg.mpr yd)]

end Parabola398738

namespace Parabola398738
/-- A fixed circle has positive directional derivative along (1,C) sufficiently
far to the right at any nonnegative height, provided C is nonnegative. -/
theorem fixed_direction_eventually (U D C : ℚ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 ≤ 2*(N:ℚ)+U+C*(2*(z N:ℚ)-D) := by
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (C*D-U)
  refine ⟨N₀, fun N hN => ?_⟩
  have hcast : (N₀:ℚ) ≤ N := by exact_mod_cast hN
  have hz : (0:ℚ) ≤ (z N:ℚ) := by unfold z; positivity
  nlinarith only [hcast,hN₀, Nat.cast_nonneg (α := ℚ) N, mul_nonneg hC hz]

theorem separated_secants {i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) :
    secantSlope j k ≠ secantSlope i j := by
  intro h
  have hijq : (j:ℚ)-i ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hij))
  have hjkq : (k:ℚ)-j ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hjk))
  unfold secantSlope at h
  have hq := (div_eq_div_iff hjkq hijq).mp h
  have hz : (z k-z j)*((j:ℤ)-i) = (z j-z i)*((k:ℤ)-j) := by exact_mod_cast hq
  apply noncollinear hi hij hjk
  change ((j:ℤ)-i)*(z k-z i)-(z j-z i)*((k:ℤ)-i)=0
  linear_combination hz

open Filter in
theorem fixed_triples_uniform (J : ℕ) (K : ℕ → ℕ → ℕ) (Q : ℕ → ℕ → ℕ → ℕ → Prop)
    (h : ∀ i < J, ∀ j < J, ∀ k < K i j, ∀ᶠ n in atTop, Q i j k n) :
    ∀ᶠ n in atTop, ∀ i < J, ∀ j < J, ∀ k < K i j, Q i j k n := by
  have hf : ∀ i : Fin J, ∀ j : Fin J, ∀ k : Fin (K i j), ∀ᶠ n in atTop, Q i j k n :=
    fun i j k => h i i.isLt j j.isLt k k.isLt
  have ha := eventually_all.2 (fun i => eventually_all.2 (fun j => eventually_all.2 (hf i j)))
  filter_upwards [ha] with n hn
  exact fun i hi j hj k hk => hn ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩

end Parabola398738

namespace Parabola398738
open OMA.S_oeis_a398738 Filter
open scoped Filter

theorem circle_exclusion {s : ℕ} {b c C : ℤ} (tail : ∀ n ≥ s, 2*z n=(n:ℤ)^2+b*n+c)
    (hC : 0 ≤ C) (lower : ∀ i j : ℕ, 1 ≤ i → i<j → 0 < secantSlope i j+(C:ℚ)) :
    ∀ᶠ N : ℕ in atTop, ∀ i j k : ℕ, 1 ≤ i → i<j → j<k → k ≤ N →
      orient (P i) (P j) (P k)*incirc (P i) (P j) (P k) ((N:ℤ)+1,z N+C)<0 := by
  let Q (i j k N : ℕ) : Prop := 1 ≤ i → i<j → j<k → k ≤ N →
    orient (P i) (P j) (P k)*incirc (P i) (P j) (P k) ((N:ℤ)+1,z N+C)<0
  obtain ⟨J,hJ⟩:=late_secant_slopes tail hC
  have large (i j : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∀ N ≥ k, Q i j k N := by
    by_cases v : 1 ≤ i ∧ i<j
    · obtain ⟨K,hK⟩:=fixed_pair_far v.1 v.2 tail hC (lower _ _ v.1 v.2)
      exact ⟨K,fun k hk N kn _ _ _ _ => hK k hk N kn⟩
    · exact ⟨0,fun _ _ _ _ hi ij _ _ => False.elim (v ⟨hi,ij⟩)⟩
  choose K hK using large
  have finite (i j k : ℕ) : ∀ᶠ N : ℕ in atTop, Q i j k N := by
    by_cases ok : 1 ≤ i ∧ i<j ∧ j<k
    · obtain ⟨hi,ij,jk⟩:=ok
      obtain ⟨U,D,W,wp,wq,wr,_,_⟩:=geometry_of_ne ij jk (separated_secants hi ij jk)
      obtain ⟨T,ht⟩:=fixed_direction_eventually U D C (by exact_mod_cast hC)
      filter_upwards [eventually_ge_atTop T] with N hN
      exact fun _ _ _ kn => move_from_coefficients hi ij jk kn wp wq wr (ht _ hN)
    · exact Eventually.of_forall (fun N hi ij jk _ => False.elim (ok ⟨hi,ij,jk⟩))
  have bounded:=fixed_triples_uniform J K Q (fun i _ j _ k _ => finite i j k)
  filter_upwards [bounded] with N hN
  intro i j k hi ij jk kn
  by_cases hj : J ≤ j
  · obtain ⟨hm,hs,h₁,h₂,h₃⟩:=hJ i j k N hj ij jk kn
    exact circle_convex_slice hi ij jk kn hC hm hs h₁ h₂ h₃
  · by_cases hk : K i j ≤ k
    · exact hK i j k hk N kn hi ij jk kn
    · exact hN i (by omega) j (by omega) k (by omega) hi ij jk kn

theorem secant_of_drop (drop : ∀ n : ℕ, 1 ≤ n → -2 ≤ slope n)
    {i j : ℕ} (hi : 1 ≤ i) (ij : i<j) : (-2:ℚ) ≤ secantSlope i j := by
  have h (j : ℕ) (hij : i ≤ j) : -2*((j:ℤ)-i) ≤ z j-z i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hn := drop j (by omega)
      unfold slope at hn
      push_cast
      linarith
  unfold secantSlope
  apply (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast ij))).mpr
  exact_mod_cast h j ij.le

theorem circle_exclusion_of_drop {s : ℕ} {b c C : ℤ} (tail : ∀ n ≥ s, 2*z n=(n:ℤ)^2+b*n+c)
    (hC : 3 ≤ C) (drop : ∀ n : ℕ, 1 ≤ n → -2 ≤ slope n) :
    ∀ᶠ N : ℕ in atTop, ∀ i j k : ℕ, 1 ≤ i → i<j → j<k → k ≤ N →
      orient (P i) (P j) (P k)*incirc (P i) (P j) (P k) ((N:ℤ)+1,z N+C)<0 := by
  apply circle_exclusion tail (by omega)
  intro i j hi ij
  have h : (3:ℚ) ≤ C := by exact_mod_cast hC
  linarith [secant_of_drop drop hi ij]

end Parabola398738

namespace Parabola398738
open OMA.S_oeis_a398738 Filter
open scoped Filter
def quad (b c : ℤ) (i : ℕ) : ℤ := (i:ℤ)^2 + b*i + c
def onQuad (b c : ℤ) (i : ℕ) : Prop := 2*z i = quad b c i
noncomputable def lower (e n : ℕ) : ℤ × ℤ := ((n:ℤ),z n-((n:ℤ)-e))

private theorem chord {b c : ℤ} {i j n e : ℕ} (hj : onQuad b c j) (hn : onQuad b c n)
    (hline : orient (P i) (P j) (lower e n) = 0) :
    ((j:ℤ)-i)*((n:ℤ)-i)*((n:ℤ)-j) - 2*((j:ℤ)-i)*((n:ℤ)-e)
        = (quad b c i-2*z i)*((n:ℤ)-j) := by
  change ((j:ℤ)-i) * (z n - ((n:ℤ)-e) - z i) - (z j-z i)*((n:ℤ)-i) = 0 at hline
  simp only [onQuad,quad] at hj hn
  unfold quad
  linear_combination 2*hline + ((n:ℤ)-i)*hj - ((j:ℤ)-i)*hn

private theorem tail_lines {b c : ℤ} {i j n e : ℕ} (hei : e < i) (hij : i < j) (hjn : j < n)
    (hi : onQuad b c i) (hj : onQuad b c j) (hn : onQuad b c n) (hp : (n-e).Prime) :
    orient (P i) (P j) (lower e n) ≠ 0 := by
  intro hbad
  have h := chord hj hn hbad
  rw [←hi, sub_self,zero_mul] at h
  have hprod : ((n:ℤ)-i)*((n:ℤ)-j) = 2*((n:ℤ)-e) := by
    apply mul_left_cancel₀ (show ((j:ℤ)-i) ≠ 0 by omega)
    linear_combination h
  have hnat : (n-i)*(n-j) = 2*(n-e) := by zify [show i ≤ n by omega,show j ≤ n by omega,show e ≤ n by omega]; exact hprod
  have hdiv : n-e ∣ (n-i)*(n-j) := by rw [hnat]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp hdiv with h|h
  · have := Nat.le_of_dvd (by omega : 0 < n-i) h; omega
  · have := Nat.le_of_dvd (by omega : 0 < n-j) h; omega

private theorem mixed_impossible {u t E g : ℤ} (hu : 0 < u) (ht : 0 < t) (hE : 0 ≤ E)
    (hbig : g.natAbs + 2*E + 2 < u) (hoff : E ≠ 0 ∨ g ≠ 0) :
    (t-2)*u*(u+t) ≠ t*g-2*u*E := by
  intro h
  have hg₁ := (Int.le_natAbs (a := g))
  have hg₂ : -g ≤ (g.natAbs:ℤ) := by simpa using (Int.le_natAbs (a := -g))
  have hu' : 0 < u+t := by omega
  have hE' : 0 ≤ 2*u*E := by positivity
  rcases lt_trichotomy t 2 with hlt|rfl|hgt
  · obtain rfl : t=1 := by omega
    have h1 : 1 ≤ u+1-2*E := by omega
    have h2 := mul_le_mul_of_nonneg_left h1 hu.le
    nlinarith only [h,h2,hbig,hg₂,hE]
  · ring_nf at h
    by_cases he0 : E=0
    · subst E; simp at h; omega
    · have he1 : 1 ≤ E := by omega
      have hm := mul_le_mul_of_nonneg_left he1 hu.le
      nlinarith only [hm,h,hbig,hg₁,hE]
  · have h1 : 1 ≤ t-2 := by omega
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hu.le hu'.le)
    have h3 := mul_le_mul_of_nonneg_left (show g < u by omega).le ht.le
    nlinarith only [h,h2,h3,hE',sq_pos_of_pos hu]

private theorem positive_quadratic (A M K : ℤ) (ha : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 0 < A*(n:ℤ)^2+M*n+K := by
  filter_upwards [eventually_gt_atTop (M.natAbs+K.natAbs+1)] with n hn
  have hn' : (M.natAbs:ℤ)+(K.natAbs:ℤ)+1 < n := by exact_mod_cast hn
  have hm : -M ≤ (M.natAbs:ℤ) := by simpa using (Int.le_natAbs (a := -M))
  have hk : -K ≤ (K.natAbs:ℤ) := by simpa using (Int.le_natAbs (a := -K))
  have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg (n:ℤ))
  have h2 := mul_le_mul_of_nonneg_right (show -(n:ℤ)+1 ≤ M by omega) (show 0 ≤ (n:ℤ) by positivity)
  nlinarith only [h1,h2,hn',hk,show 0 ≤ (M.natAbs:ℤ) by positivity]

private theorem fixed_line {b c : ℤ} {e i j : ℕ} (hij : i < j) :
    ∀ᶠ n : ℕ in atTop, onQuad b c n → orient (P i) (P j) (lower e n) ≠ 0 := by
  let A : ℤ := (j:ℤ)-i
  let M := A*(b-2)-2*(z j-z i)
  let K := A*(c+2*e-2*z i)+2*(z j-z i)*i
  have hA : 1 ≤ A := by dsimp [A]; omega
  filter_upwards [positive_quadratic A M K hA] with n hp hn hbad
  change ((j:ℤ)-i) * (z n - ((n:ℤ)-e) - z i) - (z j-z i)*((n:ℤ)-i) = 0 at hbad
  have hn' : 2*z n = (n:ℤ)^2+b*n+c := hn
  have hz : A*(n:ℤ)^2+M*n+K = 0 := by
    dsimp [A,M,K]
    linear_combination 2*hbad-((j:ℤ)-i)*hn'
  omega

private theorem early_line {b c : ℤ} {e i : ℕ} (hie : i ≤ e) (he : ¬onQuad b c e)
    (htail : ∀ k > e, onQuad b c k) :
    ∀ᶠ n : ℕ in atTop, ∀ j, i < j → j < n → orient (P i) (P j) (lower e n) ≠ 0 := by
  let g := quad b c i - 2*z i
  let J := i + g.natAbs + 2*e + 4
  have fixed (j : Fin J) : ∀ᶠ n : ℕ in atTop, i < j.val → onQuad b c n →
      orient (P i) (P j.val) (lower e n) ≠ 0 := by
    by_cases h : i < j.val
    · exact (fixed_line h).mono (fun _ hn _ => hn)
    · exact .of_forall (by simp [h])
  filter_upwards [eventually_all.2 fixed,eventually_gt_atTop e] with n hf hne j hij hjn
  by_cases hj : j < J
  · exact hf ⟨j,hj⟩ hij (htail _ hne)
  have hJ : e < j := by dsimp [J] at hj; omega
  intro bad
  have hc := chord (htail _ hJ) (htail _ hne) bad
  let u : ℤ := (j:ℤ)-i
  let t : ℤ := (n:ℤ)-j
  let E : ℤ := (e:ℤ)-i
  have hu : 0 < u := by dsimp [u]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hE : 0 ≤ E := by dsimp [E]; omega
  have hb : (g.natAbs:ℤ)+2*E+2 < u := by dsimp [u,E]; dsimp [J] at hj; omega
  have hoff : E ≠ 0 ∨ g ≠ 0 := by
    by_cases h : i=e
    · subst i
      right; intro hz; apply he
      change 2*z e = quad b c e
      dsimp [g] at hz
      omega
    · left; dsimp [E]; omega
  apply mixed_impossible hu ht hE hb hoff
  dsimp [u,t,E,g]
  linear_combination hc

/-- If e is the last graph index off a prospective quadratic tail, lowering its
height at n by the prime n-e eventually avoids every line through old points. -/
theorem prime_lines {b c : ℤ} {e : ℕ} (he : ¬ onQuad b c e)
    (htail : ∀ k > e, onQuad b c k) :
    ∀ᶠ n : ℕ in atTop, (n-e).Prime → ∀ i j, i < j → j < n →
      orient (P i) (P j) (lower e n) ≠ 0 := by
  have early (i : Fin (e+1)) := early_line (i:=i.val) (by have := i.isLt; omega) he htail
  filter_upwards [eventually_all.2 early,eventually_gt_atTop e] with n hf hn hp i j hij hjn
  by_cases hi : i ≤ e
  · exact hf ⟨i,by omega⟩ j hij hjn
  · exact tail_lines (by omega) hij hjn (htail i (by omega)) (htail j (by omega)) (htail n hn) hp

end Parabola398738

namespace Parabola398738
open OMA.S_oeis_a398738 Filter
open scoped Filter

theorem quadratic_step {b c : ℤ} {n : ℕ} (h0 : onQuad b c n) (h1 : onQuad b c (n+1))
    (h2 : onQuad b c (n+2)) : slope (n+1) = slope n + 1 := by
  dsimp [onQuad,quad] at h0 h1 h2
  unfold slope
  change z (n+2) - z (n+1) = (z (n+1)-z n)+1
  nlinarith only [h0,h1,h2]

private theorem eventually_quadratic (hfin : ¬ Set.Infinite {n : ℕ | 3 ≤ n ∧ d2 n ≠ 1}) :
    ∃ N b c, 8 ≤ N ∧ ∀ n ≥ N, onQuad b c n := by
  obtain ⟨B,hB⟩ := (Set.not_infinite.mp hfin).bddAbove
  let N := max 8 (B+1)
  have hN : 8 ≤ N := le_max_left _ _
  have recurrence (n : ℕ) (hn : N ≤ n) : slope (n+1) = slope n + 1 := by
    have hh : d2 (n+2) = 1 := by
      by_contra h
      have ht := hB (show n+2 ∈ {n : ℕ | 3 ≤ n ∧ d2 n ≠ 1} from ⟨by omega,h⟩)
      dsimp [N] at hn
      omega
    simp only [d2,Nat.add_sub_cancel,Nat.reduceSubDiff] at hh
    change (a (n+2):ℤ) - a (n+1) = ((a (n+1):ℤ)-a n)+1
    linarith
  let b := 2*slope N-2*N-1
  let c := 2*z N-(N:ℤ)^2-b*N
  refine ⟨N,b,c,hN,?_⟩
  intro n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  suffices h : onQuad b c (N+t) ∧ slope (N+t) = slope N+t from h.1
  induction t with
  | zero => simp [onQuad,quad,c]
  | succ t ih =>
    have hs := recurrence (N+t) (by omega)
    refine ⟨?_,by rw [Nat.cast_succ]; change slope (N+t+1) = _; omega⟩
    have hz := ih.1
    unfold onQuad quad
    push_cast
    change 2*z (N+t+1) = ((N:ℤ)+t+1)^2+b*((N:ℤ)+t+1)+c
    dsimp [onQuad,quad] at hz
    have dv := ih.2
    change z (N+t+1) - z (N+t) = slope N + t at dv
    dsimp [b] at *
    linear_combination hz+2*dv

theorem last_off_quad (hfin : ¬ Set.Infinite {n : ℕ | 3 ≤ n ∧ d2 n ≠ 1}) :
    ∃ e b c, 6 ≤ e ∧ ¬onQuad b c e ∧ ∀ n > e, onQuad b c n := by
  classical
  obtain ⟨N,b,c,hN,tail⟩ := eventually_quadratic hfin
  let S := (Finset.range (N+1)).filter (fun i => 6 ≤ i ∧ ¬onQuad b c i)
  have hS : S.Nonempty := by
    by_contra hs
    have hg (i : ℕ) (hi : 6 ≤ i) (hi' : i ≤ 8) : onQuad b c i := by
      by_contra h
      apply hs
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi,h⟩⟩
    exact finite_run_break (quadratic_step (hg 6 (by decide) (by decide))
      (hg 7 (by decide) (by decide)) (hg 8 (by decide) (by decide)))
  let e := S.max' hS
  have hem := (Finset.mem_filter.mp (S.max'_mem hS)).2
  refine ⟨e,b,c,hem.1,hem.2,?_⟩
  intro n hn
  by_cases h : N ≤ n
  · exact tail n h
  · by_contra hz
    have hh : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hz⟩
    exact (not_lt_of_ge (S.le_max' _ hh)) hn

theorem support {e : ℕ} {b c : ℤ} (tail : ∀ n > e, onQuad b c n) :
    ∀ i, 1 ≤ i → i ≤ e → 0 ≤ gap i (e+1) := by
  intro i hi hie
  by_contra! hb
  obtain ⟨j,hj,hne⟩ := run_must_break hi (by omega : i < e+1) hb
  exact hne (quadratic_step (tail _ (by omega)) (tail _ (by omega)) (tail _ (by omega)))

private theorem quadratic_slope {b c : ℤ} {n : ℕ} (h0 : onQuad b c n)
    (h1 : onQuad b c (n+1)) : 2*slope n = 2*(n:ℤ)+b+1 := by
  dsimp [onQuad,quad] at h0 h1
  unfold slope
  linear_combination h1-h0

/-- The conjecture is false only if the starting height and slope at the last
upward bend obey the support-line inequality with the very first graph point. -/
theorem jump_slope {e : ℕ} {b c : ℤ} (he : 6 ≤ e) (htail : ∀ n > e, onQuad b c n)
    (growth : 4*((e:ℤ)+1) ≤ z (e+1)) : 5 ≤ slope (e+1) := by
  have hs := support htail 1 (by decide) (by omega : 1≤e)
  unfold gap at hs
  rw [initial_height] at hs
  push_cast at hs
  by_contra! h
  have hm := mul_le_mul_of_nonneg_left (show slope (e+1) ≤ 4 by omega) (show 0 ≤ (e:ℤ) by positivity)
  nlinarith only [hs,hm,growth]

def sliceOutside (C : ℤ) (N : ℕ) : Prop :=
  ∀ i j m, 1 ≤ i → i < j → j < m → m ≤ N →
    orient (P i) (P j) (P m) * incirc (P i) (P j) (P m) ((N:ℤ)+1,z N+C) < 0

theorem exclude_tail {e : ℕ} {b c : ℤ} (hoff : ¬onQuad b c e)
    (htail : ∀ n > e, onQuad b c n) (hC : 3 ≤ slope (e+1)-2)
    (hcircles : ∀ᶠ N : ℕ in atTop, sliceOutside (slope (e+1)-2) N) : False := by
  let C := slope (e+1)-2
  obtain ⟨L,hL⟩ := eventually_atTop.1 (prime_lines hoff htail)
  obtain ⟨K,hK⟩ := eventually_atTop.1 hcircles
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (L+K+3)
  let N := e+p-1
  have hn : e < N := by dsimp [N]; omega
  have hnp : N+1-e = p := by dsimp [N]; omega
  have lines := hL (N+1) (by dsimp [N]; omega) (hnp ▸ pp)
  have circles := hK N (by dsimp [N]; omega)
  have hs := quadratic_slope (htail N hn) (htail (N+1) (by omega))
  have hse := quadratic_slope (htail (e+1) (by omega)) (htail (e+2) (by omega))
  have height : z (N+1)-(((N+1:ℕ):ℤ)-e) = z N+C := by
    dsimp [C,slope] at hs hse ⊢
    dsimp at *
    omega
  let k := (z N+C).toNat
  have hz : 0 ≤ z N := by dsimp [z]; positivity
  have hkc : (k:ℤ) = z N+C := Int.toNat_of_nonneg (by dsimp [C]; omega)
  have hk : 1 ≤ k := by dsimp [C] at hkc; omega
  have pair : lower e (N+1) = ((N:ℤ)+1,(k:ℤ)) := by
    apply Prod.ext
    · simp [lower]
    · exact height.trans hkc.symm
  have hm := least_height hk
    (fun i j _ hij hj => pair ▸ lines i j hij (by omega : j < N+1))
    (fun i j m hi hij hjm hm => by simpa only [hkc] using circles i j m hi hij hjm hm)
  change a (N+1) ≤ k at hm
  have hzm : z (N+1) ≤ (k:ℤ) := by unfold z; exact_mod_cast hm
  have hnpos : 0 < ((N+1:ℕ):ℤ)-e := by omega
  omega

end Parabola398738

namespace Parabola398738
open OMA.S_oeis_a398738

private def circlePower (v A y : ℤ) : ℤ :=
  (v^2+A^2+9*v-106)*(2*v-14+y) - (2*v+A-16)*(v^2+11*v-96+y^2)

private theorem circlePower_pos {v A y : ℤ} (hv : 8 ≤ v) (hA : 4*v ≤ A)
    (hy : 1 ≤ y) (hyA : y ≤ A) : 0 < circlePower v A y := by
  let w := v-8
  let t := A-4*v
  have hw : 0 ≤ w := by dsimp [w]; omega
  have ht : 0 ≤ t := by dsimp [t]; omega
  have h1 : 0 < circlePower v A 1 := by
    have h : circlePower v A 1 = 1338+135*t+3*t^2+1745*w+125*w*t+
        2*w*t^2+419*w^2+15*w^2*t+28*w^3 := by dsimp [circlePower,w,t]; ring
    rw [h]
    positivity
  have ha : 0 < circlePower v A A := by
    have h : circlePower v A A = 1276+102*t+2*t^2+342*w+14*w*t+22*w^2 := by
      dsimp [circlePower,w,t]; ring
    rw [h]
    positivity
  have heq : (A-1)*circlePower v A y =
      (A-y)*circlePower v A 1 + (y-1)*circlePower v A A +
      (2*v+A-16)*(A-1)*(y-1)*(A-y) := by dsimp [circlePower]; ring
  have hy₀ : 0 ≤ y-1 := by omega
  have hy₁ : 0 ≤ A-y := by omega
  have hA' : 0 < A-1 := by omega
  have hL : 0 ≤ 2*v+A-16 := by omega
  have hlast := mul_nonneg (mul_nonneg (mul_nonneg hL hA'.le) hy₀) hy₁
  by_cases h' : y=1
  · simpa [h'] using h1
  have he : 0 < (y-1)*circlePower v A A := mul_pos (by omega) ha
  have hprod : 0 < (A-1)*circlePower v A y := by linarith only [heq,he,mul_nonneg hy₁ h1.le,hlast]
  exact pos_of_mul_pos_right hprod hA'.le

private theorem fixed_circle_incircle (v A y : ℤ) :
    incirc (5,6) (6,4) (v,A) (v+1,y) = circlePower v A y := by
  simp [incirc,circlePower,Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- If the current height is at least four times its index, the fixed pair at
indices 5 and 6 and the current point place every smaller or equal positive
height on the next vertical inside their circumcircle. -/
theorem growth_step {v : ℕ} (hv : 8 ≤ v) (hA : 4*(v:ℤ) ≤ z v) : z v < z (v+1) := by
  by_contra! hyA
  have h5 : z 5 = 6 := by simpa using congrArg (fun l : List ℤ => l.getD 5 0) z_prefix
  have h6 : z 6 = 4 := by simpa using congrArg (fun l : List ℤ => l.getD 6 0) z_prefix
  have p5 : P 5 = (5,6) := by change (5,z 5) = ((5:ℤ),6); rw [h5]
  have p6 : P 6 = (6,4) := by change (6,z 6) = ((6:ℤ),4); rw [h6]
  have h := outside (show 1≤5 by decide) (show 5<6 by decide) (show 6<v by omega) (show v<v+1 by omega)
  rw [p5,p6] at h
  change orient (5,6) (6,4) ((v:ℤ),z v) *
    incirc (5,6) (6,4) ((v:ℤ),z v) ((v+1:ℕ),z (v+1)) < 0 at h
  rw [Nat.cast_add,Nat.cast_one,fixed_circle_incircle] at h
  have ha : 1 ≤ z (v+1) := by unfold z; exact_mod_cast positive v
  have hor : orient (5,6) (6,4) ((v:ℤ),z v) = 2*v+z v-16 := by simp [orient]; ring
  rw [hor] at h
  have hv' : 8 ≤ (v:ℤ) := by exact_mod_cast hv
  have hp := circlePower_pos hv' hA ha hyA
  exact (not_lt_of_ge (mul_nonneg (by omega) hp.le)) h

theorem descent_from_growth (hg : ∀ (n : ℕ), n ≥ 8 → 4*(n:ℤ) ≤ z n) :
    ∀ n : ℕ, z n - 2 ≤ z (n+1) := by
  intro n
  by_cases hn : 8 ≤ n
  · have := growth_step hn (hg n hn)
    omega
  have hh := z_prefix
  simp only [List.cons.injEq] at hh
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := hh
  interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8]
end Parabola398738

namespace Parabola398738
open OMA.S_oeis_a398738 Filter
open scoped Filter

theorem growth_from_blocks
    (block : ∀ {s : ℕ}, 1 ≤ s → (∀ t : ℕ, t < 10 → z (s+t) < z (s+t+1)) → z s+40 ≤ z (s+10)) :
    ∀ n : ℕ, 7 ≤ n → 4*(n:ℤ) ≤ z n := by
  obtain ⟨h7,h8,h9,h10,h11,h12⟩ := start_heights
  have grow_from (i : ℕ) (hi : 8 ≤ i) (hg : 4*(i:ℤ) ≤ z i) :
      z i + 1 ≤ z (i+1) := by have := growth_step hi hg; omega
  have h13 : z 12+1 ≤ z 13 := grow_from 12 (by decide) (by omega)
  have h14 : z 13+1 ≤ z 14 := grow_from 13 (by decide) (by omega)
  have h15 : z 14+1 ≤ z 15 := grow_from 14 (by decide) (by omega)
  have h16 : z 15+1 ≤ z 16 := grow_from 15 (by decide) (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 16
    · interval_cases n <;> omega
    let s := n-10
    have hs : 7 ≤ s := by dsimp [s]; omega
    have hsn : s+10 = n := by dsimp [s]; omega
    have hg := ih s (by omega) hs
    have inc (t : ℕ) (ht : t<10) : z (s+t) < z (s+t+1) := by
      by_cases h : s+t = 7
      · rw [h]; norm_num; omega
      · apply growth_step (by omega)
        exact ih _ (by omega) (by omega)
    have large := block (by omega : 1 ≤ s) inc
    rw [hsn] at large
    omega

theorem infinite_of_growth (growth : ∀ n : ℕ, 7 ≤ n → 4*(n:ℤ) ≤ z n) :
    Set.Infinite {n : ℕ | 3 ≤ n ∧ d2 n ≠ 1} := by
  have drop (n : ℕ) (_ : 1 ≤ n) : -2 ≤ slope n := by
    have hh := descent_from_growth (fun i hi => growth i (by omega)) n
    unfold slope
    omega
  by_contra hfin
  obtain ⟨e,b,c,he,hoff,htail⟩ := last_off_quad hfin
  have hG := growth (e+1) (by omega)
  push_cast at hG
  have hC := jump_slope he htail hG
  apply exclude_tail hoff htail (by omega)
  exact circle_exclusion_of_drop
    (s:=e+1) (b:=b) (c:=c) (fun n hn => htail n (by omega)) (by omega) drop

end Parabola398738

/-!
A branch instruction contains four base-16 digits, read from the least significant
end. The tag 15 followed by j, k, l splits the height at j between the bounds
obtained from earlier assignments at k and l. Every possible integer height is
checked. Other tags i, j, k, l give an explicit forbidden line when l=15, or an
explicit forbidden circumdisk otherwise. An unassigned height is encoded as zero;
assigned heights are translated so that the first point has height one.
-/

namespace Parabola398738.Compact
open OMA.S_oeis_a398738

def turn (f : ℕ → ℕ) (i j k : ℕ) : ℤ :=
  ((j:ℤ)-i)*((f k:ℤ)-f i) - ((k:ℤ)-i)*((f j:ℤ)-f i)

def det (f : ℕ → ℕ) (i j k l : ℕ) : ℤ :=
  let a := (i:ℤ)-l
  let b := (j:ℤ)-l
  let c := (k:ℤ)-l
  let u := (f i:ℤ)-f l
  let v := (f j:ℤ)-f l
  let w := (f k:ℤ)-f l
  (a*a+u*u)*(b*w-v*c) + (b*b+v*v)*(c*u-w*a) + (c*c+w*w)*(a*v-u*b)

/-- Certified lower bounds on the rise of increasing blocks of length zero through ten. -/
def floorRise : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 8 | 5 => 11
  | 6 => 14 | 7 => 20 | 8 => 26 | 9 => 32 | 10 => 40 | _ => 0

structure Legal (L : ℕ) (f : ℕ → ℕ) : Prop where
  rise : ∀ i j, i < j → j ≤ L → j-i < L → f i+floorRise (j-i) ≤ f j
  lines : ∀ i j k, i < j → j < k → k ≤ L → turn f i j k ≠ 0
  circles : ∀ i j k l, i < j → j < k → k < l → l ≤ L → turn f i j k * det f i j k l < 0

def Match (q f : ℕ → ℕ) : Prop := ∀ i, q i ≠ 0 → q i = f i

def leaf (L : ℕ) (q : ℕ → ℕ) (i j k l : ℕ) : Bool :=
  decide (q i ≠ 0 ∧ q j ≠ 0 ∧ q k ≠ 0 ∧ i < j ∧ j < k ∧ k ≤ L ∧
    (if l=15 then turn q i j k = 0 else
      q l ≠ 0 ∧ k < l ∧ l ≤ L ∧ 0 ≤ turn q i j k * det q i j k l))

private theorem false_leaf {L : ℕ} {q f : ℕ → ℕ} {i j k l : ℕ} (h : Legal L f) (m : Match q f) :
    leaf L q i j k l ≠ true := by
  intro hb
  rw [leaf,decide_eq_true_eq] at hb
  obtain ⟨hi,hj,hk,hij,hjk,hk10,hb⟩ := hb
  have ht : turn q i j k = turn f i j k := by simp only [turn,m i hi,m j hj,m k hk]
  split at hb
  · exact h.lines _ _ _ hij hjk hk10 (ht ▸ hb)
  · obtain ⟨hl,hkl,hl10,hb⟩ := hb
    have hd : det q i j k l = det f i j k l := by simp only [det,m i hi,m j hj,m k hk,m l hl]
    rw [ht,hd] at hb
    exact (not_le_of_gt (h.circles _ _ _ _ hij hjk hkl hl10)) hb

abbrev Tape := List ℕ

/-- Successive 16-bit instructions are packed little-endian into each word.
The remaining high bit is a sentinel, so consuming a word never scans the tail. -/
def rest (word : ℕ) (xs : Tape) : Tape :=
  let r := word/65536
  if r=1 then xs else r::xs

def children (step : ℕ → Tape → Option Tape) : ℕ → ℕ → Tape → Option Tape
  | 0, _, tape => some tape
  | n+1, y, tape => (step y tape).bind (children step n (y+1))

private theorem children_mem {step : ℕ → Tape → Option Tape} {n y v : ℕ} {t u : Tape}
    (lo : y ≤ v) (hi : v < y+n) (h : children step n y t = some u) :
    ∃ a b, step v a = some b := by
  induction n generalizing y t with
  | zero => omega
  | succ n ih =>
    simp only [children] at h
    cases he : step y t with
    | none => simp [he] at h
    | some tu =>
      by_cases hv : v=y
      · subst v; exact ⟨_,_,he⟩
      · apply ih (y:=y+1) (t:=tu) (by omega) (by omega)
        simpa [he] using h

def verify (L : ℕ) : ℕ → (ℕ → ℕ) → Tape → Option Tape
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1,q,word::xs =>
    let i := word%16
    let j := word/16%16
    let k := word/256%16
    let l := word/4096%16
    let tail := rest word xs
    if i=15 then
      if k<j ∧ j<l ∧ l≤L ∧ q k≠0 ∧ q l≠0 then
        let lo := q k+floorRise (j-k)
        let stop := q l+1-floorRise (l-j)
        children (fun y tape => verify L fuel (fun x => if x=j then y else q x) tape) (stop-lo) lo tail
      else none
    else if leaf L q i j k l then some tail else none

theorem verify_sound {L : ℕ} {f : ℕ → ℕ} (law : Legal L f) (fuel : ℕ) (q : ℕ → ℕ) (m : Match q f)
    (t u : Tape) : verify L fuel q t ≠ some u := by
  induction fuel generalizing q t u with
  | zero => simp [verify]
  | succ fuel ih =>
    cases t with
    | nil => simp [verify]
    | cons word xs =>
      intro h
      simp only [verify] at h
      split at h
      · split at h
        · rename_i bounds
          let j := word/16%16
          let k := word/256%16
          let l := word/4096%16
          change k<j ∧ j<l ∧ l≤L ∧ q k≠0 ∧ q l≠0 at bounds
          obtain ⟨hkj,hjl,hl,hk,hq⟩ := bounds
          have hLo := law.rise k j hkj (by omega) (by omega)
          have hHi := law.rise j l hjl hl (by omega)
          rw [←m k hk] at hLo
          rw [←m l hq] at hHi
          change children (fun y tape => verify L fuel (fun x => if x=j then y else q x) tape)
            (q l+1-floorRise (l-j)-(q k+floorRise (j-k))) (q k+floorRise (j-k)) (rest word xs) = some u at h
          obtain ⟨t',u',hb⟩ := children_mem (v:=f j) hLo (by omega) h
          apply ih _ _ _ _ hb
          intro a ha
          by_cases h : a=j
          · simp [h]
          · simpa [h] using m a (by simpa [h] using ha)
        · contradiction
      · split at h
        · exact false_leaf law m (by assumption)
        · contradiction

def initial (L T i : ℕ) : ℕ := if i=0 then 1 else if i=L then T+1 else 0

end Parabola398738.Compact

/-!
These finite certificates successively bound the rise in blocks of lengths two
through ten. A branch can use only previously proved bounds on strictly shorter
subintervals. The data were found by choosing an unassigned index with fewest
remaining admissible heights; the soundness theorem above checks the complete
range at each chosen index independently of how the certificate was found.
-/

namespace Parabola398738.Compact
private theorem empty_2_2 {f : ℕ → ℕ} (h : Legal 2 f) (m : Match (initial 2 2) f) : False := by
  let data : Tape := [0x1f210201f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_3_3 {f : ℕ → ℕ} (h : Legal 3 f) (m : Match (initial 3 3) f) : False := by
  let data : Tape := [0x1301f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_4_4 {f : ℕ → ℕ} (h : Legal 4 f) (m : Match (initial 4 4) f) : False := by
  let data : Tape := [0x1401f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_4_5 {f : ℕ → ℕ} (h : Legal 4 f) (m : Match (initial 4 5) f) : False := by
  let data : Tape := [0x1402f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_4_6 {f : ℕ → ℕ} (h : Legal 4 f) (m : Match (initial 4 6) f) : False := by
  let data : Tape := [0x1f420402f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_4_7 {f : ℕ → ℕ} (h : Legal 4 f) (m : Match (initial 4 7) f) : False := by
  let data : Tape := [0x1f320f210f431301f423ff310f432413ff421201f402f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_5_5 {f : ℕ → ℕ} (h : Legal 5 f) (m : Match (initial 5 5) f) : False := by
  let data : Tape := [0x1501f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_5_6 {f : ℕ → ℕ} (h : Legal 5 f) (m : Match (initial 5 6) f) : False := by
  let data : Tape := [0x1501f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_5_7 {f : ℕ → ℕ} (h : Legal 5 f) (m : Match (initial 5 7) f) : False := by
  let data : Tape := [0x1501f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_5_8 {f : ℕ → ℕ} (h : Legal 5 f) (m : Match (initial 5 8) f) : False := by
  let data : Tape := [0x1501f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_5_9 {f : ℕ → ℕ} (h : Legal 5 f) (m : Match (initial 5 9) f) : False := by
  let data : Tape := [0x15420f420f521502f504f501f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_5_10 {f : ℕ → ℕ} (h : Legal 5 f) (m : Match (initial 5 10) f) : False := by
  let data : Tape := [0x1f51054205420f5205430f53043204310503f502ff540504f501f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_6_6 {f : ℕ → ℕ} (h : Legal 6 f) (m : Match (initial 6 6) f) : False := by
  let data : Tape := [0x1601f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_6_7 {f : ℕ → ℕ} (h : Legal 6 f) (m : Match (initial 6 7) f) : False := by
  let data : Tape := [0x1601f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_6_8 {f : ℕ → ℕ} (h : Legal 6 f) (m : Match (initial 6 8) f) : False := by
  let data : Tape := [0x1601f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_6_9 {f : ℕ → ℕ} (h : Legal 6 f) (m : Match (initial 6 9) f) : False := by
  let data : Tape := [0x1601f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_6_10 {f : ℕ → ℕ} (h : Legal 6 f) (m : Match (initial 6 10) f) : False := by
  let data : Tape := [0x1601f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_6_11 {f : ℕ → ℕ} (h : Legal 6 f) (m : Match (initial 6 11) f) : False := by
  let data : Tape := [0x1601f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_6_12 {f : ℕ → ℕ} (h : Legal 6 f) (m : Match (initial 6 12) f) : False := by
  let data : Tape := [0x1f6206540605ff640604f602f601f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_6_13 {f : ℕ → ℕ} (h : Legal 6 f) (m : Match (initial 6 13) f) : False := by
  let data : Tape := [0x1f420f642f410604ff2106530635f64306432f3104320613f5410f654605ff410604f602f652065216540f5425421604f602ff652f4215421f420604f5430f431f53143204310503ff654f642604f602f605f601f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_7 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 7) f) : False := by
  let data : Tape := [0x1701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_8 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 8) f) : False := by
  let data : Tape := [0x1701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_9 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 9) f) : False := by
  let data : Tape := [0x1701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_10 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 10) f) : False := by
  let data : Tape := [0x1701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_11 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 11) f) : False := by
  let data : Tape := [0x1701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_12 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 12) f) : False := by
  let data : Tape := [0x1701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_13 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 13) f) : False := by
  let data : Tape := [0x1701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_14 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 14) f) : False := by
  let data : Tape := [0x1701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_15 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 15) f) : False := by
  let data : Tape := [0x1764076407641f741704f706f701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_16 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 16) f) : False := by
  let data : Tape := [0x1f6207620706ff21076407640f6406410f410704ff763f630f310432043204320f410604f713f706f702f7521f5217530f531f731f32143104310431043104310704f703f702f75207521f652f765706f702ff751705f701f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_17 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 17) f) : False := by
  let data : Tape := [
    0x1f731f3107653f7657610706f713ff7517510705f76207621f621764076407640f641f741f631f43043204310403f704f702ff32076307631723ff6207621f76376307631f632f32143104310431043104310604f703f702f64306431f6307631f7634310703ff541f654f765605f7640f764604f706f701f,
    0x1761076106410f7417640f764604f706f7520f521f2107530f531f731f3105320713f702ff7537530]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_18 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 18) f) : False := by
  let data : Tape := [
    0x1f7637630f630f631f732f3216540f765745f43104310431043104310604f703f702f6420f642f640624f6321f32076327630723ff62065406541f6405420f420604ff521f7656520605ff762702f642064217620764364306431f630763043204310703f602ff541f6547650605f76407641604f706f701f,
    0x1705f764076407640f641f7416410f410704f6540f765745ff7647640f7416410f410604f6420f642f640624ff321f32076327630723ff620f210f762702f7610706f7620762076217640764076407641f4216420f420704f7640764076407641f642f7426421704f702f63207630f630723f76207621f621,
    0x1761063107630f6306510f765f6536530715f713f62107621f620712f716ff5107510f751f31053107530f753513f5310f5317530513f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_7_19 {f : ℕ → ℕ} (h : Legal 7 f) (m : Match (initial 7 19) f) : False := by
  let data : Tape := [
    0x1f731643143204310403f6421704f702f6420f76476407641624f762076207621f7216540f765745ff76476407641f7417631f731f43243204310403f6421604f702ff76165206520f620f72165406541f64076405421604f602ff7517650f765605f6420642176207621602ff74176407640604f706f701f,
    0x1624f76207620f621f2106430f4317630f6314310f3104320713ff7647640f641f6426410f410604f702f65306530f530f630f763f310f2105320302f713f7653f6536530f630f763f310f2105320302f713ff76565106510605f76107610706f76207620f6207621f721764076407640f6407642f7417631,
    0x1634f7631f630713f716f75107510f751f210521075217520712f5310f5317530513f715ff6107610f5106510f7655410f7646540f654504f5310f5316530513f605f651065107650f765605ff21076217620612f706f7650f6507640f6406540f6545410f410504f651065106510705f6420f7647640f641,
    0x17610631032103210723f76207620712f63106410f7414310]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_8 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 8) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_9 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 9) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_10 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 10) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_11 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 11) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_12 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 12) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_13 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 13) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_14 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 14) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_15 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 15) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_16 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 16) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_17 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 17) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_18 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 18) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_19 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 19) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_20 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 20) f) : False := by
  let data : Tape := [0x1801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_21 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 21) f) : False := by
  let data : Tape := [0x187208720872187608761f62176207620806f8730873087318732f832f321874043104310431043104310804f803f802f807f801f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_22 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 22) f) : False := by
  let data : Tape := [
    0x1f410804f807f87208720f7208721f82187308730f7308731f83187408740f740f840f841f432f430804ff3218740874043104310431043104310804f803f802f732087308730823f872087208721f821f87487408740f840f8418731f831f43243204310403ff831f43043204310403f804f802f807f801f,
    0x187408740f740f84054105410541054108754754075107510805f7410f410804ff87487408740f84087208720f420f2108742402f7410]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_23 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 23) f) : False := by
  let data : Tape := [
    0x176218764f7647640f640f642f4216420f420804f8764f7647640f6407642874276317632643143204310403f6421804f802ff8766540f540f8747640f864f764604ff8757650f7658765605ff875f652652075207620f852602f7650f865605f6321f320f632f630623ff87276207621602f706f807f801f,
    0x1f73087318732f87487408740f740f7418743f432f430804ff321f8748740874043104310431043104310804f803f802f762076207620762176217640764076407641f874f4216420f420804f7640764076407641f64287427632f632643143204310403f6421804f802f632087327630823ff8627620f620,
    0x17521f52175207520805f8730873087308731f731873287408740874087418742f743f432f430804ff32187408740874043104310431043104310804f803f802f742087408740f740824f87208720f7208721f87487408740f740f741f4218731f321f320f743423ff420804f743087408740834f87308730,
    0x1813ff610f876f5106510765065206520605f76207620706f812f807f8720872087208721f821f21087508750875087508752f851f85275107510805f802ff87487408740f740f8415410541054105410f851754075107510705f7410f410804ff871807f872087208720872187218750875087508750f751,
    0x18730f310f832f3213210813f873087308730f3108732874087408740f4108743f432f4314310804ff320813f812ff7107620f610f876726f74207420f842f410f874824f7430f4207420834ff3217320f310f873823ff210f872763076307630f3107632764076407640f410f643643064204310804ff320,
    0x1872087208720f21087308730]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_24 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 24) f) : False := by
  let data : Tape := [
    0x1873087308730f830f7318732f8747541754087508750745f87408740f8408742f842f432f430804ff321f8747541754087508750745f8740874043104310431043104310804f803f802ff8707650f860756f7650f8608760756ff85087508751f8758730873175307520f321302ff873503f705f807f801f,
    0x175207520805f87608760f762f860f862873087308730f830f63076307631f321f863603f76217621806f802f7420874287408740824f7320873087308730823f87208720f82087217540754187408740f840542154205420f420804ff87587508750f8507521f52175207520705f7530753087508750735f,
    0x187508750f85076308730f83065306530f3108753513f651065106510705ff8768760f86087408740f840764076406410f410604f761076107610806ff87076507650f8508750651065106510705ff8608760f87676107610706f807f8720872087208720f820872187508750875087508751f8507521f521,
    0x187108710f87075107510f85087505310523ff2105210f8207520512ff875715f807ff8108720872087208720f8208740874087408741f840f421f4207410f410804ff2108740874087408741f840f742f8427410f410804f802f76507650]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_8_25 {f : ℕ → ℕ} (h : Legal 8 f) (m : Match (initial 8 25) f) : False := by
  let data : Tape := [
    0x14310431043104310504f503f54205420f42075208742402ff8747541504f705f762076207620762187208721764076407640764076418740874087426421604f702f8764f7647640f64087408740f620872064208742402f8720f4206421402f604f87608761f8768740874076407640604f706f807f801f,
    0x15430f431753087434310503ff731f5437530f8434310403f7541504f705f76506520652065207620f720762187216540654076407640f74087408742f8745421604f702f756f7650f765f760756f76207620762075206520752187217652702f7650f760f876756ff7508750f875f730873075307531f873,
    0x1756f7650f765f876756ff6517650f87665406540f541f6407641f76487648764604f756ff875f751f87487417540f75487548754504f87417542f54254207520f5218742402f7540f8548754504ff6317631f876f630f765765176507653706ff731753075317520f321302f4310431043104310504f503f,
    0x143104310431043104310804f803f802f76506520652065206520762065217621654065407640764076415421542154205420f420804f6530653065307630f6307631f73187326540654076407640764187418742f7435430f430804ff3216540654076407640764143104310431043104310804f803f802f,
    0x17320873087308730823f87208720872087218721f874f540754087508750745f874087408741f741f842f4217420f420804f7530f87587508750735f873087308730873087318732f7327650f876856ff875875087508751f752f852753275317530705ff321f874f540754087508750745f874087408741,
    0x1872187408740874087408741f742f842f4217420f420804f8730873087308730873187318732876087608762f6327631763076307630f630806f875087508750875087518752f753f852753275317530805ff3218740874087408740874143104310431043104310804f803f802f7420874287408740824f,
    0x1702f8764f76476407640f74087407620f720f420f2108742402f6410f410604ff760f876761076107610706f76207620762076218720f21076407640764076407642874087406410f410604f702f8764f7647640f640874087406410f410604f8760876176107610706f807f872087208720872087208721,
    0x1f410804ff87665306530653065306531f63076315310f3108763813ff875f650f765651065106510605f764364306430f431873176304310f310f863413ff874f741764076406410f410604f761076107610706f7620762076207620f7208721f21076407640764076407641f740874087426410f410804f,
    0x1432043207410f410804f813f802f7620762076207620f6207621764076407640f640f642f7416420f4206410f410804ff210765076507652f8758752f852651065106510705f802f8764f764764076407641f7417620762076216420f2108742402f54105410541054105410f754651065106510605f6410,
    0x143207410f410804f813f802f7420874287408740824f7320873087308730823f872087208720872175307530f53087308730f73153205310f310823ff87587508750f75175217520752075107510705ff2107530f87587508750735f8730873087308730f7318732f732f310432043204320432043204320,
    0x1f21087207620612f706f807f872087208720872087208721873087308730873087318732f3214310431043104310431043104310f4207410f410804ff310823ff2108730873087308730873187328732531053105310531053105310f532f852753075107510805ff3104320432043204320432043204320,
    0x1813f8764f764764076407642f410f842f31043106430f320413f6420f420804ff876f610f875f5107650f86565206520605f762076207620706f812ff710762076207620f2108720763076307630f31087308730f320713f712ff610876064206420f21076208762612ff410874076408764f764604ff876,
    0x1f4207420f4324320f410834ff873f310823ff872f21076507650f6526510f510652065206521f521705f8764f764764076407642f4106420f420f42143103210413f804ff876f61076207620f6207621706f76307630763076307632f3108732764076407640f6406410f410f842643064204310804ff320,
    0x1705f7530f87587508750735f8730873087308730f3108732f874f540754087508750745f87408740f741f410f842f43274204310804ff320813f812f7520f8528752f875f510725f7620f862f876f610726f74207420432143207430f4314310823f8742f874f410824f7430f4207420834ff321f3207421,
    0x1f510752075207521f521805f8730873087308730f731f310f73287408740874087408742f410f842f43274204310804ff320813f812f7420874287408740824f7320873087308730823f872087208720f21075307530f53087305310f3105320f3213210813ff875875087508752f510752075207521f521,
    0x1812f73107310741074107410743043104310834f8731f7308730713f731074107410741043104310734ff73187318730713f807f87108710f87175107510f851f7508750f875531087307530513f715ff3107310f831873187308730713f807f87208720872087208720f2108750875087508750f7517510,
    0x18710871076107610f876726ff210721073107310f320f32132103210823ff87276107610f876f620631063106310f873f3207630613f63106310f873f320f630613f716f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_9 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 9) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_10 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 10) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_11 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 11) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_12 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 12) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_13 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 13) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_14 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 14) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_15 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 15) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_16 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 16) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_17 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 17) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_18 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 18) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_19 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 19) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_20 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 20) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_21 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 21) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_22 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 22) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_23 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 23) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_24 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 24) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_25 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 25) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_26 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 26) f) : False := by
  let data : Tape := [0x1901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_27 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 27) f) : False := by
  let data : Tape := [0x19820f920982198609860986098609861f9608621f62186208620906f9830983098309830f93098329832984098409840f840f9409842f843f432f430904ff321984098409840f84043104310431043104310904f903f902f908f901f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_28 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 28) f) : False := by
  let data : Tape := [
    0x1f9859850985098509851f8529853f5219843f4218541f420504f8520905f923f843098409840934f9830983098309830983198329832854098509850945f984098409840f84098419842f843f432f430904ff321854098509850945f984098409840f84043104310431043104310904f903f902f908f901f,
    0x1923f9830983098309830983198319832f832984098409840984098419842f84298509850985098509851f852f543854085318530905ff432f430904ff3219840984098409840984143104310431043104310904f903f902f9820982098219821843098409840934f983098309830983098319832f321f320,
    0x198509851f951f521852085108510905ff210843098409840934f9830983098309830983198329832f310432043204320432043204320432043208410f410904f913f902f908f98209820982198219830983098309830983198319832f321f32098609860986098609861986386218621f62186208620906f,
    0x19820982098219850985098509850f852f9518520852085108510905ff2109830983098309830983198329832f832f310432043204320432043204320432043208410f410904f913f902f982098209821f98598509850]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_29 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 29) f) : False := by
  let data : Tape := [
    0x1f97387308730873098308731f93198329875f8758750875087519851f951f853753275317530905ff321f8747540754087508750945f874087408740f84043104310431043104310904f903f902ff987f971f9869861f7608760f87698769876706ff9859851f951875087508751f975705f807f908f901f,
    0x175207520905f873087308730873087309830f731f931983287408740874087408741f84098419842f8437431f430904ff32187408740874087408741f84043104310431043104310904f903f902f872087208720872187219875f8758750875087519851f9517521f52175207520905f743098438740934f,
    0x1934f983098309830983098319831f931f83287608760986098609861f86276327631763176307630806ff9879870f872f97187328731907ff321854098509850945f9840984098409840984143104310431043104310904f903f902f8720872087218721f7218750875087508750f7519851f9517521f521,
    0x198509850985098519852f951f543854085318530905ff432f430904ff3219840984098409840f840984143104310431043104310904f903f902f98209820982098219821f98598509850985098509851f9518521f52165206520652065206520652065206520652086208620806f8520905f843098409840,
    0x1902f908f98209820f820982198219830983098309830983098319831f931f321f3209840984098409840f8409841f8429843f421f943f420904f923f9830983098309830983098319831f9319860986098609860f8609862f6328631863186308630f630906f9840984098409840f8409841984298439850,
    0x1934ff9738730873087309830983187329832f3104320432043204320432043204320432043207410f410904f913ff98776307630763076309830873076329832f3109873713ff9869862f8769876761076107610706ff9869862f7608760761076107610706ff985985198528750875075107510705f807f,
    0x175107510705f807f87408740874087408741f840f8427420f4207410f410904f9875f875875087508751985175217520752075107510905ff987872187208720807ff210873087308730873087309830983187329832f3104320432043204320432043204320432043207410f410904f913f743098438740,
    0x143204320432043204320432043208410f410904f913f902f832183218320f42084208420f43243204320934ff9839830923ff982852185218521852185209851f32153215320f530f953523f5321532098318530523f5420f5428540524f85108510905f87218721f9878720f72075217521f52087508750,
    0x185108510905f8410f410904ff3104320432043204320432043204320432043208410f410904f913f902f9820982098209821f9859850985098509850f852983098309831f530f321f853f310523f8520852085108510905ff210843098409840934f9830983098309830983198329832f832f31043204320,
    0x1531075308753513ff975705f807f908f98209820f82098219830983098309830983098319832f32143104310431043104310431043104310f4208410f410904ff310923ff2109830983098309830983098319832983243104310431043104310431043104310531053105310531053105310541054308540,
    0x1f4109843f43274204310904ff320913f912f872087208720f2109875f87587508750f7517510f510752075207521f521905f743098438740934ff9738730873087309830f310f7329875f87587508750f7517510f5107532753075207520905ff320913f912ff9878710f710f985f951f51087508750f310,
    0x1905f843098409840934f98309830983098309831f3109832854098509850945f98409840984098409842f410f843f432f4314310904ff320913f912f872087208721f2108750875087508750f7527510f510752075207521f521905f873087308730873087309830f31098328740874087408740f741f840,
    0x198209820f820f210985098509850985098528510f510852085208521f521905f983098309830983098309832f310f8329860986098609860f860f8628610f6108632863086208620906ff320913f912f982098209820f210f9859850985098509850f951f510852085208521f521]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_30 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 30) f) : False := by
  let data : Tape := [
    0x1974098409842f4217420f420804f723f7430f7439874834f987398739873f873873098309831f732f983f32176408764746f7540f7549875745f98749874f874974043104310431043104310804f703f902ff987f9609860f7608760f87698769876706f9860f98687608760f976f876706f807f908f901f,
    0x1f3214310431043104310504f503f652165218760f960986065216521652176217650706f705f902f98729872f872743074217421834f9873f3217321f873873098309831723f982087217430f7439874834f987398739873f873873098309831f321f32076408764746f7540f7549875745f98749874f874,
    0x17631763076307630f630806ff983f32187408740874087408741f84043104310431043104310804f803f902f8720872087208720982087219875f875875087508751985098517521f52175207520705f9875f87587508750875198509851f985f9309830983175307532f3219853503f9830983175307531,
    0x17621706ff98598509851f75087508750f975874087427541504f705f98509851f852875087508751873087307530f3218753503f705f807f902f87208720872087219820f72187408740874087408741f84098409842f4217420f420804f87308730873087308730f9309830983187608760f761f9609860,
    0x14310431043104310904f903f743098438740934ff9738730873087308730f930f7318732f8329875f87587508750875098509851f852f953753275317530905ff321f8747540754087508750945f8740874087409840f74143104310431043104310904f903ff987f872f986f960f8628760f87698769876,
    0x17520905ff9877630763076307630f630f93098318731f321f3209873723ff986f960f87676217621762076207620706f872187218721807f873087308730873087308731f93098318732f83287408740874087408740984098419842f842f9437431f430904ff32187408740874087408740984098414310,
    0x1842184218421f4208420984043204320934ff9309831923f982087218721f98787208720f720f983f321f930f32087308730723f807f9821875087508750875087519850985175217521f52175207520905f9875f8758750875087509850985187308730f930f530f531f321f320f753523f7521f5217520,
    0x18630f630806f854098509850945f9840984098409840f840984198429843f943f432f430904ff321854098509850945f9840984098409840f840984143104310431043104310904f903f902f842084208420f3204320f432f430f431423ff98498409841924ff982843084218421934ff32183218321f320,
    0x1983098309830f9309831f832f321f320f98598509850985098509851f85298538521f5219843f4218541f420504f8520905f923f843098409840934f98309830983098309830f93098319832865086509850985098509851653265316530653065306521905ff98698609860f860f960f632863186318630,
    0x198309830f930f831983298609860986098609860f861f960f6328631863186308630f630906f984098409840984098409841f84198429843f943f432f430904ff321984098409840984098409841f84143104310431043104310904f903f902f982098209820f82098219821843098409840934f98309830,
    0x17610761076107610706f75107510705ff971f987f9609860f7608760761076107610706f9860f9868760876076107610706f807f908f98209820982098219821f82198609860986098609860f861f960984098409841f84186408641f4216420f420604f86218621f62186208620906f9830983098309830,
    0x143207410f410904f913ff987f971f986f960f8628760f876761076107610706ff9859850f951f7508750875075107510705f8710807f902f87408740874087408741f8409840f930983074304310f3108743413ff9847410f410804f9875f87587508750875198509851f985651065106510651065106510,
    0x17520752075107510905ff987f971872187208710807ff210873087308730873087308731f930f9318732f832f31043204320432043204320432043204320432043207410f410904f913f743098438740934ff9738730873087308730f930f9318732f832f310432043204320432043204320432043204320,
    0x1432043208410f410904f913f902f842084208420852085208520f54254205420945ff98498409841924ff982842184218421f4208420984098414320f930f430423f4320f931423f924f982098218750875087508750f7519850f95175217520752075107510905f9875f8758750875087509850f9517521,
    0x1f98598509850985098509851f95185218520852085108510905ff210843098409840934f98309830983098309830f930f9319832431043104310431043104310431043104310531053105310531053105310531054105430854085108510905f8410f410904ff31043204320432043204320432043204320,
    0x1852085108510905ff210983098309830983098309830f930f9319832431043104310431043104310431043104310531053105310531053105310531054105430853085108510905f8410f410904ff31043204320432043204320432043204320432043208410f410904f913f902f982098209820f8209821,
    0x1905f743098438740934ff9738730873087308730f930f31098329875f87587508750875098507510f5107532753075207520905ff320913f912ff98787108710f7108610f61087608760f976f21087207620612f706f807f9810908f9820982098209821982198509850985098509851f852f95185218520,
    0x18720872087209820f2108750875087508750875275107510f510752075207521f521905f873087308730873087308731f930f31098328740874087408740874098407410f410f843f43274204310904ff320913f912f8720872087209820f2109875f87587508750875098507510f510752075207521f521,
    0x1f930f31087308730f320713f907f912f982098209820f820f210f985985098509850985098528510f510852085208521f521905f843098409840934f98309830983098309830f930f310f832f985985098509850985098528510f5109842f4108540543054204310504ff53285308520905ff320913f912f,
    0x1f620816f912f861086108610f9609860f986826ff4208420f41084109842f8409840824ff21098219820861086108610f9609860f98686208620f620816f912f908f9820982098209821f21098509850985098509851f8528510f510852085208521f521905f987098709872871087108710f71098309830,
    0x198109810842084208420f41084109840f3104310423f924ff982f210982087108710f98787208720f7208721807ff61086108610f986f960f41064106410f641f6426420f42098649864604f641064109842f6408642f420f8649864604f86208620]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_9_31 {f : ℕ → ℕ} (h : Legal 9 f) (m : Match (initial 9 31) f) : False := by
  let data : Tape := [
    0x19820872198219875f87587508750875198509850985187319830983175307532f321f953503f9841984275405421504ff985705f902f987298729872f87298739873f3217321f873873098309831723f972087219821f972902f9870f98776509860756f98509850875087508751f985705f807f908f901f,
    0x18751874087417541504f705f807f872087208720872087219820f721982187308730873087308730873198309831f93287408740874087408741f8409840984198427431f430804ff32187408740874087408741f84043104310431043104310804f803f902f7320873287308730823f8720872087208720,
    0x198749874f8748740984098418743f4217420f420804f723ff982902ff9877620762076207620f6208720f6218721f982902f9860f9868760f87698769876983087308730f63076307631f973603f706f9860f986f7608760f976f8769876706f752075207520752187208721f982702f9850f98587508750,
    0x19872f872742174217421f4207420874098409841f984824f87207430f7439874834f987398739873f87387309830f320f52175217521752187517520f52075307532f5325320705ff983723f87217430f7439874834f987398739873f873873098308731f732f321f32076408764746f7540f7549875745f,
    0x187208720872087218721876087608761f62198607620762076207620f6209830f3216321f6307630623f806f87408740874087408740874198409841f984f4217420f420804ff982902f872087208720872087218721f7219875f875875087508750f7519850f9857521f52175207520705ff982902f9872,
    0x18740f840984143104310431043104310904f903ff9879872f972f8609862f9628760f951875076507651f7656521605ff87698767621706f98509851f951f75087508750f730873075307531f3218753503ff975705ff9849840f840984198428740874087408730f43043204310403f704f807f902f8720,
    0x1f321874087408740874087409840f840984143104310431043104310904f903f743098438740934ff97387308730873087309830873198318732f9329875f87587508750875098509851f951f95298419842754075425430f430504f753275317530905ff321f8747540754087508750945f874087408740,
    0x175217521f52175207520905f9875f87587508750875098509851f95175217521f52175207520905ff987f872f986f860f862876076217621762076207620706f872187218721807f8730873087308730873087309830873198318732f9328760876087618763f8609862f96276327631763176307630806f,
    0x14320934f98309831923f843084218421934f8430843084218421934ff32183218321f320983098319831923ff820872187218721f52175217521985087507520f5209875987598759875705f87208720f720f4219840f8407421f420874087408740724f807f98218750875087508750875198509851f951,
    0x198509851f851f951f952f543854085318530905ff432f430904ff3218640864098609860846f984098409840984098409841f84143104310431043104310904f903f902f84208420842043204320f43284308431423ff9849840f840924ff982f321832183218321832084218421f4208420f43098404320,
    0x1905ff9879870f87198609860f8618760f87676217621762076207620706f8721872187218721907f843098409840934f8430984098409840934f983098309830983098309831f8319832f9328640864098609860846f984098409840984098409841f8419842f942f9858650865098609860856f98509850,
    0x19840f84098419842f842f9429850985098509850985098519852f951f9528542854085318530905ff432f430904ff32198409840984098409840f8409841984243104310431043104310904f903f902f982098209820982098219821f821875087508750f75098509851f851f95175217521f52175207520,
    0x198309830983198319832987098709871873287318730873087308720907ff321f32098409840984098409840f8409841984298439843f4215420542054205420542054205420542054205420542085418520905ff420904f923f9830983098309830983098309831983198329832f9329840984098409840,
    0x1874087408740f8409840984198427410f410804f902f987298729872f872987398739873f321f873873098309831723f97209821f210f972902f9870f987986098608760876076107610706f807f908f982098209820982098219821987098709871f72197218720872087208720907f9830983098309830,
    0x1761076107610706f9860f986f7608760761076107610706f8710807f8720872087208720872198209821f21087408740874087408741f8409840984198427410f410804f902f7320873287308730823f872087208720872098209821f210f874974374307430873087308731983098314310f3104320813f,
    0x1985075217520752075107510705ff210f982902f98729872f872743074217421834f9873f3217321f320873098309831723f872087217430f7439874834f987398739873f873873098309831f321f983f310723ff210f982902ff9877620762076207620f62087208721f210f982902f9860f9868760f876,
    0x1904f913ff9879872f972f98598509851985287508750f97575107510705f985098519852f7508750875075107510705f8710807f902f87208720872087208721f72187308730873087308730873198309831f321f983f310823ff210f982902f8720872087208720872187219875f875875087508750f752,
    0x1872087208710807ff2108730873087308730873087309830983187328732f932f310432043204320432043204320432043204320432043207410f410904f913f743098438740934ff97387308730873087309830f73187328732f932f310432043204320432043204320432043204320432043207410f410,
    0x18750875087508750875198509851752175217520752075107510905f9875f87587508750875098509851873087309830f7317530f3215310f310523f75217520752075107510905ff98776307630763076307630983087308731f3219873f310723ff986f860f876762176207610761076107610706f8721,
    0x1842043204320f4328430f431423ff9849840f840924ff98284308421f420934ff32183218321832084218421f4208420f430984043204320934f98309831923ff421842184218421f4209840f840f320432098319843423f43209831f430423f8720872087209874f974874087408710807f924ff8209821,
    0x1f83243204310f310923f984098409840984098409841f84298309831f43043204310f310423ff421f4208410f410904ff21084308430f43098309830983098309831983298324310f3104320913f98409840984098409840984198429842f94298329832f932f3104320413f8410f410904f902f84208420,
    0x19860f8618760f876762076207610761076107610706f87218720872087208710907ff2109830983098309830983098309831f83198329832f932f310432043204320432043204320432043204320432043208410f410904f913f902f98209820982098209821982184308430f43098309830983098309831,
    0x1f510752075207521f521705ff8747540754087508750745f874087408740f7419840f410f984f3104310f432f320413f7420f420804f912ff97187108710f710f9519850f51087508750f310531075308753513f531087307530513f705f807f9810908f98209820982098209821f82198709870f8719860,
    0x1512f705f807f87208720872087208721f21087508750875087508750875275107510f510752075207521f521905f8730873087308730873087319830f3108740874087408740874087427410f410743043104310834ff983f320813f912f87208720872087208721f2109875f875875087508750f9517510,
    0x1f2109875f875875087508750985075107510f510752075207521f521905f743098438740934ff97387308730873087309830f931f310f8329875f875875087508750985075107510f5107532753075207520905ff320913f912ff987f97187108710f710f9518510f510875087508750f820f21087207520,
    0x1f931f31087308730f320713f907f912f8720872087208720f820f2108750875087508750f751985075107510f510752075207521f521905f8730873087308730873087309830f931f310f832874087408740874087409840f8407410f410f943f43274204310904ff320913f912f8720872087208720f820,
    0x198209821f210f98598539853853085309830983098305310f3105320f3213210913f9850985098509851f9518510f510852085208521f521905f87608760f76098607610761076107610f6108730f7309830f931f31076307630f320613f762076207620806ff98798709872871087108710f71098309830,
    0x19872f21097219720987398739873f310f873873098309832f973713f912f9870f987f31073109831983087308730713f807f908f98209820982098209821f210985098509850985098509852f9518510f510852085208521f521905f9870987098728710871087108710f7108720907f912f982098209820,
    0x1908f9810981098108710871098729872f872f210872076107610f87698607620f620762176217621716f76107610f8769860f986762076207620f620716f912ff98776107610f7618760f87698769876716f76107610f7608760f976f876716ff31073109830873187308730713f807f8710871098729872,
    0x1f8528520f52053109832f3208530513f5410542085405421514f915f912f851085108510851086108610861065106510856ff95198519850f985f21052109821852153109830f3208530513f512f52105210f5215410542085405421514f512f915f87108710f8719870f9877210f82187219820712f807f,
    0x198109810f410841084108410f9849840f840924ff210f410841084108410f9844210421042104210924ff410841084108410f4209840f8404310431032103210423f42104210924ff8208510851085108510f9859850]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_10 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 10) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_11 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 11) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_12 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 12) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_13 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 13) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_14 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 14) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_15 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 15) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_16 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 16) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_17 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 17) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_18 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 18) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_19 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 19) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_20 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 20) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_21 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 21) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_22 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 22) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_23 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 23) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_24 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 24) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_25 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 25) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_26 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 26) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_27 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 27) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_28 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 28) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_29 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 29) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_30 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 30) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_31 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 31) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_32 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 32) f) : False := by
  let data : Tape := [0x1a01f]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_33 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 33) f) : False := by
  let data : Tape := [
    0x1a941f942a943f421fa43f420a04fa23fa980a980a982a960a960a960a96198609860fa62f986a986a986a986806fa930a930a930a931983098309831a940a940a940a940a941f840984098409841f432f430804ff321a940a940a940a940a941f84043104310431043104310804fa03fa08fa02fa09fa01f,
    0x1a921a921a921a930a930a930a931a931f932f321f320a940a940a940a940a940a941]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_34 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 34) f) : False := by
  let data : Tape := [
    0x1fa96a960a960a960a960a961a962f632fa50a952f6509652653065306521605f963196309630f630a06f9540a950a950a45fa940a940a940a940a940a941a941fa41a943fa43f432f430a04ff3219540a950a950a45fa940a940a940a940a940a941a94143104310431043104310a04fa03fa02fa09fa01f,
    0x1a940a940a940a940a940a941f94143104310431043104310a04fa03fa02fa920a921a921a921a930a930a930a930a931a931f932f321f3209740974097409740a940a940a941a941fa417421f4217420f420a04ffa97a970a970a970f972fa71972197219721907fa23fa930a930a930a930a931a931a932,
    0x1a04fa13fa02fa09fa920a921a921f921a970a970a970a970a970f971a930a930a930f9309730a731f732f321f320a973a23ffa71972197219721a07fa930a930a930f930a931f931a932a980a980f981983298319831a08fa940a940a940a940a940a940a941f941fa41a943fa43f432f430a04ff321a940,
    0x143104310431043104310f4209410f410a04ff310a23ff210a930a930a930a930a931a932a93243104310431043104310431043104310431043105310531053105310531053105310531054105430954095309510a05f9410f410a04ff310432043204320432043204320432043204320432043209410f410,
    0x1a93243104310431043104310431043104310431043105310531053105310531053105310531054105430954095309510a05f9410f410a04ff310432043204320432043204320432043204320432043209410f410a04fa13fa02fa920a921a921a930a930a930a930a931a932f32143104310431043104310,
    0x1a920a921a921a930a930a930f930a931f932f3214310431043104310431043104310431043104310f4209410f410a04ff310a23ff210a930a930a930f930a931a932]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_35 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 35) f) : False := by
  let data : Tape := [
    0x1a960fa60a962fa62f840fa40a941f640864086426431f430604f8632863186318630a06ff3218540a9549850a45f98409840984098409840f840fa40a94143104310431043104310a04fa03ffa98fa80fa82a970a972fa729870a950a9519850f750875087529875f875705ff987807f908fa02fa09fa01f,
    0x1a970f9729870872187218721807f9821908f9830983098309830a9309831a9319832fa32987098709871f873a970a972fa72873287318731907ff321984098409840984098409840a940fa40a94143104310431043104310a04fa03f9830983098309830a9309831a9319832fa32a986f986986098609860,
    0x143204320a34fa930a931a23fa920fa20982198219821fa8098209820908fa92198609860986098609861a960fa60f962862186218621f62186208620a06f9830983098309830a9309831a931f932f321f320a986f986986098609860a960fa60f962a96386218621f62186208620a06fa23ffa98fa80fa97,
    0x1a08fa930a930a930a930f930a931f931a932fa3298709870f870a970a970f971f9738732873287318731907ffa98a980f981fa80fa829832a08ff3219540a950a950a45fa940a940a940a940a940a940fa40f94143104310431043104310a04fa03fa02f9321fa939320942194219421f4209420f430a940,
    0x1fa42a950a950a950a950a950a950a951a952a953fa52f5439540f5329530a05ff432f430a04ff321a940a940a940a940a940a940a941fa40a94243104310431043104310a04fa03fa02fa920a920fa20a921f92198709870f870a970a970f97187218721872187218720907ffa98a980f981fa8098219821,
    0x1f410604f86108610806f908fa02fa09fa920a920fa20a921a980a980a981f821fa8098209820a08fa980a980a981a960a960a960a960a86098609861f98686218621f62186208620806ffa8098219821a08fa930a930a930a930a931a931a932a932fa32a940a940a940a940a940a940a941fa40a942a942,
    0x19832fa32f3104320432043204320432043204320432043204320432043208410f410a04fa13f9830983098309830a930f83198329832fa32f3104320432043204320432043204320432043204320432043208410f410a04fa13ffa98fa80fa82fa96a960fa60a962986098609862f8409840984086406410,
    0x19320942194219421f4209420f430a94043204320a34fa930a931a23fa920fa20a92198609860986098609861a960fa60fa62862186208620862086108610a06fa986f986986098609860a960fa60fa62862186208620862086108610a06ffa98fa8098219820908ff2109830983098309830a930a9319832,
    0x1a02fa920a920fa20a921a930a930a930a930f930a931f932f32143104310431043104310431043104310431043104310f4209410f410a04ff310a23ff210a930a930a930a930f930a931a932a932fa32f3104320432043204320432043204320432043204320432043209410f410a04fa13fa02f93219321,
    0x18632863086208620a06ff320a13fa12ffa98fa8098109810908fa09fa920a920fa20f921a960a960a960a960a960f961fa60fa62962196219620962096109610a06ff210a930a930a930a930a931f931a932a932fa32f3104320432043204320432043204320432043204320432043209410f410a04fa13f,
    0x1a982981098109810a08fa12f98709870f871fa978710871087108710f71098209820fa20f21087208720a12f907f98209820fa20f210a986f986986098609860a960fa6086108610f61086208620f6208621a06f9830983098309830a9309832f310f932a986f986986098609860a960fa6086108610f610,
    0x1a980a980a820a820fa20f210a982a982a12f9810981098109810a08fa920a920fa20f210fa96a960a960a960a960f960fa6096109610f61096209620f6209621a06f98709870f870a97087108710871087108710f7108720907ffa98a980]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_36 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 36) f) : False := by
  let data : Tape := [
    0x187208720a92098209820982187608760a960fa96986098609861fa8676217621806fa02ffa9798729872f872a9209720982098219873987398739873f87387309730983098317640a960746f987498749874a9409740974098409841f432f430804ff321a973703fa02f9870fa87f987807f908fa09fa01f,
    0x1945f9840a940f84143104310431043104310804fa03fa02ffa98876087608761a96098609860fa86f986a986a986a986806f872087208720a9209820f721fa929875f875875087508750a95098509850985298309830983175307532f3219853503ff985a985705fa02ffa979870f987a987a987807f8720,
    0x1a985945fa984a984a984f984854385438542f541f5409850fa50a950945f9840a940f8419842984387509875857f8650f865a986856fa985a985f9859850fa50a950f852a953f543854085318530905ff432f430804ff3218540f854a985945fa984a984a984f984854385438542f541f5409850fa50a950,
    0x1832098309830a930a23f9820a9209821f821fa92a983a983f98384328432f43184318430a9439840a940834f98309830a930f8319832865086508650f65186539850fa50a950653265316530653065306521905f8760f876f987867fa986f9869860a960fa96f6328631863186308630f630806f8540f854,
    0x18631863186308630f630806fa986f9869860986098609861a960fa96f963f840a9409842f640864086426431f430604f8632863186318630806ff3218540a8549850945f98409840984098409840f840a940984243104310431043104310904fa03fa02f8321f3208320a83298309830a23f832183218321,
    0x1431043104310904fa03fa02f982098209820a9209821876087608760986098607621a96076207620762076207620f620a930f3216321f6307630623f806ff98798709871f721fa978720872087208720807ffa92983098309830983098309831a93098329832a986f9869860986098609861a9608632f632,
    0x1a930983298329860986098609860986098619862a9608632f6328631863186308630f630a06f9840984098409840984098409841a94098429843f843985098509850985098509851fa50a950f853a9538542854085318530905ff432f430904ff3219840984098409840984098409841a940984243104310,
    0x1a940a940834f84318430a940a940a941834fa930f930a9319830983098319832f321fa94854185408540a950fa50845fa940a940a941f84043104310431043104310804f803f908fa02f982098209820a92098219870987098718721f721fa978720872087208720907ffa92983098309830983098309831,
    0x1a06ff432f430a04ff3218540a9549850a45f984098409840984098409840a9409841f94143104310431043104310a04fa03ffa98f981fa97a970f9719870f987a987a987a987807fa970f9719873987398739873a93087309730983098319831f973f321a973a03f98709872f987a987807ffa9384308430,
    0x1431043104310a04fa03f98309830983098309830f9309831f9319832a986f986986098609860a960f960f9618632f6328631863186308630f630a06f8540a9549850a45f984098409840984098409840a9409841f941a942f843a986f986986098609860a960f960f961a9638643864286408640f6408630,
    0x1f62186208620a06ffa98f981fa8298219821908f9830983098309830f830f9309831f93198329860986098609860f860a960f960f9618632f6328631863186308630f630a06f98709870f8709873a970f971f9738732873287318731907ff321984098409840984098409840f840a940a941f94143104310,
    0x1a92098219821fa989820f820f42184218421a940a940f42098409840984143209831423f824f84218421a940a940f420f840984098409841824f908fa921f9219860986098609860f860a960f960f961fa62862186218621f62186208620a06fa986f986986098609860a960f960f961fa62862186218621,
    0x19540f5329530a05ff432f430a04ff3219540a950a950a45fa940a940a940a940a940a940a941a941a94243104310431043104310a04fa03fa02f94219421f420942094204321f32043209430a930f930a23fa940a940a941f941a24f9421942194219421f4209420a940a940a941f9414320a931423fa24f,
    0x1a932a93297609760a960a960a960a960a9617632763176317630763076307630f630a06ffa97a970a970a970a971f9739732f732973197319730907f9540a950a950a45fa940a940a940a940a940a940a941a941a942a942a9439650a960a960a56fa950a950a950a950a950a950fa50a952a953a954f543,
    0x1872087208720807f98209820a08fa930a930a930a930a930a931a931a932fa32f321f3209540a950a950a45fa940a940a940a940a940a940a941a941a942fa42a943f421542054205420542054205420542054205420542054205420542095419520a05ff420a04fa23fa930a930a930a930a930a931a931,
    0x1a950a951fa50a952a953f954f543954095319530a05ff432f430a04ff321a940a940a940a940a940a940a940a941a941a94243104310431043104310a04fa03fa02fa920a920a920a921a921987098709870a970a9708721f72187208720872087208720907ffa98a980a981f821a970a971f72198709871,
    0x1f973fa729721972197219721a07fa23fa930a930a930a930a930a931a931a932a932a960a960a960a960a960a961a962f963a940a940a941a94196409641f4326430a9646421604ff6329631963196309630f630a06fa940a940a940a940a940a940a940a941a941a942a943a943a950a950a950a950a950,
    0x1f2109873987398739873f873873097309830f732f310f973713fa02f9870fa87f987807f908fa09fa920a920a920a921a921a980a980a9819821f821a9719721f72198709870872087208720807f98209820a08fa930a930a930a930a930a931a931a932fa32f321f320a970a970a970a970a970a971a973,
    0x1f761a96098609860fa867610761076107610806f872087208720a92098209821f2109875f875875087508750a9509850985098529840f84275405410f410504f75107510705fa02ffa979870f987a9878710807f87608760a960fa96986098607610761076107610806ffa9798729872f872a92097209820,
    0x18430a9439840a940834f98309830a930983298324310431043104310431043104310431043104310431053105310531053105310531053105310531054105430853085108510905f8410f410804ff3104320432043204320432043204320432043204320432043208410f410804fa13fa02ffa9887608760,
    0x18321f3208320a83298309830a23ff32183218321832098309830a930a23f9820a9209821a983a983f983f4328432843284318430a9439840a940834f98309830a930f832f32143104310431043104310431043104310431043104310f4208410f410804ff310a23ff210a983a983f9838432843284328431,
    0x186108610806ff210983098309830983098309831a930983298324310431043104310431043104310431043104310431053105310531053105310531053105310531054105430853085108510905f8410f410904ff3104320432043204320432043204320432043204320432043208410f410904fa13fa02f,
    0x1a920f320f421f2109832302f84304310f3109843413f5410541054105410541054105410541054105410654065106510651065106510651065409865a9648650864086408610a56f854085108510905f8410f410904f982098209820a920f821a986f986986098609860f861a960fa968621862086208620,
    0x143104310431043104310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff3109740fa74a974fa97a970947f4320432043204320432043204320432043204320432043209410f410a04fa13fa02f9840984098409840984098409841a940a941fa94a9309820,
    0x15430a45ffa94953095309530f541954096309630963096409640a96065406530a56fa950a35fa34ffa9394329432f4319431943095319531953095309540f54354305430a45fa940a940a34f943294329432943294319430a940a940a941a34fa930f930a931a932a9324310431043104310431043104310,
    0x1f960f9628621862186208620861086108610a06f98309830983098309830f930a931f932f321431043104310431043104310431043104310431043104310f4208410f410a04ff310a23ffa98f982fa97a970f97298708721872087208710807f98219820908ff210943194309430953095309530f5435430,
    0x1f4209420a940a940a34f9421942194219421f4209420432043204320a34fa930f930a931a23fa9209821982198219820f820a970972087209870fa94f421a940a940f4209840874087409874724ff9878710807fa960f960f6208620986098609860fa868610826f908fa9219860986098609860f860a960,
    0x15430954095309510a05f9410f410a04ff3109540a950a950a45f4320432043204320432043204320432043204320432043209410f410a04fa13fa02f9321f32094219421f42094209420432043204320a34f94219421f420942094209430a94043204320a34fa930f930a23ff32193214320432043209421,
    0x196319630f6309620962096109610a06ff321431043104310431043104310431043104310431043104310f4209410f410a04ff310a23ff210a930a930a930a930a930a931f931a932a93243104310431043104310431043104310431043104310431053105310531053105310531053105310531053105410,
    0x143104310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff310a9404320432043204320432043204320432043204320432043209410f410a04fa13fa02fa920a920a920a921f921a930a930a930a930a930a931f931fa96a960a960a960a960a960f961f632,
    0x1a930a930a930a930a930a931a932a940a940a940a940a940a940a940a941a942f432f430f421f420a34ff321431043104310431043104310431043104310431043104310f4209410f410a04ff310a23ff210a930a930a930a930a930a931a932a932a9324310431043104310431043104310431043104310,
    0x1fa92a12f8321f3208320a83298309830a23fa983f3218321832098309830a930a23f9820a920f210a983a983f983f43284328432f4318430a9439840a940834f98309830a930f310fa93f3213210a13ffa92a12ffa9898109810908fa09fa920a920a920a921a980a980a981f8219820982098209820a08f,
    0x1a13fa12ffa9887208720f7209820f210f982a982a12ffa97a970fa71871087108710f710a987807f981098109810908f982098209820a920f21098309830983098309830f831a930f310fa93f3213210a13ffa92a12f982098209820a920f210983098309830983098309831a930f310fa93f3213210a13f,
    0x18710871087108710f7109820f820a921f21087208720712f907f982098209820f821f210a986f986986098609860a960f960861086108610f61086208620f6208621a06f98309830983098309830f9309832f310fa32a986f986986098609860a960f960861086108610f6108632863086208620a06ff320,
    0x1f210a930a930a930a930a930a931a932f3104320432043204320432043204320432043204320f410943043104310a34ff3213210a13fa930a930a930a930a930a931a932f310fa32fa96a960a960a960a960a960a962a96396109610f6109632963096309620a06ff320a13fa12f98709870f870fa978710,
    0x1a910a910a910981098109810fa98f61086108610a96098609860fa86f986a986a986816f8710871098729872f210a92097209820a12f9870fa87f987807f908fa09fa980a980f981a970a970f97198708710871087108710f710a987807f9810981098109810a08fa920a920a920a921]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_37 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 37) f) : False := by
  let data : Tape := [
    0x1a9328540a8549850945f98409840984098409840f840a940a940a941a942a943f432f430904ff3218540a8549850945f98409840984098409840f840a940a94043104310431043104310904fa03fa02ffa81a980fa98fa71a970a9719870a9609860f7608760f876a976f986706ff987807f908fa09fa01f,
    0x1a941a942a943f432f430904ff3219840984098409840984098409841a940a94043104310431043104310904fa03fa02f9820982098209820a920a920fa21a986f9869860986098609861a960a960a96186218621f62186208620806f8430984098409840934f983098309830983098309831a930a930a931,
    0x1a940a940a941a941f84098409840984198429831f43043204310403f804f908fa02ffa919820982098209820a920a920fa219850985098509850985098519852a950a950a9518521f521fa958520905f9830983098309830983098309831a930a930a931a9329840984098409840984098409841a940a940,
    0x14310a04fa03ffa98a981fa81a970a971fa7198709871f987a987a987807fa971fa71fa949874a940a940a94187409740984098409841f974a974804f98709870a930a930a9319830f730873087318732f321a940a940a941a941984043104310431043104310704f703ff987807f85408540a950a950845f,
    0x1863186308630f630a06f8540a9549850a45f984098409840984098409840f8409841a941fa41a942a943a986f986986098609860f860a960a961fa61fa628643864186408640f6408630a06ff432f430a04ff3218540a9549850a45f984098409840984098409840f8409841a941fa414310431043104310,
    0x198509850985098509850a950a950a951fa51a953a9548542854085318530a05ff432f430a04ff3219840984098409840984098409840a9409841a941fa4143104310431043104310a04fa03f98309830983098309830f83098319831fa319832a986f986986098609860f860a960a961fa618632f6328631,
    0x1fa98a981fa81fa96a960a960a961f8609860986086218621f62186208620806f98219821908f98309830983098309830a9309831a931fa31f83298609860986098609860a960a960a961fa618632f6328631863086308630f630a06f9840984098409840984098409840a9409841a941fa41a942a9439850,
    0x19840984098409841824f8421a940a940a941f420f840984098409841824f908fa921fa21987098709870fa97a970a971872187218721872187218720907fa986f986986098609860f860a960a961fa619830983098309830f8309831f63086308631f321f320a963623f862186218621f62186208620a06f,
    0x1a940a941a941fa4143104310431043104310a04fa03fa02f9421f42094209420fa944321432043209430a930a930a23fa940a940a941a941a24f93219321f320942194219421f42094209430432043204320a34fa930a930a931a23fa920a920982198219821a9819820f820f4218421a940a940a941f420,
    0x1a960a960a961a962fa61fa62f6329631963196309630f630a06f9540a950a950a45fa940a940a940a940a940a940a940a941a941fa41a943a943fa96a960a960a960a960a960a961a962fa61fa62fa64964296419640f6409630a06ff432f430a04ff3219540a950a950a45fa940a940a940a940a940a940,
    0x1a960a960a961a962fa619631963196309630f630f4329430f6409640634f9620a06ff321f3209860986098609860a960a960a961a962fa61f963862186218621f62186208620a06ffa98a980a981f983fa81982198219821a08fa23fa930a930a930a930a930a930a931a931fa31a932fa96a960a960a960,
    0x1a960a960a960a960a960f960a961a962fa61fa62fa64964296419640f6409630a06ff432f430a04ff321a940a940a940a940a940a940a940f940a941a942fa4143104310431043104310a04fa03fa02fa920a920a920a920a921a921fa21a930a930a930a930a930a930a931a931fa31fa96a960a960a960,
    0x15420542054205420542054205420542054205420542054205420542095419520a05ff420a04fa23fa930a930a930a930a930f930a931a931fa31a932a960a960a960a960a960f960a961a962fa619632f6329631963196309630f630a06fa940a940a940a940a940a940a940f940a941a942fa41a943f943,
    0x1a921a921fa21a930a930a930a930a930f930a931a931fa31a940a940a940a940a940a940a940f940a941a942fa41f4329430f4215420542054205420542054205420542054205420542054205420542095419520a05fa34ff321f320a940a940a940a940a940a940a940f940a941a942fa41a943a943f421,
    0x1432043204320432043204320432043208410f410804fa13fa02fa980fa988760a970867fa962862086208620a92098209820f210f864864086408640a940f8409840984098426410f410804fa02fa960a96098609860fa96f8409840984086406410f410604f86108610806f908fa09fa920a920a920f920,
    0x1432043204320432043204320432043208410f410904fa13fa02ff98283218321f3208320a83298309830a23fa983f32183218321832098309830a930a23f9820a820a920fa82f210a983a983a983f98384328432843284318430a8439840a840834f98309830a930a9309832a932f3104320432043204320,
    0x1f3104320432043204320432043204320432043204320432043208410f410904fa13fa02f9820982098209820a920a920a986f986986098609860f861a960a960862186208620862086108610806ff2108430984098409840934f983098309830983098309831a930a9309832a932f3104320432043204320,
    0x186418642f8409840984098426410f410804ff960fa96fa62986098609860f8409840984086406410f410604f86108610806f908fa02f9820982098209820a920a9209840984098409840984098409841a940a940a941f421f4208410f410904ff2109830983098309830983098309831a930a9309832a932,
    0x1983087324310f3104320a13f8740874087408740f840984098419842fa847410f410804ffa979870f987a987a9878710807f87408740874087408740f74198409840984198427410f410804ffa979873987398739873f8738730973098309831f832f310a973713f98709872f9878710807f864086408640,
    0x153105310531053105310531054105430853085108510905f8410f410804ff3108540f854a985945f4320432043204320432043204320432043204320432043208410f410804fa13ffa98874087408740874087408741f840984098419842fa847410f410804ff874974374307430873087308730f9309830,
    0x1945f4320432043204320432043204320432043204320432043208410f410904fa13fa983a983f98384328432f43184318430a9439840f840834f8432843284328432843184309840f840f841834f9830f930f831983298324310431043104310431043104310431043104310431043105310531053105310,
    0x1432043204320432043204320432043204320432043208410f410904fa13f983098309830983098309830f930983298329832431043104310431043104310431043104310431043104310531053105310531053105310531053105310531054105430853085108510905f8410f410904ff3108540a8549850,
    0x18760876087609860986076217620762076207620f6207610761076107610806ff98798709871f7218720872087208720f7208710807ff821fa98982098209820908ffa92f21098309830983098309830f830f93098329832983298709870f870f873873287328732f732873087308710907ff31098404320,
    0x1f431423ffa9498209820fa82fa98984198409840908f924ff82098209820fa988621f62086208620f8609860fa86f986a986a986826f842184218421f42084209842984098409841824f84218421f4208420f842f84098409840824f908fa92098709870f870872187208720872087208720f7208710907f,
    0x15420f543524f5420524f925fa23f93219321f32094219421f42094209420432043204320934fa932f5209520952095209531f530f953a950fa95f5325320935ff930a23f9421942194219421f4209420fa4243214320f432f93054305430952195209520f5439541a95054205420945f423f43204320f930,
    0x19740fa74a974fa97a970947f97409740a974fa97a970f971947f4320432043204320432043204320432043204320432043209410f410a04fa13fa02f93219320f420942094209420432043204320934fa932f42094209420942094319430a943f4324320924f952095209520f5319531f530f953a950fa95,
    0x1953095309540f54354305430a45fa940a940a34f943294329432f43194319430a940a940a941a34fa930a930a931f931a932a93243104310431043104310431043104310431043104310431043105310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff310,
    0x1a960f961fa628621862186208620861086108610a06fa986f986986098609860f860a960f961fa628621862186208620861086108610a06ffa98f981fa82982198209820908ff210963096309630643164306430f64396409640a34ffa96a960a960f961a962a36ffa93943294329431f43094309531f530,
    0x1432043204320432043204320432043204320432043209410f410a04fa13fa02f9421f42094209420fa944321432043209430a930a930a23fa940a940a941f941a24f93219321f320942194219421f42094209430432043204320a34fa930a930a931a23fa920a920a921f92198609860986098609860a960,
    0x1431043104310f4209410f410a04ff310a23ff210a930a930a930a930a930a930a931a932a932a93243104310431043104310431043104310431043104310431043105310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff3109540a950a950a45fa9404320,
    0x143204320432043204320432043209410f410a04fa13fa02fa920a920a920a920a921987098709870a970a970872087208720872087208720f7208710907ffa98a980a981f8219820982098209820a08fa930a930a930a930a930a930a931a932fa32f3214310431043104310431043104310431043104310,
    0x143104310f4209410f410a04ff310a23ff210a930a930a930a930a930f930a931a932a932a93243104310431043104310431043104310431043104310431043105310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff310a940a94043204320432043204320,
    0x17532753075207520705ff320a13ff98798728710871087108710f7108720807fa12ffa98981098109810908fa910a09fa920a920a920f920a921a980a980f980982198209820982098209820a08fa930a930a930a930a930f930a931a932fa32f32143104310431043104310431043104310431043104310,
    0x1f210fa92876087608760f76298607610761076107610f61087309830f9308732f31076307630f320613f762076207620806f87308730873087308730f730f9308732f310f874a9748740874087408740f740f840a9417410f410743043104310834f9875f875875087508750f7509850a95075107510f510,
    0x1f310a986f986986098609860f861f960861086108610f6108630f63086206310806fa986f986986098609860f861f960861086108610f6108632863086208620806ff320a13fa12ff420842084208420f984a9429840f840a941824f84218421f4208420842098429840f840a941fa94824ffa829820a920,
    0x187108710f710a987807f9810981098109810908f982098209820f820a920f210fa9298709870f8709840984098409840984098409740874087417410f410987498747420f420904f87108710871087108710f7108720907fa12f9820982098209820a920f210fa92983098309830983098309830f9309832,
    0x18610f61086208620f6208621a06f87608760876098609860f86076107610761076107610f6109830f830a9318732f31076307630f320613f762076207620a06ff9879870f870a97087108710871087108710f7108720807fa12ffa98872087208720a920a821f210a982a982a12ffa97a970f98787108710,
    0x1f410943043104310a34ffa96a960a960a960a960a960f961a962f96396109610f6109632963096309620a06ff320a13fa12f987098709870fa97a97087108710871087108710f7109820a920a921f21087208720712f907f982098209820f820a921f210a986f986986098609860f860a960a96286108610,
    0x198109810a08fa920a920a920a920f921f210a930a930a930a930a930a930f931a932f31043204320432043204320432043204320432043204320f410943043104310a34ff3213210a13fa930a930a930a930a930a930f931a932f3109540a950a950a45fa940a940a940a940a940a940a940f941a942a942,
    0x1f210862098209820a12f986098609860f210a92098208620612ffa86816f908f981098109810a980fa98861086108610a96098609860fa96f210a92098208620612ffa86816f908fa09fa980a980f980a940a940a940a940a940a940a840a840984098408410f410f984a984a984a984a04f981098109810,
    0x19621a962a9606210621062106210926fa921a920a920a12fa09ff910a910a910f81098109810fa98862086208620f210f8209820fa92a12ff61086108610f8609860fa86f986a986a986a986816f8710871098729872f872f21087209820fa92a12f9870fa87f987a987807f861086108610986298629862,
    0x16210621062106210a26f981098109820fa9898219821f821908fa92098109810a983a983f310831098319830f930f832f32086108610861086109860f960fa9686208620f6208630f630816fa13ffa98982098209820908fa12f9420f410941094109410a942a941a940924ff21096109610961096109610,
    0x1fa62f620f6309631963163206320a16ff3213210a13f98109810fa98f982f5108510851085108510a950a950985098508520f520f985a985815f982098209820908fa12ff3219320f3109310f4209420f410941094109430431043104310924ff931a23ff210961096109610961096109620fa62f960fa96,
    0x1a910a910f3219320f3109310a930a930a23ff210a920a920f43194309430f41094109410a34ffa93f3109310a930a930a93296109610961096109610a960a960]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_38 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 38) f) : False := by
  let data : Tape := [
    0x19830a830a930a931a932a984a984a984a984f984854385438542f541f5409850a850a950945f9840a840a940a940a941a942f432f430804ff321a984a984a984a984f984854385438542f541f5409850a850a950945f9840a840a94043104310431043104310804fa03fa02fa980a980fa98908fa09fa01f,
    0x1a983a983a983a983f98384328432f43184318430a8439840a840834f98309830a830a930a931f321f320a984a984a984a984f98485438543f542f541f5409850a850a950945f9840a840a940a940a941f421a943f420804fa23fa983a983a983a983f98384328432f43184318430a8439840a840834f9830,
    0x1a96086218621f62186208620806f8540a8549850945f98409840984098409840f840a940a940a940a941a942a931a932f43243204310403fa932f43043204310403f904fa02fa982f982832183218321f3208320a83298309830a23fa983f321832183218321832098309830a830a23f9820a820a920f821,
    0x19840984098409841a940a940a940a941a942f432f430904ff3219840984098409840984098409841a940a94043104310431043104310904fa03fa02f98209820982098209820a920a920a986f9869860986098609861a960a960a960862086208620f620fa96806fa986f9869860986098609861a960a960,
    0x1f987a987807fa970a971fa9798709870fa87807f908f98209820982098209820a920a9209870987098718721f721a9708720872087208720907f986098609860986098609861f862a960a960a96086218621f62186208620806f98309830983098309830983098309831a930a930a931a932984098409840,
    0x15420542054205420542085418520905f9832a932f43243204310403f402ffa94804fa980fa9887208720872087208720a9209820f921982187408740874087408740a940984098409841984298319831743143204310403ffa94804fa02fa970a9719870fa50a950a9509850875087519875f875f975705f,
    0x18641864086409860f960a960a961846f9840f840a940a940a941a930f9318430a943984398434310403fa9209821f420f421f9319832f43187509875857fa985a985a985f98598509850a950a950a951a9528542854085318530905f43204310403f402f9821f92154205420542054205420542054205420,
    0x18430984098409840934f983098309830983098309830f930a930f9319832a932a986f9869860986098609861f960a960a961a963fa968632863186318630806ff3218540a8549850945f9840984098409840984098409841a940a94043104310431043104310904fa03fa02fa984a984a984a984f9848641,
    0x198609860986098609860f8609862f960a960a961a963fa968632863186318630806ff321984098409840984098409840f8409841a940a94043104310431043104310904fa03fa02f98209820982098209820a9209821f921a986f9869860986098609861f960a960a961862186218621f62186208620806f,
    0x1974097409840984198425421804fa02ffa509875f8759750975098509851f975a975705f98709870fa87807f908f9820982098209820f820a9209821f92198609860986098609860f8609862f960a960a961862186218621f62186208620806f983098309830983098309830f830f930a930f9319832a932,
    0x1a94087409740984098409841f974a974804f9870987098609860f7608760fa86f876a976706ff987807f873087308730873087309730983098309831a973a973a973803f9875f8758750875097509750985098509851a975a975705f7520752075207520f520752197209820982175407540f540a940f874,
    0x198739873f87375317531f53075308750985098509851735f8730973098309831f973a973a973a973703f98709871f987a987a987807ffa97f8749743743074308730873087309730983098309831a973a973a973803f87408740874097409840984098409841a974a974804f76408764746f987498749874,
    0x1867ff7608760fa979870867f873087308730873087308730863076309830f831f7638763876387638763a03f8761f8769870f987867ffa9698609861f986a986a986a986a986a986806f876087608761fa96f86098609860fa86f84098409840764076407641fa84604ff986a986a986806ffa9798739873,
    0x1a984a984a984f9848543854285428541854098509850fa50945f98409840a9409841984243104310431043104310804fa03fa02ffa9886408640864086408641f641a940984098409841fa849865865086508650f6518654fa50985098509851a95465406540a985a985605ff984a984804f8760f876fa97,
    0x18631863186308630f630806f8540f854a985945fa984a984a984f9848543854285428541854098509850fa50945f98409840a94098419842a942f84387509875857f8650f865a986856fa985a985f98598509850fa509852f852f853a9548542854085318530905ff432f430804ff3218540f854a985945f,
    0x186208620806fa983a983f9838432f4318431f4308430a94398409840834f84328432843284318431843098409840a940834f98309830a9309831983298328650865086508651865298509850fa5098526532653265316530653065306521905f8760f876f987867fa986f986986098619862a9628632f632,
    0x1f72198509850fa50f85287508750875075207520a975a975705f8720872087208720807f8650865086508651f65298509850fa509852a952652165216521652065206520905f8760f876f987867fa986f98698609861f862fa6298409840a940984186408641fa64f4216420f420604f862186218621f621,
    0x1f321632076407640764076407640874087409840a9406421f42198436420f420f4324320804f76407640764076407640874087409840a9406421f42187436420f4206431f430804fa23ff87687608760986076217621f62176207620762076207620f6209831f3216321f6307630623f706ff98798718721,
    0x14310904fa03fa02f8420842084208420f984a94298409840a940824f8421f420842084208420984298409840a9409841824ffa829820982098219821876087608760f762986076217621f62176207620762076207620f6209831f3216321f6307630623f806f7630763076307630f63087309830a9309831,
    0x1863186308630f630806f8540a8549850945f984098409840984098409840f840a94098429842a942a943a986f986986098609860f86098629863a962f9638643864186408640f6408630806ff432f430904ff3218540a8549850945f984098409840984098409840f840a940984298424310431043104310,
    0x1f974a974704f8720872087208720807fa986f986986098609860f8609862fa96fa629830983098309830f830a930f63086308631f321f320a963623f862186218621f62186208620806f983098309830983098309830f830a930983198329832a986f986986098609860f8609862f863a9628632f6328631,
    0x1984098409841a9409842f84243104310431043104310904fa03fa02f9820982098209820f8209821982187608760876098609860f86076217621f62176207620762076207620f6209831f3216321f6307630623f806ff9879870f87087218721f7219840984098409840f840a940f842874087408741f420,
    0x198329832f8329860986098609860986098609861f862fa96a9628632f6328631863086308630f630a06f98409840984098409840984098409841a9409842f842a942a9439850985098509850985098509851fa50f852a952a953a9548542854085318530905ff432f430904ff32198409840984098409840,
    0x187208720907f9830983098309830983098309831a930983298329860986098609860986098609861f863fa9686328631863086308630f63086208620a06ff321f320986098609860986098609860986198639863fa62a963862186218621f62186208620a06fa23f9830983098309830983098309831a930,
    0x19640fa96a960a960a961a962a46f954395439542954295419540a950a950fa50a45fa940a940a941a941a94243104310431043104310a04fa03fa02f9820982098209820982198219821987098709870983098309830983098309730f7308730f731f321f87398739873a23f87218721f721872087208720,
    0x19870f987873287318731807fa960a960a961a962f8609860986098618632863286318630806f98329832908ff3219740fa74a974fa97a970947f97409740a974fa97a970a971947f964096409640a964fa96a960a46f96409640964065406540f65496509651645ffa96a960a960a46ffa94964196419640,
    0x18530a05ff432f430a04f8540a9549850a45f9840984098409840984098409840a9409841a941f8429843a943a986f9869860986098609860a960a961a962a963f9648643864186408640f6408630a06ff432f430a04ffa98a981fa97a970a9719870f987a987a987873287318731807fa970a971a9729870,
    0x1a960a961a962f9638632f6328631863086308630f630a06ffa98a981fa97a970a9719870f98787328731873187308730807f9832983198319831908f9840984098409840984098409840f840a940a941a941a9429843a943985098509850985098509850a950a950fa50f951a952a953f954854285408531,
    0x1f5439540a940534fa950a950fa50a35f95319531f53095309530a953a950a950fa50f951a35f9432943294329432943194319430a940a940a941a34fa930a930a931a931a932a93298609860986098609860a960a960a961a96286328632f6328631863086308630f630a06fa986f9869860986098609860,
    0x1a9719870f987a9878721872187218720807ffa96a960a960a961a96298609860a940a9419840984086408641f4216420f420604f86218621f62186208620806f982198219821908f963096309630f43064306430f64396409640a34ffa96a960a960a961a962a36ffa939531953095309530fa9554305430,
    0x19860a960a960a961a962fa629830983098309830a9309831f63086308631f321f320f963623f862186218621f62186208620a06fa986f9869860986098609860a960a961a962fa629830983098309830a9309831f63086308631f321f320f963623f862186218621f62186208620a06ffa98a981fa97a970,
    0x1872087208720907f876087608760986098609860a96076217621f62176207620762076207620f620a931f3216321f6307630623fa06ff98798709870a97087218721f72187208720872087208720807ffa98a9819821f821a9719721f72198709870872087208720807f98209820908f9860986098609860,
    0x1fa94f3204320432094309431a930a23f43204320f4329430a930423fa940a940a941a24f94219421f4209420942043214321432094309431a930a930a23fa942a940a940a941a941a24f932193219321f320a932a930a930a931a23fa920a920a921a921987098709870fa97a97087218721f72187208720,
    0x1a950a950a950f950fa50a952a953f9536543a960a960a960a960a960f960a961a962f963f6549651f65096419640a56ff543954095319530a05ff432f430a04ff3219540a950a950a45fa940a940a940a940a940a940a940f940a941a942a94243104310431043104310a04fa03fa02ff420942094209420,
    0x1a930a930f930a931a931a932a932fa96a960a960a960a960a960f960a961a962a940a940f940a941f640f641f642f4326430a9646421604f9632f6329631963196309630f630a06f9540a950a950a45fa940a940a940a940a940a940a940f940a941a942a942a943f9439650a960a960a56fa950a950a950,
    0x1a961f963fa629631963196309630f630f4329430f6409640634f9620a06ff321f3209540a950a950a45fa940a940a940a940a940a940a940f940a941a942a943a943a943f42154205420542054205420542054205420542054205420542054205420542095419520a05ff420a04fa23fa930a930a930a930,
    0x1f72187208720872087208720907ffa98a980f98098219821f821a930a930a930a930a930f930a9319830983098309831a950a950a950a950f950fa50a9539850985098508520852085318530805f823f98209820a08fa930a930a930a930a930a930f930a931a931a932fa96a960a960a960a960a960f960,
    0x1a960a960a960a960a960a960a961a962a963a964f6549651f65096419640a56ff543954095319530a05ff432f430a04ff321a940a940a940a940a940a940a940a940a941a941a942a94243104310431043104310a04fa03fa02fa920a920a920a920f920a921a921987098709870a970a970f97087218721,
    0x1a941f640f641f642f4326430a9646421604f9632f6329631963196309630f630a06fa940a940a940a940a940a940a940a940a941a941a942a942a943a960a960a960a960a960a960a961a962a963f6439642964196409640963296319630a06fa950a950a950a950a950a950a950a951fa50a952a953a954,
    0x1f320a940a940a940a940a940a940a940a940a941a941a942a943a943a943f42154205420542054205420542054205420542054205420542054205420542095419520a05ff420a04fa23fa930a930a930a930a930a930a931a931f931a932a932a960a960a960a960a960a960a961a962f963a940a940a941,
    0x19841f421f984a984f420a984a984a04f98219821f821982098209820a08fa930a930a930a930a930a930a931a931f931a932a940a940a940a940a940a940a940a940a941a941a942a943f4329430f42154205420542054205420542054205420542054205420542054205420542095419520a05fa34ff321,
    0x1a942a8429842f420a820a920a921f210a983f983a843f4309830a830a930a9314310f3104320413fa02f9840a840a940a940fa84a820a920f420f210a942402f8410f410804fa980a980fa98908fa09fa920a920a920a920a921a921a921a980a980a980a940a940a940a940a940a940a840a840f8409840,
    0x1a02ffa81a980fa98fa71a970a9719870a960986098608760f876761076107610706ff9878710807fa970a971fa9798709870fa87807f908f98209820982098209820a920a920a921f2109840984098409840984098409841a940a940a940a942a9428410f410904fa02ffa81a984a984a984a984f984a982,
    0x19820982098209820a920fa21a986f9869860986098609861f960a960a961862186208620862086108610806ff2108430984098409840934f983098309830983098309830f930a930a9319832a932f3108540a8549850945f4320432043204320432043204320432043204320432043208410f410904fa13f,
    0x1a04fa13fa02ffa919820982098209820f820a920fa2198509850985098509850f850fa50a950a950a95185218520852085108510905ff210983098309830983098309830f830f930a930a9319832a932f31098404320432043204320432043204320432043204320432043208410f410904fa13fa02f9820,
    0x1431043104310431053105310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff3109740fa74a974fa97a970947f97409740a974fa97a970a971947f964096409640a964fa96a960a46f4320432043204320432043204320432043204320432043209410f410,
    0x1fa96a960a960a961fa61a36ffa939531953095309530fa9554305430f5439540a940534fa950a950fa50a35f95319531f53095309530a953a950a950fa50fa51a35f9432943294329432f43194319430a940a940a941a34fa930a930a931fa31a932a9324310431043104310431043104310431043104310,
    0x19860986098609860a960a961fa6198309830983098309830a930983186308631f321f963f310623f8621862186208620861086108610a06ffa98a981fa81fa96a960a960a961fa6198609860862186208620862086108610806f982198209820908ff210963096309630f43064306430f64396409640a34f,
    0x1a930a23f43204320f4329430a930423fa940a940a941a24f94219421f4209420942043214321432094309431a930a930a23fa942a940a940a941fa41a24ff32193219321f320a932a930a930a931a23fa920a920a921fa21987098709870fa97a970a9718721872187208720872087208710907fa986f986,
    0x14310431043104310431053105310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff3109540a950a950a45fa940a9404320432043204320432043204320432043204320432043209410f410a04fa13fa02ff420942094209420fa94f3204320432094309431,
    0x1fa96a960a960a960a960a960f960a962fa61963196309630f6309620962096109610a06ff32143104310431043104310431043104310431043104310431043104310f4209410f410a04ff310a23ff210a930a930a930a930a930a930f930a931fa31a932a932431043104310431043104310431043104310,
    0x14310431053105310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff310a940a940a9404320432043204320432043204320432043204320432043209410f410a04fa13fa02fa920a920a920a920f920a921fa21a930a930a930a930a930a930f930a931fa31,
    0x1a940a940a940a940a940a940a940a941a942fa41f432f430f421f420a34ff32143104310431043104310431043104310431043104310431043104310f4209410f410a04ff310a23ff210a930a930a930a930a930a930a931a931fa31a932a932431043104310431043104310431043104310431043104310,
    0x1a9748740874087408740f740f840a9407410f410a943f43274204310804ff320a13fa12ff987fa878710871087108710f7109840f840a940a940f410874087408740fa94704f807fa980981098109810908fa910a09fa920a920a920a920a921a921fa21a930a930a930a930a930a930a931a931fa31a940,
    0x187309830a830a930f310a9328740874087408740874087409840f840a9407410f410a943f43274204310804ff320a13fa12f8720872087208720f720a920f210f874a9748740874087408740f740f840a9407410f4107420f420f421fa94804ff97387308730873087308730f730a830a930f310a932f874,
    0x198409840934f983098309830983098309830f930a930f310a932a986f986986098609860f861f960861086108610f6108632863086208620806ff320a13fa12f87208720872087209820a920f2108740874087408740874087409840f840a9407410f4107420f420f421fa94804f87308730873087308730,
    0x1852085208521f521905f983098309830983098309830f830f930a930f310a932984098409840984098409840f8409842a9408410f410a943f432f4314310904ff320a13fa12f98209820982098209820a920f210a986f986986098609860f861f960861086108610f61086208620f6208621806f84309840,
    0x19875f87587508750875087509850fa50985275107510f5107532753075207520705ff320a13fa12ff987f871fa978710871087108710f71098209820f821f21087208720712f807ffa989810981098109810908f9820982098209820f820a920f21098509850985098509850f850fa50a95085108510f510,
    0x1f31076307630f320613f762076207620806fa12f87208720872087209820f821f2109875f87587508750875087509850fa50f85275107510f510752075207521f521705f8730873087308730873087309830a9308732f310f874a974874087408740874087409840a940f7427410f410743043104310834f,
    0x1806fa986f986986098609860f8609862f863861086108610f6108632863086208620806ff320a13fa12f87208720872087209820f821f2108750875087508750875098509850fa50751075107510f510752075207521f521905f8760876087608762986076107610761076107610f61087309830a9308732,
    0x1945f984098409840984098409840f840a940f4208410f41084304310924fa23ff210a986f986986098609860f860f862fa96861086108610f61086208620f6208621806f983098309830983098309830f830a9309832f310a986f986986098609860f8609862fa96861086108610f6108630f63086206310,
    0x1983098309831a9309832f31098409840984098409840984098409841a94098428410f410843043104310934f9850985098509850985098509852fa50985385108510f5108532853085308520905ff320a13fa12f9820982098209820f820983098309830983098309830f830a930fa93f3108540a8549850,
    0x1a987807f9810981098109810908f982098209820982098219830983098309830983098309831a930fa93f31098409840984098409840984098409841a940f4208410f41084304310924fa23ff2109850985098509850985098509852fa50fa9585108510f510852085208521f521905f9830983098309830,
    0x18410f410843043104310a34ff3213210a13f876087608760986098609860761076107610761076107610f6109830a930f9318732f31076307630f320613f762076207620a06ff98798709870a970f97187108710871087108710f7108720807fa12ffa98f981fa97a970f97198708710871087108710f710,
    0x19810981098109810a08f987098709870fa97a970871087108710871087108710f7109820a920f921f2108720a930f9319832f31087308730f320713f712f907f9820982098209820a920f921f210983098309830983098309830a930f9319832f31043204320432043204320432043204320432043204320,
    0x186108610f610a986a986a986a986806f98109810981098109810a08f987098709870a970a970f970871087108710871087108710f71085108510f510875087508750531087307530513f705f907ffa98a980f980a940a940a940a940a940a940a940a840984098408410f410f984a984a984a984804f9810,
    0x1f61086108610a96098609860fa96651065108650fa95f865615ffa86f986816f87108710fa9798709870fa87807f908f981098109810a980a980fa98908fa09fa980a980a980a960a960a960a960a860f8609860f986861086108610f610a986a986a986a986806fa960a960a960a960fa86986098608610,
    0x19860fa86f986a986a986a986a986816f8710871087109870fa87f987a987a987807f87108710987298729872f872f210872097209820a12f9870987076107610f7608760fa86f876716ff987807f871087109872987298729872f210972197209820a12f98709870fa87807f908ff81098109810a980fa98,
    0x1a9109820982098209820f210983098309830983098309830f310a930f32132103210a23ffa92987098709870f7109710fa9798409840984098409840f410a9408740874087407420f420a974a974704f87208720872087208720907fa12ff8109810fa98f7108710867ff71087108710867ff6108610fa96,
    0x1a980a980f810a810a960a960a960f6108610986098609860f41064106410984086406420f4209864f864604f862086208620f620816fa930a930a930a930a930a930f3109831983098309832a940a940a940a940a940f410a9429840984098409843f420f4324320804fa13f982098209820a08fa12ff910,
    0x1f930a93098309830813f908f98109810a982f982f210a983a983a983f31083108320321032103210a23f9820a820a920a12fa980a980fa98908fa09fa920a920a920a920f210a980a980a980f810a81098209820f82098219821a08fa930a930a930a930a930a930f310a932fa32f320f3213210a13fa980,
    0x1fa5095209851985098509850f521815ff31083108310a931a930983198303210813f908ffa92a12f98109810f982a983f3218320f310831098319830a23ff21098219820a920fa82a12fa980fa988510851085108510fa50a950a95098509850f21052109821a9209820512ffa95815ff31083108310f931,
    0x194109410a942fa41a940fa94924ff210f610961096109610961096109621a961fa966410641064104210421042104210624f6210621062106210a26f981098109820fa98982198219821f821908f98109810a983a983f983f310831098309830a930fa93f3213210a13ffa989820f8208510851085108510,
    0x1a980fa9885108510851085108520a950a95098509850f521815f9821908fa920a12f98109810f2108210f3108310831083108320321032103210a23fa8219820a820a12fa980a980fa98908fa09fa910a910a910942094209420f410941094104320f31043109430423ffa41a940924ff421f4209420f410,
    0x1834f983198309830a930fa9387108710f987f97187208720873087308730f7308732807fa13ffa989820f8208510851085108510fa5095209851985098509850815f851085108510fa5095208520985098509850815f908fa12ff2109210f310931093109310f321321032103210a23fa921981098109820,
    0x1f320f321321032103210a23f94109410941094109410f4209420a941a940fa9442104210924ff3109310931094109410941094109410431043104310934f941094109410941094109430431043104310934ff931f320a930f3213210a13f98109810f3108310831084108410841084108410431043104310,
    0x1a910a910f210f310931093103210321032103210a23fa921a920a92098109810fa98f98298209820f82083108310a931a930a930983198309830813f83108310a930a930983198329830813f908fa12ff2109210f31093109310]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem empty_10_39 {f : ℕ → ℕ} (h : Legal 10 f) (m : Match (initial 10 39) f) : False := by
  let data : Tape := [
    0x19840a840a840a940a941a942f432f430804ff321fa83803f902fa980a98087208720872087208720a72098209820982187508750875087508750a95098509850985098529830983075307531f3219853503fa985705f802fa970a9709870a9609860f7608760f876fa76f986706ff987807f908fa09fa01f,
    0x1a982f982832183218321f3208320a83298309830823fa983f321832183218321832098309830a830823f9820a820a920f821a921a983a983a983a983f98384328432f43184318430a8439840a840834f98309830a830a930a931a931a984a984a984a984f984854385438542f541f5409850a850a850945f,
    0x187208720907fa92198309830983098309830983098309831a930a930a931a9319840984098409840984098409841a940a940a940a941a942f432f430904ff3219840984098409840984098409841a940a94043104310431043104310904f903f902f98209820982098209820a820a920a821a921fa82902f,
    0x15420542054205420542054205420542054205420542085418520905ff420804ffa82a02fa980a980fa98a970a9709872987298729872f872a920972098209821a972702f987098709860986087608760fa96f876706f807f908f98209820982098209820a920a9209870987098718721f721a97087208720,
    0x1f420842084208420fa42a8429840f840a940824f84218421f4208420842098429840f840a940a940824f8421842184218421f42084209840f840a940a940a941824f9820a820a920a821a984a984a984a984f98486418641864086409860a860a960a960846f9840f840a940a940a941a942f42154205420,
    0x1934f8430984098409840934f983098309830983098309830f930a930a930a931a9328540a8549850945f9840984098409840984098409841a940a940a941a942a943f432f430904ff3218540a8549850945f9840984098409840984098409841a940a94043104310431043104310904fa03fa02fa982f982,
    0x1984098409840f8409841a940a940a941a942a943f432f430904ff321984098409840984098409840f8409841a940a94043104310431043104310904fa03fa02f982098209820982098209820a920a920f921a986f9869860986098609861f960a960a960862186218621f62186208620806f843098409840,
    0x1983098319832f321fa93703f702f9870987098609860876087609876f876706f807f908f98209820982098209820f820a920a920f92198609860986098609860f8609862f960a960a960862186218621f62186208620806f9830983098309830983098309830f830f930a930a930a931a932984098409840,
    0x1fa93a03fa02fa980fa98876087608761a960f86098609860a940f8409840f640764076409864f864604ffa86f986a986a986806fa970a97198709871f987a987a987807fa970a971fa9798709870fa87f987807fa971fa979872987298729872f872a9209720982098219873987398739873a93087309730,
    0x1a984a984a984f98485438542854285418540985098509851945f98409840a940a940a941fa42f432f431fa9454215421542154215421985098505421a9505421542154215421853085308542905f804f87509875857fa985a985a985f985985098509851a950a951a952a953fa95853285318530905ff321,
    0x1a984a984a984f9848641f6408640864098609861a960a960846f98409840a940a940a941a942a930a9318430f321f3209843423ff421fa94f420804fa983a983a983f9838432f4318431f4308430a84398409840834f84328432843284318431843098409840a940834f98309830a930a930a9319832a984,
    0x1a950a951a952a953fa95853285318530905ff321fa93a03fa02ff9828420842084208420f984a84298409840a940824f8421f420842084208420984298409840a940a940824ff321832183218321f320842184218421f42084208430432043204320834f98309830a930a23f98209820a9209821a921a984,
    0x1a94086408640a964f4216420f420604f862186218621f62186208620806f8430984098409840934f983098309830983098309830f830a930a930a9319832a986f986986098609860f8609862a960a9608632f6328631863186308630f630806ff9858650865098609860856f9850985098509850f8509851,
    0x19860986098609860986098609861f862a960a9608632f6328631863086308630f630806f98509850985098509850985098519852a950a951a952a953fa95853285318530905ff321fa93a03fa02f98209820982098209820f820a9209821a921a986f986986098609860f8609862a960a9609840f840a940,
    0x1876087609876f876706f807f908f982098209820982098209821a9209821a92198309830983098309830983098309831a930a930a931a932f321f32098409840984098409840984098409841a940a940a941a9429843f421fa94f420904fa23f98309830983098309830983098309831a930a930a931f832,
    0x19860986087608760fa869820872076207621602f706f807f874087408740874097409740984098409840a974a974804f9875f8758750875097509750985098509850a975a975705f9872987298729872f872fa92972098209721a962fa62f876976098609860986276217621706f702f9870987098609860,
    0x198608760fa86f876a976a976706ff987a987807f8720872087208720872087209720982098209821a972a02f9875f8758750875087509750985098509850a975a975a975705ffa969862f86276207620762076209620972098209821a962a02ff8769760986098609861a976a976a976706f98709870fa87,
    0x175308750975098509850735f87309730983098309831a973a973a973a973703f98709870f987a987a987a987807ffa977320873287308730823f872087208720872087209720982097219821a972a02f76408764746f987498749874f87487409740974098409841f974a974a974804f98709870f8609860,
    0x18720f72098209820f82187408740874087408740f74087419840984098417421f4217420f420804f873087308730873087308730f7308731983098309831983287408740874087408740f7408741984098409841984298437431f430804ff321fa83803fa02ffa979873987398739873f873753175317530,
    0x17630763076307630763076308730f7309830983098319832f321f320f983a23ffa82a02f867f8760f876fa97867f87608760fa979870867f9862f862a962a9628620f620982086219821f762f760f8769870f987867ffa82a02ffa9698609861f986a986a986a986a986a986a986806f8720872087208720,
    0x1f98598509850f8509851f951a952a953f9548542854085318530905ff432f430804ff3218540f854a985945fa984a984a984f984f5428542f5418541854098509850f850945f98409840f8409841a941984243104310431043104310804fa03fa02ffa9887607620762076207620f620f720982087219821,
    0x1653265316530653065306521905f8760f876f987867fa986f9869860f8609862a962fa628632f6328631863186308630f630806f8540f854a985945fa984a984a984f984f5428542f5418541854098509850f850945f98409840f8409841a9419842fa42a94387509875857f8650f865a986856fa985a985,
    0x1f4216420f420804fa986f9869860f8609862a962a963f963862186218621f62186208620806fa23fa983a983f98384328431843184308430a94398409840834f84328432f4318431f430843098409840f840834f98309830f83098319831983298328650865086508651865298509850f8509851f9516532,
    0x198409840f8409841a941a94264316430f4216420834fa986f9869860f8609862a96286328631862186308630f63086208620806ff321f32086408640864086408640864198409840f8409841a941a94298436421f4216420f420804ff8648640864086408640864098409840f8409841a941a94298436421,
    0x17520a975a975705f8720872087208720807fa983a983f98384328431843184308430a94398409840834f84328432f4318431f430843098409840f840834f98309830f83098319831983286408640864086408640864198409840f8409841a941a94264316430f4216420834ff86486408640864086408640,
    0x1f421f8436420f420f4324320804f76407640764076407640874087409840f84098416421f421f7436420f4206431f430804fa23ff876876087609860f86076217621f62176207620762076207620f6209831f3216321f6307630623f706ff987f87087218721f7219850f8509851f9518750875087507520,
    0x184208420f984984298409840f8409841824ffa8298209820f82098219821876087608760f7619860f86076217621f62176207620762076207620f6209831f3216321f6307630623f806f7630763076307630763087308730f83087319831f321632076407640764076407640874087409840f84098416421,
    0x1f842fa42a943a986f98698609860986098609861f862a962fa62f9648643864186408640f6408630806ff432f430904ff3218540a8549850945f984098409840984098409840984098419841a941f84243104310431043104310904fa03fa02f8420842084208420f984a94298409840f840824ff4208420,
    0x198609860986098619863a962a963f963862186218621f62186208620806fa23f98309830983098309830983098309831983198329832f832a986f98698609860986098609861f862a962fa628632f6328631863086308630f630806f8540a8549850945f984098409840984098409840984098419841a941,
    0x1987098709830983098309830983098309830f7308730f731f321f87398739873a23f87218721f72187208720872087208720807f98309830983098309830983098309831983198329832a986f98698609860986098609861f863a96286328631863086308630f63086208620806ff321f320a986f9869860,
    0x1854085318530905ff432f430904ff3219840984098409840984098409840f84098419842a941a94243104310431043104310904fa03fa02f98209820982098209820982198219821876087608760986098609860762176217621f62176207620762076207620f6209832f3216321f6307630623f806ff987,
    0x1a23f98309830983098309830983098309831983198329832a93298609860986098609860986098619862fa96a96286328632f6328631863086308630f630a06f9840984098409840984098409840f84098419842a941a942fa42a943985098509850985098509850985198519852f951a952a953f9548542,
    0x187218721f72187208720872087208720907f9830983098309830983098309830983198319832f8329860986098609860986098609861f862fa96a96286318631863086308630f63086208620a06ff321f3209860986098609860986098609861f8629863a962a963f963862186218621f62186208620a06f,
    0x1804f85408540a950f950845fa940a940f940a941a942984043104310431043104310804fa940a940f940a941a942f84043104310431043104310804f908fa03fa02f982098209820982098209821982198219870987098709830983098309830983097309730873097318731f321987398739873a23f8721,
    0x1a940f940a9419842a94243104310431043104310a04f8540a9549850a45f9840984098409840984098409840f840f940a9419842a94243104310431043104310a04ffa98f980a983fa82fa8385408540a950a950845f854185408540a950f950845fa940a940f940a941f840984043104310431043104310,
    0x1864186408640f6408630a06ff432f430a04ffa98f980f983fa82a960a960f960a961a962986098609861a94198409840f640864086426431f430604f8632863186318630806fa960f960a961a962f8609860986098618632863286318630806f98329832908ff32198409840984098409840984098409840,
    0x1fa42f9439870987098709872a970f970a9728743874287418741874087408740907ff432f430a04f8540a9549850a45f9840984098409840984098409840f840f940a9419842a942fa42f943a986f9869860986098609860a960f960a961a962fa62a951a952a953865086526541654065306530605f8643,
    0x1863286318631863086308630f630a06fa986f9869860986098609860a960f960a961a96286328632f6328631863086308630f630a06ffa98f980fa97a970f9709870f987873287328731873187308730807f98329832983198319831908f98409840984098409840984098409840a940f940a9419842a942,
    0x1fa96a960a960f960a961a36ffa939630963096309630fa96a960a960f960a961a962fa62a36f95319531953095309530a953a950a950f950a951a35f953195319531f53095309530a950a950f950a951a952a35fa930a930f930a931a931a932a93298609860986098609860a960a960f960a961a9628632,
    0x1f9709870f987a98787218721872187218720807fa970f970a97298709870f9878721872187218720807fa960a960f960a961a950f950a95196509850985065216521652065206520605f98609860986186218621f62186208620806f982198219821908f963096309630643064306430f64396409640a34f,
    0x19830f9309831a931f832a986f9869860986098609860a960f960a961f96386318631863086308630f63086208620a06ff321f320a986f9869860986098609860a960f960a961a963a963f840f940a941f842864086409843f4216420f420604f862186218621f62186208620a06fa23ffa98f980fa97a970,
    0x1f98098219821f821a960f960a961fa62f86098609860986186208620f620983098309830f6308630623f806f98209820908f9870987098709872a970f970a97298309830983098309830a930f9308730873087308731f321f320a973723f872187218721872187218721907f983098309830983098309830,
    0x1a23fa920a920f920a921a921987098709870f872a970f97087218721f72187208720872087208720907f876087608760986098609860a960f96076217621f62176207620762076207620f620a931f3216321f6307630623fa06ff98798709870a970f97087218721f72187208720872087208720807ffa98,
    0x143104310a04fa03fa02f9420942094209420fa9495209520952095209540a95254205420a45f952095209520952095419540a95054205420a45fa940a940f940a24f9421f4209420942094204321f3204320f432f430a930a930a23fa942a940a940f940a941a24f9321932193219320a932a930a930f930,
    0x1a960a960a56fa950a950a950a950a950a950a950a951f951a952a953a9546543a960a960a960a960a960a960a961a962a963fa62f6549651f65096419640a56ff543954095319530a05ff432f430a04ff3219540a950a950a45fa940a940a940a940a940a940a940a940a941a941a942a942431043104310,
    0x1a931f931a932a932fa96a960a960a960a960a960a960a961a962f963fa629632f6329631963196309630f630a06f9540a950a950a45fa940a940a940a940a940a940a940a940a941a941a942a942fa42fa96a960a960a960a960a960a960a961a962a963fa629642964196409640963296319630a06f9650,
    0x15420542054205420542095419520a05fa34ff321f3209540a950a950a45fa940a940a940a940a940a940a940a940a941a941a942a943a943a943f421542054205420542054205420542054205420542054205420542054205420542095419520a05ff420a04fa23fa930a930a930a930a930a930a930a931,
    0x1a940a940f84098409841f421f984a984f420a984a984804f98219821f821982098209820a08fa930a930a930a930a930a930a930a931a931f931a9329540a950a950a45fa940a940a940a940a940a940a940a940a941a941a942a943f4329430f42154205420542054205420542054205420542054205420,
    0x19530a05ff432f430a04ff321a940a940a940a940a940a940a940a940a940a941a941a942f94243104310431043104310a04fa03fa02fa920a920a920a920a920a921a921a921987098709870a970a970a970872187218721f72187208720872087208720907ffa98a980a980a940a940a940a940a940a940,
    0x1a940a940a940a941a941a942f942fa42a960a960a960a960a960a960a961a962f962f963fa629642964196409640963296319630a06fa950a950a950a950a950a950a950a951a951a952f952a953a954a960a960a960a960a960a960a961a962f962f963fa62f6549651f65096419640a56ff54395409531,
    0x15420542054205420542095419520a05ff420a04fa23fa930a930a930a930a930a930a930a931a931a932a932f932a960a960a960a960a960a960a961a962f962a940a940a940a941a94196409641fa42f4326430a9646421604ffa629632f6329631963196309630f630a06fa940a940a940a940a940a940,
    0x1a940a940a940a940a941a941a942f943f4329430f421542054205420542054205420542054205420542054205420542054205420542095419520a05fa34ff321f320a940a940a940a940a940a940a940a940a940a941a941a942a943a943a943f42154205420542054205420542054205420542054205420,
    0x1f7608760761076107610706ff987807f908fa09fa920a920a920a920a920a921a921a921a980a980a980a930a930a930a930a930a830a8309830a8319831f321f983a983a983a23f982198219821f821982098209820a08fa930a930a930a930a930a930a930a931a931a932a932a940a940a940a940a940,
    0x1902fa984a984a984a984f984a982a942a8429842f420a820a920a921f210a983f983a843f4309830a830a930a9314310f3104320413f902f9840a840a840a940a941a820a920f420f210a942402f8410f410804fa980a98087608760a760a960986098607610761076107610806fa970a9709870a9609860,
    0x1a950985098506510651065106510605ff960a960a960986098609860f8409840984086406410f410604f86108610806f908f98209820982098209820a920a920a921f2109840984098409840984098409841a940a940a940a941a9428410f410904f902f98209820982098209820a820a920a921f210fa82,
    0x1984098409841a940a940a941a942a9309832a932f3104320413f8410f410904fa02fa984a984a984a984f984f6418641864086409860a860a960a960846f9840f840a940a940a9419820a820a920f421f210a942402fa820a920f420f210fa82402f8410f410804fa980a980fa989865865086508651a950,
    0x198309830f830f930a930a9309832a932f31098404320432043204320432043204320432043204320432043208410f410904fa13fa02f982098209820982098209820a920a920a986f9869860986098609861f960a960a960862186208620862086108610806ff2108540a8549850945f9840984098409840,
    0x1fa9798709870fa878710807fa971fa97a960a960f876976098609860761076107610706f98709870a951985098508750875075107510705f807f908f98209820982098209820f820a920a920984098409840984098409840f8409841a940a940a941f421f4208410f410904ff21098309830983098309830,
    0x1804fa980fa98872087208720872087208720f82098209821f210873087308730873087308730a9309830983098319832f310432043204320432043204320432043204320432043207410f410804f813fa02fa970a9719870a960f86098608760f876a976761076107610706ff987a9878710807fa970a971,
    0x1a02fa984a984a984a984f9848641f6408640864098609861a960a960846f98409840a940a940a941a930a930f430a9434310f3109843413f9820a920f921f421f210a930983284304310f3104320413f402f541054105410541054105410541054105410541054105410fa95854085108510905f8410f410,
    0x1a13fa02f98209820982098209820f820a920f921a986f986986098609860f860f862a960a9608621862186208620861086108610806ff210a986f986986098609860f8609862a960a960a962fa96a940a940a941f640864086426410f410604fa940a941fa42864086406410f410604f861086108610806f,
    0x1431043104310431043104310f4208410f410904ff310a23ff21098309830983098309830983098309831a930a9309832f83253105310531053105310531053105310531053105310f532fa95853085108510905ff310984098404320432043204320432043204320432043204320432043208410f410904f,
    0x185408540985487408750987498709870847f845f86408640f86498649860846ffa94fa96f641f640f864986098609860846ff8409840984098408410f410804f908f982098209820982098209821a920f92198309830983098309830983098309831a930a930a932f3214310431043104310431043104310,
    0x18710807f872087208720872087208720972098209820f210a972a02f9875f8758750875087509750985098509850a97575107510705ffa969862f8627620762076207620962097209820f210a962a02ff8769760986098607610761076107610706f98709870fa878710807f85408540f854fa95845ff541,
    0x1973098309830f973a973f310a973713f98709870f987a987a9878710807ffa977320873287308730823f87208720872087208720972098209821f210a972a02f76408764746f987498749874f87487409740974098409841f9747410f410804f98709870f860986098608760fa86761076107610706ff987,
    0x1874087408740f740f7419840984098417420f4207410f410804ff210873087308730873087308730f730873198309830f7329832f3104320432043204320432043204320432043204320432043207410f410804f813fa02ffa979873987398739873f87375317531753075308750975098509850735f8730,
    0x1f876fa97867f87608760fa979870867f9862f862a962a9628620f6209820f8218730873087308730873087308630f63076309830983263208763f310a23ff760f8769870f987867ff210fa82a02ffa9698609861f986a986a986a986a98686108610806f87208720872087208720f7209820982087408740,
    0x1853085108510905f8410f410804ff3108540f854a985945fa984a9844320432043204320432043204320432043204320432043208410f410804fa13fa02ffa988620862086208620f62086219820f8218640864086408640f640f641f642f8409840984164216420f4206410f410804ff210fa82a02f8760,
    0x18610806ff210a983a983f9838432f431843184308430a94398409840834f8432843284328431f430843098409840f840834f98309830f83098319832983298324310431043104310431043104310431043104310431043104310431053105310531053105310531053105310531053105310531054105430,
    0x176107610706ff987f870872187208720872087208720f7208710807f8650865086508651f65298509850f8509852a9526521652065206520651065106510905f8760f876f987867fa986f9869860f860f862fa6298409840f8409841f6408640fa646420f4206410f410604f862186218620862086108610,
    0x19841824ffa8298209820f8209821876087608760f7629860f86076207620762076207620f6207610761076107610806f7650765076508750875087509850f8506520652065206520f5209831f321f32065306530523f651065106510705ff876876087609860f86076217620762076207620f62076107610,
    0x15310531053105310531053105310531054105430853085108510905f8410f410904ff3108540a8549850945f984098404320432043204320432043204320432043204320432043208410f410904fa13fa02f8420842084208420f984a94298409840f840824ff420842084208420f984984298409840f840,
    0x1f98698609860986098609862fa96fa62983098309830983098309831983186308631f321f963f310623f8621862186208620861086108610806ff21098309830983098309830983098309831983198329832f832431043104310431043104310431043104310431043104310431043105310531053105310,
    0x185108510905f8410f410904ff3109840984098404320432043204320432043204320432043204320432043208410f410904fa13fa02f9820982098209820982098219821a986f9869860986098609860f8628621f621862086208620f620983098319831f321f32086308630623f861086108610806fa986,
    0x1431043104310431043104310431043104310431043104310f4208410f410904ff310a23ff21098309830983098309830983098309831983298329832a93243104310431043104310431043104310431043104310431043104310531053105310531053105310531053105310531053105310541054308530,
    0x1982098209821982198709870987098309830983098309830973097308730f731f321f32098739873a23f8721872087208720872087208720f7208710907f98309830983098309830983098309831983298329840984098409840984098409840f84098419842f843f432f4308420f420934ff32143104310,
    0x153105310531054105430954095309510a05f9410f410a04ff3109740fa74a974fa97a970947f97409740a974fa97a970f970947f964096409640a964fa96a960a46f98409840fa98f980a983fa82948f4320432043204320432043204320432043204320432043209410f410a04fa13fa02f982098209820,
    0x1f960a962a962fa62a36f95319531953095309530a953a950a950f950f951a35ff53195319531f53095309530a950a950f950f951a952a35fa930a930f930a931a932a932a9324310431043104310431043104310431043104310431043104310431043105410531053105310531053105310531053105310,
    0x18720872087208710807ffa96a960a960f960a96298609860a940f940f8409840864086416420f4206410f410604f862186208620862086108610806f9821982198209820908ff210963096309630643064306430f64396409640a34ffa96a960a960f960a962a36ffa939630963096309630fa96a960a960,
    0x1fa629840a940f940a941f6408640fa646420f4206410f410604f8621862186208620862086108610a06fa986f9869860986098609860a960f960a962fa629840f840f940a941f6408640fa646420f4206410f410604f8621862186208620862086108610a06ffa98f980fa97a970f9709870f987a9878721,
    0x1872087208720872087208720f7208710907f876087608760986098609860a960f96076207620762076207620f6207610761076107610a06ff98798709870a970f970872087208720872087208720f7208710807ffa98f980982198209820982098209820908f98609860986098609860a960a960f960a962,
    0x19520952095209540a95254205420a45f952095209520952095419540a95054205420a45fa940a940f940a24f9421f4209420942094204321f3204320f432f430a930a930a23fa942a940a940f940a941a24f9321932193219320a932a930a930f930a23fa920a920f920a921987098709870fa97a970f970,
    0x14310431043104310431043104310541053105310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff3109540a950a950a45fa940a940a9404320432043204320432043204320432043204320432043209410f410a04fa13fa02f9420942094209420fa949520,
    0x1a960a960a960a960a960a961f963fa6296319630963096209620962096109610a06ff321431043104310431043104310431043104310431043104310431043104310f4209410f410a04ff310a23ff210a930a930a930a930a930a930a930a931a931a932a932a93243104310431043104310431043104310,
    0x14320432043204320432043204320432043209410f410a04fa13fa02fa920a920a920a920a920a921a921987098709870a970a970a9708721872087208720872087208720f7208710907ffa98a980a9809821982198209820982098209820a08fa930a930a930a930a930a930a930a931a931a932fa96a960,
    0x1f310a23ff210a930a930a930a930a930a930a930a931f931a932a932f932431043104310431043104310431043104310431043104310431043104310541053105310531053105310531053105310531053105310531054105430954095309510a05f9410f410a04ff310a940a940a940a940432043204320,
    0x1f321f320f983a983a23f9821982098209820982098209820a08fa930a930a930a930a930a930a930a931f931a932a940a940a940a940a940a940a940a940a940a941a942a943f432f430f421f420a34ff321431043104310431043104310431043104310431043104310431043104310f4209410f410a04f,
    0x187508750875098509850f850fa51751075107510f5107532753075207520905ff320a13ff9879870f870fa7187108710871087108710f7108720807fa12ffa81a9809810981098109810908fa910a910a09fa920a920a920a920a920a921a921a980a980a980a930a930a930a930a930a830a8309830a831,
    0x1f310a9329850985098509850985098509852fa51a95085108510f5108532853085308520905ff320a13fa12f98209820982098209820f820a920f210a986f986986098609860f860fa61a960861086108610f61086208620f6208621806f8730873087308730873087309830f830a930a930f310a9328750,
    0x1f960fa618610861086108610f6108630863086208620a06ff320a13fa12ffa98f980fa8198109810981098109810908ffa91982098209820982098209821a920f2109850985098509850985098509852fa51a95085108510f510852085208521f521905f98309830983098309830983098309831a930a930,
    0x19820f920fa21f210a986f9869860986098609860a960f960fa618610861086108610f61086208620f6208621a06f9830983098309830983098309830f930fa319832f310a986f9869860986098609860a960f960fa618610861086108610f6108630f63086206310a06fa986f9869860986098609860a960,
    0x19410f410943043104310a34ffa96a960a960a960a960a960a960a962fa61f963961096109610f6109632963096309620a06ff320a13fa12f987098709870fa97a970f970871087108710871087108710f7109820f920fa21f2108720f930fa319832f31087308730f320713f712f907f9820982098209820,
    0x19710f7109730a07ff320a13fa12fa920a920a920a920a920a921fa21f210fa96a960a960a960a960a960a960a962fa61fa62961096109610f61096209620f6209621a06fa930a930a930a930a930a930a930a931fa31a932f3109540a950a950a45fa940a940a940a940a940a940a940a940a941fa41a942,
    0x1a960a960a960a960a960a961a962fa61fa62961096109610f61096209620f6209621a06fa930a930a930a930a930a930a930a931fa31a932f310a940a940a940a940a940a940a940a940a940a942fa41a9429410f410943043104310a34fa970a970a970a970a970a970a972a973fa719710971097109710,
    0x19870f3107310a930983087308730713f807f908ff81098109810a980a980fa98861086108610a960986098609860f210a92098208620612ffa96816f908f981098109810a980a98087108710a970987076107610f7608760f876fa76716ff987807f908fa09fa920a920a920a920a920a921fa21f210a960,
    0x1f320f3213210a13f987098709870f7109710a970a97287208720872087208720907fa12ff8109810a980fa988710871087109870f510751075109850875087509875f875f975715ff987a987a987807f87108710fa9798709870fa87f987807f871087109872987298729872f210a92097209820712f9870,
    0x1f410f84098409842fa847420f420a984a984804ff71087109870f987a9878720872087208720807ff7108710871098709870f987872087208720807f87108710871098709870872087208720807f98209820908fa12f98209820982098209820f210a9209830983098309830983098309830f310a930a930,
    0x143204320432043204320f41043204320432043208430f4204310934f8540a8549850945f9840984098409840984098409840f410984298439843a9435420542054205420542054205420f51054205420542054205420852085205410915ff420f4324320904fa13ff810fa98874087408740874087408740,
    0x198309830f310873087308730f973a973713f9840984098409840f840f41098428740874087407420f420a974a974704f87208720872087208720907f9830983098309830983098309830f31098329832a986f9869860986098609860f610fa968632f63286308630862086208620f620816f432043204320,
    0x143204320432043204320432043204320f410f842f432f43143104310934ff320f3213210a13ff810fa988730873087308730873087308730f31098309830f320f3213210a13ff71087109870f987872087208720f7208721807f9820982098209820908f9870987098708710f710fa979830983098309830,
    0x1953095209520f510fa955420f410534f935ff321431043104310431043104310f4209430f41043204320934ff310fa9398209820f810fa9898309830983098309831908fa23ff210fa929870987098708710f710872087208720872087208720f7208721907f9830983098309830983098309830f3109832,
    0x1952095405420f510935f934ff321f3204310431043109421f420942094304320f4104320934f4310431043104310431043105310531053105410952095405420f5105420945f9430f41043204320934ff310fa93a23f3210321032109531953095309530952195209520f510fa95935ff532f531f5309530,
    0x143104310431043104310a9429430f410fa94924fa23f94219421f42094209420f321432143209430f4314310f310423ffa4243204320f4329430f310423ff410fa944320f310423f924f94309430f4219421f420934ff430943094309421f4209420934ff432943194309430f42094205410541054105410,
    0x19430432043204320934fa932962096209620962096309630a962f610fa969632f632a26f952095209520f53195309530f953f510fa955420f410524ff410524f925fa23f9321f3209320f4209420942094209430432043204320934fa932952095209520952095309530f953f510fa95f5325320935f4310,
    0x14320432043204320f41043204320432043209430f4204310a34f9540a950a950a45fa940a940a940a940a940a940a940a940f410a942a943a943f94354205420542054205420542054205420f51054205420542054205420952095205410a15ff420f4324320a04fa13fa12ff91093209320942094209420,
    0x1a930a930a930a930a930f310a932432043204320432043204320432043204320f410a942f432f43143104310a34ff320f3213210a13fa930a930a930a930a930a930a930f310a932a932fa96a960a960a960a960a960a960f610f963fa62f63296309630962096209620f620a16f43204320432043204320,
    0x1a960a960a960a962f610a963fa62fa64964296409620962096206410a16f54205420542054205420542054205420f51054205420542054205420952095205410a15ff420f4324320a04fa13fa12fa920a920a920a920a920f210a930a930a930a930a930a930a930f310fa32f32132103210a23fa930a930,
    0x1a930a930a930a930a930a930f310a932a932a970a970a970a970a970a9709710f71097329732973097309730972097209720a07f432043204320432043204320432043204320f41043204320432043209430f4204310a34fa940a940a940a940a940a940a940a940a940f410a942a943a943a960a960a960,
    0x18320321032103210823f9820a820a920912fa980a980f31083108310841084108410a94143104310834ff831a93098309830813f908fa09fa920a920a920a920a920f210a930a930a930a930a930a930a930f310fa32f32132103210a23fa980a980a9809810f810982098209820982098209820a08fa930,
    0x187108710fa9798709870fa87f987807ff31083108310a931a930a93098309830813f908f98109810a982f9823210a983f3218320f310831098319830a23ff21098219820a820a920a12fa980a980fa98f31083108310f931f930a93098309830813f908f98109810a982f982f210a983a983a983f3108310,
    0x1841084108410fa9443104310834ff831983198309830813f908f98109810a983a983a983f983f310831098309830a930a9303210a920f320312f8710871087109873a970a973fa978730873087308730807fa13fa980fa98861086108610a960f86098609860f21062109821f820f620612ffa86f986816f,
    0x18610fa96986198609860fa86f210621098219820f620612ff986a986816f85108510851085108510fa959851985098509850f21052109821f8209820512f52105210f8209820512f815f841084108410834ff31083108310841084108410f430f84343104310834f9831983098309830813ff31083108310,
    0x185108510a951a950a950985098509850815f908ff2109210f3109310931093109320321032103210923fa9219610961096109610f6209620a961a960a960a96096219621916fa920912fa09fa910a910a910981098109810fa988610861086108610fa969860fa86f986a986a986a986a986816f86108610,
    0x1a941421042104210924fa92196109610961096109610971097109710f72076107610967ff620a961a960a9606310631063106310f320a930f6303210613ffa9696219621916fa920a12f98109810a982f2108210a983f310831083108310f321321032103210a23fa8219820a820a12fa980a980fa988510,
    0x132103210823f908ff4109410941094109410934ff31093109310f41094109410941094109430431043104310934ff410941094109410941094329430431043104310934fa931f320fa93f3213210a13ffa92a12f94109410941094109410a942fa41a941924ff210921094109410941094109410f421fa41,
    0x194109410941094109430431043104310924ff4109410941094109410a942943043104310924fa23ff210f4109410941094109410421042104210421042104210924ff4109410941094109410934ff31093109310f320f321321032103210a23f981098109820fa98982198219821f821831083108320f321,
    0x19510953053105310531053105310a35fa930a23ff2109610961096109610961062106210621062106210621062106210a26fa920a920f92098109810fa98f980982098209820f82083108310a930a930f930983198309830813f83108310a930f930983198319830813f908fa12f9320f31093109310f410,
    0x18610a961a960f86098609860631063109831a9309830613f816f84108410a941a941a940a940984098409840814f918f981098108310831083108310f983841084108410a9848430984143104310834fa8319830a830a930a13fa980a980fa98918fa19fa910a9109320f310931093109510951095109510,
    0x1431043104310934ff9319410941094109410432095109510951095109540953254105410945ff4329430f42043104310934ff320fa9398109810f820fa989830983098309830918fa13fa12f98109810831083108310f98332103210f321f32098209820a12f983198309830a930a930a13fa980fa988610,
    0x143104310934ff320f931f32132103210a23f951095109510951096109610961096109610962065106510a56f95209520a952fa95531053105320f532f3213210513f53105320f531f3213210513f9521f521915f93109310931094109410941094109430431043104310934f9410941094109410f4309430,
    0x1a910a91092109310931093103210321032103210a23fa921a920a920f920a12f92109310931093103210321032103210a23f9310931093109320f321321032103210a23f9310931093109410941094109410f4204310]
  apply verify_sound h 11 _ m data []
  decide +kernel

private theorem row_2 {t : ℕ} {f : ℕ → ℕ} (lo : 2 ≤ t) (hi : t < 3)
    (h : Legal 2 f) (m : Match (initial 2 t) f) : False := by
  interval_cases t
  · exact empty_2_2 h m
private theorem row_3 {t : ℕ} {f : ℕ → ℕ} (lo : 3 ≤ t) (hi : t < 4)
    (h : Legal 3 f) (m : Match (initial 3 t) f) : False := by
  interval_cases t
  · exact empty_3_3 h m
private theorem row_4 {t : ℕ} {f : ℕ → ℕ} (lo : 4 ≤ t) (hi : t < 8)
    (h : Legal 4 f) (m : Match (initial 4 t) f) : False := by
  interval_cases t
  · exact empty_4_4 h m
  · exact empty_4_5 h m
  · exact empty_4_6 h m
  · exact empty_4_7 h m
private theorem row_5 {t : ℕ} {f : ℕ → ℕ} (lo : 5 ≤ t) (hi : t < 11)
    (h : Legal 5 f) (m : Match (initial 5 t) f) : False := by
  interval_cases t
  · exact empty_5_5 h m
  · exact empty_5_6 h m
  · exact empty_5_7 h m
  · exact empty_5_8 h m
  · exact empty_5_9 h m
  · exact empty_5_10 h m
private theorem row_6 {t : ℕ} {f : ℕ → ℕ} (lo : 6 ≤ t) (hi : t < 14)
    (h : Legal 6 f) (m : Match (initial 6 t) f) : False := by
  interval_cases t
  · exact empty_6_6 h m
  · exact empty_6_7 h m
  · exact empty_6_8 h m
  · exact empty_6_9 h m
  · exact empty_6_10 h m
  · exact empty_6_11 h m
  · exact empty_6_12 h m
  · exact empty_6_13 h m
private theorem row_7 {t : ℕ} {f : ℕ → ℕ} (lo : 7 ≤ t) (hi : t < 20)
    (h : Legal 7 f) (m : Match (initial 7 t) f) : False := by
  interval_cases t
  · exact empty_7_7 h m
  · exact empty_7_8 h m
  · exact empty_7_9 h m
  · exact empty_7_10 h m
  · exact empty_7_11 h m
  · exact empty_7_12 h m
  · exact empty_7_13 h m
  · exact empty_7_14 h m
  · exact empty_7_15 h m
  · exact empty_7_16 h m
  · exact empty_7_17 h m
  · exact empty_7_18 h m
  · exact empty_7_19 h m
private theorem row_8 {t : ℕ} {f : ℕ → ℕ} (lo : 8 ≤ t) (hi : t < 26)
    (h : Legal 8 f) (m : Match (initial 8 t) f) : False := by
  interval_cases t
  · exact empty_8_8 h m
  · exact empty_8_9 h m
  · exact empty_8_10 h m
  · exact empty_8_11 h m
  · exact empty_8_12 h m
  · exact empty_8_13 h m
  · exact empty_8_14 h m
  · exact empty_8_15 h m
  · exact empty_8_16 h m
  · exact empty_8_17 h m
  · exact empty_8_18 h m
  · exact empty_8_19 h m
  · exact empty_8_20 h m
  · exact empty_8_21 h m
  · exact empty_8_22 h m
  · exact empty_8_23 h m
  · exact empty_8_24 h m
  · exact empty_8_25 h m
private theorem row_9 {t : ℕ} {f : ℕ → ℕ} (lo : 9 ≤ t) (hi : t < 32)
    (h : Legal 9 f) (m : Match (initial 9 t) f) : False := by
  interval_cases t
  · exact empty_9_9 h m
  · exact empty_9_10 h m
  · exact empty_9_11 h m
  · exact empty_9_12 h m
  · exact empty_9_13 h m
  · exact empty_9_14 h m
  · exact empty_9_15 h m
  · exact empty_9_16 h m
  · exact empty_9_17 h m
  · exact empty_9_18 h m
  · exact empty_9_19 h m
  · exact empty_9_20 h m
  · exact empty_9_21 h m
  · exact empty_9_22 h m
  · exact empty_9_23 h m
  · exact empty_9_24 h m
  · exact empty_9_25 h m
  · exact empty_9_26 h m
  · exact empty_9_27 h m
  · exact empty_9_28 h m
  · exact empty_9_29 h m
  · exact empty_9_30 h m
  · exact empty_9_31 h m
private theorem row_10 {t : ℕ} {f : ℕ → ℕ} (lo : 10 ≤ t) (hi : t < 40)
    (h : Legal 10 f) (m : Match (initial 10 t) f) : False := by
  interval_cases t
  · exact empty_10_10 h m
  · exact empty_10_11 h m
  · exact empty_10_12 h m
  · exact empty_10_13 h m
  · exact empty_10_14 h m
  · exact empty_10_15 h m
  · exact empty_10_16 h m
  · exact empty_10_17 h m
  · exact empty_10_18 h m
  · exact empty_10_19 h m
  · exact empty_10_20 h m
  · exact empty_10_21 h m
  · exact empty_10_22 h m
  · exact empty_10_23 h m
  · exact empty_10_24 h m
  · exact empty_10_25 h m
  · exact empty_10_26 h m
  · exact empty_10_27 h m
  · exact empty_10_28 h m
  · exact empty_10_29 h m
  · exact empty_10_30 h m
  · exact empty_10_31 h m
  · exact empty_10_32 h m
  · exact empty_10_33 h m
  · exact empty_10_34 h m
  · exact empty_10_35 h m
  · exact empty_10_36 h m
  · exact empty_10_37 h m
  · exact empty_10_38 h m
  · exact empty_10_39 h m

theorem all_empty {d t : ℕ} {f : ℕ → ℕ} (hd : 2 ≤ d) (hd' : d ≤ 10) (lo : d ≤ t) (hi : t < floorRise d)
    (h : Legal d f) (m : Match (initial d t) f) : False := by
  interval_cases d
  · exact row_2 lo hi h m
  · exact row_3 lo hi h m
  · exact row_4 lo hi h m
  · exact row_5 lo hi h m
  · exact row_6 lo hi h m
  · exact row_7 lo hi h m
  · exact row_8 lo hi h m
  · exact row_9 lo hi h m
  · exact row_10 lo hi h m
end Parabola398738.Compact

namespace Parabola398738.Compact
open OMA.S_oeis_a398738

private theorem turn_graph (s : ℕ) (y : ℤ) (f : ℕ → ℕ) (i j k : ℕ) :
    orient ((s:ℤ)+i,y+f i) ((s:ℤ)+j,y+f j) ((s:ℤ)+k,y+f k) = turn f i j k := by
  simp [orient,turn]
  ring

private theorem det_graph (s : ℕ) (y : ℤ) (f : ℕ → ℕ) (i j k l : ℕ) :
    incirc ((s:ℤ)+i,y+f i) ((s:ℤ)+j,y+f j) ((s:ℤ)+k,y+f k) ((s:ℤ)+l,y+f l) = det f i j k l := by
  simp [incirc,det,Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring

theorem matching_initial {f : ℕ → ℕ} {L t : ℕ} (h0 : f 0 = 1) (ht : f L=t+1) :
    Match (initial L t) f := by
  intro i hi
  by_cases h : i=0
  · subst i; simp [initial,h0]
  by_cases h' : i=L
  · subst i; simp [initial,h,ht]
  · simp [initial,h,h'] at hi

theorem normalize_block {s L : ℕ} (hL : 2 ≤ L) (hs : 1 ≤ s)
    (inc : ∀ t : ℕ, t < L → z (s+t) < z (s+t+1))
    (ih : ∀ d < L, ∀ v : ℕ, 1 ≤ v → (∀ t < d, z (v+t) < z (v+t+1)) → z v + (floorRise d:ℤ) ≤ z (v+d))
    (small : z (s+L) < z s+(floorRise L:ℤ)) :
    ∃ f : ℕ → ℕ, Legal L f ∧ f 0=1 ∧ ∃ t, L ≤ t ∧ t < floorRise L ∧ f L=t+1 := by
  have span (i j : ℕ) (hij : i ≤ j) (hj : j ≤ L) :
      z (s+i) + ((j:ℤ)-i) ≤ z (s+j) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j ij ih =>
      have hp := ih (by omega)
      have hq := inc j (by omega)
      rw [Nat.cast_succ]
      change _ ≤ z (s+j+1)
      omega
  let f (n : ℕ) := (z (s+n)-z s).toNat+1
  have val (i : ℕ) (hi : i ≤ L) : (f i : ℤ) = z (s+i)-z s+1 := by
    have h := span 0 i (by omega) hi
    simp at h
    simp [f,Int.toNat_of_nonneg (by omega : 0 ≤ z (s+i)-z s)]
  have point (i : ℕ) (hi : i ≤ L) : P (s+i)=((s:ℤ)+i,(z s-1)+f i) := by
    ext
    · simp [P]
    · change z (s+i)=_
      rw [val i hi]
      ring
  have law : Legal L f := by
    constructor
    · intro i j ij j10 hd
      have inc' (t : ℕ) (ht : t<j-i) : z (s+i+t)<z (s+i+t+1) := by
        simpa only [Nat.add_assoc] using inc (i+t) (by omega)
      have hh := ih (j-i) hd (s+i) (by omega) inc'
      have eqn : s+i+(j-i)=s+j := by omega
      rw [eqn] at hh
      have h1 := val i (by omega)
      have h2 := val j j10
      omega
    · intro i j k ij jk k10
      have h := noncollinear (by omega : 1 ≤ s+i) (by omega : s+i<s+j) (by omega : s+j<s+k)
      rw [point i (by omega),point j (by omega),point k k10,turn_graph] at h
      exact h
    · intro i j k l ij jk kl l10
      have h := outside (by omega : 1 ≤ s+i) (by omega : s+i<s+j) (by omega : s+j<s+k) (by omega : s+k<s+l)
      rw [point i (by omega),point j (by omega),point k (by omega),point l l10,turn_graph,det_graph] at h
      exact h
  have f0 : f 0=1 := by simp [f]
  refine ⟨f,law,f0,f L-1,?_,?_,?_⟩
  · have h := span 0 L (by omega) le_rfl
    have hval := val L le_rfl
    simp only [Nat.add_zero,Nat.cast_zero,sub_zero] at h
    omega
  · have h := val L le_rfl
    have hp : 1 ≤ f L := Nat.succ_pos _
    omega
  · have h := span 0 L (by omega) le_rfl
    have hval := val L le_rfl
    simp only [Nat.add_zero,Nat.cast_zero,sub_zero] at h
    omega

theorem growth_from_certificates
    (empty : ∀ {d t : ℕ} {f : ℕ → ℕ}, 2 ≤ d → d ≤ 10 → d ≤ t → t < floorRise d →
      Legal d f → Match (initial d t) f → False) :
    ∀ d ≤ 10, ∀ s : ℕ, 1 ≤ s → (∀ t < d, z (s+t) < z (s+t+1)) →
      z s + (floorRise d:ℤ) ≤ z (s+d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd s hs inc
    by_cases hsmall : d < 2
    · interval_cases d
      · simp [floorRise]
      · have h := inc 0 (by decide)
        simp only [Nat.add_zero] at h
        simp only [floorRise, Nat.cast_one]
        omega
    by_contra! small
    obtain ⟨f,law,h0,t,lo,hi,hT⟩ := normalize_block (by omega : 2 ≤ d) hs inc
      (fun a ha => ih a ha (by omega)) small
    exact empty (by omega) hd lo hi law (matching_initial h0 hT)

end Parabola398738.Compact

theorem OMA.solution : type_of% @OMA.S_oeis_a398738.main := by
  apply Parabola398738.infinite_of_growth
  apply Parabola398738.growth_from_blocks
  intro s hs hinc
  exact Parabola398738.Compact.growth_from_certificates Parabola398738.Compact.all_empty
    10 (by decide) s hs hinc
