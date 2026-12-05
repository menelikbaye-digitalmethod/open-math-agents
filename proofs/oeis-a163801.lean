import OMAStatements.S_oeis_a163801

namespace OMA.S_oeis_a163801

theorem len_pos (x : Kind) : 0<(rule x).length := by cases x <;> decide

private theorem larger (n : ℕ) : ∃ s,level (n+1)=level n++s ∧ 0<s.length := by
  induction n with
  | zero => exact ⟨[.C,.X],rfl,by decide⟩
  | succ n ih =>
    obtain ⟨s,h,hs⟩ := ih
    refine ⟨s.flatMap rule, ?_, ?_⟩
    · change (level (n+1)).flatMap rule = (level n).flatMap rule ++ _
      rw [h,List.flatMap_append]
    · cases s with
      | nil => simp at hs
      | cons u s => simpa only [List.flatMap_cons,List.length_append] using
          (show 0<(rule u).length+(s.flatMap rule).length by have := len_pos u; omega)

theorem long_enough (n : ℕ) : n<(level n).length := by
  induction n with
  | zero => decide
  | succ n ih => obtain ⟨s,h,hs⟩ := larger n; rw [h,List.length_append]; omega

private theorem prefix_le (k t : ℕ) (h : k≤t) : List.IsPrefix (level k) (level t) := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ t ht ih =>
    obtain ⟨s,he,_⟩ := larger t
    exact ih.trans ⟨s,he.symm⟩

def W (i : ℕ) : Kind := (level i)[i]'(long_enough i)

theorem generates : Generated W := by
  intro t i hi
  unfold W
  rcases le_total i t with h|h
  · exact (prefix_le i t h).getElem (long_enough i)
  · exact ((prefix_le t i h).getElem hi).symm

private theorem boundary_take (t i : ℕ) (hi : i≤(level t).length) :
    boundary W i=(((level t).take i).flatMap rule).length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh : i<(level t).length := by omega
    rw [boundary,ih (by omega),generates t i hh,List.take_succ_eq_append_getElem hh]
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]

theorem substitution (i j : ℕ) (hj : j<(rule (W i)).length) :
    W (boundary W i+j)=(rule (W i))[j] := by
  have hl := long_enough i
  let l := ((level i).take i).flatMap rule
  let r := ((level i).drop (i+1)).flatMap rule
  have dec : level (i+1) = l++(rule (W i)++r) := by
    have t := List.take_append_drop (i+1) (level i)
    rw [List.take_succ_eq_append_getElem hl] at t
    change (level i).flatMap rule=_
    conv_lhs => rw [← t,List.flatMap_append,List.flatMap_append]
    simp [l,r,W,List.append_assoc]
  have len : boundary W i=l.length := boundary_take i i (by omega)
  have hb : boundary W i+j<(level (i+1)).length := by simp only [dec,List.length_append,len]; omega
  apply Option.some.inj
  rw [generates (i+1) _ hb,← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,dec,len,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left hj]

private def good : Bool → List Kind → Prop
  | _, [] => True
  | b, x::s => decide (x=.C)=b ∧ good (!b) s

private theorem good_sub (s : List Kind) (b : Bool) (h : good b s) :
    good b (s.flatMap rule) := by
  induction s generalizing b with
  | nil => trivial
  | cons x s ih =>
    obtain ⟨he,hs⟩ := h
    have H := ih _ hs
    cases x <;> cases b <;> simp_all [good,rule]

private theorem good_level (n : ℕ) : good false (level n) := by
  induction n with
  | zero => simp [level,good]
  | succ n ih => exact good_sub _ _ ih

private theorem neighbors (s : List Kind) (b : Bool) (h : good b s)
    (i : ℕ) (hi : i+1<s.length) : (s[i+1]=.C ↔ s[i]≠.C) := by
  induction s generalizing b i with
  | nil => simp at hi
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := h
    cases i with
    | zero =>
      cases s with
      | nil => simp at hi
      | cons y s =>
        obtain ⟨hy,_⟩ := hs
        cases x <;> cases y <;> cases b <;> simp_all
    | succ i => exact ih _ hs i (by simpa using hi)

theorem next_C (i : ℕ) : W (i+1)=.C ↔ W i≠.C := by
  have h := long_enough (i+1)
  rw [generates (i+1) (i+1) h,generates (i+1) i (by omega)]
  exact neighbors _ _ (good_level _) _ h

end OMA.S_oeis_a163801


namespace OMA.S_oeis_a163801

abbrev P := boundary W

theorem step (i : ℕ) : P (i+1)=P i+(rule (W i)).length := rfl

theorem increasing : StrictMono P := strictMono_nat_of_lt_succ fun i => by
  rw [step]; have := len_pos (W i); omega

theorem lower (i : ℕ) : i≤P i := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (increasing (Nat.lt_succ_self i)))

private theorem ends_after (j : ℕ) : ∃ i,j<P (i+1) := ⟨j,by have := lower (j+1); omega⟩

def Q (j : ℕ) : ℕ := Nat.find (ends_after j)

theorem interval (j : ℕ) : P (Q j)≤j ∧ j<P (Q j+1) := by
  refine ⟨?_,Nat.find_spec (ends_after j)⟩
  cases h : Q j with
  | zero => change 0≤j; omega
  | succ t =>
    have ht : t<Q j := by omega
    have hh := Nat.find_min (ends_after j) ht
    simpa using hh

theorem q_eq (j i : ℕ) : Q j=i ↔ P i≤j ∧ j<P (i+1) := by
  constructor
  · rintro rfl; exact interval _
  · rintro ⟨lo,hi⟩
    obtain ⟨l,r⟩ := interval j
    by_contra! ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact (Nat.not_lt_of_ge ((increasing.monotone (Nat.succ_le_of_lt h)).trans lo)) r
    · exact (Nat.not_lt_of_ge ((increasing.monotone (Nat.succ_le_of_lt h)).trans l)) hi

private theorem stepD (i : ℕ) (h : W i=.D) : P (i+1)=P i+3 := by rw [step,h]; rfl
private theorem stepC (i : ℕ) (h : W i=.C) : P (i+1)=P i+1 := by rw [step,h]; rfl
private theorem stepX (i : ℕ) (h : W i=.X) : P (i+1)=P i+1 := by rw [step,h]; rfl

private theorem headC (i : ℕ) (h : W i=.C) : W (P i)=.C := by
  simpa [h,rule] using substitution i 0 (by simp [h,rule])
private theorem headD (i : ℕ) (h : W i≠.C) : W (P i)=.D := by
  cases e : W i <;> simp_all
  all_goals simpa [e,rule] using substitution i 0 (by simp [e,rule])

theorem rowD (i : ℕ) (h : W i=.D) :
    P (i+1)=P i+3 ∧ P (P i+1)=P (P i)+3 ∧ P (P i+2)=P (P i)+4 ∧
    P (P i+3)=P (P i)+5 ∧ P (P i+4)=P (P i)+6 := by
  have a := stepD i h
  have b := stepD _ (headD i (by simp [h]))
  have y : W (P i+1)=.C := by simpa [h,rule] using substitution i 1 (by simp [h,rule])
  have z : W (P i+2)=.X := by simpa [h,rule] using substitution i 2 (by simp [h,rule])
  have c := stepC _ y
  have d := stepX _ z
  have n := headC (i+1) ((next_C i).2 (by simp [h]))
  rw [a] at n
  have e := stepC _ n
  change P (P i+2)=_ at c
  change P (P i+3)=_ at d
  change P (P i+4)=_ at e
  exact ⟨a,b,by omega,by omega,by omega⟩

theorem rowX (i : ℕ) (h : W i=.X) :
    P (i+1)=P i+1 ∧ P (P i+1)=P (P i)+3 ∧ P (P i+2)=P (P i)+4 := by
  have a := stepX i h
  have b := stepD _ (headD i (by simp [h]))
  have x := headC (i+1) ((next_C i).2 (by simp [h]))
  rw [a] at x
  have c := stepC _ x
  change P (P i+2)=_ at c
  exact ⟨a,b,by omega⟩

theorem rowC (i : ℕ) (h : W i=.C) :
    P (i+1)=P i+1 ∧ P (P i+1)=P (P i)+1 ∧ P (P i+2)=P (P i)+4 := by
  have a := stepC i h
  have b := stepC _ (headC i h)
  have n := headD (i+1) (fun hc => ((next_C i).1 hc) h)
  rw [a] at n
  have c := stepD _ n
  change P (P i+2)=_ at c
  exact ⟨a,b,by omega⟩

theorem double_pos (i : ℕ) : P (P i)=i+P i+(if W i=.C then 1 else 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases h : W i with
    | D =>
      obtain ⟨a,_,_,d,_⟩ := rowD i h
      have hx := (next_C i).2 (by simp [h])
      simp [h] at ih
      rw [hx,a,d]; simp; omega
    | X =>
      obtain ⟨a,b,_⟩ := rowX i h
      have hx := (next_C i).2 (by simp [h])
      simp [h] at ih
      rw [hx,a,b]; simp; omega
    | C =>
      obtain ⟨a,b,_⟩ := rowC i h
      have hx : W (i+1)≠.C := fun e => ((next_C i).1 e) h
      simp [h] at ih
      rw [if_neg hx,a,b]; omega

end OMA.S_oeis_a163801


namespace OMA.S_oeis_a163801

theorem shift (j : ℕ) : Q (j+2)+Q (Q j)=j := by
  let i := Q (Q j)
  obtain ⟨outerL,outerR⟩ := interval j
  obtain ⟨innerL,innerR⟩ := interval (Q j)
  change P i≤Q j at innerL
  change Q j<P (i+1) at innerR
  have lo := (increasing.monotone innerL).trans outerL
  have hi := outerR.trans_le (increasing.monotone innerR)
  change j < P (P (i+1)) at hi
  have S := double_pos i
  change Q (j+2)+i=j
  have put (k : ℕ) (eq : P i+k+i=j) (left : P (P i+k)≤j+2)
      (right : j+2<P (P i+k+1)) : Q (j+2)+i=j := by
    rw [(q_eq _ _).2 ⟨left,right⟩]; exact eq
  cases h : W i with
  | D =>
    obtain ⟨a,b,c,d,e⟩ := rowD i h
    have f : P (P i+4)<P (P i+5) := increasing (by omega)
    rw [a,d] at hi
    simp [h] at S
    obtain h0|h1|h2|h3|h4 : j=P (P i) ∨ j=P (P i)+1 ∨ j=P (P i)+2 ∨
      j=P (P i)+3 ∨ j=P (P i)+4 := by omega
    · exact put 0 (by omega) (by simpa using (show P (P i)≤j+2 by omega))
        (by change j+2<P (P i+1); omega)
    · exact put 1 (by omega) (by omega) (by change j+2<P (P i+2); omega)
    · exact put 2 (by omega) (by omega) (by change j+2<P (P i+3); omega)
    · exact put 3 (by omega) (by omega) (by change j+2<P (P i+4); omega)
    · exact put 4 (by omega) (by omega) (by change j+2<P (P i+5); omega)
  | X =>
    obtain ⟨a,b,c⟩ := rowX i h
    have d : P (P i+2)<P (P i+3) := increasing (by omega)
    rw [a,b] at hi
    simp [h] at S
    obtain h0|h1|h2 : j=P (P i) ∨ j=P (P i)+1 ∨ j=P (P i)+2 := by omega
    · exact put 0 (by omega) (by simpa using (show P (P i)≤j+2 by omega))
        (by change j+2<P (P i+1); omega)
    · exact put 1 (by omega) (by omega) (by change j+2<P (P i+2); omega)
    · exact put 2 (by omega) (by omega) (by change j+2<P (P i+3); omega)
  | C =>
    obtain ⟨a,b,c⟩ := rowC i h
    rw [a,b] at hi
    simp [h] at S
    exact put 1 (by omega) (by omega) (by change j+2<P (P i+2); omega)

def value : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => Q n+2

private theorem q_small (j : ℕ) (hj : j<3) : Q j=0 :=
  (q_eq _ 0).2 ⟨Nat.zero_le _,by change j<3; exact hj⟩

theorem sequence_rule : IsPlatt value := by
  refine ⟨rfl,rfl,?_⟩
  intro n
  rcases n with _|(_|i)
  · change Q 0+2=2-0
    rw [q_small 0 (by decide)]
  · change Q 1+2=3-1
    rw [q_small 1 (by decide)]
  · change Q (i+2)+2=i+2+2-(Q (Q i)+2)
    have := shift i; omega

theorem sequence_unique (b : ℕ → ℕ) (hb : IsPlatt b) : b=value := by
  have le (n : ℕ) : value n≤n := by
    rcases n with _|(_|i)
    · decide
    · decide
    · rw [sequence_rule.2.2]; omega
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|(_|i)
    · exact hb.1
    · exact hb.2.1
    · rw [hb.2.2, sequence_rule.2.2, ih i (by omega),ih (value i) (by have := le i; omega)]

theorem platt_tree : Statement := by
  refine ⟨value,W,sequence_rule,sequence_unique,?_,generates,?_,substitution⟩
  · change Q 0+2=2; rw [q_small 0 (by decide)]
  · intro i j
    change Q j+2=i+2 ↔ _
    rw [Nat.add_right_cancel_iff]
    exact q_eq j i

end OMA.S_oeis_a163801


theorem OMA.solution : type_of% @OMA.S_oeis_a163801.main := S_oeis_a163801.platt_tree
