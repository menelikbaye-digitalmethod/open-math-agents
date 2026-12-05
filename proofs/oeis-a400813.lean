import OMAStatements.S_oeis_a400813

/-! Major star triples in the Spectre substitution.

The finite transfer table enumerates the marked faces, edges and vertices
reachable from the Delta face under the registered subdivision. Comparing
counts on each of these cells proves the recurrence for all inflation levels.
The statement's marked-cell model is based on the substitution of Smith,
Myers, Kaplan and Goodman-Strauss and Simon Tatham's transition tables.

Source: https://oeis.org/A400813
-/

namespace OMA.A400813
open OMA.S_oeis_a400813

private abbrev Index := Fin 105
private abbrev V := Index → ℤ

private def cells : Array Cell := #[
  .face .D,
  .face .F,
  .face .P,
  .face .G,
  .face .S,
  .face .X,
  .edge (.F,0) (.G,5),
  .edge (.F,1) (.S,5),
  .edge (.F,2) (.P,0),
  .edge (.P,1) (.S,4),
  .edge (.G,2) (.X,1),
  .edge (.D,1) (.G,3),
  .edge (.G,4) (.S,0),
  .edge (.D,0) (.S,1),
  .edge (.F,0) (.S,2),
  .edge (.D,2) (.X,0),
  .edge (.D,4) (.X,1),
  .edge (.D,5) (.F,1),
  .edge (.F,2) (.X,0),
  .vertex [(.F,1),(.G,5),(.S,0)],
  .vertex [(.F,2),(.P,1),(.S,5)],
  .vertex [(.D,2),(.G,3),(.X,1)],
  .vertex [(.D,1),(.G,4),(.S,1)],
  .vertex [(.D,0),(.F,1),(.S,2)],
  .vertex [(.D,5),(.F,2),(.X,1)],
  .face .Y,
  .edge (.G,2) (.Y,1),
  .edge (.D,2) (.Y,0),
  .edge (.D,4) (.Y,1),
  .edge (.F,2) (.Y,0),
  .vertex [(.D,2),(.G,3),(.Y,1)],
  .vertex [(.D,5),(.F,2),(.Y,1)],
  .edge (.S,4) (.Y,1),
  .vertex [(.F,2),(.S,5),(.Y,1)],
  .face .J,
  .edge (.S,4) (.X,1),
  .edge (.G,2) (.P,1),
  .edge (.J,0) (.S,2),
  .edge (.D,2) (.P,0),
  .edge (.D,5) (.J,1),
  .vertex [(.F,2),(.S,5),(.X,1)],
  .vertex [(.D,2),(.G,3),(.P,1)],
  .vertex [(.D,0),(.J,1),(.S,2)],
  .face .L,
  .edge (.G,5) (.L,0),
  .edge (.L,1) (.S,5),
  .edge (.L,2) (.P,0),
  .vertex [(.G,5),(.L,1),(.S,0)],
  .vertex [(.L,2),(.P,1),(.S,5)],
  .edge (.D,4) (.P,1),
  .vertex [(.D,5),(.F,2),(.P,1)],
  .edge (.P,3) (.Y,2),
  .edge (.G,1) (.P,4),
  .vertex [(.G,2),(.P,4),(.Y,2)],
  .edge (.G,0) (.X,4),
  .edge (.F,5) (.X,5),
  .edge (.D,3) (.F,4),
  .edge (.F,3) (.X,2),
  .edge (.P,5) (.X,3),
  .vertex [(.F,0),(.G,0),(.X,5)],
  .vertex [(.D,3),(.F,5),(.X,0)],
  .vertex [(.D,4),(.F,4),(.X,2)],
  .vertex [(.F,3),(.P,0),(.X,3)],
  .edge (.F,3) (.F,4),
  .vertex [(.F,3),(.F,5),(.X,0)],
  .edge (.G,0) (.J,4),
  .edge (.F,5) (.J,5),
  .edge (.F,4) (.S,3),
  .vertex [(.F,0),(.G,0),(.J,5)],
  .vertex [(.F,5),(.J,0),(.S,3)],
  .vertex [(.F,4),(.S,4),(.X,2)],
  .edge (.J,3) (.L,5),
  .edge (.G,0) (.J,2),
  .edge (.D,4) (.G,1),
  .edge (.D,3) (.X,2),
  .vertex [(.G,0),(.J,3),(.L,0)],
  .vertex [(.D,5),(.G,1),(.J,2)],
  .vertex [(.D,4),(.G,2),(.X,2)],
  .vertex [(.D,3),(.P,0),(.X,3)],
  .edge (.L,3) (.X,2),
  .edge (.G,1) (.L,4),
  .vertex [(.L,3),(.P,0),(.X,3)],
  .vertex [(.G,2),(.L,4),(.X,2)],
  .vertex [(.G,1),(.P,5),(.X,4)],
  .vertex [(.G,1),(.J,4),(.L,5)],
  .edge (.Y,2) (.Y,3),
  .edge (.S,3) (.Y,4),
  .edge (.F,5) (.Y,5),
  .vertex [(.S,4),(.Y,2),(.Y,4)],
  .vertex [(.F,0),(.S,3),(.Y,5)],
  .vertex [(.F,3),(.F,5),(.Y,0)],
  .vertex [(.F,4),(.F,4),(.F,4)],
  .edge (.P,2) (.P,3),
  .vertex [(.G,2),(.P,2),(.P,4)],
  .edge (.D,3) (.Y,4),
  .edge (.Y,5) (.Y,5),
  .edge (.P,2) (.Y,3),
  .vertex [(.D,4),(.Y,2),(.Y,4)],
  .vertex [(.D,3),(.Y,0),(.Y,5)],
  .vertex [(.D,4),(.P,2),(.Y,4)],
  .vertex [(.P,2),(.S,4),(.Y,4)],
  .vertex [(.D,3),(.F,5),(.Y,0)],
  .vertex [(.P,3),(.P,3),(.Y,3)],
  .vertex [(.P,3),(.Y,3),(.Y,3)],
  .vertex [(.Y,3),(.Y,3),(.Y,3)]]
private def edges : Array (List Index) := #[
  [1,2,3,4,5,0,1,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],
  [1,2,3,4,25,0,1,25,6,7,8,9,26,11,12,13,14,27,28,17,29,19,20,30,22,23,31],
  [1,25,3,4,25,0,1,5,6,7,29,32,26,11,12,13,14,27,16,17,18,19,33,30,22,23,24],
  [1,5,3,4,2,0,34,6,7,18,35,36,11,12,13,37,38,39,19,40,41,22,42],
  [43,2,3,4,5,0,1,5,44,45,46,9,10,11,12,13,14,15,16,17,18,47,48,21,22,23,24],
  [1,25,3,4,25,0,1,2,6,7,29,32,26,11,12,13,14,27,49,17,8,19,33,30,22,23,50],
  [51,52,53],
  [54,55,56,57,58,59,60,61,62],
  [52,51,53],
  [54,55,63,59,64],
  [63,55,54,64,59],
  [65,66,67,57,58,68,69,70,62],
  [71,72,73,74,58,75,76,77,78],
  [58,79,80,81,82],
  [51,52,53],
  [52,51,53],
  [63,55,54,64,59],
  [58,57,56,55,54,62,61,60,59],
  [52,51,53],
  [83],
  [83],
  [83],
  [84],
  [83],
  [83],
  [1,25,3,4,25,0,1,25,6,7,29,32,26,11,12,13,14,27,28,17,29,19,33,30,22,23,31],
  [63,55,54,64,59],
  [52,51,53],
  [63,55,54,64,59],
  [52,51,53],
  [83],
  [83],
  [63,55,54,64,59],
  [83],
  [1,2,3,4,25,0,1,2,6,7,8,9,26,11,12,13,14,27,49,17,8,19,20,30,22,23,50],
  [63,55,54,64,59],
  [63,55,54,64,59],
  [51,52,53],
  [52,51,53],
  [58,57,56,55,54,62,61,60,59],
  [83],
  [83],
  [83],
  [1,2,3,4,25,0,1,5,6,7,8,9,26,11,12,13,14,27,16,17,18,19,20,30,22,23,24],
  [52,51,53],
  [54,55,56,57,58,59,60,61,62],
  [52,51,53],
  [83],
  [83],
  [63,55,54,64,59],
  [83],
  [85,86,87,63,88,89,90],
  [54,55,63,59,64],
  [91],
  [92,52,93],
  [85,94,95,94,96,97,98,98,99],
  [96,86,87,63,100,89,90],
  [96,86,87,63,100,89,90],
  [58,57,56,87,86,85,62,61,101,89,88],
  [102],
  [103],
  [91],
  [103],
  [96,86,87,63,100,89,90],
  [103],
  [92,52,93],
  [85,94,95,94,96,97,98,98,99],
  [63,87,86,96,90,89,100],
  [102],
  [103],
  [91],
  [96,86,87,56,57,58,100,89,101,61,62],
  [92,52,93],
  [63,55,54,64,59],
  [96,86,87,63,100,89,90],
  [102],
  [83],
  [91],
  [103],
  [96,86,87,63,100,89,90],
  [54,55,63,59,64],
  [103],
  [91],
  [83],
  [83],
  [63,87,86,85,90,89,88],
  [96,86,87,63,100,89,90],
  [85,94,95,94,85,97,98,98,97],
  [91],
  [103],
  [103],
  [91],
  [63,87,86,85,90,89,88],
  [91],
  [96,86,87,63,100,89,90],
  [85,94,95,94,85,97,98,98,97],
  [63,87,86,85,90,89,88],
  [91],
  [103],
  [91],
  [91],
  [103],
  [104],
  [104],
  [104]]
private def profiles : Array (Array ℤ) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,1,0,0,0,1,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,1,1,1,1],
  #[0,0,0,0,0,0,0,3,0,2,2,3,2,1,0,0,2,3,0,0,0,0,0,0,0,0,2,0,2,0,0,0,2,0,0,2,2,0,0,3,0,0,0,0,0,3,0,0,0,2,0,2,2,0,0,2,2,2,3,1,1,0,1,2,1,0,2,2,1,1,0,3,0,2,2,1,0,0,1,2,2,1,0,0,0,2,2,2,0,1,1,0,2,0,2,2,2,0,1,0,0,1,1,1,1],
  #[18,18,18,16,18,18,4,12,4,6,6,12,12,8,4,4,6,12,4,0,0,0,0,0,0,18,6,4,6,4,0,0,6,0,18,6,6,4,4,12,0,0,0,18,4,12,4,0,0,6,0,10,6,0,4,12,10,10,16,1,1,0,1,10,1,4,12,10,1,1,0,16,4,6,10,1,0,0,1,10,6,1,0,0,0,10,10,12,0,1,1,0,10,0,10,12,10,0,1,0,0,1,1,1,1],
  #[236,236,236,208,236,236,16,55,16,28,28,55,54,33,16,16,28,55,16,0,0,0,0,0,0,236,28,16,28,16,0,0,28,0,236,28,28,16,16,55,0,0,0,236,16,55,16,0,0,28,0,44,28,0,16,54,44,44,71,1,1,0,1,44,1,16,54,44,1,1,0,71,16,28,44,1,0,0,1,44,28,1,0,0,0,44,44,54,0,1,1,0,44,0,44,54,44,0,1,0,0,1,1,1,1],
  #[2276,2276,2276,1996,2276,2276,72,232,72,116,116,232,232,144,72,72,116,232,72,0,0,0,0,0,0,2276,116,72,116,72,0,0,116,0,2276,116,116,72,72,232,0,0,0,2276,72,232,72,0,0,116,0,188,116,0,72,232,188,188,304,1,1,0,1,188,1,72,232,188,1,1,0,304,72,116,188,1,0,0,1,188,116,1,0,0,0,188,188,232,0,1,1,0,188,0,188,232,188,0,1,0,0,1,1,1,1],
  #[0,0,0,-4,0,0,40,-39,40,-40,-40,-39,2,39,40,40,-40,-39,40,0,0,0,0,0,0,0,-40,40,-40,40,0,0,-40,0,0,-40,-40,40,40,-39,0,0,0,0,40,-39,40,0,0,-40,0,0,-40,0,40,2,0,0,1,-1,-1,0,-1,0,-1,40,2,0,-1,-1,0,1,40,-40,0,-1,0,0,-1,0,-40,-1,0,0,0,0,0,2,0,-1,-1,0,0,0,0,2,0,0,-1,0,0,-1,0,0,0],
  #[0,0,0,0,0,0,-40,40,-40,40,40,40,0,-40,-40,-40,40,40,-40,0,0,0,0,0,0,0,40,-40,40,-40,0,0,40,0,0,40,40,-40,-40,40,0,0,0,0,-40,40,-40,0,0,40,0,0,40,0,-40,0,0,0,0,0,0,0,0,0,0,-40,0,0,0,0,0,0,-40,40,0,0,0,0,0,0,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

private def cell (i : Index) : Cell := cells[i.val]?.getD (.face .D)
private def adj (i : Index) : List Index := edges[i.val]?.getD []
private def v (j : ℕ) (i : Index) : ℤ := ((profiles[j]?).getD #[])[i.val]?.getD 0

private def advance (w : V) (i : Index) : ℤ := ((adj i).map w).sum

private theorem mappedSum_add (l : List Index) (f g : V) :
    (l.map (f+g)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]; ring

private theorem mappedSum_smul (l : List Index) (a : ℤ) (f : V) :
    (l.map (a • f)).sum = a*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,Pi.smul_apply,smul_eq_mul,ih]; ring

private def T : V →ₗ[ℤ] V where
  toFun := advance
  map_add' f g := funext fun i => mappedSum_add (adj i) f g
  map_smul' a f := funext fun i => mappedSum_smul (adj i) a f

set_option maxRecDepth 6000 in
private theorem checked_edges : ∀ i : Index, expand (cell i)=(adj i).map cell := by decide +kernel

private def stars (n : ℕ) (c : Cell) : ℤ := ((descendants n c).countP major : ℕ)

private theorem stars_add (l : List Cell) (n : ℕ) :
    (((l.flatMap (descendants n)).countP major : ℕ) : ℤ)=(l.map (stars n)).sum := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.flatMap_cons,List.countP_append,Nat.cast_add,List.map_cons,List.sum_cons,ih,stars]

set_option maxRecDepth 6000 in
private theorem checked_marks : ∀ i : Index, stars 0 (cell i)=v 0 i := by decide +kernel

private theorem states (n : ℕ) : (fun i => stars n (cell i))=(T^n) (v 0) := by
  induction n with
  | zero => exact funext checked_marks
  | succ n ih =>
    funext i
    change (((((expand (cell i)).flatMap (descendants n)).countP major : ℕ)):ℤ)=_
    rw [stars_add,checked_edges,List.map_map,pow_succ',Module.End.mul_apply,←ih]
    rfl

set_option maxRecDepth 6000 in
private theorem checked_steps : ∀ j : Fin 5, ∀ i : Index, advance (v j) i=v (j.val+1) i := by decide +kernel

private theorem small (j : ℕ) (hj : j≤5) : (T^j) (v 0)=v j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega)]
    exact funext (checked_steps ⟨j,by omega⟩)

set_option maxRecDepth 6000 in
private theorem residual : v 6=v 5-(13:ℤ) • v 4+(44:ℤ) • v 3-(28:ℤ) • v 2-(5:ℤ) • v 1+v 0 := by
  funext i
  exact (by decide +kernel : ∀ j : Index, v 6 j=v 5 j-13*v 4 j+44*v 3 j-28*v 2 j-5*v 1 j+v 0 j) i

set_option maxRecDepth 6000 in
private theorem residual_step : T (v 6)=v 7 ∧ T (v 7)= -v 7 := by
  have eq : ∀ i : Index, advance (v 6) i=v 7 i ∧ advance (v 7) i= -v 7 i := by decide +kernel
  exact ⟨funext fun i => (eq i).1,funext fun i => (eq i).2⟩

private theorem annihilate (n : ℕ) : (T^n) (v 6) 0=0 ∧ (T^n) (v 7) 0=0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [pow_succ]
    simp only [Module.End.mul_apply,residual_step.1,residual_step.2,map_neg,Pi.neg_apply,ih.2,neg_zero,and_self]

private theorem term (n j : ℕ) (hj : j≤5) : (T^n) (v j) 0=(a (n+j):ℤ) := by
  rw [←small j hj,←Module.End.mul_apply,←pow_add,←states]
  rfl

theorem recurrence (n : ℕ) : (a (n+5):ℤ)=13*(a (n+4):ℤ)-44*(a (n+3):ℤ)+28*(a (n+2):ℤ)+5*(a (n+1):ℤ)-a n := by
  have z := (annihilate n).1
  rw [residual] at z
  simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    term n 5 (by decide),term n 4 (by decide),term n 3 (by decide),term n 2 (by decide),
    term n 1 (by decide),term n 0 (by decide),Nat.add_zero] at z
  linear_combination z

theorem initial : a 0=0 ∧ a 1=0 ∧ a 2=0 ∧ a 3=18 ∧ a 4=236 := by
  have base (j : ℕ) (hj : j≤5) : (a j:ℤ)=v j 0 := by simpa using (term 0 j hj).symm
  have hs : v 0 0=0 ∧ v 1 0=0 ∧ v 2 0=0 ∧ v 3 0=18 ∧ v 4 0=236 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4⟩ := hs
  exact ⟨by exact_mod_cast (base 0 (by decide)).trans h0,
    by exact_mod_cast (base 1 (by decide)).trans h1,by exact_mod_cast (base 2 (by decide)).trans h2,
    by exact_mod_cast (base 3 (by decide)).trans h3,by exact_mod_cast (base 4 (by decide)).trans h4⟩

end OMA.A400813

namespace OMA.A400813
open PowerSeries

theorem series_of_recurrence (a : ℕ → ℕ) (h0 : a 0=0) (h1 : a 1=0)
    (h2 : a 2=0) (h3 : a 3=18) (h4 : a 4=236)
    (recurrence : ∀ n, 5≤n → (a n : ℤ)=13*(a (n-1):ℤ)-44*a (n-2)+
      28*a (n-3)+5*a (n-4)-a (n-5)) :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1-X)*(1-8*X+X^2)*(1-4*X-X^2)) =
    2*X^3*(9+X) := by
  let F := PowerSeries.mk (fun n => (a n : ℤ))
  have poly : F*((1-X)*(1-8*X+X^2)*(1-4*X-X^2)) =
      F-C (13:ℤ)*(X^1*F)+C (44:ℤ)*(X^2*F)-C (28:ℤ)*(X^3*F)-
      C (5:ℤ)*(X^4*F)+X^5*F := by
    simp only [map_ofNat]
    ring
  have num : (2:PowerSeries ℤ)*X^3*(9+X) = C (18:ℤ)*X^3+C (2:ℤ)*X^4 := by
    simp only [map_ofNat]
    ring
  change F*_ = _
  rw [poly,num]
  ext n
  simp only [map_sub,map_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,F,coeff_mk]
  by_cases hn : 5≤n
  · simp only [if_pos (by omega : 1≤n),if_pos (by omega : 2≤n),if_pos (by omega : 3≤n),
      if_pos (by omega : 4≤n),if_pos hn,if_neg (by omega : n≠3),if_neg (by omega : n≠4)]
    linarith [recurrence n hn]
  · interval_cases n <;> norm_num [h0,h1,h2,h3,h4]

end OMA.A400813

open OMA.S_oeis_a400813 in
theorem OMA.solution : type_of% @OMA.S_oeis_a400813.main := by
  have recu (n : ℕ) (hn : 5≤n) : (a n:ℤ) =
      13*(a (n-1):ℤ)-44*a (n-2)+28*a (n-3)+5*a (n-4)-a (n-5) := by
    obtain ⟨j,rfl⟩ : ∃ j, n=j+5 := ⟨n-5,by omega⟩
    simpa using A400813.recurrence j
  obtain ⟨h0,h1,h2,h3,h4⟩ := A400813.initial
  exact ⟨recu,A400813.series_of_recurrence a h0 h1 h2 h3 h4 recu⟩
