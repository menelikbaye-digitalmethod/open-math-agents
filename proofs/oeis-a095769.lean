import OMAStatements.S_oeis_a095769

/-!
# Cloitre's depth-three Conway recurrence

Cloitre conjectured the limiting slope in OEIS A095769. Isgur and Rahman
proved slow growth and generalized Fibonacci anchors for this family.
The depth-two word method is due to Grytczuk and to Cloitre, Ma and Zhang.
We use their Pascal-word replacement identity. Here three linked streams
give the full depth-three difference words and their uniformly balanced
prefixes.

Literature:
* https://oeis.org/A095769
* https://doi.org/10.37236/583
* https://doi.org/10.1016/j.disc.2003.10.022
* https://arxiv.org/abs/2611.15815
-/

namespace ConwayThree
open OMA.S_oeis_a095769

@[simp] theorem table_len (r : ℕ) : (table r).length = r+2 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [table,extend,ih]

private theorem term_prefix {l m : List ℕ} (h : l <+: m) {i : ℕ} (hi : i ≤ l.length) :
    term l i = term m i := by
  obtain ⟨s,rfl⟩ := h
  by_cases h0 : i=0
  · simp [term,h0]
  · simp only [term,h0,if_false]
    exact (List.getD_append _ _ _ _ (by omega)).symm

private theorem table_prefix {r t : ℕ} (h : r ≤ t) : table r <+: table t := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ t _ ih => exact ih.trans (List.prefix_append _ _)

theorem lookup {r i : ℕ} (h : i≤r+2) : term (table r) i = a i := by
  unfold a
  by_cases hr : r ≤ i
  · exact term_prefix (table_prefix hr) (by simpa using h)
  · exact (term_prefix (table_prefix (by omega : i≤r)) (by simp)).symm

theorem raw (n : ℕ) (hn : 3≤n) (h1 : a (n-1)<n) (h2 : a (a (n-1))<n)
    (h3 : 0<a (a (a (n-1)))) (h4 : a (a (a (n-1)))<n) :
    a n = a (a (a (a (n-1)))) + a (n-a (a (a (n-1)))) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have head : a (r+3) = term (table (r+1)) (r+3) := (lookup (by omega)).symm
  rw [head,table,extend]
  simp only [table_len,term,Nat.add_assoc,Nat.reduceAdd,Nat.succ_ne_zero,if_false]
  simp only [show r+3-1=r+2 by omega] at *
  have e1 := lookup (r:=r) (i:=r+2) (by omega)
  have e2 := lookup (r:=r) (i:=a (r+2)) (by omega)
  have e3 := lookup (r:=r) (i:=a (a (r+2))) (by omega)
  have e4 := lookup (r:=r) (i:=a (a (a (r+2)))) (by omega)
  have e5 := lookup (r:=r) (i:=r+3-a (a (a (r+2)))) (by omega)
  simp_all [term]

theorem bounds_rec (n : ℕ) : (1≤n → 1≤a n) ∧ a n ≤ n ∧ (2≤n → a n < n) ∧
    (3≤n → a n = a (a (a (a (n-1)))) + a (n-a (a (a (n-1))))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<3
    · interval_cases n <;> decide
    have u := ih (n-1) (by omega)
    have b := u.1 (by omega)
    have c := u.2.2.1 (by omega)
    have v := ih (a (n-1)) (by omega)
    have w := ih (a (a (n-1))) (by omega)
    have v1 := v.1 b
    have w1 := w.1 v1
    have eq := raw n (by omega) (by omega) (by omega) w1 (by omega)
    have t := ih (a (a (a (n-1)))) (by omega)
    have z := ih (n-a (a (a (n-1)))) (by omega)
    have t0 := t.1 w1
    have z0 := z.1 (by omega)
    have zlt := z.2.2.1 (by omega)
    omega

theorem rec_eq {n : ℕ} (hn : 3≤n) :
    a n = a (a (a (a (n-1)))) + a (n-a (a (a (n-1)))) := (bounds_rec n).2.2.2 hn

def Step (x y : ℕ) := x ≤ y ∧ y ≤ x+1

theorem slow (n : ℕ) : Step (a n) (a (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<3
    · interval_cases n <;> unfold Step <;> decide
    have lift {x y : ℕ} (hy : x<n) (st : Step x y) : Step (a x) (a y) := by
      rcases (show y=x ∨ y=x+1 by unfold Step at st; omega) with rfl | rfl
      · exact ⟨le_rfl,by omega⟩
      · exact ih x hy
    let x := a (a (a (n-1)))
    let y := a (a (a n))
    have ha := (bounds_rec (n-1)).2.1
    have hb := (bounds_rec (a (n-1))).2.1
    have hc := (bounds_rec (a (a (n-1)))).2.1
    have st0 : Step (n-1) n := by constructor <;> omega
    have st1 := lift (by omega) st0
    have st2 := lift (by omega) st1
    have st3 : Step x y := lift (by omega) st2
    have pos : 0<x := (bounds_rec _).1 ((bounds_rec _).1 ((bounds_rec _).1 (by omega)))
    have hx : x<n := by dsimp [x]; omega
    have r₀ : a n = a x + a (n-x) := rec_eq (by omega)
    have r₁ : a (n+1) = a y + a (n+1-y) := by simpa [y] using rec_eq (n:=n+1) (by omega)
    change a n ≤ a (n+1) ∧ a (n+1) ≤ a n+1
    rw [r₁,r₀]
    rcases (show y=x ∨ y=x+1 by unfold Step at st3; omega) with eq | eq
    · rw [eq, show n+1-x=n-x+1 by omega]
      exact ⟨Nat.add_le_add_left (ih _ (by omega)).1 _,by have := (ih (n-x) (by omega)).2; omega⟩
    · rw [eq, show n+1-(x+1)=n-x by omega]
      have := ih x hx
      unfold Step at this
      omega

theorem mono : Monotone a := monotone_nat_of_le_succ (fun n => (slow n).1)

end ConwayThree

namespace ConwayThree
open OMA.S_oeis_a095769

theorem unbounded (k : ℕ) : ∃ n, k ≤ a n := by
  induction k with
  | zero => exact ⟨0,by omega⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    by_contra! h
    have eq {j : ℕ} (hj : n≤j) : a j=k := by have := mono hj; have := h j; omega
    let N := n+k+3
    have hN : 3≤N := by dsimp [N]; omega
    have h1 : n≤N-1 := by dsimp [N]; omega
    have h2 := (bounds_rec k).2.1
    have h3 := (bounds_rec (a k)).2.1
    have h4 : n≤N-a (a k) := by dsimp [N]; omega
    have rk := rec_eq hN
    rw [eq h1,eq h4,eq (by dsimp [N]; omega : n≤N)] at rk
    have posK : 0<k := by
      have hv := (bounds_rec (N-1)).1 (by omega)
      rwa [eq h1] at hv
    have := (bounds_rec _).1 ((bounds_rec _).1 ((bounds_rec _).1 posK))
    omega

noncomputable def first (k : ℕ) := Nat.find (unbounded k)
noncomputable def T (k : ℕ) := first (k+1)-1
noncomputable def mu (k : ℕ) := T k-T (k-1)

theorem before_iff {n k : ℕ} : first k ≤ n ↔ k ≤ a n := by
  constructor
  · intro h
    exact (Nat.find_spec (unbounded k)).trans (mono h)
  · exact Nat.find_min' (unbounded k)

private theorem first_pos (k : ℕ) : 0<first (k+1) := by
  by_contra! h
  have hw := before_iff.mp h
  have h0 : a 0 = 0 := rfl
  omega

theorem last_iff {n k : ℕ} : n ≤ T k ↔ a n ≤ k := by
  have h := first_pos k
  have hh := before_iff (n:=n) (k:=k+1)
  unfold T
  omega

theorem after_last (k : ℕ) : a (T k+1) = k+1 := by
  have ha : a (T k)≤k := last_iff.mp le_rfl
  have hb : ¬a (T k+1)≤k := fun hh => (by omega : ¬T k+1≤T k) (last_iff.mpr hh)
  have hc := (slow (T k)).2
  omega

theorem at_last (k : ℕ) : a (T k) = k := by
  have ha : a (T k)≤k := last_iff.mp le_rfl
  have hb := after_last k
  have hc := (slow (T k)).2
  omega

theorem last_strict : StrictMono T := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hh : T k+1≤T (k+1) := last_iff.mpr (after_last k).le
  omega

private theorem step_map {x y : ℕ} (h : Step x y) : Step (a x) (a y) := by
  rcases (show y=x ∨ y=x+1 by unfold Step at h; omega) with rfl | rfl
  · exact ⟨le_rfl,by omega⟩
  · exact slow _

private theorem last_one : T 1 = 2 := by
  have h1 : 2≤T 1 := last_iff.mpr (by decide : a 2≤1)
  have h2 : ¬3≤T 1 := fun h => (by decide : ¬a 3≤1) (last_iff.mp h)
  omega

private theorem last_two : T 2 = 3 := by
  have h1 : 3≤T 2 := last_iff.mpr (by decide : a 3≤2)
  have h2 : ¬4≤T 2 := fun h => (by decide : ¬a 4≤2) (last_iff.mp h)
  omega

theorem last_rec (k : ℕ) (hk : 2≤k) : T k = a (a k)+T (k-a (a (a k))) := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [last_two,show a (a 2)=1 by decide,show a 1=1 by decide]
    change 3=1+T 1
    rw [last_one]
  | succ k hk ih =>
    let z := a (a (k+1))
    let v := a z
    let s := z+T (k+1-v)
    have hzz := step_map (slow k)
    have hvv := step_map hzz
    have hmono : a (a k)≤z := hzz.1
    have hmono' : a (a (a k))≤v := hvv.1
    have hlt : a (a (a k))<k := by
      have := (bounds_rec k).2.2.1 hk
      have := (bounds_rec (a k)).2.1
      have := (bounds_rec (a (a k))).2.1
      omega
    have hs : T k<s := by
      rw [ih]
      dsimp only [s]
      by_cases eq : v=a (a (a k))
      · have h := last_strict (show k-a (a (a k))<k+1-v by omega)
        omega
      · have inc : v=a (a (a k))+1 := by have := hvv.2; change v≤_ at this; omega
        have hzlt : a (a k)<z := by
          by_contra! nq
          have eqz : z=a (a k) := by omega
          exact eq (congrArg a eqz)
        rw [inc,Nat.add_sub_add_right]
        omega
    have hak := at_last (k+1)
    have hab := after_last (k+1)
    have hTk : 2≤T (k+1) := by
      have hz := last_strict.monotone (show 1≤k+1 by omega)
      rwa [last_one] at hz
    have hr := rec_eq (n:=T (k+1)+1) (by omega)
    simp only [Nat.add_sub_cancel,hak] at hr
    change a (T (k+1)+1) = v+a (T (k+1)+1-z) at hr
    have hvbd : v≤k+1 := by have := hvv.2; change v≤_ at this; omega
    have hlo : T (k+1-v)<T (k+1)+1-z := by
      by_contra! h
      have := last_iff.mp h
      omega
    have hle : s≤T (k+1) := by dsimp [s]; omega
    have he : T (k+1)=s := by
      by_contra! neq
      have hle1 : a s≤k+1 := last_iff.mp hle
      have hge1 : k+1≤a s := by
        have := mono (show T k+1 ≤ s by omega)
        rw [after_last] at this
        omega
      have hle2 : a (s+1)≤k+1 := last_iff.mp (by omega)
      have hTk0 : 2 ≤ T k := by have hh := last_strict.monotone (show 1≤k by omega); rwa [last_one] at hh
      have hsr := rec_eq (n:=s+1) (by omega)
      rw [Nat.add_sub_cancel,show a s=k+1 by omega] at hsr
      change a (s+1)=v+a (s+1-z) at hsr
      rw [show s+1-z=T (k+1-v)+1 by dsimp [s]; omega,after_last] at hsr
      omega
    exact he


theorem frequency_rec (n : ℕ) (hn : 2 ≤ n) :
    let z := a (a (n+1))
    let z₀ := a (a n)
    let v := a z
    if a z₀ < v then mu (n+1) = 1 else mu (n+1) = mu (n+1-v) + (z-z₀) := by
  dsimp only
  have r := last_rec n hn
  have r' := last_rec (n+1) (by omega)
  have zz := step_map (slow n)
  have vv := step_map zz
  have hv : a (a (a n))≤n := by
    have := (bounds_rec n).2.1
    have := (bounds_rec (a n)).2.1
    have := (bounds_rec (a (a n))).2.1
    omega
  unfold mu
  simp only [Nat.add_sub_cancel]
  split_ifs with hh
  · have he : a (a (a (n+1))) = a (a (a n))+1 := by have := vv.2; omega
    have hz : a (a n)<a (a (n+1)) := by
      by_contra! nh
      have e : a (a n) = a (a (n+1)) := by have := zz.1; omega
      rw [e] at hh
      omega
    rw [he,Nat.add_sub_add_right] at r'
    have := zz.2
    omega
  · have he : a (a (a (n+1)))=a (a (a n)) := by have := vv.1; omega
    rw [he] at r' ⊢
    rw [show n+1-a (a (a n))-1=n-a (a (a n)) by omega]
    have ht := last_strict.monotone (show n-a (a (a n))≤n+1-a (a (a n)) by omega)
    have := zz.1
    omega

end ConwayThree

namespace ConwayThree

def g : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | n+3 => g (n+2) + g n

def W : ℕ → ℕ → List Bool
  | _, 0 => [false]
  | 0, _+1 => []
  | r+1, j+1 => if r=j then [true] else W r (j+1) ++ W r j

def C (l j shift : ℕ) : ℕ :=
  if 2*j+shift ≤ l then (l-(2*j+shift)).choose j else 0

def block (l j : ℕ) : List Bool :=
  List.replicate (C l j 1+C l j 2) true ++ W (l-2*j) j

def word (l : ℕ) : List Bool :=
  (List.range (l/3+1)).reverse.flatMap (block l)

end ConwayThree

namespace ConwayThree

inductive Run : List Bool → List Bool → List Bool → List ℕ → List ℕ → Prop
  | nil : Run [] [] [] [] []
  | u0 {u s t q o} (x : ℕ) (h : Run u s t q o) :
    Run (false::u) s t (x::q) (x::o)
  | u10 {u s t q o} (x : ℕ) (h : Run u s t q o) :
    Run (true::u) (false::s) t (x::q) (x::o)
  | u110 {u s t q o} (x : ℕ) (h : Run u s t q o) :
    Run (true::u) (true::s) (false::t) (x::q) ((x+1)::o)
  | u111 {u s t q o} (h : Run u s t q o) :
    Run (true::u) (true::s) (true::t) q (1::o)

theorem Run.append {u s t q o u' s' t' q' o'} (h : Run u s t q o) (h' : Run u' s' t' q' o') :
    Run (u++u') (s++s') (t++t') (q++q') (o++o') := by
  induction h with
  | nil => exact h'
  | u0 x _ ih => exact .u0 x ih
  | u10 x _ ih => exact .u10 x ih
  | u110 x _ ih => exact .u110 x ih
  | u111 _ ih => exact .u111 ih

theorem Run.unique {u s t q o p} (h : Run u s t q o) (g : Run u s t q p) : o=p := by
  induction h generalizing p <;> cases g <;> simp_all <;> solve_by_elim
end ConwayThree

namespace ConwayThree
open OMA.S_oeis_a095769

def seg {α} (f : ℕ → α) (p : ℕ) : ℕ → List α
  | 0 => []
  | n+1 => seg f p n ++ [f (p+n+1)]

def span {α} (f : ℕ → α) (p q : ℕ) := seg f p (q-p)

@[simp] theorem seg_length {α} (f : ℕ → α) (p n : ℕ) : (seg f p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seg,ih]

theorem seg_add {α} (f : ℕ → α) (p n m : ℕ) :
    seg f p (n+m) = seg f p n ++ seg f (p+n) m := by
  induction m with
  | zero => simp [seg]
  | succ m ih =>
    change seg f p (n+m) ++ [f (p+(n+m)+1)] = seg f p n ++ (seg f (p+n) m ++ [f (p+n+m+1)])
    rw [ih,List.append_assoc]
    simp only [Nat.add_assoc]

theorem span_join {α} (f : ℕ → α) {p q r : ℕ} (hpq : p≤q) (hqr : q≤r) :
    span f p r = span f p q ++ span f q r := by
  unfold span
  rw [show r-p=(q-p)+(r-q) by omega,seg_add,show p+(q-p)=q by omega]

def diff (k : ℕ) : Bool := decide (a (k-1)<a k)
def second (k : ℕ) := a (a k)
def third (k : ℕ) := a (second k)
def back (k : ℕ) := k-third k

private theorem step' {x y : ℕ} (h : Step x y) : Step (a x) (a y) := by
  rcases (show y=x ∨ y=x+1 by unfold Step at h; omega) with rfl|rfl
  · exact ⟨le_rfl,by omega⟩
  · exact slow _

private theorem back_mono : Monotone back := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (step' (step' (slow n))).2
  change n-a (a (a n)) ≤ n+1-a (a (a (n+1)))
  omega

private theorem span_inc {α} (f : ℕ → α) (n : ℕ) : span f n (n+1) = [f (n+1)] := by
  simp [span,seg]

private theorem one_run (n : ℕ) (hn : 2≤n) :
    Run (span diff n (n+1)) (span diff (a n) (a (n+1)))
      (span diff (second n) (second (n+1))) (span mu (back n) (back (n+1))) (span mu n (n+1)) := by
  have h1 := slow n
  have h2 : Step (second n) (second (n+1)) := step' h1
  have h3 : Step (third n) (third (n+1)) := step' h2
  have hv : third n ≤ n := by
    have := (bounds_rec n).2.1
    have := (bounds_rec (a n)).2.1
    have := (bounds_rec (a (a n))).2.1
    unfold third second
    omega
  have hμ := frequency_rec n hn
  change (if third n < third (n+1) then mu (n+1)=1 else
    mu (n+1)=mu (back (n+1))+(second (n+1)-second n)) at hμ
  rw [span_inc,span_inc mu n]
  have backS (e : third (n+1)=third n) : back (n+1)=back n+1 := by unfold back; omega
  have backE (e : third (n+1)=third n+1) : back (n+1)=back n := by unfold back; omega
  by_cases e1 : a (n+1)=a n
  · have e2 : second (n+1)=second n := congrArg a e1
    have e3 : third (n+1)=third n := congrArg a e2
    simp only [e3,lt_self_iff_false,if_false,e2,Nat.sub_self,Nat.add_zero] at hμ
    rw [hμ,backS e3,e1,e2,span_inc]
    simpa [span,seg,diff,e1] using (Run.u0 (mu (back n+1)) Run.nil)
  have s1 : a (n+1)=a n+1 := by unfold Step at h1; omega
  have d1 : diff (n+1)=true := by simp [diff,s1]
  rw [s1,span_inc,d1]
  by_cases e2 : second (n+1)=second n
  · have e3 : third (n+1)=third n := congrArg a e2
    have d2 : diff (a n+1)=false := by
      simp only [diff,Nat.add_sub_cancel,decide_eq_false_iff_not]
      change ¬second n < a (a n+1)
      rw [← s1]
      exact Nat.not_lt_of_ge e2.le
    simp only [e3,lt_self_iff_false,if_false,e2,Nat.sub_self,Nat.add_zero] at hμ
    rw [hμ,backS e3,e2,span_inc,d2]
    simpa [span,seg] using (Run.u10 (mu (back n+1)) Run.nil)
  have s2 : second (n+1)=second n+1 := by unfold Step at h2; omega
  have d2 : diff (a n+1)=true := by
    simp only [diff,Nat.add_sub_cancel,decide_eq_true_eq]
    change second n < a (a n+1)
    rw [←s1]
    change second n < second (n+1)
    omega
  rw [s2,span_inc,d2]
  by_cases e3 : third (n+1)=third n
  · have d3 : diff (second n+1)=false := by
      simp only [diff,Nat.add_sub_cancel,decide_eq_false_iff_not]
      rw [←s2]
      exact Nat.not_lt_of_ge e3.le
    simp only [e3,lt_self_iff_false,if_false,s2,Nat.add_sub_cancel_left] at hμ
    rw [hμ,backS e3,span_inc,d3]
    exact Run.u110 _ Run.nil
  · have s3 : third (n+1)=third n+1 := by unfold Step at h3; omega
    have hh : third n<third (n+1) := by omega
    simp only [hh,if_true] at hμ
    have d3 : diff (second n+1)=true := by
      simp only [diff,Nat.add_sub_cancel,decide_eq_true_eq]
      rw [←s2]
      exact hh
    rw [hμ,backE s3,d3]
    simpa [span,seg] using Run.u111 Run.nil

theorem actual_run {p q : ℕ} (hp : 2≤p) (hq : p≤q) :
    Run (span diff p q) (span diff (a p) (a q)) (span diff (second p) (second q))
      (span mu (back p) (back q)) (span mu p q) := by
  induction q,hq using Nat.le_induction with
  | base => simpa [span,seg] using Run.nil
  | succ q hq ih =>
    have j0 := span_join diff hq (Nat.le_succ q)
    have j1 := span_join diff (mono hq) (mono (Nat.le_succ q))
    have j2 := span_join diff (mono (mono hq)) (mono (mono (Nat.le_succ q)))
    have j3 := span_join mu (back_mono hq) (back_mono (Nat.le_succ q))
    have jo := span_join mu hq (Nat.le_succ q)
    rw [j0,j1,show span diff (second p) (second (q+1)) = _ from j2,j3,jo]
    exact ih.append (one_run q (by omega))

end ConwayThree

namespace ConwayThree
open OMA.S_oeis_a095769

def gap (k : ℕ) : List Bool := true :: List.replicate (k-1) false

private theorem seg_const {α} (f : ℕ → α) (v : α) {p n : ℕ}
    (h : ∀ i, p < i → i ≤ p+n → f i = v) : seg f p n = List.replicate n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change seg f p n ++ [f (p+n+1)] = _
    rw [ih (fun i hi hi' => h _ hi (by omega)), h _ (by omega) (by omega)]
    exact (List.replicate_succ' ..).symm

theorem gap_decoding (k : ℕ) : span diff (T k) (T (k+1)) = gap (mu (k+1)) := by
  have hh : T k < T (k+1) := last_strict (by omega)
  have first : diff (T k+1) = true := by simp [diff,at_last,after_last]
  have plateau {j : ℕ} (hj : T k < j) (hj' : j ≤ T (k+1)) : a j = k+1 := by
    have lo := mono (show T k+1 ≤ j by omega)
    rw [after_last] at lo
    have hi := last_iff.mp hj'
    omega
  rw [span_join diff (Nat.le_succ _) (show T k+1 ≤ T (k+1) by omega)]
  have left : span diff (T k) (T k+1) = [true] := by simp [span,seg,first]
  rw [left]
  unfold span gap mu
  rw [seg_const _ false]
  · simp only [List.singleton_append,List.cons.injEq,true_and,Nat.add_sub_cancel]
    congr 1
  · intro i hi hi'
    have v1 := plateau (j:=i-1) (by omega) (by omega)
    have v2 := plateau (j:=i) (by omega) (by omega)
    simp [diff,v1,v2]

theorem decode_range {p q : ℕ} (hpq : p≤q) :
    span diff (T p) (T q) = (span mu p q).flatMap gap := by
  induction q,hpq using Nat.le_induction with
  | base => simp [span,seg]
  | succ q hq ih =>
    rw [span_join diff (last_strict.monotone hq) (last_strict.monotone (Nat.le_succ q)),
      span_join mu hq (Nat.le_succ q),List.flatMap_append,ih,gap_decoding]
    simp [span,seg]

end ConwayThree

namespace ConwayThree
open OMA.S_oeis_a095769

theorem g_step (n : ℕ) : g (n+3)=g (n+2)+g n := rfl

theorem g_pos (n : ℕ) : 0<g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _|_|_|k := n
    any_goals decide
    rw [g_step]
    have := ih k (by omega)
    omega

theorem g_strict : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain _|_|n := n
  any_goals decide
  change g (n+2) < g (n+3)
  rw [g_step]
  have := g_pos n
  omega

def SegmentLaw (nu : ℕ → List ℕ) (l : ℕ) : Prop :=
  T (g (l+1))=g (l+2) ∧ T (g (l+2))=g (l+3) ∧
  span diff (g (l+2)) (g (l+3)) = word l ∧ span mu (g (l+1)) (g (l+2)) = nu l

theorem advance {nu : ℕ → List ℕ} {t : ℕ}
    (h0 : SegmentLaw nu t) (h1 : SegmentLaw nu (t+1)) (h2 : SegmentLaw nu (t+2))
    (hr : Run (word (t+2)) (word (t+1)) (word t) (nu (t+2)) (nu (t+3)))
    (hdec : (nu (t+3)).flatMap gap = word (t+3))
    (hlen : (word (t+3)).length = g (t+3)) : SegmentLaw nu (t+3) := by
  obtain ⟨t₁,t₂,d₀,_⟩ := h0
  obtain ⟨_,t₃,d₁,_⟩ := h1
  obtain ⟨_,t₄,d₂,f₂⟩ := h2
  have an {i : ℕ} (hi : T (g i)=g (i+1)) : a (g (i+1))=g i := hi ▸ at_last (g i)
  have a₂ := an t₁
  have a₃ := an t₂
  have a₄ := an t₃
  have a₅ := an t₄
  have hrange := g_strict.monotone (show t+4 ≤ t+5 by omega)
  have hlow : 2 ≤ g (t+4) := g_strict.monotone (show 1 ≤ t+4 by omega)
  have real := actual_run hlow hrange
  change Run (span diff (g (t+4)) (g (t+5))) (span diff (a (g (t+4))) (a (g (t+5))))
    (span diff (a (a (g (t+4)))) (a (a (g (t+5)))))
    (span mu (g (t+4)-a (a (a (g (t+4))))) (g (t+5)-a (a (a (g (t+5))))))
    (span mu (g (t+4)) (g (t+5))) at real
  have bk₁ : g (t+4)-g (t+1) = g (t+3) := by rw [g_step (t+1),Nat.add_sub_cancel]
  have bk₂ : g (t+5)-g (t+2) = g (t+4) := by rw [g_step (t+2),Nat.add_sub_cancel]
  simp only [Nat.add_assoc,Nat.reduceAdd] at a₂ a₃ a₄ a₅ d₀ d₁ d₂ f₂ t₄
  rw [a₅,a₄,a₃,a₂,bk₁,bk₂,d₂,d₁,d₀,f₂] at real
  have fr := real.unique hr
  have dw := decode_range hrange
  rw [t₄,fr,hdec] at dw
  have leT := last_strict.monotone hrange
  rw [t₄] at leT
  have len := congrArg List.length dw
  rw [hlen] at len
  simp only [span,seg_length] at len
  have nextT : T (g (t+5))=g (t+6) := by
    change T (g (t+5))=g (t+5)+g (t+3)
    omega
  exact ⟨t₄,nextT,nextT ▸ dw,fr⟩

end ConwayThree

namespace ConwayThree
open OMA.S_oeis_a095769

theorem seg_count (p n : ℕ) : (seg diff p n).count true = a (p+n)-a p := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    have hs := slow (p+n)
    have hm := mono (show p ≤ p+n by omega)
    by_cases he : a (p+n)<a (p+n+1)
    · have hb : diff (p+n+1)=true := by simpa [diff] using he
      simp [seg,List.count_append,ih,hb]
      change _ = a (p+n+1)-a p
      unfold Step at hs
      omega
    · have hb : diff (p+n+1)=false := by simpa [diff] using he
      simp [seg,List.count_append,ih,hb]
      change _ = a (p+n+1)-a p
      unfold Step at hs
      omega

theorem take_span {α} (f : ℕ → α) {p q k : ℕ} (hk : k ≤ q-p) :
    (span f p q).take k = seg f p k := by
  rw [span,show q-p=k+(q-p-k) by omega,seg_add]
  simpa only [seg_length] using List.take_left (l₁:=seg f p k) (l₂:=seg f (p+k) (q-p-k))

theorem word_prefix {l : ℕ} {nu : ℕ → List ℕ} (h : SegmentLaw nu l)
    (k : ℕ) (hk : k ≤ g (l+3)-g (l+2)) :
    a (g (l+2)+k) = g (l+1)+((word l).take k).count true := by
  obtain ⟨hT,_,hw,_⟩ := h
  rw [← hw,take_span _ hk,seg_count]
  have hbase := at_last (g (l+1))
  rw [hT] at hbase
  have hmono := mono (show g (l+2)≤g (l+2)+k by omega)
  omega

end ConwayThree

namespace ConwayThree
open OMA.S_oeis_a095769

private theorem last_exact {k n : ℕ} (hl : a n=k) (hu : a (n+1)=k+1) : T k = n := by
  have lo := last_iff.mpr hl.le
  have hi : ¬n+1≤T k := fun h => by have := last_iff.mp h; omega
  omega

def baseNu : ℕ → List ℕ
  | 2 => [1, 2]
  | 3 => [1, 1, 2]
  | 4 => [1, 2, 1, 2]
  | 5 => [1, 1, 1, 3, 1, 2]
  | _ => []

private theorem smallLast : ∀ k, 4≤k → k≤19 → T k = ([0,2,3,4,6,7,9,10,11,13,14,16,17,19,20,21,22,25,26,28,29,30,31,32,33,34,38,39,41] : List ℕ).getD k 0 := by
  intro k hl hu
  interval_cases k <;> apply last_exact <;> decide

set_option maxRecDepth 10000 in
theorem initial (l : ℕ) (hl : 2≤l) (hu : l≤5) : SegmentLaw baseNu l := by
  have h4 : T 4=6 := smallLast 4 (by decide) (by decide)
  have h5 : T 5=7 := smallLast 5 (by decide) (by decide)
  have h6 : T 6=9 := smallLast 6 (by decide) (by decide)
  have h7 : T 7=10 := smallLast 7 (by decide) (by decide)
  have h8 : T 8=11 := smallLast 8 (by decide) (by decide)
  have h9 : T 9=13 := smallLast 9 (by decide) (by decide)
  have h10 : T 10=14 := smallLast 10 (by decide) (by decide)
  have h11 : T 11=16 := smallLast 11 (by decide) (by decide)
  have h12 : T 12=17 := smallLast 12 (by decide) (by decide)
  have h13 : T 13=19 := smallLast 13 (by decide) (by decide)
  have h14 : T 14=20 := smallLast 14 (by decide) (by decide)
  have h15 : T 15=21 := smallLast 15 (by decide) (by decide)
  have h16 : T 16=22 := smallLast 16 (by decide) (by decide)
  have h17 : T 17=25 := smallLast 17 (by decide) (by decide)
  have h18 : T 18=26 := smallLast 18 (by decide) (by decide)
  have h19 : T 19=28 := smallLast 19 (by decide) (by decide)
  interval_cases l <;> refine ⟨?_,?_,?_,?_⟩
  · exact h4
  · exact h6
  · decide
  · change [(T 5 - T 4), (T 6 - T 5)] = [1, 2]
    rw [h4, h5, h6]

  · exact h6
  · exact h9
  · decide
  · change [(T 7 - T 6), (T 8 - T 7), (T 9 - T 8)] = [1, 1, 2]
    rw [h6, h7, h8, h9]

  · exact h9
  · exact h13
  · decide
  · change [(T 10 - T 9), (T 11 - T 10), (T 12 - T 11), (T 13 - T 12)] = [1, 2, 1, 2]
    rw [h9, h10, h11, h12, h13]

  · exact h13
  · exact h19
  · decide
  · change [(T 14 - T 13), (T 15 - T 14), (T 16 - T 15), (T 17 - T 16), (T 18 - T 17), (T 19 - T 18)] = [1, 1, 1, 3, 1, 2]
    rw [h13, h14, h15, h16, h17, h18, h19]


end ConwayThree

namespace ConwayThree

theorem W_length (r j : ℕ) : (W r j).length = r.choose j := by
  induction r generalizing j with
  | zero => cases j <;> simp [W]
  | succ r ih =>
    cases j with
    | zero => simp [W]
    | succ j =>
      by_cases e : r=j
      · subst j; simp [W]
      · simp [W,e,ih,Nat.choose_succ_succ,add_comm]

theorem W_ones_add (r j : ℕ) :
    (W r j).count true + (r-1).choose j = r.choose j := by
  induction r generalizing j with
  | zero => cases j <;> simp [W]
  | succ r ih =>
    cases j with
    | zero => simp [W]
    | succ j =>
      by_cases e : r=j
      · subst j; simp [W]
      · cases r with
        | zero => cases j <;> simp_all [W,Nat.choose_eq_zero_of_lt]
        | succ r =>
          have h1 := ih (j+1)
          have h2 := ih j
          simp only [Nat.add_one_sub_one] at h1 h2
          rw [W,if_neg e,List.count_append]
          simp only [Nat.add_one_sub_one]
          have e1 := Nat.choose_succ_succ (r+1) j
          have e2 := Nat.choose_succ_succ r j
          simp only [Nat.succ_eq_add_one] at h1 h2 e1 e2 ⊢
          omega

theorem W_ones (r j : ℕ) :
    (W r j).count true = r.choose j - (r-1).choose j := by
  have := W_ones_add r j
  omega

end ConwayThree

namespace ConwayThree

def shell (l j : ℕ) := (l-2*j).choose j

theorem C_eq_shell {l i : ℕ} (hi : i ≤ l) (j : ℕ) : C l j i = shell (l-i) j := by
  unfold C shell
  split_ifs with h
  · congr 1
    omega
  · have hj : 0<j := by omega
    simp [show l-i-2*j=0 by omega,Nat.choose_eq_zero_of_lt hj]

theorem shell_vanish {l j : ℕ} (h : l<3*j) : shell l j = 0 := by
  apply Nat.choose_eq_zero_of_lt
  omega

theorem shell_succ (l j : ℕ) :
    shell (l+3) (j+1) = shell (l+2) (j+1) + shell l j := by
  by_cases h : 2*j ≤ l
  · unfold shell
    rw [show l+3-2*(j+1)=(l-2*j)+1 by omega, show l+2-2*(j+1)=l-2*j by omega,
      Nat.choose_succ_succ,add_comm]
  · rw [shell_vanish (by omega),shell_vanish (by omega : l+2<3*(j+1)),shell_vanish (by omega : l<3*j)]

@[simp] theorem shell_zero (l : ℕ) : shell l 0 = 1 := by simp [shell]

theorem block_length {l : ℕ} (hl : 2 ≤ l) (j : ℕ) :
    (block l j).length = shell l j + shell (l-1) j + shell (l-2) j := by
  simp only [block,List.length_append,List.length_replicate,W_length,C_eq_shell (show 1≤l by omega),C_eq_shell hl]
  simp [shell,add_assoc,add_comm]

theorem block_ones {l : ℕ} (hl : 2 ≤ l) (j : ℕ) :
    (block l j).count true = shell l j + shell (l-2) j := by
  have h := W_ones_add (l-2*j) j
  have e : l-2*j-1=l-1-2*j := by omega
  rw [e] at h
  simp only [block,List.count_append,List.count_replicate_self,C_eq_shell (show 1≤l by omega),C_eq_shell hl]
  unfold shell
  omega
end ConwayThree

namespace ConwayThree
open Finset

def total (l : ℕ) := ∑ j ∈ range (l+1), shell l j

private theorem total_eq {l K : ℕ} (hk : l/3 < K) :
    (∑ j ∈ range K, shell l j) = total l := by
  have pad {a b : ℕ} (ha : l/3<a) (hb : a≤b) :
      (∑ j ∈ range b, shell l j) = ∑ j ∈ range a, shell l j := by
    symm
    apply sum_subset (range_mono hb)
    intro j _ hj
    simp only [mem_range,not_lt] at hj
    exact shell_vanish (by omega)
  unfold total
  obtain hh|hh := le_total K (l+1)
  · exact (pad hk hh).symm
  · exact pad (by omega) hh

private theorem total_step (l : ℕ) : total (l+3) = total (l+2)+total l := by
  let K := l+4
  rw [← total_eq (K:=K+1) (by dsimp [K]; omega), ← total_eq (l:=l+2) (K:=K+1) (by dsimp [K]; omega),
    ← total_eq (l:=l) (K:=K) (by dsimp [K]; omega)]
  rw [sum_range_succ' (shell (l+3)),sum_range_succ' (shell (l+2))]
  simp only [shell_succ,sum_add_distrib,shell_zero]
  omega

private theorem flat_length (f : ℕ → List Bool) (n : ℕ) :
    ((List.range n).reverse.flatMap f).length = ∑ j ∈ range n, (f j).length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ,add_comm]

private theorem word_len_sum (l : ℕ) (hl : 2≤l) :
    (word l).length = total l + total (l-1)+total (l-2) := by
  simp only [word,flat_length,block_length hl,sum_add_distrib]
  rw [total_eq (by omega),total_eq (by omega),total_eq (by omega)]

theorem word_length (l : ℕ) (hl : 2≤l) : (word l).length = g l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases sm : l≤4
    · interval_cases l <;> decide
    obtain ⟨k,rfl⟩ : ∃ k,l=k+3 := ⟨l-3,by omega⟩
    have a := ih (k+2) (by omega) (by omega)
    have b := ih k (by omega) (by omega)
    rw [word_len_sum _ (by omega)] at a b ⊢
    rw [show g (k+3)=g (k+2)+g k by rfl,← a,← b]
    have r₀ := total_step k
    have r₁ := total_step (k-1)
    have r₂ := total_step (k-2)
    simp only [show k-1+3=k+2 by omega,show k-2+3=k+1 by omega,
      show k-1+2=k+1 by omega,show k-2+2=k by omega] at r₁ r₂
    simp only [show k+3-1=k+2 by omega,show k+3-2=k+1 by omega,
      show k+2-1=k+1 by omega,Nat.add_sub_cancel]
    omega
end ConwayThree

namespace ConwayThree

/-- Gaps from successive ones, including their subsequent run of zeros. -/
def V : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _+1, 0 => []
  | m+1, 1 => [m+1]
  | m+1, j+2 => V m (j+2) ++ V m (j+1)

theorem W_out {m j : ℕ} (h : m<j) : W m j=[] := by
  induction m generalizing j with
  | zero => cases j <;> simp_all [W]
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j => simp [W,show m≠j by omega,ih (show m<j+1 by omega),ih (show m<j by omega)]

theorem W_pos_diagonal (m : ℕ) : W (m+1) (m+1)=[true] := by simp [W]

theorem W_split (m j : ℕ) (hm : 1 ≤ m) : W (m+1) (j+1) = W m (j+1) ++ W m j := by
  cases m with
  | zero => omega
  | succ r =>
    by_cases e : r+1=j
    · subst j
      rw [W_pos_diagonal,W_out (by omega),W_pos_diagonal]
      rfl
    · simp [W,e]

theorem W_single (m : ℕ) : W (m+1) 1 = true :: List.replicate m false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [W_split (m+1) 0 (by omega),ih]
    simp [W,List.replicate_succ']

def decode (v : List ℕ) : List Bool :=
  v.flatMap (fun n => true :: List.replicate (n-1) false)

theorem V_decode (m j : ℕ) : decode (V m (j+1)) = W m (j+1) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    cases j with
    | zero => simp [V,decode,W_single]
    | succ j =>
      cases m with
      | zero => simp [V,decode,W]
      | succ r =>
        rw [W_split (r+1) (j+1) (by omega)]
        change decode (V (r+1) (j+2) ++ V (r+1) (j+1)) = _
        exact (List.flatMap_append ..).trans (congrArg₂ List.append (ih (j+1)) (ih j))

theorem V_replacement (r j : ℕ) :
    let z := W (r+1) j
    Run (List.replicate z.length true) (List.replicate z.length true) z
      (V (r+1) (j+1)) (V (r+2) (j+1)) := by
  induction r generalizing j with
  | zero =>
    cases j with
    | zero => exact .u110 1 .nil
    | succ j => cases j with
      | zero => exact .u111 .nil
      | succ j =>
        have h : W 1 (j+2)=[] := W_out (by omega)
        simp [h,V]
        exact .nil
  | succ r ih =>
    cases j with
    | zero => exact .u110 (r+2) .nil
    | succ j =>
      dsimp only
      rw [W_split (r+1) j (by omega),List.length_append,List.replicate_add]
      exact (ih (j+1)).append (ih j)

theorem V_run {m j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) :
    let z := W (m-1) (j-1)
    Run (List.replicate z.length true) (List.replicate z.length true) z (V (m-1) j) (V m j) := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+2 := ⟨m-2,by omega⟩
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  exact V_replacement r i

end ConwayThree

namespace ConwayThree

def cell (l j : ℕ) := W (l-2*j) j
def vf (l j : ℕ) := V (l-2*j) j
def ones (n : ℕ) := List.replicate n true
def units (n : ℕ) := List.replicate n 1
def nuBlock (l j : ℕ) := units (shell (l-1) j+shell (l-2) j) ++ vf l j
def down {α : Type} (f : ℕ → List α) (n : ℕ) := (List.range n).reverse.flatMap f
def nu (l : ℕ) := down (fun i => nuBlock l (i+1)) (l/3) ++ [1,2]

@[simp] theorem down_zero {α : Type} (f : ℕ → List α) : down f 0=[] := rfl
theorem down_succ {α : Type} (f : ℕ → List α) (n : ℕ) :
    down f (n+1)=f n ++ down f n := by simp [down,List.range_succ]

private theorem counts (v : List Bool) : v.count true + v.count false = v.length := by
  induction v with | nil => rfl | cons b v ih => cases b <;> simp <;> omega

theorem cell_length (l j : ℕ) : (cell l j).length = shell l j := W_length .. 
theorem cell_false (l j : ℕ) : (cell l j).count false = shell (l-1) j := by
  have e := W_ones_add (l-2*j) j
  have h := counts (cell l j)
  rw [cell_length] at h
  change (W (l-2*j) j).count true+(cell l j).count false=(l-2*j).choose j at h
  rw [show l-2*j-1=l-1-2*j by omega] at e
  unfold shell
  omega

theorem cell_true (l i : ℕ) : (cell (l+3) (i+1)).count true = shell l i := by
  have h := counts (cell (l+3) (i+1))
  rw [cell_false,cell_length,shell_succ] at h
  rw [show l+3-1=l+2 by omega] at h
  omega

private theorem phase₁ (a : List Bool) :
    Run (ones a.length) a (ones (a.count true)) (units (a.count false)) (units a.length) := by
  induction a with
  | nil => exact .nil
  | cons b z ih =>
    cases b
    · simpa [ones,units,List.count_cons,List.replicate_succ] using Run.u10 1 ih
    · simpa [ones,units,List.count_cons,List.replicate_succ] using Run.u111 ih

private theorem phase₂ (a : List Bool) :
    Run a (ones (a.count true)) (ones (a.count true)) (units (a.count false)) (units a.length) := by
  induction a with
  | nil => exact .nil
  | cons b z ih =>
    cases b
    · simpa [ones,units,List.count_cons,List.replicate_succ] using Run.u0 1 ih
    · simpa [ones,units,List.count_cons,List.replicate_succ] using Run.u111 ih

def uPiece (t i : ℕ) := ones (shell (t+1) (i+1)) ++ cell (t+2) (i+1) ++ ones (shell t i)
def zPiece (t i : ℕ) := cell (t+1) (i+1) ++ ones (shell (t-1) i + shell t i)

theorem block_run (t i : ℕ) (ht : 3 ≤ t) (hi : 3*(i+1)≤t+3) :
    Run (uPiece t i) (zPiece t i) (block t i) (nuBlock (t+2) (i+1)) (nuBlock (t+3) (i+1)) := by
  let m := t+3-2*(i+1)
  have hm : 2 ≤ m := by dsimp [m]; omega
  have eq : m-1=t-2*i := by dsimp [m]; omega
  have eq2 : m-1=t+2-2*(i+1) := by dsimp [m]; omega
  have three := V_run (m:=m) (j:=i+1) hm (by omega)
  change Run (ones (W (m-1) i).length) (ones (W (m-1) i).length) (W (m-1) i)
    (V (m-1) (i+1)) (V m (i+1)) at three
  have zz : W (m-1) i = cell t i := by rw [eq]; rfl
  rw [zz,cell_length] at three
  have piece := ((phase₁ (cell (t+1) (i+1))).append (phase₂ (cell (t+2) (i+1)))).append three
  have h1 : (cell (t+1) (i+1)).count true=shell (t-2) i := by
    have z := cell_true (t-2) i
    rwa [show t-2+3=t+1 by omega] at z
  have h2 : (cell (t+2) (i+1)).count true=shell (t-1) i := by
    have z := cell_true (t-1) i
    rwa [show t-1+3=t+2 by omega] at z
  rw [cell_length,cell_length,cell_false,cell_false,h1,h2,eq2] at piece
  simpa only [uPiece,zPiece,block,nuBlock,ones,units,vf,m,C_eq_shell (by omega : 1≤t),
    C_eq_shell (by omega : 2≤t),Nat.add_sub_cancel,Nat.add_sub_cancel_left,
    show t+3-1=t+2 by omega,show t+3-2=t+1 by omega,show t+2-1=t+1 by omega,
    List.replicate_add,List.append_assoc,cell, Nat.add_comm (shell (t-1) i) (shell (t-2) i),
    Nat.add_comm (shell (t+1) (i+1)) (shell t (i+1)),
    Nat.add_comm (shell (t+2) (i+1)) (shell (t+1) (i+1))] using piece
end ConwayThree

namespace ConwayThree
open OMA.S_oeis_a095769

private theorem units_decode (n : ℕ) : (units n).flatMap gap = ones n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [units,ones,List.replicate_succ,gap] using ih

private theorem nuBlock_decode (l : ℕ) (hl : 2≤l) (i : ℕ) : (nuBlock l (i+1)).flatMap gap=block l (i+1) := by
  rw [nuBlock,List.flatMap_append,units_decode]
  have h : (vf l (i+1)).flatMap gap = cell l (i+1) := V_decode .. 
  rw [h]
  simp only [block,cell,ones,C_eq_shell (by omega : 1≤l),C_eq_shell hl]

theorem nu_decode {l : ℕ} (hl : 2≤l) : (nu l).flatMap gap = word l := by
  have zeroB : block l 0 = [true,true,false] := by simp [block,C_eq_shell (by omega : 1≤l),C_eq_shell hl,W]
  have aux (k : ℕ) : ((down (fun i => nuBlock l (i+1)) k) ++ [1,2]).flatMap gap =
      down (block l) (k+1) := by
    induction k with
    | zero => rw [down_succ,down_zero,down_zero,zeroB]; rfl
    | succ k ih =>
      rw [down_succ (fun i => nuBlock l (i+1)),down_succ (block l) (k+1),
        List.append_assoc,List.flatMap_append,nuBlock_decode _ hl,ih]
  exact aux (l/3)

theorem source_law
    (hr : ∀ t, 3≤t → Run (word (t+2)) (word (t+1)) (word t) (nu (t+2)) (nu (t+3)))
    (l : ℕ) (hl : 2≤l) : SegmentLaw nu l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hu : l≤5
    · have hh := initial l hl hu
      have hn : nu l=baseNu l := by interval_cases l <;> decide
      exact ⟨hh.1,hh.2.1,hh.2.2.1, hh.2.2.2.trans hn.symm⟩
    obtain ⟨t,rfl⟩ : ∃ t, l=t+3 := ⟨l-3,by omega⟩
    exact advance (ih t (by omega) (by omega)) (ih (t+1) (by omega) (by omega))
      (ih (t+2) (by omega) (by omega)) (hr t (by omega)) (nu_decode (by omega)) (word_length _ (by omega))

theorem source_prefix_of_run
    (hr : ∀ t, 3≤t → Run (word (t+2)) (word (t+1)) (word t) (nu (t+2)) (nu (t+3)))
    {l k : ℕ} (hl : 2≤l) (hk : k≤g l) :
    a (g (l+2)+k) = g (l+1)+((word l).take k).count true := by
  apply word_prefix (source_law hr l hl)
  rwa [g_step,Nat.add_sub_cancel_left]
end ConwayThree

namespace ConwayThree

private theorem telescope {α : Type} (A B : ℕ → List α) (J : ℕ) :
    B J ++ down (fun i => A (i+1) ++ B i) J ++ A 0 = down (fun i => B i ++ A i) (J+1) := by
  induction J with
  | zero => simp [down_succ]
  | succ J ih =>
    rw [down_succ (fun i => A (i+1) ++ B i),down_succ (fun i => B i ++ A i) (J+1),←ih]
    simp [List.append_assoc]

private theorem pad {α : Type} {f : ℕ → List α} {a b : ℕ} (ab : a≤b)
    (van : ∀ i, a ≤ i → f i=[]) : down f b = down f a := by
  induction b,ab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => rw [down_succ,van b hb,List.nil_append,ih]

private theorem block_as (l j : ℕ) (hl : 2 ≤ l) :
    block l j = ones (shell (l-1) j+shell (l-2) j) ++ cell l j := by
  simp [block,C_eq_shell (show 1≤l by omega),C_eq_shell hl,cell,ones]

private theorem cell_out {l j : ℕ} (bad : l<3*j) : cell l j=[] := W_out (by omega)

theorem V_out {m j : ℕ} (h : m<j) : V m j=[] := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j => cases j with
      | zero => omega
      | succ j => simp [V,ih (show m<j+2 by omega),ih (show m<j+1 by omega)]

private theorem block_empty {l j : ℕ} (hl : 2 ≤ l) (bad : l<3*j) : block l j=[] := by
  simp [block_as _ _ hl,shell_vanish (by omega : l-1<3*j),shell_vanish (by omega : l-2<3*j),cell_out bad,ones]

private theorem nuBlock_empty {l j : ℕ} (bad : l<3*j) : nuBlock l j=[] := by
  simp [nuBlock,shell_vanish (by omega : l-1<3*j),shell_vanish (by omega : l-2<3*j),
    vf,V_out (by omega : l-2*j<j),units]

private theorem down_run {u s t : ℕ → List Bool} {q v : ℕ → List ℕ} (J : ℕ)
    (h : ∀ i, i<J → Run (u i) (s i) (t i) (q i) (v i)) :
    Run (down u J) (down s J) (down t J) (down q J) (down v J) := by
  induction J with
  | zero => exact .nil
  | succ J ih =>
    simp only [down_succ]
    exact (h J (by omega)).append (ih (fun i hi => h i (by omega)))

private theorem upieces (t : ℕ) (ht : 3 ≤ t) :
    down (uPiece t) (t/3+1) ++ [true,false] = word (t+2) := by
  let A (i : ℕ) := ones (shell (t+1) i) ++ cell (t+2) i
  let B (i : ℕ) := ones (shell t i)
  let J := t/3+1
  have bj : B J=[] := by simp [B,J,ones,shell_vanish (by omega : t<3*(t/3+1))]
  have aj : A 0=[true,false] := by simp [A,cell,ones,W]
  have per (i : ℕ) : B i++A i = block (t+2) i := by
    rw [block_as _ _ (by omega)]
    simp only [A,B,ones,←List.append_assoc,←List.replicate_add,
      show t+2-1=t+1 by omega,show t+2-2=t by omega,add_comm (shell t i)]
  have comb := telescope A B J
  rw [bj,List.nil_append,aj] at comb
  simp only [per] at comb
  rw [←show down (block (t+2)) (J+1)=word (t+2) from
    pad (by dsimp [J]; omega) (fun i hi => block_empty (by omega) (by omega))]
  exact comb

private theorem zpieces (t : ℕ) (ht : 3 ≤ t) :
    down (zPiece t) (t/3+1) ++ [false] = word (t+1) := by
  let A (i : ℕ) := cell (t+1) i
  let B (i : ℕ) := ones (shell (t-1) i+shell t i)
  let J := t/3+1
  have bj : B J=[] := by
    simp [B,J,ones,shell_vanish (by omega : t<3*(t/3+1)),shell_vanish (by omega : t-1<3*(t/3+1))]
  have aj : A 0=[false] := by simp [A,cell,W]
  have per (i : ℕ) : B i++A i = block (t+1) i := by
    rw [block_as _ _ (by omega)]
    simp [A,B,show t+1-2=t-1 by omega,add_comm]
  have comb := telescope A B J
  rw [bj,List.nil_append,aj] at comb
  simp only [per] at comb
  rw [←show down (block (t+1)) (J+1)=word (t+1) from
    pad (by dsimp [J]; omega) (fun i hi => block_empty (by omega) (by omega))]
  exact comb

theorem word_run (t : ℕ) (ht : 3 ≤ t) :
    Run (word (t+2)) (word (t+1)) (word t) (nu (t+2)) (nu (t+3)) := by
  let J := t/3+1
  have input := down_run J (fun i (hi : i<J) =>
    block_run t i ht (by dsimp [J] at hi; omega))
  have last : Run [true,false] [false] [] [1,2] [1,2] := .u10 1 (.u0 2 .nil)
  have full := input.append last
  have before : down (fun i => nuBlock (t+2) (i+1)) J =
      down (fun i => nuBlock (t+2) (i+1)) ((t+2)/3) :=
    pad (by dsimp [J]; omega) (fun i hi => nuBlock_empty (by omega))
  have after' : (t+3)/3=J := by dsimp [J]; omega
  rw [←upieces t ht,←zpieces t ht]
  unfold nu
  rw [after',←before]
  simpa only [down,J,word,List.append_nil] using full
end ConwayThree

namespace ConwayThree
open OMA.S_oeis_a095769

theorem segment_law {l : ℕ} (hl : 2≤l) : SegmentLaw nu l :=
  source_law word_run l hl

theorem source_prefix {l k : ℕ} (hl : 2≤l) (hk : k≤g l) :
    a (g (l+2)+k) = g (l+1)+((word l).take k).count true :=
  source_prefix_of_run word_run hl hk

end ConwayThree

namespace ConwayThree
open Filter OMA.S_oeis_a095769

theorem root_exists : ∃ c : ℝ, 0<c ∧ c+c^3=1 := by
  have cont : Continuous (fun x : ℝ => x+x^3) := by fun_prop
  have in_range := intermediate_value_Icc (zero_le_one : (0:ℝ)≤1) cont.continuousOn
  obtain ⟨c,_,eq⟩ := in_range (show (1:ℝ) ∈ Set.Icc (0+0^3) (1+1^3) by norm_num)
  change c+c^3=1 at eq
  refine ⟨c,?_,eq⟩
  by_contra! hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hn]

private theorem locate {L n : ℕ} (hn : g (L+2) ≤ n) :
    ∃ l k, L ≤ l ∧ k ≤ g l ∧ n=g (l+2)+k := by
  have ex : ∃ b : ℕ, n < g (b+2) := ⟨n,by
    have h : n+2 ≤ g (n+2) := g_strict.id_le _
    omega⟩
  let b := Nat.find ex
  have upper : n<g (b+2) := Nat.find_spec ex
  have large : L < b := by
    by_contra! he
    have := g_strict.monotone (show b+2 ≤ L+2 by omega)
    omega
  obtain ⟨l,bl⟩ : ∃ l, b=l+1 := ⟨b-1,by omega⟩
  have lower : g (l+2)≤n := by
    by_contra! lt
    have := Nat.find_min' ex (show n<g (l+2) from lt)
    change b≤l at this
    omega
  rw [bl] at upper
  change n < g (l+3) at upper
  rw [g_step] at upper
  exact ⟨l,n-g (l+2),by omega,by omega,by omega⟩

theorem limit_from_parts (c : ℝ)
    (ratio : Tendsto (fun l : ℕ => (g l:ℝ)/(g (l+1):ℝ)) atTop (nhds c))
    (pref : ∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ k≤(word l).length,
       |(((word l).take k).count true:ℝ)-c*k| ≤ ε*(g (l+2):ℝ)) :
    Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (nhds c) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have half : 0<ε/2 := by positivity
  obtain ⟨u,hu⟩ := Metric.tendsto_atTop.mp ratio (ε/2) half
  obtain ⟨v,hv⟩ := Filter.eventually_atTop.1 (pref _ half)
  let L := max 2 (max u v)
  refine ⟨g (L+2),?_⟩
  intro n hn
  obtain ⟨l,k,hl,hk,hnk⟩ := locate hn
  have big : 2≤l ∧ u≤l ∧ v≤l := by dsimp [L] at hl; omega
  have gp : (0:ℝ) < g (l+2) := by exact_mod_cast g_pos _
  have gn : (g (l+2):ℝ) ≤ n := by exact_mod_cast (show g (l+2)≤n by omega)
  have np : 0<(n:ℝ) := gp.trans_le gn
  have h1 := hu (l+1) (by omega)
  rw [Real.dist_eq] at h1
  change |(g (l+1):ℝ)/(g (l+2):ℝ)-c|<ε/2 at h1
  have bound : |(g (l+1):ℝ)-c*(g (l+2):ℝ)| < (ε/2)*(g (l+2):ℝ) := by
    have frac : (g (l+1):ℝ)/(g (l+2):ℝ)-c =
        ((g (l+1):ℝ)-c*(g (l+2):ℝ))/(g (l+2):ℝ) := by field_simp
    rw [frac,abs_div,abs_of_pos gp] at h1
    exact (div_lt_iff₀ gp).1 h1
  have h2 := hv l big.2.2 k (by simpa [word_length l big.1] using hk)
  have head := source_prefix big.1 hk
  have h3 : |(a n:ℝ)-c*n| < ε*(g (l+2):ℝ) := by
    rw [hnk,head,Nat.cast_add,Nat.cast_add]
    have h := abs_add_le ((g (l+1):ℝ)-c*(g (l+2):ℝ)) ((((word l).take k).count true:ℝ)-c*k)
    rw [show (g (l+1):ℝ)+(((word l).take k).count true:ℝ)-c*((g (l+2):ℝ)+k)=
      ((g (l+1):ℝ)-c*(g (l+2):ℝ))+((((word l).take k).count true:ℝ)-c*k) by ring]
    linarith
  rw [Real.dist_eq]
  calc
    |(a n:ℝ)/n-c| = |(a n:ℝ)-c*n|/n := by rw [←abs_of_pos np,←abs_div,abs_of_pos np]; congr 1; field_simp
    _ < ε := (div_lt_iff₀ np).2 (h3.trans_le (mul_le_mul_of_nonneg_left gn hε.le))
end ConwayThree

namespace ConwayThree
open Finset Filter

def mass (a b : ℝ) (n j : ℕ) := b^j * a^(n-j) * n.choose j

private theorem mass_nn {a b : ℝ} (ha : 0<a) (hb : 0<b) (n j : ℕ) : 0 ≤ mass a b n j := by
  unfold mass
  positivity

private theorem mass_sum {a b : ℝ} (hab : a+b=1) (n : ℕ) :
    ∑ j ∈ range (n+1), mass a b n j = 1 := by
  simpa [mass,add_comm b a,hab] using (add_pow b a n).symm

private theorem mass_le_one {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) {n j : ℕ} (hj : j≤n) :
    mass a b n j ≤ 1 := by
  rw [←mass_sum hab n]
  exact single_le_sum (fun i _ => mass_nn ha hb n i) (show j ∈ range (n+1) from mem_range.mpr (by omega))

private theorem mass_adjacent (a b : ℝ) {n j : ℕ} (hj : j<n) :
    a*((j:ℝ)+1)*mass a b n (j+1) = b*((n:ℝ)-j)*mass a b n j := by
  have h : (n.choose (j+1):ℝ)*(j+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
    have e := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq n j)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hj.le] using e
  unfold mass
  rw [show n-j=n-(j+1)+1 by omega, pow_succ a, pow_succ b]
  linear_combination a*b*b^j*a^(n-(j+1))*h

private theorem mass_window {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) {n j K : ℕ}
    (hj : j+K≤n) : (∑ i ∈ range (K+1), mass a b n (j+i)) ≤ 1 := by
  have h : (∑ i ∈ range (j+(K+1)), mass a b n i) ≤ 1 := by
    rw [← mass_sum hab n]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => mass_nn ha hb ..)
  rw [sum_range_add] at h
  linarith [sum_nonneg (s:=range j) (fun i _ => mass_nn ha hb n i)]

private theorem side {a b δ : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) (hδ : 0<δ) (hδ1 : δ≤1)
    (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ b*n →
      mass a b n j ≤ 1/((K:ℝ)+1) + K*δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (((K:ℝ)+1)/(δ*a*b))
  filter_upwards [eventually_ge_atTop N] with n hn
  have budget : (K:ℝ)+1 ≤ δ*a*b*n := by
    have := (div_lt_iff₀ (show 0<δ*a*b by positivity)).mp hN
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left hn' (show 0≤δ*a*b by positivity)]
  intro j hj
  have small : (K:ℝ)+1 ≤ a*n := by
    have ab : δ*b≤1 := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hb.le]
    nlinarith [mul_le_mul_of_nonneg_right ab (show 0≤a*n by positivity)]
  have fit : j+K≤n := by
    have : (j:ℝ)+K≤n := by nlinarith [congrArg (fun t:ℝ => t*n) hab]
    exact_mod_cast this
  have neighbor (i : ℕ) (hi : i<K) : mass a b n (j+i) ≤ mass a b n (j+i+1)+δ := by
    let t := j+i
    have tn : t<n := by dsimp [t]; omega
    have htk : (t:ℝ)≤b*n+K := by dsimp [t]; push_cast; linarith [show (i:ℝ)≤K by exact_mod_cast hi.le]
    have coeff : (1-δ)*(a*((t:ℝ)+1)) ≤ b*((n:ℝ)-t) := by
      have nonneg : 0 ≤ 1-δ*a := by nlinarith [mul_le_mul_of_nonneg_right hδ1 ha.le]
      have hmul := mul_le_mul_of_nonneg_left htk nonneg
      have heq := congrArg (fun d:ℝ => d*(t:ℝ)) hab
      have kpos : 0 ≤ δ*a*K := by positivity
      have dpos : 0 ≤ δ*a := by positivity
      nlinarith
    have hm := mul_le_mul_of_nonneg_right coeff (mass_nn ha hb n t)
    rw [← mass_adjacent a b tn] at hm
    have hpm : (1-δ)*mass a b n t ≤ mass a b n (t+1) := by
      apply (le_of_mul_le_mul_left (a:=a*((t:ℝ)+1)) ?_ (by positivity))
      nlinarith only [hm]
    have h1 := mul_le_mul_of_nonneg_left (mass_le_one ha hb hab tn.le) hδ.le
    dsimp [t] at *
    nlinarith
  have steps (i : ℕ) (hi : i≤K) : mass a b n j ≤ mass a b n (j+i)+i*δ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := neighbor i (by omega)
      have h' := ih (by omega)
      push_cast
      simp only [Nat.add_assoc] at h; linarith
  have qall : (K+1:ℝ)*mass a b n j ≤ (∑ i ∈ range (K+1), mass a b n (j+i)) + (K+1)*(K*δ) := by
    have hx := sum_le_sum (s:=range (K+1)) (f:=fun _ => mass a b n j) (g:=fun i => mass a b n (j+i)+K*δ) (by
      intro i hi
      have hk := (mem_range.mp hi : i < K+1)
      exact (steps i (by omega)).trans (add_le_add_right (mul_le_mul_of_nonneg_right (show (i:ℝ)≤(K:ℝ) by exact_mod_cast (show i≤K by omega)) hδ.le) _))
    simpa [sum_add_distrib,nsmul_eq_mul] using hx
  have hw := mass_window ha hb hab fit
  have kpos : 0 < (K:ℝ)+1 := by positivity
  have h := (le_div_iff₀ kpos).mpr (show (mass a b n j - K*δ) * ((K:ℝ)+1) ≤ 1 by nlinarith)
  linarith

theorem mass_uniform {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (ε : ℝ) (he : 0<ε) : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, mass a b n j ≤ ε := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
  let δ := min 1 (ε/(2*((K:ℝ)+1)))
  have hd : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ : δ ≤ 1 := min_le_left .. 
  have V : 1/((K:ℝ)+1)+K*δ ≤ ε := by
    have h1 : 1/((K:ℝ)+1) ≤ ε/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have := (div_lt_iff₀ he).mp hK
      nlinarith
    have h2 := (le_div_iff₀ (show (0:ℝ)<2*(K+1) by positivity)).mp (min_le_right 1 (ε/(2*((K:ℝ)+1))))
    change δ * (2*((K:ℝ)+1)) ≤ ε at h2
    nlinarith
  filter_upwards [side ha hb hab hd hδ K, side hb ha (by linarith) hd hδ K] with n h1 h2
  intro j
  by_cases hj : j ≤ n
  · by_cases small : (j:ℝ)≤b*n
    · exact (h1 j small).trans V
    · have q : ((n-j:ℕ):ℝ) ≤ a*n := by
        rw [Nat.cast_sub hj]
        nlinarith [congrArg (fun t:ℝ => t*n) hab]
      have e : mass a b n j = mass b a n (n-j) := by
        simp only [mass,Nat.sub_sub_self hj,Nat.choose_symm hj]
        ring
      exact e ▸ (h2 (n-j) q).trans V
  · simpa [mass,Nat.choose_eq_zero_of_lt (by omega : n<j)] using he.le

theorem scaled_shell_uniform {a : ℝ} (ha : 0<a) (hab : a+a^3=1)
    (ε : ℝ) (he : 0<ε) : ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, a^l * shell l j ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mass_uniform ha (show 0<a^3 by positivity) hab ε he)
  filter_upwards [eventually_ge_atTop (3*N)] with l hl
  intro j
  by_cases hj : 3*j≤l
  · have hm := hN (l-2*j) (by omega) j
    unfold mass at hm
    rw [←pow_mul,←pow_add,show 3*j+(l-2*j-j)=l by omega] at hm
    exact hm
  · simpa [shell_vanish (by omega : l<3*j)] using he.le

end ConwayThree

namespace ConwayThree
open Finset Filter

def U (a : ℝ) (l j : ℕ) := a^l * shell l j
def F (a : ℝ) (l J : ℕ) := ∑ j ∈ range J, U a l j

private theorem U_step (a : ℝ) (l j : ℕ) :
    U a (l+3) (j+1) = a*U a (l+2) (j+1)+a^3*U a l j := by
  unfold U
  rw [shell_succ,Nat.cast_add,pow_add,pow_add]
  ring

private theorem F_step (a : ℝ) (l J : ℕ) :
    F a (l+3) (J+1) = a*F a (l+2) (J+1)+a^3*F a l J := by
  simp only [F,sum_range_succ' (U a (l+3)),sum_range_succ' (U a (l+2)),U_step,sum_add_distrib,← mul_sum]
  simp only [U,shell_zero,Nat.cast_one,mul_one,pow_add]
  ring

theorem alpha_props {a : ℝ} (ha : 0<a) (hab : a+a^3=1) : a<1 ∧ 0<a^3 ∧ 2*a^3<1 := by
  have h3 : 0<a^3 := by positivity
  have h : a<1 := by linarith
  have h2 : a^2<1 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0<1+a by positivity)]
  have hrel : a^3<a := by nlinarith [mul_lt_mul_of_pos_right h2 ha]
  exact ⟨h,h3,by linarith⟩

private theorem F_init {a : ℝ} {l : ℕ} (hl : l≤2) (J : ℕ) : F a l (J+1) = a^l := by
  rw [F,sum_range_succ']
  have ez : ∑ i ∈ range J, U a l (i+1) = 0 := sum_eq_zero (fun i _ => by
    simp [U,shell_vanish (by omega : l<3*(i+1))])
  rw [ez]; simp [U]

private theorem F_bound {a : ℝ} (ha : 0<a) (hab : a+a^3=1) (l J : ℕ) : 0 ≤ F a l J ∧ F a l J ≤ 1 := by
  have A := alpha_props ha hab
  constructor
  · exact sum_nonneg fun i _ => by unfold U; positivity
  · induction l using Nat.strong_induction_on generalizing J with
    | h l ih =>
      cases J with
      | zero => simp [F]
      | succ J =>
        by_cases hl : l≤2
        · rw [F_init hl]
          exact pow_le_one₀ ha.le A.1.le
        · obtain ⟨k,rfl⟩ : ∃ k,l=k+3 := ⟨l-3,by omega⟩
          rw [F_step]
          have h1 := mul_le_mul_of_nonneg_left (ih (k+2) (by omega) (J+1)) ha.le
          have h2 := mul_le_mul_of_nonneg_left (ih k (by omega) J) A.2.1.le
          linarith

def jump (a : ℝ) (l J : ℕ) := |F a (l+1) J-F a l J|

private theorem jump_step {a : ℝ} (ha : 0<a) (hab : a+a^3=1) (l J : ℕ) :
    jump a (l+2) (J+1) ≤ a^3 * (jump a (l+1) (J+1) + jump a l (J+1) + U a l J) := by
  have e : F a l J = F a l (J+1)-U a l J := by simp [F,sum_range_succ]
  unfold jump
  have E : F a (l+2+1) (J+1) - F a (l+2) (J+1) =
      -(a^3) * ((F a (l+2) (J+1)-F a (l+1) (J+1)) +
      (F a (l+1) (J+1)-F a l (J+1)) + U a l J) := by
    rw [show l+2+1=l+3 by omega,F_step,e]
    linear_combination F a (l+2) (J+1)*hab
  rw [E,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ a^3 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ |F a (l+2) (J+1)-F a (l+1) (J+1) + (F a (l+1) (J+1)-F a l (J+1))| + |U a l J| := abs_add_le .. 
    _ ≤ _ := by
      rw [abs_of_nonneg (show 0≤U a l J by unfold U; positivity)]
      gcongr; exact abs_add_le _ _

theorem jump_uniform {a : ℝ} (ha : 0<a) (hab : a+a^3=1) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ l : ℕ in atTop, ∀ J, jump a l J ≤ ε := by
  have A := alpha_props ha hab
  let γ := 2*a^3
  have hg : 0<γ := by dsimp [γ]; positivity
  have hg1 : γ<1 := A.2.2
  let δ := (1-γ)*(ε/2)
  have hd : 0<δ := mul_pos (by linarith) (by positivity)
  obtain ⟨N,hn⟩ := eventually_atTop.mp (scaled_shell_uniform ha hab δ hd)
  have bound (k : ℕ) : ∀ l≥N+2*k, ∀ J, jump a l J ≤ γ^k+ε/2 := by
    induction k with
    | zero =>
      intro l _ J
      obtain ⟨b1,b2⟩ := F_bound ha hab (l+1) J
      obtain ⟨b3,b4⟩ := F_bound ha hab l J
      unfold jump
      rw [abs_le]
      constructor <;> simp only [pow_zero] <;> linarith
    | succ k ih =>
      intro l hl J
      obtain ⟨j,rfl⟩ : ∃ j,l=j+2 := ⟨l-2,by omega⟩
      cases J with
      | zero => simp [jump,F]; positivity
      | succ J =>
        have b1 := ih j (by omega) (J+1)
        have b2 := ih (j+1) (by omega) (J+1)
        have b3 := hn j (by omega) J
        change U a j J ≤ δ at b3
        have step := jump_step ha hab j J
        have hs := mul_le_mul_of_nonneg_left (add_le_add (add_le_add b2 b1) b3) A.2.1.le
        have bonus := mul_le_mul_of_nonneg_right (show a^3≤1 by linarith) hd.le
        dsimp only [δ,γ] at hs bonus ⊢
        rw [pow_succ]
        nlinarith only [step, hs, bonus]
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one hg.le hg1
  obtain ⟨K,hK⟩ := eventually_atTop.mp (decay.eventually_lt_const (show (0:ℝ)<ε/2 by positivity))
  filter_upwards [eventually_ge_atTop (N+2*K)] with l hl
  intro J
  have h := bound K l hl J
  have := hK K le_rfl
  linarith
end ConwayThree

namespace ConwayThree
open Filter

def scaledG (a : ℝ) (l : ℕ) := a^l * (g l:ℝ)

private theorem V_step {a : ℝ} (l : ℕ) : scaledG a (l+3) = a*scaledG a (l+2)+a^3*scaledG a l := by
  simp only [scaledG,g,Nat.cast_add,pow_add]
  ring

theorem V_bounds {a : ℝ} (ha : 0<a) (hab : a+a^3=1) (l : ℕ) :
    a^2 ≤ scaledG a l ∧ scaledG a l ≤ 3 := by
  obtain ⟨ha1,hb,_⟩ := alpha_props ha hab
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hl : l≤2
    · interval_cases l <;> constructor <;> norm_num [scaledG,g,abs_of_pos ha] <;> nlinarith [mul_pos ha (sub_pos.mpr ha1)]
    · obtain ⟨k,rfl⟩ : ∃ k,l=k+3 := ⟨l-3,by omega⟩
      obtain ⟨b1,b2⟩ := ih (k+2) (by omega)
      obtain ⟨b3,b4⟩ := ih k (by omega)
      rw [V_step]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left b1 ha.le,mul_le_mul_of_nonneg_left b3 hb.le,
          congrArg (fun x:ℝ => x*a^2) hab]
      · nlinarith [mul_le_mul_of_nonneg_left b2 ha.le,mul_le_mul_of_nonneg_left b4 hb.le]

theorem scaled_g_lower {a : ℝ} (ha : 0<a) (hab : a+a^3=1) (l : ℕ) : 1 ≤ a^l*(g (l+2):ℝ) := by
  have h := (V_bounds ha hab (l+2)).1
  apply le_of_mul_le_mul_right (a:=a^2) _ (sq_pos_of_pos ha)
  simpa [scaledG,pow_add,mul_assoc,mul_left_comm,mul_comm] using h

theorem anchor_ratio {a : ℝ} (ha : 0<a) (hab : a+a^3=1) :
    Tendsto (fun l : ℕ => (g l:ℝ)/(g (l+1):ℝ)) atTop (nhds a) := by
  obtain ⟨ha1,hb,hc⟩ := alpha_props ha hab
  let γ := 2*a^3
  have hg : 0<γ := by dsimp [γ]; positivity
  let d (l : ℕ) := |scaledG a (l+1)-scaledG a l|
  have step (k : ℕ) : d (k+2) ≤ a^3*(d (k+1)+d k) := by
    have e : scaledG a (k+3)-scaledG a (k+2) = -(a^3)*((scaledG a (k+2)-scaledG a (k+1))+(scaledG a (k+1)-scaledG a k)) := by
      rw [V_step]
      linear_combination scaledG a (k+2)*hab
    dsimp only [d]
    rw [show k+2+1=k+3 by omega,e,abs_mul,abs_neg,abs_of_nonneg hb.le]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hb.le
  have bound (k : ℕ) : ∀ l≥2*k, d l ≤ 3*γ^k := by
    induction k with
    | zero =>
      intro l hl
      have v := V_bounds ha hab l
      have w := V_bounds ha hab (l+1)
      simp only [pow_zero,mul_one,d,abs_le]
      constructor <;> nlinarith [v.1,v.2,w.1,w.2,sq_nonneg a]
    | succ k ih =>
      intro l hl
      obtain ⟨t,rfl⟩ : ∃ t,l=t+2 := ⟨l-2,by omega⟩
      have z := add_le_add (ih (t+1) (by omega)) (ih t (by omega))
      have h := (step t).trans (mul_le_mul_of_nonneg_left z hb.le)
      apply h.trans_eq
      rw [pow_succ]
      change a^3*(3*γ^k+3*γ^k)=3*(γ^k*(2*a^3))
      ring
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one hg.le (show γ<1 from hc)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (z.eventually_lt_const (show 0<ε*a/3 by positivity))
  refine ⟨2*K,?_⟩
  intro l hl
  have small : d l < ε*a := lt_of_le_of_lt (bound K l hl) (by linarith [hK K le_rfl])
  have vd := (V_bounds ha hab (l+1)).1
  have vp : 0 < scaledG a (l+1) := lt_of_lt_of_le (sq_pos_of_pos ha) vd
  have gn : (g (l+1):ℝ) ≠ 0 := by intro h; simp [scaledG,h] at vp
  have e : (g l:ℝ)/(g (l+1):ℝ) - a = a*(scaledG a l-scaledG a (l+1))/scaledG a (l+1) := by
    unfold scaledG
    rw [pow_succ]
    field_simp
  rw [Real.dist_eq,e,abs_div,abs_mul,abs_of_pos ha,abs_of_pos vp,abs_sub_comm]
  apply (div_lt_iff₀ vp).mpr
  change a * d l < ε * scaledG a (l+1)
  nlinarith only [mul_lt_mul_of_pos_left small ha,mul_le_mul_of_nonneg_left vd he.le]
end ConwayThree

namespace ConwayThree
open Finset Filter

def discrepancy (a : ℝ) (w : List Bool) := (w.count true:ℝ)-a*w.length

@[simp] private theorem discrepancy_append (a : ℝ) (v w : List Bool) :
    discrepancy a (v++w) = discrepancy a v + discrepancy a w := by
  simp [discrepancy,List.count_append]
  ring

private theorem discrepancy_length {a : ℝ} (ha : 0<a) (h1 : a≤1) (w : List Bool) :
    |discrepancy a w| ≤ w.length := by
  have hc : (w.count true:ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
  unfold discrepancy
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 (show 0≤(w.length:ℝ) by positivity),
    mul_nonneg ha.le (show 0≤(w.length:ℝ) by positivity), show 0≤(w.count true:ℝ) by positivity]

def partialWord (l k : ℕ) := (List.range k).reverse.flatMap (block l)

private theorem partial_succ (l k : ℕ) : partialWord l (k+1)=block l k ++ partialWord l k := by
  simp [partialWord,List.range_succ]

private theorem prefix_chunk {a : ℝ} (ha : 0<a) (h1 : a≤1) (l k q : ℕ) {M : ℝ} (hm : 0≤M)
    (hlen : ∀ j, ((block l j).length:ℝ)≤M) :
    ∃ j≤k, |discrepancy a ((partialWord l k).take q) -
      (discrepancy a (partialWord l k)-discrepancy a (partialWord l j))| ≤ M := by
  induction k generalizing q with
  | zero => exact ⟨0,by omega,by simpa [partialWord,discrepancy] using hm⟩
  | succ k ih =>
    by_cases hq : q ≤ (block l k).length
    · refine ⟨k+1,le_rfl,?_⟩
      rw [sub_self,sub_zero,partial_succ,List.take_append_of_le_length hq]
      exact (discrepancy_length ha h1 _).trans ((by simp : ((((block l k).take q).length:ℕ):ℝ) ≤ ((block l k).length:ℝ)).trans (hlen _))
    · obtain ⟨j,hj,hb⟩ := ih (q-(block l k).length)
      refine ⟨j,by omega,?_⟩
      rw [partial_succ, List.take_append, List.take_of_length_le (by omega),discrepancy_append,discrepancy_append]
      convert hb using 2; ring

private theorem calc_partial {a : ℝ} (hab : a+a^3=1) (l k : ℕ) :
    a^(l+2)*discrepancy a (partialWord (l+2) k) =
      a^3*F a (l+2) k - a^2*F a (l+1) k + a^3*a^2*F a l k := by
  induction k with
  | zero => simp [partialWord,discrepancy,F]
  | succ k ih =>
    rw [partial_succ,discrepancy_append,mul_add,ih]
    simp only [F,sum_range_succ,U]
    simp only [discrepancy, block_length (by omega : 2 ≤ l+2),block_ones (by omega : 2 ≤ l+2),
      show l+2-2=l by omega,show l+2-1=l+1 by omega,Nat.cast_add,pow_add]
    linear_combination -(a^l * a^2 * ((shell (l+2) k:ℝ)+(shell l k:ℝ)))*hab

private theorem partial_bound {a ε : ℝ} (ha : 0<a) (hab : a+a^3=1) (he : 0<ε)
    {l : ℕ} (h1 : ∀ J, jump a l J ≤ ε) (h2 : ∀ J, jump a (l+1) J ≤ ε) (k : ℕ) :
    |a^(l+2)*discrepancy a (partialWord (l+2) k)| ≤ 2*ε := by
  have A := alpha_props ha hab
  rw [calc_partial hab]
  have e : a^3*F a (l+2) k - a^2*F a (l+1) k + a^3*a^2*F a l k =
      a^3*(F a (l+2) k-F a (l+1) k) - a^3*a^2*(F a (l+1) k-F a l k) := by
    linear_combination a^2*F a (l+1) k*hab
  rw [e]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤a^3 by positivity),abs_of_nonneg (show 0≤a^3*a^2 by positivity)]
  change a^3*jump a (l+1) k + a^3*a^2*jump a l k ≤ 2*ε
  have hp : a^3*a^2≤1 := by
    have := pow_le_one₀ ha.le A.1.le (n:=5)
    nlinarith
  have hb : a^3≤1 := by linarith [A.2.2]
  nlinarith [mul_le_mul_of_nonneg_left (h1 k) (show 0 ≤ a^3*a^2 by positivity),
    mul_le_mul_of_nonneg_left (h2 k) (show 0 ≤ a^3 by positivity),
    mul_le_mul_of_nonneg_right hp he.le,mul_le_mul_of_nonneg_right hb he.le]


theorem uniform_prefix {a : ℝ} (ha : 0<a) (hab : a+a^3=1) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ l : ℕ in atTop, ∀ q ≤ (word l).length,
      |(((word l).take q).count true:ℝ)-a*q| ≤ ε*(g (l+2):ℝ) := by
  let δ := ε/8
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (jump_uniform ha hab δ hd)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (scaled_shell_uniform ha hab δ hd)
  filter_upwards [eventually_ge_atTop (max M N + 2)] with t ht
  obtain ⟨l,rfl⟩ : ∃ l,t=l+2 := ⟨t-2,by omega⟩
  have A := alpha_props ha hab
  have hp : 0<a^(l+2) := by positivity
  have hb (j : ℕ) : a^(l+2)*((block (l+2) j).length:ℝ) ≤ 3*δ := by
    rw [block_length (by omega : 2≤l+2)]
    push_cast
    have h1 := hM (l+2) (by omega) j
    have h2 := hM (l+1) (by omega) j
    have h3 := hM l (by omega) j
    have t2 := mul_le_mul_of_nonneg_left h2 ha.le
    have t3 := mul_le_mul_of_nonneg_left h3 (sq_nonneg a)
    have a2 : a^2≤1 := pow_le_one₀ ha.le A.1.le
    simp only [pow_add] at h1 t2 ⊢
    nlinarith only [h1,t2,t3,mul_le_mul_of_nonneg_right A.1.le hd.le,mul_le_mul_of_nonneg_right a2 hd.le]
  have pb := partial_bound ha hab hd (hN l (by omega)) (hN (l+1) (by omega))
  intro q hq
  let k := (l+2)/3+1
  have w : word (l+2)=partialWord (l+2) k := rfl
  obtain ⟨j,_,h⟩ := prefix_chunk ha A.1.le (l+2) k q (div_nonneg (by positivity : 0≤3*δ) hp.le)
    (fun i => (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hb i))
  have hr := (le_div_iff₀ hp).mp h
  let x := discrepancy a ((partialWord (l+2) k).take q)
  let y := discrepancy a (partialWord (l+2) k)
  let z := discrepancy a (partialWord (l+2) j)
  change |x-(y-z)| *a^(l+2) ≤ 3*δ at hr
  have hz := pb j
  have hy := pb k
  change |a^(l+2)*y| ≤ 2*δ at hy
  change |a^(l+2)*z| ≤ 2*δ at hz
  rw [abs_mul,abs_of_pos hp] at hy hz
  have tri : |x| ≤ |x-(y-z)|+|y|+|z| := by
    have h := abs_add_le (x-(y-z)) (y-z)
    rw [sub_add_cancel] at h
    linarith [abs_sub y z]
  have hx : a^(l+2)*|x| ≤ ε := by
    have t1 := mul_le_mul_of_nonneg_left tri hp.le
    dsimp only [δ] at hr hy hz
    nlinarith only [hr,hy,hz,t1,he]
  have hg := scaled_g_lower ha hab (l+2)
  have out : |x| ≤ ε*(g (l+2+2):ℝ) := by
    apply le_of_mul_le_mul_left (a:=a^(l+2)) _ hp
    nlinarith only [hx,mul_le_mul_of_nonneg_left hg he.le]
  have e : (((word (l+2)).take q).length:ℝ) = q := by simp [List.length_take, min_eq_left hq]
  simpa only [x,←w,discrepancy,e] using out

end ConwayThree

theorem OMA.solution : type_of% @OMA.S_oeis_a095769.main := by
  obtain ⟨c,hc,eq⟩ := ConwayThree.root_exists
  exact ⟨c,by linarith,ConwayThree.limit_from_parts c
    (ConwayThree.anchor_ratio hc eq) (ConwayThree.uniform_prefix hc eq)⟩
