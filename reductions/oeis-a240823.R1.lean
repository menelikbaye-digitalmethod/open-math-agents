import OMAStatements.S_oeis_a240823

/-!
# The parameter-eight case of A240823

The sequence seeded by 1 through 8 continues at every positive index. Let h
be the shifted Hofstadter V-sequence, with initial terms 1,2,3,4. At index
2m the required sequence is 2h(m). At index 2m−1 it is 2h(m) minus the
next increment of h. Each increment is zero or one. Combining two successive
applications of the V recurrence gives the recurrence at the odd indices.

The slowness of V was proved by B. Balamohan, A. Kuznetsov and S. Tanny,
Journal of Integer Sequences 10 (2007), article 07.7.1, Theorem 1,
https://cs.uwaterloo.ca/journals/JIS/VOL10/Tanny/tanny3.html . We give
a kernel proof by simultaneous induction. The local arithmetic step checks
seven outer increments and six increments near the two parent positions.
The explicit seed table then starts the induction for all subsequent terms.

For parameter four we construct a total extension that agrees with every
valid solution at positive indices. Its even subsequence, after division
by two, obeys the classical Q recurrence. Upper bounds on this half-scale
sequence and on the odd terms are necessary and sufficient for survival.
@MBMMurad formalized the catalog problem. The even-index connection to Q
and V was also discussed in earlier project notes.
-/

namespace MetaFibonacciLift
open OMA.S_oeis_a240823

/-- Combine the two backward arguments from successive half-scale recurrences.
The discrete derivative of h is either zero or one. -/
theorem one_argument {h F : ℕ → ℕ} (inc : ∀ m, 1 ≤ m → h m ≤ h (m+1) ∧ h (m+1) ≤ h m+1)
    (pos : ∀ m, 1 ≤ m → 0 < h m) (bound : ∀ m, h m ≤ m)
    (evenF : ∀ i, F (2*i)=2*h i)
    (oddF : ∀ i, 1 ≤ i → F (2*i-1)=2*h i-(h (i+1)-h i))
    {m b : ℕ} (bp : 1 ≤ b) (bm : b < m) :
    let j := m-h b
    let j' := m+1-h (b+1)
    F (2*m-1-F (2*b-1)) + (h j'-h j) = 2*h j := by
  dsimp only
  have hb := inc b bp
  have ub := bound b
  have root : 1 ≤ m-h b := by omega
  have ha := inc (m-h b) root
  have vp := pos (m-h b) root
  have hp := pos b bp
  rw [oddF b bp]
  rcases (show h (b+1)=h b ∨ h (b+1)=h b+1 by omega) with same|advance
  · rw [same,Nat.sub_self,Nat.sub_zero,show 2*m-1-2*h b=2*(m-h b)-1 by omega,oddF _ root]
    have e : m+1-h b=(m-h b)+1 := by omega
    rw [e]; omega
  · rw [advance]
    have d : h b+1-h b=1 := by omega
    rw [d,show 2*m-1-(2*h b-1)=2*(m-h b) by omega,evenF]
    have e : m+1-(h b+1)=m-h b := by omega
    rw [e]; omega

/-- A slow positive solution of the half-scale recurrence with initial
values 1 through s lifts both parities to the catalog recurrence at 2s. -/
theorem lift_slow {s : ℕ} (sp : 2 ≤ s) (h : ℕ → ℕ) (zero : h 0=0)
    (initial : ∀ m, 1 ≤ m → m ≤ s → h m=m)
    (slow : ∀ m, 1 ≤ m → h m ≤ h (m+1) ∧ h (m+1) ≤ h m+1)
    (recur : ∀ m, s < m → h m=h (m-h (m-1))+h (m-h (m-s))) : Immortal (2*s) := by
  have one := initial 1 (by omega) (by omega)
  have bounds (m : ℕ) : h m ≤ m ∧ (1 ≤ m → 0 < h m) := by
    induction m with
    | zero => simp [zero]
    | succ m ih =>
      by_cases z : m=0
      · subst m; simp [one]
      · have w := slow m (by omega)
        exact ⟨by omega,fun _ => by have := ih.2 (by omega); omega⟩
  have s1 : h (s+1)=s+1 := by
    rw [recur (s+1) (by omega)]
    rw [show s+1-1=s by omega,show s+1-s=1 by omega,initial s (by omega) (by omega),one]
    rw [show s+1-s=1 by omega,show s+1-1=s by omega,one,initial s (by omega) (by omega)]
    omega
  let F := fun k : ℕ => if k%2=0 then 2*h (k/2) else
    2*h ((k+1)/2)-(h ((k+1)/2+1)-h ((k+1)/2))
  have ev (i : ℕ) : F (2*i)=2*h i := by simp [F]
  have od (i : ℕ) (ip : 1 ≤ i) : F (2*i-1)=2*h i-(h (i+1)-h i) := by
    dsimp [F]
    rw [if_neg (by omega),show (2*i-1+1)/2=i by omega]
  refine ⟨F,?_,?_⟩
  · intro k kp ks
    have up (i : ℕ) (ip : 1 ≤ i) (is : i ≤ s+1) : h i=i := by
      by_cases q : i ≤ s
      · exact initial i ip q
      · rwa [show i=s+1 by omega]
    rcases Nat.even_or_odd k with ⟨i,hi⟩|⟨a,ha⟩
    · rw [show k=2*i by omega,ev,up i (by omega) (by omega)]
    · let i := a+1
      have ip : 1 ≤ i := by dsimp [i];omega
      have ki : k=2*i-1 := by dsimp [i];omega
      rw [ki,od _ ip,up i ip (by omega),up (i+1) (by omega) (by omega)];omega
  · intro k large
    rcases Nat.even_or_odd k with ⟨m,hm⟩|⟨a,ha⟩
    · have km : k=2*m := by omega
      have lo : s < m := by omega
      have idx (b : ℕ) (hyp : b ≤ m) : 2*m-2*b=2*(m-b) := by omega
      rw [km,show 2*m-2=2*(m-1) by omega,idx s (by omega),ev,ev,ev,
        idx (h (m-1)) ((bounds _).1.trans (by omega)),idx (h (m-s)) ((bounds _).1.trans (by omega)),ev,ev]
      have u := (bounds (m-1)).1
      have v := (bounds (m-s)).1
      have val := recur m lo
      exact ⟨by omega,by omega,by omega⟩
    · let m := a+1
      have km : k=2*m-1 := by dsimp [m];omega
      have lo : s < m := by omega
      let b := m-1
      let c := m-s
      have bp : 1 ≤ b := by dsimp [b];omega
      have cp : 1 ≤ c := by dsimp [c];omega
      have bm : b < m := by dsimp [b];omega
      have cm : c < m := by dsimp [c];omega
      have hb := (bounds b).1
      have hc := (bounds c).1
      have u := one_argument slow (fun i => (bounds i).2) (fun i => (bounds i).1) ev od bp bm
      have v := one_argument slow (fun i => (bounds i).2) (fun i => (bounds i).1) ev od cp cm
      have new1 : m+1-1=b+1 := by dsimp [b];omega
      have new2 : m+1-s=c+1 := by dsimp [c];omega
      have val : h m=h (m-h b)+h (m-h c) := recur m lo
      have next := recur (m+1) (by omega)
      rw [new1,new2] at next
      have incj (d : ℕ) (dp : 1 ≤ d) (dm : d < m) : h (m-h d) ≤ h (m+1-h (d+1)) := by
        have sd := slow d dp
        have u := (bounds d).1
        have st := slow (m-h d) (by omega)
        rcases (show m+1-h (d+1)=m-h d ∨ m+1-h (d+1)=m-h d+1 by omega) with e|e <;> rw [e] <;> omega
      have ub := incj b bp bm
      have vc := incj c cp cm
      rw [km,show 2*m-1-2=2*b-1 by dsimp [b];omega,
        show 2*m-1-2*s=2*c-1 by dsimp [c];omega]
      refine ⟨by rw [od _ bp];omega,by rw [od _ cp];omega,?_⟩
      rw [od m (by omega)]
      dsimp only at u v
      omega

end MetaFibonacciLift

namespace MetaFibonacciLift
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1800000 in
/-- A finite local form of the simultaneous induction for the slow V sequence.
The d bits run backward from the new spot, and the e bits run forward
in the single window containing all ten parent spots. -/
theorem bit_window : ∀ (D : Fin 128) (E : Fin 64),
    let d1 := D.val/1%2
    let d2 := D.val/2%2
    let d3 := D.val/4%2
    let d4 := D.val/8%2
    let d5 := D.val/16%2
    let d6 := D.val/32%2
    let d7 := D.val/64%2
    let e1 := E.val/1%2
    let e2 := E.val/2%2
    let e3 := E.val/4%2
    let e4 := E.val/8%2
    let e5 := E.val/16%2
    let e6 := E.val/32%2
    let g := fun j : ℕ => ([0,e1,e1+e2,e1+e2+e3,e1+e2+e3+e4,e1+e2+e3+e4+e5,e1+e2+e3+e4+e5+e6] : List ℕ).getD j 0
    let x0 := g (4+0)+g (4+d1+d2+d3)
    let x1 := g (3+d1)+g (3+d1+d2+d3+d4)
    let x2 := g (2+d1+d2)+g (2+d1+d2+d3+d4+d5)
    let x3 := g (1+d1+d2+d3)+g (1+d1+d2+d3+d4+d5+d6)
    let x4 := g (0+d1+d2+d3+d4)+g (0+d1+d2+d3+d4+d5+d6+d7)
    ((((1≤d1+d2+d3 ∧ d1+d2+d3≤2) ∧ ((1≤d2+d3+d4 ∧ d2+d3+d4≤2) ∧ (1≤d3+d4+d5 ∧ d3+d4+d5≤2))) ∧ (((1≤d4+d5+d6 ∧ d4+d5+d6≤2) ∧ (1≤d5+d6+d7 ∧ d5+d6+d7≤2)) ∧ (((d7=1 → d4=1 → d3=0)) ∧ ((d6=1 → d3=1 → d2=0))))) ∧ ((((d5=1 → d2=1 → d1=0)) ∧ ((1≤e1+e2+e3 ∧ e1+e2+e3≤2) ∧ (1≤e2+e3+e4 ∧ e2+e3+e4≤2))) ∧ (((1≤e3+e4+e5 ∧ e3+e4+e5≤2) ∧ (1≤e4+e5+e6 ∧ e4+e5+e6≤2)) ∧ (((e1=1 → e4=1 → e5=0)) ∧ ((e2=1 → e5=1 → e6=0)))))) →
    x1=x2+d1 →
    x2=x3+d2 →
    x3=x4+d3 →
    x1≤x0 ∧ x0≤x1+1 ∧ x3+1≤x0 ∧ x0≤x3+2 ∧ (d1=1 → d4=1 → x0=x1)  := by
    dsimp only
    decide +kernel

end MetaFibonacciLift

namespace MetaFibonacciLift

set_option maxHeartbeats 3000000 in
/-- The induction step uses only seven recent increments, six increments at
the parent indices, and the identity forced when both parent indices freeze. -/
theorem window_step (h : ℕ → ℕ) {n : ℕ} (large : 60 < n)
    (base : 20 ≤ n-h (n-1)) (reach : 4 ≤ h (n-1))
    (increments : ∀ i, 1 ≤ i → i<n → h (i-1) ≤ h i ∧ h i ≤ h (i-1)+1)
    (three : ∀ i, 8 ≤ i → i<n → h (i-3)+1 ≤ h i ∧ h i ≤ h (i-3)+2)
    (freeze : ∀ i, 8 ≤ i → i<n → h (i-2)<h (i-1) → h (i-5)<h (i-4) → h i=h (i-1))
    (rec : ∀ i, 8 ≤ i → i≤n → h i=h (i-h (i-1))+h (i-h (i-4))) :
    h (n-1) ≤ h n ∧ h n ≤ h (n-1)+1 ∧
    h (n-3)+1 ≤ h n ∧ h n ≤ h (n-3)+2 ∧
    (h (n-2)<h (n-1) → h (n-5)<h (n-4) → h n=h (n-1)) := by
  let B := n-h (n-1)-4
  have bl : 16≤B := by dsimp [B];omega
  have bu : B+6<n := by dsimp [B];omega

  let d1 := h (n-1)-h (n-2)
  have id1 := increments (n-1) (by omega) (by omega)
  rw [show n-1-1=n-2 by omega] at id1
  have hd1 : d1≤1 ∧ h (n-1)=h (n-2)+d1 := by dsimp only [d1];omega
  let d2 := h (n-2)-h (n-3)
  have id2 := increments (n-2) (by omega) (by omega)
  rw [show n-2-1=n-3 by omega] at id2
  have hd2 : d2≤1 ∧ h (n-2)=h (n-3)+d2 := by dsimp only [d2];omega
  let d3 := h (n-3)-h (n-4)
  have id3 := increments (n-3) (by omega) (by omega)
  rw [show n-3-1=n-4 by omega] at id3
  have hd3 : d3≤1 ∧ h (n-3)=h (n-4)+d3 := by dsimp only [d3];omega
  let d4 := h (n-4)-h (n-5)
  have id4 := increments (n-4) (by omega) (by omega)
  rw [show n-4-1=n-5 by omega] at id4
  have hd4 : d4≤1 ∧ h (n-4)=h (n-5)+d4 := by dsimp only [d4];omega
  let d5 := h (n-5)-h (n-6)
  have id5 := increments (n-5) (by omega) (by omega)
  rw [show n-5-1=n-6 by omega] at id5
  have hd5 : d5≤1 ∧ h (n-5)=h (n-6)+d5 := by dsimp only [d5];omega
  let d6 := h (n-6)-h (n-7)
  have id6 := increments (n-6) (by omega) (by omega)
  rw [show n-6-1=n-7 by omega] at id6
  have hd6 : d6≤1 ∧ h (n-6)=h (n-7)+d6 := by dsimp only [d6];omega
  let d7 := h (n-7)-h (n-8)
  have id7 := increments (n-7) (by omega) (by omega)
  rw [show n-7-1=n-8 by omega] at id7
  have hd7 : d7≤1 ∧ h (n-7)=h (n-8)+d7 := by dsimp only [d7];omega
  let e1 := h (B+1)-h (B+0)
  have ie1 := increments (B+1) (by omega) (by omega)
  rw [show B+1-1=B+0 by omega] at ie1
  have he1 : e1≤1 ∧ h (B+1)=h (B+0)+e1 := by dsimp only [e1];omega
  let e2 := h (B+2)-h (B+1)
  have ie2 := increments (B+2) (by omega) (by omega)
  rw [show B+2-1=B+1 by omega] at ie2
  have he2 : e2≤1 ∧ h (B+2)=h (B+1)+e2 := by dsimp only [e2];omega
  let e3 := h (B+3)-h (B+2)
  have ie3 := increments (B+3) (by omega) (by omega)
  rw [show B+3-1=B+2 by omega] at ie3
  have he3 : e3≤1 ∧ h (B+3)=h (B+2)+e3 := by dsimp only [e3];omega
  let e4 := h (B+4)-h (B+3)
  have ie4 := increments (B+4) (by omega) (by omega)
  rw [show B+4-1=B+3 by omega] at ie4
  have he4 : e4≤1 ∧ h (B+4)=h (B+3)+e4 := by dsimp only [e4];omega
  let e5 := h (B+5)-h (B+4)
  have ie5 := increments (B+5) (by omega) (by omega)
  rw [show B+5-1=B+4 by omega] at ie5
  have he5 : e5≤1 ∧ h (B+5)=h (B+4)+e5 := by dsimp only [e5];omega
  let e6 := h (B+6)-h (B+5)
  have ie6 := increments (B+6) (by omega) (by omega)
  rw [show B+6-1=B+5 by omega] at ie6
  have he6 : e6≤1 ∧ h (B+6)=h (B+5)+e6 := by dsimp only [e6];omega
  have td1 := three (n-1) (by omega) (by omega)
  rw [show n-1-3=n-4 by omega] at td1
  have td2 := three (n-2) (by omega) (by omega)
  rw [show n-2-3=n-5 by omega] at td2
  have td3 := three (n-3) (by omega) (by omega)
  rw [show n-3-3=n-6 by omega] at td3
  have td4 := three (n-4) (by omega) (by omega)
  rw [show n-4-3=n-7 by omega] at td4
  have td5 := three (n-5) (by omega) (by omega)
  rw [show n-5-3=n-8 by omega] at td5
  have te3 := three (B+3) (by omega) (by omega)
  rw [show B+3-3=B+0 by omega] at te3
  have te4 := three (B+4) (by omega) (by omega)
  rw [show B+4-3=B+1 by omega] at te4
  have te5 := three (B+5) (by omega) (by omega)
  rw [show B+5-3=B+2 by omega] at te5
  have te6 := three (B+6) (by omega) (by omega)
  rw [show B+6-3=B+3 by omega] at te6
  have fd1 := freeze (n-1) (by omega) (by omega)
  rw [show n-1-2=n-3 by omega ,show n-1-1=n-2 by omega ,show n-1-5=n-6 by omega ,show n-1-4=n-5 by omega] at fd1
  have fd2 := freeze (n-2) (by omega) (by omega)
  rw [show n-2-2=n-4 by omega ,show n-2-1=n-3 by omega ,show n-2-5=n-7 by omega ,show n-2-4=n-6 by omega] at fd2
  have fd3 := freeze (n-3) (by omega) (by omega)
  rw [show n-3-2=n-5 by omega ,show n-3-1=n-4 by omega ,show n-3-5=n-8 by omega ,show n-3-4=n-7 by omega] at fd3
  have fe5 := freeze (B+5) (by omega) (by omega)
  rw [show B+5-2=B+3 by omega ,show B+5-1=B+4 by omega ,show B+5-5=B+0 by omega ,show B+5-4=B+1 by omega] at fe5
  have fe6 := freeze (B+6) (by omega) (by omega)
  rw [show B+6-2=B+4 by omega ,show B+6-1=B+5 by omega ,show B+6-5=B+1 by omega ,show B+6-4=B+2 by omega] at fe6
  let g := fun j : ℕ => ([0,e1,e1+e2,e1+e2+e3,e1+e2+e3+e4,e1+e2+e3+e4+e5,e1+e2+e3+e4+e5+e6] : List ℕ).getD j 0
  have pref0 : h (B+0)=h B+0 := rfl
  have pref1 : h (B+1)=h B+(e1) := by
    rw [he1.2,pref0]; simp only [Nat.add_zero, Nat.add_assoc]
  have pref2 : h (B+2)=h B+(e1+e2) := by
    rw [he2.2,pref1]; simp only [Nat.add_zero, Nat.add_assoc]
  have pref3 : h (B+3)=h B+(e1+e2+e3) := by
    rw [he3.2,pref2]; simp only [Nat.add_zero, Nat.add_assoc]
  have pref4 : h (B+4)=h B+(e1+e2+e3+e4) := by
    rw [he4.2,pref3]; simp only [Nat.add_zero, Nat.add_assoc]
  have pref5 : h (B+5)=h B+(e1+e2+e3+e4+e5) := by
    rw [he5.2,pref4]; simp only [Nat.add_zero, Nat.add_assoc]
  have pref6 : h (B+6)=h B+(e1+e2+e3+e4+e5+e6) := by
    rw [he6.2,pref5]; simp only [Nat.add_zero, Nat.add_assoc]
  have hg (j : ℕ) (lim : j≤6) : h (B+j)=h B+g j := by
    interval_cases j <;> first | exact pref0 | exact pref1 | exact pref2 | exact pref3 | exact pref4 | exact pref5 | exact pref6
  let x0 := g (4+0) + g (4+d1+d2+d3)
  have xh0 : h (n-0)=2*h B+x0 := by
    have recj := rec (n-0) (by omega) (by omega)
    have al : n-0-h (n-0-1)=B+(4+0) := by
      rw [show n-0-1=n-1 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    have ar : n-0-h (n-0-4)=B+(4+d1+d2+d3) := by
      rw [show n-0-4=n-4 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    rw [al,ar] at recj
    have left := hg (4+0) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    have right := hg (4+d1+d2+d3) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    rw [left,right] at recj
    dsimp only [x0]; clear * - recj; omega
  let x1 := g (3+d1) + g (3+d1+d2+d3+d4)
  have xh1 : h (n-1)=2*h B+x1 := by
    have recj := rec (n-1) (by omega) (by omega)
    have al : n-1-h (n-1-1)=B+(3+d1) := by
      rw [show n-1-1=n-2 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    have ar : n-1-h (n-1-4)=B+(3+d1+d2+d3+d4) := by
      rw [show n-1-4=n-5 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    rw [al,ar] at recj
    have left := hg (3+d1) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    have right := hg (3+d1+d2+d3+d4) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    rw [left,right] at recj
    dsimp only [x1]; clear * - recj; omega
  let x2 := g (2+d1+d2) + g (2+d1+d2+d3+d4+d5)
  have xh2 : h (n-2)=2*h B+x2 := by
    have recj := rec (n-2) (by omega) (by omega)
    have al : n-2-h (n-2-1)=B+(2+d1+d2) := by
      rw [show n-2-1=n-3 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    have ar : n-2-h (n-2-4)=B+(2+d1+d2+d3+d4+d5) := by
      rw [show n-2-4=n-6 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    rw [al,ar] at recj
    have left := hg (2+d1+d2) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    have right := hg (2+d1+d2+d3+d4+d5) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    rw [left,right] at recj
    dsimp only [x2]; clear * - recj; omega
  let x3 := g (1+d1+d2+d3) + g (1+d1+d2+d3+d4+d5+d6)
  have xh3 : h (n-3)=2*h B+x3 := by
    have recj := rec (n-3) (by omega) (by omega)
    have al : n-3-h (n-3-1)=B+(1+d1+d2+d3) := by
      rw [show n-3-1=n-4 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    have ar : n-3-h (n-3-4)=B+(1+d1+d2+d3+d4+d5+d6) := by
      rw [show n-3-4=n-7 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    rw [al,ar] at recj
    have left := hg (1+d1+d2+d3) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    have right := hg (1+d1+d2+d3+d4+d5+d6) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    rw [left,right] at recj
    dsimp only [x3]; clear * - recj; omega
  let x4 := g (0+d1+d2+d3+d4) + g (0+d1+d2+d3+d4+d5+d6+d7)
  have xh4 : h (n-4)=2*h B+x4 := by
    have recj := rec (n-4) (by omega) (by omega)
    have al : n-4-h (n-4-1)=B+(0+d1+d2+d3+d4) := by
      rw [show n-4-1=n-5 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    have ar : n-4-h (n-4-4)=B+(0+d1+d2+d3+d4+d5+d6+d7) := by
      rw [show n-4-4=n-8 by omega]; dsimp only [B]; clear * - base large hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
    rw [al,ar] at recj
    have left := hg (0+d1+d2+d3+d4) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    have right := hg (0+d1+d2+d3+d4+d5+d6+d7) (by clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7 td1 td2 td3 td4 td5; omega)
    rw [left,right] at recj
    dsimp only [x4]; clear * - recj; omega
  let D := 1*d1+2*d2+4*d3+8*d4+16*d5+32*d6+64*d7
  have sizeD : D < 128 := by dsimp only [D]; clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
  have bitd1 : D/1%2=d1 := by dsimp only [D]; clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
  have bitd2 : D/2%2=d2 := by dsimp only [D]; clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
  have bitd3 : D/4%2=d3 := by dsimp only [D]; clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
  have bitd4 : D/8%2=d4 := by dsimp only [D]; clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
  have bitd5 : D/16%2=d5 := by dsimp only [D]; clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
  have bitd6 : D/32%2=d6 := by dsimp only [D]; clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
  have bitd7 : D/64%2=d7 := by dsimp only [D]; clear * - hd1 hd2 hd3 hd4 hd5 hd6 hd7; omega
  let E := 1*e1+2*e2+4*e3+8*e4+16*e5+32*e6
  have sizeE : E < 64 := by dsimp only [E]; clear * - he1 he2 he3 he4 he5 he6; omega
  have bite1 : E/1%2=e1 := by dsimp only [E]; clear * - he1 he2 he3 he4 he5 he6; omega
  have bite2 : E/2%2=e2 := by dsimp only [E]; clear * - he1 he2 he3 he4 he5 he6; omega
  have bite3 : E/4%2=e3 := by dsimp only [E]; clear * - he1 he2 he3 he4 he5 he6; omega
  have bite4 : E/8%2=e4 := by dsimp only [E]; clear * - he1 he2 he3 he4 he5 he6; omega
  have bite5 : E/16%2=e5 := by dsimp only [E]; clear * - he1 he2 he3 he4 he5 he6; omega
  have bite6 : E/32%2=e6 := by dsimp only [E]; clear * - he1 he2 he3 he4 he5 he6; omega
  have cert := bit_window ⟨D,sizeD⟩ ⟨E,sizeE⟩
  dsimp only at cert
  simp only [bitd1,bitd2,bitd3,bitd4,bitd5,bitd6,bitd7,bite1,bite2,bite3,bite4,bite5,bite6] at cert
  change _ → x1=x2+d1 → x2=x3+d2 → x3=x4+d3 → x1≤x0 ∧ x0≤x1+1 ∧ x3+1≤x0 ∧ x0≤x3+2 ∧ (d1=1 → d4=1 → x0=x1) at cert
  have result := cert ⟨⟨⟨(by clear * - td1 hd1 hd2 hd3; omega),⟨(by clear * - td2 hd2 hd3 hd4; omega),(by clear * - td3 hd3 hd4 hd5; omega)⟩⟩,⟨⟨(by clear * - td4 hd4 hd5 hd6; omega),(by clear * - td5 hd5 hd6 hd7; omega)⟩,⟨(by intro a b; clear * - a b fd3 hd3 hd4 hd7; omega),(by intro a b; clear * - a b fd2 hd2 hd3 hd6; omega)⟩⟩⟩,⟨⟨(by intro a b; clear * - a b fd1 hd1 hd2 hd5; omega),⟨(by clear * - te3 he1 he2 he3; omega),(by clear * - te4 he2 he3 he4; omega)⟩⟩,⟨⟨(by clear * - te5 he3 he4 he5; omega),(by clear * - te6 he4 he5 he6; omega)⟩,⟨(by intro a b; clear * - a b fe5 he5 he4 he1; omega),(by intro a b; clear * - a b fe6 he6 he5 he2; omega)⟩⟩⟩⟩
    (by clear * - xh1 xh2 hd1; omega)
    (by clear * - xh2 xh3 hd2; omega)
    (by clear * - xh3 xh4 hd3; omega)
  simp only [Nat.sub_zero] at xh0
  clear * - result xh0 xh1 xh3 hd1 hd4
  omega

end MetaFibonacciLift

namespace MetaFibonacciLift

set_option maxHeartbeats 1000000 in
/-- Direct kernel proof of the slowness of the V recurrence with initial
values 1,2,3,4. These are the terms V(4),...,V(7) in the conventional
indexing of Balamohan, Kuznetsov and Tanny (JIS 10, 2007, Theorem 1). -/
theorem slow_V_exists : ∃ h : ℕ → ℕ, h 0=0 ∧ (∀ i, 1 ≤ i → i ≤ 4 → h i=i) ∧
    (∀ i, 1 ≤ i → h i ≤ h (i+1) ∧ h (i+1) ≤ h i+1) ∧
    (∀ i, 4 < i → h i=h (i-h (i-1))+h (i-h (i-4))) := by
  let T := fun j : ℕ => ([0,1,2,3,4,5,5,6,6,7,8,8,9,9,10,11,11,11,12,12,13,14,14,15,15,16,17,17,17,18,18,19,20,20,21,21,22,22,22,23,23,24,25,25,26,26,27,27,28,29,29,29,30,30,31,32,32,33,33,34,34] : List ℕ).getD j 0
  let step := fun (m : ℕ) (r : ∀ i, i < m → ℕ) =>
    if sm : m ≤ 60 then T m else
    let u := r (m-1) (by omega)
    let v := r (m-4) (by omega)
    r (min (m-1) (m-u)) (lt_of_le_of_lt (min_le_left _ _) (by omega)) +
    r (min (m-1) (m-v)) (lt_of_le_of_lt (min_le_left _ _) (by omega))
  let h : ℕ → ℕ := Nat.lt_wfRel.wf.fix (C:=fun _ => ℕ) step
  have unfoldH (i : ℕ) : h i=step i (fun j _ => h j) := WellFounded.fix_eq _ _ _
  have initialSegment (i : ℕ) (sm : i ≤ 60) : h i=T i := by rw [unfoldH];simp [step,sm]
  have tableRec : ∀ i : Fin 61, 4 < i.val → T i.val=T (i.val-T (i.val-1))+T (i.val-T (i.val-4)) := by
    dsimp only [T]
    decide +kernel
  let Inv := fun (f : ℕ → ℕ) (j : ℕ) =>
    (0 < j → 0 < f j) ∧ f j ≤ j ∧ (4 ≤ j → 4 ≤ f j) ∧ (60 ≤ j → f j+20 ≤ j) ∧
    (1 ≤ j → f (j-1) ≤ f j ∧ f j ≤ f (j-1)+1) ∧
    (8 ≤ j → f (j-3)+1 ≤ f j ∧ f j ≤ f (j-3)+2) ∧
    (8 ≤ j → f (j-2) < f (j-1) → f (j-5) < f (j-4) → f j=f (j-1))
  have tableInv : ∀ i : Fin 61, Inv T i.val := by
    dsimp only [Inv]
    dsimp only [T]
    decide +kernel
  have recAt (i : ℕ) (hi : 4 < i) (pos1 : 0 < h (i-1)) (pos4 : 0 < h (i-4)) :
      h i=h (i-h (i-1))+h (i-h (i-4)) := by
    by_cases sm : i ≤ 60
    · rw [initialSegment i sm,initialSegment (i-1) (by omega),initialSegment (i-4) (by omega),
        initialSegment (i-T (i-1)) (by omega),initialSegment (i-T (i-4)) (by omega)]
      exact tableRec ⟨i,by omega⟩ hi
    · conv_lhs => rw [unfoldH]
      simp only [step,dif_neg sm]
      rw [min_eq_right (show i-h (i-1) ≤ i-1 by omega),min_eq_right (show i-h (i-4) ≤ i-1 by omega)]
  have allInv (i : ℕ) : Inv h i := by
    induction i using Nat.strong_induction_on with
    | h n ih =>
      by_cases sm : n ≤ 60
      · have ok := tableInv ⟨n,by omega⟩
        change Inv T n at ok
        dsimp only [Inv]
        rw [initialSegment n sm,initialSegment (n-1) (by omega),initialSegment (n-2) (by omega),
          initialSegment (n-3) (by omega),initialSegment (n-4) (by omega),initialSegment (n-5) (by omega)]
        exact ok
      have pre : Inv h (n-1) := ih _ (by omega)
      have reach := pre.2.2.1 (by omega)
      have buffer := pre.2.2.2.1 (by omega)
      have inc (j : ℕ) (jp : 1 ≤ j) (jlt : j < n) := (ih j jlt).2.2.2.2.1 jp
      have triple (j : ℕ) (jp : 8 ≤ j) (jlt : j < n) := (ih j jlt).2.2.2.2.2.1 jp
      have stop (j : ℕ) (jp : 8 ≤ j) (jlt : j < n) := (ih j jlt).2.2.2.2.2.2 jp
      have validRec (j : ℕ) (jp : 8 ≤ j) (lim : j ≤ n) : h j=h (j-h (j-1))+h (j-h (j-4)) := recAt j (by omega)
        ((ih (j-1) (by omega)).1 (by omega)) ((ih (j-4) (by omega)).1 (by omega))
      obtain ⟨lo,hi,tl,th,st⟩ := window_step h (by omega : 60 < n) (by omega) reach inc triple stop validRec
      exact ⟨fun _ => by omega, by omega, fun _ => by omega, fun _ => by omega,
        fun _ => ⟨lo,hi⟩, fun _ => ⟨tl,th⟩,fun _ => st⟩
  refine ⟨h,?_,?_,?_,?_⟩
  · rw [initialSegment 0 (by decide)];rfl
  · intro i ip im
    rw [initialSegment i (by omega)]
    interval_cases i <;> rfl
  · intro i ip
    simpa using (allInv (i+1)).2.2.2.2.1 (by omega)
  · intro i low
    exact recAt i low ((allInv (i-1)).1 (by omega)) ((allInv (i-4)).1 (by omega))

theorem eight_immortal : OMA.S_oeis_a240823.Immortal 8 := by
  obtain ⟨h,zero,initial,slow,rec⟩ := slow_V_exists
  exact lift_slow (s:=4) (by decide) h zero initial slow rec

end MetaFibonacciLift

namespace MetaFibonacciLift

/-- Complete the parameter-four recursion with the positive even sentinel
two at index zero. Positivity makes its truncated natural subtractions and
unconditional equations compatible with well-founded recursion. -/
theorem four_exists : ∃ f : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 4 → f j = if j=0 then 2 else j) ∧ (∀ j : ℕ, 0 < f j) ∧
    (∀ j : ℕ, 4 < j → f j = f (j-f (j-2)) + f (j-f (j-4))) := by
  let step := fun (m : ℕ) (r : ∀ i, i < m → ℕ) =>
    if m = 0 then 2 else if sm : m ≤ 4 then m else
      let u := r (m-2) (by omega)
      let v := r (m-4) (by omega)
      r (min (m-1) (m-u)) (lt_of_le_of_lt (min_le_left _ _) (by omega)) +
      r (min (m-1) (m-v)) (lt_of_le_of_lt (min_le_left _ _) (by omega))
  let f : ℕ → ℕ := Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) step
  have eqn (m : ℕ) : f m = step m (fun j _ => f j) := WellFounded.fix_eq _ _ _
  have initial (m : ℕ) (hm : m ≤ 4) : f m = if m=0 then 2 else m := by
    rw [eqn]; simp only [step,dif_pos hm]
  have pos (m : ℕ) : 0 < f m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m ≤ 4
      · rw [initial _ hm]; split <;> omega
      · rw [eqn]; simp only [step, if_neg (by omega : m ≠ 0),dif_neg hm]
        exact Nat.add_pos_left (ih _ (lt_of_le_of_lt (min_le_left _ _) (by omega))) _
  refine ⟨f,initial,pos,?_⟩
  intro m hm
  conv_lhs => rw [eqn]
  simp only [step, if_neg (by omega : m ≠ 0), dif_neg (by omega : ¬m ≤ 4)]
  have p := pos (m-2)
  have q := pos (m-4)
  rw [min_eq_right (show m-f (m-2) ≤ m-1 by omega),
      min_eq_right (show m-f (m-4) ≤ m-1 by omega)]

/-- Even positions remain even, even if a lookup reaches the sentinel. -/
theorem four_even (f : ℕ → ℕ)
    (initial : ∀ j : ℕ, j ≤ 4 → f j = if j=0 then 2 else j)
    (pos : ∀ j : ℕ, 0 < f j)
    (eqn : ∀ j : ℕ, 4 < j → f j = f (j-f (j-2)) + f (j-f (j-4))) (m : ℕ) : 2 ∣ f (2*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases sm : m ≤ 2
    · rw [initial _ (by omega)]
      interval_cases m <;> decide
    · obtain ⟨u,hu⟩ := ih (m-1) (by omega)
      obtain ⟨v,hv⟩ := ih (m-2) (by omega)
      have step := eqn (2*m) (by omega)
      rw [show 2*m-2=2*(m-1) by omega,show 2*m-4=2*(m-2) by omega,hu,hv,
        show 2*m-2*u=2*(m-u) by omega,show 2*m-2*v=2*(m-v) by omega] at step
      have p := pos (2*(m-1))
      have q := pos (2*(m-2))
      rw [step]
      exact dvd_add (ih (m-u) (by omega)) (ih (m-v) (by omega))

/-- After halving the even subsequence the recurrence is the classical Q
recurrence with initial segment 1,2 and a positive sentinel at zero. -/
theorem halfQ_rec (f : ℕ → ℕ)
    (initial : ∀ j : ℕ, j ≤ 4 → f j = if j=0 then 2 else j)
    (pos : ∀ j : ℕ, 0 < f j)
    (eqn : ∀ j : ℕ, 4 < j → f j = f (j-f (j-2)) + f (j-f (j-4))) (m : ℕ) (hm : 2 < m) :
    let q := fun i : ℕ => f (2*i)/2
    q m=q (m-q (m-1))+q (m-q (m-2)) := by
  let q := fun i : ℕ => f (2*i)/2
  have half (i : ℕ) : f (2*i)=2*q i := by
    obtain ⟨v,hv⟩ := four_even f initial pos eqn i
    dsimp only [q]; omega
  change q m=q (m-q (m-1))+q (m-q (m-2))
  have step := eqn (2*m) (by omega)
  rw [show 2*m-2=2*(m-1) by omega,show 2*m-4=2*(m-2) by omega,
    half (m-1),half (m-2),show 2*m-2*q (m-1)=2*(m-q (m-1)) by omega,
    show 2*m-2*q (m-2)=2*(m-q (m-2)) by omega,half m,
    half (m-q (m-1)),half (m-q (m-2))] at step
  omega

/-- Every infinite solution has the same positive-index terms as four. -/
theorem four_agrees (four : ℕ → ℕ)
    (initial : ∀ j : ℕ, j ≤ 4 → four j = if j=0 then 2 else j)
    (pos : ∀ j : ℕ, 0 < four j)
    (eqn : ∀ j : ℕ, 4 < j → four j = four (j-four (j-2)) + four (j-four (j-4))) (f : ℕ → ℕ) (init : ∀ k, 1 ≤ k → k ≤ 4 → f k=k)
    (rec : ∀ k, 4 < k → f (k-2) < k ∧ f (k-4) < k ∧
      f k=f (k-f (k-2))+f (k-f (k-4))) (m : ℕ) (mp : 0 < m) :
    f m=four m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases sm : m ≤ 4
    · rw [init m mp sm,initial _ sm,if_neg (by omega)]
    · obtain ⟨a,b,c⟩ := rec m (by omega)
      have d := ih (m-2) (by omega) (by omega)
      have e := ih (m-4) (by omega) (by omega)
      have p := pos (m-2)
      have q := pos (m-4)
      rw [c,ih (m-f (m-2)) (by omega) (by omega),
        ih (m-f (m-4)) (by omega) (by omega),d,e]
      exact (eqn _ (by omega)).symm

end MetaFibonacciLift

namespace OMA.R_oeis_a240823_R1
open MetaFibonacciLift

/-- No lookup fails along the even subsequence, the half-scale Q recurrence. -/
def H1 : Prop := ∀ f : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 4 → f j = if j=0 then 2 else j) → (∀ j : ℕ, 0 < f j) →
    (∀ j : ℕ, 4 < j → f j = f (j-f (j-2)) + f (j-f (j-4))) →
    ∀ m : ℕ, 2 ≤ m → f (2*m)/2 ≤ m

/-- The odd positions of the total parameter-four recursion obey the
corresponding upper barrier. -/
def H2 : Prop := ∀ f : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 4 → f j = if j=0 then 2 else j) → (∀ j : ℕ, 0 < f j) →
    (∀ j : ℕ, 4 < j → f j = f (j-f (j-2)) + f (j-f (j-4))) →
    ∀ m : ℕ, 2 ≤ m → f (2*m-1) ≤ 2*m

theorem four_iff : OMA.S_oeis_a240823.Immortal 4 ↔ H1 ∧ H2 := by
  constructor
  · rintro ⟨f,ini,rec⟩
    constructor
    · intro four initial pos eqn m mp
      have ag := four_agrees four initial pos eqn f ini rec
      have v := (rec (2*m+2) (by omega)).1
      rw [show 2*m+2-2=2*m by omega,ag (2*m) (by omega)] at v
      omega
    · intro four initial pos eqn m mp
      have ag := four_agrees four initial pos eqn f ini rec
      have v := (rec (2*m+1) (by omega)).1
      rw [show 2*m+1-2=2*m-1 by omega,ag (2*m-1) (by omega)] at v
      omega
  · rintro ⟨even,odd⟩
    obtain ⟨four,initial,pos,eqn⟩ := four_exists
    have E := even four initial pos eqn
    have O := odd four initial pos eqn
    have bound (j : ℕ) (jp : 1 ≤ j) : four j < j+2 := by
      by_cases sm : j ≤ 4
      · rw [initial _ sm, if_neg (by omega)]; omega
      · by_cases ev : j%2=0
        · obtain ⟨v,ex⟩ := four_even four initial pos eqn (j/2)
          rw [show 2*(j/2)=j by omega] at ex
          have hm := E (j/2) (by omega)
          rw [show 2*(j/2)=j by omega] at hm
          omega
        · have hm := O ((j+1)/2) (by omega)
          rw [show 2*((j+1)/2)-1=j by omega] at hm
          omega
    refine ⟨four,fun k kp ks => ?_,fun k kp => ?_⟩
    · rw [initial _ ks,if_neg (by omega)]
    · have b := bound (k-2) (by omega)
      have c := bound (k-4) (by omega)
      exact ⟨by omega,by omega,eqn k kp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240823.main := by
  intro h1 h2
  exact ⟨four_iff.mpr ⟨h1,h2⟩,eight_immortal⟩
end OMA.R_oeis_a240823_R1
