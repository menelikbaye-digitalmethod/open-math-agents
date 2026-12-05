import OMAStatements.S_oeis_a240821

/-!
# An infinite family in Hofstadter's lifetime triangle

For every positive k the sequence with 4k initial terms survives indefinitely.
For 0 ≤ j < k and m ≥ 1, its value at km−j is
k h(m)−j(h(m+1)−h(m)), where h(m)=V(m+3) and V is Hofstadter's V sequence.
The two nested parent lookups respect this interpolation because the next
increment of h is always zero or one. This extends the k=2 lifting argument
in https://github.com/lefttosolve2/open-math-agents/pull/150850 .

In the reverse direction, survival at (dn,dk) implies survival at (n,k).
The terms at multiples of d are themselves multiples of d, and dividing
them by d recovers a solution with the smaller lags. Thus it suffices to
exclude the unwanted primitive ratios. Three primitive cases die after
explicit finite prefixes, ruling out every dilation of each case.

The proof of the slowness of V is reproduced from #150850 to make this file
stand alone. The slowness theorem is due to B. Balamohan, A. Kuznetsov and
S. Tanny, Journal of Integer Sequences 10 (2007), article 07.7.1, Theorem 1,
https://cs.uwaterloo.ca/journals/JIS/VOL10/Tanny/tanny3.html . Sudharsan
Rajendiran contributed the catalog statement.
-/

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

end MetaFibonacciLift

namespace HofstadterBlocks

/-- Every positive index lies exactly once in the block ending at K*m,
at distance j with 0 ≤ j < K. -/
theorem represent (K i : ℕ) (Kp : 0 < K) (ip : 0 < i) :
    ∃ m j : ℕ, 0 < m ∧ j < K ∧ K*m=i+j := by
  let a := (i-1)/K
  let b := (i-1)%K
  have eqn : b+K*a=i-1 := Nat.mod_add_div _ _
  have bl : b < K := Nat.mod_lt _ Kp
  refine ⟨a+1,K-1-b,Nat.zero_lt_succ _,by omega,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem unique_block {K i a b r t : ℕ} (rr : r < K) (tt : t < K)
    (ea : K*a=i+r) (eb : K*b=i+t) : a=b ∧ r=t := by
  have sep (u v : ℕ) (lt : u < v) : K*u+K ≤ K*v := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left K (show u+1 ≤ v by omega)
  have ab : a=b := by
    by_contra h
    rcases lt_or_gt_of_ne h with l|l
    · have := sep a b l; omega
    · have := sep b a l; omega
  subst b; omega

/-- Construct a function from its values on the disjoint blocks. -/
theorem from_blocks (K : ℕ) (Kp : 0 < K) (v : ℕ → ℕ → ℕ) :
    ∃ f : ℕ → ℕ, ∀ m j : ℕ, 0 < m → j < K → f (K*m-j)=v m j := by
  classical
  let pair := fun i : ℕ => if z : 0 < i then
    let m := (represent K i Kp z).choose
    let j := (represent K i Kp z).choose_spec.choose
    (m,j) else (0,0)
  refine ⟨fun i => v (pair i).1 (pair i).2,?_⟩
  intro m j mp jr
  have scale : K ≤ K*m := by simpa using Nat.mul_le_mul_left K (show 1 ≤ m by omega)
  have ip : 0 < K*m-j := by omega
  have hs := (represent K (K*m-j) Kp ip).choose_spec.choose_spec
  have comp := unique_block hs.2.1 jr hs.2.2 (show K*m=K*m-j+j by omega)
  simp only [pair,dif_pos ip]
  exact congr (congrArg v comp.1) comp.2

/-- Within a stretched block the decrease from the endpoint is j times
the next increment of h. Each individual recursive parent obeys the
same linear interpolation formula. -/
theorem one_parent {K j : ℕ} (jr : j < K) {h F : ℕ → ℕ}
    (slow : ∀ m, 1 ≤ m → h m ≤ h (m+1) ∧ h (m+1) ≤ h m+1)
    (pos : ∀ m, 0 < m → 0 < h m) (bound : ∀ m, h m ≤ m)
    (block : ∀ m e : ℕ, 0 < m → e < K →
      F (K*m-e) = K*h m-e*(h (m+1)-h m))
    {m b : ℕ} (bp : 0 < b) (bm : b < m) :
    F (K*m-j-F (K*b-j)) + j*(h (m+1-h (b+1))-h (m-h b)) = K*h (m-h b) := by
  have hb := slow b bp
  have ub := bound b
  have a : 0 < m-h b := by omega
  have ha := slow (m-h b) a
  have p := pos b bp
  have t := pos (m-h b) a
  have bscale : K ≤ K*h b := by simpa using Nat.mul_le_mul_left K (show 1 ≤ h b by omega)
  have ascale : K ≤ K*h (m-h b) := by simpa using Nat.mul_le_mul_left K (show 1 ≤ h (m-h b) by omega)
  have scaleEq : K*(m-h b)+K*h b=K*m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  rw [block b j bp jr]
  rcases (show h (b+1)=h b ∨ h (b+1)=h b+1 by omega) with st|up
  · rw [st,Nat.sub_self,Nat.mul_zero,Nat.sub_zero,
      show K*m-j-K*h b=K*(m-h b)-j by omega,block _ _ a jr,
      show m+1-h b=(m-h b)+1 by omega]
    have small : j*(h ((m-h b)+1)-h (m-h b)) ≤ j := by
      simpa using Nat.mul_le_mul_left j (show h ((m-h b)+1)-h (m-h b) ≤ 1 by omega)
    omega
  · rw [up,show h b+1-h b=1 by omega,Nat.mul_one,
      show K*m-j-(K*h b-j)=K*(m-h b)-0 by omega,block _ _ a (by omega),
      Nat.zero_mul,Nat.sub_zero,show m+1-(h b+1)=m-h b by omega,
      Nat.sub_self,Nat.mul_zero,Nat.add_zero]

end HofstadterBlocks

namespace HofstadterBlocks

/-- For every lag K, not only at even indices, the sequence with 4K seeds
continues forever. Positions Km−j interpolate the neighboring V values. -/
theorem four_family (K : ℕ) (Kp : 0 < K) :
    ∃ F : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ 4*K → F i=i) ∧
    ∀ i, 4*K < i → F (i-K) < i ∧ F (i-4*K) < i ∧
      F i=F (i-F (i-K))+F (i-F (i-4*K)) := by
  obtain ⟨h,zero,initial,slow,recur⟩ := MetaFibonacciLift.slow_V_exists
  have one := initial 1 (by decide) (by decide)
  have four := initial 4 (by decide) (by decide)
  have five := recur 5 (by decide)
  simp only [show 5-1=4 by decide,show 5-4=1 by decide,four,one] at five
  have first (m : ℕ) (mp : 0 < m) (ms : m ≤ 5) : h m=m := by
    by_cases sm : m ≤ 4
    · exact initial m mp sm
    · rw [show m=5 by omega]; omega
  have bounds (m : ℕ) : h m ≤ m ∧ (0 < m → 0 < h m) := by
    induction m with
    | zero => simp [zero]
    | succ m ih =>
      by_cases z : m=0
      · subst m; simp [one]
      · have w := slow m (by omega)
        exact ⟨by omega,fun _ => by have := ih.2 (by omega); omega⟩
  have sep (a b : ℕ) (lt : a < b) : K*a+K ≤ K*b := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left K (show a+1 ≤ b by omega)
  have eq4 : K*4=4*K := Nat.mul_comm _ _
  obtain ⟨F,block⟩ := from_blocks K Kp (fun m j => K*h m-j*(h (m+1)-h m))
  refine ⟨F,?_,?_⟩
  · intro i ip hi
    obtain ⟨m,j,mp,jr,eq⟩ := represent K i Kp ip
    have ms : m ≤ 4 := by
      by_contra no
      have := sep 4 m (by omega)
      omega
    have fm := block m j mp jr
    rw [first m mp (by omega),first (m+1) (by omega) (by omega),
        show m+1-m=1 by omega,Nat.mul_one] at fm
    rwa [show K*m-j=i by omega] at fm
  · intro i hi
    obtain ⟨m,j,mp,jr,eq⟩ := represent K i Kp (by omega)
    have ms : 4 < m := by
      by_contra sm
      have := Nat.mul_le_mul_left K (show m ≤ 4 by omega)
      omega
    let b := m-1
    let c := m-4
    have bp : 0 < b := by dsimp [b]; omega
    have cp : 0 < c := by dsimp [c]; omega
    have bm : b < m := by dsimp [b]; omega
    have cm : c < m := by dsimp [c]; omega
    have beq : K*b+K=K*m := by
      rw [show K*b+K=K*(b+1) by simp [Nat.mul_add],show b+1=m by dsimp [b];omega]
    have ceq : K*c+4*K=K*m := by
      rw [← eq4,← Nat.mul_add,show c+4=m by dsimp [c];omega]
    have eqi : i=K*m-j := by omega
    have ipb : i-K=K*b-j := by omega
    have ipc : i-4*K=K*c-j := by omega
    have upper (d : ℕ) (dp : 0 < d) (dm : d < m) : F (K*d-j) < i := by
      rw [block d j dp jr]
      have lim := Nat.mul_le_mul_left K (bounds d).1
      have lower := sep d m dm
      omega
    rw [ipb,ipc]
    refine ⟨upper b bp bm,upper c cp cm,?_⟩
    have P := one_parent jr slow (fun t => (bounds t).2) (fun t => (bounds t).1) block bp bm
    have Q := one_parent jr slow (fun t => (bounds t).2) (fun t => (bounds t).1) block cp cm
    have val : h m=h (m-h b)+h (m-h c) := recur m ms
    have next := recur (m+1) (by omega)
    rw [show m+1-1=b+1 by dsimp [b];omega,show m+1-4=c+1 by dsimp [c];omega] at next
    have inc (d : ℕ) (dp : 0 < d) (dm : d < m) : h (m-h d) ≤ h (m+1-h (d+1)) := by
      have sd := slow d dp
      have u := (bounds d).1
      have st := slow (m-h d) (by omega)
      rcases (show m+1-h (d+1)=m-h d ∨ m+1-h (d+1)=m-h d+1 by omega) with e|e <;> rw [e] <;> omega
    have vb := inc b bp bm
    have vc := inc c cp cm
    have delta : h (m+1)-h m =
        (h (m+1-h (b+1))-h (m-h b))+(h (m+1-h (c+1))-h (m-h c)) := by omega
    have scale := congrArg (K*·) val
    have change := congrArg (j*·) delta
    rw [Nat.mul_add] at scale change
    rw [eqi,block m j mp jr]
    omega

end HofstadterBlocks

namespace HofstadterBlocks
open OMA.S_oeis_a240821

/-- Sampling every d-th term of a surviving sequence and dividing by d
gives a surviving sequence for the reduced pair of lags. -/
theorem project_dilation (d n k : ℕ) (dp : 0 < d) (kp : 0 < k) (kn : k ≤ n)
    (survives : Immortal (d*n) (d*k)) : Immortal n k := by
  obtain ⟨f,initial,step⟩ := survives
  have pos (i : ℕ) (ip : 0 < i) : 0 < f i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases sm : i ≤ d*n
      · rwa [initial i ip sm]
      · obtain ⟨l,r,eq⟩ := step i (by omega)
        have dk := Nat.mul_le_mul_left d kn
        have kpos := Nat.mul_pos dp kp
        have hp := ih (i-d*k) (by omega) (by omega)
        have lp := ih (i-f (i-d*k)) (by omega) (by omega)
        omega
  let q := fun m : ℕ => f (d*m)/d
  have seed (m : ℕ) (mp : 0 < m) (sm : m ≤ n) : f (d*m)=d*m :=
    initial _ (Nat.mul_pos dp mp) (Nat.mul_le_mul_left d sm)
  have raw (m : ℕ) (nm : n < m) :
      f (d*(m-k)) < d*m ∧ f (d*(m-n)) < d*m ∧
      f (d*m)=f (d*m-f (d*(m-k)))+f (d*m-f (d*(m-n))) := by
    simpa only [Nat.mul_sub] using step (d*m) (Nat.mul_lt_mul_of_pos_left nm dp)
  have divs (m : ℕ) (mp : 0 < m) : d ∣ f (d*m) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases sm : m ≤ n
      · rw [seed _ mp sm]; exact dvd_mul_right _ _
      · obtain ⟨l,r,eq⟩ := raw m (by omega)
        obtain ⟨u,hu⟩ := ih (m-k) (by omega) (by omega)
        obtain ⟨v,hv⟩ := ih (m-n) (by omega) (by omega)
        rw [hu] at l
        rw [hv] at r
        have ul : u < m := Nat.lt_of_mul_lt_mul_left l
        have vl : v < m := Nat.lt_of_mul_lt_mul_left r
        have up : 0 < u := by
          by_contra neg
          have hp := pos (d*(m-k)) (Nat.mul_pos dp (by omega))
          rw [hu,show u=0 by omega,Nat.mul_zero] at hp
          omega
        have vp : 0 < v := by
          by_contra neg
          have hp := pos (d*(m-n)) (Nat.mul_pos dp (by omega))
          rw [hv,show v=0 by omega,Nat.mul_zero] at hp
          omega
        rw [eq,hu,hv,← Nat.mul_sub,← Nat.mul_sub]
        exact dvd_add (ih (m-u) (by omega) (by omega)) (ih (m-v) (by omega) (by omega))
  have scale (m : ℕ) (mp : 0 < m) : f (d*m)=d*q m := by
    dsimp only [q]
    exact (Nat.mul_div_cancel' (divs m mp)).symm
  refine ⟨q,?_,?_⟩
  · intro m mp sm
    have z := scale m mp
    rw [seed m mp sm] at z
    exact (Nat.eq_of_mul_eq_mul_left dp z).symm
  · intro m nm
    obtain ⟨l,r,eq⟩ := raw m nm
    have uk := scale (m-k) (by omega)
    have vn := scale (m-n) (by omega)
    rw [uk] at l
    rw [vn] at r
    have ul := Nat.lt_of_mul_lt_mul_left l
    have vl := Nat.lt_of_mul_lt_mul_left r
    refine ⟨ul,vl,?_⟩
    rw [uk,vn,← Nat.mul_sub,← Nat.mul_sub,scale m (by omega),
      scale (m-q (m-k)) (by omega),scale (m-q (m-n)) (by omega),← Nat.mul_add] at eq
    exact Nat.eq_of_mul_eq_mul_left dp eq

end HofstadterBlocks

namespace HofstadterBlocks
open OMA.S_oeis_a240821

/-- Verify a finite initial segment against any hypothetical immortal
sequence. A first out-of-range lookup contradicts the catalog inequalities. -/
theorem mortality_certificate (s t : ℕ) (sp : 0 < s) (endAt : s < t)
    (T : ℕ → ℕ)
    (ini : ∀ i : Fin t, 1 ≤ i.val → i.val ≤ s → T i.val=i.val)
    (run : ∀ i : Fin t, s < i.val →
      0 < T (i.val-1) ∧ T (i.val-1) < i.val ∧ 0 < T (i.val-s) ∧ T (i.val-s) < i.val ∧
      T i.val=T (i.val-T (i.val-1))+T (i.val-T (i.val-s)))
    (fail : t ≤ T (t-1) ∨ t ≤ T (t-s)) : ¬ Immortal s 1 := by
  rintro ⟨f,seeds,step⟩
  have agree (i : ℕ) (ip : 0 < i) (it : i < t) : f i=T i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases base : i ≤ s
      · rw [seeds i ip base,ini ⟨i,it⟩ ip base]
      · obtain ⟨l,r,eq⟩ := step i (by omega)
        have left := ih (i-1) (by omega) (by omega) (by omega)
        have right := ih (i-s) (by omega) (by omega) (by omega)
        obtain ⟨pa,_,pb,_,form⟩ := run ⟨i,it⟩ (show s < i by omega)
        change 0 < T (i-1) at pa
        change 0 < T (i-s) at pb
        rw [eq,ih (i-f (i-1)) (by omega) (by omega) (by omega),
          ih (i-f (i-s)) (by omega) (by omega) (by omega),left,right]
        exact form.symm
  have l := agree (t-1) (by omega) (by omega)
  have r := agree (t-s) (by omega) (by omega)
  have last := step t endAt
  omega

/-- The first failed lookup for primitive lags (n,k)=(1,1) is at 7. -/
theorem fails_1 : ¬ Immortal 1 1 := by
  let T := fun j : ℕ => ([0,1,2,2,4,2,8] : List ℕ).getD j 0
  apply mortality_certificate 1 7 (by decide) (by decide) T
  all_goals dsimp only [T]; decide +kernel

/-- The first failed lookup for primitive lags (n,k)=(3,1) is at 163. -/
theorem fails_3 : ¬ Immortal 3 1 := by
  let T := fun j : ℕ => ([0,1,2,3,4,4,5,5,7,6,8,7,9,8,10,9,12,9,12,10,15,11,16,12,17,13,18,14,19,15,21,17,18,18,21,19,21,24,20,22,24,20,31,19,30,19,28,19,30,21,32,21,34,21,36,21,38,21,48,18,53,15,49,18,49,24,61,17,51,19,42,30,52,28,58,21,51,28,53,37,53,38,49,42,59,39,49,39,42,43,40,42,53,45,55,55,41,69,34,72,36,41,36,34,60,38,103,23,81,24,88,33,79,34,91,38,102,27,95,26,100,29,86,36,97,41,79,51,67,81,58,77,42,63,51,104,46,91,40,117,33,122,28,126,28,54,68,63,94,59,81,63,88,76,95,70,102,70,84,42,135,46,202] : List ℕ).getD j 0
  apply mortality_certificate 3 163 (by decide) (by decide) T
  all_goals dsimp only [T]; decide +kernel

/-- The first failed lookup for primitive lags (n,k)=(5,1) is at 57. -/
theorem fails_5 : ¬ Immortal 5 1 := by
  let T := fun j : ℕ => ([0,1,2,3,4,5,6,6,7,7,8,8,10,9,11,10,13,10,14,12,15,13,17,13,18,14,19,15,19,16,24,16,23,19,24,16,30,17,25,21,30,16,33,22,30,20,43,15,38,20,48,10,50,13,40,16,73] : List ℕ).getD j 0
  apply mortality_certificate 5 57 (by decide) (by decide) T
  all_goals dsimp only [T]; decide +kernel

/-- Consequently every dilation of each of the three failed base cases dies. -/
theorem mortal_rays (K : ℕ) (kp : 0 < K) (s : ℕ) (cases : s=1 ∨ s=3 ∨ s=5) :
    ¬ Immortal (K*s) K := by
  intro h
  have p := project_dilation K s 1 kp (by decide) (by omega) (by simpa using h)
  rcases cases with rfl|rfl|rfl
  · exact fails_1 p
  · exact fails_3 p
  · exact fails_5 p

end HofstadterBlocks

namespace OMA.R_oeis_a240821_R1
open OMA.S_oeis_a240821 HofstadterBlocks

/-- The remaining conjectured infinite family. Its k=1 member contains
the usual Hofstadter Q well-definedness problem. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → Immortal (2*k) k

/-- Exclude off-ray survival for primitive parameter pairs, omitting three
primitive pairs whose finite trajectories are certified in this file. -/
def H2 : Prop := ∀ a b : ℕ, 0 < b → b ≤ a → a.Coprime b →
    a ≠ 2*b → a ≠ 4*b → ¬ (b=1 ∧ (a=1 ∨ a=3 ∨ a=5)) → ¬ Immortal a b

theorem necessary (whole : type_of% @OMA.S_oeis_a240821.main) : H1 ∧ H2 := by
  refine ⟨fun k kp => (whole (2*k) k kp (by omega)).mpr (Or.inl rfl),?_⟩
  intro a b bp ba _ two four _ surv
  have := (whole a b bp ba).mp surv
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240821.main := by
  intro two primitive n k kp kn
  constructor
  · intro survives
    by_contra neg
    let d := n.gcd k
    let a := n/d
    let b := k/d
    have dp : 0 < d := Nat.gcd_pos_of_pos_right _ kp
    have an : d*a=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
    have bk : d*b=k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
    have bp : 0 < b := by
      apply Nat.pos_of_ne_zero
      intro z
      rw [z,Nat.mul_zero] at bk
      omega
    have ba : b ≤ a := Nat.div_le_div_right kn
    have cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd dp
    have s := project_dilation d a b dp bp ba (by rwa [an,bk])
    have transfer (u : ℕ) (eq : a=u*b) : n=u*k := by rw [← an,eq,← bk];ring
    have noTwo : a ≠ 2*b := fun h => neg (Or.inl (transfer 2 h))
    have noFour : a ≠ 4*b := fun h => neg (Or.inr (transfer 4 h))
    by_cases small : b=1 ∧ (a=1 ∨ a=3 ∨ a=5)
    · obtain ⟨small,ra|ra|ra⟩ := small
      · exact fails_1 (by rwa [ra,small] at s)
      · exact fails_3 (by rwa [ra,small] at s)
      · exact fails_5 (by rwa [ra,small] at s)
    · exact primitive a b bp ba cop noTwo noFour small s
  · rintro (rfl|rfl)
    · exact two k kp
    · exact four_family k kp

end OMA.R_oeis_a240821_R1
