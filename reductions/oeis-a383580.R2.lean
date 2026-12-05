import OMAStatements.S_oeis_a383580

/-!
# Extremal ranges of four signed weights

Zachary Barbanell asks whether four integer weights and n total signed
uses can cover precisely the interval predicted by a polynomial maximum.

Let r=n-m, d=2r+1, B=2r(r+1)+1 and c=(m+1)B-d. The explicit weights
1,d,c,c+B cover every integer from zero to P(n,m)=m(c+B)+rd. This
proves the full conjectured lower bound and discharges H1 unconditionally.
For the central split the same four weights cannot represent P(n,m)+1.
The open upper bound H2 ranges over every choice of four integer weights.
For each fixed budget its truth is now equivalent to an explicit finite search.
A weight can be discarded modulo its own absolute value; counting signed triples
bounds every candidate weight by (4n³+6n²+8n+3)/3. Sorting and sign normalization
preserve coverage, and every signed coefficient also has explicit finite bounds.

Modulo c+d the two largest weights c and d become opposites. Their combined
coefficient costs at most the sum of their original costs, so c+d obeys the
same cubic bound V. The last weight has two possible forms, e or V−e, with
the four ordered inputs a,b,c,e at most floor(V/2). At budget ten this
reduces 248,988,825,415 trials to 31,243,117,752. A general projection theorem
also covers simultaneous identifications, giving quadratic and linear bounds
for moduli with two or one remaining generators.

The covering proof encodes low digits (x,y) in the radius-r diamond
and sweeps the high layers h=z+w. Cost equals |x|+|y|+max(|h|,|2w-h|).
At the edge, moving to the next layer can require a one-modulus repair.
The final layer covers the endpoint. The earlier balanced construction,
optimization of the polynomial, and universal volume bound are retained.

Source: Zachary Barbanell, OEIS A383580. Registered by Sudharsan
Rajendiran. Prior reduction PR #136552 separates even and odd budgets.
Credit @CubeJerry for the d,B parameterization of the proposed weights in the desk notes.
-/

namespace SignedWeights

/-- Balanced division gives each integer in the product interval a low digit
and a high digit with the two prescribed symmetric bounds. -/
theorem balanced_digits {R S t : ℤ} (hR : 0 ≤ R) (_hS : 0 ≤ S)
    (ht : |t| ≤ R + (2*R+1)*S) :
    ∃ q u : ℤ, |q| ≤ S ∧ |u| ≤ R ∧ t = (2*R+1)*q+u := by
  let d := 2*R+1
  let q := (t+R)/d
  let u := (t+R)%d-R
  have dp : 0 < d := by dsimp [d]; omega
  have r0 := Int.emod_nonneg (t+R) dp.ne'
  have r1 := Int.emod_lt_of_pos (t+R) dp
  have E := Int.emod_add_mul_ediv (t+R) d
  have uB : |u| ≤ R := by rw [abs_le]; dsimp [u,d] at *; omega
  have eq : t = d*q+u := by dsimp [q,u]; omega
  have bounds := abs_le.mp ht
  have ub := abs_le.mp uB
  change - (R+d*S) ≤ t ∧ t ≤ R+d*S at bounds
  refine ⟨q,u,abs_le.mpr ⟨?_,?_⟩,uB,eq⟩
  · by_contra! bad
    have diff : q+1 ≤ -S := by omega
    have prod := mul_le_mul_of_nonneg_left diff dp.le
    dsimp [d] at *
    nlinarith
  · by_contra! bad
    have diff : S+1 ≤ q := by omega
    have prod := mul_le_mul_of_nonneg_left diff dp.le
    dsimp [d] at *
    nlinarith

/-- The weights r and r+1 cover the whole interval up to r(r+1) with
at most r signed uses. -/
theorem two_weights {r t : ℤ} (hr : 0 ≤ r) (ht : |t| ≤ r*(r+1)) :
    ∃ x y : ℤ, x*r + y*(r+1) = t ∧ |x|+|y| ≤ r := by
  have b : |2*t| ≤ r + (2*r+1)*r := by rw [abs_mul]; norm_num; nlinarith
  obtain ⟨s,e,sb,eb,eq⟩ := balanced_digits hr hr b
  let x := (r+1)*s-t
  let y := t-r*s
  have sm : x+y=s := by dsimp [x,y]; ring
  have df : y-x=e := by dsimp [x,y]; nlinarith
  refine ⟨x,y,?_,?_⟩
  · dsimp [x,y]; ring
  · obtain ⟨sl,su⟩ := abs_le.mp sb
    obtain ⟨el,eu⟩ := abs_le.mp eb
    rcases le_total 0 x with xp|xn <;> rcases le_total 0 y with yp|yn
    · rw [abs_of_nonneg xp,abs_of_nonneg yp]; omega
    · rw [abs_of_nonneg xp,abs_of_nonpos yn]; omega
    · rw [abs_of_nonpos xn,abs_of_nonneg yp]; omega
    · rw [abs_of_nonpos xn,abs_of_nonpos yn]; omega

/-- Four explicit weights cover a full interval by reserving r uses for its
centered residue and s uses for its quotient. -/
theorem four_weights {r s t : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : |t| ≤ r*(r+1) + (2*(r*(r+1))+1)*(s*(s+1))) :
    ∃ x y z w : ℤ,
      x*r+y*(r+1)+z*((2*(r*(r+1))+1)*s)+w*((2*(r*(r+1))+1)*(s+1))=t ∧
      |x|+|y|+|z|+|w| ≤ r+s := by
  obtain ⟨q,u,Bq,Bu,E⟩ := balanced_digits (mul_nonneg hr (by omega)) (mul_nonneg hs (by omega)) ht
  obtain ⟨x,y,xy,X⟩ := two_weights hr Bu
  obtain ⟨z,w,zw,Z⟩ := two_weights hs Bq
  refine ⟨x,y,z,w,?_,by omega⟩
  calc
    _ = (x*r+y*(r+1)) + (2*(r*(r+1))+1)*(z*s+w*(s+1)) := by ring
    _ = t := by rw [xy,zw]; omega

end SignedWeights

namespace SignedWeights


end SignedWeights

namespace SignedWeights
open OMA.S_oeis_a383580

private theorem rising (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P (2*x+y+2) x < P (2*x+y+2) (x+1) := by
  apply sub_pos.mp
  have E : P (2*x+y+2) (x+1)-P (2*x+y+2) x =
      5+12*y+6*y^2+8*x+16*x*y+4*x*y^2+2*x^2+4*x^2*y := by unfold P; ring
  rw [E]; positivity

private theorem falling_center (x : ℤ) (hx : 0 ≤ x) :
    P (2*x+1) (x+1) < P (2*x+1) x := by
  apply sub_pos.mp
  have E : P (2*x+1) x - P (2*x+1) (x+1) = 1+4*x+2*x^2 := by unfold P;ring
  rw [E]; positivity

private theorem falling (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P (2*(x+1)+y) (x+1+y+1) < P (2*(x+1)+y) (x+1+y) := by
  apply sub_pos.mp
  have E : P (2*(x+1)+y) (x+1+y) - P (2*(x+1)+y) (x+1+y+1) =
     9+12*y+4*y^2+20*x+20*x*y+4*x*y^2+6*x^2+4*x^2*y := by unfold P;ring
  rw [E]; positivity

theorem rises_to_half {n m : ℕ} (h : m < n/2) : P n m < P n (m+1 : ℤ) := by
  have Y : 0 ≤ (n:ℤ)-2*(m:ℤ)-2 := by omega
  have L := rising (m:ℤ) ((n:ℤ)-2*(m:ℤ)-2) (by positivity) Y
  convert L using 1 <;> ring_nf

theorem falls_from_half {n m : ℕ} (h : n/2 ≤ m) (hm : m < n) :
    P n (m+1 : ℤ) < P n m := by
  by_cases eq : n=2*m+1
  · have E : (n:ℤ)=2*(m:ℤ)+1 := by exact_mod_cast eq
    rw [E]; exact falling_center _ (by positivity)
  · let x : ℤ := (n:ℤ)-m-1
    let y : ℤ := 2*(m:ℤ)-n
    have H := falling x y (by dsimp [x];omega) (by dsimp [y];omega)
    have N : 2*(x+1)+y=n := by dsimp [x,y];ring
    have M : x+1+y=m := by dsimp [x,y];ring
    rwa [N,M] at H

theorem peak_value {n m : ℕ} (hm : m<n) : P n m ≤ P n (n/2 : ℕ) := by
  by_cases small : m ≤ n/2
  · have up (i : ℕ) (mi : m ≤ i) (endp : i ≤ n/2) : P n m ≤ P n i := by
      induction i,mi using Nat.le_induction with
      | base => rfl
      | succ j _ ih =>
        have inc : P n j < P n (j+1 : ℕ) := by simpa using rises_to_half (n:=n) (m:=j) (by omega)
        exact (ih (by omega)).trans inc.le
    exact up _ small le_rfl
  · have large : n/2 ≤ m := by omega
    clear small
    induction m,large using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have dec : P n (j+1 : ℕ) < P n j := by simpa using falls_from_half (n:=n) (m:=j) hj (by omega)
      apply dec.le.trans
      exact ih (by omega)

theorem optimal_polynomial (n : ℕ) (hn : 0<n) :
    (Finset.range n).sup (fun m => (P n m).toNat) = (P n (n/2 : ℕ)).toNat := by
  apply Nat.le_antisymm
  · apply Finset.sup_le; intro m hm
    exact Int.toNat_le_toNat (peak_value (Finset.mem_range.mp hm))
  · apply Finset.le_sup (f:=fun m : ℕ => (P n m).toNat) (Finset.mem_range.mpr (by omega))

theorem even_peak (k : ℕ) : P (2*(k:ℤ)) k = 2*(k:ℤ)^4+6*(k:ℤ)^3+5*(k:ℤ)^2+2*k := by unfold P;ring
theorem odd_peak (k : ℕ) : P (2*(k:ℤ)+1) k = 2*(k:ℤ)^4+10*(k:ℤ)^3+17*(k:ℤ)^2+12*k+3 := by unfold P;ring

end SignedWeights

namespace SignedWeights
open OMA.S_oeis_a383580

private theorem reach_bounds (reached : List ℤ → ℕ → Finset ℤ) (capacity : ℕ → ℕ → ℕ)
    (empty : ∀ n, reached [] n = {0})
    (cons : ∀ i is n, reached (i::is) n = reached is n ∪ (Finset.range n).biUnion (fun j =>
      ((reached is j).image (fun v => (↑(n-j):ℤ)*i+v)) ∪
      ((reached is j).image (fun v => -(↑(n-j):ℤ)*i+v))))
    (zero : ∀ n, capacity 0 n=1)
    (succ : ∀ k n, capacity (k+1) n=capacity k n + 2*∑ j ∈ Finset.range n, capacity k j) :
    (∀ (i : ℤ) (is : List ℤ) (n : ℕ) (c v : ℤ),
      |c| ≤ n → v ∈ reached is (n-c.natAbs) → c*i+v ∈ reached (i::is) n) ∧
    (∀ (is : List ℤ) (n : ℕ), (reached is n).card ≤ capacity is.length n) := by
  have coefficient_mem (i : ℤ) (is : List ℤ) (n : ℕ) (c v : ℤ)
      (h : |c| ≤ n) (H : v ∈ reached is (n-c.natAbs)) : c*i+v ∈ reached (i::is) n := by
    have A : (c.natAbs:ℤ)=|c| := Int.natCast_natAbs _
    by_cases zero : c=0
    · subst c; simpa [cons,empty] using (Or.inl (by simpa using H) : v∈reached is n ∨ _)
    · rw [cons]; apply Finset.mem_union.mpr; right; apply Finset.mem_biUnion.mpr
      refine ⟨n-c.natAbs,Finset.mem_range.mpr (by omega),?_⟩
      have eq : (↑(n-(n-c.natAbs)):ℤ)=|c| := by omega
      apply Finset.mem_union.mpr
      rcases le_total 0 c with pos|neg
      · left; apply Finset.mem_image.mpr; exact ⟨v,H,by rw [eq,abs_of_nonneg pos]⟩
      · right; apply Finset.mem_image.mpr; exact ⟨v,H,by rw [eq,abs_of_nonpos neg,neg_neg]⟩

  have count_bound (is : List ℤ) (n : ℕ) : (reached is n).card ≤ capacity is.length n := by
    induction is generalizing n with
    | nil => simp [empty,zero]
    | cons i is ih =>
      simp only [cons,List.length_cons,succ]
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add (ih n)
      apply (Finset.card_biUnion_le).trans
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      apply (Finset.card_union_le _ _).trans
      rw [two_mul]
      exact Nat.add_le_add (Finset.card_image_le.trans (ih j)) (Finset.card_image_le.trans (ih j))

  exact ⟨coefficient_mem,count_bound⟩

private theorem interval_capacity (reached : List ℤ → ℕ → Finset ℤ) (capacity : ℕ → ℕ → ℕ)
    (empty : ∀ n, reached [] n = {0})
    (cons : ∀ i is n, reached (i::is) n = reached is n ∪ (Finset.range n).biUnion (fun j =>
      ((reached is j).image (fun v => (↑(n-j):ℤ)*i+v)) ∪
      ((reached is j).image (fun v => -(↑(n-j):ℤ)*i+v))))
    (zero : ∀ n, capacity 0 n=1)
    (succ : ∀ k n, capacity (k+1) n=capacity k n + 2*∑ j ∈ Finset.range n, capacity k j) {N T : ℕ} (mem : T ∈ S N) :
    2*T+1 ≤ capacity 4 N := by
  obtain ⟨coefficient_mem,count_bound⟩ := reach_bounds reached capacity empty cons zero succ
  have quad_mem {n : ℕ} {i j k l x y z w : ℤ} (H : |x|+|y|+|z|+|w| ≤ n) :
      x*i+y*j+z*k+w*l ∈ reached [i,j,k,l] n := by
    have X := Int.natCast_natAbs x
    have Y := Int.natCast_natAbs y
    have Z := Int.natCast_natAbs z
    have W := Int.natCast_natAbs w
    have xx := abs_nonneg x
    have yy := abs_nonneg y
    have zz := abs_nonneg z
    have ww := abs_nonneg w
    rw [show x*i+y*j+z*k+w*l=x*i+(y*j+(z*k+(w*l+0))) by ring]
    apply coefficient_mem _ _ _ _ _ (by omega)
    apply coefficient_mem _ _ _ _ _ (by omega)
    apply coefficient_mem _ _ _ _ _ (by omega)
    apply coefficient_mem _ _ _ _ _ (by omega)
    simp [empty]

  have member_capacity {n t : ℕ} (ht : t ∈ S n) : 2*t+1 ≤ capacity 4 n := by
    obtain ⟨i,j,k,l,H⟩ := ht
    let J := Finset.Icc (-(t:ℤ)) (t:ℤ)
    have subset : J ⊆ reached [i,j,k,l] n := by
      intro u hu
      obtain ⟨low,high⟩ := Finset.mem_Icc.mp hu
      have A : (u.natAbs:ℤ)=|u| := Int.natCast_natAbs _
      have ab : |u| ≤ (t:ℤ) := abs_le.mpr ⟨low,high⟩
      have B : u.natAbs ≤ t := by omega
      obtain ⟨x,y,z,w,E,L⟩ := H u.natAbs B
      rcases le_total 0 u with pos|neg
      · rw [abs_of_nonneg pos] at A
        rw [A] at E
        exact E ▸ quad_mem L
      · rw [abs_of_nonpos neg] at A
        have eu : (-x)*i+(-y)*j+(-z)*k+(-w)*l=u := by rw [A] at E;linear_combination -E
        rw [←eu]
        apply quad_mem; simpa using L
    have bound := (Finset.card_le_card subset).trans (count_bound [i,j,k,l] n)
    have C : J.card=2*t+1 := by dsimp [J];rw [Int.card_Icc]; omega
    simpa only [C,List.length_cons,List.length_nil] using bound
  exact member_capacity mem

private theorem volume_polynomial (capacity : ℕ → ℕ → ℕ)
    (zero : ∀ n, capacity 0 n=1)
    (succ : ∀ k n, capacity (k+1) n=capacity k n + 2*∑ j ∈ Finset.range n, capacity k j)
    (N : ℕ) : 3*capacity 3 N = 4*N^3+6*N^2+8*N+3 ∧
      3*capacity 4 N = 2*N^4+4*N^3+10*N^2+8*N+3 := by
  have cap_step (k n : ℕ) : capacity (k+1) (n+1) + capacity k n =
      capacity (k+1) n + capacity k (n+1) + 2*capacity k n := by
    simp only [succ,Finset.sum_range_succ]; omega

  have ball_one (n : ℕ) : capacity 1 n = 2*n+1 := by
    simp [succ,zero,Nat.add_comm]

  have ball_two (n : ℕ) : capacity 2 n = 2*n^2+2*n+1 := by
    induction n with
    | zero => norm_num [succ,zero]
    | succ n ih =>
      have H := cap_step 1 n
      simp only [ball_one,Nat.reduceAdd] at H
      rw [ih] at H; nlinarith

  have ball_three (n : ℕ) : 3*capacity 3 n = 4*n^3+6*n^2+8*n+3 := by
    induction n with
    | zero => norm_num [succ,zero]
    | succ n ih =>
      have H := cap_step 2 n
      simp only [ball_two,Nat.reduceAdd] at H; nlinarith

  have ball_four (n : ℕ) : 3*capacity 4 n = 2*n^4+4*n^3+10*n^2+8*n+3 := by
    induction n with
    | zero => norm_num [succ,zero]
    | succ n ih =>
      have H := cap_step 3 n
      norm_num only at H
      have L := ball_three n
      have R := ball_three (n+1)
      nlinarith

  exact ⟨ball_three N,ball_four N⟩

/-- Counting the signed coefficient vectors bounds every covered interval. -/
theorem interval_volume {N T : ℕ} (mem : T ∈ S N) :
    3*T ≤ N^4+2*N^3+5*N^2+4*N := by
  let reached : List ℤ → ℕ → Finset ℤ := List.rec
    (motive := fun _ => ℕ → Finset ℤ) (fun _ => {0}) (fun i _ f n =>
      f n ∪ (Finset.range n).biUnion (fun j =>
        ((f j).image (fun v => (↑(n-j):ℤ)*i+v)) ∪
        ((f j).image (fun v => -(↑(n-j):ℤ)*i+v))))
  let capacity : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f n => f n + 2*∑ j ∈ Finset.range n, f j)
  have H := interval_capacity reached capacity (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) mem
  have K := (volume_polynomial capacity (fun _ => rfl) (fun _ _ => rfl) N).2
  omega

/-- A consecutive interval of residues requires at least that many different
three-weight sums after the fourth coefficient disappears modulo its weight. -/
private theorem interval_residues (reached : List ℤ → ℕ → Finset ℤ) (capacity : ℕ → ℕ → ℕ)
    (empty : ∀ n, reached [] n = {0})
    (cons : ∀ i is n, reached (i::is) n = reached is n ∪ (Finset.range n).biUnion (fun j =>
      ((reached is j).image (fun v => (↑(n-j):ℤ)*i+v)) ∪
      ((reached is j).image (fun v => -(↑(n-j):ℤ)*i+v))))
    (zero : ∀ n, capacity 0 n=1)
    (succ : ∀ k n, capacity (k+1) n=capacity k n + 2*∑ j ∈ Finset.range n, capacity k j)
    {n t : ℕ} {i j k l : ℤ}
    (hit : ∀ m : ℕ, m ≤ t → ∃ x y z w : ℤ,
      x*i+y*j+z*k+w*l=m ∧ |x|+|y|+|z|+|w| ≤ n) :
    min (2*t+1) l.natAbs ≤ capacity 3 n := by
  obtain ⟨coefficient_mem,count_bound⟩ := reach_bounds reached capacity empty cons zero succ
  have triple {x y z : ℤ} (L : |x|+|y|+|z| ≤ n) :
      x*i+y*j+z*k ∈ reached [i,j,k] n := by
    have X := Int.natCast_natAbs x
    have Y := Int.natCast_natAbs y
    have Z := Int.natCast_natAbs z
    have xx := abs_nonneg x
    have yy := abs_nonneg y
    have zz := abs_nonneg z
    rw [show x*i+y*j+z*k=x*i+(y*j+(z*k+0)) by ring]
    apply coefficient_mem _ _ _ _ _ (by omega)
    apply coefficient_mem _ _ _ _ _ (by omega)
    apply coefficient_mem _ _ _ _ _ (by omega)
    simp [empty]
  have signed {v : ℤ} (sz : |v| ≤ t) : ∃ x y z w : ℤ,
      x*i+y*j+z*k+w*l=v ∧ |x|+|y|+|z|+|w| ≤ n := by
    have A := Int.natCast_natAbs v
    obtain ⟨x,y,z,w,E,L⟩ := hit v.natAbs (by omega)
    rcases le_total 0 v with P|N
    · rw [abs_of_nonneg P] at A
      exact ⟨x,y,z,w,A ▸ E,L⟩
    · rw [abs_of_nonpos N] at A
      refine ⟨-x,-y,-z,-w,?_,by simpa using L⟩
      rw [A] at E
      linear_combination -E
  let u := min (2*t+1) l.natAbs
  let J := Finset.Ico (0:ℤ) (u:ℤ)
  let f := fun v : ℤ => (v+(t:ℤ)) % |l|
  have cover : J ⊆ (reached [i,j,k] n).image f := by
    intro q hq
    obtain ⟨pos,top⟩ := Finset.mem_Ico.mp hq
    have lo : (u:ℤ) ≤ 2*(t:ℤ)+1 := by exact_mod_cast (min_le_left (2*t+1) l.natAbs)
    have hi : (u:ℤ) ≤ |l| := by
      rw [← Int.natCast_natAbs];exact_mod_cast min_le_right (2*t+1) l.natAbs
    obtain ⟨x,y,z,w,E,L⟩ := signed (v:=q-t) (abs_le.mpr ⟨by omega,by omega⟩)
    refine Finset.mem_image.mpr ⟨x*i+y*j+z*k,triple (by have := abs_nonneg w;omega),?_⟩
    have mod : (x*i+y*j+z*k+(t:ℤ)) ≡ q [ZMOD l] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨w,by linear_combination -E⟩
    change (x*i+y*j+z*k+(t:ℤ)) % l = q % l at mod
    change (x*i+y*j+z*k+(t:ℤ)) % |l| = q
    calc
      _ = q % |l| := by simpa only [Int.emod_abs] using mod
      _ = _ := Int.emod_eq_of_lt pos (by omega)
  have C := (Finset.card_le_card cover).trans (Finset.card_image_le.trans (count_bound [i,j,k] n))
  change u ≤ capacity 3 n
  simpa [J,Int.card_Ico] using C

/-- For any four weights covering the interval through t, deleting the
last weight gives a cubic upper bound on the number of consecutive residues. -/
theorem residue_bound {n t : ℕ} {i j k l : ℤ}
    (hit : ∀ m : ℕ, m ≤ t → ∃ x y z w : ℤ,
      x*i+y*j+z*k+w*l=m ∧ |x|+|y|+|z|+|w| ≤ n) :
    3*min (2*t+1) l.natAbs ≤ 4*n^3+6*n^2+8*n+3 := by
  let reached : List ℤ → ℕ → Finset ℤ := List.rec
    (motive := fun _ => ℕ → Finset ℤ) (fun _ => {0}) (fun i _ f n =>
      f n ∪ (Finset.range n).biUnion (fun j =>
        ((f j).image (fun v => (↑(n-j):ℤ)*i+v)) ∪
        ((f j).image (fun v => -(↑(n-j):ℤ)*i+v))))
  let capacity : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f n => f n + 2*∑ j ∈ Finset.range n, f j)
  have H := interval_residues reached capacity (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) hit
  have K := (volume_polynomial capacity (fun _ => rfl) (fun _ _ => rfl) n).1
  omega

/-- Counts residues of an arbitrary list of generators after identifying
weights modulo q. Paying for the discarded multiple of q is unnecessary. -/
private theorem projected_interval (reached : List ℤ → ℕ → Finset ℤ) (capacity : ℕ → ℕ → ℕ)
    (empty : ∀ n, reached [] n = {0})
    (cons : ∀ i is n, reached (i::is) n = reached is n ∪ (Finset.range n).biUnion (fun j =>
      ((reached is j).image (fun v => (↑(n-j):ℤ)*i+v)) ∪
      ((reached is j).image (fun v => -(↑(n-j):ℤ)*i+v))))
    (zero : ∀ n, capacity 0 n=1)
    (succ : ∀ k n, capacity (k+1) n=capacity k n + 2*∑ j ∈ Finset.range n, capacity k j)
    {k n t : ℕ} (q : ℤ) (u : Fin k → ℤ)
    (hit : ∀ m : ℕ, m≤t → ∃ v : Fin k → ℤ,
      (∑ i, v i*u i) ≡ (m:ℤ) [ZMOD q] ∧ (∑ i, |v i|) ≤ n) :
    min (2*t+1) q.natAbs ≤ capacity k n := by
  classical
  obtain ⟨coef,count⟩ := reach_bounds reached capacity empty cons zero succ
  have mem {k n : ℕ} (a v : Fin k → ℤ) (h : (∑ i, |v i|) ≤ n) :
      ∑ i, v i*a i ∈ reached (List.ofFn a) n := by
    induction k generalizing n with
    | zero => simp [empty]
    | succ k ih =>
      rw [Fin.sum_univ_succ,List.ofFn_succ]
      rw [Fin.sum_univ_succ] at h
      have nonneg : 0 ≤ ∑ i : Fin k, |v i.succ| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have c := Int.natCast_natAbs (v 0)
      apply coef _ _ _ _ _ (by omega)
      exact ih _ _ (by omega)
  have signed (z : ℤ) (h : |z| ≤ t) : ∃ v : Fin k → ℤ,
      (∑ i, v i*u i) ≡ z [ZMOD q] ∧ (∑ i, |v i|) ≤ n := by
    have az := Int.natCast_natAbs z
    obtain ⟨v,H,cost⟩ := hit z.natAbs (by omega)
    by_cases hz : 0≤z
    · rw [abs_of_nonneg hz] at az
      exact ⟨v,az ▸ H,cost⟩
    · rw [abs_of_nonpos (by omega : z≤0)] at az
      refine ⟨fun i => -v i,?_,by simpa using cost⟩
      simpa only [neg_mul,Finset.sum_neg_distrib,az,neg_neg] using H.neg
  let a := min (2*t+1) q.natAbs
  let I := Finset.Ico (0:ℤ) (a:ℤ)
  let f := fun b : ℤ => (b+(t:ℤ)) % |q|
  have subset : I ⊆ (reached (List.ofFn u) n).image f := by
    intro z hz
    obtain ⟨lo,top⟩ := Finset.mem_Ico.mp hz
    have left : (a:ℤ)≤2*(t:ℤ)+1 := by exact_mod_cast min_le_left (2*t+1) q.natAbs
    have right : (a:ℤ)≤|q| := by rw [←Int.natCast_natAbs];exact_mod_cast min_le_right (2*t+1) q.natAbs
    obtain ⟨v,H,cost⟩ := signed (z-t) (abs_le.mpr ⟨by omega,by omega⟩)
    refine Finset.mem_image.mpr ⟨_,mem u v cost,?_⟩
    have E := H.add_right (t:ℤ)
    dsimp only [f]
    rw [sub_add_cancel] at E
    change ((∑ i, v i*u i)+(t:ℤ)) % q = z % q at E
    calc
      _ = z % |q| := by simpa only [Int.emod_abs] using E
      _ = _ := Int.emod_eq_of_lt lo (by omega)
  have C := (Finset.card_le_card subset).trans (Finset.card_image_le.trans (count (List.ofFn u) n))
  change a ≤ capacity k n
  simpa [I,Int.card_Ico] using C

/-- The cubic, quadratic and linear obstructions for at most three modular generators. -/
theorem projected_bounds {n t : ℕ} {q : ℤ} :
    ∀ k≤3, ∀ u : Fin k → ℤ,
    (∀ m : ℕ, m≤t → ∃ v : Fin k → ℤ,
      (∑ i, v i*u i) ≡ (m:ℤ) [ZMOD q] ∧ (∑ i, |v i|) ≤ n) →
    min (2*t+1) q.natAbs ≤
      if k=0 then 1 else if k=1 then 2*n+1 else if k=2 then 2*n^2+2*n+1
      else (4*n^3+6*n^2+8*n+3)/3 := by
  intro k hk u hit
  let reached : List ℤ → ℕ → Finset ℤ := List.rec
    (motive := fun _ => ℕ → Finset ℤ) (fun _ => {0}) (fun i _ f n =>
      f n ∪ (Finset.range n).biUnion (fun j =>
        ((f j).image (fun v => (↑(n-j):ℤ)*i+v)) ∪
        ((f j).image (fun v => -(↑(n-j):ℤ)*i+v))))
  let capacity : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f n => f n + 2*∑ j ∈ Finset.range n, f j)
  have z (m) : capacity 0 m=1 := rfl
  have s (k m) : capacity (k+1) m=capacity k m+2*∑ j ∈ Finset.range m,capacity k j := rfl
  have bound := projected_interval reached capacity (fun _ => rfl) (fun _ _ _ => rfl) z s q u hit
  have one (m) : capacity 1 m=2*m+1 := by simp [s,z,Nat.add_comm]
  have two (m) : capacity 2 m=2*m^2+2*m+1 := by
    induction m with
    | zero => norm_num [s,z]
    | succ m ih =>
      have step : capacity 2 (m+1)+capacity 1 m=capacity 2 m+capacity 1 (m+1)+2*capacity 1 m := by
        rw [show 2=1+1 by decide,s 1 (m+1),s 1 m,Finset.sum_range_succ];omega
      rw [ih,one,one] at step;nlinarith
  have three := (volume_polynomial capacity z s n).1
  interval_cases k
  · exact bound.trans_eq (z n)
  · exact bound.trans_eq (one n)
  · exact bound.trans_eq (two n)
  · change min (2*t+1) q.natAbs ≤ (4*n^3+6*n^2+8*n+3)/3
    omega


/-- A length-n representation descends through any signed identification
of the original four generators. Each row of A can retain a signed
generator or delete it, since its integer one-norm is at most one. -/
theorem generator_projection {n t k : ℕ} (hk : k≤3) (q : ℤ)
    (w : Fin 4 → ℤ) (u : Fin k → ℤ) (A : Fin 4 → Fin k → ℤ)
    (row : ∀ i, (∑ j, |A i j|)≤1)
    (respect : ∀ i, (∑ j, A i j * u j) ≡ w i [ZMOD q])
    (hit : ∀ m : ℕ, m≤t → ∃ x : Fin 4 → ℤ, (∑ i,x i*w i) = m ∧ (∑ i,|x i|)≤n) :
    min (2*t+1) q.natAbs ≤
      if k=0 then 1 else if k=1 then 2*n+1 else if k=2 then 2*n^2+2*n+1
      else (4*n^3+6*n^2+8*n+3)/3 := by
  apply projected_bounds k hk u
  intro m hm
  obtain ⟨x,eq,cost⟩ := hit m hm
  refine ⟨fun j => ∑ i,x i*A i j,?_,?_⟩
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm,←eq]
    apply Int.ModEq.sum
    intro i _
    simpa only [Finset.mul_sum,mul_assoc] using (respect i).mul_left (x i)
  · calc
      _ ≤ ∑ j, ∑ i, |x i*A i j| := Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |x i| * ∑ j, |A i j| := by rw [Finset.sum_comm];simp only [abs_mul,Finset.mul_sum]
      _ ≤ ∑ i, |x i| := Finset.sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_left (row i) (abs_nonneg (x i))
      _ ≤ _ := cost

/-- Modulo the sum of the two largest weights their coefficients can be
combined by subtraction. Their sum obeys the same bound that previously
applied to one weight. -/
theorem pair_sum_bound {n t : ℕ} {a b c d : ℤ}
    (hit : ∀ m : ℕ, m≤t → ∃ x y z w : ℤ,
      x*a+y*b+z*c+w*d=m ∧ |x|+|y|+|z|+|w|≤n) :
    min (2*t+1) (c+d).natAbs ≤ (4*n^3+6*n^2+8*n+3)/3 := by
  have h := projected_bounds (n:=n) (t:=t) (q:=c+d) 3 (by decide) ![a,b,c]
  apply h
  intro m hm
  obtain ⟨x,y,z,w,E,L⟩ := hit m hm
  refine ⟨![x,y,z-w],?_,?_⟩
  · simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    change x*a+y*b+(z-w)*c ≡ (m:ℤ) [ZMOD c+d]
    apply Int.modEq_iff_dvd.mpr
    exact ⟨w,by linear_combination -E⟩
  · simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    change |x|+|y|+|z-w| ≤ n
    have Z := abs_sub_le z 0 w
    simp at Z
    omega

/-- Pairing both ends separately gives a quadratic obstruction modulo every
common divisor of the pair sums. -/
theorem two_pair_modulus {n t : ℕ} {a b c d q : ℤ} (ab : q ∣ a+b) (cd : q ∣ c+d)
    (hit : ∀ m : ℕ, m≤t → ∃ x y z w : ℤ,
      x*a+y*b+z*c+w*d=m ∧ |x|+|y|+|z|+|w|≤n) :
    min (2*t+1) q.natAbs ≤ 2*n^2+2*n+1 := by
  have h := projected_bounds (n:=n) (t:=t) (q:=q) 2 (by decide) ![a,c]
  apply h
  intro m hm
  obtain ⟨x,y,z,w,E,L⟩ := hit m hm
  refine ⟨![x-y,z-w],?_,?_⟩
  · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨e,ea⟩ := ab
    obtain ⟨f,ec⟩ := cd
    exact ⟨y*e+w*f,by linear_combination -E+y*ea+w*ec⟩
  · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    have X := abs_sub_le x 0 y
    have Z := abs_sub_le z 0 w
    simp at X Z
    omega


/-- Negating a weight and permuting weights preserve signed coverage. -/
private theorem sort_weights {n t : ℕ} (mem : t ∈ S n) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
      ∀ m : ℕ, m ≤ t → ∃ x y z w : ℤ,
        x*a+y*b+z*c+w*d=m ∧ |x|+|y|+|z|+|w| ≤ n := by
  obtain ⟨i,j,k,l,H⟩ := mem
  let v : Fin 4 → ℤ := ![i,j,k,l]
  let A : Fin 4 → ℕ := fun p => (v p).natAbs
  let e := Tuple.sort A
  have mono : Monotone (A ∘ e) := Tuple.monotone_sort A
  refine ⟨A (e 0),A (e 1),A (e 2),A (e 3),mono (by decide : (0:Fin 4)≤1),
    mono (by decide : (1:Fin 4)≤2),mono (by decide : (2:Fin 4)≤3),?_⟩
  intro m hm
  obtain ⟨x,y,z,w,eq,len⟩ := H m hm
  let f : Fin 4 → ℤ := ![x,y,z,w]
  let g := fun p => if 0≤v p then f p else -f p
  have sign (p : Fin 4) : g p * (A p:ℤ)=f p*v p := by
    dsimp [A,g];rw [Int.natCast_natAbs]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (by omega : v p<0)];ring
  have lenG (p : Fin 4) : |g p|=|f p| := by dsimp [g];split_ifs <;> simp
  have sum : (∑ p : Fin 4, g (e p) * (A (e p):ℤ))=m := calc
    _ = ∑ p : Fin 4, g p * (A p:ℤ) := Equiv.sum_comp e (fun p => g p*(A p:ℤ))
    _ = ∑ p : Fin 4, f p*v p := Finset.sum_congr rfl (fun p _ => sign p)
    _ = _ := by simpa [Fin.sum_univ_four,f,v,add_assoc] using eq
  have cost : (∑ p : Fin 4, |g (e p)|) ≤ n := calc
    _ = ∑ p : Fin 4, |g p| := Equiv.sum_comp e (fun p => |g p|)
    _ = ∑ p : Fin 4, |f p| := Finset.sum_congr rfl (fun p _ => lenG p)
    _ ≤ _ := by simpa [Fin.sum_univ_four,f,add_assoc] using len
  exact ⟨g (e 0),g (e 1),g (e 2),g (e 3),
    by simpa only [Fin.sum_univ_four,add_assoc] using sum,
    by simpa only [Fin.sum_univ_four,add_assoc] using cost⟩

/-- The interval supplied by the construction is longer than the number
of all signed three-coordinate vectors. -/
theorem peak_exceeds_three_volume (n : ℕ) (hn : 3<n) :
    4*n^3+6*n^2+8*n+3 < 3*(2*(P n (n/2:ℕ)).toNat+1) := by
  let k := n/2
  have K : 2 ≤ k := by dsimp [k];omega
  have H : n=2*k ∨ n=2*k+1 := by dsimp [k];omega
  rcases H with e|e
  · have form : P n k=2*(k:ℤ)^4+6*(k:ℤ)^3+5*(k:ℤ)^2+2*k := by
      rw [e];push_cast;exact even_peak _
    change _ < 3*(2*(P n k).toNat+1)
    rw [form];norm_cast
    rw [e]
    nlinarith [Nat.pow_le_pow_left K 2,Nat.mul_le_mul_left k (Nat.pow_le_pow_left K 2)]
  · have form : P n k=2*(k:ℤ)^4+10*(k:ℤ)^3+17*(k:ℤ)^2+12*k+3 := by
      rw [e];push_cast;exact odd_peak _
    change _ < 3*(2*(P n k).toNat+1)
    rw [form];norm_cast
    rw [e]
    nlinarith [Nat.pow_le_pow_left K 2,Nat.mul_le_mul_left k (Nat.pow_le_pow_left K 2)]

/-- Every interval as long as the predicted one has witnesses inside this
finite sorted cubic search region. The reverse implication forgets the bounds. -/
theorem finite_weight_test {n t : ℕ} (hn : 3<n) (large : (P n (n/2:ℕ)).toNat ≤ t) :
    let V := (4*n^3+6*n^2+8*n+3)/3
    let coeff := Finset.Icc (-(n:ℤ)) (n:ℤ)
    t ∈ S n ↔ ∃ a ∈ Finset.range (V+1), ∃ b ∈ Finset.Icc a V,
      ∃ c ∈ Finset.Icc b V, ∃ d ∈ Finset.Icc c V,
      ∀ m ∈ Finset.range (t+1), ∃ x ∈ coeff, ∃ y ∈ coeff, ∃ z ∈ coeff, ∃ w ∈ coeff,
        x*(a:ℤ)+y*(b:ℤ)+z*(c:ℤ)+w*(d:ℤ)=m ∧ |x|+|y|+|z|+|w| ≤ n := by
  let V := (4*n^3+6*n^2+8*n+3)/3
  constructor
  · intro mem
    obtain ⟨a,b,c,d,ab,bc,cd,H⟩ := sort_weights mem
    have R := residue_bound H
    have Q := peak_exceeds_three_volume n hn
    have cap : d ≤ V := by
      rw [Int.natAbs_natCast] at R
      dsimp [V];omega
    refine ⟨a,Finset.mem_range.mpr (by omega),b,Finset.mem_Icc.mpr ⟨ab,by omega⟩,
      c,Finset.mem_Icc.mpr ⟨bc,by omega⟩,d,Finset.mem_Icc.mpr ⟨cd,cap⟩,?_⟩
    intro m h
    obtain ⟨x,y,z,w,E,L⟩ := H m (by have := Finset.mem_range.mp h;omega)
    have X := abs_nonneg x
    have Y := abs_nonneg y
    have Z := abs_nonneg z
    have W := abs_nonneg w
    have bounds {v : ℤ} (h : |v| ≤ n) : v ∈ Finset.Icc (-(n:ℤ)) (n:ℤ) :=
      Finset.mem_Icc.mpr (abs_le.mp h)
    exact ⟨x,bounds (by omega),y,bounds (by omega),z,bounds (by omega),w,bounds (by omega),E,L⟩
  · rintro ⟨a,_,b,_,c,_,d,_,H⟩
    refine ⟨a,b,c,d,?_⟩
    intro m hm
    obtain ⟨x,_,y,_,z,_,w,_,E,L⟩ := H m (Finset.mem_range.mpr (by omega))
    exact ⟨x,y,z,w,E,L⟩

theorem bounded (n : ℕ) : BddAbove (S n) := by
  refine ⟨n^4+2*n^3+5*n^2+4*n,fun m h => ?_⟩
  have L := interval_volume h
  omega

theorem attained (n : ℕ) : a n ∈ S n := by
  apply Nat.sSup_mem _ (bounded n)
  refine ⟨0,0,0,0,0,?_⟩
  intro m hm; use 0,0,0,0; simp_all

/-- Counting the radius-n four-dimensional integer ball bounds every choice
of four weights. Both signs of every represented integer must fit. -/
theorem universal_upper (n : ℕ) :
    3*a n ≤ n^4+2*n^3+5*n^2+4*n := interval_volume (attained n)

theorem member_lower (r s : ℕ) : (r*(r+1)+(2*(r*(r+1))+1)*(s*(s+1))) ∈ S (r+s) := by
  let q : ℤ := 2*((r:ℤ)*(r+1))+1
  refine ⟨r,(r:ℤ)+1,q*s,q*((s:ℤ)+1),?_⟩
  intro m hm
  have h : |(m:ℤ)| ≤ (r:ℤ)*(r+1)+(2*((r:ℤ)*(r+1))+1)*((s:ℤ)*(s+1)) := by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hm
  obtain ⟨x,y,z,w,E,L⟩ := four_weights (r:=(r:ℤ)) (s:=(s:ℤ)) (by positivity) (by positivity) h
  exact ⟨x,y,z,w,E,by exact_mod_cast L⟩

theorem construction (r s : ℕ) : (r*(r+1)+(2*(r*(r+1))+1)*(s*(s+1))) ≤ a (r+s) := le_csSup (bounded _) (member_lower r s)

theorem exact_deficit (r s : ℕ) : P ((r:ℤ)+s) s =
    ((r*(r+1)+(2*(r*(r+1))+1)*(s*(s+1))) : ℤ)+(r:ℤ)^2*(2*s+1) := by unfold P;ring

end SignedWeights

namespace SignedWeights
open OMA.S_oeis_a383580

theorem quartic_lower (n : ℕ) : n^4 ≤ 8*a n := by
  have B := construction (n-n/2) (n/2)
  rw [show n-n/2+n/2=n by omega] at B
  apply le_trans _ (Nat.mul_le_mul_left 8 B)
  let k := n/2
  have E : n=2*k ∨ n=2*k+1 := by dsimp [k];omega
  rcases E with e|e
  · rw [e,show 2*k/2=k by omega,show 2*k-k=k by omega]
    nlinarith only [Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]
  · rw [e,show (2*k+1)/2=k by omega,show 2*k+1-k=k+1 by omega]
    nlinarith only [Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]

/-- The explicit construction covers the predicted number up to an additive
error of at most a quarter of (n+1)^3. -/
theorem predicted_gap (n : ℕ) (hn : 0 < n) :
    4*((Finset.range n).sup fun m => (P n m).toNat) ≤ 4*a n+(n+1)^3 := by
  let r := n-n/2
  let s := n/2
  have e : r+s=n := by dsimp [r,s]; omega
  have D := exact_deficit r s
  have L := construction r s
  rw [e] at L
  have E : (r:ℤ)+s=n := by exact_mod_cast e
  rw [E] at D
  have NatD : (P n s).toNat = (r*(r+1)+(2*(r*(r+1))+1)*(s*(s+1)))+r^2*(2*s+1) := by
    rw [D];norm_cast
  have b1 : 2*r≤n+1 := by dsimp [r]; omega
  have b2 : 2*s+1≤n+1 := by dsimp [s];omega
  have sq := Nat.pow_le_pow_left b1 2
  have B := Nat.mul_le_mul sq b2
  rw [optimal_polynomial n hn]
  change 4*(P n s).toNat ≤ _
  rw [NatD]
  nlinarith

/-- A finite-n relative bound. The ratio of the claimed range to the actual
range has upper limit at most 1. -/
theorem relative_bound (n : ℕ) (hn : 0 < n) :
    n*((Finset.range n).sup fun m => (P n m).toNat) ≤ (n+16)*a n := by
  let p := (Finset.range n).sup fun m => (P n m).toNat
  have G := predicted_gap n hn
  change 4*p ≤ _ at G
  have H := Nat.pow_le_pow_left (show n+1≤2*n by omega) 3
  have K : 4*p ≤ 4*a n+8*n^3 := by nlinarith
  have T := Nat.mul_le_mul_left n K
  have low := quartic_lower n
  change n*p ≤ _
  nlinarith

end SignedWeights

namespace SignedWeights
/-- Advancing by one keeps the signed low digit in its radius-r diamond.
A boundary crossing changes the quotient by one in either direction. -/
private theorem advance_unit {r x y : ℤ} (_R : 0 ≤ r) (cost : |x|+|y| ≤ r) :
    ∃ X Y q : ℤ, |X|+|Y| ≤ r ∧
      x+1+(2*r+1)*y = X+(2*r+1)*Y+(2*r*(r+1)+1)*q := by
  by_cases stay : |x+1|+|y| ≤ r
  · exact ⟨x+1,y,0,stay,by ring⟩
  have X : 0 ≤ x := by
    by_contra! ne
    rw [abs_of_nonpos (by omega : x+1 ≤ 0)] at stay
    rw [abs_of_nonpos ne.le] at cost;omega
  rcases le_or_gt 0 y with Y|Y
  · rw [abs_of_nonneg X,abs_of_nonneg Y] at cost
    rw [abs_of_nonneg (by omega : 0 ≤ x+1),abs_of_nonneg Y] at stay
    refine ⟨x-r,y-r,1,?_,by ring⟩
    rw [abs_of_nonpos (by omega : x-r ≤ 0),abs_of_nonpos (by omega : y-r ≤ 0)];omega
  · rw [abs_of_nonneg X,abs_of_nonpos Y.le] at cost
    rw [abs_of_nonneg (by omega : 0 ≤ x+1),abs_of_nonpos Y.le] at stay
    refine ⟨x+1-r,y+r+1,-1,?_,by ring⟩
    rw [abs_of_nonpos (by omega : x+1-r ≤ 0),abs_of_nonneg (by omega : 0 ≤ y+r+1)];omega

private theorem initial_digit (r : ℤ) (R : 0 ≤ r) (t : ℕ) :
    ∃ x y w : ℤ, |x|+|y| ≤ r ∧ (t:ℤ)=x+(2*r+1)*y+(2*r*(r+1)+1)*w := by
  induction t with
  | zero => exact ⟨0,0,0,by simpa using R,by simp⟩
  | succ t ih =>
    obtain ⟨x,y,w,L,E⟩ := ih
    obtain ⟨X,Y,q,small,H⟩ := advance_unit R L
    refine ⟨X,Y,w+q,small,?_⟩
    push_cast
    linarith only [E,H,show (2*r*(r+1)+1)*(w+q)=(2*r*(r+1)+1)*w+(2*r*(r+1)+1)*q by ring]

/-- At the upper boundary a step in the second low coordinate wraps by
exactly one full modulus. -/
private theorem wrap_up {r x y : ℤ} (_R : 0 ≤ r) (cost : |x|+|y| ≤ r)
    (outside : r < |x|+|y+1|) :
    ∃ X Y : ℤ, |X|+|Y| ≤ r ∧
      x+(2*r+1)*(y+1)=X+(2*r+1)*Y+(2*r*(r+1)+1) := by
  have Y : 0 ≤ y := by
    by_contra! ne
    rw [abs_of_nonpos (by omega : y+1 ≤ 0)] at outside
    rw [abs_of_nonpos ne.le] at cost;omega
  rw [abs_of_nonneg Y] at cost
  rw [abs_of_nonneg (by omega : 0 ≤ y+1)] at outside
  rcases le_or_gt x 0 with X|X
  · rw [abs_of_nonpos X] at cost outside
    refine ⟨x+r,y-r,?_,by ring⟩
    rw [abs_of_nonneg (by omega : 0 ≤ x+r),abs_of_nonpos (by omega : y-r ≤ 0)];omega
  · rw [abs_of_nonneg X.le] at cost outside
    refine ⟨x-r-1,y+1-r,?_,by ring⟩
    rw [abs_of_nonpos (by omega : x-r-1 ≤ 0),abs_of_nonpos (by omega : y+1-r ≤ 0)];omega

/-- A boundary digit in the lower half can be lifted by one modulus at
the cost of a single extra use. -/
private theorem lift_bottom {r x y : ℤ} (edge : |x|+|y|=r) (Y : y<0) :
    ∃ X Y : ℤ, |X|+|Y| ≤ r+1 ∧
      X+(2*r+1)*Y=x+(2*r+1)*y+(2*r*(r+1)+1) := by
  rw [abs_of_nonpos Y.le] at edge
  rcases le_or_gt 0 x with X|X
  · rw [abs_of_nonneg X] at edge
    refine ⟨x-r,y+r+1,?_,by ring⟩
    rw [abs_of_nonpos (by omega : x-r ≤ 0),abs_of_nonneg (by omega : 0 ≤ y+r+1)];omega
  · rw [abs_of_nonpos X.le] at edge
    refine ⟨x+r+1,y+r,?_,by ring⟩
    rw [abs_of_nonneg (by omega : 0 ≤ x+r+1),abs_of_nonneg (by omega : 0 ≤ y+r)];omega

private theorem lower_top {r x y : ℤ} (edge : |x|+|y|=r) (Y : 0<y) :
    ∃ X Y : ℤ, |X|+|Y| ≤ r+1 ∧
      X+(2*r+1)*Y=x+(2*r+1)*y-(2*r*(r+1)+1) := by
  obtain ⟨u,v,L,E⟩ := lift_bottom (x:=-x) (y:=-y) (by simpa) (by omega)
  exact ⟨-u,-v,by simpa using L,by linarith only [E]⟩
end SignedWeights

namespace SignedWeights

/-- Barbanell's proposed quadruple covers its full proposed interval.
The low digits move in a diamond of radius r. Consecutive layers of high
digits overlap after a one-modulus correction at the lower or upper edge. -/
theorem proposed_weights_cover (r m : ℤ) (hr : 1 ≤ r) (hm : 0 ≤ m) (t : ℕ) :
    let d := 2*r+1
    let b := 2*r*(r+1)+1
    let c := (m+1)*b-d
    (t:ℤ) ≤ m*(c+b)+r*d →
    ∃ x y z w : ℤ, x+d*y+c*z+(c+b)*w=t ∧ |x|+|y|+|z|+|w| ≤ r+m := by
  dsimp only
  intro limit
  let d := 2*r+1
  let b := 2*r*(r+1)+1
  let c := (m+1)*b-d
  let n := r+m
  let Rep := fun (h w x y : ℤ) => (t:ℤ)=x+d*y+c*h+b*w
  change (t:ℤ) ≤ m*(c+b)+r*d at limit
  change ∃ x y z w : ℤ, x+d*y+c*z+(c+b)*w=t ∧ |x|+|y|+|z|+|w| ≤ n
  by_contra none
  have D : 1 ≤ d := by dsimp [d];omega
  have B : 0<b := by dsimp [b];positivity
  have modgap : r*d+r+1=b := by dsimp [b,d];ring
  have norm (x y : ℤ) (L : |x|+|y| ≤ r) : |x+d*y| ≤ r*d := calc
    _ ≤ |x|+|d*y| := abs_add_le ..
    _ = |x|+d*|y| := by rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ d)]
    _ ≤ (|x|+|y|)*d := by nlinarith only [mul_nonneg (sub_nonneg.mpr D) (abs_nonneg x)]
    _ ≤ _ := mul_le_mul_of_nonneg_right L (by omega)
  have fail {h w x y : ℤ} (E : Rep h w x y) (h0 : 0 ≤ h) (hc : |x|+|y|+h ≤ n)
      (lo : -(n-(|x|+|y|)) ≤ 2*w-h) (hi : 2*w-h ≤ n-(|x|+|y|)) : False := by
    apply none
    refine ⟨x,y,h-w,w,?_,?_⟩
    · dsimp [Rep] at E;linarith only [E,show c*(h-w)+(c+b)*w=c*h+b*w by ring]
    · rcases le_total 0 (h-w) with A|A <;> rcases le_total 0 w with Z|Z
      · rw [abs_of_nonneg A,abs_of_nonneg Z];omega
      · rw [abs_of_nonneg A,abs_of_nonpos Z];omega
      · rw [abs_of_nonpos A,abs_of_nonneg Z];omega
      · rw [abs_of_nonpos A,abs_of_nonpos Z];omega
  have sweep (i : ℕ) (im : (i:ℤ) ≤ m) : ∃ x y w : ℤ,
      |x|+|y| ≤ r ∧ Rep i w x y ∧ n-(|x|+|y|)<2*w-i := by
    induction i with
    | zero =>
      obtain ⟨x,y,w,L,E⟩ := initial_digit r (by omega) t
      have e : Rep 0 w x y := by simpa [Rep,d,b] using E
      have W : 0 ≤ w := by
        by_contra! neg
        have H := mul_le_mul_of_nonneg_left (show w ≤ -1 by omega) B.le
        have U := (abs_le.mp (norm x y L)).2
        change (t:ℤ)=x+d*y+b*w at E
        have T : 0 ≤ (t:ℤ) := by positivity
        linarith only [E,U,H,T,modgap,hr]
      refine ⟨x,y,w,L,e,?_⟩
      by_contra! below
      exact fail e (by norm_num) (by dsimp [n];omega) (by dsimp [n];omega) (by simpa using below)
    | succ i ih =>
      let h : ℤ := i
      have I : (i.succ:ℤ)=h+1 := by simp [h]
      have hm' : h < m := by omega
      have h0 : 0 ≤ h := by dsimp [h];positivity
      obtain ⟨x,y,w,L,E,U⟩ := ih (by omega)
      change Rep h w x y at E
      change n-(|x|+|y|)<2*w-h at U
      rw [I]
      have step {X Y : ℤ} (q : ℤ) (K : x+d*(y+1)=X+d*Y+b*q) :
          Rep (h+1) (w-(m+1)+q) X Y := by
        dsimp [Rep,c] at E ⊢;nlinarith only [E,K]
      by_cases stay : |x|+|y+1| ≤ r
      · let W := w-(m+1)
        have F : Rep (h+1) W x (y+1) := by simpa [W] using (step (X:=x) (Y:=y+1) 0 (by ring))
        have lo : -(n-(|x|+|y+1|)) ≤ 2*W-(h+1) := by
          by_contra! below
          rcases le_or_gt 0 y with yp|ym
          · have ya := abs_of_nonneg yp
            have yb := abs_of_nonneg (show 0 ≤ y+1 by omega)
            have edge : |x|+|y+1|=r := by dsimp [W,n] at *;omega
            have tip : 2*W-(h+1) = -(m+1) := by dsimp [W,n] at *;omega
            have room : h+1 ≤ m-1 := by omega
            obtain ⟨X,Y,Cst,K⟩ := lower_top edge (by omega)
            have corr : Rep (h+1) (W+1) X Y := by
              change X+d*Y=x+d*(y+1)-b at K
              dsimp [Rep] at F ⊢;nlinarith only [F,K]
            exact fail corr (by omega) (by dsimp [n];omega) (by dsimp [n];omega) (by dsimp [n];omega)
          · have ya := abs_of_nonpos ym.le
            have yb := abs_of_nonpos (show y+1 ≤ 0 by omega)
            have edge : |x|+|y|=r := by dsimp [W,n] at *;omega
            have tip : 2*w-h = m+1 := by dsimp [W,n] at *;omega
            obtain ⟨X,Y,Cst,K⟩ := lift_bottom edge ym
            have corr : Rep h (w-1) X Y := by
              change X+d*Y=x+d*y+b at K
              dsimp [Rep] at E ⊢;nlinarith only [E,K]
            exact fail corr h0 (by dsimp [n];omega) (by dsimp [n];omega) (by dsimp [n];omega)
        refine ⟨x,y+1,W,stay,F,?_⟩
        by_contra! hi
        exact fail F (by omega) (by dsimp [n];omega) lo hi
      · obtain ⟨X,Y,S,K⟩ := wrap_up (by omega : 0 ≤ r) L (by omega)
        let W := w-(m+1)+1
        have F : Rep (h+1) W X Y := step 1 (by simpa [d,b] using K)
        refine ⟨X,Y,W,S,F,?_⟩
        by_contra! hi
        exact fail F (by omega) (by dsimp [n];omega) (by dsimp [n,W] at *;omega) hi
  have NatM := Int.toNat_of_nonneg hm
  obtain ⟨x,y,w,L,E,U⟩ := sweep m.toNat (by omega)
  rw [NatM] at E U
  have low := abs_le.mp (norm x y L)
  have W : w=m+1 := by
    have above : m+1 ≤ w := by dsimp [n] at U;omega
    by_contra! diff
    have H := mul_le_mul_of_nonneg_left (show m+2 ≤ w by omega) B.le
    dsimp [Rep] at E
    nlinarith only [E,limit,low.1,H,modgap,hr]
  subst w
  have bound : x+d*y ≤ -(r+1) := by dsimp [Rep] at E;nlinarith only [E,limit,modgap]
  have neg : y<0 := by
    by_contra! yp
    have Y := mul_nonneg (show 0 ≤ d by omega) yp
    have A := neg_abs_le x
    have Z := abs_nonneg y
    linarith only [L,bound,Y,A,Z]
  have sa := abs_of_nonpos neg.le
  have sb := abs_of_nonpos (show y+1 ≤ 0 by omega)
  have last : Rep (m+1) 0 x (y+1) := by dsimp [Rep,c] at *;nlinarith only [E]
  exact fail last (by omega) (by dsimp [n];omega) (by dsimp [n];omega) (by dsimp [n];omega)

end SignedWeights

namespace SignedWeights

/-- The residue r+1 modulo 2r(r+1)+1 has distance r from zero when each
move has size 1 or 2r+1. The point (0,-r) realizes that distance. -/
private theorem residue_edge {r x y q : ℤ} (hr : 1 ≤ r)
    (eq : x+(2*r+1)*y = r+1+(2*r*(r+1)+1)*q) : r ≤ |x|+|y| := by
  by_contra! small
  let b := 2*r*(r+1)+1
  let d := 2*r+1
  change x+d*y = r+1+b*q at eq
  have D : 1 ≤ d := by dsimp [d];omega
  have B : 0 < b := by dsimp [b];nlinarith
  have maxval : |x+d*y| ≤ d*(r-1) := calc
    _ ≤ |x|+|d*y| := abs_add_le .. 
    _ = |x|+d*|y| := by rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ d)]
    _ ≤ d*(|x|+|y|) := by nlinarith only [mul_nonneg (sub_nonneg.mpr D) (abs_nonneg x)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by omega)
  obtain ⟨lo,hi⟩ := abs_le.mp maxval
  have narrow : q=0 := by
    by_contra! wrong
    rcases lt_or_gt_of_ne wrong with neg|pos
    · have H := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) B.le
      dsimp [b,d] at *;nlinarith
    · have H := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) B.le
      dsimp [b,d] at *;nlinarith
  rw [narrow,mul_zero,add_zero] at eq
  have ab := abs_le.mp (show |x| ≤ r-1 by have := abs_nonneg y;omega)
  rcases le_or_gt y 0 with neg|pos
  · have h := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ d) neg
    omega
  · have h := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) (show 0 ≤ d by omega)
    dsimp [d] at *;omega

/-- The proposed weights miss the integer immediately above Barbanell's
polynomial. This is an obstruction for this quadruple at every central split. -/
theorem proposed_weights_miss {r m x y z w : ℤ} (hr : 2 ≤ r) (hm : 0 ≤ m)
    (close : r ≤ m+1) (budget : |x|+|y|+|z|+|w| ≤ r+m) :
    let d := 2*r+1
    let b := 2*r*(r+1)+1
    let c := (m+1)*b-d
    x+d*y+c*z+(c+b)*w ≠ m*(c+b)+r*d+1 := by
  dsimp only
  let d := 2*r+1
  let b := 2*r*(r+1)+1
  let c := (m+1)*b-d
  let h := z+w
  intro eq
  change x+d*y+c*z+(c+b)*w = m*(c+b)+r*d+1 at eq
  have rep : x+d*y+c*h+b*w = m*(c+b)+r*d+1 := by dsimp [h];nlinarith only [eq]
  have D : 1 ≤ d := by dsimp [d];omega
  have B : 0 < b := by dsimp [b];positivity
  have DB : 2*d ≤ b := by dsimp [b,d];nlinarith [mul_nonneg (by omega : 0 ≤ r) (by omega : 0 ≤ r-2)]
  have C : 0 < c := by
    have l := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ m + 1 by omega) B.le
    dsimp [c];linarith
  have high : h ≤ |z|+|w| := add_le_add (le_abs_self _) (le_abs_self _)
  have low : x+d*y ≤ d*(|x|+|y|) := by
    have Y := mul_le_mul_of_nonneg_left (le_abs_self y) (by omega : 0 ≤ d)
    nlinarith only [Y,le_abs_self x,mul_nonneg (sub_nonneg.mpr D) (abs_nonneg x)]
  rcases lt_trichotomy h m with below|same|above
  · have V : 2*w ≤ h+|z|+|w| := by
      dsimp [h];linarith [neg_abs_le z,le_abs_self w]
    have L := mul_le_mul_of_nonneg_right DB (by positivity : 0 ≤ |x|+|y|)
    have W := mul_le_mul_of_nonneg_left V B.le
    have Tot := mul_le_mul_of_nonneg_left budget B.le
    have cap := mul_le_mul_of_nonneg_left (show h ≤ m-1 by omega) (show 0 ≤ 2*c+b by omega)
    have R := mul_le_mul_of_nonneg_right close B.le
    have M := mul_nonneg (show 0 ≤ m by omega) B.le
    have RD := mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ d by omega)
    dsimp [c] at *
    nlinarith only [rep,low,L,W,Tot,cap,R,M,RD,B,DB]
  · rw [same] at rep
    by_cases under : w ≤ m
    · have save : |x|+|y| ≤ r := by omega
      have U := mul_le_mul_of_nonneg_left under B.le
      have V := mul_le_mul_of_nonneg_left save (show 0 ≤ d by omega)
      nlinarith only [rep,U,V,low]
    · have cost : m+2 ≤ |z|+|w| := by
        dsimp [h] at same;linarith [neg_abs_le z,le_abs_self w,show m+1 ≤ w by omega]
      have E : x+d*(y+1)=r+1+b*(m-w+1) := by
        dsimp [b,d] at *;nlinarith only [rep]
      have need := residue_edge (x:=x) (y:=y+1) (q:=m-w+1) (by omega : 1 ≤ r) E
      have triangle := abs_add_le y (1:ℤ)
      norm_num at triangle;omega
  · let t := h-m-1
    have T : 0 ≤ t := by dsimp [t];omega
    have E : x+d*(y-t)=r+1+b*(m-w+1-(m+1)*(h-m)) := by
      dsimp [t,c,b,d] at *;nlinarith only [rep]
    have need := residue_edge (x:=x) (y:=y-t) (q:=m-w+1-(m+1)*(h-m)) (by omega : 1 ≤ r) E
    have tr := abs_sub_le y 0 t
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg T] at tr
    dsimp [t] at *;omega

end SignedWeights

namespace SignedWeights
open OMA.S_oeis_a383580

/-- Barbanell's quartic is the endpoint m times the largest weight plus
r times the second smallest weight. -/
theorem endpoint_formula (r m : ℤ) :
    P (r+m) m = m*((m+2)*(2*r*(r+1)+1)-(2*r+1))+r*(2*r+1) := by
  unfold P
  ring

/-- A single explicit quadruple realizes the polynomial at every split
with positive low radius, including the central maximizer. -/
theorem polynomial_attainable (r m : ℕ) (hr : 0<r) :
    (P ((r:ℤ)+m) m).toNat ∈ S (r+m) := by
  let d := 2*(r:ℤ)+1
  let b := 2*(r:ℤ)*(r+1)+1
  let c := ((m:ℤ)+1)*b-d
  have gap : 0 < b-d := by dsimp [b,d];nlinarith [sq_pos_of_pos (show (0:ℤ)<r by exact_mod_cast hr)]
  have B : 0 < b := by dsimp [b];positivity
  have D : 0 < d := by dsimp [d];positivity
  have C : 0 ≤ c := by
    have K := mul_nonneg (show (0:ℤ) ≤ m by positivity) B.le
    dsimp [c];nlinarith only [K,gap]
  have form : P ((r:ℤ)+m) m = (m:ℤ)*(c+b)+(r:ℤ)*d := by
    rw [endpoint_formula];dsimp [c,b,d];ring
  have pos : 0 ≤ (m:ℤ)*(c+b)+(r:ℤ)*d := by positivity
  refine ⟨1,d,c,c+b,?_⟩
  intro t ht
  have limit : (t:ℤ) ≤ (m:ℤ)*(c+b)+(r:ℤ)*d := by
    apply (show (t:ℤ) ≤ ((P ((r:ℤ)+m) m).toNat:ℤ) by exact_mod_cast ht).trans
    rw [form,Int.toNat_of_nonneg pos]
  obtain ⟨x,y,z,w,E,L⟩ := proposed_weights_cover (r:ℤ) (m:ℤ) (by exact_mod_cast hr) (by positivity) t limit
  refine ⟨x,y,z,w,?_,by exact_mod_cast L⟩
  change x+d*y+c*z+(c+b)*w=t at E
  linarith only [E,show x*1+y*d+z*c+w*(c+b)=x+d*y+c*z+(c+b)*w by ring]

/-- The full polynomial lower bound, uniformly in the catalogue budget. -/
theorem predicted_lower (n : ℕ) (hn : 0<n) :
    (Finset.range n).sup (fun m => (P n m).toNat) ≤ a n := by
  rw [optimal_polynomial n hn]
  let m := n/2
  let r := n-m
  have eq : r+m=n := by dsimp [r,m];omega
  have H := polynomial_attainable r m (by dsimp [r,m];omega)
  have E : (r:ℤ)+m=n := by exact_mod_cast eq
  rw [E,eq] at H
  exact le_csSup (bounded _) H

/-- For the central split in each catalogue budget, these same four
weights attain the predicted endpoint and miss its successor. -/
theorem exact_central_quadruple (n : ℕ) (hn : 3<n) :
    let m : ℤ := (n/2:ℕ)
    let r : ℤ := (n:ℤ)-m
    let d := 2*r+1
    let b := 2*r*(r+1)+1
    let c := (m+1)*b-d
    (∀ t : ℕ, (t:ℤ) ≤ P n m → ∃ x y z w : ℤ,
      x+d*y+c*z+(c+b)*w=t ∧ |x|+|y|+|z|+|w| ≤ n) ∧
    (∀ x y z w : ℤ, |x|+|y|+|z|+|w| ≤ n →
      x+d*y+c*z+(c+b)*w ≠ P n m+1) := by
  let m : ℤ := (n/2:ℕ)
  let r : ℤ := (n:ℤ)-m
  let d := 2*r+1
  let b := 2*r*(r+1)+1
  let c := (m+1)*b-d
  have E : r+m=n := by dsimp [r];ring
  have hR : 2 ≤ r := by dsimp [r,m];omega
  have hM : 0 ≤ m := by dsimp [m];positivity
  have near : r ≤ m+1 := by dsimp [r,m];omega
  have form : P n m=m*(c+b)+r*d := by
    calc
      _ = P (r+m) m := by rw [E]
      _ = _ := by rw [endpoint_formula];dsimp [c,d,b];ring
  constructor
  · intro t ht
    change (t:ℤ) ≤ P n m at ht
    rw [form] at ht
    obtain ⟨x,y,z,w,V,L⟩ := proposed_weights_cover r m (by omega) hM t ht
    exact ⟨x,y,z,w,V,E ▸ L⟩
  · intro x y z w lim
    change x+d*y+c*z+(c+b)*w ≠ P n m + 1
    rw [form]
    exact proposed_weights_miss hR hM near (E.symm ▸ lim)

end SignedWeights

namespace OMA.R_oeis_a383580_R2
open OMA.S_oeis_a383580 SignedWeights

private theorem downwards {n a b : ℕ} (ha : a∈S n) (h : b≤a) : b∈S n := by
  obtain ⟨i,j,k,l,H⟩ := ha
  exact ⟨i,j,k,l,fun m hm => H m (hm.trans h)⟩

private theorem end_plus_one {n e : ℕ} : (e+1)∉S n ↔ a n ≤ e := by
  constructor
  · intro miss
    by_contra! above
    exact miss (downwards (attained n) above)
  · intro small mem
    have H : e+1≤a n := le_csSup (bounded _) mem
    omega

/-- No gap up to the predicted endpoint above the certified four-weight range. -/
def H1 : Prop := ∀ n t : ℕ, 3 < n →
  (n-n/2)*(n-n/2+1)+(2*((n-n/2)*(n-n/2+1))+1)*((n/2)*(n/2+1)) < t →
  t ≤ (P n (n/2 : ℕ)).toNat → t ∈ S n

/-- Every quadruple has a missing positive integer by the predicted endpoint plus one. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → (P n (n/2 : ℕ)).toNat+1 ∉ S n

/-- The explicit witnesses discharge the construction hypothesis. -/
theorem lower_half_proved : H1 := by
  intro n t hn _ ht
  have B := SignedWeights.predicted_lower n (by omega)
  rw [SignedWeights.optimal_polynomial n (by omega)] at B
  exact downwards (SignedWeights.attained n) (ht.trans B)

theorem necessary (A : type_of% @OMA.S_oeis_a383580.main) : H1 ∧ H2 := by
  constructor
  · intro n t hn _ h
    apply downwards (attained n)
    rwa [A n hn,optimal_polynomial n (by omega)]
  · intro n hn;apply end_plus_one.mpr
    rw [A n hn,optimal_polynomial n (by omega)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383580.main := by
  intro first second n hn
  rw [optimal_polynomial n (by omega)]
  apply Nat.le_antisymm (end_plus_one.mp (second n hn))
  let e := (P n (n/2 : ℕ)).toNat
  let r := n-n/2
  let s := n/2
  have sum : r+s=n := by dsimp [r,s];omega
  by_cases done : e ≤ (r*(r+1)+(2*(r*(r+1))+1)*(s*(s+1)))
  · have L := construction r s
    rw [sum] at L
    exact done.trans L
  · exact le_csSup (bounded n) (first n e hn (by change (r*(r+1)+(2*(r*(r+1))+1)*(s*(s+1))) < e;omega) le_rfl)

/-- Exactly the universal upper bound remains. -/
theorem remaining_upper_iff : H2 ↔ type_of% @OMA.S_oeis_a383580.main :=
  ⟨main lower_half_proved, fun claim => (necessary claim).2⟩

/-- At a fixed budget, the catalogue equality is equivalent to ruling out
the very next target in a search bounded in all weights, coefficients and
targets. Thus neither unbounded input weights nor their signs have to be
trusted to an experimental search cutoff. -/
theorem fixed_budget_iff (n : ℕ) (hn : 3 < n) :
    let E := (P n (n/2:ℕ)).toNat
    let V := (4*n^3+6*n^2+8*n+3)/3
    let C := Finset.Icc (-(n:ℤ)) (n:ℤ)
    a n = (Finset.range n).sup (fun m => (P n m).toNat) ↔
      ¬ ∃ i ∈ Finset.range (V+1), ∃ j ∈ Finset.Icc i V,
        ∃ k ∈ Finset.Icc j V, ∃ l ∈ Finset.Icc k V,
        ∀ m ∈ Finset.range (E+2), ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, ∃ w ∈ C,
          x*(i:ℤ)+y*(j:ℤ)+z*(k:ℤ)+w*(l:ℤ)=m ∧ |x|+|y|+|z|+|w| ≤ n := by
  have F := finite_weight_test (n:=n) (t:=(P n (n/2:ℕ)).toNat+1) hn (by omega)
  have L := predicted_lower n (by omega)
  rw [optimal_polynomial n (by omega)] at L ⊢
  exact (show a n=(P n (n/2:ℕ)).toNat ↔ (P n (n/2:ℕ)).toNat+1 ∉ S n from
    ⟨fun eq => end_plus_one.mpr eq.le,fun h => le_antisymm (end_plus_one.mp h) L⟩).trans (not_congr F)

/-- The residue obstruction folds the last weight back into the same
half-sized interval as the other three, leaving two choices for its lift. -/
theorem folded_weight_test {n t : ℕ} (hn : 3<n) (large : (P n (n/2:ℕ)).toNat≤t) :
    let V := (4*n^3+6*n^2+8*n+3)/3
    let s := V/2
    let C := Finset.Icc (-(n:ℤ)) (n:ℤ)
    t∈S n ↔ ∃ a ∈ Finset.range (s+1), ∃ b ∈ Finset.Icc a s,
      ∃ c ∈ Finset.Icc b s, ∃ e ∈ Finset.Icc c s, ∃ d ∈ ({e,V-e} : Finset ℕ),
      ∀ m ∈ Finset.range (t+1), ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, ∃ w ∈ C,
        x*(a:ℤ)+y*(b:ℤ)+z*(c:ℤ)+w*(d:ℤ)=m ∧ |x|+|y|+|z|+|w|≤n := by
  let V := (4*n^3+6*n^2+8*n+3)/3
  let s := V/2
  let C := Finset.Icc (-(n:ℤ)) (n:ℤ)
  refine (finite_weight_test hn large).trans ?_
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,F⟩
    obtain ⟨ab,_⟩ := Finset.mem_Icc.mp hb
    obtain ⟨bc,_⟩ := Finset.mem_Icc.mp hc
    obtain ⟨cd,dv⟩ := Finset.mem_Icc.mp hd
    have cover (m : ℕ) (hm : m≤t) : ∃ x y z w : ℤ,
        x*a+y*b+z*c+w*d=m ∧ |x|+|y|+|z|+|w|≤n := by
      obtain ⟨x,_,y,_,z,_,w,_,h,l⟩ := F m (Finset.mem_range.mpr (by omega))
      exact ⟨x,y,z,w,h,l⟩
    have cap := pair_sum_bound cover
    rw [←Nat.cast_add,Int.natAbs_natCast] at cap
    have volume := peak_exceeds_three_volume n hn
    have sum : c+d ≤ V := by dsimp [V];omega
    have cs : c≤ s := by dsimp [s];omega
    refine ⟨a,Finset.mem_range.mpr (by omega),b,Finset.mem_Icc.mpr ⟨ab,by omega⟩,
      c,Finset.mem_Icc.mpr ⟨bc,cs⟩,?_⟩
    by_cases ds : d≤ s
    · exact ⟨d,Finset.mem_Icc.mpr ⟨cd,ds⟩,d,by simp,F⟩
    · have e : V-d≤ s := by dsimp [s] at *;omega
      refine ⟨V-d,Finset.mem_Icc.mpr ⟨by omega,e⟩,d,?_,F⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      right;omega
  · rintro ⟨a,ha,b,hb,c,hc,e,he,d,hd,F⟩
    have as := Finset.mem_range.mp ha
    obtain ⟨ab,bs⟩ := Finset.mem_Icc.mp hb
    obtain ⟨bc,cs⟩ := Finset.mem_Icc.mp hc
    obtain ⟨ce,es⟩ := Finset.mem_Icc.mp he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    have sv : s≤V := by dsimp [s];omega
    refine ⟨a,Finset.mem_range.mpr (by omega),b,Finset.mem_Icc.mpr ⟨ab,by omega⟩,
      c,Finset.mem_Icc.mpr ⟨bc,by omega⟩,d,Finset.mem_Icc.mpr ⟨?_,?_⟩,F⟩
    · rcases hd with h|h <;> dsimp [s] at * <;> omega
    · rcases hd with h|h <;> omega

/-- Number of trials when the search enumerates a≤b≤c≤e≤s and tries
both lifts. If the full cubic cap is odd, the two lifts are distinct. -/
theorem folded_trial_count (s : ℕ) :
    2*(∑ e ∈ Finset.range (s+1), ∑ c ∈ Finset.range (e+1),
      ∑ b ∈ Finset.range (c+1), (b+1)) = 2*(s+4).choose 4 := by
  have pairs (c : ℕ) : (∑ b ∈ Finset.range (c+1), (b+1))=(c+2).choose 2 := by
    simpa using Nat.sum_range_add_choose c 1
  simp_rw [pairs,Nat.sum_range_add_choose]
  exact congrArg (fun v : ℕ => 2*v) (Nat.sum_range_add_choose s 3)

/-- Counting the two exact search spaces at budget ten. -/
theorem ten_trial_counts : (1561+4).choose 4=248988825415 ∧
    2*(780+4).choose 4=31243117752 := by decide +kernel

end OMA.R_oeis_a383580_R2
