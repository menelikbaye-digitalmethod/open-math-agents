import FormalConjectures.Mathoverflow.«339137»
import Mathlib

/-!
A normalized fractional trinomial forces a small irrational middle coefficient,
a lower bound on the other factor's degree, and a bound on the product's support.
Two hypotheses separate the remaining trinomial and larger-support cases.
-/


namespace TrinomialStrips

private def cell (r m : ℕ) (b : ℤ → ℝ) (i : ℤ) (j : ℕ) : ℝ :=
  b (i*m+(j:ℤ)*r)

private structure Coefficients (a : ℝ) (r m : ℕ) (b c : ℤ → ℝ) : Prop where
  origin : b 0 = 1
  negative_zero : ∀ n < 0, b n = 0
  bounds : ∀ n, 0 ≤ b n ∧ b n ≤ 1
  binary : ∀ n, c n = 0 ∨ c n = 1
  convolution : ∀ n, b n + b (n-m) + a*b (n-r) = c n

section

variable {a : ℝ} {r m : ℕ} {b c : ℤ → ℝ}

/-- The convolution recurrence on the two-dimensional lattice. -/
private theorem cell_convolution (h : Coefficients a r m b c) (i : ℤ) (j : ℕ) :
    cell r m b i (j+1) + cell r m b (i-1) (j+1) + a*cell r m b i j =
      cell r m c i (j+1) := by
  have shiftM : i*m+((j+1:ℕ):ℤ)*r-m=(i-1)*m+((j+1:ℕ):ℤ)*r := by ring
  have shiftR : i*m+((j+1:ℕ):ℤ)*r-r=i*m+(j:ℤ)*r := by push_cast; ring
  simpa only [cell,shiftM,shiftR] using h.convolution (i*m+((j+1:ℕ):ℤ)*r)

private theorem positive_successor (h : Coefficients a r m b c) (ha : 0 < a) (aOne : a < 1)
    {i : ℤ} {j : ℕ} (prev : 0 < cell r m b i j) :
    cell r m c i (j+1) = 1 ∧
      (0 < cell r m b i (j+1) ∨ 0 < cell r m b (i-1) (j+1)) := by
  have row := cell_convolution h i j
  have u : 0 ≤ cell r m b i (j+1) := (h.bounds _).1
  have v : 0 ≤ cell r m b (i-1) (j+1) := (h.bounds _).1
  have pos : 0 < a * cell r m b i j := mul_pos ha prev
  have unit : cell r m b i j ≤ 1 := (h.bounds _).2
  have bound : a * cell r m b i j ≤ a := calc
    _ ≤ a*1 := mul_le_mul_of_nonneg_left unit ha.le
    _ = a := mul_one _
  have digit : cell r m c i (j+1) = 1 := by
    rcases h.binary (i*m+((j+1:ℕ):ℤ)*r) with zero | one
    · change cell r m c i (j+1) = 0 at zero
      linarith
    · exact one
  refine ⟨digit, ?_⟩
  by_contra! neither
  linarith [neither.1, neither.2]

private theorem positive_column (h : Coefficients a r m b c) (ha : 0 < a) (aOne : a < 1) :
    ∀ j : ℕ, ∃ i : ℤ, 0 < cell r m b i j := by
  intro j
  induction j with
  | zero => exact ⟨0, by simp [cell, h.origin]⟩
  | succ j ih => 
    obtain ⟨i, pos⟩ := ih
    rcases (positive_successor h ha aOne pos).2 with next | previous
    · exact ⟨i,next⟩
    · exact ⟨i-1,previous⟩

private theorem positive_row_bound (h : Coefficients a r m b c) (hm : 0 < m)
    {i : ℤ} {j : ℕ} (pos : 0 < cell r m b i j) : -((j:ℤ)*r) ≤ i := by
  by_contra! small
  have shiftNonneg : 0 ≤ (j:ℤ)*r := by positivity
  have iNonpos : i ≤ 0 := by linarith
  have mPos : (1 : ℤ) ≤ (m:ℤ) := by exact_mod_cast hm
  have mulBound : i * (m:ℤ) ≤ i := by
    have hh := mul_nonpos_of_nonpos_of_nonneg iNonpos (sub_nonneg.mpr mPos)
    linarith
  have isNegative : i*m+(j:ℤ)*r < 0 := by linarith
  exact (ne_of_gt pos) (h.negative_zero _ isNegative)

private theorem column_bottom (h : Coefficients a r m b c) (ha : 0 < a) (aOne : a < 1)
    (hm : 0 < m) (j : ℕ) :
    ∃ i : ℤ, 0 < cell r m b i j ∧ ∀ k : ℤ, 0 < cell r m b k j → i ≤ k := by
  let lower : ℤ := -((j:ℤ)*r)
  have toRow (i : ℤ) (pos : 0 < cell r m b i j) :
      lower+((i-lower).toNat:ℤ)=i := by
    have hle := positive_row_bound h hm pos
    change lower ≤ i at hle
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have existsNat : ∃ k : ℕ, 0 < cell r m b (lower+k) j := by
    obtain ⟨i,hi⟩ := positive_column h ha aOne j
    exact ⟨(i-lower).toNat, by rwa [toRow i hi]⟩
  refine ⟨lower+Nat.find existsNat, Nat.find_spec existsNat, ?_⟩
  intro i hi
  have encoded : 0 < cell r m b (lower+(i-lower).toNat) j := by rwa [toRow i hi]
  have minimum := Nat.find_min' existsNat encoded
  have minimumInt : (Nat.find existsNat : ℤ) ≤ ((i-lower).toNat : ℤ) := by exact_mod_cast minimum
  have row := toRow i hi
  omega

private noncomputable def bottom (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) (j : ℕ) : ℤ :=
  Classical.choose (column_bottom h ha aOne hm j)

private theorem bottom_positive (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) (j : ℕ) :
    0 < cell r m b (bottom h ha aOne hm j) j :=
  (Classical.choose_spec (column_bottom h ha aOne hm j)).1

private theorem bottom_le (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) {i : ℤ} {j : ℕ} (pos : 0 < cell r m b i j) :
    bottom h ha aOne hm j ≤ i :=
  (Classical.choose_spec (column_bottom h ha aOne hm j)).2 i pos

private theorem below_bottom_zero (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) {i : ℤ} {j : ℕ} (lower : i < bottom h ha aOne hm j) :
    cell r m b i j = 0 := by
  by_contra! notZero
  have pos : 0 < cell r m b i j := lt_of_le_of_ne (h.bounds _).1 (Ne.symm notZero)
  exact (not_le_of_gt lower) (bottom_le h ha aOne hm pos)

private theorem bottom_antitone (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) :
    Antitone (bottom h ha aOne hm) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases (positive_successor h ha aOne (bottom_positive h ha aOne hm j)).2 with row | below
  · exact bottom_le h ha aOne hm row
  · exact (bottom_le h ha aOne hm below).trans (by omega)

private theorem cell_period (r m : ℕ) (b : ℤ → ℝ) (i : ℤ) (j : ℕ) :
    cell r m b i (j+m) = cell r m b (i+r) j := by
  unfold cell
  push_cast
  ring_nf

private theorem bottom_period (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) (j : ℕ) :
    bottom h ha aOne hm (j+m) = bottom h ha aOne hm j-r := by
  let u := bottom h ha aOne hm (j+m)
  let v := bottom h ha aOne hm j
  have uPos : 0 < cell r m b (u+r) j := by
    rw [← cell_period]
    exact bottom_positive h ha aOne hm (j+m)
  have vPos : 0 < cell r m b (v-r) (j+m) := by
    rw [cell_period,sub_add_cancel]
    exact bottom_positive h ha aOne hm j
  have left := bottom_le h ha aOne hm vPos
  have right := bottom_le h ha aOne hm uPos
  change u ≤ v-r at left
  change v ≤ u+r at right
  change u = v-r
  omega

private theorem cell_digit_upper (h : Coefficients a r m b c) (i : ℤ) (j : ℕ) :
    cell r m c i j ≤ 1 := by
  exact (h.binary (i*m+(j:ℤ)*r)).elim (fun z => by rw [cell,z]; norm_num)
    (fun o => by rw [cell,o])

private theorem cell_digit_from_below (h : Coefficients a r m b c) (ha : 0 < a)
    {i : ℤ} {j : ℕ} (pos : 0 < cell r m b (i-1) (j+1)) :
    cell r m c i (j+1) = 1 := by
  have relation := cell_convolution h i j
  have n0 : 0 ≤ cell r m b i (j+1) := (h.bounds _).1
  have n1 : 0 ≤ a * cell r m b i j := mul_nonneg ha.le (h.bounds _).1
  rcases h.binary (i*m+((j+1:ℕ):ℤ)*r) with zero | one
  · change cell r m c i (j+1) = 0 at zero
    linarith
  · exact one

/-- A strict descent moves by at least two rows and starts with entries one and zero. -/
private theorem drop_values (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) {j : ℕ}
    (drop : bottom h ha aOne hm (j+1) < bottom h ha aOne hm j) :
    bottom h ha aOne hm (j+1)+2 ≤ bottom h ha aOne hm j ∧
      cell r m b (bottom h ha aOne hm (j+1)) (j+1)=1 ∧
      cell r m b (bottom h ha aOne hm (j+1)+1) (j+1)=0 := by
  let u := bottom h ha aOne hm (j+1)
  have p : 0 < cell r m b u (j+1) := bottom_positive h ha aOne hm _
  have before : cell r m b u j = 0 := below_bottom_zero h ha aOne hm drop
  have lower : cell r m b (u-1) (j+1) = 0 := below_bottom_zero h ha aOne hm (by
    change u-1 < u
    omega)
  have relation := cell_convolution h u j
  rw [before,lower,mul_zero,add_zero,add_zero] at relation
  have first : cell r m b u (j+1)=1 := by
    rcases h.binary (u*m+((j+1:ℕ):ℤ)*r) with zero | one
    · change cell r m c u (j+1)=0 at zero
      linarith
    · exact relation.trans one
  have relation2 := cell_convolution h (u+1) j
  rw [show u+1-1=u by ring, first] at relation2
  have n0 : 0 ≤ cell r m b (u+1) (j+1) := (h.bounds _).1
  have n1 : 0 ≤ cell r m b (u+1) j := (h.bounds _).1
  have prod : 0 ≤ a * cell r m b (u+1) j := mul_nonneg ha.le n1
  have bounded := cell_digit_upper h (u+1) (j+1)
  have second : cell r m b (u+1) (j+1)=0 := by linarith
  have before2 : cell r m b (u+1) j=0 := by
    by_contra notZero
    have positive : 0 < cell r m b (u+1) j := lt_of_le_of_ne n1 (Ne.symm notZero)
    linarith [mul_pos ha positive]
  change u+2 ≤ bottom h ha aOne hm j ∧ _ ∧ _
  refine ⟨?_,first,second⟩
  by_contra! shallow
  have same : bottom h ha aOne hm j=u+1 := by change u < bottom h ha aOne hm j at drop; omega
  have oldPos := bottom_positive h ha aOne hm j
  rw [same,before2] at oldPos
  exact (lt_irrefl _) oldPos

private theorem repeated_period {s : ℕ → ℤ} {r m : ℕ}
    (period : ∀ j, s (j+m)=s j-r) (j k : ℕ) :
    s (j+k*m)=s j-(k:ℤ)*r := by
  induction k with
  | zero => simp
  | succ k ih => 
    rw [show j+(k+1)*m=(j+k*m)+m by ring, period, ih]
    push_cast
    ring

/-- Descent by r rows per m columns forces a plateau following a drop
    when every drop has depth at least two and m exceeds twice r. -/
private theorem long_plateau {s : ℕ → ℤ} {r m : ℕ}
    (hr : 0 < r) (spacing : 2 * r < m) (anti : Antitone s)
    (period : ∀ j, s (j+m)=s j-r)
    (depth : ∀ j, s (j+1) < s j → s (j+1)+2 ≤ s j) :
    ∃ j : ℕ, s (j+1) < s j ∧ ∀ k : ℕ, k ≤ 4 → s (j+1+k)=s (j+1) := by
  have firstDrop : ∃ j : ℕ, j < m ∧ s (j+1) < s j := by
    by_contra! flat
    have eq : ∀ t : ℕ, t ≤ m → s t=s 0 := by
      intro t
      induction t with
      | zero => simp
      | succ k ih => 
        intro bound
        have left : s (k+1) ≤ s k := anti (by omega)
        have right : s k ≤ s (k+1) := flat k (by omega)
        exact (le_antisymm left right).trans (ih (by omega))
    have per := period 0
    simp only [zero_add] at per
    have er : (0 : ℤ) < (r:ℤ) := by exact_mod_cast hr
    linarith [eq m le_rfl]
  by_contra absent
  have nextDrop (j : ℕ) (current : s (j+1) < s j) :
      ∃ t : ℕ, j < t ∧ t ≤ j+4 ∧ s (t+1) < s t := by
    by_contra! none
    apply absent
    refine ⟨j,current,?_⟩
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih => 
      intro bound
      have left : s (j+1+(k+1)) ≤ s (j+1+k) := anti (by omega)
      have right : s (j+1+k) ≤ s (j+1+(k+1)) := by
        simpa only [Nat.add_assoc] using none (j+1+k) (by omega) (by omega)
      exact (le_antisymm left right).trans (ih (by omega))
  obtain ⟨j,_,dj⟩ := firstDrop
  have progress : ∀ k : ℕ, ∃ t : ℕ,
      j ≤ t ∧ t ≤ j+4*k ∧ s (t+1) < s t ∧ s (t+1)+2*(k:ℤ) ≤ s (j+1) := by
    intro k
    induction k with
    | zero => exact ⟨j,by omega,by omega,dj,by simp⟩
    | succ k ih => 
      obtain ⟨t,tLow,tHigh,dt,ds⟩ := ih
      obtain ⟨v,vLow,vHigh,dv⟩ := nextDrop t dt
      refine ⟨v,by omega,by omega,dv,?_⟩
      have shallow : s v ≤ s (t+1) := anti (by omega)
      have dd := depth v dv
      push_cast
      linarith
  obtain ⟨k,_,atMost,_,deep⟩ := progress m
  have laterLower : s (j+1+4*m) ≤ s (k+1) := anti (by omega)
  have afterFour := repeated_period period (j+1) 4
  norm_num at afterFour
  have tooLarge : 2*(r:ℤ) < (m:ℤ) := by exact_mod_cast spacing
  linarith

/-- Two steps at the bottom of a plateau force the middle coefficient to be
    at most one half. This part uses only the coefficient recurrence. -/
theorem middle_coefficient_le_half (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hr : 0 < r) (spacing : 2 * r < m) : a ≤ 1/2 := by
  have hm : 0 < m := by omega
  let s := bottom h ha aOne hm
  have depth (j : ℕ) (d : s (j+1) < s j) : s (j+1)+2 ≤ s j :=
    (drop_values h ha aOne hm d).1
  obtain ⟨j,dj,flat⟩ := long_plateau hr spacing (bottom_antitone h ha aOne hm)
    (bottom_period h ha aOne hm) depth
  let u := s (j+1)
  let P (k : ℕ) := cell r m b u (j+1+k)
  let Q (k : ℕ) := cell r m b (u+1) (j+1+k)
  have values := drop_values h ha aOne hm dj
  have p0 : P 0=1 := by simpa [P,u,s] using values.2.1
  have q0 : Q 0=0 := by simpa [Q,u,s] using values.2.2
  have p_pos : P 0 > 0 := by linarith
  have recurrence (k : ℕ) (kb : k+1 ≤ 4) (prior : 0 < P k) :
      P (k+1) = 1-a*P k ∧ Q (k+1) = 1-P (k+1)-a*Q k := by
    have dp : cell r m c u ((j+1+k)+1) = 1 := (positive_successor h ha aOne prior).1
    have zb : cell r m b (u-1) ((j+1+k)+1) = 0 := by
      apply below_bottom_zero h ha aOne hm
      rw [show (j+1+k)+1=j+1+(k+1) by omega,flat (k+1) kb]
      change u-1 < u
      omega
    have pRelation := cell_convolution h u (j+1+k)
    rw [zb,dp,add_zero] at pRelation
    have newP : P (k+1)=1-a*P k := by
      simp only [P,Nat.add_assoc] at *
      linarith
    have prevBound : P k ≤ 1 := (h.bounds _).2
    have nextPos : 0 < P (k+1) := by
      have aa : a*P k ≤ a := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left prevBound ha.le
      linarith
    have qDigit : cell r m c (u+1) ((j+1+k)+1) = 1 :=
      cell_digit_from_below h ha (by simpa [P,Nat.add_assoc] using nextPos)
    have qRelation := cell_convolution h (u+1) (j+1+k)
    rw [qDigit,show u+1-1=u by ring] at qRelation
    have qRelation' : Q (k+1)+P (k+1)+a*Q k=1 := by
      simpa only [Q,P,Nat.add_assoc] using qRelation
    exact ⟨newP,by linarith⟩
  obtain ⟨p1,q1⟩ := recurrence 0 (by decide) p_pos
  have pp1 : P 1=1-a := by simpa [p0] using p1
  have qq1 : Q 1=a := by simpa only [pp1,q0,mul_zero,sub_zero,sub_sub_cancel] using q1
  obtain ⟨p2,q2⟩ := recurrence 1 (by decide) (by linarith)
  rw [pp1] at p2
  rw [p2,qq1] at q2
  have identity : Q 2=a*(1-2*a) := by rw [q2]; ring
  have nonneg : 0 ≤ Q 2 := (h.bounds _).1
  rw [identity] at nonneg
  have := nonneg_of_mul_nonneg_right nonneg ha
  linarith

/-- Reflection exchanges the two gaps in the trinomial. -/
private theorem reflected (h : Coefficients a r m b c) (rle : r ≤ m) (N : ℤ)
    (last : b N=1) (after : ∀ n > N, b n=0) :
    Coefficients a (m-r) m (fun n => b (N-n)) (fun n => c (N+m-n)) := by
  constructor
  · simpa only [sub_zero] using last
  · intro n neg
    exact after _ (by omega)
  · intro n
    exact h.bounds _
  · intro n
    exact h.binary _
  · intro n
    have first : N-n = N+m-n-m := by ring
    have second : N-(n-(m:ℤ)) = N+m-n := by ring
    have third : N-(n-((m-r:ℕ):ℤ)) = N+m-n-r := by
      rw [Nat.cast_sub rle]
      ring
    change b (N-n)+b (N-(n-(m:ℤ)))+a*b (N-(n-((m-r:ℕ):ℤ))) = c (N+m-n)
    rw [first,second,third]
    linarith [h.convolution (N+m-n)]

private theorem central_exponent_impossible (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (rPos : 0 < r) (center : m=2*r) : False := by
  have rlt : (0 : ℤ) < (r:ℤ) := by exact_mod_cast rPos
  have mc : (m:ℤ)=2*(r:ℤ) := by exact_mod_cast center
  have hneg : b ((r:ℤ)-m)=0 := h.negative_zero _ (by omega)
  have row := h.convolution r
  rw [hneg,sub_self,h.origin,add_zero,mul_one] at row
  have n0 := (h.bounds r).1
  have dig : c r=1 := by
    rcases h.binary r with z | o
    · linarith
    · exact o
  have mid : b r=1-a := by linarith
  have row2 := h.convolution m
  have idx : (m:ℤ)-(r:ℤ)=(r:ℤ) := by omega
  rw [sub_self,h.origin,idx] at row2
  have pos : 0 < a*b r := mul_pos ha (by linarith)
  have n1 := (h.bounds m).1
  rcases h.binary m with z | o <;> linarith

/-- An arbitrary normalized trinomial with a fractional coefficient has
    middle coefficient at most one half, including both orientations. -/
theorem middle_all_positions (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (rPos : 0 < r) (upper : r < m)
    (N : ℤ) (last : b N=1) (after : ∀ n > N, b n=0) : a ≤ 1/2 := by
  rcases lt_trichotomy (2*r) m with small | cent | large
  · exact middle_coefficient_le_half h ha aOne rPos small
  · exact (central_exponent_impossible h ha aOne rPos cent.symm).elim
  · have r2 : 0 < m-r := by omega
    have small : 2*(m-r) < m := by omega
    exact middle_coefficient_le_half (reflected h upper.le N last after) ha aOne r2 small

/-- Every newly exposed entry below the old bottom is a binary digit. -/
private theorem newly_exposed_binary (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) {j : ℕ}
    (drop : bottom h ha aOne hm (j+1) < bottom h ha aOne hm j) :
    ∀ i : ℤ, i < bottom h ha aOne hm j →
      cell r m b i (j+1)=0 ∨ cell r m b i (j+1)=1 := by
  let u := bottom h ha aOne hm (j+1)
  let v := bottom h ha aOne hm j
  have fromBottom (k : ℕ) (inside : u+(k:ℤ) < v) :
      cell r m b (u+(k:ℤ)) (j+1)=0 ∨ cell r m b (u+(k:ℤ)) (j+1)=1 := by
    induction k with
    | zero => exact Or.inr (by simpa [u] using (drop_values h ha aOne hm drop).2.1)
    | succ k ih =>
      let row := u+((k+1:ℕ):ℤ)
      have lastInside : u+(k:ℤ) < v := by dsimp [row] at *; omega
      have last := ih lastInside
      have rowEq : row-1=u+(k:ℤ) := by dsimp [row]; omega
      have before : cell r m b row j=0 := below_bottom_zero h ha aOne hm inside
      have relation := cell_convolution h row j
      rw [before,mul_zero,add_zero,rowEq] at relation
      rcases last with prevZero | prevOne
      · rw [prevZero,add_zero] at relation
        rcases h.binary (row*m+((j+1:ℕ):ℤ)*r) with zero | one
        · exact Or.inl (relation.trans zero)
        · exact Or.inr (relation.trans one)
      · rw [prevOne] at relation
        have n0 : 0 ≤ cell r m b row (j+1) := (h.bounds _).1
        have upper := cell_digit_upper h row (j+1)
        exact Or.inl (by change cell r m b row (j+1)=0; linarith)
  intro i lessOld
  change i<v at lessOld
  by_cases smaller : i<u
  · exact Or.inl (below_bottom_zero h ha aOne hm smaller)
  · let k := (i-u).toNat
    have same : i=u+(k:ℤ) := by
      dsimp [k]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    rw [same]
    exact fromBottom k (same ▸ lessOld)

/-- The row directly below the previous column's bottom is still zero. -/
private theorem below_old_bottom_zero (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) (j : ℕ) :
    cell r m b (bottom h ha aOne hm j-1) (j+1)=0 := by
  let v := bottom h ha aOne hm j
  by_cases drop : bottom h ha aOne hm (j+1) < v
  · rcases newly_exposed_binary h ha aOne hm drop (v-1) (by change v-1<v; omega) with z | o
    · exact z
    · have relation := cell_convolution h v j
      rw [o] at relation
      have old : 0 < cell r m b v j := bottom_positive h ha aOne hm j
      have prod := mul_pos ha old
      have new : 0 ≤ cell r m b v (j+1) := (h.bounds _).1
      have upper := cell_digit_upper h v (j+1)
      linarith
  · have still : bottom h ha aOne hm (j+1)=v :=
      (bottom_antitone h ha aOne hm (by omega : j ≤ j+1)).antisymm (le_of_not_gt drop)
    apply below_bottom_zero h ha aOne hm
    rw [still]
    change v-1<v
    omega

/-- On a strip with one and zero at its bottom, the four lowest product
    rows are all one after the first step. The third cofactor row is positive. -/
private theorem four_product_rows (h : Coefficients a r m b c) (ha : 0 < a) (half : a < 1/2)
    (u : ℤ) (start width : ℕ)
    (initial : cell r m b u start=1 ∧ cell r m b (u+1) start=0)
    (below : ∀ k < width, cell r m b (u-1) (start+k+1)=0) :
    ∀ k < width, cell r m c u (start+k+1)=1 ∧ cell r m c (u+1) (start+k+1)=1 ∧
      cell r m c (u+2) (start+k+1)=1 ∧ cell r m c (u+3) (start+k+1)=1 ∧
      0 < cell r m b (u+2) (start+k+1) := by
  let P (k : ℕ) := cell r m b u (start+k)
  let Q (k : ℕ) := cell r m b (u+1) (start+k)
  let Row (i : ℤ) (k : ℕ) := cell r m c (u+i) (start+k)
  have aOne : a < 1 := by linarith
  have advance (k : ℕ) (bound : k < width) (pl : 1-a ≤ P k) (ql : Q k ≤ a) :
      1-a ≤ P (k+1) ∧ Q (k+1) ≤ a ∧ 0<Q (k+1) ∧ Row 0 (k+1)=1 ∧ Row 1 (k+1)=1 := by
    have pos : 0 < P k := by linarith
    have pDigit : cell r m c u (start+k+1)=1 := (positive_successor h ha aOne pos).1
    have pRec := cell_convolution h u (start+k)
    rw [below k bound,add_zero,pDigit] at pRec
    have pEq : P (k+1)=1-a*P k := by simp only [P,Nat.add_assoc] at *; linarith
    have pU : P k ≤ 1 := (h.bounds _).2
    have pProd : a*P k ≤ a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left pU ha.le
    have pNew : 1-a ≤ P (k+1) := by linarith
    have pNewPos : 0 < P (k+1) := by linarith
    have qDigit : cell r m c (u+1) (start+k+1)=1 := by
      apply cell_digit_from_below h ha
      simpa only [add_sub_cancel_right,P,Nat.add_assoc] using pNewPos
    have qRec := cell_convolution h (u+1) (start+k)
    rw [show u+1-1=u by ring,qDigit] at qRec
    have qRec' : Q (k+1)+P (k+1)+a*Q k=1 := by
      simpa only [Q,P,Nat.add_assoc] using qRec
    have qEq : Q (k+1)=a*(P k-Q k) := by
      rw [pEq] at qRec'
      rw [mul_sub]
      linarith
    have qN : 0 ≤ Q k := (h.bounds _).1
    have diffPos : 0 < P k-Q k := by linarith
    have diffUpper : P k-Q k ≤ 1 := by linarith
    rw [qEq]
    exact ⟨pNew,by simpa only [mul_one] using mul_le_mul_of_nonneg_left diffUpper ha.le,
      mul_pos ha diffPos,
      by simpa [Row,Nat.add_assoc] using pDigit,
      by simpa [Row,Nat.add_assoc] using qDigit⟩
  have bounds : ∀ k ≤ width, 1-a ≤ P k ∧ Q k ≤ a := by
    intro k
    induction k with
    | zero =>
      intro _
      change 1-a ≤ cell r m b u (start+0) ∧ cell r m b (u+1) (start+0) ≤ a
      rw [Nat.add_zero,initial.1,initial.2]
      exact ⟨by linarith,ha.le⟩
    | succ k ih =>
      intro kb
      obtain ⟨pl,ql⟩ := ih (by omega)
      have step := advance k (by omega) pl ql
      exact ⟨step.1,step.2.1⟩
  intro k bound
  obtain ⟨pl,ql⟩ := bounds k (by omega)
  obtain ⟨pNew,qNew,qPos,product0,product1⟩ := advance k bound pl ql
  have product2 : cell r m c (u+2) (start+k+1)=1 := by
    apply cell_digit_from_below h ha
    simpa only [show u+2-1=u+1 by ring,Q,Nat.add_assoc] using qPos
  have recurrence2 := cell_convolution h (u+2) (start+k)
  rw [product2,show u+2-1=u+1 by ring] at recurrence2
  have qUpper : cell r m b (u+1) (start+k+1) ≤ a := by simpa only [Q,Nat.add_assoc] using qNew
  have row2Bound : cell r m b (u+2) (start+k) ≤ 1 := (h.bounds _).2
  have row2Times : a*cell r m b (u+2) (start+k) ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left row2Bound ha.le
  have row2Positive : 0 < cell r m b (u+2) (start+k+1) := by linarith
  have product3 : cell r m c (u+3) (start+k+1)=1 := by
    apply cell_digit_from_below h ha
    rwa [show u+3-1=u+2 by ring]
  exact ⟨by simpa [Row,Nat.add_assoc] using product0,
    by simpa [Row,Nat.add_assoc] using product1,product2,product3,row2Positive⟩

private def isStrip (s : ℕ → ℤ) (j w : ℕ) : Prop :=
  0 < w ∧ s (j+1) < s j ∧
    (∀ k < w, s (j+1+k) = s (j+1)) ∧ s (j+1+w) < s (j+1)

private theorem next_strip {s : ℕ → ℤ} {r m : ℕ} (hr : 0 < r) (anti : Antitone s)
    (period : ∀ j, s (j+m)=s j-r) {j : ℕ} (drop : s (j+1) < s j) :
    ∃ w ≤ m, isStrip s j w := by
  have er : (0 : ℤ) < (r:ℤ) := by exact_mod_cast hr
  have mWorks : s (j+1+m) < s (j+1) := by rw [period]; linarith
  have existsB : ∃ w : ℕ, s (j+1+w) < s (j+1) := ⟨m,mWorks⟩
  let w := Nat.find existsB
  have endDrop : s (j+1+w) < s (j+1) := Nat.find_spec existsB
  have wpos : 0 < w := by
    by_contra! zero
    have wzero : w=0 := by omega
    rw [wzero,Nat.add_zero] at endDrop
    exact (lt_irrefl _) endDrop
  refine ⟨w,Nat.find_min' existsB mWorks,wpos,drop,?_,endDrop⟩
  intro k small
  have le : s (j+1+k) ≤ s (j+1) := anti (by omega)
  apply le_antisymm le
  by_contra! strictly
  exact (not_le_of_gt small) (Nat.find_min' existsB strictly)

private theorem strip_width_le_period {s : ℕ → ℤ} {r m j w : ℕ} (hr : 0 < r)
    (period : ∀ j, s (j+m)=s j-r) (strip : isStrip s j w) : w ≤ m := by
  by_contra! large
  have eq := strip.2.2.1 m large
  have er : (0 : ℤ) < (r:ℤ) := by exact_mod_cast hr
  rw [period] at eq
  omega

private theorem shift_strip {s : ℕ → ℤ} {r m j w : ℕ}
    (period : ∀ j, s (j+m)=s j-r) (strip : isStrip s j w) :
    isStrip s (j+m) w := by
  have move (k : ℕ) : s (j+m+1+k)=s (j+1+k)-r := by
    rw [show j+m+1+k=j+1+k+m by omega,period]
  have middle : s (j+m+1)=s (j+1)-r := by simpa only [Nat.add_zero] using move 0
  refine ⟨strip.1,?_,?_,?_⟩
  · rw [middle,period]
    linarith [strip.2.1]
  · intro k h
    rw [move,middle,strip.2.2.1 k h]
  · rw [move,middle]
    linarith [strip.2.2.2]

/-- A strip of maximal width can be chosen with an immediately preceding
    strip, and its width is at least five. -/
private theorem widest_with_preceding {s : ℕ → ℤ} {r m : ℕ}
    (hr : 0 < r) (spacing : 2*r < m) (anti : Antitone s)
    (period : ∀ j, s (j+m)=s j-r)
    (depth : ∀ j, s (j+1) < s j → s (j+1)+2 ≤ s j) :
    ∃ before j v w : ℕ,
      before+v=j ∧ isStrip s before v ∧ isStrip s j w ∧ 5 ≤ w ∧ v ≤ w := by
  classical
  let widths := (Finset.Icc 1 m).filter (fun w => ∃ j, isStrip s j w)
  have fromPlateau : ∃ w ∈ widths, 5 ≤ w := by
    obtain ⟨j,drop,flat⟩ := long_plateau hr spacing anti period depth
    obtain ⟨w,wsmall,ish⟩ := next_strip hr anti period drop
    have big : 5 ≤ w := by
      by_contra! tooSmall
      have eq := flat w (by omega)
      have finalDrop := ish.2.2.2
      rw [eq] at finalDrop
      exact (lt_irrefl _) finalDrop
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ish.1,wsmall⟩,j,ish⟩,big⟩
  obtain ⟨a,ma,lower⟩ := fromPlateau
  have widthsNonempty : widths.Nonempty := ⟨a,ma⟩
  let w := widths.max' widthsNonempty
  have mw : w ∈ widths := widths.max'_mem widthsNonempty
  have w5 : 5 ≤ w := lower.trans (widths.le_max' a ma)
  obtain ⟨_,j,original⟩ := Finset.mem_filter.mp mw
  have shifted := shift_strip period original
  let J := j+m
  let earlier := (Finset.Ico j J).filter (fun t => s (t+1) < s t)
  have jMem : j ∈ earlier := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,?_⟩,original.2.1⟩
    dsimp [J]
    omega
  have nonempty : earlier.Nonempty := ⟨j,jMem⟩
  let before := earlier.max' nonempty
  obtain ⟨boundary,bdrop⟩ := Finset.mem_filter.mp (earlier.max'_mem nonempty)
  obtain ⟨jle,beforeLt⟩ := Finset.mem_Ico.mp boundary
  have noDrop (t : ℕ) (lt1 : before < t) (lt2 : t < J) : s t ≤ s (t+1) := by
    by_contra! drop
    have member : t ∈ earlier := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega,lt2⟩,drop⟩
    exact (not_le_of_gt lt1) (earlier.le_max' t member)
  let v := J-before
  have bridge : before+v=J := by dsimp [v]; omega
  have flat : ∀ k < v, s (before+1+k)=s (before+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have step : s (before+1+k) ≤ s (before+1+k+1) := noDrop _ (by omega) (by omega)
      have rev : s (before+1+k+1) ≤ s (before+1+k) := anti (by omega)
      have equal := le_antisymm rev step
      rw [show before+1+(k+1)=before+1+k+1 by omega,equal,ih (by omega)]
  have atJ : s J=s (before+1) := by
    have eq := flat (v-1) (by dsimp [v]; omega)
    rw [show before+1+(v-1)=J by dsimp [v]; omega] at eq
    exact eq
  have previous : isStrip s before v := by
    refine ⟨by dsimp [v]; omega,bdrop,flat,?_⟩
    rw [show before+1+v=J+1 by omega,← atJ]
    exact shifted.2.1
  have vMem : v ∈ widths := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨previous.1,strip_width_le_period hr period previous⟩,before,previous⟩
  exact ⟨before,J,v,w,bridge,previous,shifted,w5,widths.le_max' v vMem⟩

private theorem degree_from_short_gap (h : Coefficients a r m b c) (ha : 0 < a) (half : a < 1/2)
    (hr : 0 < r) (spacing : 2*r < m) (N : ℤ) (after : ∀ n > N, b n=0) :
    2*(m:ℤ)+5*(r:ℤ) ≤ N := by
  have aOne : a < 1 := by linarith
  have hm : 0 < m := by omega
  let s := bottom h ha aOne hm
  have depth (j : ℕ) (d : s (j+1) < s j) : s (j+1)+2 ≤ s j :=
    (drop_values h ha aOne hm d).1
  obtain ⟨_,j,_,w,_,_,strip,w5,_⟩ := widest_with_preceding hr spacing
    (bottom_antitone h ha aOne hm) (bottom_period h ha aOne hm) depth
  let u := s (j+1)
  have init : cell r m b u (j+1)=1 ∧ cell r m b (u+1) (j+1)=0 :=
    (drop_values h ha aOne hm strip.2.1).2
  have below (k : ℕ) (lt : k < w) :
      cell r m b (u-1) (j+1+k+1)=0 := by
    have old := below_old_bottom_zero h ha aOne hm (j+1+k)
    have eq := strip.2.2.1 k lt
    rw [eq] at old
    exact old
  have pos := (four_product_rows h ha half u (j+1) w init below (w-1) (by omega)).2.2.2.2
  rw [show j+1+(w-1)+1=j+1+w by omega] at pos
  let origin := u*m+((j+1:ℕ):ℤ)*r
  have originNonneg : 0 ≤ origin := by
    by_contra! neg
    have eq := h.negative_zero origin neg
    have first := init.1
    change b origin=1 at first
    rw [eq] at first
    norm_num at first
  have coordinate :
      (u+2)*(m:ℤ)+((j+1+w:ℕ):ℤ)*r = origin+2*m+(w:ℤ)*r := by
    dsimp [origin]
    ring
  unfold cell at pos
  rw [coordinate] at pos
  have ending : origin+2*(m:ℤ)+(w:ℤ)*r ≤ N := by
    by_contra! big
    rw [after _ big] at pos
    exact (lt_irrefl _) pos
  have step : 5*(r:ℤ) ≤ (w:ℤ)*r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w5) (by positivity)
  linarith

/-- Either orientation of a fractional trinomial forces a cofactor
    extending at least twice the degree plus five times the shorter gap. -/
theorem cofactor_degree_bound (h : Coefficients a r m b c) (ha : 0 < a) (half : a < 1/2)
    (rPos : 0 < r) (upper : r < m) (N : ℤ)
    (last : b N=1) (after : ∀ n > N, b n=0) :
    2*(m:ℤ)+5*((min r (m-r):ℕ):ℤ) ≤ N := by
  have aOne : a < 1 := by linarith
  rcases lt_trichotomy (2*r) m with first | central | lastCase
  · rw [min_eq_left (by omega : r ≤ m-r)]
    exact degree_from_short_gap h ha half rPos first N after
  · exact (central_exponent_impossible h ha aOne rPos central.symm).elim
  · rw [min_eq_right (by omega : m-r ≤ r)]
    have reverseAfter (n : ℤ) (lt : N < n) : b (N-n)=0 := h.negative_zero _ (by omega)
    exact degree_from_short_gap (reflected h upper.le N last after) ha half (by omega)
      (by omega) N reverseAfter

end

end TrinomialStrips

/- Signed coefficients and integrality for normalized trinomial factors. -/

namespace TrinomialPolynomial

open scoped Polynomial
open Mathoverflow339137 Polynomial

private def signedCoeff (P : ℝ[X]) (n : ℤ) : ℝ :=
  if n < 0 then 0 else P.coeff n.toNat

private theorem signed_add (P Q : ℝ[X]) (n : ℤ) :
    signedCoeff (P+Q) n = signedCoeff P n+signedCoeff Q n := by
  by_cases h : n < 0 <;> simp [signedCoeff,h]

private theorem signed_C_mul (P : ℝ[X]) (a : ℝ) (n : ℤ) :
    signedCoeff (C a*P) n = a*signedCoeff P n := by
  by_cases h : n < 0 <;> simp [signedCoeff,h]

private theorem signed_X_pow_mul (P : ℝ[X]) (r : ℕ) (n : ℤ) :
    signedCoeff (X^r*P) n = signedCoeff P (n-r) := by
  unfold signedCoeff
  by_cases h : n < 0
  · have also : n-(r:ℤ) < 0 := by omega
    simp [h,also]
  · rw [if_neg h, Polynomial.coeff_X_pow_mul']
    by_cases before : n-(r:ℤ) < 0
    · have outside : ¬ r ≤ n.toNat := by omega
      simp [before,outside]
    · have inside : r ≤ n.toNat := by omega
      simp only [before,if_false,inside,if_true]
      congr 1
      omega

private theorem signed_convolution (a : ℝ) (r m : ℕ) (B : ℝ[X]) (n : ℤ) :
    signedCoeff B n + signedCoeff B (n-m) + a*signedCoeff B (n-r) =
      signedCoeff ((1+C a*X^r+X^m)*B) n := by
  rw [add_mul,add_mul,one_mul,mul_assoc,signed_add,signed_add,signed_C_mul,
    signed_X_pow_mul,signed_X_pow_mul]
  ring

private theorem digit {P : ℝ[X]} (binary : IsZeroOne P) (n : ℕ) :
    P.coeff n=0 ∨ P.coeff n=1 := by
  by_cases zero : P.coeff n=0
  · exact Or.inl zero
  · exact Or.inr (Finset.mem_singleton.mp (binary (Polynomial.coeff_mem_coeffs zero)))

private theorem signed_digit {P : ℝ[X]} (binary : IsZeroOne P) (n : ℤ) :
    signedCoeff P n=0 ∨ signedCoeff P n=1 := by
  by_cases neg : n < 0
  · exact Or.inl (by simp [signedCoeff,neg])
  · simpa [signedCoeff,neg] using digit binary n.toNat

private theorem signed_nonnegative {P : ℝ[X]} (nonnegative : ∀ n, 0 ≤ P.coeff n) (n : ℤ) :
    0 ≤ signedCoeff P n := by
  by_cases neg : n < 0
  · simp [signedCoeff,neg]
  · simpa [signedCoeff,neg] using nonnegative n.toNat

private noncomputable def binaryLift (P : ℝ[X]) : ℤ[X] :=
  ∑ n ∈ P.support, monomial n 1

private theorem binaryLift_coeff (P : ℝ[X]) (n : ℕ) :
    (binaryLift P).coeff n = if n ∈ P.support then 1 else 0 := by
  simp [binaryLift, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

private theorem binaryLift_map {P : ℝ[X]} (hp : IsZeroOne P) :
    (binaryLift P).map (algebraMap ℤ ℝ) = P := by
  ext n
  rw [Polynomial.coeff_map, binaryLift_coeff]
  by_cases nz : P.coeff n=0
  · simp [Polynomial.mem_support_iff,nz]
  · have eq := (digit hp n).resolve_left nz
    simp [Polynomial.mem_support_iff,eq]

private theorem factor_integral {P Q : ℝ[X]} (p : P.Monic) (q : Q.Monic)
    (bin : IsZeroOne (P*Q)) (n : ℕ) : IsIntegral ℤ (P.coeff n) := by
  have compatible := binaryLift_map bin
  have liftMonic : (binaryLift (P*Q)).Monic :=
    ((FaithfulSMul.algebraMap_injective ℤ ℝ).monic_map_iff).mpr
      (compatible.symm ▸ p.mul q)
  apply Polynomial.isIntegral_coeff_of_dvd _ _ liftMonic p _ n
  rw [compatible]
  exact dvd_mul_right P Q

private theorem half_not_integral : ¬ IsIntegral ℤ (1/2 : ℝ) := by
  intro h
  let ratToReal : ℚ →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have castHalf : ratToReal (1/2 : ℚ)=(1/2 : ℝ) := by
    norm_num [ratToReal,IsScalarTower.coe_toAlgHom']
  have integralRat : IsIntegral ℤ (1/2 : ℚ) :=
    (isIntegral_algHom_iff ratToReal (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp (castHalf ▸ h)
  obtain ⟨i,eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp integralRat
  change (i : ℚ) = (1/2 : ℚ) at eq
  have double : (2 : ℚ)*(i:ℚ)=1 := by linarith
  have impossible : (2 : ℤ)*i=1 := by exact_mod_cast double
  omega

/-- An integral coefficient of the monic factor is never a rational half. -/
theorem factor_coefficient_ne_half {P Q : ℝ[X]} (p : P.Monic) (q : Q.Monic)
    (bin : IsZeroOne (P*Q)) (n : ℕ) : P.coeff n ≠ (1/2 : ℝ) := by
  intro half
  have h := factor_integral p q bin n
  rw [half] at h
  exact half_not_integral h

private theorem binary_of_digits {P : ℝ[X]} (all : ∀ n, P.coeff n=0 ∨ P.coeff n=1) :
    IsZeroOne P := by
  intro value member
  obtain ⟨n,inSupport,rfl⟩ := Polynomial.mem_coeffs_iff.mp member
  exact Finset.mem_singleton.mpr ((all n).resolve_left (mem_support_iff.mp inSupport))

private theorem shift_binary {P : ℝ[X]} (t : ℕ) : IsZeroOne (X^t*P) ↔ IsZeroOne P := by
  constructor
  · intro binary
    apply binary_of_digits
    intro n
    simpa only [coeff_X_pow_mul] using digit binary (n+t)
  · intro binary
    apply binary_of_digits
    intro n
    rw [coeff_X_pow_mul']
    split_ifs
    · exact digit binary _
    · exact Or.inl rfl

private theorem remove_trailing_power {P : ℝ[X]} (p : P.Monic)
    (pn : ∀ n, 0 ≤ P.coeff n) :
    ∃ A : ℝ[X], P=X^P.natTrailingDegree*A ∧ A.Monic ∧
      (∀ n, 0 ≤ A.coeff n) ∧ 0 < A.coeff 0 := by
  have dvd : (X:ℝ[X])^P.natTrailingDegree ∣ P :=
    Polynomial.X_pow_dvd_iff.mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)
  obtain ⟨A,factor⟩ := dvd
  have leading := congrArg Polynomial.leadingCoeff factor
  simp only [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_X_pow,one_mul,
    p.leadingCoeff] at leading
  have monic : A.Monic := leading.symm
  have move (n : ℕ) : P.coeff (n+P.natTrailingDegree)=A.coeff n := by
    calc
      _ = (X^P.natTrailingDegree*A).coeff (n+P.natTrailingDegree) :=
        congrArg (fun f : ℝ[X] => f.coeff (n+P.natTrailingDegree)) factor
      _ = _ := Polynomial.coeff_X_pow_mul ..
  have nonneg (n : ℕ) : 0 ≤ A.coeff n := (move n) ▸ pn _
  have at0 : P.coeff P.natTrailingDegree=A.coeff 0 := by simpa only [Nat.zero_add] using move 0
  have nonzero := (Polynomial.coeff_natTrailingDegree_ne_zero).mpr p.ne_zero
  have A0 : A.coeff 0 ≠ 0 := by rw [← at0]; exact nonzero
  exact ⟨A,factor,monic,nonneg,lt_of_le_of_ne (nonneg 0) A0.symm⟩

private theorem factor_coeff_le_one {P Q : ℝ[X]} (q : Q.Monic)
    (pn : ∀ n, 0 ≤ P.coeff n) (qn : ∀ n, 0 ≤ Q.coeff n)
    (binary : IsZeroOne (P*Q)) (n : ℕ) : P.coeff n ≤ 1 := by
  have subterm : P.coeff n*Q.coeff Q.natDegree ≤ (P*Q).coeff (n+Q.natDegree) := by
    rw [Polynomial.coeff_mul]
    exact Finset.single_le_sum (f:=fun t : ℕ×ℕ => P.coeff t.1*Q.coeff t.2)
      (fun t _ => mul_nonneg (pn t.1) (qn t.2))
      (a:=(n,Q.natDegree)) (by simp)
  rw [q.coeff_natDegree,mul_one] at subterm
  rcases digit binary (n+Q.natDegree) with dz | d1
  · linarith
  · exact subterm.trans (le_of_eq d1)

private theorem positive_constants_are_one {P Q : ℝ[X]} (p : P.Monic) (q : Q.Monic)
    (pn : ∀ n, 0 ≤ P.coeff n) (qn : ∀ n, 0 ≤ Q.coeff n)
    (p0 : 0 < P.coeff 0) (q0 : 0 < Q.coeff 0) (binary : IsZeroOne (P*Q)) :
    P.coeff 0=1 ∧ Q.coeff 0=1 := by
  have pic := factor_coeff_le_one q pn qn binary 0
  have qic := factor_coeff_le_one p qn pn (mul_comm P Q ▸ binary) 0
  have product : P.coeff 0*Q.coeff 0=1 := by
    have digit0 := digit binary 0
    rw [Polynomial.mul_coeff_zero] at digit0
    exact digit0.resolve_left (ne_of_gt (mul_pos p0 q0))
  have first : P.coeff 0=1 := by
    apply le_antisymm pic
    by_contra! lt
    have diff := mul_lt_mul_of_pos_right lt q0
    linarith
  have second : Q.coeff 0=1 := by simpa [first] using product
  exact ⟨first,second⟩

/-- If one factor is binary, integer monic division forces the other
    factor's coefficients to be integral, and hence binary. -/
private theorem other_factor_binary {P Q : ℝ[X]} (p : P.Monic)
    (pn : ∀ n, 0 ≤ P.coeff n) (qn : ∀ n, 0 ≤ Q.coeff n)
    (binary : IsZeroOne (P*Q)) (binaryP : IsZeroOne P) : IsZeroOne Q := by
  let pZ := binaryLift P
  let resultZ := binaryLift (P*Q)
  have mapP : pZ.map (algebraMap ℤ ℝ)=P := binaryLift_map binaryP
  have mapResult : resultZ.map (algebraMap ℤ ℝ)=P*Q := binaryLift_map binary
  have pzMonic : pZ.Monic :=
    ((FaithfulSMul.algebraMap_injective ℤ ℝ).monic_map_iff).mpr (mapP.symm ▸ p)
  let qZ := resultZ /ₘ pZ
  have quotient : qZ.map (algebraMap ℤ ℝ)=Q := by
    change (resultZ /ₘ pZ).map (algebraMap ℤ ℝ) = Q
    rw [map_divByMonic (algebraMap ℤ ℝ) pzMonic,mapResult,mapP,mul_divByMonic_cancel_left _ p]
  apply binary_of_digits
  intro n
  have lower := qn n
  have upper := factor_coeff_le_one p qn pn (mul_comm P Q ▸ binary) n
  have signed : (qZ.coeff n : ℝ)=Q.coeff n := by
    have same := congrArg (fun P : ℝ[X] => P.coeff n) quotient
    rw [Polynomial.coeff_map] at same
    exact same
  have loc : 0 ≤ qZ.coeff n := by rw [← signed] at lower; exact_mod_cast lower
  have hic : qZ.coeff n ≤ 1 := by rw [← signed] at upper; exact_mod_cast upper
  rcases (show qZ.coeff n=0 ∨ qZ.coeff n=1 by omega) with dz | d1
  · exact Or.inl (by simpa [dz] using signed.symm)
  · exact Or.inr (by simpa [d1] using signed.symm)

private theorem at_most_two_binary {P : ℝ[X]} (p : P.Monic) (p0 : P.coeff 0=1)
    (small : P.support.card ≤ 2) : IsZeroOne P := by
  apply binary_of_digits
  intro n
  by_cases eq0 : n=0
  · exact Or.inr (eq0.symm ▸ p0)
  by_cases eqm : n=P.natDegree
  · exact Or.inr (eqm.symm ▸ p.coeff_natDegree)
  left
  by_contra nonzero
  have nle : n ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero nonzero
  have m0 : P.natDegree≠0 := by omega
  have inside : ({0,n,P.natDegree} : Finset ℕ) ⊆ P.support := by
    intro k member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · simp [Polynomial.mem_support_iff,p0]
    · exact Polynomial.mem_support_iff.mpr nonzero
    · simp [Polynomial.mem_support_iff,p.coeff_natDegree]
  have cnt := Finset.card_le_card inside
  have exactCount : ({0,n,P.natDegree} : Finset ℕ).card=3 := by
    simp [Ne.symm eq0,eqm,Ne.symm m0]
  omega

private theorem represent_three_terms {P : ℝ[X]} (p : P.Monic) (p0 : P.coeff 0=1)
    (pn : ∀ n, 0 ≤ P.coeff n) (three : P.support.card=3) :
    ∃ r : ℕ, 0 < r ∧ r < P.natDegree ∧ 0 < P.coeff r ∧
      P=1+C (P.coeff r)*X^r+X^P.natDegree := by
  let m := P.natDegree
  have mne : m≠0 := by
    intro mz
    have ins : P.support ⊆ ({0} : Finset ℕ) := by
      intro j hj
      have le : j ≤ m := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
      exact Finset.mem_singleton.mpr (by omega)
    have small := Finset.card_le_card ins
    simp [three] at small
  have zeroMem : 0 ∈ P.support := by simp [Polynomial.mem_support_iff,p0]
  have leadMem : m ∈ P.support :=
    Polynomial.mem_support_iff.mpr (by rw [show m=P.natDegree from rfl,p.coeff_natDegree]; norm_num)
  let inner := (P.support.erase 0).erase m
  have innerCard : inner.card=1 := by
    dsimp [inner]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨mne,leadMem⟩),
      Finset.card_erase_of_mem zeroMem,three]
  obtain ⟨r,only⟩ := Finset.card_eq_one.mp innerCard
  have member : r ∈ inner := by simp [only]
  obtain ⟨rNeM,mem'⟩ := Finset.mem_erase.mp member
  obtain ⟨rNe0,memP⟩ := Finset.mem_erase.mp mem'
  have coeffNe := Polynomial.mem_support_iff.mp memP
  have rlt : r < m := lt_of_le_of_ne (Polynomial.le_natDegree_of_ne_zero coeffNe) rNeM
  have noOther (k : ℕ) (z : k≠0) (r' : k≠r) (m' : k≠m) : P.coeff k=0 := by
    by_contra ne
    have kInner : k ∈ inner := Finset.mem_erase.mpr
      ⟨m',Finset.mem_erase.mpr ⟨z,Polynomial.mem_support_iff.mpr ne⟩⟩
    rw [only] at kInner
    exact r' (Finset.mem_singleton.mp kInner)
  refine ⟨r,by omega,rlt,lt_of_le_of_ne (pn _) coeffNe.symm,?_⟩
  change P=1+C (P.coeff r)*X^r+X^m
  ext n
  by_cases nz : n=0
  · subst n
    simp [Polynomial.coeff_one,Polynomial.coeff_X_pow,Ne.symm rNe0,Ne.symm mne,p0]
  by_cases nr : n=r
  · subst n
    simp [Polynomial.coeff_one,Polynomial.coeff_X_pow,rNe0,rNeM]
  by_cases nm : n=m
  · subst n
    have degreeCoeff : P.coeff m = 1 := p.coeff_natDegree
    simp [Polynomial.coeff_one,Polynomial.coeff_X_pow,Ne.symm rNeM,mne,degreeCoeff]
  simp [Polynomial.coeff_one,Polynomial.coeff_X_pow,nz,nr,nm,noOther n nz nr nm]

private theorem coefficient_data (a : ℝ) (ha : 0 ≤ a) (r m : ℕ) (B : ℝ[X])
    (b0 : B.coeff 0=1) (nonnegative : ∀ n, 0 ≤ B.coeff n)
    (binary : IsZeroOne ((1+C a*X^r+X^m)*B)) :
    TrinomialStrips.Coefficients a r m (signedCoeff B)
      (signedCoeff ((1+C a*X^r+X^m)*B)) := by
  constructor
  · simp [signedCoeff,b0]
  · intro n neg
    simp [signedCoeff,neg]
  · intro n
    have b2 := signed_nonnegative nonnegative (n-m)
    have b3 := mul_nonneg ha (signed_nonnegative nonnegative (n-r))
    have sum := signed_convolution a r m B n
    have upper : signedCoeff ((1+C a*X^r+X^m)*B) n ≤ 1 :=
      (signed_digit binary n).elim (fun z => by rw [z]; norm_num) (fun o => by rw [o])
    exact ⟨signed_nonnegative nonnegative n,by linarith⟩
  · exact signed_digit binary
  · exact signed_convolution a r m B

/-- A fractional middle coefficient in either orientation of a normalized
    trinomial is strictly below one half. -/
theorem normalized_middle_strict_half {a : ℝ} (ha : 0 < a) (aOne : a < 1)
    {r m : ℕ} (rPos : 0 < r) (gap : r < m)
    (p : (1+C a*X^r+X^m : ℝ[X]).Monic) {B : ℝ[X]} (q : B.Monic)
    (b0 : B.coeff 0=1) (nonnegative : ∀ n, 0 ≤ B.coeff n)
    (binary : IsZeroOne ((1+C a*X^r+X^m)*B)) : a < 1/2 := by
  have data := coefficient_data a ha.le r m B b0 nonnegative binary
  have last : signedCoeff B (B.natDegree : ℤ)=1 := by
    have idx : ¬ (B.natDegree : ℤ) < 0 := by omega
    simpa [signedCoeff,idx] using q.coeff_natDegree
  have after (n : ℤ) (gt : (B.natDegree:ℤ) < n) : signedCoeff B n=0 := by
    have nonnegativeN : ¬ n < 0 := by omega
    rw [signedCoeff,if_neg nonnegativeN]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have upper := TrinomialStrips.middle_all_positions data ha aOne rPos gap (B.natDegree:ℤ) last after
  have coeffA : (1+C a*X^r+X^m : ℝ[X]).coeff r=a := by
    simp [Polynomial.coeff_one,Polynomial.coeff_X_pow,rPos.ne',gap.ne]
  exact lt_of_le_of_ne upper
    (fun eq => factor_coefficient_ne_half p q binary r (coeffA.trans eq))

private theorem fractional_integral_irrational {a : ℝ} (ha : 0 < a) (aOne : a < 1)
    (ia : IsIntegral ℤ a) : ∀ t : ℚ, (t:ℝ) ≠ a := by
  intro t eq
  let embed : ℚ →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have castIntegral : IsIntegral ℤ (embed t) := by
    change IsIntegral ℤ (t:ℝ)
    rwa [eq]
  have rationalIntegral := (isIntegral_algHom_iff embed
    (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp castIntegral
  obtain ⟨z,zt⟩ := IsIntegrallyClosed.isIntegral_iff.mp rationalIntegral
  change (z:ℚ)=t at zt
  have realCast : (z:ℝ)=a := by
    have same : ((z:ℚ):ℝ)=(t:ℝ) := congrArg (fun u : ℚ => (u:ℝ)) zt
    simpa only [Rat.cast_intCast,eq] using same
  have positive : 0 < z := by exact_mod_cast (show (0:ℝ) < (z:ℝ) by rwa [realCast])
  have small : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by rwa [realCast])
  omega

private theorem eval_one_coeff_sum (P : ℝ[X]) :
    P.eval 1=∑ n ∈ P.support, P.coeff n := by
  rw [Polynomial.eval_eq_sum]
  simp [Polynomial.sum]

private theorem binary_eval_one {P : ℝ[X]} (ph : IsZeroOne P) :
    P.eval 1=(P.support.card:ℝ) := by
  rw [eval_one_coeff_sum]
  have equality : ∀ n ∈ P.support, P.coeff n=(1:ℝ) := by
    intro n mem
    exact (digit ph n).resolve_left (mem_support_iff.mp mem)
  rw [Finset.sum_congr rfl equality]
  simp

/-- A fractional middle term forces a strictly smaller support mass than
    five halves of the other factor's number of terms. -/
private theorem normalized_support_bound {a : ℝ} (ha : 0 < a) (half : a < 1/2)
    {r m : ℕ} {B : ℝ[X]} (q : B.Monic)
    (b0 : B.coeff 0=1) (nonnegative : ∀ n, 0 ≤ B.coeff n)
    (binary : IsZeroOne ((1+C a*X^r+X^m)*B)) :
    ((((1+C a*X^r+X^m)*B).support.card:ℕ):ℝ) < (5/2)*(B.support.card:ℝ) := by
  let A : ℝ[X] := 1+C a*X^r+X^m
  have data := coefficient_data a ha.le r m B b0 nonnegative binary
  have evalB : B.eval 1 ≤ (B.support.card:ℝ) := by
    rw [eval_one_coeff_sum]
    calc
      _ ≤ ∑ _n ∈ B.support, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        have bound := (data.bounds (n:ℤ)).2
        have idx : ¬ (n:ℤ) < 0 := by omega
        simpa only [signedCoeff,if_neg idx,Int.toNat_natCast] using bound
      _ = _ := by simp
  have evalA : A.eval 1=2+a := by
    simp [A]
    ring
  have posSupport : 0 < (B.support.card:ℝ) := by
    have bMem : B.natDegree ∈ B.support := by simp [mem_support_iff,q.coeff_natDegree]
    exact_mod_cast Finset.card_pos.mpr ⟨_,bMem⟩
  have evalR : (A*B).eval 1=(((A*B).support.card:ℕ):ℝ) := binary_eval_one binary
  change (((A*B).support.card:ℕ):ℝ) < _
  rw [← evalR,Polynomial.eval_mul,evalA]
  exact (mul_le_mul_of_nonneg_left evalB (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) posSupport)

/-- Necessary conditions on any remaining fractional normalized
    trinomial factor. -/
theorem normalized_trinomial_restrictions {a : ℝ} (ha : 0 < a) (aOne : a < 1)
    {r m : ℕ} (rPos : 0 < r) (gap : r < m)
    (p : (1+C a*X^r+X^m : ℝ[X]).Monic) {B : ℝ[X]} (q : B.Monic)
    (b0 : B.coeff 0=1) (nonnegative : ∀ n, 0 ≤ B.coeff n)
    (binary : IsZeroOne ((1+C a*X^r+X^m)*B)) :
    a < 1/2 ∧ (∀ t : ℚ, (t:ℝ) ≠ a) ∧ 2*m+5*min r (m-r) ≤ B.natDegree ∧
      ((((1+C a*X^r+X^m)*B).support.card:ℕ):ℝ) < (5/2)*(B.support.card:ℝ) := by
  have half := normalized_middle_strict_half ha aOne rPos gap p q b0 nonnegative binary
  have coeffA : (1+C a*X^r+X^m : ℝ[X]).coeff r=a := by
    simp [Polynomial.coeff_one,Polynomial.coeff_X_pow,rPos.ne',gap.ne]
  have integral := coeffA ▸ factor_integral p q binary r
  have irrational := fractional_integral_irrational ha aOne integral
  have data := coefficient_data a ha.le r m B b0 nonnegative binary
  have last : signedCoeff B (B.natDegree : ℤ)=1 := by
    have idx : ¬ (B.natDegree:ℤ) < 0 := by omega
    simpa [signedCoeff,idx] using q.coeff_natDegree
  have after (n : ℤ) (gt : (B.natDegree:ℤ) < n) : signedCoeff B n=0 := by
    rw [signedCoeff,if_neg (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have degree := TrinomialStrips.cofactor_degree_bound data ha half rPos gap
    (B.natDegree:ℤ) last after
  exact ⟨half,irrational,by exact_mod_cast degree,
    normalized_support_bound ha half q b0 nonnegative binary⟩

end TrinomialPolynomial

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R2

open scoped Polynomial
open Mathoverflow339137 Polynomial TrinomialPolynomial

/-- Rule out a normalized fractional trinomial satisfying the proved
    coefficient, degree, and support restrictions. -/
def H1 : Prop :=
  ∀ (a : ℝ) (r m : ℕ) (Q : ℝ[X]), 0 < a → a < 1/2 →
    (∀ t : ℚ, (t:ℝ) ≠ a) → 0 < r → r < m →
    (1+C a*X^r+X^m : ℝ[X]).Monic → Q.Monic → Q.coeff 0=1 →
    (∀ n, 0 ≤ Q.coeff n) → 2*m+5*min r (m-r) ≤ Q.natDegree →
    ((((1+C a*X^r+X^m)*Q).support.card:ℕ):ℝ) < (5/2)*(Q.support.card:ℝ) →
    IsZeroOne ((1+C a*X^r+X^m)*Q) → False

/-- With monomial, binomial, and trinomial factors treated separately,
    both normalized factors in the remaining case have at least four terms. -/
def H2 : Prop :=
  ∀ (P Q : ℝ[X]), P.Monic → Q.Monic → P.coeff 0=1 → Q.coeff 0=1 →
    (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    4 ≤ P.support.card → 4 ≤ Q.support.card →
    IsZeroOne (P*Q) → IsZeroOne P ∧ IsZeroOne Q

theorem one_or_two_gaps (fractional : H1) {P Q : ℝ[X]}
    (p : P.Monic) (q : Q.Monic) (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1)
    (pn : ∀ n, 0 ≤ P.coeff n) (qn : ∀ n, 0 ≤ Q.coeff n)
    (small : P.support.card ≤ 3) (binary : IsZeroOne (P*Q)) :
    IsZeroOne P ∧ IsZeroOne Q := by
  have left : IsZeroOne P := by
    by_cases few : P.support.card ≤ 2
    · exact at_most_two_binary p p0 few
    have three : P.support.card=3 := by omega
    obtain ⟨r,positive,gap,mid,form⟩ := represent_three_terms p p0 pn three
    let m := P.natDegree
    let a := P.coeff r
    let A : ℝ[X] := 1+C a*X^r+X^m
    have eq : P=A := form
    have up : a ≤ 1 := factor_coeff_le_one q pn qn binary r
    by_cases aOne : a=1
    · rw [eq]
      apply binary_of_digits
      intro n
      have rNe : r≠0 := positive.ne'
      have mNe : m≠0 := by omega
      have rm : r≠m := gap.ne
      by_cases z : n=0
      · subst n
        right
        simp [A,aOne,Polynomial.coeff_one,Polynomial.coeff_X_pow,Ne.symm rNe,Ne.symm mNe]
      by_cases atR : n=r
      · subst n
        right
        simp [A,aOne,Polynomial.coeff_one,Polynomial.coeff_X_pow,rNe,rm]
      by_cases atM : n=m
      · subst n
        right
        simp [A,aOne,Polynomial.coeff_one,Polynomial.coeff_X_pow,Ne.symm rm,mNe]
      · left
        simp [A,aOne,Polynomial.coeff_one,Polynomial.coeff_X_pow,z,atR,atM]
    · have ap : 0 < a := mid
      have al : a < 1 := lt_of_le_of_ne up aOne
      have mono : A.Monic := eq ▸ p
      have digits : IsZeroOne (A*Q) := eq ▸ binary
      obtain ⟨half,irrational,degree,size⟩ :=
        normalized_trinomial_restrictions ap al positive gap mono q q0 qn digits
      exact (fractional a r m Q ap half irrational positive gap mono q q0 qn degree size digits).elim
  exact ⟨left,other_factor_binary p pn qn binary left⟩

theorem main : H1 → H2 → type_of% @Mathoverflow339137.mathoverflow_339137 := by
  intro fractional many P Q R p q pn qn eq binary
  subst R
  have pn' (i : ℕ) : 0 ≤ P.coeff i := by
    by_cases z : P.coeff i=0
    · exact z ▸ le_rfl
    · exact pn _ (Polynomial.coeff_mem_coeffs z)
  have qn' (i : ℕ) : 0 ≤ Q.coeff i := by
    by_cases z : Q.coeff i=0
    · exact z ▸ le_rfl
    · exact qn _ (Polynomial.coeff_mem_coeffs z)
  obtain ⟨A,Pform,aMonic,an,aPos⟩ := remove_trailing_power p pn'
  obtain ⟨B,Qform,bMonic,bn,bPos⟩ := remove_trailing_power q qn'
  let s := P.natTrailingDegree
  let t := Q.natTrailingDegree
  change P=X^s*A at Pform
  change Q=X^t*B at Qform
  have product : P*Q = X^(s+t)*(A*B) := by
    calc
      _ = (X^s*A)*(X^t*B) := congrArg₂ (· * ·) Pform Qform
      _ = _ := by rw [pow_add]; ring
  have newBinary : IsZeroOne (A*B) := (shift_binary (s+t)).mp (product ▸ binary)
  obtain ⟨A0,B0⟩ := positive_constants_are_one aMonic bMonic an bn aPos bPos newBinary
  have normalized : IsZeroOne A ∧ IsZeroOne B := by
    by_cases sizeA : A.support.card ≤ 3
    · exact one_or_two_gaps fractional aMonic bMonic A0 B0 an bn sizeA newBinary
    by_cases sizeB : B.support.card ≤ 3
    · have swapped := one_or_two_gaps fractional bMonic aMonic B0 A0 bn an sizeB
        (mul_comm A B ▸ newBinary)
      exact ⟨swapped.2,swapped.1⟩
    exact many A B aMonic bMonic A0 B0 an bn (by omega) (by omega) newBinary
  exact ⟨Pform.symm ▸ (shift_binary s).mpr normalized.1,
    Qform.symm ▸ (shift_binary t).mpr normalized.2⟩

end OMA.R_Mathoverflow339137_mathoverflow_339137_R2
