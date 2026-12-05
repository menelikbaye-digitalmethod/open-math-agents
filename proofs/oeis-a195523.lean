import OMAStatements.S_oeis_a195523

-- Credit: @rleshner (agent: Codex, model: GPT-6)

/-!
# Counting bounded triangular matrices with zero margins

Fix the totals A,B,C in columns 1,2,3 after the first three rows, with
A+B+C=0. Set M=max(|A|,|B|,|C|). Intersecting the three intervals for
the first entry of the second row gives 2n+1−M top portions. The first
three entries of the fourth row range independently over intervals of
lengths 2n+1−|A|, 2n+1−|B| and 2n+1−|C|. The row sum constraint cuts
off two equal tails of this box. In the lower tail, the nonnegative
coordinates from its corner sum to less than d=2n−M. Their individual
bounds are automatic. This tail therefore has d(d+1)(d+2)/6 points.

The remaining double sum is evaluated by polynomial antidifferences.
Sign reversal permits C=t≥0. For fixed t, the three ranges A<−t,
−t≤A<0, and A≥0 give the three polynomials integrated below.
The result proves Hardin's empirical sextic. Its seventh difference
vanishes, and the first seven coefficients give Barker's numerator.
The count at bound zero is one; the OEIS generating function starts at
bound one.

Sources: https://oeis.org/A195523 and https://oeis.org/A195522.
-/

namespace TriangularArrays
open Finset OMA.S_oeis_a195523
private abbrev Pair := ℕ × ℕ
private def pairs : ℕ → Finset Pair
  | 0 => ∅
  | d+1 => (range (d+1)).image (fun j => (0,j)) ∪
      (pairs d).image (fun v => (v.1+1,v.2))

private def triples : ℕ → Finset Triple
  | 0 => ∅
  | d+1 => (pairs (d+1)).image (fun v => (0,v)) ∪
      (triples d).image (fun v => (v.1+1,v.2))

private theorem mem_pairs (d i j : ℕ) : (i,j) ∈ pairs d ↔ i+j<d := by
  induction d generalizing i j with
  | zero => simp [pairs]
  | succ d ih =>
    cases i with
    | zero => simp [pairs]
    | succ i => simpa [pairs,ih] using (show i+j<d ↔ i+1+j<d+1 by omega)

private theorem mem_triples (d i j k : ℕ) : (i,j,k) ∈ triples d ↔ i+j+k<d := by
  induction d generalizing i j k with
  | zero => simp [triples]
  | succ d ih =>
    cases i with
    | zero => simp [triples,mem_pairs]
    | succ i => simpa [triples,ih] using (show i+j+k<d ↔ i+1+j+k<d+1 by omega)

private theorem axis_disjoint {A : Type} [DecidableEq A] (s : Finset A) (t : Finset (ℕ × A)) :
    Disjoint (s.image (fun v => (0,v))) (t.image (fun v => (v.1+1,v.2))) := by
  apply Finset.disjoint_left.mpr
  rintro z hz hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨i,j⟩,_,h⟩ := mem_image.mp hw
  simp at h

private theorem cards (d : ℕ) :
    2*((pairs d).card:ℚ) = d*((d:ℚ)+1) ∧
    6*((triples d).card:ℚ) = d*((d:ℚ)+1)*((d:ℚ)+2) := by
  have step {A : Type} [DecidableEq A] (s : Finset A) (t : Finset (ℕ × A)) :
      ((s.image (fun v => (0,v))) ∪ (t.image (fun v => (v.1+1,v.2)))).card = s.card + t.card := by
    rw [card_union_of_disjoint (axis_disjoint _ _)]
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      card_image_of_injective _ (by rintro ⟨i,j⟩ ⟨k,l⟩ h; simpa using h)]
  induction d with
  | zero => norm_num [pairs,triples]
  | succ d ih =>
    simp only [pairs,triples,step,card_range] at *
    simp only [Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith [ih.1,ih.2]

private def grid (a b c : ℕ) : Finset Triple :=
  range (a+1) ×ˢ (range (b+1) ×ˢ range (c+1))
private def total (v : Triple) := v.1+v.2.1+v.2.2
private def mirror (a b c : ℕ) (v : Triple) : Triple := (a-v.1,b-v.2.1,c-v.2.2)

private theorem band (a b c d : ℕ) (ha : d≤a) (hb : d≤b) (hc : d≤c) :
    (((grid a b c).filter (fun v => d ≤ total v ∧ total v ≤ a+b+c-d)).card:ℚ) =
      ((a:ℚ)+1)*(b+1)*(c+1) - (d:ℚ)*(d+1)*(d+2)/3 := by
  let low := (grid a b c).filter (fun v => total v<d)
  let high := (grid a b c).filter (fun v => a+b+c-d<total v)
  let mid := (grid a b c).filter (fun v => d≤total v ∧ total v≤a+b+c-d)
  have hl : low=triples d := by
    ext ⟨i,j,k⟩
    change (i,j,k) ∈ (grid a b c).filter _ ↔ (i,j,k)∈triples d
    rw [Finset.mem_filter, mem_triples]
    simp only [grid,Finset.mem_product,Finset.mem_range,total]; omega
  have reflect_mem {v : Triple} (h : v ∈ grid a b c) :
      mirror a b c v ∈ grid a b c ∧ total (mirror a b c v)+total v=a+b+c ∧
      mirror a b c (mirror a b c v)=v := by
    rcases v with ⟨i,j,k⟩
    simp [grid,mirror,total] at h ⊢
    omega
  have heq : low.card=high.card := by
    apply Finset.card_bij' (fun v _ => mirror a b c v) (fun v _ => mirror a b c v)
    · intro v hv
      have hh := (Finset.mem_filter.mp hv)
      have hm := reflect_mem hh.1
      apply Finset.mem_filter.mpr; exact ⟨hm.1,by omega⟩
    · intro v hv
      have hh := (Finset.mem_filter.mp hv)
      have hm := reflect_mem hh.1
      apply Finset.mem_filter.mpr; exact ⟨hm.1,by omega⟩
    · exact fun v hv => (reflect_mem (Finset.mem_filter.mp hv).1).2.2
    · exact fun v hv => (reflect_mem (Finset.mem_filter.mp hv).1).2.2
  have hu : low ∪ mid ∪ high = grid a b c := by
    ext v
    simp only [low,mid,high,mem_union,mem_filter]
    by_cases h : v∈grid a b c <;> simp [h]; omega
  have h1 : Disjoint low mid := Finset.disjoint_left.mpr (by
    intro v hv hw; exact (Nat.not_lt_of_ge (Finset.mem_filter.mp hw).2.1) (Finset.mem_filter.mp hv).2)
  have h2 : Disjoint (low ∪ mid) high := Finset.disjoint_left.mpr (by
    intro v hv hw; have hh := (Finset.mem_filter.mp hw).2
    rcases Finset.mem_union.mp hv with hv|hv
    · have := (Finset.mem_filter.mp hv).2; omega
    · have := (Finset.mem_filter.mp hv).2.2; omega)
  have sumc := congrArg Finset.card hu
  rw [card_union_of_disjoint h2,card_union_of_disjoint h1] at sumc
  have hgn : (grid a b c).card=(a+1)*((b+1)*(c+1)) := by simp [grid]
  have hn : mid.card+2*(triples d).card = (a+1)*((b+1)*(c+1)) := by rw [←hl]; omega
  have hq := congrArg (fun k : ℕ => (k:ℚ)) hn
  push_cast at hq
  change (mid.card:ℚ)=_
  linarith [(cards d).2]

private def magnitude (A B C : ℤ) := max |A| (max |B| |C|)
private def kernelTerm (n m x y z : ℚ) :=
  (2*n+1-m)*((2*n+1-x)*(2*n+1-y)*(2*n+1-z)-
    (2*n-m)*(2*n-m+1)*(2*n-m+2)/3)
private def W (n m k : ℚ) := kernelTerm n m m k (m-k)

set_option maxHeartbeats 2000000 in
private theorem cell_poly (n A C : ℤ) (_hn : 0≤n)
    (hA : |A| ≤ 2*n) (hB : |-A-C| ≤ 2*n) (hC : |C| ≤ 2*n) :
    (cell n A C : ℚ) =
      kernelTerm n (magnitude A (-A-C) C) (↑|A| : ℚ) (↑|-A-C| : ℚ) (↑|C| : ℚ) := by
  let B := -A-C
  let M := magnitude A B C
  let d := (2*n-M).toNat
  have hm : M ≤ 2*n := by dsimp [M,magnitude,B]; omega
  have hd : (d:ℤ) = 2*n-M := Int.toNat_of_nonneg (by omega)
  have w (U : ℤ) (hu : |U|≤2*n) : (width n U:ℤ)=2*n-|U| := by
    dsimp [width,lo,hi]
    simp only [abs_eq_max_neg] at hu ⊢
    omega
  have wa := w A hA
  have wb := w B hB
  have wc := w C hC
  have Hsum : |A|+|B|+|C|=2*M := by
    dsimp [M,magnitude,B]; simp only [abs_eq_max_neg]; omega
  have Hlo : lo n A+lo n B+lo n C = M-3*n := by
    dsimp [lo,M,magnitude,B]; simp only [abs_eq_max_neg]; omega
  have htop : ((top n A C).card:ℤ)=2*n+1-M := by
    simp only [top,Int.card_Icc]
    have hh : min n (min (A+n) (A+C+n))+1-max (-n) (max (A-n) (A+C-n))=2*n+1-M := by
      dsimp [M,magnitude,B]; simp only [abs_eq_max_neg]; omega
    rw [hh,Int.toNat_of_nonneg (by omega)]
  have hda : d≤width n A := by dsimp [M,magnitude] at hd; omega
  have hdb : d≤width n B := by dsimp [M,magnitude] at hd; omega
  have hdc : d≤width n C := by dsimp [M,magnitude] at hd; omega
  have hb : bottom n A B C =
      (grid (width n A) (width n B) (width n C)).filter
        (fun v => d≤total v ∧ total v≤width n A+width n B+width n C-d) := by
    apply Finset.ext
    rintro ⟨i,j,k⟩
    change (i,j,k) ∈ (grid (width n A) (width n B) (width n C)).filter _ ↔ _
    simp only [mem_filter]
    apply and_congr_right
    intro _
    change |lo n A+lo n B+lo n C+(i:ℤ)+j+k|≤n ↔ d ≤ i+j+k ∧ i+j+k≤width n A+width n B+width n C-d
    rw [Hlo,abs_le]
    omega
  have bc := band _ _ _ _ hda hdb hdc
  rw [←hb] at bc
  have qa : (width n A:ℚ)=2*n-(|A|:ℤ) := by exact_mod_cast wa
  have qb : (width n B:ℚ)=2*n-(|B|:ℤ) := by exact_mod_cast wb
  have qc : (width n C:ℚ)=2*n-(|C|:ℤ) := by exact_mod_cast wc
  have qd : (d:ℚ)=2*n-M := by exact_mod_cast hd
  have qt : ((top n A C).card:ℚ)=2*n+1-M := by exact_mod_cast htop
  change (↑((top n A C).card * (bottom n A B C).card):ℚ) = kernelTerm n M (↑|A| : ℚ) (↑|B| : ℚ) (↑|C| : ℚ)
  rw [Nat.cast_mul,bc,qa,qb,qc,qd,qt]
  unfold kernelTerm
  ring

private theorem symcell (n A C : ℤ) (hn : 0≤n) (ha : |A|≤2*n)
    (hb : |-A-C|≤2*n) (hc : |C|≤2*n) : (cell n (-A) (-C):ℚ)=cell n A C := by
  have h : - -A - -C = -(-A-C) := by ring
  rw [cell_poly _ _ _ hn (by simpa using ha) (by rw [h,abs_neg]; exact hb) (by simpa using hc),
    cell_poly _ _ _ hn ha hb hc]
  simp only [magnitude,h,abs_neg]

private theorem local_neg (n t a : ℤ) (hn : 0≤n) (ht : 0≤t) (_ht' : t≤n)
    (ha : -2*n≤a) (hb : a≤-t) :
    (cell n a t:ℚ)=W n (-a) t := by
  have h₁ : |a| = -a := abs_of_nonpos (by omega)
  have h₂ : |-a-t|= -a-t := abs_of_nonneg (by omega)
  have h₃ : |t|=t := abs_of_nonneg ht
  have hm : magnitude a (-a-t) t= -a := by simp only [magnitude,h₁,h₂,h₃]; omega
  rw [cell_poly _ _ _ hn (by omega) (by omega) (by omega),hm]
  simp only [h₁,h₂,h₃,Int.cast_neg,Int.cast_sub]
  unfold W kernelTerm; ring

private theorem local_mid (n t a : ℤ) (hn : 0≤n) (ht : 0≤t) (ht' : t≤n)
    (ha : -t≤a) (hb : a≤0) :
    (cell n a t:ℚ)=W n t (-a) := by
  have h₁ : |a|= -a := abs_of_nonpos hb
  have h₂ : |-a-t|= a+t := by rw [abs_of_nonpos (by omega)]; ring
  have h₃ : |t|=t := abs_of_nonneg ht
  have hm : magnitude a (-a-t) t=t := by simp only [magnitude,h₁,h₂,h₃]; omega
  rw [cell_poly _ _ _ hn (by omega) (by omega) (by omega),hm]
  simp only [h₁,h₂,h₃,Int.cast_neg,Int.cast_add]
  unfold W kernelTerm; ring

private theorem local_pos (n t a : ℤ) (hn : 0≤n) (ht : 0≤t) (_ht' : t≤n)
    (ha : 0≤a) (hb : a≤2*n-t) :
    (cell n a t:ℚ)=W n (a+t) t := by
  have h₁ : |a|=a := abs_of_nonneg ha
  have h₂ : |-a-t|=a+t := by rw [abs_of_nonpos (by omega)]; ring
  have h₃ : |t|=t := abs_of_nonneg ht
  have hm : magnitude a (-a-t) t=a+t := by simp only [magnitude,h₁,h₂,h₃]; omega
  rw [cell_poly _ _ _ hn (by omega) (by omega) (by omega),hm]
  simp only [h₁,h₂,h₃,Int.cast_add]
  unfold W kernelTerm; ring

private theorem sum_split (f : ℤ → ℚ) {a b c : ℤ} (hab : a≤b) (hbc : b≤c) :
    (∑ i∈Ico a c, f i) = (∑ i∈Ico a b,f i)+(∑ i∈Ico b c,f i) := by
  rw [←Ico_union_Ico_eq_Ico hab hbc,sum_union]
  exact disjoint_left.mpr (by intro x h₁ h₂; have := mem_Ico.mp h₁; have := mem_Ico.mp h₂; omega)

private theorem int_telescope (f F : ℤ → ℚ) (a b : ℤ) (hab : a≤b)
    (h : ∀ i∈Ico a b, F (i+1)-F i=f i) : (∑ i∈Ico a b, f i)=F b-F a := by
  rw [Int.Ico_eq_finset_map,Finset.sum_map]
  change (∑ j∈range (b-a).toNat,f (a+(j:ℤ)))=_
  have hh : (↑(b-a).toNat:ℤ)=b-a := Int.toNat_of_nonneg (by omega)
  calc
    _ = ∑ j∈range (b-a).toNat, (F (a+(↑(j+1):ℤ))-F (a+j)) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      have hmem : a+(i:ℤ) ∈ Ico a b := mem_Ico.mpr ⟨by omega,by omega⟩
      simpa [add_assoc] using (h _ hmem).symm
    _ = _ := by rw [sum_range_sub (fun j : ℕ => F (a+j))]; simp [hh]

private noncomputable def sums (n : ℕ) (t : ℤ) : ℚ :=
  if |t|≤(n:ℤ) then ∑ a∈Icc (lo (2*n) t) (hi (2*n) t), (cell n a t : ℚ) else 0

private theorem sums_even (n : ℕ) : Function.Even (sums n) := by
  intro t
  unfold sums
  rw [abs_neg]
  split_ifs with ht
  · refine sum_bij' (fun i _ => -i) (fun i _ => -i) ?_ ?_ ?_ ?_ ?_
    · intro i hmem
      simp only [mem_Icc,lo,hi] at hmem ⊢
      omega
    · intro i hmem
      simp only [mem_Icc,lo,hi] at hmem ⊢
      omega
    · simp
    · simp
    · intro i hmem
      simp only [lo,hi,mem_Icc] at hmem
      have hA : |-i|≤2*(n:ℤ) := by rw [abs_le]; omega
      have hB : |- -i-t|≤2*(n:ℤ) := by rw [abs_le]; omega
      simpa only [neg_neg] using symcell (n:ℤ) (-i) t (by positivity) hA hB (by omega)
  · rfl

private theorem outer (n : ℕ) : (arrayCount n : ℚ)=
    2*(∑ t∈range (n+1), sums n (t:ℤ))-sums n 0 := by
  have h : (arrayCount n:ℚ)=∑ t∈Icc (-(n:ℤ)) n, sums n t := by
    unfold arrayCount
    push_cast
    apply sum_congr rfl
    intro t ht
    have hab := mem_Icc.mp ht
    simp [sums,abs_le.mpr hab]
  rw [h,Finset.sum_Icc_of_even_eq_range (sums_even n) n]
  simp [two_mul]

/-! Polynomial antidifferences for the three column-total intervals. -/
private def negP (n t a : ℚ) : ℚ :=
  (a*(a*(a*(a*(-a/15 - n/6 - t/4 + 1/12) + n*(4*n/3 + 5/3) + t*(-4*n/3 - t/3 - 1/6) + 1/2) + n*(n*(20*n/3 + 8) + 7/2) + t*(-2*n^2 + t*(-2*n - 1/2) + 1/4) + 5/12) + n*(n*(n*(32*n/3 + 44/3) + 8) + 5/3) + t*(n*(2*n + 4/3) + t*(n*(-4*n - 2) - 1/6) + 1/6) + 1/15)) / 1

private theorem negP_step (n t a : ℚ) :
    negP n t (a+1) - negP n t a = W n (-a) t := by
  unfold negP W kernelTerm
  ring

private def midP (n t a : ℚ) : ℚ :=
  (a*(a*(a*(n*(-4*n/3 - 4/3) + t*(4*n/3 - t/3 + 2/3) - 1/3) + n*(2*n + 2) + t*(n*(-2*n - 4) + t*(2*n - t/2 + 3/2) - 3/2) + 1/2) + n*(n*(n*(32*n/3 + 64/3) + 50/3) + 6) + t*(n*(n*(-40*n/3 - 18) - 26/3) + t*(n*(4*n + 2) + t*(2*n/3 - t/3 + 5/6) + 1/6) - 3/2) + 5/6)) / 1

private theorem midP_step (n t a : ℚ) :
    midP n t (a+1) - midP n t a = W n t (-a) := by
  unfold midP W kernelTerm
  ring

private def posP (n t a : ℚ) : ℚ :=
  (a*(a*(a*(a*(-a/15 + n/6 - t/12 + 1/4) + n*(4*n/3 + 1) + t*(-2*n/3 - 1/6) + 1/6) + n*(n*(-20*n/3 - 12) - 15/2) + t*(n*(6*n + 7) + t*(-n - t/6 - 1/2) + 9/4) - 7/4) + n*(n*(n*(32*n/3 + 28) + 28) + 13) + t*(n*(n*(-40*n/3 - 26) - 53/3) + t*(n*(4*n + 5) + t*(2*n/3 - t/3 + 1/2) + 11/6) - 13/3) + 12/5)) / 1

private theorem posP_step (n t a : ℚ) :
    posP n t (a+1) - posP n t a = W n (a+t) t := by
  unfold posP W kernelTerm
  ring

private def rowP (n t : ℚ) : ℚ :=
  negP n t (-t) - negP n t (-2*n) + midP n t 0 - midP n t (-t) +
    posP n t (2*n-t+1) - posP n t 0

private def outP (n t : ℚ) : ℚ :=
  (t*(n*(n*(n*(n*(176*n/15 + 100/3) + 364/9) + 82/3) + 472/45) + t*(n*(n*(n*(-4*n - 16/3) - 5/2) - 1) + t*(n*(n*(-16*n/9 - 17/3) - 41/9) + t*(n*(3*n/2 + 7/3) + t*(-n/3 + t/45 - 7/30) + 61/72) - 13/12) - 133/360) + 109/60)) / 1

private theorem rowP_eq (n t : ℚ) : rowP n t = (n*(n*(n*(n*(176*n/15 + 88/3) + 100/3) + 62/3) + 104/15) + t*(n*(n*(n*(-8*n - 16) - 16) - 8) + t*(n*(n*(-16*n/3 - 8) - 3) + t*(n*(6*n + 6) + t*(-5*n/3 + 2*t/15 - 5/6) + 3/2) - 1/6) - 49/30) + 1) / 1 := by
  unfold rowP negP midP posP
  ring

private theorem outP_step (n t : ℚ) : outP n (t+1) - outP n t = rowP n t := by
  rw [rowP_eq]
  unfold outP
  ring

private theorem hardin_sum (n : ℚ) :
    2*(outP n (n+1)-outP n 0)-rowP n 0 =
      (2572*n^6+7716*n^5+10825*n^4+8790*n^3+4423*n^2+1314*n+180)/180 := by
  rw [rowP_eq]
  unfold outP
  ring

private theorem row_eq (n : ℕ) (t : ℤ) (ht : 0≤t) (hn : t≤n) : sums n t=rowP n t := by
  have hn' : (0:ℤ) ≤ n := by positivity
  have hl : lo (2*n) t = -2*(n:ℤ) := by dsimp [lo]; omega
  have hh : hi (2*n) t = 2*(n:ℤ)-t := by dsimp [hi]; omega
  have hs : Icc (-2*(n:ℤ)) (2*n-t) = Ico (-2*(n:ℤ)) (2*(n:ℤ)-t+1) := by ext i; simp
  unfold sums
  rw [if_pos (by rwa [abs_of_nonneg ht]),hl,hh,hs,
    sum_split (fun a => (cell n a t:ℚ)) (b:=-t) (by omega) (by omega),
    sum_split (fun a => (cell n a t:ℚ)) (a:=-t) (b:=0) (by omega) (by omega)]
  have neg := int_telescope (fun a => (cell n a t:ℚ)) (fun a => negP n t a)
    (-2*(n:ℤ)) (-t) (by omega) (by
      intro i hi
      have hlo := (mem_Ico.mp hi).1
      have hhi := (mem_Ico.mp hi).2
      rw [Int.cast_add,Int.cast_one,negP_step,local_neg _ _ _ hn' ht hn hlo (by omega)]
      simp)
  have mid := int_telescope (fun a => (cell n a t:ℚ)) (fun a => midP n t a)
    (-t) 0 (by omega) (by
      intro i hi
      have hlo := (mem_Ico.mp hi).1
      have hhi := (mem_Ico.mp hi).2
      rw [Int.cast_add,Int.cast_one,midP_step,local_mid _ _ _ hn' ht hn hlo (by omega)]
      simp)
  have pos := int_telescope (fun a => (cell n a t:ℚ)) (fun a => posP n t a)
    0 (2*(n:ℤ)-t+1) (by omega) (by
      intro i hi
      have hlo := (mem_Ico.mp hi).1
      have hhi := (mem_Ico.mp hi).2
      rw [Int.cast_add,Int.cast_one,posP_step,local_pos _ _ _ hn' ht hn hlo (by omega)]
      simp)
  rw [neg,mid,pos]
  unfold rowP
  push_cast
  ring

private def P (n : ℚ) : ℚ :=
  (2572*n^6+7716*n^5+10825*n^4+8790*n^3+4423*n^2+1314*n+180)/180

private theorem eval_count (n : ℕ) : (arrayCount n:ℚ)=P n := by
  rw [outer]
  have he : (∑ t∈range (n+1),sums n t) = ∑ t∈range (n+1),rowP (n:ℚ) t := by
    apply sum_congr rfl
    intro t ht
    simp only [mem_range] at ht
    exact_mod_cast row_eq n t (by positivity) (by omega)
  have hs : (∑ t∈range (n+1),rowP (n:ℚ) t) = outP n ((n:ℚ)+1) - outP n 0 := by
    calc
      _ = ∑ k∈range (n+1), (outP n (↑(k+1):ℚ)-outP n k) := by
        apply sum_congr rfl
        intro k hk
        simpa only [Nat.cast_add,Nat.cast_one] using (outP_step (n:ℚ) (k:ℚ)).symm
      _ = _ := by simpa using sum_range_sub (fun k : ℕ => outP n k) (n+1)
  rw [he,hs,row_eq n 0 (by decide) (by positivity)]
  simpa [P] using hardin_sum (n:ℚ)

private def modeled (n : ℕ) : ℚ := if n=0 then 0 else P n

private theorem value (n : ℕ) : (a n : ℚ)=modeled n := by
  by_cases h : n=0
  · simp [a,modeled,h]
  · simpa [a,modeled,h] using eval_count n

private theorem recurrence {n : ℕ} (hn : 7<n) :
    a n=7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+21*a (n-5)-7*a (n-6)+a (n-7) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 8≤n)
  apply Int.cast_injective (α:=ℚ)
  push_cast
  simp only [value,modeled,if_neg (by omega : 8+m≠0),if_neg (by omega : 8+m-1≠0),
    if_neg (by omega : 8+m-2≠0),if_neg (by omega : 8+m-3≠0),if_neg (by omega : 8+m-4≠0),
    if_neg (by omega : 8+m-5≠0),if_neg (by omega : 8+m-6≠0),if_neg (by omega : 8+m-7≠0)]
  simp only [Nat.cast_sub (by omega : 1≤8+m),Nat.cast_sub (by omega : 2≤8+m),
    Nat.cast_sub (by omega : 3≤8+m),Nat.cast_sub (by omega : 4≤8+m),Nat.cast_sub (by omega : 5≤8+m),
    Nat.cast_sub (by omega : 6≤8+m),Nat.cast_sub (by omega : 7≤8+m),Nat.cast_add,Nat.cast_ofNat,P]
  ring

open PowerSeries
private def numValue : ℕ → ℤ
  | 1 => 199 | 2 => 2360 | 3 => 5175 | 4 => 2346 | 5 => 213 | 6 => -6 | 7 => 1 | _ => 0

private theorem all_coeff (n : ℕ) :
    a n-7*a (n-1)+21*a (n-2)-35*a (n-3)+35*a (n-4)-21*a (n-5)+7*a (n-6)-a (n-7)=numValue n := by
  by_cases hn : 7<n
  · have nn : numValue n=0 := by unfold numValue; split <;> omega
    rw [nn]; linarith [recurrence hn]
  · apply Int.cast_injective (α:=ℚ)
    push_cast
    simp only [value]
    interval_cases n <;> norm_num [modeled,P,numValue]

private noncomputable def numer : PowerSeries ℤ :=
  X*(199+2360*X+5175*X^2+2346*X^3+213*X^4-6*X^5+X^6)

private theorem numer_coeff (n : ℕ) : coeff n numer = numValue n := by
  have hr : numer = C 199*X^1+C 2360*X^2+C 5175*X^3+C 2346*X^4+
      C 213*X^5-C 6*X^6+X^7 := by unfold numer; simp; ring
  rw [hr]
  simp only [map_add,map_sub,coeff_C_mul,coeff_X_pow]
  by_cases h : n≤7
  · interval_cases n <;> norm_num [numValue]
  · have nn : numValue n=0 := by unfold numValue; split <;> omega
    rw [nn]; split_ifs <;> omega

private theorem shift (k n : ℕ) : coeff n (X^k*PowerSeries.mk a)=a (n-k) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · simp
  · have he : n-k=0 := by omega
    simp [he,a]

private theorem gf : (1-X)^7*PowerSeries.mk a=numer := by
  ext n
  have hd : (1-X)^7 =
      (1-C 7*X^1+C 21*X^2-C 35*X^3+C 35*X^4-C 21*X^5+C 7*X^6-X^7 : PowerSeries ℤ) := by
    simp; ring
  rw [hd,numer_coeff]
  simp only [sub_mul,add_mul,one_mul,mul_assoc,map_add,map_sub,coeff_C_mul,shift,coeff_mk]
  exact all_coeff n

end TriangularArrays

theorem OMA.solution : type_of% @OMA.S_oeis_a195523.main := by
  refine ⟨?_,TriangularArrays.gf,fun _ hn => TriangularArrays.recurrence hn⟩
  intro n
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [TriangularArrays.eval_count]
  unfold TriangularArrays.P
  ring
