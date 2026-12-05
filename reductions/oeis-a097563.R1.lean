import OMAStatements.S_oeis_a097563

/-!
Treat the inverse sequence via the number of partitions into distinct positive squares. The
coefficient of a finite product can be read as a digit in a sufficiently large base: the
number of subsets bounds every carry. Kernel computations prove the prefix maximum, the
first value above it at argument 37163, and strict growth up to and including 69931.

Write the next argument as k²+t with 0 ≤ t ≤ 2k. Sorting partitions by presence of k²
leaves the old row with roots below k, plus the count at the smaller argument t. Crossing
the next square contributes a singleton. The fringe hypothesis compensates for exact
known changes at offsets below 37163. In the interior the old row need only be weakly
increasing after that singleton correction: strictness comes from induction at t.
Neither unbounded row estimate is asserted as proved.
-/

namespace OMA.R_oeis_a097563_R1

open Finset OMA.S_oeis_a097563

private theorem rootBound {set : Finset ℕ} {root total : ℕ} (member : root ∈ set)
    (weight : ∑ entry ∈ set, entry^2 = total) : root^2 ≤ total := by
  rw [←weight]
  exact single_le_sum (f:=fun entry : ℕ => entry^2) (fun _ _ => Nat.zero_le _) member

private theorem truncateRoots {bound total : ℕ} (beyond : total < (bound+1)^2) :
    (((Icc 1 bound).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)).card) = r total := by
  unfold r
  congr 1
  ext set
  simp only [mem_filter,mem_powerset]
  constructor <;> rintro ⟨allowed,weight⟩ <;> refine ⟨?_,weight⟩ <;> intro root member
  · have valid := mem_Icc.mp (allowed member)
    have lower := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) root
    exact mem_Icc.mpr ⟨valid.1, lower.trans (rootBound member weight)⟩
  · have valid := mem_Icc.mp (allowed member)
    refine mem_Icc.mpr ⟨valid.1, ?_⟩
    by_contra! large
    have squared := Nat.pow_le_pow_left (show bound+1 ≤ root by omega) 2
    have within := rootBound member weight
    omega

private theorem countDigit {ι : Type*} (family : Finset ι) (weight : ι → ℕ) (base degree : ℕ)
    (room : family.card < base) :
    (∑ member ∈ family, base^(weight member)) / base^degree % base = (family.filter (fun member => weight member = degree)).card := by
  classical
  let low := ∑ member ∈ family, if weight member < degree then base^(weight member) else 0
  let high := ∑ member ∈ family, if degree < weight member then base^(weight member-(degree+1)) else 0
  let copies := (family.filter (fun member => weight member = degree)).card
  have positive : 0 < base := by omega
  have lowSmall : low < base^degree := by
    cases degree with
    | zero => simp [low]
    | succ degree =>
      calc
        low ≤ ∑ _member ∈ family, base^degree := by
          apply sum_le_sum
          intro member _
          split_ifs with smaller
          · exact Nat.pow_le_pow_right positive (by omega)
          · exact Nat.zero_le _
        _ = family.card * base^degree := by simp
        _ < base^(degree+1) := by
          rw [Nat.pow_succ, Nat.mul_comm (base^degree) base]
          exact Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos positive)
  have copySmall : copies < base := (card_filter_le _ _).trans_lt room
  have numerator : (∑ member ∈ family, base^(weight member)) = low + base^degree*(copies + base*high) := by
    have copySum : copies = ∑ member ∈ family, if weight member = degree then 1 else 0 := by simp [copies]
    rw [copySum]
    simp only [low,high,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro member _
    rcases lt_trichotomy (weight member) degree with below | same | above
    · simp [below,ne_of_lt below,not_lt_of_ge below.le]
    · simp [same]
    · simp only [not_lt_of_ge above.le, ne_of_gt above, above, if_true, if_false, zero_add]
      rw [← Nat.mul_assoc, ← Nat.pow_succ base degree, ← Nat.pow_add]; congr 1; omega
  rw [numerator, Nat.add_mul_div_left _ _ (Nat.pow_pos positive),Nat.div_eq_of_lt lowSmall,Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt copySmall]

theorem squareDigit {base bound total : ℕ} (space : 2^bound < base) (beyond : total < (bound+1)^2) :
    (∏ root ∈ Icc 1 bound, (1+base^(root^2))) / base^total % base = r total := by
  rw [prod_one_add]
  simp only [prod_pow_eq_pow_sum]
  apply (countDigit (Icc 1 bound).powerset (fun set => ∑ entry ∈ set, entry^2) base total ?_).trans
  · exact truncateRoots beyond
  · simpa using space

private theorem cutDigit (value base : ℕ) {degree length : ℕ} (inside : degree < length) :
    (value % base^length) / base^degree % base = value / base^degree % base := by
  have factor : base^length = base^degree * (base * base^(length-(degree+1))) := by
    rw [← Nat.mul_assoc,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
  rw [factor,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

private theorem packedLaw (bits modulus : ℕ) (packed : ℕ → ℕ) (zero : packed 0 = 1 % modulus)
    (next : ∀ depth, packed (depth+1) = (packed depth + (packed depth <<< (bits*(depth+1)^2))) % modulus) :
    ∀ depth, packed depth = (∏ root ∈ Icc 1 depth, (1+(2^bits)^(root^2))) % modulus := by
  intro depth
  induction depth with
  | zero => simpa using zero
  | succ depth previous =>
    rw [next, Nat.shiftLeft_eq, Nat.pow_mul, prod_Icc_succ_top (by omega)]
    rw [show packed depth + packed depth * (2^bits)^((depth+1)^2) = packed depth*(1+(2^bits)^((depth+1)^2)) by ring]
    rw [previous]
    exact (Nat.mod_modEq _ modulus).mul_right _

private theorem maximumSound (base : ℕ) (maximum : ℕ → ℕ → ℕ) (zero : ∀ value, maximum 0 value = value%base)
    (branch : ∀ depth value, maximum (depth+1) value =
      max (maximum depth (value % base^(2^depth))) (maximum depth (value / base^(2^depth)))) :
    ∀ depth value degree, degree < 2^depth → value / base^degree % base ≤ maximum depth value := by
  intro depth
  induction depth with
  | zero =>
    intro value degree small
    have eqn : degree=0 := by simpa using small
    simp [eqn,zero]
  | succ depth previous =>
    intro value degree inside
    rw [branch]
    by_cases low : degree < 2^depth
    · have bound := previous (value % base^(2^depth)) degree low
      rw [cutDigit value base low] at bound
      exact bound.trans (le_max_left _ _)
    · have short : degree-2^depth < 2^depth := by rw [Nat.pow_succ] at inside; omega
      have bound := previous (value/base^(2^depth)) (degree-2^depth) short
      rw [Nat.div_div_eq_div_mul,←Nat.pow_add,show 2^depth+(degree-2^depth)=degree by omega] at bound
      exact bound.trans (le_max_right _ _)

set_option maxRecDepth 8192 in
theorem finitePrefix : (∀ total < 37163, r total ≤ N₀) ∧ N₀ < r 37163 ∧ r 37161 = N₀ := by
  let base : ℕ := 2^200
  let modulus := base^37164
  let packed : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (1%modulus)
    (fun depth previous => (previous + (previous <<< (200*(depth+1)^2))) % modulus)
  let maximum : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ) (fun value => value%base)
    (fun depth previous value => max (previous (value % base^(2^depth))) (previous (value / base^(2^depth))))
  have number := packedLaw 200 modulus packed rfl (fun _ => rfl) 192
  have each (total : ℕ) (bound : total < 37164) : packed 192 / base^total % base = r total := by
    rw [number]; change (_ % base^37164) / base^total % base = r total
    rw [cutDigit _ base bound]
    exact squareDigit (bound:=192) (by decide +kernel) (by omega)
  have verified : maximum 16 (packed 192 % base^37163) = N₀ ∧
      N₀ < packed 192 / base^37163 % base ∧ packed 192 / base^37161 % base = N₀ := by decide +kernel
  refine ⟨?_,by simpa only [each 37163 (by decide)] using verified.2.1,by simpa only [each 37161 (by decide)] using verified.2.2⟩
  intro total bound
  have comparison := maximumSound base maximum (fun _ => rfl) (fun _ _ => rfl) 16 (packed 192 % base^37163) total
    (by omega : total < 2^16)
  rwa [cutDigit _ base bound,each total (by omega),verified.1] at comparison

private theorem lessSound (base : ℕ) (check : ℕ → ℕ → ℕ → Bool)
    (leaf : ∀ left right, check 0 left right = decide (left%base < right%base))
    (branch : ∀ depth left right, check (depth+1) left right =
      (check depth (left%base^(2^depth)) (right%base^(2^depth)) && check depth (left/base^(2^depth)) (right/base^(2^depth)))) :
    ∀ depth left right, check depth left right = true → ∀ degree < 2^depth,
      left/base^degree%base < right/base^degree%base := by
  intro depth
  induction depth with
  | zero =>
    intro left right yes degree small
    have eqn : degree=0 := by simpa using small
    simpa [eqn,leaf] using yes
  | succ depth previous =>
    intro left right yes degree inside
    rw [branch,Bool.and_eq_true] at yes
    by_cases low : degree < 2^depth
    · have both := previous _ _ yes.1 degree low
      rwa [cutDigit left base low,cutDigit right base low] at both
    · have short : degree-2^depth < 2^depth := by rw [Nat.pow_succ] at inside; omega
      have both := previous _ _ yes.2 (degree-2^depth) short
      simpa only [Nat.div_div_eq_div_mul,←Nat.pow_add,show 2^depth+(degree-2^depth)=degree by omega] using both

set_option maxRecDepth 8192 in
theorem initialGrowth {total : ℕ} (lo : 37163 ≤ total) (hi : total < 69931) : r total < r (total+1) := by
  let base : ℕ := 2^270
  let modulus := base^69932
  let packed : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (1%modulus)
    (fun depth previous => (previous + (previous <<< (270*(depth+1)^2))) % modulus)
  let check : ℕ → ℕ → ℕ → Bool := Nat.rec (motive:=fun _ => ℕ → ℕ → Bool)
    (fun left right => decide (left%base < right%base))
    (fun depth previous left right =>
      previous (left%base^(2^depth)) (right%base^(2^depth)) && previous (left/base^(2^depth)) (right/base^(2^depth)))
  have number := packedLaw 270 modulus packed rfl (fun _ => rfl) 264
  have each (degree : ℕ) (bound : degree < 69932) : packed 264/base^degree%base = r degree := by
    rw [number]; change (_ % base^69932)/base^degree%base = r degree
    rw [cutDigit _ base bound]
    exact squareDigit (bound:=264) (by decide +kernel) (by omega)
  have confirmed : check 15 (packed 264/base^37163) (packed 264/base^37164) = true := by decide +kernel
  have result := lessSound base check (fun _ _ => rfl) (fun _ _ _ => rfl) 15 _ _ confirmed (total-37163)
    (by omega : total-37163 < 2^15)
  simpa only [Nat.div_div_eq_div_mul,← Nat.pow_add,show 37163+(total-37163)=total by omega,
    show 37164+(total-37163)=total+1 by omega,each total (by omega),each (total+1) (by omega)] using result

theorem splitRow (bound offset : ℕ) :
    let boundedWays := fun limit total : ℕ => ((Icc 1 limit).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)).card
    boundedWays (bound+1) ((bound+1)^2+offset) = boundedWays bound ((bound+1)^2+offset) + boundedWays bound offset := by
  classical
  let root := bound+1
  let total := root^2+offset
  let old := (Icc 1 bound).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)
  let tail := (Icc 1 bound).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = offset)
  let full := (Icc 1 root).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)
  have absent {set : Finset ℕ} (allowed : set ⊆ Icc 1 bound) : root ∉ set := by
    intro present
    exact (Nat.not_succ_le_self bound) (mem_Icc.mp (allowed present)).2
  have extend {set : Finset ℕ} (allowed : set ⊆ Icc 1 bound) : set ⊆ Icc 1 root := by
    intro entry member
    have info := mem_Icc.mp (allowed member)
    exact mem_Icc.mpr ⟨info.1, info.2.trans (Nat.le_succ _)⟩
  have shrink {set : Finset ℕ} (allowed : set ⊆ Icc 1 root) (missing : root ∉ set) : set ⊆ Icc 1 bound := by
    intro entry member
    have info := mem_Icc.mp (allowed member)
    have apart : entry ≠ root := fun eqn => missing (eqn ▸ member)
    dsimp only [root] at info apart; exact mem_Icc.mpr ⟨info.1, by omega⟩
  have partition : full = old ∪ tail.image (insert root) := by
    ext set
    simp only [full,old,tail,mem_union,mem_image,mem_filter,mem_powerset]
    constructor
    · rintro ⟨allowed, weight⟩
      by_cases contains : root ∈ set
      · right
        have lower := shrink ((erase_subset root set).trans allowed) (notMem_erase root set)
        have totalWeight := sum_erase_add (s:=set) (fun entry : ℕ => entry^2) contains
        refine ⟨set.erase root, ⟨lower, ?_⟩, insert_erase contains⟩
        dsimp only [total] at weight; omega
      · exact Or.inl ⟨shrink allowed contains,weight⟩
    · rintro (⟨allowed,weight⟩ | ⟨before,⟨allowed,weight⟩,rfl⟩)
      · exact ⟨extend allowed,weight⟩
      · refine ⟨insert_subset (mem_Icc.mpr ⟨by dsimp [root]; omega, le_refl _⟩) (extend allowed), ?_⟩
        rw [sum_insert (absent allowed),weight]
  have disjoint : Disjoint old (tail.image (insert root)) := by
    apply disjoint_left.mpr
    intro set older newer
    obtain ⟨before,_,rfl⟩ := mem_image.mp newer
    exact absent (mem_powerset.mp (mem_filter.mp older).1) (mem_insert_self _ _)
  have imageSize : (tail.image (insert root)).card = tail.card := by
    apply card_image_iff.mpr
    intro left hl right hr eqn
    have freeLeft := absent (mem_powerset.mp (mem_filter.mp hl).1)
    have freeRight := absent (mem_powerset.mp (mem_filter.mp hr).1)
    simpa [freeLeft,freeRight] using congrArg (fun set : Finset ℕ => set.erase root) eqn
  change full.card = old.card + tail.card
  rw [partition,card_union_of_disjoint disjoint,imageSize]

theorem rowAndNext {root offset : ℕ} (positive : 3 ≤ root) (within : offset ≤ 2*root) :
    let boundedWays := fun limit total : ℕ => ((Icc 1 limit).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)).card
    r (root^2+offset) = boundedWays (root-1) (root^2+offset) + r offset ∧
    r (root^2+offset+1) = boundedWays (root-1) (root^2+offset+1) + r (offset+1) + (if offset=2*root then 1 else 0) := by
  let boundedWays := fun limit total : ℕ => ((Icc 1 limit).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)).card
  have back : root-1+1=root := by omega
  have wide : 2*root+1 < root^2 := by nlinarith only [Nat.mul_le_mul_left root positive,positive]
  have both (value : ℕ) (small : value < root^2) :
      boundedWays root (root^2+value) = boundedWays (root-1) (root^2+value)+r value := by
    have split : boundedWays (root-1+1) ((root-1+1)^2+value) = boundedWays (root-1) ((root-1+1)^2+value)+boundedWays (root-1) value := splitRow (root-1) value
    rw [back] at split
    have count : boundedWays (root-1) value = r value := truncateRoots (by simpa only [back] using small)
    rwa [count] at split
  have lower : root^2+offset < (root+1)^2 := by nlinarith only [within]
  refine ⟨(truncateRoots lower).symm.trans (both offset (by omega)),?_⟩
  rw [Nat.add_assoc]
  split_ifs with edge
  · have equal : root^2+(offset+1)=(root+1)^2 := by rw [edge]; ring
    have zero : r 0 = 1 := by decide +kernel
    have empty : boundedWays root 0 = 1 := (truncateRoots (bound:=root) (total:=0) (by positivity)).trans zero
    have grow : boundedWays (root+1) (root^2+(offset+1)) = boundedWays root (root^2+(offset+1)) + 1 := by
      have step : boundedWays (root+1) ((root+1)^2+0) = boundedWays root ((root+1)^2+0)+boundedWays root 0 := splitRow root 0
      simpa only [Nat.add_zero,←equal,empty] using step
    rw [both (offset+1) (by omega)] at grow
    exact (truncateRoots (bound:=root+1) (by rw [equal]; nlinarith only [positive])).symm.trans grow
  · rw [Nat.add_zero]
    have next : root^2+(offset+1) < (root+1)^2 := by nlinarith only [show offset < 2*root by omega]
    exact (truncateRoots next).symm.trans (both (offset+1) (by omega))

theorem firstNewValue : N₀ < r 37163 ∧ a (r 37163) = 37163 := by
  classical
  have hit : ∃ total, r total = r 37163 := ⟨37163,rfl⟩
  have upper := Nat.find_min' hit (show r 37163 = r 37163 from rfl)
  have lower : 37163 ≤ Nat.find hit := by
    by_contra! earlier
    have counted := finitePrefix.1 _ earlier
    rw [Nat.find_spec hit] at counted
    exact (Nat.not_lt_of_ge counted) finitePrefix.2.1
  exact ⟨finitePrefix.2.1,by rw [a,dif_pos hit,le_antisymm upper lower]; rfl⟩

theorem fromGrowth (grows : ∀ total ≥ 37163, r total < r (total+1)) : type_of% @OMA.S_oeis_a097563.main := by
  classical
  have bounds := finitePrefix
  have iter (first gap : ℕ) (start : 37163 ≤ first) : r first < r (first+gap+1) := by
    induction gap with
    | zero => simpa using grows first start
    | succ gap ih => exact ih.trans (grows (first+gap+1) (by omega))
  have compare {first last : ℕ} (start : 37163 ≤ first) (order : first < last) : r first < r last := by
    have result := iter first (last-first-1) start
    rwa [show first+(last-first-1)+1=last by omega] at result
  have greater {total : ℕ} (start : 37163 ≤ total) : N₀ < r total := by
    rcases start.eq_or_lt with eqn | later
    · simpa only [←eqn] using bounds.2.1
    · exact bounds.2.1.trans (compare (le_refl _) later)
  have firstLarge {count : ℕ} (more : N₀ < count) (hit : ∃ m, r m=count) : 37163 ≤ Nat.find hit := by
    by_contra! small
    have le := bounds.1 _ small
    rw [Nat.find_spec hit] at le; omega
  constructor
  · intro count more
    by_cases hit : ∃ m, r m=count
    · right; rw [a,dif_pos hit]; exact_mod_cast firstLarge more hit
    · left; simp [a,hit]
  constructor
  · intro total start
    have hit : ∃ m, r m=r total := ⟨total,rfl⟩
    have atMost := Nat.find_min' hit (show r total=r total from rfl)
    have equals : Nat.find hit=total := by
      by_contra apart
      exact (compare (firstLarge (greater start) hit) (lt_of_le_of_ne atMost apart)).ne (Nat.find_spec hit)
    exact ⟨r total, greater start, by rw [a,dif_pos hit,equals]⟩
  · intro first last more later hasFirst hasLast
    by_cases left : ∃ m, r m=first
    · by_cases right : ∃ m, r m=last
      · rw [a,dif_pos left,a,dif_pos right]
        have p := Nat.find_spec left
        have q := Nat.find_spec right
        have indices : Nat.find left < Nat.find right := by
          by_contra! reverse
          rcases reverse.eq_or_lt with equal | less
          · rw [equal] at q; omega
          · have opposite := compare (firstLarge (more.trans later) right) less
            omega
        exact_mod_cast indices
      · simp [a,right] at hasLast
    · simp [a,left] at hasFirst

theorem necessaryGrowth (original : type_of% @OMA.S_oeis_a097563.main) {total : ℕ} (large : 37163 ≤ total) :
    r total < r (total+1) := by
  classical
  have recover {count target : ℕ} (found : a count = (target : ℤ)) : r target=count := by
    by_cases hit : ∃ m, r m=count
    · rw [a,dif_pos hit] at found
      have eqn : Nat.find hit=target := by exact_mod_cast found
      simpa only [eqn] using Nat.find_spec hit
    · simp [a,hit] at found
  obtain ⟨left,lbig,lval⟩ := original.2.1 _ large
  obtain ⟨right,rbig,rval⟩ := original.2.1 (total+1) (by omega)
  rw [recover lval,recover rval]
  by_contra! reverse
  rcases reverse.eq_or_lt with same | less
  · rw [same] at rval; omega
  · have wrong := original.2.2 right left rbig less (by omega) (by omega)
    omega

def H1 : Prop :=
  ∀ root offset : ℕ, 264 ≤ root → 69931 ≤ root^2+offset → offset ≤ 2*root → offset < 37163 →
    let count := fun total : ℕ => ((Icc 1 (root-1)).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)).card
    count (root^2+offset) + r offset < count (root^2+offset+1) + r (offset+1) + (if offset=2*root then 1 else 0)

def H2 : Prop :=
  ∀ root offset : ℕ, 37163 ≤ offset → offset ≤ 2*root →
    let count := fun total : ℕ => ((Icc 1 (root-1)).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)).card
    count (root^2+offset) ≤ count (root^2+offset+1) + (if offset=2*root then 1 else 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a097563.main := by
  intro fringe interior
  apply fromGrowth
  intro total
  induction total using Nat.strong_induction_on with
  | h total prior =>
    intro large
    by_cases verified : total < 69931
    · exact initialGrowth large verified
    let root := total.sqrt
    let offset := total-root^2
    have below : root^2 ≤ total := by simpa only [root,Nat.pow_two] using Nat.sqrt_le total
    have above : total < (root+1)^2 := Nat.lt_succ_sqrt' total
    have eqn : root^2+offset=total := by dsimp only [offset]; omega
    have size : 264 ≤ root := by
      by_contra! small
      have squared := Nat.pow_le_pow_left (show root+1 ≤ 264 by omega) 2
      norm_num at squared; omega
    have span : offset ≤ 2*root := by nlinarith only [eqn,above]
    have rows := rowAndNext (show 3 ≤ root by omega) span
    rw [←eqn,rows.1,rows.2]
    by_cases short : offset < 37163
    · exact fringe root offset size (by omega) span short
    · have younger : offset < total := by have := Nat.pow_pos (show 0 < root by omega) (n:=2); omega
      have inc := prior offset younger (by omega)
      have step := interior root offset (by omega) span
      dsimp only at step ⊢
      omega

end OMA.R_oeis_a097563_R1
