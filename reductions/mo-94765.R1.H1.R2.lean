import OMAReductions.R_mo_94765_R1
import Mathlib

/-!
# Equal-length decimal digit sums: lower-block collisions and sharp probes

Let Q be the leading power of ten of two equal-length inputs a < b, each
with nonzero last digit. For two, three, or four digits, or at any greater
length when each interior is all zeros or all nines, precisely
2(Q-1), 5(Q-1) agree at every positive multiplier below Q. Their first
distinguishing multiplier is Q+3. For the different-length pair Q-1, 2(Q-1)
it is Q+6, seven greater than half the larger input. The latter statement also
gives arbitrarily large examples for the preceding extremal question.

The residual cases remove the lower-block collisions already classified here.
At every length, a separator below the larger input also exists whenever either
input uses only zero and one fixed nonzero digit from 1, 2, 3, 4, 5, 6, 8.
The other input may have arbitrary digits. The proof locates an interior digit
by aligning the endpoints of shifted copies. Small scalar probes recognize
the allowed digit alphabets and reduce them to this carry test.

Above Q the common lower products cancel: only the change in digit sum when
adding the carry to a multiple of the input needs to be compared.

Sources: https://mathoverflow.net/questions/94765/sums-of-digits-again and
https://mathoverflow.net/questions/94704/the-digit-sums-again-how-far-they-can-be-equal.
The parent PR #25513 supplies the single-block and complement identities.
The doubling test in #78453 and the different-length calculation in #94249
were checked for overlap. Team note #142431 by @Ciphore suggested comparing
the carry and borrow around Q. The complementary probes, sharp pairs, and
finite certificates below address the equal-length step.

Credit: @csjune
-/

namespace OMA.R_mo_94765_R1_H1_R2
open OMA.S_mo_94765
open OMA.R_mo_94765_R1 (ds_block ds_complement ds_small ds_split ds_succ_le)

lemma nines_digit_sum {k u : ℕ} (hu : 0 < u) (hle : u ≤ 10^k) :
    digitSum (u*(10^k-1)) = 9*k := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  have hv : v < 10^k := by omega
  have qb : 10^k-1-v < 10^k := by omega
  have ident : (v+1)*(10^k-1) = 10^k*v+(10^k-1-v) := by
    have h := Nat.sub_add_cancel (show 1 ≤ 10^k by exact Nat.one_le_pow _ _ (by decide))
    have hh := Nat.sub_add_cancel (show v ≤ 10^k-1 by omega)
    nlinarith
  rw [ident, ds_block k v _ qb, Nat.add_comm, ds_complement k v hv]

/-- Subtracting a single digit from the units column without a borrow. -/
lemma digit_sub_units (x h : ℕ) (noBorrow : h ≤ x%10) :
    digitSum (x-h) + h = digitSum x := by
  rw [ds_split (x-h),ds_split x]
  have hx := Nat.mod_add_div x 10
  have hm := Nat.mod_lt x (by decide : 0 < 10)
  have dq : (x-h)/10 = x/10 := by omega
  have dr : (x-h)%10 = x%10-h := by omega
  rw [dq, dr]
  omega

/-- Three-block formula for a multiple of a decimal string of nines. -/
lemma nines_blocks {k h r : ℕ} (hr : h < r) (rQ : r < 10^k) :
    digitSum ((h*10^k+r)*(10^k-1)) + digitSum (r-1) =
      9*k + digitSum h + digitSum (r-1-h) := by
  let Q := 10^k
  have q : 0 < Q := by dsimp [Q]; positivity
  have rpos : 0 < r := by omega
  have h0 : Q - 1 + 1 = Q := by omega
  have h1 : r-1+1 = r := by omega
  have h2 : r-1-h+h = r-1 := by omega
  have h3 : Q-1-(r-1)+(r-1) = Q-1 := by dsimp [Q] at *; omega
  have ident : (h*Q+r)*(Q-1) = Q*(Q*h+(r-1-h))+(Q-1-(r-1)) := by
    zify [show 1 ≤ Q by omega,show 1 ≤ r by omega,show h ≤ r-1 by omega,
      show r-1 ≤ Q-1 by dsimp [Q] at *; omega]
    ring
  rw [show (h*10^k+r)*(10^k-1) = _ from ident, ds_block k _ _ (by dsimp [Q] at *; omega),
    ds_block k h _ (by omega)]
  have c := ds_complement k (r-1) (by omega)
  change digitSum (10^k-1-(r-1)) + digitSum (r-1) = 9*k at c
  dsimp only [Q] at *
  omega

/-- Every divisor d of ten gives the same digit sum throughout the entire
    initial interval of Q multipliers of d(Q-1), with Q a positive power of ten. -/
lemma nines_plateau {k d n : ℕ} (hk : 0 < k) (hd : d ∣ 10) (hn : 0 < n) (nQ : n ≤ 10^k) :
    digitSum (n*(d*(10^k-1))) = 9*k := by
  let Q := 10^k
  have tenQ : 10 ∣ Q := dvd_pow_self 10 hk.ne'
  have dQ : d ∣ Q := hd.trans tenQ
  have q : 0 < Q := by dsimp [Q]; positivity
  have tenLe : 10 ≤ Q := Nat.le_of_dvd q tenQ
  have dp : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have dLe := Nat.le_of_dvd (by decide : 0 < 10) hd
  let h := (d*n)/Q
  let r := (d*n)%Q
  have rq : r < Q := Nat.mod_lt _ q
  have decomp : h*Q+r = d*n := by dsimp [h,r]; exact Nat.div_add_mod' _ _
  have uBound : d*n ≤ d*Q := Nat.mul_le_mul_left d nQ
  have dpos : 0 < d*n := Nat.mul_pos dp hn
  have ori : n*(d*(10^k-1)) = (h*Q+r)*(Q-1) := by rw [decomp]; dsimp only [Q]; ring
  rw [ori]
  by_cases zero : r = 0
  · have hp : 0 < h := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,zero,Nat.zero_mul,Nat.add_zero] at decomp
      exact dpos.ne' decomp.symm
    have hu : h ≤ d := by
      apply Nat.le_of_mul_le_mul_right _ q
      simpa [zero] using decomp.le.trans uBound
    have ix : (h*Q+r)*(Q-1) = Q*(h*(Q-1))+0 := by rw [zero]; ring
    rw [ix, ds_block k _ 0 q, nines_digit_sum hp (hu.trans (dLe.trans tenLe))]
    simp [digitSum]
  · have hlow : h < d := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_right Q bad
      omega
    have dr : d ∣ r := by
      have full : d ∣ h*Q+r := decomp ▸ dvd_mul_right d n
      exact (Nat.dvd_add_right (dQ.trans (dvd_mul_left Q h))).mp full
    have rd : d ≤ r := Nat.le_of_dvd (by omega) dr
    have unit : h ≤ (r-1)%10 := by
      have dd : d ∣ r%10 := (Nat.dvd_mod_iff hd).mpr dr
      have ub := Nat.mod_lt r (by decide : 0 < 10)
      by_cases u : r%10 = 0
      · have : (r-1)%10 = 9 := by omega
        omega
      · have : d ≤ r%10 := Nat.le_of_dvd (by omega) dd
        have : (r-1)%10 = r%10-1 := by omega
        omega
    have blocks := nines_blocks (k:=k) (show h<r by omega) rq
    have clear := digit_sub_units (r-1) h unit
    have dig := ds_small h (by omega)
    dsimp only [Q] at *
    omega

/-- The first few multipliers above a power of ten have an exact formula too. -/
lemma nines_offset {k d j : ℕ} (hj : d < d*j) (bound : d*j < 10^k) :
    digitSum ((10^k+j)*(d*(10^k-1))) + digitSum (d*j-1) =
      9*k + digitSum d + digitSum (d*j-1-d) := by
  rw [show (10^k+j)*(d*(10^k-1)) = (d*10^k+d*j)*(10^k-1) by ring]
  exact nines_blocks hj bound

lemma nines_plus_one {k d : ℕ} (hd : 0 < d) (bound : d ≤ 10^(2*k)) :
    digitSum ((10^k+1)*(d*(10^k-1))) = 18*k := by
  have q := Nat.one_le_pow k 10 (by decide)
  have tw : 10^(2*k) = (10^k)*(10^k) := by rw [two_mul,pow_add]
  have id : (10^k+1)*(d*(10^k-1)) = d*(10^(2*k)-1) := by
    rw [tw]
    have qq : 1 ≤ 10^k*10^k := Nat.one_le_pow k 10 (by decide) |>.trans (Nat.le_mul_self _)
    zify [q,qq]
    ring
  rw [id, nines_digit_sum hd bound]
  omega

/-- Exact digit sums at the offsets needed to determine the first distinguishing
    multiplier for the two infinite families. -/
lemma nines_nearby {k : ℕ} (hk : 0 < k) :
    ∀ d j : ℕ, d ∈ ([1,2,5] : List ℕ) → 2 ≤ j → j ≤ 6 →
      digitSum ((10^k+j)*(d*(10^k-1))) =
        9*k + (if (d=5 ∧ j%2=1) ∨ (d=2 ∧ j=6) then 9 else 0) := by
  intro d j hd lo hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  by_cases small : k=1
  · subst k
    rcases hd with rfl|rfl|rfl <;> interval_cases j <;> decide
  · have k2 : 2 ≤ k := by omega
    have q : 100 ≤ 10^k := by exact Nat.pow_le_pow_right (by decide : 0 < 10) k2
    have dp : 0 < d := by omega
    have bound := Nat.mul_le_mul (show d ≤ 5 by omega) hi
    have hj : d < d*j := by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) dp
    have val := nines_offset (k:=k) hj (by omega)
    have table : digitSum d + digitSum (d*j-1-d) =
        digitSum (d*j-1) + (if (d=5 ∧ j%2=1) ∨ (d=2 ∧ j=6) then 9 else 0) := by
      rcases hd with rfl|rfl|rfl <;> interval_cases j <;> decide
    omega

/-- In the same decimal length, the first distinguishing multiplier of the
    pair 2(Q-1), 5(Q-1) is exactly Q+3. -/
lemma sharp_same_length {k : ℕ} (hk : 0 < k) :
    let Q := 10^k
    IsLeast {n : ℕ | 0 < n ∧ digitSum (n*(2*(Q-1))) ≠ digitSum (n*(5*(Q-1)))} (Q+3) := by
  dsimp only
  have bound : 10 ≤ 10^(2*k) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ 2*k by omega)
  have at2 := nines_nearby hk 2 3 (by decide) (by decide) (by decide)
  have at5 := nines_nearby hk 5 3 (by decide) (by decide) (by decide)
  have e2 := nines_nearby hk 2 2 (by decide) (by decide) (by decide)
  have e5 := nines_nearby hk 5 2 (by decide) (by decide) (by decide)
  norm_num at at2 at5 e2 e5
  constructor
  · exact ⟨Nat.succ_pos _,by intro h; omega⟩
  · rintro n ⟨hn,dist⟩
    by_contra! lt
    by_cases mid : n ≤ 10^k
    · exact dist ((nines_plateau hk (by decide : 2 ∣ 10) hn mid).trans
        (nines_plateau hk (by decide : 5 ∣ 10) hn mid).symm)
    · rcases (show n=10^k+1 ∨ n=10^k+2 by omega) with rfl|rfl
      · exact dist ((nines_plus_one (d:=2) (by decide) (by omega)).trans
          (nines_plus_one (d:=5) (by decide) (by omega)).symm)
      · exact dist (by omega)

/-- The different-length pair Q-1, 2(Q-1) first separates at Q+6,
    strictly past half of the larger input. -/
lemma sharp_half {k : ℕ} (hk : 0 < k) :
    let Q := 10^k
    IsLeast {n : ℕ | 0 < n ∧ digitSum (n*(Q-1)) ≠ digitSum (n*(2*(Q-1)))} (Q+6) := by
  dsimp only
  have bound : 10 ≤ 10^(2*k) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ 2*k by omega)
  have at1 := nines_nearby hk 1 6 (by decide) (by decide) (by decide)
  have at2 := nines_nearby hk 2 6 (by decide) (by decide) (by decide)
  norm_num at at1 at2
  constructor
  · exact ⟨Nat.succ_pos _,by intro h; omega⟩
  · rintro n ⟨hn,dist⟩
    by_contra! lt
    by_cases mid : n ≤ 10^k
    · apply dist
      simpa using (nines_plateau hk (by decide : 1 ∣ 10) hn mid).trans
        (nines_plateau hk (by decide : 2 ∣ 10) hn mid).symm
    · by_cases next : n=10^k+1
      · subst n
        apply dist
        simpa using (nines_plus_one (d:=1) (by decide) (by omega)).trans
          (nines_plus_one (d:=2) (by decide) (by omega)).symm
      · let j := n-10^k
        have low : 2 ≤ j := by dsimp [j]; omega
        have high : j ≤ 5 := by dsimp [j]; omega
        have val1 := nines_nearby hk 1 j (by decide) low (by omega)
        have val2 := nines_nearby hk 2 j (by decide) low (by omega)
        have ne : j ≠ 6 := by omega
        have eq : 10^k+j=n := by dsimp [j]; omega
        simp [ne,eq] at val1 val2
        exact dist (val1.trans val2.symm)

/-- What the two complementary multipliers t and Q-t measure. All nonzero
    residues are allowed, including residues ending in an arbitrary string of zeros. -/
lemma complementary_multipliers {k t x : ℕ} (ht : t < 10^k) (hx : 0 < x)
    (nr : t*x%10^k ≠ 0) :
    let u := t*x/10^k
    let r := t*x%10^k
    digitSum (t*x) + digitSum ((10^k-t)*x) + digitSum (r-1) =
      9*k + digitSum u + digitSum (x-u-1) + digitSum r := by
  dsimp only
  let Q := 10^k
  let u := t*x/Q
  let r := t*x%Q
  have q : 0 < Q := by dsimp [Q]; positivity
  have rx : 0 < r := Nat.pos_of_ne_zero nr
  have rq : r < Q := Nat.mod_lt _ q
  have split : Q*u+r = t*x := Nat.div_add_mod _ _
  have ux : u < x := by
    apply (Nat.div_lt_iff_lt_mul q).mpr
    rw [Nat.mul_comm x Q]
    exact Nat.mul_lt_mul_of_pos_right ht hx
  have other : (Q-t)*x = Q*(x-u-1)+(Q-r) := by
    have hu : u ≤ x := ux.le
    have hr : r ≤ Q := rq.le
    have htq : t ≤ Q := ht.le
    zify [htq,hu,show 1 ≤ x-u by omega,hr] at split ⊢
    linarith
  have first := ds_block k u r rq
  have second := ds_block k (x-u-1) (Q-r) (show Q-r<Q by omega)
  have comp := ds_complement k (r-1) (by omega)
  have rem : Q-1-(r-1)=Q-r := by omega
  change digitSum (Q-1-(r-1))+digitSum (r-1) = 9*k at comp
  rw [rem] at comp
  rw [show Q*u+r = t*x from split] at first
  rw [← other] at second
  change digitSum (t*x) + digitSum ((Q-t)*x) + digitSum (r-1) =
    9*k + digitSum u + digitSum (x-u-1) + digitSum r
  omega

/-- With a nonzero units digit, the residue correction is exactly one. -/
lemma complementary_units {k t x : ℕ} (hk : 0 < k) (ht : t < 10^k) (hx : 0 < x)
    (unit : t*x%10 ≠ 0) :
    digitSum (t*x) + digitSum ((10^k-t)*x) =
      9*k + 1 + digitSum (t*x/10^k) + digitSum (x-(t*x/10^k)-1) := by
  let r := t*x%10^k
  have ur : r%10 = t*x%10 := Nat.mod_mod_of_dvd _ (dvd_pow_self 10 hk.ne')
  have nonzero : r ≠ 0 := by intro h; rw [h] at ur; simp [←ur] at unit
  have sr : digitSum (r-1)+1 = digitSum r :=
    digit_sub_units r 1 (by rw [ur]; omega)
  have both := complementary_multipliers ht hx nonzero
  dsimp only at both
  change digitSum (t*x) + digitSum ((10^k-t)*x) + digitSum (r-1) = _ at both
  change digitSum (t*x) + digitSum ((10^k-t)*x) + digitSum (r-1) =
    9*k + digitSum (t*x/10^k) + digitSum (x-(t*x/10^k)-1) + digitSum r at both
  omega

/-- Failure to distinguish a pair before b forces identical complementary
    carry profiles for every admissible t simultaneously. -/
lemma matching_profiles {k a b : ℕ} (hk : 0 < k) (qa : 10^k ≤ a) (ab : a < b)
    (same : ∀ n, 0 < n → n < b → digitSum (n*a) = digitSum (n*b)) :
    ∀ t, 0 < t → t < 10^k → t*a%10 ≠ 0 → t*b%10 ≠ 0 →
      digitSum (t*a/10^k) + digitSum (a-(t*a/10^k)-1) =
      digitSum (t*b/10^k) + digitSum (b-(t*b/10^k)-1) := by
  intro t tp tq ua ub
  have ap : 0 < a := (show 0 < 10^k by positivity).trans_le qa
  have pa := complementary_units hk tq ap ua
  have pb := complementary_units hk tq (ap.trans ab) ub
  rw [same t tp (by omega), same (10^k-t) (by omega) (by omega)] at pa
  omega

/-- The digit sum of hQ-r for a single complemented lower block. -/
lemma sub_block_sum {k h r : ℕ} (hp : 0 < h) (rp : 0 < r) (rq : r ≤ 10^k) :
    digitSum (h*10^k-r) + digitSum (r-1) = digitSum (h-1) + 9*k := by
  have big : r ≤ h*10^k := rq.trans (by simpa using Nat.mul_le_mul_right (10^k) hp)
  have id : h*10^k-r = 10^k*(h-1)+(10^k-r) := by
    zify [big,show 1 ≤ h by omega,rq]
    ring
  rw [id, ds_block k _ _ (by omega)]
  have comp := ds_complement k (r-1) (by omega)
  rw [show 10^k-1-(r-1)=10^k-r by omega] at comp
  omega

lemma sparse_small {k A C t : ℕ} (rq : t*C < 10^k) :
    digitSum (t*(A*10^k+C)) = digitSum (t*A) + digitSum (t*C) := by
  rw [show t*(A*10^k+C) = 10^k*(t*A)+t*C by ring, ds_block k _ _ rq]

/-- Reversing unequal end digits of an otherwise zero decimal string
    changes the (Q-1)-multiple's digit sum from 9k to 18k. -/
lemma sparse_flip {k A C : ℕ} (ak : 0 < k) (ap : 0 < A) (ac : A < C) (c9 : C ≤ 9) :
    digitSum ((10^k-1)*(A*10^k+C)) = 9*k ∧
    digitSum ((10^k-1)*(C*10^k+A)) = 18*k := by
  let Q := 10^k
  have q : 10 ≤ Q := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k by omega)
  have first := nines_blocks (k:=k) ac (show C<Q by omega)
  rw [ds_small A (by omega), ds_small (C-1) (by omega), ds_small (C-1-A) (by omega)] at first
  have sq : C+1-A ≤ Q := by omega
  have cq : Q ≤ C*Q := by simpa using Nat.mul_le_mul_right Q (show 1 ≤ C by omega)
  have val : (Q-1)*(C*Q+A) = Q*(C*Q-(C+1-A))+(Q-A) := by
    zify [show 1 ≤ Q by omega,show A ≤ C+1 by omega,show C+1-A ≤ C*Q by omega,
      show A ≤ Q by omega]
    ring
  have upper := sub_block_sum (k:=k) (h:=C) (r:=C+1-A) (by omega) (by omega) sq
  have lower := ds_complement k (A-1) (show A-1<Q by omega)
  change digitSum (Q-1-(A-1)) + digitSum (A-1) = 9*k at lower
  rw [show Q-1-(A-1)=Q-A by omega,ds_small (A-1) (by omega)] at lower
  rw [ds_small (C+1-A-1) (by omega),ds_small (C-1) (by omega)] at upper
  constructor
  · rw [Nat.mul_comm (10^k-1)]
    omega
  · rw [show (10^k-1)*(C*10^k+A) = _ from val, ds_block k _ _ (by change Q-A<Q; omega)]
    change digitSum (C*Q-(C+1-A)) + _ = _ at upper
    omega

/-- Small test multipliers for a word whose interior digits are all nines. -/
lemma dense_small {k A C t : ℕ} (ap : 0 < A) (cp : 0 < C) (tp : 0 < t)
    (rc : t*C ≤ 10^k) :
    (digitSum (t*(A*10^k-C)) : ℤ) = 9*(k:ℤ) + digitSum (t*A-1) - digitSum (t*C-1) := by
  have sub := sub_block_sum (k:=k) (Nat.mul_pos tp ap) (Nat.mul_pos tp cp) rc
  have val : t*(A*10^k-C)=(t*A)*10^k-t*C := by rw [Nat.mul_sub,Nat.mul_assoc]
  rw [val]
  omega

/-- A mirror test at Q-j links the two ends of an otherwise all-nine word. -/
lemma dense_mirror {k A C j : ℕ} (ap : 0 < A) (cp : 0 < C) (jp : 0 < j)
    (mQ : C+j*A ≤ 10^k) (rQ : j*C < 10^k) :
    (digitSum ((10^k-j)*(A*10^k-C)) : ℤ) =
      9*(k:ℤ) + digitSum (A-1) - digitSum (C+j*A-1) + digitSum (j*C) := by
  let Q := 10^k
  have aq : Q ≤ A*Q := by simpa using Nat.mul_le_mul_right Q ap
  have jl : j ≤ j*A := by simpa using Nat.mul_le_mul_left j ap
  have cq : C+j*A ≤ Q := mQ
  have val : (Q-j)*(A*Q-C) = Q*(A*Q-(C+j*A))+j*C := by
    zify [show j ≤ Q by omega,show C ≤ A*Q by omega,show C+j*A≤A*Q by omega]
    ring
  rw [show (10^k-j)*(A*10^k-C)=_ from val,ds_block k _ _ rQ]
  have sub := sub_block_sum (k:=k) ap (r:=C+j*A) (by omega) mQ
  dsimp only [Q] at *
  omega

set_option maxRecDepth 8192 in
/-- Small probes recover the unordered pair of end digits of a zero-interior word;
    the Q-1 probe recovers their order. -/
lemma sparse_separated {k A C B D : ℕ} (hk : 3 ≤ k) (ap : 0 < A) (a9 : A ≤ 9)
    (cp : 0 < C) (c9 : C ≤ 9) (bp : 0 < B) (b9 : B ≤ 9) (dp : 0 < D) (d9 : D ≤ 9)
    (ab : A*10^k+C < B*10^k+D) :
    ∃ n, 0 < n ∧ n < 10^k ∧ digitSum (n*(A*10^k+C)) ≠ digitSum (n*(B*10^k+D)) := by
  let Q := 10^k
  have q : 1000 ≤ Q := Nat.pow_le_pow_right (by decide : 0<10) hk
  by_contra! same
  let tests : List ℕ := [1,2,3,4,5,6,7,12,13]
  let sig (u v : ℕ) := tests.map (fun t => digitSum (t*u)+digitSum (t*v))
  have eq : sig A C = sig B D := by
    apply List.map_congr_left
    intro t ht
    have bounds : 0 < t ∧ t ≤ 13 := by simp [tests] at ht; omega
    have ac := sparse_small (A:=A) (k:=k) (show t*C<Q from
      lt_of_le_of_lt (Nat.mul_le_mul bounds.2 c9) (by omega))
    have bd := sparse_small (A:=B) (k:=k) (show t*D<Q from
      lt_of_le_of_lt (Nat.mul_le_mul bounds.2 d9) (by omega))
    exact ac.symm.trans ((same t bounds.1 (by change t<Q; omega)).trans bd)
  have cert : ∀ a c b d : Fin 9,
      sig (a.val+1) (c.val+1) = sig (b.val+1) (d.val+1) →
        (a=b ∧ c=d) ∨ (a=d ∧ c=b) := by decide +kernel
  let i : Fin 9 := ⟨A-1,by omega⟩
  let j : Fin 9 := ⟨C-1,by omega⟩
  let l : Fin 9 := ⟨B-1,by omega⟩
  let m : Fin 9 := ⟨D-1,by omega⟩
  have va : i.val+1=A := by dsimp [i]; omega
  have vc : j.val+1=C := by dsimp [j]; omega
  have vb : l.val+1=B := by dsimp [l]; omega
  have vd : m.val+1=D := by dsimp [m]; omega
  have c := cert i j l m (by simpa only [va,vc,vb,vd] using eq)
  have neq : ¬(A=B ∧ C=D) := by rintro ⟨rfl,rfl⟩; omega
  rcases c with ⟨e,f⟩|⟨e,f⟩
  · exact neq ⟨by rw [←va,←vb,e],by rw [←vc,←vd,f]⟩
  · have ad : A=D := by rw [←va,←vd,e]
    have cb : C=B := by rw [←vc,←vb,f]
    rw [←ad,←cb] at ab same
    have ac : A<C := by
      by_contra! leA
      have opposite : C*Q+A ≤ A*Q+C := by
        have h := Nat.mul_le_mul_right (Q-1) leA
        have qt : Q-1+1=Q := by omega
        nlinarith
      exact (not_lt_of_ge opposite) ab
    have both := sparse_flip (k:=k) (by omega) ap ac c9
    have diff := same (Q-1) (by omega) (by change Q-1<Q; omega)
    change digitSum ((10^k-1)*(A*10^k+C))=digitSum ((10^k-1)*(C*10^k+A)) at diff
    omega

set_option maxRecDepth 8192 in
/-- All same-length pairs with all-nine interiors can be separated. Small
    probes and four mirror probes leave exactly the sharp 2/5 pair. -/
lemma dense_collision {k A C B D : ℕ} (hk : 3 ≤ k) (a2 : 2 ≤ A) (a10 : A ≤ 10)
    (cp : 0 < C) (c9 : C ≤ 9) (b2 : 2 ≤ B) (b10 : B ≤ 10) (dp : 0 < D) (d9 : D ≤ 9)
    (ab : A*10^k-C < B*10^k-D)
    (same : ∀ n, 0<n → n<10^k → digitSum (n*(A*10^k-C)) = digitSum (n*(B*10^k-D))) :
    A=2 ∧ C=2 ∧ B=5 ∧ D=5 := by
  let Q := 10^k
  have q : 1000 ≤ Q := Nat.pow_le_pow_right (by decide : 0<10) hk
  let probes : List ℕ := [1,2,3,4,5,6,7,12,13]
  let mirrors : List ℕ := [1,2,3,4]
  let sig (u v : ℕ) := (probes.map (fun t => (digitSum (t*u-1):ℤ) - digitSum (t*v-1)),
    mirrors.map (fun t => (digitSum (u-1):ℤ) - digitSum (v+t*u-1) + digitSum (t*v)))
  have eq : sig A C = sig B D := by
    dsimp only [sig]
    apply Prod.ext
    · exact List.map_congr_left (l:=probes) (f:=fun t => (digitSum (t*A-1):ℤ)-digitSum (t*C-1)) (g:=fun t => (digitSum (t*B-1):ℤ)-digitSum (t*D-1)) (by
       intro t ht
       have bounds : 0 < t ∧ t ≤ 13 := by simp [probes] at ht; omega
       have sa := dense_small (A:=A) (k:=k) (by omega) cp bounds.1
        ((Nat.mul_le_mul bounds.2 c9).trans (show 13*9 ≤ Q by omega))
       have sb := dense_small (A:=B) (k:=k) (by omega) dp bounds.1
        ((Nat.mul_le_mul bounds.2 d9).trans (show 13*9 ≤ Q by omega))
       rw [same t bounds.1 (by change t<Q; omega)] at sa
       omega)
    · exact List.map_congr_left (l:=mirrors) (f:=fun t => (digitSum (A-1):ℤ)-digitSum (C+t*A-1)+digitSum (t*C))
        (g:=fun t => (digitSum (B-1):ℤ)-digitSum (D+t*B-1)+digitSum (t*D)) (by
       intro t ht
       have bounds : 0 < t ∧ t ≤ 4 := by simp [mirrors] at ht; omega
       have ca := Nat.mul_le_mul bounds.2 a10
       have cb := Nat.mul_le_mul bounds.2 b10
       have sa := dense_mirror (A:=A) (k:=k) (by omega) cp bounds.1 (by change C+t*A≤Q; omega)
        (lt_of_le_of_lt (Nat.mul_le_mul bounds.2 c9) (show 4*9 < Q by omega))
       have sb := dense_mirror (A:=B) (k:=k) (by omega) dp bounds.1 (by change D+t*B≤Q; omega)
        (lt_of_le_of_lt (Nat.mul_le_mul bounds.2 d9) (show 4*9 < Q by omega))
       rw [same (10^k-t) (by change 0<Q-t; omega) (by change Q-t<Q; omega)] at sa
       omega)
  have cert : ∀ a c b d : Fin 9, sig (a.val+2) (c.val+1) = sig (b.val+2) (d.val+1) →
      (a=b ∧ c=d) ∨ (a.val+2=2 ∧ c.val+1=2 ∧ b.val+2=5 ∧ d.val+1=5) ∨
        (a.val+2=5 ∧ c.val+1=5 ∧ b.val+2=2 ∧ d.val+1=2) := by decide +kernel
  let i : Fin 9 := ⟨A-2,by omega⟩
  let j : Fin 9 := ⟨C-1,by omega⟩
  let l : Fin 9 := ⟨B-2,by omega⟩
  let m : Fin 9 := ⟨D-1,by omega⟩
  have va : i.val+2=A := by dsimp [i]; omega
  have vc : j.val+1=C := by dsimp [j]; omega
  have vb : l.val+2=B := by dsimp [l]; omega
  have vd : m.val+1=D := by dsimp [m]; omega
  have c := cert i j l m (by simpa only [va,vc,vb,vd] using eq)
  rw [va,vc,vb,vd] at c
  rcases c with ⟨e,f⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have x : A=B := by rw [←va,←vb,e]
    have y : C=D := by rw [←vc,←vd,f]
    rw [x,y] at ab
    exact (lt_irrefl _ ab).elim
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · change 5*Q-5 < 2*Q-2 at ab
    omega

/-- At length at least four, a zero-interior word and a nine-interior word
    already have different unmultiplied digit sums. -/
lemma different_interiors {k A C B D : ℕ} (hk : 3 ≤ k) (a9 : A ≤ 9) (c9 : C ≤ 9)
    (b2 : 2 ≤ B) (b10 : B ≤ 10) (dp : 0 < D) (d9 : D ≤ 9) :
    digitSum (A*10^k+C) ≠ digitSum (B*10^k-D) := by
  have q : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
  have lo := ds_block k A C (by omega)
  rw [Nat.mul_comm (10^k) A,ds_small A (by omega),ds_small C (by omega)] at lo
  have hi := sub_block_sum (k:=k) (h:=B) (r:=D) (by omega) dp (by omega)
  rw [ds_small (D-1) (by omega),ds_small (B-1) (by omega)] at hi
  omega

/-- Among all pairs with uniform zero/nine interiors, at every length k+1
    with k≥3, the only collision on the entire lower block is the sharp pair. -/
lemma structured_collision {k a b : ℕ} (hk : 3 ≤ k) (ab : a<b)
    (ea : ∃ h c : ℕ, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧ (a=h*10^k+c ∨ a=(h+1)*10^k-c))
    (eb : ∃ h c : ℕ, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧ (b=h*10^k+c ∨ b=(h+1)*10^k-c))
    (same : ∀ n, 0<n → n<10^k → digitSum (n*a)=digitSum (n*b)) :
    a = 2*(10^k-1) ∧ b = 5*(10^k-1) := by
  have q : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
  have ds : digitSum a = digitSum b := by simpa using same 1 (by decide) (by omega)
  obtain ⟨A,C,ap,a9,cp,c9,e1|e1⟩ := ea <;>
    obtain ⟨B,D,bp,b9,dp,d9,e2|e2⟩ := eb <;> subst a b
  · obtain ⟨n,hp,hq,diff⟩ := sparse_separated hk ap a9 cp c9 bp b9 dp d9 ab
    exact (diff (same n hp hq)).elim
  · exact (different_interiors hk a9 c9 (by omega) (by omega) dp d9 ds).elim
  · exact (different_interiors hk b9 d9 (by omega) (by omega) cp c9 ds.symm).elim
  · obtain ⟨a2,rfl,b5,rfl⟩ := dense_collision hk (by omega) (by omega) cp c9
      (by omega) (by omega) dp d9 ab same
    rw [a2,b5]
    omega

/-- The high-block digit sums can be compared using only the carry out of
    the lower block. The lower products are assumed to have equal digit sums. -/
lemma shifted_test {k a b j r : ℕ} (same : digitSum (r*a)=digitSum (r*b)) :
    let Q := 10^k
    let u := r*a/Q
    let v := r*b/Q
    digitSum ((j*Q+r)*a) = digitSum ((j*Q+r)*b) ↔
      digitSum (j*a+u)+digitSum v = digitSum (j*b+v)+digitSum u := by
  dsimp only
  have canon (x : ℕ) := Nat.div_add_mod (r*x) (10^k)
  have q : 0 < 10^k := by positivity
  have val (x : ℕ) : digitSum ((j*10^k+r)*x) =
      digitSum (j*x+r*x/10^k)+digitSum (r*x%10^k) := by
    have id : (j*10^k+r)*x = 10^k*(j*x+r*x/10^k)+(r*x%10^k) := by
      rw [Nat.mul_add,Nat.add_assoc,canon x]
      ring
    rw [id,ds_block k _ _ (Nat.mod_lt _ q)]
  have low (x : ℕ) : digitSum (r*x) = digitSum (r*x/10^k)+digitSum (r*x%10^k) := by
    conv_lhs => rw [←canon x]
    exact ds_block k _ _ (Nat.mod_lt _ q)
  rw [low a,low b] at same
  rw [val a,val b]
  omega

/-- When no low-block multiplier distinguishes the inputs, the whole
    question is equivalent to a shifted digit-sum test with 1≤j≤9 and 0<r<Q. -/
lemma upper_block_iff {k a b : ℕ} (hk : 1 ≤ k)
    (b10 : b<10^k*10)
    (low : ∀ t, 0<t → t<10^k → digitSum (t*a)=digitSum (t*b)) :
    (∃ n, 0<n ∧ n<b ∧ digitSum (n*a) ≠ digitSum (n*b)) ↔
    (∃ j r : ℕ, 0<j ∧ j≤9 ∧ 0<r ∧ r<10^k ∧ j*10^k+r<b ∧
      digitSum (j*a+r*a/10^k)+digitSum (r*b/10^k) ≠
        digitSum (j*b+r*b/10^k)+digitSum (r*a/10^k)) := by
  let Q := 10^k
  have q : 10 ≤ Q := Nat.pow_le_pow_right (by decide : 0<10) hk
  have qp : 0<Q := by omega
  constructor
  · rintro ⟨n,np,nb,diff⟩
    let j := n/Q
    let r := n%Q
    have h : j*Q+r=n := Nat.div_add_mod' _ _
    have j0 : 0<j := Nat.div_pos (by by_contra! hn; exact diff (low n np hn)) qp
    have j10 : j<10 := (Nat.div_lt_iff_lt_mul qp).mpr (by rw [Nat.mul_comm 10 Q]; exact nb.trans b10)
    have rq : r<Q := Nat.mod_lt _ qp
    have rp : r ≠ 0 := by
      intro z
      have hi : j*Q=n := by simpa [z] using h
      have zeros (x : ℕ) : digitSum (n*x) = digitSum (j*x) := by
        rw [←hi,show j*Q*x=10^k*(j*x)+0 by dsimp only [Q]; ring,ds_block k _ 0 qp]
        simp [digitSum]
      exact diff ((zeros a).trans ((low j j0 (by omega)).trans (zeros b).symm))
    refine ⟨j,r,j0,by omega,Nat.pos_of_ne_zero rp,rq,h ▸ nb,?_⟩
    intro equal
    have test := (shifted_test (k:=k) (j:=j) (low r (Nat.pos_of_ne_zero rp) rq)).mpr equal
    rw [show j*10^k+r=n from h] at test
    exact diff test
  · rintro ⟨j,r,jp,_,rp,rq,size,diff⟩
    exact ⟨j*Q+r,by omega,size,fun e => diff ((shifted_test (k:=k) (j:=j) (low r rp rq)).mp e)⟩

/-- An injectivity certificate away from the label, together with the exact
    2/5 plateau, identifies the only possible collision on the full lower block. -/
lemma collision_of_window {k a b : ℕ} (hk : 0 < k)
    (qa : 10^k ≤ a) (ab : a<b) (bt : b<10^k*10) (ua : a%10≠0) (ub : b%10≠0)
    (window :
      let Q := 10^k
      ∀ x y : ℕ, Q≤x → x<Q*10 → Q≤y → y<Q*10 → x%10≠0 → y%10≠0 →
        x≠2*(Q-1) → y≠2*(Q-1) →
        (∀ t, 0<t → t<Q → digitSum (t*x)=digitSum (t*y)) → x=y)
    (low : ∀ t, 0<t → t<10^k → digitSum (t*a)=digitSum (t*b)) :
    a=2*(10^k-1) ∧ b=5*(10^k-1) := by
  let Q := 10^k
  have q : 10 ≤ Q := Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have ten : Q%10=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 10 hk.ne')
  have fUnit : (5*(Q-1))%10≠0 := by omega
  have qb : Q≤b := qa.trans ab.le
  have small : a<Q*10 := ab.trans bt
  have fp : Q≤5*(Q-1) := by omega
  have ft : 5*(Q-1)<Q*10 := by omega
  have ne : 5*(Q-1) ≠ 2*(Q-1) := by omega
  have flat (t : ℕ) (tp : 0<t) (tq : t<Q) :
      digitSum (t*(2*(Q-1)))=digitSum (t*(5*(Q-1))) :=
    (nines_plateau hk (by decide : 2 ∣ 10) tp tq.le).trans
      (nines_plateau hk (by decide : 5 ∣ 10) tp tq.le).symm
  by_cases x : a=2*(Q-1)
  · refine ⟨x,window b (5*(Q-1)) qb bt fp ft ub fUnit (by omega) ne ?_⟩
    intro t tp tq
    rw [←low t tp tq,x]
    exact flat t tp tq
  · by_cases y : b=2*(Q-1)
    · have eq := window a (5*(Q-1)) qa small fp ft ua fUnit x ne (by
        intro t tp tq
        rw [low t tp tq,y]
        exact flat t tp tq)
      omega
    · exact (ab.ne (window a b qa small qb bt ua ub x y low)).elim

/-- The different-length obstruction occurs at arbitrarily large input sizes:
    the least probe is seven greater than half the larger input. -/
lemma late_probes_unbounded (M : ℕ) :
    ∃ a b : ℕ, M ≤ b ∧ a<b ∧ a%10≠0 ∧ b%10≠0 ∧
      IsLeast {n : ℕ | 0<n ∧ digitSum (n*a) ≠ digitSum (n*b)} (b/2+7) := by
  let k := M+1
  let Q := 10^k
  have kp : 0<k := Nat.succ_pos _
  have large : M<Q := by
    have h : M<2^(M+1) := by exact (show M < 2^M from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ M))
    exact h.trans_le (Nat.pow_le_pow_left (by decide) _)
  have q : 10≤Q := Nat.pow_le_pow_right (by decide : 0<10) kp
  have ten : Q%10=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 10 kp.ne')
  refine ⟨Q-1,2*(Q-1),by omega,by omega,by omega,by omega,?_⟩
  rw [show 2*(Q-1)/2+7=Q+6 by omega]
  exact sharp_half kp

/-- A proposed ordering of a finite sample is automatically a permutation
    when consecutive keys strictly increase. -/
lemma injective_of_rank_certificate {n : ℕ} (key : Fin (n+1) → ℕ)
    (order : Fin (n+1) → Fin (n+1))
    (adj : ∀ i : Fin n, key (order i.castSucc) < key (order i.succ)) : Function.Injective key := by
  have mono : StrictMono (fun i => key (order i)) := Fin.strictMono_iff_lt_succ.mpr adj
  have inj : Function.Injective order := fun i j h => mono.injective (congrArg key h)
  have onto := Finite.surjective_of_injective inj
  rintro x y h
  obtain ⟨i,rfl⟩ := onto x
  obtain ⟨j,rfl⟩ := onto y
  exact congrArg order (mono.injective h)

/-- Seven decimal digits read by place value, for the bounded certificates. -/
lemma seven_digit_sum {x : ℕ} (bound : x < 10000000) :
    digitSum x = x%10+x/10%10+x/100%10+x/1000%10+x/10000%10+
      x/100000%10+x/1000000 := by
  have last := ds_small (x/1000000) (by omega)
  have s0 := ds_split x
  have s1 := ds_split (x/10)
  have s2 := ds_split (x/100)
  have s3 := ds_split (x/1000)
  have s4 := ds_split (x/10000)
  have s5 := ds_split (x/100000)
  simp only [Nat.div_div_eq_div_mul] at s1 s2 s3 s4 s5
  norm_num1 at s1 s2 s3 s4 s5
  omega

/-- Check adjacent natural indices in independent blocks of 64. -/
lemma adjacent_from_blocks {n : ℕ} (score : ℕ → ℕ)
    (cert : ∀ b : Fin (n/64+1), (List.range 64).all (fun r =>
      let i := b.val*64+r
      (Nat.ble n i || Nat.blt (score i) (score (i+1)))) = true) (i : Fin n) :
    score i.val < score (i.val+1) := by
  let b : Fin (n/64+1) := ⟨i.val/64,by omega⟩
  have reg : b.val*64+i.val%64=i.val := Nat.div_add_mod' _ _
  have hh := (List.all_eq_true.mp (cert b)) (i.val%64)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0<64)))
  simp only [reg,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq] at hh
  exact hh.resolve_left (Nat.not_le_of_lt i.isLt)

set_option maxHeartbeats 1200000 in
/-- A finite certificate with one labelled word. The base-79 key only uses
    raw digit sums, and the label is off for both inputs in the conclusion. -/
lemma ranked_window (start n labelled : ℕ) (size : n+1=81*start) (tests : List ℕ)
    (bounds : ∀ t∈tests, t*(100*start)<10000000)
    (order : ℕ → ℕ)
    (cert :
      let sample (i : ℕ) : ℕ := 10*(start+i/9)+i%9+1
      let value (x : ℕ) : ℕ := x%10+x/10%10+x/100%10+x/1000%10+x/10000%10+x/100000%10+x/1000000
      let key (x : ℕ) : ℕ := 2*(tests.map (fun t => value (t*x))).foldl (fun a s => 79*a+s) 0 +
        (if x=labelled then 1 else 0)
      let score (i : ℕ) : ℕ := key (sample (order i % (n+1)))
      ∀ block : Fin (n/64+1), (List.range 64).all (fun r =>
        let i := block.val*64+r
        (Nat.ble n i || Nat.blt (score i) (score (i+1)))) = true) :
    ∀ a b : ℕ, 10*start ≤ a → a < 100*start → 10*start ≤ b → b < 100*start →
      a%10≠0 → b%10≠0 → a≠labelled → b≠labelled →
      (∀ t∈tests, digitSum (t*a)=digitSum (t*b)) → a=b := by
  let sample (i : Fin (n+1)) := 10*(start+i.val/9)+i.val%9+1
  let value (x : ℕ) : ℕ := x%10+x/10%10+x/100%10+x/1000%10+x/10000%10+x/100000%10+x/1000000
  let key (x : ℕ) : ℕ := 2*(tests.map (fun t => value (t*x))).foldl (fun a s => 79*a+s) 0 +
    (if x=labelled then 1 else 0)
  let perm (i : Fin (n+1)) : Fin (n+1) := ⟨order i.val % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  have adj (i : Fin n) : key (sample (perm i.castSucc)) < key (sample (perm i.succ)) := by
    let score (v : ℕ) := key (sample ⟨order v % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩)
    exact adjacent_from_blocks score cert i
  have inj := injective_of_rank_certificate (fun i => key (sample i)) perm adj
  have covers {a : ℕ} (low : 10*start≤a) (high : a<100*start) (nz : a%10≠0) :
      ∃ i, sample i = a := by
    let v := 9*(a/10-start)+(a%10-1)
    have rem := Nat.mod_lt a (by decide : 0<10)
    have div := Nat.mod_add_div a 10
    have vs : v<n+1 := by dsimp [v]; omega
    refine ⟨⟨v,vs⟩,?_⟩
    dsimp [sample,v]
    omega
  intro a b aL aU bL bU ua ub ao bo eq
  obtain ⟨i,ai⟩ := covers aL aU ua
  obtain ⟨j,bj⟩ := covers bL bU ub
  have keyEq : key a=key b := by
    have same (t : ℕ) (ht : t∈tests) : value (t*a)=value (t*b) := by
      have pa := seven_digit_sum ((Nat.mul_le_mul_left t aU.le).trans_lt (bounds t ht))
      have pb := seven_digit_sum ((Nat.mul_le_mul_left t bU.le).trans_lt (bounds t ht))
      exact pa.symm.trans ((eq t ht).trans pb)
    simp only [key,if_neg ao,if_neg bo,List.map_congr_left same]
  have xy := inj (show key (sample i) = key (sample j) by rwa [ai,bj])
  exact ai.symm.trans ((congrArg sample xy).trans bj)

set_option maxRecDepth 32768 in
/-- The lower-block probes distinguish all two-digit inputs except possibly the labelled word. -/
lemma two_digits_classified :
    ∀ a b : ℕ, 10≤a → a<100 → 10≤b → b<100 → a%10≠0 → b%10≠0 →
      a≠18 → b≠18 → (∀ t, 0<t → t<10 → digitSum (t*a)=digitSum (t*b)) → a=b := by
  let packed : Array ℕ := #[
    0x35000c0046001d0025003e000500150026001e0047000e00060016002f0027000f0007001f0030002800100008003100110019003a001a000200030004000d, 0x4100490039000000290021004a0032004200090022002a0001004b003b00120043000a0023002b0033004c003c0013001b002c0034000b0014001c0024003d, 0x44004d0045004e002d004f002e00360050003f0037001700480040003800200018]
  let row (i : ℕ) := (packed[i/32]?.getD 0 >>> (16*(i%32))) % 65536
  have checked := ranked_window 1 80 18 (by decide) [8,9,6,1,3,2,7,4,5] (by intro t ht; simp at ht; omega) row (by
    dsimp only
    intro block
    fin_cases block <;> decide +kernel)
  intro a b aL aU bL bU ua ub ao bo eq
  apply checked a b aL aU bL bU ua ub ao bo
  intro t ht
  have h : 0<t ∧ t<10 := by simp at ht; omega
  exact eq t h.1 h.2

set_option maxRecDepth 32768 in
/-- The lower-block probes distinguish all three-digit inputs except possibly the labelled word. -/
lemma three_digits_classified :
    ∀ a b : ℕ, 100≤a → a<1000 → 100≤b → b<1000 → a%10≠0 → b%10≠0 →
      a≠198 → b≠198 → (∀ t, 0<t → t<100 → digitSum (t*a)=digitSum (t*b)) → a=b := by
  let packed : Array ℕ := #[
    0x560182001d000d008f0015023801df003a006b01760125003202300073001a00ec00d0011900c801dc0077000e0016003b0239017f007400d101220017012b, 0xc0035022f02b101d601de012402ea01850031002900e30011011c009200cb006a00b30062001900eb007200bf00c700cf006e0254028d01490005007601d3, 0x6100080059002800690010007100200018006500be00c6006d01070181028c024b014002ed0148001c0233007501fa004d000400ef017901280014008e0086,
    0x4400ce0013000b017801a001c1007d002c008500340290019d00ca025701d502e9018401dd011b017c02a80123008900ea00aa00da00e20091003800c20164, 0xe10058016300600070000f001f02ec01f9006400bd01370106006c0305024201f101d900fe0293013f011f00e60232001b0095014700ad0003012700ee0180, 0x17700230308028f012a01fd02150194024e025600c9029f017b01d40183019c011a023600680007010a00d90143002f005000880090015b003700c100a10080,
    0x19701d8029200a401e80272013602ab009400e5012e00c500f500dd01f0023100cd0053008c00ed0012003301b8013e019f01c0011e0146007c0126002b0167, 0x17a00c001a3029600e9028e0152002600b000670109000600470036002e0101015a0087007f009800d80142004f005702cf01f802eb000a00fd00ac006302fc, 0x15e014500f400e400c401af00dc016600cc011d010d0022002a0255030702ff020c01bb012901f402ae01fc024d0214013a02450193018b006f01210235019b,
    0x3e02910323030b019e026900ab01ef00090271025100d402f3021801e70196013501d7017e004a02a2018e009b0052009300a3012d02aa0083008b013d01b7, 0x110020b01eb019a018a013901fb019201db02c601a2024400a70141024c0025010000af0151023c0131006600e800460234002d010800f8004e007e00e00275, 0x20f01be015501ae0144013c0104009a01a600db015d00a2008a0165010c0021008200c3007a0203030602f601b202a502fe01f302ad021301ba02ce01200161,
    0x1ca021b00d7031a02c9030a032200510268018d01f7013402270302029902170270026000d30237025001950248017d02a1004101e60039012c02a90049016d, 0x2cd013002a40160019901910138029c02bd028401e200df024301f202c501a1020a00ff00a6009e01ea003d004500e7005501da00ae023b002400f7026c0274, 0x24702a001b50113014c01540206009900b20079013b0030010b00fb01a500400103015c00810048032602f5020202fd01a902ac01b90158025300b601b10189,
    0x21a0212026b00d60170030102c0031102b00319032102c8025f02670309026f02f901ee0298013301cd021e01bd020e02e102260216018c01f600d2024f023f, 0x2f4024a00b502c402a30157027b026302e40283014f01a80198005c02bc022a018801e901b001e1003c00a50273023a019002b4004c00de009d0054008d00f6, 0x1bc023e013201e5024602f001ac02f8015301b402d802e0014b00b900a900270205011200b1007800f2003f00fa0102029b02010325031d02cc0252015f012f,
    0x4b02b300430084014e021902090116016f026a0211026602c702b702af025e02bf02870329030002970310026e020d02a7017301ed021d01cc031801f501c4, 0x1e027e029a00d500b402cb031c02c3005b032403140105024902db0221027a02e3024101a7028a015602bb030402290262025a000201e00187018f009c01d0, 0x1c3022d0328026d030f016a01e402b601b3017202be023d011101ec01cb0162028602e702f7032002ef02d701ab014a02a6005f029e00b800a800f100f900a0,
    0x2c202ca0240028102fb02da02d2014d0289020003030261022001c702b202280259000100fc01cf01860042007b01bf011500bc0208016e02100204025d0265, 0x1c2032702b501e30169025c02640118031f017102e6022c0295031701aa027d02ee0285009f02de029d015900b7009700f0005e022402ba031b031302e2005a, 0x2d501500294030e0316005d022b0096022301d20000031202b902c10278028002f202d102fa028802d901ff0258021f017501ce01c6020700f301b600bb0114,
    0x22502e801a4010e031502dc028b022202d4030d01d101c902b802f1027702d0022e016c027f01fe017401c501ad00ba025b0168010f031e011702dd02e5027c, 0x2d60279021c02df0282030c02d301c80276016b]
  let row (i : ℕ) := (packed[i/32]?.getD 0 >>> (16*(i%32))) % 65536
  have checked := ranked_window 10 809 198 (by decide) [97,89,83,59,67,73,41,37,13,31,1] (by intro t ht; simp at ht; omega) row (by
    dsimp only
    intro block
    fin_cases block <;> decide +kernel)
  intro a b aL aU bL bU ua ub ao bo eq
  apply checked a b aL aU bL bU ua ub ao bo
  intro t ht
  have h : 0<t ∧ t<100 := by simp at ht; omega
  exact eq t h.1 h.2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32768 in
/-- The lower-block probes distinguish all four-digit inputs except possibly the labelled word. -/
lemma four_digits_classified :
    ∀ a b : ℕ, 1000≤a → a<10000 → 1000≤b → b<10000 → a%10≠0 → b%10≠0 →
      a≠1998 → b≠1998 → (∀ t, 0<t → t<1000 → digitSum (t*a)=digitSum (t*b)) → a=b := by
  let packed : Array ℕ := #[
    0x12bf09410f2c04a302330edb15e90bb1012800ef0b7804ab0452082a08320ba512bc04af0b540b03011c012407d900cb16430f3504ac0bae08330b5d01250bb7, 0x4510b6f00e607d808290821083104a617510aa90f380afa12b3025704ae19c1126207d0012b01130b4b01230eff00c20071011b077f05ba045500ca1642163a, 0xf3b12b6093812be022a094008e70ed21d4804a20ba8049a0e8104490bb00b5715e0158f082d023205bd12650095011f04aa012707f40b1e00ce00ee01d903f8,
    0x19670341024e160407c70af100b9095c0256077e01fd00c90ea5010a0ef6046d00680560011a0b93072505b902360070044c001703fb00c10b7b00d115e81639, 0x5d5047003f700e5174807cf16f70828082007d7049d04a50aa01d4b0a4f0cbf13cd05b10f2f012207760f370bb4012a163d04ad0112045419c012080ede1259, 0xafd0ee11cee082c04991d470b560440120b02390f1a0491012600dd008c00ed0b660074009407eb079a0ac4003b01d0011e00cd017f00c504a9039e0b150450,
    0x92f12bd02291535126402210e27088d093f158619c404a10baf0e78158e036503ef0116104605bc198b044807f308240b4e05630ce3125c0ba701d8127d07d3, 0x1dc0b8a00e90b7a072400c001f400b0128007f700c8055f0235046c050603a10b720016000e00770b3915df0f3a0f3208de093712b506c81acf05b408e6176c, 0xd0005f12b915fb1cf1196605d80453024d0bb304430b5a00b815aa0c6502e70953006f0e9c080f022d12a10b2101a303f2006703fa041304640e4b01010109,
    0x119071c093b13730a970cbe0f3605570eed0bab01210245083001fc095b076d090211ff07750e840ed505a8190d05b01e5606cb163c0f2e0edd0129011115e3, 0x46700320416008b0abb00e40c89017e044f039d04a40338044b1af3081f19c707c616ee13c40a4e0a461d4a0cb6104913cc049c07ce160311ae09f5169d077d, 0x11d057b07990ec0006b008305d40f11066e05cc017604880ef904900b96001a0218025107e20b0c00cc003a00dc04370073079100ec00c400d4074003f604a8,
    0x115120a0af4044716070cda1a7507ea03ee034401c703e60ed8082301df077900bc05bb0cc21c94046f122307d2043f198205090afc0b4d0ce2010d0093161f, 0x1cf088412630aa311b115851640103d035c0fec0b5502301274095f12020a6a082b104507f204980238196a04a019c30562030b19311ced0e87198a0ba607ca, 0xd00af001d00f808e50f3908dd0f31088c125b0ee0152c093612b415340bb6174b05b306bf0e1e05ab1763171208d50220039514db1e59092e13e80dcd055a,
    0x46b04121061022c1247019a00150efc0108045b0ac70b20080607b50b18040a010007230b8107f603a002340182122601db07ee0b30050500e80b71047300bf, 0x5cf00cf03f90c0b1c97127715a10f1d059f00a7079d1298006e01d3014903f100e00b6901eb19a6046303b90b79048b007601a2008f005603980adf0e420066, 0xbaa057e0380005e024400b7054e196d094a08f908e1095a125f0b5103470224158903e912b81dfc04fd095208a80254082f01f3023c05a7190c0b000b5915e2,
    0x93a00050cc50f2d0e7b06ca0ed4163b15a90120028d0ee4076c0827080e1d0900c70e9309011ad206e31a99055605d70edc0bb20c5c07d60e8315f20df10671, 0x1cf0155013c30e2a049b0cbd044a09321d4906c209f41aea0cb50a3d044202de15fa11a5032f07130118169407c51372127f099b071b05b70c6413cb18b31319, 0xc2f0011129b128300c300290e9f0ef80175039c05c3042e045e0b8d048700d3040d0031001903f500e3044e0a45104819c611541040176f09ec0fef136a0774,
    0x7205cb008202500eb704a7061405210039006a057a0f08009202480b750436010c02ea03bc047f0ab21616007a0b950c8007880737073f0b3c00b3081215c5, 0x126b0a61095e095619280cc102370cd919810466043e03e51930018507c91c930c8807781d2d048f04150e6603dd020f0572010401f700db01be09050790008a, 0x5610ce1046e19690343044606e607e90af315e600bb0c6802b1106415ad0822049f016d0217160601de079815fe030200eb16f1093e0707091d06650b4c0770,
    0xa690afb0e860fe319790ef019c207d10cb9022f0e7e00621e71161e035303ed011407e10a101d0c1201121a01d610440f92103c0feb19101a1b0508163f05db, 0x18d706b60e2d0cd105aa11a801c608d4088b0b5c13c7022711c9170916b814811dff138e174a0dcc11b0038c03941ad50d730a9a12090aa20500071f087b13df, 0x472046a0431055d019907ac000c0b170b270ed71e580dc40f3008dc14da033b0bad092d152b13e70a49088314d2175a0559115705b20edf125a05510bb51c3a,
    0x1070ec3008e0181045a03b0006500ae079c0055040100e701d201e2001407940b680cdd00ff00d7128f11cc07430ea2048203b807ed001c039f0b700abe00f7, 0xdf0b0f0148075b07fd07f510600596059e0f1c199d004d04110140041904090689046219a5123e12250ad60ac60ca41007003500a601790ef3009e194c0397, 0x125e0223054d1a90023b04f40aff09511598089f0075024b0df00a85158805240c0a121d0b991622021b0f1401da022b05450b1f11ed01910086006d07b407e5,
    0x7d51c960d970efb17151caf057d04fc01ca0826048a0b5007cd077c03e805751913126e02ed08f8005d120500c608870b600617080515a005d605c603770b58, 0x8a708f0105803460af7035f033e01fa1a3f12b701ea080d1d000de809490253082e0e8a0900084e0e8206c91ad105ce1da208d8174e0c02067019851d080f34, 0x1170668176e14f6137113100c6b00be1c3d07120e390e290aa6152f038f000402d51f6718b20441127605b60a6d10fa0ed303260ba91a780e7a06da172d15e1,
    0x3f00cbc0a3c09390e211ae1176613eb09eb076b13c218590fe60992104705ae131808e00c631547127e0cc406b90cb409e3071a0f951e740c5b0dd009311cef, 0x20600fb047e03b3007900300b740089042d15bc0c2e12410b3b001004040bd500200b84039b03f415f11153154f0284114b103f06c11369196c19c5099a0fee, 0xd208fc0b9400da12920ae2080907b801bd00b203dc0c260b3300280b1b01f60eae01030038023f0b8c016405180b6c0425072e040c073e0736128208110c77,
    0x1b500591d2c156b00aa15c408ab1cd3160d02e101ee06ad05711ab403bb044d048e04860e5d024707f1058105c20018019d024f029003d40520122904760435, 0x91c129a02f904650cc00c670c0e050705da04450c87016c15ac0ce0095502e9127a00e2192719a9102b04c70f17008100690e9e0e4500910ef7010b05690787, 0x1cb201dd100a02a800ea078f19880a070ee70af2197015fd017c136d1211060b0f89158c06fe0914191f15a412bb03e407e01d0308c31697093d0c7f03ec1615,
    0x9b6094d07c8034a020e1e170e960a6009041978049e0fe203420cd8160519680f91065c0184068c059915e500610383190f05d21aed0cb80b0200ba06dd0414, 0x7160d7213c60a9904f7116f1385071e038b103b0fea0eef163e06e50e0c08e41063095d022e0a58076f045d077709350c5f036215f50e7d1d241e6801d50a0f, 0x9ef0aa10d191da5088201cd16af15530a4811af11a703321334165e105b1dfe148014270dd30cc804ff022613de138d00080b9c0cd018ce1a7b0b5b1c391be0,
    0x10fd1478087a114e0bac12000b531d0b08d311c01ad40e2c03930ed605a90558104318b6170013d606c50e851e57187d0dc316f018d60d6a14d90e24055013e6, 0x13092007ab07dc07420959009d0471046907ec100603af0c9b059503bf194b041800340abd073a0503004412350793000b00ad0428115614d117490a40033a, 0x3b704eb013f0e9916190f1300f60b98007d00640410199c01880408004c043007e40461001b075211cb0b3f0e4803d70400129e00d6047913910ab50acd00fe,
    0x128600de068007a301d1075a078b0b1619430fad008d0190053c0cdc0b0e01780eba0ea10ac504590180062f005418f20396105f0f0b02120cd403a7021a0b90, 0x4f313ca051b04810b5f0d3d117212040a7c0886121c0f1b0e691e3b00850544058d0ec2079b11e4162100a503050c8315c808150c4a01c11d2701370b67002c, 0x7b3080411931a870a2b0b4f02cc0701104f057401a00293010608961d0f13a9087e1ca6077b1214094801f10a8405cd19840c01192b0afe0eda01c919940170,
    0x56c052307d40af60de71a1e0d761724174d19e506d10f23057c031d034505c50242066f08a60ca307cc024a02ec04890d8e04ca1cae01e10b060d960b77170c, 0x1912082516f40845061602221601036e1cff0356158701f908ef084d0a1310f116d316bb1cf70a6402e407fc089e0a6c07731a3602521a7705541ad00eea0efa, 0x13e213ea055c038e12240cc30c11152e127513171c9511c3000311ab14ed00bd1be30aa50e79033d15970ffe035e06e90f33197c08f7006c125d105710a01067,
    0x65f1c3c1af01f6610f90e300e2005ad08d717ff09300f8c185809e20dcf1546033517140c6a060e18b91ad803e707110a4c06671e6b0c5a14d50a9d07220989, 0x114a176d08df0fed103e13680c090f941c550cbb0fe5027b06b80dc7175d16410ddf153e14f516311e1a130f149c1f0d0c62126d06c00e2805b51765196b0ef2, 0x1b4005805270ae115b3023e080811e70810072d128907f0001f0485042c002f03b2123803d307b7047512280b8300fa0c250b2a01630b320800039a1e730991,
    0x8008aa1281073501ed124008a200b10568007800270b3a000f024607af07970b730c1d050f0b120b6b057800a100880b8b0ebd043403cb0b1a11cf0e54075e, 0x15bb156a0bd408f300a90851102a047d1aab19a806a404c603aa0ad903ba0bcc051704240ac1003703f30f0e028f194f06530e44048d019401ac019c041c0efe, 0xe11279169606f515a30b42086916251c791022032911150e9d014319a017301cd20ca703db156200500287015b04be01020fd11a5a01f501e507e8040300f2,
    0xa0603eb131309ad0205093c0c6e0b630e8d158b0fb01291053f1d230632159b09131299090b191e196f05d1040b05900c0d037a1ca9192e0183122019160cd7, 0x60202d815f40c5e05c905980c0519b8088a093407860954009015ab0e03176908ba1511035908fb197f045c068305800fe90a8803820e0b094c0444021502f0, 0xdeb09fe0cdf01d40c86076e00d9090312aa091b12711e0e1d1b05d90f90190e06e41aec08e310620f880c6606d415e4068b0c7e02e81cca1a93126115fc1009,
    0x187c0b010a9813dd1384029f036108c20a571b860eee0e950db20fe11dbd06dc0cb71cb109b50ee608db0c2d1ae40f160af91cfa0308017b1e5f006015ec12ba, 0x2251d0201cc0879054f071d11b70715138c18c5147f12da0944081806c41ad3104203921a7a0aa80cc7038a000704fe1f8218b50d18116e1a21132b066b0173, 0x160c141e1c5810a30e3c1532136c16550e2b154a09e6033119870d7910520a3f11a604f60d6918cd16a609ee155214f90e230ccf0b521dfd0dca187402e00c76,
    0xc92000a0502114d0a471166115506bc0d1010fc17501da4142616ef13330e7c1e77185c1bdf105a10f41d0a1001033913d5147714d018230dd2137c13c50995, 0x458075107390814161003d600ac0023041f0b87129d00f50407012e07310f0a046803a6018719420abc03b6046003be04e20b3607db004302110b8f0eb1040f, 0xc49007c09170ab40c4101b807bb0c290b3e002b03ce04ea00330c820e3f12951ccd0012004b00530bf015c703ff12440958053301670741161811ca078211db,
    0x7e30b1d09500e9813370427075902090c7a074902fc03ae058c0cd3100518e90fac0f53059c06770e47100d0eb9053b00d50cdb0417078a017700a4122c15bf, 0xa73138806f80b9f07a21de11ab711390f12009c008419a30e600f0202ab02190b0d0792058408ff0ec10b9716200e680ae5156e062601c018f1080c08c60136, 0x104e091f17031192031413a8137001f000fd199319dc0b050ea00197024905221a7e192a07aa042f13c90e80037d05c4193a0dee05120d3c02c30c9a087d0b6e,
    0x1a1d04fa169a16ca0304192213a015a7118a16ba16610ec90a22106609d10615167915d707cb134f11711d060d340ccb0e9002eb0a7b0d8d0105051a07720a63, 0xd6d1cf61d0e0a120a2a070007fb02e3057304c9048004c1068f16f306a71ca50d1c174c0a0a16001973016f06e81983089d056b0b760ca204781c9d077a0b5e, 0x2921cb50ff50ed9019f0af50231089501e8120312131097109f15f809f216b21a2d1e32105609b901f8034d1d1e02720fa402410146028a084c08ee0844083c,
    0x1eb30d8513901f65038d0d750a9c1ae714d413e111c211aa147b0aac0721121b11690a6b0a5b1d3f0ffd197b1a7618980e0f035d035501c806e0033c11181025, 0xdce0aa4152d0553065e05ac130e14f40c001c541c3b0f931bfb06b71911105e17fe14931442060512ad1e1108d6170b0c0814ec11ba02db07191be2126c1628, 0x988060d00631e6a033417a51f0c0dd61dc0153d1e190a4b149b16300a431d26171b0ef118b80c1010f00c690dde18d11b891e621a96066615e7175c055b1713,
    0x3ca0ea405260ad0047c048408a107ff002e07ae07a6122f0b29185717641e720dc614e413e91aef0cba0fe40e1f11510ee908850f8b13d90c611c4c185f1754, 0x1e4004700f1019b01520b6a0796041b0bc308ea072c1237002607df080711ce08480ab8073d0b3111e605b80c1c03b103990eb401ab0ac0042b0433001e069b, 0xef5048c1727194e03a9199f015a07ef0ca6018b023d032004cd042310bb051e12270bcb0ad8004f11de07550036101903da050e03d20b1900f90b82056f13ac,
    0x7f07b60c4d0e6302cf1d2a15cb0e430f0509231c78155900a80850075d0899078e00a00b110efd19460474064a0ae01a00102105f90f7704bd0c9e014203c2, 0x1aa2118d058f131204e507be0a8708601915121f013a16d601ec1a510fc802860193102919a700570fd018f500980ebc15b216240bd304b50d9107e7161c1561, 0x125019971ca009ac1ca806820b9215080c7d02ff00d81288090a13e5117508b101bb0c2c08811268008703790c0c0e021925159a05c81a92034005361278123f,
    0xc1408da158a05c01cc9192d067a0db112900912063106291d1a0b091adb0d5803ea0f0d04021e1d0f560ae814b70a7f1270088919b702140b62120705771cc1, 0x15920a6706ec0868121705d0195e06db197608fa0c04028e017a126003811a39027e068a19af15eb15a2057f1aeb0cd60da910080dfa05970f8f0f870c240cde, 0x32816340dea08f209330371035008c1035809fd03070f15170f0c851c1f15f307040a2e1a8a02ae09a405870296020c1e051d120c5d1db40e8c1510094b08b9,
    0xcce1383153118730aa7094318bc066a1f7904f5049412d114f811c6110c08e20ee51b2c176818021d630f261ae306d30360172f0255053e0faf08a90e941760, 0x1da312d903300611197e186b0c6d00061c4f18c414d80e3b18d4071417c91e76149f0d7013d40d1f0994081713221541132a0a9f0c7514f001cb1bfe039102d7, 0xa3e1f28137b02df1822115d0d0f187b1986066211140d7806bb18b40fe80fa71551174f105913320e221b85017209e51f8114250cc6164c0dd11cb01d011549,
    0x141d1d421cf906c3114c14760ff809ed1a791041136b0af81a200e331bde1c5716f616950dc9173f185b109a0de21c7010fb181a098c10f3105110001e351e6e, 0x86c129412dd129c09570947080303bd0593045704060f52015e078110040be7002204e103ad03b50b86124315be0c400bef0b350b2d128c090e072810a21165, 0xc2008a50ea807b20750160f073803d50b140b7e03fe05830208053216170c2804d9009b03cd15b60c380ae40730080b1949052a061d11ea01660e3e00520009,
    0x1ab6012d1565040e0eb003a50adc0ac302aa0eb80b8e01af08fe08c50e5f0fab0e461336123b0ab30042007b07ba199a0f01004a0cd20b3d18e803c5045f0c79, 0x11301aae0bcf07da10df02a208bd0f190db5094f1a5d01bf0200041e0c81002a02f31ccc15c61d8700a307890fb31c73076101b70e5711d20542156d08130748, 0xd330977024013a703641397081b1929136f051904f913161670069e191913c81170127c0c910b6d0c991253118115ce12f500ab19390e671733021008f60f09,
    0x9c81d050ca10f9b01960a090ded09d01cac0a7209b006ff00f400fc169915a616600e6f16b110be063506f70b1c091e159e091619d3064d037c0cca139f0b45, 0x13d13460d941a2404c00ff4018e08940291019e188f0323068e118918971cc41c9c132e0de506860b9e016e0a8b0e0602fb0b0401ef1cb404770511056a100c, 0xe8f0a110d1319bb0a210fcb034c1e291d3609e91d3e1ce516a90a010771083b1d150a19137f06ef1a1c104d192104b8165806df0426101c02ba059b19720d1b,
    0x1ba111381117014515f706d710241d0d0e0e16fa151402690c4815ef099819a206a6134e037403030a6203540a5a02e2084309b801d715ff07a1157d0c7101e7, 0x87c147a092612a40aab18d01be1105d0e260c0f18771a8d143914eb07181b2f138718e00ffc183e02890f4a1cfd06e71065197a10961dd80fa316f204c80e7f, 0x1f9d16271e691db710f71ae60dd50d840a9b13e011c11212065d055202810d7c022811b917a402da11a909f113d012ac138f1bf203331e101492158d1a3c0720,
    0x116016c1148a1d1d1d251f0b1c5b0a521aee0d7406c70e360f8a1b8817530e971150060c170a14411a9505011c4b1f851ac61bfa170213d80d6c1ade0ee818b7, 0x1dbf185e14e314d31e61116817fd154d1eb20a4a06041805110f1e0816b90d2b0dc50c600f29176b175b14210b6510550a421c431e181d6615d6149a0c0718c8, 0x7fe07de031709220b3812a003d905150c950eab042207ad0025084711d5101803c1047b048310ba0ab7064100460acf0c9d03d10151051d074c073c07a5042a,
    0x18a15c213a30c440f6e0fbf0ea3002d0e4a0e5a05660b2805f004cc18f40bf302ce079502c60abf041a0eb30ad70e9b11cd0890161b0785089811dd0754171e, 0x78d0d371558084f1352075c11e50e621d290a0d1613003e0d8801310734083f03c9009f04c404b403a810280ef4055e0b101945194d04320bca122e19f70f76, 0x117404dc043a162315711bc51020199e0192069218ec0fcf0fc7101000f001e30ca50c4c16cd004e091a0275167c1cd016d508c915ca00970139014107e60bc2,
    0x70312870b8902e60c7c07641e1413dc138b0bba02fe05bf058e19960c1303780cd5195d0df9121e12360f8e191c0da80d4f193d0a760a7e01610c2311841267, 0x52509d415910ecc121614ae170e0d5712b002a514ff021308801726085f0628053508b808670b91120e1ada06fb0da0162b052d13ab147e0a2d04e41d110ba2, 0x1a911cc00679053d08a00ebb0c0312060b610888150f0a861a380d9019040b0806d20fae007e06201d2119241955175705c7145d13e41599031f06301a480e09,
    0x170601ba1d5a118c126f1ce81dc30bd2020b14b60a5e02f602030f2519ae0f0c1a89189b19df113305760eec0f5503571ab1027d01b2024c0681056e1a811cb8, 0x15ea05af037002ad0f04172e05861b2b15da16b517a81a300a251767030601fb0cfe0c840c2b0de91ae2036808f116331dab11f608d90e8b0a6615071c9f1c1e, 0x1ca71f80049303901329187a0610192c1f70017114ef11ad14451bf50cad116c11c512d0033f10b2034f1e4d09a3085708b0090906aa111b175f03271103198e,
    0x7bd1801098b1e6d14d713bb0f9e1f7812d808e917c80a9e1c6f094209e40d160a4d17361c4e10500d6f149614e71af20aaf15381ece1e1c0816011011bd186a, 0xc741c671321181918111e651cf81e341bfd137a149e1f1f115c18bb0e320dc818721548153002d60661066918d3197d0c6c1c1618cb0d77033717c01a1f1540, 0x16f50d1e0c1b0285185a0fe71ba416020ff713111975141c14f70608169c10a11c561e2c0f4d1c4612c80e3a182106ba19be16e50dd90fa60ccd1ddb1f271d39,
    0x11e903b403ac194003fd15b50b2c0adb0b240bde03a40c37128b123a08020b7d0aba0b341232086b07a90be60993109918621d411b841e75110b0de110f20fff, 0xf590f101a03040503cc04e80ebf0e56058a0529015508a404d811e108bc072f0049155c072707b101ff0ad30ea7129315bd0c2708b412dc0760004108630946, 0x8ed07580c78074701b61c72089c07fa0c1f05d30dac053910de0eaf1aad03c40bce045601ae0ac20bee07b9156400210165124211270fb20e3d05410b8501a6,
    0x9a0faa172a10d61a5c08f5015d04d008fd0f180ae3156c00510b0b0e5e18ef0d5b1085080a0e4e173213af0a311e38160e029902070bc619480780084b094e, 0x137611f90b1301950dec188e0644037b191811801d4505100497059206f619ca0b441222132d090d12d40a821cab0d3a12ec124a16d90f511ab50f0002a11a54, 0x150b013c031a067d06851396164f0d8b09c70c70091506340b9d09af0a8a1513127b041d064c00f31c19119011780c471cdc02c909bf096e1cbb133d12f407c1,
    0xc170dfd059a0cc90d93165710bd139e035b0e0504b70ecf134d1d04062c0f9a1aa515a5069d0aeb101b0ca01d7e0f7105f30c98131519ba0c90026002f2081a, 0x1cfc0db41595036b02fa01e6098f19b21ca30c3f13251cf409761a6c0a081989197100a2068d06d61b471920159d04bf165f0fc216a81d35100b1961169806a5, 0x34b0de41835157c19a1181d15f6103415ee101317e4099706951e2019910ffb02a91dcf14ba0f49127313451cc301341ce416a00a18030a1574183d083a0322,
    0x14381a8c1f94036303730fca16371b980a5909a71c8b06ee06de02880ff30d1218960e0d017d136e112f111609b70f410fa206ce0a00018d10231cb3014408c4, 0x10f61d5d19e21f7c12ab12a304f818bf09f8142018df0e8e0b641999125209250a5114f31be91abd02d908cc01ce1a3313861ae513cf18760aaa066d1f8405a2, 0x176a0e351b2e1a941491104c1440154c0e2509e80d2a1b8715331e0f0ddc1eb11886186e0d7b1ccb171111b81c5218c710541bf907171c4218cf060317010f20,
    0x15cd100313d70f281f431f2b0d6b137e0d221add110e1e071f9c16671e60148915441d141dae14301c6a1db61c5a1c0117ab0a4106c61a840d1a0c0606be1ba0, 0x5e70f6502c5042903d0139a114f17a31e50115f09f014791804105c175217421d6516b00280133516f9109d1762185d110610b51dbe1a3b1d1c11671bf114e2, 0x7840bf209190c4304bb013015b9073300240e590e410ade0b2f12f8050c11d4074b086f1297075308460911072b073b08360504088f03c8051404210bea0c94,
    0x4cb1bbc03c01944101f0e4904c316730c9c047a0ace18eb026c0f6d13510045018903d80fbe07dd1ccf12460c8c100f1612003d11dc0d3615c116cc167b0c3b, 0x2bd1b6b0c4b0fc608c00ab6161a08c8134918410096030e0bc115c90e610eaa09b30e5116c4157006381c760fb61d2809210274129f083e078c0d2e10170f75, 0xeb219de19540e001a800ba10d9f120d04e3085e0534122d19ee0c530d4606fa0d4e04db0b480b37037f00b6117b138a0a75013807a40fce0a040e9a156818f3,
    0x28c0c2a13d313a2065003e00cfd076301b91cdf196414031a571183016013e313db0a7d13aa14b512af12661d69087f0a0c1e0b0a1c12a713821d180c22193c, 0x14240b071dc2056d01f214540bc90cf506780c7b02fd191b1cb7145c09cb031609d3118b0627172515060b800b881a3702a410c101a915d10a2418fb15d90158, 0x36714a506f216ac081e199506e205be051c17051ad9112a06a10f540daf1ab0031e162a0ee30e9213311a2711730ecb06a9189a125619340bb905651892198d,
    0x175e01b102e505550585020a020217a71ac916b410a9175610d91e44089714ad19d60a2c0e720a65034e061f02f502430e081d511d20097a1215052c15900d7f, 0xa5d1c8e08561a2f165b1bc40f240bd102ac1c1d029c10270eeb01a104d3151702cd19031a881dba0d8f1580036f0f03111a08af14fe160a1cc716320702170d, 0x1bf41b4a0ccc1d811f6f11bc02dd0a3413b209291e131495148d19231f771ae9143c07bc0cac14e60aae187111c412cf11b4147d116b10b1113216d41df316fd,
    0x1ec514ee1a98187914440c1a010f1b9b168b06601c660492136115f91c4d11ac17bf1e1b169b1e6413ba16dc04391c0d18e309f31c9e18ca18c215a813201bec, 0x3360f4c098a1f1619b51c5e0a550c731e2317b71d301f1e0fa51ecd17c7060719741aa808e8111215371bfc1102186914d60d1d0d870c1218d2171d153f027c, 0x1b2a109818000f8d0e31060f1ba318101fa01dd21c151e6c0d6e186110370de00ff618200f9d0a44149d19bd18080f441e5c1c450dd814de1d381e2b1e3312c7,
    0x8ec074f084a11e00757072607f903a303ab0ad20b2b0ab90eb6053807a804df04e70b23085a08b311d808620bdd12311dda1f260d151ce71d40116318181af1, 0x4cf0f0f0fa9193f12db17291563155b004803fc089309450ea60154086a11e80be51a0208010f58128a0a2813ae0da3053013a607b00aca123900400ab108a3, 0xf500ada1a5301a5057907a00ebe089b0bcd1c71075f18ee172109d70e651084135501ad0c1e0f0703c30b7c19fa06130e4d10d510cd05ca0d5218e60d5a0bc5,
    0xd3905910643150a12f30f6805ea0ec60bed07c0043d0a7912d3118f111e16d801fe173108f4014c08421dde1aac1a5b16d0107c029815b40d01167f015c0e55, 0x14b1090c1cf309be09651d751502026f0d3112e3076714b9081919370c9702c80d8a139512eb030111f00706126a11770c8f1aa40496069c19801b4619171221, 0x17c31a4b0df4035218340674013b192f164e0099188d0ff20c9f0b43032109ae1324064b062b021613441947131c0a811c9a11f81e2f1cdb0c3e11870cb01460,
    0x10330f401caa06cd112606841bbf0de30dfc067c101a19601656058913140a891a120c160f990dab10bc018c0633195817db18950aea1a630e04169f159c1ca2, 0x15dd19070f700c4606231d441272162e09a61594063b03190fb9096d1dc61ceb02c00a300fa1164605f20e750bbd14990133133c08bb12cb1c18031106ed19b1, 0x69403720c6f151216e81e701b3e06d503090d920fb10c361d3c0fda19b9121902b00fc91cba17e309ff0fc11c82157305400db31636098e02f11c8a0a68161d,
    0x14ea1be81c00021e104b1885066405a11b2d18be1865187514371f7b05481251087211c80f48178a036a183c18141cfb035a04b61b8f15ed02a01a9c11361012, 0x6bd19d913ce154309f71710027f1a3a0b0a017414c914f21f931c51170817391c101bf80dbb1adc1ed10ba408cb1d5c092412491f7312a21f3a13751f8b0d82, 0x1c491bf01d131e061488137d1f22099e1f2a1c691c61115e1ee90e340f1f1f8319e1066c186d0d211a8317611a8b1db5132c1cc21f9b199813be109c1a2a181c,
    0x1ba70f270ffa0dcb1b9f110509960d11199016a71d6416b718c61a32154b1759180310b41d5410ac0ece1acc17411e470ddb09e71c590a501e371053182c153b, 0xc321340086e08b712ef11ec086603c716720be910160be1050b0f64128e09100c8b03cf12f7072a141f17aa1dad1e4f1f421df6142f1b97110d100210f516f8, 0x1c750fbd04c2026b05de15b802bc1b6a15670bf119a40add12450f6c0e400c9304ba026309b2123d0e5816c3166a0835078304b213480c3a0b260ad515c00c42,
    0x59d100e08c7167a014702731838003c1cce1b1118ea17e70fcd0f740e500918161104200fb514bd0f5c02b4129608bf074a012f083d073209fb155f11d30d2d, 0x11fc097913fa13da1cd60c21193b0cf406470b2e015f068815d006a019fd0bf9138111820b4713990da60a1b0d45125509c2037604da156f090809aa0fc51b62, 0x13a1150e023a0a74064f138912d7030d0ba00bb80b7f14fd1d171cc60ea90bc8120c04fb0d5502c413d206f906f108cf144b1cbe1e02124d19cd07c4005c1328,
    0x69802a303df101e05131ac8081d18fa19d51d600cec1423133012a615b012ae19dd1a3e052b061e157710c0162916091db9032509ca0315193314530df70aee, 0xd35014f02f416cb1db1137901e91c85097114021a7f1899019806e10564165a0dff0def10d01891145b195b09d214ac0eca01b0037e0e071a261bb30e890e71, 0x10a81129107f190a0f2b05f617040d2514a40a2310d8172c0e9101a8151616a30dae015716521d0718401d1f02011c1c1ac01d6815d816fc16b31d99117a1dea,
    0x4381f6e1f5e1307028b11211745029b1a561c8d0a5c08551bc3198c1a2e06d91119113117550a0316ab06a80a0b0bd010261aaf157f0ee204d2135003661a6f, 0x10e0e381c0417c609da00b517b61d7818c114840d7e1358076202dc159f1b41186810b81878188911b3191a06b01bf305a5116a18e2143b16821a8f0c520cab, 0x187018c917be102e1e0a1a9f14dd1c0c147c19ac1f7f1ae00f9c1ec41ebc09991e5313b91aa711111f971f9f0928088e0cb313b1136015360aad11bb1b9a1c5d,
    0xf4b1e221f150a3319bc1c6d1b920bc00d861ce6116215f01beb1cde1e631d8011090f431dc919b40a540c72115a14941a4e14431ae81a9702831e5b1e121b49, 0x17ae143311521bbb1ba217a61ecc09ea154e0d140fdd1f1d0dd71e2a1dd90c19181f1c1411421817180f1c4412c6171c10361d2f1807148c060618da19631d37, 0xeb50e5c18e50cf8123012fb051f04d60a1f139d0d4911df08610ead10cc03a20d510b22052f074e07a70ac911d713a504de08591dc1186018501f461dd114e5,
    0x13ad0f4f097d0d000d9a089a07f80841079f1d84003f16c7014b07560746083908491a0105c119f90f570ad1134c172004e609d6107308920bdc015316760ab0, 0x19f10be4188c118615010a780a7012d212ea117e14b0043c16d71d2b0f06107b0e4c01a40bc417280e641ddd18ed155a09ce0570135408eb1a52167e10c416cf, 0x2660c4511ef07660df302c7126912b20a5f1210133b0c8e15c3053712e214a81e2605e11e161d330d300c350bec12c2131b1c99049514570caf064217c203e3,
    0x118e07050fd9062a11351a4a1a9b143f0fc003180c9607bf1a090e6c15d417da05e910dc16df0f801b350c5606220a8006fd0bbc1b650f6702a703490ae91cea, 0x92c17ba02bf0f470c3d061a1490026e19261aa30daa1957162d1ab3195f13640dfb06ac0c15067319061c17164d0d891c8105f10300067b145f0fa00f6f0da2, 0x1e6f1e6702b701321ca11894178903101ce21d3b14061718063a178102f8121814b801bc15931a420e741cf215091d6c0964020d1c9112ca03690a270a0e0f5f,
    0x9a50fb8103219b006cc1b3d060a02af112d19771dd517e2168e164502970d590588111d1936183b18331bbe10110693161408b20f9815dc0a2f18fe0d38180b, 0x137411bf14f11cb90d811ed00871149817d21c4013b501c414c01e2e1c0711c7193e0dba05a01f9212480d6118641f721bf7054704ee0f3f1635158303511d43, 0x1ec8182b08ca18bd1bb61b9e1145099d186c146f021d1c501b4514e916b61be7153a13bd1f6a1d5b175816ff0dda1b4d0ec519d00ecd0ba31ac309f60b4a19d8,
    0x1f8a1c60098d1a721c68142e11f71e3e0a371bd71f3916ae18dd1bef1f191f211a310612103a17071b8e19e01f7a18d50d280d711ee01a820f1e1738165d0b9b, 0x1fa318841a2910b3198f110415420ff90ff106631ba61ee817401c481acb1bff17a916e71f2914c814e113231c0f1e8f1e461dac1e36169e1ded1f411d9c1d53, 0xc31182f025a0acc14b40bd811e308650729083408b61285062e0be80be0123416690f63085d133f12ee12e6109b1b96181b1df51e4e10ab1f31104a0fa81813,
    0xfbc08be08ae146309a1090704b104b903c6026a0c3905941b6115b702b30fc417e6013e155e02620c8a16710ad412f6199b086d128d0f730f6b123c090f0f5b, 0x69719cc1a350aed0ceb06461cbd0b460a83054b031c195209c10d4c124c12d60b251df90bf809a9178d17de0fb415661b080e4f0543194a11eb1c741e3a1b10, 0x5ed063e0da51d900cfb107617231d5f13f109701d570d5415af132f005b087505f50968050a07c3125412a502cb144a11f309c9150511fb1c1b117913780dfe,
    0xd951b591a6e13d118901abf1a2501a7069f0dad15cf0ed1101d157610cf1db01cad01e019321651036d064e150d14520bc714010156131f1a1519e406d01398, 0x1a551da80978173c16a219fc19091d160e8810c71cc50e700a1a1901076a1cfe081c14bc09b114a3014e1c841c7c13f9134713c10d9d067f0f221015112810bf, 0x12ce06f00de61bc202bb1b69160815151d6710e8018f19d40f2a16aa1a6606870d24030c06d810d7029a17440df6183f04d118371ac7165903241327157e172b,
    0x32c11591cdd0caa1ad71a8e186f05a418881b40143a10b70c511f9619f41e52065611b212fe00b416fb1baa11200fcc03750a0216eb16d2107e164913801f25, 0x17c51867110018d919621d7f0dbe1c0b1e0917bd13b0098009d90cb20c591a451f5d14830f831e01092703de09fa0fd41f761c641f8e08ce13061357135f1bea, 0x1d6f1c6c1f550bbf0d7d1c031cd51eec1bda142a1f0411100e371a860e2f19ab1bb21b99102d06af1a9e14221aa61b481b381f7e0c18188018e1154518c01ec3,
    0x1e5a1035195a17b51a4d1a3d0fdc17ad14dc0282181e09901dd00a531e4a1c131556184714cc18161adf180e18061596148b19b31d2e1f3d1f4514321e211d77, 0x134312fa08580838139409c50745139c065204d504dd0d4812f216c216381c8c10af1f141ebb1dc811610f4210f811081bba11411b911db80d2c1f9e17f6184f, 0x171f0eac13a404c50f4e134b0ac8079e106a16ce16c6097c09740cf71675016219f80cef107205161a5910c3166d09cd0891074d18e411d60e530d400e5b1d83,
    0x12e114051ce11c900c3c0d9917170c8d0beb143e0bfc03e214a705e80c55043b19f00f6606f4144e0a77117d1f49014a08400a160567167d0cff15691cd11353, 0x16851dd40cae0f7f0a1e12580da1092b145618320619067202ef1b641c980be30af0120f06fc11240d501d7b17d911850bdb0d2f025d130a17b11436135b0765, 0x1cd901b30fe01a4906ab1956168d10d31ab20a0515ba026d145e1bbd17800df2188b18930f970e6b112c06a315d31b0b18fd1b34191d12c112a91e0d10db02a6,
    0x16441dbc0bbb12b11a410fb7034806391b7d17e115db17b90f4615001e151e5e19e808d202be1dcc0f5e16be05e002041c8814871e6602f70a56030f0c3413fd, 0x1f61016a087017881ce9183a0a6f1a9a09d50fd8196e158211340e0a10820a26052e1d221d32029e12c91905062109b41d3a157a19bf0265162c14af02b60f3e, 0x1b9d0dc1180a09dd1bee14e816fe17d114c71ac20b4101c314661f711e8619cf1d9311ee1f8914151bce1be618631b441f690d60054604ed0ec411b6116d0b49,
    0x18cc1bf60d0706b3148f1031113c1ecf16ad1e251edf0a361ec71aaa1a1819d71737146e18831c0e021c13b4131a13bc1f9a16de13631e2d19351b4c16540b9a, 0x177814bf1853099c16a51e4510aa11be1c5f1c061bad17c11bd614e014971ed71dec18dc1ebf16e60e731b951f10160b0d801de41b5c1a691f381a281c3f1aba, 0x12e51ddc18121144182a1f300d271df41d9b1e8e1ba51b3c1b8d0ff00d1710eb1ee71bb510391c4706091f1817471a711d52165c1fa21e3d1aca0f9f15391f20,
    0x140901351284178409a008ad11e204b0145a04e917dd0c3008b51941053a02610fbb0acb122b146217d50f6214ab0864025912ed0bdf0f6a1233085c11da0bd7, 0x1d4e12d511fa1b580da40d3b05ec06760ec819db0cf2031309670a7a0645087404f10d4b1e39178c1de0090608541b0f0f5a058b1b0718f00f72155d06251668, 0x9c0150c131e0d531d4601861d5e07691ca41504119115ae02ca063d1575124b0df511f207c21d9f144913f80d4313b80d6414b305e40a291e3113c018f80271,
    0x1c7b0fc313f012cd106d16e2167816c902c212c5014d096f0cfa169106cf1a2c19e31a14199219cb0f21173b0d8c1bc11da719fb1a65172210ce1a0c1aff1b68, 0x1650183605f4067e1ecb108e1abe1df016ea164813671c1a1cbc1d5616d11075133e0ed016a119000e771b501a6d0aec14bb13261cf51377062d10c6031b0d9c, 0x14821cd41bd1005a1b3f10b61a7d05a3188706ae1ace1f5c18661df80655054a1f8d0bff05fc0f7a130517e5111f1743036c182609a81f1c101402b2107d0696,
    0x1959195119f317b408cd15551c121e000bf714fc187f0cb11eaa1f951c6312fd0fd30ca913561d761e410a3a17ed14cb02d21f4c14c317bc1c0a0c580c501f3c, 0x1d6e1c531f3410a61f241e4919eb1c831eeb1c6b18561f031a341ad61bb11a85102c10e70dbd1ee31472184610ff19aa182e0e2e14291a4c17c41f6d1f7d1f75, 0x18150d231148110719081bb91b901ba918d81a9d17f51b601c02180d1b371e51032b0f820bbe162f0ddd10ae153c15de1efb1eba1b80171a097f0fdb1dc709f9,
    0x106916740cf61a500cee12f9166c139b0ce6096b050d134212f1133a064919ff0d3f12e909c4139317ac1daf1e92184e1f4414311a44179c1bd91f54109e1158, 0x1e041cd805df1123069a188a0bfb16840be219ef10ca03e11d7a144d130906f31c771eef09bc16c50e5204bc1d82097b1560134a05f8097308370159074404d4, 0xc540d4702641e550f7e1d62108117d80ae70c3313f41cc8124f0a1d0fd719b614350878125712c01d7209ab08d11dcb145513010bda13fc02ee11fe19e7117c,
    0x92a18311b0a0618166418fc0d98171619141f4016bd12a81c871c7f1e0c09fc025c1dbb17f91ce00f5d0a15142d06eb06a20e011b6310da157915d210d20295, 0x1f6004ec029d15810a6e1c8f17b00f3d1b7401aa1e5d112b0db006511db31a4019651a5814041839177f02b51b230f860f4514a617e01787107909cc1d311d19, 0x1c3e1a6001c213b3140c1ebe143d146d1d8a0aef0d6714651f9114be15b101691362135a164b1c0514861f0706b21aa10d061b4306591a0f0b401be50db80a8e,
    0x1bed1bdd14cf1de31deb1eb61ab910301b9c1bb41b7c1b331ec61b4b16dd1b8c1a681b5b1f681aa916531f99177711b516a409dc19ce1b0218c31b5310e20e6a, 0x18521d9a17461ede1a701e8d168c18db16ed1a171e240f961b3b184a1bcd1e3c173e098311431f1717b8148e0dc01f0f1ac11ed61d921e7d10910a3514141bd5, 0x122a18e712e414510f6911d1140014590f61085b17d404e018091f581f481e851dd31f2f116418291bac113b1fa111131b9417d010ea188210380fdf0d2614df,
    0x1503135e16c80d4a13ef11f11de7130d1a2319da13b71d9e05e30a7104f0178b1ddf1b06058208ac1783061c14a21d86140808530531177b02580bd6012c11d9, 0x1a0b02681a131688136602b91afe14aa1074166f0ec71cec09cf1b670cf90a201e2816771c9b1b4f131d0e6e118814b212c40d420ce90d3219d218f705eb16e1, 0x11371a64108d173a1d5514610cf11938063c062406751dd7027013bf10c517dc1b0e1af61e301d9609e017cc1ec20e760312096607680d9b02c10d0a1eca1d4d,
    0xca80c4f0873021f14fb15231ef215d50c571bc81a7c054914c219f2065419500e151f641c090d6314690bf612fc0fba16471d3d12cc106c16e91f1316901bc0, 0x187e1b7710a511471e401b3614711ee21a741b5f1f33182d1bb810fe1df70dbc0bfe0fd21bb01f6c1eda17ec17bb0f79027805fb1ac502d11f74032a0f810d83, 0x1da618450dd4113f17fc180c17f418ff1c111efa1bd81def14181b7f1e9117b31f8c1eea16261e8919ea1f3b18251d6d17191ea11c7a1bd014ca1f531b5710ee,
    0x166b0ced096a12f00ce519f612e806401ea91ba815841c4a1f0210ad18551f2316c0179b1a2b1f1b1acd0a391554142817931b261f4b099f1e481c621a43184d, 0x9c3124e10700f7d17d71d5916630bd9025b06990bfa10c913f31a471d7113001dfb1e9505f704b309bb133915570150139209721eee096212e019fe05ef1341, 0x17f01f371e4c1daa14751d611cd71c8609a2142c11fd1d7913fb179f1b0905a619ad18300d3e10780f85064806911cbf0d561e54144c0da710d1177e087711f5,
    0x119c1f061b420658032e0d5e1a0618aa0168070a10800a14178606ea19e61b2211220f3c190b1ee61b1a17df195c02940df81d101db21e0316bc1c7e08d01578, 0x17351b520982168310e10db709db1a5f1ead1f901b8318811eb50fd6135914340d0d146405ff108814c61b320d661af91bdc1be410b90dbf0ae614131d911308, 0x140b1d891e841ed51f4f14ce17cf16e41f571bcc1bd41f3f115b1de21f0e148516931aa01ab81a16102f1b731b8b1b5a06b1113a17f81f881b3a1f9818ba1f5f,
    0xf60052813ff04d713f714481450164a10901dca1f47110a17af182817761e7c1c6e18491bab1b7b16ec1efe1b011a0e1b9310e9173d1ebd18511a4f0fde1a67, 0x16871a0a19d114581afd1d4c14a91d8d1d7d1d950d41130c17cb097509c60e6d1b0d1e1f19c9166e1c921a1a025f1304135d117f08521407177a1d85178211d0, 0x4ef05fa119f0a91112e10dd02b816e0168f1e27098613b61ec11772061b12c31dd60ce802671d3413651dce05e21f0a1af5106b1ce31eb90a170d090cf01b66,
    0x1a221b5e0c4e1e981ed91e8814681f4a147014171b1d17b21ee109df15cc1ac402d00bf50d7a18441ef115221de614a118f61bcf151a1baf1b561f630bfd0f78, 0x114617f30a38157b027716bf14c116661c3117fb1c081f121ef919e91dee1e8017a21abc06b5113e10ed1b761f6b1a6b17eb17920d6214fa1e3f10e51b6e01c5, 0x5e619f50969063712df12e71ea81d9d1e90179a1b2510a41f32184c18241f1a1ea01f5b1bc71b7e1b4e1a7318541bb70d29109417d31c4118de1ec91b05140f,
    0x19021d70107713f20d9e1df21da91e8c1c7d11f4141b1ee5054c10c819531e431cb6146c1d501da117d61dfa0876106f0f7c0d4d19ed1e94133809610ce405ee, 0x15261d88140a18a91ef51bd30a3b0d651b31065718a105fe0d041eac0d5d0db60386070909ba179e1f2e1e4b069016621d5817961b19063f0cfc1785177d1edd, 0xf841af81f05032d09811e7b1c3414cd16e31bcb1b7a1f4e14c514741b8a1b001a5e0fd51b5110e00e1817ef02d41f87173416921a051b8216db12ff1a0d1f8f,
    0x4ce177913fe13ee13f6144710b017f71ea41bdb1eed18271f561b720d0c1b391b211a461f36168a110118481c651efd177510871b29142b1f3e17ce108f1eb4, 0x1196070d1c891f011b0c1af41dcd0985135c10d41e1e1eb8025e1dc517711125144f16861eb0130311761d7c1cda0ce709bd096c1d74130b1a1119c81d8c1083, 0x1bc610931b041b7510e40d0810ec1b6d0e1b140e1a621a6a151914671c3017ea1b141afc1de51b5d016b1e7f02761c2818ad1f091f62065b1b550a900bf4119e,
    0x1f5a1f1117a11b241a19113d17fa1bae1b1c0d2017ca1ed81ec0184309de17991791108b1f5217f214a01665184b0dc21ef01e9f1e871d94157214161abb06b4, 0x1a04151d0a9407080002106e1df117951e4206361d981d4f141a1e8b1e831ed41da0177c0d441edc0cf319ec1de918f9141204f21e93096012de05dd05e51e97, 0x1f2d1c331bd21f861b791b711b300d0b027a16da0d5c02d314c4168116891b280f7b1bca1ef41c2b18b005fd1525108609e10a321af718a00e17146b038511a2,
    0x1dc41ef810cb1eaf060113021d731d6b09631a08107a13f513ed17741c5c179d1eab1b811b2010a71ee41f35114917ee1ea314730d031b181f4d17cd1efc1e9b, 0x17f115291b541a61065a1b6c10e3108a18a417900e1a14461b1b17e91a100db91842119d1c370d681c271afb0a8f0e12070c119518ac0389111c1c801ea71770, 0x1680151c0384000111a111990a931e8a0cea1de81d971e7a1e821d8f1ed3141105dc179810921f591e7e1f511f0017a01b131eb71b031f081d8b0984140d1e96,
    0x1e9e13ec10711b271f2c1ea21edb114017941b1710ef0279177314191c321bc91b1f1b700e16146a1b781e9a09d80d021ef315241c2a18af098718a71c220710, 0x1e811e791d8e1eff178f1f5017970d0e10891afa1eae0e1917e81c2e1a0706001ef718ab15281b121c36152018a30e110d5f1194070b0a9603881ea610c21d6a, 0xd051c2d1c25151f0e100a8d11a40a9503871e9d106810e610951b1e1ed21e991b6f1b161c210e1d1c2918ae0a92097e141018a61198189e070f11a0151b0000,
    0x119a18a81c231c3815210e13189c1e9c1c241c2c11a318b1151e119b0a8c108c152a1b150e1c18a51c20070e0e14189d11971e781ea51ef615271c3518a2178e, 0x1c26189f1c2f1518]
  let row (i : ℕ) := (packed[i/32]?.getD 0 >>> (16*(i%32))) % 65536
  have checked := ranked_window 100 8099 1998 (by decide) [997,99,504,337,331,509,339,73,83,197,404,263,23,503,999] (by intro t ht; simp at ht; omega) row (by
    dsimp only
    intro block
    fin_cases block <;> decide +kernel)
  intro a b aL aU bL bU ua ub ao bo eq
  apply checked a b aL aU bL bU ua ub ao bo
  intro t ht
  have h : 0<t ∧ t<1000 := by simp at ht; omega
  exact eq t h.1 h.2


/-- All positive lower-block probes agree in at most one ordered pair in
    each of the first three nontrivial decimal widths. -/
lemma finite_part (k a b : ℕ) (hk : 1≤k) (ks : k≤3) (qa : 10^k≤a) (ab : a<b)
    (bt : b<10^k*10) (ua : a%10≠0) (ub : b%10≠0)
    (low : ∀ t, 0<t → t<10^k → digitSum (t*a)=digitSum (t*b)) :
    a=2*(10^k-1) ∧ b=5*(10^k-1) := by
  refine collision_of_window hk qa ab bt ua ub ?_ low
  interval_cases k
  · exact two_digits_classified
  · exact three_digits_classified
  · exact four_digits_classified

/-- Exactly one input has a uniform zero/nine interior. -/
def H1 : Prop :=
  ∀ k a b : ℕ, 4≤k → 10^k≤a → a<b → b<10^k*10 → a%10≠0 → b%10≠0 →
    let Q := 10^k
    let boundary (x : ℕ) : Prop := ∃ h c : ℕ, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧
      (x=h*Q+c ∨ x=(h+1)*Q-c)
    ((boundary a ∧ ¬boundary b) ∨ (¬boundary a ∧ boundary b)) →
    (¬ ∃ x∈[a,b], ∃ d∈[1,2,3,4,5,6,8], ∀ i : ℕ, x/10^i%10=0 ∨ x/10^i%10=d) →
    (∀ t, 0<t → t<Q → digitSum (t*a)=digitSum (t*b)) →
    ∃ j r : ℕ, 0<j ∧ j≤9 ∧ 0<r ∧ r<Q ∧ j*Q+r<b ∧
      digitSum (j*a+r*a/Q)+digitSum (r*b/Q) ≠ digitSum (j*b+r*b/Q)+digitSum (r*a/Q)

/-- Both inputs have nonuniform interiors. -/
def H2 : Prop :=
  ∀ k a b : ℕ, 4≤k → 10^k≤a → a<b → b<10^k*10 → a%10≠0 → b%10≠0 →
    let Q := 10^k
    let boundary (x : ℕ) : Prop := ∃ h c : ℕ, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧
      (x=h*Q+c ∨ x=(h+1)*Q-c)
    ¬boundary a → ¬boundary b →
    (¬ ∃ x∈[a,b], ∃ d∈[1,2,3,4,5,6,8], ∀ i : ℕ, x/10^i%10=0 ∨ x/10^i%10=d) →
    (∀ t, 0<t → t<Q → digitSum (t*a)=digitSum (t*b)) →
    ∃ j r : ℕ, 0<j ∧ j≤9 ∧ 0<r ∧ r<Q ∧ j*Q+r<b ∧
      digitSum (j*a+r*a/Q)+digitSum (r*b/Q) ≠ digitSum (j*b+r*b/Q)+digitSum (r*a/Q)

/-- The exact classification on the finite range or the two uniform-interior
    families. Its exceptional pair attains the bound Q+3. -/
lemma known_lower_block
    {k a b : ℕ} (hk : 1 ≤ k) (qa : 10^k ≤ a) (ab : a<b) (b10 : b<10^k*10)
    (ua : a%10≠0) (ub : b%10≠0)
    (covered : k≤3 ∨
      ((∃ h c : ℕ, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧ (a=h*10^k+c ∨ a=(h+1)*10^k-c)) ∧
       (∃ h c : ℕ, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧ (b=h*10^k+c ∨ b=(h+1)*10^k-c)))) :
    (∀ t, 0<t → t<10^k → digitSum (t*a)=digitSum (t*b)) ↔
      a=2*(10^k-1) ∧ b=5*(10^k-1) := by
  constructor
  · intro low
    by_cases small : k≤3
    · exact finite_part k a b hk small qa ab b10 ua ub low
    · obtain ⟨ea,eb⟩ := covered.resolve_left small
      exact structured_collision (by omega) ab ea eb low
  · rintro ⟨rfl,rfl⟩ t tp tq
    exact (nines_plateau hk (by decide : 2∣10) tp tq.le).trans
      (nines_plateau hk (by decide : 5∣10) tp tq.le).symm

/-- On the proved classes Q+3 is a uniform upper bound, and the witness also
    satisfies the original strict inequality n<b. -/
lemma known_probe_bound
    {k a b : ℕ} (hk : 1 ≤ k) (qa : 10^k ≤ a) (ab : a<b) (b10 : b<10^k*10)
    (ua : a%10≠0) (ub : b%10≠0)
    (covered : k≤3 ∨
      ((∃ h c : ℕ, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧ (a=h*10^k+c ∨ a=(h+1)*10^k-c)) ∧
       (∃ h c : ℕ, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧ (b=h*10^k+c ∨ b=(h+1)*10^k-c)))) :
    ∃ t, 0<t ∧ t<b ∧ t≤10^k+3 ∧ digitSum (t*a) ≠ digitSum (t*b) := by
  by_cases lo : ∀ t, 0<t → t<10^k → digitSum (t*a)=digitSum (t*b)
  · obtain ⟨rfl,rfl⟩ := (known_lower_block hk qa ab b10 ua ub covered).mp lo
    have q : 10 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
    exact ⟨10^k+3,Nat.succ_pos _,by omega,le_rfl,(sharp_same_length hk).1.2⟩
  · push Not at lo
    obtain ⟨t,tp,tq,neq⟩ := lo
    exact ⟨t,tp,by omega,by omega,neq⟩

lemma add_units_bound (x c : ℕ) : digitSum (x+c) ≤ digitSum x + c := by
  induction c with
  | zero => simp
  | succ c ih =>
    exact (ds_succ_le (x+c)).trans (by omega)

/-- Normalizing a raw decimal column loses digit sum precisely when that column overflows. -/
lemma normalize_column (x c : ℕ) :
    digitSum (10*x+c) ≤ digitSum x+c ∧
    (digitSum (10*x+c) = digitSum x+c ↔ c<10) := by
  rw [ds_split (10*x+c), show (10*x+c)/10=x+c/10 by omega,
    show (10*x+c)%10=c%10 by omega]
  have bound := add_units_bound x (c/10)
  by_cases small : c<10
  · simp [Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,small]
  · omega

/-- A weighted sum of three words preserves its raw digit total exactly when every
    column is below ten before carrying. The statement includes arbitrarily long carry chains. -/
lemma weighted_columns (p q r x y z : ℕ) :
    digitSum (p*x+q*y+r*z) ≤ p*digitSum x+q*digitSum y+r*digitSum z ∧
    (digitSum (p*x+q*y+r*z)=p*digitSum x+q*digitSum y+r*digitSum z ↔
      ∀ j : ℕ, p*(x/10^j%10)+q*(y/10^j%10)+r*(z/10^j%10)<10) := by
  suffices aux : ∀ n x y z : ℕ, x+y+z=n →
      digitSum (p*x+q*y+r*z) ≤ p*digitSum x+q*digitSum y+r*digitSum z ∧
      (digitSum (p*x+q*y+r*z)=p*digitSum x+q*digitSum y+r*digitSum z ↔
        ∀ j : ℕ, p*(x/10^j%10)+q*(y/10^j%10)+r*(z/10^j%10)<10) from
    aux _ x y z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y z hn
    by_cases zero : n=0
    · obtain ⟨rfl,rfl,rfl⟩ : x=0 ∧ y=0 ∧ z=0 := by omega
      simp [digitSum]
    let X := p*(x/10)+q*(y/10)+r*(z/10)
    let c := p*(x%10)+q*(y%10)+r*(z%10)
    let S := p*digitSum (x/10)+q*digitSum (y/10)+r*digitSum (z/10)
    have lower := ih (x/10+y/10+z/10) (by omega) (x/10) (y/10) (z/10) rfl
    change digitSum X ≤ S ∧ (digitSum X=S ↔ _) at lower
    have normalized := normalize_column X c
    have val : p*x+q*y+r*z=10*X+c := by
      dsimp [X,c]
      linear_combination p*(Nat.div_add_mod x 10).symm +
        q*(Nat.div_add_mod y 10).symm + r*(Nat.div_add_mod z 10).symm
    have budget : p*digitSum x+q*digitSum y+r*digitSum z=S+c := by
      dsimp [S,c]
      rw [ds_split x, ds_split y, ds_split z]
      ring
    rw [val,budget]
    refine ⟨normalized.1.trans (Nat.add_le_add_right lower.1 c), ?_⟩
    have tail (w j : ℕ) : w/10^(j+1)=w/10/10^j := by
      rw [Nat.div_div_eq_div_mul,pow_succ']
    constructor
    · intro he j
      have hc := normalized.2.mp (by omega)
      have higher := lower.2.mp (by omega)
      cases j with
      | zero => simpa [c] using hc
      | succ j => simpa only [tail] using higher j
    · intro hcols
      have hc : c<10 := by simpa [c] using hcols 0
      have higher : digitSum X=S := lower.2.mpr (fun j => by
        simpa only [tail] using hcols (j+1))
      rw [normalized.2.mpr hc,higher]

lemma scaled_columns (p x : ℕ) :
    digitSum (p*x)=p*digitSum x ↔ ∀ j : ℕ, p*(x/10^j%10)<10 := by
  simpa using (weighted_columns p 0 0 x 0 0).2

lemma shift_sum (x i : ℕ) : digitSum (10^i*x) = digitSum x := by
  simpa [digitSum] using ds_block i x 0 (by positivity)

lemma shift_digit (x i j : ℕ) :
    10^i*x/10^j%10 = if i≤j then x/10^(j-i)%10 else 0 := by
  split_ifs with h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp [pow_add,Nat.mul_div_mul_left]
  · have e : i=j+(i-j) := by omega
    have pos : 0 < (i-j) := by omega
    have dvd : (10 : ℕ) ∣ 10^(i-j) := dvd_pow_self 10 pos.ne'
    rw [show 10^i*x=10^j*(10^(i-j)*x) by rw [←Nat.mul_assoc,←pow_add,←e],
      Nat.mul_div_cancel_left _ (by positivity)]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd _)

/-- The support tests use these three shifted copies of one word. A coefficient
    can be zero, so the same criterion also handles a two-copy test. -/
lemma shifted_columns (u v w i k x : ℕ) :
    digitSum ((u+v*10^i+w*10^k)*x)=(u+v+w)*digitSum x ↔
    ∀ j : ℕ, u*(x/10^j%10) +
      v*(if i≤j then x/10^(j-i)%10 else 0) +
      w*(if k≤j then x/10^(j-k)%10 else 0)<10 := by
  have h := (weighted_columns u v w x (10^i*x) (10^k*x)).2
  simp only [shift_digit,shift_sum] at h
  simpa only [Nat.add_mul,Nat.mul_assoc] using h

lemma larger_digit {a b : ℕ} (ab : a < b) :
    ∃ h : ℕ, a/10^h%10 < b/10^h%10 := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases units : a%10 < b%10
    · exact ⟨0,by simpa using units⟩
    · have lt : a/10 < b/10 := by omega
      obtain ⟨j,hj⟩ := ih (b/10) (by omega) lt
      exact ⟨j+1,by simpa only [Nat.div_div_eq_div_mul,pow_succ'] using hj⟩

lemma above_top {x k j : ℕ} (bound : x < 10^k*10) (hj : k<j) :
    x/10^j%10=0 := by
  have le : (10 : ℕ)^(k+1) ≤ 10^j := Nat.pow_le_pow_right (by decide) hj
  rw [pow_succ] at le
  simp [Nat.div_eq_of_lt (bound.trans_le le)]

lemma top_digit_one {x k : ℕ} (low : 10^k≤x) (high : x<10^k*10)
    (binary : ∀ j : ℕ, x/10^j%10≤1) : x/10^k%10=1 := by
  have qp : 0 < (10 : ℕ)^k := by positivity
  have ql := Nat.div_pos low qp
  have qh := (Nat.div_lt_iff_lt_mul qp).mpr (by simpa [Nat.mul_comm] using high)
  exact le_antisymm (binary k) (by rwa [Nat.mod_eq_of_lt qh])

lemma only_leading_digit {x k i j : ℕ} (low : 10^k≤x) (high : x<10^k*10)
    (gap : x<10^k+10^i) (ij : i≤j) (nz : x/10^j%10≠0) : j=k := by
  by_contra ne
  have jk : j<k := by
    by_contra! le
    exact nz (above_top high (by omega))
  have small : x-10^k < 10^j := lt_of_lt_of_le (by omega : x-10^k<10^i)
    (Nat.pow_le_pow_right (by decide : 0<10) ij)
  have pk : (10 : ℕ)^k=10^j*10^(k-j) := by rw [←pow_add]; congr 1; omega
  have e : x=10^j*10^(k-j)+(x-10^k) := by rw [←pk]; omega
  have quot : x/10^j=10^(k-j) := by
    conv_lhs => rw [e]
    rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt small,Nat.add_zero]
  have dv : (10 : ℕ) ∣ 10^(k-j) := dvd_pow_self 10 (by omega)
  exact nz (quot ▸ Nat.mod_eq_zero_of_dvd dv)

/-- Two selected copies start a carry exactly when two occupied positions overlap. -/
lemma pair_marks {x u v i : ℕ} (binary : ∀ j : ℕ, x/10^j%10≤1)
    (us : u<10) (vs : v<10) (threshold : 10≤u+v) :
    digitSum ((u+v*10^i)*x)=(u+v)*digitSum x ↔
      ∀ j : ℕ, i≤j → x/10^j%10=0 ∨ x/10^(j-i)%10=0 := by
  have cols := shifted_columns u v 0 i 0 x
  simp only [zero_mul,add_zero] at cols
  rw [cols]
  constructor
  · intro ok j ij
    have h := ok j
    rw [if_pos ij] at h
    by_contra! ne
    have a : x/10^j%10=1 := by have := binary j; omega
    have b : x/10^(j-i)%10=1 := by have := binary (j-i); omega
    rw [a,b,mul_one,mul_one] at h
    omega
  · intro ok j
    have a := Nat.mul_le_mul_left u (binary j)
    have b := Nat.mul_le_mul_left v (binary (j-i))
    by_cases ij : i≤j
    · rw [if_pos ij]
      rcases ok j ij with hz|hz <;> rw [hz] <;> omega
    · rw [if_neg ij]; omega

/-- The outer copies of a word can overlap only at its leading position.
    A third shifted copy reads the specified interior digit at that position. -/
lemma triple_marks {x u v w i k : ℕ} (binary : ∀ j : ℕ, x/10^j%10≤1)
    (high : x<10^k*10) (top : x/10^k%10=1) (unit : x%10=1) (ik : i≤k)
    (uv : u+v<10) (uw : u+w<10) (vw : v+w<10) (threshold : 10≤u+v+w) :
    digitSum ((u+v*10^i+w*10^k)*x)=(u+v+w)*digitSum x ↔ x/10^(k-i)%10=0 := by
  rw [shifted_columns]
  constructor
  · intro ok
    have h := ok k
    simp only [top,if_pos ik,le_refl,if_true,Nat.sub_self,pow_zero,Nat.div_one,
      unit,mul_one] at h
    by_contra ne
    have one : x/10^(k-i)%10=1 := by have := binary (k-i); omega
    rw [one,mul_one] at h
    omega
  · intro zero j
    have uBound := Nat.mul_le_mul_left u (binary j)
    have vBound := Nat.mul_le_mul_left v (binary (j-i))
    have wBound := Nat.mul_le_mul_left w (binary (j-k))
    rcases lt_trichotomy j k with jk|rfl|kj
    · rw [if_neg (by omega : ¬ k≤j)]
      split_ifs <;> omega
    · simp [zero,ik,top,unit,uw]
    · rw [above_top high kj,if_pos (by omega : i≤j),if_pos kj.le]
      omega


/-- For two distinct decimal zero/one words, one admissible multiplier makes
    the larger word carry and the smaller word stay carry-free. The same
    construction works after replacing 1 by a digit d whenever three copies
    can reach ten while two suitably weighted copies stay below ten. -/
lemma support_probe {k x y d t : ℕ} (qx : 10^k≤x) (xy : x<y) (yq : y<10^k*10)
    (xu : x%10=1) (yu : y%10=1)
    (xb : ∀ j : ℕ, x/10^j%10≤1) (yb : ∀ j : ℕ, y/10^j%10≤1)
    (three : 3≤t) (ten : t≤10) (short : d*(t-1)<10) (full : 10≤d*t) :
    ∃ n : ℕ, 0<n ∧ n<y ∧ digitSum (n*(d*x))=d*t*digitSum x ∧
      digitSum (n*(d*y))≠d*t*digitSum y := by
  obtain ⟨h,diff⟩ := larger_digit xy
  have hx : x/10^h%10=0 := by have := yb h; omega
  have hy : y/10^h%10=1 := by have := yb h; omega
  have topx := top_digit_one qx (xy.trans yq) xb
  have topy := top_digit_one (qx.trans xy.le) yq yb
  have hp : 0<h := by
    by_contra! hz
    simp [show h=0 by omega,xu] at hx
  have hk : h<k := by
    by_contra! ge
    rcases eq_or_lt_of_le ge with e|e
    · subst h; omega
    · rw [above_top yq e] at hy; contradiction
  let i := k-h
  have ip : 0 < i := by dsimp [i]; omega
  have ik : i<k := by dsimp [i]; omega
  have back : k-i=h := by dsimp [i]; omega
  let m := t-2
  have mt : m+2=t := by dsimp [m]; omega
  have mt' : m+1=t-1 := by omega
  have mid : d*m+d < 10 := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,mt']; exact short
  have twice : d+d<10 := by
    have bound := Nat.mul_le_mul_left d (by omega : 2≤t-1)
    omega
  have total : d*m+d+d=d*t := by rw [←mt]; ring
  have step : x+10≤y := by omega
  by_cases fits : m+10^i+10^k < y
  · have test (v : ℕ) (vb : ∀ j : ℕ, v/10^j%10≤1) (vq : v<10^k*10)
        (vt : v/10^k%10=1) (vu : v%10=1) :
        digitSum ((m+10^i+10^k)*(d*v))=d*t*digitSum v ↔ v/10^h%10=0 := by
      have key := triple_marks (u:=d*m) (v:=d) (w:=d) vb vq vt vu ik.le mid mid twice
        (show 10≤d*m+d+d by omega)
      rw [back,total] at key
      convert key using 1
      ring_nf
    exact ⟨_,by positivity,fits,(test x xb (xy.trans yq) topx xu).mpr hx,
      fun eq => (by omega : y/10^h%10≠0) ((test y yb yq topy yu).mp eq)⟩
  · have gap : x<10^k+10^i := by omega
    have tot : d*(t-1)+d=d*t := by
      rw [←Nat.mul_succ]; congr 1; omega
    have ds : d<10 := by omega
    have test (v : ℕ) (vb : ∀ j : ℕ, v/10^j%10≤1) :
        digitSum (((t-1)+10^i)*(d*v))=d*t*digitSum v ↔
          ∀ j : ℕ, i≤j → v/10^j%10=0 ∨ v/10^(j-i)%10=0 := by
      have key := pair_marks (u:=d*(t-1)) (v:=d) (i:=i) vb short ds
        (show 10≤d*(t-1)+d by omega)
      rw [tot] at key
      convert key using 1
      ring_nf
    have small : (t-1)+10^i < y := by
      have e := Nat.pow_le_pow_right (n:=10) (by decide) (show i+1≤k by omega)
      have p : 0 < (10 : ℕ)^i := by positivity
      rw [pow_succ] at e
      omega
    refine ⟨_,by positivity,small,(test x xb).mpr ?_,?_⟩
    · intro j ij
      by_cases zero : x/10^j%10=0
      · exact Or.inl zero
      · have e := only_leading_digit qx (xy.trans yq) gap ij zero
        exact Or.inr (by simpa [e,back] using hx)
    · intro eq
      have both := (test y yb).mp eq k ik.le
      rw [back,topy,hy] at both
      omega

/-- Multiplication by five recognizes exactly the decimal words using 0 and 1.
    Thus these words can also be distinguished from every other digit alphabet. -/
lemma five_reads_binary (x : ℕ) :
    digitSum (5*x)=5*digitSum x ↔ ∀ j : ℕ, x/10^j%10≤1 := by
  rw [scaled_columns]
  constructor <;> intro h j <;> have := h j <;> omega

lemma binary_input {k a b : ℕ} (qa : 10^k≤a) (ab : a<b) (bq : b<10^k*10)
    (ua : a%10≠0) (ub : b%10≠0) (same : digitSum a=digitSum b)
    (either : (∀ j : ℕ, a/10^j%10≤1) ∨ (∀ j : ℕ, b/10^j%10≤1)) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  have size : 5<b := by
    by_contra! small
    rw [ds_small a (by omega),ds_small b (by omega)] at same
    omega
  by_cases both : (∀ j : ℕ, a/10^j%10≤1) ∧ (∀ j : ℕ, b/10^j%10≤1)
  · obtain ⟨ax,bx⟩ := both
    have au : a%10=1 := by have := ax 0; simp at this; omega
    have bu : b%10=1 := by have := bx 0; simp at this; omega
    obtain ⟨n,p,l,e,ne⟩ := support_probe (d:=1) (t:=10) qa ab bq au bu ax bx
      (by decide) (by decide) (by decide) (by decide)
    simp only [one_mul] at e ne
    exact ⟨n,p,l,fun h => ne (by rw [←same,←e,h])⟩
  · refine ⟨5,by decide,size,?_⟩
    intro eq
    have iff : digitSum (5*a)=5*digitSum a ↔ digitSum (5*b)=5*digitSum b := by rw [same,eq]
    rw [five_reads_binary,five_reads_binary] at iff
    exact both (either.elim (fun h => ⟨h,iff.mp h⟩) (fun h => ⟨iff.mpr h,h⟩))


lemma drop_binary {x : ℕ} (xb : ∀ j : ℕ, x/10^j%10≤1) (i j : ℕ) :
    (x/10^i)/10^j%10≤1 := by simpa [Nat.div_div_eq_div_mul,pow_add] using xb (i+j)

lemma scale_binary_block {x d : ℕ} (xb : ∀ j : ℕ, x/10^j%10≤1) (ds : d<10) (i : ℕ) :
    (d*x)/10^i=d*(x/10^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [pow_succ,←Nat.div_div_eq_div_mul,ih]
    let y := x/10^i
    have e : d*y=10*(d*(y/10))+d*(y%10) := by
      linear_combination d*(Nat.div_add_mod y 10).symm
    have small : d*(y%10)<10 := by
      have := Nat.mul_le_mul_left d (xb i)
      simpa only [y] using (by omega : d*(x/10^i%10)<10)
    change d*y/10=d*(y/10)
    rw [e,Nat.mul_add_div (by decide),Nat.div_eq_of_lt small,Nat.add_zero]

lemma scale_binary_digit {x d : ℕ} (xb : ∀ j : ℕ, x/10^j%10≤1) (ds : d<10) (j : ℕ) :
    (d*x)/10^j%10=d*(x/10^j%10) := by
  rw [scale_binary_block xb ds, Nat.mul_mod d (x/10^j) 10,Nat.mod_eq_of_lt ds]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left d (xb j)) ds)

lemma scale_binary_sum {x d : ℕ} (xb : ∀ j : ℕ, x/10^j%10≤1) (ds : d<10) :
    digitSum (d*x)=d*digitSum x :=
  (scaled_columns d x).mpr fun j => lt_of_le_of_lt
    (by simpa using Nat.mul_le_mul_left d (xb j)) ds

/-- Scaling between two single nonzero digit alphabets is reversible when their
    ratio after scaling is a decimal shift. This also recognizes arbitrary inputs. -/
lemma transfer_alphabet {d c g l : ℕ} (ds : d<10) (cp : 0<c) (rel : g*d=c*10^l) (y : ℕ) :
    (∃ x : ℕ, y=d*x ∧ ∀ j : ℕ, x/10^j%10≤1) ↔
    (∃ z : ℕ, g*y=c*z ∧ ∀ j : ℕ, z/10^j%10≤1) := by
  constructor
  · rintro ⟨x,rfl,xb⟩
    refine ⟨10^l*x,by rw [←Nat.mul_assoc,rel,Nat.mul_assoc],?_⟩
    intro j
    rw [shift_digit]; split_ifs <;> first | exact xb _ | decide
  · rintro ⟨z,hz,zb⟩
    have e : 10^l*y=d*z := by
      apply Nat.eq_of_mul_eq_mul_left cp
      calc c*(10^l*y) = (g*d)*y := by rw [rel,Nat.mul_assoc]
           _ = d*(g*y) := by ring
           _ = c*(d*z) := by rw [hz]; ring
    have quotient := congrArg (fun w : ℕ => w/10^l) e
    refine ⟨z/10^l,?_,drop_binary zb l⟩
    simpa only [Nat.mul_div_cancel_left _ (by positivity : 0 < (10 : ℕ)^l),
      scale_binary_block zb ds] using quotient

lemma alphabet_from_digits {d x : ℕ} (cols : ∀ j : ℕ, x/10^j%10=0 ∨ x/10^j%10=d) :
    ∃ y : ℕ, x=d*y ∧ ∀ j : ℕ, y/10^j%10≤1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases zero : x=0
    · exact ⟨0,by simp [zero],by simp⟩
    have rest (j : ℕ) : x/10/10^j%10=0 ∨ x/10/10^j%10=d := by
      simpa only [Nat.div_div_eq_div_mul,pow_succ'] using cols (j+1)
    obtain ⟨y,hy,byb⟩ := ih (x/10) (by omega) rest
    have unit : x%10=0 ∨ x%10=d := by simpa using cols 0
    obtain ⟨e,he,val⟩ : ∃ e : ℕ, e≤1 ∧ x%10=d*e := by
      rcases unit with hz|hd
      · exact ⟨0,by decide,by simpa using hz⟩
      · exact ⟨1,by decide,by simpa using hd⟩
    refine ⟨10*y+e,?_,?_⟩
    · calc x = 10*(x/10)+x%10 := (Nat.div_add_mod x 10).symm
           _ = d*(10*y+e) := by rw [hy,val]; ring
    · intro j
      cases j with
      | zero => simp; omega
      | succ j =>
        rw [pow_succ',←Nat.div_div_eq_div_mul,show (10*y+e)/10=y by omega]
        exact byb j

/-- When the digits are at most three, multiplying by four leaves the digit sum
    unchanged exactly for the alphabet 0,3. A 1 or 2 makes it increase strictly. -/
lemma fours_on_small_digits (x : ℕ) (small : ∀ j : ℕ, x/10^j%10≤3) :
    digitSum x ≤ digitSum (4*x) ∧ (digitSum (4*x)=digitSum x ↔
      ∀ j : ℕ, x/10^j%10=0 ∨ x/10^j%10=3) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases zero : x=0
    · simp [zero]
    let y := x/10
    let e := x%10
    have shift (j : ℕ) : x/10^(j+1)=y/10^j := by
      simp only [y,Nat.div_div_eq_div_mul,pow_succ']
    have es : e≤3 := by simpa [e] using small 0
    obtain ⟨bound,key⟩ := ih y (by dsimp [y]; omega) (fun j => by simpa only [←shift] using small (j+1))
    have plus : digitSum (4*y+1)=digitSum (4*y)+1 := by
      rw [ds_split (4*y+1),ds_split (4*y),show (4*y+1)/10=(4*y)/10 by omega]
      omega
    have step : digitSum (4*x) = digitSum (4*y) + (if e=3 then 3 else 4*e) := by
      rw [ds_split (4*x)]
      by_cases hd : e=3
      · rw [if_pos hd,show 4*x/10=4*y+1 by dsimp [e] at hd; dsimp [y]; omega,plus]
        dsimp [e] at hd; omega
      · rw [if_neg hd,show 4*x/10=4*y by dsimp [e] at hd es; dsimp [y]; omega]
        dsimp [e] at *; omega
    have splitx : digitSum x=digitSum y+e := ds_split x
    rw [step,splitx]
    refine ⟨by split_ifs <;> omega,?_⟩
    constructor
    · intro eq j
      have whole : digitSum (4*y)=digitSum y := by split_ifs at eq <;> omega
      cases j with
      | zero =>
        simp only [pow_zero,Nat.div_one]
        change e=0 ∨ e=3
        split_ifs at eq <;> omega
      | succ j => rw [shift]; exact key.mp whole j
    · intro all
      have low : e=0 ∨ e=3 := by simpa [e] using all 0
      have hi := key.mpr (fun j => by simpa only [shift] using all (j+1))
      rcases low with hz|ht
      · simp [hz,hi]
      · simp [ht,hi]

lemma three_signature (x : ℕ) :
    (∃ y : ℕ, x=3*y ∧ ∀ j : ℕ, y/10^j%10≤1) ↔
      digitSum (3*x)=3*digitSum x ∧ digitSum (4*x)=digitSum x := by
  constructor
  · rintro ⟨y,rfl,yb⟩
    have cols (j : ℕ) : (3*y)/10^j%10=0 ∨ (3*y)/10^j%10=3 := by
      rw [scale_binary_digit yb (by decide : 3<10)]
      have := yb j; omega
    refine ⟨(scaled_columns _ _).mpr (fun j => by rcases cols j with h|h <;> rw [h] <;> decide),
      (fours_on_small_digits _ (fun j => by rcases cols j with h|h <;> omega)).2.mpr cols⟩
  · rintro ⟨h3,h4⟩
    have small (j : ℕ) : x/10^j%10≤3 := by have := (scaled_columns _ _).mp h3 j; omega
    exact alphabet_from_digits ((fours_on_small_digits x small).2.mp h4)


lemma one_signature (x : ℕ) :
    (∃ y : ℕ, x=1*y ∧ ∀ j : ℕ, y/10^j%10≤1) ↔ digitSum (5*x)=5*digitSum x := by
  simpa only [one_mul,exists_eq_left'] using (five_reads_binary x).symm

/-- Five small probes after a decimal rescaling can recognize the specified
    two-symbol alphabets even when the comparison word is arbitrary. -/
lemma same_alphabet_of_probes {a b d : ℕ} (allowed : d∈[1,2,3,4,5,6,8]) (large : 625<b)
    (eq : ∀ n : ℕ, 0<n → n<b → digitSum (n*a)=digitSum (n*b)) :
    (∃ x : ℕ, a=d*x ∧ ∀ j : ℕ, x/10^j%10≤1) ↔
    (∃ y : ℕ, b=d*y ∧ ∀ j : ℕ, y/10^j%10≤1) := by
  obtain ⟨g,c,l,gp,gs,cc,rel⟩ :
      ∃ g c l : ℕ, 0<g ∧ g≤125 ∧ (c=1 ∨ c=3) ∧ g*d=c*10^l := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,1,0,by decide⟩
    · exact ⟨5,1,1,by decide⟩
    · exact ⟨1,3,0,by decide⟩
    · exact ⟨25,1,2,by decide⟩
    · exact ⟨2,1,1,by decide⟩
    · exact ⟨5,3,1,by decide⟩
    · exact ⟨125,1,3,by decide⟩
  have scalar (m : ℕ) (mp : 0 < m) (ms : m≤5) :
      digitSum (m*(g*a))=digitSum (m*(g*b)) := by
    have bound := Nat.mul_le_mul ms gs
    simpa only [Nat.mul_assoc] using eq (m*g) (Nat.mul_pos mp gp) (by omega)
  have base := eq g gp (by omega)
  have ds : d<10 := by simp at allowed; omega
  have cp : 0<c := by omega
  rw [transfer_alphabet ds cp rel a,transfer_alphabet ds cp rel b]
  rcases cc with rfl|rfl
  · rw [one_signature,one_signature,scalar 5 (by decide) (by decide),base]
  · rw [three_signature,three_signature,scalar 3 (by decide) (by decide),
      scalar 4 (by decide) (by decide),base]

lemma single_digit_pair {k a b d : ℕ} (allowed : d∈[1,2,3,4,5,6,8])
    (qa : 10^k≤a) (ab : a<b) (bq : b<10^k*10) (ua : a%10≠0) (ub : b%10≠0)
    (same : digitSum a=digitSum b)
    (aa : ∃ x : ℕ, a=d*x ∧ ∀ j : ℕ, x/10^j%10≤1)
    (ba : ∃ y : ℕ, b=d*y ∧ ∀ j : ℕ, y/10^j%10≤1) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  obtain ⟨x,rfl,xb⟩ := aa
  obtain ⟨y,rfl,yb⟩ := ba
  obtain ⟨c,g,l,t,gp,gd,rel,t3,t10,short,full⟩ :
      ∃ c g l t : ℕ, 0<g ∧ g≤d ∧ g*d=c*10^l ∧ 3≤t ∧ t≤10 ∧ c*(t-1)<10 ∧ 10≤c*t := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,1,0,10,by decide⟩
    · exact ⟨2,1,0,5,by decide⟩
    · exact ⟨3,1,0,4,by decide⟩
    · exact ⟨4,1,0,3,by decide⟩
    · exact ⟨1,2,1,10,by decide⟩
    · exact ⟨3,5,1,4,by decide⟩
    · exact ⟨4,5,1,3,by decide⟩
  have dp : 0<d := gp.trans_le gd
  have ds : d<10 := by simp at allowed; omega
  have same' : digitSum x=digitSum y := Nat.eq_of_mul_eq_mul_left dp
    (by simpa only [scale_binary_sum xb ds,scale_binary_sum yb ds] using same)
  have qx : 10^k≤x := by
    by_contra! small
    have bound := Nat.div_pos qa (by positivity)
    rw [scale_binary_block xb ds,Nat.div_eq_of_lt small,mul_zero] at bound
    omega
  have xy : x<y := by
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_left d bad)) ab
  have yq := lt_of_le_of_lt (Nat.le_mul_of_pos_left y dp) bq
  have units (z : ℕ) (zb : ∀ j : ℕ, z/10^j%10≤1) (uz : (d*z)%10≠0) : z%10=1 := by
    have one : z%10≤1 := by simpa using zb 0
    rw [Nat.mul_mod] at uz
    by_contra! ne
    simp [show z%10=0 by omega] at uz
  obtain ⟨n,np,ny,ev,diff⟩ := support_probe qx xy yq (units x xb ua) (units y yb ub)
    xb yb t3 t10 short full
  have shift (z : ℕ) : digitSum ((g*n)*(d*z))=digitSum (n*(c*z)) := by
    have e : (g*n)*(d*z)=10^l*(n*(c*z)) := by
      calc (g*n)*(d*z) = (g*d)*(n*z) := by ring
           _ = _ := by rw [rel]; ring
    rw [e,shift_sum]
  refine ⟨g*n,Nat.mul_pos gp np,(Nat.mul_lt_mul_of_pos_left ny gp).trans_le
    (Nat.mul_le_mul_right y gd),?_⟩
  rw [shift,shift]
  exact fun e => diff (by rw [←same',←ev,e])

/-- Above the fixed finite recognition range, a single input supported on zero
    and one of seven nonzero digits suffices, with no restriction on the other. -/
lemma uniform_digit_large {k a b : ℕ} (large : 625<b)
    (qa : 10^k≤a) (ab : a<b) (bq : b<10^k*10) (ua : a%10≠0) (ub : b%10≠0)
    (same : digitSum a=digitSum b)
    (covered : ∃ d∈[1,2,3,4,5,6,8], ∃ x : ℕ, (a=d*x ∨ b=d*x) ∧ ∀ j : ℕ, x/10^j%10≤1) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_contra! eq
  obtain ⟨d,allowed,x,side,xb⟩ := covered
  have iff := same_alphabet_of_probes allowed large eq
  have aa : ∃ x : ℕ, a=d*x ∧ ∀ j : ℕ, x/10^j%10≤1 := by
    rcases side with left|right
    · exact ⟨x,left,xb⟩
    · exact iff.mpr ⟨x,right,xb⟩
  obtain ⟨n,p,l,ne⟩ := single_digit_pair allowed qa ab bq ua ub same aa (iff.mp aa)
  exact ne (eq n p l)

/-- For every length, it suffices that either input have all of its nonzero
    digits equal to one of 1, 2, 3, 4, 5, 6, 8. The other input is unrestricted. -/
lemma uniform_digit_separation {k a b : ℕ} (qa : 10^k≤a) (ab : a<b) (bq : b<10^k*10)
    (ua : a%10≠0) (ub : b%10≠0)
    (covered : ∃ x∈[a,b], ∃ d∈[1,2,3,4,5,6,8],
      ∀ j : ℕ, x/10^j%10=0 ∨ x/10^j%10=d) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_cases same : digitSum a=digitSum b
  · by_cases large : 625<b
    · obtain ⟨x,mem,d,allowed,cols⟩ := covered
      obtain ⟨y,val,yb⟩ := alphabet_from_digits cols
      have side : x=a ∨ x=b := by simpa using mem
      refine uniform_digit_large large qa ab bq ua ub same ⟨d,allowed,y,?_,yb⟩
      rcases side with rfl|rfl
      · exact Or.inl val
      · exact Or.inr val
    · by_cases zero : k=0
      · subst k; norm_num at bq
        rw [ds_small a (by omega),ds_small b bq] at same
        omega
      · have ks : k≤3 := by
          by_contra! ge
          have bound := Nat.pow_le_pow_right (by decide : 0<10) (show 4≤k by omega)
          norm_num at bound; omega
        obtain ⟨n,p,l,_,ne⟩ := known_probe_bound (by omega) qa ab bq ua ub (Or.inl ks)
        exact ⟨n,p,l,ne⟩
  · have power : 1≤(10 : ℕ)^k := Nat.one_le_pow _ _ (by decide)
    exact ⟨1,by decide,by omega,by simpa using same⟩

/-- The two remaining digit-increment tests also follow from the original
    equal-length conjecture, so they impose no strengthening. -/
lemma reduction_converse (parent : OMA.R_mo_94765_R1.H1) : H1 ∧ H2 := by
  have upper (k a b : ℕ) (hk : 4≤k) (qa : 10^k≤a) (ab : a<b) (bt : b<10^k*10)
      (ua : a%10≠0) (ub : b%10≠0)
      (low : ∀ t, 0<t → t<10^k → digitSum (t*a)=digitSum (t*b)) := by
    have q : 10≤10^k := Nat.pow_le_pow_right (by decide : 0<10) (show 1≤k by omega)
    have ds : digitSum a=digitSum b := by simpa using low 1 (by decide) (by omega)
    exact (upper_block_iff (show 1≤k by omega) bt low).mp (parent k a b qa ab bt ua ub ds)
  exact ⟨fun k a b hk qa ab bt ua ub _ _ low => upper k a b hk qa ab bt ua ub low,
    fun k a b hk qa ab bt ua ub _ _ _ low => upper k a b hk qa ab bt ua ub low⟩

theorem main : H1 → H2 → OMA.R_mo_94765_R1.H1 := by
  intro h1 h2 k a b qa ab bt ua ub ds
  by_cases zero : k=0
  · subst k
    norm_num at bt
    rw [ds_small a (by omega),ds_small b bt] at ds
    omega
  have hk : 1≤k := by omega
  by_cases alphabet : ∃ x∈[a,b], ∃ d∈[1,2,3,4,5,6,8],
      ∀ i : ℕ, x/10^i%10=0 ∨ x/10^i%10=d
  · exact uniform_digit_separation qa ab bt ua ub alphabet
  let Q := 10^k
  let boundary (x : ℕ) := ∃ h c : ℕ, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧
    (x=h*Q+c ∨ x=(h+1)*Q-c)
  by_cases covered : k≤3 ∨ (boundary a ∧ boundary b)
  · obtain ⟨t,tp,tb,_,neq⟩ := known_probe_bound hk qa ab bt ua ub covered
    exact ⟨t,tp,tb,neq⟩
  by_cases low : ∀ t, 0<t → t<Q → digitSum (t*a)=digitSum (t*b)
  · apply (upper_block_iff hk bt low).mpr
    have large : 4≤k := by
      have := fun h => covered (Or.inl h)
      omega
    by_cases ea : boundary a
    · have eb : ¬boundary b := fun h => covered (Or.inr ⟨ea,h⟩)
      exact h1 k a b large qa ab bt ua ub (Or.inl ⟨ea,eb⟩) alphabet low
    · by_cases eb : boundary b
      · exact h1 k a b large qa ab bt ua ub (Or.inr ⟨ea,eb⟩) alphabet low
      · exact h2 k a b large qa ab bt ua ub ea eb alphabet low
  · push Not at low
    obtain ⟨t,tp,tq,neq⟩ := low
    exact ⟨t,tp,lt_trans tq (qa.trans_lt ab),neq⟩

end OMA.R_mo_94765_R1_H1_R2
