import OMAStatements.S_mo_466152

/-!
The positive represented values are four times the offsets of the Proth numbers.
Sort these offsets into dyadic intervals. In interval d the possible values have
consecutive high parts of length d / 2 + 1 and a common power-of-two multiplier.
Binary palindromes admit precisely the same ordering by length and high part.

For the permutation, write an odd base x uniquely as 2^m + k with k odd and
k < 2^m. Among the unused entries smaller than its Proth rank, the products
k' * 2^m' are exactly t * 2^(m+1) for 1 ≤ t ≤ k/2. Thus its rank is precisely
the entry that the defining sieve selects.
-/

open OMA.S_mo_466152

namespace N0

lemma Q6 {k : ℕ} (hk : Odd k) (m : ℕ) : tr (k * 2^m) = m := by
  have hk' : k ≠ 0 := fun h => by simp [h] at hk
  rw [tr, Nat.factorization_mul hk' (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by obtain ⟨v,hv⟩ := hk; omega : ¬ 2 ∣ k),
      Nat.factorization_pow_self Nat.prime_two, zero_add]

lemma Q11 {k m : ℕ} (hk : Odd k) (hm : 0 < m) (hlt : k < 2^m) :
    Rep (4*(k*2^m)) (2^m+k) (2^m-k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨u, hu⟩ := hk
  rw [pow_succ] at hlt ⊢
  have he : 2^j*2-k+k=2^j*2 := by omega
  refine ⟨by omega, by omega, ⟨2^j+u, by omega⟩, ⟨2^j-u-1, by omega⟩,
    ⟨j+2, by rw [show j+2=(j+1)+1 by omega, pow_succ,pow_succ]; omega⟩, ?_⟩
  have H : (2^j*2+k)^2 = (2^j*2-k)^2 + 4*(k*(2^j*2)) := by
    nlinarith only [congrArg (fun w : ℕ => w^2) he, congrArg (fun w : ℕ => k*w) he]
  omega

lemma Q5 {v x y : ℕ} (H : Rep v x y) :
    ∃ k m : ℕ, Odd k ∧ 0 < m ∧ k < 2^m ∧ v = 4*(k*2^m) ∧ x = 2^m+k ∧ y = 2^m-k := by
  obtain ⟨hy,hxy,⟨u,hu⟩,⟨w,hw⟩,⟨h,hs⟩,hv⟩ := H
  obtain _ | _ | j := h
  · simp at hs; omega
  · norm_num at hs; omega
  rw [pow_succ,pow_succ] at hs
  let k := x - 2^j*2
  have hx : x = 2^j*2+k := by dsimp [k]; omega
  have hyy : y = 2^j*2-k := by omega
  have hk : Odd k := ⟨u-2^j, by omega⟩
  have hlt : k < 2^(j+1) := by rw [pow_succ]; omega
  have hr := (Q11 hk (by omega : 0 < j+1) hlt).2.2.2.2.2
  refine ⟨k,j+1,hk,by omega,hlt,?_,?_,?_⟩ <;> rw [pow_succ] at *
  · rw [hx,hyy] at hv
    exact hv.trans hr.symm
  · exact hx
  · exact hyy

lemma Q29 {v x y X Y : ℕ} (h : Rep v x y) (H : Rep v X Y) : x = X ∧ y = Y := by
  obtain ⟨k,m,hk,_,_,hv,rfl,rfl⟩ := Q5 h
  obtain ⟨K,M,hK,_,_,hV,rfl,rfl⟩ := Q5 H
  have eq : k*2^m = K*2^M := by omega
  have hm := congrArg tr eq
  rw [Q6 hk, Q6 hK] at hm
  subst M
  have := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^m) eq
  simp [this]

private def width (d : ℕ) := 2^(d/2)
private def start (d : ℕ) := (2+d%2)*width d
private def scale (d : ℕ) := d+1-d/2

lemma Q7 (d : ℕ) : start (d+1) = start d + width d := by
  unfold start width
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · rw [show (d+1)%2=1 by omega, show (d+1)/2=d/2 by omega,h]
    omega
  · rw [show (d+1)%2=0 by omega, show (d+1)/2=d/2+1 by omega,h,pow_succ]
    omega

lemma Q8 : StrictMono start := strictMono_nat_of_lt_succ fun i => by
  rw [Q7]
  exact Nat.lt_add_of_pos_right (by exact Nat.two_pow_pos _)

/-- The zero-based offset within the dyadic interval indexed by d. -/
private structure Block where
  d : ℕ
  i : ℕ
  bound : i < width d

private def Block.idx (b : Block) := start b.d + b.i - 2
private def Block.pre (b : Block) := width b.d + b.i
private def Block.val (b : Block) := b.pre * 2^(scale b.d)

lemma Q33 (d : ℕ) : 2 ≤ start d := Q8.monotone (Nat.zero_le d)

lemma Q2 (b : Block) : b.idx+2=start b.d+b.i := by
  have := Q33 b.d
  dsimp [Block.idx]; omega

lemma Q13 (i : ℕ) : ∃ b : Block, b.idx=i := by
  have h : ∃ d, i+2 < start (d+1) := ⟨i+2, by exact Q8.id_le (i+2+1)⟩
  let d := Nat.find h
  have upper : i+2 < start (d+1) := Nat.find_spec h
  have lower : start d ≤ i+2 := by
    cases he : d with
    | zero => simp [start,width]
    | succ k =>
      have := Nat.find_min h (m := k) (by dsimp [d] at he; omega)
      omega
  let b : Block := ⟨d,i+2-start d,by rw [Q7] at upper; omega⟩
  exact ⟨b,by dsimp [b,Block.idx]; omega⟩

private lemma ordered (a b : Block) (h : a.idx < b.idx) :
    a.d < b.d ∨ (a.d=b.d ∧ a.i < b.i) := by
  have ha := Q2 a
  have hb := Q2 b
  have hi := b.bound
  by_cases hd : b.d < a.d
  · have := Q8.monotone (show b.d+1 ≤ a.d by omega)
    rw [Q7] at this
    omega
  · by_cases he : a.d=b.d
    · rw [he] at ha; exact Or.inr ⟨he,by omega⟩
    · exact Or.inl (by omega)

lemma Q17 (a b : Block) (h : a.idx=b.idx) : a=b := by
  have hlt (x y : Block) (hd : x.d<y.d) : x.idx < y.idx := by
    have h1 := Q2 x
    have h2 := Q2 y
    have := Q8.monotone (show x.d+1 ≤ y.d by omega)
    rw [Q7] at this
    have := x.bound
    omega
  have hd : a.d = b.d := by
    rcases lt_trichotomy a.d b.d with hh | hh | hh
    · have := hlt a b hh; omega
    · exact hh
    · have := hlt b a hh; omega
  have ha := Q2 a
  rw [hd] at ha
  have hb := Q2 b
  have hi : a.i=b.i := by omega
  cases a; cases b; simp_all

private lemma enumerate {p : ℕ → Prop} (f : Block → ℕ)
    (mono : ∀ a b : Block, a.idx < b.idx → f a < f b)
    (range_f : ∀ z, p z ↔ ∃ b, f b = z) (b : Block) : Nat.nth p b.idx = f b := by
  let atIdx (i : ℕ) := Classical.choose (Q13 i)
  have idxAt (i : ℕ) : (atIdx i).idx=i := Classical.choose_spec (Q13 i)
  have atIdx_idx (c : Block) : atIdx c.idx=c := Q17 _ _ (idxAt _)
  have m : StrictMono (fun i => f (atIdx i)) := fun i j hij => mono _ _ (by simpa only [idxAt] using hij)
  have inf : (Set.ofPred p).Infinite := by
    apply (Set.infinite_range_of_injective m.injective).mono
    rintro _ ⟨i,rfl⟩
    exact (range_f _).2 ⟨_,rfl⟩
  have e := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := p) (fun i => f (atIdx i))
    (by rintro z hz; obtain ⟨c,rfl⟩ := (range_f z).1 hz
        exact ⟨c.idx, fun hf => (inf hf).elim, congrArg f (atIdx_idx c)⟩)
    (fun i _ => (range_f _).2 ⟨_,rfl⟩) (m.strictMonoOn _)
  simpa [atIdx_idx] using (e (x := b.idx) (fun hf => (inf hf).elim)).symm

lemma Q1 {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2:ℕ)^b :=
  Nat.pow_le_pow_right (by decide) h

lemma Q9 (b : Block) :
    2^(b.d/2) ≤ b.pre ∧ b.pre < 2^(b.d/2+1) := by
  have := b.bound
  dsimp [Block.pre,width] at *
  rw [pow_succ]; omega

lemma Q21 (b : Block) :
    2^(b.d+1) ≤ b.val ∧ b.val < 2^(b.d+2) := by
  obtain ⟨h1,h2⟩ := Q9 b
  have lo := Nat.mul_le_mul_right (2^(scale b.d)) h1
  have hi := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (scale b.d))
  rw [←pow_add] at lo hi
  have h : b.d/2+scale b.d=b.d+1 := by dsimp [scale]; omega
  have H : b.d/2+1+scale b.d=b.d+2 := by omega
  exact ⟨h ▸ lo, H ▸ hi⟩

lemma Q4 (a b : Block) (h : a.idx<b.idx) : a.val<b.val := by
  rcases ordered a b h with h | ⟨hd,hi⟩
  · exact (Q21 a).2.trans_le ((Q1 (by omega : a.d+2≤b.d+1)).trans (Q21 b).1)
  · simp only [Block.val,Block.pre,hd]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

/-- Moving the trailing zeros of the prefix to the exponent recovers the odd Proth factor. -/
lemma Q10 (b : Block) :
    ∃ k r, Odd k ∧ b.pre=k*2^r ∧ 0 < scale b.d+r ∧ k<2^(scale b.d+r) ∧
      b.val=k*2^(scale b.d+r) := by
  obtain ⟨lo,hi⟩ := Q9 b
  have hpos := Nat.two_pow_pos (b.d/2)
  obtain ⟨r,k,hk,h⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b.pre ≠ 0)
  rw [Nat.mul_comm] at h
  have hle : k ≤ b.pre := by rw [h]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hs : b.d/2+1≤ scale b.d+r := by unfold scale; omega
  refine ⟨k,r,hk,h,by omega,hle.trans_lt (hi.trans_le (Q1 hs)),?_⟩
  simp only [Block.val,h,pow_add]; ring

lemma Q3 {k m : ℕ} (hk : Odd k) (hm : 0 < m) (hl : k<2^m) :
    ∃ b : Block, b.val=k*2^m := by
  have hk0 : k ≠ 0 := fun h => by simp [h] at hk
  let l := Nat.log2 k
  have ⟨lo,hi⟩ := (Nat.log2_eq_iff hk0).1 (show k.log2=l from rfl)
  have hlm : l < m := by
    by_contra! hn; have := Q1 hn; omega
  let d := l+m-1
  let u := k*2^(d/2-l)
  have hd : l ≤ d/2 := by dsimp [d]; omega
  have ulo : width d ≤ u := by
    have h := Nat.mul_le_mul_right (2^(d/2-l)) lo
    rwa [←pow_add,show l+(d/2-l)=d/2 by omega] at h
  have uhi : u < 2*width d := by
    have h := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos (d/2-l))
    rwa [←pow_add,show l+1+(d/2-l)=d/2+1 by omega,pow_succ,mul_comm _ 2] at h
  let b : Block := ⟨d,u-width d,by omega⟩
  have hp : b.pre=u := by dsimp [b,Block.pre]; omega
  refine ⟨b,?_⟩
  simp only [Block.val,hp, b, u, Nat.mul_assoc, ←pow_add]
  congr 2
  dsimp [scale,d]; omega

lemma Q34 (b : Block) : Nat.nth ProthTerm b.idx=b.val+1 := by
  refine enumerate (fun x => x.val+1) (fun x y h => by have := Q4 x y h; omega) ?_ b
  intro z
  constructor
  · rintro ⟨k,m,hk,hm,hl,rfl⟩
    obtain ⟨c,h⟩ := Q3 hk hm hl
    exact ⟨c,by simp [h]⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨k,r,hk,_,hm,hl,hv⟩ := Q10 c
    exact ⟨k,_,hk,hm,hl,congrArg (·+1) hv⟩

lemma Q43 (b : Block) : Nat.nth (fun v => ∃ x y, Rep v x y) b.idx=4*b.val := by
  refine enumerate (fun x => 4*x.val) (fun x y h => by have := Q4 x y h; omega) ?_ b
  intro z
  constructor
  · rintro ⟨x,y,hr⟩
    obtain ⟨k,m,hk,hm,hl,rfl,_,_⟩ := Q5 hr
    obtain ⟨c,h⟩ := Q3 hk hm hl
    exact ⟨c,by simp [h]⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨k,r,hk,_,hm,hl,hv⟩ := Q10 c
    rw [hv]; exact ⟨_,_,Q11 hk hm hl⟩

private def half (d : ℕ) := (d+1)/2
private def Block.word (b : Block) := Nat.digits 2 b.pre
private def Block.low (b : Block) := if b.d%2=0 then b.word.tail.reverse else b.word.reverse
private def Block.pal (b : Block) := Nat.ofDigits 2 (b.low++b.word)

lemma Q22 (b : Block) : b.word.length=b.d/2+1 := by
  have ⟨h1,h2⟩ := Q9 b
  have := (Nat.digits_length_le_iff (by decide : 1<2) _).2 h2
  have := (Nat.lt_digits_length_iff (by decide : 1<2) _).2 h1
  dsimp [Block.word]; omega

lemma Q31 (b : Block) : b.word ≠ [] := by
  have := Q22 b; rintro hh; rw [hh] at this; simp at this

lemma Q32 (b : Block) : b.low.length=half b.d := by
  dsimp [Block.low,half]
  split <;> simp [Q22] <;> omega

lemma Q25 (b : Block) : Nat.digits 2 b.pal=b.low++b.word := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro u hu
    apply Nat.digits_lt_base (by decide : 1<2) (m := b.pre)
    rcases List.mem_append.1 hu with h | h
    · unfold Block.low at h
      split at h <;> simp only [List.mem_reverse] at h
      · exact List.mem_of_mem_tail h
      · exact h
    · exact h
  · intro _
    rw [List.getLast_append_of_ne_nil _ (Q31 b)]
    apply Nat.getLast_digit_ne_zero
    have := (Q9 b).1
    have := Nat.two_pow_pos (b.d/2)
    omega

lemma Q14 (b : Block) : (Nat.digits 2 b.pal).length=b.d+1 := by
  rw [Q25,List.length_append,Q22,Q32]
  dsimp [half]; omega

lemma Q36 (b : Block) : 0<b.pal ∧ (Nat.digits 2 b.pal).reverse=Nat.digits 2 b.pal := by
  refine ⟨?_,?_⟩
  · have := Q14 b
    by_contra! h
    simp [show b.pal=0 by omega] at this
  · rw [Q25]
    unfold Block.low
    split
    · have H := Q31 b
      cases he : b.word with
      | nil => contradiction
      | cons x xs => simp [List.append_assoc]
    · simp

lemma Q18 (b : Block) : b.pal/2^(half b.d)=b.pre := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 2)]
  rw [Q25,← Q32]
  simp [Block.word,Nat.ofDigits_digits]

lemma Q37 (a b : Block) (h : a.idx<b.idx) : a.pal<b.pal := by
  rcases ordered a b h with hd | ⟨hd,hi⟩
  · by_contra! hn
    have := Nat.le_length_digits_le 2 _ _ hn
    rw [Q14,Q14] at this
    omega
  · by_contra! hn
    have := Nat.div_le_div_right (c := 2^(half b.d)) hn
    rw [Q18,←hd,Q18] at this
    simp only [Block.pre,hd] at this
    omega

/-- A palindrome is determined by its length and its high half, including the middle digit. -/
lemma Q16 {z y d : ℕ} (hz : (Nat.digits 2 z).reverse=Nat.digits 2 z)
    (hy : (Nat.digits 2 y).reverse=Nat.digits 2 y)
    (lz : (Nat.digits 2 z).length=d+1) (ly : (Nat.digits 2 y).length=d+1)
    (hq : z/2^(half d)=y/2^(half d)) : z=y := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2≤2),
      Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2≤2)] at hq
  have hd (n : ℕ) (h : (Nat.digits 2 n).length=d+1) :
      ((Nat.digits 2 n).drop (half d)).length = d+1-half d ∧
      ∀ x ∈ (Nat.digits 2 n).drop (half d), x<2 := by
    refine ⟨by simp [h], fun x hx => Nat.digits_lt_base (by decide)
      (List.mem_of_mem_drop hx : x ∈ Nat.digits 2 n)⟩
  have tailEq := (Nat.bijOn_ofDigits (by decide : 1<2) (d+1-half d)).injOn (hd _ lz) (hd _ ly) hq
  have big : half d+(d+1-2*half d)=d+1-half d := by unfold half; omega
  have mid := congrArg (List.drop (d+1-2*half d)) tailEq
  simp only [List.drop_drop,big] at mid
  have front := congrArg List.reverse mid
  rw [←lz,List.take_reverse (xs := Nat.digits 2 z) (i := half d) |>.symm,hz] at front
  rw [lz,←ly,List.take_reverse (xs := Nat.digits 2 y) (i := half d) |>.symm,hy] at front
  exact (Nat.digits.injective 2) <| by
    calc
      _ = _ := (List.take_append_drop (half d) (Nat.digits 2 z)).symm
      _ = _ := congrArg₂ List.append front tailEq
      _ = _ := List.take_append_drop _ _

lemma Q44 (b : Block) :
    Nat.nth (fun z => 0<z ∧ (Nat.digits 2 z).reverse=Nat.digits 2 z) b.idx=b.pal := by
  refine enumerate Block.pal Q37 ?_ b
  intro z
  constructor
  · rintro ⟨hz,hs⟩
    let d := Nat.log2 z
    let u := z/2^(half d)
    have ⟨zl,zh⟩ := (Nat.log2_eq_iff (by omega : z≠0)).1 (show z.log2=d from rfl)
    have lz : (Nat.digits 2 z).length=d+1 := by
      rw [Nat.length_digits _ _ (by decide) (by omega),←Nat.log2_eq_log_two]
    have hl : width d ≤ u := by
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
      simpa [width,←pow_add, show d/2+half d=d by unfold half; omega] using zl
    have hu : u < 2*width d := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      rwa [width, ← pow_succ',←pow_add,show d/2+1+half d=d+1 by unfold half; omega]
    let c : Block := ⟨d,u-width d,by omega⟩
    have hp : c.pre=u := by dsimp [c,Block.pre]; omega
    refine ⟨c,Q16 (d := d) (Q36 c).2 hs (Q14 c) lz ?_⟩
    exact (Q18 c).trans hp
  · rintro ⟨c,rfl⟩; exact Q36 c

private structure Pair where
  k : ℕ
  m : ℕ
  odd : Odd k
  posm : 0 < m
  lt : k<2^m

private def Pair.prod (x : Pair) := x.k*2^x.m
private def Pair.pos (x : Pair) := (2^x.m+x.k)/2
private noncomputable def Pair.block (x : Pair) := Classical.choose (Q3 x.odd x.posm x.lt)
private noncomputable def Pair.rank (x : Pair) := x.block.idx+1

lemma Q12 (x : Pair) : x.block.val = x.prod :=
  Classical.choose_spec (Q3 x.odd x.posm x.lt)

lemma Q27 {x y : Pair} (he : x.prod=y.prod) : x=y := by
  have e := congrArg tr he
  simp only [Pair.prod,Q6 x.odd,Q6 y.odd] at e
  have h := he; unfold Pair.prod at h; rw [e] at h
  have k := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h
  cases x; cases y; simp_all

lemma Q19 {x y : Pair} : x.rank<y.rank ↔ x.prod<y.prod := by
  simp only [Pair.rank,Nat.add_lt_add_iff_right,← Q12]
  constructor
  · exact Q4 _ _
  · intro h
    rcases lt_trichotomy x.block.idx y.block.idx with h' | h' | h'
    · exact h'
    · rw [Q17 _ _ h'] at h; omega
    · have := Q4 _ _ h'; omega

lemma Q28 {x y : Pair} (h : x.rank=y.rank) : x=y := by
  exact Q27 (by
    rcases lt_trichotomy x.prod y.prod with hl | he | hl
    · have := Q19.2 hl; omega
    · exact he
    · have := Q19.2 hl; omega)

lemma Q23 (b : Block) : ∃ x : Pair, x.block=b := by
  obtain ⟨k,r,hk,_,hm,hl,hv⟩ := Q10 b
  let x : Pair := ⟨k,_,hk,hm,hl⟩
  have he : x.block.val=b.val := (Q12 x).trans hv.symm
  refine ⟨x,Q17 _ _ ?_⟩
  rcases lt_trichotomy x.block.idx b.idx with h | h | h
  · have := Q4 _ _ h; omega
  · exact h
  · have := Q4 _ _ h; omega

lemma Q35 {n : ℕ} (hn : 0<n) : ∃ x : Pair, x.rank=n := by
  obtain ⟨b,hb⟩ := Q13 (n-1)
  obtain ⟨x,hx⟩ := Q23 b
  refine ⟨x,?_⟩; unfold Pair.rank; rw [hx,hb]; omega

lemma Q0 (x : Pair) :
    x.pos=2^(x.m-1)+x.k/2 ∧ 2^(x.m-1) ≤ x.pos ∧ x.pos<2^x.m ∧
    2*x.pos+1=2^x.m+x.k := by
  have hm := x.posm
  have hp : 2^x.m=2^(x.m-1)*2 := by conv_lhs => rw [show x.m=x.m-1+1 by omega,pow_succ]
  obtain ⟨j,hj⟩ := x.odd
  have := x.lt
  simp only [Pair.pos,hp] at *
  omega

lemma Q20 (x : Pair) : Nat.log2 x.pos=x.m-1 := by
  obtain ⟨_,h1,h2,_⟩ := Q0 x
  have := Nat.two_pow_pos (x.m-1)
  apply (Nat.log2_eq_iff (by omega)).2
  exact ⟨h1,by rwa [show x.m-1+1=x.m by have := x.posm; omega]⟩

lemma Q45 {x y : Pair} (h : x.pos=y.pos) : x=y := by
  have he := congrArg Nat.log2 h
  rw [Q20,Q20] at he
  have hm : x.m=y.m := by have := x.posm; have := y.posm; omega
  have h1 := (Q0 x).2.2.2
  have h2 := (Q0 y).2.2.2
  rw [hm] at h1
  have hk : x.k=y.k := by omega
  cases x; cases y; simp_all

lemma Q38 {j : ℕ} (hj : 0<j) : ∃ x : Pair, x.pos=j := by
  let s := j.log2
  have ⟨hl,hh⟩ := (Nat.log2_eq_iff (by omega : j≠0)).1 (show j.log2=s from rfl)
  let k := 2*(j-2^s)+1
  have hk : Odd k := ⟨j-2^s,rfl⟩
  have hs : k<2^(s+1) := by rw [pow_succ] at *; unfold k; omega
  refine ⟨⟨k,s+1,hk,by omega,hs⟩,?_⟩
  dsimp [Pair.pos,k]
  rw [pow_succ]; omega

lemma Q26 (x y : Pair) (hpos : x.pos ≤ y.pos) (hlt : y.prod<x.prod) :
    x.m < y.m := by
  have h1 := (Q0 x).2.1
  have h2 := (Q0 y).2.2.1
  have hm : x.m ≤ y.m := by
    by_contra! h
    have := Q1 (by omega : y.m≤x.m-1)
    omega
  by_contra! h
  have he : y.m=x.m := by omega
  unfold Pair.prod at hlt
  rw [he] at hlt
  have hk : y.k < x.k := Nat.lt_of_mul_lt_mul_right hlt
  have p1 := (Q0 x).2.2.2
  have p2 := (Q0 y).2.2.2
  rw [he] at p2
  omega

lemma Q30 {x y : Pair} (hp : x.pos≤y.pos) (hv : y.prod<x.prod) :
    ∃ t, t ∈ Finset.Icc 1 (x.k/2) ∧ y.prod=t*2^(x.m+1) := by
  have hm := Q26 x y hp hv
  let t := y.k*2^(y.m-(x.m+1))
  have h : y.prod=t*2^(x.m+1) := by
    unfold Pair.prod t
    rw [mul_assoc,←pow_add,show y.m-(x.m+1)+(x.m+1)=y.m by omega]
  rw [h,Pair.prod,pow_succ] at hv
  have hl : 2*t < x.k := Nat.lt_of_mul_lt_mul_right (by nlinarith only [hv] : (2*t)*2^x.m<x.k*2^x.m)
  have hk : 0<y.k := by obtain ⟨a,ha⟩ := y.odd; omega
  refine ⟨t,Finset.mem_Icc.2 ⟨?_,by omega⟩,h⟩
  exact Nat.mul_pos hk (Nat.two_pow_pos _)

lemma Q24 (x : Pair) {t : ℕ} (ht : t ∈ Finset.Icc 1 (x.k/2)) :
    ∃ y : Pair, x.pos ≤ y.pos ∧ y.prod < x.prod ∧ y.prod=t*2^(x.m+1) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.1 ht
  obtain ⟨r,k,hk,h⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t≠0)
  let m := x.m+1+r
  have hk' : k ≤ t := by rw [h]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r)
  have hl : k<2^m := lt_of_le_of_lt (by omega : k≤x.k) (x.lt.trans_le (Q1 (by dsimp [m]; omega)))
  let y : Pair := ⟨k,m,hk,by dsimp [m]; omega,hl⟩
  have hv : y.prod=t*2^(x.m+1) := by
    dsimp [y,Pair.prod,m]; rw [pow_add,h]; ring
  have hk₂ : 2*t < x.k := by obtain ⟨v,hv⟩ := x.odd; omega
  refine ⟨y,?_,?_,hv⟩
  · have hm : x.m≤y.m-1 := by dsimp [y,m]; omega
    exact (Q0 x).2.2.1.le.trans ((Q1 hm).trans (Q0 y).2.1)
  · rw [hv,Pair.prod,pow_succ]
    calc
      _ = (2*t)*2^x.m := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hk₂ (Nat.two_pow_pos _)

/-- Counting unused lower ranks gives the greedy index. -/
lemma Q15 (x : Pair) (past : List ℕ)
    (ih : ∀ y : Pair, y.rank ∈ past ↔ y.pos<x.pos) :
    Nat.nth (fun n => 0<n ∧ n ∉ past) (x.k/2) = x.rank := by
  classical
  let p (n : ℕ) := 0<n ∧ n ∉ past
  have hx : p x.rank := ⟨by simp [Pair.rank], fun h => (lt_irrefl _) ((ih x).1 h)⟩
  suffices H : Nat.count p x.rank = x.k/2 by rw [←H]; exact Nat.nth_count hx
  rw [Nat.count_eq_card_filter_range]
  let S := Finset.Icc 1 (x.k/2)
  let y (t : ℕ) (ht : t ∈ S) : Pair := Classical.choose (Q24 x ht)
  have spec (t : ℕ) (ht : t ∈ S) : x.pos ≤ (y t ht).pos ∧
      (y t ht).prod<x.prod ∧ (y t ht).prod=t*2^(x.m+1) := Classical.choose_spec (Q24 x ht)
  have card := Finset.card_bij (s := S) (t := (Finset.range x.rank).filter p)
    (fun i hi => (y i hi).rank)
    (by intro i hi; obtain ⟨hp,hv,_⟩ := spec i hi
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Q19.2 hv),
          by exact ⟨Nat.zero_lt_succ _, fun h => (by have := (ih _).1 h; omega)⟩⟩)
    (by intro i hi j hj he
        have hh := congrArg Pair.prod (Q28 he)
        rw [(spec i hi).2.2,(spec j hj).2.2] at hh
        exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hh)
    (by intro n hn
        obtain ⟨hl,hn₁,hn₂⟩ := Finset.mem_filter.1 hn
        obtain ⟨z,rfl⟩ := Q35 hn₁
        have hpos : x.pos ≤ z.pos := by simpa only [ih,not_lt] using hn₂
        obtain ⟨t,ht,he⟩ := Q30 hpos (Q19.1 (Finset.mem_range.1 hl))
        exact ⟨t,ht,congrArg Pair.rank (Q27 ((spec t ht).2.2.trans he.symm))⟩)
  simpa [S] using card.symm

lemma Q39 (j : ℕ) : ∀ y : Pair, y.rank ∈ history j ↔ y.pos≤j := by
  induction j with
  | zero =>
    intro y
    have := (Q0 y).2.1
    have := Nat.two_pow_pos (y.m-1)
    simp [history]; omega
  | succ j ih =>
    obtain ⟨x,hx⟩ := Q38 (j := j+1) (by omega)
    have H := Q15 x (history j) (fun y => (ih y).trans (by omega))
    have h := (Q0 x).1
    have hidx : j+1-2^(j+1).log2=x.k/2 := by rw [←hx,Q20]; omega
    intro y
    simp only [history,hidx,H,List.mem_cons,ih]
    constructor
    · rintro (he | he)
      · rw [Q28 he,hx]
      · omega
    · intro hy
      by_cases he : y.pos=x.pos
      · exact Or.inl (congrArg Pair.rank (Q45 he))
      · exact Or.inr (by omega)

lemma Q40 (x : Pair) : perm x.pos=x.rank := by
  have h := (Q0 x).1
  have hpos : 0<x.pos := by have := Nat.two_pow_pos (x.m-1); omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x.pos≠0)
  change x.pos=j+1 at hj
  have H := Q15 x (history j) (fun y => (Q39 j y).trans (by omega))
  have hi : j+1-2^(j+1).log2=x.k/2 := by rw [←hj,Q20]; omega
  simp only [perm,hj,history,hi,H,List.headD_cons]

lemma Q46 (b : Block) : (b.idx+2).log2=b.d/2+1 := by
  have H := Q2 b
  have hi := b.bound
  have ht := Nat.two_pow_pos (b.d/2)
  apply (Nat.log2_eq_iff (by omega)).2
  dsimp [start,width] at *
  rw [pow_succ (n := b.d/2),pow_succ]
  rcases Nat.mod_two_eq_zero_or_one b.d with he | he <;> rw [he] at H <;> omega

lemma Q47 (b : Block) : (b.idx+2)%width b.d=b.i := by
  rw [Q2,start,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b.bound]

lemma Q41 (b : Block) :
    (if 3 * width b.d ≤ b.idx+2 then 1 else 0) = b.d%2 := by
  have H := Q2 b
  have hi := b.bound
  dsimp [start] at H
  rcases Nat.mod_two_eq_zero_or_one b.d with he | he <;> rw [he] at H ⊢ <;> split <;> omega

lemma Q42 (b : Block) : (2*(b.idx+2)/3).log2=b.d/2+b.d%2 := by
  have H := Q2 b
  have hi := b.bound
  have ht := Nat.two_pow_pos (b.d/2)
  dsimp [start,width] at *
  apply (Nat.log2_eq_iff (by omega)).2
  rcases Nat.mod_two_eq_zero_or_one b.d with he | he <;> rw [he] at H ⊢ <;>
    simp only [Nat.add_zero,pow_succ] <;> omega

end N0

open N0

theorem OMA.solution : type_of% @OMA.S_mo_466152.main := by
  intro n hn
  obtain ⟨b,hb⟩ := Q13 (n-1)
  have hN : n=b.idx+1 := by omega
  subst n
  obtain ⟨k,r,hk,hpre,hm,hl,hval⟩ := Q10 b
  let x : Pair := ⟨k,scale b.d+r,hk,hm,hl⟩
  have hp : proth (b.idx+1)-1 = b.val := by
    simp [proth,Q34]
  have h₂ : b₂ (b.idx+1)=scale b.d+r := by rw [b₂,hp,hval,Q6 hk]
  have h₁ : b₁ (b.idx+1)=k := by
    rw [b₁,hp,h₂,hval,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have ha : a (b.idx+1)=4*b.val := by simp [a,Q43]
  have hc : c (b.idx+1)=b.pre := by
    simpa [c,Q44,Q14,half] using Q18 b
  have hr : Rep (4*b.val) (2^(scale b.d+r)+k) (2^(scale b.d+r)-k) := by
    rw [hval]; exact Q11 hk hm hl
  have hbx : x.block=b := by
    have H : x.block.val=b.val := (Q12 x).trans hval.symm
    apply Q17
    rcases lt_trichotomy x.block.idx b.idx with h | h | h
    · have := Q4 _ _ h; omega
    · exact h
    · have := Q4 _ _ h; omega
  have pm : perm ((2^(scale b.d+r)+k)/2)=b.idx+1 := by
    simpa only [Pair.pos,Pair.rank,hbx,x] using Q40 x
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [show b.idx+1+1=b.idx+2 by omega, Q46,Nat.add_sub_cancel,
    show 2^(b.d / 2)=width b.d from rfl,Q47,Q41,h₁,h₂,hc,ha]
  refine ⟨rfl,?_,?_,?_,hr,?_,pm⟩
  · rw [hpre,Q6 hk,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · rw [hpre,Q6 hk]; dsimp [scale]; omega
  · rw [Q42,Block.val]
    have he : b.d/2+b.d%2+3 = scale b.d+2 := by dsimp [scale]; omega
    rw [he,pow_add]; ring
  · intro X Y h
    obtain ⟨rfl,rfl⟩ := Q29 hr h
    exact ⟨le_rfl,le_rfl⟩
