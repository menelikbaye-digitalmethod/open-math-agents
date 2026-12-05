import OMAStatements.S_oeis_a399492

/-!
Paul Agyemang's step-echo sequence. The first test concerns the first successor of each gap length. The second counts representations of the current gap length by two or more consecutive steps. The earlier reductions use estimates for frequencies and second moments.

The array recurrence and injectivity of consecutive ordered gap pairs follow Yu Masumoto's PR 124713. The adjacent-pair decomposition follows PR 125443. The proof below bounds the number of distinct predecessors that can produce a specified gap. Frequently visited predecessors cost disjoint sets of old indices. The other predecessors fit in a short interval. Applying this estimate at the maximum gap gives its square-root bound.
-/

open Finset Filter Asymptotics OMA.S_oeis_a399492
open scoped Asymptotics
namespace OMA.R_oeis_a399492_R3

/-- A gap's first successor has a positive linear lower bound in that gap's length, up to an additive constant. -/
def H1 : Prop :=
  let gap (i : ℕ) := a (i+1)-a i
  let first (d : ℕ) := sInf {i : ℕ | gap i=d}
  ∃ A B : ℕ, ∀ i : ℕ, gap i ≤ A*gap (first (gap i)+1)+B

/-- The count of longer intervals representing the current gap is bounded by a fixed fraction strictly less than one of that length, up to an additive constant. -/
def H2 : Prop :=
  let gap (i : ℕ) := a (i+1)-a i
  let pairs (n d : ℕ) := ((range (n+1)) ×ˢ (range (n+1))).filter fun z : ℕ×ℕ =>
    z.1<z.2 ∧ a z.2-a z.1=d
  ∃ K C : ℕ, 0<K ∧ ∀ i : ℕ,
    K*((pairs (i+1) (gap i)).filter (fun z => z.1+1<z.2)).card + gap i ≤ K*gap i+C

section
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399492.main := by
  classical


  have size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · rfl
      · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

  have old_value (n i : ℕ) (hi : i≤n) :
      (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
    cases n with
    | zero => have : i=0 := by omega
              subst i; rfl
    | succ n =>
      have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
      have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
      rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
      simp only [termsThrough,Array.getElem_push_lt in0]

  have prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
    induction n with
    | zero =>
      obtain rfl : i=0 := by omega
      rfl
    | succ n ih =>
      by_cases lt : i≤n
      · exact (old_value n i lt).trans (ih lt)
      · obtain rfl : i=n+1 := by omega
        rfl

  let gap (i : ℕ) : ℕ := a (i+1)-a i

  let pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

  have next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (gap n)).card := by
    let A := termsThrough (n+1)
    let x := A[n+1]!
    let D := x-A[n]!
    let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
    have heq : source=pairs (n+1) (gap n) := by
      ext z
      simp only [source,pairs,mem_filter,mem_product,mem_range]
      apply and_congr_right
      rintro ⟨h1,h2⟩
      simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
        prefix_eq (n+1) _ (by omega : z.2≤n+1),
        prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
    have hs : A.size=n+2 := size_prefix _
    change (A.push (x+1+source.card))[n+2]! = _
    have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
    rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
    simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
    rfl

  have advance (n : ℕ) : a n<a (n+1) := by
    cases n with
    | zero => decide
    | succ n => rw [next_eq]; omega

  have mono_a : StrictMono a := strictMono_nat_of_lt_succ advance

  have step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  have echo_increases {i j : ℕ} (ij : i<j) (same : gap i=gap j) :
      gap (i+1)<gap (j+1) := by
    rw [step i,step j,←same]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨by simp,by omega,same.symm⟩
      · simp [pairs]
        omega

  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
    intro i j eq
    have h := congrArg Prod.fst eq
    have e := congrArg Prod.snd eq
    change gap i=gap j at h
    change gap (i+1)=gap (j+1) at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((echo_increases lt h).ne e)
    · rfl
    · exact False.elim ((echo_increases gt h.symm).ne e.symm)

  have add_gap (i : ℕ) : a i+gap i=a (i+1) := by
    have := advance i
    unfold gap
    omega

  let freq (n d : ℕ) := ((range n).filter fun i => gap i=d).card
  let peak (n : ℕ) := (range n).sup gap

  let first (d : ℕ) : ℕ := sInf {i : ℕ | gap i=d}
  let initial (d : ℕ) : ℕ := gap (first d + 1)

  have freq_mono {i n d : ℕ} (h : i ≤ n) : freq i d ≤ freq n d := by
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.range_mono h)

  have a_le_mul_peak (n : ℕ) : OMA.S_oeis_a399492.a n ≤ n * peak n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hmono : peak n ≤ peak (n+1) := Finset.sup_mono (Finset.range_mono (by omega))
      have hgap : gap n ≤ peak (n+1) := Finset.le_sup (f := gap) (by simp)
      have hg := add_gap n
      have := Nat.mul_le_mul_left n hmono
      rw [Nat.succ_mul]
      omega

  -- Count incoming rows according to the number of previous visits.
  let parents (n d : ℕ) := (range n).filter fun i => gap (i+1)=d

  have parent_count (n d : ℕ) : freq n d ≤ (parents n d).card+1 := by
    have sub : ((range n).filter fun i => gap i=d) ⊆ insert 0 ((parents n d).image Nat.succ) := by
      intro i hi
      obtain ⟨hr,hd⟩ := mem_filter.mp hi
      cases i with
      | zero => simp
      | succ i =>
        apply mem_insert_of_mem
        apply mem_image_of_mem
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega),hd⟩
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (by have := card_image_le (s:=parents n d) (f:=Nat.succ); omega))

  have parents_injective (n d : ℕ) : Set.InjOn gap (parents n d : Set ℕ) := by
    intro i hi j hj e
    apply no_repeat
    exact Prod.ext e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

  have paid_parents (n d L : ℕ) (hl : 0<L) (hn : n≤L^2) :
      ((parents n d).filter fun i => L≤freq i (gap i)).card ≤ L := by
    classical
    let V := (parents n d).filter fun i => L≤freq i (gap i)
    let P := V.image gap
    have each (p) (hp : p∈P) : L ≤ freq n p := by
      obtain ⟨i,hv,rfl⟩ := mem_image.mp hp
      obtain ⟨hp,hle⟩ := mem_filter.mp hv
      exact hle.trans (freq_mono (Nat.le_of_lt (mem_range.mp (mem_filter.mp hp).1)))
    have many : P.card*L ≤ n := calc
      P.card*L = ∑ _ ∈ P, L := by simp
      _ ≤ ∑ p ∈ P, freq n p := sum_le_sum each
      _ = ((range n).filter (fun i => gap i ∈ P)).card := sum_card_fiberwise_eq_card_filter (range n) P gap
      _ ≤ n := by simpa using card_filter_le (range n) (fun i => gap i∈P)
    have inj : Set.InjOn gap (V : Set ℕ) := (parents_injective n d).mono (filter_subset ..)
    rw [show P.card=V.card from card_image_of_injOn inj] at many
    exact Nat.le_of_mul_le_mul_right (by simpa only [pow_two] using many.trans hn) hl

  have cost_histogram (B n d L : ℕ) (hl : 0<L) (hn : n≤L^2) (hd : d≤peak n)
      (upper : ∀ i, gap (i+1) ≤ gap i+freq i (gap i)+B) :
      freq n d+d ≤ peak n+2*L+B+3 := by
    classical
    let S := parents n d
    let T := S.filter fun i => ¬ L≤freq i (gap i)
    have inj : Set.InjOn gap (T : Set ℕ) := (parents_injective n d).mono (filter_subset ..)
    have sub : T.image gap ⊆ Icc (d-(L+B)) (peak n) := by
      intro p hp
      obtain ⟨i,ht,rfl⟩ := mem_image.mp hp
      obtain ⟨hs,he⟩ := mem_filter.mp ht
      obtain ⟨hr,hq⟩ := mem_filter.mp hs
      have hu := upper i
      exact mem_Icc.mpr ⟨by omega, le_sup hr⟩
    have bound := card_le_card sub
    rw [card_image_of_injOn inj,Nat.card_Icc] at bound
    have split := card_filter_add_card_filter_not (s:=S) (fun i => L≤freq i (gap i))
    have hlrg := paid_parents n d L hl hn
    have ha := parent_count n d
    change ((parents n d).filter fun i => L≤freq i (gap i)).card+T.card=(parents n d).card at split
    omega

  have count_from_lower (A B n d : ℕ)
      (lower : ∀ i, gap i ≤ A*gap (i+1)+B) : freq n d ≤ A*d+B+2 := by
    classical
    have sub : (parents n d).image gap ⊆ range (A*d+B+1) := by
      intro p hp
      obtain ⟨i,hs,rfl⟩ := mem_image.mp hp
      have h := lower i
      rw [(mem_filter.mp hs).2] at h
      exact mem_range.mpr (by omega)
    have h := card_le_card sub
    rw [card_image_of_injOn (parents_injective n d),card_range] at h
    have h₁ := parent_count n d
    omega

  -- Take the source of a maximal gap and combine the two predecessor estimates.
  have weak_peak (A B K n L : ℕ) (hk : 0<K) (hl : 0<L) (hn : n≤L^2)
      (lower : ∀ i, gap i ≤ A*gap (i+1)+B)
      (upper : ∀ i, K*gap (i+1)+gap i ≤ K*(gap i+freq i (gap i))+B) :
      peak n ≤ (A+1)*(K*(2*L+B+3)+B)+2*B+2 := by
    have weak (i) : gap (i+1) ≤ gap i+freq i (gap i)+B := by
      have h := upper i
      have hB : B ≤ K*B := Nat.le_mul_of_pos_left B hk
      apply Nat.le_of_mul_le_mul_left (c:=K) _ hk
      rw [Nat.mul_add K (gap i+freq i (gap i))]
      omega
    by_cases zn : n=0
    · subst n; simp [peak]
    obtain ⟨j,hj,e⟩ := Finset.exists_mem_eq_sup (range n) ⟨0,mem_range.mpr (by omega)⟩ gap
    change peak n=gap j at e
    cases j with
    | zero =>
      have h0 : gap 0=1 := by decide
      rw [h0] at e; omega
    | succ j =>
      have jn : j<n := by have := mem_range.mp hj; omega
      have hpeak : gap j ≤ peak n := le_sup (s:=range n) (f:=gap) (mem_range.mpr jn)
      have hf := freq_mono (d:=gap j) jn.le
      have hpair := cost_histogram B n (gap j) L hl hn hpeak weak
      have sum : gap j+freq j (gap j) ≤ peak n+(2*L+B+3) := by omega
      have mult := Nat.mul_le_mul_left K sum
      have h := upper j
      rw [Nat.mul_add K (peak n)] at mult
      rw [← e] at h
      have hsmall : gap j ≤ K*(2*L+B+3)+B := by omega
      have hf' := count_from_lower A B j (gap j) lower
      have hw := weak j
      have hac := Nat.mul_le_mul_left (A+1) hsmall
      rw [Nat.add_mul,one_mul] at hac
      omega

  have linear_peak_implies (C D : ℕ) (bound : ∀ n L, 0<L → n≤L^2 → peak n ≤ C*L+D) :
      (fun n : ℕ => (a n:ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^(3/2:ℝ)) := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨(2*C+D:ℕ),?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnreal : (1:ℝ)≤n := by exact_mod_cast hn
    have hs1 : (1:ℝ)≤Real.sqrt n := by simpa using Real.sqrt_le_sqrt hnreal
    have hsq : ((Nat.sqrt n:ℕ):ℝ)^2≤n := by exact_mod_cast Nat.sqrt_le' n
    have hs := Real.le_sqrt_of_sq_le hsq
    have hnL : n≤(Nat.sqrt n+1)^2 := by have h:=Nat.lt_succ_sqrt n; nlinarith
    have hp := bound n (Nat.sqrt n+1) (by omega) hnL
    have hpr : (peak n:ℝ) ≤ (C:ℝ)*(((Nat.sqrt n:ℕ):ℝ)+1)+D := by exact_mod_cast hp
    have hbound : (peak n:ℝ) ≤ (2*C+D)*Real.sqrt n := by
      nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) C),
        mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg (α:=ℝ) C),
        mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg (α:=ℝ) D)]
    have har : (a n:ℝ) ≤ (n:ℝ)*peak n := by exact_mod_cast a_le_mul_peak n
    have hn0 : (0:ℝ)≤n := by positivity
    have hrpow : (n:ℝ)^(3/2:ℝ) = (n:ℝ)*Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn0] <;> norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hn0 _),hrpow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hbound hn0]

  have weak_conclusion (A B K : ℕ) (hk : 0<K)
      (lower : ∀ i, gap i ≤ A*gap (i+1)+B)
      (upper : ∀ i, K*gap (i+1)+gap i ≤ K*(gap i+freq i (gap i))+B) :
      (type_of% @OMA.S_oeis_a399492.main) := by
    apply linear_peak_implies ((A+1)*K*2) ((A+1)*(K*(B+3)+B)+2*B+2)
    intro n L hl hn
    exact (weak_peak A B K n L hk hl hn lower upper).trans_eq (by ring)

  -- Successors increase on repeated queries of the same length.
  have first_spec {d i : ℕ} (h : gap i=d) : gap (first d)=d ∧ first d ≤ i := by
    have hi : i ∈ {j : ℕ | gap j=d} := h
    exact ⟨Nat.sInf_mem ⟨i,hi⟩,Nat.sInf_le hi⟩

  have initial_le (i : ℕ) : initial (gap i) ≤ gap (i+1) := by
    obtain ⟨e,h⟩ := first_spec (i:=i) rfl
    change gap (first (gap i)+1) ≤ _
    rcases h.lt_or_eq with lt | eqn
    · exact (echo_increases lt e).le
    · rw [eqn]

  -- Split all representations into adjacent and longer intervals.
  have step_decompose (n : ℕ) : gap (n+1)=2+freq n (gap n)+
      ((pairs (n+1) (gap n)).filter fun z => z.1+1<z.2).card := by
    classical
    let longPairs (N D : ℕ) : Finset (ℕ×ℕ) :=
      (pairs N D).filter fun z => ¬z.2=z.1+1
    have echo_split (N D : ℕ) :
        (pairs N D).card=freq N D+(longPairs N D).card := by
      have bij : ((pairs N D).filter fun z => z.2=z.1+1).card=freq N D := by
        apply card_bij (fun z _ => z.1)
        · intro z hz
          obtain ⟨base,eq⟩ := mem_filter.mp hz
          obtain ⟨bounds,lt,dx⟩ := mem_filter.mp base
          have j := mem_range.mp (mem_product.mp bounds).2
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [gap,eq] using dx⟩
        · intro z hz w hw eq
          have l := (mem_filter.mp hz).2
          have r := (mem_filter.mp hw).2
          exact Prod.ext eq (by omega)
        · intro i hi
          obtain ⟨mem,eq⟩ := mem_filter.mp hi
          have h := mem_range.mp mem
          refine ⟨(i,i+1),mem_filter.mpr ⟨mem_filter.mpr ⟨?_,by omega,eq⟩,rfl⟩,rfl⟩
          exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
      have hsplit := (card_filter_add_card_filter_not
        (s:=pairs N D) (fun z : ℕ×ℕ => z.2=z.1+1)).symm
      rw [bij] at hsplit
      have hfar : (pairs N D).filter (fun z => ¬z.2=z.1+1) = longPairs N D := by
        ext z
        simp [longPairs]
      rw [hfar] at hsplit
      exact hsplit
    have hlong : longPairs (n+1) (gap n) =
        (pairs (n+1) (gap n)).filter (fun z => z.1+1<z.2) := by
      ext z
      simp only [longPairs, mem_filter]
      constructor
      · rintro ⟨hz, hne⟩
        have hpair := mem_filter.mp hz
        exact ⟨hz, by have := hpair.2.1; omega⟩
      · rintro ⟨hz, hlt⟩
        exact ⟨hz, by omega⟩
    have hs := step n
    rw [echo_split, hlong] at hs
    have hfreq : freq (n+1) (gap n)=freq n (gap n)+1 := by
      unfold freq
      rw [Finset.range_add_one]
      simp [Finset.filter_insert]
    rw [hfreq] at hs
    omega
  rintro ⟨A,B,hlow⟩ ⟨K,C,hK,hup⟩
  change ∀ i, gap i ≤ A*initial (gap i)+B at hlow
  change ∀ i, K*((pairs (i+1) (gap i)).filter (fun z => z.1+1<z.2)).card+gap i≤K*gap i+C at hup
  apply weak_conclusion A (B+C+2*K) K hK
  · intro i
    have h := hlow i
    have hle := Nat.mul_le_mul_left A (initial_le i)
    omega
  · intro i
    have h := hup i
    rw [step_decompose i]
    nlinarith only [h, Nat.zero_le B]

end

end OMA.R_oeis_a399492_R3
