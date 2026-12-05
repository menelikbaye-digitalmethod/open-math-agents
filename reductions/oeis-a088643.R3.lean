import OMAStatements.S_oeis_a088643

/-!
The opening of a greedy row can be read explicitly when the largest prime p
below 2n has a twin p-2. Strong induction settles every such start. At other
remaining starts it suffices to cover the numbers below p-n and one member
from each reflected pair {x, p-x} above that boundary.
-/

namespace OMA.R_oeis_a088643_R3
open OMA.S_oeis_a088643 (row next build)

/-- Once a prefix has consumed the entire upper interval, future legal moves
depend only on the lower walk. -/
theorem next_after_upper {k n : ℕ} (hkn : k ≤ n) {p r : List ℕ}
    (hp : ∀ x, x ∈ p ↔ k < x ∧ x ≤ n) (hk : k ∈ r) :
    next n (p ++ r) = next k r := by
  have hlast : (p ++ r).getLast! = r.getLast! := by
    simp [List.getLast?_eq_some_getLast (List.ne_nil_of_mem hk)]
  let good := fun x : ℕ => decide (1 ≤ x ∧ x ∉ p ++ r ∧ (x + r.getLast!).Prime)
  have hrange : List.range n = List.range k ++ (List.range (n-k)).map (k + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hkn]
  have hupper : (((List.range (n-k)).map (k + ·)).reverse.filter good) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    have used : k+i ∈ p ++ r := by
      rcases Nat.eq_zero_or_pos i with hz | hpos
      · simp [hz,hk]
      · exact List.mem_append_left _ ((hp _).mpr ⟨by omega, by omega⟩)
    simp only [good, used, not_true_eq_false, false_and, and_false, decide_false, Bool.false_eq_true, not_false_eq_true]
  unfold next
  rw [hlast]
  change ((List.range n).reverse.filter good).head? = _
  rw [hrange, List.reverse_append, List.filter_append, hupper, List.nil_append]
  apply congrArg List.head?
  apply List.filter_congr
  intro x hx
  have hlt := List.mem_range.mp (List.mem_reverse.mp hx)
  have hxp : x ∉ p := fun h => (Nat.not_lt_of_ge (Nat.le_of_lt hlt)) ((hp x).mp h).1
  simp [good,hxp]

theorem build_after_upper {k n : ℕ} (hkn : k ≤ n) {p : List ℕ}
    (hp : ∀ x, x ∈ p ↔ k < x ∧ x ≤ n) (fuel : ℕ) (r : List ℕ) (hk : k ∈ r) :
    build n fuel (p ++ r) = p ++ build k fuel r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ f ih =>
    simp only [build, next_after_upper hkn hp hk]
    cases h : next k r with
    | none => rfl
    | some x =>
      simpa only [List.append_assoc] using ih (r ++ [x]) (by simp [hk])

lemma build_of_stuck {n : ℕ} {r : List ℕ} (h : next n r = none) (fuel : ℕ) :
    build n fuel r = r := by
  cases fuel <;> simp [build,h]

lemma build_add (n a b : ℕ) (r : List ℕ) :
    build n (a+b) r = build n b (build n a r) := by
  induction a generalizing r with
  | zero => simp [build]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [build]
    cases h : next n r with
    | none => exact (build_of_stuck h b).symm
    | some x => exact ih (r ++ [x])

theorem row_restart {k n : ℕ} (hkn : k ≤ n) {p : List ℕ}
    (hp : ∀ x, x ∈ p ↔ k < x ∧ x ≤ n)
    (hprefix : build n (n-k) [n] = p ++ [k]) :
    row n = p ++ row k := by
  unfold row
  calc
    build n n [n] = build n ((n-k)+k) [n] := by rw [Nat.sub_add_cancel hkn]
    _ = build n k (build n (n-k) [n]) := build_add _ _ _ _
    _ = p ++ build k k [k] := by
      rw [hprefix]
      exact build_after_upper hkn hp k [k] (by simp)


lemma next_of_largest {n y : ℕ} {r : List ℕ}
    (hy : 1 ≤ y) (hyn : y < n) (hu : y ∉ r) (hp : (y + r.getLast!).Prime)
    (hmax : ∀ z, y < z → z < n → (z + r.getLast!).Prime → z ∈ r) :
    next n r = some y := by
  let good := fun z : ℕ => decide (1 ≤ z ∧ z ∉ r ∧ (z+r.getLast!).Prime)
  have hrange : List.range n =
      List.range (y+1) ++ (List.range (n-(y+1))).map ((y+1) + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hyn]
  have discard : (((List.range (n-(y+1))).map ((y+1) + ·)).reverse.filter good) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hz
    obtain ⟨i,hi,rfl⟩ := hz
    simp only [good, decide_eq_true_eq]
    rintro ⟨_,hnot,hprime⟩
    exact hnot (hmax _ (by omega) (by omega) hprime)
  change ((List.range n).reverse.filter good).head? = some y
  rw [hrange, List.reverse_append, List.filter_append, discard, List.nil_append]
  simp [List.range_succ, good, hy, hu, hp, -List.getLast!_eq_getLast?_getD]

/-- Each successive pair has entries k+2h−2j and k+1+2j. -/
theorem twin_trace (k h : ℕ)
    (hp : (2*k+2*h+1).Prime) (hq : (2*k+2*h-1).Prime)
    (hcap : ∀ z : ℕ, z.Prime → z < 2*(k+2*h) → z ≤ 2*k+2*h+1)
    (i : ℕ) (hi : i ≤ h) (hpos : 1 ≤ k+2*h-2*i) :
    ∃ pre : List ℕ, build (k+2*h) (2*i) [k+2*h] = pre ++ [k+2*h-2*i] ∧
      ∀ z, z ∈ pre ↔ ∃ j < i, z = k+2*h-2*j ∨ z = k+1+2*j := by
  let N := k+2*h
  let A := fun i : ℕ => N-2*i
  let B := fun i : ℕ => k+1+2*i
  have trace : ∀ i, i ≤ h → 1 ≤ A i → ∃ pre : List ℕ,
      build N (2*i) [N] = pre ++ [A i] ∧
      ∀ z, z ∈ pre ↔ ∃ j < i, z = A j ∨ z = B j := by
    intro i
    induction i with
    | zero =>
      intro _ _
      exact ⟨[], by simp [build,A], by simp⟩
    | succ i ih =>
      intro hi hpos
      change 1 ≤ k+2*h-2*(i+1) at hpos
      obtain ⟨pre,hr,hpre⟩ := ih (by omega) (by dsimp [A,N]; omega)
      have forward : next N (pre ++ [A i]) = some (B i) := by
        apply next_of_largest
        · dsimp [B]; omega
        · dsimp [N,B]; omega
        · simp only [List.mem_append, List.mem_singleton, hpre, not_or]
          constructor
          · rintro ⟨j,hj,e | e⟩ <;> dsimp [A,B,N] at e <;> omega
          · dsimp [A,B,N]; omega
        · simpa only [List.getLast!_eq_getLast?_getD,List.getLast?_append,
              List.getLast?_singleton,Option.some_or,Option.getD_some,
              show B i + A i = 2*k+2*h+1 by dsimp [A,B,N]; omega] using hp
        · intro z hz hzn hzprime
          simp at hzprime
          have bound := hcap _ hzprime (by dsimp [A,N] at *; omega)
          dsimp [A,B,N] at *
          omega
      have back : next N ((pre ++ [A i]) ++ [B i]) = some (A (i+1)) := by
        apply next_of_largest
        · dsimp [A,N]; omega
        · dsimp [A,N]; omega
        · simp only [List.mem_append,List.mem_singleton,hpre,not_or]
          refine ⟨⟨?_,?_⟩,?_⟩
          · rintro ⟨j,hj,e | e⟩ <;> dsimp [A,B,N] at e <;> omega
          · dsimp [A,N]; omega
          · dsimp [A,B,N]; omega
        · have sum : A (i+1) + B i = 2*k+2*h-1 := by dsimp [A,B,N]; omega
          simpa [sum] using hq
        · intro z hz hzn hzprime
          simp at hzprime
          have bound := hcap _ hzprime (by dsimp [B,N] at *; omega)
          have odd := hzprime.eq_two_or_odd
          have eq : z = A i := by dsimp [A,B,N] at *; omega
          simp [eq]
      refine ⟨(pre ++ [A i]) ++ [B i], ?_, ?_⟩
      · rw [show 2*(i+1) = 2*i + 2 by omega, build_add, hr]
        simp only [build,forward,back]
      · intro z
        simp only [List.mem_append,List.mem_singleton,hpre]
        constructor
        · rintro ((⟨j,hj,e⟩ | e) | e)
          · exact ⟨j,by omega,e⟩
          · exact ⟨i,by omega,Or.inl e⟩
          · exact ⟨i,by omega,Or.inr e⟩
        · rintro ⟨j,hj,e⟩
          rcases Nat.lt_or_ge j i with hji | hji
          · exact Or.inl (Or.inl ⟨j,hji,e⟩)
          · have heq : j=i := by omega
            subst j
            rcases e with e | e
            · exact Or.inl (Or.inr e)
            · exact Or.inr e
  exact trace i hi hpos

/-- If the largest prime below 2n has a twin two below it, the greedy walk
consumes an entire top interval before restarting. Write the lower start as
k and the upper one as N = k+2h. -/
theorem twin_block (k h : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hp : (2*k+2*h+1).Prime) (hq : (2*k+2*h-1).Prime)
    (hcap : ∀ z : ℕ, z.Prime → z < 2*(k+2*h) → z ≤ 2*k+2*h+1) :
    ∃ block : List ℕ, (∀ z, z ∈ block ↔ k < z ∧ z ≤ k+2*h) ∧
      row (k+2*h) = block ++ row k := by
  let N := k+2*h
  let A := fun i : ℕ => N-2*i
  let B := fun i : ℕ => k+1+2*i
  obtain ⟨pre,hr,hpre⟩ := twin_trace k h hp hq hcap h (by rfl) (by omega)
  have covers : ∀ z, z ∈ pre ↔ k < z ∧ z ≤ N := by
    intro z
    rw [hpre]
    constructor
    · rintro ⟨j,hj,e | e⟩ <;> dsimp [A,B,N] at * <;> omega
    · rintro ⟨hz,hzn⟩
      by_cases heven : (N-z)%2=0
      · exact ⟨(N-z)/2,by dsimp [N] at *; omega,Or.inl (by dsimp [A,N] at *; omega)⟩
      · exact ⟨(z-k-1)/2,by dsimp [N] at *; omega,Or.inr (by dsimp [B,N] at *; omega)⟩
  refine ⟨pre,covers,row_restart (n := N) (k := k) (by dsimp [N]; omega) covers ?_⟩
  rw [show N-k=2*h by dsimp [N]; omega]
  simpa only [Nat.add_sub_cancel] using hr


lemma legal_next {n m : ℕ} {r : List ℕ} (h : next n r = some m) :
    m < n ∧ 1 ≤ m ∧ m ∉ r ∧ (m+r.getLast!).Prime := by
  unfold next at h
  have hm := List.mem_filter.mp (List.mem_of_head? h)
  simpa using hm

/-- The fuel in the OEIS definition suffices to reach a genuine stopping point. -/
lemma stopped_of_remaining_le (n f : ℕ) (r : List ℕ)
    (hsize : ((Finset.range n) \ r.toFinset).card ≤ f) :
    next n (build n f r) = none := by
  induction f generalizing r with
  | zero =>
    change next n r = none
    cases h : next n r with
    | none => rfl
    | some z =>
      obtain ⟨hlt,_,hz,_⟩ := legal_next h
      have hm : z ∈ (Finset.range n) \ r.toFinset := by simp [hlt,hz]
      have := Finset.card_pos.mpr ⟨z,hm⟩
      omega
  | succ f ih =>
    simp only [build]
    cases h : next n r with
    | none => exact h
    | some z =>
      obtain ⟨hlt,_,hz,_⟩ := legal_next h
      have hm : z ∈ (Finset.range n) \ r.toFinset := by simp [hlt,hz]
      have remove : Finset.range n \ (r++[z]).toFinset =
          ((Finset.range n) \ r.toFinset).erase z := by
        ext a
        simp [and_left_comm]
      apply ih
      rw [remove, Finset.card_erase_of_mem hm]
      omega

theorem row_stopped (n : ℕ) : next n (row n) = none := by
  apply stopped_of_remaining_le
  exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range n)

lemma mem_build {x n f : ℕ} {r : List ℕ} (hx : x ∈ r) : x ∈ build n f r := by
  induction f generalizing r with
  | zero => exact hx
  | succ f ih =>
    simp only [build]
    cases h : next n r with
    | none => exact hx
    | some => exact ih (by simp [hx])

lemma forced_mate {n x y p : ℕ} {r : List ℕ}
    (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n) (hp : p.Prime) (hs : x+y=p)
    (hcap : ∀ q : ℕ, q.Prime → q < 2*n → q ≤ p)
    (hn : n ∈ r) (habs : y ∉ r) (hlast : r.getLast! = x) :
    next n r = some y := by
  have hlt : y < n := by
    by_contra! he
    have : y=n := by omega
    exact habs (this ▸ hn)
  apply next_of_largest hy hlt habs
  · rwa [hlast,Nat.add_comm,hs]
  · intro z hyz hzn hq
    rw [hlast] at hq
    have := hcap _ hq (by omega)
    omega

lemma pending_mate {n x y p : ℕ}
    (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n) (hp : p.Prime) (hs : x+y=p)
    (hcap : ∀ q : ℕ, q.Prime → q < 2*n → q ≤ p)
    (f : ℕ) (r : List ℕ) (hn : n ∈ r)
    (pending : x ∈ r → y ∉ r → r.getLast! = x) :
    x ∈ build n f r → y ∉ build n f r → (build n f r).getLast! = x := by
  induction f generalizing r with
  | zero => exact pending
  | succ f ih =>
    simp only [build]
    cases h : next n r with
    | none => exact pending
    | some z =>
      apply ih (r ++ [z]) (by simp [hn])
      intro hx hy'
      simp only [List.mem_append,List.mem_singleton] at hx hy'
      rcases hx with old | same
      · have hyold : y ∉ r := fun h => hy' (Or.inl h)
        have hforce := forced_mate hxn hy hyn hp hs hcap hn hyold (pending old hyold)
        rw [h] at hforce
        exact (hy' (Or.inr (Option.some.inj hforce).symm)).elim
      · simp [same]

/-- Every pair whose sum is the largest available prime is visited together
or omitted together, even if the greedy row were to terminate early. -/
theorem top_pair {n x y p : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n)
    (hy : 1 ≤ y) (hyn : y ≤ n) (hp : p.Prime) (hs : x+y=p)
    (hcap : ∀ q : ℕ, q.Prime → q < 2*n → q ≤ p) :
    x ∈ row n ↔ y ∈ row n := by
  suffices half : ∀ a b : ℕ, a ≤ n → 1 ≤ b → b ≤ n → a+b=p →
      a ∈ row n → b ∈ row n by
    exact ⟨half x y hxn hy hyn hs,half y x hyn hx hxn (by omega)⟩
  intro a b han hb hbn heq ha
  by_contra hmiss
  have pend : a ∈ [n] → b ∉ [n] → [n].getLast! = a := by simp; tauto
  have hlast := pending_mate han hb hbn hp heq hcap n [n] (by simp) pend ha hmiss
  have hn : n ∈ row n := mem_build (by simp)
  have hm := forced_mate han hb hbn hp heq hcap hn hmiss hlast
  rw [row_stopped] at hm
  contradiction


lemma build_bounds {n f : ℕ} {r : List ℕ} (hb : ∀ x ∈ r, 1 ≤ x ∧ x ≤ n) :
    ∀ x ∈ build n f r, 1 ≤ x ∧ x ≤ n := by
  induction f generalizing r with
  | zero => exact hb
  | succ f ih =>
    simp only [build]
    cases hn : next n r with
    | none => exact hb
    | some z =>
      apply ih
      intro x hx
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with old | rfl
      · exact hb _ old
      · obtain ⟨hlt,hpos,_⟩ := legal_next hn
        exact ⟨hpos,by omega⟩

theorem twin_boundary (h : ℕ) (hh : 1 ≤ h) (hp : (2*h+1).Prime) (hq : (2*h-1).Prime)
    (hcap : ∀ z : ℕ, z.Prime → z < 2*(2*h) → z ≤ 2*h+1) :
    (row (2*h)).toFinset = Finset.Icc 1 (2*h) := by
  have trace := twin_trace 0 h (by simpa using hp) (by simpa using hq)
    (by simpa using hcap) (h-1) (by omega) (by omega)
  simp only [Nat.zero_add] at trace
  obtain ⟨pre,hr,hpre⟩ := trace
  rw [show 2*h-2*(h-1)=2 by omega] at hr
  have extrow : row (2*h) = build (2*h) 2 (pre ++ [2]) := by
    unfold row
    calc
      _ = build (2*h) (2*(h-1)+2) [2*h] := by rw [show 2*(h-1)+2=2*h by omega]
      _ = _ := by rw [build_add,hr]
  have incl : ∀ x ∈ pre ++ [2], x ∈ row (2*h) := by
    intro x hx
    rw [extrow]
    exact mem_build hx
  have lastOdd : 2*h-1 ∈ row (2*h) :=
    (top_pair (x:=2) (y:=2*h-1) (by omega) (by omega) (by omega) (by omega)
      hp (by omega) hcap).mp (incl 2 (by simp))
  ext x
  simp only [List.mem_toFinset,Finset.mem_Icc]
  constructor
  · exact build_bounds (r := [2*h]) (by simp; omega) x
  · rintro ⟨hlo,hhi⟩
    by_cases he : x=2
    · subst x; exact incl _ (by simp)
    by_cases ho : x=2*h-1
    · rwa [ho]
    apply incl
    apply List.mem_append_left
    apply (hpre x).mpr
    by_cases even : x%2=0
    · exact ⟨(2*h-x)/2,by omega,Or.inl (by omega)⟩
    · exact ⟨(x-1)/2,by omega,Or.inr (by omega)⟩

theorem twin_covered_of_smaller {n p : ℕ} (hn : 2 ≤ n) (hnp : n < p) (hp_lt : p < 2*n)
    (hp : p.Prime) (hq : (p-2).Prime)
    (hcap : ∀ z : ℕ, z.Prime → z < 2*n → z ≤ p)
    (smaller : ∀ k < n, 1 ≤ k → (row k).toFinset = Finset.Icc 1 k) :
    (row n).toFinset = Finset.Icc 1 n := by
  let k := p-n-1
  let h := (n-k)/2
  have odd := hp.eq_two_or_odd
  have nh : n=k+2*h := by dsimp [k,h]; omega
  have hf : 1 ≤ h := by dsimp [h,k]; omega
  have ph : p=2*k+2*h+1 := by dsimp [h,k]; omega
  have qt : p-2=2*k+2*h-1 := by omega
  by_cases empty : k=0
  · have ne : n=2*h := by omega
    rw [ne]
    apply twin_boundary h hf
    · rwa [show 2*h+1=p by omega]
    · rwa [show 2*h-1=p-2 by omega]
    · simpa only [ne,show p=2*h+1 by omega] using hcap
  obtain ⟨pre,hpre,hwalk⟩ := twin_block k h (by omega) hf
    (ph ▸ hp) (qt ▸ hq) (by simpa only [← nh, ← ph] using hcap)
  have hkrow := smaller k (by omega) (by omega)
  ext x
  rw [nh,hwalk,List.toFinset_append,hkrow]
  simp only [Finset.mem_union,List.mem_toFinset,Finset.mem_Icc,hpre]
  omega


lemma topPrime_spec (n : ℕ) (hn : 2 ≤ n) :
    n < (Nat.findGreatest Nat.Prime (2*n-1)) ∧ (Nat.findGreatest Nat.Prime (2*n-1)) < 2*n ∧ ((Nat.findGreatest Nat.Prime (2*n-1))).Prime ∧
      ∀ q : ℕ, q.Prime → q < 2*n → q ≤ (Nat.findGreatest Nat.Prime (2*n-1)) := by
  obtain ⟨w,hw,hnw,hwb⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hwo := hw.eq_two_or_odd
  have hwbound : w ≤ 2*n-1 := by omega
  have hpbound := Nat.findGreatest_le (P := Nat.Prime) (2*n-1)
  exact ⟨lt_of_lt_of_le hnw (Nat.le_findGreatest hwbound hw),
    by omega, Nat.findGreatest_spec hwbound hw,
    fun q hq hl => Nat.le_findGreatest (by omega) hq⟩

lemma predecessor_complete {m : ℕ} (hm : 1 ≤ m) (hp : (2*m+1).Prime)
    (hsmall : (row m).toFinset = Finset.Icc 1 m) :
    (row (m+1)).toFinset = Finset.Icc 1 (m+1) := by
  have step : next (m+1) [m+1] = some m := by
    apply next_of_largest hm (by omega) (by simp)
    · simpa [show m+(m+1)=2*m+1 by omega] using hp
    · omega
  have hpref : build (m+1) ((m+1)-m) [m+1] = [m+1] ++ [m] := by
    simp [build,step]
  have rows := row_restart (n:=m+1) (k:=m) (by omega) (p:=[m+1])
    (by intro x; simp; omega) hpref
  ext x
  rw [rows,List.toFinset_append,hsmall]
  simp only [Finset.mem_union,List.mem_toFinset,List.mem_singleton,Finset.mem_Icc]
  omega

/-- Coverage of entries below the interval paired by reflection in p. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ (2*n-1).Prime →
    let p := Nat.findGreatest Nat.Prime (2*n-1)
    ¬ (p-2).Prime → ∀ x : ℕ, 1 ≤ x → x < p-n → x ∈ row n

/-- Coverage of the smaller representative of each reflected pair. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ (2*n-1).Prime →
    let p := Nat.findGreatest Nat.Prime (2*n-1)
    ¬ (p-2).Prime → ∀ x : ℕ, p-n ≤ x → 2*x ≤ p → x ∈ row n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088643.main := by
  intro lower pairs n
  induction n using Nat.strong_induction_on with
  | h n smaller =>
    intro hn
    by_cases one : n = 1
    · subst n
      decide
    have hn2 : 2 ≤ n := by omega
    by_cases predecessor : (2*n-1).Prime
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      exact predecessor_complete (by omega)
        (by rwa [show 2*m+1 = 2*(m+1)-1 by omega]) (smaller m (by omega) (by omega))
    let p := Nat.findGreatest Nat.Prime (2*n-1)
    obtain ⟨low,high,prime,cap⟩ := topPrime_spec n hn2
    change n < p at low
    change p < 2*n at high
    change p.Prime at prime
    change ∀ q : ℕ, q.Prime → q < 2*n → q ≤ p at cap
    by_cases twins : (p-2).Prime
    · exact twin_covered_of_smaller hn2 low high prime twins cap smaller
    ext x
    simp only [List.mem_toFinset, Finset.mem_Icc]
    constructor
    · exact build_bounds (r := [n]) (by simp [hn]) x
    · rintro ⟨hx,hxn⟩
      by_cases outside : x < p-n
      · exact lower n hn2 predecessor twins x hx outside
      by_cases first : 2*x ≤ p
      · exact pairs n hn2 predecessor twins x (by omega) first
      have partner : p-x ∈ row n := pairs n hn2 predecessor twins (p-x) (by omega) (by omega)
      exact (top_pair hx hxn (by omega : 1 ≤ p-x) (by omega : p-x ≤ n) prime
        (by omega) cap).mpr partner

end OMA.R_oeis_a088643_R3
