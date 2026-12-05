import OMAStatements.S_oeis_a257534

/-! Required square digits and matched initial decimal blocks for OEIS A257534.
Contribution by @diptobiswas. The two-thirds bound was previously obtained
by @minimumnz in PR 154525. The first-departure theorem and ten-place
restricted-root classification are the new constraints proved here. -/
namespace OMA.R_oeis_a257534_R2
open OMA.S_oeis_a257534

/-- Bounds from the smallest and largest possible suffix of a fixed length.
The repdigit comparison and the two-thirds lower bound also appear in
@minimumnz's A257534 reduction, PR 154525. -/
theorem word_bounds (s : List ℕ) (h : ∀ d ∈ s, 4 ≤ d ∧ d ≤ 7) :
    4 * 10^s.length ≤ 9 * Nat.ofDigits 10 s + 4 ∧
    9 * Nat.ofDigits 10 s + 7 ≤ 7 * 10^s.length := by
  induction s with
  | nil => decide
  | cons d s ih =>
    have hd := h d (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, Nat.ofDigits_cons, pow_succ]
    omega

theorem above_two_thirds {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) :
    2 * 10^(Nat.digits 10 n).length ≤ 3*n := by
  let L := (Nat.digits 10 n).length
  let T := 10^L
  have ne : Nat.digits 10 n ≠ [] := fun h => by simpa [h] using hr.2.1
  have big : 10 ≤ T := Nat.pow_le_pow_right (by decide : 0<10) (show 1 ≤ L from List.length_pos_iff.mpr ne)
  have r := word_bounds _ hr.1
  rw [Nat.ofDigits_digits] at r
  change 4*T ≤ 9*n+4 ∧ 9*n+7 ≤ 7*T at r
  have ir : T ≤ 3*n := by omega
  have len : 2*L ≤ (Nat.digits 10 (n^2)).length := by
    by_contra! h
    have bound := Nat.pow_le_pow_right (by decide : 0<10)
      (show (Nat.digits 10 (n^2)).length+1 ≤ L+L by omega)
    rw [pow_succ,pow_add] at bound
    change 10^(Nat.digits 10 (n^2)).length*10 ≤ T*T at bound
    have size := Nat.lt_base_pow_length_digits (b:=10) (m:=n^2) (by decide)
    nlinarith only [Nat.mul_le_mul ir ir,bound,size]
  have sq := (word_bounds _ hs.1).1
  rw [Nat.ofDigits_digits] at sq
  have p := Nat.pow_le_pow_right (by decide : 0<10) len
  rw [two_mul,pow_add] at p
  change T*T ≤ _ at p
  by_contra! h
  have step : 3*n+1 ≤ 2*T := h
  nlinarith only [Nat.mul_le_mul step step,sq,p,big,ir]

theorem at_place {n k : ℕ} (h : 10^k ≤ n) : n / 10^k % 10 ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    have hn : n ≠ 0 := by simp at h; omega
    simp [Nat.digits_eq_cons_digits_div (b:=10) (by decide) hn]
  | succ k ih =>
    have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) h)
    have ksmall : 10^k ≤ n/10 :=
      (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_succ] using h)
    rw [Nat.digits_eq_cons_digits_div (b:=10) (by decide) hn]
    apply List.mem_cons_of_mem
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using ih ksmall

theorem units {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) :
    (n%10 = 4 ∨ n%10 = 6) ∧ 6 ∈ Nat.digits 10 (n^2) := by
  have small : 10 ≤ n := by
    by_contra! h
    interval_cases n <;> revert hr <;> unfold P1 <;> decide
  have hn : n^2 ≥ 10 := by nlinarith
  have a := hr.1 _ (at_place (k:=0) (by simpa using (by omega : 1 ≤ n)))
  have b := hs.1 _ (at_place (k:=0) (by simpa using (by omega : 1 ≤ n^2)))
  have c := hs.1 _ (at_place (k:=1) (by simpa using hn))
  simp at a b c
  have ht : n^2%100 = (n%100)^2%100 := Nat.pow_mod _ _ _
  have table : ∀ x : Fin 100, 4 ≤ x.val%10 → x.val%10 ≤ 7 →
      4 ≤ x.val^2%10 → x.val^2%10 ≤ 7 → 4 ≤ x.val^2/10%10 →
      (x.val%10=4 ∨ x.val%10=6) ∧ x.val^2%10=6 := by decide
  have m1 : n%100%10=n%10 := Nat.mod_mod_of_dvd _ (by decide)
  have m2 : (n%100)^2%10=n^2%10 := by
    rw [← Nat.mod_mod_of_dvd (n^2) (by decide : 10 ∣ 100),ht,Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
  have m3 : (n%100)^2/10%10=n^2/10%10 := by
    rw [← Nat.mod_mul_right_div_self ((n%100) ^ 2) 10 10, ← Nat.mod_mul_right_div_self (n^2) 10 10]
    change (n%100)^2%100/10 = n^2%100/10
    rw [ht]
  obtain ⟨four,six⟩ := table ⟨n%100,Nat.mod_lt _ (by decide)⟩
    (m1 ▸ a.1) (m1 ▸ a.2) (m2 ▸ b.1) (m2 ▸ b.2) (m3 ▸ c.1)
  refine ⟨by simpa only [m1] using four,?_⟩
  rw [m2] at six
  have hu : n^2%10 ∈ Nat.digits 10 (n^2) := by simpa using at_place (n:=n^2) (k:=0) (by simpa using (by omega : 1 ≤ n^2))
  rwa [six] at hu

theorem last_change (s : List ℕ) :
    s = List.replicate s.length 6 ∨
      ∃ t d k, s = t ++ d :: List.replicate k 6 ∧ d ≠ 6 := by
  induction s with
  | nil => exact Or.inl rfl
  | cons a s ih =>
    rcases ih with pure | ⟨t,d,k,ht,hd⟩
    · by_cases h : a = 6
      · left; simpa only [List.length_cons,List.replicate_succ,h] using congrArg (6 :: ·) pure
      · exact Or.inr ⟨[],a,s.length,by simp only [List.nil_append];rw [←pure],h⟩
    · exact Or.inr ⟨a::t,d,k,by simp [ht],hd⟩

theorem repunit_parameter (k : ℕ) : ∃ j, 10^k = 9*j+1 := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨j,h⟩ := ih
    exact ⟨10*j+1,by rw [pow_succ,h];ring⟩

theorem six_value (k : ℕ) : 3*Nat.ofDigits 10 (List.replicate k 6)+2=2*10^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ];omega



/-- At the place where the root first exceeds the repeating sixes of 2/3,
the square has the digit 5. The following digit cannot make the exceptional
two-digit block 60, since 0 is outside the alphabet. -/
theorem first_five {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) :
    ∃ t k, Nat.digits 10 n = t ++ 7 :: List.replicate k 6 ∧
      n^2 / 10^((Nat.digits 10 n).length+t.length) =
        10 * Nat.ofDigits 10 (List.replicate k 4) + 5 := by
  rcases last_change (Nat.digits 10 n) with pure | ⟨t,d,k,split,hd⟩
  · have h := hr.2.1
    rw [pure] at h
    simp at h
  let B := 10^t.length
  let T := 10^(Nat.digits 10 n).length
  let r := Nat.ofDigits 10 t
  let c := 3*n-2*T
  have pos : 0 < B := by dsimp [B];positivity
  have tpos : 0 < T := by dsimp [T];positivity
  have side := above_two_thirds hr hs
  have ce : 3*n=2*T+c := by dsimp [c,T];omega
  have ex : T = B*10*10^k := by
    dsimp [T,B];rw [split,List.length_append,List.length_cons,List.length_replicate,pow_add,pow_succ];ring
  have val : n = r + B*(d+10*Nat.ofDigits 10 (List.replicate k 6)) := by
    conv_lhs => rw [←Nat.ofDigits_digits 10 n,split,Nat.ofDigits_append,Nat.ofDigits_cons]
  have relation : c+20*B = 3*d*B+3*r := by
    have rep := congrArg (fun x => B*x) (six_value k)
    rw [ex] at ce
    nlinarith only [rep,ce,val]
  have rb := word_bounds t (fun a ha => hr.1 a (split ▸ List.mem_append_left _ ha))
  change 4*B ≤ 9*r+4 ∧ 9*r+7 ≤ 7*B at rb
  have dgood := hr.1 d (by rw [split];simp)
  have d7 : d=7 := by
    by_contra h
    have dle : d ≤ 5 := by omega
    nlinarith only [Nat.mul_le_mul_right B dle,rb.2,relation,Nat.zero_le c]
  subst d
  have nonempty : t ≠ [] := by
    intro emp
    rw [emp,List.nil_append] at split
    have hu := (units hr hs).1
    have mod7 : n%10=7 := by
      conv_lhs => rw [←Nat.ofDigits_digits 10 n,split,Nat.ofDigits_cons]
      simp
    omega
  have big : 10 ≤ B := Nat.pow_le_pow_right (by decide : 0<10) (show 1 ≤ t.length from List.length_pos_iff.mpr nonempty)
  have cl : 2*B ≤ c := by omega
  have cu : 3*c ≤ 10*B := by omega
  obtain ⟨j,pj⟩ := repunit_parameter k
  have coeff : 4*T = (360*j+40)*B := by rw [ex,pj];ring
  have scale : 10*B ≤ T := by rw [ex,Nat.mul_comm B 10];exact Nat.le_mul_of_pos_right _ (by positivity : 0<10^k)
  have low := Nat.mul_le_mul cl (show 4*T ≤ 4*T+c by omega)
  have high := Nat.mul_le_mul cu (show 3*(4*T+c) ≤ 13*T by omega)
  have expansion : 9*n^2=4*T*T+c*(4*T+c) := by
    calc 9*n^2=(3*n)^2 := by ring
         _ = _ := by rw [ce];ring
  have texp : ∃ m, (Nat.digits 10 n).length = m+1 := by
    rw [split,List.length_append,List.length_cons]
    exact ⟨t.length+(List.replicate k 6).length,by omega⟩
  obtain ⟨m,hm⟩ := texp
  let E := 10^(m+t.length)
  have epos : 0<E := by dsimp [E];positivity
  have shift : T*B = 10*E := by dsimp [T,B,E];rw [hm,pow_succ,pow_add];ring
  have center : 4*T*T = (360*j+40)*(10*E) := by
    rw [←shift,coeff];ring
  have e1 : 8*(10*E) ≤ c*(4*T+c) := by rw [←shift];nlinarith only [low]
  have e2 : 9*(c*(4*T+c)) ≤ 130*(10*E) := by rw [←shift];nlinarith only [high]
  have lh : (400*j+50)*E ≤ n^2 := by nlinarith only [expansion,center,e1,epos]
  have uh : n^2 < (400*j+61)*E := by nlinarith only [expansion,center,e2,epos]
  have lo := (Nat.le_div_iff_mul_le epos).2 lh
  have hi := (Nat.div_lt_iff_lt_mul epos).2 uh
  have ez : E ≤ n^2 := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) lh
  have z := hs.1 _ (at_place (k:=m+t.length) ez)
  change 4 ≤ n^2/E%10 ∧ n^2/E%10 ≤ 7 at z
  have digit : n^2 / E / 10 = 40*j+5 := by omega
  have fours : 9*Nat.ofDigits 10 (List.replicate k 4)+4=4*10^k := by
    clear * - k
    induction k with
    | zero => decide
    | succ k ih => rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ];omega
  have fv : Nat.ofDigits 10 (List.replicate k 4)=4*j := by omega
  refine ⟨t,k,split,?_⟩
  rw [fv,hm,show m+1+t.length=m+t.length+1 by omega,pow_succ 10 (m+t.length),←Nat.div_div_eq_div_mul]
  change n^2/E/10=_
  omega

theorem all_digits {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) :
    (Nat.digits 10 (n^2)).toFinset = {4,5,6,7} := by
  obtain ⟨t,k,_,h⟩ := first_five hr hs
  let i := (Nat.digits 10 n).length+t.length
  change n^2/10^i = _ at h
  have p : 0 < 10^i := by positivity
  have lo : 1 ≤ n^2/10^i := by omega
  have hp : 10^i ≤ n^2 := by simpa using (Nat.le_div_iff_mul_le p).mp lo
  have mem := at_place hp
  have five : 5 ∈ Nat.digits 10 (n^2) := by simpa [h] using mem
  ext d
  simp only [List.mem_toFinset,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hd;have b := hs.1 _ hd;omega
  · rintro (rfl|rfl|rfl|rfl)
    exacts [hs.2.1,five,(units hr hs).2,hs.2.2]



/-- The low ten columns force a 5 or 6 in the root, except for 74.
Only one residue survives at each positive depth through nine. -/
theorem short_suffix {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) :
    n = 74 ∨ ∃ i < 10, 10^i ≤ n ∧ (n/10^i%10=5 ∨ n/10^i%10=6) := by
  by_contra! fail
  let candidates : ℕ → List ℕ := fun k => Nat.rec [0] (fun j prev =>
    prev.flatMap (fun u => ([4,7].map (fun d => u+10^j*d)).filter
      (fun x => decide (4 ≤ x^2/10^j%10 ∧ x^2/10^j%10 ≤ 7)))) k
  have advance (j : ℕ) (hj : j < 10) (hp : 10^j ≤ n)
      (member : n%10^j ∈ candidates j) : n%10^(j+1) ∈ candidates (j+1) := by
    let M := 10^j
    have rootDigit := hr.1 _ (at_place hp)
    have exc := fail.2 j hj hp
    have options : n/M%10 ∈ ([4,7] : List ℕ) := by
      change n/10^j%10 ∈ _
      simp only [List.mem_cons]
      omega
    have nsq : n ≤ n^2 := Nat.le_self_pow (by decide) n
    have squareDigit := hs.1 _ (at_place (hp.trans nsq))
    have expand : n%(M*10)=n%M+M*(n/M%10) := Nat.mod_mul
    have sqMod : (n%(M*10))^2/M%10=n^2/M%10 := by
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
      exact congrArg (· / M) ((Nat.mod_modEq n (M*10)).pow 2)
    change n%(M*10) ∈ (candidates j).flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨n%M,member,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨n/M%10,options,expand.symm⟩,?_⟩⟩
    apply decide_eq_true
    change 4 ≤ (n%(M*10))^2/M%10 ∧ (n%(M*10))^2/M%10 ≤ 7
    rwa [sqMod]
  have path (i : ℕ) (bound : i ≤ 10) (size : ∀ j < i, 10^j ≤ n) :
      n%10^i ∈ candidates i := by
    induction i with
    | zero => simp [candidates];omega
    | succ i ih => exact advance i (by omega) (size i (by omega)) (ih (by omega) (fun j hj => size j (by omega)))
  have empty : candidates 10 = [] := by decide
  have small : n < 10^9 := by
    by_contra! large
    have h := path 10 le_rfl (fun j hj => (Nat.pow_le_pow_right (by decide) (by omega : j ≤ 9)).trans large)
    simp [empty] at h
  have choices : ∀ a ∈ (List.range 11).flatMap candidates, P1 a → P1 (a^2) → a=74 := by
    unfold P1;decide
  let L := (Nat.digits 10 n).length
  have l9 : L ≤ 9 := (Nat.digits_length_le_iff (by decide : 1<10) _).mpr small
  have size : ∀ j < L, 10^j ≤ n := by
    intro j h
    by_contra! bad
    exact (Nat.not_le_of_gt h) ((Nat.digits_length_le_iff (by decide : 1<10) _).mpr bad)
  have h := path L (by omega) size
  rw [Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (b:=10) (m:=n) (by decide))] at h
  exact fail.1 (choices n (List.mem_flatMap.mpr ⟨L,List.mem_range.mpr (by omega),h⟩) hr hs)

/-- All roots whose decimal alphabet is contained in {4,7}. -/
theorem two_root_digits {n : ℕ} (hr : P1 n) (hs : P1 (n^2))
    (h : ∀ d ∈ Nat.digits 10 n, d=4 ∨ d=7) : n=74 := by
  rcases short_suffix hr hs with done|⟨i,_,hi,e⟩
  · exact done
  · have v := h _ (at_place hi);omega

/-- A candidate beginning with 7 has a square beginning with 5. -/
def H1 : Prop := ∀ (n : ℕ) (t : List ℕ),
    Nat.digits 10 n = t ++ [7] → P1 n → P1 (n^2) →
    n^2 / 10^((Nat.digits 10 n).length+t.length) = 5 →
    (Nat.digits 10 (n^2)).toFinset = {4,5,6,7} →
    (∃ i < 10, 10^i ≤ n ∧ (n/10^i%10=5 ∨ n/10^i%10=6)) →
    n = 74476 ∨ n = 74474476

/-- A candidate beginning with k positive leading sixes has a matching
run of k fours in its square, followed by a five. -/
def H2 : Prop := ∀ (n k : ℕ) (t : List ℕ), 0 < k →
    Nat.digits 10 n = t ++ 7 :: List.replicate k 6 → P1 n → P1 (n^2) →
    n^2 / 10^((Nat.digits 10 n).length+t.length) =
      10 * Nat.ofDigits 10 (List.replicate k 4) + 5 →
    (Nat.digits 10 (n^2)).toFinset = {4,5,6,7} →
    (∃ i < 10, 10^i ≤ n ∧ (n/10^i%10=5 ∨ n/10^i%10=6)) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257534.main := by
  intro hseven hsix n
  constructor
  · rintro ⟨hr,hs⟩
    rcases short_suffix hr hs with rfl|tail
    · decide
    obtain ⟨t,k,split,leading⟩ := first_five hr hs
    have full := all_digits hr hs
    cases k with
    | zero =>
      obtain h|h := hseven n t (by simpa using split) hr hs (by simpa using leading) full tail
      all_goals rw [h];decide
    | succ k => exact (hsix n _ t (by omega) split hr hs leading full tail).elim
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl) <;> unfold P1 <;> decide

end OMA.R_oeis_a257534_R2
