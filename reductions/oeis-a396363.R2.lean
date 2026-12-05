import OMAStatements.S_oeis_a396363

namespace CommonSuffix396363

open OMA.S_oeis_a396363

/-- Equality of the low k digits, allowing leading zeroes during the computation. -/
private def sameSuffix (u v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, x, y => (x%u == y%v) && sameSuffix u v k (x/u) (y/v)

private theorem sameSuffix_of_digits {u v : ℕ} (hu : 1 < u) (hv : 1 < v) (k x y : ℕ)
    (hx : k ≤ (Nat.digits u x).length) (hy : k ≤ (Nat.digits v y).length)
    (h : (Nat.digits u x).take k = (Nat.digits v y).take k) : sameSuffix u v k x y = true := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    have xp : 0 < x := by
      apply Nat.pos_of_ne_zero
      intro hz
      subst x
      simpa using hx
    have yp : 0 < y := by
      apply Nat.pos_of_ne_zero
      intro hz
      subst y
      simpa using hy
    rw [Nat.digits_def' hu xp] at hx h
    rw [Nat.digits_def' hv yp] at hy h
    simp only [List.take_succ_cons, List.cons.injEq] at h
    simp only [List.length_cons, Nat.succ_le_succ_iff] at hx hy
    simp [sameSuffix, h.1, ih _ _ hx hy h.2]

private theorem shorten {n u v k j : ℕ} (h : SharesDigits n u v k) (hj : j ≤ k) :
    SharesDigits n u v j := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨h1,h2,hj.trans h3,hj.trans h4,?_⟩
  simpa only [List.take_take, Nat.min_eq_left hj] using congrArg (List.take j) h5

private theorem size_bound {n u v k : ℕ} (hn : n ≠ 0) (h : SharesDigits n u v (k+1)) :
    v^k ≤ n := by
  obtain ⟨hu, huv, _, len, _⟩ := h
  have p := Nat.base_pow_length_digits_le v n (by omega) hn
  have q : v^(k+1) ≤ v^(Nat.digits v n).length := Nat.pow_le_pow_right (by omega) len
  rw [pow_succ, Nat.mul_comm] at q
  exact Nat.le_of_mul_le_mul_left (q.trans p) (by omega)

private def passes (m : ℕ) : Bool :=
  decide (m ≥ 65664) ||
    ((decide (m < 6561) || !(sameSuffix 2 3 9 m m)) &&
     (decide (m < 65536) || (!(sameSuffix 2 4 9 m m) && !(sameSuffix 3 4 9 m m))))

private def block (b : ℕ) : Bool := (List.range 256).all (fun i => passes (256*b+i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem groups (g : Fin 17) :
    (List.range 16).all (fun j => block (16*g.val+j)) = true := by
  fin_cases g <;> decide

private theorem passes_all (m : ℕ) (hm : m < 65664) : passes m = true := by
  have a := List.all_eq_true.mp (groups ⟨m/4096,by omega⟩) (m/256%16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change block (16*(m/4096)+m/256%16)=true at a
  rw [show 16*(m/4096)+m/256%16=m/256 by omega] at a
  have b := List.all_eq_true.mp a (m%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change passes (256*(m/256)+m%256) = true at b
  rwa [show 256*(m/256)+m%256=m by omega] at b

theorem exceptional_record : OtherBaseRecord 65664 := by
  have witness : SharesDigits 65664 3 4 9 := by unfold SharesDigits; decide
  refine ⟨by decide,3,4,9,witness,Or.inl (by decide),?_,?_⟩
  · intro u v l h
    by_contra! hbad
    have s := shorten h (show 10 ≤ l by omega)
    have bound := size_bound (by decide : 65664 ≠ 0) s
    have hv : v < 4 := by
      by_contra! h4
      have w := Nat.pow_le_pow_left h4 9
      omega
    obtain ⟨hu,huv,_,_,w⟩ := s
    have U : u=2 := by omega
    have V : v=3 := by omega
    subst u; subst v
    exact (by decide : (Nat.digits 2 65664).take 10 ≠ (Nat.digits 3 65664).take 10) w
  · intro m hm hm' u v l h
    by_contra! hbad
    have s := shorten h (show 9 ≤ l by omega)
    have bound := size_bound (by omega : m ≠ 0) s
    have hv : v < 5 := by
      by_contra! h5
      have w := Nat.pow_le_pow_left h5 8
      omega
    obtain ⟨hu,huv,lu,lv,eq⟩ := s
    have b := sameSuffix_of_digits (by omega : 1<u) (by omega : 1<v) 9 m m lu lv eq
    have z := passes_all m hm'
    have H : (u=2 ∧ v=3) ∨ (u=2 ∧ v=4) ∨ (u=3 ∧ v=4) := by omega
    rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num at bound
    all_goals simp [passes, b, show ¬m≥65664 by omega, show ¬m<6561 by omega] at z
    all_goals omega

private def witnesses : List ℕ := [
  141048, 551484, 1065096,
  14369358, 14369358, 16495194,
  16495194, 145799526, 3120623748,
  4798998360, 4798998360, 36549049998,
  46535355966, 662919512508, 988496761674,
  988496761674, 988496761674, 24137244286770,
  24137244286770, 26688254956950, 1061103265910850,
  2685481116356262, 9267684799858524, 18602539105918932,
  18602539105918932, 519471370437066252, 656200472289267168,
  656200472289267168, 1819897512992477172, 10111954427995210302,
  18069028755380465688, 18069028755380465688, 38281545036919307556,
  329813598438369669888, 329813598438369669888, 3955950004671759464310,
  3955950004671759464310, 29909714452859312025480, 29909714452859312025480,
  275093072267110774583826, 78406296331403769450190906068, 78406296331403769450190906068,
  78406296331403769450190906068, 3808428751477481108835840194838, 3808428751477481108835840194838,
  3808428751477481108835840194838, 3808428751477481108835840194838, 236590026109865901699261574067640,
  236590026109865901699261574067640, 34646568958575501801477879683466864, 34646568958575501801477879683466864,
  34646568958575501801477879683466864, 1475709600758012060150904175247544102, 1475709600758012060150904175247544102,
  1475709600758012060150904175247544102, 78942328065895596638043352736498413638, 78942328065895596638043352736498413638,
  78942328065895596638043352736498413638, 4701588112531229462068508641647797145696, 4701588112531229462068508641647797145696,
  4701588112531229462068508641647797145696, 241601145998622067352716546899839060848032, 241601145998622067352716546899839060848032,
  241601145998622067352716546899839060848032, 241601145998622067352716546899839060848032, 241601145998622067352716546899839060848032,
  24222566914322531115650233514428903557976416, 24222566914322531115650233514428903557976416, 1115534478305018372164521513769063990295545176,
  1115534478305018372164521513769063990295545176, 52187216385231097658694658054441740299820427476, 52187216385231097658694658054441740299820427476,
  52187216385231097658694658054441740299820427476, 9496394099123596417574543399693544558204635568738, 9496394099123596417574543399693544558204635568738,
  9496394099123596417574543399693544558204635568738, 9496394099123596417574543399693544558204635568738, 297119925512321107700602137829949617017107772509826,
  297119925512321107700602137829949617017107772509826, 297119925512321107700602137829949617017107772509826, 22812191317563917183776830387660999050457323301846126,
  22812191317563917183776830387660999050457323301846126, 1392398439751549384683210789236407265404245821379202170, 1392398439751549384683210789236407265404245821379202170,
  1392398439751549384683210789236407265404245821379202170, 87709048718252985693415426720494485581452355745551545864, 87709048718252985693415426720494485581452355745551545864,
  1357141664697902302267833833332690350954205741316459724204, 1357141664697902302267833833332690350954205741316459724204, 1357141664697902302267833833332690350954205741316459724204,
  38828086026850421399483172752579854937307972751799429222976]


private def witnessAt (i : ℕ) : ℕ := witnesses[i]?.getD 0

private def isWitness (k n : ℕ) : Bool := decide (0 < n ∧ n < 4^(k-1) ∧
  k ≤ (Nat.digits 2 n).length ∧ k ≤ (Nat.digits 3 n).length ∧
  (Nat.digits 2 n).take k = (Nat.digits 3 n).take k)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem witnesses_checked :
    (List.range 91).all (fun i => isWitness (i+10) (witnessAt i)) = true := by decide

theorem short_witness (k : ℕ) (hlo : 10 ≤ k) (hhi : k ≤ 100) :
    ∃ m : ℕ, 0 < m ∧ m < 4^(k-1) ∧ SharesDigits m 2 3 k := by
  have h := List.all_eq_true.mp witnesses_checked (k-10) (List.mem_range.mpr (by omega))
  change isWitness (k-10+10) (witnessAt (k-10)) = true at h
  rw [Nat.sub_add_cancel hlo] at h
  obtain ⟨hp,hb,hu,hv,he⟩ := of_decide_eq_true (show decide _ = true from h)
  exact ⟨witnessAt (k-10),hp,hb,by decide,by decide,hu,hv,he⟩

theorem next_record_bound {n : ℕ} (hn : 65664 < n) (h : OtherBaseRecord n) :
    4^100 ≤ n := by
  obtain ⟨pos,u,v,k,share,other,_,earlier⟩ := h
  have seed : SharesDigits 65664 3 4 9 := by unfold SharesDigits; decide
  have hk := earlier 65664 (by decide) hn 3 4 9 seed
  have hu := share.1
  have huv := share.2.1
  have v4 : 4 ≤ v := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have bnd := size_bound pos.ne' share
  have four : 4^j ≤ n := (Nat.pow_le_pow_left v4 j).trans bnd
  by_cases big : 100 ≤ j
  · exact (Nat.pow_le_pow_right (by decide : 0 < 4) big).trans four
  · obtain ⟨m,mp,mlo,ms⟩ := short_witness (j+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at mlo
    exact False.elim ((Nat.lt_irrefl _) (earlier m mp (mlo.trans_le four) 2 3 (j+1) ms))

private theorem zeros (k : ℕ) : SharesDigits (4^k) 2 4 k := by
  have h2 : Nat.digits 2 (4^k) = List.replicate k 0 ++ Nat.digits 2 (2^k) := by
    simpa only [←mul_pow, show (2:ℕ)*2=4 by decide] using Nat.digits_base_pow_mul (b:=2) (k:=k) (m:=2^k)
      (by decide) (by positivity)
  have h4 : Nat.digits 4 (4^k) = List.replicate k 0 ++ Nat.digits 4 1 := by
    simpa using Nat.digits_base_pow_mul (b:=4) (k:=k) (m:=1) (by decide) (by decide)
  unfold SharesDigits
  rw [h2,h4]
  simp

private theorem four_below_five (r : ℕ) : 4^(r+8) < 5^(r+7) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r+1+8=r+8+1 by omega,show r+1+7=r+7+1 by omega,pow_succ 4 (r+8),pow_succ 5 (r+7)]
    omega

private theorem digit_eq {u v k x y : ℕ} (h : sameSuffix u v k x y=true)
    (i : ℕ) (hi : i<k) : x/u^i%u = y/v^i%v := by
  induction i generalizing k x y with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simp only [sameSuffix, Bool.and_eq_true, beq_iff_eq] at h
    simpa using h.1
  | succ i ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simp only [sameSuffix, Bool.and_eq_true, beq_iff_eq] at h
    have h' : sameSuffix u v k (x/u) (y/v)=true := h.2
    simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm u, Nat.mul_comm v]
      using ih h' (by omega)

private theorem two_four_residue {n k : ℕ} (hk : 1 ≤ k) (h : SharesDigits n 2 4 k) :
    n % 4^k = n%2 := by
  obtain ⟨_,_,lu,lv,eq⟩ := h
  have ds := sameSuffix_of_digits (by decide : 1<2) (by decide : 1<4) k n n lu lv eq
  have dig := digit_eq ds
  have allj (j : ℕ) (jpos : 1 ≤ j) (jk : j≤k) : n%4^j = n%2 := by
    induction j, jpos using Nat.le_induction with
    | base => simpa using (dig 0 (by omega)).symm
    | succ j hj ih =>
      have prior := ih (by omega)
      have ge : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hj
      have d : 2^j*2 ∣ 4^j := by
        change 2^j*2 ∣ (2^2)^j
        rw [←pow_succ, ←pow_mul]
        exact pow_dvd_pow 2 (by omega)
      have sub : n%(2^j*2) = n%2 := by
        rw [←Nat.mod_mod_of_dvd n d,prior]
        exact Nat.mod_eq_of_lt (by have := Nat.mod_lt n (by decide : 0<2); omega)
      have u0 : n/2^j%2=0 := by
        rw [←Nat.mod_mul_right_div_self, sub]
        exact Nat.div_eq_of_lt (by have := Nat.mod_lt n (by decide : 0<2); omega)
      have v0 : n/4^j%4=0 := (dig j (by omega)).symm.trans u0
      have decomp := Nat.mod_add_div (n%(4^j*4)) (4^j)
      rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,v0,mul_zero,add_zero] at decomp
      rwa [pow_succ,←decomp]
  exact allj k hk le_rfl

end CommonSuffix396363

namespace OMA.R_oeis_a396363_R2

open OMA.S_oeis_a396363

/-- An earlier match rules out the unique possible endpoint of each interval. -/
def H1 : Prop := ∀ k : ℕ, 101 ≤ k →
  ∃ m b c : ℕ, 0 < m ∧ m < 4^k ∧ SharesDigits m b c k

/-- Inside each interval, only a ternary/quaternary match can set an exceptional record. -/
def H2 : Prop := ∀ k n : ℕ, 101 ≤ k → 4^(k-1) ≤ n → n < 4^k → SharesDigits n 3 4 k →
  ∃ m b c : ℕ, 0 < m ∧ m < n ∧ SharesDigits m b c k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396363.main := by
  intro endpoint inside
  refine ⟨CommonSuffix396363.exceptional_record,?_⟩
  intro n record
  by_contra! later
  have large := CommonSuffix396363.next_record_bound later record
  obtain ⟨pos,u,v,k,share,other,_,earlier⟩ := record
  have upper : n ≤ 4^k := by
    by_contra! x
    exact (Nat.lt_irrefl k) (earlier (4^k) (by positivity) x 2 4 k (CommonSuffix396363.zeros k))
  have len : 101 ≤ k := by
    by_contra! small
    have seed : SharesDigits 65664 3 4 9 := by unfold SharesDigits; decide
    have ten := earlier 65664 (by decide) later 3 4 9 seed
    obtain ⟨m,hp,mb,ms⟩ := CommonSuffix396363.short_witness k (by omega) (by omega)
    have p : 4^(k-1) ≤ 4^100 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.lt_irrefl k) (earlier m hp (mb.trans_le (p.trans large)) 2 3 k ms)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have lower : v^(k-1) ≤ n := by
    subst k;simpa using CommonSuffix396363.size_bound pos.ne' share
  have v4 : v=4 := by
    obtain ⟨hu,huv,_,_,_⟩ := share
    by_contra hv
    have v5 : 5≤v := by omega
    have w : 4^k<5^(k-1) := by
      convert CommonSuffix396363.four_below_five (k-8) using 1 <;> congr 1 <;> omega
    have p := Nat.pow_le_pow_left v5 (k-1)
    omega
  subst v
  obtain ⟨m,b,c,mp,before,ms⟩ : ∃ m b c : ℕ, 0 < m ∧ m < n ∧ SharesDigits m b c k := by
    rcases upper.lt_or_eq with lt|eq
    · have hu : u=2 ∨ u=3 := by have:=share.1;have:=share.2.1;omega
      rcases hu with rfl|rfl
      · have rem := CommonSuffix396363.two_four_residue (by omega) share
        rw [Nat.mod_eq_of_lt lt] at rem
        have w := Nat.mod_lt n (by decide : 0<2)
        omega
      · exact inside k n len lower lt share
    · rw [eq];exact endpoint k len
  exact (Nat.lt_irrefl k) (earlier m mp before b c k ms)

end OMA.R_oeis_a396363_R2
