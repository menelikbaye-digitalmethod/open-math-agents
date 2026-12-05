import OMAReductions.R_oeis_a396363_R1
import Mathlib

/-!
For sufficiently long suffixes the least binary/ternary witness is strictly
earlier than each possible exceptional witness if and only if Hohn's upper
bound holds. Transitivity would turn a tie inside the base-4 interval into a
binary/quaternary match, which is impossible. At its endpoint the low
binary and ternary digits already disagree. The arithmetic tests below
therefore work in both directions. The low-base and finite-witness lemmas
through length 100 are adapted from @NOELOO6, PR #128522.
-/
namespace OMA.R_oeis_a396363_R1_H2_R1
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
      simp at hx
    have yp : 0 < y := by
      apply Nat.pos_of_ne_zero
      intro hz
      subst y
      simp at hy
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

private def witnesses : List ℕ := [
  141048,
  551484,
  1065096,
  14369358,
  14369358,
  16495194,
  16495194,
  145799526,
  3120623748,
  4798998360,
  4798998360,
  36549049998,
  46535355966,
  662919512508,
  988496761674,
  988496761674,
  988496761674,
  24137244286770,
  24137244286770,
  26688254956950,
  1061103265910850,
  2685481116356262,
  9267684799858524,
  18602539105918932,
  18602539105918932,
  519471370437066252,
  656200472289267168,
  656200472289267168,
  1819897512992477172,
  10111954427995210302,
  18069028755380465688,
  18069028755380465688,
  38281545036919307556,
  329813598438369669888,
  329813598438369669888,
  3955950004671759464310,
  3955950004671759464310,
  29909714452859312025480,
  29909714452859312025480,
  275093072267110774583826,
  78406296331403769450190906068,
  78406296331403769450190906068,
  78406296331403769450190906068,
  3808428751477481108835840194838,
  3808428751477481108835840194838,
  3808428751477481108835840194838,
  3808428751477481108835840194838,
  236590026109865901699261574067640,
  236590026109865901699261574067640,
  34646568958575501801477879683466864,
  34646568958575501801477879683466864,
  34646568958575501801477879683466864,
  1475709600758012060150904175247544102,
  1475709600758012060150904175247544102,
  1475709600758012060150904175247544102,
  78942328065895596638043352736498413638,
  78942328065895596638043352736498413638,
  78942328065895596638043352736498413638,
  4701588112531229462068508641647797145696,
  4701588112531229462068508641647797145696,
  4701588112531229462068508641647797145696,
  241601145998622067352716546899839060848032,
  241601145998622067352716546899839060848032,
  241601145998622067352716546899839060848032,
  241601145998622067352716546899839060848032,
  241601145998622067352716546899839060848032,
  24222566914322531115650233514428903557976416,
  24222566914322531115650233514428903557976416,
  1115534478305018372164521513769063990295545176,
  1115534478305018372164521513769063990295545176,
  52187216385231097658694658054441740299820427476,
  52187216385231097658694658054441740299820427476,
  52187216385231097658694658054441740299820427476,
  9496394099123596417574543399693544558204635568738,
  9496394099123596417574543399693544558204635568738,
  9496394099123596417574543399693544558204635568738,
  9496394099123596417574543399693544558204635568738,
  297119925512321107700602137829949617017107772509826,
  297119925512321107700602137829949617017107772509826,
  297119925512321107700602137829949617017107772509826,
  22812191317563917183776830387660999050457323301846126,
  22812191317563917183776830387660999050457323301846126,
  1392398439751549384683210789236407265404245821379202170,
  1392398439751549384683210789236407265404245821379202170,
  1392398439751549384683210789236407265404245821379202170,
  87709048718252985693415426720494485581452355745551545864,
  87709048718252985693415426720494485581452355745551545864,
  1357141664697902302267833833332690350954205741316459724204,
  1357141664697902302267833833332690350954205741316459724204,
  1357141664697902302267833833332690350954205741316459724204,
  38828086026850421399483172752579854937307972751799429222976,
  1010078240586282490330588436295262786633583793351614062109580,
  3909061818510005726313975066049275418790209485243626143797660,
  3909061818510005726313975066049275418790209485243626143797660,
  3909061818510005726313975066049275418790209485243626143797660,
  3909061818510005726313975066049275418790209485243626143797660,
  70928499310835240287897294516599550963963837659676984654007976,
  4760630751685478219521109054639976080930321759693223193222661604,
  4760630751685478219521109054639976080930321759693223193222661604,
  17317414048205786077110970235915986985836669190722287010817794464,
  17317414048205786077110970235915986985836669190722287010817794464,
  424526311124873502211092782610291214840190683402614536524089328428,
  424526311124873502211092782610291214840190683402614536524089328428,
  424526311124873502211092782610291214840190683402614536524089328428,
  424526311124873502211092782610291214840190683402614536524089328428,
  208903022192996965839344699319507869430135489256980894443924136904596,
  208903022192996965839344699319507869430135489256980894443924136904596,
  208903022192996965839344699319507869430135489256980894443924136904596,
  208903022192996965839344699319507869430135489256980894443924136904596,
  208903022192996965839344699319507869430135489256980894443924136904596,
  208903022192996965839344699319507869430135489256980894443924136904596]


private def witnessAt (i : ℕ) : ℕ := witnesses[i]?.getD 0

private def isWitness (k n : ℕ) : Bool := decide (0 < n ∧ n < 4^(k-1) ∧
  k ≤ (Nat.digits 2 n).length ∧ k ≤ (Nat.digits 3 n).length ∧
  (Nat.digits 2 n).take k = (Nat.digits 3 n).take k)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem witnesses_checked :
    (List.range 111).all (fun i => isWitness (i+10) (witnessAt i)) = true := by decide

theorem short_witness (k : ℕ) (hlo : 10 ≤ k) (hhi : k ≤ 120) :
    ∃ m : ℕ, 0 < m ∧ m < 4^(k-1) ∧ SharesDigits m 2 3 k := by
  have h := List.all_eq_true.mp witnesses_checked (k-10) (List.mem_range.mpr (by omega))
  change isWitness (k-10+10) (witnessAt (k-10)) = true at h
  rw [Nat.sub_add_cancel hlo] at h
  obtain ⟨hp,hb,hu,hv,he⟩ := of_decide_eq_true (show decide _ = true from h)
  exact ⟨witnessAt (k-10),hp,hb,by decide,by decide,hu,hv,he⟩

theorem next_record_bound {n : ℕ} (hn : 65664 < n) (h : OtherBaseRecord n) :
    4^120 ≤ n := by
  obtain ⟨pos,u,v,k,share,other,_,earlier⟩ := h
  have seed : SharesDigits 65664 3 4 9 := by unfold SharesDigits; decide
  have hk := earlier 65664 (by decide) hn 3 4 9 seed
  have hu := share.1
  have huv := share.2.1
  have v4 : 4 ≤ v := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have bnd := size_bound pos.ne' share
  have four : 4^j ≤ n := (Nat.pow_le_pow_left v4 j).trans bnd
  by_cases big : 120 ≤ j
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


/-- Reinterpret the low binary digits of m as ternary digits. -/
theorem binary_witness_iff {k m : ℕ} (hk : 0<k) :
    SharesDigits m 2 3 k ↔ 3^(k-1) ≤ m ∧
    m % 3^k = Nat.ofDigits 3 ((Nat.digits 2 m).take k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  constructor
  · intro h
    exact ⟨(Nat.lt_digits_length_iff (by decide : 1<3) m).mp h.2.2.2.1,
      (Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide)).trans (congrArg _ h.2.2.2.2.symm)⟩
  · rintro ⟨lo,eq⟩
    have l3 : j < (Nat.digits 3 m).length := (Nat.lt_digits_length_iff (by decide : 1<3) m).mpr (by simpa using lo)
    have l2 := (Nat.lt_digits_length_iff (by decide : 1<2) m).mpr ((Nat.pow_le_pow_left (by decide : 2≤3) j).trans lo)
    refine ⟨by decide,by decide,l2,l3,?_⟩
    apply Nat.injOn_ofDigits (by decide : 1<3) (j+1)
    · refine ⟨by simp [List.length_take,Nat.min_eq_left l2],?_⟩
      exact fun d hd => (Nat.digits_lt_base (by decide : 1<2) (List.mem_of_mem_take hd)).trans (by decide)
    · exact ⟨by simp [List.length_take,Nat.min_eq_left l3],fun d hd => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd)⟩
    · exact eq.symm.trans (Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide))

private theorem word_match {w : List ℕ} {k : ℕ} (hk : 0<k) (len : w.length=k)
    (digits : ∀ x∈w, x<3) (lo : 4^(k-1) ≤ Nat.ofDigits 4 w)
    (eq : Nat.ofDigits 4 w % 3^k = Nat.ofDigits 3 w) : SharesDigits (Nat.ofDigits 4 w) 3 4 k := by
  let n := Nat.ofDigits 4 w
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have l4 := (Nat.lt_digits_length_iff (by decide : 1<4) n).mpr (by simpa using lo)
  have l3 := (Nat.lt_digits_length_iff (by decide : 1<3) n).mpr ((Nat.pow_le_pow_left (by decide : 3≤4) j).trans (by simpa using lo))
  have get (b : ℕ) (hb : 1<b) (l : j<(Nat.digits b n).length) (wd : ∀ d∈w,d<b)
      (e : n%b^(j+1)=Nat.ofDigits b w) : (Nat.digits b n).take (j+1)=w := by
    apply Nat.injOn_ofDigits hb (j+1)
    · exact ⟨by simp [List.length_take,Nat.min_eq_left l],fun d hd => Nat.digits_lt_base hb (List.mem_of_mem_take hd)⟩
    · exact ⟨len,wd⟩
    · exact (Nat.self_mod_pow_eq_ofDigits_take _ _ hb).symm.trans e
  have wd4 : ∀ d∈w,d<4 := fun d hd => (digits d hd).trans (by decide)
  have lt4 : n<4^(j+1) := by simpa only [n,len] using Nat.ofDigits_lt_base_pow_length (by decide : 1<4) wd4
  exact ⟨by decide,by decide,l3,l4,(get 3 (by decide) l3 digits eq).trans
    (get 4 (by decide) l4 wd4 (Nat.mod_eq_of_lt lt4)).symm⟩

/-- Any three-way match in bases 2, 3 and 4 forces the low base-4 digits to encode at most 1. -/
theorem no_three_way {k n : ℕ} (hk : 1≤k) (hn : 1<n) (upper : n<4^k)
    (a : SharesDigits n 2 3 k) (b : SharesDigits n 3 4 k) : False := by
  have merged : SharesDigits n 2 4 k := ⟨by decide,by decide,a.2.2.1,b.2.2.2.1,a.2.2.2.2.trans b.2.2.2.2⟩
  have h := two_four_residue hk merged
  rw [Nat.mod_eq_of_lt upper] at h
  omega

private theorem no_endpoint {k : ℕ} (hk : 0<k) (h : SharesDigits (4^k) 2 3 k) : False := by
  have z := sameSuffix_of_digits (by decide : 1<2) (by decide : 1<3) k _ _ h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have dig := digit_eq z 0 hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have e : 4^(j+1) ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow (j+1)
  change 4^(j+1)%3=1%3 at e
  simp only [pow_zero,Nat.div_one] at dig
  rw [pow_succ, Nat.mul_mod] at dig
  omega

private theorem length_bound {n u v l : ℕ} (h : SharesDigits n u v l) : l ≤ n := by
  exact h.2.2.1.trans ((Nat.digits_length_le_iff (show 1<u from h.1) n).mpr
    ((Nat.lt_two_pow_self (n:=n)).trans_le (Nat.pow_le_pow_left h.1 n)))

/-- Under the conjectured upper bound, the first integer reaching any sufficiently long
suffix length must reach it in bases 2 and 3. -/
private theorem first_is_binary (bound : OMA.R_oeis_a396363_R1.H2) {k n u v : ℕ}
    (hk : 101 ≤ k) (s : SharesDigits n u v k) : ∃ m : ℕ, m≤n ∧ SharesDigits m 2 3 k := by
  classical
  let Q := fun m => ∃ a b, SharesDigits m a b k
  have ex : ∃ m,Q m := ⟨n,u,v,s⟩
  let m := Nat.find ex
  obtain ⟨a,b,hs⟩ := Nat.find_spec ex
  change SharesDigits m a b k at hs
  let P := fun l => ∃ a b, SharesDigits m a b l
  let t := Nat.findGreatest P m
  have tmax {l a b : ℕ} (z : SharesDigits m a b l) : l≤t :=
    Nat.le_findGreatest (length_bound z) (show P l from ⟨a,b,z⟩)
  have kt := tmax hs
  obtain ⟨u',v',top⟩ := Nat.findGreatest_spec (P:=P) (length_bound hs) (show P k from ⟨a,b,hs⟩)
  change SharesDigits m u' v' t at top
  have big : 65664< m := by
    have l := hs.2.2.2.1
    have vb : 2≤b := by have:=hs.1;have:=hs.2.1;omega
    have pow := (Nat.lt_digits_length_iff (by omega : 1<b) m).mp (show 17 < (Nat.digits b m).length by omega)
    have lo := (Nat.pow_le_pow_left vb 17).trans pow
    omega
  have good : u'=2 ∧ v'=3 := by
    by_contra! wrong
    have recd : OtherBaseRecord m := by
      refine ⟨by omega,u',v',t,top,by omega,fun a b l h => tmax h,?_⟩
      intro y _ prior a b l z
      by_contra! too
      have qy : Q y := ⟨a,b,shorten z (kt.trans too)⟩
      exact (Nat.not_lt_of_ge (Nat.find_min' ex qy)) prior
    exact (Nat.not_lt_of_ge (bound m recd)) big
  obtain ⟨rfl,rfl⟩ := good
  exact ⟨m,Nat.find_min' ex (show Q n from ⟨u,v,s⟩),shorten top kt⟩

private lemma digit_mass (s : List ℕ) (hw : ∀ x∈s, x≤1) :
    3*Nat.ofDigits 4 s < 4^s.length := by
  induction s with
  | nil => decide
  | cons d s ih =>
    have hd := hw d (by simp)
    have h := ih (fun x hx => hw x (by simp [hx]))
    simp only [Nat.ofDigits_cons,List.length_cons,pow_succ]
    omega

private lemma half_preserves_length (s : List ℕ) (hw : ∀ x∈s, x≤1)
    (h : 4^(s.length-1) ≤ 2*Nat.ofDigits 4 s) : 4^(s.length-1) ≤ Nat.ofDigits 4 s := by
  induction s using List.reverseRecOn with
  | nil => simp at h
  | append_singleton s d ih =>
    have mass := digit_mass s (fun x hx => hw x (by simp [hx]))
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,Nat.ofDigits_append,Nat.ofDigits_singleton] at *
    by_cases z : d=0
    · simp [z] at h; omega
    · have := Nat.mul_le_mul_left (4^s.length) (show 1≤d by omega)
      omega

/-- A smallest ternary/quaternary challenger ends in zero and contains the digit one.
Clearing the units digit preserves the congruence. If all remaining digits are even,
divide both words by two, which is invertible modulo 3^k. -/
private lemma primitive_word {k : ℕ} (hk : 2 ≤ k) (w : List ℕ) (len : w.length=k)
    (hw : ∀ x∈w, x<3) (lo : 4^(k-1)≤Nat.ofDigits 4 w)
    (eq : Nat.ofDigits 4 w ≡ Nat.ofDigits 3 w [MOD 3^k]) :
    ∃ s : List ℕ, s.length=k ∧ (∀ x∈s,x<3) ∧ s.head?=some 0 ∧ 1∈s ∧
      4^(k-1)≤Nat.ofDigits 4 s ∧ Nat.ofDigits 4 s ≤ Nat.ofDigits 4 w ∧
      Nat.ofDigits 4 s ≡ Nat.ofDigits 3 s [MOD 3^k] := by
  cases w with
  | nil => simp at len; omega
  | cons d t =>
    let w := 0::t
    have dig : ∀ x∈w,x<3 := by simpa [w] using (show 0<3 ∧ ∀ x∈t,x<3 from ⟨by decide,fun x hx => hw x (by simp [hx])⟩)
    have hlen : w.length=k := len
    have hd := hw d (by simp)
    have four : 4 ∣ (4:ℕ)^(k-1) := dvd_pow_self _ (by omega)
    obtain ⟨q,hq⟩ := four
    have low : 4^(k-1)≤Nat.ofDigits 4 w := by simp only [w,Nat.ofDigits_cons,zero_add] at *; omega
    have le : Nat.ofDigits 4 w ≤ Nat.ofDigits 4 (d::t) := by simp [w,Nat.ofDigits_cons]
    have con : Nat.ofDigits 4 w ≡ Nat.ofDigits 3 w [MOD 3^k] := by
      simpa [w,Nat.ofDigits_cons] using Nat.ModEq.add_left_cancel' d eq
    by_cases one : 1∈w
    · exact ⟨w,hlen,dig,rfl,one,low,le,con⟩
    let s := w.map (·/2)
    have ds : ∀ x∈s,x≤1 := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have := dig y hy; omega
    have back : s.map (2*·)=w := by
      simp only [s,List.map_map]
      exact List.map_congr_left (fun y hy => by have := dig y hy;have : y≠1 := fun z=>one (z ▸ hy);change 2*(y/2)=y;omega) |>.trans (List.map_id w)
    have double (b : ℕ) : 2*Nat.ofDigits b s=Nat.ofDigits b w := by rw [Nat.mul_ofDigits,back]
    have sl : s.length=k := by simpa [s] using hlen
    have slow : 4^(k-1)≤Nat.ofDigits 4 s := by
      rw [←sl];apply half_preserves_length s ds; simpa only [sl,double] using low
    have sone : 1∈s := by
      by_contra nh
      have h0 : ∀ x∈s,x=0 := fun x hx => by have:=ds x hx;have : x≠1 := fun z=>nh (z ▸ hx);omega
      have zero (a : List ℕ) (h : ∀ x∈a,x=0) : Nat.ofDigits 4 a=0 := by
        induction a with
        | nil => rfl
        | cons x a ih => simp [Nat.ofDigits_cons,h x (by simp),ih (fun z hz=>h z (by simp [hz]))]
      have := zero s h0
      have : 0<4^(k-1) := by positivity
      omega
    have cg : 2*Nat.ofDigits 4 s ≡ 2*Nat.ofDigits 3 s [MOD 3^k] := by simpa only [double] using con
    exact ⟨s,sl,fun x hx=>(ds x hx).trans_lt (by decide),rfl,sone,slow,
      by have:=double 4; omega, Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_left k) cg⟩

/-- An endpoint is beaten by an explicit binary/ternary word. -/
def H1 : Prop := ∀ k : ℕ, 121 ≤ k → ∃ m : ℕ, 3^(k-1) ≤ m ∧ m < 4^k ∧
    m % 3^k = Nat.ofDigits 3 ((Nat.digits 2 m).take k)

/-- Each base-four word with trits as digits that passes the modular test has an earlier binary/ternary witness. -/
def H2 : Prop := ∀ k : ℕ, 121 ≤ k → ∀ w : List ℕ, w.length = k → (∀ d∈w, d<3) → w.head? = some 0 → 1∈w →
    4^(k-1) ≤ Nat.ofDigits 4 w → Nat.ofDigits 4 w % 3^k = Nat.ofDigits 3 w →
    ∃ m : ℕ, 3^(k-1) ≤ m ∧ m < Nat.ofDigits 4 w ∧
    m % 3^k = Nat.ofDigits 3 ((Nat.digits 2 m).take k)

theorem necessary (bound : OMA.R_oeis_a396363_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro k hk
    obtain ⟨m,le,match'⟩ := first_is_binary bound (by omega) (zeros k)
    have strict : m < 4^k := by
      rcases le.lt_or_eq with h|rfl
      · exact h
      · exact (no_endpoint (by omega) match').elim
    obtain ⟨size,eq⟩ := (binary_witness_iff (by omega)).mp match'
    exact ⟨m,size,strict,eq⟩
  · intro k hk w len digits _ _ lo eq
    let n := Nat.ofDigits 4 w
    have match' := word_match (by omega) len digits lo eq
    have hi : n<4^k := by
      simpa only [n,len] using Nat.ofDigits_lt_base_pow_length (by decide : 1<4)
        (fun x hx => (digits x hx).trans (by decide : 3<4))
    obtain ⟨m,le,good⟩ := first_is_binary bound (by omega) match'
    have strict : m<n := by
      rcases le.lt_or_eq with h|e
      · exact h
      · have h2 : 1<n := by
          have h := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤k-1 by omega)
          change 4^(k-1)≤n at lo
          omega
        exact (no_three_way (by omega) h2 hi (show SharesDigits n 2 3 k by simpa only [e,n] using good) match').elim
    obtain ⟨size,eq⟩ := (binary_witness_iff (by omega)).mp good
    exact ⟨m,size,strict,eq⟩

theorem main : H1 → H2 → OMA.R_oeis_a396363_R1.H2 := by
  intro endpoint inside n record
  by_contra! later
  obtain ⟨pos,u,v,k,share,other,_,earlier⟩ := record
  have upper : n ≤ 4^k := by
    by_contra! x
    exact (Nat.lt_irrefl k) (earlier (4^k) (by positivity) x 2 4 k (zeros k))
  have lower : v^(k-1) ≤ n := by
    rcases k with _|j
    · simpa using (show 1 ≤ n by omega)
    · simpa using size_bound pos.ne' share
  have four : 4≤v := by have:=share.1;have:=share.2.1;omega
  have low4 := (Nat.pow_le_pow_left four (k-1)).trans lower
  have len : 121 ≤ k := by
    by_contra! small
    have seed : SharesDigits 65664 3 4 9 := by unfold SharesDigits;decide
    have ten := earlier 65664 (by decide) later 3 4 9 seed
    obtain ⟨m,hp,mb,ms⟩ := short_witness k (by omega) (by omega)
    exact (Nat.lt_irrefl k) (earlier m hp (mb.trans_le low4) 2 3 k ms)
  have v4 : v=4 := by
    by_contra hv
    have v5 : 5≤v := by omega
    have w : 4^k<5^(k-1) := by
      convert four_below_five (k-8) using 1 <;> congr 1 <;> omega
    have p := Nat.pow_le_pow_left v5 (k-1)
    omega
  subst v
  have finish {m : ℕ} (size : 3^(k-1) ≤ m) (before : m<n)
      (eq : m%3^k=Nat.ofDigits 3 ((Nat.digits 2 m).take k)) : False := by
    have mp : 0< m := (by positivity : 0<3^(k-1)).trans_le size
    exact (Nat.lt_irrefl k) (earlier m mp before 2 3 k ((binary_witness_iff (by omega)).mpr ⟨size,eq⟩))
  rcases upper.lt_or_eq with lt|eq
  · have hu : u=2 ∨ u=3 := by have:=share.1;have:=share.2.1;omega
    rcases hu with rfl|rfl
    · have rem := two_four_residue (by omega) share
      rw [Nat.mod_eq_of_lt lt] at rem
      omega
    · let w := Nat.digits 4 n
      have len4 : w.length=k := Nat.le_antisymm ((Nat.digits_length_le_iff (by decide : 1<4) n).mpr lt) share.2.2.2.1
      have taken : (Nat.digits 4 n).take k=w := by simp [w,←len4]
      have read4 : Nat.ofDigits 4 w=n := Nat.ofDigits_digits _ _
      have e : (Nat.digits 3 n).take k=w := share.2.2.2.2.trans taken
      have small : ∀ x∈w,x<3 := by
        intro x hx
        exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take (e.symm ▸ hx))
      have congruence : n%3^k=Nat.ofDigits 3 w := (Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide)).trans (congrArg _ e)
      have modw : Nat.ofDigits 4 w ≡ Nat.ofDigits 3 w [MOD 3^k] := by
        change Nat.ofDigits 4 w % 3^k = Nat.ofDigits 3 w % 3^k
        rw [read4,congruence,Nat.mod_eq_of_lt (by simpa only [len4] using Nat.ofDigits_lt_base_pow_length (by decide : 1<3) small)]
      obtain ⟨s,sl,sd,head,one,low,le,con⟩ := primitive_word (by omega) w len4 small (read4 ▸ low4) modw
      have s3 : Nat.ofDigits 3 s < 3^k := by simpa only [sl] using Nat.ofDigits_lt_base_pow_length (by decide : 1<3) sd
      change Nat.ofDigits 4 s % 3^k = Nat.ofDigits 3 s % 3^k at con
      rw [Nat.mod_eq_of_lt s3] at con
      obtain ⟨m,size,before,eq⟩ := inside k len s sl sd head one low con
      exact finish size (before.trans_le (le.trans read4.le)) eq
  · obtain ⟨m,size,before,h⟩ := endpoint k len
    exact finish size (before.trans_le eq.ge) h

/-- The two arithmetic tests are necessary as well as sufficient. -/
theorem comparison_iff : OMA.R_oeis_a396363_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary,fun h => main h.1 h.2⟩

end OMA.R_oeis_a396363_R1_H2_R1
