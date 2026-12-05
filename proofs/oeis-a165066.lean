import OMAStatements.S_oeis_a165066
import Mathlib

namespace BaseSixKaprekar

abbrev Pair := ℕ × ℕ
def gap (p : Pair) := p.2 - p.1

/-- Lower endpoints in ascending order, then the center, then the upper endpoints in reverse. -/
def packed : List Pair → ℕ → ℕ → List ℕ
  | [], c, z => List.replicate z c
  | (i,j)::ps,c,z => i :: (packed ps c z ++ [j])

/-- The uncorrected output has a uniform column rule. One correction at each borrow
boundary yields the ordinary fixed-width difference. -/
def plain : List Pair → ℕ → List ℕ
  | [],z => List.replicate z 5
  | p::ps,z => (5-gap p) :: (plain ps z ++ [gap p])

@[simp] theorem packedLength (ps : List Pair) (c z : ℕ) :
    (packed ps c z).length = 2*ps.length + z := by
  induction ps with
  | nil => simp [packed]
  | cons p ps ih => obtain ⟨i,j⟩ := p; simp [packed,ih]; omega

@[simp] theorem plainLength (ps : List Pair) (z : ℕ) :
    (plain ps z).length = 2*ps.length + z := by
  induction ps with
  | nil => simp [plain]
  | cons p ps ih => simp [plain,ih]; omega

def val (w : List ℕ) : ℤ := (Nat.ofDigits (6:ℕ) w : ℕ)

theorem valBookend (a b : ℕ) (w : List ℕ) :
    val (a :: (w++[b])) = a + 6*val w + 6^(w.length+1)*(b : ℤ) := by
  simp only [val,Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_nil,Nat.cast_zero,Nat.cast_add,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  ring

theorem valFives (z : ℕ) : val (List.replicate z 5) = 6^z-1 := by
  induction z with
  | zero => simp [val]
  | succ z ih =>
    rw [List.replicate_succ]
    change ((5+6*Nat.ofDigits 6 (List.replicate z 5) : ℕ):ℤ)=_
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change 5+6*val (List.replicate z 5)=_
    rw [ih,pow_succ];ring

theorem sortedDifference (ps : List Pair) (c z : ℕ)
    (hp : ∀ p ∈ ps, p.1 ≤ p.2 ∧ p.2-p.1 ≤ 5) :
    val (packed ps c z) - val (packed ps c z).reverse =
      val (plain ps z) + 1 - 6^(ps.length+z) := by
  induction ps with
  | nil => simp [packed,plain,valFives]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have h := hp (a,b) (by simp)
    have I := ih (fun q hq => hp q (by simp [hq]))
    have hg : (gap (a,b) : ℤ) = (b:ℤ)-a := by
      unfold gap
      rw [Nat.cast_sub h.1]
    have hc : ((5-gap (a,b) : ℕ):ℤ) = 5-((b:ℤ)-a) := by
      rw [Nat.cast_sub (show gap (a,b) ≤ 5 from h.2),hg];norm_num
    have er : (a :: (packed ps c z ++ [b])).reverse = b :: ((packed ps c z).reverse ++ [a]) := by simp
    simp only [packed,plain]
    rw [er,valBookend,valBookend,valBookend,List.length_reverse,packedLength,plainLength,List.length_cons]
    rw [hc,hg,Nat.succ_add]
    simp only [pow_succ]
    linear_combination 6*I

end BaseSixKaprekar

namespace BaseSixKaprekar

inductive Nested : ℕ → ℕ → List Pair → ℕ → Prop
  | nil {lo hi c : ℕ} : lo ≤ c → c ≤ hi → Nested lo hi [] c
  | cons {lo hi a b c : ℕ} {ps : List Pair} :
    lo ≤ a → a < b → b ≤ hi → Nested a b ps c → Nested lo hi ((a,b)::ps) c

theorem sortedPacked {w : List ℕ} {lo hi : ℕ} (hlh : lo≤hi)
    (hs : w.Pairwise (· ≤ ·)) (hh : ∀ d ∈ w, lo ≤ d ∧ d ≤ hi) :
    ∃ ps c z, Nested lo hi ps c ∧ w = packed ps c z := by
  induction w using List.bidirectionalRec generalizing lo hi with
  | nil => exact ⟨[],lo,0,.nil le_rfl hlh,rfl⟩
  | singleton d =>
    have h := hh d (by simp)
    exact ⟨[],d,1,.nil h.1 h.2,rfl⟩
  | cons_append a w b ih =>
    have ha := hh a (by simp)
    have hb := hh b (by simp)
    simp only [List.pairwise_cons,List.pairwise_append] at hs
    have hab : a ≤ b := hs.1 b (by simp)
    have hw (d : ℕ) (hd : d ∈ w) : a ≤ d ∧ d ≤ b :=
      ⟨hs.1 d (by simp [hd]),hs.2.2.2 d hd b (by simp)⟩
    by_cases he : a=b
    · subst b
      refine ⟨[],a,(a::(w++[a])).length,.nil ha.1 ha.2,?_⟩
      apply List.eq_replicate_of_mem
      intro d hd
      simp at hd
      rcases hd with rfl | hd | rfl
      · rfl
      · exact le_antisymm (hw _ hd).2 (hw _ hd).1
      · rfl
    · obtain ⟨ps,c,z,hp,hr⟩ := ih hab hs.2.1 hw
      exact ⟨(a,b)::ps,c,z,.cons ha.1 (by omega) hb.2 hp,by simp [packed,hr]⟩

end BaseSixKaprekar

namespace BaseSixKaprekar

def plainWord (g : List ℕ) (z : ℕ) :=
  g.map (5-·) ++ (List.replicate z 5 ++ g.reverse)

theorem plainWord_eq (ps : List Pair) (z : ℕ) :
    plain ps z = plainWord (ps.map gap) z := by
  induction ps with
  | nil => simp [plain,plainWord]
  | cons p ps ih => simp [plain,ih,plainWord,List.append_assoc]

def predHead : List ℕ → List ℕ
  | [] => []
  | d::w => (d-1)::w

def resultWord (d : ℕ) (g : List ℕ) (z : ℕ) :=
  ((6-d) :: (g.map (5-·) ++ List.replicate z 5)) ++ predHead (d::g).reverse

theorem valCons (a : ℕ) (w : List ℕ) :
    val (a::w) = a+6*val w := by
  simp only [val,Nat.ofDigits_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem valAppend (u v : List ℕ) :
    val (u++v) = val u + 6^u.length*val v := by
  simp only [val,Nat.ofDigits_append,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem valPredHead (g : List ℕ) (hne : g ≠ []) (hpos : ∀ t ∈ g, 0<t) :
    val (predHead g) = val g-1 := by
  cases g with
  | nil => contradiction
  | cons a g =>
    have ha := hpos a (by simp)
    simp only [predHead,valCons,Nat.cast_sub (by omega : 1≤a),Nat.cast_one]
    ring

theorem borrowWord (d : ℕ) (g : List ℕ) (z : ℕ) (h : ∀ t ∈ d::g, 0<t ∧ t≤5) :
    val (resultWord d g z) =
    val (plainWord (d::g) z) + 1 - 6^((d::g).length+z) := by
  have hd := h d (by simp)
  have hp := valPredHead (d::g).reverse (by simp) (fun t ht => (h t (List.mem_reverse.mp ht)).1)
  have hlen : (((6-d)::(g.map (5-·) ++ List.replicate z 5)).length) = (d::g).length+z := by
    simp;omega
  have hlen' : (((5-d)::(g.map (5-·) ++ List.replicate z 5)).length) = (d::g).length+z := by
    simp;omega
  have ew : plainWord (d::g) z = ((5-d)::(g.map (5-·)++List.replicate z 5))++(d::g).reverse := by
    simp [plainWord,List.append_assoc]
  rw [resultWord,ew,valAppend,valAppend,hlen,hlen',hp,valCons,valCons]
  have hdiff : ((6-d:ℕ):ℤ)=((5-d:ℕ):ℤ)+1 := by omega
  rw [hdiff];ring

theorem numericalDifference (p : Pair) (ps : List Pair) (c z : ℕ)
    (hp : ∀ q ∈ p::ps, q.1<q.2 ∧ gap q ≤ 5) :
    val (packed (p::ps) c z) - val (packed (p::ps) c z).reverse =
      val (resultWord (gap p) (ps.map gap) z) := by
  have hw : ∀ t ∈ (p::ps).map gap, 0<t ∧ t≤5 := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have hq' := hp q hq
    exact ⟨Nat.sub_pos_of_lt hq'.1,hq'.2⟩
  have h := sortedDifference (p::ps) c z (fun q hq => ⟨(hp q hq).1.le,(hp q hq).2⟩)
  rw [plainWord_eq] at h
  simpa using h.trans (by simpa using (borrowWord (gap p) (ps.map gap) z hw).symm)

end BaseSixKaprekar

namespace BaseSixKaprekar

abbrev Key := List Pair × ℕ
abbrev Histogram := ℕ → ℤ

def singletonHist (letter : ℕ) (weight : ℤ) : Histogram :=
  fun d => if letter=d then weight else 0

def contributions (f : Pair → Histogram) (pairs : List Pair) (m : ℕ → ℤ) : Histogram :=
  match pairs with
  | [] => 0
  | p::ps => fun d => m 0 * f p d + contributions f ps (fun i => m (i+1)) d

def inPair (p : Pair) (d : ℕ) : ℤ :=
  singletonHist p.1 1 d + singletonHist p.2 1 d

def outPair (p : Pair) (d : ℕ) : ℤ :=
  singletonHist (5-gap p) 1 d + singletonHist (gap p) 1 d

def inHist (k : Key) (m : ℕ → ℤ) (z : ℤ) : Histogram :=
  fun d => contributions inPair k.1 m d + singletonHist k.2 z d

def outHist (k : Key) (m : ℕ → ℤ) (z : ℤ) : Histogram :=
  let top:=gap (k.1.headD (0,0))
  let bottom:=gap (k.1.getLastD (0,0))
  fun d => contributions outPair k.1 m d + singletonHist 5 z d
    - singletonHist (5-top) 1 d + singletonHist (6-top) 1 d
    - singletonHist bottom 1 d + singletonHist (bottom-1) 1 d

def totalPairs (ps : List Pair) (m : ℕ → ℤ) : ℤ :=
  match ps with
  | [] => 0
  | _::rest => m 0 + totalPairs rest (fun i => m (i+1))

def fullWidth (k : Key) (m : ℕ → ℤ) : Prop :=
  1 < gap (k.1.headD (0,0)) ∨ 1 < totalPairs k.1 m

def families (h : Histogram) : Prop :=
  (1 ≤ h 0 ∧ 1 ≤ h 1 ∧ h 1 = h 2 ∧ h 2 = h 3 ∧ h 3 = h 4 ∧ h 0 ≤ h 5 ∧ h 5 < h 0+h 1) ∨
  (h 0 = 0 ∧ h 1 = h 4 ∧ h 2 = h 3 ∧ h 3 = h 5 ∧ 1 ≤ h 2 ∧ h 1 ≤ h 2) ∨
  (h 0 = 1 ∧ h 1 = h 3-1 ∧ h 2 = h 3+1 ∧ h 4 = h 3+1 ∧ h 5 = 0 ∧ 1 ≤ h 3)

def agree (h v : Histogram) : Prop :=
  h 0=v 0 ∧ h 1=v 1 ∧ h 2=v 2 ∧ h 3=v 3 ∧ h 4=v 4 ∧ h 5=v 5

def positiveOn : List Pair → (ℕ → ℤ) → Prop
  | [], _ => True
  | _::ps,m => 1 ≤ m 0 ∧ positiveOn ps (fun i => m (i+1))

def Correct (k : Key) : Prop :=
  ∀ m z, positiveOn k.1 m → 0 ≤ z →
    (agree (inHist k m z) (outHist k m z) ∧ fullWidth k m ↔ families (inHist k m z))

/-- Enumerate distinct nested intervals by a strict bound on their width. -/
def keys (lo hi : ℕ) : ℕ → List Key
  | 0 => (List.range 6).filterMap fun c =>
      if lo ≤ c ∧ c ≤ hi then some ([],c) else none
  | fuel+1 =>
      ((List.range 6).filterMap fun c =>
        if lo ≤ c ∧ c ≤ hi then some ([],c) else none) ++
      ((List.range 6).flatMap fun i => (List.range 6).flatMap fun j =>
        if lo ≤ i ∧ i<j ∧ j≤hi ∧ j-i = fuel+1 then
          (keys i j fuel).map fun k => ((i,j)::k.1,k.2)
        else [])
      ++ ((keys lo hi fuel).filter fun k => !k.1.isEmpty)
termination_by fuel => fuel

end BaseSixKaprekar

namespace BaseSixKaprekar

abbrev Run := Pair × ℕ
def expand (rs : List Run) : List Pair := rs.flatMap fun (p,n) => List.replicate n p
def shape (rs : List Run) : List Pair := rs.map Prod.fst

def admissible (lo hi bound : ℕ) : List Pair → ℕ → Prop
  | [],c => lo ≤ c ∧ c ≤ hi
  | (a,b)::ps,c => lo ≤ a ∧ a<b ∧ b ≤ hi ∧ b-a ≤ bound ∧ admissible a b (b-a-1) ps c

theorem compress {lo hi c : ℕ} {ps : List Pair} (hp : Nested lo hi ps c) :
    ∃ rs : List Run, expand rs = ps ∧ (∀ r ∈ rs, 0<r.2) ∧
      admissible lo hi (hi-lo) (shape rs) c := by
  induction hp with
  | nil hl hh => exact ⟨[],rfl,by simp,hl,hh⟩
  | @cons lo hi a b c ps hl hab hh hn ih =>
    obtain ⟨rs,hr,hm,hs⟩ := ih
    cases rs with
    | nil =>
      refine ⟨[((a,b),1)],?_,by simp,hl,hab,hh,by omega,?_⟩
      · simpa [expand] using congrArg (List.cons (a,b)) hr
      · exact hs
    | cons r rs =>
      obtain ⟨⟨i,j⟩,n⟩ := r
      have hpos := hm ((i,j),n) (by simp)
      have hrest : ∀ r ∈ rs, 0<r.2 := fun r hr => hm r (by simp [hr])
      change a ≤ i ∧ i<j ∧ j ≤ b ∧ j-i ≤ b-a ∧ admissible i j (j-i-1) (shape rs) c at hs
      by_cases eqp : a=i ∧ b=j
      · obtain ⟨rfl,rfl⟩ := eqp
        refine ⟨((a,b),n+1)::rs,?_,?_,hl,hab,hh,by omega,hs.2.2.2.2⟩
        · simpa [expand,List.replicate_succ] using congrArg (List.cons (a,b)) hr
        · simpa using hrest
      · refine ⟨((a,b),1)::((i,j),n)::rs,?_,?_,hl,hab,hh,by omega,hs.1,hs.2.1,hs.2.2.1,by omega,hs.2.2.2.2⟩
        · simpa [expand] using congrArg (List.cons (a,b)) hr
        · simpa using hm

theorem emptyKey {lo hi fuel c : ℕ} (hc : c<6) (hb : lo ≤ c ∧ c ≤ hi) :
    ([],c) ∈ keys lo hi fuel := by
  cases fuel <;> simp [keys,List.mem_filterMap,hb,hc]

theorem keepKey {lo hi f g : ℕ} {p : Pair} {ps : List Pair} {c : ℕ} (hfg : f ≤ g)
    (h : (p::ps,c) ∈ keys lo hi f) : (p::ps,c) ∈ keys lo hi g := by
  induction hfg with
  | refl => exact h
  | step _ ih => simp [keys,ih]

theorem keyMember {lo hi bound c : ℕ} {ps : List Pair} (hh : hi<6)
    (h : admissible lo hi bound ps c) : (ps,c) ∈ keys lo hi bound := by
  induction ps generalizing lo hi bound with
  | nil => exact emptyKey (by have := h.2; omega) h
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    change lo ≤ a ∧ a<b ∧ b ≤ hi ∧ b-a ≤ bound ∧ admissible a b (b-a-1) ps c at h
    obtain ⟨ha,hab,hb,hd,ht⟩ := h
    have inner := ih (by omega : b<6) ht
    apply keepKey hd
    have ee : b-a = (b-a-1)+1 := by omega
    rw [ee,keys]
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨b,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos ⟨ha,hab,hb,ee⟩]
    exact List.mem_map.mpr ⟨(ps,c),inner,rfl⟩

end BaseSixKaprekar

namespace BaseSixKaprekar

def wordHist (w : List ℕ) (digit : ℕ) : ℤ := (w.count digit : ℕ)
def mu : List Run → ℕ → ℤ
  | [],_ => 0
  | r::_,0 => r.2
  | _::rs,n+1 => mu rs n

theorem wcCons (a : ℕ) (w : List ℕ) (d : ℕ) :
    wordHist (a::w) d = singletonHist a 1 d + wordHist w d := by
  by_cases h : a=d <;> simp_all [wordHist,singletonHist,List.count_cons,add_comm]

theorem wcAppend (u v : List ℕ) (d : ℕ) :
    wordHist (u++v) d = wordHist u d + wordHist v d := by simp [wordHist]

theorem wcRep (a n d : ℕ) : wordHist (List.replicate n a) d = singletonHist a n d := by
  by_cases h : a=d <;> simp_all [wordHist,singletonHist,List.count_replicate]

theorem wcLast (u : List ℕ) (b d : ℕ) :
    wordHist (u++[b]) d = wordHist u d + singletonHist b 1 d := by
  rw [wcAppend,wcCons];simp [wordHist]

theorem listSum (f : Pair → Histogram) (rs : List Run) (d : ℕ) :
    (((expand rs).map (fun p => f p d)).sum) = contributions f (shape rs) (mu rs) d := by
  induction rs with
  | nil => simp [expand,shape,contributions]
  | cons r rs ih =>
    obtain ⟨p,n⟩ := r
    change (((List.replicate n p ++ expand rs).map _).sum) = _
    simp [shape,contributions,mu,List.sum_replicate,ih,nsmul_eq_mul]

theorem packedCounts (ps : List Pair) (c z d : ℕ) :
    wordHist (packed ps c z) d = (ps.map (fun p => inPair p d)).sum + singletonHist c z d := by
  induction ps with
  | nil => simp [packed,wcRep]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [packed,wcCons,wcLast,ih,List.map_cons,List.sum_cons,inPair]
    ring

theorem plainCounts (ps : List Pair) (z d : ℕ) :
    wordHist (plain ps z) d = (ps.map (fun p => outPair p d)).sum + singletonHist 5 z d := by
  induction ps with
  | nil => simp [plain,wcRep]
  | cons p ps ih =>
    simp only [plain,wcCons,wcLast,ih,List.map_cons,List.sum_cons,outPair]
    ring

theorem inputCounts (rs : List Run) (c z d : ℕ) :
    wordHist (packed (expand rs) c z) d = inHist (shape rs,c) (mu rs) z d := by
  rw [packedCounts,listSum];rfl

theorem predCount (ds : List ℕ) (hne : ds ≠ []) (d : ℕ) :
    wordHist (predHead ds) d = wordHist ds d - singletonHist (ds.headD 0) 1 d +
      singletonHist (ds.headD 0-1) 1 d := by
  cases ds with
  | nil => contradiction
  | cons a ds => simp [predHead,wcCons];ring

theorem resultCount (a : ℕ) (g : List ℕ) (z d : ℕ) :
    wordHist (resultWord a g z) d = wordHist (plainWord (a::g) z) d -
      singletonHist (5-a) 1 d + singletonHist (6-a) 1 d -
      singletonHist ((a::g).reverse.headD 0) 1 d +
      singletonHist ((a::g).reverse.headD 0-1) 1 d := by
  have p := predCount (a::g).reverse (by simp) d
  have e : plainWord (a::g) z =
      ((5-a)::(g.map (5-·)++List.replicate z 5))++(a::g).reverse := by simp [plainWord,List.append_assoc]
  rw [e,resultWord,wcAppend,wcAppend,p,wcCons,wcCons];ring

theorem muPositive (rs : List Run) (h : ∀ r ∈ rs, 0<r.2) : positiveOn (shape rs) (mu rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    exact ⟨by have := h r (by simp); simp [mu]; omega,ih (fun q hq => h q (by simp [hq]))⟩

theorem pairCount (rs : List Run) : ((expand rs).length : ℤ) = totalPairs (shape rs) (mu rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨p,n⟩ := r
    change ((List.replicate n p ++ expand rs).length : ℤ) = _
    simp [shape,totalPairs,mu,ih]

end BaseSixKaprekar

namespace BaseSixKaprekar

@[simp] theorem predLength (w : List ℕ) : (predHead w).length = w.length := by
  cases w <;> simp [predHead]

theorem resultLength (a : ℕ) (g : List ℕ) (z : ℕ) :
    (resultWord a g z).length = 2*(g.length+1)+z := by simp [resultWord];omega

theorem predAppend (w : List ℕ) (hne : w ≠ []) (v : List ℕ) :
    predHead (w++v) = predHead w ++ v := by cases w <;> simp_all [predHead]

theorem resultLast (a : ℕ) (g : List ℕ) (z : ℕ) :
    (resultWord a g z).getLast? = some (if g=[] then a-1 else a) := by
  cases g with
  | nil => rw [resultWord,List.getLast?_append]; rfl
  | cons j g =>
    have e : predHead ((a::j::g).reverse) = predHead ((j::g).reverse)++[a] := by
      rw [List.reverse_cons,predAppend _ (by simp)]
    rw [resultWord,List.getLast?_append,e,List.getLast?_append];simp

theorem predBound (w : List ℕ) (h : ∀ a ∈ w, a<6) : ∀ a ∈ predHead w, a<6 := by
  cases w with
  | nil => simp [predHead]
  | cons b w =>
    have hb := h b (by simp)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact h _ (by simp [ha])

theorem resultBound (a : ℕ) (g : List ℕ) (z : ℕ) (h : ∀ b ∈ a::g, 0<b ∧ b≤5) :
    ∀ b ∈ resultWord a g z, b<6 := by
  have ha := h a (by simp)
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_cons.mp hb with rfl | hb
    · omega
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      omega
    · have he := List.eq_of_mem_replicate hb
      omega
  · apply predBound _ _ _ hb
    intro i hi
    have := (h i (List.mem_reverse.mp hi)).2
    omega

theorem resultDigits (a : ℕ) (g : List ℕ) (z : ℕ) (h : ∀ b ∈ a::g, 0<b ∧ b≤5)
    (hw : 1<a ∨ g≠[]) :
    Nat.digits 6 (Nat.ofDigits 6 (resultWord a g z)) = resultWord a g z := by
  apply Nat.digits_ofDigits _ (by decide) _ (resultBound _ _ _ h)
  intro hn
  have ha := h a (by simp)
  have he := resultLast a g z
  rw [List.getLast?_eq_some_getLast hn] at he
  split_ifs at he <;> simp_all <;> omega

end BaseSixKaprekar

namespace BaseSixKaprekar

theorem expandedEnds (rs : List Run) (h : ∀ r ∈ rs, 0<r.2) :
    (expand rs).head? = (shape rs).head? ∧ (expand rs).getLast? = (shape rs).getLast? := by
  induction rs with
  | nil => simp [expand,shape]
  | cons r rs ih =>
    obtain ⟨p,n⟩ := r
    have hp := h (p,n) (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    cases n with
    | zero => simp at hp
    | succ n =>
      change (List.replicate (n+1) p ++ expand rs).head? = (p::shape rs).head? ∧
        (List.replicate (n+1) p ++ expand rs).getLast? = (p::shape rs).getLast?
      constructor
      · simp [List.replicate_succ]
      · rw [List.getLast?_append,hr.2,List.getLast?_replicate]
        cases shape rs with
        | nil => simp
        | cons q qs => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil q qs)]

theorem headGap {a : Pair} {ps : List Pair} {rs : List Run} (he : expand rs=a::ps)
    (hp : ∀ r ∈ rs, 0<r.2) : gap ((shape rs).headD (0,0)) = gap a := by
  have h := (expandedEnds rs hp).1
  rw [he] at h
  simp [List.headD_eq_head?_getD,←h]

theorem lastGap {a : Pair} {ps : List Pair} {rs : List Run} (he : expand rs=a::ps)
    (hp : ∀ r ∈ rs, 0<r.2) :
    ((gap a :: ps.map gap).reverse).headD 0 = gap ((shape rs).getLastD (0,0)) := by
  change ((List.map gap (a::ps)).reverse).headD 0 = _
  have h := (expandedEnds rs hp).2
  rw [he] at h
  simp only [List.headD_eq_head?_getD,List.head?_reverse,List.getLast?_map,List.getLastD_eq_getLast?,h]
  cases (shape rs).getLast? <;> rfl

theorem outputCounts {a : Pair} {ps : List Pair} {rs : List Run} (he : expand rs=a::ps)
    (hp : ∀ r ∈ rs, 0<r.2) (c z d : ℕ) :
    wordHist (resultWord (gap a) (ps.map gap) z) d = outHist (shape rs,c) (mu rs) z d := by
  have hg := headGap he hp
  have hl := lastGap he hp
  have ev := resultCount (gap a) (ps.map gap) z d
  have e : plainWord (gap a :: ps.map gap) z = plain (expand rs) z := by
    rw [he,plainWord_eq];rfl
  rw [e,plainCounts,listSum,hl] at ev
  unfold outHist
  rw [hg]
  exact ev

theorem widthEquiv {a : Pair} {ps : List Pair} {rs : List Run} (he : expand rs=a::ps)
    (hp : ∀ r ∈ rs, 0<r.2) (c : ℕ) :
    fullWidth (shape rs,c) (mu rs) ↔ 1 < gap a ∨ ps ≠ [] := by
  simp only [fullWidth,headGap he hp,←pairCount,he,List.length_cons]
  cases ps <;> simp

end BaseSixKaprekar

namespace BaseSixKaprekar

def ordered (s : List ℕ) : ℕ := Nat.ofDigits 6 s - Nat.ofDigits 6 s.reverse

theorem nestedDigits {lo hi c : ℕ} {ps : List Pair} (h : Nested lo hi ps c) (hb : hi<6) :
    ∀ q ∈ ps, q.1<q.2 ∧ gap q≤5 := by
  induction h with
  | nil => simp
  | @cons lo hi a b c ps ha hab hh h ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hab,by dsimp [gap];omega⟩
    · exact ih (by omega) q hq

theorem producedValue (a : Pair) (ps : List Pair) (c z : ℕ)
    (h : ∀ q ∈ a::ps, q.1<q.2 ∧ gap q ≤ 5) :
    ordered (packed (a::ps) c z) = Nat.ofDigits 6 (resultWord (gap a) (ps.map gap) z) := by
  have he := numericalDifference a ps c z h
  unfold val at he
  unfold ordered
  omega

theorem digitsLengthBound (w : List ℕ) (h : ∀ a ∈ w, a<6) :
    (Nat.digits 6 (Nat.ofDigits 6 w)).length ≤ w.length := by
  let v := Nat.ofDigits 6 w
  have hv : v < 6^w.length := Nat.ofDigits_lt_base_pow_length (by decide) h
  change (Nat.digits 6 v).length ≤ w.length
  by_contra! hh
  have hn : v ≠ 0 := by intro hn; simp [hn] at hh
  have ht := Nat.base_pow_length_digits_le 6 v (by decide) hn
  have hl : 6^(w.length+1) ≤ 6^(Nat.digits 6 v).length := Nat.pow_le_pow_right (by decide) hh
  rw [pow_succ] at hl
  omega

theorem agreeIffPerm {u w : List ℕ} (hu : ∀ a ∈ u, a<6) (hw : ∀ a ∈ w, a<6) :
    agree (wordHist u) (wordHist w) ↔ u.Perm w := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    apply List.perm_iff_count.mpr
    intro a
    by_cases h : a<6
    · unfold wordHist at *
      interval_cases a <;> omega
    · have gu : a ∉ u := fun e => h (hu _ e)
      have gw : a ∉ w := fun e => h (hw _ e)
      simp [List.count_eq_zero.mpr gu,List.count_eq_zero.mpr gw]
  · intro hp
    have eq (j : ℕ) : wordHist u j = wordHist w j := by
      unfold wordHist
      rw [hp.count_eq j]
    exact ⟨eq 0,eq 1,eq 2,eq 3,eq 4,eq 5⟩

theorem sortedOutput (w : List ℕ) :
    w.insertionSort (· ≥ ·) = (w.insertionSort (· ≤ ·)).reverse := by
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
  · exact List.pairwise_reverse.mpr (List.pairwise_insertionSort (· ≤ ·) w)
  · exact (List.perm_insertionSort _ _).trans
      ((List.perm_insertionSort _ _).symm.trans (List.reverse_perm _).symm)

theorem sortSame {w v : List ℕ} (hp : w.Perm v) (hs : v.Pairwise (· ≤ ·)) :
    w.insertionSort (· ≤ ·) = v :=
  List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) hs ((List.perm_insertionSort _ _).trans hp)

end BaseSixKaprekar

namespace BaseSixKaprekar

theorem uniformNotFamily (c z : ℕ) (hc : c<6)
    (checker : ∀ k ∈ keys 0 5 5, Correct k) :
    ¬ families (wordHist (List.replicate z c)) := by
  have ck := checker ([],c) (emptyKey hc ⟨by omega,by omega⟩) (mu []) z trivial (by omega)
  have he : wordHist (List.replicate z c) = inHist ([],c) (mu []) z :=
    funext (inputCounts [] c z)
  rw [he]
  intro h
  have f := (ck.mpr h).2
  norm_num [fullWidth,gap,totalPairs] at f

theorem widthOfPerm {p : Pair} {ps : List Pair} {c z : ℕ}
    (h : ∀ t ∈ gap p :: ps.map gap, 0<t ∧ t≤5)
    (perm : (Nat.digits 6 (Nat.ofDigits 6 (resultWord (gap p) (ps.map gap) z))).Perm
      (packed (p::ps) c z)) : 1<gap p ∨ ps≠[] := by
  by_contra! hc
  obtain ⟨hd,rfl⟩ := hc
  have hp : gap p = 1 := by have := h (gap p) (by simp);omega
  have e : resultWord (gap p) ([].map gap) z = (5::List.replicate z 5)++[0] := by
    simp [hp,resultWord,predHead]
  have len := perm.length_eq
  rw [e,Nat.ofDigits_append_zero,packedLength] at len
  have bound := digitsLengthBound (5::List.replicate z 5) (by simp)
  simp at len bound
  omega

theorem sortedClassification (w : List ℕ) (hn : w ≠ []) (hs : w.Pairwise (· ≤ ·))
    (digits : ∀ d ∈ w, d<6) (checker : ∀ k ∈ keys 0 5 5, Correct k) :
    (Nat.digits 6 (ordered w)).Perm w ↔ families (wordHist w) := by
  obtain ⟨ps,c,z,nest,rfl⟩ := sortedPacked (lo:=0) (hi:=5) (by decide) hs
    (fun t ht => ⟨by omega,by have := digits t ht;omega⟩)
  cases ps with
  | nil =>
    cases nest with
    | nil hl hh =>
      have hf := uniformNotFamily c z (by omega) checker
      have hz : z ≠ 0 := fun e => hn (by simp [packed,e])
      simpa [packed,ordered,hz] using hf
  | cons p ps =>
    obtain ⟨rs,he,hpos,hsig⟩ := compress nest
    have legal := nestedDigits nest (by decide)
    have glegal : ∀ t ∈ gap p :: ps.map gap, 0<t ∧ t≤5 := by
      change ∀ t ∈ (p::ps).map gap, _
      intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact ⟨Nat.sub_pos_of_lt (legal q hq).1,(legal q hq).2⟩
    have ck := checker (shape rs,c) (keyMember (by decide) hsig) (mu rs) z
      (muPositive rs hpos) (by omega)
    have hin : wordHist (packed (p::ps) c z) = inHist (shape rs,c) (mu rs) z := by
      rw [←he];exact funext (inputCounts rs c z)
    have hout : wordHist (resultWord (gap p) (ps.map gap) z) = outHist (shape rs,c) (mu rs) z :=
      funext (outputCounts he hpos c z)
    have hr := producedValue p ps c z legal
    rw [hr]
    rw [←hin,←hout, widthEquiv he hpos] at ck
    constructor
    · intro perm
      have wid := widthOfPerm glegal perm
      have wid' : 1<gap p ∨ ps.map gap ≠ [] := by simpa using wid
      rw [resultDigits _ _ _ glegal wid'] at perm
      exact ck.mp ⟨(agreeIffPerm digits (resultBound _ _ _ glegal)).mpr perm.symm,wid⟩
    · intro hf
      obtain ⟨ha,hw⟩ := ck.mpr hf
      have wid : 1<gap p ∨ ps.map gap ≠ [] := by simpa using hw
      rw [resultDigits _ _ _ glegal wid]
      exact ((agreeIffPerm digits (resultBound _ _ _ glegal)).mp ha).symm

end BaseSixKaprekar

namespace BaseSixKaprekar

abbrev Vector := Fin 6 → ℕ
def spell (h : Vector) : List ℕ :=
  List.replicate (h 0) 0 ++ List.replicate (h 1) 1 ++ List.replicate (h 2) 2 ++
  List.replicate (h 3) 3 ++ List.replicate (h 4) 4 ++ List.replicate (h 5) 5
def sampleVector (w : List ℕ) : Vector := fun i => w.count (i:ℕ)
def extend (h : Vector) : Histogram := fun i => if hi : i<6 then h ⟨i,hi⟩ else 0

theorem spellSorted (h : Vector) : (spell h).Pairwise (· ≤ ·) := by
  simp [spell,List.pairwise_append,List.pairwise_replicate,List.mem_replicate]
  grind

theorem spellBound (h : Vector) : ∀ d ∈ spell h, d<6 := by
  simp [spell,List.mem_replicate]
  omega

theorem spellCount (h : Vector) : wordHist (spell h) = extend h := by
  funext i
  by_cases hi : i<6
  · interval_cases i <;> simp [spell,wordHist,extend,List.count_replicate]
  · have no : i ∉ spell h := fun hmem => hi (spellBound h _ hmem)
    simp [wordHist,extend,hi,List.count_eq_zero.mpr no]

theorem extendSample (w : List ℕ) (hb : ∀ d ∈ w, d<6) : extend (sampleVector w) = wordHist w := by
  funext i
  by_cases hi : i<6
  · simp [extend,hi,sampleVector,wordHist]
  · have he : i ∉ w := fun h => hi (hb _ h)
    simp [extend,hi,wordHist,List.count_eq_zero.mpr he]

theorem spellSample (w : List ℕ) (hs : w.Pairwise (· ≤ ·)) (hb : ∀ d ∈ w, d<6) :
    spell (sampleVector w) = w := by
  apply List.Perm.eq_of_pairwise' (spellSorted _) hs
  apply List.perm_iff_count.mpr
  intro i
  have h := congrFun ((spellCount _).trans (extendSample w hb)) i
  unfold wordHist at h
  exact_mod_cast h

inductive Code
  | sym (a s v : ℕ)
  | triad (w : ℕ)
  | nonzero (u w : ℕ)
  | single (t : ℕ)
deriving DecidableEq

def profile : Code → Vector
  | .sym a s v => ![a+1,v+s+1,v+s+1,v+s+1,v+s+1,a+v+1]
  | .triad w => ![0,0,w+1,w+1,0,w+1]
  | .nonzero u w => ![0,u+1,u+w+1,u+w+1,u+1,u+w+1]
  | .single t => ![1,t,t+2,t+1,t+2,0]

def decode (h : Vector) : Code :=
  if h 0=0 then
    if h 1=0 then .triad (h 2 - 1) else .nonzero (h 1-1) (h 2-h 1)
  else if h 5=0 then .single (h 3-1)
  else .sym (h 0-1) (h 1-(h 5-h 0)-1) (h 5-h 0)

def codeSize : Code → ℕ
  | .sym a s v => 2*a+4*s+5*v+6
  | .triad w => 3*w+3
  | .nonzero u w => 5*u+3*w+5
  | .single t => 4*t+6

def codeWord (p : Code) := spell (profile p)
def codeValue (p : Code) := ordered (codeWord p)

theorem inverseProfile (p : Code) : decode (profile p) = p := by
  cases p <;> simp [decode,profile] <;> omega

theorem profileFamilies (p : Code) : families (extend (profile p)) := by
  cases p <;> norm_num [profile,extend,families] <;> omega

theorem recoverProfile (h : Vector) (hf : families (extend h)) : profile (decode h) = h := by
  have aux (a b c d e f : ℕ) (hf : families (extend ![a,b,c,d,e,f])) :
      profile (decode ![a,b,c,d,e,f]) = ![a,b,c,d,e,f] := by
    norm_num [families,extend] at hf
    funext i
    by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases he : f=0 <;> fin_cases i <;> simp [decode,profile,ha,hb,he] <;> omega
  let v : Vector := ![h 0,h 1,h 2,h 3,h 4,h 5]
  have e : h = v := by funext i;fin_cases i <;> rfl
  exact (congrArg (fun z => profile (decode z)) e).trans ((aux _ _ _ _ _ _ (e ▸ hf)).trans e.symm)

theorem wordSize (p : Code) : (codeWord p).length = codeSize p := by
  cases p <;> simp [codeWord,spell,codeSize,profile] <;> omega

theorem codePositive (p : Code) : 0 < codeSize p := by cases p <;> simp [codeSize]

end BaseSixKaprekar

namespace BaseSixKaprekar


abbrev Box : List ℕ → Type
  | [] => Unit
  | _::ws => ℕ × Box ws

/-- The stored weight is one less than the positive weight of the coordinate. -/
def degree : (ws : List ℕ) → Box ws → ℕ
  | [],_ => 0
  | w::ws,(t,rest) => (w+1)*t + degree ws rest

noncomputable def boxes : (ws : List ℕ) → ℕ → Finset (Box ws)
  | [],n => if n=0 then {()} else ∅
  | w::ws,n => by
    classical
    exact (Finset.range (n+1)).biUnion fun t =>
      if (w+1)*t ≤ n then (boxes ws (n-(w+1)*t)).image (Prod.mk t) else ∅

theorem memBoxes (ws : List ℕ) (n : ℕ) (x : Box ws) : x ∈ boxes ws n ↔ degree ws x = n := by
  classical
  induction ws generalizing n with
  | nil =>
    cases x
    by_cases h : n=0 <;> simp_all [boxes,degree,eq_comm]
  | cons w ws ih =>
    obtain ⟨s,r⟩ := x
    simp only [boxes,Finset.mem_biUnion,Finset.mem_range,degree]
    constructor
    · rintro ⟨t,ht,h⟩
      split at h
      · obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
        cases he
        have := (ih _ _).mp hu
        omega
      · contradiction
    · intro h
      have hs : s ≤ (w+1)*s := by rw [Nat.add_mul];simp
      refine ⟨s,by omega,?_⟩
      rw [if_pos (by omega)]
      apply Finset.mem_image.mpr
      exact ⟨r,(ih _ _).mpr (by omega),rfl⟩

noncomputable def numBoxes (ws : List ℕ) (n : ℕ) := (boxes ws n).card

theorem countStep (w : ℕ) (ws : List ℕ) (n : ℕ) :
    numBoxes (w::ws) n = numBoxes ws n + if w+1≤n then numBoxes (w::ws) (n-(w+1)) else 0 := by
  classical
  let left : Box ws ↪ Box (w::ws) := ⟨Prod.mk 0,fun _ _ h => (Prod.mk.inj h).2⟩
  let bump : Box (w::ws) ↪ Box (w::ws) :=
    ⟨fun v => (v.1+1,v.2),fun ⟨a,b⟩ ⟨c,d⟩ h => by
      change (a+1,b) = (c+1,d) at h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      exact Prod.ext (by omega) h2⟩
  let pos := if w+1≤n then (boxes (w::ws) (n-(w+1))).map bump else ∅
  have leftMember (t : ℕ) (r : Box ws) :
      (t,r) ∈ (boxes ws n).map left ↔ t=0 ∧ degree ws r=n := by
    constructor
    · intro hm
      obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hm
      change (0,q)=(t,r) at he
      cases he
      exact ⟨rfl,(memBoxes ws n _).mp hq⟩
    · rintro ⟨rfl,hq⟩
      exact Finset.mem_map.mpr ⟨r,(memBoxes ws n _).mpr hq,rfl⟩
  have rightMember (t : ℕ) (r : Box ws) (h : w+1≤n) :
      (t,r) ∈ pos ↔ ∃ j, j+1=t ∧ (w+1)*j+degree ws r=n-(w+1) := by
    rw [show pos=(boxes (w::ws) (n-(w+1))).map bump from if_pos h]
    constructor
    · intro hm
      obtain ⟨⟨j,q⟩,hq,he⟩ := Finset.mem_map.mp hm
      change (j+1,q)=(t,r) at he
      cases he
      exact ⟨j,rfl,(memBoxes (w::ws) _ _).mp hq⟩
    · rintro ⟨j,rfl,hj⟩
      exact Finset.mem_map.mpr ⟨(j,r),(memBoxes (w::ws) _ _).mpr hj,rfl⟩
  have partition : boxes (w::ws) n = (boxes ws n).map left ∪ pos := by
    ext x
    obtain ⟨t,r⟩ := x
    rw [memBoxes (w::ws) n (t,r),Finset.mem_union,leftMember]
    change (w+1)*t+degree ws r=n ↔ _
    by_cases h : w+1≤n
    · rw [rightMember t r h]
      cases t with
      | zero => simp
      | succ t => simp [Nat.mul_succ];omega
    · rw [show pos=∅ from if_neg h]
      simp only [Finset.notMem_empty,or_false]
      cases t with
      | zero => simp
      | succ t => simp [Nat.mul_succ];omega
  have disj : Disjoint ((boxes ws n).map left) pos := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp hx
    dsimp only [pos] at hp
    split at hp
    · obtain ⟨⟨i,j⟩,_,he⟩ := Finset.mem_map.mp hp
      change (i+1,j)=(0,r) at he
      exact Nat.succ_ne_zero i (congrArg Prod.fst he)
    · contradiction
  unfold numBoxes
  rw [partition,Finset.card_union_of_disjoint disj,Finset.card_map]
  by_cases h : w+1≤n <;> simp [pos,h]

open PowerSeries
noncomputable def boxGF (ws : List ℕ) : PowerSeries ℤ := mk fun n => (numBoxes ws n : ℤ)

theorem boxGF_nil : boxGF [] = 1 := by
  ext n
  cases n <;> simp [boxGF,numBoxes,boxes]

theorem boxGF_cons (w : ℕ) (ws : List ℕ) :
    boxGF (w::ws) * (1-X^(w+1)) = boxGF ws := by
  ext n
  rw [mul_sub,mul_one,mul_comm _ (X^(w+1)),map_sub,coeff_X_pow_mul']
  simp only [boxGF,coeff_mk]
  have h := countStep w ws n
  split_ifs at * <;> rw [h] <;> push_cast <;> ring

end BaseSixKaprekar

namespace BaseSixKaprekar

abbrev Checked := ∀ k ∈ keys 0 5 5, Correct k
def actualMap (x : ℕ) := ordered ((Nat.digits 6 x).insertionSort (· ≤ ·))

theorem realizes (p : Code) (ck : Checked) : (Nat.digits 6 (codeValue p)).Perm (codeWord p) := by
  have hp : codeWord p ≠ [] := by
    intro h
    have ha := wordSize p
    have hb := codePositive p
    simp [h] at ha
    omega
  apply (sortedClassification _ hp (spellSorted _) (spellBound _) ck).mpr
  rw [codeWord,spellCount]
  exact profileFamilies p

theorem realizeFixed (p : Code) (ck : Checked) : actualMap (codeValue p) = codeValue p := by
  unfold actualMap
  rw [sortSame (realizes p ck) (spellSorted _)]
  rfl

theorem realizeLength (p : Code) (ck : Checked) :
    (Nat.digits 6 (codeValue p)).length = codeSize p := (realizes p ck).length_eq.trans (wordSize p)

theorem valuePos (p : Code) (ck : Checked) : 0<codeValue p := by
  have h := realizeLength p ck
  have w := codePositive p
  by_contra! he
  have e : codeValue p = 0 := by omega
  simp [e] at h
  omega

theorem codeInjective (ck : Checked) : Function.Injective codeValue := by
  intro p q e
  have hp := realizes p ck
  rw [e] at hp
  have hperm := hp.symm.trans (realizes q ck)
  have hv : profile p = profile q := by
    funext i
    have h := hperm.count_eq (i:ℕ)
    change (codeWord p).count (i:ℕ) = (codeWord q).count (i:ℕ) at h
    have hh : wordHist (codeWord p) i = wordHist (codeWord q) i := by
      unfold wordHist; exact_mod_cast h
    simpa [codeWord,spellCount,extend] using hh
  simpa [inverseProfile] using congrArg decode hv

theorem represented {x : ℕ} (hx : 0<x) (he : actualMap x=x) (ck : Checked) :
    ∃ p, codeValue p=x := by
  let w := (Nat.digits 6 x).insertionSort (· ≤ ·)
  have hs : w.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hp : w.Perm (Nat.digits 6 x) := List.perm_insertionSort _ _
  have hn : w ≠ [] := by
    intro h
    have e := hp.length_eq
    simp [h] at e
    have ee : Nat.digits 6 x=[] := List.length_eq_zero_iff.mp e.symm
    have ht := Nat.ofDigits_digits 6 x
    simp [ee] at ht
    omega
  have hb : ∀ a ∈ w, a<6 := fun a ha => Nat.digits_lt_base (by decide) (hp.mem_iff.mp ha)
  have hx' : ordered w=x := he
  have hm := (sortedClassification w hn hs hb ck).mp (by simpa [hx'] using hp.symm)
  let v := sampleVector w
  have hc : profile (decode v)=v := recoverProfile _ (by simpa [v,extendSample _ hb] using hm)
  refine ⟨decode v,?_⟩
  simpa [codeValue,codeWord,hc,v,spellSample _ hs hb] using hx'

end BaseSixKaprekar

namespace BaseSixKaprekar

def symEmb : Box [1,3,4] ↪ Code where
  toFun v := .sym v.1 v.2.1 v.2.2.1
  inj' := by rintro ⟨a,b,c,⟨⟩⟩ ⟨d,e,f,⟨⟩⟩ h; cases h; rfl

def triadEmb : Box [2] ↪ Code where
  toFun v := .triad v.1
  inj' := by rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h; cases h; rfl

def nonzeroEmb : Box [4,2] ↪ Code where
  toFun v := .nonzero v.1 v.2.1
  inj' := by rintro ⟨a,b,⟨⟩⟩ ⟨c,d,⟨⟩⟩ h; cases h; rfl

def singleEmb : Box [3] ↪ Code where
  toFun v := .single v.1
  inj' := by rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h; cases h; rfl

noncomputable def part (ws : List ℕ) (off n : ℕ) (e : Box ws ↪ Code) :=
  if off≤n then (boxes ws (n-off)).map e else ∅

noncomputable def shifted (ws : List ℕ) (off n : ℕ) :=
  if off≤n then numBoxes ws (n-off) else 0

theorem partCard (ws : List ℕ) (off n : ℕ) (e : Box ws ↪ Code) :
    (part ws off n e).card = shifted ws off n := by
  by_cases h : off≤n <;> simp [part,shifted,numBoxes,h]

theorem partMem {ws : List ℕ} {off n : ℕ} {e : Box ws ↪ Code} {p : Code} :
    p ∈ part ws off n e ↔ ∃ x, degree ws x+off=n ∧ e x=p := by
  by_cases h : off≤n
  · simp only [part,if_pos h,Finset.mem_map,memBoxes]
    constructor <;> rintro ⟨x,hx,he⟩ <;> exact ⟨x,by omega,he⟩
  · simp only [part,if_neg h,Finset.notMem_empty,false_iff,not_exists]
    intro x he
    omega

noncomputable def candidates (n : ℕ) : Finset Code :=
  (part [1,3,4] 6 n symEmb ∪ part [2] 3 n triadEmb) ∪
  (part [4,2] 5 n nonzeroEmb ∪ part [3] 6 n singleEmb)

theorem candidatesMem (p : Code) (n : ℕ) : p ∈ candidates n ↔ codeSize p=n := by
  simp only [candidates,Finset.mem_union,partMem]
  constructor
  · rintro ((⟨⟨a,b,c,⟨⟩⟩,h,rfl⟩ | ⟨⟨a,⟨⟩⟩,h,rfl⟩) | (⟨⟨a,b,⟨⟩⟩,h,rfl⟩ | ⟨⟨a,⟨⟩⟩,h,rfl⟩))
    · change 2*a+4*b+5*c+6=n
      simp [degree] at h
      omega
    · change 3*a+3=n
      simp [degree] at h
      omega
    · change 5*a+3*b+5=n
      simp [degree] at h
      omega
    · change 4*a+6=n
      simp [degree] at h
      omega
  · intro h
    cases p with
    | sym a s v => exact Or.inl (Or.inl ⟨(a,s,v,()),by simp [degree,codeSize] at *;omega,rfl⟩)
    | triad w => exact Or.inl (Or.inr ⟨(w,()),by simp [degree,codeSize] at *;omega,rfl⟩)
    | nonzero u w => exact Or.inr (Or.inl ⟨(u,w,()),by simp [degree,codeSize] at *;omega,rfl⟩)
    | single t => exact Or.inr (Or.inr ⟨(t,()),by simp [degree,codeSize] at *;omega,rfl⟩)

def tag : Code → ℕ
  | .sym .. => 0
  | .triad .. => 1
  | .nonzero .. => 2
  | .single .. => 3

theorem partTag {ws : List ℕ} {off n : ℕ} {e : Box ws ↪ Code} {k : ℕ}
    (t : ∀ x, tag (e x)=k) {p : Code} (h : p ∈ part ws off n e) : tag p=k := by
  obtain ⟨x,_,rfl⟩ := partMem.mp h
  exact t x

theorem candidatesCard (n : ℕ) : (candidates n).card =
    shifted [1,3,4] 6 n + shifted [2] 3 n + (shifted [4,2] 5 n + shifted [3] 6 n) := by
  have hs {p} (h : p∈part [1,3,4] 6 n symEmb) := partTag (k:=0) (fun _ => rfl) h
  have ht {p} (h : p∈part [2] 3 n triadEmb) := partTag (k:=1) (fun _ => rfl) h
  have hz {p} (h : p∈part [4,2] 5 n nonzeroEmb) := partTag (k:=2) (fun _ => rfl) h
  have hi {p} (h : p∈part [3] 6 n singleEmb) := partTag (k:=3) (fun _ => rfl) h
  unfold candidates
  repeat rw [Finset.card_union_of_disjoint]
  · simp only [partCard]
  all_goals
    apply Finset.disjoint_left.mpr
    try simp only [Finset.mem_union]
    grind

end BaseSixKaprekar

namespace BaseSixKaprekar

open Classical in
noncomputable def actualFin (n : ℕ) :=
  (Finset.range (6^n)).filter fun x => (n=1 ∨ 6^(n-1)≤x) ∧ actualMap x=x

theorem powerWindow {x n : ℕ} (hx : 0<x) :
    (x<6^n ∧ (n=1 ∨ 6^(n-1)≤x)) ↔ (Nat.digits 6 x).length = n := by
  let l := (Nat.digits 6 x).length
  have hl : 0<l := by
    by_contra! h
    have he : Nat.digits 6 x = [] := List.length_eq_zero_iff.mp (by change l=0;omega)
    have hval := Nat.ofDigits_digits 6 x
    simp [he] at hval
    omega
  have hupper : x<6^l := Nat.lt_base_pow_length_digits (by decide)
  have hlower : 6^l ≤ 6*x := Nat.base_pow_length_digits_le _ _ (by decide) (by omega)
  change _ ↔ l=n
  constructor
  · rintro ⟨hu,hd⟩
    have hn : l≤n := by
      by_contra! h
      have h' : 6^(n+1)≤6^l := Nat.pow_le_pow_right (by decide) h
      rw [pow_succ] at h'
      omega
    rcases hd with rfl | hd
    · omega
    · by_contra! h
      have h' : 6^l ≤ 6^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · rintro rfl
    refine ⟨hupper,Or.inr ?_⟩
    have h : l = (l-1)+1 := by omega
    rw [h,pow_succ] at hlower
    omega

theorem actualMem (n x : ℕ) : x ∈ actualFin n ↔
    (x=0 ∧ n=1) ∨ (0<x ∧ actualMap x=x ∧ (Nat.digits 6 x).length=n) := by
  simp only [actualFin,Finset.mem_filter,Finset.mem_range]
  by_cases hx : x=0
  · subst x
    simp [actualMap,ordered]
  · have hn : 0<x := by omega
    have h := powerWindow (n:=n) hn
    tauto

theorem formalCount (ck : Checked) (n : ℕ) :
    (actualFin n).card = (if n=1 then 1 else 0) + (candidates n).card := by
  classical
  let emb : Code ↪ ℕ := ⟨codeValue,codeInjective ck⟩
  let base : Finset ℕ := if n=1 then {0} else ∅
  have baseMem (x : ℕ) : x∈base ↔ x=0 ∧ n=1 := by
    by_cases h : n=1 <;> simp [base,h]
  have candMem (x : ℕ) : x ∈ (candidates n).map emb ↔
      0<x ∧ actualMap x=x ∧ (Nat.digits 6 x).length=n := by
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      exact ⟨valuePos p ck,realizeFixed p ck,(realizeLength p ck).trans ((candidatesMem _ _).mp hp)⟩
    · rintro ⟨hp,hf,hl⟩
      obtain ⟨p,rfl⟩ := represented hp hf ck
      exact Finset.mem_map.mpr ⟨p,(candidatesMem _ _).mpr ((realizeLength p ck).symm.trans hl),rfl⟩
  have sets : actualFin n = base ∪ (candidates n).map emb := by
    ext x
    rw [actualMem,Finset.mem_union,baseMem,candMem]
  have disj : Disjoint base ((candidates n).map emb) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hl hr
    obtain ⟨rfl,_⟩ := (baseMem x).mp hl
    exact Nat.lt_irrefl 0 ((candMem 0).mp hr).1
  rw [sets,Finset.card_union_of_disjoint disj,Finset.card_map]
  by_cases h : n=1 <;> simp [base,h]

end BaseSixKaprekar

namespace BaseSixKaprekar
open PowerSeries

noncomputable def shiftedAux (ws : List ℕ) (k n : ℕ) := if k ≤ n then numBoxes ws (n-k) else 0

theorem coeffShift (ws : List ℕ) (k n : ℕ) :
    coeff n (X^k*boxGF ws) = (shiftedAux ws k n : ℤ) := by
  rw [coeff_X_pow_mul']
  by_cases h : k≤n <;> simp [boxGF,shiftedAux,h]

theorem seriesFromCounts (f : ℕ → ℕ) (hc : ∀ n, f n = (if n=1 then 1 else 0) +
      (shiftedAux [1,3,4] 6 n + shiftedAux [2] 3 n + (shiftedAux [4,2] 5 n + shiftedAux [3] 6 n))) :
    let A := mk fun n => (f n : ℤ)
    A*((X-1)^3*(X+1)^2*(X^2+1)*(X^2+X+1)*(X^4+X^3+X^2+X+1)) =
      X*(-X^14+X^8-X^5+X^4-X^2-X-1) := by
  let A := mk fun n => (f n : ℤ)
  let x : PowerSeries ℤ := X
  let D (k : ℕ) := 1-x^k
  have base : A = x + (x^6*boxGF [1,3,4]+x^3*boxGF [2]+(x^5*boxGF [4,2]+x^6*boxGF [3])) := by
    ext n
    simp only [A,x,coeff_mk,map_add,coeffShift,coeff_X]
    rw [hc n]
    split_ifs <;> push_cast <;> ring
  have s : boxGF [1,3,4]*(D 2*D 4*D 5)=1 := by
    calc _ = ((boxGF [1,3,4]*D 2)*D 4)*D 5 := by ring
         _ = 1 := by rw [boxGF_cons 1 [3,4],boxGF_cons 3 [4],boxGF_cons 4 [],boxGF_nil]
  have t : boxGF [2]*D 3=1 := (boxGF_cons 2 []).trans boxGF_nil
  have u : boxGF [4,2]*(D 5*D 3)=1 := by
    rw [←mul_assoc,boxGF_cons 4 [2],t]
  have v : boxGF [3]*D 4=1 := (boxGF_cons 3 []).trans boxGF_nil
  let M := D 2*D 3*D 4*D 5
  have nonzero : M≠0 := by
    intro hp
    have bad := congrArg (fun p : PowerSeries ℤ => constantCoeff p) hp
    norm_num [M,D,x] at bad
  have e : A*M = (x-1)*M + x^6*D 3 + D 2*D 4 + x^6*D 2*D 3*D 5 := by
    rw [base]
    dsimp [M,D] at *
    linear_combination x^6*(1-x^3)*s + x^3*(1-x^2)*(1-x^4)*(1-x^5)*t +
      x^5*(1-x^2)*(1-x^4)*u + x^6*(1-x^2)*(1-x^3)*(1-x^5)*v
  change A*((x-1)^3*(x+1)^2*(x^2+1)*(x^2+x+1)*(x^4+x^3+x^2+x+1)) =
    x*(-x^14+x^8-x^5+x^4-x^2-x-1)
  apply mul_right_cancel₀ nonzero
  calc (A*((x-1)^3*(x+1)^2*(x^2+1)*(x^2+x+1)*(x^4+x^3+x^2+x+1)))*M =
      (A*M)*((x-1)^3*(x+1)^2*(x^2+1)*(x^2+x+1)*(x^4+x^3+x^2+x+1)) := by ring
    _ = _ := by rw [e];dsimp [M,D];ring

end BaseSixKaprekar

namespace BaseSixKaprekar
open PowerSeries

theorem recurrenceFromSeries (f : ℕ → ℕ)
    (hg : (mk fun n => (f n : ℤ))*((X-1)^3*(X+1)^2*(X^2+1)*(X^2+X+1)*(X^4+X^3+X^2+X+1)) =
        X*(-X^14+X^8-X^5+X^4-X^2-X-1)) (n : ℕ) (hn : 15<n) :
    (f n : ℤ) = -(f (n-1) : ℤ) + f (n-3) + 2*f (n-4) + 2*f (n-5) + f (n-6) -
      f (n-7) - 2*f (n-8) - 2*f (n-9) - f (n-10) + f (n-12) + f (n-13) := by
  let A := mk fun n => (f n : ℤ)
  have e : A*((X-1)^3*(X+1)^2*(X^2+1)*(X^2+X+1)*(X^4+X^3+X^2+X+1)) =
      -A-X^1*A+X^3*A+(2:ℕ) • (X^4*A)+(2:ℕ) • (X^5*A)+X^6*A-
        X^7*A-(2:ℕ) • (X^8*A)-(2:ℕ) • (X^9*A)-X^10*A+X^12*A+X^13*A := by
    simp only [nsmul_eq_mul];norm_num;ring
  have num : (X*(-X^14+X^8-X^5+X^4-X^2-X-1) : PowerSeries ℤ) =
      -X^15+X^9-X^6+X^5-X^3-X^2-X^1 := by ring
  change A*_=_ at hg
  rw [e,num] at hg
  have he := congrArg (coeff n) hg
  simp only [map_sub,map_add,map_neg,map_nsmul,coeff_X_pow_mul',coeff_X_pow,A,coeff_mk] at he
  have low (k : ℕ) (h : k≤15) : k≤n := by omega
  have ne (k : ℕ) (h : k≤15) : n≠k := by omega
  simp only [if_pos (low 1 (by decide)),if_pos (low 3 (by decide)),if_pos (low 4 (by decide)),
    if_pos (low 5 (by decide)),if_pos (low 6 (by decide)),if_pos (low 7 (by decide)),
    if_pos (low 8 (by decide)),if_pos (low 9 (by decide)),if_pos (low 10 (by decide)),
    if_pos (low 12 (by decide)),if_pos (low 13 (by decide)),if_neg (ne 15 (by decide)),
    if_neg (ne 9 (by decide)),if_neg (ne 6 (by decide)),if_neg (ne 5 (by decide)),
    if_neg (ne 3 (by decide)),if_neg (ne 2 (by decide)),if_neg (ne 1 (by decide)),
    nsmul_eq_mul] at he
  norm_num at he
  omega

end BaseSixKaprekar

namespace BaseSixKaprekar

private def block0 : List Key := [([],0),([],1),([],2),([],3),([],4),([],5),([(0,5)],0),([(0,5)],1),([(0,5)],2),([(0,5)],3),([(0,5)],4),([(0,5)],5),([(0,5),(0,4)],0),([(0,5),(0,4)],1),([(0,5),(0,4)],2),([(0,5),(0,4)],3)]
private def block1 : List Key := [([(0,5),(0,4)],4),([(0,5),(0,4),(0,3)],0),([(0,5),(0,4),(0,3)],1),([(0,5),(0,4),(0,3)],2),([(0,5),(0,4),(0,3)],3),([(0,5),(0,4),(0,3),(0,2)],0),([(0,5),(0,4),(0,3),(0,2)],1),([(0,5),(0,4),(0,3),(0,2)],2),([(0,5),(0,4),(0,3),(0,2),(0,1)],0),([(0,5),(0,4),(0,3),(0,2),(0,1)],1),([(0,5),(0,4),(0,3),(0,2),(1,2)],1),([(0,5),(0,4),(0,3),(0,2),(1,2)],2),([(0,5),(0,4),(0,3),(1,3)],1),([(0,5),(0,4),(0,3),(1,3)],2),([(0,5),(0,4),(0,3),(1,3)],3),([(0,5),(0,4),(0,3),(1,3),(1,2)],1)]
private def block2 : List Key := [([(0,5),(0,4),(0,3),(1,3),(1,2)],2),([(0,5),(0,4),(0,3),(1,3),(2,3)],2),([(0,5),(0,4),(0,3),(1,3),(2,3)],3),([(0,5),(0,4),(0,3),(0,1)],0),([(0,5),(0,4),(0,3),(0,1)],1),([(0,5),(0,4),(0,3),(1,2)],1),([(0,5),(0,4),(0,3),(1,2)],2),([(0,5),(0,4),(0,3),(2,3)],2),([(0,5),(0,4),(0,3),(2,3)],3),([(0,5),(0,4),(1,4)],1),([(0,5),(0,4),(1,4)],2),([(0,5),(0,4),(1,4)],3),([(0,5),(0,4),(1,4)],4),([(0,5),(0,4),(1,4),(1,3)],1),([(0,5),(0,4),(1,4),(1,3)],2),([(0,5),(0,4),(1,4),(1,3)],3)]
private def block3 : List Key := [([(0,5),(0,4),(1,4),(1,3),(1,2)],1),([(0,5),(0,4),(1,4),(1,3),(1,2)],2),([(0,5),(0,4),(1,4),(1,3),(2,3)],2),([(0,5),(0,4),(1,4),(1,3),(2,3)],3),([(0,5),(0,4),(1,4),(2,4)],2),([(0,5),(0,4),(1,4),(2,4)],3),([(0,5),(0,4),(1,4),(2,4)],4),([(0,5),(0,4),(1,4),(2,4),(2,3)],2),([(0,5),(0,4),(1,4),(2,4),(2,3)],3),([(0,5),(0,4),(1,4),(2,4),(3,4)],3),([(0,5),(0,4),(1,4),(2,4),(3,4)],4),([(0,5),(0,4),(1,4),(1,2)],1),([(0,5),(0,4),(1,4),(1,2)],2),([(0,5),(0,4),(1,4),(2,3)],2),([(0,5),(0,4),(1,4),(2,3)],3),([(0,5),(0,4),(1,4),(3,4)],3)]
private def block4 : List Key := [([(0,5),(0,4),(1,4),(3,4)],4),([(0,5),(0,4),(0,2)],0),([(0,5),(0,4),(0,2)],1),([(0,5),(0,4),(0,2)],2),([(0,5),(0,4),(0,2),(0,1)],0),([(0,5),(0,4),(0,2),(0,1)],1),([(0,5),(0,4),(0,2),(1,2)],1),([(0,5),(0,4),(0,2),(1,2)],2),([(0,5),(0,4),(1,3)],1),([(0,5),(0,4),(1,3)],2),([(0,5),(0,4),(1,3)],3),([(0,5),(0,4),(1,3),(1,2)],1),([(0,5),(0,4),(1,3),(1,2)],2),([(0,5),(0,4),(1,3),(2,3)],2),([(0,5),(0,4),(1,3),(2,3)],3),([(0,5),(0,4),(2,4)],2)]
private def block5 : List Key := [([(0,5),(0,4),(2,4)],3),([(0,5),(0,4),(2,4)],4),([(0,5),(0,4),(2,4),(2,3)],2),([(0,5),(0,4),(2,4),(2,3)],3),([(0,5),(0,4),(2,4),(3,4)],3),([(0,5),(0,4),(2,4),(3,4)],4),([(0,5),(0,4),(0,1)],0),([(0,5),(0,4),(0,1)],1),([(0,5),(0,4),(1,2)],1),([(0,5),(0,4),(1,2)],2),([(0,5),(0,4),(2,3)],2),([(0,5),(0,4),(2,3)],3),([(0,5),(0,4),(3,4)],3),([(0,5),(0,4),(3,4)],4),([(0,5),(1,5)],1),([(0,5),(1,5)],2)]
private def block6 : List Key := [([(0,5),(1,5)],3),([(0,5),(1,5)],4),([(0,5),(1,5)],5),([(0,5),(1,5),(1,4)],1),([(0,5),(1,5),(1,4)],2),([(0,5),(1,5),(1,4)],3),([(0,5),(1,5),(1,4)],4),([(0,5),(1,5),(1,4),(1,3)],1),([(0,5),(1,5),(1,4),(1,3)],2),([(0,5),(1,5),(1,4),(1,3)],3),([(0,5),(1,5),(1,4),(1,3),(1,2)],1),([(0,5),(1,5),(1,4),(1,3),(1,2)],2),([(0,5),(1,5),(1,4),(1,3),(2,3)],2),([(0,5),(1,5),(1,4),(1,3),(2,3)],3),([(0,5),(1,5),(1,4),(2,4)],2),([(0,5),(1,5),(1,4),(2,4)],3)]
private def block7 : List Key := [([(0,5),(1,5),(1,4),(2,4)],4),([(0,5),(1,5),(1,4),(2,4),(2,3)],2),([(0,5),(1,5),(1,4),(2,4),(2,3)],3),([(0,5),(1,5),(1,4),(2,4),(3,4)],3),([(0,5),(1,5),(1,4),(2,4),(3,4)],4),([(0,5),(1,5),(1,4),(1,2)],1),([(0,5),(1,5),(1,4),(1,2)],2),([(0,5),(1,5),(1,4),(2,3)],2),([(0,5),(1,5),(1,4),(2,3)],3),([(0,5),(1,5),(1,4),(3,4)],3),([(0,5),(1,5),(1,4),(3,4)],4),([(0,5),(1,5),(2,5)],2),([(0,5),(1,5),(2,5)],3),([(0,5),(1,5),(2,5)],4),([(0,5),(1,5),(2,5)],5),([(0,5),(1,5),(2,5),(2,4)],2)]
private def block8 : List Key := [([(0,5),(1,5),(2,5),(2,4)],3),([(0,5),(1,5),(2,5),(2,4)],4),([(0,5),(1,5),(2,5),(2,4),(2,3)],2),([(0,5),(1,5),(2,5),(2,4),(2,3)],3),([(0,5),(1,5),(2,5),(2,4),(3,4)],3),([(0,5),(1,5),(2,5),(2,4),(3,4)],4),([(0,5),(1,5),(2,5),(3,5)],3),([(0,5),(1,5),(2,5),(3,5)],4),([(0,5),(1,5),(2,5),(3,5)],5),([(0,5),(1,5),(2,5),(3,5),(3,4)],3),([(0,5),(1,5),(2,5),(3,5),(3,4)],4),([(0,5),(1,5),(2,5),(3,5),(4,5)],4),([(0,5),(1,5),(2,5),(3,5),(4,5)],5),([(0,5),(1,5),(2,5),(2,3)],2),([(0,5),(1,5),(2,5),(2,3)],3),([(0,5),(1,5),(2,5),(3,4)],3)]
private def block9 : List Key := [([(0,5),(1,5),(2,5),(3,4)],4),([(0,5),(1,5),(2,5),(4,5)],4),([(0,5),(1,5),(2,5),(4,5)],5),([(0,5),(1,5),(1,3)],1),([(0,5),(1,5),(1,3)],2),([(0,5),(1,5),(1,3)],3),([(0,5),(1,5),(1,3),(1,2)],1),([(0,5),(1,5),(1,3),(1,2)],2),([(0,5),(1,5),(1,3),(2,3)],2),([(0,5),(1,5),(1,3),(2,3)],3),([(0,5),(1,5),(2,4)],2),([(0,5),(1,5),(2,4)],3),([(0,5),(1,5),(2,4)],4),([(0,5),(1,5),(2,4),(2,3)],2),([(0,5),(1,5),(2,4),(2,3)],3),([(0,5),(1,5),(2,4),(3,4)],3)]
private def block10 : List Key := [([(0,5),(1,5),(2,4),(3,4)],4),([(0,5),(1,5),(3,5)],3),([(0,5),(1,5),(3,5)],4),([(0,5),(1,5),(3,5)],5),([(0,5),(1,5),(3,5),(3,4)],3),([(0,5),(1,5),(3,5),(3,4)],4),([(0,5),(1,5),(3,5),(4,5)],4),([(0,5),(1,5),(3,5),(4,5)],5),([(0,5),(1,5),(1,2)],1),([(0,5),(1,5),(1,2)],2),([(0,5),(1,5),(2,3)],2),([(0,5),(1,5),(2,3)],3),([(0,5),(1,5),(3,4)],3),([(0,5),(1,5),(3,4)],4),([(0,5),(1,5),(4,5)],4),([(0,5),(1,5),(4,5)],5)]
private def block11 : List Key := [([(0,5),(0,3)],0),([(0,5),(0,3)],1),([(0,5),(0,3)],2),([(0,5),(0,3)],3),([(0,5),(0,3),(0,2)],0),([(0,5),(0,3),(0,2)],1),([(0,5),(0,3),(0,2)],2),([(0,5),(0,3),(0,2),(0,1)],0),([(0,5),(0,3),(0,2),(0,1)],1),([(0,5),(0,3),(0,2),(1,2)],1),([(0,5),(0,3),(0,2),(1,2)],2),([(0,5),(0,3),(1,3)],1),([(0,5),(0,3),(1,3)],2),([(0,5),(0,3),(1,3)],3),([(0,5),(0,3),(1,3),(1,2)],1),([(0,5),(0,3),(1,3),(1,2)],2)]
private def block12 : List Key := [([(0,5),(0,3),(1,3),(2,3)],2),([(0,5),(0,3),(1,3),(2,3)],3),([(0,5),(0,3),(0,1)],0),([(0,5),(0,3),(0,1)],1),([(0,5),(0,3),(1,2)],1),([(0,5),(0,3),(1,2)],2),([(0,5),(0,3),(2,3)],2),([(0,5),(0,3),(2,3)],3),([(0,5),(1,4)],1),([(0,5),(1,4)],2),([(0,5),(1,4)],3),([(0,5),(1,4)],4),([(0,5),(1,4),(1,3)],1),([(0,5),(1,4),(1,3)],2),([(0,5),(1,4),(1,3)],3),([(0,5),(1,4),(1,3),(1,2)],1)]
private def block13 : List Key := [([(0,5),(1,4),(1,3),(1,2)],2),([(0,5),(1,4),(1,3),(2,3)],2),([(0,5),(1,4),(1,3),(2,3)],3),([(0,5),(1,4),(2,4)],2),([(0,5),(1,4),(2,4)],3),([(0,5),(1,4),(2,4)],4),([(0,5),(1,4),(2,4),(2,3)],2),([(0,5),(1,4),(2,4),(2,3)],3),([(0,5),(1,4),(2,4),(3,4)],3),([(0,5),(1,4),(2,4),(3,4)],4),([(0,5),(1,4),(1,2)],1),([(0,5),(1,4),(1,2)],2),([(0,5),(1,4),(2,3)],2),([(0,5),(1,4),(2,3)],3),([(0,5),(1,4),(3,4)],3),([(0,5),(1,4),(3,4)],4)]
private def block14 : List Key := [([(0,5),(2,5)],2),([(0,5),(2,5)],3),([(0,5),(2,5)],4),([(0,5),(2,5)],5),([(0,5),(2,5),(2,4)],2),([(0,5),(2,5),(2,4)],3),([(0,5),(2,5),(2,4)],4),([(0,5),(2,5),(2,4),(2,3)],2),([(0,5),(2,5),(2,4),(2,3)],3),([(0,5),(2,5),(2,4),(3,4)],3),([(0,5),(2,5),(2,4),(3,4)],4),([(0,5),(2,5),(3,5)],3),([(0,5),(2,5),(3,5)],4),([(0,5),(2,5),(3,5)],5),([(0,5),(2,5),(3,5),(3,4)],3),([(0,5),(2,5),(3,5),(3,4)],4)]
private def block15 : List Key := [([(0,5),(2,5),(3,5),(4,5)],4),([(0,5),(2,5),(3,5),(4,5)],5),([(0,5),(2,5),(2,3)],2),([(0,5),(2,5),(2,3)],3),([(0,5),(2,5),(3,4)],3),([(0,5),(2,5),(3,4)],4),([(0,5),(2,5),(4,5)],4),([(0,5),(2,5),(4,5)],5),([(0,5),(0,2)],0),([(0,5),(0,2)],1),([(0,5),(0,2)],2),([(0,5),(0,2),(0,1)],0),([(0,5),(0,2),(0,1)],1),([(0,5),(0,2),(1,2)],1),([(0,5),(0,2),(1,2)],2),([(0,5),(1,3)],1)]
private def block16 : List Key := [([(0,5),(1,3)],2),([(0,5),(1,3)],3),([(0,5),(1,3),(1,2)],1),([(0,5),(1,3),(1,2)],2),([(0,5),(1,3),(2,3)],2),([(0,5),(1,3),(2,3)],3),([(0,5),(2,4)],2),([(0,5),(2,4)],3),([(0,5),(2,4)],4),([(0,5),(2,4),(2,3)],2),([(0,5),(2,4),(2,3)],3),([(0,5),(2,4),(3,4)],3),([(0,5),(2,4),(3,4)],4),([(0,5),(3,5)],3),([(0,5),(3,5)],4),([(0,5),(3,5)],5)]
private def block17 : List Key := [([(0,5),(3,5),(3,4)],3),([(0,5),(3,5),(3,4)],4),([(0,5),(3,5),(4,5)],4),([(0,5),(3,5),(4,5)],5),([(0,5),(0,1)],0),([(0,5),(0,1)],1),([(0,5),(1,2)],1),([(0,5),(1,2)],2),([(0,5),(2,3)],2),([(0,5),(2,3)],3),([(0,5),(3,4)],3),([(0,5),(3,4)],4),([(0,5),(4,5)],4),([(0,5),(4,5)],5),([(0,4)],0),([(0,4)],1)]
private def block18 : List Key := [([(0,4)],2),([(0,4)],3),([(0,4)],4),([(0,4),(0,3)],0),([(0,4),(0,3)],1),([(0,4),(0,3)],2),([(0,4),(0,3)],3),([(0,4),(0,3),(0,2)],0),([(0,4),(0,3),(0,2)],1),([(0,4),(0,3),(0,2)],2),([(0,4),(0,3),(0,2),(0,1)],0),([(0,4),(0,3),(0,2),(0,1)],1),([(0,4),(0,3),(0,2),(1,2)],1),([(0,4),(0,3),(0,2),(1,2)],2),([(0,4),(0,3),(1,3)],1),([(0,4),(0,3),(1,3)],2)]
private def block19 : List Key := [([(0,4),(0,3),(1,3)],3),([(0,4),(0,3),(1,3),(1,2)],1),([(0,4),(0,3),(1,3),(1,2)],2),([(0,4),(0,3),(1,3),(2,3)],2),([(0,4),(0,3),(1,3),(2,3)],3),([(0,4),(0,3),(0,1)],0),([(0,4),(0,3),(0,1)],1),([(0,4),(0,3),(1,2)],1),([(0,4),(0,3),(1,2)],2),([(0,4),(0,3),(2,3)],2),([(0,4),(0,3),(2,3)],3),([(0,4),(1,4)],1),([(0,4),(1,4)],2),([(0,4),(1,4)],3),([(0,4),(1,4)],4),([(0,4),(1,4),(1,3)],1)]
private def block20 : List Key := [([(0,4),(1,4),(1,3)],2),([(0,4),(1,4),(1,3)],3),([(0,4),(1,4),(1,3),(1,2)],1),([(0,4),(1,4),(1,3),(1,2)],2),([(0,4),(1,4),(1,3),(2,3)],2),([(0,4),(1,4),(1,3),(2,3)],3),([(0,4),(1,4),(2,4)],2),([(0,4),(1,4),(2,4)],3),([(0,4),(1,4),(2,4)],4),([(0,4),(1,4),(2,4),(2,3)],2),([(0,4),(1,4),(2,4),(2,3)],3),([(0,4),(1,4),(2,4),(3,4)],3),([(0,4),(1,4),(2,4),(3,4)],4),([(0,4),(1,4),(1,2)],1),([(0,4),(1,4),(1,2)],2),([(0,4),(1,4),(2,3)],2)]
private def block21 : List Key := [([(0,4),(1,4),(2,3)],3),([(0,4),(1,4),(3,4)],3),([(0,4),(1,4),(3,4)],4),([(0,4),(0,2)],0),([(0,4),(0,2)],1),([(0,4),(0,2)],2),([(0,4),(0,2),(0,1)],0),([(0,4),(0,2),(0,1)],1),([(0,4),(0,2),(1,2)],1),([(0,4),(0,2),(1,2)],2),([(0,4),(1,3)],1),([(0,4),(1,3)],2),([(0,4),(1,3)],3),([(0,4),(1,3),(1,2)],1),([(0,4),(1,3),(1,2)],2),([(0,4),(1,3),(2,3)],2)]
private def block22 : List Key := [([(0,4),(1,3),(2,3)],3),([(0,4),(2,4)],2),([(0,4),(2,4)],3),([(0,4),(2,4)],4),([(0,4),(2,4),(2,3)],2),([(0,4),(2,4),(2,3)],3),([(0,4),(2,4),(3,4)],3),([(0,4),(2,4),(3,4)],4),([(0,4),(0,1)],0),([(0,4),(0,1)],1),([(0,4),(1,2)],1),([(0,4),(1,2)],2),([(0,4),(2,3)],2),([(0,4),(2,3)],3),([(0,4),(3,4)],3),([(0,4),(3,4)],4)]
private def block23 : List Key := [([(1,5)],1),([(1,5)],2),([(1,5)],3),([(1,5)],4),([(1,5)],5),([(1,5),(1,4)],1),([(1,5),(1,4)],2),([(1,5),(1,4)],3),([(1,5),(1,4)],4),([(1,5),(1,4),(1,3)],1),([(1,5),(1,4),(1,3)],2),([(1,5),(1,4),(1,3)],3),([(1,5),(1,4),(1,3),(1,2)],1),([(1,5),(1,4),(1,3),(1,2)],2),([(1,5),(1,4),(1,3),(2,3)],2),([(1,5),(1,4),(1,3),(2,3)],3)]
private def block24 : List Key := [([(1,5),(1,4),(2,4)],2),([(1,5),(1,4),(2,4)],3),([(1,5),(1,4),(2,4)],4),([(1,5),(1,4),(2,4),(2,3)],2),([(1,5),(1,4),(2,4),(2,3)],3),([(1,5),(1,4),(2,4),(3,4)],3),([(1,5),(1,4),(2,4),(3,4)],4),([(1,5),(1,4),(1,2)],1),([(1,5),(1,4),(1,2)],2),([(1,5),(1,4),(2,3)],2),([(1,5),(1,4),(2,3)],3),([(1,5),(1,4),(3,4)],3),([(1,5),(1,4),(3,4)],4),([(1,5),(2,5)],2),([(1,5),(2,5)],3),([(1,5),(2,5)],4)]
private def block25 : List Key := [([(1,5),(2,5)],5),([(1,5),(2,5),(2,4)],2),([(1,5),(2,5),(2,4)],3),([(1,5),(2,5),(2,4)],4),([(1,5),(2,5),(2,4),(2,3)],2),([(1,5),(2,5),(2,4),(2,3)],3),([(1,5),(2,5),(2,4),(3,4)],3),([(1,5),(2,5),(2,4),(3,4)],4),([(1,5),(2,5),(3,5)],3),([(1,5),(2,5),(3,5)],4),([(1,5),(2,5),(3,5)],5),([(1,5),(2,5),(3,5),(3,4)],3),([(1,5),(2,5),(3,5),(3,4)],4),([(1,5),(2,5),(3,5),(4,5)],4),([(1,5),(2,5),(3,5),(4,5)],5),([(1,5),(2,5),(2,3)],2)]
private def block26 : List Key := [([(1,5),(2,5),(2,3)],3),([(1,5),(2,5),(3,4)],3),([(1,5),(2,5),(3,4)],4),([(1,5),(2,5),(4,5)],4),([(1,5),(2,5),(4,5)],5),([(1,5),(1,3)],1),([(1,5),(1,3)],2),([(1,5),(1,3)],3),([(1,5),(1,3),(1,2)],1),([(1,5),(1,3),(1,2)],2),([(1,5),(1,3),(2,3)],2),([(1,5),(1,3),(2,3)],3),([(1,5),(2,4)],2),([(1,5),(2,4)],3),([(1,5),(2,4)],4),([(1,5),(2,4),(2,3)],2)]
private def block27 : List Key := [([(1,5),(2,4),(2,3)],3),([(1,5),(2,4),(3,4)],3),([(1,5),(2,4),(3,4)],4),([(1,5),(3,5)],3),([(1,5),(3,5)],4),([(1,5),(3,5)],5),([(1,5),(3,5),(3,4)],3),([(1,5),(3,5),(3,4)],4),([(1,5),(3,5),(4,5)],4),([(1,5),(3,5),(4,5)],5),([(1,5),(1,2)],1),([(1,5),(1,2)],2),([(1,5),(2,3)],2),([(1,5),(2,3)],3),([(1,5),(3,4)],3),([(1,5),(3,4)],4)]
private def block28 : List Key := [([(1,5),(4,5)],4),([(1,5),(4,5)],5),([(0,3)],0),([(0,3)],1),([(0,3)],2),([(0,3)],3),([(0,3),(0,2)],0),([(0,3),(0,2)],1),([(0,3),(0,2)],2),([(0,3),(0,2),(0,1)],0),([(0,3),(0,2),(0,1)],1),([(0,3),(0,2),(1,2)],1),([(0,3),(0,2),(1,2)],2),([(0,3),(1,3)],1),([(0,3),(1,3)],2),([(0,3),(1,3)],3)]
private def block29 : List Key := [([(0,3),(1,3),(1,2)],1),([(0,3),(1,3),(1,2)],2),([(0,3),(1,3),(2,3)],2),([(0,3),(1,3),(2,3)],3),([(0,3),(0,1)],0),([(0,3),(0,1)],1),([(0,3),(1,2)],1),([(0,3),(1,2)],2),([(0,3),(2,3)],2),([(0,3),(2,3)],3),([(1,4)],1),([(1,4)],2),([(1,4)],3),([(1,4)],4),([(1,4),(1,3)],1),([(1,4),(1,3)],2)]
private def block30 : List Key := [([(1,4),(1,3)],3),([(1,4),(1,3),(1,2)],1),([(1,4),(1,3),(1,2)],2),([(1,4),(1,3),(2,3)],2),([(1,4),(1,3),(2,3)],3),([(1,4),(2,4)],2),([(1,4),(2,4)],3),([(1,4),(2,4)],4),([(1,4),(2,4),(2,3)],2),([(1,4),(2,4),(2,3)],3),([(1,4),(2,4),(3,4)],3),([(1,4),(2,4),(3,4)],4),([(1,4),(1,2)],1),([(1,4),(1,2)],2),([(1,4),(2,3)],2),([(1,4),(2,3)],3)]
private def block31 : List Key := [([(1,4),(3,4)],3),([(1,4),(3,4)],4),([(2,5)],2),([(2,5)],3),([(2,5)],4),([(2,5)],5),([(2,5),(2,4)],2),([(2,5),(2,4)],3),([(2,5),(2,4)],4),([(2,5),(2,4),(2,3)],2),([(2,5),(2,4),(2,3)],3),([(2,5),(2,4),(3,4)],3),([(2,5),(2,4),(3,4)],4),([(2,5),(3,5)],3),([(2,5),(3,5)],4),([(2,5),(3,5)],5)]
private def block32 : List Key := [([(2,5),(3,5),(3,4)],3),([(2,5),(3,5),(3,4)],4),([(2,5),(3,5),(4,5)],4),([(2,5),(3,5),(4,5)],5),([(2,5),(2,3)],2),([(2,5),(2,3)],3),([(2,5),(3,4)],3),([(2,5),(3,4)],4),([(2,5),(4,5)],4),([(2,5),(4,5)],5),([(0,2)],0),([(0,2)],1),([(0,2)],2),([(0,2),(0,1)],0),([(0,2),(0,1)],1),([(0,2),(1,2)],1)]
private def block33 : List Key := [([(0,2),(1,2)],2),([(1,3)],1),([(1,3)],2),([(1,3)],3),([(1,3),(1,2)],1),([(1,3),(1,2)],2),([(1,3),(2,3)],2),([(1,3),(2,3)],3),([(2,4)],2),([(2,4)],3),([(2,4)],4),([(2,4),(2,3)],2),([(2,4),(2,3)],3),([(2,4),(3,4)],3),([(2,4),(3,4)],4),([(3,5)],3)]
private def block34 : List Key := [([(3,5)],4),([(3,5)],5),([(3,5),(3,4)],3),([(3,5),(3,4)],4),([(3,5),(4,5)],4),([(3,5),(4,5)],5),([(0,1)],0),([(0,1)],1),([(1,2)],1),([(1,2)],2),([(2,3)],2),([(2,3)],3),([(3,4)],3),([(3,4)],4),([(4,5)],4),([(4,5)],5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem keyEnumeration : keys 0 5 5 =
  block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 := by decide +kernel

set_option maxHeartbeats 0 in
theorem correctEveryKey {k : Key} (hk : k ∈ keys 0 5 5) : Correct k := by
  have H : ∀ k ∈ keys 0 5 5, Correct k := by
    rw [keyEnumeration]
    simp only [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31, block32, block33, block34, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    repeat' constructor
    all_goals
      intro m z hm hz
      norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
        inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega
  exact H k hk
end BaseSixKaprekar

open BaseSixKaprekar PowerSeries OMA.S_oeis_a165066

theorem OMA.solution : type_of% @OMA.S_oeis_a165066.main := by
  have kapEq (x : ℕ) : kap x = actualMap x := by
    unfold kap actualMap ordered
    rw [sortedOutput]
  have aEq (n : ℕ) : a n = (actualFin n).card := by simp only [a,actualFin,kapEq]
  have hcount (n : ℕ) : a n = (if n=1 then 1 else 0) +
      (shiftedAux [1,3,4] 6 n + shiftedAux [2] 3 n +
        (shiftedAux [4,2] 5 n + shiftedAux [3] 6 n)) := by
    rw [aEq,formalCount (fun _ h => correctEveryKey h),candidatesCard]
    rfl
  have g := seriesFromCounts a hcount
  have h0 : a 0=0 := by rw [hcount];rfl
  refine ⟨recurrenceFromSeries a g,?_⟩
  have e : (fun n => if n=0 then (0:ℤ) else (a n:ℤ)) = fun n => (a n:ℤ) := by
    funext n
    by_cases hn : n=0 <;> simp [hn,h0]
  rw [e];exact g
