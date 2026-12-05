import OMAStatements.S_oeis_a334811

/-!
# The shortest overlap-free binary words with a prescribed number of periods

STATUS: NEW. For every n ≥ 4, the minimum length of a binary overlap-free
word with exactly n periods, counting its length as a period, is
(17 * 4^(n-3) + 4) / 6. Jeffrey Shallit proposed this value in OEIS A334811.
Gabric, Rampersad and Shallit gave the candidate words in Lemma 18 and
Corollary 19 and asked for a proof of minimality in Remark 21.

The lower bound desubstitutes through the Thue–Morse morphism, keeping
track of the five letters at each end and whether the whole word is an
overlap. Finite arithmetic certificates verify all initial and transition
inequalities. An affine recurrence verifies the same bounds for unbounded
period counts. The upper bound formalizes the earlier construction.

Sources: https://oeis.org/A334811 and https://arxiv.org/abs/2005.11718.
The registered statement was contributed by @jagraj28.
-/

namespace ShortOverlap
open OMA.S_oeis_a334811

abbrev Word := List Bool

def morph (w : Word) : Word := w.flatMap (fun c => [c,!c])

def trim (l r : Bool) (w : Word) : Word :=
  (w.drop l.toNat).take (w.length-l.toNat-r.toNat)

@[simp] theorem morph_length (w : Word) : (morph w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [morph] at ih ⊢; omega

def nearFree (w : Word) : Prop :=
  ∀ u v z : Word, w = u++z++v → z.length < w.length → OverlapFree z

/-- Proper positive period and hence a nonempty proper border. -/
def borders (w : Word) : ℕ :=
  ((Finset.Ico 1 w.length).filter (IsPeriod w)).card

/-- Prefix and suffix of length five, in the natural reading order. -/
def ends (w : Word) : Word × Word := (w.take 5, w.drop (w.length-5))

theorem periods_eq {w : Word} (h : 0<w.length) : numPeriods w = borders w+1 := by
  have seteq : Finset.Icc 1 w.length = insert w.length (Finset.Ico 1 w.length) := by
    ext x; simp; omega
  have full : IsPeriod w w.length := by simp [IsPeriod]
  simp [numPeriods,seteq,Finset.filter_insert,full,borders]

theorem free_near {w : Word} (h : OverlapFree w) : nearFree w := by
  rintro u v z rfl _ ⟨a,b,x,c,rfl⟩
  apply h
  exact ⟨u++a,b++v,x,c,by simp [List.append_assoc]⟩

end ShortOverlap

namespace ShortOverlap
open OMA.S_oeis_a334811

def occurrence (w : Word) (i p : ℕ) :=
  0 < p ∧ i+2*p < w.length ∧ ∀ j ≤ p, w[i+j]? = w[i+p+j]?

def slice (w : Word) (i n : ℕ) := (w.drop i).take n

private theorem cut (w : Word) (i n : ℕ) :
    slice w i n ++ w.drop (i+n) = w.drop i := by
  simp [slice,← List.drop_drop]

private theorem deref {w : Word} {i n j : ℕ} (h : j<n) :
    (slice w i n)[j]? = w[i+j]? := by simp [slice,h]

private theorem indices_of_factor (u v x : Word) (a : Bool) :
    occurrence (u++(a::x)++(a::x)++[a]++v) u.length (x.length+1) := by
  let b := a::x
  have bl : b.length=x.length+1 := rfl
  refine ⟨by omega,by simp; omega,?_⟩
  intro j h
  change (u ++ b ++ b ++ [a] ++ v)[u.length+j]? = (u ++ b ++ b ++ [a] ++ v)[u.length+(x.length+1)+j]?
  simp only [List.append_assoc,List.getElem?_append_right (show u.length≤u.length+j by omega),
    List.getElem?_append_right (show u.length≤u.length+(x.length+1)+j by omega),
    Nat.add_sub_cancel_left]
  rw [show u.length+(x.length+1)+j-u.length=b.length+j by omega]
  rw [List.getElem?_append_right (show b.length≤b.length+j by omega),Nat.add_sub_cancel_left]
  by_cases hlt : j<b.length
  · rw [List.getElem?_append_left hlt,List.getElem?_append_left hlt]
  · have e : j=b.length := by omega
    subst j
    simp [b]

theorem free_iff_occurrence (w : Word) :
    OverlapFree w ↔ ∀ i p, ¬ occurrence w i p := by
  constructor
  · intro free i p
    rintro ⟨pos,bd,copy⟩
    have same : slice w i p = slice w (i+p) p := by
      apply List.ext_getElem?
      intro j
      by_cases lt : j<p
      · simpa only [deref lt] using copy j lt.le
      · simp [slice,lt]
    have slen : (slice w i p).length = p := by simp [slice];omega
    obtain ⟨a,x,hx⟩ : ∃ a x, slice w i p = a::x := by
      cases e : slice w i p with
      | nil => simp [e] at slen; omega
      | cons a x => exact ⟨_,_,rfl⟩
    have fst : w[i]?=some a := by simpa [hx] using (deref (w:=w) (i:=i) (n:=p) (j:=0) pos).symm
    have atEnd : w[i+p+p]? = some a := by
      calc _ = w[i+p]? := (copy p le_rfl).symm
           _ = w[i]? := by simpa using (copy 0 (Nat.zero_le p)).symm
           _ = _ := fst
    have last : slice w (i+p+p) 1 = [a] := by
      apply List.ext_getElem?
      rintro (_|j)
      · simpa only [deref (Nat.zero_lt_succ 0),Nat.add_zero,List.getElem?_cons_zero] using atEnd
      · simp [slice]
    apply free
    refine ⟨w.take i,w.drop (i+p+p+1),x,a,?_⟩
    conv_lhs =>
      rw [←List.take_append_drop i w,←cut w i p,←cut w (i+p) p,←cut w (i+p+p) 1]
    rw [←same,hx,last]
    simp [List.append_assoc]
  · intro h ⟨u,v,x,a,eqn⟩
    subst w
    exact h _ _ (indices_of_factor u v x a)

theorem morph_even (w : Word) (i : ℕ) : (morph w)[2*i]?=w[i]? := by
  induction w generalizing i with
  | nil => simp [morph]
  | cons c w ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [morph,Nat.mul_succ] using ih i

theorem morph_odd (w : Word) (i : ℕ) : (morph w)[2*i+1]?=(w[i]?).map (!·) := by
  induction w generalizing i with
  | nil => simp [morph]
  | cons c w ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [morph,Nat.mul_succ] using ih i

def letter (w : Word) (i : ℕ) := (w[i]?).getD false

private theorem morph_bits (w : Word) (i : ℕ) (hi : i < (morph w).length) :
    letter (morph w) i = if i%2=0 then letter w (i/2) else !(letter w (i/2)) := by
  have hb : i/2 < w.length := by rw [morph_length] at hi;omega
  by_cases ev : i%2=0
  · simp only [ev,if_true,letter]
    conv_lhs => rw [show i=2*(i/2) by omega,morph_even]
  · simp only [ev,if_false,letter]
    conv_lhs => rw [show i=2*(i/2)+1 by omega,morph_odd]
    simp [List.getElem?_eq_getElem hb]

private theorem opposite (w : Word) {k : ℕ} (e : k%2=0) (bd : k+1 < (morph w).length) :
    letter (morph w) (k+1) = !(letter (morph w) k) := by
  rw [morph_bits w (k+1) bd,morph_bits w k (by omega)]
  simp [e,show (k+1)%2≠0 by omega,show (k+1)/2=k/2 by omega]

/-- Thue's morphism preserves the absence of overlaps. -/
theorem morph_free {w : Word} (free : OverlapFree w) : OverlapFree (morph w) := by
  rw [free_iff_occurrence]
  rintro i p ⟨pos,bd,per⟩
  have L (j : ℕ) (hj : j≤p) : letter (morph w) (i+j) = letter (morph w) (i+p+j) :=
    congrArg (fun o : Option Bool => o.getD false) (per j hj)
  by_cases ev : p%2=0
  · apply (free_iff_occurrence w).mp free (i/2) (p/2)
    have nb : i+2*p < 2*w.length := by simpa using bd
    refine ⟨by omega,by omega,?_⟩
    intro j hj
    have h := L (2*j) (by omega)
    rw [morph_bits _ _ (by omega), morph_bits _ _ (by omega)] at h
    rw [show (i+p+2*j)%2=(i+2*j)%2 by omega,
      show (i+2*j)/2=i/2+j by omega,
      show (i+p+2*j)/2=i/2+p/2+j by omega] at h
    have eqn : letter w (i/2+j) = letter w (i/2+p/2+j) := by
      split at h
      · exact h
      · exact Bool.not_inj h
    unfold letter at eqn
    rw [List.getElem?_eq_getElem (by omega : i/2+j < w.length),
      List.getElem?_eq_getElem (by omega : i/2+p/2+j < w.length)] at eqn ⊢
    simpa using eqn
  · have adj (j : ℕ) (hj : j<p) :
        letter (morph w) (i+(j+1)) = !(letter (morph w) (i+j)) := by
      by_cases edge : (i+j)%2=0
      · simpa [Nat.add_assoc] using opposite w edge (by omega)
      · rw [L _ (by omega),L _ (by omega)]
        simpa [Nat.add_assoc] using opposite w (k:=i+p+j) (by omega) (by omega)
    have alt (j : ℕ) (hj : j≤p) : letter (morph w) (i+j) =
        if j%2=0 then letter (morph w) i else !(letter (morph w) i) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [adj j (by omega),ih (by omega)]
        by_cases e : j%2=0
        · simp [e,show (j+1)%2≠0 by omega]
        · simp [e,show (j+1)%2=0 by omega]
    have u := L 0 (by omega)
    simp only [Nat.add_zero,alt p le_rfl,ev,if_false] at u
    cases e : letter (morph w) i <;> simp [e] at u
end ShortOverlap

namespace ShortOverlap
open OMA.S_oeis_a334811 Finset

private theorem morph_period {w : Word} {p : ℕ} (h : IsPeriod w p) :
    IsPeriod (morph w) (2*p) := by
  intro i hi
  rw [morph_length] at hi
  have per := h (i/2) (by omega)
  by_cases ev : i%2=0
  · rw [show i+2*p=2*(i/2+p) by omega,morph_even]
    conv_lhs => rw [show i=2*(i/2) by omega,morph_even]
    exact per
  · rw [show i+2*p=2*(i/2+p)+1 by omega,morph_odd]
    conv_lhs => rw [show i=2*(i/2)+1 by omega,morph_odd]
    rw [per]

def grow (w : Word) : Word := trim true true (morph (morph w))
theorem grow_len (w : Word) : (grow w).length=4*w.length-2 := by simp [grow,trim];omega
private theorem grow_at (w : Word) {i : ℕ} (hi : i < (grow w).length) :
    (grow w)[i]?=(morph (morph w))[1+i]? := by
  rw [grow_len] at hi
  change (((morph (morph w)).drop 1).take ((morph (morph w)).length-1-1))[i]? = _
  rw [List.getElem?_take,if_pos (by simp;omega),List.getElem?_drop]

private theorem grow_period {w : Word} {p : ℕ} (h : IsPeriod w p) :
    IsPeriod (grow w) (4*p) := by
  intro i hi
  have len := grow_len w
  rw [grow_at w (by omega),grow_at w (by omega)]
  have hh := morph_period (morph_period h)
  simpa only [show 2*(2*p)=4*p by omega,Nat.add_assoc] using
    hh (1+i) (by simp;omega)

private theorem grow_free {w : Word} (free : OverlapFree w) : OverlapFree (grow w) := by
  rw [free_iff_occurrence]
  rintro i p ⟨pp,b,comp⟩
  apply (free_iff_occurrence _).mp (morph_free (morph_free free)) (1+i) p
  have len := grow_len w
  refine ⟨pp,by simp;omega,?_⟩
  intro j hj
  have eqn:=comp j hj
  rw [grow_at w (by omega),grow_at w (by omega)] at eqn
  simpa only [Nat.add_assoc] using eqn

def sameEnds (w : Word) : Prop := w[0]?=w[w.length-1]?

private theorem grow_ends {w : Word} (hw : 2 ≤ w.length) (he : sameEnds w) : sameEnds (grow w) := by
  have len := grow_len w
  unfold sameEnds at he ⊢
  rw [grow_at w (by omega),grow_at w (by omega),show 1+0=2*0+1 by decide,morph_odd]
  have z : (morph w)[0]?=w[0]? := morph_even w 0
  rw [z]
  rw [show 1+((grow w).length-1) = 2*(2*(w.length-1)+1) by omega,morph_even,morph_odd]
  rw [he]

private def pp (w : Word) := (Ico 1 w.length).filter (IsPeriod w)

private theorem grow_borders {w : Word} (hw : 2 ≤ w.length) (he : sameEnds w) :
    borders w + 1 ≤ borders (grow w) := by
  let S := (pp w).image (fun p => 4*p)
  let L := (grow w).length
  have len : L=4*w.length-2 := grow_len w
  have inj : Function.Injective (fun p:ℕ => 4*p) := by intro a b h;change 4*a=4*b at h;omega
  have fresh : L-1 ∉ S := by
    rintro h
    obtain ⟨p,_,eqn⟩:=mem_image.mp h
    omega
  have incl : insert (L-1) S ⊆ pp (grow w) := by
    intro x h
    rcases mem_insert.mp h with rfl|hx
    · apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨by change 1≤L-1;omega,by change L-1<L;omega⟩,?_⟩
      intro i hi
      change i<L-(L-1) at hi
      have : i=0 := by omega
      subst i
      simpa [L,sameEnds] using grow_ends hw he
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨r,per⟩ := mem_filter.mp hp
      obtain ⟨one,lt⟩ := mem_Ico.mp r
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by change 4*p<L;omega⟩,grow_period per⟩
  have card := card_le_card incl
  rw [card_insert_of_notMem fresh,card_image_of_injective _ inj] at card
  exact card

def seed : Word := [false,false,true,false,false,true,true,false,false,true,false,false]

private theorem seed_free : OverlapFree seed := by
  apply (free_iff_occurrence _).mpr
  intro i p hit
  have small : i < 12 ∧ p < 12 := by
    obtain ⟨_,b,_⟩ := hit
    change i+2*p<12 at b
    omega
  have test : ∀ i < 12, ∀ p < 12, ¬ occurrence seed i p := by unfold occurrence; decide +kernel
  exact test i small.1 p small.2 hit

theorem attaining (b : ℕ) (hb : 3 ≤ b) :
    ∃ w : Word, OverlapFree w ∧ b ≤ borders w ∧ 6*w.length=17*4^(b-2)+4 := by
  suffices ∃ w : Word, OverlapFree w ∧ b ≤ borders w ∧ 6*w.length=17*4^(b-2)+4 ∧ 2≤w.length ∧ sameEnds w by
    obtain ⟨w,h,n,l,_⟩:=this
    exact ⟨w,h,n,l⟩
  induction b, hb using Nat.le_induction with
  | base => exact ⟨seed,seed_free,by decide +kernel,by decide,by decide,by unfold sameEnds;decide⟩
  | succ b hb ih =>
    obtain ⟨w,free,bc,lc,hw,he⟩:=ih
    have len:=grow_len w
    refine ⟨grow w,grow_free free,by have := grow_borders hw he;omega,?_,by omega,grow_ends hw he⟩
    rw [show b+1-2=(b-2)+1 by omega,pow_succ]
    omega
end ShortOverlap

namespace ShortOverlap
open OMA.S_oeis_a334811

theorem shortest_of_lower
    (lowerBound : ∀ w : Word, OverlapFree w → 3 ≤ borders w →
      17*4^(borders w-2)+4 ≤ 6*w.length) :
    type_of% @OMA.S_oeis_a334811.main := by
  intro n hn
  let b := n-1
  have hb : 3≤b := by dsimp [b]; omega
  obtain ⟨w,free,count,att⟩ := attaining b hb
  have sharp := lowerBound w free (by omega)
  have exactCount : borders w = b := by
    by_contra! diff
    have elt : b-2 < borders w-2 := by omega
    have := (Nat.pow_lt_pow_right (by decide : 1<4) elt)
    omega
  have pos : 0<w.length := by
    by_contra! z
    omega
  have countW : numPeriods w = n := by
    rw [periods_eq pos,exactCount]
    dsimp [b]; omega
  let T := {L : ℕ | ∃ x : Word, x.length=L ∧ OverlapFree x ∧ numPeriods x=n}
  have wmem : w.length ∈ T := ⟨w,rfl,free,countW⟩
  have ne : T.Nonempty := ⟨_,wmem⟩
  have hi := csInf_le (OrderBot.bddBelow T) wmem
  obtain ⟨x,xlen,xfree,xcount⟩ := Nat.sInf_mem ne
  have xpos : 0<x.length := by
    by_contra! z
    have xx : x=[] := List.length_eq_zero_iff.mp (by omega)
    subst x
    simp [numPeriods] at xcount
    omega
  rw [periods_eq xpos] at xcount
  have ex : borders x=b := by dsimp [b]; omega
  have sharpX := lowerBound x xfree (by omega)
  rw [ex,xlen] at sharpX
  change 6*sInf T=_
  rw [show n-3=b-2 by dsimp [b];omega]
  omega

end ShortOverlap

namespace ShortOverlap
open OMA.S_oeis_a334811

private def block5 (b : Bool) : Word := [b,b,!b,b,b]
private def forbidden : List Word :=
  [[false,false,false],[true,true,true],[false,true,false,true,false],
   [true,false,true,false,true],block5 false,block5 true]
private def Safe (w : Word) : Prop := ∀ f ∈ forbidden, ¬f <:+: w
private instance (w : Word) : Decidable (Safe w) := by unfold Safe; infer_instance
private theorem Safe.sub {u v : Word} (h : Safe v) (hu : u <:+: v) : Safe u :=
  fun _ hf hin => h _ hf (hin.trans hu)

private def aligned : Word → Bool
  | a::b::w => (a != b) && aligned w
  | _ => true

private theorem stencil : ∀ a b c d e f g : Bool,
    Safe [a,b,c,d,e,f,g] →
    aligned [a,b,c,d,e] = aligned [c,d,e,f,g] := by decide
private theorem either6 : ∀ a b c d e f : Bool, Safe [a,b,c,d,e,f] →
    aligned [a,b,c,d,e] = true ∨ aligned [b,c,d,e,f] = true := by decide
private theorem edge6 : ∀ a b c d e f : Bool, Safe [a,b,c,d,e,f] →
    aligned [a,b,c,d,e] = true → aligned [a,b,c,d,e,f] = true := by decide

private theorem sync : ∀ w : Word, Safe w → aligned (w.take 5) = true → aligned w = true
  | a::b::c::d::e::f::g::rest, h, hi => by
    have h7 : Safe [a,b,c,d,e,f,g] := h.sub (List.infix_append_left (l₂:=rest))
    have h5 : aligned [c,d,e,f,g] = true := (stencil a b c d e f g h7).symm.trans hi
    have htail := sync (c::d::e::f::g::rest) (h.sub (List.infix_append_right (l₁:=[a,b]))) h5
    have hab : (a != b) = true := (Bool.and_eq_true_iff.mp hi).1
    exact Bool.and_eq_true_iff.mpr ⟨hab,htail⟩
  | [a,b,c,d,e,f], h, hi => edge6 a b c d e f h hi
  | [], _, hi => hi
  | [_], _, hi => hi
  | [_,_], _, hi => hi
  | [_,_,_], _, hi => hi
  | [_,_,_,_], _, hi => hi
  | [_,_,_,_,_], _, hi => hi

private theorem pad : ∀ w : Word, aligned w = true →
    ∃ (y z : Word), morph y = w++z ∧ z.length ≤ 1
  | [], _ => ⟨[],[],rfl,by decide⟩
  | [a], _ => ⟨[a],[!a],rfl,by simp⟩
  | a::b::w, h => by
    obtain ⟨hab, hw⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨y,z,hy,hz⟩ := pad w hw
    have hb : b = !a := by cases a <;> cases b <;> simp_all
    exact ⟨a::y,z,by simp [morph, ←hb] at hy ⊢; exact hy,hz⟩

private theorem trim_pad {w z : Word} (hz : z.length ≤ 1) :
    trim false (decide (z.length=1)) (w++z) = w := by
  unfold trim
  by_cases h : z.length=1
  · simp [h]
  · have : z=[] := List.length_eq_zero_iff.mp (by omega)
    simp [this]

private theorem sync_word (w : Word) (h : Safe w) (hn : 6≤w.length) :
    ∃ (l r : Bool) (y : Word), w=trim l r (morph y) := by
  obtain ⟨a,b,c,d,e,f,s,rfl⟩ : ∃ a b c d e f s, w=a::b::c::d::e::f::s := by
    rcases w with _|⟨a,w⟩
    · simp_all
    rcases w with _|⟨b,w⟩
    · simp_all
    rcases w with _|⟨c,w⟩
    · simp_all
    rcases w with _|⟨d,w⟩
    · simp_all
    rcases w with _|⟨e,w⟩
    · simp_all
    rcases w with _|⟨f,w⟩
    · simp_all
    exact ⟨_,_,_,_,_,_,_,rfl⟩
  rcases either6 a b c d e f (h.sub (List.infix_append_left (l₂:=s))) with h0|h1
  · obtain ⟨y,z,hy,hz⟩ := pad _ (sync _ h h0)
    exact ⟨false,_,y,by rw [hy,trim_pad hz]⟩
  · obtain ⟨y,z,hy,hz⟩ := pad _ (sync (b::c::d::e::f::s)
      (h.sub (List.infix_append_right (l₁:=[a]))) h1)
    refine ⟨true,decide (z.length=1),(!a)::y,?_⟩
    change _ = trim true _ ((!a)::(!(!a))::morph y)
    rw [hy, Bool.not_not]
    unfold trim
    by_cases he : z.length=1
    · simp [he]
    · have : z=[] := List.length_eq_zero_iff.mp (by omega)
      simp [this]

private theorem bad_seven (p c q : Bool) : ¬OverlapFree ([p]++block5 c++[q]) := by
  intro h
  by_cases hp : p=c
  · subst p
    exact h ⟨[],[!c,c,c,q],[],c,rfl⟩
  by_cases hq : q=c
  · subst q
    exact h ⟨[p,c,c,!c],[],[],c,rfl⟩
  have p' : p=(!c) := by cases p <;> cases c <;> simp_all
  have q' : q=(!c) := by cases q <;> cases c <;> simp_all
  subst p; subst q
  exact h ⟨[],[],[c,c],!c,rfl⟩

private theorem short_free {w u : Word} (h : nearFree w) (hn : 27≤w.length)
    (hu : u <:+: w) (hl : u.length≤7) : OverlapFree u := by
  obtain ⟨p,q,hpq⟩ := hu
  exact h p q u hpq.symm (by omega)

private theorem short_forbidden {w : Word} (h : nearFree w) (hn : 27≤w.length)
    (hnone : ∀ c, ¬block5 c <:+: w) : Safe w := by
  have trip (c : Bool) : ¬[c,c,c] <:+: w :=
    fun hi => short_free h hn hi (by simp) ⟨[],[],[],c,rfl⟩
  have alt (c : Bool) : ¬[c,!c,c,!c,c] <:+: w :=
    fun hi => short_free h hn hi (by simp) ⟨[],[],[!c],c,rfl⟩
  intro f hf
  simp only [forbidden, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact trip false
  · exact trip true
  · exact alt false
  · exact alt true
  · exact hnone false
  · exact hnone true

private theorem no_inside {w : Word} (h : nearFree w) (hn : 27≤w.length)
    {u v : Word} {c : Bool} (hu : u≠[]) (hv : v≠[]) (he : w=u++block5 c++v) : False := by
  obtain ⟨pre,p,hp⟩ := (List.eq_nil_or_concat u).resolve_left hu
  rw [List.concat_eq_append] at hp
  cases v with
  | nil => exact hv rfl
  | cons q post =>
    have hi : ([p]++block5 c++[q]) <:+: w :=
      ⟨pre,post,by rw [he,hp]; simp [List.append_assoc]⟩
    exact bad_seven p c q (short_free h hn hi (by simp [block5]))

private theorem no_long_border {w : Word} (h : nearFree w) (hn : 27≤w.length)
    {c : Bool} (hend : w.take 5=block5 c ∨ w.drop (w.length-5)=block5 c)
    {j : ℕ} (hj : 6≤j) (hjn : j<w.length) (hb : w.take j=w.drop (w.length-j)) : False := by
  have hfirst : (w.take j).length=j := by simp [Nat.min_eq_left (by omega : j≤w.length)]
  rcases hend with head|tail
  · have hfrag : (w.drop (w.length-j)).take 5=block5 c := by
      rw [←hb,List.take_take,Nat.min_eq_left (by omega),head]
    apply no_inside h hn (u:=w.take (w.length-j)) (v:=(w.drop (w.length-j)).drop 5) (c:=c)
    · intro he; have := congrArg List.length he; simp at this; omega
    · intro he; have he' := congrArg List.length he; simp at he'; omega
    · rw [←hfrag,List.append_assoc,List.take_append_drop,List.take_append_drop]
  · have hfrag : (w.take j).drop (j-5)=block5 c := by
      rw [hb,List.drop_drop,show w.length-j+(j-5)=w.length-5 by omega,tail]
    apply no_inside h hn (u:=(w.take j).take (j-5)) (v:=w.drop j) (c:=c)
    · intro he; have he' := congrArg List.length he; simp [hfirst] at he';omega
    · intro he; have he' := congrArg List.length he; simp at he';omega
    · rw [←hfrag,List.take_append_drop,List.take_append_drop]

private theorem free_of_no_long {w : Word} (h : nearFree w) (hn : 27≤w.length)
    (hb : ∀ j, 6≤j → j<w.length → w.take j ≠ w.drop (w.length-j)) : OverlapFree w := by
  rintro ⟨u,v,x,a,hw⟩
  let z : Word := (a::x)++(a::x)++[a]
  have hz : w=u++z++v := by simpa [z,List.append_assoc] using hw
  have hnz : ¬OverlapFree z := fun hf => hf ⟨[],[],x,a,by simp [z]⟩
  have hzlen : w.length=z.length := by
    have he := congrArg List.length hz
    simp only [List.length_append] at he
    have nh : ¬z.length<w.length := fun hlt => hnz (h u v z hz hlt)
    omega
  have hwz : w=z := by
    have he := congrArg List.length hz
    simp only [List.length_append] at he
    have hu : u=[] := List.length_eq_zero_iff.mp (by omega)
    have hv : v=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [hu,hv] using hz
  rw [hwz] at hn hb
  simp only [z,List.length_append,List.length_cons,List.length_nil] at hn
  let u := a::x
  have hen : z.length-(u.length+1)=u.length := by simp [z,u];omega
  apply hb (u.length+1) (by simp [u];omega) (by simp [z,u])
  rw [hen]
  change (u++u++[a]).take (u.length+1)=(u++u++[a]).drop u.length
  rw [List.append_assoc,List.drop_left,List.take_append]
  simp [u]

theorem dichotomy (w : Word) (h : nearFree w) (hn : 27≤w.length) :
    (∃ (l r : Bool) (y : Word), w=trim l r (morph y)) ∨
    (OverlapFree w ∧ (let (u,v):=ends w
      (u=[false,false,true,false,false] ∨ u=[true,true,false,true,true] ∨
       v=[false,false,true,false,false] ∨ v=[true,true,false,true,true]) ∧
       ∀ j, 6≤j → j<w.length → w.take j ≠ w.drop (w.length-j))) := by
  by_cases hs : ∀ c, ¬block5 c <:+: w
  · exact Or.inl (sync_word w (short_forbidden h hn hs) (by omega))
  · push Not at hs
    obtain ⟨c,u,v,hx⟩ := hs
    have he : w.take 5=block5 c ∨ w.drop (w.length-5)=block5 c := by
      by_cases hu : u=[]
      · subst u; rw [←hx]; left; simp [block5]
      by_cases hv : v=[]
      · subst v; rw [←hx]; right; simp [block5,List.length_append]
      exact False.elim (no_inside h hn hu hv hx.symm)
    have border : ∀ j, 6≤j → j<w.length → w.take j ≠ w.drop (w.length-j) :=
      fun _ hj hjn hb => no_long_border h hn he hj hjn hb
    refine Or.inr ⟨free_of_no_long h hn border,?_,border⟩
    rcases he with he|he <;> cases c <;> simp_all [block5]

end ShortOverlap

namespace ShortOverlap
open OMA.S_oeis_a334811

theorem local_near (w : Word) : nearFree w ↔
    ∀ i p, occurrence w i p → 2*p+1=w.length := by
  constructor
  · intro nh i p ⟨pos,bd,copy⟩
    by_contra he
    let v := (w.drop i).take (2*p+1)
    have vlen : v.length=2*p+1 := by simp [v];omega
    have vfree : OverlapFree v := by
      apply nh (w.take i) ((w.drop i).drop (2*p+1)) v
      · simp [v,List.append_assoc]
      · omega
    apply (free_iff_occurrence v).mp vfree 0 p
    refine ⟨pos,by omega,?_⟩
    intro j hj
    have h1 : j<2*p+1 := by omega
    have h2 : p+j<2*p+1 := by omega
    simpa [v,h1,h2,Nat.add_assoc] using copy j hj
  · intro loc u v z hword hz
    apply (free_iff_occurrence z).mpr
    intro i p ho
    obtain ⟨pos,bd,copy⟩ := ho
    suffices occurrence w (u.length+i) p by have := loc _ _ this;omega
    subst w
    refine ⟨pos,by simp;omega,?_⟩
    intro j hj
    have h1 : i+j < z.length := by omega
    have h2 : i+p+j < z.length := by omega
    simpa only [List.append_assoc,Nat.add_assoc,List.getElem?_append_right
      (show u.length≤u.length+(i+j) by omega),List.getElem?_append_right
      (show u.length≤u.length+(i+(p+j)) by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left h1,List.getElem?_append_left (show i+(p+j)<z.length by omega)]
      using (show z[i+j]? = z[i+p+j]? from copy j hj)

private theorem copy_image {w : Word} {i p j : ℕ} (h : occurrence w i p) (hj : j≤2*p+1) :
    (morph w)[2*i+j]? = (morph w)[2*i+2*p+j]? := by
  have hq := h.2.2 (j/2) (by omega)
  have ev : j=2*(j/2) ∨ j=2*(j/2)+1 := by omega
  rcases ev with he|he
  · rw [show 2*i+j=2*(i+j/2) by omega,show 2*i+2*p+j=2*(i+p+j/2) by omega,
        morph_even,morph_even]
    exact hq
  · rw [show 2*i+j=2*(i+j/2)+1 by omega,show 2*i+2*p+j=2*(i+p+j/2)+1 by omega,
        morph_odd,morph_odd,hq]

private theorem cut_len (l r : Bool) (w : Word) :
    (trim l r (morph w)).length=2*w.length-l.toNat-r.toNat := by
  simp [trim]

private theorem copy_child {w : Word} {i p : ℕ} (ho : occurrence w i p) (l r : Bool)
    (e : ℕ) (he : e≤1) (hl : l.toNat≤2*i+e) (hr : 2*i+e+4*p<2*w.length-r.toNat) :
    occurrence (trim l r (morph w)) (2*i+e-l.toNat) (2*p) := by
  have hp := ho.1
  refine ⟨by omega,by rw [cut_len];omega,?_⟩
  intro j hj
  have h1 : 2*i+e-l.toNat+j < 2*w.length-l.toNat-r.toNat := by omega
  have h2 : 2*i+e-l.toNat+2*p+j < 2*w.length-l.toNat-r.toNat := by omega
  simp only [trim,morph_length,List.getElem?_take_of_lt h1,List.getElem?_take_of_lt h2,
    List.getElem?_drop]
  convert copy_image (j:=e+j) ho (by omega) using 1 <;> congr 1 <;> omega

theorem descent_type {w : Word} (l r : Bool) (h : nearFree (trim l r (morph w)))
    (hn : 10≤w.length) : nearFree w ∧ (¬OverlapFree w → (l || r)=true) ∧
      (OverlapFree (trim l r (morph w)) ↔ OverlapFree w ∨ l=r) := by
  have lh : l.toNat≤1 := by cases l <;> decide
  have rh : r.toNat≤1 := by cases r <;> decide
  have child := (local_near _).mp h
  have parent : nearFree w := by
    apply (local_near w).mpr
    intro i p ho
    have hb := ho.2.1
    by_contra hn'
    let e := if i=0 then l.toNat else 0
    have he : e≤1 := by dsimp [e];split <;> omega
    have hl : l.toNat≤2*i+e := by dsimp [e];split <;> omega
    have hr : 2*i+e+4*p<2*w.length-r.toNat := by dsimp [e];split <;> omega
    have hy := child _ _ (copy_child ho l r e he hl hr)
    rw [cut_len] at hy
    omega
  have occ {i p} (ho : occurrence w i p) : i=0 ∧ 2*p+1=w.length :=
    ⟨by have := (local_near w).mp parent _ _ ho;have := ho.2.1;omega,
     (local_near w).mp parent _ _ ho⟩
  have ex (hf : ¬OverlapFree w) : ∃ i p, occurrence w i p := by
    rw [free_iff_occurrence] at hf
    simpa only [not_forall,not_not] using hf
  have nozero : ¬OverlapFree w → (l || r)=true := by
    intro hf
    obtain ⟨i,p,ho⟩ := ex hf
    obtain ⟨rfl,hsize⟩ := occ ho
    cases l <;> cases r <;> try rfl
    have ly := child _ _ (copy_child ho false false 0 (by decide) (by simp) (by simp;omega))
    simp [cut_len] at ly
    omega
  refine ⟨parent,nozero,?_⟩
  constructor
  · intro free
    by_contra noth
    push Not at noth
    obtain ⟨i,p,ho⟩ := ex noth.1
    obtain ⟨rfl,hsize⟩ := occ ho
    apply (free_iff_occurrence _).mp free _ _
    apply copy_child ho l r l.toNat lh (by simp)
    cases l <;> cases r <;> simp_all <;> omega
  · rintro (hw|he)
    · have hf := morph_free hw
      intro bad
      have sub : trim l r (morph w) <:+: morph w :=
        (List.take_prefix ..).isInfix.trans (List.drop_suffix ..).isInfix
      obtain ⟨u,v,eqn⟩ := sub
      obtain ⟨u',v',x,a,hx⟩ := bad
      exact hf ⟨u++u',v'++v,x,a,by rw [←eqn,hx];simp [List.append_assoc]⟩
    · subst r
      apply (free_iff_occurrence _).mpr
      intro i p ho
      have hy := child _ _ ho
      rw [cut_len] at hy
      cases l <;> simp at hy <;> omega

end ShortOverlap

namespace ShortOverlap.Certificate

def profiles : Array (Array ℕ) := #[
  #[0,0,0,0,0,0,0],
  #[0,0,0,12,0,0,0],
  #[12,0,0,0,0,0,0],
  #[0,18,0,0,0,0,0],
  #[0,12,0,0,0,0,0],
  #[13,0,0,0,0,0,0],
  #[0,0,15,0,0,0,0],
  #[15,0,0,0,0,0,0],
  #[0,0,11,0,0,0,0],
  #[0,14,0,0,0,0,0],
  #[0,10,0,0,0,0,0],
  #[10,0,0,0,0,0,0],
  #[0,11,37,93,365,1453,5805],
  #[0,11,23,75,187,731,2907],
  #[0,0,25,0,0,0,0],
  #[0,11,23,55,191,735,2911],
  #[0,12,38,94,366,1454,5806],
  #[0,0,14,20,72,184,728],
  #[12,16,52,188,732,2908,11612],
  #[0,0,10,36,92,364,1452],
  #[10,22,74,186,730,2906,11610],
  #[0,0,10,22,54,190,734],
  #[0,0,15,39,95,367,1455],
  #[0,0,13,0,0,0,0],
  #[0,15,21,73,185,729,2905],
  #[0,13,21,53,189,733,2909],
  #[0,0,17,0,0,0,0],
  #[11,21,73,185,729,2905,11609],
  #[0,0,11,27,99,371,1459],
  #[0,0,12,18,46,182,726],
  #[12,12,70,182,726,2902,11606],
  #[0,10,20,72,184,728,2904],
  #[0,10,26,98,370,1458,5810],
  #[0,13,19,47,183,727,2903],
  #[0,13,19,71,183,727,2903],
  #[0,11,15,51,187,731,2907],
  #[0,0,11,37,93,365,1453],
  #[0,10,22,90,362,1450,5802],
  #[0,0,10,14,50,186,730],
  #[0,11,21,73,185,729,2905],
  #[0,0,11,23,91,363,1451],
  #[0,0,10,24,92,364,1452],
  #[0,10,22,74,186,730,2906],
  #[0,10,22,54,190,734,2910],
  #[0,0,12,38,94,366,1454],
  #[0,14,20,72,184,728,2904],
  #[0,0,12,16,52,188,732],
  #[0,0,14,20,48,184,728],
  #[0,12,24,76,188,732,2908],
  #[0,0,10,22,74,186,730],
  #[0,0,12,28,100,372,1460],
  #[0,0,16,40,96,368,1456],
  #[0,0,12,24,56,192,736]]
def profileIndex : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,1,0,2,0,3,0,0,0,0,0,4,0,0,0,5,0,6,0,7,0,0,0,0,0,0,0,0,0,8,0,5,0,8,0,0,0,9,0,0,0,0,0,10,0,10,0,11,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,8,0,12,0,13,14,0,0,0,0,15,0,0,0,16,0,17,0,18,0,0,0,0,0,0,0,0,0,19,0,20,0,21,0,0,0,22,23,0,0,0,0,24,0,25,26,5,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,6,0,27,0,28,0,0,0,0,0,24,0,0,0,20,0,29,0,30,0,0,0,0,0,0,0,0,0,31,0,32,0,17,0,0,0,13,14,0,0,0,0,33,0,34,23,5,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,8,0,35,0,34,23,0,0,0,0,36,0,0,0,18,0,31,0,37,0,0,0,0,0,0,0,0,0,38,0,30,0,19,0,0,0,25,26,0,0,0,0,39,0,40,0,7,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,10,0,41,0,42,0,0,0,0,0,43,0,0,0,12,0,34,23,35,0,0,0,0,0,0,0,0,0,40,0,27,0,25,26,0,0,44,0,0,0,0,0,45,0,46,0,2,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,3,0,45,0,47,0,0,0,0,0,48,0,0,0,24,0,28,0,39,0,0,0,0,0,0,0,0,0,34,23,33,0,13,14,0,0,49,0,0,0,0,0,50,0,42,0,10,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,9,0,43,0,49,0,0,0,0,0,51,0,0,0,15,0,13,14,36,0,0,0,0,0,0,0,0,0,25,26,24,0,22,23,0,0,52,0,0,0,0,0,48,0,44,0,4,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,4,0,44,0,48,0,0,0,0,0,52,0,0,0,22,23,24,0,25,26,0,0,0,0,0,0,0,0,36,0,13,14,15,0,0,0,51,0,0,0,0,0,49,0,43,0,9,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,10,0,42,0,50,0,0,0,0,0,49,0,0,0,13,14,33,0,34,23,0,0,0,0,0,0,0,0,39,0,28,0,24,0,0,0,48,0,0,0,0,0,47,0,45,0,3,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,2,0,46,0,45,0,0,0,0,0,44,0,0,0,25,26,27,0,40,0,0,0,0,0,0,0,0,0,35,0,34,23,12,0,0,0,43,0,0,0,0,0,42,0,41,0,10,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,7,0,40,0,39,0,0,0,0,0,25,26,0,0,19,0,30,0,38,0,0,0,0,0,0,0,0,0,37,0,31,0,18,0,0,0,36,0,0,0,0,0,34,23,35,0,8,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,5,0,34,23,33,0,0,0,0,0,13,14,0,0,17,0,32,0,31,0,0,0,0,0,0,0,0,0,30,0,29,0,20,0,0,0,24,0,0,0,0,0,28,0,27,0,6,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,5,0,25,26,24,0,0,0,0,0,22,23,0,0,21,0,20,0,19,0,0,0,0,0,0,0,0,0,18,0,17,0,16,0,0,0,15,0,0,0,0,0,13,14,12,0,8,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,11,0,10,0,10,0,0,0,0,0,9,0,0,0,8,0,5,0,8,0,0,0,0,0,0,0,0,0,7,0,6,0,5,0,0,0,4,0,0,0,0,0,3,0,2,0,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
end ShortOverlap.Certificate

namespace ShortOverlap.Certificate
abbrev S := Fin 2048
def code (w : Word) : ℕ := w.foldl (fun n c => 2*n+c.toNat) 0
def key (u v : Word) (bad : Bool) : S :=
  ⟨(64*code u+2*code v+bad.toNat)%2048, Nat.mod_lt _ (by decide)⟩
def decode (n : ℕ) : Word := (List.range 5).map fun i => n.testBit (4-i)
def left (s : S) := decode (s.val/64)
def right (s : S) := decode (s.val/2%32)
def bad (s : S) := s.val.testBit 0
def newLeft (s : S) (l : Bool) := (((morph (left s)).drop l.toNat).take 5)
def newRight (s : S) (r : Bool) := (((morph (right s)).drop (5-r.toNat)).take 5)
def cuts (l r : Bool) := l.toNat+r.toNat
def dest (s : S) (l r : Bool) := key (newLeft s l) (newRight s r) (bad s && decide (cuts l r=1))
def eligible (s : S) (l r : Bool) := !bad s || l || r
def extras (s : S) (l r : Bool) : ℕ := (List.range 4).countP fun i =>
  decide ((i+1)%2 ≠ cuts l r%2) &&
    decide ((newLeft s l).take (i+1) = (newRight s r).drop (5-(i+1)))
def lost (s : S) (l r : Bool) : ℕ :=
  (l && r && decide ((left s).head? = (right s).getLast?)).toNat
def row (s : S) (b : ℕ) : ℕ :=
  (profiles[profileIndex[s.val]?.getD 0]?.getD #[])[b]?.getD 0
def possible (s : S) (b : ℕ) : Bool := decide (0 < row s (min b 5))
def slope (s : S) : ℤ := (row s 6 : ℤ)-row s 5
def offset (s : S) : ℤ := 4*(row s 5 : ℤ)-row s 6
def price (s : S) (b : ℕ) : ℤ :=
  if b<5 then 3*(row s b : ℤ) else slope s*4^(b-5)+offset s
def Valid (s : S) (b n : ℕ) : Prop := possible s b = true ∧ price s b ≤ 3*(n:ℤ)

def smallEdge (s t : S) (a d k b : ℕ) : Bool :=
  !possible s b || decide (b+a<d) ||
    (possible t (b+a-d) && decide (price t (b+a-d)+3*k ≤ 2*price s b))
def bigEdge (s t : S) (a d k : ℕ) : Bool :=
  !possible s 8 || (possible t (8+a-d) &&
    decide (slope t*4^(3+a-d) ≤ 2*slope s*4^3) &&
    decide (price t (8+a-d)+3*k ≤ 2*price s 8))
def edgeTests (s t : S) (a d k : ℕ) : Bool :=
  decide (d≤1) && (List.range 8).all (smallEdge s t a d k) && bigEdge s t a d k
def outputTests (s : S) : Bool :=
  bad s || (((List.range 5).all fun i => !possible s (i+3) ||
      decide ((17:ℤ)*4^(i+1)+4 ≤ 2*price s (i+3))) &&
    (!possible s 8 || (decide ((17:ℤ)*4^6 ≤ 2*slope s*4^3) &&
      decide ((17:ℤ)*4^6+4 ≤ 2*price s 8))))
def allTests (s : S) : Bool := outputTests s &&
  [false,true].all fun l => [false,true].all fun r => !eligible s l r ||
    edgeTests s (dest s l r) (extras s l r) (lost s l r) (cuts l r)

end ShortOverlap.Certificate

namespace ShortOverlap.Certificate

private theorem encode5 (w : Word) (h : w.length=5) :
    code w < 32 ∧ decode (code w) = w := by
  rcases w with _|⟨a,w⟩ <;> simp_all
  rcases w with _|⟨b,w⟩ <;> simp_all
  rcases w with _|⟨c,w⟩ <;> simp_all
  rcases w with _|⟨d,w⟩ <;> simp_all
  rcases w with _|⟨e,w⟩ <;> simp_all
  obtain rfl : w=[] := by assumption
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem key_parts {u v : Word} (hu : u.length=5) (hv : v.length=5) (e : Bool) :
    left (key u v e)=u ∧ right (key u v e)=v ∧ bad (key u v e)=e := by
  obtain ⟨a,A⟩:=encode5 u hu
  obtain ⟨b,B⟩:=encode5 v hv
  have ee:e.toNat≤1 := by cases e <;> decide
  have H : 64*code u+2*code v+e.toNat <2048 := by omega
  simp only [key,left,right,bad,Nat.mod_eq_of_lt H,Nat.testBit_zero]
  refine ⟨?_,?_,?_⟩
  · rw [show (64*code u+2*code v+e.toNat)/64=code u by omega,A]
  · rw [show (64*code u+2*code v+e.toNat)/2%32=code v by omega,B]
  · cases e <;> simp <;> omega

end ShortOverlap.Certificate

namespace ShortOverlap.Certificate

set_option maxRecDepth 4096 in
private theorem tail_possible (s : S) {n : ℕ} (hn : 5≤n) : possible s n=possible s 8 := by
  simp [possible,min_eq_right hn]
set_option maxRecDepth 4096 in
private theorem tail_price (s : S) {n : ℕ} (hn : 5≤n) (u : ℕ) :
    price s (n+u) = (slope s*4^(n-5))*(4:ℤ)^u+offset s := by
  simp [price,show ¬n+u<5 by omega,show n+u-5=(n-5)+u by omega,pow_add,mul_assoc]
set_option maxRecDepth 4096 in
private theorem extrapolate {x y v w : ℤ} (h : x≤y) (base : x+v≤y+w) (u : ℕ) :
    x*(4:ℤ)^u+v ≤ y*4^u+w := by
  have p : 1≤(4:ℤ)^u := one_le_pow₀ (by decide)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p)]

set_option maxRecDepth 4096 in
theorem edge_valid {s t : S} {a d k b n : ℕ} (tests : edgeTests s t a d k=true)
    (hv : Valid s b n) (hd : d≤b+a) :
    Valid t (b+a-d) (2*n-k) := by
  obtain ⟨pos,cost⟩:=hv
  simp only [edgeTests,Bool.and_eq_true,decide_eq_true_eq] at tests
  obtain ⟨⟨dam,small⟩,big⟩:=tests
  suffices H : possible t (b+a-d)=true ∧ price t (b+a-d)+3*(k:ℤ)≤2*price s b by
    refine ⟨H.1,?_⟩
    have hh : (2*n:ℤ)-(k:ℤ) ≤ (↑(2*n-k):ℤ) := by omega
    linarith [H.2]
  by_cases hb : b<8
  · have v:=List.all_eq_true.mp small b (List.mem_range.mpr hb)
    simpa [smallEdge,pos,Nat.not_lt_of_ge hd] using v
  obtain ⟨u,rfl⟩ : ∃ u, b=8+u := ⟨b-8,by omega⟩
  have p8 : possible s 8=true := by rw [←tail_possible s (show 5≤8+u by omega)]; exact pos
  simp only [bigEdge,p8,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at big
  have dlo : 5≤8+a-d := by omega
  have hh : 8+u+a-d=(8+a-d)+u := by omega
  rw [hh]
  refine ⟨(tail_possible t (by omega)).trans ((tail_possible t dlo).symm.trans big.1.1),?_⟩
  have eq : 8+a-d-5=3+a-d := by omega
  have cb := big.2
  simp only [price,show ¬8+a-d<5 by omega,show ¬8<5 by decide,if_false,eq] at cb
  have ext := extrapolate (x:=slope t*4^(3+a-d)) (y:=2*slope s*4^3)
    (v:=offset t+3*k) (w:=2*offset s) big.1.2 (by norm_num at cb ⊢; linarith) u
  rw [tail_price t dlo,tail_price s (by decide),eq]
  norm_num at ext ⊢
  linarith

set_option maxRecDepth 4096 in
theorem output_of_test {s : S} {b n : ℕ} (ht : outputTests s=true) (good : bad s=false)
    (hv : Valid s b n) (hb : 3≤b) : 17*4^(b-2)+4≤6*n := by
  obtain ⟨pos,cost⟩:=hv
  simp only [outputTests,good,Bool.false_or,Bool.and_eq_true] at ht
  suffices H : (17:ℤ)*4^(b-2)+4≤2*price s b by
    exact_mod_cast (show (17:ℤ)*4^(b-2)+4≤6*(n:ℤ) by linarith)
  by_cases sm : b<8
  · have h:=List.all_eq_true.mp ht.1 (b-3) (List.mem_range.mpr (by omega))
    simpa [show b-3+3=b by omega,show b-3+1=b-2 by omega,pos] using h
  obtain ⟨u,rfl⟩ : ∃ u,b=8+u:=⟨b-8,by omega⟩
  have p8 : possible s 8=true := by rw [←tail_possible s (show 5≤8+u by omega)]; exact pos
  have h:=ht.2
  simp only [p8,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  have bas:=h.2
  simp [price] at bas
  have ext:=extrapolate (x:=17*4^6) (y:=2*slope s*4^3)
    (v:=4) (w:=2*offset s) h.1 (by norm_num at bas ⊢; linarith) u
  rw [tail_price s (by decide),show 8+u-2=6+u by omega,pow_add]
  norm_num at ext ⊢
  linarith
end ShortOverlap.Certificate

namespace ShortOverlap.Certificate
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
def used (s : S) : Bool := decide ((profileIndex[s.val]?.getD 0)≠0)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
def checkIndex (n : ℕ) : Bool := let s : S := ⟨n%2048, Nat.mod_lt _ (by decide)⟩; !used s || allTests s


set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk0 : (List.range 32).all (fun j => checkIndex (32*0+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk1 : (List.range 32).all (fun j => checkIndex (32*1+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk2 : (List.range 32).all (fun j => checkIndex (32*2+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk3 : (List.range 32).all (fun j => checkIndex (32*3+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk4 : (List.range 32).all (fun j => checkIndex (32*4+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk5 : (List.range 32).all (fun j => checkIndex (32*5+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk6 : (List.range 32).all (fun j => checkIndex (32*6+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk7 : (List.range 32).all (fun j => checkIndex (32*7+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk8 : (List.range 32).all (fun j => checkIndex (32*8+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk9 : (List.range 32).all (fun j => checkIndex (32*9+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk10 : (List.range 32).all (fun j => checkIndex (32*10+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk11 : (List.range 32).all (fun j => checkIndex (32*11+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk12 : (List.range 32).all (fun j => checkIndex (32*12+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk13 : (List.range 32).all (fun j => checkIndex (32*13+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk14 : (List.range 32).all (fun j => checkIndex (32*14+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk15 : (List.range 32).all (fun j => checkIndex (32*15+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk16 : (List.range 32).all (fun j => checkIndex (32*16+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk17 : (List.range 32).all (fun j => checkIndex (32*17+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk18 : (List.range 32).all (fun j => checkIndex (32*18+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk19 : (List.range 32).all (fun j => checkIndex (32*19+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk20 : (List.range 32).all (fun j => checkIndex (32*20+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk21 : (List.range 32).all (fun j => checkIndex (32*21+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk22 : (List.range 32).all (fun j => checkIndex (32*22+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk23 : (List.range 32).all (fun j => checkIndex (32*23+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk24 : (List.range 32).all (fun j => checkIndex (32*24+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk25 : (List.range 32).all (fun j => checkIndex (32*25+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk26 : (List.range 32).all (fun j => checkIndex (32*26+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk27 : (List.range 32).all (fun j => checkIndex (32*27+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk28 : (List.range 32).all (fun j => checkIndex (32*28+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk29 : (List.range 32).all (fun j => checkIndex (32*29+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk30 : (List.range 32).all (fun j => checkIndex (32*30+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk31 : (List.range 32).all (fun j => checkIndex (32*31+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk32 : (List.range 32).all (fun j => checkIndex (32*32+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk33 : (List.range 32).all (fun j => checkIndex (32*33+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk34 : (List.range 32).all (fun j => checkIndex (32*34+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk35 : (List.range 32).all (fun j => checkIndex (32*35+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk36 : (List.range 32).all (fun j => checkIndex (32*36+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk37 : (List.range 32).all (fun j => checkIndex (32*37+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk38 : (List.range 32).all (fun j => checkIndex (32*38+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk39 : (List.range 32).all (fun j => checkIndex (32*39+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk40 : (List.range 32).all (fun j => checkIndex (32*40+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk41 : (List.range 32).all (fun j => checkIndex (32*41+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk42 : (List.range 32).all (fun j => checkIndex (32*42+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk43 : (List.range 32).all (fun j => checkIndex (32*43+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk44 : (List.range 32).all (fun j => checkIndex (32*44+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk45 : (List.range 32).all (fun j => checkIndex (32*45+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk46 : (List.range 32).all (fun j => checkIndex (32*46+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk47 : (List.range 32).all (fun j => checkIndex (32*47+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk48 : (List.range 32).all (fun j => checkIndex (32*48+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk49 : (List.range 32).all (fun j => checkIndex (32*49+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk50 : (List.range 32).all (fun j => checkIndex (32*50+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk51 : (List.range 32).all (fun j => checkIndex (32*51+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk52 : (List.range 32).all (fun j => checkIndex (32*52+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk53 : (List.range 32).all (fun j => checkIndex (32*53+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk54 : (List.range 32).all (fun j => checkIndex (32*54+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk55 : (List.range 32).all (fun j => checkIndex (32*55+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk56 : (List.range 32).all (fun j => checkIndex (32*56+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk57 : (List.range 32).all (fun j => checkIndex (32*57+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk58 : (List.range 32).all (fun j => checkIndex (32*58+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk59 : (List.range 32).all (fun j => checkIndex (32*59+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk60 : (List.range 32).all (fun j => checkIndex (32*60+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk61 : (List.range 32).all (fun j => checkIndex (32*61+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk62 : (List.range 32).all (fun j => checkIndex (32*62+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem chunk63 : (List.range 32).all (fun j => checkIndex (32*63+j)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
private theorem each (i : Fin 64) : (List.range 32).all (fun j => checkIndex (32*i.val+j)) = true := by
  fin_cases i
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31
  · exact chunk32
  · exact chunk33
  · exact chunk34
  · exact chunk35
  · exact chunk36
  · exact chunk37
  · exact chunk38
  · exact chunk39
  · exact chunk40
  · exact chunk41
  · exact chunk42
  · exact chunk43
  · exact chunk44
  · exact chunk45
  · exact chunk46
  · exact chunk47
  · exact chunk48
  · exact chunk49
  · exact chunk50
  · exact chunk51
  · exact chunk52
  · exact chunk53
  · exact chunk54
  · exact chunk55
  · exact chunk56
  · exact chunk57
  · exact chunk58
  · exact chunk59
  · exact chunk60
  · exact chunk61
  · exact chunk62
  · exact chunk63

set_option maxRecDepth 120000 in
set_option maxHeartbeats 7000000 in
theorem passed {s : S} (h : used s=true) : allTests s=true := by
  have a := each ⟨s.val/32, by omega⟩
  have d := List.all_eq_true.mp a (s.val%32) (List.mem_range.mpr (by omega))
  change checkIndex (32*(s.val/32)+s.val%32)=true at d
  rw [show 32*(s.val/32)+s.val%32=s.val by omega] at d
  simpa [checkIndex,Nat.mod_eq_of_lt s.isLt,h] using d
end ShortOverlap.Certificate

namespace ShortOverlap.Certificate
private theorem used_of_valid {s : S} {b n : ℕ} (h : Valid s b n) : used s=true := by
  have h:=h.1
  simp only [used,ne_eq,decide_eq_true_eq]
  intro e
  simp only [possible,row,e,decide_eq_true_eq] at h
  change 0 < (#[0,0,0,0,0,0,0] : Array ℕ)[min b 5]?.getD 0 at h
  generalize hz : min b 5=z at h
  have le : z≤5 := hz ▸ min_le_right b 5
  interval_cases z <;> revert h <;> decide

theorem move_valid {s : S} {b n : ℕ} (l r : Bool) (hel : eligible s l r=true)
    (hv : Valid s b n) (hn : lost s l r≤b+extras s l r) :
    Valid (dest s l r) (b+extras s l r-lost s l r) (2*n-cuts l r) := by
  have T:=passed (used_of_valid hv)
  simp only [allTests,Bool.and_eq_true] at T
  have e:=T.2
  have e':=List.all_eq_true.mp e l (by cases l <;> simp)
  have ee:=List.all_eq_true.mp e' r (by cases r <;> simp)
  exact edge_valid (by simpa [hel] using ee) hv hn

theorem final_bound {s : S} {b n : ℕ} (good : bad s=false) (hv : Valid s b n) (hb : 3≤b) :
    17*4^(b-2)+4≤6*n := by
  have h:=passed (used_of_valid hv)
  simp only [allTests,Bool.and_eq_true] at h
  exact output_of_test h.1 good hv hb
end ShortOverlap.Certificate

namespace ShortOverlap
open OMA.S_oeis_a334811 Finset

theorem trim_morph_len {w : Word} (_hw : 2 ≤ w.length) (l r : Bool) :
    (trim l r (morph w)).length = 2*w.length-l.toNat-r.toNat := by
  cases l <;> cases r <;> simp [trim]

theorem trim_morph_at (w : Word) (l r : Bool) (i : ℕ) (hi : i < (trim l r (morph w)).length) :
    (trim l r (morph w))[i]? = (morph w)[l.toNat+i]? := by
  unfold trim at hi ⊢
  rw [List.getElem?_take,if_pos (by simpa using (lt_of_lt_of_le hi (List.length_take_le ..))),List.getElem?_drop]

theorem trim_even_period {w : Word} (l r : Bool) (hw : 2 ≤ w.length) {p : ℕ}
    (lt : 2*p < (trim l r (morph w)).length) :
    IsPeriod (trim l r (morph w)) (2*p) ↔ IsPeriod w p := by
  have L := trim_morph_len hw l r
  have hl : l.toNat ≤ 1 := by cases l <;> decide
  have hr : r.toNat ≤ 1 := by cases r <;> decide
  constructor
  · intro h i hi
    let t := if i=0 then l.toNat else 0
    have ht : t≤1 := by dsimp [t];split <;> omega
    let j := 2*i+t-l.toNat
    have fits : j < (trim l r (morph w)).length-2*p := by
      dsimp [j,t];split <;> omega
    have idx : l.toNat+j=2*i+t := by dsimp [j,t];split <;> omega
    have per := h j fits
    rw [trim_morph_at _ _ _ _ (by omega),trim_morph_at _ _ _ _ (by omega),
      show l.toNat+(j+2*p)=2*(i+p)+t by omega,idx] at per
    rcases (show t=0 ∨ t=1 by omega) with zero|one
    · simpa only [zero,Nat.add_zero,morph_even] using per
    · simp only [one,morph_odd] at per
      apply_fun (fun z : Option Bool => z.map (!·)) at per
      simpa [Function.comp_def] using per
  · intro h i hi
    rw [trim_morph_at _ _ _ _ (by omega),trim_morph_at _ _ _ _ (by omega)]
    have j := h ((l.toNat+i)/2) (by omega)
    by_cases even : (l.toNat+i)%2=0
    · rw [show l.toNat+(i+2*p)=2*((l.toNat+i)/2+p) by omega,morph_even]
      conv_lhs => rw [show l.toNat+i=2*((l.toNat+i)/2) by omega,morph_even]
      exact j
    · rw [show l.toNat+(i+2*p)=2*((l.toNat+i)/2+p)+1 by omega,morph_odd]
      conv_lhs => rw [show l.toNat+i=2*((l.toNat+i)/2)+1 by omega,morph_odd]
      rw [j]

private theorem cell_flip {w : Word} {l r : Bool} {i : ℕ} (ev : (l.toNat+i)%2=0)
    (bd : i+1 < (trim l r (morph w)).length) :
    letter (trim l r (morph w)) (i+1) = !(letter (trim l r (morph w)) i) := by
  unfold letter
  rw [trim_morph_at w l r _ bd,trim_morph_at w l r _ (by omega)]
  rw [show l.toNat+(i+1)=2*((l.toNat+i)/2)+1 by omega,morph_odd]
  conv_rhs => rw [show l.toNat+i=2*((l.toNat+i)/2) by omega,morph_even]
  have bound : (l.toNat+i)/2 < w.length := by
    simp [trim] at bd
    omega
  simp [List.getElem?_eq_getElem bound]

theorem odd_period_short {w : Word} {l r : Bool} {p : ℕ} (hw : 10 ≤ w.length)
    (hn : nearFree (trim l r (morph w))) (hp : p%2=1) (per : IsPeriod (trim l r (morph w)) p) :
    (trim l r (morph w)).length-p ≤ 4 := by
  let v := trim l r (morph w)
  have L := trim_morph_len (by omega : 2≤w.length) l r
  have hl : l.toNat ≤ 1 := by cases l <;> decide
  have hr : r.toNat ≤ 1 := by cases r <;> decide
  have long : 5 < v.length := by dsimp [v]; omega
  change v.length-p ≤ 4
  by_contra! b
  have adj (j : ℕ) (hj : j<4) : letter v (j+1) = !(letter v j) := by
    by_cases ev : (l.toNat+j)%2=0
    · exact cell_flip ev (by change j+1<v.length;omega)
    · have copy (i : ℕ) (hi : i≤4) : letter v i = letter v (i+p) :=
        congrArg (fun z : Option Bool => z.getD false) (per i (by change i<v.length-p;omega))
      rw [copy (j+1) (by omega),copy j (by omega),show j+1+p=j+p+1 by omega]
      exact cell_flip (by omega) (by change j+p+1<v.length;omega)
  have two (j : ℕ) (hj : j≤2) : v[j]? = v[j+2]? := by
    have e1:=adj j (by omega)
    have e2:=adj (j+1) (by omega)
    rw [e1,Bool.not_not] at e2
    unfold letter at e2
    rw [List.getElem?_eq_getElem (by omega : j+1+1<v.length),List.getElem?_eq_getElem (by omega : j<v.length)] at e2
    rw [List.getElem?_eq_getElem (by omega : j<v.length),List.getElem?_eq_getElem (by omega : j+2<v.length)]
    simpa using e2.symm
  have free : OverlapFree (v.take 5) :=
    hn [] (v.drop 5) (v.take 5) (by simp [v]) (by simp;omega)
  apply (free_iff_occurrence _).mp free 0 2
  refine ⟨by decide,by simp;omega,?_⟩
  intro j hj
  simpa only [Nat.zero_add,List.getElem?_take,if_pos (show j<5 by omega),
    Nat.add_comm 2 j,if_pos (show j+2<5 by omega)] using two j hj
end ShortOverlap

namespace ShortOverlap
open OMA.S_oeis_a334811

theorem short_border_iff (v : Word) {j : ℕ} (hv : 5 ≤ v.length) (hj : j ≤ 5) :
    IsPeriod v (v.length-j) ↔ (ends v).1.take j = (ends v).2.drop (5-j) := by
  change _ ↔ (v.take 5).take j = (v.drop (v.length-5)).drop (5-j)
  rw [List.take_take, min_eq_left hj,List.drop_drop,
    show v.length-5+(5-j)=v.length-j by omega]
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take,List.getElem?_drop]
    split
    · simpa only [Nat.add_comm i (v.length-j)] using (h i (by omega))
    · symm
      apply List.getElem?_eq_none_iff.mpr
      omega
  · intro eqn i hi
    have atI := congrArg (fun u : Word => u[i]?) eqn
    simpa only [List.getElem?_take,List.getElem?_drop,if_pos (show i<j by omega),
      Nat.add_comm (v.length-j) i] using atI

theorem last_period_iff (w : Word) (hw : 5 ≤ w.length) :
    IsPeriod w (w.length-1) ↔ (ends w).1.head? = (ends w).2.getLast? := by
  change _ ↔ (w.take 5).head? = (w.drop (w.length-5)).getLast?
  rw [List.head?_take,List.getLast?_drop,if_neg (by decide : ¬5=0),
    if_neg (by omega : ¬w.length≤w.length-5),List.head?_eq_getElem?,List.getLast?_eq_getElem?]
  constructor
  · intro h
    simpa using h 0 (by omega)
  · intro eqn i hi
    have : i=0 := by omega
    simpa [this] using eqn
end ShortOverlap

namespace ShortOverlap
open OMA.S_oeis_a334811 Finset Certificate

private def properP (w : Word) := (Ico 1 w.length).filter (IsPeriod w)

private theorem mem_properP {w : Word} {p : ℕ} :
    p ∈ properP w ↔ (1 ≤ p ∧ p < w.length) ∧ IsPeriod w p := by simp [properP]

private theorem card_even {w : Word} (hw : 10 ≤ w.length) (l r : Bool) :
    let v := trim l r (morph w)
    ((properP v).filter fun q => q%2=0).card =
      ((properP w).filter fun p => 2*p < v.length).card := by
  dsimp only
  let v := trim l r (morph w)
  have len : v.length = _ := trim_morph_len (by omega : 2≤w.length) l r
  have hl : l.toNat ≤ 1 := by cases l <;> decide
  have hr : r.toNat ≤ 1 := by cases r <;> decide
  symm
  refine card_bij' (fun p _ => 2*p) (fun q _ => q/2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨⟨_,_⟩,per⟩,fit⟩ := (mem_filter.mp hp).imp_left mem_properP.mp
    exact mem_filter.mpr ⟨mem_properP.mpr ⟨⟨by omega,fit⟩,(trim_even_period (w:=w) l r (by omega) fit).mpr per⟩,by omega⟩
  · intro q hq
    obtain ⟨⟨⟨pos,fit⟩,per⟩,ev⟩ := (mem_filter.mp hq).imp_left mem_properP.mp
    change q < v.length at fit
    have eq : 2*(q/2)=q := by omega
    have survive : 2*(q/2)< v.length := by omega
    apply mem_filter.mpr
    refine ⟨mem_properP.mpr ⟨⟨by omega,by omega⟩,(trim_even_period l r (by omega) survive).mp ?_⟩,survive⟩
    simpa only [eq] using per
  · intros; omega
  · intro q hq
    have := (mem_filter.mp hq).2
    omega

private theorem card_lost {w : Word} (hw : 10 ≤ w.length) (s : S) (l r : Bool)
    (last : IsPeriod w (w.length-1) ↔ (left s).head? = (right s).getLast?) :
    ((properP w).filter fun p => ¬ 2*p < (trim l r (morph w)).length).card = lost s l r := by
  rw [trim_morph_len (by omega)]
  have loss : ∀ p ∈ properP w, ¬2*p < 2*w.length-l.toNat-r.toNat ↔
      l=true ∧ r=true ∧ p=w.length-1 := by
    intro p hp
    have := (mem_properP.mp hp).1
    cases l <;> cases r <;> simp <;> omega
  by_cases yes : l=true ∧ r=true ∧ IsPeriod w (w.length-1)
  · obtain ⟨rfl,rfl,lastper⟩ := yes
    have E : ((properP w).filter fun p => ¬2*p < 2*w.length-true.toNat-true.toNat) = {w.length-1} := by
      ext p
      rw [mem_filter,mem_singleton]
      exact ⟨fun ⟨hp,h⟩ => ((loss p hp).mp h).2.2,by
        rintro rfl
        have hp := mem_properP.mpr ⟨⟨by omega,by omega⟩,lastper⟩
        exact ⟨hp,(loss _ hp).mpr ⟨rfl,rfl,rfl⟩⟩⟩
    rw [E]
    simp [lost,last.mp lastper]
  · have E : ((properP w).filter fun p => ¬2*p < 2*w.length-l.toNat-r.toNat) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hp,k⟩:=mem_filter.mp h
      obtain ⟨le,re,pe⟩:=(loss p hp).mp k
      exact yes ⟨le,re,pe ▸ (mem_properP.mp hp).2⟩
    rw [E]
    cases l <;> cases r <;> simp_all [lost]

private theorem count_as_card (f : ℕ → Bool) :
    (List.range 4).countP f = ((range 4).filter fun i => f i=true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter f),
    List.toFinset_filter,List.toFinset_range]

private theorem card_odd {w : Word} (hw : 10 ≤ w.length) (s : S) (l r : Bool)
    (hn : nearFree (trim l r (morph w)))
    (boundaries : ∀ j ≤ 4, IsPeriod (trim l r (morph w)) ((trim l r (morph w)).length-j) ↔
      (newLeft s l).take j = (newRight s r).drop (5-j)) :
    ((properP (trim l r (morph w))).filter fun p => ¬p%2=0).card = extras s l r := by
  let v := trim l r (morph w)
  have len : v.length = _ := trim_morph_len (by omega : 2≤w.length) l r
  have hl : l.toNat ≤ 1 := by cases l <;> decide
  have hr : r.toNat ≤ 1 := by cases r <;> decide
  have parity : v.length%2 = cuts l r%2 := by unfold cuts; omega
  have len10 : 10≤v.length := by omega
  rw [extras, count_as_card]
  apply card_bij' (fun p _ => v.length-p-1) (fun i _ => v.length-(i+1))
  · intro p hp
    obtain ⟨⟨⟨pos,fit⟩,per⟩,odd⟩ := (mem_filter.mp hp).imp_left mem_properP.mp
    change p<v.length at fit
    have small : v.length-p ≤ 4 := odd_period_short hw hn (by omega) per
    have bp : v.length-(v.length-p)=p := by omega
    have eq := (boundaries (v.length-p) small).mp (bp.symm ▸ per)
    simp only [mem_filter,mem_range,Bool.and_eq_true,decide_eq_true_eq]
    rw [show v.length-p-1+1=v.length-p by omega]
    exact ⟨by omega,by omega,eq⟩
  · intro i hi
    simp only [mem_filter,mem_range,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨small,par,e⟩:=hi
    have per := (boundaries (i+1) (by omega)).mpr e
    apply mem_filter.mpr
    exact ⟨mem_properP.mpr ⟨⟨by omega,by change v.length-(i+1)<v.length; omega⟩,per⟩,by omega⟩
  · intro p hp
    have h := (mem_properP.mp (mem_filter.mp hp).1).1
    change 1≤p ∧ p<v.length at h
    omega
  · intro i hi
    have h := mem_range.mp (mem_filter.mp hi).1
    omega

theorem count_transfer_of_ends {w : Word} (s : S) (l r : Bool) (hw : 10 ≤ w.length)
    (hn : nearFree (trim l r (morph w)))
    (last : IsPeriod w (w.length-1) ↔ (left s).head? = (right s).getLast?)
    (bounds : ∀ j ≤ 4, IsPeriod (trim l r (morph w)) ((trim l r (morph w)).length-j) ↔
      (newLeft s l).take j = (newRight s r).drop (5-j)) :
    borders (trim l r (morph w)) + lost s l r = borders w + extras s l r := by
  let v := trim l r (morph w)
  have child := card_filter_add_card_filter_not (s:=properP v) (fun p => p%2=0)
  have parent := card_filter_add_card_filter_not (s:=properP w) (fun p => 2*p<v.length)
  have even := card_even hw l r
  have odd := card_odd hw s l r hn bounds
  have lostCard := card_lost hw s l r last
  change (properP v).card + _ = (properP w).card + _
  dsimp only [v] at *
  omega

theorem count_transfer {w : Word} (s : S) (l r : Bool) (hw : 10 ≤ w.length)
    (hn : nearFree (trim l r (morph w)))
    (pl : left s = (ends w).1) (pr : right s = (ends w).2)
    (cl : newLeft s l = (ends (trim l r (morph w))).1)
    (cr : newRight s r = (ends (trim l r (morph w))).2) :
    borders (trim l r (morph w)) + lost s l r = borders w + extras s l r := by
  apply count_transfer_of_ends s l r hw hn
  · rw [pl,pr]
    exact last_period_iff w (by omega)
  · intro j hj
    rw [cl,cr]
    apply short_border_iff _ _ (by omega)
    rw [trim_morph_len (by omega)]
    have hl : l.toNat≤1 := by cases l <;> decide
    have hr : r.toNat≤1 := by cases r <;> decide
    omega

end ShortOverlap

namespace ShortOverlap.Certificate

private theorem morph_append (u v : Word) : morph (u++v) = morph u ++ morph v := by
  simp [morph]

theorem ends_move (w : Word) (hw : 10 ≤ w.length) (l r b : Bool) :
    let s := key (ends w).1 (ends w).2 b
    newLeft s l=(ends (trim l r (morph w))).1 ∧
      newRight s r=(ends (trim l r (morph w))).2 := by
  let v := trim l r (morph w)
  have vl : v.length = 2*w.length-l.toNat-r.toNat := trim_morph_len (by omega) l r
  have hl : l.toNat ≤ 1 := by cases l <;> decide
  have hr : r.toNat ≤ 1 := by cases r <;> decide
  have front : (ends w).1.length=5 := by simp [ends];omega
  have back : (ends w).2.length=5 := by simp [ends];omega
  obtain ⟨leftside,rightside,_⟩ := key_parts front back b
  have headPart (i : ℕ) (hi : i < 10) : (morph w)[i]?=(morph (w.take 5))[i]? := by
    conv_lhs => rw [←List.take_append_drop 5 w,morph_append]
    rw [List.getElem?_append_left (by simp;omega)]
  have tailPart (i : ℕ) : (morph w)[2*(w.length-5)+i]?=(morph (w.drop (w.length-5)))[i]? := by
    let N := w.length-5
    change (morph w)[2*N+i]?=_
    have hl : (morph (w.take N)).length = 2*N := by simp [N]
    conv_lhs => rw [←List.take_append_drop N w,morph_append]
    rw [List.getElem?_append_right (by omega),hl,Nat.add_sub_cancel_left]
  constructor
  · change ((morph (left _)).drop l.toNat).take 5 = v.take 5
    rw [leftside]
    apply List.ext_getElem?
    intro i
    by_cases hi : i<5
    · rw [List.getElem?_take, List.getElem?_take, if_pos hi, if_pos hi, List.getElem?_drop,
        trim_morph_at _ _ _ _ (by change i<v.length;omega)]
      exact (headPart _ (by omega)).symm
    · rw [List.getElem?_take,List.getElem?_take,if_neg hi,if_neg hi]
  · change ((morph (right _)).drop (5-r.toNat)).take 5 = v.drop (v.length-5)
    rw [rightside]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take,List.getElem?_drop]
    by_cases hi : i<5
    · rw [if_pos hi,List.getElem?_drop,
        trim_morph_at _ _ _ _ (by change v.length-5+i<v.length;omega)]
      rw [show l.toNat+(v.length-5+i) = 2*(w.length-5)+(5-r.toNat+i) by omega,tailPart]
      rfl
    · rw [if_neg hi]
      symm
      apply List.getElem?_eq_none_iff.mpr
      simp only [List.length_drop]
      omega
end ShortOverlap.Certificate

namespace ShortOverlap.Certificate
open OMA.S_oeis_a334811
@[simp] theorem code_snoc (w : Word) (a : Bool) : code (w++[a])=2*code w+a.toNat := by
  simp [code,List.foldl_append]
theorem code_append (w v : Word) : code (w++v)=code w*2^v.length+code v := by
  induction v using List.reverseRecOn with
  | nil => simp [code]
  | append_singleton v a ih =>
    rw [←List.append_assoc,code_snoc,ih,code_snoc]
    simp [pow_succ]; ring

theorem code_lt (w : Word) : code w<2^w.length := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w a ih =>
    simp [pow_succ]
    cases a <;> simp <;> omega

theorem code_inj {u v : Word} (h : u.length=v.length) (e : code u=code v) : u=v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | append_singleton u a ih =>
    induction v using List.reverseRecOn with
    | nil => simp at h
    | append_singleton v b _ =>
      simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at h
      simp only [code_snoc] at e
      have ab : a=b := by cases a <;> cases b <;> simp_all <;> omega
      subst b
      have uv := ih h (by omega)
      rw [uv]

theorem code_split (w : Word) (j : ℕ) :
    code (w.take j)=code w/2^(w.length-j) ∧
    code (w.drop j)=code w%2^(w.length-j) := by
  have L := code_lt (w.drop j)
  simp only [List.length_drop] at L
  have H := code_append (w.take j) (w.drop j)
  rw [List.take_append_drop,List.length_drop] at H
  let A:=code (w.take j)
  let B:=code (w.drop j)
  let M:=2^(w.length-j)
  have lo : B<M := L
  have hm : 0<M := by dsimp [M]; positivity
  change code w=A*M+B at H
  change A=code w/M ∧ B=code w%M
  rw [H,Nat.mul_comm A M,Nat.mul_add_div hm,Nat.div_eq_of_lt lo,Nat.mul_add_mod,Nat.mod_eq_of_lt lo]
  simp

theorem period_match {w : Word} {p : ℕ} (hp : p≤w.length) :
    IsPeriod w p ↔ w.take (w.length-p)=w.drop p := by
  unfold IsPeriod
  constructor
  · intro h; apply List.ext_getElem?; intro i
    by_cases hi : i<w.length-p
    · simp only [List.getElem?_take,hi,if_true,List.getElem?_drop]; simpa only [Nat.add_comm p i] using h i hi
    · have out : w.length≤p+i := by omega
      simp [hi]
  · intro h i hi
    simpa only [List.getElem?_take,hi,if_true,List.getElem?_drop,Nat.add_comm p i] using congrArg (fun v : Word => v[i]?) h

def perB (n v p : ℕ) : Bool := decide (v/2^p=v%2^(n-p))
theorem perB_spec {w : Word} {p : ℕ} (hp : p≤w.length) :
    perB w.length (code w) p=true ↔ IsPeriod w p := by
  rw [period_match hp]
  have f := (code_split w (w.length-p)).1
  have g := (code_split w p).2
  simp only [Nat.sub_sub_self hp] at f
  simp only [perB,decide_eq_true_eq,←f,←g]
  exact ⟨code_inj (by simp),congrArg code⟩

def countB (n v : ℕ) : ℕ := ((Finset.Ico 1 n).filter (fun p => perB n v p)).card
theorem countB_spec (w : Word) : countB w.length (code w)=borders w := by
  unfold countB borders
  congr 1; ext p
  simp only [Finset.mem_filter,Finset.mem_Ico]
  by_cases h:p<w.length
  · rw [perB_spec h.le]
  · simp [h]

def keyN (n x : ℕ) (bad : Bool) : S :=
  ⟨(64*(x/2^(n-5))+2*(x%32)+bad.toNat)%2048, Nat.mod_lt _ (by decide)⟩
theorem keyN_spec {w : Word} (h : 5≤w.length) (b : Bool) :
    keyN w.length (code w) b = key (ends w).1 (ends w).2 b := by
  have f:=(code_split w 5).1
  have g:=(code_split w (w.length-5)).2
  rw [Nat.sub_sub_self h] at g
  simp [keyN,key,ends,f,g]
end ShortOverlap.Certificate

namespace ShortOverlap.Certificate
open OMA.S_oeis_a334811 Finset

private def defect5 (u v : Word) : Prop :=
  u=[false,false,true,false,false] ∨ u=[true,true,false,true,true] ∨
  v=[false,false,true,false,false] ∨ v=[true,true,false,true,true]

private instance (u v : Word) : Decidable (defect5 u v) := by unfold defect5; infer_instance

private def free5 (u : Word) : Prop := ∀ i < 5, ∀ p < 5, ¬ occurrence u i p

private instance (u : Word) : Decidable (free5 u) := by unfold free5 occurrence; infer_instance

private def shortCount (u v : Word) : ℕ :=
  ((range 5).filter fun i => u.take (i+1)=v.drop (5-(i+1))).card

private def longTest (s : S) : Bool :=
  if defect5 (left s) (right s) ∧ free5 (left s) ∧ free5 (right s) then
    let b := shortCount (left s) (right s)
    possible (key (left s) (right s) false) b &&
      decide (price (key (left s) (right s) false) b ≤ 3*(27:ℤ))
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem longChecks : (List.range 2048).all (fun i => longTest ⟨i%2048,Nat.mod_lt _ (by decide)⟩) = true := by
  decide +kernel

private theorem long_count {w : Word} (hw : 27≤w.length)
    (noMatch : ∀ j, 6≤j → j<w.length → w.take j ≠ w.drop (w.length-j)) :
    borders w = shortCount (ends w).1 (ends w).2 := by
  have short (j : ℕ) (hj : j≤5) :
      w.take j=w.drop (w.length-j) ↔ (ends w).1.take j=(ends w).2.drop (5-j) := by
    simp only [ends,List.take_take,List.drop_drop,min_eq_left hj,
      show w.length-5+(5-j)=w.length-j by omega]
  unfold borders shortCount
  refine card_bij' (fun p _ => w.length-p-1) (fun i _ => w.length-(i+1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨pos,lt⟩,per⟩:=(mem_filter.mp hp).imp_left mem_Ico.mp
    have m := (period_match lt.le).mp per
    have good : w.take (w.length-p)=w.drop (w.length-(w.length-p)) := by
      simpa [Nat.sub_sub_self lt.le] using m
    have k : w.length-p≤5 := by
      by_contra! large
      exact noMatch _ large (by omega) good
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by
      rw [show w.length-p-1+1=w.length-p by omega]
      exact (short _ k).mp good⟩
  · intro i hi
    obtain ⟨lt,m⟩ := (mem_filter.mp hi).imp_left mem_range.mp
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,(period_match (by omega)).mpr ?_⟩
    rw [show w.length-(w.length-(i+1))=i+1 by omega]
    exact (short _ (by omega)).mpr m
  · intro p hp
    have := mem_Ico.mp (mem_filter.mp hp).1
    omega
  · intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    omega

theorem long_valid {w : Word} (free : OverlapFree w) (hw : 27≤w.length)
    (defect : (ends w).1=[false,false,true,false,false] ∨ (ends w).1=[true,true,false,true,true] ∨
       (ends w).2=[false,false,true,false,false] ∨ (ends w).2=[true,true,false,true,true])
    (noMatch : ∀ j, 6≤j → j<w.length → w.take j≠w.drop (w.length-j)) :
    Valid (key (ends w).1 (ends w).2 false) (borders w) w.length := by
  let s := key (ends w).1 (ends w).2 false
  have parts := key_parts (u:=(ends w).1) (v:=(ends w).2)
    (by simp [ends];omega) (by simp [ends];omega) false
  have checked := List.all_eq_true.mp longChecks s.val (List.mem_range.mpr s.isLt)
  simp only [Nat.mod_eq_of_lt s.isLt] at checked
  change longTest s=true at checked
  have fw : free5 (ends w).1 := by
    have e := free_near free [] (w.drop 5) (w.take 5) (by simp) (by simp;omega)
    exact fun i _ p _ => (free_iff_occurrence _).mp e i p
  have bw : free5 (ends w).2 := by
    have e := free_near free (w.take (w.length-5)) [] (w.drop (w.length-5)) (by simp) (by simp;omega)
    exact fun i _ p _ => (free_iff_occurrence _).mp e i p
  have D : defect5 (ends w).1 (ends w).2 := defect
  unfold longTest at checked
  have pl : left s=(ends w).1 := parts.1
  have pr : right s=(ends w).2 := parts.2.1
  simp only [pl,pr,if_pos (show defect5 (ends w).1 (ends w).2 ∧ _ ∧ _ from ⟨D,fw,bw⟩),
    Bool.and_eq_true,decide_eq_true_eq] at checked
  rw [long_count hw noMatch]
  exact ⟨checked.1,by have := checked.2; omega⟩

end ShortOverlap.Certificate

namespace ShortOverlap
open OMA.S_oeis_a334811 Certificate

private theorem flag_move (e f l r : Bool) (A B : Prop) (hA : e=true ↔ ¬A)
    (hB : f=true ↔ ¬B) (h : A ↔ B ∨ l=r) : e=(f && decide (cuts l r=1)) := by
  cases e <;> cases f <;> cases l <;> cases r <;> simp_all [cuts]

private theorem both_ends {w : Word} (hw : 10≤w.length) :
    (ends w).1.length=5 ∧ (ends w).2.length=5 := by simp [ends];omega

private theorem any_valid
    (small : ∀ {w : Word} (e : Bool), (e=true ↔ ¬OverlapFree w) → nearFree w →
      10≤w.length → w.length≤26 → Valid (key (ends w).1 (ends w).2 e) (borders w) w.length)
    (w : Word) (e : Bool) (he : e=true ↔ ¬OverlapFree w) (hn : nearFree w)
    (hl : 10≤w.length) : Valid (key (ends w).1 (ends w).2 e) (borders w) w.length := by
  classical
  by_cases upper : w.length≤26
  · exact small e he hn hl upper
  have large : 27≤w.length := by omega
  rcases dichotomy w hn large with ⟨l,r,y,rfl⟩|⟨hf,defect,bord⟩
  · have hm : (trim l r (morph y)).length=2*y.length-cuts l r := by simp [trim,cuts]; omega
    have ls : cuts l r≤2 := by cases l <;> cases r <;> decide
    have hlen : 10≤y.length := by omega
    have hylt : y.length<(trim l r (morph y)).length := by omega
    obtain ⟨hy,bar,hiff⟩ := descent_type l r hn hlen
    let flag : Bool := decide (¬OverlapFree y)
    have hflag : flag=true ↔ ¬OverlapFree y := by simp [flag]
    let s := key (ends y).1 (ends y).2 flag
    have hs : Valid s (borders y) y.length := any_valid small y flag hflag hy hlen
    have parts := key_parts (both_ends hlen).1 (both_ends hlen).2 flag
    have hbad : bad s=flag := parts.2.2
    have he' : eligible s l r=true := by
      simp only [eligible,hbad]
      cases hx : flag with
      | false => rfl
      | true => simpa using bar (hflag.mp hx)
    have heq : e=(bad s && decide (cuts l r=1)) := by
      rw [hbad]
      exact flag_move e flag l r _ _ he hflag hiff
    have move := ends_move y hlen l r flag
    have bord := count_transfer s l r hlen hn parts.1 parts.2.1 move.1 move.2
    change borders (trim l r (morph y))+lost s l r=borders y+extras s l r at bord
    have edge := move_valid l r he' hs (by omega)
    have destEq : key (ends (trim l r (morph y))).1 (ends (trim l r (morph y))).2 e=dest s l r := by
      change key _ _ e=key _ _ _
      rw [←move.1,←move.2,heq]
    rwa [destEq,hm,show borders (trim l r (morph y))=borders y+extras s l r-lost s l r by omega]
  · have he0 : e=false := by cases e <;> simp_all
    subst e
    exact long_valid hf large defect bord
termination_by w.length

theorem lower_of_finite_seeds
    (small : ∀ {w : Word} (e : Bool), (e=true ↔ ¬OverlapFree w) → nearFree w →
      10≤w.length → w.length≤26 → Valid (key (ends w).1 (ends w).2 e) (borders w) w.length)
    (tiny : ∀ {w : Word}, OverlapFree w → w.length<10 → 3≤borders w →
      17*4^(borders w-2)+4≤6*w.length)
    (w : Word) (free : OverlapFree w) (hb : 3≤borders w) :
    17*4^(borders w-2)+4≤6*w.length := by
  by_cases hlen : 10≤w.length
  · apply final_bound _ (any_valid small w false (by simp [free]) (free_near free) hlen) hb
    exact (key_parts (both_ends hlen).1 (both_ends hlen).2 false).2.2
  · exact tiny free (by omega) hb

end ShortOverlap

namespace ShortOverlap.Certificate
def suffixTest (_n x p : ℕ) : Bool := perB (2*p+1) (x%2^(2*p+1)) p
def improper (n x : ℕ) : Bool := (List.range (n/2)).any fun j =>
  decide (2*(j+1)+1<n) && suffixTest n x (j+1)
def exceptional (n x : ℕ) : Bool := decide (3≤n ∧ n=2*(n/2)+1) && perB n x (n/2)
def localTest (n x : ℕ) : Bool :=
  let b:=countB n x
  let e:=exceptional n x
  if n<10 then e || decide (b<3) || decide (17*4^(b-2)+4≤6*n)
  else possible (keyN n x e) b && decide (price (keyN n x e) b≤3*(n:ℤ))
def tree (n x : ℕ) : ℕ → Bool
  | 0 => improper n x || localTest n x
  | t+1 => improper n x || (localTest n x && (exceptional n x ||
       (tree (n+1) (2*x) t && tree (n+1) (2*x+1) t)))

end ShortOverlap.Certificate

namespace ShortOverlap.Certificate
open OMA.S_oeis_a334811
private theorem overlap_whole {w : Word} {p : ℕ} (hp : 0<p) (hl : w.length=2*p+1) :
    IsPeriod w p ↔ occurrence w 0 p := by
  unfold occurrence IsPeriod
  simp only [Nat.zero_add]
  exact ⟨fun h => ⟨hp,by omega,fun j hj => h j (by omega) |>.trans (by rw [Nat.add_comm])⟩,
    fun h j hj => (h.2.2 j (by omega)).trans (by rw [Nat.add_comm])⟩

private theorem improper_false {w : Word} (h : nearFree w) : improper w.length (code w)=false := by
  simp only [improper,List.any_eq_false, List.mem_range]
  intro j hj
  by_cases lt : 2*(j+1)+1<w.length
  case neg => simp [lt]
  simp only [lt,decide_true,Bool.true_and]
  intro positive
  let p:=j+1
  let v:=w.drop (w.length-(2*p+1))
  have vl : v.length = 2*p+1 := by simp [v,p]; omega
  have vf : OverlapFree v := by
    apply h (w.take (w.length-(2*p+1))) [] v
    · simp [v]
    · omega
  have cp : code v=code w%2^(2*p+1) := by
    have e := (code_split w (w.length-(2*p+1))).2
    rwa [Nat.sub_sub_self (by omega)] at e
  change perB (2*p+1) (code w%2^(2*p+1)) p=true at positive
  have ip : IsPeriod v p := (perB_spec (by omega)).mp (by simpa only [vl,cp] using positive)
  exact (free_iff_occurrence v).mp vf 0 p ((overlap_whole (by omega) vl).mp ip)

theorem exceptional_spec {w : Word} (h : nearFree w) :
    exceptional w.length (code w)=true ↔ ¬ OverlapFree w := by
  simp only [exceptional,Bool.and_eq_true,decide_eq_true_eq]
  rw [perB_spec (by omega)]
  constructor
  · rintro ⟨⟨a,b⟩,e⟩ f
    exact (free_iff_occurrence w).mp f 0 _ ((overlap_whole (by omega) b).mp e)
  · intro f
    rw [free_iff_occurrence] at f
    push Not at f
    obtain ⟨i,p,ho⟩ := f
    have hl:=(local_near w).mp h i p ho
    obtain ⟨pos,bd,hs⟩:=ho
    obtain rfl : i=0 := by omega
    have E : w.length/2=p := by omega
    refine ⟨⟨by omega,by omega⟩,?_⟩
    rw [E]
    exact (overlap_whole pos hl.symm).mpr ⟨pos,bd,hs⟩

theorem checked_prefix (pre tail : Word) (d : ℕ) (enough : tail.length≤d)
    (near : nearFree (pre++tail)) (ok : tree pre.length (code pre) d=true) :
    localTest (pre++tail).length (code (pre++tail))=true := by
  induction tail generalizing pre d with
  | nil =>
    simp at near ⊢
    have f:=improper_false near
    cases d <;> simp [tree,f] at ok <;> aesop
  | cons c tail ih =>
    cases d with
    | zero => simp at enough
    | succ d =>
      have fr : OverlapFree pre := by
        apply near [] (c::tail) pre <;> simp
      have f:=improper_false (free_near fr)
      have e : exceptional pre.length (code pre)=false := by
        apply Bool.eq_false_iff.mpr
        intro h; exact ((exceptional_spec (free_near fr)).mp h) fr
      simp only [tree,f,e,Bool.false_or,Bool.and_eq_true] at ok
      have ch : tree (pre++[c]).length (code (pre++[c])) d=true := by
        cases c <;> simp [code_snoc] <;> first | exact ok.2.1 | exact ok.2.2
      simpa [List.append_assoc] using ih (pre++[c]) d (by simpa using enough)
        (by simpa [List.append_assoc] using near) ch

end ShortOverlap.Certificate

namespace ShortOverlap.Certificate
open OMA.S_oeis_a334811
private theorem got {w : Word} (near : nearFree w) (h26 : w.length≤26) (ok : tree 0 0 26=true) :
    localTest w.length (code w)=true := by
  simpa only [List.nil_append] using checked_prefix [] w 26 h26 (by simpa using near) ok

theorem small_valid_of {w : Word} (e : Bool) (he : e=true ↔ ¬OverlapFree w)
    (near : nearFree w) (h10 : 10≤w.length) (h26 : w.length≤26) (ok : tree 0 0 26=true) :
    Valid (key (ends w).1 (ends w).2 e) (borders w) w.length := by
  have ex : exceptional w.length (code w)=e := by
    apply Bool.eq_iff_iff.mpr
    exact (exceptional_spec near).trans he.symm
  have t:=got near h26 ok
  simpa only [Valid,localTest,if_neg (show ¬w.length<10 by omega),ex,countB_spec,keyN_spec (w:=w) (by omega),
    Bool.and_eq_true,decide_eq_true_eq] using t

theorem small_lower_of {w : Word} (free : OverlapFree w) (h10 : w.length<10) (hb : 3≤borders w)
    (ok : tree 0 0 26=true) : 17*4^(borders w-2)+4≤6*w.length := by
  have near:=free_near free
  have t:=got near (by omega) ok
  have ex : exceptional w.length (code w)=false :=
    Bool.eq_false_iff.mpr (fun e => (exceptional_spec near).mp e free)
  simpa only [localTest,if_pos h10,ex,countB_spec,decide_eq_false (by omega : ¬borders w<3),
    Bool.false_or,decide_eq_true_eq] using t
end ShortOverlap.Certificate

namespace ShortOverlap.Certificate


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow0 : tree 8 38 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow1 : tree 8 39 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow2 : tree 8 44 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow3 : tree 8 45 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow4 : tree 8 50 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow5 : tree 8 51 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow6 : tree 8 52 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow7 : tree 8 53 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow8 : tree 8 54 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow9 : tree 8 55 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow10 : tree 8 74 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow11 : tree 8 75 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow12 : tree 8 76 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow13 : tree 8 77 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow14 : tree 8 88 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow15 : tree 8 89 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow16 : tree 8 90 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow17 : tree 8 91 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow18 : tree 8 100 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow19 : tree 8 101 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow20 : tree 8 102 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow21 : tree 8 103 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow22 : tree 8 104 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow23 : tree 8 105 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow24 : tree 8 150 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow25 : tree 8 151 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow26 : tree 8 152 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow27 : tree 8 153 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow28 : tree 8 154 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow29 : tree 8 155 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow30 : tree 8 164 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow31 : tree 8 165 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow32 : tree 8 166 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow33 : tree 8 167 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow34 : tree 8 178 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow35 : tree 8 179 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow36 : tree 8 180 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow37 : tree 8 181 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow38 : tree 8 200 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow39 : tree 8 201 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow40 : tree 8 202 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow41 : tree 8 203 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow42 : tree 8 204 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow43 : tree 8 205 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow44 : tree 8 210 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow45 : tree 8 211 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow46 : tree 8 216 18=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seedRow47 : tree 8 217 18=true := by decide +kernel
end ShortOverlap.Certificate

namespace ShortOverlap.Certificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def cutTree (leaf : ℕ → ℕ → Bool) (n x : ℕ) : ℕ → Bool
  | 0 => leaf n x
  | t+1 => improper n x || (localTest n x && (exceptional n x ||
        (cutTree leaf (n+1) (2*x) t && cutTree leaf (n+1) (2*x+1) t)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem narrow {leaf : ℕ → ℕ → Bool} {n x t : ℕ} (h : cutTree leaf n x t=true)
    (check : ∀ z, leaf (n+t) z=true → tree (n+t) z 18=true) : tree n x (t+18)=true := by
  induction t generalizing n x with
  | zero => exact check _ h
  | succ t ih =>
    change (_ || (_ && (_ || (_ && _))))=true at h ⊢
    by_cases f : improper n x=true
    · simp [f]
    simp only [f,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    refine ⟨h.1,h.2.imp_right ?_⟩
    rintro ⟨u,v⟩
    exact ⟨ih u (by simpa only [show n+1+t=n+(t+1) by omega] using check),
      ih v (by simpa only [show n+1+t=n+(t+1) by omega] using check)⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def entries : List ℕ := [38, 39, 44, 45, 50, 51, 52, 53, 54, 55, 74, 75, 76, 77, 88, 89, 90, 91, 100, 101, 102, 103, 104, 105, 150, 151, 152, 153, 154, 155, 164, 165, 166, 167, 178, 179, 180, 181, 200, 201, 202, 203, 204, 205, 210, 211, 216, 217]


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem seed_checked : tree 0 0 26=true := by
  apply narrow (t:=8) (leaf:=fun _ z => entries.contains z) (by decide +kernel)
  intro z h
  simp only [entries,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedRow0
  · exact seedRow1
  · exact seedRow2
  · exact seedRow3
  · exact seedRow4
  · exact seedRow5
  · exact seedRow6
  · exact seedRow7
  · exact seedRow8
  · exact seedRow9
  · exact seedRow10
  · exact seedRow11
  · exact seedRow12
  · exact seedRow13
  · exact seedRow14
  · exact seedRow15
  · exact seedRow16
  · exact seedRow17
  · exact seedRow18
  · exact seedRow19
  · exact seedRow20
  · exact seedRow21
  · exact seedRow22
  · exact seedRow23
  · exact seedRow24
  · exact seedRow25
  · exact seedRow26
  · exact seedRow27
  · exact seedRow28
  · exact seedRow29
  · exact seedRow30
  · exact seedRow31
  · exact seedRow32
  · exact seedRow33
  · exact seedRow34
  · exact seedRow35
  · exact seedRow36
  · exact seedRow37
  · exact seedRow38
  · exact seedRow39
  · exact seedRow40
  · exact seedRow41
  · exact seedRow42
  · exact seedRow43
  · exact seedRow44
  · exact seedRow45
  · exact seedRow46
  · exact seedRow47
end ShortOverlap.Certificate

namespace ShortOverlap.Certificate
open OMA.S_oeis_a334811
theorem small_valid {w : Word} (e : Bool) (he : e=true ↔ ¬OverlapFree w)
    (near : nearFree w) (h10 : 10≤w.length) (h26 : w.length≤26) :
    Valid (key (ends w).1 (ends w).2 e) (borders w) w.length :=
  small_valid_of e he near h10 h26 seed_checked

theorem small_lower {w : Word} (free : OverlapFree w) (h10 : w.length<10) (hb : 3≤borders w) :
    17*4^(borders w-2)+4≤6*w.length := small_lower_of free h10 hb seed_checked
end ShortOverlap.Certificate

namespace ShortOverlap
open OMA.S_oeis_a334811
theorem lower (w : Word) (free : OverlapFree w) (hb : 3 ≤ borders w) :
    17*4^(borders w-2)+4 ≤ 6*w.length :=
  lower_of_finite_seeds Certificate.small_valid Certificate.small_lower w free hb
end ShortOverlap

theorem OMA.solution : type_of% @OMA.S_oeis_a334811.main :=
  ShortOverlap.shortest_of_lower ShortOverlap.lower
