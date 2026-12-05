import OMAStatements.S_oeis_a244474

/-!
The ordered adjacent pairs in a Stern row have two successor pairs.
If both the sum and its larger successor sum lie below the two consecutive
Fibonacci bounds, both successors stay below the shifted bounds. A finite
check covers the other pairs by twelve templates and verifies their transitions.
Four reachable pairs witness the four largest distinct values.
-/

namespace OMA.SternFourth
open OMA.S_oeis_a244474

private abbrev Pair := ℕ × ℕ
private def wt (p : Pair) : ℕ := p.1+p.2
private def major (p : Pair) : Pair := (p.2,wt p)
private def minor (p : Pair) : Pair := (p.1,wt p)
private def ordered (a b : ℕ) : Pair := (min a b,max a b)

private def pairs : ℕ → List Pair
  | 0 => [(1,1)]
  | n+1 => (pairs n).map major ++ (pairs n).map minor

private lemma stern_even (n : ℕ) : stern (2*n)=stern n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1)=2*n+2 by omega,stern]
    simp [show (2*n+2)%2=0 by omega,show (2*n+2)/2=n+1 by omega]

private lemma stern_odd (n : ℕ) : stern (2*n+1)=stern n+stern (n+1) := by
  cases n with
  | zero =>
    change stern 1=stern 0+stern 1
    rw [show stern 0=0 by rw [stern],Nat.zero_add]
  | succ n =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,stern]
    simp [show (2*n+1+2)/2=n+1 by omega]

private lemma both_children (a b : ℕ) (p : Pair) :
    (p=major (ordered a b) ∨ p=minor (ordered a b)) ↔
      (p=ordered a (a+b) ∨ p=ordered (a+b) b) := by
  rcases le_total a b with h | h
  · simp [major,minor,wt,ordered,min_eq_left h,max_eq_right h,or_comm]
  · simp [major,minor,wt,ordered,min_eq_right h,max_eq_left h,add_comm]

private lemma pairs_index (n : ℕ) (p : Pair) :
    p∈pairs n ↔ ∃ k, 2^n≤k ∧ k<2^(n+1) ∧ p=ordered (stern k) (stern (k+1)) := by
  induction n generalizing p with
  | zero =>
    have ev : ordered (stern 1) (stern (1+1))=(1,1) := by
      have hv : stern (1+1)=stern 1 := stern_even 1
      rw [hv,show stern 1=1 by rw [stern]]
      rfl
    constructor
    · intro h
      have e : p=(1,1) := by simpa [pairs] using h
      subst p
      exact ⟨1,by decide,by decide,ev.symm⟩
    · rintro ⟨k,lo,hi,eq⟩
      have e : k=1 := by norm_num at lo hi; omega
      subst k p
      rw [ev]
      decide
  | succ n ih =>
    simp only [pairs,List.mem_append,List.mem_map]
    constructor
    · intro h
      obtain ⟨q,hq,hp⟩ : ∃ q∈pairs n, p=major q ∨ p=minor q := by
        rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
        · exact ⟨q,hq,Or.inl rfl⟩
        · exact ⟨q,hq,Or.inr rfl⟩
      obtain ⟨k,hlo,hhi,rfl⟩ := (ih q).mp hq
      have e := (both_children _ _ _).mp hp
      rcases e with e | e
      · refine ⟨2*k,?_,?_,?_⟩
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
        · simpa only [stern_even,stern_odd] using e
      · refine ⟨2*k+1,?_,?_,?_⟩
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
        · rw [stern_odd,show 2*k+1+1=2*(k+1) by omega,stern_even]
          exact e
    · rintro ⟨k,hlo,hhi,eq⟩
      rw [pow_succ] at hlo hhi
      let j := k/2
      have lo : 2^n≤j := by dsimp [j]; omega
      have hi : j<2^(n+1) := by dsimp [j]; omega
      let q := ordered (stern j) (stern (j+1))
      have hq : q∈pairs n := (ih _).mpr ⟨j,lo,hi,rfl⟩
      have alt : k=2*j ∨ k=2*j+1 := by dsimp [j]; omega
      have eq' : p=major q ∨ p=minor q := by
        apply (both_children _ _ _).mpr
        rcases alt with e | e
        · rw [e,stern_even,stern_odd] at eq
          exact Or.inl eq
        · rw [e,stern_odd,show 2*j+1+1=2*(j+1) by omega,stern_even] at eq
          exact Or.inr eq
      rcases eq' with rfl | rfl
      · exact Or.inl ⟨q,hq,rfl⟩
      · exact Or.inr ⟨q,hq,rfl⟩

private lemma pair_sorted {n : ℕ} {p : Pair} (h : p∈pairs n) : p.1≤p.2 := by
  obtain ⟨k,_,_,rfl⟩ := (pairs_index _ _).mp h
  exact (min_le_left _ _).trans (le_max_left _ _)

private def values (p : Pair) : List ℕ := [p.1,p.2,wt p]
private def rowList (n : ℕ) : List ℕ := (pairs n).flatMap values

private lemma ordered_values (a b v : ℕ) :
    v∈values (ordered a b) ↔ v=a ∨ v=b ∨ v=a+b := by
  rcases le_total a b with h | h
  · simp [values,wt,ordered,min_eq_left h,max_eq_right h]
  · simp [values,wt,ordered,min_eq_right h,max_eq_left h,add_comm,or_left_comm]

private lemma row_bridge (n v : ℕ) : v∈rowValues (n+1) ↔ v∈rowList n := by
  simp only [rowValues,rowList,Finset.mem_image,Finset.mem_Icc,List.mem_flatMap]
  constructor
  · rintro ⟨i,⟨lo,hi⟩,rfl⟩
    rw [pow_succ] at lo hi
    by_cases last : i=2^(n+1)*2
    · let j := 2^(n+1)-1
      have pos : 0<2^n := by positivity
      have hlast : j+1=2^(n+1) := by
        dsimp [j]
        have : 0<2^(n+1) := by positivity
        omega
      have ji : i=2*(j+1) := by omega
      refine ⟨ordered (stern j) (stern (j+1)),(pairs_index _ _).mpr ⟨j,?_,?_,rfl⟩,?_⟩
      · dsimp [j]
        rw [pow_succ]
        omega
      · omega
      · apply (ordered_values _ _ _).mpr
        exact Or.inr (Or.inl (by rw [ji,stern_even]))
    · let j := i/2
      have hj : 2^n≤j ∧ j<2^(n+1) := by dsimp [j]; omega
      refine ⟨ordered (stern j) (stern (j+1)),(pairs_index _ _).mpr ⟨j,hj.1,hj.2,rfl⟩,?_⟩
      apply (ordered_values _ _ _).mpr
      have alt : i=2*j ∨ i=2*j+1 := by dsimp [j]; omega
      rcases alt with h | h
      · exact Or.inl (by rw [h,stern_even])
      · exact Or.inr (Or.inr (by rw [h,stern_odd]))
  · rintro ⟨p,hp,hv⟩
    obtain ⟨j,lo,hi,rfl⟩ := (pairs_index _ _).mp hp
    rcases (ordered_values _ _ _).mp hv with rfl | rfl | rfl
    · exact ⟨2*j,⟨by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩,stern_even j⟩
    · exact ⟨2*(j+1),⟨by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩,stern_even _⟩
    · exact ⟨2*j+1,⟨by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩,stern_odd j⟩

private lemma select_fourth (s : Finset ℕ) {t u v w : ℕ} (ht : t∈s) (hu : u∈s) (hv : v∈s)
    (hw : w∈s) (htu : t<u) (huv : u<v) (hvw : v<w)
    (hb : ∀ x∈s, x≤t ∨ x=u ∨ x=v ∨ x=w) :
    (s.sort (·≤·)).reverse.getD 3 0=t := by
  let rest := (s.filter (·<t)).sort (·≤·)
  have hr (x : ℕ) : x∈rest.reverse ↔ x∈s ∧ x<t := by
    simp [rest,Finset.mem_sort]
  have hSort : List.Pairwise (·>·) (w::v::u::t::rest.reverse) := by
    simp only [List.pairwise_cons,List.mem_cons]
    have hd : List.Pairwise (·>·) rest.reverse := by
      rw [List.pairwise_reverse]
      exact (Finset.sortedLT_sort (s.filter (·<t))).pairwise
    refine ⟨?_,?_,?_,?_,hd⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl | hh <;> try omega
      have := (hr x).mp hh
      omega
    · intro x hx
      rcases hx with rfl | rfl | hh <;> try omega
      have := (hr x).mp hh
      omega
    · intro x hx
      rcases hx with rfl | hh <;> try omega
      have := (hr x).mp hh
      omega
    · exact fun x hx => ((hr x).mp hx).2
  have hOrg : List.Pairwise (·>·) (s.sort (·≤·)).reverse := by
    rw [List.pairwise_reverse]
    exact (Finset.sortedLT_sort s).pairwise
  have eq := hOrg.eq_of_mem_iff hSort (by
    intro x
    simp only [List.mem_reverse,Finset.mem_sort,List.mem_cons]
    rw [show x∈rest ↔ x∈s ∧ x<t by simpa using hr x]
    constructor
    · intro ho
      rcases hb x ho with ht' | rfl | rfl | rfl
      · obtain h | rfl := lt_or_eq_of_le ht'
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ho,h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | ⟨h,_⟩)
      · exact hw
      · exact hv
      · exact hu
      · exact ht
      · exact h)
  rw [eq]
  rfl

private lemma rank_row (n t u v w : ℕ) (ht : t∈rowList n) (hu : u∈rowList n)
    (hv : v∈rowList n) (hw : w∈rowList n) (htu : t<u) (huv : u<v) (hvw : v<w)
    (hb : ∀ x∈rowList n,x≤t ∨ x=u ∨ x=v ∨ x=w) : a (n+1)=t := by
  apply select_fourth _ ((row_bridge n _).mpr ht) ((row_bridge n _).mpr hu)
    ((row_bridge n _).mpr hv) ((row_bridge n _).mpr hw) htu huv hvw
  intro x hx
  exact hb x ((row_bridge n _).mp hx)

private def lin (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n+2 => lin a b n + lin a b (n+1)

private lemma lin_add (a b c d n : ℕ) : lin (a+c) (b+d) n=lin a b n+lin c d n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₁ h₂ => simp only [lin,h₁,h₂]; omega

private lemma lin_le {a b c d : ℕ} (h₁ : a≤c) (h₂ : b≤d) (n : ℕ) : lin a b n≤lin c d n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h₁
  | one => exact h₂
  | more n h₁ h₂ => exact Nat.add_le_add h₁ h₂

private lemma lin_lt {a b c d : ℕ} (h₁ : a<c) (h₂ : b<d) (n : ℕ) : lin a b n<lin c d n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h₁
  | one => exact h₂
  | more n h₁ h₂ => exact Nat.add_lt_add h₁ h₂

private lemma lin_advance (a b m n : ℕ) : lin (lin a b m) (lin a b (m+1)) n=lin a b (m+n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₁ h₂ =>
    change lin (lin a b m) (lin a b (m+1)) n +
      lin (lin a b m) (lin a b (m+1)) (n+1) = lin a b (m+(n+2))
    rw [h₁,h₂,show m+(n+2)=(m+n)+2 by omega,show m+(n+1)=(m+n)+1 by omega]
    rfl

private lemma lin_one (a b : ℕ) : lin a b 1=b := by rw [lin]
private lemma lin_two (a b : ℕ) : lin a b 2=a+b := by simp [lin]
private lemma lin_three (a b : ℕ) : lin a b 3=b+(a+b) := by simp [lin]

private abbrev Template := Pair × Pair
private def valAt (p : Template) (n : ℕ) : Pair :=
  (lin p.1.1 p.2.1 n,lin p.1.2 p.2.2 n)

private def advance (p : Template) : Template :=
  (p.2,(p.1.1+p.2.1,p.1.2+p.2.2))

private def transform (f : Pair→Pair) (p : Template) : Template :=
  (f p.1,f p.2)

private lemma valAdvance (p : Template) (n : ℕ) :
    valAt (advance p) n = valAt p (n+1) := by
  apply Prod.ext
  · simpa only [valAt,advance,Nat.reduceAdd,lin_one,lin_two,Nat.add_comm 1 n] using lin_advance p.1.1 p.2.1 1 n
  · simpa only [valAt,advance,Nat.reduceAdd,lin_one,lin_two,Nat.add_comm 1 n] using lin_advance p.1.2 p.2.2 1 n

private lemma valSum (p : Template) (n : ℕ) :
    wt (valAt p n)=lin (wt p.1) (wt p.2) n := by
  exact (lin_add _ _ _ _ _).symm

private lemma valMajor (p : Template) (n : ℕ) :
    valAt (transform major p) n=major (valAt p n) := by
  apply Prod.ext
  · rfl
  · exact lin_add _ _ _ _ _

private lemma valMinor (p : Template) (n : ℕ) :
    valAt (transform minor p) n=minor (valAt p n) := by
  apply Prod.ext
  · rfl
  · exact lin_add _ _ _ _ _

private def target (n : ℕ) := lin 337 546 n
private def n1 (n : ℕ) := lin 338 547 n
private def n2 (n : ℕ) := lin 343 555 n
private def n3 (n : ℕ) := lin 377 610 n

private def Low (x y : ℕ) (p : Pair) : Prop := wt p≤x ∧ wt (major p)≤y
private instance (x y : ℕ) (p : Pair) : Decidable (Low x y p) := by unfold Low; infer_instance

private lemma lowMajor {p : Pair} {a b : ℕ} (h : Low a b p) : Low b (a+b) (major p) := by
  simp only [Low,major,wt] at h ⊢
  omega

private lemma lowMinor {p : Pair} {a b : ℕ} (h : Low a b p) (hp : p.1≤p.2) : Low b (a+b) (minor p) := by
  simp only [Low,major,minor,wt] at h ⊢
  omega

private def templates : List Template :=
  [((89,233),(144,377)), ((89,233),(233,322)),
   ((123,212),(199,343)), ((123,212),(212,335)),
   ((128,209),(209,337)), ((129,209),(209,338)),
   ((131,207),(207,338)), ((131,207),(212,335)),
   ((131,212),(212,343)), ((144,199),(199,343)),
   ((144,199),(233,322)), ((144,233),(233,377))]

private def coverCheck (p : Pair) : Bool :=
  decide (Low 337 546 p) || templates.any (fun t => decide (t.1=p))

private def nextCheck (f : Pair→Pair) (t : Template) : Bool :=
  decide (Low 546 883 (f t.1) ∧ Low 883 1429 (f t.2)) ||
    templates.any (fun u => decide (transform f t=advance u))

private lemma coverCheck_sound {p : Pair} (hp : coverCheck p=true) :
    Low (target 0) (target 1) p ∨ ∃ t∈templates,p=valAt t 0 := by
  rw [coverCheck,Bool.or_eq_true] at hp
  rcases hp with hl | hr
  · exact Or.inl (of_decide_eq_true hl)
  · obtain ⟨t,ht,he⟩ := List.any_eq_true.mp hr
    exact Or.inr ⟨t,ht,(of_decide_eq_true he).symm⟩

private lemma nextCheck_sound (f : Pair→Pair) (t : Template) (n : ℕ)
    (hf : ∀ (p : Template) (n : ℕ), valAt (transform f p) n=f (valAt p n))
    (hc : nextCheck f t=true) :
    Low (target (n+1)) (target (n+2)) (f (valAt t n)) ∨
      ∃ u∈templates,f (valAt t n)=valAt u (n+1) := by
  rw [nextCheck,Bool.or_eq_true] at hc
  rcases hc with hl | hr
  · have h : Low 546 883 (f t.1) ∧ Low 883 1429 (f t.2) := of_decide_eq_true hl
    have e₁ : lin 546 883 n=target (n+1) := by
      simpa only [target,Nat.reduceAdd,lin_one,lin_two,Nat.add_comm 1 n] using lin_advance 337 546 1 n
    have e₂ : lin 883 1429 n=target (n+2) := by
      simpa only [target,Nat.reduceAdd,lin_two,lin_three,Nat.add_comm 2 n] using lin_advance 337 546 2 n
    left
    unfold Low
    rw [←hf,←e₁,←e₂,valSum,←valMajor,valSum]
    exact ⟨lin_le h.1.1 h.2.1 n,lin_le h.1.2 h.2.2 n⟩
  · obtain ⟨u,hu,he⟩ := List.any_eq_true.mp hr
    have eq : transform f t=advance u := of_decide_eq_true he
    exact Or.inr ⟨u,hu,by rw [←hf,eq,valAdvance]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private lemma baseCheck : (pairs 11).all coverCheck=true := by decide +kernel

private lemma transitionCheck : templates.all (fun t => nextCheck major t && nextCheck minor t)=true := by
  decide +kernel

private lemma covered (n : ℕ) (p : Pair) (hp : p∈pairs (n+11)) :
    Low (target n) (target (n+1)) p ∨ ∃ t∈templates,p=valAt t n := by
  induction n generalizing p with
  | zero => exact coverCheck_sound (List.all_eq_true.mp baseCheck p hp)
  | succ n ih =>
    change p∈pairs ((n+11)+1) at hp
    rw [pairs] at hp
    simp only [List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · rcases ih q hq with hs | ⟨t,ht,rfl⟩
      · exact Or.inl (lowMajor hs)
      · have h := List.all_eq_true.mp transitionCheck t ht
        rw [Bool.and_eq_true] at h
        exact nextCheck_sound major t n valMajor h.1
    · rcases ih q hq with hs | ⟨t,ht,rfl⟩
      · exact Or.inl (lowMinor hs (pair_sorted hq))
      · have h := List.all_eq_true.mp transitionCheck t ht
        rw [Bool.and_eq_true] at h
        exact nextCheck_sound minor t n valMinor h.2

private def Within (n v : ℕ) : Prop :=
  v≤target n ∨ v=n1 n ∨ v=n2 n ∨ v=n3 n

private instance (n v : ℕ) : Decidable (Within n v) := by unfold Within; infer_instance

private def endpointCheck (p : Template) : Prop :=
  (valAt p 4).1≤target 4 ∧ (valAt p 5).1≤target 5 ∧
    (valAt p 4).2≤target 4 ∧ (valAt p 5).2≤target 5

private instance (p : Template) : Decidable (endpointCheck p) := by unfold endpointCheck; infer_instance

private def sumCheck (p : Template) : Prop :=
  (wt p.1,wt p.2)=(338,547) ∨ (wt p.1,wt p.2)=(343,555) ∨ (wt p.1,wt p.2)=(377,610) ∨
    (wt (valAt p 4)≤target 4 ∧ wt (valAt p 5)≤target 5)

private instance (p : Template) : Decidable (sumCheck p) := by unfold sumCheck; infer_instance

private lemma lateCheck : templates.all (fun p => decide (endpointCheck p ∧ sumCheck p))=true := by
  decide +kernel

private lemma earlyCheck : ([0,1,2,3] : List ℕ).all (fun n =>
    templates.all (fun p => (values (valAt p n)).all (fun x => decide (Within n x))))=true := by
  decide +kernel

private lemma template_within (n : ℕ) {p : Template} (hp : p∈templates)
    {x : ℕ} (hx : x∈values (valAt p n)) : Within n x := by
  by_cases h : n<4
  · have hn : n∈([0,1,2,3] : List ℕ) := by interval_cases n <;> decide
    have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp earlyCheck n hn) p hp) x hx
    exact of_decide_eq_true e
  · obtain ⟨j,rfl⟩ : ∃ j, n=4+j := ⟨n-4,by omega⟩
    have e : endpointCheck p ∧ sumCheck p := of_decide_eq_true (List.all_eq_true.mp lateCheck p hp)
    obtain ⟨⟨hl1,hl2,hr1,hr2⟩,hs⟩ := e
    simp only [values,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · left
      change lin p.1.1 p.2.1 (4+j) ≤ lin 337 546 (4+j)
      rw [←lin_advance p.1.1 p.2.1 4 j,←lin_advance 337 546 4 j]
      exact lin_le hl1 hl2 j
    · left
      change lin p.1.2 p.2.2 (4+j) ≤ lin 337 546 (4+j)
      rw [←lin_advance p.1.2 p.2.2 4 j,←lin_advance 337 546 4 j]
      exact lin_le hr1 hr2 j
    · rw [valSum]
      rcases hs with h | h | h | ⟨hh,hh'⟩
      · obtain ⟨h1,h2⟩ := Prod.mk.inj h
        exact Or.inr (Or.inl (by rw [h1,h2]; rfl))
      · obtain ⟨h1,h2⟩ := Prod.mk.inj h
        exact Or.inr (Or.inr (Or.inl (by rw [h1,h2]; rfl)))
      · obtain ⟨h1,h2⟩ := Prod.mk.inj h
        exact Or.inr (Or.inr (Or.inr (by rw [h1,h2]; rfl)))
      · left
        change lin (wt p.1) (wt p.2) (4+j) ≤ lin 337 546 (4+j)
        rw [←lin_advance (wt p.1) (wt p.2) 4 j,←lin_advance 337 546 4 j]
        rw [valSum] at hh hh'
        exact lin_le hh hh' j

private lemma row_within (n : ℕ) {x : ℕ} (hx : x∈rowList (n+11)) : Within n x := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hx
  rcases covered n p hp with h | ⟨p',h',rfl⟩
  · left
    have h0 : wt p≤target n := h.1
    simp only [values,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> unfold wt at * <;> omega
  · exact template_within n h' he

private lemma reach_seed (p : Pair) (hp : p∈pairs 11) (n : ℕ) :
    valAt (p,major p) n ∈ pairs (n+11) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    change _ ∈ pairs ((n+11)+1)
    have e : advance (p,major p) = transform major (p,major p) := rfl
    rw [←valAdvance,e,valMajor]
    exact List.mem_append_left _ (List.mem_map_of_mem ih)

private lemma seed_occurs (p : Pair) (hp : p∈pairs 11) (n : ℕ) :
    lin (wt p) (wt (major p)) n ∈ rowList (n+11) := by
  apply List.mem_flatMap.mpr
  refine ⟨_,reach_seed p hp n,?_⟩
  rw [←valSum (p,major p) n]
  simp [values]

private lemma seed_members :
    (128,209) ∈ pairs 11 ∧ (129,209) ∈ pairs 11 ∧
      (131,212) ∈ pairs 11 ∧ (144,233) ∈ pairs 11 := by
  decide +kernel

private lemma eventual (n : ℕ) : a (n+12)=target n := by
  obtain ⟨e0,e1,e2,e3⟩ := seed_members
  exact rank_row (n+11) (target n) (n1 n) (n2 n) (n3 n)
    (seed_occurs _ e0 n) (seed_occurs _ e1 n) (seed_occurs _ e2 n) (seed_occurs _ e3 n)
    (lin_lt (by decide) (by decide) n) (lin_lt (by decide) (by decide) n)
    (lin_lt (by decide) (by decide) n) (fun _ hx => row_within n hx)

private def rankCheck (n t u v w : ℕ) : Bool :=
  let r := rowList n
  r.contains t && r.contains u && r.contains v && r.contains w &&
    r.all (fun x => decide (x≤t ∨ x=u ∨ x=v ∨ x=w))

private lemma rankChecked (n t u v w : ℕ) (ht : t<u) (hu : u<v) (hv : v<w)
    (hc : rankCheck n t u v w=true) : a (n+1)=t := by
  simp only [rankCheck,Bool.and_eq_true,List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := hc
  exact rank_row n t u v w h0 h1 h2 h3 ht hu hv (fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp h4 x hx))

private lemma a3 : a 3=2 :=
  rankChecked 2 2 3 4 5 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma a4 : a 4=4 :=
  rankChecked 3 4 5 7 8 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma a5 : a 5=10 :=
  rankChecked 4 10 11 12 13 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma a6 : a 6=17 :=
  rankChecked 5 17 18 19 21 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma a7 : a 7=29 :=
  rankChecked 6 29 30 31 34 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma a8 : a 8=47 :=
  rankChecked 7 47 49 50 55 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private lemma a9 : a 9=79 :=
  rankChecked 8 79 80 81 89 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private lemma a10 : a 10=128 :=
  rankChecked 9 128 129 131 144 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private lemma a11 : a 11=208 :=
  rankChecked 10 208 209 212 233 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma a12 : a 12=337 := eventual 0
private lemma a13 : a 13=546 := eventual 1

private lemma stable (n : ℕ) (hn : 11≤n) :
    a (n+3)=a (n-1+3)+a (n-2+3) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+11 := ⟨n-11,by omega⟩
  rw [show j+11+3=(j+2)+12 by omega, show j+11-1+3=(j+1)+12 by omega,
    show j+11-2+3=j+12 by omega,eventual,eventual,eventual]
  change target j + target (j+1) = target (j+1)+target j
  exact add_comm _ _

open PowerSeries
private abbrev PS := PowerSeries ℚ
private noncomputable def seq : PS := PowerSeries.mk fun k => (a (k+3):ℚ)

private lemma series_final :
    seq * (-1+X+X^2) =
      -2-2*X-4*X^2-3*X^3-2*X^4-X^5-3*X^6-2*X^7-X^8-X^9-X^10 := by
  have hl : seq * (-1+X+X^2) = -seq+X^1*seq+X^2*seq := by ring
  have hr : (-2-2*X-4*X^2-3*X^3-2*X^4-X^5-3*X^6-2*X^7-X^8-X^9-X^10 : PS) =
      -PowerSeries.C 2-PowerSeries.C 2*X^1-PowerSeries.C 4*X^2-
      PowerSeries.C 3*X^3-PowerSeries.C 2*X^4-X^5-PowerSeries.C 3*X^6-
      PowerSeries.C 2*X^7-X^8-X^9-X^10 := by
    simp only [map_ofNat,pow_one]
  rw [hl,hr]
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,map_neg,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow,PowerSeries.coeff_C,seq,PowerSeries.coeff_mk]
  by_cases h : 11≤n
  · have hne (j : ℕ) (hj : j≤10) : n≠j := by omega
    simp only [if_pos (show 1≤n by omega),if_pos (show 2≤n by omega),
      if_neg (hne 0 (by decide)),if_neg (hne 1 (by decide)),if_neg (hne 2 (by decide)),
      if_neg (hne 3 (by decide)),if_neg (hne 4 (by decide)),if_neg (hne 5 (by decide)),
      if_neg (hne 6 (by decide)),if_neg (hne 7 (by decide)),if_neg (hne 8 (by decide)),
      if_neg (hne 9 (by decide)),if_neg (hne 10 (by decide)),mul_zero,sub_zero]
    rw [stable n h,Nat.cast_add]
    ring
  · interval_cases n <;> norm_num [a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13]

end OMA.SternFourth

open OMA.SternFourth in
theorem OMA.solution : type_of% @OMA.S_oeis_a244474.main := series_final
