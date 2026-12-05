import OMAStatements.S_oeis_a308727

/-!
The digit-sum-square permutation conjecture of Jean-Marc Falcoz and Eric Angelini.
Assume an integer is missing. Each visit to an adjacent digit sum forces a distinct
successor bounded by that integer. Decimal blocks with one nonzero digit supply
many candidates with a given digit sum. Three square-sum edges with controlled
intermediate sizes propagate a bound to every digit sum d: some omitted number
is below 10^(K*d) for one uniform K. The next square above the current digit sum
then gives a uniform bound on the entire sequence, contradicting injectivity.
-/

namespace SquareDigits
open OMA.S_oeis_a308727

lemma ds_pow (j : ℕ) : ds (10^j) = 1 := by
  unfold ds
  have hd := Nat.digits_base_pow_mul (b := 10) (k := j) (m := 1) (by decide) (by decide)
  simpa using congrArg List.sum hd

lemma ds_block {L j : ℕ} (hj : j < L) (x : ℕ) :
    ds (10^j + 10^L*x) = ds x+1 := by
  by_cases hx : x = 0
  · subst x
    simpa only [Nat.mul_zero,Nat.add_zero,show ds 0 = 0 by decide,Nat.zero_add] using ds_pow j
  have hlow : (10:ℕ)^j < 10^L := Nat.pow_lt_pow_right (by decide) hj
  have hlen := (Nat.digits_length_le_iff (b := 10) (k := L) (by decide) _).mpr hlow
  have eq := Nat.digits_append_zeroes_append_digits (b := 10) (k := L-(Nat.digits 10 (10^j)).length)
    (n := 10^j) (m := x) (by decide) (by omega)
  rw [Nat.add_sub_of_le hlen] at eq
  unfold ds
  rw [← eq]
  simp only [List.sum_append, List.sum_replicate_nat, Nat.mul_zero, add_zero]
  have := ds_pow j
  unfold ds at this
  omega

def blockSet (L : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | d+1 => ((blockSet L d) ×ˢ Finset.range L).image (fun z => 10^z.2 + 10^L*z.1)

lemma blockSet_spec (L d : ℕ) :
    (blockSet L d).card = L^d ∧
      ∀ x ∈ blockSet L d, ds x=d ∧ x<10^(L*d) := by
  induction d with
  | zero => simp [blockSet,ds]
  | succ d ih =>
    constructor
    · rw [blockSet,Finset.card_image_of_injOn]
      · simp [ih.1,pow_succ]
      · rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj he
        have hi := Finset.mem_range.mp (Finset.mem_product.mp hxi).2
        have hj := Finset.mem_range.mp (Finset.mem_product.mp hyj).2
        change 10^i + 10^L*x = 10^j + 10^L*y at he
        have h1 : (10:ℕ)^i < 10^L := Nat.pow_lt_pow_right (by decide) hi
        have h2 : (10:ℕ)^j < 10^L := Nat.pow_lt_pow_right (by decide) hj
        have hmod := congrArg (fun z : ℕ => z % 10^L) he
        simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hmod
        have hij : i=j := Nat.pow_right_injective (by decide : 2 ≤ 10) hmod
        subst j
        have hxy := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (10:ℕ)^L) (Nat.add_left_cancel he)
        simp [hxy]
    · intro x hx
      obtain ⟨⟨y,j⟩,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy,hj⟩ := Finset.mem_product.mp hy
      obtain ⟨hs,hl⟩ := ih.2 y hy
      have hj' := Finset.mem_range.mp hj
      change ds (10^j+10^L*y) = d+1 ∧ 10^j+10^L*y < _
      refine ⟨(ds_block hj' y).trans (by rw [hs]),?_⟩
      have hlo : (10:ℕ)^j < 10^L := Nat.pow_lt_pow_right (by decide) hj'
      calc
        10^j + 10^L*y < 10^L*(y+1) := by rw [Nat.mul_succ]; omega
        _ ≤ 10^L * 10^(L*d) := Nat.mul_le_mul_left _ hl
        _ = _ := by rw [Nat.mul_succ,pow_add]; ac_rfl

lemma ds_le_digits (x : ℕ) : ds x ≤ 9*(Nat.digits 10 x).length := by
  have aux (l : List ℕ) (h : ∀ a ∈ l, a ≤ 9) : l.sum ≤ 9*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := h a (by simp)
      have ht := ih (fun v hv => h v (by simp [hv]))
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  exact aux _ (fun _ hv => by have := Nat.digits_lt_base (by decide : 1 < 10) hv; omega)

end SquareDigits

namespace SquareDigits

/-- Every positive digit sum d is three square-sum edges from a. The two
internal vertices have size comparable to d, uniformly in d for fixed a. -/
lemma square_path (a d : ℕ) (hd : 0 < d) :
    ∃ s t : ℕ, 0 < s ∧ s ≤ t ∧ t ≤ (1000*(a+2))*d ∧
      IsSquare (s+a) ∧ IsSquare (t+s) ∧ IsSquare (d+t) := by
  let z := d+a
  let n := z.sqrt
  have hn : n*n ≤ z := Nat.sqrt_le _
  have hn' : z < (n+1)*(n+1) := Nat.lt_succ_sqrt _
  obtain ⟨b,hlo,hhi,hop⟩ : ∃ b : ℕ, n+5 ≤ b ∧ b ≤ n+6 ∧ (b*b)%2 ≠ z%2 := by
    have hpar (x : ℕ) : (x*x)%2 = x%2 := by
      rw [Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h]
    by_cases h : (n+5)%2 = z%2
    · exact ⟨n+6,by omega,le_rfl,by rw [hpar]; omega⟩
    · exact ⟨n+5,le_rfl,by omega,by rw [hpar]; exact h⟩
  have hb1 := Nat.mul_self_le_mul_self hlo
  have hb2 := Nat.mul_self_le_mul_self hhi
  have hzlt : z < b*b := by nlinarith only [hb1,hn',Nat.zero_le n]
  let r := (b*b-z)/2
  have hrem : (b*b-z)%2=1 := by omega
  have hr : z+2*r+1=b*b := by dsimp [r]; omega
  have hrlo : 3*n+8 ≤ r := by nlinarith only [hr,hn',hb1,Nat.zero_le n]
  have hrhi : r ≤ 6*n+18 := by nlinarith only [hr,hn,hb2]
  have hrrlo := Nat.mul_self_le_mul_self hrlo
  have hrrhi := Nat.mul_self_le_mul_self hrhi
  have hdz : d ≤ z := by dsimp [z]; omega
  have haz : a ≤ z := by dsimp [z]; omega
  have hnlin : n ≤ z := Nat.sqrt_le_self _
  let s := b*b-a
  let t := r*r-d
  have hs : s+a=b*b := by dsimp [s]; omega
  have ht : t+d=r*r := by dsimp [t]; apply Nat.sub_add_cancel; nlinarith only [hdz,hn',hrrlo,Nat.zero_le n]
  have hspos : 0 < s := by omega
  have hst : s ≤ t := by nlinarith only [hs,ht,hdz,hn',hb2,hrrlo,Nat.zero_le n,Nat.zero_le a]
  have hzbd : z+1 ≤ (a+2)*d := by dsimp [z]; nlinarith only [Nat.mul_le_mul_left a hd, hd]
  have htb : t ≤ 1000*(z+1) := by nlinarith only [ht,hrrhi,hn,hnlin,Nat.zero_le d,Nat.zero_le z]
  refine ⟨s,t,hspos,hst,by nlinarith only [htb,Nat.mul_le_mul_left 1000 hzbd],
    ⟨b,hs⟩, ⟨r+1,?_⟩, ⟨r,by omega⟩⟩
  dsimp [z] at hr
  nlinarith only [hr,ht,hs]

lemma small_neighbor {d K : ℕ} (hd : d ≤ 9*(100*(K+1)^2)) :
    ∃ t : ℕ, 0 < t ∧ IsSquare (d+t) ∧ K*t ≤ 100*(K+1)^2 := by
  let n := d.sqrt
  have hn : n*n ≤ d := Nat.sqrt_le _
  have hn' : d < (n+1)*(n+1) := Nat.lt_succ_sqrt _
  have hbound : n ≤ 30*(K+1) := by
    by_contra! h
    have h' := Nat.mul_self_le_mul_self h
    nlinarith
  let t := (n+1)*(n+1)-d
  have he : t+d = (n+1)*(n+1) := by dsimp [t]; omega
  have ht : t ≤ 2*n+1 := by nlinarith
  refine ⟨t,by omega,⟨n+1,by omega⟩,?_⟩
  nlinarith [Nat.mul_le_mul_left K ht,Nat.mul_le_mul_left K hbound]

end SquareDigits

namespace SquareDigits
open OMA.S_oeis_a308727

private noncomputable def value (k : ℕ) := (terms k).headD 0
private lemma value_zero : value 0 = 1 := rfl

private lemma mem_terms {k x : ℕ} : x ∈ terms k ↔ ∃ i ≤ k, x=value i := by
  induction k with
  | zero => simp [terms,value_zero]
  | succ k ih =>
    change x ∈ value (k+1) :: terms k ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨k+1,le_rfl,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      obtain hlt | rfl := lt_or_eq_of_le hi
      · exact Or.inr ⟨i,by omega,h⟩
      · exact Or.inl h

private lemma step (k : ℕ) : 0 < value (k+1) ∧ value (k+1) ∉ terms k ∧ P (value k) (value (k+1)) := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ P (value k) m})
  let D := ds (value k)
  let t := (D+1)^2-D
  have hsq : D+t=(D+1)*(D+1) := by dsimp [t]; rw [Nat.add_sub_of_le (by nlinarith),pow_two]
  have ht : 0<t := by nlinarith
  let L := (terms k).length+2
  have hspec := blockSet_spec L t
  have hcard : (terms k).toFinset.card < (blockSet L t).card := by
    have hlen := List.toFinset_card_le (terms k)
    have hL : L ≤ L^t := Nat.le_pow (by omega)
    rw [hspec.1]
    dsimp [L] at *
    omega
  obtain ⟨x,hx,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hd,_⟩ := hspec.2 _ hx
  have hp : 0 < x := by
    by_contra! h
    have he : x=0 := by omega
    rw [he,show ds 0=0 by decide] at hd
    omega
  exact ⟨x,hp,by simpa using hout,⟨D+1,by change D+ds x=_; rw [hd,hsq]⟩⟩

private lemma value_pos (k : ℕ) : 0 < value k := by
  cases k with
  | zero => decide
  | succ k => exact (step k).1

private lemma value_injective : Function.Injective value := by
  have h {i j : ℕ} (hij : i<j) : value i ≠ value j := by
    cases j with
    | zero => omega
    | succ j =>
      intro he
      exact (step j).2.1 (mem_terms.mpr ⟨i,by omega,he.symm⟩)
  intro i j he
  rcases lt_trichotomy i j with hh | hh | hh
  · exact False.elim (h hh he)
  · exact hh
  · exact False.elim (h hh he.symm)

private def Missing (y : ℕ) := ∀ k, value k ≠ y

private lemma upper {k y : ℕ} (hy : 0<y) (hm : Missing y) (hp : IsSquare (ds (value k)+ds y)) :
    value (k+1) ≤ y := by
  apply Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ P (value k) m})
  refine ⟨hy,?_,hp⟩
  intro hh
  obtain ⟨i,_,hi⟩ := mem_terms.mp hh
  exact hm i hi.symm

private def SmallMissing (K d : ℕ) :=
  ∃ x, 0<x ∧ ds x=d ∧ Missing x ∧ x<10^(K*d)

private lemma propagate {y d K : ℕ} (hy : 0<y) (hm : Missing y) (hd : 0<d)
    (he : IsSquare (d+ds y)) (hb : y<10^(K*d)) : SmallMissing (10^K+1) d := by
  classical
  let L := 10^K+1
  let S := blockSet L d
  obtain ⟨hcard,hspec⟩ := blockSet_spec L d
  by_contra h
  have each (x : S) : ∃ k, value k = x.val := by
    by_contra! miss
    obtain ⟨hx,hl⟩ := hspec x x.property
    have hpos : 0 < x.val := by
      by_contra! h0
      have hh : x.val=0 := by omega
      rw [hh,show ds 0=0 by decide] at hx
      omega
    exact h ⟨x,hpos,hx,miss,hl⟩
  let ix (x : S) := Classical.choose (each x)
  have hv (x : S) : value (ix x) = x.val := Classical.choose_spec (each x)
  have hsucc (x : S) : value (ix x+1) ≤ y :=
    upper hy hm (by rw [hv,(hspec x x.property).1]; exact he)
  let f (x : S) : Fin (y+1) := ⟨value (ix x+1),by have := hsucc x; omega⟩
  have hinj : Function.Injective f := by
    intro x z heq
    have eqv : value (ix x+1) = value (ix z+1) := congrArg Fin.val heq
    have hix : ix x=ix z := Nat.succ.inj (value_injective eqv)
    exact Subtype.ext ((hv x).symm.trans (hix ▸ hv z))
  have hle := Fintype.card_le_of_injective f hinj
  have hle' : (blockSet L d).card ≤ y+1 := by simpa [S] using hle
  rw [hcard] at hle'
  have hl : (10^K)^d < L^d := Nat.pow_lt_pow_left (by dsimp [L]; omega) (by omega)
  rw [pow_mul] at hb
  omega

private lemma uniform_missing {y : ℕ} (hy : 0<y) (hm : Missing y) :
    ∃ K : ℕ, ∀ d : ℕ, 0<d → SmallMissing K d := by
  let A := y+1
  let B := 10^A+1
  let C := 10^B+1
  let E := 1000*(ds y+2)
  refine ⟨10^(C*E)+1,?_⟩
  intro d hd
  obtain ⟨s,t,hs,hst,htd,hsa,hts,hdt⟩ := square_path (ds y) d hd
  have ht : 0<t := by omega
  have hyb : y<10^(A*s) := by
    have hl : A ≤ A*s := Nat.le_mul_of_pos_right A hs
    have hA : A < 10^A := Nat.lt_pow_self (by decide)
    exact (Nat.lt_succ_self y).trans (hA.trans_le (Nat.pow_le_pow_right (by decide) hl))
  obtain ⟨u,hu,hus,hum,hub⟩ := propagate hy hm hs hsa hyb
  have hut : u<10^(B*t) := hub.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left B hst))
  obtain ⟨v,hv,hvt,hvm,hvb⟩ := propagate hu hum ht (hus ▸ hts) hut
  apply propagate hv hvm hd (hvt ▸ hdt)
  apply hvb.trans_le
  apply Nat.pow_le_pow_right (by decide)
  change C*t ≤ C*E*d
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ htd

private lemma surjective_pos {m : ℕ} (hm : 0 < m) : ∃ k, value k=m := by
  by_contra! miss
  obtain ⟨K,hK⟩ := uniform_missing hm miss
  let L := 100*(K+1)^2
  have bound (k : ℕ) : value k < 10^L := by
    induction k with
    | zero =>
      rw [value_zero]
      exact one_lt_pow₀ (by decide : 1 < (10:ℕ)) (by dsimp [L]; positivity)
    | succ k ih =>
      have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr ih
      have hd := (ds_le_digits (value k)).trans (Nat.mul_le_mul_left 9 hlen)
      obtain ⟨t,ht,hsq,hcap⟩ := small_neighbor (K := K) hd
      obtain ⟨y,hy,he,hy',hsize⟩ := hK t ht
      exact (upper hy hy' (he ▸ hsq)).trans_lt
        (hsize.trans_le (Nat.pow_le_pow_right (by decide) hcap))
  let f (k : ℕ) : Fin (10^L) := ⟨value k,bound k⟩
  have hinj : Function.Injective f := fun i j h => value_injective (congrArg Fin.val h)
  exact not_injective_infinite_finite f hinj

private lemma tlen (k : ℕ) : (terms k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms,List.length_cons,ih]

private lemma index_value (k : ℕ) : a (k+1)=value k := by
  unfold a
  rw [List.getD_reverse _ (by rw [tlen]; omega),tlen]
  have h : k+1+1-1-(k+1-1)=1 := by omega
  rw [h]
  cases k <;> rfl

private lemma bijective : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|n) hn
    · exact False.elim (by exact Nat.not_succ_le_zero 0 hn)
    · exact (index_value n) ▸ value_pos n
  · rintro (_|i) hi (_|j) hj h
    all_goals first | exact False.elim (Nat.not_succ_le_zero 0 hi) |
      exact False.elim (Nat.not_succ_le_zero 0 hj) | skip
    rw [index_value,index_value] at h
    exact congrArg Nat.succ (value_injective h)
  · intro m hm
    obtain ⟨k,hk⟩ := surjective_pos hm
    exact ⟨k+1,by change 1 ≤ k+1; omega,(index_value k).trans hk⟩

end SquareDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a308727.main := SquareDigits.bijective
