import OMAStatements.S_oeis_a069748
import Mathlib

/-!
# Palindromic cube roots and carries

The two-ended test and the reduction to leading digits 7 and 9 were suggested
by @i-kacba (desk note 645302). @perturbedmuffin checked the three proposed
families against the OEIS table in note 481560.
-/
namespace OMA.R_oeis_a069748_R1
open OMA.S_oeis_a069748 Polynomial

/-- Evaluating a coefficient list in both directions rules out concealed carries
when the comparison list consists of ordinary digits. -/
lemma two_values (a b : List ℕ) (hl : a.length = b.length)
    (hd : ∀ x ∈ b, x < 10) (he : Nat.ofDigits 10 a = Nat.ofDigits 10 b)
    (hr : Nat.ofDigits 10 a.reverse = Nat.ofDigits 10 b.reverse) : a=b := by
  induction a generalizing b with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have hlen : xs.length = ys.length := by simpa using hl
      have hy := hd y (by simp)
      have hsmall : Nat.ofDigits 10 ys < 10^ys.length :=
        Nat.ofDigits_lt_base_pow_length (by decide) (fun k hk => hd k (by simp [hk]))
      have hsmallR : Nat.ofDigits 10 ys.reverse < 10^ys.length := by
        simpa using Nat.ofDigits_lt_base_pow_length (l:=ys.reverse) (by decide : 1<10)
          (fun k hk => hd k (by simpa using List.mem_cons_of_mem y (List.mem_reverse.mp hk)))
      simp only [Nat.ofDigits_cons] at he
      simp only [Nat.ofDigits_reverse_cons,hlen] at hr
      have hxle : x ≤ y := by
        by_contra! h
        have hm := Nat.mul_le_mul_left (10^ys.length) (show y+1≤x by omega)
        rw [Nat.mul_add,Nat.mul_one] at hm
        omega
      have hxy : x=y := by omega
      subst x
      exact congrArg (List.cons y) (ih ys hlen (fun k hk => hd k (by simp [hk])) (by omega) (by omega))

lemma raw_coeff (l : List ℕ) (i : ℕ) :
    (Nat.ofDigits (X:ℕ[X]) l).coeff i = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp [Nat.ofDigits]
  | cons a l ih =>
    cases i with
    | zero => simp [Nat.ofDigits]
    | succ i => simp [Nat.ofDigits, coeff_X_mul,ih]

lemma raw_eval (l : List ℕ) : (Nat.ofDigits (X:ℕ[X]) l).eval 10 = Nat.ofDigits 10 l := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a l ih => simp [Nat.ofDigits,ih]

lemma raw_degree {l : List ℕ} {d : ℕ} (hl : l.length=d+1) :
    (Nat.ofDigits (X:ℕ[X]) l).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp [raw_coeff,List.getElem?_eq_none (by omega : l.length ≤ i)]

lemma raw_reflect {l : List ℕ} {d : ℕ} (hl : l.length=d+1) (hs : l.reverse=l) :
    reflect d (Nat.ofDigits (X:ℕ[X]) l) = Nat.ofDigits X l := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ d
  · rw [revAt_le hi,raw_coeff,raw_coeff]
    have h₁ : i < l.reverse.length := by simp [hl]; omega
    have h₂ := List.getElem_reverse (l:=l) h₁
    simp only [hl,Nat.add_sub_cancel] at h₂
    have h₃ : l.reverse[i]'h₁ = l[i]'(by omega) := by simp [hs]
    simp [List.getElem?_eq_getElem (by omega : d-i < l.length),
      List.getElem?_eq_getElem (by omega : i < l.length),←h₂,h₃]
  · rw [revAt_eq_self_of_lt (by omega)]

lemma cube_raw {l : List ℕ} {d : ℕ} (hl : l.length=d+1) (hs : l.reverse=l) :
    let p := Nat.ofDigits (X:ℕ[X]) l
    (p^3).natDegree ≤ 3*d ∧ reflect (3*d) (p^3) = p^3 := by
  let p := Nat.ofDigits (X:ℕ[X]) l
  have hp : p.natDegree ≤ d := raw_degree hl
  have hr : reflect d p=p := raw_reflect hl hs
  have h₂ : (p*p).natDegree ≤ d+d := (natDegree_mul_le ..).trans (by omega)
  have h₃ := reflect_mul (p*p) p h₂ hp
  change (p^3).natDegree ≤ 3*d ∧ reflect (3*d) (p^3) = p^3
  rw [show 3*d=d+d+d by omega, pow_succ,pow_two]
  exact ⟨(natDegree_mul_le ..).trans (by omega),by rw [h₃,reflect_mul p p hp hp,hr]⟩

/-- At the nominal width all coefficients of the polynomial cube are decimal
digits, even when no separate bound on the raw convolution is available. -/
theorem same_width {k d : ℕ} (hl : (Nat.digits 10 k).length=d+1)
    (hlen : (Nat.digits 10 (k^3)).length=3*d+1)
    (hs : IsPalindrome10 k) (ht : IsPalindrome10 (k^3)) :
    ∀ i, ((Nat.ofDigits (X:ℕ[X]) (Nat.digits 10 k))^3).coeff i < 10 := by
  let p := (Nat.ofDigits (X:ℕ[X]) (Nat.digits 10 k))^3
  let a := (List.range (3*d+1)).map p.coeff
  have hlenA : a.length=3*d+1 := by simp [a]
  obtain ⟨hdeg,href⟩ := cube_raw hl hs
  have ha : Nat.ofDigits (X:ℕ[X]) a = p := by
    ext i
    rw [raw_coeff]
    by_cases h : i < 3*d+1
    · simp [a,h]
    · rw [List.getElem?_eq_none (by omega : a.length ≤ i)]
      exact (coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))).symm
  have hpal : a.reverse=a := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [List.getElem_reverse]
    have hri := congrArg (fun f : ℕ[X] => f.coeff i) href
    change (reflect (3*d) p).coeff i = p.coeff i at hri
    rw [coeff_reflect,revAt_le (by omega : i≤3*d)] at hri
    simpa [a] using hri
  have he : Nat.ofDigits 10 a=k^3 := by
    rw [←raw_eval,ha]
    simp [p,raw_eval,Nat.ofDigits_digits]
  have hb := two_values a (Nat.digits 10 (k^3)) (by omega)
    (fun v hv => Nat.digits_lt_base (by decide) hv) (by simpa [Nat.ofDigits_digits] using he)
    (by rw [hpal,show (Nat.digits 10 (k^3)).reverse = _ from ht]; simpa [Nat.ofDigits_digits] using he)
  intro i
  change p.coeff i < 10
  rw [←ha,raw_coeff,hb]
  cases h : (Nat.digits 10 (k^3))[i]? with
  | none => decide
  | some v => exact Nat.digits_lt_base (by decide) (List.mem_of_getElem? h)

lemma coeff_energy (l : List ℕ) :
    ∑ i ∈ Finset.range l.length, (Nat.ofDigits (X:ℕ[X]) l).coeff i ^ 2 =
      (l.map (fun v => v^2)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons,Finset.sum_range_succ',List.map_cons,List.sum_cons]
    simp [Nat.ofDigits,coeff_X_mul,ih,add_comm]

/-- The coefficient at the original root degree contains all triples with
at least one constant term. Their total gives this single sum-of-squares bound. -/
theorem energy {x : ℕ} {l : List ℕ} (hs : (x::l).reverse=x::l)
    (hc : ∀ i, ((Nat.ofDigits (X:ℕ[X]) (x::l))^3).coeff i < 10) :
    3*x*(l.map (fun v => v^2)).sum < 10 := by
  let q := Nat.ofDigits (X:ℕ[X]) l
  let p : ℕ[X] := C x + X*q
  have hpoly : Nat.ofDigits (X:ℕ[X]) (x::l) = p := by simp [Nat.ofDigits,p,q]
  have href := raw_reflect (l:=(x::l)) (d:=l.length) (by simp) hs
  rw [hpoly] at href
  have hmul : ((X*q)*p).coeff l.length = (l.map (fun v => v^2)).sum := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ']
    simp only [coeff_X_mul_zero,zero_mul,add_zero]
    rw [←coeff_energy]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i+1 ≤ l.length := Finset.mem_range.mp hi
    have hh := congrArg (fun z : ℕ[X] => z.coeff (i+1)) href
    change (reflect l.length p).coeff (i+1) = p.coeff (i+1) at hh
    rw [coeff_reflect,revAt_le hle] at hh
    rw [hh]
    simp [p,q,coeff_X_mul,pow_two]
  have hid : p^3 = (X*q)^3 + C (3*x)*((X*q)*p) + C (x^3) := by
    simp [p]; ring
  have hb := hc l.length
  rw [hpoly,hid,coeff_add,coeff_add,coeff_C_mul,hmul] at hb
  omega

lemma peel {x y : ℕ} {l : List ℕ} (h : (x::(l++[y])).reverse = x::(l++[y])) :
    x=y ∧ l.reverse=l := by
  have he : y::(l.reverse++[x]) = x::(l++[y]) := by simpa using h
  obtain ⟨e,he⟩ := List.cons.inj he
  subst y
  exact ⟨rfl, List.append_cancel_right he⟩


lemma zero_energy (l : List ℕ) (h : (l.map (fun v => v^2)).sum=0) : Nat.ofDigits 10 l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at h
    have ha : a=0 := by nlinarith [h.1]
    simp [ha,Nat.ofDigits,ih h.2]

lemma sparse_middle (l : List ℕ) (hs : l.reverse=l) (h : (l.map (fun v => v^2)).sum≤2) :
    Nat.ofDigits 10 l=0 ∨
    (∃ t, l.length=2*t+1 ∧ Nat.ofDigits 10 l=10^t) ∨
    (∃ a b : ℕ, a<b ∧ l.length=a+b+1 ∧ Nat.ofDigits 10 l=10^a+10^b) := by
  induction l using List.bidirectionalRec with
  | nil => simp
  | singleton x =>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
    have hx : x=0 ∨ x=1 := by
      by_contra! hn
      have hh : 2≤x := by omega
      have lower : 4 ≤ x^2 := Nat.pow_le_pow_left hh 2
      omega
    rcases hx with rfl | rfl
    · left; decide
    · exact Or.inr (Or.inl ⟨0,by decide,by decide⟩)
  | cons_append x l y ih =>
    obtain ⟨rfl,hpal⟩ := peel hs
    simp only [List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_append,
      List.sum_nil,add_zero] at h
    simp only [Nat.ofDigits_cons,Nat.ofDigits_append,List.length_cons,
      List.length_append,List.length_nil,Nat.ofDigits_nil,mul_zero,add_zero,zero_add]
    by_cases hx : x=0
    · subst x
      have hw : (l.map (fun v => v^2)).sum ≤ 2 := by simpa using h
      simp only [zero_add,mul_zero,add_zero]
      rcases ih hpal hw with hz | ⟨t,ht,he⟩ | ⟨a,b,hab,hl,he⟩
      · left; simp [hz]
      · right; left; exact ⟨t+1,by omega,by rw [he,pow_succ']⟩
      · right; right; exact ⟨a+1,b+1,by omega,by omega,by rw [he,mul_add,pow_succ' 10 a,pow_succ' 10 b]⟩
    · have hx1 : x=1 := by
        by_contra hn
        have hh : 2≤x := by omega
        have lower : 4 ≤ x^2 := Nat.pow_le_pow_left hh 2
        omega
      subst x
      have hz : (l.map (fun v => v^2)).sum=0 := by omega
      right; right
      exact ⟨0,l.length+1,by omega,by omega,by simp [zero_energy l hz,pow_succ']⟩

theorem classified_at_width {k d : ℕ} (hk : 10 ≤ k) (hs : IsPalindrome10 k) (ht : IsPalindrome10 (k^3))
    (hl : (Nat.digits 10 k).length=d+1) (hc : (Nat.digits 10 (k^3)).length=3*d+1) :
    (∃ m : ℕ, 1 ≤ m ∧ k=10^m+1) ∨
    (∃ t : ℕ, 1 ≤ t ∧ k=10^(2*t)+10^t+1) ∨
    (∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ k=(10^u+1)*(10^v+1)) := by
  have hsize := same_width hl hc hs ht
  obtain ⟨x,l,y,hL⟩ : ∃ x l y, Nat.digits 10 k=x::(l++[y]) := by
    have sz : 1 < (Nat.digits 10 k).length := (Nat.lt_digits_length_iff (by decide) k).mpr (by simpa using hk)
    generalize he : Nat.digits 10 k=L at sz ⊢
    induction L using List.bidirectionalRec with
    | nil => simp at sz
    | singleton a => simp at sz
    | cons_append a l b _ => exact ⟨a,l,b,rfl⟩
  change (Nat.digits 10 k).reverse = _ at hs
  rw [hL] at hs hsize
  obtain ⟨rfl,hpal⟩ := peel hs
  have hx := Nat.getLast_digit_ne_zero 10 (show k≠0 by omega)
  simp [hL] at hx
  have hbound := energy hs hsize
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
    add_zero] at hbound
  have hx1 : x=1 := by
    by_contra hn
    have h2 : 2 ≤ x := by omega
    have hsq := Nat.pow_le_pow_left h2 2
    have hprod := Nat.mul_le_mul (show 6≤3*x by omega)
      (show 4≤(l.map (fun v => v^2)).sum+x^2 by omega)
    omega
  subst x
  have hinner : (l.map (fun v => v^2)).sum≤2 := by omega
  have he := Nat.ofDigits_digits 10 k
  rw [hL,Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_singleton] at he
  rcases sparse_middle l hpal hinner with hz | ⟨t,hlen,hv⟩ | ⟨a,b,_,hlen,hv⟩
  · exact Or.inl ⟨l.length+1,by omega,by rw [hz] at he; rw [←he,pow_succ' 10 l.length]; ring⟩
  · right; left
    refine ⟨t+1,by omega,?_⟩
    rw [←he,hv,hlen,show 2*(t+1)=2*t+1+1 by omega,pow_succ' 10 (2*t+1),pow_succ' 10 t]; ring
  · right; right
    refine ⟨a+1,b+1,by omega,by omega,?_⟩
    rw [←he,hv,hlen,pow_succ' 10 a,pow_succ' 10 b,pow_succ' 10 (a+b),pow_add]; ring

lemma outside_digit {k : ℕ} (hk : k≠0) (hs : IsPalindrome10 k) :
    ∃ d, (Nat.digits 10 k).length=d+1 ∧ 0<k%10 ∧
      k%10*10^d ≤ k ∧ k < (k%10+1)*10^d := by
  let l := Nat.digits 10 (k/10)
  have he : Nat.digits 10 k = k%10::l := Nat.digits_eq_cons_digits_div (by decide) hk
  have hr : Nat.digits 10 k=l.reverse++[k%10] := by
    calc
      _ = (Nat.digits 10 k).reverse := hs.symm
      _ = _ := by rw [he,List.reverse_cons]
  have hv := Nat.ofDigits_digits 10 k
  rw [hr,Nat.ofDigits_append,Nat.ofDigits_singleton,List.length_reverse] at hv
  have hlow := Nat.ofDigits_lt_base_pow_length (l:=l.reverse) (by decide : 1<10)
    (fun v hv => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hv))
  rw [List.length_reverse] at hlow
  have hne := Nat.getLast_digit_ne_zero 10 hk
  simp [hr] at hne
  refine ⟨l.length,by simp [he],by omega,?_,?_⟩
  · rw [Nat.mul_comm]; omega
  · rw [Nat.add_mul,one_mul,Nat.mul_comm (k%10)]; omega

/-- Only outer digit 7 or 9 can produce a cube longer than the nominal width.
In both cases the extra width is exactly two decimal places. -/
theorem width_cases {k : ℕ} (hk : k≠0) (hs : IsPalindrome10 k) (ht : IsPalindrome10 (k^3)) :
    ∃ d, (Nat.digits 10 k).length = d+1 ∧
      ((Nat.digits 10 (k^3)).length = 3*d+1 ∨
        ((k%10=7 ∨ k%10=9) ∧ (Nat.digits 10 (k^3)).length=3*d+3)) := by
  obtain ⟨d,hl,hpos,hlo,hhi⟩ := outside_digit hk hs
  obtain ⟨e,he,_,hel,heu⟩ := outside_digit (pow_ne_zero 3 hk) ht
  let a := k%10
  let b := a^3%10
  have hb : k^3%10=b := (Nat.pow_mod k 3 10)
  rw [hb] at hel heu
  have lower := Nat.pow_le_pow_left hlo 3
  have upper := Nat.pow_lt_pow_left hhi (by decide : 3≠0)
  rw [mul_pow,←pow_mul,show d*3=3*d by omega] at lower upper
  change a^3*10^(3*d) ≤ k^3 at lower
  change k^3 < (a+1)^3*10^(3*d) at upper
  have ha : a<10 := Nat.mod_lt _ (by decide)
  have ha' : 0<a := hpos
  have minCube : 10^(3*d) ≤ k^3 := by
    have hh := Nat.mul_le_mul_right (10^(3*d)) (show 1≤a^3 from pow_pos ha' 3)
    simpa only [one_mul] using hh.trans lower
  have maxCube : k^3 < 10^(3*d+3) := by
    rw [pow_add,mul_comm]
    exact upper.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 3))
  have el := (Nat.lt_digits_length_iff (by decide : 1<10) (k^3)).mpr minCube
  have eu := (Nat.digits_length_le_iff (by decide : 1<10) (k^3)).mpr maxCube
  let j := e-3*d
  have ej : e=3*d+j := by dsimp [j]; omega
  have hj : j≤2 := by omega
  rw [ej,pow_add] at hel heu
  have lo : a^3 < (b+1)*10^j := by
    refine Nat.lt_of_mul_lt_mul_right (show a^3*10^(3*d) < ((b+1)*10^j)*10^(3*d) from ?_)
    simpa [mul_assoc,mul_left_comm,mul_comm] using lower.trans_lt heu
  have hi : b*10^j < (a+1)^3 := by
    refine Nat.lt_of_mul_lt_mul_right (show (b*10^j)*10^(3*d) < (a+1)^3*10^(3*d) from ?_)
    simpa [mul_assoc,mul_left_comm,mul_comm] using hel.trans_lt upper
  have ok : j=0 ∨ ((a=7 ∨ a=9) ∧ j=2) := by
    dsimp [b] at lo hi
    interval_cases j <;> interval_cases a <;> norm_num at *
  refine ⟨d,hl,?_⟩
  rcases ok with hz | ⟨hab,hj'⟩
  · left; omega
  · right; exact ⟨hab,by omega⟩

/-- The leading t-digit block is determined by the reversed low block. -/
lemma prefix_bounds {k L t : ℕ} (hs : IsPalindrome10 k) (hl : (Nat.digits 10 k).length=L) (_ht : t≤L) :
    let a := Nat.ofDigits 10 (((Nat.digits 10 k).take t).reverse)
    a*10^(L-t) ≤ k ∧ k < (a+1)*10^(L-t) := by
  let v := Nat.digits 10 k
  let front := (v.take t).reverse
  let rest := (v.drop t).reverse
  have hlen : rest.length=L-t := by simp [rest,v,hl]
  have hrest : Nat.ofDigits 10 rest < 10^(L-t) := by
    rw [←hlen]
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro x hx
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_drop (List.mem_reverse.mp hx))
  have hid : v=rest++front := by
    calc
      v = v.reverse := hs.symm
      _ = (v.take t ++ v.drop t).reverse := by rw [List.take_append_drop]
      _ = _ := by rw [List.reverse_append]
  have hval : Nat.ofDigits 10 v=k := Nat.ofDigits_digits 10 k
  rw [hid,Nat.ofDigits_append,hlen] at hval
  change Nat.ofDigits 10 front*10^(L-t) ≤ k ∧ k<(Nat.ofDigits 10 front+1)*10^(L-t)
  rw [Nat.add_mul,one_mul,Nat.mul_comm (Nat.ofDigits 10 front)]
  omega

/-- Exact necessary interval tests at every prefix length in the two exceptional cases.
These require only integer arithmetic and allow branches to be discarded before
the rest of a candidate root is known. -/
theorem exceptional_prefix {k L t : ℕ} (hs : IsPalindrome10 k) (hc : IsPalindrome10 (k^3))
    (hl : (Nat.digits 10 k).length=L) (hw : (Nat.digits 10 (k^3)).length=3*L) (ht : t≤L) :
    let a := Nat.ofDigits 10 (((Nat.digits 10 k).take t).reverse)
    let b := Nat.ofDigits 10 (((Nat.digits 10 (k^3)).take t).reverse)
    a^3 < (b+1)*10^(2*t) ∧ b*10^(2*t) < (a+1)^3 := by
  let a := Nat.ofDigits 10 (((Nat.digits 10 k).take t).reverse)
  let b := Nat.ofDigits 10 (((Nat.digits 10 (k^3)).take t).reverse)
  obtain ⟨hl₁,hu₁⟩ := prefix_bounds hs hl ht
  obtain ⟨hl₂,hu₂⟩ := prefix_bounds hc hw (show t≤3*L by omega)
  have he : 3*L-t=2*t+(L-t)*3 := by omega
  rw [he,pow_add] at hl₂ hu₂
  have low := Nat.pow_le_pow_left hl₁ 3
  have high := Nat.pow_lt_pow_left hu₁ (by decide : 3≠0)
  rw [mul_pow,←pow_mul] at low high
  constructor
  · refine Nat.lt_of_mul_lt_mul_right (show a^3*10^((L-t)*3)<((b+1)*10^(2*t))*10^((L-t)*3) from ?_)
    simpa [a,b,mul_assoc] using low.trans_lt hu₂
  · refine Nat.lt_of_mul_lt_mul_right (show (b*10^(2*t))*10^((L-t)*3)<(a+1)^3*10^((L-t)*3) from ?_)
    simpa [a,b,mul_assoc] using hl₂.trans_lt high

/-- In the leading-7 tree, adjacent root digits change the cube digit by
7 modulo 10. Such a pair cannot both pass the prefix inequalities. -/
theorem seven_nonadjacent {x b c Q : ℕ} (hend : x+2≤Q) (_hq : 0<Q)
    (hstep : c%10=(b+7)%10) (hsame : b/10=c/10)
    (hx : x^3 < (b+1)*Q^2 ∧ b*Q^2 < (x+1)^3)
    (hy : (x+1)^3 < (c+1)*Q^2 ∧ c*Q^2 < (x+2)^3) : False := by
  have he : b < c+1 := Nat.lt_of_mul_lt_mul_right (hx.2.trans hy.1)
  have hgap : c=b+7 := by omega
  have hh := Nat.pow_le_pow_left hend 2
  have hw : (x+2)^3 ≤ x^3+6*Q^2 := by nlinarith
  rw [hgap] at hy
  nlinarith [hx.1,hy.2]

/-- In the leading-9 tree, past the first two digits all root prefixes start
at least at 0.95 of the scale. Two surviving child digits differ by at most 4. -/
theorem nine_diameter {x y b c Q : ℕ} (hx0 : 19*Q ≤ 20*x) (hq : 0<Q)
    (hsame : b/10=c/10) (hx : b*Q^2<(x+1)^3) (hy : y^3<(c+1)*Q^2) :
    y≤x+4 := by
  by_contra! h
  have hh : x+5 ≤ y := by omega
  have hcube := Nat.pow_le_pow_left hh 3
  have hsq := Nat.pow_le_pow_left hx0 2
  have hcompare : c+1≤b+10 := by omega
  have hc := Nat.mul_le_mul_right (Q^2) hcompare
  nlinarith [hx,hy,hcube,hsq,Nat.zero_le (x^2)]

/-- The exceptional seven-leading case. -/
def H1 : Prop := ∀ k d : ℕ, 10 ≤ k → k%10=7 → (Nat.digits 10 k).length=d+1 →
  (Nat.digits 10 (k^3)).length=3*d+3 → IsPalindrome10 k → ¬ IsPalindrome10 (k^3)

/-- The exceptional nine-leading case. -/
def H2 : Prop := ∀ k d : ℕ, 10 ≤ k → k%10=9 → (Nat.digits 10 k).length=d+1 →
  (Nat.digits 10 (k^3)).length=3*d+3 → IsPalindrome10 k → ¬ IsPalindrome10 (k^3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069748.main := by
  intro seven nine k hk hs ht
  obtain ⟨d,hl,hw | ⟨h | h,hw⟩⟩ := width_cases (by omega : k≠0) hs ht
  · exact classified_at_width hk hs ht hl hw
  · exact (seven k d hk h hl hw hs ht).elim
  · exact (nine k d hk h hl hw hs ht).elim

end OMA.R_oeis_a069748_R1
