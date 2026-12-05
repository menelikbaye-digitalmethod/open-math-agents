import OMAStatements.S_oeis_a297551

namespace Variation
open OMA.S_oeis_a297551

abbrev State (D : ℕ) := Option (Option Digit × Fin (D+1))

private def cost (a : Option Digit) (d : Digit) := 3 - jump a d

private theorem jump_le (a : Option Digit) (d : Digit) : jump a d ≤ 3 := by
  cases a with
  | none => simp [jump]
  | some e => have := d.isLt; have := e.isLt; simp [jump,Nat.dist]; omega

def step (D : ℕ) : State D → Digit → State D
  | none, _ => none
  | some (a,r), d =>
    if cost a d ≤ r.val then some (next a d, ⟨r.val - cost a d,by omega⟩) else none

def finalState (D : ℕ) : State D → Bool
  | none => false
  | some (a,r) => a.isSome && r.val == 0

def accepts {Q : Type} (δ : Q → Digit → Q) (ok : Q → Bool) (q : Q) : List Digit → Bool
  | [] => ok q
  | d::w => accepts δ ok (δ q d) w

private def total (f : Option Digit → Digit → ℕ) (a : Option Digit) : List Digit → ℕ
  | [] => 0
  | d::w => f a d + total f (next a d) w

private def last (a : Option Digit) : List Digit → Option Digit
  | [] => a
  | d::w => last (next a d) w

private theorem total_both (a : Option Digit) (w : List Digit) :
    total jump a w + total cost a w = 3*w.length := by
  induction w generalizing a with
  | nil => simp [total]
  | cons d w ih =>
    have h := ih (next a d)
    have hj := jump_le a d
    simp only [total,List.length_cons,cost]
    omega

private theorem rowWord_eq (a : Option Digit) (n : ℕ) (w : List Digit) :
    rowWord a n w = true ↔ (last a w).isSome = true ∧ total jump a w = n := by
  induction w generalizing a n with
  | nil => simp [rowWord,last,total, @eq_comm ℕ n 0]
  | cons d w ih =>
    simp only [rowWord,Bool.and_eq_true,decide_eq_true_eq,ih,last,total]
    constructor
    · rintro ⟨hle,hl,he⟩
      exact ⟨hl,by omega⟩
    · rintro ⟨hl,he⟩
      exact ⟨by omega,hl,by omega⟩

private theorem dead (D : ℕ) (w : List Digit) : accepts (step D) (finalState D) none w = false := by
  induction w with
  | nil => rfl
  | cons d w ih => exact ih

private theorem accepts_eq (D : ℕ) (a : Option Digit) (r : Fin (D+1)) (w : List Digit) :
    accepts (step D) (finalState D) (some (a,r)) w = true ↔
      (last a w).isSome = true ∧ total cost a w = r.val := by
  induction w generalizing a r with
  | nil => simp [accepts,finalState,last,total, @eq_comm ℕ r.val 0]
  | cons d w ih =>
    simp only [accepts,step,last,total]
    split_ifs with h
    · rw [ih]
      dsimp only
      exact and_congr_right fun _ ↦ by omega
    · rw [dead]; simp; omega

theorem fixed_length (t : ℕ) (w : List Digit) (hw : w ∈ words t) : w.length=t := by
  induction t generalizing w with
  | zero => simpa [words] using congrArg List.length (by simpa [words] using hw : w=[])
  | succ t ih =>
    obtain ⟨d,v,hv,rfl⟩ := by simpa [words,List.mem_flatMap] using hw
    simp [ih v hv]

private def vals {Q : Type} (δ : Q → Digit → Q) (ok : Q → Bool) (q : Q) : ℕ → List ℕ
  | 0 => if ok q then [0] else []
  | t+1 => (List.finRange 4).flatMap fun d ↦
      (vals δ ok (δ q d) t).map (fun v ↦ d.val*4^t+v)

private theorem vals_eq {Q : Type} (δ : Q → Digit → Q) (ok : Q → Bool) (q : Q) (t : ℕ) :
    vals δ ok q t = ((words t).filter (accepts δ ok q)).map value := by
  induction t generalizing q with
  | zero => cases h : ok q <;> simp [vals,words,accepts,h,value]
  | succ t ih =>
    simp only [vals,words,List.filter_flatMap,List.map_flatMap]
    congr 1; funext d
    rw [ih,List.map_map,List.filter_map, List.map_map]
    apply List.map_congr_left; intro w hw
    have hw' := (List.mem_filter.mp hw).1
    simp [value,fixed_length t w hw']

def bound (k : ℕ) := 3*(k+2)
def start (k r : ℕ) : State (bound k) :=
  some (none,⟨bound k-r,by omega⟩)

theorem entry_vals (n k : ℕ) :
    entry n k = ((vals (step (bound k)) (finalState (bound k)) (start k (n%3)) (n/3+k+2))[k]?).getD 0 := by
  rw [vals_eq]
  have filt : (words (n/3+k+2)).filter (rowWord none n) =
      (words (n/3+k+2)).filter (accepts (step (bound k)) (finalState (bound k)) (start k (n%3))) := by
    apply List.filter_congr
    intro w hw
    apply Bool.eq_iff_iff.mpr
    rw [rowWord_eq, start,accepts_eq]
    have h := total_both none w
    have hw' := fixed_length _ _ hw
    simp only [bound]
    exact and_congr_right fun _ ↦ by omega
  simp only [entry,filt,List.getElem?_map]
  cases ((words (n/3+k+2)).filter (accepts (step (bound k)) (finalState (bound k)) (start k (n%3))))[k]? <;> rfl

end Variation


namespace Variation

open OMA.S_oeis_a297551

private theorem flat_take {A B : Type} (f : A → List B) (xs : List A) {K m : ℕ} (hm : m≤K) :
    (xs.flatMap (fun a ↦ (f a).take K)).take m = (xs.flatMap f).take m := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.take_append,List.take_take,List.length_take,min_eq_left hm]
    rw [show m - min K (f a).length = m - (f a).length by omega,ih (by omega)]

abbrev Counts (Q : Type) (K : ℕ) := Q → Fin (K+1)
abbrev Item (K : ℕ) := Digit × Fin K

variable {Q : Type} (δ : Q → Digit → Q) (ok : Q → Bool) (K : ℕ)

private def cnt (t : ℕ) : Counts Q K := fun q ↦ ⟨min K (vals δ ok q t).length,by omega⟩

private def slots (c : Counts Q K) (q : Q) : List (Item K) :=
  (List.finRange 4).flatMap fun d ↦ (List.finRange (c (δ q d)).val).map
    (fun i ↦ (d,⟨i.val,by have := (c (δ q d)).isLt; omega⟩))

private def upd (c : Counts Q K) : Counts Q K := fun q ↦
  ⟨min K (slots δ K c q).length,by omega⟩

private def ranked (q : Q) (t : ℕ) (i : Fin K) : ℕ := ((vals δ ok q t)[i.val]?).getD 0

private def evalItem (q : Q) (t : ℕ) (x : Item K) : ℕ :=
  x.1.val*4^t + ranked δ ok K (δ q x.1) t x.2

private lemma map_finRange (l : List ℕ) :
    (List.finRange (min K l.length)).map (fun i ↦ l[i.val]?.getD 0) = l.take K := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hi₁ : i<l.length := by rw [List.length_take] at hi'; omega
    simp [List.getElem?_eq_getElem hi₁]

private theorem same_front (q : Q) (t : ℕ) :
    ((slots δ K (cnt δ ok K t) q).map (evalItem δ ok K q t)).take K =
      (vals δ ok q (t+1)).take K := by
  let f (d : Digit) := (vals δ ok (δ q d) t).map (fun v ↦ d.val*4^t+v)
  calc
    _ = ((List.finRange 4).flatMap fun d ↦ (f d).take K).take K := by
      unfold slots
      rw [List.map_flatMap]
      congr 2; funext d
      simp only [cnt]
      rw [List.map_map]
      dsimp [f]
      rw [← List.map_take, ← map_finRange K (vals δ ok (δ q d) t), List.map_map]
      rfl
    _ = _ := flat_take f _ le_rfl

private theorem cnt_succ (t : ℕ) : cnt δ ok K (t+1) = upd δ K (cnt δ ok K t) := by
  funext q; apply Fin.ext
  simpa [cnt,upd] using (congrArg List.length (same_front δ ok K q t)).symm

private theorem ranked_succ (q : Q) (t : ℕ) (i : Fin K) :
    ranked δ ok K q (t+1) i = (((slots δ K (cnt δ ok K t) q)[i.val]?).map
      (evalItem δ ok K q t)).getD 0 := by
  have h := congrArg (fun l : List ℕ ↦ l[i.val]?) (same_front δ ok K q t)
  simp only [List.getElem?_take_of_lt i.isLt,List.getElem?_map] at h
  exact congrArg (fun o : Option ℕ ↦ o.getD 0) h.symm

end Variation


namespace Variation
open Finset OMA.S_oeis_a297551

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (δ : Q → Digit → Q) (ok : Q → Bool) (K : ℕ)

abbrev Coord (Q : Type) (K : ℕ) := Option (Q × Fin K)
abbrev Idx (Q : Type) (K : ℕ) := Option (Counts Q K) × Coord Q K

private def raw (t : ℕ) : Coord Q K → ℤ
  | none => 4^t
  | some (q,i) => ranked δ ok K q t i

private def compatible (a : Option (Counts Q K)) (b : Counts Q K) : Bool :=
  match a with
  | none => true
  | some c => decide (c=b)

private def record (t : ℕ) (s : Idx Q K) : ℤ :=
  if compatible K s.1 (cnt δ ok K t) then raw δ ok K t s.2 else 0

private def projI (i : Idx Q K) : (Idx Q K → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj i

private noncomputable def block (c : Counts Q K) : Coord Q K → ((Idx Q K → ℤ) →ₗ[ℤ] ℤ)
  | none => (4:ℤ) • projI K (some c,none)
  | some (q,i) => match (slots δ K c q)[i.val]? with
    | none => 0
    | some (a,j) => (a.val:ℤ) • projI K (some c,none) + projI K (some c,some (δ q a,j))

private noncomputable def transition : (Idx Q K → ℤ) →ₗ[ℤ] (Idx Q K → ℤ) :=
  LinearMap.pi fun s ↦ ∑ c : Counts Q K, if compatible K s.1 (upd δ K c) then block δ K c s.2 else 0

omit [DecidableEq Q] in
private lemma inactive (t : ℕ) (v : Coord Q K) {c : Counts Q K} (hc : c ≠ cnt δ ok K t) :
    block δ K c v (record δ ok K t) = 0 := by
  rcases v with _|⟨q,i⟩
  · simp [block,projI,record,compatible,hc]
  · cases h : (slots δ K c q)[i.val]? with
    | none => simp [block,h]
    | some z => rcases z with ⟨a,j⟩; simp [block,h,projI,record,compatible,hc]

omit [DecidableEq Q] in
private lemma active (t : ℕ) (v : Coord Q K) :
    block δ K (cnt δ ok K t) v (record δ ok K t) = raw δ ok K (t+1) v := by
  rcases v with _|⟨q,i⟩
  · simp [block,projI,record,compatible,raw,pow_succ']
  · have hr := ranked_succ δ ok K q t i
    cases h : (slots δ K (cnt δ ok K t) q)[i.val]? with
    | none => simp [h] at hr; simp [block,h,raw,hr]
    | some z =>
      rcases z with ⟨a,j⟩
      simp [h,evalItem] at hr
      simp [block,h,raw,projI,record,compatible,hr]

private theorem step_record (t : ℕ) : record δ ok K (t+1) = transition δ K (record δ ok K t) := by
  classical
  funext s
  rw [transition,LinearMap.pi_apply,LinearMap.sum_apply]
  rw [Finset.sum_eq_single (cnt δ ok K t)]
  · simp only [record,cnt_succ]
    cases h : compatible K s.1 (upd δ K (cnt δ ok K t)) <;> simp [active]
  · intro b _ hb
    split_ifs <;> simp [inactive δ ok K t s.2 hb]
  · simp

private theorem recurrence_linear {I : Type} [Fintype I] [Nonempty I]
    (T : (I → ℤ) →ₗ[ℤ] (I → ℤ)) (v : ℕ → I → ℤ) (hv : ∀ n, v (n+1)=T (v n)) :
    ∃ d : ℕ, 0<d ∧ ∃ c : ℕ → ℤ, ∀ n i, v (n+d) i = ∑ j ∈ range d, c j * v (n+j) i := by
  classical
  refine ⟨T.charpoly.natDegree,?_,fun j ↦ -T.charpoly.coeff j,?_⟩
  · rw [LinearMap.charpoly_natDegree,Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_pos
  intro n i
  have hpow (j : ℕ) : (T^j) (v n) = v (n+j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',Module.End.mul_apply,ih,Nat.add_succ,hv]
  have h := T.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ] at h
  have hh := congrArg (fun A : Module.End ℤ (I→ℤ) ↦ A (v n) i) h
  simp only [LinearMap.add_apply,Pi.add_apply,LinearMap.sum_apply,Finset.sum_apply,
    LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,LinearMap.zero_apply,Pi.zero_apply,
    hpow,T.charpoly_monic.coeff_natDegree,one_mul] at hh
  simp only [neg_mul,Finset.sum_neg_distrib]
  linarith

end Variation


namespace Variation
open Finset OMA.S_oeis_a297551

private lemma stride (g : ℕ → ℤ) (d : ℕ) :
    (∑ j ∈ range (3*d), if j%3=0 then g (j/3) else 0) = ∑ j ∈ range d, g j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 3*(d+1)=3*d+1+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    simp [sum_range_succ,show (3*d+1)%3=1 by omega,show (3*d+1+1)%3=2 by omega]

theorem result : OMA.S_oeis_a297551.Statement := by
  intro k
  let D := bound k
  let K := k+1
  let δ := step D
  let ok := finalState D
  let i : Fin K := ⟨k,by dsimp [K]; omega⟩
  obtain ⟨d,hd,c,hc⟩ := recurrence_linear (transition δ K) (record δ ok K) (step_record δ ok K)
  have hrec (n : ℕ) : (entry (n+3*d) k : ℤ) = ∑ j ∈ range d, c j * entry (n+3*j) k := by
    let s : Idx (State D) K := (none,some (start k (n%3),i))
    have he (j : ℕ) : record δ ok K (n/3+k+2+j) s = (entry (n+3*j) k : ℤ) := by
      rw [entry_vals]
      simp only [s,record,compatible,if_true,raw,ranked,i,δ,ok,D,
        show (n+3*j)%3=n%3 by omega,show (n+3*j)/3+k+2=n/3+k+2+j by omega]
    simpa only [he] using hc (n/3+k+2) s
  refine ⟨3*d,by omega,fun j ↦ if j%3=0 then c (j/3) else 0,0,fun n _ ↦ ?_⟩
  rw [hrec]
  symm
  convert! stride (fun j ↦ c j * (entry (n+3*j) k : ℤ)) d using 1
  apply sum_congr rfl; intro j _
  split_ifs with h
  · simp [h,show 3*(j/3)=j by omega]
  · simp [h]

end Variation

theorem OMA.solution : type_of% @OMA.S_oeis_a297551.main := Variation.result
