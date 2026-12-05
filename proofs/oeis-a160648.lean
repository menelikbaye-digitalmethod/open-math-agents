import OMAStatements.S_oeis_a160648
import Mathlib

namespace Arnold
open OMA.S_oeis_a160648

lemma parts_more {lo k : ℕ} (hk : lo ≤ k+1) (n : ℕ) :
    partitions lo (k+1) n=partitions lo k n ++
      (if k+1 ≤ n then (partitions lo (k+1) (n-(k+1))).map ((k+1)::·) else []) := by
  rw [partitions.eq_def,dif_pos (show 0<k+1 ∧ lo ≤ k+1 by omega),Nat.add_sub_cancel]
  by_cases h:k+1 ≤ n
  · rw [dif_pos h,if_pos h]
  · rw [dif_neg h,if_neg h]

lemma parts_empty {lo k : ℕ} (h : k<lo ∨ k=0) (n : ℕ) :
    partitions lo k n=if n=0 then [[]] else [] := by
  rw [partitions.eq_def,dif_neg (show ¬(0<k ∧ lo ≤ k) by omega)]

/-- A weakly decreasing list with all parts in the specified positive range. -/
def Valid (lo k : ℕ) : List ℕ → Prop
  | [] => True
  | x::xs => 0<x ∧ lo ≤ x ∧ x ≤ k ∧ Valid lo x xs

lemma valid_mono {lo k j w} (h : k ≤ j) (v : Valid lo k w) : Valid lo j w := by
  cases w with
  | nil => trivial
  | cons x xs => exact ⟨v.1,v.2.1,v.2.2.1.trans h,v.2.2.2⟩

lemma mem_parts (lo k n : ℕ) (w : List ℕ) :
    w ∈ partitions lo k n ↔ w.sum=n ∧ Valid lo k w := by
  induction n using Nat.strong_induction_on generalizing k w with
  | h n small =>
    induction k generalizing w with
    | zero =>
      rw [partitions.eq_def]
      simp only [Nat.lt_irrefl,false_and,dite_false]
      cases w with
      | nil => by_cases z:n=0 <;> simp [z,Valid,eq_comm]
      | cons x xs => by_cases z:n=0 <;> simp [z,Valid] <;> omega
    | succ k ih =>
      by_cases ok : lo ≤ k+1
      · rw [parts_more ok,List.mem_append,ih]
        have branch : w ∈ (if k+1 ≤ n then (partitions lo (k+1) (n-(k+1))).map ((k+1)::·) else []) ↔
          ∃ xs, w=(k+1)::xs ∧ k+1 ≤ n ∧ xs.sum=n-(k+1) ∧ Valid lo (k+1) xs := by
          by_cases h : k+1 ≤ n
          · rw [if_pos h]
            simp only [List.mem_map,small (n-(k+1)) (by omega),h,true_and]
            constructor
            · rintro ⟨xs,⟨hs,hv⟩,rfl⟩;exact ⟨xs,rfl,hs,hv⟩
            · rintro ⟨xs,rfl,hs,hv⟩;exact ⟨xs,⟨hs,hv⟩,rfl⟩
          · simp [h]
        rw [branch]
        constructor
        · rintro (⟨hs,hv⟩|⟨xs,rfl,hN,hs,hv⟩)
          · exact ⟨hs,valid_mono (by omega) hv⟩
          · exact ⟨by simp;omega,by exact ⟨by omega,ok,le_rfl,hv⟩⟩
        · rintro ⟨hs,hv⟩
          cases w with
          | nil => exact Or.inl ⟨hs,trivial⟩
          | cons x xs =>
            obtain ⟨xp,lx,xx,vx⟩ := hv
            by_cases h:x=k+1
            · subst x;right;exact ⟨xs,rfl,by simp at hs;omega,by simp at hs;omega,vx⟩
            · left;exact ⟨hs,xp,lx,by omega,vx⟩
      · have h : ¬(0<k+1 ∧ lo ≤ k+1) := by omega
        rw [parts_empty (Or.inl (by omega : k+1<lo))]
        cases w with
        | nil => by_cases z:n=0 <;> simp [z,Valid,eq_comm]
        | cons x xs => by_cases z:n=0 <;> simp [z,Valid] <;> omega

lemma parts_nodup (lo k n : ℕ) : (partitions lo k n).Nodup := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n small =>
    induction k with
    | zero => rw [partitions.eq_def];simp;split <;> simp
    | succ k ih =>
      rw [partitions.eq_def]
      split
      · simp only [Nat.add_sub_cancel];split
        · rename_i h
          apply List.nodup_append.mpr
          refine ⟨ih,(small (n-(k+1)) (by omega) (k+1)).map (by simp [Function.Injective]),?_⟩
          intro w hw w' hw' eq
          subst w'
          obtain ⟨xs,_,rfl⟩ := List.mem_map.mp hw'
          have h := ((mem_parts lo k n _).mp hw).2.2.2.1;omega
        · simpa using ih
      · split <;> simp

end Arnold

namespace Arnold
open OMA.S_oeis_a160648
abbrev Series := ℤ → ℤ

def sh (r : ℕ) (F : Series) : Series := fun i=>F (i-r)
def df (r : ℕ) (F : Series) : Series := F-sh r F
def delta : Series := fun i=>if i=0 then 1 else 0
def P (lo k : ℕ) : Series := fun i=>if 0 ≤ i then ((partitions lo k i.toNat).length:ℤ) else 0
def Q (k : ℕ) : Series := fun i=>if 0 ≤ i then ((partitions 3 k i.toNat).countP threeEqual:ℤ) else 0

lemma sh_zero (F : Series) : sh 0 F=F := by ext i;simp [sh]
lemma sh_comp (a b : ℕ) (F : Series) : sh a (sh b F)=sh (a+b) F := by ext i;simp [sh];congr 1;ring
lemma sh_add (a : ℕ) (F G : Series) : sh a (F+G)=sh a F+sh a G := rfl
lemma sh_sub (a : ℕ) (F G : Series) : sh a (F-G)=sh a F-sh a G := rfl
lemma df_sh (a b : ℕ) (F : Series) : df a (sh b F)=sh b (df a F) := by
  simp only [df,sh_sub,sh_comp,Nat.add_comm a b]
lemma df_add (a : ℕ) (F G : Series) : df a (F+G)=df a F+df a G := by simp only [df,sh_add];abel
lemma df_df (a b : ℕ) (F : Series) : df a (df b F)=df b (df a F) := by
  simp only [df,sh_sub,sh_comp,Nat.add_comm a b];abel

lemma P_empty {lo k : ℕ} (h : k<lo ∨ k=0) : P lo k=delta := by
  ext i;by_cases hp : 0 ≤ i
  · have hf : ¬(0<k ∧ lo ≤ k) := by omega
    simp only [P,delta,if_pos hp,parts_empty h]
    by_cases z : i=0
    · subst i;rfl
    · have := show i.toNat≠0 by omega
      simp [this,z]
  · simp [P,delta,hp,show i≠0 by omega]

lemma P_negative (lo k : ℕ) {i : ℤ} (h : i<0) : P lo k i=0 := by simp [P,show ¬0 ≤ i by omega]

lemma P_diff {lo k : ℕ} (hk : lo ≤ k+1) : df (k+1) (P lo (k+1))=P lo k := by
  ext i
  by_cases nn : 0 ≤ i
  · have ix : (i.toNat:ℤ)=i := Int.toNat_of_nonneg nn
    have e := parts_more hk i.toNat
    change P lo (k+1) i-P lo (k+1) (i-(k+1:ℕ))=P lo k i
    by_cases kk : k+1 ≤ i.toNat
    · have pos : 0 ≤ i-(k+1:ℕ) := by omega
      have idx : (i-(k+1:ℕ)).toNat=i.toNat-(k+1) := by omega
      rw [if_pos kk] at e
      unfold P
      rw [if_pos nn,if_pos pos,idx,e]
      simp [nn]
    · have neg : i-(k+1:ℕ)<0 := by omega
      rw [P_negative _ _ neg]
      rw [if_neg kk,List.append_nil] at e
      simp only [P,if_pos nn,e,sub_zero]
  · have neg : i-(k+1:ℕ)<0 := by omega
    change P lo (k+1) i-P lo (k+1) _=P lo k i
    simp only [P_negative _ _ (show i<0 by omega),P_negative _ _ neg,sub_zero]

lemma df_unique {a : ℕ} (hp : 0<a) {F G : Series}
    (hn : ∀ i<0, F i=G i) (he : df a F=df a G) : F=G := by
  have all (n : ℕ) : F n=G n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have e := congrFun he (n:ℤ)
      change F n-F ((n:ℤ)-a)=G n-G ((n:ℤ)-a) at e
      have t : F ((n:ℤ)-a)=G ((n:ℤ)-a) := by
        by_cases h : a ≤ n
        · have t:=ih (n-a) (by omega);simpa [Nat.cast_sub h] using t
        · exact hn _ (by omega)
      omega
  ext i;by_cases h : 0 ≤ i
  · simpa [Int.toNat_of_nonneg h] using all i.toNat
  · exact hn i (by omega)

def cut (F : Series) := df 1 (df 2 F)

lemma cut_neg (lo k : ℕ) {i : ℤ} (hn : i<0) : cut (P lo k) i=0 := by
  simp only [cut,df,Pi.sub_apply,sh]
  repeat' rw [P_negative _ _ (by omega)]
  norm_num

lemma cut_shift (a : ℕ) (F : Series) : cut (sh a F)= sh a (cut F) := by simp only [cut,df_sh]
lemma cut_add (F G : Series) : cut (F+G)=cut F+cut G := by simp only [cut,df_add]
lemma cut_diff (a : ℕ) (F : Series) : df a (cut F)=cut (df a F) := by
  unfold cut;rw [df_df a 1,df_df a 2]

lemma cutP (k : ℕ) (hk : 2 ≤ k) : cut (P 1 k)=P 3 k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [cut,P_diff (k:=1) (by decide : 1 ≤ 2),P_diff (k:=0) (by decide : 1 ≤ 1),
      P_empty (by decide : 0<1 ∨ 0=0),P_empty (by decide : 2<3 ∨ 2=0)]
  | succ k hk ih =>
    apply df_unique (a:=k+1) (by omega) (fun i hi=>by rw [cut_neg _ _ hi,P_negative _ _ hi])
    rw [cut_diff,P_diff (by omega : 1 ≤ k+1),P_diff (by omega : 3 ≤ k+1),ih]

end Arnold

namespace Arnold
open OMA.S_oeis_a160648

def H (r : ℕ) : ℕ → Series
  | 0 => P 1 0
  | k+1 => H r k+sh (r*(k+1)) (P 1 (k+1))

lemma transfer_one (k : ℕ) : H 1 k=P 1 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [H,ih,one_mul,←P_diff (by omega : 1 ≤ k+1)];unfold df;abel

lemma transfer (r k : ℕ) : H (r+1) k=df r (H r k)+sh (r*(k+1)) (P 1 k) := by
  induction k with
  | zero => simp [H,df]
  | succ k ih =>
    have z := congrArg (sh (r*(k+1))) (P_diff (by omega : 1 ≤ k+1))
    simp only [df,sh_sub,sh_comp] at z
    have e : (r+1)*(k+1)=r*(k+1)+(k+1) := by ring
    have f : r*(k+1+1)=r+r*(k+1) := by ring
    simp only [H,ih,df,sh_add,sh_comp,e,f];rw [←z];abel

def Trunc (k : ℕ) (F G : Series) := ∀ i : ℤ, i ≤ k → F i=G i

lemma trunc_diff {k F G} (h : Trunc k F G) (r : ℕ) : Trunc k (df r F) (df r G) := by
  intro i hi;change F i-F (i-r)=G i-G (i-r);rw [h i hi,h _ (by omega)]

lemma sub_top (k : ℕ) : Trunc k (H 3 k) (cut (P 1 k)) := by
  have he (r : ℕ) (hr : 1 ≤ r) : Trunc k (H (r+1) k) (df r (H r k)) := by
    intro i hi;rw [transfer];change _+P 1 k (i-(r*(k+1):ℕ))=_
    have hmul:=Nat.le_mul_of_pos_left (k+1) hr
    rw [P_negative _ _ (by omega),add_zero]
  have h:=trunc_diff (he 1 (by omega)) 2
  intro i hi; rw [he 2 (by omega) i hi,h i hi,transfer_one,df_df 2 1];rfl

lemma P_small_same (lo k : ℕ) : Trunc k (P lo k) (fun i=>if 0 ≤ i then ((partitions lo i.toNat i.toNat).length:ℤ) else 0) := by
  intro i hi
  by_cases hp : 0 ≤ i
  · have lim : i.toNat ≤ k := by omega
    have ss (j : ℕ) (h : i.toNat ≤ j) :
        partitions lo j i.toNat=partitions lo i.toNat i.toNat := by
      induction j, h using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        by_cases ok : lo ≤ j+1
        · rw [parts_more ok,if_neg (by omega),List.append_nil,ih]
        · rw [parts_empty (Or.inl (by omega : j+1<lo)),parts_empty (Or.inl (by omega : i.toNat<lo))]
    simp [P,hp,ss k lim]
  · simp [P,hp]

def actual : Series := fun i=>if 0 ≤ i then p i.toNat else 0

lemma low_coeff (k : ℕ) : Trunc k (cut (H 3 k)) (cut (cut actual)) := by
  have hp : Trunc k (P 1 k) actual := P_small_same 1 k
  have h : Trunc k (H 3 k) (cut actual) := fun i hi =>
    (sub_top k i hi).trans (trunc_diff (trunc_diff hp 2) 1 i hi)
  exact trunc_diff (trunc_diff h 2) 1

end Arnold

namespace Arnold
open OMA.S_oeis_a160648

def scan (k : ℕ) (f : List ℕ → Bool) : Series := fun i=>
  if 0 ≤ i then ((partitions 3 k i.toNat).countP f:ℤ) else 0

lemma split_scan (k : ℕ) (hk : 3 ≤ k+1) (f : List ℕ → Bool) :
    scan (k+1) f = scan k f + sh (k+1) (scan (k+1) (fun w=>f ((k+1)::w))) := by
  ext i; by_cases nn : 0 ≤ i
  · have e := parts_more hk i.toNat
    have ix : (i.toNat:ℤ)=i := Int.toNat_of_nonneg nn
    change scan (k+1) f i=scan k f i+scan (k+1) _ (i-(k+1:ℕ))
    by_cases kk : k+1 ≤ i.toNat
    · have pos : 0 ≤ i-(k+1:ℕ) := by omega
      have idx : (i-(k+1:ℕ)).toNat=i.toNat-(k+1) := by omega
      rw [if_pos kk] at e
      unfold scan;rw [if_pos nn,if_pos pos,idx,e]
      simp [nn,Function.comp_def]
    · have neg : ¬0 ≤ i-(k+1:ℕ) := by omega
      rw [if_neg kk,List.append_nil] at e
      simp only [scan,if_pos nn,if_neg neg,e,add_zero]
  · have neg : ¬0 ≤ i-(k+1:ℕ) := by omega
    simp only [scan,Pi.add_apply,sh,if_neg nn,if_neg neg,add_zero]

def lead (k : ℕ) : ℕ → List ℕ → Bool
  | 0,_ => true
  | _+1,[] => false
  | r+1,x::xs => (k==x) && lead k r xs

lemma no_lead (k r : ℕ) : scan k (lead (k+1) (r+1))=0 := by
  ext i;by_cases nn : 0 ≤ i
  · have z : (partitions 3 k i.toNat).countP (lead (k+1) (r+1))=0 := by
      apply List.countP_eq_zero.mpr;intro w hw
      cases w with
      | nil => simp [lead]
      | cons x xs =>
        have b := ((mem_parts 3 k i.toNat _).mp hw).2.2.2.1
        simp [lead,show k+1≠x by omega]
    simp [scan,nn,z]
  · simp [scan,nn]

lemma leading (k r : ℕ) (hk : 3 ≤ k+1) :
    scan (k+1) (lead (k+1) r)=sh (r*(k+1)) (P 3 (k+1)) := by
  induction r with
  | zero =>
    rw [Nat.zero_mul,sh_zero];ext i;simp only [scan,lead,List.countP_true,P]
  | succ r ih =>
    rw [split_scan k hk,no_lead,zero_add]
    have eq : (fun w=>lead (k+1) (r+1) ((k+1)::w))=lead (k+1) r := by funext w;simp [lead]
    rw [eq,ih,sh_comp];congr 1;ring

lemma leading_triple (k : ℕ) : (fun w=>threeEqual (k::w))=lead k 2 := by
  funext w
  rcases w with _|⟨x,_|⟨y,w⟩⟩
  · rfl
  · simp [threeEqual,lead]
  · by_cases h:k=x
    · subst x;simp [threeEqual,lead]
    · have he : (k==x)=false := beq_eq_false_iff_ne.mpr h
      simp [threeEqual,lead,he]

lemma Qstep (k : ℕ) (hk : 2 ≤ k) :
    Q (k+1)=Q k+sh (3*(k+1)) (P 3 (k+1)) := by
  change scan (k+1) threeEqual=scan k threeEqual+_
  rw [split_scan k (by omega),leading_triple,leading k 2 (by omega),sh_comp]
  rw [show k+1+2*(k+1)=3*(k+1) by omega]

lemma Qtwo : Q 2=0 := by
  ext i;by_cases nn:0 ≤ i
  · simp only [Q,if_pos nn,parts_empty (by decide : 2<3 ∨ 2=0)]
    by_cases h:i.toNat=0 <;> simp [h,threeEqual]
  · simp [Q,nn]

end Arnold

namespace Arnold
open OMA.S_oeis_a160648

def leftover : Series := cut delta+sh 3 (df 2 delta)+sh 6 delta

lemma cut_one : cut (P 1 1)=df 2 delta := by
  rw [cut,df_df 1 2,P_diff (k:=0) (by decide : 1 ≤ 1),P_empty (by decide : 0<1 ∨ 0=0)]

lemma full_identity (k : ℕ) (hk : 2 ≤ k) : cut (H 3 k)=Q k+leftover := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [H,cut_add,cut_shift,cut_one,cutP 2 (by decide),Qtwo,zero_add,
      P_empty (by decide : 0<1 ∨ 0=0),P_empty (by decide : 2<3 ∨ 2=0)]
    rfl
  | succ j hj ih =>
    rw [H,cut_add,cut_shift,cutP _ (by omega),ih,Qstep j hj];abel

lemma residual_even (n : ℕ) (hn : 1 ≤ n) : leftover (2*(n:ℤ)+2)=if 2*n+2=6 then 1 else 0 := by
  simp only [leftover,cut,df,sh,delta,Pi.sub_apply,Pi.add_apply,Nat.cast_ofNat]
  split_ifs <;> omega

lemma even_pair (j : ℕ) : bisected j=df 1 (df 1 actual) (2*(j:ℤ)) := by
  change bisected j=actual (2*j)-actual (2*j-1)-(actual (2*j-1)-actual (2*j-1-1))
  cases j with
  | zero => norm_num [bisected,actual]
  | succ n =>
    have a : 1 ≤ 2*(n+1) := by omega
    have b : 2 ≤ 2*(n+1) := by omega
    have t : 0 ≤ 2*((n+1:ℕ):ℤ) := by omega
    have u : 0 ≤ 2*((n+1:ℕ):ℤ)-1 := by omega
    have v : 0 ≤ 2*((n+1:ℕ):ℤ)-1-1 := by omega
    have i : (2*((n+1:ℕ):ℤ)).toNat=2*(n+1) := by omega
    have j : (2*((n+1:ℕ):ℤ)-1).toNat=2*(n+1)-1 := by omega
    have k : (2*((n+1:ℕ):ℤ)-1-1).toNat=2*(n+1)-2 := by omega
    simp only [bisected,if_pos a,if_pos b,actual,if_pos t,if_pos u,if_pos v,i,j,k]
    ring

lemma original_coeff (n : ℕ) (hn : 1 ≤ n) : original n=cut (cut actual) (2*(n:ℤ)+2) := by
  let J:=df 1 (df 1 actual)
  have order : cut (cut actual) = df 2 (df 2 J) := by
    unfold cut J
    rw [df_df 1 2 (df 1 (df 2 actual)),df_df 1 2 actual,df_df 1 2 (df 1 actual)]
  rw [order]
  unfold original;rw [even_pair,even_pair,even_pair]
  change J (2*((n+1:ℕ):ℤ))-2*J (2*n)+J (2*((n-1:ℕ):ℤ))=
    J (2*n+2)-J (2*n+2-2)-(J (2*n+2-2)-J (2*n+2-2-2))
  rw [show 2*((n+1:ℕ):ℤ)=2*n+2 by omega,show 2*((n-1:ℕ):ℤ)=2*n-2 by omega]
  simp only [add_sub_cancel_right];ring

lemma exceptional (n : ℕ) : (partitions 1 n n).count [2,2,2]=if n=6 then 1 else 0 := by
  rw [(parts_nodup 1 n n).count]
  have e : [2,2,2] ∈ partitions 1 n n ↔ n=6 := by
    rw [mem_parts]
    norm_num [Valid];omega
  simp only [e]

theorem result : OMA.S_oeis_a160648.Statement := by
  intro n hn
  let k:=2*n+2
  have ix : (k:ℤ)=2*(n:ℤ)+2 := by simp [k]
  have h := congrFun (full_identity k (by dsimp [k];omega)) (k:ℤ)
  rw [low_coeff k (k:ℤ) le_rfl,Pi.add_apply] at h
  rw [original_coeff n hn,←ix,h,ix,residual_even n hn]
  have q : Q k (2*(n:ℤ)+2)=((partitions 3 k k).countP threeEqual:ℤ) := by
    rw [←ix];simp [Q]
  rw [q]
  unfold wanted;rw [exceptional]
  change _=(((partitions 3 k k).countP threeEqual + (if 2*n+2=6 then 1 else 0):ℕ):ℤ)
  by_cases e : 2*n+2=6 <;> simp [e]

end Arnold

theorem OMA.solution : type_of% @OMA.S_oeis_a160648.main := Arnold.result
