import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R1
/-! Proof of H1 (N = 330). -/
namespace OMA.MinModulus4PrimeH2
open Finset Arxiv.«2607.08366»
open scoped Pointwise
open List (mem_toFinset mem_cons_of_mem mem_append nodup_cons map_nil toFinset_cons nodup_append map_append getElem_mem map_congr_left cons_append length_map mem_reverse not_mem_nil flatten_cons mem_append_right mem_append_left length_cons length_append reverse_cons append_assoc append_nil nil_append singleton_append nodup_reverse flatten_append mem_flatten mem_flatMap mem_of_mem_filter filter_nil all_eq_true take_left drop_left map_cons mem_cons mem_map)
open Nat (Coprime mod_lt ble mod_mod_of_dvd mod_eq_of_lt mul_mod dvd_of_mod_eq_zero blt mod_mod add_mod zero_mod modEq_and_modEq_iff_modEq_mul blt_eq mul_div_cancel' mod_eq_zero_of_dvd le_of_dvd ble_eq cast_sub cast_mul mul_le_mul_right zero_le le_of_ble_eq_true mul_mod_mul_left add_mod_right div_div_eq_div_mul div_pos odd_iff coprime_two_left coprime_one_right mod_one mod_self)
open Bool (and_eq_true or_eq_true false_eq_true not_eq_true' and_eq_false_iff)
open Or (inl inr)
abbrev K:=ZMod
abbrev J:=Finset
abbrev W:=List
alias ya:=Finset.mem_filter
alias yb:=Finset.mem_powersetCard
alias yc:=List.mem_toFinset
alias yd:=Finset.disjoint_left
alias ye:=Finset.mem_erase
alias yf:=Finset.mem_image
alias yg:=Bool.false_eq_true
alias yh:=List.mem_cons_of_mem
alias yi:=Finset.not_disjoint_iff
alias yj:=ite_false
alias yk:=ite_true
alias yl:=Nat.dvd_of_mod_eq_zero
alias ym:=Finset.card_insert_of_notMem
alias yn:=dvd_mul_left
alias yo:=dvd_mul_right
alias yp:=if_pos
alias yq:=if_neg
alias yr:=List.mem_append
alias ys:=Nat.mod_mod_of_dvd
alias yt:=Finset.sum_pair
alias yu:=Nat.mod_eq_of_lt
alias yv:=Finset.filter_insert
alias yw:=Finset.mem_insert
alias yx:=Finset.mem_union
alias yy:=Finset.mem_sdiff
alias yz:=Finset.card_union_of_disjoint
alias yA:=Finset.card_image_of_injOn
alias yB:=Finset.card_erase_of_mem
alias yC:=Finset.card_le_card
alias yD:=Finset.card_filter_le
alias yE:=ZMod.natCast_eq_natCast_iff
alias yF:=ZMod.natCast_zmod_val
alias yG:=List.map_cons
alias yH:=List.mem_cons
alias yI:=List.mem_map
alias yJ:=Bool.and_eq_true
alias yK:=Finset.filter_subset
alias yL:=Finset.mem_univ
alias yM:=Finset.mem_offDiag
alias yN:=Finset.mem_singleton
alias yO:=List.toFinset_cons
alias yP:=List.nodup_cons
alias yQ:=List.length_map
alias yR:=List.map_append
alias yS:=List.getElem_mem
alias yT:=List.map_congr_left
alias yU:=List.mem_append_right
alias yV:=List.mem_append_left
alias yW:=Nat.modEq_and_modEq_iff_modEq_mul
alias yX:=Nat.le_of_ble_eq_true
alias yY:=ZMod.natCast_eq_natCast_iff'
lemma zbw {α : Type*} [AddCommMonoid α] (s:J α) :
 s.val.sum = ∑ x∈s,x :=
 sum_val s
lemma jB {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (c:K N):IsValidMod (A.image (fun x=>x+c)):=by
 classical
 have h0:Function.Injective (fun x:K N=>x+c):=fun a b h=>by linear_combination h
 intro m hm_card hm_sum b hb;rcases yf.1 hb with ⟨a0,ha0,rfl⟩;rw [card_image_of_injective A h0,sum_image (fun x _ y _ h=>h0 h)] at hm_card
 rw [sum_image (fun x _ y _ h=>h0 h),
  sum_image (fun x _ y _ h=>h0 h)] at hm_sum
 have h3 : ∑ a∈A,(m (a+c):K N)*a = ∑ a∈A,a:=by
  have h4 : ∑ a∈A,(m (a+c):K N)=(#A:K N):=by
   rw [← Nat.cast_sum,hm_card]
  have h1 : ∑ a∈A,(m (a+c):K N)*(a+c) =
   ∑ a∈A,(m (a+c):K N)*a+(#A:K N)*c:=by
   simp only [mul_add,sum_add_distrib,← sum_mul,h4]
  have h2 : ∑ a∈A,(a+c) = ∑ a∈A,a+(#A:K N)*c:=by
   rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [h1,h2] at hm_sum;linear_combination hm_sum
 exact hv (fun a=>m (a+c)) hm_card h3 a0 ha0
lemma zj {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (P:Multiset (K N)) (hP:∀ x∈P,x∈A)
 (Q:J (K N)) (hQ:Q⊆A)
 (hcard:P.card=#Q) (h0:P.sum = ∑ x∈Q,x) :
 P=Q.val:=by
 classical
 let m:K N -> ℕ := fun x=>1+P.count x - (if x∈Q then 1 else 0)
 have hle:∀ x,(if x∈Q then 1 else 0)≤ 1+P.count x:=fun x=>by split_ifs <;> omega
 have h3 : ∑ x∈A,P.count x=P.card:=by
  rw [← Multiset.toFinset_sum_count_eq P]
  symm
  apply Finset.sum_subset
  . intro x hx;exact hP x (Multiset.mem_toFinset.1 hx)
  . intro x _ hx;exact Multiset.count_eq_zero.2 (fun h=>hx (Multiset.mem_toFinset.2 h))
 have h6 : ∑ x∈A,(if x∈Q then (1:ℕ) else 0)=#Q:=by
  rw [← sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.2 hQ]
  simp
 have h7 : ∑ x∈A,m x=#A:=by
  have h1 : ∑ x∈A,(m x+(if x∈Q then 1 else 0)) = ∑ x∈A,(1+P.count x):=by
   refine sum_congr rfl fun x _ => ?_
   dsimp only [m];have:=hle x;omega
  rw [sum_add_distrib,sum_add_distrib,h6,h3,
   sum_const,smul_eq_mul,mul_one] at h1
  omega
 have h4 : ∑ x∈A,(P.count x:K N)*x=P.sum:=by
  have h1 : ∑ x∈P.toFinset,(P.count x:K N)*x=P.sum:=by
   simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
  rw [← h1]
  symm
  apply Finset.sum_subset
  . intro x hx;exact hP x (Multiset.mem_toFinset.1 hx)
  . intro x _ hx;rw [Multiset.count_eq_zero.2 (fun h=>hx (Multiset.mem_toFinset.2 h))]
    simp
 have h5 : ∑ x∈A,((if x∈Q then (1:ℕ) else 0:ℕ):K N)*x = ∑ x∈Q,x:=by
  have:∀ x∈A,((if x∈Q then (1:ℕ) else 0:ℕ):K N)*x =
   if x∈Q then x else 0:=fun x _=>by split_ifs <;> simp
  rw [sum_congr rfl this,← sum_filter,Finset.filter_mem_eq_inter,
   Finset.inter_eq_right.2 hQ]
 have h8 : ∑ x∈A,(m x:K N)*x = ∑ x∈A,x:=by
  have h1:∀ x∈A,(m x:K N)*x+((if x∈Q then (1:ℕ) else 0:ℕ):K N)*x =
   x+(P.count x:K N)*x:=by
   intro x _
   have hx:m x+(if x∈Q then 1 else 0)=1+P.count x:=by
    dsimp only [m];have:=hle x;omega
   have hx':((m x:K N)+((if x∈Q then (1:ℕ) else 0:ℕ):K N)) =
    1+(P.count x:K N):=by
    have h10:=congrArg (Nat.cast (R:=K N)) hx;simpa using h10
   linear_combination x*hx'
  have h2 : ∑ x∈A,(m x:K N)*x +
   ∑ x∈A,((if x∈Q then (1:ℕ) else 0:ℕ):K N)*x =
   ∑ x∈A,x + ∑ x∈A,(P.count x:K N)*x:=by
   rw [← sum_add_distrib,← sum_add_distrib];exact sum_congr rfl h1
  rw [h5,h4,h0] at h2;linear_combination h2
 have hm1:=hv m h7 h8;ext x
 by_cases hxA:x∈A
 . have h9:=hm1 x hxA;dsimp only [m] at h9
   by_cases hxQ:x∈Q
   . rw [yp hxQ] at h9;rw [Multiset.count_eq_one_of_mem Q.nodup hxQ];omega
   . rw [yq hxQ] at h9;rw [Multiset.count_eq_zero.2 hxQ];omega
 . have h1:P.count x=0:=Multiset.count_eq_zero.2 (fun h=>hxA (hP x h));have h2:Q.val.count x=0:=Multiset.count_eq_zero.2 (fun h=>hxA (hQ h));rw [h1,h2]
lemma jD {N:ℕ} {A:J (K N)} (hv:IsValidMod A) (k:ℕ) :
 Set.InjOn (fun S:J (K N) => ∑ x∈S,x) (A.powersetCard k:Set (J (K N))):=by
 intro S hS T hT hsum;rw [mem_coe,yb] at hS hT
 have h0:=zj hv S.val (fun x hx=>hS.1 hx) T hT.1
  (by rw [Finset.card_val,hS.2,hT.2]) (by simpa using hsum)
 exact Finset.val_injective h0
lemma zJ {N:ℕ} {A:J (K N)} (hv:IsValidMod A) (k:ℕ) :
 #((A.powersetCard k).image (fun S => ∑ x∈S,x))=(#A).choose k:=by
 rw [yA (jD hv k),card_powersetCard]
lemma zbx {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 {a b c d:K N} (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
 (h0:c≠d) (h3:a+b=c+d):(a=c/\b=d)\/(a=d/\b=c):=by
 classical
 let P:Multiset (K N):=a ::ₘ b ::ₘ 0;let Q:J (K N):={c,d}
 have h6:Q⊆A:=by
  intro x hx;simp [Q] at hx;rcases hx with rfl | rfl <;> assumption
 have h5:#Q=2:=card_pair h0;have h7 : ∑ x∈Q,x=c+d:=yt h0
 have h8:∀ x∈P,x∈A:=by
  intro x hx;simp [P] at hx;rcases hx with rfl | rfl <;> assumption
 have h4:=zj hv P h8 Q h6 (by simp [P,h5])
  (by simp [P,h7,h3])
 have h9:a∈Q:=by
  have:a∈Q.val:=h4▸(by simp [P])
  exact this
 have hbQ:b∈Q:=by
  have:b∈Q.val:=h4▸(by simp [P])
  exact this
 have hab:a≠b:=by
  intro h;subst h;have hcnt:=congrArg (Multiset.count a) h4
  have h2:P.count a=2:=by simp [P]
  have h1:Q.val.count a≤ 1:=Multiset.nodup_iff_count_le_one.1 Q.nodup a;omega
 simp [Q] at h9 hbQ;rcases h9 with rfl | rfl <;> rcases hbQ with rfl | rfl
 . exact absurd rfl hab
 . exact inl ⟨rfl,rfl⟩
 . exact inr ⟨rfl,rfl⟩
 . exact absurd rfl hab
lemma zfp {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {a b c:K N} (ha:a∈A) (hb:b∈A) (hc:c∈A)
 (h0:a+b=2*c):a=c/\b=c:=by
 by_cases hab:a=b
 . subst hab;have h:a=c:=hinj2 ha hc (by linear_combination h0);exact ⟨h,h⟩
 . exfalso;have h:=zbx hv hc hc ha hb hab (by linear_combination -h0);rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact hab (h1.symm.trans h2)
   . exact hab (h2.symm.trans h1)
lemma zff {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {a b c d:K N} (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
 (h0:a≠b) (h4:a - b=c - d):a=c/\b=d:=by
 have h5:a+d=b+c:=by linear_combination h4
 by_cases hbc:b=c
 . subst hbc;have h3:=zfp hv hinj2 ha hd hb (by linear_combination h5);exact absurd h3.1 h0
 . rcases zbx hv ha hd hb hc hbc h5 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact absurd h1 h0
   . exact ⟨h1,h2.symm⟩
lemma zc {α : Type*} [DecidableEq α] {P:J α} {a : α}
 (hP:#P=2) (ha:a∈P):∃ b,b≠a/\P={a,b}:=by
 obtain ⟨b,hb,hba⟩:=Finset.exists_mem_ne (by omega:1< #P) a
 refine ⟨b,hba,?_⟩
 symm
 apply eq_of_subset_of_card_le
 . intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption
 . rw [card_pair hba.symm,hP]
lemma qM {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 {z y:K N} (hz:z∈A) (hy:y∈A) {Q:J (K N)} (hQ:Q∈A.powersetCard 3) :
 2*z+y≠∑ x∈Q,x:=by
 intro heq;rw [yb] at hQ;let P:Multiset (K N):=z ::ₘ z ::ₘ y ::ₘ 0
 have h0:∀ x∈P,x∈A:=by
  intro x hx;simp [P] at hx;rcases hx with rfl | rfl <;> assumption
 have h3:=zj hv P h0 Q hQ.1 (by simp [P,hQ.2])
  (by simp [P];linear_combination heq)
 have hcnt:=congrArg (Multiset.count z) h3
 have h2:2≤ P.count z:=by simp [P]
 have h1:Q.val.count z≤ 1:=Multiset.nodup_iff_count_le_one.1 Q.nodup z;omega
lemma zdg {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 {z:K N} (hz:z∈A) {P Q:J (K N)}
 (hP:P∈A.powersetCard 2) (hQ:Q∈A.powersetCard 4) :
 2*z + ∑ x∈P,x≠∑ x∈Q,x:=by
 intro heq;rw [yb] at hP hQ;let M:Multiset (K N):=z ::ₘ z ::ₘ P.val
 have h0:∀ x∈M,x∈A:=by
  intro x hx;simp [M] at hx;rcases hx with rfl | hxP
  . exact hz
  . exact hP.1 hxP
 have h3:=zj hv M h0 Q hQ.1 (by simp [M,hP.2,hQ.2])
  (by simp [M];linear_combination heq)
 have hcnt:=congrArg (Multiset.count z) h3
 have h2:2≤ M.count z:=by simp [M]
 have h1:Q.val.count z≤ 1:=Multiset.nodup_iff_count_le_one.1 Q.nodup z;omega
lemma zby {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 {y1 y2:K N} (hy1:y1∈A) (hy2:y2∈A) {Q:J (K N)}
 (hQ:Q∈A.powersetCard 4) :
 2*y1+2*y2≠∑ x∈Q,x:=by
 intro heq;rw [yb] at hQ;let M:Multiset (K N):=y1 ::ₘ y1 ::ₘ y2 ::ₘ y2 ::ₘ 0
 have h0:∀ x∈M,x∈A:=by
  intro x hx;simp [M] at hx;rcases hx with rfl | rfl <;> assumption
 have h3:=zj hv M h0 Q hQ.1 (by simp [M,hQ.2])
  (by simp [M];linear_combination heq)
 have hcnt:=congrArg (Multiset.count y1) h3
 have h2:2≤ M.count y1:=by simp [M]
 have h1:Q.val.count y1≤ 1:=Multiset.nodup_iff_count_le_one.1 Q.nodup y1;omega
lemma zbq {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 {z:K N} (hz:z∈A) {Q:J (K N)} (hQ:Q∈A.powersetCard 4) :
 4*z≠∑ x∈Q,x:=by
 have:=zby hv hz hz hQ
 intro h;exact this (by linear_combination h)
lemma zD {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 {P1 zb3 Q1 P2:J (K N)}
 (h0:P1∈A.powersetCard 2) (h3:zb3∈A.powersetCard 2)
 (h4:Q1∈A.powersetCard 2) (h5:P2∈A.powersetCard 2)
 (h6:Disjoint P1 zb3)
 (h7 : ∑ x∈P1,x + ∑ x∈zb3,x = ∑ x∈Q1,x + ∑ x∈P2,x) :
 Disjoint Q1 P2/\P1∪zb3=Q1∪P2:=by
 classical
 rw [yb] at h0 h3 h4 h5;let U:=P1∪zb3;have h10:U⊆A:=union_subset h0.1 h3.1
 have h8:#U=4:=by rw [yz h6,h0.2,h3.2]
 have h11 : ∑ x∈U,x = ∑ x∈P1,x + ∑ x∈zb3,x:=sum_union h6;let M:Multiset (K N):=Q1.val+P2.val
 have h12:∀ x∈M,x∈A:=by
  intro x hx;rw [Multiset.mem_add] at hx;rcases hx with hx | hx
  . exact h4.1 hx
  . exact h5.1 hx
 have h9:=zj hv M h12 U h10
  (by simp [M,h4.2,h5.2,h8])
  (by simp [M,h11,h7])
 have hnd:M.Nodup:=h9▸U.nodup
 have h13:Disjoint Q1 P2:=by
  rw [yd];intro x hx1 hx2;have hcnt:=Multiset.nodup_iff_count_le_one.1 hnd x;have h1:1≤ Q1.val.count x:=Multiset.count_pos.2 hx1;have h2:1≤ P2.val.count x:=Multiset.count_pos.2 hx2;have ha:M.count x=Q1.val.count x+P2.val.count x:=Multiset.count_add x Q1.val P2.val;omega
 refine ⟨h13,?_⟩
 ext x;have h1:x∈U↔x∈U.val:=Iff.rfl;rw [h1,← h9,Multiset.mem_add,yx];rfl
lemma zA {N:ℕ} (A:J (K N)) :
 ∀ x∈A,∃ P:Multiset (K N),(∀ a∈P,a∈A)/\P.card=1/\P.sum=x:=by
 intro x hx
 exact ⟨{x},fun a ha=>by rw [Multiset.mem_singleton.1 ha];exact hx,by simp,by simp⟩
lemma jl {N:ℕ} {A X Y:J (K N)} {k1 k2:ℕ}
 (hX:∀ x∈X,∃ P:Multiset (K N),(∀ a∈P,a∈A)/\P.card=k1/\P.sum=x)
 (hY:∀ y∈Y,∃ Q:Multiset (K N),(∀ a∈Q,a∈A)/\Q.card=k2/\Q.sum=y) :
 ∀ z∈X+Y,∃ R:Multiset (K N),(∀ a∈R,a∈A)/\R.card=k1+k2/\R.sum=z:=by
 intro z hz;rcases mem_add.1 hz with ⟨x,hx,y,hy,rfl⟩;rcases hX x hx with ⟨P,hP,hPc,hPs⟩;rcases hY y hy with ⟨Q,hQ,hQc,hQs⟩
 refine ⟨P+Q,?_,by rw [Multiset.card_add,hPc,hQc],by rw [Multiset.sum_add,hPs,hQs]⟩
 intro a ha;rw [Multiset.mem_add] at ha;rcases ha with ha | ha
 . exact hP a ha
 . exact hQ a ha
lemma jw {N:ℕ} (hN:0< N) {A X Y:J (K N)}
 (hv:IsValidMod A) {k1 k2:ℕ} (hk:k1+k2=#A)
 (hX:∀ x∈X,∃ P:Multiset (K N),(∀ a∈P,a∈A)/\P.card=k1/\P.sum=x)
 (hY:∀ y∈Y,∃ Q:Multiset (K N),(∀ a∈Q,a∈A)/\Q.card=k2/\Q.sum=y) :
 #X+#Y≤ N+(#A).choose k1:=by
 classical
 have:NeZero N:=⟨by omega⟩
 let S := ∑ a∈A,a;let Y':=Y.image (fun y=>S - y)
 have hY'card:#Y'=#Y :=
  card_image_of_injective Y (fun a b hab=>by linear_combination -hab)
 have huni:#(X∪Y')≤ N:=by
  calc #(X∪Y')≤ Fintype.card (K N):=card_le_univ _
   _ = N:=ZMod.card N
 have h0:X∩Y'⊆(A.powersetCard k1).image (fun U => ∑ u∈U,u):=by
  intro x hx;rcases mem_inter.1 hx with ⟨hxX,hxY'⟩;rcases yf.1 hxY' with ⟨y,hyY,hyx⟩;rcases hX x hxX with ⟨P,hP,hPc,hPs⟩;rcases hY y hyY with ⟨Q,hQ,hQc,hQs⟩
  have h5:∀ a∈P+Q,a∈A:=by
   intro a ha;rw [Multiset.mem_add] at ha;rcases ha with ha | ha
   . exact hP a ha
   . exact hQ a ha
  have h1:=zj hv (P+Q) h5 A (Finset.Subset.refl A)
   (by rw [Multiset.card_add,hPc,hQc,hk])
   (by rw [Multiset.sum_add,hPs,hQs];linear_combination -hyx)
  have h3:P.Nodup:=by
   have h4:P≤ A.val:=by rw [← h1];exact Multiset.le_add_right P Q
   exact Multiset.nodup_of_le h4 A.nodup
  let U:J (K N):=⟨P,h3⟩
  have h2:U∈A.powersetCard k1:=by
   rw [yb];exact ⟨fun a ha=>hP a ha,hPc⟩
  exact yf.2 ⟨U,h2,by rw [← zbw];exact hPs⟩
 have hinter:#(X∩Y')≤ (#A).choose k1:=by
  calc #(X∩Y')≤ #((A.powersetCard k1).image (fun U => ∑ u∈U,u)):=yC h0
   _ = (#A).choose k1:=zJ hv k1
 have hcu:=Finset.card_union_add_card_inter X Y';omega
lemma jc {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {d:K N} {P1 Q1 P2 zb3:J (K N)}
 (h1:P1∈A.powersetCard 2) (h3:Q1∈A.powersetCard 2)
 (h2:P2∈A.powersetCard 2) (h4:zb3∈A.powersetCard 2)
 (h0:Disjoint P1 Q1) (h7:Disjoint P2 zb3)
 (h5 : ∑ x∈Q1,x - ∑ x∈P1,x=d)
 (h6 : ∑ x∈zb3,x - ∑ x∈P2,x=d)
 (h8:(P1,Q1)≠(P2,zb3)) :
 P1≠P2/\Q1≠zb3/\¬ Disjoint P1 zb3/\¬ Disjoint Q1 P2 /\
 (Disjoint P1 P2\/Disjoint Q1 zb3):=by
 classical
 have h14:P1≠P2:=by
  intro h;subst h
  have hq : ∑ x∈Q1,x = ∑ x∈zb3,x:=by linear_combination h5 - h6
  exact h8 (Prod.ext rfl (jD hv 2 h3 h4 hq))
 have h15:Q1≠zb3:=by
  intro h;subst h
  have hp : ∑ x∈P1,x = ∑ x∈P2,x:=by linear_combination h6 - h5
  exact h8 (Prod.ext (jD hv 2 h1 h2 hp) rfl)
 have h12 : ∑ x∈P1,x + ∑ x∈zb3,x = ∑ x∈Q1,x + ∑ x∈P2,x:=by
  linear_combination h6 - h5
 have h9:¬ Disjoint P1 zb3:=by
  intro hd;have ⟨_,heq⟩:=zD hv h1 h4 h3 h2 hd h12
  have h11:P1⊆P2:=by
   intro x hx;have hxU:x∈Q1∪P2:=heq▸mem_union_left zb3 hx;rcases yx.1 hxU with hxq | hxp
   . exact absurd hxq (yd.1 h0 hx)
   . exact hxp
  have h16:=eq_of_subset_of_card_le h11
   (by rw [(yb.1 h1).2,(yb.1 h2).2])
  exact h14 h16
 have h10:¬ Disjoint Q1 P2:=by
  intro hd;have ⟨_,heq⟩:=zD hv h3 h2 h1 h4 hd h12.symm
  have h11:Q1⊆zb3:=by
   intro x hx;have hxU:x∈P1∪zb3:=heq▸mem_union_left P2 hx;rcases yx.1 hxU with hxp | hxq
   . exact absurd hx (yd.1 h0 hxp)
   . exact hxq
  have h17:=eq_of_subset_of_card_le h11
   (by rw [(yb.1 h3).2,(yb.1 h4).2])
  exact h15 h17
 have h13:Disjoint P1 P2\/Disjoint Q1 zb3:=by
  by_contra h;push Not at h;rcases yi.1 h.1 with ⟨a,ha1,ha2⟩;rcases yi.1 h.2 with ⟨u,hu1,hu2⟩;obtain ⟨b,hba,hP1eq⟩:=zc (yb.1 h1).2 ha1;obtain ⟨c,hca,hP2eq⟩:=zc (yb.1 h2).2 ha2;obtain ⟨v,hvu,hQ1eq⟩:=zc (yb.1 h3).2 hu1;obtain ⟨w,hwu,hQ2eq⟩:=zc (yb.1 h4).2 hu2
  have hcv:c=v:=by
   rcases yi.1 h10 with ⟨x,hxQ1,hxP2⟩;rw [hQ1eq] at hxQ1;rw [hP2eq] at hxP2;simp only [yw,yN] at hxQ1 hxP2;rcases hxQ1 with rfl | rfl
   . exact absurd (by rw [hP2eq];simpa using hxP2) (disjoint_right.1 h7 hu2)
   . rcases hxP2 with rfl | rfl
     . exact absurd ha1 (disjoint_right.1 h0 (by rw [hQ1eq];simp))
     . rfl
  have hbw:b=w:=by
   rcases yi.1 h9 with ⟨x,hxP1,hxQ2⟩;rw [hP1eq] at hxP1;rw [hQ2eq] at hxQ2;simp only [yw,yN] at hxP1 hxQ2;rcases hxP1 with rfl | rfl
   . exact absurd (by rw [hQ2eq];simpa using hxQ2) (yd.1 h7 ha2)
   . rcases hxQ2 with rfl | rfl
     . exact absurd hu1 (yd.1 h0 (by rw [hP1eq];simp))
     . rfl
  rw [hP1eq,hQ1eq,yt hba.symm,yt hvu.symm] at h5;rw [hP2eq,hQ2eq,yt hca.symm,yt hwu.symm] at h6;subst hcv;subst hbw;have hbA:b∈A:=(yb.1 h1).1 (by rw [hP1eq];simp);have hcA:c∈A:=(yb.1 h2).1 (by rw [hP2eq];simp);have hbc:b=c:=hinj2 hbA hcA (by linear_combination h6 - h5);subst hbc;exact yd.1 h0 (show b∈P1 by rw [hP1eq];simp) (by rw [hQ1eq];simp)
 exact ⟨h14,h15,h9,h10,h13⟩
lemma zbn {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {d:K N} (h2:2*d=0)
 (S:J (J (K N)×J (K N)))
 (hS:∀ p∈S,p.1∈A.powersetCard 2/\p.2∈A.powersetCard 2 /\
  Disjoint p.1 p.2 /\ ∑ x∈p.2,x - ∑ x∈p.1,x=d) :
 #S≤ 2:=by
 classical
 by_cases hempty:S = ∅
 . simp [hempty]
 obtain ⟨p0,hp0⟩:=nonempty_iff_ne_empty.2 hempty
 have h9:S⊆{p0,(p0.2,p0.1)}:=by
  intro p hp;simp only [yw,yN];by_contra hneither;push Not at hneither;have h0:=hS p0 hp0;have h1:=hS p hp
  have hci:=jc hv hinj2 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
   h0.2.2.2 h1.2.2.2 hneither.1.symm
  have h3 : ∑ x∈p0.1,x + ∑ x∈p.1,x = ∑ x∈p0.2,x + ∑ x∈p.2,x:=by
   linear_combination -h0.2.2.2 - h1.2.2.2 - h2
  have h10:¬ Disjoint p0.1 p.1:=by
   intro hd;have ⟨_,heq⟩:=zD hv h0.1 h1.1 h0.2.1 h1.2.1 hd h3
   have h5:p0.1⊆p.2:=by
    intro x hx;have h8:x∈p0.2∪p.2:=heq▸mem_union_left p.1 hx;rcases yx.1 h8 with hxq | hxp
    . exact absurd hxq (yd.1 h0.2.2.1 hx)
    . exact hxp
   have h4:p0.1=p.2:=eq_of_subset_of_card_le h5
    (by rw [(yb.1 h0.1).2,(yb.1 h1.2.1).2])
   have h6 : ∑ x∈p.1,x = ∑ x∈p0.2,x:=by
    rw [← h4] at h3;linear_combination h3
   have h7:p.1=p0.2:=jD hv 2 h1.1 h0.2.1 h6;exact hneither.2 (Prod.ext h7 h4.symm)
  have h11:¬ Disjoint p0.2 p.2:=by
   intro hd;have ⟨_,heq⟩:=zD hv h0.2.1 h1.2.1 h0.1 h1.1 hd h3.symm
   have h5:p0.2⊆p.1:=by
    intro x hx;have h8:x∈p0.1∪p.1:=heq▸mem_union_left p.2 hx;rcases yx.1 h8 with hxp | hxq
    . exact absurd hx (yd.1 h0.2.2.1 hxp)
    . exact hxq
   have h4:p0.2=p.1:=eq_of_subset_of_card_le h5
    (by rw [(yb.1 h0.2.1).2,(yb.1 h1.1).2])
   have h6 : ∑ x∈p.2,x = ∑ x∈p0.1,x:=by
    rw [← h4] at h3;linear_combination -h3
   have h7:p.2=p0.1:=jD hv 2 h1.2.1 h0.1 h6;exact hneither.2 (Prod.ext h4.symm h7)
  rcases hci.2.2.2.2 with hdP | hdQ
  . exact h10 hdP
  . exact h11 hdQ
 calc #S≤ #({p0,(p0.2,p0.1)}:J _):=yC h9
  _≤ 2:=Finset.card_le_two
lemma zf6 {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {d:K N}
 (S:J (J (K N)×J (K N)))
 (hS:∀ p∈S,p.1∈A.powersetCard 2/\p.2∈A.powersetCard 2 /\
  Disjoint p.1 p.2 /\ ∑ x∈p.2,x - ∑ x∈p.1,x=d) :
 #S≤ 4:=by
 classical
 by_cases h2d:2*d=0
 . exact le_trans (zbn hv hinj2 h2d S hS) (by decide)
 by_contra hgt
 have h5:5≤ #S:=by omega
 obtain ⟨p0,hp0⟩:=card_pos.1 (by omega:0< #S);have h0:=hS p0 hp0;obtain ⟨a,ha0⟩:=card_pos.1 (by rw [(yb.1 h0.1).2];omega);obtain ⟨b,hba,hP0eq⟩:=zc (yb.1 h0.1).2 ha0;obtain ⟨u,hu0⟩:=card_pos.1 (by rw [(yb.1 h0.2.1).2];omega);obtain ⟨v,hvu,hQ0eq⟩:=zc (yb.1 h0.2.1).2 hu0;have haA:a∈A:=(yb.1 h0.1).1 ha0;have hbA:b∈A:=(yb.1 h0.1).1 (by rw [hP0eq];simp);have huA:u∈A:=(yb.1 h0.2.1).1 hu0;have hvA:v∈A:=(yb.1 h0.2.1).1 (by rw [hQ0eq];simp);have hau:a≠u:=fun h=>yd.1 h0.2.2.1 ha0 (h▸hu0);have hav:a≠v:=fun h=>yd.1 h0.2.2.1 ha0 (by rw [h,hQ0eq];simp);have hbu:b≠u:=fun h=>yd.1 h0.2.2.1 (by rw [hP0eq];simp) (h▸hu0);have hbv:b≠v:=fun h=>yd.1 h0.2.2.1 (show b∈p0.1 by rw [hP0eq];simp) (by rw [h,hQ0eq];simp);let S':=S.erase p0
 have hS'card:4≤ #S':=by rw [yB hp0];omega
 let SA:=S'.filter fun p=>¬ Disjoint p.1 p0.1;let SB:=S'.filter fun p=>Disjoint p.1 p0.1/\¬ Disjoint p.2 p0.2;let SC:=S'.filter fun p=>Disjoint p.1 p0.1/\Disjoint p.2 p0.2
 have hS'part:#SA+#SB+#SC=#S':=by
  have h1:=card_filter_add_card_filter_not (s:=S') (fun p=>¬ Disjoint p.1 p0.1)
  have h2:=card_filter_add_card_filter_not
   (s:=S'.filter fun p=>Disjoint p.1 p0.1) (fun p=>¬ Disjoint p.2 p0.2)
  have e1:(S'.filter fun p=>¬ ¬ Disjoint p.1 p0.1)=S'.filter fun p=>Disjoint p.1 p0.1 :=
   filter_congr fun _ _=>not_not
  have e2:((S'.filter fun p=>Disjoint p.1 p0.1).filter fun p=>¬ Disjoint p.2 p0.2)=SB:=by
   ext p;simp [SB,and_assoc]
  have e3:((S'.filter fun p=>Disjoint p.1 p0.1).filter fun p=>¬ ¬ Disjoint p.2 p0.2)=SC:=by
   ext p;simp [SC,and_assoc]
  change #SA+#(S'.filter fun p=>¬ ¬ Disjoint p.1 p0.1)=#S' at h1;rw [e1] at h1;rw [e2,e3] at h2;omega
 have h35:∀ p∈S',p.1≠p0.1/\p.2≠p0.2/\¬ Disjoint p0.1 p.2/\¬ Disjoint p0.2 p.1 /\
  (Disjoint p0.1 p.1\/Disjoint p0.2 p.2):=by
  intro p hp;have hne:p0≠p:=(ye.1 hp).1.symm;have h1:=hS p (ye.1 hp).2
  have h:=jc hv hinj2 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
   h0.2.2.2 h1.2.2.2 hne
  exact ⟨h.1.symm,h.2.1.symm,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
 have h7:∀ p∈SA,
  ∃ ap bp up xp,(ap=a/\bp=b\/ap=b/\bp=a)/\(up=u\/up=v) /\
   xp∉p0.1/\xp∉p0.2/\p.1={ap,up}/\p.2={bp,xp}:=by
  intro p hp;have hpS':=(ya.1 hp).1;have h86:¬ Disjoint p.1 p0.1:=(ya.1 hp).2;have h1:=hS p (ye.1 hpS').2;have hc:=h35 p hpS';have h36:Disjoint p.2 p0.2:=(hc.2.2.2.2.resolve_left (fun h=>h86 h.symm)).symm;rcases yi.1 h86 with ⟨ap,hap1,hap0⟩;rcases yi.1 hc.2.2.2.1 with ⟨up,hup0,hup1⟩;have h62:ap≠up:=fun h=>yd.1 h0.2.2.1 hap0 (h▸hup0)
  have g8:p.1={ap,up}:=by
   symm
   apply eq_of_subset_of_card_le
   . intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption
   . rw [card_pair h62,(yb.1 h1.1).2]
  rcases yi.1 hc.2.2.1 with ⟨bp,h16,hbp2⟩;have h19:bp≠ap:=fun h=>yd.1 h1.2.2.1 hap1 (h▸hbp2);obtain ⟨xp,hxp_ne,hp2eq⟩:=zc (yb.1 h1.2.1).2 hbp2
  have g9:xp∉p0.1:=by
   rw [hP0eq];simp only [yw,yN];rw [hP0eq] at hap0 h16;simp only [yw,yN] at hap0 h16
   rintro (rfl | rfl)
   . rcases hap0 with rfl | rfl
     . exact yd.1 h1.2.2.1 hap1 (by rw [hp2eq];simp)
     . rcases h16 with rfl | rfl
       . exact hxp_ne rfl
       . exact h19 rfl
   . rcases hap0 with rfl | rfl
     . rcases h16 with rfl | rfl
       . exact h19 rfl
       . exact hxp_ne rfl
     . exact yd.1 h1.2.2.1 hap1 (by rw [hp2eq];simp)
  have g10:xp∉p0.2:=yd.1 h36 (by rw [hp2eq];simp)
  refine ⟨ap,bp,up,xp,?_,?_,g9,g10,g8,hp2eq⟩
  . rw [hP0eq] at hap0 h16;simp only [yw,yN] at hap0 h16;rcases hap0 with rfl | rfl <;> rcases h16 with rfl | rfl
    . exact absurd rfl h19
    . exact inl ⟨rfl,rfl⟩
    . exact inr ⟨rfl,rfl⟩
    . exact absurd rfl h19
  . rw [hQ0eq] at hup0;simpa using hup0
 have h10:∀ q∈SB,
  ∃ aq uq vq yq,(aq=a\/aq=b)/\(uq=u/\vq=v\/uq=v/\vq=u) /\
   yq∉p0.1/\yq∉p0.2/\q.1={vq,yq}/\q.2={aq,uq}:=by
  intro q hq;have hqS':=(ya.1 hq).1;have h37:Disjoint q.1 p0.1:=(ya.1 hq).2.1;have g25:¬ Disjoint q.2 p0.2:=(ya.1 hq).2.2;have h1:=hS q (ye.1 hqS').2;have hc:=h35 q hqS';rcases yi.1 hc.2.2.1 with ⟨aq,haq0,haq2⟩;rcases yi.1 g25 with ⟨uq,h14,huq0⟩;have h63:aq≠uq:=fun h=>yd.1 h0.2.2.1 haq0 (h▸huq0)
  have g11:q.2={aq,uq}:=by
   symm
   apply eq_of_subset_of_card_le
   . intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption
   . rw [card_pair h63,(yb.1 h1.2.1).2]
  rcases yi.1 hc.2.2.2.1 with ⟨vq,h17,h21⟩;have h20:vq≠uq:=fun h=>disjoint_right.1 h1.2.2.1 h14 (h▸h21);obtain ⟨yq,hyq_ne,hq1eq⟩:=zc (yb.1 h1.1).2 h21
  have g12:yq∉p0.2:=by
   rw [hQ0eq];simp only [yw,yN];rw [hQ0eq] at huq0 h17;simp only [yw,yN] at huq0 h17
   rintro (rfl | rfl)
   . rcases huq0 with rfl | rfl
     . exact disjoint_right.1 h1.2.2.1 h14 (by rw [hq1eq];simp)
     . rcases h17 with rfl | rfl
       . exact hyq_ne rfl
       . exact h20 rfl
   . rcases huq0 with rfl | rfl
     . rcases h17 with rfl | rfl
       . exact h20 rfl
       . exact hyq_ne rfl
     . exact disjoint_right.1 h1.2.2.1 h14 (by rw [hq1eq];simp)
  have g13:yq∉p0.1:=yd.1 h37 (by rw [hq1eq];simp)
  refine ⟨aq,uq,vq,yq,?_,?_,g13,g12,hq1eq,g11⟩
  . rw [hP0eq] at haq0;simpa using haq0
  . rw [hQ0eq] at huq0 h17;simp only [yw,yN] at huq0 h17;rcases huq0 with rfl | rfl <;> rcases h17 with rfl | rfl
    . exact absurd rfl h20
    . exact inl ⟨rfl,rfl⟩
    . exact inr ⟨rfl,rfl⟩
    . exact absurd rfl h20
 have h30:∀ p1∈SA,∀ p2∈SA,p1≠p2->(a∈p1.1/\b∈p2.1)\/(b∈p1.1/\a∈p2.1):=by
  intro p1 hp1 p2 hp2 hne;obtain ⟨a1,b1,u1,x1,hab1,_,_,_,hp11,hp12⟩:=h7 p1 hp1;obtain ⟨a2,b2,u2,x2,hab2,_,_,_,hp21,hp22⟩:=h7 p2 hp2;have h1:=hS p1 (ye.1 (ya.1 hp1).1).2;have h2:=hS p2 (ye.1 (ya.1 hp2).1).2
  have hci:=jc hv hinj2 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
   h1.2.2.2 h2.2.2.2 hne
  rcases hab1 with ⟨ha1,hb1⟩ | ⟨ha1,hb1⟩ <;> rcases hab2 with ⟨ha2,hb2⟩ | ⟨ha2,hb2⟩
  . rw [ha1] at hp11;rw [hb1] at hp12;rw [ha2] at hp21;rw [hb2] at hp22;exfalso;rcases hci.2.2.2.2 with hd | hd
    . exact yd.1 hd (show a∈p1.1 by rw [hp11];simp) (by rw [hp21];simp)
    . exact yd.1 hd (show b∈p1.2 by rw [hp12];simp) (by rw [hp22];simp)
  . rw [ha1] at hp11;rw [ha2] at hp21;exact inl ⟨by rw [hp11];simp,by rw [hp21];simp⟩
  . rw [ha1] at hp11;rw [ha2] at hp21;exact inr ⟨by rw [hp11];simp,by rw [hp21];simp⟩
  . rw [ha1] at hp11;rw [hb1] at hp12;rw [ha2] at hp21;rw [hb2] at hp22;exfalso;rcases hci.2.2.2.2 with hd | hd
    . exact yd.1 hd (show b∈p1.1 by rw [hp11];simp) (by rw [hp21];simp)
    . exact yd.1 hd (show a∈p1.2 by rw [hp12];simp) (by rw [hp22];simp)
 have hSA_le2:#SA≤ 2:=by
  by_contra h;obtain ⟨p1,hp1,p2,hp2,h12⟩:=one_lt_card.1 (by omega:1< #SA)
  obtain ⟨p3,hp3⟩:=card_pos.1 (by
   have:#((SA.erase p1).erase p2)=#SA - 2:=by
    rw [yB (ye.2 ⟨h12.symm,hp2⟩),
     yB hp1];omega
   omega:0< #((SA.erase p1).erase p2))
  have h32:p3≠p2:=(ye.1 hp3).1;have h31:p3≠p1:=(ye.1 (ye.1 hp3).2).1;have h51:p3∈SA:=(ye.1 (ye.1 hp3).2).2;have h12':=h30 p1 hp1 p2 hp2 h12;have h13':=h30 p1 hp1 p3 h51 h31.symm;have h23':=h30 p2 hp2 p3 h51 h32.symm;obtain ⟨a1,b1,_,_,hab1,_,_,_,hp11,_⟩:=h7 p1 hp1;obtain ⟨a2,b2,_,_,hab2,_,_,_,hp21,_⟩:=h7 p2 hp2;obtain ⟨a3,b3,_,_,hab3,_,_,_,hp31,_⟩:=h7 p3 h51
  have h22:∀ p∈SA,¬ (a∈p.1/\b∈p.1):=by
   intro p hp ⟨ha,hb⟩;obtain ⟨ap,bp,up,_,habp,hup,_,_,hp1',_⟩:=h7 p hp;rw [hp1'] at ha hb;simp only [yw,yN] at ha hb;rcases habp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hup with rfl | rfl
   . rcases hb with h | h;exact hba h;exact hbu h
   . rcases hb with h | h;exact hba h;exact hbv h
   . rcases ha with h | h;exact hba h.symm;exact hau h
   . rcases ha with h | h;exact hba h.symm;exact hav h
  rcases h12' with ⟨h1a,h2b⟩ | ⟨h1b,h2a⟩
  . rcases h13' with ⟨_,h3b⟩ | ⟨h1b,_⟩
    . rcases h23' with ⟨h2a,_⟩ | ⟨_,h3a⟩
      . exact h22 p2 hp2 ⟨h2a,h2b⟩
      . exact h22 p3 h51 ⟨h3a,h3b⟩
    . exact h22 p1 hp1 ⟨h1a,h1b⟩
  . rcases h13' with ⟨h1a,_⟩ | ⟨_,h3a⟩
    . exact h22 p1 hp1 ⟨h1a,h1b⟩
    . rcases h23' with ⟨_,h3b⟩ | ⟨h2b,_⟩
      . exact h22 p3 h51 ⟨h3a,h3b⟩
      . exact h22 p2 hp2 ⟨h2a,h2b⟩
 have h33:∀ q1∈SB,∀ q2∈SB,q1≠q2->(u∈q1.2/\v∈q2.2)\/(v∈q1.2/\u∈q2.2):=by
  intro q1 hq1 q2 hq2 hne;obtain ⟨a1,u1,v1,y1,_,huv1,_,_,hq11,hq12⟩:=h10 q1 hq1;obtain ⟨a2,u2,v2,y2,_,huv2,_,_,hq21,hq22⟩:=h10 q2 hq2;have h1:=hS q1 (ye.1 (ya.1 hq1).1).2;have h2:=hS q2 (ye.1 (ya.1 hq2).1).2
  have hci:=jc hv hinj2 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
   h1.2.2.2 h2.2.2.2 hne
  rcases huv1 with ⟨hu1,hv1⟩ | ⟨hu1,hv1⟩ <;> rcases huv2 with ⟨hu2,hv2⟩ | ⟨hu2,hv2⟩
  . rw [hv1] at hq11;rw [hu1] at hq12;rw [hv2] at hq21;rw [hu2] at hq22;exfalso;rcases hci.2.2.2.2 with hd | hd
    . exact yd.1 hd (show v∈q1.1 by rw [hq11];simp) (by rw [hq21];simp)
    . exact yd.1 hd (show u∈q1.2 by rw [hq12];simp) (by rw [hq22];simp)
  . rw [hu1] at hq12;rw [hu2] at hq22;exact inl ⟨by rw [hq12];simp,by rw [hq22];simp⟩
  . rw [hu1] at hq12;rw [hu2] at hq22;exact inr ⟨by rw [hq12];simp,by rw [hq22];simp⟩
  . rw [hv1] at hq11;rw [hu1] at hq12;rw [hv2] at hq21;rw [hu2] at hq22;exfalso;rcases hci.2.2.2.2 with hd | hd
    . exact yd.1 hd (show u∈q1.1 by rw [hq11];simp) (by rw [hq21];simp)
    . exact yd.1 hd (show v∈q1.2 by rw [hq12];simp) (by rw [hq22];simp)
 have hSB_le2:#SB≤ 2:=by
  by_contra h;obtain ⟨q1,hq1,q2,hq2,h12⟩:=one_lt_card.1 (by omega:1< #SB)
  obtain ⟨q3,hq3⟩:=card_pos.1 (by
   have:#((SB.erase q1).erase q2)=#SB - 2:=by
    rw [yB (ye.2 ⟨h12.symm,hq2⟩),
     yB hq1];omega
   omega:0< #((SB.erase q1).erase q2))
  have h32:q3≠q2:=(ye.1 hq3).1;have h31:q3≠q1:=(ye.1 (ye.1 hq3).2).1;have h60:q3∈SB:=(ye.1 (ye.1 hq3).2).2;have h12':=h33 q1 hq1 q2 hq2 h12;have h13':=h33 q1 hq1 q3 h60 h31.symm;have h23':=h33 q2 hq2 q3 h60 h32.symm
  have h24:∀ q∈SB,¬ (u∈q.2/\v∈q.2):=by
   intro q hq ⟨hu,hvv⟩;obtain ⟨aq,uq,_,_,haq,huvq,_,_,_,hq2'⟩:=h10 q hq;rw [hq2'] at hu hvv;simp only [yw,yN] at hu hvv;rcases huvq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases haq with rfl | rfl
   . rcases hvv with h | h;exact hav h.symm;exact hvu h
   . rcases hvv with h | h;exact hbv h.symm;exact hvu h
   . rcases hu with h | h;exact hau h.symm;exact hvu h.symm
   . rcases hu with h | h;exact hbu h.symm;exact hvu h.symm
  rcases h12' with ⟨h1u,h2v⟩ | ⟨h1v,h2u⟩
  . rcases h13' with ⟨_,h3v⟩ | ⟨h1v,_⟩
    . rcases h23' with ⟨h2u,_⟩ | ⟨_,h3u⟩
      . exact h24 q2 hq2 ⟨h2u,h2v⟩
      . exact h24 q3 h60 ⟨h3u,h3v⟩
    . exact h24 q1 hq1 ⟨h1u,h1v⟩
  . rcases h13' with ⟨h1u,_⟩ | ⟨_,h3u⟩
    . exact h24 q1 hq1 ⟨h1u,h1v⟩
    . rcases h23' with ⟨_,h3v⟩ | ⟨h2v,_⟩
      . exact h24 q3 h60 ⟨h3u,h3v⟩
      . exact h24 q2 hq2 ⟨h2u,h2v⟩
 have h43:∀ c1∈SC,∀ c2∈SC,c1≠c2 ->
  ∃ u1 a1 u2 a2 z1 z2,u1∈p0.2/\u2∈p0.2/\a1∈p0.1/\a2∈p0.1 /\
   z1∉p0.1/\z1∉p0.2/\z2∉p0.1/\z2∉p0.2/\z1≠z2 /\
   c1.1={u1,z1}/\c1.2={a1,z2}/\c2.1={u2,z2}/\c2.2={a2,z1}:=by
  intro c1 hc1 c2 hc2 h12;have hc1S':=(ya.1 hc1).1;have hc2S':=(ya.1 hc2).1;have g14:Disjoint c1.1 p0.1:=(ya.1 hc1).2.1;have g15:Disjoint c1.2 p0.2:=(ya.1 hc1).2.2;have g16:Disjoint c2.1 p0.1:=(ya.1 hc2).2.1;have g17:Disjoint c2.2 p0.2:=(ya.1 hc2).2.2;have h1:=hS c1 (ye.1 hc1S').2;have h2:=hS c2 (ye.1 hc2S').2
  have h77:=jc hv hinj2 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
   h1.2.2.2 h2.2.2.2 h12
  rcases yi.1 (h35 c1 hc1S').2.2.2.1 with ⟨u1,hu10,hu1c⟩;rcases yi.1 (h35 c1 hc1S').2.2.1 with ⟨a1,ha10,ha1c⟩;rcases yi.1 (h35 c2 hc2S').2.2.2.1 with ⟨u2,hu20,hu2c⟩;rcases yi.1 (h35 c2 hc2S').2.2.1 with ⟨a2,ha20,ha2c⟩;rcases yi.1 h77.2.2.1 with ⟨z1,hz1c1,hz1c2⟩;rcases yi.1 h77.2.2.2.1 with ⟨z2,hz2c1,hz2c2⟩;have h68:z1∉p0.1:=yd.1 g14 hz1c1;have h69:z1∉p0.2:=yd.1 g17 hz1c2;have h70:z2∉p0.1:=yd.1 g16 hz2c2;have h71:z2∉p0.2:=yd.1 g15 hz2c1;have h47:z1≠z2:=fun h=>yd.1 h1.2.2.1 hz1c1 (h▸hz2c1)
  have mk2:∀ {P:J (K N)} {x y:K N},#P=2->x∈P->y∈P->x≠y->P={x,y}:=by
   intro P x y hP hx hy hxy
   symm;apply eq_of_subset_of_card_le
   . intro t ht;simp at ht;rcases ht with rfl | rfl <;> assumption
   . rw [card_pair hxy,hP]
  refine ⟨u1,a1,u2,a2,z1,z2,hu10,hu20,ha10,ha20,h68,h69,h70,h71,h47,?_,?_,?_,?_⟩
  . exact mk2 (yb.1 h1.1).2 hu1c hz1c1 (fun h=>h69 (h▸hu10))
  . exact mk2 (yb.1 h1.2.1).2 ha1c hz2c1 (fun h=>h70 (h▸ha10))
  . exact mk2 (yb.1 h2.1).2 hu2c hz2c2 (fun h=>h71 (h▸hu20))
  . exact mk2 (yb.1 h2.2.1).2 ha2c hz1c2 (fun h=>h68 (h▸ha20))
 have hSC_le2:#SC≤ 2:=by
  by_contra h;obtain ⟨c1,hc1,c2,hc2,h12⟩:=one_lt_card.1 (by omega:1< #SC)
  obtain ⟨c3,hc3⟩:=card_pos.1 (by
   have:#((SC.erase c1).erase c2)=#SC - 2:=by
    rw [yB (ye.2 ⟨h12.symm,hc2⟩),
     yB hc1];omega
   omega:0< #((SC.erase c1).erase c2))
  have h32:c3≠c2:=(ye.1 hc3).1;have h31:c3≠c1:=(ye.1 (ye.1 hc3).2).1;have h72:c3∈SC:=(ye.1 (ye.1 hc3).2).2
  obtain ⟨u1,a1,u2,a2,z1,z2,hu1,hu2,ha1,ha2,h68,h69,h70,h71,h47,
   hc11,hc12,hc21,hc22⟩:=h43 c1 hc1 c2 hc2 h12
  have h1:=hS c1 (ye.1 (ya.1 hc1).1).2;have h2:=hS c2 (ye.1 (ya.1 hc2).1).2;have h3:=hS c3 (ye.1 (ya.1 h72).1).2;have g18:Disjoint c3.1 p0.1:=(ya.1 h72).2.1;have h78:Disjoint c3.2 p0.2:=(ya.1 h72).2.2
  have h79:=jc hv hinj2 h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1
   h1.2.2.2 h3.2.2.2 h31.symm
  have g19:=jc hv hinj2 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
   h2.2.2.2 h3.2.2.2 h32.symm
  have hz1_c32:z1∈c3.2:=by
   rcases yi.1 h79.2.2.1 with ⟨x,hx1,hx3⟩;rw [hc11] at hx1;simp at hx1;rcases hx1 with rfl | rfl
   . exact absurd hu1 (yd.1 h78 hx3)
   . exact hx3
  have h82:z2∈c3.2:=by
   rcases yi.1 g19.2.2.1 with ⟨x,hx2,hx3⟩;rw [hc21] at hx2;simp at hx2;rcases hx2 with rfl | rfl
   . exact absurd hu2 (yd.1 h78 hx3)
   . exact hx3
  have h83:z2∈c3.1:=by
   rcases yi.1 h79.2.2.2.1 with ⟨x,hx1,hx3⟩;rw [hc12] at hx1;simp at hx1;rcases hx1 with rfl | rfl
   . exact absurd ha1 (yd.1 g18 hx3)
   . exact hx3
  exact yd.1 h3.2.2.1 h83 h82
 have h64:2≤ #SC->#SA=0:=by
  intro hsc2;by_contra hne0;obtain ⟨c1,hc1,c2,hc2,h12⟩:=one_lt_card.1 (by omega:1< #SC);obtain ⟨p,hp⟩:=card_pos.1 (by omega:0< #SA)
  obtain ⟨u1,a1,u2,a2,z1,z2,hu1,hu2,_,_,_,_,_,_,h47,
   hc11,_,hc21,_⟩:=h43 c1 hc1 c2 hc2 h12
  obtain ⟨ap,bp,up,xp,habp,_,_,hxpQ,_,hp2eq⟩:=h7 p hp
  have h16:bp∈p0.1:=by
   rw [hP0eq];rcases habp with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  have h1:=hS c1 (ye.1 (ya.1 hc1).1).2;have h2:=hS c2 (ye.1 (ya.1 hc2).1).2;have hpS:=hS p (ye.1 (ya.1 hp).1).2
  have hne1':c1≠p:=by
   intro h;subst h;exact (ya.1 hp).2 (ya.1 hc1).2.1
  have hne2':c2≠p:=by
   intro h;subst h;exact (ya.1 hp).2 (ya.1 hc2).2.1
  have g20:=jc hv hinj2 h1.1 h1.2.1 hpS.1 hpS.2.1 h1.2.2.1 hpS.2.2.1
   h1.2.2.2 hpS.2.2.2 hne1'
  have g21:=jc hv hinj2 h2.1 h2.2.1 hpS.1 hpS.2.1 h2.2.2.1 hpS.2.2.1
   h2.2.2.2 hpS.2.2.2 hne2'
  have g26:xp=z1:=by
   rcases yi.1 g20.2.2.1 with ⟨x,hx1,hxp⟩;rw [hc11] at hx1;rw [hp2eq] at hxp;simp at hx1 hxp;rcases hx1 with rfl | rfl
   . rcases hxp with rfl | rfl
     . exact absurd hu1 (yd.1 h0.2.2.1 h16)
     . exact absurd hu1 hxpQ
   . rcases hxp with rfl | rfl
     . exact absurd h16 (yd.1 (ya.1 hc1).2.1 (by rw [hc11];simp))
     . exact rfl
  have g27:xp=z2:=by
   rcases yi.1 g21.2.2.1 with ⟨x,hx2,hxp⟩;rw [hc21] at hx2;rw [hp2eq] at hxp;simp at hx2 hxp;rcases hx2 with rfl | rfl
   . rcases hxp with rfl | rfl
     . exact absurd hu2 (yd.1 h0.2.2.1 h16)
     . exact absurd hu2 hxpQ
   . rcases hxp with rfl | rfl
     . exact absurd h16 (yd.1 (ya.1 hc2).2.1 (by rw [hc21];simp))
     . exact rfl
  exact h47 (g26.symm.trans g27)
 have h65:2≤ #SC->#SB=0:=by
  intro hsc2;by_contra hne0;obtain ⟨c1,hc1,c2,hc2,h12⟩:=one_lt_card.1 (by omega:1< #SC);obtain ⟨q,hq⟩:=card_pos.1 (by omega:0< #SB)
  obtain ⟨_,a1,_,a2,z1,z2,_,_,ha1,ha2,_,_,_,_,h47,
   _,hc12,_,hc22⟩:=h43 c1 hc1 c2 hc2 h12
  obtain ⟨_,_,vq,yq,_,huvq,hyqP,_,hq1eq,_⟩:=h10 q hq
  have h17:vq∈p0.2:=by
   rw [hQ0eq];rcases huvq with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  have h1:=hS c1 (ye.1 (ya.1 hc1).1).2;have h2:=hS c2 (ye.1 (ya.1 hc2).1).2;have h9:=hS q (ye.1 (ya.1 hq).1).2
  have hne1':c1≠q:=by
   intro h;subst h;exact (ya.1 hq).2.2 (ya.1 hc1).2.2
  have hne2':c2≠q:=by
   intro h;subst h;exact (ya.1 hq).2.2 (ya.1 hc2).2.2
  have g22:=jc hv hinj2 h1.1 h1.2.1 h9.1 h9.2.1 h1.2.2.1 h9.2.2.1
   h1.2.2.2 h9.2.2.2 hne1'
  have g23:=jc hv hinj2 h2.1 h2.2.1 h9.1 h9.2.1 h2.2.2.1 h9.2.2.1
   h2.2.2.2 h9.2.2.2 hne2'
  have g28:yq=z2:=by
   rcases yi.1 g22.2.2.2.1 with ⟨x,hx1,hxq⟩;rw [hc12] at hx1;rw [hq1eq] at hxq;simp at hx1 hxq;rcases hx1 with rfl | rfl
   . rcases hxq with rfl | rfl
     . exact absurd h17 (yd.1 h0.2.2.1 ha1)
     . exact absurd ha1 hyqP
   . rcases hxq with rfl | rfl
     . exact absurd h17 (yd.1 (ya.1 hc1).2.2 (by rw [hc12];simp))
     . exact rfl
  have g29:yq=z1:=by
   rcases yi.1 g23.2.2.2.1 with ⟨x,hx2,hxq⟩;rw [hc22] at hx2;rw [hq1eq] at hxq;simp at hx2 hxq;rcases hx2 with rfl | rfl
   . rcases hxq with rfl | rfl
     . exact absurd h17 (yd.1 h0.2.2.1 ha2)
     . exact absurd ha2 hyqP
   . rcases hxq with rfl | rfl
     . exact absurd h17 (yd.1 (ya.1 hc2).2.2 (by rw [hc22];simp))
     . exact rfl
  exact h47 (g29.symm.trans g28)
 have hSC_le1:#SC≤ 1:=by
  by_contra h;have hA0:=h64 (by omega);have hB0:=h65 (by omega);omega
 have h25:#SA=2->1≤ #SB->#SB=1/\#SC=0:=by
  intro hSA2 hSB1;obtain ⟨p1,hp1,p2,hp2,h12⟩:=one_lt_card.1 (by omega:1< #SA)
  obtain ⟨pa,hpa,pb,hpb,hab_ne,ha_pa,hb_pb⟩ :
   ∃ pa∈SA,∃ pb∈SA,pa≠pb/\a∈pa.1/\b∈pb.1:=by
   rcases h30 p1 hp1 p2 hp2 h12 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact ⟨p1,hp1,p2,hp2,h12,h1,h2⟩
   . exact ⟨p2,hp2,p1,hp1,h12.symm,h2,h1⟩
  obtain ⟨aa,ba,u1,x1,haba,hu1,hx1P,hx1Q,hpa1,hpa2⟩:=h7 pa hpa;obtain ⟨ab,bb,u2,x2,habb,hu2,hx2P,hx2Q,hpb1,hpb2⟩:=h7 pb hpb
  have h87:aa=a/\ba=b:=by
   rcases haba with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . exact ⟨rfl,rfl⟩
   . rw [hpa1] at ha_pa;simp at ha_pa;rcases ha_pa with h | h
     . exact absurd h.symm hba
     . rcases hu1 with rfl | rfl
       . exact absurd h hau
       . exact absurd h hav
  have h88:ab=b/\bb=a:=by
   rcases habb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . rw [hpb1] at hb_pb;simp at hb_pb;rcases hb_pb with h | h
     . exact absurd h hba
     . rcases hu2 with rfl | rfl
       . exact absurd h hbu
       . exact absurd h hbv
   . exact ⟨rfl,rfl⟩
  rw [h87.1] at hpa1;rw [h87.2] at hpa2;rw [h88.1] at hpb1;rw [h88.2] at hpb2;have h4:=hS pa (ye.1 (ya.1 hpa).1).2;have h8:=hS pb (ye.1 (ya.1 hpb).1).2
  have h38:∀ q∈SB,∃ aq uq vq,q.1={vq,x1}/\q.2={aq,uq} /\
   ((aq=a/\uq=u2/\vq=u1)\/(aq=b/\uq=u1/\vq=u2)):=by
   intro q hq;obtain ⟨aq,uq,vq,yq,haq,huvq,hyqP,hyqQ,hq1,hq2⟩:=h10 q hq;have h9:=hS q (ye.1 (ya.1 hq).1).2
   have h52:pa≠q:=by
    intro h;subst h;exact (ya.1 hpa).2 (ya.1 hq).2.1
   have h53:pb≠q:=by
    intro h;subst h;exact (ya.1 hpb).2 (ya.1 hq).2.1
   have h45:=jc hv hinj2 h4.1 h4.2.1 h9.1 h9.2.1 h4.2.2.1 h9.2.2.1
    h4.2.2.2 h9.2.2.2 h52
   have h46:=jc hv hinj2 h8.1 h8.2.1 h9.1 h9.2.1 h8.2.2.1 h9.2.2.1
    h8.2.2.2 h9.2.2.2 h53
   have h61:yq=x1:=by
    rcases yi.1 h45.2.2.2.1 with ⟨x,hxp,hxq⟩;rw [hpa2] at hxp;rw [hq1] at hxq;simp at hxp hxq;rcases hxp with rfl | rfl
    . rcases hxq with rfl | rfl
      . rcases huvq with ⟨_,rfl⟩ | ⟨_,rfl⟩
        . exact absurd rfl hbv
        . exact absurd rfl hbu
      . exact absurd (by rw [hP0eq];simp) hyqP
    . rcases hxq with rfl | rfl
      . rcases huvq with ⟨_,rfl⟩ | ⟨_,rfl⟩
        . exact absurd (by rw [hQ0eq];simp) hx1Q
        . exact absurd (by rw [hQ0eq];simp) hx1Q
      . exact rfl
   have h73:yq=x2:=by
    rcases yi.1 h46.2.2.2.1 with ⟨x,hxp,hxq⟩;rw [hpb2] at hxp;rw [hq1] at hxq;simp at hxp hxq;rcases hxp with rfl | rfl
    . rcases hxq with rfl | rfl
      . rcases huvq with ⟨_,rfl⟩ | ⟨_,rfl⟩
        . exact absurd rfl hav
        . exact absurd rfl hau
      . exact absurd (by rw [hP0eq];simp) hyqP
    . rcases hxq with rfl | rfl
      . rcases huvq with ⟨_,rfl⟩ | ⟨_,rfl⟩
        . exact absurd (by rw [hQ0eq];simp) hx2Q
        . exact absurd (by rw [hQ0eq];simp) hx2Q
      . exact rfl
   have h74:x1=x2:=h61.symm.trans h73
   have h18:u1≠u2:=by
    have h54:=jc hv hinj2 h4.1 h4.2.1 h8.1 h8.2.1 h4.2.2.1 h8.2.2.1
     h4.2.2.2 h8.2.2.2 hab_ne
    have h55:Disjoint pa.1 pb.1:=h54.2.2.2.2.resolve_right (fun hd =>
     yd.1 hd (show x1∈pa.2 by rw [hpa2];simp) (by rw [hpb2,← h74];simp))
    intro h;exact yd.1 h55 (show u1∈pa.1 by rw [hpa1];simp) (by rw [hpb1,← h];simp)
   refine ⟨aq,uq,vq,by rw [← h61];exact hq1,hq2,?_⟩
   rcases haq with rfl | rfl
   . left
     have h14:uq=u2:=by
      rcases yi.1 h46.2.2.1 with ⟨x,hxp,hxq⟩;rw [hpb1] at hxp;rw [hq2] at hxq;simp at hxp hxq;rcases hxp with rfl | rfl
      . rcases hxq with rfl | rfl
        . exact absurd rfl hba
        . rcases huvq with ⟨rfl,_⟩ | ⟨rfl,_⟩
          . exact absurd rfl hbu
          . exact absurd rfl hbv
      . rcases hxq with rfl | rfl
        . rcases hu2 with rfl | rfl
          . exact absurd rfl hau.symm
          . exact absurd rfl hav.symm
        . exact rfl
     have h21:vq=u1:=by
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;>
      rcases huvq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | rfl | exact absurd rfl h18 | exact absurd h14 hvu | exact absurd h14 hvu.symm
     exact ⟨rfl,h14,h21⟩
   . right
     have h34:uq=u1:=by
      rcases yi.1 h45.2.2.1 with ⟨x,hxp,hxq⟩;rw [hpa1] at hxp;rw [hq2] at hxq;simp at hxp hxq;rcases hxp with rfl | rfl
      . rcases hxq with rfl | rfl
        . exact absurd rfl hba.symm
        . rcases huvq with ⟨rfl,_⟩ | ⟨rfl,_⟩
          . exact absurd rfl hau
          . exact absurd rfl hav
      . rcases hxq with rfl | rfl
        . rcases hu1 with rfl | rfl
          . exact absurd rfl hbu.symm
          . exact absurd rfl hbv.symm
        . exact rfl
     have h44:vq=u2:=by
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;>
      rcases huvq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | rfl | exact absurd rfl h18 | exact absurd h34 hvu | exact absurd h34 hvu.symm
     exact ⟨rfl,h34,h44⟩
  obtain ⟨q0,hq0⟩:=card_pos.1 (by omega:0< #SB);obtain ⟨_,_,_,_,_,hq0case⟩:=h38 q0 hq0
  have h74:x1=x2:=by
   obtain ⟨_,_,_,yq,_,huvq,hyqP,_,hq1,_⟩:=h10 q0 hq0;have h9:=hS q0 (ye.1 (ya.1 hq0).1).2;have h52:pa≠q0:=fun h=>(ya.1 hpa).2 (h▸(ya.1 hq0).2.1);have h53:pb≠q0:=fun h=>(ya.1 hpb).2 (h▸(ya.1 hq0).2.1)
   have h45:=jc hv hinj2 h4.1 h4.2.1 h9.1 h9.2.1 h4.2.2.1 h9.2.2.1
    h4.2.2.2 h9.2.2.2 h52
   have h46:=jc hv hinj2 h8.1 h8.2.1 h9.1 h9.2.1 h8.2.2.1 h9.2.2.1
    h8.2.2.2 h9.2.2.2 h53
   have h61:yq=x1:=by
    rcases yi.1 h45.2.2.2.1 with ⟨x,hxp,hxq⟩;rw [hpa2] at hxp;rw [hq1] at hxq;simp at hxp hxq;rcases hxp with rfl | rfl
    . rcases hxq with rfl | rfl
      . rcases huvq with ⟨_,rfl⟩ | ⟨_,rfl⟩;exact absurd rfl hbv;exact absurd rfl hbu
      . exact absurd (by rw [hP0eq];simp) hyqP
    . rcases hxq with rfl | rfl
      . rcases huvq with ⟨_,rfl⟩ | ⟨_,rfl⟩
        . exact absurd (by rw [hQ0eq];simp) hx1Q
        . exact absurd (by rw [hQ0eq];simp) hx1Q
      . exact rfl
   have h73:yq=x2:=by
    rcases yi.1 h46.2.2.2.1 with ⟨x,hxp,hxq⟩;rw [hpb2] at hxp;rw [hq1] at hxq;simp at hxp hxq;rcases hxp with rfl | rfl
    . rcases hxq with rfl | rfl
      . rcases huvq with ⟨_,rfl⟩ | ⟨_,rfl⟩;exact absurd rfl hav;exact absurd rfl hau
      . exact absurd (by rw [hP0eq];simp) hyqP
    . rcases hxq with rfl | rfl
      . rcases huvq with ⟨_,rfl⟩ | ⟨_,rfl⟩
        . exact absurd (by rw [hQ0eq];simp) hx2Q
        . exact absurd (by rw [hQ0eq];simp) hx2Q
      . exact rfl
   exact h61.symm.trans h73
  subst h74
  have h18:u1≠u2:=by
   have h54:=jc hv hinj2 h4.1 h4.2.1 h8.1 h8.2.1 h4.2.2.1 h8.2.2.1
    h4.2.2.2 h8.2.2.2 hab_ne
   have h55:Disjoint pa.1 pb.1:=h54.2.2.2.2.resolve_right (fun hd =>
    yd.1 hd (show x1∈pa.2 by rw [hpa2];simp) (by rw [hpb2];simp))
   intro h;exact yd.1 h55 (show u1∈pa.1 by rw [hpa1];simp) (by rw [hpb1,← h];simp)
  have h84:#SB=1:=by
   by_contra hne1;obtain ⟨q1,hq1,q2,hq2,hq12⟩:=one_lt_card.1 (by omega:1< #SB);obtain ⟨a1,uq1,vq1,hq11,hq12',hcase1⟩:=h38 q1 hq1;obtain ⟨a2,uq2,vq2,hq21,hq22',hcase2⟩:=h38 q2 hq2;have h89:=hS q1 (ye.1 (ya.1 hq1).1).2;have h90:=hS q2 (ye.1 (ya.1 hq2).1).2
   rcases hcase1 with ⟨ha1,h34,h21⟩ | ⟨ha1,h34,h21⟩ <;>
   rcases hcase2 with ⟨ha2,h14,h44⟩ | ⟨ha2,h14,h44⟩
   . rw [h21] at hq11;rw [ha1,h34] at hq12';rw [h44] at hq21;rw [ha2,h14] at hq22';exact hq12 (Prod.ext (hq11.trans hq21.symm) (hq12'.trans hq22'.symm))
   . rw [h21] at hq11;rw [ha1,h34] at hq12';rw [h44] at hq21;rw [ha2,h14] at hq22';have h26:=h4.2.2.2;have h27:=h8.2.2.2;have h28:=h89.2.2.2;have h29:=h90.2.2.2
     have h56:a≠u1:=by rcases hu1 with rfl | rfl;exact hau;exact hav
     have h57:b≠u2:=by rcases hu2 with rfl | rfl;exact hbu;exact hbv
     have h75:a≠u2:=by rcases hu2 with rfl | rfl;exact hau;exact hav
     have h76:b≠u1:=by rcases hu1 with rfl | rfl;exact hbu;exact hbv
     have h58:b≠x1:=fun h=>hx1P (by rw [hP0eq,← h];simp);have h59:a≠x1:=fun h=>hx1P (by rw [hP0eq,← h];simp);have h39:u1≠x1:=fun h=>hx1Q (by rw [hQ0eq,← h];rcases hu1 with rfl | rfl <;> simp);have h40:u2≠x1:=fun h=>hx1Q (by rw [hQ0eq,← h];rcases hu2 with rfl | rfl <;> simp);rw [hpa1,hpa2,yt h56,yt h58] at h26;rw [hpb1,hpb2,yt h57,yt h59] at h27;rw [hq11,hq12',yt h39,yt h75] at h28;rw [hq21,hq22',yt h40,yt h76] at h29
     have h4x:4*x1 = ∑ x∈p0.1∪p0.2,x:=by
      have hQ0':p0.2={u1,u2}:=by
       rw [hQ0eq];rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
       . exact absurd rfl h18
       . rfl
       . rw [Finset.pair_comm]
       . exact absurd rfl h18
      rw [sum_union h0.2.2.1,hP0eq,hQ0',yt hba.symm,yt h18];linear_combination h26+h27 - h28 - h29
     have h48:x1∈A:=(yb.1 h4.2.1).1 (by rw [hpa2];simp)
     have hU4:p0.1∪p0.2∈A.powersetCard 4:=by
      rw [yb]
      exact ⟨union_subset (yb.1 h0.1).1 (yb.1 h0.2.1).1,
       by rw [yz h0.2.2.1,(yb.1 h0.1).2,
        (yb.1 h0.2.1).2]⟩
     exact zbq hv h48 hU4 h4x
   . rw [h21] at hq11;rw [ha1,h34] at hq12';rw [h44] at hq21;rw [ha2,h14] at hq22';have h26:=h4.2.2.2;have h27:=h8.2.2.2;have h28:=h89.2.2.2;have h29:=h90.2.2.2
     have h56:a≠u1:=by rcases hu1 with rfl | rfl;exact hau;exact hav
     have h57:b≠u2:=by rcases hu2 with rfl | rfl;exact hbu;exact hbv
     have h75:a≠u2:=by rcases hu2 with rfl | rfl;exact hau;exact hav
     have h76:b≠u1:=by rcases hu1 with rfl | rfl;exact hbu;exact hbv
     have h58:b≠x1:=fun h=>hx1P (by rw [hP0eq,← h];simp);have h59:a≠x1:=fun h=>hx1P (by rw [hP0eq,← h];simp);have h39:u1≠x1:=fun h=>hx1Q (by rw [hQ0eq,← h];rcases hu1 with rfl | rfl <;> simp);have h40:u2≠x1:=fun h=>hx1Q (by rw [hQ0eq,← h];rcases hu2 with rfl | rfl <;> simp);rw [hpa1,hpa2,yt h56,yt h58] at h26;rw [hpb1,hpb2,yt h57,yt h59] at h27;rw [hq11,hq12',yt h40,yt h76] at h28;rw [hq21,hq22',yt h39,yt h75] at h29
     have h4x:4*x1 = ∑ x∈p0.1∪p0.2,x:=by
      have hQ0':p0.2={u1,u2}:=by
       rw [hQ0eq];rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
       . exact absurd rfl h18
       . rfl
       . rw [Finset.pair_comm]
       . exact absurd rfl h18
      rw [sum_union h0.2.2.1,hP0eq,hQ0',yt hba.symm,yt h18];linear_combination h26+h27 - h28 - h29
     have h48:x1∈A:=(yb.1 h4.2.1).1 (by rw [hpa2];simp)
     have hU4:p0.1∪p0.2∈A.powersetCard 4:=by
      rw [yb]
      exact ⟨union_subset (yb.1 h0.1).1 (yb.1 h0.2.1).1,
       by rw [yz h0.2.2.1,(yb.1 h0.1).2,
        (yb.1 h0.2.1).2]⟩
     exact zbq hv h48 hU4 h4x
   . rw [h21] at hq11;rw [ha1,h34] at hq12';rw [h44] at hq21;rw [ha2,h14] at hq22';exact hq12 (Prod.ext (hq11.trans hq21.symm) (hq12'.trans hq22'.symm))
  have h49:#SC=0:=by
   by_contra hne0;obtain ⟨c,hc⟩:=card_pos.1 (by omega:0< #SC);have hcS':=(ya.1 hc).1;have h37:Disjoint c.1 p0.1:=(ya.1 hc).2.1;have h36:Disjoint c.2 p0.2:=(ya.1 hc).2.2;have h6:=hS c (ye.1 hcS').2;have h91:pa≠c:=fun h=>(ya.1 hpa).2 (h▸h37);have h92:pb≠c:=fun h=>(ya.1 hpb).2 (h▸h37)
   have h66:=jc hv hinj2 h4.1 h4.2.1 h6.1 h6.2.1 h4.2.2.1 h6.2.2.1
    h4.2.2.2 h6.2.2.2 h91
   have h93:=jc hv hinj2 h8.1 h8.2.1 h6.1 h6.2.1 h8.2.2.1 h6.2.2.1
    h8.2.2.2 h6.2.2.2 h92
   have ha_c2:a∈c.2:=by
    rcases yi.1 h66.2.2.1 with ⟨x,hxp,hxc⟩;rw [hpa1] at hxp;simp at hxp;rcases hxp with rfl | rfl
    . exact hxc
    . exact absurd (by rw [hQ0eq];rcases hu1 with rfl | rfl <;> simp) (yd.1 h36 hxc)
   have hb_c2:b∈c.2:=by
    rcases yi.1 h93.2.2.1 with ⟨x,hxp,hxc⟩;rw [hpb1] at hxp;simp at hxp;rcases hxp with rfl | rfl
    . exact hxc
    . exact absurd (by rw [hQ0eq];rcases hu2 with rfl | rfl <;> simp) (yd.1 h36 hxc)
   have h41:c.2={a,b}:=by
    symm;apply eq_of_subset_of_card_le
    . intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption
    . rw [card_pair hba.symm,(yb.1 h6.2.1).2]
   have hx1_c1:x1∈c.1:=by
    rcases yi.1 h66.2.2.2.1 with ⟨x,hxp,hxc⟩;rw [hpa2] at hxp;simp at hxp;rcases hxp with rfl | rfl
    . exact absurd (by rw [hP0eq];simp) (yd.1 h37 hxc)
    . exact hxc
   have h48:x1∈A:=(yb.1 h4.2.1).1 (by rw [hpa2];simp);rcases yi.1 (h35 c hcS').2.2.2.1 with ⟨w,hw0,hwc1⟩
   have hQ0':p0.2={u1,u2}:=by
    rw [hQ0eq];rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    . exact absurd rfl h18
    . rfl
    . rw [Finset.pair_comm]
    . exact absurd rfl h18
   rw [hQ0'] at hw0;simp at hw0;rcases hw0 with hw1 | hw2
   . rw [hw1] at hwc1;have h39:u1≠x1:=fun h=>hx1Q (by rw [hQ0',← h];simp)
     have h42:c.1={u1,x1}:=by
      symm;apply eq_of_subset_of_card_le
      . intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption
      . rw [card_pair h39,(yb.1 h6.1).2]
     have hsc:=h6.2.2.2;have hsp:=h4.2.2.2
     have h56:a≠u1:=by rcases hu1 with rfl | rfl;exact hau;exact hav
     have h58:b≠x1:=fun h=>hx1P (by rw [hP0eq,← h];simp);rw [h42,h41,yt h39,yt hba.symm] at hsc;rw [hpa1,hpa2,yt h56,yt h58] at hsp;have hax:a=x1:=hinj2 haA h48 (by linear_combination hsc - hsp);exact hx1P (hax▸ha0)
   . rw [hw2] at hwc1;have h40:u2≠x1:=fun h=>hx1Q (by rw [hQ0',← h];simp)
     have h42:c.1={u2,x1}:=by
      symm;apply eq_of_subset_of_card_le
      . intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption
      . rw [card_pair h40,(yb.1 h6.1).2]
     have hsc:=h6.2.2.2;have hsp:=h8.2.2.2
     have h57:b≠u2:=by rcases hu2 with rfl | rfl;exact hbu;exact hbv
     have h59:a≠x1:=fun h=>hx1P (by rw [hP0eq,← h];simp);rw [h42,h41,yt h40,yt hba.symm] at hsc;rw [hpb1,hpb2,yt h57,yt h59] at hsp;have hbx:b=x1:=hinj2 hbA h48 (by linear_combination hsc - hsp);exact hx1P (by rw [hP0eq,← hbx];simp)
  exact ⟨h84,h49⟩
 have h50:#SB=2->1≤ #SA->#SA=1/\#SC=0:=by
  intro hSB2 hSA1;obtain ⟨q1,hq1,q2,hq2,h12⟩:=one_lt_card.1 (by omega:1< #SB)
  obtain ⟨qu,hqu,qv,hqv,huv_ne,hu_qu,hv_qv⟩ :
   ∃ qu∈SB,∃ qv∈SB,qu≠qv/\u∈qu.2/\v∈qv.2:=by
   rcases h33 q1 hq1 q2 hq2 h12 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact ⟨q1,hq1,q2,hq2,h12,h1,h2⟩
   . exact ⟨q2,hq2,q1,hq1,h12.symm,h2,h1⟩
  obtain ⟨a1,uu,vu,y1,ha1,huvu,hy1P,hy1Q,hqu1,hqu2⟩:=h10 qu hqu;obtain ⟨a2,uv,vv,y2,ha2,huvv,hy2P,hy2Q,hqv1,hqv2⟩:=h10 qv hqv
  have h94:uu=u/\vu=v:=by
   rcases huvu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . exact ⟨rfl,rfl⟩
   . rw [hqu2] at hu_qu;simp at hu_qu;rcases hu_qu with h | h
     . rcases ha1 with rfl | rfl;exact absurd h.symm hau;exact absurd h.symm hbu
     . exact absurd h.symm hvu
  have h95:uv=v/\vv=u:=by
   rcases huvv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . rw [hqv2] at hv_qv;simp at hv_qv;rcases hv_qv with h | h
     . rcases ha2 with rfl | rfl;exact absurd h.symm hav;exact absurd h.symm hbv
     . exact absurd h hvu
   . exact ⟨rfl,rfl⟩
  rw [h94.2] at hqu1;rw [h94.1] at hqu2;rw [h95.2] at hqv1;rw [h95.1] at hqv2;have h11:=hS qu (ye.1 (ya.1 hqu).1).2;have h15:=hS qv (ye.1 (ya.1 hqv).1).2;obtain ⟨p0',hp0'⟩:=card_pos.1 (by omega:0< #SA);obtain ⟨ap,bp,up,xp,habp,hup,hxpP,hxpQ,hp1,hp2⟩:=h7 p0' hp0';have hpS:=hS p0' (ye.1 (ya.1 hp0').1).2;have h96:qu≠p0':=fun h=>(ya.1 hp0').2 (h▸(ya.1 hqu).2.1);have h97:qv≠p0':=fun h=>(ya.1 hp0').2 (h▸(ya.1 hqv).2.1)
  have h98:=jc hv hinj2 h11.1 h11.2.1 hpS.1 hpS.2.1 h11.2.2.1 hpS.2.2.1
   h11.2.2.2 hpS.2.2.2 h96
  have h99:=jc hv hinj2 h15.1 h15.2.1 hpS.1 hpS.2.1 h15.2.2.1 hpS.2.2.1
   h15.2.2.2 hpS.2.2.2 h97
  have g30:xp=y1:=by
   rcases yi.1 h98.2.2.1 with ⟨x,hxq,hxp⟩;rw [hqu1] at hxq;rw [hp2] at hxp;simp at hxq hxp;rcases hxq with rfl | rfl
   . rcases hxp with rfl | rfl
     . rcases habp with ⟨_,rfl⟩ | ⟨_,rfl⟩;exact absurd rfl hbv.symm;exact absurd rfl hav.symm
     . exact absurd (by rw [hQ0eq];simp) hxpQ
   . rcases hxp with rfl | rfl
     . rcases habp with ⟨_,rfl⟩ | ⟨_,rfl⟩
       . exact absurd (by rw [hP0eq];simp) hy1P
       . exact absurd (by rw [hP0eq];simp) hy1P
     . exact rfl
  have g31:xp=y2:=by
   rcases yi.1 h99.2.2.1 with ⟨x,hxq,hxp⟩;rw [hqv1] at hxq;rw [hp2] at hxp;simp at hxq hxp;rcases hxq with rfl | rfl
   . rcases hxp with rfl | rfl
     . rcases habp with ⟨_,rfl⟩ | ⟨_,rfl⟩;exact absurd rfl hbu.symm;exact absurd rfl hau.symm
     . exact absurd (by rw [hQ0eq];simp) hxpQ
   . rcases hxp with rfl | rfl
     . rcases habp with ⟨_,rfl⟩ | ⟨_,rfl⟩
       . exact absurd (by rw [hP0eq];simp) hy2P
       . exact absurd (by rw [hP0eq];simp) hy2P
     . exact rfl
  have g32:y1=y2:=g30.symm.trans g31;subst g32
  have g0:a1≠a2:=by
   have g1:=jc hv hinj2 h11.1 h11.2.1 h15.1 h15.2.1 h11.2.2.1 h15.2.2.1
    h11.2.2.2 h15.2.2.2 huv_ne
   have g2:Disjoint qu.2 qv.2:=g1.2.2.2.2.resolve_left (fun hd =>
    yd.1 hd (show y1∈qu.1 by rw [hqu1];simp) (by rw [hqv1];simp))
   intro h;exact yd.1 g2 (show a1∈qu.2 by rw [hqu2];simp) (by rw [hqv2,← h];simp)
  have h85:#SA=1:=by
   by_contra hne1
   have g3:#SA=2:=by omega
   exact absurd (h25 g3 (by omega)).1 (by omega)
  have h49:#SC=0:=by
   by_contra hne0;obtain ⟨c,hc⟩:=card_pos.1 (by omega:0< #SC);have hcS':=(ya.1 hc).1;have h37:Disjoint c.1 p0.1:=(ya.1 hc).2.1;have h36:Disjoint c.2 p0.2:=(ya.1 hc).2.2;have h6:=hS c (ye.1 hcS').2;have g4:qu≠c:=fun h=>(ya.1 hqu).2.2 (h▸h36);have g5:qv≠c:=fun h=>(ya.1 hqv).2.2 (h▸h36)
   have h67:=jc hv hinj2 h11.1 h11.2.1 h6.1 h6.2.1 h11.2.2.1 h6.2.2.1
    h11.2.2.2 h6.2.2.2 g4
   have g6:=jc hv hinj2 h15.1 h15.2.1 h6.1 h6.2.1 h15.2.2.1 h6.2.2.1
    h15.2.2.2 h6.2.2.2 g5
   have hu_c1:u∈c.1:=by
    rcases yi.1 h67.2.2.2.1 with ⟨x,hxq,hxc⟩;rw [hqu2] at hxq;simp at hxq;rcases hxq with rfl | rfl
    . exact absurd (by rw [hP0eq];rcases ha1 with rfl | rfl <;> simp) (yd.1 h37 hxc)
    . exact hxc
   have hv_c1:v∈c.1:=by
    rcases yi.1 g6.2.2.2.1 with ⟨x,hxq,hxc⟩;rw [hqv2] at hxq;simp at hxq;rcases hxq with rfl | rfl
    . exact absurd (by rw [hP0eq];rcases ha2 with rfl | rfl <;> simp) (yd.1 h37 hxc)
    . exact hxc
   have h42:c.1={u,v}:=by
    symm;apply eq_of_subset_of_card_le
    . intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption
    . rw [card_pair hvu.symm,(yb.1 h6.1).2]
   have hy1_c2:y1∈c.2:=by
    rcases yi.1 h67.2.2.1 with ⟨x,hxq,hxc⟩;rw [hqu1] at hxq;simp at hxq;rcases hxq with rfl | rfl
    . exact absurd (by rw [hQ0eq];simp) (yd.1 h36 hxc)
    . exact hxc
   have g7:y1∈A:=(yb.1 h11.1).1 (by rw [hqu1];simp);rcases yi.1 (h35 c hcS').2.2.1 with ⟨w,hw0,hwc2⟩
   have hP0':p0.1={a1,a2}:=by
    rw [hP0eq];rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
    . exact absurd rfl g0
    . rfl
    . rw [Finset.pair_comm]
    . exact absurd rfl g0
   rw [hP0'] at hw0;simp at hw0;rcases hw0 with hw1 | hw2
   . rw [hw1] at hwc2;have h80:a1≠y1:=fun h=>hy1P (by rw [hP0',← h];simp)
     have h41:c.2={a1,y1}:=by
      symm;apply eq_of_subset_of_card_le
      . intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption
      . rw [card_pair h80,(yb.1 h6.2.1).2]
     have hsc:=h6.2.2.2;have hsq:=h11.2.2.2;have g33:v≠y1:=fun h=>hy1Q (by rw [hQ0eq,← h];simp)
     have g34:a1≠u:=by rcases ha1 with rfl | rfl;exact hau;exact hbu
     rw [h42,h41,yt hvu.symm,yt h80] at hsc;rw [hqu1,hqu2,yt g33,yt g34] at hsq;have huy:u=y1:=hinj2 huA g7 (by linear_combination hsq - hsc);exact hy1Q (huy▸hu0)
   . rw [hw2] at hwc2;have h81:a2≠y1:=fun h=>hy1P (by rw [hP0',← h];simp)
     have h41:c.2={a2,y1}:=by
      symm;apply eq_of_subset_of_card_le
      . intro x hx;simp at hx;rcases hx with rfl | rfl <;> assumption
      . rw [card_pair h81,(yb.1 h6.2.1).2]
     have hsc:=h6.2.2.2;have hsq:=h15.2.2.2;have g35:u≠y1:=fun h=>hy1Q (by rw [hQ0eq,← h];simp)
     have g36:a2≠v:=by rcases ha2 with rfl | rfl;exact hav;exact hbv
     rw [h42,h41,yt hvu.symm,yt h81] at hsc;rw [hqv1,hqv2,yt g35,yt g36] at hsq;have hvy:v=y1:=hinj2 hvA g7 (by linear_combination hsq - hsc);exact hy1Q (by rw [hQ0eq,← hvy];simp)
  exact ⟨h85,h49⟩
 by_cases g3:#SA=2
 . have hB1:1≤ #SB:=by omega
   have g24:=h25 g3 hB1;omega
 . have hB2:#SB=2:=by omega
   have hA1:1≤ #SA:=by omega
   have g24:=h50 hB2 hA1;omega
lemma zbr {α β : Type*} [DecidableEq α] [DecidableEq β]
 (A:J α) (F : α -> J β) :
 ∑ z∈A,#(F z) = ∑ g∈A.biUnion F,#(A.filter fun z=>g∈F z):=by
 classical
 have h1:∀ z∈A,#(F z) = ∑ g∈A.biUnion F,(if g∈F z then (1:ℕ) else 0):=by
  intro z hz;rw [← sum_filter,sum_const,smul_eq_mul,mul_one];congr 1;ext g;simp only [ya,mem_biUnion];exact ⟨fun hg=>⟨⟨z,hz,hg⟩,hg⟩,fun h=>h.2⟩
 rw [sum_congr rfl h1,sum_comm]
 refine sum_congr rfl fun g _ => ?_
 rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
lemma jM {α β : Type*} [DecidableEq α] [DecidableEq β]
 (A:J α) (F : α -> J β) :
 ∑ p∈A.offDiag,#(F p.1∩F p.2) =
  ∑ g∈A.biUnion F,#(A.filter fun z=>g∈F z)*(#(A.filter fun z=>g∈F z) - 1):=by
 classical
 have h1:∀ p∈A.offDiag,#(F p.1∩F p.2) =
  ∑ g∈A.biUnion F,(if g∈F p.1/\g∈F p.2 then (1:ℕ) else 0):=by
  intro p hp;rcases yM.1 hp with ⟨hp1,_,_⟩;rw [← sum_filter,sum_const,smul_eq_mul,mul_one];congr 1;ext g;simp only [ya,mem_inter,mem_biUnion];exact ⟨fun ⟨h1,h2⟩=>⟨⟨p.1,hp1,h1⟩,h1,h2⟩,fun h=>h.2⟩
 rw [sum_congr rfl h1,sum_comm]
 refine sum_congr rfl fun g _ => ?_
 let B:=A.filter fun z=>g∈F z
 have h2:(A.offDiag.filter fun p=>g∈F p.1/\g∈F p.2)=B.offDiag:=by
  ext p;simp only [ya,yM,B];tauto
 rw [← sum_filter,sum_const,smul_eq_mul,mul_one,h2,Finset.offDiag_card]
 cases hc:#B with
 | zero=>simp
 | succ k=>simp [Nat.mul_succ]
lemma zgf {α β : Type*} [DecidableEq α] [DecidableEq β]
 (A:J α) (F : α -> J β) :
 2 * ∑ z∈A,#(F z)≤ 2*#(A.biUnion F) + ∑ p∈A.offDiag,#(F p.1∩F p.2):=by
 classical
 rw [zbr,jM,mul_sum]
 have h0:2*#(A.biUnion F) = ∑ _g∈A.biUnion F,2:=by
  rw [sum_const,smul_eq_mul,mul_comm]
 rw [h0,← sum_add_distrib]
 refine sum_le_sum fun g _ => ?_
 set m:=#(A.filter fun z=>g∈F z);rcases m with _ | _ | m
 . simp
 . simp
 . simp only [Nat.add_sub_cancel];nlinarith
lemma zgg {α β : Type*} [DecidableEq α] [DecidableEq β]
 (A:J α) (F : α -> J β) :
 4 * ∑ z∈A,#(F z)≤ 6*#(A.biUnion F) + ∑ p∈A.offDiag,#(F p.1∩F p.2):=by
 classical
 rw [zbr,jM,mul_sum]
 have h0:6*#(A.biUnion F) = ∑ _g∈A.biUnion F,6:=by
  rw [sum_const,smul_eq_mul,mul_comm]
 rw [h0,← sum_add_distrib]
 refine sum_le_sum fun g _ => ?_
 set m:=#(A.filter fun z=>g∈F z);rcases m with _ | _ | _ | m
 . simp
 . simp
 . simp
 . simp only [Nat.add_sub_cancel];nlinarith
lemma zcs (n:ℕ):n*n - n=n*(n - 1):=by
 cases n with
 | zero=>simp
 | succ k=>simp [Nat.mul_succ]
lemma zbb {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N))) :
 2*(#A+(#A).choose 2+(#A).choose 3) +
  #(A.offDiag.filter fun p=>¬ ∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v) ≤
  2*#(A+A+A):=by
 classical
 let T:K N->J (K N):=fun z=>A.image (fun a=>2*z+a);let R3:=A.biUnion T;let S3:=(A.powersetCard 3).image (fun P => ∑ x∈P,x)
 have h5:∀ z∈A,#(T z)=#A:=fun z _ =>
  card_image_of_injective A (fun a b hab=>by linear_combination hab)
 have hS1 : ∑ z∈A,#(T z)=#A*#A:=by
  rw [sum_congr rfl h5,sum_const,smul_eq_mul]
 let h0:=A.offDiag.filter fun p=>∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v;let h2:=A.offDiag.filter fun p=>¬ ∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v
 have hLU:#h0+#h2=#A*(#A - 1):=by
  have h1:=card_filter_add_card_filter_not (s:=A.offDiag)
   (fun p=>∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v)
  change #h0+#h2=#A.offDiag at h1;rw [Finset.offDiag_card,zcs] at h1;exact h1
 have h3:∀ p∈A.offDiag,#(T p.1∩T p.2) ≤
  if (∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v) then 1 else 0:=by
  intro p hp;rcases yM.1 hp with ⟨hp1,hp2,hne⟩
  split_ifs with hL
  . rw [card_le_one];intro g1 hg1 g2 hg2;rcases mem_inter.1 hg1 with ⟨h11,h12⟩;rcases mem_inter.1 hg2 with ⟨h21,h22⟩;rcases yf.1 h11 with ⟨a1,ha1,rfl⟩;rcases yf.1 h12 with ⟨b1,hb1,heq1⟩;rcases yf.1 h21 with ⟨a2,ha2,rfl⟩;rcases yf.1 h22 with ⟨b2,hb2,heq2⟩
    have h6:b1 - a1=2*(p.1 - p.2):=by linear_combination heq1
    have h9:b2 - a2=2*(p.1 - p.2):=by linear_combination heq2
    have h4:b1≠a1:=by
     intro h;subst h;exact hne (hinj2 hp1 hp2 (by linear_combination -h6))
    have hdi:=zff hv hinj2 hb1 ha1 hb2 ha2 h4 (by rw [h6,h9]);rw [hdi.2]
  . rw [Nat.le_zero,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem];intro g hg;rcases mem_inter.1 hg with ⟨hg1,hg2⟩;rcases yf.1 hg1 with ⟨a,ha,rfl⟩;rcases yf.1 hg2 with ⟨b,hb,heq⟩;exact hL ⟨b,hb,a,ha,by linear_combination -heq⟩
 have hS2_le : ∑ p∈A.offDiag,#(T p.1∩T p.2)≤ #h0:=by
  calc ∑ p∈A.offDiag,#(T p.1∩T p.2)
   ≤ ∑ p∈A.offDiag,(if (∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v) then (1:ℕ) else 0) :=
    sum_le_sum h3
   _ = #h0:=by rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
 have h7:=zgf A T;rw [hS1] at h7
 have hR3_2:2*(#A+(#A).choose 2)+#h2≤ 2*#R3:=by
  have hch2:2*(#A).choose 2=#A*(#A - 1):=by
   rw [Nat.choose_two_right,Nat.mul_div_cancel'];exact (Nat.even_mul_pred_self #A).two_dvd
  have hsq:#A*#A=#A+#A*(#A - 1):=by
   cases hn:#A with
   | zero=>simp
   | succ k=>simp [Nat.mul_succ];ring
  change 2*(#A*#A)≤ 2*#R3+_ at h7;omega
 have hdj:Disjoint R3 S3:=by
  rw [yd];intro g hg1 hg2;rcases mem_biUnion.1 hg1 with ⟨z,hz,hgT⟩;rcases yf.1 hgT with ⟨y,hy,rfl⟩;rcases yf.1 hg2 with ⟨P,hP,hPsum⟩;exact qM hv hz hy hP hPsum.symm
 have h10:R3∪S3⊆A+A+A:=by
  intro g hg;rcases yx.1 hg with hg | hg
  . rcases mem_biUnion.1 hg with ⟨z,hz,hgT⟩;rcases yf.1 hgT with ⟨y,hy,rfl⟩;exact mem_add.2 ⟨z+z,mem_add.2 ⟨z,hz,z,hz,rfl⟩,y,hy,by ring⟩
  . rcases yf.1 hg with ⟨P,hP,rfl⟩;rw [yb] at hP;obtain ⟨u,huP⟩:=card_pos.1 (by omega:0< #P)
    have h13:#(P.erase u)=2:=by rw [yB huP,hP.2]
    obtain ⟨v,hvPe⟩:=card_pos.1 (by omega:0< #(P.erase u));obtain ⟨w,hwv,hPeeq⟩:=zc h13 hvPe;have hvu:v≠u:=(ye.1 hvPe).1;have hwu:w≠u:=(ye.1 (by rw [hPeeq];simp)).1
    have h14:P=insert u {v,w}:=by rw [← hPeeq,insert_erase huP]
    have h8:u∉({v,w}:J (K N)):=by simp [hvu.symm,hwu.symm]
    rw [h14,sum_insert h8,yt hwv.symm]
    exact mem_add.2 ⟨u+v,mem_add.2 ⟨u,hP.1 huP,v,hP.1 (ye.1 hvPe).2,rfl⟩,
     w,hP.1 (ye.1 (by rw [hPeeq];simp)).2,by ring⟩
 have hS3card:#S3=(#A).choose 3:=zJ hv 3
 have hcard_le:#R3+#S3≤ #(A+A+A):=by
  rw [← yz hdj];exact yC h10
 change 2*(#A+(#A).choose 2+(#A).choose 3)+#h2≤ 2*#(A+A+A);omega
lemma zd5 {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {z1 z2:K N} (h0:z1∈A) (h3:z2∈A) (h4:z1≠z2)
 (hU:¬ ∃ u∈A,∃ v∈A,2*(z1 - z2)=u - v) :
 #(((A.powersetCard 2).image fun P=>2*z1 + ∑ x∈P,x) ∩
  ((A.powersetCard 2).image fun P=>2*z2 + ∑ x∈P,x))≤ 4:=by
 classical
 let d:=2*(z1 - z2);have hd0:d≠0:=fun h=>h4 (hinj2 h0 h3 (by linear_combination h));let h7:=(A.powersetCard 2).image fun P=>2*z1 + ∑ x∈P,x;let h8:=(A.powersetCard 2).image fun P=>2*z2 + ∑ x∈P,x
 let h5:=((A.powersetCard 2).product (A.powersetCard 2)).filter fun pq =>
  ∑ x∈pq.2,x - ∑ x∈pq.1,x=d
 have h6:∀ pq∈h5,pq.1∈A.powersetCard 2/\pq.2∈A.powersetCard 2 /\
  Disjoint pq.1 pq.2 /\ ∑ x∈pq.2,x - ∑ x∈pq.1,x=d:=by
  intro pq hpq;rcases ya.1 hpq with ⟨hmem,hdiff⟩;rcases mem_product.1 hmem with ⟨hP,hQ⟩
  refine ⟨hP,hQ,?_,hdiff⟩
  rw [yd];intro x hxP hxQ;obtain ⟨p,hpx,hPeq⟩:=zc (yb.1 hP).2 hxP;obtain ⟨q,hqx,hQeq⟩:=zc (yb.1 hQ).2 hxQ;rw [hPeq,hQeq,yt hpx.symm,yt hqx.symm] at hdiff;have hpA:p∈A:=(yb.1 hP).1 (by rw [hPeq];simp);have hqA:q∈A:=(yb.1 hQ).1 (by rw [hQeq];simp);exact hU ⟨q,hqA,p,hpA,by linear_combination -hdiff⟩
 have h9:h7∩h8⊆h5.image (fun pq=>2*z1 + ∑ x∈pq.1,x):=by
  intro g hg;rcases mem_inter.1 hg with ⟨h1,h2⟩;rcases yf.1 h1 with ⟨P,hP,rfl⟩;rcases yf.1 h2 with ⟨Q,hQ,heq⟩
  refine yf.2 ⟨(P,Q),ya.2 ⟨mem_product.2 ⟨hP,hQ⟩,?_⟩,rfl⟩
  dsimp [d];linear_combination heq
 calc #(h7∩h8)≤ #(h5.image fun pq=>2*z1 + ∑ x∈pq.1,x):=yC h9
  _≤ #h5:=card_image_le
  _≤ 4:=zf6 hv hinj2 h5 h6
lemma zd6 {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {z1 z2:K N} (h0:z1∈A) (h3:z2∈A) (h4:z1≠z2)
 (hL:∃ u∈A,∃ v∈A,2*(z1 - z2)=u - v) :
 #(((A.powersetCard 2).image fun P=>2*z1 + ∑ x∈P,x) ∩
  ((A.powersetCard 2).image fun P=>2*z2 + ∑ x∈P,x))≤ #A - 1:=by
 classical
 rcases hL with ⟨c0,hc0,a0,ha0,hca⟩;have h6:c0≠a0:=fun h=>h4 (hinj2 h0 h3 (by rw [h] at hca;linear_combination hca));let h9:=(A.powersetCard 2).image fun P=>2*z1 + ∑ x∈P,x;let h10:=(A.powersetCard 2).image fun P=>2*z2 + ∑ x∈P,x;let Sh:=(A.erase c0 |>.erase a0).image (fun x=>2*z1+a0+x);let Rem:=(h9∩h10) \ Sh
 have hSh_le:#Sh≤ #A - 2:=by
  calc #Sh≤ #((A.erase c0).erase a0):=card_image_le
   _ = #A - 2:=by
    rw [yB (ye.2 ⟨h6.symm,ha0⟩),
     yB hc0]
    omega
 have hRem_le:#Rem≤ 1:=by
  rw [card_le_one];intro g1 hg1 g2 hg2
  have h7:∀ g∈Rem,∃ d∈A,∃ b∈A,2*(c0 - a0)=d - b/\g=2*z1+c0+b:=by
   intro g hg;rcases yy.1 hg with ⟨hinter,hnotSh⟩;rcases mem_inter.1 hinter with ⟨h1,h2⟩;rcases yf.1 h1 with ⟨P,hP,rfl⟩;rcases yf.1 h2 with ⟨Q,hQ,heq⟩
   have h5 : ∑ x∈Q,x - ∑ x∈P,x=c0 - a0:=by linear_combination heq+hca
   have h13:Disjoint P Q:=by
    rw [yd];intro x hxP hxQ;obtain ⟨p,hpx,hPeq⟩:=zc (yb.1 hP).2 hxP;obtain ⟨q,hqx,hQeq⟩:=zc (yb.1 hQ).2 hxQ;rw [hPeq,hQeq,yt hpx.symm,yt hqx.symm] at h5;have hpA:p∈A:=(yb.1 hP).1 (by rw [hPeq];simp);have hqA:q∈A:=(yb.1 hQ).1 (by rw [hQeq];simp)
    have hdi:=zff hv hinj2 hqA hpA hc0 ha0
     (fun h=>h6 (by linear_combination -h5+h)) (by linear_combination h5)
    have h11:x≠a0:=hdi.2▸hpx.symm;have h12:x≠c0:=hdi.1▸hqx.symm;have hxA:x∈A:=(yb.1 hP).1 hxP
    have h18:x∈(A.erase c0).erase a0 :=
     ye.2 ⟨h11,ye.2 ⟨h12,hxA⟩⟩
    apply hnotSh
    refine yf.2 ⟨x,h18,?_⟩
    rw [hPeq,yt hpx.symm,hdi.2];ring
   have h16:c0∈P:=by
    by_contra hc0nP
    have hP3:insert c0 P∈A.powersetCard 3:=by
     rw [yb]
     exact ⟨Finset.insert_subset hc0 (yb.1 hP).1,
      by rw [ym hc0nP,(yb.1 hP).2]⟩
    by_cases h8:a0∈Q
    . obtain ⟨d,hda,hQeq⟩:=zc (yb.1 hQ).2 h8;have hdA:d∈A:=(yb.1 hQ).1 (by rw [hQeq];simp);apply qM hv ha0 hdA hP3;rw [sum_insert hc0nP];rw [hQeq,yt hda.symm] at h5;linear_combination h5
    . have hQ3:insert a0 Q∈A.powersetCard 3:=by
       rw [yb]
       exact ⟨Finset.insert_subset ha0 (yb.1 hQ).1,
        by rw [ym h8,(yb.1 hQ).2]⟩
      have h17:=jD hv 3 hP3 hQ3 (by
       dsimp only;rw [sum_insert hc0nP,sum_insert h8];linear_combination -h5)
      obtain ⟨p,hpP⟩:=card_pos.1 (by rw [(yb.1 hP).2];omega);have h14:p∈insert a0 Q:=h17▸mem_insert_of_mem hpP;rw [yw] at h14;rcases h14 with hpa0 | hpQ
      . obtain ⟨p2,hp2p,hPeq⟩:=zc (yb.1 hP).2 hpP;have h15:p2∈insert a0 Q:=h17▸mem_insert_of_mem (by rw [hPeq];simp);rw [yw] at h15;rcases h15 with h | hp2Q
        . exact hp2p (h.trans hpa0.symm)
        . exact yd.1 h13 (by rw [hPeq];simp) hp2Q
      . exact yd.1 h13 hpP hpQ
   have h8:a0∈Q:=by
    by_contra ha0nQ
    have hQ3:insert a0 Q∈A.powersetCard 3:=by
     rw [yb]
     exact ⟨Finset.insert_subset ha0 (yb.1 hQ).1,
      by rw [ym ha0nQ,(yb.1 hQ).2]⟩
    obtain ⟨b,hbc,hPeq⟩:=zc (yb.1 hP).2 h16;have hbA:b∈A:=(yb.1 hP).1 (by rw [hPeq];simp);apply qM hv hc0 hbA hQ3;rw [sum_insert ha0nQ];rw [hPeq,yt hbc.symm] at h5;linear_combination -h5
   obtain ⟨b,hbc,hPeq⟩:=zc (yb.1 hP).2 h16;obtain ⟨d,hda,hQeq⟩:=zc (yb.1 hQ).2 h8;have hbA:b∈A:=(yb.1 hP).1 (by rw [hPeq];simp);have hdA:d∈A:=(yb.1 hQ).1 (by rw [hQeq];simp);rw [hPeq,hQeq,yt hbc.symm,yt hda.symm] at h5
   refine ⟨d,hdA,b,hbA,by linear_combination -h5,?_⟩
   rw [hPeq,yt hbc.symm];ring
  rcases h7 g1 hg1 with ⟨d1,hd1,b1,hb1,heq1,rfl⟩;rcases h7 g2 hg2 with ⟨d2,hd2,b2,hb2,heq2,rfl⟩;have h19:d1≠b1:=fun h=>h6 (hinj2 hc0 ha0 (by rw [h] at heq1;linear_combination heq1));have hdi:=zff hv hinj2 hd1 hb1 hd2 hb2 h19 (by rw [← heq1,← heq2]);rw [hdi.2]
 have hA2:2≤ #A:=by
  rw [← card_pair h6]
  exact yC (fun x hx=>by simp at hx;rcases hx with rfl | rfl <;> assumption)
 have hcu:#(h9∩h10)≤ #Sh+#Rem:=by
  have h20:h9∩h10⊆Sh∪Rem:=by
   intro x hx;by_cases h:x∈Sh
   . exact mem_union_left _ h
   . exact mem_union_right _ (yy.2 ⟨hx,h⟩)
  exact le_trans (yC h20) (card_union_le Sh Rem)
 change #(h9∩h10)≤ #A - 1;omega
lemma zdi {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N))) (hn5:5≤ #A) :
 6*(#A+(#A).choose 2+(#A).choose 3+(#A).choose 4) +
  (#A - 5)*#(A.offDiag.filter fun p=>¬ ∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v) ≤
  6*#(A+A+A+A)+6*#A:=by
 classical
 let S:K N->J (K N):=fun z=>(A.powersetCard 2).image (fun P=>2*z + ∑ x∈P,x);let R4:=A.biUnion S;let S4:=(A.powersetCard 4).image (fun P => ∑ x∈P,x)
 have h10:∀ z∈A,#(S z)=(#A).choose 2:=fun z _=>by
  rw [yA]
  . exact card_powersetCard 2 A
  . intro P hP Q hQ heq;exact jD hv 2 hP hQ (by linear_combination heq)
 have hS1:4 * ∑ z∈A,#(S z)=2*#A*#A*(#A - 1):=by
  rw [sum_congr rfl h10,sum_const,smul_eq_mul]
  have h4:2*(#A).choose 2=#A*(#A - 1):=by
   rw [Nat.choose_two_right,Nat.mul_div_cancel'];exact (Nat.even_mul_pred_self #A).two_dvd
  calc 4*(#A*(#A).choose 2)=2*#A*(2*(#A).choose 2):=by ring
   _ = 2*#A*(#A*(#A - 1)):=by rw [h4]
   _ = 2*#A*#A*(#A - 1):=by ring
 let P_L:K N×K N->Prop:=fun p=>∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v;let h0:=A.offDiag.filter P_L;let h3:=A.offDiag.filter (fun p=>¬ P_L p)
 have hLU:#h0+#h3=#A*(#A - 1):=by
  have h1:=card_filter_add_card_filter_not (s:=A.offDiag) P_L;change #h0+#h3=#A.offDiag at h1;rw [Finset.offDiag_card,zcs] at h1;exact h1
 have h6 : ∑ p∈A.offDiag,#(S p.1∩S p.2)≤ (#A - 1)*#h0+4*#h3:=by
  have h11:=Finset.sum_filter_add_sum_filter_not A.offDiag P_L
   (f:=fun p=>#(S p.1∩S p.2))
  rw [← h11]
  have h12 : ∑ p∈h0,#(S p.1∩S p.2)≤ (#A - 1)*#h0:=by
   have h1 : ∑ p∈h0,#(S p.1∩S p.2)≤ ∑ _p∈h0,(#A - 1):=by
    refine sum_le_sum fun p hp => ?_
    rcases ya.1 hp with ⟨hpO,hL⟩;rcases yM.1 hpO with ⟨h1,h2,hne⟩;exact zd6 hv hinj2 h1 h2 hne hL
   rwa [sum_const,smul_eq_mul,mul_comm] at h1
  have h13 : ∑ p∈h3,#(S p.1∩S p.2)≤ 4*#h3:=by
   have h1 : ∑ p∈h3,#(S p.1∩S p.2)≤ ∑ _p∈h3,4:=by
    refine sum_le_sum fun p hp => ?_
    rcases ya.1 hp with ⟨hpO,hU⟩;rcases yM.1 hpO with ⟨h1,h2,hne⟩;exact zd5 hv hinj2 h1 h2 hne hU
   rwa [sum_const,smul_eq_mul,mul_comm] at h1
  exact Nat.add_le_add h12 h13
 have h7:=zgg A S;rw [hS1] at h7
 have hdj:Disjoint R4 S4:=by
  rw [yd];intro g hg1 hg2;rcases mem_biUnion.1 hg1 with ⟨z,hz,hgS⟩;rcases yf.1 hgS with ⟨P,hP,rfl⟩;rcases yf.1 hg2 with ⟨Q,hQ,hQsum⟩;exact zdg hv hz hP hQ hQsum.symm
 have h15:R4∪S4⊆A+A+A+A:=by
  intro g hg;rcases yx.1 hg with hg | hg
  . rcases mem_biUnion.1 hg with ⟨z,hz,hgS⟩;rcases yf.1 hgS with ⟨P,hP,rfl⟩;obtain ⟨u,huP⟩:=card_pos.1 (by rw [(yb.1 hP).2];omega);obtain ⟨v,hvu,hPeq⟩:=zc (yb.1 hP).2 huP;have huA:u∈A:=(yb.1 hP).1 huP;have hvA:v∈A:=(yb.1 hP).1 (by rw [hPeq];simp);rw [hPeq,yt hvu.symm];have h1:z+z∈A+A:=mem_add.2 ⟨z,hz,z,hz,rfl⟩;have h2:z+z+u∈A+A+A:=mem_add.2 ⟨z+z,h1,u,huA,rfl⟩;exact mem_add.2 ⟨z+z+u,h2,v,hvA,by ring⟩
  . rcases yf.1 hg with ⟨Q,hQ,rfl⟩;rw [yb] at hQ;obtain ⟨a1,ha1⟩:=card_pos.1 (by omega:0< #Q)
    have hQ1:#(Q.erase a1)=3:=by rw [yB ha1,hQ.2]
    obtain ⟨a2,ha2⟩:=card_pos.1 (by omega:0< #(Q.erase a1))
    have hQ2:#((Q.erase a1).erase a2)=2:=by
     rw [yB ha2,hQ1]
    obtain ⟨a3,ha3⟩:=card_pos.1 (by omega:0< #((Q.erase a1).erase a2));obtain ⟨a4,h43,hQ2eq⟩:=zc hQ2 ha3;have h21:a2≠a1:=(ye.1 ha2).1;have h32:a3≠a2:=(ye.1 ha3).1;have h31:a3≠a1:=(ye.1 (ye.1 ha3).2).1
    have h8:a4∈(Q.erase a1).erase a2:=by rw [hQ2eq];simp
    have h42:a4≠a2:=(ye.1 h8).1;have h41:a4≠a1:=(ye.1 (ye.1 h8).2).1
    have h16:Q=insert a1 (insert a2 {a3,a4}):=by
     rw [← hQ2eq,insert_erase ha2,insert_erase ha1]
    have h14 : ∑ x∈Q,x=a1+a2+a3+a4:=by
     rw [h16,sum_insert (by simp [h21.symm,h31.symm,h41.symm]),
      sum_insert (by simp [h32.symm,h42.symm]),yt h43.symm]
     ring
    rw [h14];have hA1:a1∈A:=hQ.1 ha1;have hA2:a2∈A:=hQ.1 (ye.1 ha2).2;have hA3:a3∈A:=hQ.1 (ye.1 (ye.1 ha3).2).2;have hA4:a4∈A:=hQ.1 (ye.1 (ye.1 h8).2).2
    exact mem_add.2 ⟨a1+a2+a3,
     mem_add.2 ⟨a1+a2,mem_add.2 ⟨a1,hA1,a2,hA2,rfl⟩,a3,hA3,rfl⟩,
     a4,hA4,rfl⟩
 have h4A:#R4+(#A).choose 4≤ #(A+A+A+A):=by
  rw [← zJ hv 4];change #R4+#S4≤ #(A+A+A+A);rw [← yz hdj];exact yC h15
 have h4:2*(#A).choose 2=#A*(#A - 1):=by
  rw [Nat.choose_two_right,Nat.mul_div_cancel'];exact (Nat.even_mul_pred_self #A).two_dvd
 have h9:6*(#A).choose 3=#A*(#A - 1)*(#A - 2):=by
  have h:=Nat.choose_succ_right_eq #A 2;have h2:=h4
  nlinarith
 obtain ⟨m,hm⟩:∃ m,#A=m+5:=⟨#A - 5,by omega⟩;rw [hm] at hLU h6 h7 h4A h4 h9 ⊢
 have h1:m+5 - 1=m+4:=by omega
 have h2:m+5 - 2=m+3:=by omega
 have h5:m+5 - 5=m:=by omega
 rw [h1] at hLU h6 h7 h4 h9;rw [h2] at h9;rw [h5]
 nlinarith
lemma q9 {M:ℕ} (hM:0< M) (a b:K (2*M)) :
 (a+b).val%2=(a.val+b.val)%2:=by
 have:NeZero (2*M):=⟨by omega⟩
 rw [ZMod.val_add,ys _ (yo 2 M)]
lemma zgl {M:ℕ} (hM:0< M) (x:K (2*M)) :
 (2*x).val%2=0:=by
 have:2*x=x+x:=two_mul x
 rw [this,q9 hM];omega
lemma zaq {M:ℕ}:(2:K (2*M))*(M:K (2*M))=0:=by
 calc (2:K (2*M))*(M:K (2*M))
  = ((2*M:ℕ):K (2*M)):=by push_cast;rfl
  _ = 0:=ZMod.natCast_self (2*M)
lemma zbs {M:ℕ} (hM:0< M) (x y:K (2*M)) :
 2*x=2*y↔x=y\/x=y+(M:K (2*M)):=by
 have:NeZero (2*M):=⟨by omega⟩
 constructor
 . intro h
   have hz:(2:K (2*M))*(x - y)=0:=by linear_combination h
   have h5:((2*(x - y).val:ℕ):K (2*M))=0:=by
    rw [cast_mul,Nat.cast_ofNat,yF];exact hz
   have h4:2*M∣2*(x - y).val:=(ZMod.natCast_eq_zero_iff _ _).1 h5;have h2:M∣(x - y).val:=(Nat.mul_dvd_mul_iff_left (by omega:0< 2)).1 h4;have hlt:(x - y).val< 2*M:=ZMod.val_lt (x - y);rcases h2 with ⟨k,hk⟩
   have h6:k=0\/k=1:=by
    rcases k with _ | _ | k
    . left;rfl
    . right;rfl
    . exfalso;nlinarith
   rcases h6 with rfl | rfl
   . left
     have h0:x - y=0:=by
      apply ZMod.val_injective;simp [hk]
     linear_combination h0
   . right
     have h3:(M:K (2*M)).val=M:=by
      rw [ZMod.val_natCast,yu (by omega)]
     have h1:x - y=(M:K (2*M)):=by
      apply ZMod.val_injective;rw [hk,mul_one,h3]
     linear_combination h1
 . rintro (rfl | rfl)
   . rfl
   . linear_combination zaq (M:=M)
lemma zf7 {M:ℕ} (hM:0< M):(M:K (2*M))≠0:=by
 intro h;have hd:=(ZMod.natCast_eq_zero_iff M (2*M)).1 h;have hle:=le_of_dvd hM hd;omega
lemma zgs {N:ℕ} (h0:N%2=1) (A:J (K N)) :
 Set.InjOn (fun x=>2*x) (A:Set (K N)):=by
 have h1:Coprime 2 N:=(coprime_two_left).2 (odd_iff.2 h0);have hu:IsUnit (2:K N):=(ZMod.isUnit_iff_coprime 2 N).2 h1;intro x _ y _ hxy;exact hu.mul_left_cancel hxy
lemma zbc {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N))) :
 #A+(#A).choose 2≤ #(A+A):=by
 classical
 let D:=A.image (fun x=>2*x);let P:=(A.powersetCard 2).image (fun s => ∑ x∈s,x)
 have h3:D⊆A+A:=by
  intro y hy;rcases yf.1 hy with ⟨x,hx,rfl⟩;exact mem_add.2 ⟨x,hx,x,hx,by ring⟩
 have h4:P⊆A+A:=by
  intro y hy;rcases yf.1 hy with ⟨s,hs,rfl⟩;rcases Finset.card_eq_two.1 (yb.1 hs).2 with ⟨a,b,hab,rfl⟩;have h0:=(yb.1 hs).1;rw [yt hab];exact mem_add.2 ⟨a,h0 (by simp),b,h0 (by simp),rfl⟩
 have h5:Disjoint D P:=by
  rw [yd];intro y hyD hyP;rcases yf.1 hyD with ⟨x,hxA,rfl⟩;rcases yf.1 hyP with ⟨s,hs,hsum⟩;rcases Finset.card_eq_two.1 (yb.1 hs).2 with ⟨a,b,hab,rfl⟩;have h0:=(yb.1 hs).1;rw [yt hab] at hsum;have h:=zfp hv hinj2 (h0 (by simp)) (h0 (by simp)) hxA hsum;exact hab (h.1.trans h.2.symm)
 have h1:#D=#A:=yA hinj2;have h2:#P=(#A).choose 2:=zJ hv 2
 calc #A+(#A).choose 2=#D+#P:=by rw [h1,h2]
  _ = #(D∪P):=(yz h5).symm
  _≤ #(A+A):=yC (union_subset h3 h4)
lemma zfg {N:ℕ} (hN:0< N) {A:J (K N)}
 (hv:IsValidMod A) (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (hcard:#A=3):6≤ N:=by
 have h2:=zbc hv hinj2;have h0:=zA A;have h1:=jl h0 h0;have hc:=jw hN hv (by omega:1+2=#A) h0 h1;rw [hcard] at h2 hc;norm_num [Nat.choose] at h2 hc;omega
lemma zfh {N:ℕ} (hN:0< N) {A:J (K N)}
 (hv:IsValidMod A) (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (hcard:#A=4):14≤ N:=by
 have h2:=zbc hv hinj2;have h0:=zA A;have h1:=jl h0 h0;have hc:=jw hN hv (by omega:2+2=#A) h1 h1;rw [hcard] at h2 hc;norm_num [Nat.choose] at h2 hc;omega
lemma zen {N:ℕ} (hN:0< N) {A:J (K N)}
 (hv:IsValidMod A) (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (hcard:#A=5) :
 60+#(A.offDiag.filter fun p=>¬ ∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v)≤ 2*N:=by
 have h2:=zbc hv hinj2;have h3:=zbb hv hinj2;have h0:=zA A;have h1:=jl h0 h0;have h4:=jl h1 h0;have hc:=jw hN hv (by omega:2+3=#A) h1 h4;rw [hcard] at h2 h3 hc
 have h5:(5:ℕ).choose 2=10:=by decide
 have h6:(5:ℕ).choose 3=10:=by decide
 rw [h5] at h2 hc;rw [h6] at h3;omega
lemma zeo {N:ℕ} (hN:0< N) {A:J (K N)}
 (hv:IsValidMod A) (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (hcard:#A=6) :
 62+#(A.offDiag.filter fun p=>¬ ∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v)≤ N:=by
 have h3:=zbb hv hinj2;have h0:=zA A;have h4:=jl h0 h0;have h1:=jl h4 h0;have hc:=jw hN hv (by omega:3+3=#A) h1 h1;rw [hcard] at h3 hc
 have h5:(6:ℕ).choose 2=15:=by decide
 have h2:(6:ℕ).choose 3=20:=by decide
 rw [h5,h2] at h3;rw [h2] at hc;omega
lemma zep {N:ℕ} (hN:0< N) {A:J (K N)}
 (hv:IsValidMod A) (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (hcard:#A=7) :
 714+5*#(A.offDiag.filter fun p=>¬ ∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v)≤ 6*N:=by
 have h3:=zbb hv hinj2;have h4:=zdi hv hinj2 (by omega);have h0:=zA A;have h6:=jl h0 h0;have h2:=jl h6 h0;have h7:=jl h2 h0;have hc:=jw hN hv (by omega:3+4=#A) h2 h7;rw [hcard] at h3 h4 hc
 have h5:(7:ℕ).choose 2=21:=by decide
 have h1:(7:ℕ).choose 3=35:=by decide
 have h8:(7:ℕ).choose 4=35:=by decide
 rw [h5,h1] at h3;rw [h5,h1,h8] at h4;rw [h1] at hc;omega
lemma zeq {N:ℕ} (hN:0< N) {A:J (K N)}
 (hv:IsValidMod A) (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (hcard:#A=8) :
 238+#(A.offDiag.filter fun p=>¬ ∃ u∈A,∃ v∈A,2*(p.1 - p.2)=u - v)≤ N:=by
 have h4:=zdi hv hinj2 (by omega);have h0:=zA A;have h3:=jl h0 h0;have h5:=jl h3 h0;have h1:=jl h5 h0;have hc:=jw hN hv (by omega:4+4=#A) h1 h1;rw [hcard] at h4 hc
 have h6:(8:ℕ).choose 2=28:=by decide
 have h7:(8:ℕ).choose 3=56:=by decide
 have h2:(8:ℕ).choose 4=70:=by decide
 rw [h6,h7,h2] at h4;rw [h2] at hc;omega
lemma jo {N:ℕ} {A B:J (K N)}
 (hv:IsValidMod A) (h0:B⊆A):IsValidMod B:=by
 classical
 intro m hm_card hm_sum;let m':K N -> ℕ := fun x=>if x∈B then m x else 1
 have hm'_card : ∑ x∈A,m' x=#A:=by
  have h5 : ∑ x∈A,m' x = ∑ x∈B,m' x + ∑ x∈A \ B,m' x:=by
   rw [← sum_union disjoint_sdiff_self_right,Finset.union_sdiff_of_subset h0]
  rw [h5];have h1 : ∑ x∈B,m' x = ∑ x∈B,m x:=sum_congr rfl fun x hx=>yp hx
  have h2 : ∑ x∈A \ B,m' x=#(A \ B):=by
   have:∀ x∈A \ B,m' x=1:=fun x hx=>yq (yy.1 hx).2
   rw [sum_congr rfl this,sum_const,smul_eq_mul,mul_one]
  rw [h1,h2,hm_card,Finset.card_sdiff_of_subset h0]
  have:=yC h0
  omega
 have hm'_sum : ∑ x∈A,(m' x:K N)*x = ∑ x∈A,x:=by
  have h3 : ∑ x∈A,(m' x:K N)*x =
   ∑ x∈B,(m' x:K N)*x + ∑ x∈A \ B,(m' x:K N)*x:=by
   rw [← sum_union disjoint_sdiff_self_right,Finset.union_sdiff_of_subset h0]
  have h4 : ∑ x∈A,x = ∑ x∈B,x + ∑ x∈A \ B,x:=by
   rw [← sum_union disjoint_sdiff_self_right,Finset.union_sdiff_of_subset h0]
  rw [h3,h4]
  have h1 : ∑ x∈B,(m' x:K N)*x = ∑ x∈B,(m x:K N)*x :=
   sum_congr rfl fun x hx=>by simp [m',hx]
  have h2 : ∑ x∈A \ B,(m' x:K N)*x = ∑ x∈A \ B,x :=
   sum_congr rfl fun x hx=>by simp [m',(yy.1 hx).2]
  rw [h1,h2,hm_sum]
 have hm'1:=hv m' hm'_card hm'_sum;intro x hxB
 have:=hm'1 x (h0 hxB)
 simpa [m',hxB] using this
lemma zem {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (u:(K N)ˣ):IsValidMod (A.image (fun x=>(u:K N)*x)):=by
 classical
 have h0:Function.Injective (fun x:K N=>(u:K N)*x) :=
  fun x y hxy=>u.isUnit.mul_left_cancel hxy
 intro m hm_card hm_sum;let m':K N -> ℕ := fun x=>m ((u:K N)*x)
 have hm'_card : ∑ x∈A,m' x=#A:=by
  have h1:=sum_image (s:=A) (f:=m) (g:=fun x:K N=>(u:K N)*x)
   (fun x _ y _ h=>h0 h)
  have h2:=card_image_of_injective A h0;rw [h1,h2] at hm_card;exact hm_card
 have hm'_sum : ∑ x∈A,(m' x:K N)*x = ∑ x∈A,x:=by
  have h1:=sum_image (s:=A) (f:=fun y:K N=>(m y:K N)*y)
   (g:=fun x:K N=>(u:K N)*x) (fun x _ y _ h=>h0 h)
  have h2:=sum_image (s:=A) (f:=fun y:K N=>y)
   (g:=fun x:K N=>(u:K N)*x) (fun x _ y _ h=>h0 h)
  rw [h1,h2] at hm_sum
  have h3:(u:K N)*(∑ x∈A,(m' x:K N)*x) =
   (u:K N)*(∑ x∈A,x):=by
   rw [mul_sum,mul_sum]
   calc ∑ x∈A,(u:K N)*((m' x:K N)*x)
    = ∑ x∈A,(m' x:K N)*((u:K N)*x) :=
     sum_congr rfl fun x _=>by ring
    _ = ∑ x∈A,(u:K N)*x:=hm_sum
  exact u.isUnit.mul_left_cancel h3
 have hm'1:=hv m' hm'_card hm'_sum;intro y hy;rcases yf.1 hy with ⟨x,hxA,rfl⟩;exact hm'1 x hxA
lemma zV {N:ℕ} {A:J (K N)}
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N))) (t:K N) :
 Set.InjOn (fun x=>2*x) ((A.image (· + t)):Set (K N)):=by
 intro y1 hy1 y2 hy2 hEq;rcases yf.1 (mem_coe.1 hy1) with ⟨x1,hx1,rfl⟩;rcases yf.1 (mem_coe.1 hy2) with ⟨x2,hx2,rfl⟩
 have h1:2*x1=2*x2:=by linear_combination hEq
 rw [hinj2 (mem_coe.2 hx1) (mem_coe.2 hx2) h1]
lemma zgh {N:ℕ} {A:J (K N)}
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N))) (u:(K N)ˣ) :
 Set.InjOn (fun x=>2*x) ((A.image (fun x=>(u:K N)*x)):Set (K N)):=by
 intro y1 hy1 y2 hy2 hEq;rcases yf.1 (mem_coe.1 hy1) with ⟨x1,hx1,rfl⟩;rcases yf.1 (mem_coe.1 hy2) with ⟨x2,hx2,rfl⟩
 have h1:(u:K N)*(2*x1)=(u:K N)*(2*x2):=by linear_combination hEq
 have h2:2*x1=2*x2:=u.isUnit.mul_left_cancel h1;rw [hinj2 (mem_coe.2 hx1) (mem_coe.2 hx2) h2]
def qx (d M:ℕ) {N:ℕ} (x:K N):K M:=((x.val / d):K M)
lemma zfq {N d M:ℕ} (hd:0< d) (hM:0< M) (hN:d*M=N)
 (x:K N):(qx d M x).val=x.val / d:=by
 let _:NeZero N:=⟨by nlinarith⟩;let _:NeZero M:=⟨by omega⟩
 have h0:x.val / d< M:=by
  rw [Nat.div_lt_iff_lt_mul hd];have hx:x.val< N:=ZMod.val_lt x;rw [mul_comm];omega
 simp only [qx,ZMod.val_natCast,yu h0]
lemma zaa {N d M:ℕ} (hd:0< d) (hM:0< M) (hN:d*M=N)
 {S:J (K N)} (h0:∀ x∈S,d∣x.val) :
 Set.InjOn (qx d M) (S:Set (K N)):=by
 let _:NeZero N:=⟨by nlinarith⟩;intro x hx y hy hxy;have h1:(qx d M x).val=(qx d M y).val:=congrArg ZMod.val hxy;rw [zfq hd hM hN x,zfq hd hM hN y] at h1;have hx':=Nat.mul_div_cancel' (h0 x (mem_coe.1 hx));have hy':=Nat.mul_div_cancel' (h0 y (mem_coe.1 hy));apply ZMod.val_injective N;rw [← hx',← hy',h1]
lemma zab {d M N a b:ℕ} (hN:d*M=N)
 (h:a%M=b%M):(d*a)%N=(d*b)%N:=by
 subst hN;rw [mul_mod_mul_left,mul_mod_mul_left,h]
lemma zbd {N d M:ℕ} (hd:0< d) (hM:0< M) (hN:d*M=N)
 {S:J (K N)} (hv:IsValidMod S) (h0:∀ x∈S,d∣x.val) :
 IsValidMod (S.image (qx d M)):=by
 classical
 let _:NeZero N:=⟨by nlinarith⟩;let _:NeZero M:=⟨by omega⟩;have h4:=zaa hd hM hN h0;intro m hm_card hm_sum;let m':K N -> ℕ := fun x=>m (qx d M x)
 have hm'_card : ∑ x∈S,m' x=#S:=by
  have h1:=sum_image (s:=S) (f:=m) (g:=qx d M) h4;have h2:=yA h4;rw [h1,h2] at hm_card;exact hm_card
 have h5 : ∑ x∈S,(m' x:K M)*qx d M x = ∑ x∈S,qx d M x:=by
  have h1:=sum_image (s:=S) (f:=fun y:K M=>(m y:K M)*y) (g:=qx d M) h4;have h2:=sum_image (s:=S) (f:=fun y:K M=>y) (g:=qx d M) h4;rw [h1,h2] at hm_sum;exact hm_sum
 have h6:(∑ x∈S,m' x*(x.val / d))%M=(∑ x∈S,(x.val / d))%M:=by
  have h3:((∑ x∈S,m' x*(x.val / d):ℕ):K M) =
   ((∑ x∈S,(x.val / d):ℕ):K M):=by
   push_cast
   simpa only [qx] using h5
  exact (yY _ _ M).1 h3
 have h7:(∑ x∈S,m' x*x.val)%N=(∑ x∈S,x.val)%N:=by
  have hL : ∑ x∈S,m' x*x.val=d * ∑ x∈S,m' x*(x.val / d):=by
   rw [mul_sum]
   refine sum_congr rfl fun x hx => ?_
   have hx':=Nat.mul_div_cancel' (h0 x hx)
   calc m' x*x.val=m' x*(d*(x.val / d)):=by rw [hx']
    _ = d*(m' x*(x.val / d)):=by ring
  have hR : ∑ x∈S,x.val=d * ∑ x∈S,(x.val / d):=by
   rw [mul_sum]
   refine sum_congr rfl fun x hx=>(Nat.mul_div_cancel' (h0 x hx)).symm
  rw [hL,hR];exact zab hN h6
 have hm'_sum : ∑ x∈S,(m' x:K N)*x = ∑ x∈S,x:=by
  have h3:((∑ x∈S,m' x*x.val:ℕ):K N)=((∑ x∈S,x.val:ℕ):K N) :=
   (yY _ _ N).2 h7
  push_cast at h3
  simpa only [yF] using h3
 have hm'1:=hv m' hm'_card hm'_sum;intro y hy;rcases yf.1 hy with ⟨x,hxS,rfl⟩;exact hm'1 x hxS
lemma zb8 {N d M:ℕ} (hd:0< d) (hM:0< M) (hN:d*M=N)
 {S:J (K N)} (h0:∀ x∈S,d∣x.val)
 (hinj2:Set.InjOn (fun x=>2*x) (S:Set (K N))) :
 Set.InjOn (fun y=>2*y) ((S.image (qx d M)):Set (K M)):=by
 let _:NeZero N:=⟨by nlinarith⟩;let _:NeZero M:=⟨by omega⟩;intro y1 hy1 y2 hy2 hEq;rcases yf.1 (mem_coe.1 hy1) with ⟨x1,hx1,rfl⟩;rcases yf.1 (mem_coe.1 hy2) with ⟨x2,hx2,rfl⟩
 have h1:((2*(x1.val / d):ℕ):K M)=((2*(x2.val / d):ℕ):K M):=by
  push_cast;simpa only [qx] using hEq
 have h4:(2*(x1.val / d))%M=(2*(x2.val / d))%M :=
  (yY _ _ M).1 h1
 have h3:(2*x1.val)%N=(2*x2.val)%N:=by
  have hx1':=Nat.mul_div_cancel' (h0 x1 hx1);have hx2':=Nat.mul_div_cancel' (h0 x2 hx2)
  have hL:2*x1.val=d*(2*(x1.val / d)):=by
   calc 2*x1.val=2*(d*(x1.val / d)):=by rw [hx1']
    _ = d*(2*(x1.val / d)):=by ring
  have hR:2*x2.val=d*(2*(x2.val / d)):=by
   calc 2*x2.val=2*(d*(x2.val / d)):=by rw [hx2']
    _ = d*(2*(x2.val / d)):=by ring
  rw [hL,hR];exact zab hN h4
 have h2:(2:K N)*x1=(2:K N)*x2:=by
  have hc:=(yY _ _ N).2 h3
  push_cast at hc
  simpa only [yF] using hc
 rw [hinj2 (mem_coe.2 hx1) (mem_coe.2 hx2) h2]
lemma zbt {M:ℕ} (hM:0< M) (x y:K (2*M)) :
 ZMod.castHom (yn M 2) (K M) x=ZMod.castHom (yn M 2) (K M) y ↔
  x=y\/x=y+(M:K (2*M)):=by
 let _:NeZero (2*M):=⟨by omega⟩;let _:NeZero M:=⟨by omega⟩;rw [← zbs hM x y];constructor
 . intro h
   have h1:x.val%M=y.val%M:=by
    have hc:(x.val:K M)=(y.val:K M):=by
     rw [← yF x,← yF y,map_natCast,map_natCast] at h;exact h
    exact (yY _ _ M).1 hc
   have h2:(2*x.val)%(2*M)=(2*y.val)%(2*M):=by
    rw [mul_mod_mul_left,mul_mod_mul_left,h1]
   have hc:=(yY _ _ (2*M)).2 h2
   push_cast at hc
   simpa only [yF] using hc
 . intro h
   have h2:(2*x.val)%(2*M)=(2*y.val)%(2*M):=by
    have hc:((2*x.val:ℕ):K (2*M))=((2*y.val:ℕ):K (2*M)):=by
     push_cast;simpa only [yF] using h
    exact (yY _ _ (2*M)).1 hc
   rw [mul_mod_mul_left,mul_mod_mul_left] at h2;have h1:x.val%M=y.val%M:=Nat.eq_of_mul_eq_mul_left (by omega:0< 2) h2;have hc:=(yY _ _ M).2 h1;rw [← yF x,← yF y,map_natCast,map_natCast];exact hc
lemma zct {M:ℕ} (hM:0< M) {A:J (K (2*M))}
 (hv:IsValidMod A) (h3:¬ Set.InjOn (fun x=>2*x) (A:Set (K (2*M)))) :
 ∃ a∈A,a+(M:K (2*M))∈A /\
  #((A.erase (a+(M:K (2*M)))).image (ZMod.castHom (yn M 2) (K M)))=#A - 1 /\
  IsValidMod ((A.erase (a+(M:K (2*M)))).image (ZMod.castHom (yn M 2) (K M))):=by
 classical
 have h17:∃ a∈A,a+(M:K (2*M))∈A:=by
  unfold Set.InjOn at h3;push Not at h3;rcases h3 with ⟨x,hx,y,hy,h2,hne⟩;rcases (zbs hM x y).1 h2 with rfl | rfl
  . exact (hne rfl).elim
  . exact ⟨y,hy,hx⟩
 rcases h17 with ⟨a,ha,haM⟩;let cast:=ZMod.castHom (yn M 2) (K M);let B:=A.erase (a+(M:K (2*M)));have h18:(M:K (2*M))≠0:=zf7 hM;have h7:a≠a+(M:K (2*M)):=fun h=>h18 (by linear_combination -h);have h9:a∈B:=ye.2 ⟨h7,ha⟩;have h2M:(2:K (2*M))*(M:K (2*M))=0:=zaq
 have h11:Set.InjOn cast (B:Set (K (2*M))):=by
  intro x hx y hy hxy;have hxB:=mem_coe.1 hx;have hyB:=mem_coe.1 hy;rcases (zbt hM x y).1 hxy with rfl | hEq
  . rfl
  . exfalso
    by_cases hxa:x=a
    . have:y=a+(M:K (2*M)):=by linear_combination -hEq+hxa - h2M
      exact (ye.1 hyB).1 this
    . have h19:y+(a+(M:K (2*M)))=x+a:=by rw [hEq];ring
      rcases zbx hv (mem_of_mem_erase hyB) haM
       (mem_of_mem_erase hxB) ha hxa h19 with ⟨_,h2⟩ | ⟨_,h2⟩
      . exact h7 h2.symm
      . exact (ye.1 hxB).1 h2.symm
 have hcard:#(B.image cast)=#A - 1:=by
  rw [yA h11,yB haM]
 refine ⟨a,ha,haM,hcard,?_⟩
 intro m hm_card hm_sum;have hBcard:#B=#A - 1:=yB haM
 have h15 : ∑ x∈B,m (cast x)=#B:=by
  have h1:=sum_image (s:=B) (f:=m) (g:=cast) h11;rw [h1,hcard] at hm_card;omega
 have h13 : ∑ x∈B,(m (cast x):K M)*cast x = ∑ x∈B,cast x:=by
  have h1:=sum_image (s:=B) (f:=fun y:K M=>(m y:K M)*y) (g:=cast) h11;have h2:=sum_image (s:=B) (f:=fun y:K M=>y) (g:=cast) h11;rw [h1,h2] at hm_sum;exact hm_sum
 let h8:K (2*M) := ∑ x∈B,(m (cast x):K (2*M))*x - ∑ x∈B,x
 have h12:cast h8=0:=by
  dsimp only [h8];rw [map_sub,map_sum,map_sum]
  have hL : ∑ x∈B,cast ((m (cast x):K (2*M))*x) =
   ∑ x∈B,(m (cast x):K M)*cast x:=by
   refine sum_congr rfl fun x _ => ?_
   rw [map_mul,map_natCast]
  rw [hL,h13,sub_self]
 have h10:h8=0\/h8=(M:K (2*M)):=by
  have h0:ZMod.castHom (yn M 2) (K M) h8 =
   ZMod.castHom (yn M 2) (K M) 0:=by
   rw [map_zero];exact h12
  simpa using (zbt hM h8 0).1 h0
 have h6:∀ f:K (2*M) -> ℕ,∑ x∈A,f x=f (a+(M:K (2*M))) + ∑ x∈B,f x:=by
  intro f;exact (add_sum_erase A f haM).symm
 have h4:∀ f:K (2*M)->K (2*M),
  ∑ x∈A,f x=f (a+(M:K (2*M))) + ∑ x∈B,f x:=by
  intro f;exact (add_sum_erase A f haM).symm
 have hcard_pos:1≤ #A:=card_pos.2 ⟨a,ha⟩;rcases h10 with hdiff0 | hdiffM
 . let m':K (2*M) -> ℕ := fun x=>if x=a+(M:K (2*M)) then 1 else m (cast x)
   have hm'_card : ∑ x∈A,m' x=#A:=by
    rw [h6]
    have hB' : ∑ x∈B,m' x = ∑ x∈B,m (cast x) :=
     sum_congr rfl fun x hx=>yq (ye.1 hx).1
    rw [hB',h15];simp only [m',yk];omega
   have hm'_sum : ∑ x∈A,(m' x:K (2*M))*x = ∑ x∈A,x:=by
    rw [h4 (fun x=>(m' x:K (2*M))*x),h4 (fun x=>x)]
    have hB' : ∑ x∈B,(m' x:K (2*M))*x = ∑ x∈B,(m (cast x):K (2*M))*x :=
     sum_congr rfl fun x hx=>by simp only [m',yq (ye.1 hx).1]
    rw [hB'];simp only [m',yk,Nat.cast_one,one_mul];linear_combination hdiff0
   have hm'1:=hv m' hm'_card hm'_sum;intro y hy;rcases yf.1 hy with ⟨x,hxB,rfl⟩
   have:=hm'1 x (mem_of_mem_erase hxB)
   simpa only [m',yq (ye.1 hxB).1] using this
 . exfalso
   by_cases hma0:m (cast a)=0
   . let m':K (2*M) -> ℕ :=
      fun x=>if x=a+(M:K (2*M)) then 0 else if x=a then 1 else m (cast x)
     have hm'_card : ∑ x∈A,m' x=#A:=by
      rw [h6,← add_sum_erase B m' h9]
      have hB' : ∑ x∈B.erase a,m' x = ∑ x∈B.erase a,m (cast x) :=
       sum_congr rfl fun x hx=>by
        have hx1:x≠a:=(ye.1 hx).1;have hx2:x≠a+(M:K (2*M)):=(ye.1 (mem_of_mem_erase hx)).1;simp only [m',yq hx2,yq hx1]
      have h5 : ∑ x∈B.erase a,m (cast x)=#B:=by
       have:=add_sum_erase B (fun x=>m (cast x)) h9
       omega
      rw [hB',h5];simp only [m',yk,yq h7];omega
     have hm'_sum : ∑ x∈A,(m' x:K (2*M))*x = ∑ x∈A,x:=by
      rw [h4 (fun x=>(m' x:K (2*M))*x),h4 (fun x=>x),
       ← add_sum_erase B (fun x=>(m' x:K (2*M))*x) h9]
      have hB' : ∑ x∈B.erase a,(m' x:K (2*M))*x =
       ∑ x∈B.erase a,(m (cast x):K (2*M))*x :=
       sum_congr rfl fun x hx=>by
        have hx1:x≠a:=(ye.1 hx).1;have hx2:x≠a+(M:K (2*M)):=(ye.1 (mem_of_mem_erase hx)).1;simp only [m',yq hx2,yq hx1]
      have h5 : ∑ x∈B.erase a,(m (cast x):K (2*M))*x =
       ∑ x∈B,(m (cast x):K (2*M))*x:=by
       have:=add_sum_erase B (fun x=>(m (cast x):K (2*M))*x) h9
       rw [hma0,Nat.cast_zero,zero_mul,zero_add] at this;exact this
      rw [hB',h5];simp only [m',yk,yq h7,Nat.cast_zero,zero_mul,Nat.cast_one,one_mul,zero_add];linear_combination hdiffM
     have hm'1:=hv m' hm'_card hm'_sum (a+(M:K (2*M))) haM;simp only [m',yk] at hm'1;omega
   . have h16:1≤ m (cast a):=by omega
     let m':K (2*M) -> ℕ :=
      fun x=>if x=a+(M:K (2*M)) then 2 else if x=a then m (cast a) - 1 else m (cast x)
     have hm'_card : ∑ x∈A,m' x=#A:=by
      rw [h6,← add_sum_erase B m' h9]
      have hB' : ∑ x∈B.erase a,m' x = ∑ x∈B.erase a,m (cast x) :=
       sum_congr rfl fun x hx=>by
        have hx1:x≠a:=(ye.1 hx).1;have hx2:x≠a+(M:K (2*M)):=(ye.1 (mem_of_mem_erase hx)).1;simp only [m',yq hx2,yq hx1]
      have h5:=add_sum_erase B (fun x=>m (cast x)) h9;rw [hB'];simp only [m',yk,yq h7];omega
     have hm'_sum : ∑ x∈A,(m' x:K (2*M))*x = ∑ x∈A,x:=by
      rw [h4 (fun x=>(m' x:K (2*M))*x),h4 (fun x=>x),
       ← add_sum_erase B (fun x=>(m' x:K (2*M))*x) h9]
      have hB' : ∑ x∈B.erase a,(m' x:K (2*M))*x =
       ∑ x∈B.erase a,(m (cast x):K (2*M))*x :=
       sum_congr rfl fun x hx=>by
        have hx1:x≠a:=(ye.1 hx).1;have hx2:x≠a+(M:K (2*M)):=(ye.1 (mem_of_mem_erase hx)).1;simp only [m',yq hx2,yq hx1]
      have h5:=add_sum_erase B (fun x=>(m (cast x):K (2*M))*x) h9
      have h14:((m (cast a) - 1:ℕ):K (2*M))=(m (cast a):K (2*M)) - 1:=by
       rw [cast_sub h16,Nat.cast_one]
      rw [hB'];simp only [m',yk,yq h7,Nat.cast_ofNat,h14];linear_combination hdiffM+h5+h2M
     have hm'1:=hv m' hm'_card hm'_sum (a+(M:K (2*M))) haM;simp only [m',yk] at hm'1;omega
lemma zcv {M:ℕ} (hM:0< M) (t:ℕ) (ht:t%2=1)
 (x:K (2*M)) (hx:x.val%2=1) :
 2∣(x+(t:K (2*M))).val:=by
 let _:NeZero (2*M):=⟨by omega⟩;rw [Nat.dvd_iff_mod_eq_zero,q9 hM x (t:K (2*M))]
 have ht':((t:K (2*M))).val%2=1:=by
  rw [ZMod.val_natCast,ys t (yo 2 M)];exact ht
 omega
lemma zc3 {M:ℕ} (hM:0< M) {A:J (K (2*M))}
 (hv:IsValidMod A) (t:ℕ) (ht:t%2=1)
 (h0:#(A.filter fun a=>a.val%2=0)≤ 1\/#(A.filter fun a=>a.val%2=1)≤ 1) :
 ∃ A':J (K M),#A'=#A - 1/\IsValidMod A' /\
  (Set.InjOn (fun x=>2*x) (A:Set (K (2*M))) ->
   Set.InjOn (fun y=>2*y) (A':Set (K M))) /\
  (∀ y∈A',∃ x∈A,
   (y=qx 2 M x/\2∣x.val) \/
   (y=qx 2 M (x+(t:K (2*M)))/\2∣(x+(t:K (2*M))).val)):=by
 classical
 have hpart:#(A.filter fun a=>a.val%2=0)+#(A.filter fun a=>a.val%2=1)=#A:=by
  have h1:=card_filter_add_card_filter_not (s:=A) (p:=fun a:K (2*M)=>a.val%2=0)
  have h2:A.filter (fun a=>¬ a.val%2=0)=A.filter (fun a=>a.val%2=1):=by
   ext a;simp only [ya];constructor <;> (rintro ⟨ha,h⟩;exact ⟨ha,by omega⟩)
  rw [← h2];exact h1
 rcases h0 with he1 | ho1
 . let O:=A.filter fun a=>a.val%2=1
   have h8:#A - 1≤ #O:=by dsimp only [O];omega
   obtain ⟨S0,hS0sub,hS0card⟩:=Finset.exists_subset_card_eq h8;let S:=S0.image (· + (t:K (2*M)))
   have h5:S⊆A.image (· + (t:K (2*M))) :=
    Finset.image_subset_image (hS0sub.trans (yK _ _))
   have h4:#S=#A - 1:=by
    rw [card_image_of_injective _ (fun x y h=>add_right_cancel h),hS0card]
   have h6:IsValidMod S:=jo (jB hv (t:K (2*M))) h5
   have h3:∀ z∈S,2∣z.val:=by
    intro z hz;rcases yf.1 hz with ⟨x,hx,rfl⟩;exact zcv hM t ht x (ya.1 (hS0sub hx)).2
   refine ⟨S.image (qx 2 M),?_,zbd (by omega) hM rfl h6 h3,?_,?_⟩
   . rw [yA (zaa (by omega) hM rfl h3),h4]
   . intro hinj2
     exact zb8 (by omega) hM rfl h3
      ((zV hinj2 (t:K (2*M))).mono (coe_subset.2 h5))
   . intro y hy;rcases yf.1 hy with ⟨z,hzS,rfl⟩;rcases yf.1 hzS with ⟨x,hxS0,rfl⟩;exact ⟨x,(ya.1 (hS0sub hxS0)).1,inr ⟨rfl,h3 _ hzS⟩⟩
 . let E:=A.filter fun a=>a.val%2=0
   have h9:#A - 1≤ #E:=by dsimp only [E];omega
   obtain ⟨S,hSsub,h4⟩:=Finset.exists_subset_card_eq h9;have h7:S⊆A:=hSsub.trans (yK _ _);have h6:IsValidMod S:=jo hv h7
   have h3:∀ z∈S,2∣z.val:=fun z hz =>
    Nat.dvd_iff_mod_eq_zero.2 (ya.1 (hSsub hz)).2
   refine ⟨S.image (qx 2 M),?_,zbd (by omega) hM rfl h6 h3,?_,?_⟩
   . rw [yA (zaa (by omega) hM rfl h3),h4]
   . intro hinj2;exact zb8 (by omega) hM rfl h3 (hinj2.mono (coe_subset.2 h7))
   . intro y hy;rcases yf.1 hy with ⟨x,hxS,rfl⟩;exact ⟨x,h7 hxS,inl ⟨rfl,h3 x hxS⟩⟩
def zd7:ℕ -> ℕ
 | 0=>1 | 1=>1 | 2=>3 | 3=>7 | 4=>15 | 5=>31 | 6=>63 | 7=>119 | 8=>239 | _=>0
def qV:ℕ -> ℕ
 | 0=>1 | 1=>1 | 2=>2 | 3=>6 | 4=>14 | 5=>30 | 6=>62 | 7=>119 | 8=>238 | _=>0
def zH:ℕ -> ℕ -> Bool
 | M,0=>decide (1≤ M)
 | M,1=>decide (1≤ M)
 | M,2=>decide (2≤ M)
 | M,k+3 =>
  if M%2==1 then decide (zd7 (k+3)≤ M)
  else decide (qV (k+3)≤ M)
def qy:ℕ -> ℕ -> Bool
 | M,0=>decide (1≤ M)
 | M,1=>decide (1≤ M)
 | M,2=>decide (2≤ M)
 | M,k+3 =>
  if M%2==1 then decide (zd7 (k+3)≤ M)
  else qy (M / 2) (k+2)||decide (qV (k+3)≤ M)
lemma zac {M:ℕ} (hM:0< M) {A:J (K M)}
 (hv:IsValidMod A) (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K M)))
 {k:ℕ} (hk:#A=k) (hk8:k≤ 8):qV k≤ M:=by
 let _:NeZero M:=⟨by omega⟩
 have hleM:#A≤ M:=by simpa only [ZMod.card] using card_le_univ A
 match k with
 | 0=>simp only [qV];omega
 | 1=>simp only [qV];omega
 | 2=>simp only [qV];omega
 | 3=>exact zfg hM hv hinj2 hk
 | 4=>exact zfh hM hv hinj2 hk
 | 5=>have:=zen hM hv hinj2 hk;simp only [qV];omega
 | 6=>have:=zeo hM hv hinj2 hk;simp only [qV];omega
 | 7=>have:=zep hM hv hinj2 hk;simp only [qV];omega
 | 8=>have:=zeq hM hv hinj2 hk;simp only [qV];omega
lemma zbu {M:ℕ} (hM:0< M) (h0:M%2=1) {A:J (K M)}
 (hv:IsValidMod A) {k:ℕ} (hk:#A=k) (h2:k≤ 8):zd7 k≤ M:=by
 have h1:=zac hM hv (zgs h0 A) hk h2
 match k with
 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
  simp only [zd7,qV] at h1 ⊢;omega
lemma zdj:∀ (k:ℕ),k≤ 8 ->
 ∀ {M:ℕ},0< M->∀ {A:J (K M)},IsValidMod A ->
  Set.InjOn (fun x=>2*x) (A:Set (K M)) ->
  #A=k->zH M k=true
 | 0,_,M,hM,_,_,_,_=>by simp [zH];omega
 | 1,_,M,hM,_,_,_,_=>by simp [zH];omega
 | 2,_,M,hM,A,_,_,hcard=>by
  let _:NeZero M:=⟨by omega⟩
  have hleM:#A≤ M:=by simpa only [ZMod.card] using card_le_univ A
  simp [zH];omega
 | k+3,hk8,M,hM,A,hv,hinj2,hcard=>by
  simp only [zH]
  by_cases hodd:M%2=1
  . simp only [hodd,beq_self_eq_true,yk,decide_eq_true_eq];exact zbu hM hodd hv hcard hk8
  . have hne1:(M%2==1)=false:=by rw [beq_eq_false_iff_ne];exact hodd
    rw [hne1];simp only [yg,yj,decide_eq_true_eq];exact zac hM hv hinj2 hcard hk8
lemma zav:∀ (k:ℕ),k≤ 8 ->
 ∀ {M:ℕ},0< M->∀ {A:J (K M)},IsValidMod A ->
  #A=k->qy M k=true
 | 0,_,M,hM,_,_,_=>by simp [qy];omega
 | 1,_,M,hM,_,_,_=>by simp [qy];omega
 | 2,_,M,hM,A,_,hcard=>by
  let _:NeZero M:=⟨by omega⟩
  have hleM:#A≤ M:=by simpa only [ZMod.card] using card_le_univ A
  simp [qy];omega
 | k+3,hk8,M,hM,A,hv,hcard=>by
  simp only [qy]
  by_cases hodd:M%2=1
  . simp only [hodd,beq_self_eq_true,yk,decide_eq_true_eq];exact zbu hM hodd hv hcard hk8
  . have hne1:(M%2==1)=false:=by rw [beq_eq_false_iff_ne];exact hodd
    rw [hne1];simp only [yg,yj,or_eq_true];obtain ⟨M',rfl⟩:∃ M',M=2*M':=⟨M / 2,by omega⟩
    have hM'pos:0< M':=by omega
    have hdiv:2*M' / 2=M':=by omega
    rw [hdiv]
    by_cases hinj2:Set.InjOn (fun x=>2*x) (A:Set (K (2*M')))
    . right;rw [decide_eq_true_eq];exact zac (by omega) hv hinj2 hcard hk8
    . left;obtain ⟨_,_,_,hA'c,hA'v⟩:=zct hM'pos hv hinj2;exact zav (k+2) (by omega) hM'pos hA'v (by omega)
def za {α : Type} (n:ℕ) (k:ℕ -> α) : α :=
 match n with | 0=>k 0 | m+1=>k (m+1)
lemma zg {α : Type} (n:ℕ) (k:ℕ -> α):za n k=k n:=by
 cases n <;> rfl
lemma qQ (a b:ℕ):Nat.add a b=a+b:=rfl
lemma zfr (a b:ℕ):Nat.sub a b=a - b:=rfl
lemma zbe (a b:ℕ):Nat.mul a b=a*b:=rfl
lemma zgw (a b:ℕ):Nat.div a b=a / b:=rfl
lemma zcw (a b:ℕ):Nat.mod a b=a%b:=rfl
lemma zg4 (a b:ℕ):Nat.pow a b=a ^ b:=rfl
lemma jb {a b:ℕ}:Nat.beq a b=true↔a=b:=by rw [Nat.beq_eq]
lemma zE (a b:ℕ):Nat.beq a b=(a==b):=by
 cases h:Nat.beq a b with
 | true=>rw [jb] at h;rw [h];simp
 | false =>
  have h0:a≠b:=fun heq=>by rw [heq,jb.2 rfl] at h;cases h
  rw [beq_eq_false_iff_ne.2 h0]
def zt {α : Type}:W ℕ -> (W ℕ -> α) -> α
 | [],k=>k []
 | x::xs,k=>za x fun x'=>zt xs fun xs'=>k (x'::xs')
lemma qr {α : Type}:∀ (L:W ℕ) (k:W ℕ -> α),zt L k=k L
 | [],_=>rfl
 | x::xs,k=>by simp only [zt,zg,qr]
def zat {α : Type}:W (W ℕ)->(W (W ℕ) -> α) -> α
 | [],k=>k []
 | b::bs,k=>zt b fun b'=>zat bs fun bs'=>k (b'::bs')
lemma zc4 {α : Type}:∀ (L:W (W ℕ)) (k:W (W ℕ) -> α),zat L k=k L
 | [],_=>rfl
 | b::bs,k=>by simp only [zat,qr,zc4]
def jm (M:ℕ) (B:W ℕ):ℕ :=
 let baseM:=512 ^ M
 B.foldl (fun acc b =>
  if b==0 then acc+acc
  else
   let shifted:=acc*(512 ^ b)
   acc+(shifted%baseM)+(shifted / baseM)
 ) 1
def jk (acc:ℕ) (idx:ℕ):ℕ := acc+512 ^ idx
def qE (acc:ℕ) (idx:ℕ):ℕ := (acc / (512 ^ idx))%512
def zaw (M i' x twoX c cr:ℕ) (B:W ℕ) :
 ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ×ℕ×ℕ×ℕ
 | 0,g1,g1p,r1,r1p=>(g1,g1p,r1,r1p)
 | j'+1,g1,g1p,r1,r1p =>
  if Nat.beq j' i' then zaw M i' x twoX c cr B j' g1 g1p r1 r1p
  else
   za (B.getD j' 0) fun y =>
   za (Nat.mod (Nat.add twoX y) M) fun v1 =>
   za (Nat.mod (Nat.add (Nat.mul 2 y) x) M) fun v2 =>
   za (if Nat.beq v1 c then Nat.add g1 1 else g1) fun g1' =>
   za (if Nat.beq v2 c then Nat.add g1p 1 else g1p) fun g1p' =>
   za (if Nat.beq v1 cr then Nat.add r1 1 else r1) fun r1' =>
   za (if Nat.beq v2 cr then Nat.add r1p 1 else r1p) fun r1p' =>
   zaw M i' x twoX c cr B j' g1' g1p' r1' r1p'
def zax (M cap sB c cr cnt basef baser len:ℕ) (B:W ℕ) :
 ℕ -> ℕ -> ℕ -> Bool
 | 0,bf,br=>blt cap (Nat.add (Nat.add cnt bf) br)
 | i'+1,bf,br =>
  za (B.getD i' 0) fun x =>
  za (Nat.mod (Nat.mul 2 x) M) fun twoX =>
  za (Nat.mod (Nat.sub (Nat.add sB M) x) M) fun rx =>
  za (Nat.mod (Nat.sub (Nat.add sB M) twoX) M) fun r2x =>
  za (Nat.sub (Nat.sub basef (if Nat.beq x c then 1 else 0)) (if Nat.beq twoX c then 1 else 0)) fun badf =>
  za (Nat.sub (Nat.sub baser (if Nat.beq rx c then 1 else 0)) (if Nat.beq r2x c then 1 else 0)) fun badr =>
  match zaw M i' x twoX c cr B len 0 0 0 0 with
  | (g1,g1p,r1,r1p) =>
   za (max bf (max (Nat.sub g1 badf) (Nat.sub g1p badf))) fun bf' =>
   za (max br (max (Nat.sub r1 badr) (Nat.sub r1p badr))) fun br' =>
   if blt cap (Nat.add (Nat.add cnt bf') br') then true
   else zax M cap sB c cr cnt basef baser len B i' bf' br'
def jG (M:ℕ) (f:ℕ -> ℕ) (acc:ℕ):Prop :=
 acc = ∑ c∈Finset.range M,f c*512 ^ c/\∀ c< M,f c< 512
lemma zbz:∀ (k:ℕ) (f:ℕ -> ℕ),
 (∀ c< k,f c< 512) -> ∑ c∈Finset.range k,f c*512 ^ c< 512 ^ k
 | 0,_,_=>by simp
 | k+1,f,hf=>by
  rw [Finset.sum_range_succ,pow_succ];have h1:=zbz k f (fun c hc=>hf c (by omega))
  have h2:f k≤ 511:=by have:=hf k (by omega);omega
  have h3:f k*512 ^ k≤ 511*512 ^ k:=mul_le_mul_right _ h2;omega
lemma qz {M:ℕ} {f:ℕ -> ℕ} {h0:ℕ}
 (hp:jG M f h0) {c:ℕ} (hc:c< M):qE h0 c=f c:=by
 rcases hp with ⟨rfl,hlt⟩
 have h4 : ∑ i∈Finset.range M,f i*512 ^ i =
  (∑ i∈Finset.range c,f i*512 ^ i)+f c*512 ^ c +
  (∑ i∈Finset.Ico (c+1) M,f i*512 ^ i):=by
  have h1:Finset.range M=Finset.range (c+1)∪Finset.Ico (c+1) M:=by
   ext i;simp only [mem_range,yx,mem_Ico];omega
  have h5:Disjoint (Finset.range (c+1)) (Finset.Ico (c+1) M):=by
   rw [yd];intro i hi1 hi2;simp only [mem_range,mem_Ico] at hi1 hi2;omega
  rw [h1,sum_union h5,Finset.sum_range_succ]
 have h6 : ∑ i∈Finset.range c,f i*512 ^ i< 512 ^ c :=
  zbz c f (fun i hi=>hlt i (by omega))
 have h3:512 ^ (c+1)∣∑ i∈Finset.Ico (c+1) M,f i*512 ^ i:=by
  apply Finset.dvd_sum;intro i hi;have h7:c+1≤ i:=(mem_Ico.1 hi).1;exact dvd_mul_of_dvd_right (pow_dvd_pow 512 h7) _
 rcases h3 with ⟨Q,hQ⟩;have h2:0< 512 ^ c:=pow_pos (by omega) c
 have h8:(∑ i∈Finset.range M,f i*512 ^ i) =
  (∑ i∈Finset.range c,f i*512 ^ i)+512 ^ c*(f c+512*Q):=by
  rw [h4,hQ,pow_succ];ring
 dsimp only [qE]
 rw [h8,Nat.add_mul_div_left _ _ h2,Nat.div_eq_of_lt h6,zero_add,
  Nat.add_mul_mod_self_left,yu (hlt c hc)]
lemma jZ {M:ℕ} {f:ℕ -> ℕ} {h2:ℕ}
 (hp:jG M f h2) {h0:ℕ} (h3:h0< M) (h1:f h0+1< 512) :
 jG M (fun c=>f c+if c=h0 then 1 else 0) (jk h2 h0):=by
 rcases hp with ⟨rfl,hlt⟩;constructor
 . dsimp only [jk]
   have h5 : ∑ c∈Finset.range M,(f c+if c=h0 then 1 else 0)*512 ^ c =
    (∑ c∈Finset.range M,f c*512 ^ c) +
    (∑ c∈Finset.range M,(if c=h0 then 1 else 0)*512 ^ c):=by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _=>by ring
   have h4 : ∑ c∈Finset.range M,(if c=h0 then 1 else 0)*512 ^ c=512 ^ h0:=by
    rw [Finset.sum_eq_single h0]
    . simp
    . intro c _ hne;simp [hne]
    . intro h;exact (h (mem_range.2 h3)).elim
   rw [h5,h4]
 . intro c hc
   by_cases hci:c=h0
   . subst hci;simp [h1]
   . simp [hci,hlt c hc]
lemma zg5 (M:ℕ):jG M (fun _=>0) 0:=by
 refine ⟨by simp,fun _ _=>by dsimp only;omega⟩
lemma zgx {M:ℕ} (hM:0< M) :
 jG M (fun c=>if c=0 then 1 else 0) 1:=by
 constructor
 . rw [Finset.sum_eq_single 0]
   . simp
   . intro c _ hc;simp [hc]
   . intro h;exact (h (mem_range.2 hM)).elim
 . intro c _;dsimp only;split_ifs <;> omega
lemma zgm {M b:ℕ} (hM:0< M) (hb:b< M) {f:ℕ -> ℕ} {h0:ℕ}
 (hp:jG M f h0)
 (h3:∀ c< M,f c+f ((c+M - b)%M)< 512) :
 jG M (fun c=>f c+f ((c+M - b)%M))
  (if b==0 then h0+h0
   else let shifted:=h0*(512 ^ b);h0+(shifted%(512 ^ M))+(shifted / (512 ^ M))):=by
 rcases hp with ⟨rfl,hlt⟩
 by_cases hb0:b=0
 . subst hb0;simp only [beq_self_eq_true,yk]
   refine ⟨?_,h3⟩
   have:∀ c∈Finset.range M,(f c+f ((c+M - 0)%M))*512 ^ c =
    f c*512 ^ c+f c*512 ^ c:=by
    intro c hc;have hcM:c< M:=mem_range.1 hc
    have h6:(c+M - 0)%M=c:=by simp [yu hcM]
    rw [h6];ring
   rw [sum_congr rfl this,sum_add_distrib]
 . have hne:(b==0)=false:=by rw [beq_eq_false_iff_ne];exact hb0
   rw [hne];simp only [yg,yj]
   refine ⟨?_,h3⟩
   have h7 : ∑ i∈Finset.range M,f i*512 ^ i =
    (∑ i∈Finset.range (M - b),f i*512 ^ i) +
    (∑ i∈Finset.Ico (M - b) M,f i*512 ^ i):=by
    have h1:Finset.range M=Finset.range (M - b)∪Finset.Ico (M - b) M:=by
     ext i;simp only [mem_range,yx,mem_Ico];omega
    have h8:Disjoint (Finset.range (M - b)) (Finset.Ico (M - b) M):=by
     rw [yd];intro i hi1 hi2;simp only [mem_range,mem_Ico] at hi1 hi2;omega
    rw [h1,sum_union h8]
   have h9:(∑ i∈Finset.range (M - b),f i*512 ^ i)*512 ^ b =
    ∑ j∈Finset.Ico b M,f (j - b)*512 ^ j:=by
    rw [sum_mul]
    refine Finset.sum_bij (fun i _=>i+b) ?_ ?_ ?_ ?_
    . intro i hi;simp only [mem_range,mem_Ico] at hi ⊢;omega
    . intro i1 _ i2 _ h;omega
    . intro j hj;simp only [mem_Ico] at hj;exact ⟨j - b,mem_range.2 (by omega),by omega⟩
    . intro i _;rw [mul_assoc,← pow_add,Nat.add_sub_cancel]
   have h10:(∑ i∈Finset.Ico (M - b) M,f i*512 ^ i)*512 ^ b =
    512 ^ M*(∑ j∈Finset.range b,f (j+M - b)*512 ^ j):=by
    rw [sum_mul,mul_sum]
    refine Finset.sum_bij (fun i _=>i+b - M) ?_ ?_ ?_ ?_
    . intro i hi;simp only [mem_Ico,mem_range] at hi ⊢;omega
    . intro i1 hi1 i2 hi2 h;simp only [mem_Ico] at hi1 hi2;omega
    . intro j hj;simp only [mem_range] at hj;exact ⟨j+M - b,mem_Ico.2 ⟨by omega,by omega⟩,by omega⟩
    . intro i hi;simp only [mem_Ico] at hi
      have h1:i+b - M+M - b=i:=by omega
      have h2:M+(i+b - M)=i+b:=by omega
      rw [h1]
      calc f i*512 ^ i*512 ^ b=f i*512 ^ (i+b):=by rw [mul_assoc,← pow_add]
       _ = f i*512 ^ (M+(i+b - M)):=by rw [h2]
       _ = 512 ^ M*(f i*512 ^ (i+b - M)):=by rw [pow_add];ring
   have h5 : ∑ j∈Finset.Ico b M,f (j - b)*512 ^ j< 512 ^ M:=by
    have hle : ∑ j∈Finset.Ico b M,f (j - b)*512 ^ j ≤
     ∑ j∈Finset.range M,(if b≤ j then f (j - b) else 0)*512 ^ j:=by
     have h12:Finset.Ico b M⊆Finset.range M:=by
      intro j hj;exact mem_range.2 (mem_Ico.1 hj).2
     calc ∑ j∈Finset.Ico b M,f (j - b)*512 ^ j
      = ∑ j∈Finset.Ico b M,(if b≤ j then f (j - b) else 0)*512 ^ j :=
       sum_congr rfl fun j hj=>by simp [(mem_Ico.1 hj).1]
      _≤ ∑ j∈Finset.range M,(if b≤ j then f (j - b) else 0)*512 ^ j :=
       Finset.sum_le_sum_of_subset h12
    have hltM:=zbz M (fun j=>if b≤ j then f (j - b) else 0) (fun j hj=>by
     split_ifs with hbj
     . exact hlt (j - b) (by omega)
     . omega)
    omega
   have h4:(∑ i∈Finset.range M,f i*512 ^ i)*512 ^ b =
    (∑ j∈Finset.Ico b M,f (j - b)*512 ^ j) +
    512 ^ M*(∑ j∈Finset.range b,f (j+M - b)*512 ^ j):=by
    rw [h7,add_mul,h9,h10]
   have h11:0< 512 ^ M:=pow_pos (by omega) M
   have h6:((∑ i∈Finset.range M,f i*512 ^ i)*512 ^ b)%512 ^ M =
    ∑ j∈Finset.Ico b M,f (j - b)*512 ^ j:=by
    rw [h4,Nat.add_mul_mod_self_left,yu h5]
   have h13:((∑ i∈Finset.range M,f i*512 ^ i)*512 ^ b) / 512 ^ M =
    ∑ j∈Finset.range b,f (j+M - b)*512 ^ j:=by
    rw [h4,Nat.add_mul_div_left _ _ h11,Nat.div_eq_of_lt h5,zero_add]
   have h14:(∑ j∈Finset.Ico b M,f (j - b)*512 ^ j) +
    (∑ j∈Finset.range b,f (j+M - b)*512 ^ j) =
    ∑ c∈Finset.range M,f ((c+M - b)%M)*512 ^ c:=by
    have h1:Finset.range M=Finset.range b∪Finset.Ico b M:=by
     ext c;simp only [mem_range,yx,mem_Ico];omega
    have h8:Disjoint (Finset.range b) (Finset.Ico b M):=by
     rw [yd];intro c hc1 hc2;simp only [mem_range,mem_Ico] at hc1 hc2;omega
    rw [h1,sum_union h8,add_comm];congr 1
    . refine sum_congr rfl fun j hj => ?_
      have hjb:=mem_range.1 hj;have hm:(j+M - b)%M=j+M - b:=yu (by omega);rw [hm]
    . refine sum_congr rfl fun j hj => ?_
      have hj1:=(mem_Ico.1 hj).1;have hj2:=(mem_Ico.1 hj).2
      have hm:(j+M - b)%M=j - b:=by
       have:j+M - b=(j - b)+M:=by omega
       rw [this,add_mod_right,yu (by omega)]
      rw [hm]
   dsimp only;rw [h6,h13,add_assoc,h14,← sum_add_distrib]
   refine sum_congr rfl fun c _=>by ring
lemma zf {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N) (x y:K N) :
 (x+y).val%M=(x.val%M+y.val%M)%M:=by
 let _:NeZero N:=⟨by omega⟩;let _:NeZero M:=⟨by omega⟩;rw [ZMod.val_add,ys _ hd,add_mod]
lemma zl {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N) (x y:K N) :
 (x - y).val%M=(x.val%M+M - y.val%M)%M:=by
 let _:NeZero N:=⟨by omega⟩;let _:NeZero M:=⟨by omega⟩
 have h5:((x - y).val%M+y.val%M)%M=x.val%M:=by
  rw [← zf hN hM hd (x - y) y,sub_add_cancel]
 have hy_lt:y.val%M< M:=mod_lt _ hM;have h0:(x - y).val%M< M:=mod_lt _ hM
 have h1:(((x - y).val%M:ℕ):K M)+((y.val%M:ℕ):K M)=((x.val%M:ℕ):K M):=by
  rw [← Nat.cast_add,yY,h5,yu (mod_lt _ hM)]
 have h2:(((x.val%M+M - y.val%M:ℕ):K M))+((y.val%M:ℕ):K M) =
  ((x.val%M:ℕ):K M):=by
  rw [← Nat.cast_add,show x.val%M+M - y.val%M+y.val%M=x.val%M+M by omega,
   yY,add_mod_right,yu (mod_lt _ hM)]
 have h3:(((x - y).val%M:ℕ):K M)=((x.val%M+M - y.val%M:ℕ):K M) :=
  add_right_cancel (h1.trans h2.symm)
 have h4:=(yY _ _ M).1 h3;rwa [yu h0] at h4
lemma qj {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N) (x:K N) :
 (2*x).val%M=(2*(x.val%M))%M:=by
 rw [two_mul,two_mul,zf hN hM hd x x]
lemma zN {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N) (x y:K N) :
 (x*y).val%M=((x.val%M)*(y.val%M))%M:=by
 let _:NeZero N:=⟨by omega⟩;let _:NeZero M:=⟨by omega⟩;rw [ZMod.val_mul,ys _ hd,mul_mod]
lemma zds {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N) :
 ∀ (L:W (K N)),
  L.sum.val%M=((L.map (fun x=>x.val%M)).foldl (· + ·) 0)%M:=by
 have h0:∀ (L:W ℕ) (a:ℕ),L.foldl (· + ·) a=a+L.sum:=by
  intro L;induction L with
  | nil=>intro a;simp
  | cons x xs ih=>intro a;simp only [List.foldl_cons,List.sum_cons,ih];omega
 intro L;rw [h0,zero_add]
 induction L with
 | nil =>
  let _:NeZero N:=⟨by omega⟩;simp [ZMod.val_zero]
 | cons x xs ih =>
  simp only [List.sum_cons,yG];rw [zf hN hM hd x xs.sum,ih,Nat.add_mod_mod]
lemma zfs {N M:ℕ} [NeZero N] (hM:0< M) (hd:M∣N)
 {c:ℕ} (hc:c< M) :
 #(Finset.univ.filter fun z:K N=>z.val%M=c)=N / M:=by
 have hN:0< N:=Nat.pos_of_ne_zero (NeZero.ne N);have hq:M*(N / M)=N:=Nat.mul_div_cancel' hd
 have h2:#(Finset.univ.filter fun z:K N=>z.val%M=c)=#(Finset.range (N / M)):=by
  refine card_bij (fun z _=>z.val / M) ?_ ?_ ?_
  . intro z _;have h3:z.val< N:=ZMod.val_lt z;exact mem_range.2 ((Nat.div_lt_iff_lt_mul hM).2 (by rw [mul_comm,hq];exact h3))
  . intro z1 hz1 z2 hz2 hdiv;have h5:z1.val%M=c:=(ya.1 hz1).2;have h6:z2.val%M=c:=(ya.1 hz2).2;apply ZMod.val_injective N;have e1:=Nat.div_add_mod z1.val M;have e2:=Nat.div_add_mod z2.val M;rw [h5] at e1;rw [h6] at e2;rw [hdiv] at e1;omega
  . intro k hk;have h4:k< N / M:=mem_range.1 hk
    have h0:M*k+c< N:=by
     have h1:M*k+M≤ M*(N / M):=by
      have:k+1≤ N / M:=h4
      calc M*k+M=M*(k+1):=by ring
       _≤ M*(N / M):=Nat.mul_le_mul_left M this
     omega
    refine ⟨((M*k+c:ℕ):K N),?_,?_⟩
    . rw [ya]
      refine ⟨yL _,?_⟩
      rw [ZMod.val_natCast,yu h0,Nat.mul_add_mod,yu hc]
    . rw [ZMod.val_natCast,yu h0,Nat.mul_add_div hM,Nat.div_eq_of_lt hc,add_zero]
 rw [h2,Finset.card_range]
lemma zan {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N) :
 ∀ (L:W (K N)) (B0:J (K N)) (h0:ℕ),
  L.Nodup->(∀ x∈L,x∉B0)->#B0+L.length≤ 8 ->
  jG M (fun c=>#(B0.powerset.filter fun S=>(∑ x∈S,x).val%M=c)) h0 ->
  jG M (fun c=>#((B0∪L.toFinset).powerset.filter fun S=>(∑ x∈S,x).val%M=c))
   ((L.map fun x=>x.val%M).foldl (fun acc b =>
    if b==0 then acc+acc
    else let shifted:=acc*(512 ^ b);acc+(shifted%(512 ^ M))+(shifted / (512 ^ M))) h0)
 | [],B0,h0,_,_,_,hp0=>by simpa using hp0
 | x::xs,B0,h0,hnodup,hdisj,hlen,hp0=>by
  classical
  rcases yP.1 hnodup with ⟨hx_not_xs,hxs_nodup⟩;have hx_not_B0:x∉B0:=hdisj x (by simp);let f0:=fun c=>#(B0.powerset.filter fun S=>(∑ z∈S,z).val%M=c);let B1:=insert x B0;have hB1_card:#B1=#B0+1:=ym hx_not_B0
  have hcount_step:∀ c< M,
   #(B1.powerset.filter fun S=>(∑ z∈S,z).val%M=c) =
    f0 c+f0 ((c+M - x.val%M)%M):=by
   intro c hc;let h4:=B1.powerset.filter (fun S=>(∑ z∈S,z).val%M=c/\x∉S);let h3:=B1.powerset.filter (fun S=>(∑ z∈S,z).val%M=c/\x∈S)
   have h7:B1.powerset.filter (fun S=>(∑ z∈S,z).val%M=c)=h4∪h3:=by
    ext S;simp only [h4,h3,ya,yx];tauto
   have hdj:Disjoint h4 h3:=by
    rw [yd];intro S h1 h2;exact (ya.1 h1).2.2 (ya.1 h2).2.2
   rw [h7,yz hdj]
   have hno:h4=B0.powerset.filter (fun S=>(∑ z∈S,z).val%M=c):=by
    ext S;simp only [h4,B1,ya,mem_powerset];constructor
    . rintro ⟨hsub,hsum,hxS⟩
      refine ⟨fun z hz => ?_,hsum⟩
      rcases yw.1 (hsub hz) with rfl | hz0
      . exact (hxS hz).elim
      . exact hz0
    . rintro ⟨hsub,hsum⟩
      exact ⟨hsub.trans (Finset.subset_insert x B0),hsum,fun hxS=>hx_not_B0 (hsub hxS)⟩
   have h13:#h3=f0 ((c+M - x.val%M)%M):=by
    refine card_bij (fun S _=>S.erase x) ?_ ?_ ?_
    . intro S hS;rcases ya.1 hS with ⟨hSp,hsum,hxS⟩;have h10:S⊆insert x B0:=mem_powerset.1 hSp;rw [ya,mem_powerset]
      refine ⟨fun z hz => ?_,?_⟩
      . rcases ye.1 hz with ⟨hne,hzS⟩;rcases yw.1 (h10 hzS) with rfl | hz0
        . exact (hne rfl).elim
        . exact hz0
      . have hsum' : ∑ z∈S.erase x,z=(∑ z∈S,z) - x:=by
         have:=add_sum_erase S (fun z=>z) hxS
         linear_combination this
        rw [hsum',zl hN hM hd,hsum]
    . intro S1 h1 S2 h2 heq;have hx1:x∈S1:=(ya.1 h1).2.2;have hx2:x∈S2:=(ya.1 h2).2.2;rw [← insert_erase hx1,← insert_erase hx2,heq]
    . intro T hT;rcases ya.1 hT with ⟨hTp,hsumT⟩;have h6:T⊆B0:=mem_powerset.1 hTp;have hxT:x∉T:=fun hx=>hx_not_B0 (h6 hx)
      refine ⟨insert x T,?_,Finset.erase_insert hxT⟩
      rw [ya,mem_powerset]
      refine ⟨Finset.insert_subset_insert x h6,?_,mem_insert_self x T⟩
      rw [sum_insert hxT,zf hN hM hd,hsumT];have hxm:x.val%M< M:=mod_lt _ hM
      rw [Nat.add_mod_mod,show x.val%M+(c+M - x.val%M)=c+M by omega,
       add_mod_right,yu hc]
   rw [hno,h13]
  have h5:∀ c< M,f0 c+f0 ((c+M - x.val%M)%M)< 512:=by
   intro c hc;rw [← hcount_step c hc]
   have h1:#(B1.powerset.filter fun S=>(∑ z∈S,z).val%M=c)≤ #(B1.powerset) :=
    yD _ _
   rw [Finset.card_powerset,hB1_card] at h1
   have h14:#B0+1≤ 8:=by simp only [length_cons] at hlen;omega
   have hpow:2 ^ (#B0+1)≤ 2 ^ 8:=Nat.pow_le_pow_right (by omega) h14;omega
  have h11:=zgm hM (mod_lt x.val hM) hp0 h5
  have hp1:jG M (fun c=>#(B1.powerset.filter fun S=>(∑ z∈S,z).val%M=c))
   (if x.val%M==0 then h0+h0
    else let shifted:=h0*(512 ^ (x.val%M));h0+(shifted%(512 ^ M))+(shifted / (512 ^ M))):=by
   refine ⟨?_,fun c hc=>by dsimp only;rw [hcount_step c hc];exact h5 c hc⟩
   rw [h11.1]
   refine sum_congr rfl fun c hc => ?_
   dsimp only;rw [hcount_step c (mem_range.1 hc)]
  have h8:∀ y∈xs,y∉B1:=by
   intro y hy hy1;rcases yw.1 hy1 with rfl | hy0
   . exact hx_not_xs hy
   . exact hdisj y (by simp [hy]) hy0
  have h12:#B1+xs.length≤ 8:=by simp only [length_cons] at hlen;omega
  have h15:=zan hN hM hd xs B1 _ hxs_nodup h8 h12 hp1
  have h9:B0∪(x::xs).toFinset=B1∪xs.toFinset:=by
   ext z;simp only [B1,yO,yx,yw];tauto
  rw [h9];simpa only [yG,List.foldl_cons] using h15
lemma jT {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N)
 (L:W (K N)) (h0:L.Nodup) (h1:L.length≤ 8) :
 jG M (fun c=>#(L.toFinset.powerset.filter fun S=>(∑ x∈S,x).val%M=c))
  (jm M (L.map fun x=>x.val%M)):=by
 let _:NeZero N:=⟨by omega⟩
 have h2:jG M (fun c=>#((∅ : J (K N)).powerset.filter fun S=>(∑ x∈S,x).val%M=c)) 1:=by
  have hfun:(fun c=>#((∅ : J (K N)).powerset.filter fun S=>(∑ x∈S,x).val%M=c)) =
   (fun c=>if c=0 then 1 else 0):=by
   funext c
   rw [Finset.powerset_empty]
   by_cases hc0:c=0
   . subst hc0
     simp only [filter_singleton,sum_empty,ZMod.val_zero,zero_mod,
      yk,card_singleton]
   . simp only [filter_singleton,sum_empty,ZMod.val_zero,zero_mod,
      yq (Ne.symm hc0),card_empty,yq hc0]
  rw [hfun];exact zgx hM
 have h:=zan hN hM hd L ∅ 1 h0 (by simp) (by simpa using h1) h2;simpa only [empty_union,jm] using h
lemma zbv {α : Type*} [DecidableEq α] {M:ℕ} (hM:0< M)
 (g : α -> ℕ) (hg:∀ x,g x< M) :
 ∀ (L:W α) (S0:J α) (f0:ℕ -> ℕ) (h0:ℕ),
  L.Nodup->(∀ x∈L,x∉S0) ->
  (∀ c< M,f0 c+#((S0∪L.toFinset).filter fun x=>g x=c)< 512) ->
  jG M (fun c=>f0 c+#(S0.filter fun x=>g x=c)) h0 ->
  jG M (fun c=>f0 c+#((S0∪L.toFinset).filter fun x=>g x=c))
   (L.foldl (fun acc x=>jk acc (g x)) h0)
 | [],S0,_,_,_,_,_,hp0=>by simpa using hp0
 | x::xs,S0,f0,h0,hnodup,hdisj,hsmall,hp0=>by
  classical
  rcases yP.1 hnodup with ⟨hx_not_xs,hxs_nodup⟩;have hx_not_S0:x∉S0:=hdisj x (by simp);let S1:=insert x S0
  have hstep_eq:∀ c,#(S1.filter fun z=>g z=c) =
   #(S0.filter fun z=>g z=c)+if c=g x then 1 else 0:=by
   intro c;rw [yv]
   by_cases hcx:c=g x
   . subst hcx;rw [yp rfl,yp rfl,ym (by simp [hx_not_S0])]
   . have h9:¬ g x=c:=fun h=>hcx h.symm;rw [yq h9,yq hcx,add_zero]
  have h2:S0∪(x::xs).toFinset=S1∪xs.toFinset:=by
   ext z;simp only [S1,yO,yx,yw];tauto
  have h6:(f0 (g x)+#(S0.filter fun z=>g z=g x))+1< 512:=by
   have h1:=hsmall (g x) (hg x);rw [h2] at h1
   have h7:S1.filter (fun z=>g z=g x)⊆(S1∪xs.toFinset).filter (fun z=>g z=g x) :=
    filter_subset_filter _ subset_union_left
   have hle:=yC h7;have heq:=hstep_eq (g x);simp only [yk] at heq;omega
  have h3:=jZ hp0 (hg x) h6
  have hp1:jG M (fun c=>f0 c+#(S1.filter fun z=>g z=c)) (jk h0 (g x)):=by
   have hfun:(fun c=>f0 c+#(S1.filter fun z=>g z=c)) =
    (fun c=>(f0 c+#(S0.filter fun z=>g z=c))+if c=g x then 1 else 0):=by
    funext c;rw [hstep_eq c];omega
   rw [hfun];exact h3
  have h5:∀ y∈xs,y∉S1:=by
   intro y hy hy1;rcases yw.1 hy1 with rfl | hy0
   . exact hx_not_xs hy
   . exact hdisj y (by simp [hy]) hy0
  have h4:∀ c< M,f0 c+#((S1∪xs.toFinset).filter fun z=>g z=c)< 512:=by
   intro c hc;rw [← h2];exact hsmall c hc
  have h8:=zbv hM g hg xs S1 f0 (jk h0 (g x)) hxs_nodup h5 h4 hp1;rw [h2];simpa only [List.foldl_cons] using h8
lemma zbf {α : Type*} [DecidableEq α] {M:ℕ} (hM:0< M)
 (g1 g2 : α -> ℕ) (h2:∀ x,g1 x< M) (h3:∀ x,g2 x< M) :
 ∀ (L:W α) (S0:J α) (f0:ℕ -> ℕ) (h0:ℕ),
  L.Nodup->(∀ x∈L,x∉S0) ->
  (∀ c< M,f0 c+#((S0∪L.toFinset).filter fun x=>g1 x=c) +
   #((S0∪L.toFinset).filter fun x=>g2 x=c)< 512) ->
  jG M (fun c=>f0 c+#(S0.filter fun x=>g1 x=c) +
   #(S0.filter fun x=>g2 x=c)) h0 ->
  jG M (fun c=>f0 c+#((S0∪L.toFinset).filter fun x=>g1 x=c) +
   #((S0∪L.toFinset).filter fun x=>g2 x=c))
   (L.foldl (fun acc x=>jk (jk acc (g1 x)) (g2 x)) h0)
 | [],S0,_,_,_,_,_,hp0=>by simpa using hp0
 | x::xs,S0,f0,h0,hnodup,hdisj,hsmall,hp0=>by
  classical
  rcases yP.1 hnodup with ⟨hx_not_xs,hxs_nodup⟩;have hx_not_S0:x∉S0:=hdisj x (by simp);let S1:=insert x S0
  have hunion:S0∪(x::xs).toFinset=S1∪xs.toFinset:=by
   ext z;simp only [S1,yO,yx,yw];tauto
  have h4:∀ c,#(S1.filter fun z=>g1 z=c) =
   #(S0.filter fun z=>g1 z=c)+if c=g1 x then 1 else 0:=by
   intro c;rw [yv]
   by_cases hcx:c=g1 x
   . subst hcx;rw [yp rfl,yp rfl,ym (by simp [hx_not_S0])]
   . rw [yq (Ne.symm hcx),yq hcx,add_zero]
  have h5:∀ c,#(S1.filter fun z=>g2 z=c) =
   #(S0.filter fun z=>g2 z=c)+if c=g2 x then 1 else 0:=by
   intro c;rw [yv]
   by_cases hcx:c=g2 x
   . subst hcx;rw [yp rfl,yp rfl,ym (by simp [hx_not_S0])]
   . rw [yq (Ne.symm hcx),yq hcx,add_zero]
  have h6:∀ c< M,f0 c+#(S1.filter fun z=>g1 z=c) +
   #(S1.filter fun z=>g2 z=c)< 512:=by
   intro c hc;have h1:=hsmall c hc;rw [hunion] at h1
   have h11:S1.filter (fun z=>g1 z=c)⊆(S1∪xs.toFinset).filter (fun z=>g1 z=c) :=
    filter_subset_filter _ subset_union_left
   have h12:S1.filter (fun z=>g2 z=c)⊆(S1∪xs.toFinset).filter (fun z=>g2 z=c) :=
    filter_subset_filter _ subset_union_left
   have hle1:=yC h11;have hle2:=yC h12;omega
  have h13:(f0 (g1 x)+#(S0.filter fun z=>g1 z=g1 x) +
   #(S0.filter fun z=>g2 z=g1 x))+1< 512:=by
   have h1:=h6 (g1 x) (h2 x);have hs1:=h4 (g1 x);simp only [yk] at hs1;have hs2:=h5 (g1 x);omega
  have h8:=jZ hp0 (h2 x) h13
  have h14:((f0 (g2 x)+#(S0.filter fun z=>g1 z=g2 x) +
   #(S0.filter fun z=>g2 z=g2 x))+if g2 x=g1 x then 1 else 0)+1< 512:=by
   have h1:=h6 (g2 x) (h3 x);have hs1:=h4 (g2 x);have hs2:=h5 (g2 x);simp only [yk] at hs2;omega
  have h9:=jZ h8 (h3 x) h14
  have hp1:jG M (fun c=>f0 c+#(S1.filter fun z=>g1 z=c) +
   #(S1.filter fun z=>g2 z=c)) (jk (jk h0 (g1 x)) (g2 x)):=by
   have hfun:(fun c=>f0 c+#(S1.filter fun z=>g1 z=c)+#(S1.filter fun z=>g2 z=c)) =
    (fun c=>(f0 c+#(S0.filter fun z=>g1 z=c)+#(S0.filter fun z=>g2 z=c) +
     if c=g1 x then 1 else 0)+if c=g2 x then 1 else 0):=by
    funext c;rw [h4 c,h5 c];omega
   rw [hfun];exact h9
  have h10:∀ y∈xs,y∉S1:=by
   intro y hy hy1;rcases yw.1 hy1 with rfl | hy0
   . exact hx_not_xs hy
   . exact hdisj y (by simp [hy]) hy0
  have h7:∀ c< M,f0 c+#((S1∪xs.toFinset).filter fun z=>g1 z=c) +
   #((S1∪xs.toFinset).filter fun z=>g2 z=c)< 512:=by
   intro c hc;rw [← hunion];exact hsmall c hc
  have h15:=zbf hM g1 g2 h2 h3 xs S1 f0 _ hxs_nodup h10 h7 hp1;rw [hunion];simpa only [List.foldl_cons] using h15
lemma zC {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0)
 (P:Multiset (K N)) (h3:∀ x∈P,x∈B)
 (Q:J (K N)) (h1:Q⊆B)
 (hcard:P.card≤ #Q) (h2:P.sum = ∑ x∈Q,x) :
 P=Q.val:=by
 let P':Multiset (K N):=P+Multiset.replicate (#Q - P.card) 0
 have hP'A:∀ x∈P',x∈A:=by
  intro x hx;rcases Multiset.mem_add.1 hx with hxP | hxR
  . exact mem_of_mem_erase (hB▸h3 x hxP)
  . rw [Multiset.eq_of_mem_replicate hxR];exact h0
 have h8:Q⊆A:=fun x hx=>mem_of_mem_erase (hB▸h1 hx)
 have hP'card:P'.card=#Q:=by
  simp only [P',Multiset.card_add,Multiset.card_replicate];omega
 have hP'sum:P'.sum = ∑ x∈Q,x:=by
  simp only [P',Multiset.sum_add,Multiset.sum_replicate,smul_zero,add_zero,h2]
 have h7:P'=Q.val:=zj hv P' hP'A Q h8 hP'card hP'sum
 have h5:(0:K N)∉Q:=fun h=>by
  have:=h1 h;rw [hB] at this;exact (ye.1 this).1 rfl
 have h4:#Q - P.card=0:=by
  by_contra hne
  have h6:(0:K N)∈P':=by
   apply Multiset.mem_add.2;right;exact Multiset.mem_replicate.2 ⟨hne,rfl⟩
  rw [h7] at h6;exact h5 (Finset.mem_def.2 h6)
 simpa [P',h4] using h7
lemma jV {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0)
 (P:Multiset (K N)) (h1:∀ x∈P,x∈B) (hcard:P.card≤ #B)
 {x:K N} (hdup:2≤ P.count x) :
 P.sum≠∑ z∈B,z:=by
 intro hsum;have h2:=zC hv h0 hB P h1 B (Finset.Subset.refl B) hcard hsum
 have hle1:P.count x≤ 1:=by
  rw [h2]
  by_cases hx:x∈B
  . rw [Multiset.count_eq_one_of_mem B.nodup hx]
  . rw [Multiset.count_eq_zero.2 hx];omega
 omega
lemma zc5 {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0) :
 Set.InjOn (fun S:J (K N) => ∑ x∈S,x) (B.powerset:Set (J (K N))):=by
 intro S hS T hT hsum;have h2:S⊆B:=mem_powerset.1 (mem_coe.1 hS);have h3:T⊆B:=mem_powerset.1 (mem_coe.1 hT);rcases le_total #S #T with hle | hle
 . have h1:=zC hv h0 hB S.val (fun x hx=>h2 hx) T h3 hle
    (by rw [zbw];exact hsum)
   exact Finset.val_injective h1
 . have h1:=zC hv h0 hB T.val (fun x hx=>h3 hx) S h2 hle
    (by rw [zbw];exact hsum.symm)
   exact (Finset.val_injective h1).symm
lemma qJ {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0)
 {x:K N} (hx:x∈B) {S:J (K N)} (h1:S⊆B) :
 2*x≠∑ z∈S,z:=by
 intro hsum;have h3:x∈A:=mem_of_mem_erase (hB▸hx);have h2:x≠0:=(ye.1 (hB▸hx)).1
 by_cases hS2:2≤ #S
 . let P:Multiset (K N):=x ::ₘ x ::ₘ 0
   have hP:P=S.val :=
    zC hv h0 hB P
     (fun z hz=>by simp only [P,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz;rcases hz with rfl | rfl <;> exact hx)
     S h1 (by simp only [P,Multiset.card_cons,Multiset.card_zero];omega)
     (by simp only [P,Multiset.sum_cons,Multiset.sum_zero,add_zero];linear_combination hsum)
   have h5:P.count x=2:=by simp [P]
   rw [hP] at h5
   have hle1:S.val.count x≤ 1:=by
    by_cases hxS:x∈S
    . rw [Multiset.count_eq_one_of_mem S.nodup hxS]
    . rw [Multiset.count_eq_zero.2 hxS];omega
   omega
 . by_cases hS0:#S=0
   . rw [Finset.card_eq_zero.1 hS0,sum_empty] at hsum
     have:=hinj2 (mem_coe.2 h3) (mem_coe.2 h0) (by simpa using hsum)
     exact h2 this
   . have h6:#S=1:=by omega
     rcases Finset.card_eq_one.1 h6 with ⟨y,rfl⟩;rw [Finset.sum_singleton] at hsum;have h4:y∈B:=h1 (mem_singleton_self y);have h7:y∈A:=mem_of_mem_erase (hB▸h4);have h8:y≠0:=(ye.1 (hB▸h4)).1;have h:=zfp hv hinj2 h7 h0 h3 (by linear_combination -hsum);exact h8 (h.1.trans h.2.symm)
lemma zcx {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0)
 {x:K N} (hx:x∈B) {S:J (K N)} (h2:S⊆B) :
 (∑ z∈B,z) - 2*x≠∑ z∈S,z:=by
 intro hsum
 have h3:2*x = ∑ z∈B \ S,z:=by
  have h1:=sum_sdiff h2 (f:=fun z:K N=>z);linear_combination -hsum - h1
 exact qJ hv hinj2 h0 hB hx sdiff_subset h3
lemma zdp {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0) (hB4:4≤ #B)
 {x y:K N} (hx:x∈B) (hy:y∈B) :
 2*x≠(∑ z∈B,z) - 2*y:=by
 intro hsum;let P:Multiset (K N):=x ::ₘ x ::ₘ y ::ₘ y ::ₘ 0
 have h3:∀ z∈P,z∈B:=by
  intro z hz;simp only [P,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz;rcases hz with rfl | rfl | rfl | rfl <;> assumption
 have h2:2≤ P.count x:=by
  simp only [P,Multiset.count_cons_self];omega
 have h1:P.sum = ∑ z∈B,z:=by
  simp only [P,Multiset.sum_cons,Multiset.sum_zero,add_zero];linear_combination hsum
 exact jV hv h0 hB P h3 (by simp only [P,Multiset.card_cons,Multiset.card_zero];omega) h2 h1
lemma za4 {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0)
 {a b:K N} (ha:a∈B) (hb:b∈B) {S:J (K N)} (h1:S⊆B) (hS2:2≤ #S) :
 2*a+b≠∑ z∈S,z:=by
 intro hsum;let Q:=insert (0:K N) S;have h5:(0:K N)∉S:=fun h=>(ye.1 (hB▸h1 h)).1 rfl;have hQcard:#Q=#S+1:=ym h5
 have h7:Q⊆A:=by
  intro z hz;rcases yw.1 hz with rfl | hzS
  . exact h0
  . exact mem_of_mem_erase (hB▸h1 hzS)
 have h3 : ∑ z∈Q,z = ∑ z∈S,z:=by rw [sum_insert h5,zero_add]
 let P:Multiset (K N):=(a ::ₘ a ::ₘ b ::ₘ 0)+Multiset.replicate (#S - 2) 0
 have h8:∀ z∈P,z∈A:=by
  intro z hz;rcases Multiset.mem_add.1 hz with hz1 | hz2
  . simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz1;rcases hz1 with rfl | rfl | rfl
    . exact mem_of_mem_erase (hB▸ha)
    . exact mem_of_mem_erase (hB▸ha)
    . exact mem_of_mem_erase (hB▸hb)
  . rw [Multiset.eq_of_mem_replicate hz2];exact h0
 have h2:P.card=#Q:=by
  simp only [P,Multiset.card_add,Multiset.card_cons,Multiset.card_zero,Multiset.card_replicate];omega
 have h4:P.sum = ∑ z∈Q,z:=by
  simp only [P,Multiset.sum_add,Multiset.sum_cons,Multiset.sum_zero,add_zero,
   Multiset.sum_replicate,smul_zero,h3]
  linear_combination hsum
 have h9:=zj hv P h8 Q h7 h2 h4
 have h6:2≤ P.count a:=by
  simp only [P,Multiset.count_add,Multiset.count_cons_self];omega
 rw [h9] at h6
 have hle1:Q.val.count a≤ 1:=by
  by_cases haQ:a∈Q
  . rw [Multiset.count_eq_one_of_mem Q.nodup haQ]
  . rw [Multiset.count_eq_zero.2 haQ];omega
 omega
lemma zc6 {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0) (hB5:5≤ #B)
 {a b z:K N} (ha:a∈B) (hb:b∈B) (hz:z∈B) :
 2*a+b≠(∑ w∈B,w) - 2*z:=by
 intro hsum;let P:Multiset (K N):=a ::ₘ a ::ₘ b ::ₘ z ::ₘ z ::ₘ 0
 have h3:∀ w∈P,w∈B:=by
  intro w hw;simp only [P,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hw;rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
 have h2:2≤ P.count a:=by simp only [P,Multiset.count_cons_self];omega
 have h1:P.sum = ∑ w∈B,w:=by
  simp only [P,Multiset.sum_cons,Multiset.sum_zero,add_zero];linear_combination hsum
 exact jV hv h0 hB P h3
  (by simp only [P,Multiset.card_cons,Multiset.card_zero];omega) h2 h1
lemma zgn {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0) (hB6:6≤ #B)
 {a b c d:K N} (ha:a∈B) (hb:b∈B) (hc:c∈B) (hd:d∈B) :
 2*a+b≠(∑ w∈B,w) - (2*c+d):=by
 intro hsum;let P:Multiset (K N):=a ::ₘ a ::ₘ b ::ₘ c ::ₘ c ::ₘ d ::ₘ 0
 have h3:∀ w∈P,w∈B:=by
  intro w hw;simp only [P,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hw;rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
 have h2:2≤ P.count a:=by simp only [P,Multiset.count_cons_self];omega
 have h1:P.sum = ∑ w∈B,w:=by
  simp only [P,Multiset.sum_cons,Multiset.sum_zero,add_zero];linear_combination hsum
 exact jV hv h0 hB P h3
  (by simp only [P,Multiset.card_cons,Multiset.card_zero];omega) h2 h1
lemma za5 {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0)
 {a b:K N} (ha:a∈B) (hb:b∈B) (_hab:a≠b) :
 2*a+b≠a/\2*a+b≠b/\2*a+b≠2*a/\2*a+b≠2*b:=by
 have h3:a∈A:=mem_of_mem_erase (hB▸ha);have h5:b∈A:=mem_of_mem_erase (hB▸hb);have h4:a≠0:=(ye.1 (hB▸ha)).1;have h6:b≠0:=(ye.1 (hB▸hb)).1
 refine ⟨?_,?_,?_,?_⟩
 . intro h
   have h1:a+b=2*(0:K N):=by linear_combination h
   exact h4 (zfp hv hinj2 h3 h5 h0 h1).1
 . intro h
   have h2:2*a=2*(0:K N):=by linear_combination h
   exact h4 (hinj2 (mem_coe.2 h3) (mem_coe.2 h0) h2)
 . intro h;exact h6 (by linear_combination h)
 . intro h
   have h1:2*a=b:=by linear_combination h
   exact qJ hv hinj2 h0 hB ha (singleton_subset_iff.2 hb) (by simpa using h1)
lemma zb0 {α β γ : Type*} (g : α -> β) (f : γ -> β -> γ) :
 ∀ (L:W α) (init : γ),(L.map g).foldl f init=L.foldl (fun acc x=>f acc (g x)) init
 | [],_=>rfl
 | _::xs,_init=>zb0 g f xs _
lemma zdk {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N)
 {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (h0:(0:K N)∈A) {B:J (K N)} (hB:B=A.erase 0)
 (h6:4≤ #B) (h7:#B≤ 8)
 (L:W (K N)) (h4:L.Nodup) (h5:L.toFinset=B) :
 let rL:=L.map (fun x=>x.val%M)
 let acc0:=jm M rL
 let sB_mod:=(rL.foldl (· + ·) 0)%M
 let acc1:=rL.foldl (fun acc b =>
  let t1:=(2*b)%M
  let t2:=(sB_mod+2*M - (2*b)%M)%M
  jk (jk acc t1) t2) acc0
 let sB := ∑ z∈B,z
 let S_base:=(B.powerset.image fun S => ∑ z∈S,z) ∪
  (B.image fun x=>2*x)∪(B.image fun x=>sB - 2*x)
 sB_mod=sB.val%M /\
  jG M (fun c=>#(S_base.filter fun z=>z.val%M=c)) acc1:=by
 classical
 dsimp only
 have hBA:B⊆A:=by rw [hB];exact erase_subset 0 A
 have hlen:L.length=#B:=by rw [← h5,List.toFinset_card_of_nodup h4]
 have h14:L.sum = ∑ z∈B,z:=by
  rw [← h5,List.sum_toFinset _ h4]
  simp
 have h11:((L.map fun x=>x.val%M).foldl (· + ·) 0)%M=(∑ z∈B,z).val%M:=by
  rw [← h14,zds hN hM hd L]
 refine ⟨h11,?_⟩
 let sB := ∑ z∈B,z;let h8:=B.powerset.image (fun S => ∑ z∈S,z);let S_2:=B.image (fun x=>2*x);let h9:=B.image (fun x=>sB - 2*x)
 have h17:Disjoint h8 S_2:=by
  rw [yd];intro y hy1 hy2;rcases yf.1 hy1 with ⟨S,hS,rfl⟩;rcases yf.1 hy2 with ⟨x,hx,hEq⟩;exact qJ hv hinj2 h0 hB hx (mem_powerset.1 hS) hEq
 have h18:Disjoint h8 h9:=by
  rw [yd];intro y hy1 hy3;rcases yf.1 hy1 with ⟨S,hS,rfl⟩;rcases yf.1 hy3 with ⟨x,hx,hEq⟩;exact zcx hv hinj2 h0 hB hx (mem_powerset.1 hS) hEq
 have h19:Disjoint S_2 h9:=by
  rw [yd];intro y hy2 hy3;rcases yf.1 hy2 with ⟨x,hx,rfl⟩;rcases yf.1 hy3 with ⟨w,hw,hEq⟩;exact zdp hv h0 hB h6 hx hw hEq.symm
 have h10:∀ c,#(((h8∪S_2∪h9).filter fun z=>z.val%M=c)) =
  #(B.powerset.filter fun S=>(∑ z∈S,z).val%M=c) +
  #(B.filter fun x=>(2*x).val%M=c) +
  #(B.filter fun x=>(sB - 2*x).val%M=c):=by
  intro c
  have h20:Disjoint ((h8.filter fun z=>z.val%M=c)∪(S_2.filter fun z=>z.val%M=c))
   (h9.filter fun z=>z.val%M=c) :=
   Finset.disjoint_union_left.2 ⟨Finset.disjoint_filter_filter h18,Finset.disjoint_filter_filter h19⟩
  rw [filter_union,filter_union,
   yz h20,
   yz (Finset.disjoint_filter_filter h17)]
  have h1:#(h8.filter fun z=>z.val%M=c) =
   #(B.powerset.filter fun S=>(∑ z∈S,z).val%M=c):=by
   rw [filter_image]
   exact yA ((zc5 hv h0 hB).mono
    (coe_subset.2 (yK _ _)))
  have h2:#(S_2.filter fun z=>z.val%M=c) =
   #(B.filter fun x=>(2*x).val%M=c):=by
   rw [filter_image]
   exact yA (hinj2.mono (coe_subset.2
    ((yK _ _).trans hBA)))
  have h3:#(h9.filter fun z=>z.val%M=c) =
   #(B.filter fun x=>(sB - 2*x).val%M=c):=by
   rw [filter_image]
   refine yA fun x hx y hy hxy => ?_
   have h21:2*x=2*y:=by linear_combination -hxy
   exact hinj2 (mem_coe.2 (hBA (ya.1 (mem_coe.1 hx)).1))
    (mem_coe.2 (hBA (ya.1 (mem_coe.1 hy)).1)) h21
  rw [h1,h2,h3]
 have hp0:=jT hN hM hd L h4 (by omega);rw [h5] at hp0;let f0:=fun c=>#(B.powerset.filter fun S=>(∑ z∈S,z).val%M=c);let g1:K N -> ℕ := fun x=>(2*x).val%M;let g2:K N -> ℕ := fun x=>(sB - 2*x).val%M
 have h15:∀ c< M,f0 c+#((∅∪L.toFinset).filter fun x=>g1 x=c) +
  #((∅∪L.toFinset).filter fun x=>g2 x=c)< 512:=by
  intro c _
  have h1:f0 c≤ 2 ^ #B:=by
   calc f0 c≤ #B.powerset:=yD _ _
    _ = 2 ^ #B:=Finset.card_powerset B
  have h2:#((∅∪L.toFinset).filter fun x=>g1 x=c)≤ #B:=by
   rw [empty_union,h5];exact yD _ _
  have h3:#((∅∪L.toFinset).filter fun x=>g2 x=c)≤ #B:=by
   rw [empty_union,h5];exact yD _ _
  have hpow:2 ^ #B≤ 2 ^ 8:=Nat.pow_le_pow_right (by omega) h7;omega
 have hp1:=zbf hM g1 g2 (fun x=>mod_lt _ hM) (fun x=>mod_lt _ hM)
  L ∅ f0 (jm M (L.map fun x=>x.val%M)) h4 (by simp) h15 (by simpa using hp0)
 rw [empty_union,h5] at hp1
 have h13:(L.map fun x=>x.val%M).foldl (fun acc b =>
  let t1:=(2*b)%M;let t2:=(((L.map fun x=>x.val%M).foldl (· + ·) 0)%M+2*M - (2*b)%M)%M
  jk (jk acc t1) t2) (jm M (L.map fun x=>x.val%M)) =
  L.foldl (fun acc x=>jk (jk acc (g1 x)) (g2 x))
   (jm M (L.map fun x=>x.val%M)):=by
  rw [zb0]
  have hfn:(fun (acc:ℕ) (x:K N) =>
   jk (jk acc ((2*(x.val%M))%M))
    ((((L.map fun y=>y.val%M).foldl (· + ·) 0)%M+2*M - (2*(x.val%M))%M)%M)) =
   (fun acc x=>jk (jk acc (g1 x)) (g2 x)):=by
   funext acc x
   have h12:(2*(x.val%M))%M=g1 x:=(qj hN hM hd x).symm
   have h16:(((L.map fun y=>y.val%M).foldl (· + ·) 0)%M+2*M - (2*(x.val%M))%M)%M=g2 x:=by
    rw [h11,h12];dsimp only [g1,g2];rw [zl hN hM hd sB (2*x)];have hlt:(2*x).val%M< M:=mod_lt _ hM
    have heq:sB.val%M+2*M - (2*x).val%M=(sB.val%M+M - (2*x).val%M)+M:=by omega
    rw [heq,add_mod_right]
   rw [h16,h12]
  rw [hfn]
 rw [h13]
 have hfun:(fun c=>#((h8∪S_2∪h9).filter fun z=>z.val%M=c)) =
  (fun c=>f0 c+#(B.filter fun x=>g1 x=c)+#(B.filter fun x=>g2 x=c)):=by
  funext c;exact h10 c
 rw [hfun];exact hp1
lemma zgi {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N)
 (L:W (K N)) (sB:K N) {i:ℕ} (_hi:i< L.length)
 {c:ℕ} (hc:c< M) :
 let xi:=L.getD i 0
 let x:=xi.val%M
 let twoX:=(2*x)%M
 let cr:=(sB.val%M+M - c)%M
 let rL:=L.map (fun z=>z.val%M)
 ∀ (k:ℕ),k≤ L.length->∀ (a1 a2 a3 a4:ℕ),
  zaw M i x twoX c cr rL k a1 a2 a3 a4 =
   (a1+#(((Finset.range k).filter (·≠i)).filter fun j=>(2*xi+L.getD j 0).val%M=c),
    a2+#(((Finset.range k).filter (·≠i)).filter fun j=>(2*L.getD j 0+xi).val%M=c),
    a3+#(((Finset.range k).filter (·≠i)).filter fun j=>(sB - (2*xi+L.getD j 0)).val%M=c),
    a4+#(((Finset.range k).filter (·≠i)).filter fun j=>(sB - (2*L.getD j 0+xi)).val%M=c)):=by
 intro xi x twoX cr rL k
 induction k with
 | zero=>intro _ a1 a2 a3 a4;simp [zaw]
 | succ k' ih =>
  intro hk a1 a2 a3 a4;unfold zaw
  have h4:(Finset.range (k'+1)).filter (·≠i) =
   if k'=i then (Finset.range k').filter (·≠i)
   else insert k' ((Finset.range k').filter (·≠i)):=by
   ext j;simp only [ya,mem_range];split_ifs with hki
   . simp only [ya,mem_range];omega
   . simp only [yw,ya,mem_range];omega
  by_cases hki:k'=i
  . rw [h4,yp hki];subst hki;have h9:Nat.beq k' k'=true:=jb.2 rfl;rw [h9,yp rfl];exact ih (by omega) a1 a2 a3 a4
  . have hne:Nat.beq k' i=false:=by cases hb:Nat.beq k' i with | false=>rfl | true=>exact (hki (jb.1 hb)).elim
    rw [hne,yq (by decide)];simp only [zg];rw [h4,yq hki]
    have hk'_not:k'∉(Finset.range k').filter (·≠i):=by simp
    have h6:rL.getD k' 0=(L.getD k' 0).val%M:=by
     simp only [rL,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem (by omega:k'< L.length),Option.map_some,Option.getD_some]
    have h7:(twoX+rL.getD k' 0)%M=(2*xi+L.getD k' 0).val%M:=by
     rw [h6,zf hN hM hd,qj hN hM hd]
    have h8:(2*rL.getD k' 0+x)%M=(2*L.getD k' 0+xi).val%M:=by
     rw [h6,zf hN hM hd,qj hN hM hd];dsimp only [x];rw [Nat.mod_add_mod]
    have h2:∀ z:K N,z.val%M=cr↔(sB - z).val%M=c:=by
     intro z;let _:NeZero M:=⟨by omega⟩;rw [zl hN hM hd sB z];dsimp only [cr];have h10:z.val%M< M:=mod_lt _ hM;have hlts:sB.val%M< M:=mod_lt _ hM;constructor
     . intro hz;rw [hz]
       have h3:((sB.val%M+M - (sB.val%M+M - c)%M:ℕ):K M)=(c:K M):=by
        have h11:(sB.val%M+M - c)%M≤ sB.val%M+M:=by
         have:=mod_lt (sB.val%M+M - c) hM;omega
        rw [cast_sub h11,ZMod.natCast_mod,cast_sub (by omega:c≤ sB.val%M+M)];ring
       have h5:=(yY _ _ M).1 h3;rwa [yu hc] at h5
     . intro hsz
       have h3:((z.val%M:ℕ):K M)=((sB.val%M+M - c:ℕ):K M):=by
        have h1:((sB.val%M+M - z.val%M:ℕ):K M)=(c:K M):=by
         rw [yY,hsz,yu hc]
        rw [cast_sub (by omega:z.val%M≤ sB.val%M+M)] at h1;rw [cast_sub (by omega:c≤ sB.val%M+M)];linear_combination -h1
       have h5:=(yY _ _ M).1 h3;rwa [yu h10] at h5
    have h0:∀ (P:ℕ -> Prop) [DecidablePred P],
     #((insert k' ((Finset.range k').filter (·≠i))).filter P) =
      #(((Finset.range k').filter (·≠i)).filter P)+if P k' then 1 else 0:=by
     intro P _;rw [yv]
     split_ifs with hP
     . rw [ym (by simp [hk'_not])]
     . rw [add_zero]
    rw [ih (by omega)];have hv1':Nat.mod (Nat.add twoX (rL.getD k' 0)) M=(2*xi+L.getD k' 0).val%M:=h7;have hv2':Nat.mod (Nat.add (Nat.mul 2 (rL.getD k' 0)) x) M=(2*L.getD k' 0+xi).val%M:=h8;simp only [hv1',hv2',Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩
    . rw [h0];simp only [Nat.beq_eq,qQ];split_ifs <;> omega
    . rw [h0];simp only [Nat.beq_eq,qQ];split_ifs <;> omega
    . rw [h0];simp only [Nat.beq_eq,qQ,h2];split_ifs <;> omega
    . rw [h0];simp only [Nat.beq_eq,qQ,h2];split_ifs <;> omega
lemma zf8 {N M R cap c:ℕ} [NeZero N] (hN:0< N) (hM:0< M) (hd:M∣N)
 (hR:0< R) (h4:R∣N)
 (h5:#(Finset.univ.filter fun z:K N=>z.val%M=c/\z.val%R=0)≤ cap)
 (hcM:c< M) {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (h0:(0:K N)∈A) (h8:∀ x∈A,R∣x.val)
 {B:J (K N)} (hB:B=A.erase 0)
 (hB6:6≤ #B) (L:W (K N)) (h6:L.Nodup) (h9:L.toFinset=B)
 (h7 :
  let sB := ∑ z∈B,z
  let S_base:=(B.powerset.image fun S => ∑ z∈S,z) ∪
   (B.image fun x=>2*x)∪(B.image fun x=>sB - 2*x)
  zax M cap (sB.val%M) c ((sB.val%M+M - c)%M)
   (#(S_base.filter fun z=>z.val%M=c))
   ((if c==0 then 1 else 0)+#(B.filter fun x=>x.val%M=c) +
    #(B.filter fun x=>(2*x).val%M=c))
   ((if c==sB.val%M then 1 else 0)+#(B.filter fun x=>(sB - x).val%M=c) +
    #(B.filter fun x=>(sB - 2*x).val%M=c))
   L.length (L.map fun x=>x.val%M) L.length 0 0=true):False:=by
 classical
 have hBA:B⊆A:=by rw [hB];exact erase_subset 0 A
 let rL:=L.map (fun x=>x.val%M);let sB := ∑ z∈B,z;let h44:=B.powerset.image (fun S => ∑ z∈S,z);let S_2:=B.image (fun x=>2*x);let h52:=B.image (fun x=>sB - 2*x);let S_base:=h44∪S_2∪h52;dsimp only at h7;let h13:=((B.offDiag.image fun p=>2*p.1+p.2).filter fun z=>z.val%M=c) \ S_base;let h14:=((B.offDiag.image fun p=>sB - (2*p.1+p.2)).filter fun z=>z.val%M=c) \ S_base
 have h35:Disjoint h13 h14:=by
  rw [yd];intro z hzF hzR;have h1:=(ya.1 (yy.1 hzF).1).1;have h2:=(ya.1 (yy.1 hzR).1).1;rcases yf.1 h1 with ⟨⟨a,b⟩,hab,rfl⟩;rcases yf.1 h2 with ⟨⟨u,v⟩,huv,hEq⟩
  exact zgn hv h0 hB hB6
   (yM.1 hab).1 (yM.1 hab).2.1
   (yM.1 huv).1 (yM.1 huv).2.1 hEq.symm
 have h27:∀ S:J (K N),S⊆B->R∣(∑ z∈S,z).val:=by
  intro S hSB
  induction S using Finset.induction_on with
  | empty=>simp
  | insert x S' hx ih =>
   rw [sum_insert hx];have hxR:x.val%R=0:=mod_eq_zero_of_dvd (h8 x (hBA (hSB (by simp))))
   have hS'R:(∑ z∈S',z).val%R=0 :=
    mod_eq_zero_of_dvd (ih (fun z hz=>hSB (mem_insert_of_mem hz)))
   exact yl (by rw [zf hN hR h4,hxR,hS'R];simp)
 have h18:∀ x∈B,R∣(2*x).val:=fun x hx=>by
  have hxR:x.val%R=0:=mod_eq_zero_of_dvd (h8 x (hBA hx));exact yl (by rw [qj hN hR h4,hxR];simp)
 have h36:sB.val%R=0:=mod_eq_zero_of_dvd (h27 B (Finset.Subset.refl _))
 have htotal_le:#(S_base.filter fun z=>z.val%M=c)+#h13+#h14≤ cap:=by
  have h45:S_base.filter (fun z=>z.val%M=c) ⊆
   Finset.univ.filter (fun z=>z.val%M=c/\z.val%R=0):=by
   intro z hz;rcases ya.1 hz with ⟨hzS,hzc⟩
   refine ya.2 ⟨yL _,hzc,?_⟩
   rcases yx.1 hzS with hz12 | hz3
   . rcases yx.1 hz12 with hz1 | hz2
     . rcases yf.1 hz1 with ⟨S,hS,rfl⟩;exact mod_eq_zero_of_dvd (h27 S (mem_powerset.1 hS))
     . rcases yf.1 hz2 with ⟨x,hx,rfl⟩;exact mod_eq_zero_of_dvd (h18 x hx)
   . rcases yf.1 hz3 with ⟨x,hx,rfl⟩;rw [zl hN hR h4,h36,mod_eq_zero_of_dvd (h18 x hx)];simp
  have h46:h13⊆Finset.univ.filter (fun z=>z.val%M=c/\z.val%R=0):=by
   intro z hz;rcases ya.1 (yy.1 hz).1 with ⟨hzI,hzc⟩;rcases yf.1 hzI with ⟨⟨a,b⟩,hab,rfl⟩
   refine ya.2 ⟨yL _,hzc,?_⟩
   have haR:=mod_eq_zero_of_dvd (h18 a (yM.1 hab).1);have hbR:=mod_eq_zero_of_dvd (h8 b (hBA (yM.1 hab).2.1));rw [zf hN hR h4,haR,hbR];simp
  have h47:h14⊆Finset.univ.filter (fun z=>z.val%M=c/\z.val%R=0):=by
   intro z hz;rcases ya.1 (yy.1 hz).1 with ⟨hzI,hzc⟩;rcases yf.1 hzI with ⟨⟨a,b⟩,hab,rfl⟩
   refine ya.2 ⟨yL _,hzc,?_⟩
   have haR:=mod_eq_zero_of_dvd (h18 a (yM.1 hab).1);have hbR:=mod_eq_zero_of_dvd (h8 b (hBA (yM.1 hab).2.1))
   have h53:(2*a+b).val%R=0:=by rw [zf hN hR h4,haR,hbR];simp
   rw [zl hN hR h4,h36,h53];simp
  have h37:Disjoint (S_base.filter fun z=>z.val%M=c) h13:=by
   rw [yd];intro z hz1 hz2;exact (yy.1 hz2).2 (ya.1 hz1).1
  have h38:Disjoint (S_base.filter fun z=>z.val%M=c) h14:=by
   rw [yd];intro z hz1 hz2;exact (yy.1 hz2).2 (ya.1 hz1).1
  have h32:#((S_base.filter fun z=>z.val%M=c)∪h13∪h14) =
   #(S_base.filter fun z=>z.val%M=c)+#h13+#h14:=by
   rw [yz (Finset.disjoint_union_left.2 ⟨h38,h35⟩),
    yz h37]
  have hle:=yC (union_subset (union_subset h45 h46) h47);rw [h32] at hle;exact le_trans hle h5
 have h28:∀ k≤ L.length,∀ bf br,bf≤ #h13->br≤ #h14 ->
  zax M cap (sB.val%M) c ((sB.val%M+M - c)%M)
   (#(S_base.filter fun z=>z.val%M=c))
   ((if c==0 then 1 else 0)+#(B.filter fun x=>x.val%M=c) +
    #(B.filter fun x=>(2*x).val%M=c))
   ((if c==sB.val%M then 1 else 0)+#(B.filter fun x=>(sB - x).val%M=c) +
    #(B.filter fun x=>(sB - 2*x).val%M=c))
   L.length rL k bf br=true ->
  #(S_base.filter fun z=>z.val%M=c)+#h13+#h14>cap:=by
  intro k
  induction k with
  | zero =>
   intro _ bf br hbf hbr h;unfold zax at h;rw [blt_eq] at h;change cap< #(S_base.filter fun z=>z.val%M=c)+bf+br at h;omega
  | succ i' ih =>
   intro hi' bf br hbf hbr h;unfold zax at h;simp only [zg,zE,qQ,zfr,zbe,zcw] at h
   have hiL:i'< L.length:=by omega
   let xi:=L.getD i' 0
   have h30:xi∈L:=by
    dsimp only [xi];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hiL,Option.getD_some];exact yS hiL
   have h16:xi∈B:=by rw [← h9];exact yc.2 h30
   have h39:rL.getD i' 0=xi.val%M:=by
    dsimp only [rL,xi]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
     List.getElem?_eq_getElem hiL,Option.map_some,Option.getD_some]
   rw [h39] at h;have hJ:=zgi hN hM hd L sB hiL hcM L.length (le_refl _) 0 0 0 0;change zaw M i' (xi.val%M) (2*(xi.val%M)%M) c ((sB.val%M+M - c)%M) rL L.length 0 0 0 0=_ at hJ;rw [hJ] at h;simp only [zero_add] at h
   have h19:∀ (P:K N->Prop) [DecidablePred P],
    #(((Finset.range L.length).filter (·≠i')).filter fun j=>P (L.getD j 0)) =
     #((B.erase xi).filter P):=by
    intro P _
    refine card_bij (fun j _=>L.getD j 0) ?_ ?_ ?_
    . intro j hj;rcases ya.1 hj with ⟨hj1,hP⟩;rcases ya.1 hj1 with ⟨hjL,hne⟩;have h29:j< L.length:=mem_range.1 hjL
      have h24:L.getD j 0=L[j]:=by
       simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h29,Option.getD_some]
      have h48:xi=L[i']:=by
       simp only [xi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hiL,Option.getD_some]
      rw [ya,ye]
      refine ⟨⟨?_,by rw [← h9,h24];exact yc.2 (yS h29)⟩,hP⟩
      rw [h24,h48];exact fun heq=>hne ((List.Nodup.getElem_inj_iff h6).1 heq)
    . intro j1 hj1 j2 hj2 heq;have h49:j1< L.length:=mem_range.1 (ya.1 (ya.1 hj1).1).1;have h50:j2< L.length:=mem_range.1 (ya.1 (ya.1 hj2).1).1
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h49,
       List.getElem?_eq_getElem h50,Option.getD_some] at heq
      exact (List.Nodup.getElem_inj_iff h6).1 heq
    . intro y hy;rcases ya.1 hy with ⟨hyE,hPy⟩;rcases ye.1 hyE with ⟨hyne,hyB⟩;have hyL:y∈L:=yc.1 (h9.symm▸hyB);obtain ⟨j,h29,rfl⟩:=List.getElem_of_mem hyL
      have h24:L.getD j 0=L[j]:=by
       simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h29,Option.getD_some]
      refine ⟨j,?_,h24⟩
      rw [ya,ya,mem_range]
      refine ⟨⟨h29,fun hji=>hyne (by
       simp only [xi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hiL,Option.getD_some,hji])⟩,
       by rwa [h24]⟩
   let h25:=(({(0:K N)}∪(B.erase xi)∪(B.erase xi).image (fun z=>2*z))).filter
    (fun z=>z.val%M=c)
   let h26:=(({sB}∪(B.erase xi).image (fun z=>sB - z) ∪
    (B.erase xi).image (fun z=>sB - 2*z))).filter (fun z=>z.val%M=c)
   let h10:=((if c==0 then 1 else 0)+#(B.filter fun x=>x.val%M=c) +
    #(B.filter fun x=>(2*x).val%M=c)) -
    (if xi.val%M==c then 1 else 0) - (if (2*(xi.val%M))%M==c then 1 else 0)
   let h11:=((if c==sB.val%M then 1 else 0)+#(B.filter fun x=>(sB - x).val%M=c) +
    #(B.filter fun x=>(sB - 2*x).val%M=c)) -
    (if (sB.val%M+M - xi.val%M)%M==c then 1 else 0) -
    (if (sB.val%M+M - (2*(xi.val%M))%M)%M==c then 1 else 0)
   have h15:∀ (f:K N -> ℕ),
    #((B.erase xi).filter fun z=>f z=c) =
     #(B.filter fun z=>f z=c) - (if f xi=c then 1 else 0):=by
    intro f;have h1:B=insert xi (B.erase xi):=(insert_erase h16).symm
    nth_rw 2 [h1]
    rw [yv]
    by_cases hfx:f xi=c
    . rw [yp hfx,yp hfx,ym (by simp)];omega
    . rw [yq hfx,yq hfx];omega
   have hBadF_le:#h25≤ h10:=by
    have h31:#(Finset.filter (fun z:K N=>z.val%M=c) {0})≤ if c==0 then 1 else 0:=by
     by_cases hc0:c=0
     . subst hc0
       simp only [filter_singleton,ZMod.val_zero,zero_mod,yk,
        card_singleton,beq_self_eq_true,le_refl]
     . simp only [filter_singleton,ZMod.val_zero,zero_mod,
        yq (Ne.symm hc0),card_empty,zero_le]
    have h54:#((B.erase xi).filter fun z=>z.val%M=c) =
     #(B.filter fun z=>z.val%M=c) - (if xi.val%M=c then 1 else 0) :=
     h15 (fun z=>z.val%M)
    have h55:#(((B.erase xi).image fun z=>2*z).filter fun z=>z.val%M=c) ≤
     #(B.filter fun z=>(2*z).val%M=c) - (if (2*xi).val%M=c then 1 else 0):=by
     rw [filter_image,← h15 (fun z=>(2*z).val%M)];exact card_image_le
    have hu:#h25≤ #(Finset.filter (fun z:K N=>z.val%M=c) {0}) +
     #((B.erase xi).filter fun z=>z.val%M=c) +
     #(((B.erase xi).image fun z=>2*z).filter fun z=>z.val%M=c):=by
     dsimp only [h25];rw [filter_union,filter_union];exact le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _)
    have h56:(2*(xi.val%M))%M=(2*xi).val%M:=(qj hN hM hd xi).symm;dsimp only [h10];rw [h56];simp only [beq_iff_eq] at h31 ⊢
    have h57:(if xi.val%M=c then 1 else 0)≤ #(B.filter fun z=>z.val%M=c):=by
     split_ifs with hx
     . exact card_pos.2 ⟨xi,ya.2 ⟨h16,hx⟩⟩
     . omega
    have h58:(if (2*xi).val%M=c then 1 else 0)≤ #(B.filter fun z=>(2*z).val%M=c):=by
     split_ifs with hx
     . exact card_pos.2 ⟨xi,ya.2 ⟨h16,hx⟩⟩
     . omega
    omega
   have hBadR_le:#h26≤ h11:=by
    have h31:#(Finset.filter (fun z:K N=>z.val%M=c) {sB})≤ if c==sB.val%M then 1 else 0:=by
     by_cases hcs:c=sB.val%M
     . subst hcs;simp only [filter_singleton,yk,card_singleton,beq_self_eq_true,le_refl]
     . simp only [filter_singleton,yq (Ne.symm hcs),card_empty,zero_le]
    have h54:#(((B.erase xi).image fun z=>sB - z).filter fun z=>z.val%M=c) ≤
     #(B.filter fun z=>(sB - z).val%M=c) - (if (sB - xi).val%M=c then 1 else 0):=by
     rw [filter_image,← h15 (fun z=>(sB - z).val%M)];exact card_image_le
    have h55:#(((B.erase xi).image fun z=>sB - 2*z).filter fun z=>z.val%M=c) ≤
     #(B.filter fun z=>(sB - 2*z).val%M=c) - (if (sB - 2*xi).val%M=c then 1 else 0):=by
     rw [filter_image,← h15 (fun z=>(sB - 2*z).val%M)];exact card_image_le
    have hu:#h26≤ #(Finset.filter (fun z:K N=>z.val%M=c) {sB}) +
     #(((B.erase xi).image fun z=>sB - z).filter fun z=>z.val%M=c) +
     #(((B.erase xi).image fun z=>sB - 2*z).filter fun z=>z.val%M=c):=by
     dsimp only [h26];rw [filter_union,filter_union];exact le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _)
    have hrx:(sB.val%M+M - xi.val%M)%M=(sB - xi).val%M:=(zl hN hM hd sB xi).symm
    have h59:(sB.val%M+M - (2*(xi.val%M))%M)%M=(sB - 2*xi).val%M:=by
     rw [← qj hN hM hd xi,zl hN hM hd sB (2*xi)]
    dsimp only [h11];rw [hrx,h59];simp only [beq_iff_eq] at h31 ⊢
    have h57:(if (sB - xi).val%M=c then 1 else 0)≤ #(B.filter fun z=>(sB - z).val%M=c):=by
     split_ifs with hx
     . exact card_pos.2 ⟨xi,ya.2 ⟨h16,hx⟩⟩
     . omega
    have h58:(if (sB - 2*xi).val%M=c then 1 else 0)≤ #(B.filter fun z=>(sB - 2*z).val%M=c):=by
     split_ifs with hx
     . exact card_pos.2 ⟨xi,ya.2 ⟨h16,hx⟩⟩
     . omega
    omega
   have h20:∀ a b:K N,a∈B->b∈B->a≠b->(a=xi\/b=xi) ->
    2*a+b∈S_base->(2*a+b).val%M=c->2*a+b∈h25:=by
    intro a b ha hb hab hxi_eq hmem hmod;have hne:=za5 hv hinj2 h0 hB ha hb hab;rw [ya]
    refine ⟨?_,hmod⟩
    rcases yx.1 hmem with h12 | h3
    . rcases yx.1 h12 with h1 | h2
      . rcases yf.1 h1 with ⟨S,hSp,hSsum⟩;have hSB:S⊆B:=mem_powerset.1 hSp
        by_cases hS2:2≤ #S
        . exact (za4 hv h0 hB ha hb hSB hS2 hSsum.symm).elim
        . by_cases hS0:#S=0
          . rw [Finset.card_eq_zero.1 hS0,sum_empty] at hSsum;rw [← hSsum];exact mem_union_left _ (mem_union_left _ (mem_singleton_self 0))
          . rcases Finset.card_eq_one.1 (by omega:#S=1) with ⟨z,rfl⟩;rw [Finset.sum_singleton] at hSsum;have hzB:z∈B:=hSB (mem_singleton_self z)
            have h22:z≠xi:=by
             intro hzx;subst hzx;rcases hxi_eq with rfl | rfl
             . exact hne.1 hSsum.symm
             . exact hne.2.1 hSsum.symm
            rw [← hSsum];exact mem_union_left _ (mem_union_right _ (ye.2 ⟨h22,hzB⟩))
      . rcases yf.1 h2 with ⟨z,hzB,hzsum⟩
        have h22:z≠xi:=by
         intro hzx;subst hzx;rcases hxi_eq with rfl | rfl
         . exact hne.2.2.1 hzsum.symm
         . exact hne.2.2.2 hzsum.symm
        rw [← hzsum];exact mem_union_right _ (mem_image_of_mem _ (ye.2 ⟨h22,hzB⟩))
    . rcases yf.1 h3 with ⟨z,hzB,hzsum⟩;exact (zc6 hv h0 hB (by omega) ha hb hzB hzsum.symm).elim
   have h21:∀ a b:K N,a∈B->b∈B->a≠b->(a=xi\/b=xi) ->
    sB - (2*a+b)∈S_base->(sB - (2*a+b)).val%M=c->sB - (2*a+b)∈h26:=by
    intro a b ha hb hab hxi_eq hmem hmod;have hne:=za5 hv hinj2 h0 hB ha hb hab;rw [ya]
    refine ⟨?_,hmod⟩
    rcases yx.1 hmem with h12 | h3
    . rcases yx.1 h12 with h1 | h2
      . rcases yf.1 h1 with ⟨S,hSp,hSsum⟩;have hSB:S⊆B:=mem_powerset.1 hSp
        have h17:2*a+b = ∑ z∈B \ S,z:=by
         have h51:=sum_sdiff hSB (f:=fun z:K N=>z);linear_combination hSsum - h51
        by_cases hC2:2≤ #(B \ S)
        . exact (za4 hv h0 hB ha hb sdiff_subset hC2 h17).elim
        . by_cases hC0:#(B \ S)=0
          . rw [Finset.card_eq_zero.1 hC0,sum_empty] at h17
            have hEq:sB - (2*a+b)=sB:=by linear_combination -h17
            rw [hEq];exact mem_union_left _ (mem_union_left _ (mem_singleton_self sB))
          . rcases Finset.card_eq_one.1 (by omega:#(B \ S)=1) with ⟨z,hzEq⟩;rw [hzEq,Finset.sum_singleton] at h17;have hzB:z∈B:=sdiff_subset (hzEq▸mem_singleton_self z)
            have h22:z≠xi:=by
             intro hzx;subst hzx;rcases hxi_eq with rfl | rfl
             . exact hne.1 h17
             . exact hne.2.1 h17
            have hEq:sB - (2*a+b)=sB - z:=by rw [h17]
            rw [hEq]
            exact mem_union_left _ (mem_union_right _
             (mem_image_of_mem _ (ye.2 ⟨h22,hzB⟩)))
      . rcases yf.1 h2 with ⟨z,hzB,hzsum⟩;exact (zc6 hv h0 hB (by omega) ha hb hzB (by linear_combination hzsum)).elim
    . rcases yf.1 h3 with ⟨z,hzB,hzsum⟩
      have h40:2*a+b=2*z:=by linear_combination hzsum
      have h22:z≠xi:=by
       intro hzx;subst hzx;rcases hxi_eq with rfl | rfl
       . exact hne.2.2.1 h40
       . exact hne.2.2.2 h40
      rw [← hzsum];exact mem_union_right _ (mem_image_of_mem _ (ye.2 ⟨h22,hzB⟩))
   have h41:#((B.erase xi).filter fun y=>(2*xi+y).val%M=c) - h10≤ #h13:=by
    let F1:=((B.erase xi).filter fun y=>(2*xi+y).val%M=c).image (fun y=>2*xi+y)
    have hF1_card:#F1=#((B.erase xi).filter fun y=>(2*xi+y).val%M=c) :=
     card_image_of_injective _ (fun y1 y2 hEq=>add_left_cancel hEq)
    have h23:F1⊆h13∪h25:=by
     intro z hz;rcases yf.1 hz with ⟨y,hy,rfl⟩;rcases ya.1 hy with ⟨hyE,hmod⟩;rcases ye.1 hyE with ⟨hyne,hyB⟩
     by_cases hS:2*xi+y∈S_base
     . exact mem_union_right _ (h20 xi y h16 hyB hyne.symm (inl rfl) hS hmod)
     . exact mem_union_left _ (yy.2 ⟨ya.2
        ⟨yf.2 ⟨(xi,y),yM.2 ⟨h16,hyB,hyne.symm⟩,rfl⟩,hmod⟩,hS⟩)
    have hle:=le_trans (yC h23) (card_union_le _ _);omega
   have h33:#((B.erase xi).filter fun y=>(2*y+xi).val%M=c) - h10≤ #h13:=by
    let F1p:=((B.erase xi).filter fun y=>(2*y+xi).val%M=c).image (fun y=>2*y+xi)
    have hF1p_card:#F1p=#((B.erase xi).filter fun y=>(2*y+xi).val%M=c):=by
     refine yA fun y1 hy1 y2 hy2 hEq => ?_
     have h2:2*y1=2*y2:=add_right_cancel hEq
     exact hinj2 (mem_coe.2 (hBA (mem_of_mem_erase (ya.1 (mem_coe.1 hy1)).1)))
      (mem_coe.2 (hBA (mem_of_mem_erase (ya.1 (mem_coe.1 hy2)).1))) h2
    have h23:F1p⊆h13∪h25:=by
     intro z hz;rcases yf.1 hz with ⟨y,hy,rfl⟩;rcases ya.1 hy with ⟨hyE,hmod⟩;rcases ye.1 hyE with ⟨hyne,hyB⟩
     by_cases hS:2*y+xi∈S_base
     . exact mem_union_right _ (h20 y xi hyB h16 hyne (inr rfl) hS hmod)
     . exact mem_union_left _ (yy.2 ⟨ya.2
        ⟨yf.2 ⟨(y,xi),yM.2 ⟨hyB,h16,hyne⟩,rfl⟩,hmod⟩,hS⟩)
    have hle:=le_trans (yC h23) (card_union_le _ _);omega
   have h42:#((B.erase xi).filter fun y=>(sB - (2*xi+y)).val%M=c) - h11≤ #h14:=by
    let R1:=((B.erase xi).filter fun y=>(sB - (2*xi+y)).val%M=c).image (fun y=>sB - (2*xi+y))
    have hR1_card:#R1=#((B.erase xi).filter fun y=>(sB - (2*xi+y)).val%M=c) :=
     card_image_of_injective _ (fun y1 y2 hEq=>by linear_combination -hEq)
    have h23:R1⊆h14∪h26:=by
     intro z hz;rcases yf.1 hz with ⟨y,hy,rfl⟩;rcases ya.1 hy with ⟨hyE,hmod⟩;rcases ye.1 hyE with ⟨hyne,hyB⟩
     by_cases hS:sB - (2*xi+y)∈S_base
     . exact mem_union_right _ (h21 xi y h16 hyB hyne.symm (inl rfl) hS hmod)
     . exact mem_union_left _ (yy.2 ⟨ya.2
        ⟨yf.2 ⟨(xi,y),yM.2 ⟨h16,hyB,hyne.symm⟩,rfl⟩,hmod⟩,hS⟩)
    have hle:=le_trans (yC h23) (card_union_le _ _);omega
   have h34:#((B.erase xi).filter fun y=>(sB - (2*y+xi)).val%M=c) - h11≤ #h14:=by
    let R1p:=((B.erase xi).filter fun y=>(sB - (2*y+xi)).val%M=c).image (fun y=>sB - (2*y+xi))
    have hR1p_card:#R1p=#((B.erase xi).filter fun y=>(sB - (2*y+xi)).val%M=c):=by
     refine yA fun y1 hy1 y2 hy2 hEq => ?_
     have h2:2*y1=2*y2:=by linear_combination -hEq
     exact hinj2 (mem_coe.2 (hBA (mem_of_mem_erase (ya.1 (mem_coe.1 hy1)).1)))
      (mem_coe.2 (hBA (mem_of_mem_erase (ya.1 (mem_coe.1 hy2)).1))) h2
    have h23:R1p⊆h14∪h26:=by
     intro z hz;rcases yf.1 hz with ⟨y,hy,rfl⟩;rcases ya.1 hy with ⟨hyE,hmod⟩;rcases ye.1 hyE with ⟨hyne,hyB⟩
     by_cases hS:sB - (2*y+xi)∈S_base
     . exact mem_union_right _ (h21 y xi hyB h16 hyne (inr rfl) hS hmod)
     . exact mem_union_left _ (yy.2 ⟨ya.2
        ⟨yf.2 ⟨(y,xi),yM.2 ⟨hyB,h16,hyne⟩,rfl⟩,hmod⟩,hS⟩)
    have hle:=le_trans (yC h23) (card_union_le _ _);omega
   rw [h19 (fun y=>(2*xi+y).val%M=c),
    h19 (fun y=>(2*y+xi).val%M=c),
    h19 (fun y=>(sB - (2*xi+y)).val%M=c),
    h19 (fun y=>(sB - (2*y+xi)).val%M=c)] at h
   have hbf'_le:max bf (max (#((B.erase xi).filter fun y=>(2*xi+y).val%M=c) - h10)
    (#((B.erase xi).filter fun y=>(2*y+xi).val%M=c) - h10))≤ #h13 :=
    max_le hbf (max_le h41 h33)
   have hbr'_le:max br (max (#((B.erase xi).filter fun y=>(sB - (2*xi+y)).val%M=c) - h11)
    (#((B.erase xi).filter fun y=>(sB - (2*y+xi)).val%M=c) - h11))≤ #h14 :=
    max_le hbr (max_le h42 h34)
   by_cases hnow:#(S_base.filter fun z=>z.val%M=c) +
    max bf (max (#((B.erase xi).filter fun y=>(2*xi+y).val%M=c) - h10)
     (#((B.erase xi).filter fun y=>(2*y+xi).val%M=c) - h10)) +
    max br (max (#((B.erase xi).filter fun y=>(sB - (2*xi+y)).val%M=c) - h11)
     (#((B.erase xi).filter fun y=>(sB - (2*y+xi)).val%M=c) - h11))>cap
   . omega
   . have h43:blt cap (#(S_base.filter fun z=>z.val%M=c) +
      max bf (max (#((B.erase xi).filter fun y=>(2*xi+y).val%M=c) - h10)
       (#((B.erase xi).filter fun y=>(2*y+xi).val%M=c) - h10)) +
      max br (max (#((B.erase xi).filter fun y=>(sB - (2*xi+y)).val%M=c) - h11)
       (#((B.erase xi).filter fun y=>(sB - (2*y+xi)).val%M=c) - h11)))=false:=by
      cases hb:blt cap _ with
      | false=>rfl
      | true=>rw [blt_eq] at hb;omega
     rw [h43,yq (by decide)] at h;exact ih (by omega) _ _ hbf'_le hbr'_le h
 have hgt:=h28 L.length (le_refl _) 0 0 (zero_le _) (zero_le _) h7;omega
structure zg3 where
 ch1:ℕ
 cf1:ℕ
 ch2:ℕ
 cf2:ℕ
 ch3:ℕ
 cf3:ℕ
 ch4:ℕ
 cf4:ℕ
 ch5:ℕ
 cf5:ℕ
 ch6:ℕ
 cf6:ℕ
 ch7:ℕ
 cf7:ℕ
def zg2:zg3:=⟨5,6,5,6,3,4,4,5,2,3,2,3,1,2⟩
structure qa where
 N:ℕ
 q:ℕ
 r:ℕ
 mF:ℕ
 cF:ℕ
 aO:Bool
 cp:zg3
 c2qA:ℕ
 c2qB:ℕ
 c3qA:ℕ
 c3qB:ℕ
 c6qA:ℕ
 c6qB:ℕ
 c6rA:ℕ
 c6rB:ℕ
 cfA:ℕ
 cfB:ℕ
 cfC:ℕ
def cfg330:qa:=⟨330,5,11,330,1,false,zg2,5,6,10,6,25,6,55,12,55,66,210⟩
def qA (ch cf ce co:ℕ):Bool :=
 ble ce ch&&ble co ch&&ble (Nat.add ce co) cf
def zfi (par m3:ℕ):ℕ :=
 match par with
 | 0=>match m3 with | 0=>0 | 1=>4 | _=>2
 | _=>match m3 with | 0=>3 | 1=>1 | _=>5
def zd8 (C:qa) (par qv:ℕ):ℕ :=
 Nat.mod (Nat.add (Nat.mul C.c2qA par) (Nat.mul C.c2qB qv)) (Nat.mul 2 C.q)
def zft (C:qa) (m3 qv:ℕ):ℕ :=
 Nat.mod (Nat.add (Nat.mul C.c3qA m3) (Nat.mul C.c3qB qv)) (Nat.mul 3 C.q)
def zU (C:qa) (par m3 qv:ℕ):ℕ :=
 Nat.mod (Nat.add (Nat.mul C.c6qA (zfi par m3)) (Nat.mul C.c6qB qv)) (Nat.mul 6 C.q)
def zd9 (C:qa) (par m3 rv:ℕ):ℕ :=
 Nat.mod (Nat.add (Nat.mul C.c6rA (zfi par m3)) (Nat.mul C.c6rB rv)) (Nat.mul 6 C.r)
def zc1 (C:qa) (par m3 qv rv:ℕ):ℕ :=
 Nat.mod (Nat.add (Nat.add (Nat.mul C.cfA (zfi par m3)) (Nat.mul C.cfB qv)) (Nat.mul C.cfC rv)) C.mF
def jt (_:qa):ℕ := 6
def jE (_:qa) (s:ℕ):ℕ := match s with | 1=>1 | 2=>7 | 3=>13 | 4=>19 | _=>1
def js (_:qa):ℕ := 210
def jz (_:qa) (s:ℕ):ℕ := match s with | 1=>1 | 2=>211 | 3=>91 | 4=>301 | 5=>181 | 6=>61 | 7=>271 | 8=>151 | 9=>31 | 10=>241 | _=>1
def jp (M ch cf:ℕ):Bool :=
 (List.range 9).all fun k =>
  (zH (M / 2) k==false||ble k ch) &&
  (zH M k==false||ble k cf)
def ja (C:qa):Bool :=
 blt 0 C.N &&
 (C.q==5||C.q==7) &&
 (C.r==7||C.r==11||C.r==13) &&
 C.N%2==0 &&
 qy (C.N / 2) 8==false &&
 C.mF==6*C.q*C.r &&
 C.N%C.mF==0 &&
 C.cF==C.N / C.mF &&
 (C.cF==1||C.cF==2) &&
 (C.aO||C.N==C.mF) &&
 (List.range (C.N+1)).all (fun p =>
  if blt 1 p&&C.N%p==0 then
   p%2==0||p%3==0||p%C.q==0||p%C.r==0
  else true) &&
 Nat.gcd 6 C.q==1&&Nat.gcd (6*C.q) C.r==1 &&
 (C.c2qA%2==1&&C.c2qA%C.q==0&&C.c2qB%2==0&&C.c2qB%C.q==1) &&
 (C.c3qA%3==1&&C.c3qA%C.q==0&&C.c3qB%3==0&&C.c3qB%C.q==1) &&
 (C.c6qA%6==1&&C.c6qA%C.q==0&&C.c6qB%6==0&&C.c6qB%C.q==1) &&
 (C.c6rA%6==1&&C.c6rA%C.r==0&&C.c6rB%6==0&&C.c6rB%C.r==1) &&
 (C.cfA%6==1&&C.cfA%C.q==0&&C.cfA%C.r==0 &&
  C.cfB%6==0&&C.cfB%C.q==1&&C.cfB%C.r==0 &&
  C.cfC%6==0&&C.cfC%C.q==0&&C.cfC%C.r==1) &&
 (jt C%6==0&&jt C%C.q==1) &&
 ((List.range C.q).all fun s =>
  if s==0 then true else
   let u:=jE C s
   Nat.gcd u C.N==1&&u%6==1&&u%C.q==s) &&
 (js C%(6*C.q)==0&&js C%C.r==1) &&
 ((List.range C.r).all fun s =>
  if s==0 then true else
   let u:=jz C s
   Nat.gcd u C.N==1&&u%(6*C.q)==1&&u%C.r==s) &&
 jp (C.N / 3) C.cp.ch1 C.cp.cf1 &&
 jp (C.N / C.q) C.cp.ch2 C.cp.cf2 &&
 jp (C.N / (3*C.q)) C.cp.ch3 C.cp.cf3 &&
 jp (C.N / C.r) C.cp.ch4 C.cp.cf4 &&
 jp (C.N / (3*C.r)) C.cp.ch5 C.cp.cf5 &&
 jp (C.N / (C.q*C.r)) C.cp.ch6 C.cp.cf6 &&
 jp (C.N / (3*C.q*C.r)) C.cp.ch7 C.cp.cf7
lemma validCfg_330:ja cfg330=true:=by decide +kernel
structure jj where
 cur:ℕ
 rem:ℕ
 rest:W ℕ
def zcy:W ℕ -> jj
 | []=>⟨0,0,[]⟩
 | x::xs=>⟨x,256,xs⟩
def zdq:jj->Option (ℕ×jj)
 | ⟨_,0,[]⟩=>none
 | ⟨_,0,x::xs⟩=>za (Nat.mod x 4096) fun w=>za (Nat.div x 4096) fun q=>some (w,⟨q,255,xs⟩)
 | ⟨cur,r+1,rest⟩=>za (Nat.mod cur 4096) fun w=>za (Nat.div cur 4096) fun q=>some (w,⟨q,r,rest⟩)
def jy {α : Type} (f : α -> jj->Option jj) :
 W α -> jj->Option jj
 | [],s=>some s
 | a::as,s =>
  match f a s with
  | none=>none
  | some s'=>jy f as s'
lemma zM {α : Type} (f : α -> jj->Option jj) :
 ∀ {L:W α} {s s':jj},jy f L s=some s' ->
  ∀ a∈L,∃ s1 s2,f a s1=some s2
 | [],_,_,_,_,ha=>by simp at ha
 | x::xs,s,s',h,a,ha=>by
  unfold jy at h
  cases hfx:f x s with
  | none=>rw [hfx] at h;cases h
  | some s1 =>
   rw [hfx] at h;rcases yH.1 ha with rfl | hmem
   . exact ⟨s,s1,hfx⟩
   . exact zM f h a hmem
lemma qD {N M R:ℕ} [NeZero N]
 (hM:0< M) (hR:0< R) (h0:Coprime M R) (hd:M*R∣N)
 {c r0:ℕ} (hc:c< M) (hr:r0< R) :
 #(Finset.univ.filter fun z:K N=>z.val%M=c/\z.val%R=r0)=N / (M*R):=by
 have h9:0< M*R:=Nat.mul_pos hM hR;obtain ⟨u,huM,huR⟩:=Nat.chineseRemainder h0 c r0;let c0:=u%(M*R);have hc0:c0< M*R:=mod_lt u h9
 have h4:c0%M=c:=by
  have h1:c0%M=u%M:=ys u (yo M R);have h2:u%M=c%M:=huM;rw [h1,h2,yu hc]
 have h5:c0%R=r0:=by
  have h1:c0%R=u%R:=ys u (yn R M);have h2:u%R=r0%R:=huR;rw [h1,h2,yu hr]
 have h6:(Finset.univ.filter fun z:K N=>z.val%M=c/\z.val%R=r0) =
  (Finset.univ.filter fun z:K N=>z.val%(M*R)=c0):=by
  ext z;simp only [ya,yL,true_and];constructor
  . rintro ⟨hzM,hzR⟩
    have h7:z.val ≡ c0 [MOD M]:=by change z.val%M=c0%M;rw [hzM,h4]
    have h8:z.val ≡ c0 [MOD R]:=by change z.val%R=c0%R;rw [hzR,h5]
    have h3:z.val ≡ c0 [MOD M*R] :=
     (yW h0).1 ⟨h7,h8⟩
    change z.val%(M*R)=c0%(M*R) at h3;rwa [yu hc0] at h3
  . intro hz;constructor
    . rw [← ys z.val (yo M R),hz,h4]
    . rw [← ys z.val (yn R M),hz,h5]
 rw [h6,zfs h9 hd hc0]
lemma zcb {N:ℕ} {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {a b c d:K N} (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
 (h0:a+b=c+d):(a=c/\b=d)\/(a=d/\b=c):=by
 by_cases hcd:c=d
 . subst hcd
   by_cases hab:a=b
   . subst hab
     have h2:2*a=2*c:=by linear_combination h0
     have h5:=hinj2 ha hc h2;exact inl ⟨h5,h5⟩
   . have h4:=zj hv ({c,c}:Multiset (K N))
      (by intro x hx;rcases Multiset.mem_cons.1 hx with rfl | hx';exact hc;rw [Multiset.mem_singleton.1 hx'];exact hc)
      ({a,b}:J (K N))
      (by intro x hx;simp only [yw,yN] at hx;rcases hx with rfl | rfl;exact ha;exact hb)
      (by rw [card_pair hab];rfl)
      (by rw [yt hab,h0];simp)
     have hcnt:({c,c}:Multiset (K N)).count c=({a,b}:J (K N)).val.count c :=
      congrArg (Multiset.count c) h4
     have h1:({c,c}:Multiset (K N)).count c=2:=by simp
     have h2:({a,b}:J (K N)).val.count c≤ 1 :=
      Multiset.nodup_iff_count_le_one.1 (Finset.nodup _) c
     omega
 . have h4:=zj hv ({a,b}:Multiset (K N))
    (by intro x hx;rcases Multiset.mem_cons.1 hx with rfl | hx';exact ha;rw [Multiset.mem_singleton.1 hx'];exact hb)
    ({c,d}:J (K N))
    (by intro x hx;simp only [yw,yN] at hx;rcases hx with rfl | rfl;exact hc;exact hd)
    (by rw [card_pair hcd];rfl)
    (by rw [yt hcd,← h0];simp)
   have h3:a∈({c,d}:J (K N)):=by
    have:a∈({c,d}:J (K N)).val:=by rw [← h4];simp
    exact this
   simp only [yw,yN] at h3;rcases h3 with rfl | rfl
   . exact inl ⟨rfl,by linear_combination h0⟩
   . exact inr ⟨rfl,by linear_combination h0⟩
def zcc (B M:ℕ) (f:ℕ -> ℕ) (acc:ℕ):Prop :=
 acc = ∑ c∈Finset.range M,f c*B ^ c/\∀ c< M,f c< B
lemma zer {B:ℕ} (hB:1< B):∀ (k:ℕ) (f:ℕ -> ℕ),
 (∀ c< k,f c< B) -> ∑ c∈Finset.range k,f c*B ^ c< B ^ k
 | 0,_,_=>by simp
 | k+1,f,hf=>by
  rw [Finset.sum_range_succ,pow_succ];have ih:=zer hB k f (fun c hc=>hf c (by omega));have hk:=hf k (by omega);have hmul:f k*B ^ k≤ (B - 1)*B ^ k:=mul_le_mul_right _ (by omega)
  have h1:(B - 1)*B ^ k+B ^ k=B ^ k*B:=by
   rw [mul_comm (B ^ k) B,← Nat.succ_mul];congr 1;omega
  omega
lemma zes {B M:ℕ} (hB:1< B) {f:ℕ -> ℕ} {h3:ℕ}
 (hp:zcc B M f h3) {h0:ℕ} (h4:h0< M) :
 (h3 / B ^ h0)%B=f h0:=by
 rcases hp with ⟨rfl,hlt⟩
 have h6 : ∑ c∈Finset.range M,f c*B ^ c =
  (∑ c∈Finset.range h0,f c*B ^ c) +
  f h0*B ^ h0 +
  (∑ c∈Finset.Ico (h0+1) M,f c*B ^ c):=by
  have h1:Finset.range M=Finset.range (h0+1)∪Finset.Ico (h0+1) M:=by
   ext c;simp only [mem_range,yx,mem_Ico];omega
  have h9:Disjoint (Finset.range (h0+1)) (Finset.Ico (h0+1) M):=by
   rw [yd];intro c h1 h2;simp only [mem_range,mem_Ico] at h1 h2;omega
  rw [h1,sum_union h9,Finset.sum_range_succ]
 rw [h6];set lo := ∑ c∈Finset.range h0,f c*B ^ c;set hi := ∑ c∈Finset.Ico (h0+1) M,f c*B ^ c;have hlo:lo< B ^ h0:=zer hB h0 f (fun c hc=>hlt c (by omega))
 have h5:B ^ (h0+1)∣hi:=Finset.dvd_sum fun c hc=>by
  have hci:h0+1≤ c:=(mem_Ico.1 hc).1;exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow B hci) (f c)
 rcases h5 with ⟨q,hq⟩;have h8:0< B ^ h0:=Nat.pow_pos (by omega)
 have h7:lo+f h0*B ^ h0+hi=lo+(f h0+q*B)*B ^ h0:=by
  rw [hq,pow_succ];ring
 rw [h7,Nat.add_mul_div_right _ _ h8,Nat.div_eq_of_lt hlo,zero_add,
  Nat.add_mul_mod_self_right,yu (hlt h0 h4)]
lemma zfu {B M:ℕ} {f:ℕ -> ℕ} {h2:ℕ}
 (hp:zcc B M f h2) {h0:ℕ} (h3:h0< M) (h1:f h0+1< B) :
 zcc B M (Function.update f h0 (f h0+1)) (h2+B ^ h0):=by
 rcases hp with ⟨rfl,hlt⟩
 refine ⟨?_,fun c hc => ?_⟩
 . have h4:h0∈Finset.range M:=mem_range.2 h3;rw [← add_sum_erase _ _ h4,← add_sum_erase _ _ h4]
   have h5 : ∑ c∈(Finset.range M).erase h0,Function.update f h0 (f h0+1) c*B ^ c =
    ∑ c∈(Finset.range M).erase h0,f c*B ^ c:=by
    refine sum_congr rfl fun c hc => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
   rw [h5,Function.update_self];ring
 . by_cases hci:c=h0
   . subst hci;simpa using h1
   . rw [Function.update_of_ne hci];exact hlt c hc
lemma zfc (B M:ℕ) (hB:0< B):zcc B M (fun _=>0) 0 :=
 ⟨by simp,fun _ _=>hB⟩
def z3 (B cap M x acc:ℕ):W ℕ -> Option ℕ
 | []=>some acc
 | y::ys =>
  za (Nat.pow B (Nat.mod (Nat.add x y) M)) fun p =>
  if Nat.beq (Nat.mod (Nat.div acc p) B) cap then none
  else za (Nat.add acc p) fun acc'=>z3 B cap M x acc' ys
def zdt (B cap M acc:ℕ):W ℕ -> Bool
 | []=>false
 | x::xs =>
  match z3 B cap M x acc (x::xs) with
  | none=>true
  | some acc'=>zdt B cap M acc' xs
def zgt (M a b c:ℕ):Bool :=
 za (Nat.mod (Nat.mul 2 a) M) fun a2 =>
 za (Nat.mod (Nat.mul 2 b) M) fun b2 =>
 za (Nat.mod (Nat.mul 2 c) M) fun c2 =>
 Nat.beq a2 b2||Nat.beq a2 c2||Nat.beq b2 c2 ||
 Nat.beq a2 (Nat.mod (Nat.add b c) M)||Nat.beq b2 (Nat.mod (Nat.add a c) M)||Nat.beq c2 (Nat.mod (Nat.add a b) M)
def zf9 (M a b c d:ℕ):Bool :=
 za (Nat.mod (Nat.mul 2 a) M) fun a2 =>
 za (Nat.mod (Nat.mul 2 b) M) fun b2 =>
 za (Nat.mod (Nat.mul 2 c) M) fun c2 =>
 za (Nat.mod (Nat.mul 2 d) M) fun d2 =>
 if Nat.beq a2 b2||Nat.beq a2 c2||Nat.beq a2 d2||Nat.beq b2 c2||Nat.beq b2 d2||Nat.beq c2 d2 then true
 else
  za (Nat.mod (Nat.add a b) M) fun ab =>
  za (Nat.mod (Nat.add a c) M) fun ac =>
  za (Nat.mod (Nat.add a d) M) fun ad =>
  za (Nat.mod (Nat.add b c) M) fun bc =>
  za (Nat.mod (Nat.add b d) M) fun bd =>
  za (Nat.mod (Nat.add c d) M) fun cd =>
  if Nat.beq ab cd||Nat.beq ac bd||Nat.beq ad bc then true
  else if Nat.beq a2 bc||Nat.beq a2 bd||Nat.beq a2 cd then true
  else if Nat.beq b2 ac||Nat.beq b2 ad||Nat.beq b2 cd then true
  else if Nat.beq c2 ab||Nat.beq c2 ad||Nat.beq c2 bd then true
  else Nat.beq d2 ab||Nat.beq d2 ac||Nat.beq d2 bc
def qK (M cap:ℕ) (v:W ℕ):Bool :=
 za M fun M =>
 if Nat.beq cap 1 then
  match v with
  | [a,b,c]=>zgt M a b c
  | [a,b,c,d]=>zf9 M a b c d
  | _=>zdt 2 1 M 0 v
 else zdt 4 2 M 0 v
lemma z6 {N M:ℕ} (S:J (K N)) (z:K N) (hz:z∉S) :
 (fun c=>#((insert z S).filter fun w=>w.val%M=c)) =
  Function.update (fun c=>#(S.filter fun w=>w.val%M=c)) (z.val%M)
   (#(S.filter fun w=>w.val%M=z.val%M)+1):=by
 classical
 funext c
 rw [yv]
 by_cases hc:c=z.val%M
 . subst hc;rw [yp rfl,Function.update_self,ym (by simp [hz])]
 . rw [yq (Ne.symm hc),Function.update_of_ne hc]
lemma zed {N B cap M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N)
 (h1:1< B) (hB:cap< B) (x:K N) :
 ∀ (ys:W (K N)) (S:J (K N)) (h0:ℕ),
  ys.Nodup->(∀ y∈ys,x+y∉S) ->
  zcc B M (fun c=>#(S.filter fun z=>z.val%M=c)) h0 ->
  (∀ c< M,#(S.filter fun z=>z.val%M=c)≤ cap) ->
  match z3 B cap M (x.val%M) h0 (ys.map fun y=>y.val%M) with
  | none=>∃ S':J (K N),
   (∀ z∈S',z∈S\/∃ y∈ys,z=x+y) /\
   ∃ c< M,cap< #(S'.filter fun z=>z.val%M=c)
  | some acc' =>
   let S':=S∪(ys.toFinset.image fun y=>x+y)
   zcc B M (fun c=>#(S'.filter fun z=>z.val%M=c)) acc' /\
   (∀ c< M,#(S'.filter fun z=>z.val%M=c)≤ cap)
 | [],S,h0,_,_,hp,hle=>by
  simp only [map_nil,z3,List.toFinset_nil,image_empty,union_empty];exact ⟨hp,hle⟩
 | y::ys,S,h0,hnd,hdisj,hp,hle=>by
  classical
  rcases yP.1 hnd with ⟨hy_not,hys_nd⟩;simp only [yG,z3,zg]
  have hmod:Nat.mod (Nat.add (x.val%M) (y.val%M)) M=(x+y).val%M:=by
   change (x.val%M+y.val%M)%M=(x+y).val%M;rw [zf hN hM hd,add_mod]
  rw [hmod];set c0:=(x+y).val%M;have h4:c0< M:=mod_lt _ hM
  have h7:Nat.mod (Nat.div h0 (Nat.pow B c0)) B=#(S.filter fun z=>z.val%M=c0) :=
   zes h1 hp h4
  rw [h7];have h2:x+y∉S:=hdisj y (by simp)
  by_cases hhit:#(S.filter fun z=>z.val%M=c0)=cap
  . have h8:Nat.beq #(S.filter fun z=>z.val%M=c0) cap=true:=jb.2 hhit;rw [h8,yp rfl]
    refine ⟨insert (x+y) S,?_,c0,h4,?_⟩
    . intro z hz;rcases yw.1 hz with rfl | hzS
      . exact inr ⟨y,by simp,rfl⟩
      . exact inl hzS
    . rw [yv,yp rfl,ym (by simp [h2]),hhit];omega
  . have hne:Nat.beq #(S.filter fun z=>z.val%M=c0) cap=false:=by
     rw [zE,beq_eq_false_iff_ne];exact hhit
    rw [hne,yq (by decide)]
    have h3:#(S.filter fun z=>z.val%M=c0)< cap:=by
     have:=hle c0 h4;omega
    let S1:=insert (x+y) S
    have hp1:zcc B M (fun c=>#(S1.filter fun z=>z.val%M=c)) (h0+B ^ c0):=by
     dsimp only [S1];rw [z6 S (x+y) h2];exact zfu hp h4 (by dsimp only [c0] at h3;omega)
    have h9:∀ c< M,#(S1.filter fun z=>z.val%M=c)≤ cap:=by
     intro c hc;dsimp only [S1];rw [congrFun (z6 S (x+y) h2) c]
     by_cases hcc0:c=c0
     . subst hcc0;rw [Function.update_self];dsimp only [c0] at h3;omega
     . rw [Function.update_of_ne hcc0];exact hle c hc
    have h6:∀ y'∈ys,x+y'∉S1:=by
     intro y' hy' hmem;rcases yw.1 hmem with heq | hmemS
     . exact hy_not ((add_left_cancel heq)▸hy')
     . exact hdisj y' (yh y hy') hmemS
    have h5:=zed hN hM hd h1 hB x ys S1 (h0+B ^ c0) hys_nd h6 hp1 h9
    change match z3 B cap M (x.val%M) (h0+B ^ c0) (ys.map fun y=>y.val%M) with
     | none=>_ | some _=>_
    cases hcall:z3 B cap M (x.val%M) (h0+B ^ c0) (ys.map fun y=>y.val%M) with
    | none =>
     rw [hcall] at h5;rcases h5 with ⟨S',hS',c,hcM,hgt⟩
     refine ⟨S',fun z hz => ?_,c,hcM,hgt⟩
     rcases hS' z hz with hz1 | ⟨y',hy',rfl⟩
     . rcases yw.1 hz1 with rfl | hzS
       . exact inr ⟨y,by simp,rfl⟩
       . exact inl hzS
     . exact inr ⟨y',yh y hy',rfl⟩
    | some acc' =>
     rw [hcall] at h5
     have hEq:S1∪(ys.toFinset.image fun y=>x+y) =
      S∪((y::ys).toFinset.image fun y=>x+y):=by
      ext z;simp only [S1,yx,yw,yf,
       yO,yc]
      constructor
      . rintro ((rfl | hzS) | ⟨y',hy',rfl⟩)
        . exact inr ⟨y,inl rfl,rfl⟩
        . exact inl hzS
        . exact inr ⟨y',inr hy',rfl⟩
      . rintro (hzS | ⟨y',rfl | hy',rfl⟩)
        . exact inl (inr hzS)
        . exact inl (inl rfl)
        . exact inr ⟨y',hy',rfl⟩
     rwa [hEq] at h5
lemma zay {N B cap M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N)
 (h4:1< B) (hB:cap< B) {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (h3:∀ (S:J (K N)),
  (∀ z∈S,∃ a∈A,∃ b∈A,z=a+b) ->
  (∀ c< M,#(S.filter fun z=>z.val%M=c)≤ cap)) :
 ∀ (L:W (K N)) (S:J (K N)) (h0:ℕ),
  L.Nodup->(∀ x∈L,x∈A) ->
  (∀ z∈S,∃ a∈A,∃ b∈A,z=a+b/\(a∉L\/b∉L)) ->
  zcc B M (fun c=>#(S.filter fun z=>z.val%M=c)) h0 ->
  (∀ c< M,#(S.filter fun z=>z.val%M=c)≤ cap) ->
  zdt B cap M h0 (L.map fun x=>x.val%M)=true->False
 | [],_,_,_,_,_,_,_,h=>by simp [zdt] at h
 | x::xs,S,h0,hnd,hLA,hS,hp,hle,h=>by
  classical
  rcases yP.1 hnd with ⟨hx_not,hxs_nd⟩;have hxA:x∈A:=hLA x (by simp)
  have hdisj:∀ y∈x::xs,x+y∉S:=by
   intro y hy hmem;rcases hS (x+y) hmem with ⟨a,haA,b,hbA,heq,hab_not⟩;have h6:y∈A:=hLA y hy;rcases zcb hv hinj2 hxA h6 haA hbA heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . rcases hab_not with h1 | h2
     . exact h1 (by simp)
     . exact h2 hy
   . rcases hab_not with h1 | h2
     . exact h1 hy
     . exact h2 (by simp)
  have h5:=zed hN hM hd h4 hB x (x::xs) S h0 hnd hdisj hp hle;simp only [yG,zdt] at h
  cases hcall:z3 B cap M (x.val%M) h0 (x.val%M::xs.map fun y=>y.val%M) with
  | none =>
   have hcall':z3 B cap M (x.val%M) h0 ((x::xs).map fun y=>y.val%M)=none:=hcall;rw [hcall'] at h5;rcases h5 with ⟨S',hS',c,hcM,hgt⟩
   have hbound:=h3 S' (fun z hz=>by
    rcases hS' z hz with hzS | ⟨y,hy,rfl⟩
    . rcases hS z hzS with ⟨a,haA,b,hbA,rfl,_⟩;exact ⟨a,haA,b,hbA,rfl⟩
    . exact ⟨x,hxA,y,hLA y hy,rfl⟩) c hcM
   omega
  | some acc' =>
   have hcall':z3 B cap M (x.val%M) h0 ((x::xs).map fun y=>y.val%M)=some acc':=hcall;rw [hcall'] at h5;rw [hcall] at h;let S':=S∪((x::xs).toFinset.image fun y=>x+y)
   have hS':∀ z∈S',∃ a∈A,∃ b∈A,z=a+b/\(a∉xs\/b∉xs):=by
    intro z hz;rcases yx.1 hz with hzS | hzI
    . rcases hS z hzS with ⟨a,haA,b,hbA,rfl,hnot⟩
      exact ⟨a,haA,b,hbA,rfl,hnot.imp (fun h1 h2=>h1 (yh x h2))
       (fun h1 h2=>h1 (yh x h2))⟩
    . rcases yf.1 hzI with ⟨y,hy,rfl⟩;exact ⟨x,hxA,y,hLA y (yc.1 hy),rfl,inl hx_not⟩
   exact zay hN hM hd h4 hB hv hinj2 h3 xs S' acc' hxs_nd
    (fun y hy=>hLA y (yh x hy)) hS' h5.1 h5.2 h
lemma zn {N M R rv:ℕ} [NeZero N] (hN:0< N) (hM:0< M)
 (hR:0< R) (h2:Coprime M R) (h0:M*R∣N) (h1:N / (M*R)=1)
 {A:J (K N)} (hv:IsValidMod A) (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {a b c d:K N} (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
 (h4:a.val%R=rv) (h5:b.val%R=rv) (h6:c.val%R=rv) (h7:d.val%R=rv)
 (h3:(a+b).val%M=(c+d).val%M)
 (h8:¬ ((a=c/\b=d)\/(a=d/\b=c))):False:=by
 have hdR:R∣N:=(yn R M).trans h0
 have hr1:(a+b).val%R=(2*rv)%R:=by
  rw [zf hN hR hdR,h4,h5];congr 1;omega
 have hr2:(c+d).val%R=(2*rv)%R:=by
  rw [zf hN hR hdR,h6,h7];congr 1;omega
 have h9:a+b≠c+d:=fun heq=>h8 (zcb hv hinj2 ha hb hc hd heq);set c0:=(a+b).val%M
 have hcard:=qD hM hR h2 h0 (c:=c0) (r0:=(2*rv)%R)
  (mod_lt (a+b).val hM) (mod_lt (2*rv) hR)
 have h10:({a+b,c+d}:J (K N)) ⊆
  Finset.univ.filter (fun z:K N=>z.val%M=c0/\z.val%R=(2*rv)%R):=by
  intro z hz;simp only [yw,yN] at hz;simp only [ya,yL,true_and];rcases hz with rfl | rfl
  . exact ⟨rfl,hr1⟩
  . exact ⟨h3.symm,hr2⟩
 have hle:=yC h10;rw [card_pair h9,hcard,h1] at hle;omega
lemma zgj {M a b c d:ℕ} (h:zf9 M a b c d=true) :
 (2*a)%M=(2*b)%M\/(2*a)%M=(2*c)%M\/(2*a)%M=(2*d)%M \/
 (2*b)%M=(2*c)%M\/(2*b)%M=(2*d)%M\/(2*c)%M=(2*d)%M \/
 (a+b)%M=(c+d)%M\/(a+c)%M=(b+d)%M\/(a+d)%M=(b+c)%M \/
 (2*a)%M=(b+c)%M\/(2*a)%M=(b+d)%M\/(2*a)%M=(c+d)%M \/
 (2*b)%M=(a+c)%M\/(2*b)%M=(a+d)%M\/(2*b)%M=(c+d)%M \/
 (2*c)%M=(a+b)%M\/(2*c)%M=(a+d)%M\/(2*c)%M=(b+d)%M \/
 (2*d)%M=(a+b)%M\/(2*d)%M=(a+c)%M\/(2*d)%M=(b+c)%M:=by
 unfold zf9 at h;simp only [zg] at h
 have h0:∀ {p q:Bool},(if p then true else q)=true->p=true\/q=true:=by
  intro p q hpq;cases p <;> simp_all
 rcases h0 h with h1 | h
 . simp only [or_eq_true,Nat.beq_eq] at h1;rcases h1 with (((((h | h) | h) | h) | h) | h)
   . exact inl h
   . exact inr (inl h)
   . exact inr (inr (inl h))
   . exact inr (inr (inr (inl h)))
   . exact inr (inr (inr (inr (inl h))))
   . exact inr (inr (inr (inr (inr (inl h)))))
 refine inr (inr (inr (inr (inr (inr ?_)))))
 rcases h0 h with h2 | h
 . simp only [or_eq_true,Nat.beq_eq] at h2;rcases h2 with ((h | h) | h)
   . exact inl h
   . exact inr (inl h)
   . exact inr (inr (inl h))
 refine inr (inr (inr ?_))
 rcases h0 h with h3 | h
 . simp only [or_eq_true,Nat.beq_eq] at h3;rcases h3 with ((h | h) | h)
   . exact inl h
   . exact inr (inl h)
   . exact inr (inr (inl h))
 refine inr (inr (inr ?_))
 rcases h0 h with h4 | h
 . simp only [or_eq_true,Nat.beq_eq] at h4;rcases h4 with ((h | h) | h)
   . exact inl h
   . exact inr (inl h)
   . exact inr (inr (inl h))
 refine inr (inr (inr ?_))
 rcases h0 h with h5 | h6
 . simp only [or_eq_true,Nat.beq_eq] at h5;rcases h5 with ((h | h) | h)
   . exact inl h
   . exact inr (inl h)
   . exact inr (inr (inl h))
 . refine inr (inr (inr ?_))
   simp only [or_eq_true,Nat.beq_eq] at h6;rcases h6 with ((h | h) | h)
   . exact inl h
   . exact inr (inl h)
   . exact inr (inr h)
set_option maxHeartbeats 400000 in
lemma q6 {N M R cap rv:ℕ} [NeZero N]
 (hN:0< N) (hM:0< M) (hR:0< R) (h9:Coprime M R) (h7:M*R∣N)
 (h0:N / (M*R)=cap) (h10:cap=1\/cap=2)
 {A:J (K N)} (hv:IsValidMod A) (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (L:W (K N)) (hnd:L.Nodup) (hLA:∀ x∈L,x∈A)
 (hLr:∀ x∈L,x.val%R=rv)
 (h8:qK M cap (L.map fun x=>x.val%M)=true):False:=by
 have hdM:M∣N:=(yo M R).trans h7;have hdR:R∣N:=(yn R M).trans h7
 have h13:∀ (S:J (K N)),
  (∀ z∈S,∃ a∈A,∃ b∈A,z=a+b/\a.val%R=rv/\b.val%R=rv) ->
  ∀ c< M,#(S.filter fun z=>z.val%M=c)≤ cap:=by
  intro S hS c hcM
  have h20:S.filter (fun z=>z.val%M=c) ⊆
   Finset.univ.filter (fun z:K N=>z.val%M=c/\z.val%R=(2*rv)%R):=by
   intro z hz;rcases ya.1 hz with ⟨hzS,hzc⟩;rcases hS z hzS with ⟨a,_,b,_,rfl,har,hbr⟩
   refine ya.2 ⟨yL _,hzc,?_⟩
   rw [zf hN hR hdR,har,hbr];congr 1;omega
  have hle:=yC h20;rw [qD hM hR h9 h7 hcM (mod_lt _ hR),h0] at hle;exact hle
 let Ar:=A.filter (fun x=>x.val%R=rv);have h16:Ar⊆A:=yK _ _;have h18:IsValidMod Ar:=jo hv h16
 have h14:Set.InjOn (fun x=>2*x) (Ar:Set (K N)) :=
  hinj2.mono (coe_subset.2 h16)
 have h19:∀ x∈L,x∈Ar:=fun x hx=>ya.2 ⟨hLA x hx,hLr x hx⟩
 have h15:∀ (S:J (K N)),
  (∀ z∈S,∃ a∈Ar,∃ b∈Ar,z=a+b) ->
  ∀ c< M,#(S.filter fun z=>z.val%M=c)≤ cap :=
  fun S hS=>h13 S (fun z hz=>by
   rcases hS z hz with ⟨a,ha,b,hb,rfl⟩
   exact ⟨a,(ya.1 ha).1,b,(ya.1 hb).1,rfl,
    (ya.1 ha).2,(ya.1 hb).2⟩)
 unfold qK at h8;simp only [zg] at h8;rcases h10 with rfl | rfl
 . simp only [show Nat.beq 1 1=true from rfl,yk] at h8
   have h2m:∀ x:K N,(2*(x.val%M))%M=(x+x).val%M:=fun x=>by
    have:x+x=2*x:=by ring
    rw [this,qj hN hM hdM]
   have h12:∀ x y:K N,(x.val%M+y.val%M)%M=(x+y).val%M:=fun x y=>by
    rw [zf hN hM hdM,add_mod]
   match L with
   | [a,b,c] =>
    simp only [yG,map_nil,zgt,zg,or_eq_true,Nat.beq_eq,zbe,zcw,qQ] at h8;have haA:=hLA a (by simp);have hbA:=hLA b (by simp);have hcA:=hLA c (by simp);have har:=hLr a (by simp);have hbr:=hLr b (by simp);have hcr:=hLr c (by simp)
    have hab:a≠b:=by simp only [yP,yH] at hnd;exact fun h=>hnd.1 (inl h)
    have hac:a≠c:=by simp only [yP,yH] at hnd;exact fun h=>hnd.1 (inr (inl h))
    have hbc:b≠c:=by simp only [yP,yH] at hnd;exact fun h=>hnd.2.1 (inl h)
    rcases h8 with (((((h1 | h2) | h3) | h4) | h5) | h6)
    . rw [h2m,h2m] at h1;exact zn hN hM hR h9 h7 h0 hv hinj2 haA haA hbA hbA har har hbr hbr h1 (by tauto)
    . rw [h2m,h2m] at h2;exact zn hN hM hR h9 h7 h0 hv hinj2 haA haA hcA hcA har har hcr hcr h2 (by tauto)
    . rw [h2m,h2m] at h3;exact zn hN hM hR h9 h7 h0 hv hinj2 hbA hbA hcA hcA hbr hbr hcr hcr h3 (by tauto)
    . rw [h2m,h12] at h4;exact zn hN hM hR h9 h7 h0 hv hinj2 haA haA hbA hcA har har hbr hcr h4 (by tauto)
    . rw [h2m,h12] at h5;exact zn hN hM hR h9 h7 h0 hv hinj2 hbA hbA haA hcA hbr hbr har hcr h5 (by tauto)
    . rw [h2m,h12] at h6;exact zn hN hM hR h9 h7 h0 hv hinj2 hcA hcA haA hbA hcr hcr har hbr h6 (by tauto)
   | [a,b,c,d] =>
    simp only [yG,map_nil] at h8;have haA:=hLA a (by simp);have hbA:=hLA b (by simp);have hcA:=hLA c (by simp);have hdA:=hLA d (by simp);have har:=hLr a (by simp);have hbr:=hLr b (by simp);have hcr:=hLr c (by simp);have hdr:=hLr d (by simp);simp only [yP,yH,not_mem_nil,or_false,not_or] at hnd;rcases hnd with ⟨⟨hab,hac,had⟩,⟨hbc,hbd⟩,hcd,_⟩
    have h11:∀ x y u v,x∈A->y∈A->u∈A->v∈A ->
     x.val%R=rv->y.val%R=rv->u.val%R=rv->v.val%R=rv ->
     (x+y).val%M=(u+v).val%M ->
     ¬ ((x=u/\y=v)\/(x=v/\y=u))->False :=
     fun x y u v hx hy hu hv' hxr hyr hur hvr hm hn =>
      zn hN hM hR h9 h7 h0 hv hinj2 hx hy hu hv' hxr hyr hur hvr hm hn
    have h17:=zgj h8;simp only [h2m,h12] at h17;rcases h17 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    . exact h11 a a b b haA haA hbA hbA har har hbr hbr h (by tauto)
    . exact h11 a a c c haA haA hcA hcA har har hcr hcr h (by tauto)
    . exact h11 a a d d haA haA hdA hdA har har hdr hdr h (by tauto)
    . exact h11 b b c c hbA hbA hcA hcA hbr hbr hcr hcr h (by tauto)
    . exact h11 b b d d hbA hbA hdA hdA hbr hbr hdr hdr h (by tauto)
    . exact h11 c c d d hcA hcA hdA hdA hcr hcr hdr hdr h (by tauto)
    . exact h11 a b c d haA hbA hcA hdA har hbr hcr hdr h (by tauto)
    . exact h11 a c b d haA hcA hbA hdA har hcr hbr hdr h (by tauto)
    . exact h11 a d b c haA hdA hbA hcA har hdr hbr hcr h (by tauto)
    . exact h11 a a b c haA haA hbA hcA har har hbr hcr h (by tauto)
    . exact h11 a a b d haA haA hbA hdA har har hbr hdr h (by tauto)
    . exact h11 a a c d haA haA hcA hdA har har hcr hdr h (by tauto)
    . exact h11 b b a c hbA hbA haA hcA hbr hbr har hcr h (by tauto)
    . exact h11 b b a d hbA hbA haA hdA hbr hbr har hdr h (by tauto)
    . exact h11 b b c d hbA hbA hcA hdA hbr hbr hcr hdr h (by tauto)
    . exact h11 c c a b hcA hcA haA hbA hcr hcr har hbr h (by tauto)
    . exact h11 c c a d hcA hcA haA hdA hcr hcr har hdr h (by tauto)
    . exact h11 c c b d hcA hcA hbA hdA hcr hcr hbr hdr h (by tauto)
    . exact h11 d d a b hdA hdA haA hbA hdr hdr har hbr h (by tauto)
    . exact h11 d d a c hdA hdA haA hcA hdr hdr har hcr h (by tauto)
    . exact h11 d d b c hdA hdA hbA hcA hdr hdr hbr hcr h (by tauto)
   | [] | [_] | [_,_] | _::_::_::_::_::_ =>
    exact zay hN hM hdM (by decide) (by decide) h18 h14 h15 _ ∅ 0
     hnd h19 (by simp) (zfc 2 M (by decide)) (by intro c _;simp) h8
 . simp only [show Nat.beq 2 1=false from rfl,yg,yj] at h8
   exact zay hN hM hdM (by decide) (by decide) h18 h14 h15 L ∅ 0
    hnd h19 (by simp) (zfc 4 M (by decide)) (by intro c _;simp) h8
def qL (baseM:ℕ):W ℕ -> ℕ -> ℕ
 | [],acc=>acc
 | b::bs,acc =>
  match b with
  | 0=>za (Nat.add acc acc) fun acc'=>qL baseM bs acc'
  | _=>za (Nat.mul acc (Nat.pow 512 b)) fun s =>
   za (Nat.add (Nat.add acc (Nat.mod s baseM)) (Nat.div s baseM)) fun acc'=>qL baseM bs acc'
def zY (M:ℕ):W ℕ -> ℕ -> ℕ
 | [],acc=>Nat.mod acc M
 | b::bs,acc=>za (Nat.add acc b) fun a'=>zY M bs a'
def qC (M sB:ℕ) (addRev:Bool):W ℕ -> ℕ -> ℕ
 | [],acc=>acc
 | b::bs,acc =>
  let t1:=(2*b)%M
  let acc1:=acc+512 ^ t1
  let acc2:=if addRev then acc1+512 ^ ((sB+M - t1)%M) else acc1
  qC M sB addRev bs acc2
def qH (M c cr:ℕ) (addRev:Bool):W ℕ -> ℕ -> ℕ
 | [],acc=>acc
 | b::bs,acc =>
  za (Nat.mod (Nat.mul 2 b) M) fun t =>
  let d1:=if Nat.beq t c then 1 else 0
  let d2:=if addRev&&Nat.beq t cr then 1 else 0
  za (Nat.add acc (Nat.add d1 d2)) fun acc' =>
  qH M c cr addRev bs acc'
def jJ (M cap c:ℕ) (addRev:Bool) (B:W ℕ):Bool :=
 if blt c M then
  za (Nat.pow 512 M) fun baseM =>
  za (qL baseM B 1) fun dp =>
  za (Nat.mod (Nat.div dp (Nat.pow 512 c)) 512) fun baseCnt =>
  if blt cap baseCnt then true
  else
   za (zY M B 0) fun sB =>
   za (Nat.mod (Nat.sub (Nat.add sB M) c) M) fun cr =>
   blt cap (qH M c cr addRev B baseCnt)
 else false
def zfv (M cap c b1 b2 b3 b4 b5 b6 b7 b8:ℕ):Bool :=
 jJ M cap c true [b1,b2,b3,b4,b5,b6,b7,b8]
def qX (target:ℕ):W ℕ -> ℕ -> ℕ
 | [],acc=>acc
 | x::xs,acc=>za (if Nat.beq x target then Nat.add acc 1 else acc) fun a'=>qX target xs a'
def jQ (M target:ℕ):W ℕ -> ℕ -> ℕ
 | [],acc=>acc
 | x::xs,acc=>za (if Nat.beq (Nat.mod (Nat.mul 2 x) M) target then Nat.add acc 1 else acc) fun a'=>jQ M target xs a'
def zet (M cap c:ℕ) (B:W ℕ):Bool :=
 if blt c M then
  za (Nat.pow 512 M) fun baseM =>
  za (qL baseM B 1) fun dp =>
  za (Nat.mod (Nat.div dp (Nat.pow 512 c)) 512) fun baseCnt =>
  za (zY M B 0) fun sB =>
  za (Nat.mod (Nat.sub (Nat.add sB M) c) M) fun cr =>
  za (qH M c cr true B baseCnt) fun cnt =>
  za (Nat.add (Nat.add (if Nat.beq c 0 then 1 else 0) (qX c B 0)) (jQ M c B 0)) fun basef =>
  za (Nat.add (Nat.add (if Nat.beq c sB then 1 else 0) (qX cr B 0)) (jQ M cr B 0)) fun baser =>
  zax M cap sB c cr cnt basef baser B.length B B.length 0 0
 else false
def jx (M a0:ℕ):ℕ -> ℕ -> W ℕ -> W ℕ
 | _,_,[]=>[]
 | ai,idx,x::xs =>
  if Nat.beq idx ai then jx M a0 ai (idx.succ) xs
  else za (Nat.mod (Nat.sub (Nat.add x M) a0) M) fun v=>v::jx M a0 ai (idx.succ) xs
def zcd:ℕ -> W ℕ -> ℕ
 | _,[]=>0
 | 0,x::_=>x
 | n+1,_::xs=>zcd n xs
def zz (M cap ai c:ℕ) (elems:W ℕ):Bool :=
 za M fun M=>za cap fun cap=>za ai fun ai=>za c fun c =>
 zt elems fun elems =>
 if blt ai elems.length then
  za (zcd ai elems) fun a0 =>
  match jx M a0 ai 0 elems with
  | [b1,b2,b3,b4,b5,b6,b7,b8]=>zfv M cap c b1 b2 b3 b4 b5 b6 b7 b8
  | _=>false
 else false
def qN (M cap ai c:ℕ) (elems:W ℕ):Bool :=
 za M fun M=>za cap fun cap=>za ai fun ai=>za c fun c =>
 zt elems fun elems =>
 if blt ai elems.length then
  za (zcd ai elems) fun a0 =>
  zt (jx M a0 ai 0 elems) fun B =>
  zet M cap c B
 else false
def qn (M cap ai c:ℕ) (elems:W ℕ):Bool :=
 za M fun M=>za cap fun cap=>za ai fun ai=>za c fun c =>
 zt elems fun elems =>
 if blt ai elems.length&&ble 4 elems.length then
  za (zcd ai elems) fun a0 =>
  zt (jx M a0 ai 0 elems) fun B =>
  jJ M cap c (ble 5 elems.length) B
 else false
lemma zP (M:ℕ):∀ (B:W ℕ) (acc:ℕ),
 qL (512 ^ M) B acc =
  B.foldl (fun a b =>
   if b==0 then a+a
   else let shifted:=a*(512 ^ b);a+(shifted%512 ^ M)+(shifted / 512 ^ M)) acc
 | [],_=>rfl
 | b::bs,acc=>by
  cases b with
  | zero=>simp only [qL,zg,List.foldl_cons,beq_self_eq_true,yk];exact zP M bs _
  | succ k=>simp only [qL,zg,List.foldl_cons,show (k+1==0)=false from rfl,yg,yj];exact zP M bs _
lemma z5 (M:ℕ):∀ (B:W ℕ) (acc:ℕ),
 zY M B acc=(B.foldl (· + ·) acc)%M
 | [],_=>rfl
 | b::bs,acc=>by simp only [zY,zg,List.foldl_cons];exact z5 M bs (acc+b)
lemma zW (M sB:ℕ) (hM:0< M):∀ (B:W ℕ) (h0:ℕ),
 qC M sB true B h0 =
  B.foldl (fun a b =>
   let t1:=(2*b)%M
   let t2:=(sB+2*M - (2*b)%M)%M
   jk (jk a t1) t2) h0
 | [],_=>rfl
 | b::bs,h0=>by
  simp only [qC,List.foldl_cons,yk,jk];have hlt:(2*b)%M< M:=mod_lt _ hM
  have hmod:(sB+M - (2*b)%M)%M=(sB+2*M - (2*b)%M)%M:=by
   have h1:sB+2*M - (2*b)%M=(sB+M - (2*b)%M)+M:=by omega
   rw [h1,add_mod_right]
  rw [hmod];exact zW M sB hM bs _
lemma zar (M sB:ℕ):∀ (B:W ℕ) (acc:ℕ),
 qC M sB false B acc =
  B.foldl (fun a b=>jk a ((2*b)%M)) acc
 | [],_=>rfl
 | b::bs,acc=>by
  simp only [qC,List.foldl_cons,yg,yj,jk];exact zar M sB bs _
lemma zeu (M c cr:ℕ) (addRev:Bool):∀ (B:W ℕ) (acc:ℕ),
 acc≤ qH M c cr addRev B acc
 | [],_=>le_refl _
 | b::bs,acc=>by
  simp only [qH,zg];exact le_trans (Nat.le_add_right _ _) (zeu M c cr addRev bs _)
lemma zev {M sB t c:ℕ} (hM:0< M) (ht:t< M) (hc:c< M) :
 (sB+M - t)%M=c↔t=(sB+M - c)%M:=by
 let _:NeZero M:=⟨by omega⟩;constructor
 . intro h
   have h1:((sB+M - t:ℕ):K M)=(c:K M):=by
    rw [yY,h,yu hc]
   have h2:((t:ℕ):K M)=((sB+M - c:ℕ):K M):=by
    rw [cast_sub (by omega:t≤ sB+M)] at h1;rw [cast_sub (by omega:c≤ sB+M)];linear_combination -h1
   have hm:=(yY _ _ M).1 h2;rwa [yu ht] at hm
 . intro h
   have h1:((t:ℕ):K M)=((sB+M - c:ℕ):K M):=by
    rw [yY,h,mod_mod]
   have h2:((sB+M - t:ℕ):K M)=(c:K M):=by
    rw [cast_sub (by omega:c≤ sB+M)] at h1;rw [cast_sub (by omega:t≤ sB+M)];linear_combination -h1
   have hm:=(yY _ _ M).1 h2;rwa [yu hc] at hm
lemma qB (M sB c:ℕ) (hM:0< M) (hc:c< M)
 (h1:Bool):∀ (B:W ℕ) (f:ℕ -> ℕ) (h0:ℕ),
 jG M f h0->(∀ k< M,f k+2*B.length< 512) ->
 qH M c ((sB+M - c)%M) h1 B (qE h0 c) =
  qE (qC M sB h1 B h0) c
 | [],f,h0,_,_=>rfl
 | b::bs,f,h0,hp,hsmall=>by
  simp only [qH,zg,qC,qQ,zbe,zcw];set t1:=(2*b)%M;have ht1:t1< M:=mod_lt _ hM;have hlen:(b::bs).length=bs.length+1:=rfl
  have hsm1:f t1+1< 512:=by have:=hsmall t1 ht1;omega
  have hp1:jG M (fun k=>f k+if k=t1 then 1 else 0) (jk h0 t1) :=
   jZ hp ht1 hsm1
  cases h1 with
  | false =>
   simp only [Bool.false_and,yg,yj]
   have hget1:qE (jk h0 t1) c =
    qE h0 c+(if Nat.beq t1 c then 1 else 0):=by
    rw [qz hp1 hc,qz hp hc]
    by_cases heq:t1=c
    . rw [yp heq.symm,jb.2 heq,yp rfl]
    . have hf:Nat.beq t1 c=false:=by cases hb:Nat.beq t1 c with | false=>rfl | true=>exact (heq (jb.1 hb)).elim
      rw [yq (Ne.symm heq),hf,yq (by decide)]
   have h2:∀ k< M,(f k+if k=t1 then 1 else 0)+2*bs.length< 512:=by
    intro k hk;have:=hsmall k hk;split_ifs <;> omega
   have h3:=qB M sB c hM hc false bs _ _ hp1 h2;change qH M c ((sB+M - c)%M) false bs (qE h0 c+((if Nat.beq t1 c then 1 else 0)+0))=_;rw [add_zero,← hget1];exact h3
  | true =>
   simp only [Bool.true_and,yk];set t2:=(sB+M - t1)%M;have h5:t2< M:=mod_lt _ hM
   have h7:(f t2+if t2=t1 then 1 else 0)+1< 512:=by
    have:=hsmall t2 h5;split_ifs <;> omega
   have h6:=jZ hp1 h5 h7
   have h4:qE (jk (jk h0 t1) t2) c =
    qE h0 c+((if Nat.beq t1 c then 1 else 0)+(if Nat.beq t1 ((sB+M - c)%M) then 1 else 0)):=by
    rw [qz h6 hc,qz hp hc];have h8:t2=c↔t1=(sB+M - c)%M:=zev hM ht1 hc
    have h9:(if Nat.beq t1 c then 1 else 0)=(if c=t1 then 1 else 0):=by
     simp only [jb];by_cases h:t1=c <;> [simp [h];simp [h,Ne.symm h]]
    have hb2:(if Nat.beq t1 ((sB+M - c)%M) then 1 else 0)=(if c=t2 then 1 else 0):=by
     simp only [jb,← h8];by_cases h:t2=c <;> [simp [h];simp [h,Ne.symm h]]
    rw [h9,hb2];omega
   have h2:∀ k< M,((f k+if k=t1 then 1 else 0)+if k=t2 then 1 else 0)+2*bs.length< 512:=by
    intro k hk;have:=hsmall k hk;split_ifs <;> omega
   have h3:=qB M sB c hM hc true bs _ _ h6 h2;change qH M c ((sB+M - c)%M) true bs (qE h0 c+((if Nat.beq t1 c then 1 else 0)+(if Nat.beq t1 ((sB+M - c)%M) then 1 else 0)))=_;rw [← h4];exact h3
lemma zbo (M cap c b1 b2 b3 b4 b5 b6 b7 b8:ℕ) :
 zfv M cap c b1 b2 b3 b4 b5 b6 b7 b8 =
  jJ M cap c true [b1,b2,b3,b4,b5,b6,b7,b8]:=rfl
lemma zao {α : Type*} [DecidableEq α] (f : α -> ℕ) (target:ℕ) :
 ∀ (L:W α) (acc:ℕ),L.Nodup ->
  qX target (L.map f) acc=acc+#(L.toFinset.filter fun x=>f x=target)
 | [],acc,_=>by simp [qX]
 | x::xs,acc,hnd=>by
  classical
  rcases yP.1 hnd with ⟨hx_not,hxs_nd⟩;simp only [yG,qX,zg,yO,yv];rw [zao f target xs _ hxs_nd]
  by_cases hfx:f x=target
  . rw [yp hfx,ym (by simp [hx_not])];have hbeq:Nat.beq (f x) target=true:=jb.2 hfx;rw [hbeq,yp rfl];change acc+1+_ = _;omega
  . rw [yq hfx]
    have hne:Nat.beq (f x) target=false:=by cases hb:Nat.beq (f x) target with | false=>rfl | true=>exact (hfx (jb.1 hb)).elim
    rw [hne,yq (by decide)]
lemma zad {α : Type*} [DecidableEq α] (M:ℕ) (f : α -> ℕ) (h0:ℕ) :
 ∀ (L:W α) (h1:ℕ),L.Nodup ->
  jQ M h0 (L.map f) h1=h1+#(L.toFinset.filter fun x=>(2*f x)%M=h0)
 | [],h1,_=>by simp [jQ]
 | x::xs,h1,hnd=>by
  classical
  rcases yP.1 hnd with ⟨hx_not,hxs_nd⟩;simp only [yG,jQ,zg,yO,yv];rw [zad M f h0 xs _ hxs_nd]
  by_cases hfx:(2*f x)%M=h0
  . rw [yp hfx,ym (by simp [hx_not])];have hbeq:Nat.beq (Nat.mod (Nat.mul 2 (f x)) M) h0=true:=jb.2 hfx;rw [hbeq,yp rfl];change h1+1+_ = _;omega
  . rw [yq hfx]
    have hne:Nat.beq (Nat.mod (Nat.mul 2 (f x)) M) h0=false:=by
     cases hb:Nat.beq (Nat.mod (Nat.mul 2 (f x)) M) h0 with | false=>rfl | true=>exact (hfx (jb.1 hb)).elim
    rw [hne,yq (by decide)]
lemma zfd {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N)
 (sB z:K N) {c:ℕ} (hc:c< M) :
 z.val%M=(sB.val%M+M - c)%M↔(sB - z).val%M=c:=by
 let _:NeZero M:=⟨by omega⟩;rw [zl hN hM hd sB z];have h3:z.val%M< M:=mod_lt _ hM;constructor
 . intro hz;rw [hz]
   have h0:((sB.val%M+M - (sB.val%M+M - c)%M:ℕ):K M)=(c:K M):=by
    have h4:(sB.val%M+M - c)%M≤ sB.val%M+M:=by
     have:=mod_lt (sB.val%M+M - c) hM;omega
    rw [cast_sub h4,ZMod.natCast_mod,cast_sub (by omega:c≤ sB.val%M+M)];ring
   have h2:=(yY _ _ M).1 h0;rwa [yu hc] at h2
 . intro hsz
   have h0:((z.val%M:ℕ):K M)=((sB.val%M+M - c:ℕ):K M):=by
    have h1:((sB.val%M+M - z.val%M:ℕ):K M)=(c:K M):=by
     rw [yY,hsz,yu hc]
    rw [cast_sub (by omega:z.val%M≤ sB.val%M+M)] at h1;rw [cast_sub (by omega:c≤ sB.val%M+M)];linear_combination -h1
   have h2:=(yY _ _ M).1 h0;rwa [yu h3] at h2
lemma jX {N M R cap c:ℕ} [NeZero N]
 (hN:0< N) (hM:0< M) (hR:0< R) (h10:Coprime M R) (h7:M*R∣N)
 (hcap:N / (M*R)≤ cap) {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (h0:(0:K N)∈A) (hAR:∀ x∈A,R∣x.val)
 {B:J (K N)} (hB:B=A.erase 0) (h9:#B≤ 8)
 (h3:Bool) (h8:h3=true->4≤ #B)
 (L:W (K N)) (h4:L.Nodup) (h6:L.toFinset=B)
 (h5:jJ M cap c h3 (L.map fun x=>x.val%M)=true):False:=by
 classical
 have hdM:M∣N:=(yo M R).trans h7;have hdR:R∣N:=(yn R M).trans h7
 have hBA:B⊆A:=by rw [hB];exact erase_subset 0 A
 unfold jJ at h5
 by_cases hcM:blt c M=true
 . rw [yp hcM] at h5;simp only [zg] at h5
   have hcM':c< M:=by rw [blt_eq] at hcM;exact hcM
   have h23:L.length=#B:=by rw [← h6,List.toFinset_card_of_nodup h4]
   have hp0:=jT hN hM hdM L h4 (by omega)
   have h16:∀ k< M,#(L.toFinset.powerset.filter fun S=>(∑ w∈S,w).val%M=k)+2*(L.map fun x=>x.val%M).length< 512:=by
    intro k _
    have h1:#(L.toFinset.powerset.filter fun S=>(∑ w∈S,w).val%M=k)≤ 2 ^ #B:=by
     rw [h6];exact (yD _ _).trans (by rw [Finset.card_powerset])
    have h24:2 ^ #B≤ 2 ^ 8:=Nat.pow_le_pow_right (by omega) h9;rw [yQ];omega
   have h19:qL (Nat.pow 512 M) (L.map fun x=>x.val%M) 1=jm M (L.map fun x=>x.val%M) :=
    zP M _ 1
   have h17:zY M (L.map fun x=>x.val%M) 0=(L.map fun x=>x.val%M).foldl (· + ·) 0%M :=
    z5 M _ 0
   have hgt:cap< qE (qC M ((L.map fun x=>x.val%M).foldl (· + ·) 0%M) h3
    (L.map fun x=>x.val%M) (jm M (L.map fun x=>x.val%M))) c:=by
    have h18:=qB M ((L.map fun x=>x.val%M).foldl (· + ·) 0%M) c hM hcM' h3
     (L.map fun x=>x.val%M) _ (jm M (L.map fun x=>x.val%M)) hp0 h16
    rw [h19,h17] at h5
    change (if blt cap (qE (jm M (L.map fun x=>x.val%M)) c) then true
     else blt cap (qH M c (((L.map fun x=>x.val%M).foldl (· + ·) 0%M+M - c)%M) h3
      (L.map fun x=>x.val%M) (qE (jm M (L.map fun x=>x.val%M)) c)))=true at h5
    rw [← h18]
    by_cases hbase:blt cap (qE (jm M (L.map fun x=>x.val%M)) c)=true
    . rw [blt_eq] at hbase;exact lt_of_lt_of_le hbase (zeu _ _ _ _ _ _)
    . rw [yq hbase,blt_eq] at h5;exact h5
   have h11:∀ S:J (K N),S⊆B->R∣(∑ z∈S,z).val:=by
    intro S hSB
    induction S using Finset.induction_on with
    | empty=>simp
    | insert x S' hx ih =>
     rw [sum_insert hx];have hxR:(x).val%R=0:=mod_eq_zero_of_dvd (hAR x (hBA (hSB (by simp))))
     have hS'R:(∑ z∈S',z).val%R=0 :=
      mod_eq_zero_of_dvd (ih (fun z hz=>hSB (mem_insert_of_mem hz)))
     exact yl (by rw [zf hN hR hdR,hxR,hS'R];simp)
   have h12:∀ x∈B,R∣(2*x).val:=fun x hx=>by
    have hxR:x.val%R=0:=mod_eq_zero_of_dvd (hAR x (hBA hx));exact yl (by rw [qj hN hR hdR,hxR];simp)
   have h14:∀ (S:J (K N)),(∀ z∈S,R∣z.val) ->
    #(S.filter fun z=>z.val%M=c)≤ cap:=by
    intro S hSR
    have h25:S.filter (fun z=>z.val%M=c) ⊆
     Finset.univ.filter (fun z:K N=>z.val%M=c/\z.val%R=0):=by
     intro z hz;rcases ya.1 hz with ⟨hzS,hzc⟩;exact ya.2 ⟨yL _,hzc,mod_eq_zero_of_dvd (hSR z hzS)⟩
    have hle:=yC h25;rw [qD hM hR h10 h7 hcM' hR] at hle;omega
   cases h3 with
   | true =>
    rw [zW _ _ hM] at hgt;have hp:=(zdk hN hM hdM hv hinj2 h0 hB (h8 rfl) h9 L h4 h6).2;rw [qz hp hcM'] at hgt
    have hSR:∀ z∈(B.powerset.image fun S => ∑ w∈S,w)∪(B.image fun x=>2*x) ∪
     (B.image fun x=>(∑ w∈B,w) - 2*x),R∣z.val:=by
     intro z hz;rcases yx.1 hz with hz12 | hz3
     . rcases yx.1 hz12 with hz1 | hz2
       . rcases yf.1 hz1 with ⟨S,hS,rfl⟩;exact h11 S (mem_powerset.1 hS)
       . rcases yf.1 hz2 with ⟨x,hx,rfl⟩;exact h12 x hx
     . rcases yf.1 hz3 with ⟨x,hx,rfl⟩;have h26:(∑ w∈B,w).val%R=0:=mod_eq_zero_of_dvd (h11 B (Finset.Subset.refl _));have h2R:(2*x).val%R=0:=mod_eq_zero_of_dvd (h12 x hx);exact yl (by rw [zl hN hR hdR,h26,h2R];simp)
    have hle:=h14 _ hSR;omega
   | false =>
    rw [zar] at hgt;let h13:=B.powerset.image (fun S => ∑ w∈S,w);let S_2:=B.image (fun x=>2*x)
    have h22:Disjoint h13 S_2:=by
     rw [yd];intro y hy1 hy2;rcases yf.1 hy1 with ⟨S,hS,rfl⟩;rcases yf.1 hy2 with ⟨x,hx,hEq⟩;exact qJ hv hinj2 h0 hB hx (mem_powerset.1 hS) hEq
    have h23:L.length=#B:=by rw [← h6,List.toFinset_card_of_nodup h4]
    have hp0:=jT hN hM hdM L h4 (by omega);rw [h6] at hp0;let f0:=fun k=>#(B.powerset.filter fun S=>(∑ w∈S,w).val%M=k);let g1:K N -> ℕ := fun x=>(2*x).val%M
    have h20:∀ k< M,f0 k+#((∅∪L.toFinset).filter fun x=>g1 x=k)< 512:=by
     intro k _
     have h1:f0 k≤ 2 ^ #B :=
      (yD _ _).trans (by rw [Finset.card_powerset])
     have h2:#((∅∪L.toFinset).filter fun x=>g1 x=k)≤ #B:=by
      rw [empty_union,h6];exact yD _ _
     have h24:2 ^ #B≤ 2 ^ 8:=Nat.pow_le_pow_right (by omega) h9;omega
    have hp1:=zbv hM g1 (fun x=>mod_lt _ hM) L ∅ f0
     (jm M (L.map fun x=>x.val%M)) h4 (by simp) h20 (by simpa using hp0)
    rw [empty_union,h6] at hp1
    have h15:(L.map fun x=>x.val%M).foldl (fun a b=>jk a ((2*b)%M))
     (jm M (L.map fun x=>x.val%M)) =
     L.foldl (fun a x=>jk a (g1 x)) (jm M (L.map fun x=>x.val%M)):=by
     rw [zb0];congr 1;funext a x;exact congrArg (jk a) (qj hN hM hdM x).symm
    rw [h15] at hgt;rw [qz hp1 hcM'] at hgt
    have h21:#((h13∪S_2).filter fun z=>z.val%M=c) =
     f0 c+#(B.filter fun x=>g1 x=c):=by
     rw [filter_union,yz (Finset.disjoint_filter_filter h22)]
     have h1:#(h13.filter fun z=>z.val%M=c)=f0 c:=by
      rw [filter_image]
      exact yA ((zc5 hv h0 hB).mono
       (coe_subset.2 (yK _ _)))
     have h2:#(S_2.filter fun z=>z.val%M=c)=#(B.filter fun x=>g1 x=c):=by
      rw [filter_image]
      exact yA (hinj2.mono (coe_subset.2
       ((yK _ _).trans hBA)))
     rw [h1,h2]
    have hSR:∀ z∈h13∪S_2,R∣z.val:=by
     intro z hz;rcases yx.1 hz with hz1 | hz2
     . rcases yf.1 hz1 with ⟨S,hS,rfl⟩;exact h11 S (mem_powerset.1 hS)
     . rcases yf.1 hz2 with ⟨x,hx,rfl⟩;exact h12 x hx
    have hle:=h14 (h13∪S_2) hSR;rw [h21] at hle;omega
 . rw [yq hcM] at h5;cases h5
lemma zdu {N M R cap c:ℕ} [NeZero N]
 (hN:0< N) (hM:0< M) (hR:0< R) (h7:Coprime M R) (h5:M*R∣N)
 (h8:N / (M*R)≤ cap) {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (h0:(0:K N)∈A) (h9:∀ x∈A,R∣x.val)
 {B:J (K N)} (hB:B=A.erase 0)
 (hB6:6≤ #B) (h6:#B≤ 8)
 (L:W (K N)) (h2:L.Nodup) (h4:L.toFinset=B)
 (h3:zet M cap c (L.map fun x=>x.val%M)=true):False:=by
 classical
 have hdM:M∣N:=(yo M R).trans h5;have hdR:R∣N:=(yn R M).trans h5;unfold zet at h3
 by_cases hcM:blt c M=true
 . rw [yp hcM] at h3;simp only [zg,zE] at h3
   have hcM':c< M:=by rw [blt_eq] at hcM;exact hcM
   have hlen:L.length=#B:=by rw [← h4,List.toFinset_card_of_nodup h2]
   have hp0:=jT hN hM hdM L h2 (by omega)
   have h13:∀ k< M,#(L.toFinset.powerset.filter fun S=>(∑ w∈S,w).val%M=k)+2*(L.map fun x=>x.val%M).length< 512:=by
    intro k _
    have h1:#(L.toFinset.powerset.filter fun S=>(∑ w∈S,w).val%M=k)≤ 2 ^ #B:=by
     rw [h4];exact (yD _ _).trans (by rw [Finset.card_powerset])
    have hpow:2 ^ #B≤ 2 ^ 8:=Nat.pow_le_pow_right (by omega) h6;rw [yQ];omega
   have h17:qL (Nat.pow 512 M) (L.map fun x=>x.val%M) 1=jm M (L.map fun x=>x.val%M) :=
    zP M _ 1
   have h14:zY M (L.map fun x=>x.val%M) 0=(L.map fun x=>x.val%M).foldl (· + ·) 0%M :=
    z5 M _ 0
   have h10:=qB M ((L.map fun x=>x.val%M).foldl (· + ·) 0%M) c hM hcM' true
    (L.map fun x=>x.val%M) _ (jm M (L.map fun x=>x.val%M)) hp0 h13
   rw [zW _ _ hM] at h10;have h11:=zdk hN hM hdM hv hinj2 h0 hB (by omega) h6 L h2 h4;dsimp only at h11;have h15:=h11.1;have h16:=h11.2;rw [h17,h14] at h3
   change zax M cap ((L.map fun x=>x.val%M).foldl (· + ·) 0%M) c
    ((((L.map fun x=>x.val%M).foldl (· + ·) 0%M)+M - c)%M)
    (qH M c ((((L.map fun x=>x.val%M).foldl (· + ·) 0%M)+M - c)%M) true
     (L.map fun x=>x.val%M) (qE (jm M (L.map fun x=>x.val%M)) c))
    ((if c==0 then 1 else 0)+qX c (L.map fun x=>x.val%M) 0+jQ M c (L.map fun x=>x.val%M) 0)
    ((if c==((L.map fun x=>x.val%M).foldl (· + ·) 0%M) then 1 else 0) +
     qX ((((L.map fun x=>x.val%M).foldl (· + ·) 0%M)+M - c)%M) (L.map fun x=>x.val%M) 0 +
     jQ M ((((L.map fun x=>x.val%M).foldl (· + ·) 0%M)+M - c)%M) (L.map fun x=>x.val%M) 0)
    (L.map fun x=>x.val%M).length (L.map fun x=>x.val%M) (L.map fun x=>x.val%M).length 0 0=true at h3
   rw [h10,qz h16 hcM',h15,yQ] at h3
   rw [zao (fun x:K N=>x.val%M) c L 0 h2,
    zad M (fun x:K N=>x.val%M) c L 0 h2,
    zao (fun x:K N=>x.val%M) _ L 0 h2,
    zad M (fun x:K N=>x.val%M) _ L 0 h2,
    h4,zero_add,zero_add,zero_add,zero_add] at h3
   have hf1:(B.filter fun x=>(2*(x.val%M))%M=c) =
    (B.filter fun x=>(2*x).val%M=c):=by
    ext x;simp only [ya,qj hN hM hdM]
   have hf2:(B.filter fun x=>x.val%M=((∑ z∈B,z).val%M+M - c)%M) =
    (B.filter fun x=>((∑ z∈B,z) - x).val%M=c):=by
    ext x;simp only [ya,zfd hN hM hdM _ x hcM']
   have hf3:(B.filter fun x=>(2*(x.val%M))%M=((∑ z∈B,z).val%M+M - c)%M) =
    (B.filter fun x=>((∑ z∈B,z) - 2*x).val%M=c):=by
    ext x;simp only [ya];rw [← qj hN hM hdM x,zfd hN hM hdM _ (2*x) hcM']
   rw [hf1,hf2,hf3] at h3
   have h12:#(Finset.univ.filter fun z:K N=>z.val%M=c/\z.val%R=0)≤ cap:=by
    rw [qD hM hR h7 h5 hcM' hR];exact h8
   exact zf8 hN hM hdM hR hdR h12 hcM' hv hinj2 h0 h9 hB hB6 L h2 h4 h3
 . rw [yq hcM] at h3;cases h3
lemma zfw {α : Type*} (f : α -> ℕ):∀ (i:ℕ) (L:W α) (hi:i< L.length),
 zcd i (L.map f)=f (L[i]'hi)
 | _,[],h=>by simp at h
 | 0,x::_,_=>rfl
 | i+1,_::xs,h=>zfw f i xs (by simp at h;omega)
def zo {α : Type*}:ℕ -> ℕ -> W α -> W α
 | _,_,[]=>[]
 | ai,idx,x::xs =>
  if idx==ai then zo ai (idx+1) xs
  else x::zo ai (idx+1) xs
lemma q5 {N M:ℕ} (hN:0< N) (hM:0< M) (hd:M∣N)
 (x0:K N):∀ (ai idx:ℕ) (L:W (K N)),
 jx M (x0.val%M) ai idx (L.map fun x=>x.val%M) =
  (zo ai idx L).map (fun x=>(x - x0).val%M)
 | _,_,[]=>rfl
 | ai,idx,x::xs=>by
  simp only [yG,jx,zo,zg]
  by_cases hEq:idx=ai
  . subst hEq;have hb1:Nat.beq idx idx=true:=jb.2 rfl;rw [hb1,yp rfl,beq_self_eq_true,yp rfl];exact q5 hN hM hd x0 idx (idx+1) xs
  . have hb1:Nat.beq idx ai=false:=by cases hb:Nat.beq idx ai with | false=>rfl | true=>exact (hEq (jb.1 hb)).elim
    have hb2:(idx==ai)=false:=by rw [← zE];exact hb1
    rw [hb1,yq (by decide),hb2,yq (by decide)];simp only [yG];change (x.val%M+M - x0.val%M)%M::_ = _;rw [zl hN hM hd x x0,q5 hN hM hd x0 ai (idx+1) xs]
lemma z7 {α : Type*} [DecidableEq α] :
 ∀ (ai idx:ℕ) (L:W α),L.Nodup ->
  (zo ai idx L).Nodup /\
  (∀ (h3:idx≤ ai) (h0:ai< idx+L.length),
   (zo ai idx L).toFinset=L.toFinset.erase (L[ai - idx]'(by omega))) /\
  (ai< idx->zo ai idx L=L)
 | _,_,[],_=>⟨List.nodup_nil,fun _ h=>by simp at h;omega,fun _=>rfl⟩
 | ai,idx,x::xs,hnd=>by
  rcases yP.1 hnd with ⟨hx_not,hxs_nd⟩;have ih:=z7 ai (idx+1) xs hxs_nd;simp only [zo]
  by_cases hEq:idx=ai
  . subst hEq;simp only [beq_self_eq_true,yk]
    have h0:idx< idx+1:=by omega
    have hxs_eq:zo idx (idx+1) xs=xs:=ih.2.2 h0;rw [hxs_eq]
    refine ⟨hxs_nd,fun _ _ => ?_,fun h=>by omega⟩
    simp only [Nat.sub_self,List.getElem_cons_zero,yO];ext z;simp only [ye,yw,yc];constructor
    . intro hz;exact ⟨fun h=>hx_not (h▸hz),inr hz⟩
    . rintro ⟨hne,rfl | hz⟩
      . exact (hne rfl).elim
      . exact hz
  . have hne:(idx==ai)=false:=by rw [beq_eq_false_iff_ne];exact hEq
    rw [hne];simp only [yg,yj]
    have hsub_mem:∀ z∈zo ai (idx+1) xs,z∈xs:=by
     intro z hz
     have h7:∀ k (ys:W α),k+ys.length≤ ai->zo ai k ys=ys:=by
      intro k ys;induction ys generalizing k with
      | nil=>intro _;rfl
      | cons y ys' ihy =>
       intro hk;simp only [zo]
       have hne':(k==ai)=false:=by rw [beq_eq_false_iff_ne];simp only [length_cons] at hk;omega
       rw [hne'];simp only [yg,yj];exact congrArg (y :: ·) (ihy (k+1) (by simp only [length_cons] at hk;omega))
     by_cases h1:ai< idx+1
     . rw [ih.2.2 h1] at hz;exact hz
     . by_cases h2:ai< idx+1+xs.length
       . have hz':z∈(zo ai (idx+1) xs).toFinset:=yc.2 hz;rw [ih.2.1 (by omega) h2] at hz';exact yc.1 (mem_of_mem_erase hz')
       . rw [h7 (idx+1) xs (by omega)] at hz;exact hz
    refine ⟨yP.2 ⟨fun h=>hx_not (hsub_mem x h),ih.1⟩,fun h3 h0 => ?_,fun h0 => ?_⟩
    . have hlt':ai< idx+(xs.length+1):=by simpa only [length_cons] using h0
      have h4:ai - idx=(ai - (idx+1))+1:=by omega
      have h6:(x::xs)[ai - idx]'(by simpa only [length_cons] using (by omega:ai - idx< xs.length+1)) =
       xs[ai - (idx+1)]'(by omega):=by
       simp only [h4,List.getElem_cons_succ]
      rw [h6,yO,ih.2.1 (by omega) (by omega),yO]
      have h5:x≠xs[ai - (idx+1)]'(by omega) :=
       fun h=>hx_not (h▸yS _)
      ext z;simp only [yw,ye,yc];constructor
      . rintro (rfl | ⟨h1,h2⟩)
        . exact ⟨h5,inl rfl⟩
        . exact ⟨h1,inr h2⟩
      . rintro ⟨h1,rfl | h2⟩
        . exact inl rfl
        . exact inr ⟨h1,h2⟩
    . exact congrArg (x :: ·) (ih.2.2 (by omega))
lemma zae {N M R:ℕ} (hN:0< N) (hM:0< M) (h4:M∣N)
 (hR:0< R) (h5:R∣N) {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 {rv:ℕ} (h1:∀ x∈A,x.val%R=rv)
 (L:W (K N)) (h6:L.Nodup) (h2:L.toFinset=A)
 {ai:ℕ} (h3:ai< L.length) :
 let x0:=L[ai]
 let h0:=A.image (fun x=>x+(-x0))
 let B:=h0.erase 0
 let L_B:=(zo ai 0 L).map (fun x=>x - x0)
 IsValidMod h0/\Set.InjOn (fun x=>2*x) (h0:Set (K N)) /\
 (0:K N)∈h0/\(∀ z∈h0,R∣z.val) /\
 #B=#A - 1/\L_B.Nodup/\L_B.toFinset=B /\
 L_B.map (fun x=>x.val%M)=jx M (zcd ai (L.map fun x=>x.val%M)) ai 0 (L.map fun x=>x.val%M):=by
 classical
 dsimp only;set x0:=L[ai];have h17:x0∈A:=h2▸yc.2 (yS h3);let h0:=A.image (fun x=>x+(-x0));have h13:IsValidMod h0:=jB hv (-x0);have h7:Set.InjOn (fun x=>2*x) (h0:Set (K N)):=zV hinj2 (-x0);have h9:(0:K N)∈h0:=yf.2 ⟨x0,h17,by ring⟩
 have h18:∀ z∈h0,R∣z.val:=by
  intro z hz;rcases yf.1 hz with ⟨x,hxA,rfl⟩
  have:x + -x0=x - x0:=by ring
  rw [this]
  refine yl ?_
  rw [zl hN hR h5,h1 x hxA,h1 x0 h17]
  have hlt:rv< R:=by rw [← h1 x hxA];exact mod_lt _ hR
  have:rv+R - rv=R:=by omega
  rw [this,mod_self]
 have h8:#h0=#A :=
  card_image_of_injective _ (fun x y h=>add_right_cancel h)
 have h14:#(h0.erase 0)=#A - 1:=by
  rw [yB h9,h8]
 have h12:=z7 ai 0 L h6
 have h10:(zo ai 0 L).toFinset=A.erase x0:=by
  simpa only [Nat.sub_zero,h2] using h12.2.1 (zero_le ai) (by omega)
 let L_B:=(zo ai 0 L).map (fun x=>x - x0);have h19:L_B.Nodup:=h12.1.map (fun x y h=>sub_left_inj.1 h)
 have h15:L_B.toFinset=h0.erase 0:=by
  ext z;simp only [L_B,h0,yc,yI,ye,yf]
  have h11:∀ x,x∈zo ai 0 L↔x≠x0/\x∈A:=by
   intro x
   have:=Finset.ext_iff.1 h10 x
   simpa only [yc,ye] using this
  constructor
  . rintro ⟨x,hxD,rfl⟩
    rcases (h11 x).1 hxD with ⟨hxne,hxA⟩;exact ⟨sub_ne_zero.2 hxne,x,hxA,by ring⟩
  . rintro ⟨hz0,x,hxA,rfl⟩
    refine ⟨x,(h11 x).2 ⟨fun h=>hz0 (by rw [h];ring),hxA⟩,by ring⟩
 have h16:L_B.map (fun x=>x.val%M) =
  jx M (zcd ai (L.map fun x=>x.val%M)) ai 0 (L.map fun x=>x.val%M):=by
  rw [zfw (fun x:K N=>x.val%M) ai L h3,q5 hN hM h4 x0 ai 0 L];simp [L_B,List.map_map]
 exact ⟨h13,h7,h9,h18,h14,h19,h15,h16⟩
lemma ju {N M cap ai c:ℕ} [NeZero N]
 (hN:0< N) (hM:0< M) (h2:M∣N) (h3:N / M≤ cap)
 {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N))) (hA9:#A=9)
 (L:W (K N)) (h4:L.Nodup) (h5:L.toFinset=A)
 (h1:zz M cap ai c (L.map fun x=>x.val%M)=true):False:=by
 unfold zz at h1;simp only [zg,qr,yQ] at h1
 by_cases hai:blt ai L.length=true
 . rw [yp hai] at h1
   have hai':ai< L.length:=by rw [blt_eq] at hai;exact hai
   have h6:=zae hN hM h2 (by decide:0< 1) (one_dvd N) hv hinj2
    (rv:=0) (fun _ _=>mod_one _) L h4 h5 hai'
   rcases h6 with ⟨hAv,hAinj2,h0,hAR,hBc,hLBnd,hLBfin,hLBmap⟩;rw [← hLBmap] at h1
   cases hEq:(List.map (fun x=>x - L[ai]) (zo ai 0 L)).map (fun x=>x.val%M) with
   | nil=>rw [hEq] at h1;simp at h1
   | cons b1 r1 =>
    rw [hEq] at h1
    match r1 with
    | [b2,b3,b4,b5,b6,b7,b8] =>
     dsimp only at h1;rw [zbo,← hEq] at h1
     exact jX hN hM (by decide:0< 1) (coprime_one_right M)
      (by simpa using h2) (by simpa using h3) hAv hAinj2 h0 hAR rfl (by omega) true
      (fun _=>by omega) _ hLBnd hLBfin h1
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_]
    | _::_::_::_::_::_::_::_::_=>simp at h1
 . rw [yq hai] at h1;cases h1
lemma zaf {N M R cap ai c rv:ℕ} [NeZero N]
 (hN:0< N) (hM:0< M) (hR:0< R) (h3:Coprime M R) (h2:M*R∣N)
 (h4:N / (M*R)≤ cap)
 {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N)))
 (hA7:7≤ #A) (hA9:#A≤ 9) (h5:∀ x∈A,x.val%R=rv)
 (L:W (K N)) (h6:L.Nodup) (h7:L.toFinset=A)
 (h1:qN M cap ai c (L.map fun x=>x.val%M)=true):False:=by
 unfold qN at h1;simp only [zg,qr,yQ] at h1
 by_cases hai:blt ai L.length=true
 . rw [yp hai] at h1
   have hai':ai< L.length:=by rw [blt_eq] at hai;exact hai
   have h8:M∣N:=(yo M R).trans h2;have h9:R∣N:=(yn R M).trans h2;have hst:=zae hN hM h8 hR h9 hv hinj2 h5 L h6 h7 hai';rcases hst with ⟨hAv,hAinj2,h0,hAR,hBc,hLBnd,hLBfin,hLBmap⟩;rw [← hLBmap] at h1;exact zdu hN hM hR h3 h2 h4 hAv hAinj2 h0 hAR rfl (by omega) (by omega) _ hLBnd hLBfin h1
 . rw [yq hai] at h1;cases h1
lemma zag {N M cap ai c:ℕ} [NeZero N]
 (hN:0< N) (hM:0< M) (hdM:M∣N) (hcap:N / M≤ cap)
 {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N))) (hA9:#A=9)
 (L:W (K N)) (hnd:L.Nodup) (hLA:L.toFinset=A)
 (hchk:qN M cap ai c (L.map fun x=>x.val%M)=true):False :=
 zaf hN hM (by decide:0< 1) (coprime_one_right M)
  (by simpa using hdM) (by simpa using hcap) hv hinj2 (by omega) (by omega)
  (rv:=0) (fun _ _=>mod_one _) L hnd hLA hchk
lemma zp {N M R cap ai c rv:ℕ} [NeZero N]
 (hN:0< N) (hM:0< M) (hR:0< R) (h6:Coprime M R) (h2:M*R∣N)
 (h7:N / (M*R)≤ cap)
 {A:J (K N)} (hv:IsValidMod A)
 (hinj2:Set.InjOn (fun x=>2*x) (A:Set (K N))) (hA9:#A≤ 9)
 (h8:∀ x∈A,x.val%R=rv)
 (L:W (K N)) (h3:L.Nodup) (h4:L.toFinset=A)
 (h1:qn M cap ai c (L.map fun x=>x.val%M)=true):False:=by
 unfold qn at h1;simp only [zg,qr,yQ] at h1
 by_cases hcond:(blt ai L.length&&ble 4 L.length)=true
 . rw [yp hcond] at h1;rw [yJ] at hcond
   have hai':ai< L.length:=by rw [blt_eq] at hcond;exact hcond.1
   have hlen4:4≤ L.length:=yX hcond.2
   have hlenA:L.length=#A:=by rw [← h4,List.toFinset_card_of_nodup h3]
   have h9:M∣N:=(yo M R).trans h2;have hdR:R∣N:=(yn R M).trans h2;have hst:=zae hN hM h9 hR hdR hv hinj2 h8 L h3 h4 hai';rcases hst with ⟨hAv,hAinj2,h0,hAR,hBc,hLBnd,hLBfin,hLBmap⟩
   change jJ M cap c (ble 5 L.length)
    (jx M (zcd ai (L.map fun x=>x.val%M)) ai 0 (L.map fun x=>x.val%M))=true at h1
   rw [← hLBmap] at h1
   exact jX hN hM hR h6 h2 h7 hAv hAinj2 h0 hAR rfl
    (by omega) (ble 5 L.length) (fun h5=>by have:=yX h5;omega)
    _ hLBnd hLBfin h1
 . rw [yq hcond] at h1;cases h1
lemma qc {C:qa} (h:ja C=true) :
 0< C.N/\(C.q=5\/C.q=7)/\(C.r=7\/C.r=11\/C.r=13) /\
 C.N%2=0/\qy (C.N / 2) 8=false /\
 C.mF=6*C.q*C.r/\C.mF∣C.N /\
 C.cF=C.N / C.mF/\(C.cF=1\/C.cF=2) /\
 (C.aO=true\/C.N=C.mF):=by
 unfold ja at h;simp only [yJ,or_eq_true,beq_iff_eq,blt_eq] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩
 exact ⟨h1,h2,h3.elim (fun h=>h.elim inl (fun h=>inr (inl h))) (fun h=>inr (inr h)),
  h4,by simpa using h5,h6,yl h7,h8,h9,h10⟩
lemma zew {C:qa} (h:ja C=true)
 {p:ℕ} (hp:p.Prime) (hd:p∣C.N) :
 p=2\/p=3\/p=C.q\/p=C.r:=by
 have h5:0< C.N:=(qc h).1;have hq:C.q=5\/C.q=7:=(qc h).2.1;have hr:C.r=7\/C.r=11\/C.r=13:=(qc h).2.2.1;have hple:p≤ C.N:=le_of_dvd h5 hd;unfold ja at h;simp only [yJ] at h
 have h0:=all_eq_true.1 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p
  (List.mem_range.2 (by omega))
 have h8:1< p:=hp.one_lt;have h7:C.N%p=0:=mod_eq_zero_of_dvd hd
 have h6:blt 1 p=true/\(C.N%p==0)=true :=
  ⟨by rw [blt_eq];exact h8,beq_iff_eq.2 h7⟩
 rw [yp h6] at h0;simp only [or_eq_true,beq_iff_eq] at h0
 have h1:C.q.Prime:=by rcases hq with hq | hq <;> rw [hq] <;> decide
 have h4:C.r.Prime:=by rcases hr with hr | hr | hr <;> rw [hr] <;> decide
 rcases h0 with ((h2 | h3) | hq') | hr'
 . exact inl ((Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 2) hp).1 (yl h2)).symm
 . exact inr (inl ((Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 3) hp).1 (yl h3)).symm)
 . exact inr (inr (inl ((Nat.prime_dvd_prime_iff_eq h1 hp).1 (yl hq')).symm))
 . exact inr (inr (inr ((Nat.prime_dvd_prime_iff_eq h4 hp).1 (yl hr')).symm))
lemma jh {C:qa} (h:ja C=true) :
 Coprime 6 C.q/\Coprime (6*C.q) C.r /\
 (C.c2qA%2=1/\C.c2qA%C.q=0/\C.c2qB%2=0/\C.c2qB%C.q=1) /\
 (C.c3qA%3=1/\C.c3qA%C.q=0/\C.c3qB%3=0/\C.c3qB%C.q=1) /\
 (C.c6qA%6=1/\C.c6qA%C.q=0/\C.c6qB%6=0/\C.c6qB%C.q=1) /\
 (C.c6rA%6=1/\C.c6rA%C.r=0/\C.c6rB%6=0/\C.c6rB%C.r=1) /\
 (C.cfA%6=1/\C.cfA%C.q=0/\C.cfA%C.r=0 /\
  C.cfB%6=0/\C.cfB%C.q=1/\C.cfB%C.r=0 /\
  C.cfC%6=0/\C.cfC%C.q=0/\C.cfC%C.r=1):=by
 unfold ja at h;simp only [yJ,beq_iff_eq] at h
 exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
  h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
  ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.1.2,
   h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2⟩,
  ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.1.2,
   h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2⟩,
  ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1,h.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.1.2,
   h.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2⟩,
  ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1,h.1.1.1.1.1.1.1.1.1.1.1.1.2.1.1.2,
   h.1.1.1.1.1.1.1.1.1.1.1.1.2.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.2.2⟩,
  ⟨h.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1.1.1.1.1.1,h.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1.1.1.1.1.2,
   h.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1.1.1.2,
   h.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.2.1.1.1.2,
   h.1.1.1.1.1.1.1.1.1.1.1.2.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.2.1.2,
   h.1.1.1.1.1.1.1.1.1.1.1.2.2⟩⟩
lemma zu {C:qa} (h:ja C=true) :
 (jt C%6=0/\jt C%C.q=1) /\
 (∀ s,0< s->s< C.q->Coprime (jE C s) C.N/\jE C s%6=1/\jE C s%C.q=s) /\
 (js C%(6*C.q)=0/\js C%C.r=1) /\
 (∀ s,0< s->s< C.r->Coprime (jz C s) C.N/\jz C s%(6*C.q)=1/\jz C s%C.r=s) /\
 jp (C.N / 3) C.cp.ch1 C.cp.cf1=true /\
 jp (C.N / C.q) C.cp.ch2 C.cp.cf2=true /\
 jp (C.N / (3*C.q)) C.cp.ch3 C.cp.cf3=true /\
 jp (C.N / C.r) C.cp.ch4 C.cp.cf4=true /\
 jp (C.N / (3*C.r)) C.cp.ch5 C.cp.cf5=true /\
 jp (C.N / (C.q*C.r)) C.cp.ch6 C.cp.cf6=true /\
 jp (C.N / (3*C.q*C.r)) C.cp.ch7 C.cp.cf7=true:=by
 unfold ja at h;simp only [yJ] at h
 refine ⟨⟨beq_iff_eq.1 h.1.1.1.1.1.1.1.1.1.1.2.1,beq_iff_eq.1 h.1.1.1.1.1.1.1.1.1.1.2.2⟩,
  fun s hs0 hsq => ?_,
  ⟨beq_iff_eq.1 h.1.1.1.1.1.1.1.1.2.1,beq_iff_eq.1 h.1.1.1.1.1.1.1.1.2.2⟩,
  fun s hs0 hsr => ?_,
  h.1.1.1.1.1.1.2,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
 . have hq:=all_eq_true.1 h.1.1.1.1.1.1.1.1.1.2 s (List.mem_range.2 hsq)
   have h0:(s==0)=false:=by rw [beq_eq_false_iff_ne];omega
   rw [yq (by simp [h0])] at hq;simp only [yJ,beq_iff_eq] at hq;exact ⟨hq.1.1,hq.1.2,hq.2⟩
 . have hr:=all_eq_true.1 h.1.1.1.1.1.1.1.2 s (List.mem_range.2 hsr)
   have h0:(s==0)=false:=by rw [beq_eq_false_iff_ne];omega
   rw [yq (by simp [h0])] at hr;simp only [yJ,beq_iff_eq] at hr;exact ⟨hr.1.1,hr.1.2,hr.2⟩
lemma ze8 (n:ℕ):zfi (n%2) (n%3)=n%6:=by
 unfold zfi;have h:n%6< 6:=mod_lt n (by decide);have h2:n%2=(n%6)%2:=(ys n (by decide:2∣6)).symm;have h3:n%3=(n%6)%3:=(ys n (by decide:3∣6)).symm;rw [h2,h3]
 generalize n%6=k at h ⊢
 interval_cases k <;> rfl
lemma zbg {m1 m2 c1 c2 n:ℕ} (h0:Coprime m1 m2)
 (h3:c1%m1=1) (h4:c1%m2=0)
 (h5:c2%m1=0) (h6:c2%m2=1) :
 (c1*(n%m1)+c2*(n%m2))%(m1*m2)=n%(m1*m2):=by
 have h1:c1*(n%m1)+c2*(n%m2) ≡ n [MOD m1]:=by
  change (c1*(n%m1)+c2*(n%m2))%m1=n%m1
  rw [add_mod,mul_mod,h3,mod_mod,one_mul,mod_mod,
   mul_mod c2,h5,zero_mul,zero_mod,add_zero,mod_mod]
 have h2:c1*(n%m1)+c2*(n%m2) ≡ n [MOD m2]:=by
  change (c1*(n%m1)+c2*(n%m2))%m2=n%m2
  rw [add_mod,mul_mod c1,h4,zero_mul,zero_mod,zero_add,
   mul_mod c2,h6,mod_mod,one_mul,mod_mod,mod_mod]
 exact (yW h0).1 ⟨h1,h2⟩
lemma zea {C:qa} (h:ja C=true) (n:ℕ) :
 zd8 C (n%2) (n%C.q)=n%(2*C.q):=by
 have hp:=jh h;have h0:Coprime 2 C.q:=Coprime.coprime_dvd_left (by decide:2∣6) hp.1;exact zbg h0 hp.2.2.1.1 hp.2.2.1.2.1 hp.2.2.1.2.2.1 hp.2.2.1.2.2.2
lemma zgo {C:qa} (h:ja C=true) (n:ℕ) :
 zft C (n%3) (n%C.q)=n%(3*C.q):=by
 have hp:=jh h;have h0:Coprime 3 C.q:=Coprime.coprime_dvd_left (by decide:3∣6) hp.1;exact zbg h0 hp.2.2.2.1.1 hp.2.2.2.1.2.1 hp.2.2.2.1.2.2.1 hp.2.2.2.1.2.2.2
lemma zaz {C:qa} (h:ja C=true) (n:ℕ) :
 zU C (n%2) (n%3) (n%C.q)=n%(6*C.q):=by
 have hp:=jh h;unfold zU;rw [ze8];exact zbg hp.1 hp.2.2.2.2.1.1 hp.2.2.2.2.1.2.1 hp.2.2.2.2.1.2.2.1 hp.2.2.2.2.1.2.2.2
lemma zgp {C:qa} (h:ja C=true) (n:ℕ) :
 zd9 C (n%2) (n%3) (n%C.r)=n%(6*C.r):=by
 have hp:=jh h;have h0:Coprime 6 C.r:=Coprime.coprime_dvd_left (yo 6 C.q) hp.2.1;unfold zd9;rw [ze8];exact zbg h0 hp.2.2.2.2.2.1.1 hp.2.2.2.2.2.1.2.1 hp.2.2.2.2.2.1.2.2.1 hp.2.2.2.2.2.1.2.2.2
lemma zfx {C:qa} (h:ja C=true) (n:ℕ) :
 zc1 C (n%2) (n%3) (n%C.q) (n%C.r)=n%C.mF:=by
 have hp:=jh h;have hm:=(qc h).2.2.2.2.2.1;rcases hp.2.2.2.2.2.2 with ⟨fa6,faq,far,fb6,fbq,fbr,fc6,fcq,fcr⟩;unfold zc1;rw [ze8,hm]
 have h6:C.cfA*(n%6)+C.cfB*(n%C.q)+C.cfC*(n%C.r) ≡ n [MOD 6]:=by
  change (C.cfA*(n%6)+C.cfB*(n%C.q)+C.cfC*(n%C.r))%6=n%6
  rw [add_mod,add_mod (C.cfA*_),mul_mod C.cfA,fa6,mod_mod,one_mul,
   mul_mod C.cfB,fb6,zero_mul,zero_mod,add_zero,mod_mod,mod_mod,
   mul_mod C.cfC,fc6,zero_mul,zero_mod,add_zero,mod_mod]
 have hq:C.cfA*(n%6)+C.cfB*(n%C.q)+C.cfC*(n%C.r) ≡ n [MOD C.q]:=by
  change (C.cfA*(n%6)+C.cfB*(n%C.q)+C.cfC*(n%C.r))%C.q=n%C.q
  rw [add_mod,add_mod (C.cfA*_),mul_mod C.cfA,faq,zero_mul,zero_mod,zero_add,
   mul_mod C.cfB,fbq,mod_mod,one_mul,mod_mod,mod_mod,
   mul_mod C.cfC,fcq,zero_mul,zero_mod,add_zero,mod_mod]
 have hr:C.cfA*(n%6)+C.cfB*(n%C.q)+C.cfC*(n%C.r) ≡ n [MOD C.r]:=by
  change (C.cfA*(n%6)+C.cfB*(n%C.q)+C.cfC*(n%C.r))%C.r=n%C.r
  rw [add_mod,add_mod (C.cfA*_),mul_mod C.cfA,far,zero_mul,zero_mod,zero_add,
   mul_mod C.cfB,fbr,zero_mul,zero_mod,zero_mod,zero_add,
   mul_mod C.cfC,fcr,mod_mod,one_mul,mod_mod,mod_mod]
 have h0:=(yW hp.1).1 ⟨h6,hq⟩;exact (yW hp.2.1).1 ⟨h0,hr⟩
structure jf (C:qa) (A:J (K C.N)):Prop where
 hcard:#A=9
 hv:IsValidMod A
 hinj2:Set.InjOn (fun x=>2*x) (A:Set (K C.N))
 hnu:∀ a∈A,∀ b∈A,¬ IsUnit (b - a)
 hnc3:∃ a∈A,∃ b∈A,a.val%3≠b.val%3
 hncq:∃ a∈A,∃ b∈A,a.val%C.q≠b.val%C.q
 hncr:∃ a∈A,∃ b∈A,a.val%C.r≠b.val%C.r
lemma zQ {N p:ℕ} (hN:0< N) (hp:p.Prime) (hd:p∣N)
 {A:J (K N)} (h0:(0:K N)∈A)
 (h2:AddSubgroup.closure (A:Set (K N)) = ⊤) :
 ∃ a∈A,∃ b∈A,a.val%p≠b.val%p:=by
 let _:NeZero N:=⟨by omega⟩;let _:Fact p.Prime:=⟨hp⟩;by_contra hall;push Not at hall;let φ := ZMod.castHom hd (K p)
 have h5:AddSubgroup.closure (A:Set (K N))≤ φ.toAddMonoidHom.ker:=by
  apply (AddSubgroup.closure_le _).2;intro a ha
  have h3:(0:K N).val%p=0:=by simp
  have h4:a.val%p=0:=(hall a ha 0 h0).trans h3;change φ a=0;rw [← yF a,map_natCast];exact (ZMod.natCast_eq_zero_iff _ _).2 (yl h4)
 rw [h2] at h5;have h1:=h5 (show (1:K N)∈(⊤ : AddSubgroup (K N)) from trivial);change φ 1=0 at h1;exact one_ne_zero (by simpa only [map_one] using h1)
lemma zce {N:ℕ} (hN:0< N) (hNeven:N%2=0)
 (h0:qy (N / 2) 8=false) {A:J (K N)} (hcard:#A=9)
 (hv:IsValidMod A):Set.InjOn (fun x=>2*x) (A:Set (K N)):=by
 obtain ⟨M,rfl⟩:∃ M,N=2*M:=⟨N / 2,by omega⟩
 have h1:0< M:=by omega
 by_contra hnot;obtain ⟨_,_,_,hA'c,hA'v⟩:=zct h1 hv hnot;have h3:=zav 8 (le_refl 8) h1 hA'v (by omega)
 have h2:2*M / 2=M:=by omega
 rw [h2] at h0;rw [h3] at h0;cases h0
lemma zbp {N:ℕ} (hN:0< N) (hNeven:N%2=0)
 (h0:qy (N / 2) 8=false) {A:J (K N)} (hcard:#A=9)
 (hv:IsValidMod A) :
 2≤ #(A.filter fun x=>x.val%2=0)/\2≤ #(A.filter fun x=>x.val%2=1):=by
 obtain ⟨M,rfl⟩:∃ M,N=2*M:=⟨N / 2,by omega⟩
 have h1:0< M:=by omega
 by_contra hnot
 have h2:#(A.filter fun x=>x.val%2=0)≤ 1\/#(A.filter fun x=>x.val%2=1)≤ 1:=by omega
 obtain ⟨A',hA'c,hA'v,_,_⟩:=zc3 h1 hv 1 (by decide) h2;have h4:=zav 8 (le_refl 8) h1 hA'v (by omega)
 have h3:2*M / 2=M:=by omega
 rw [h3] at h0;rw [h4] at h0;cases h0
lemma zga {C:qa} (h2:ja C=true)
 {A:J (K C.N)} (hcard:#A=9) (h0:(0:K C.N)∈A)
 (h1:AddSubgroup.closure (A:Set (K C.N)) = ⊤)
 (hnu:∀ a∈A,∀ b∈A,¬ IsUnit (b - a)) (hv:IsValidMod A) :
 jf C A:=by
 have he:=qc h2;have h3:0< C.N:=he.1;have h8:C.N%2=0:=he.2.2.2.1;have h9:qy (C.N / 2) 8=false:=he.2.2.2.2.1;have h4:C.mF=6*C.q*C.r:=he.2.2.2.2.2.1;have h5:C.mF∣C.N:=he.2.2.2.2.2.2.1;have h10:3∣C.N:=((by decide:3∣6).trans (yo 6 C.q)).trans ((yo (6*C.q) C.r).trans (h4▸h5));have h11:C.q∣C.N:=((yn C.q 6).trans (yo (6*C.q) C.r)).trans (h4▸h5);have h12:C.r∣C.N:=(yn C.r (6*C.q)).trans (h4▸h5)
 have h6:C.q.Prime:=by rcases he.2.1 with h | h <;> rw [h] <;> decide
 have h7:C.r.Prime:=by rcases he.2.2.1 with h | h | h <;> rw [h] <;> decide
 have hinj2:=zce h3 h8 h9 hcard hv
 exact ⟨hcard,hv,hinj2,hnu,
  zQ h3 (by decide) h10 h0 h1,
  zQ h3 h6 h11 h0 h1,
  zQ h3 h7 h12 h0 h1⟩
lemma qe {N d:ℕ} (hN:0< N) (h0:0< d) (hd:d∣N)
 (a b:K N):a.val%d=b.val%d↔(b - a).val%d=0:=by
 rw [zl hN h0 hd b a];have ha:a.val%d< d:=mod_lt _ h0;have hb:b.val%d< d:=mod_lt _ h0;constructor
 . intro h;rw [h,show b.val%d+d - b.val%d=d by omega,mod_self]
 . intro h
   by_cases hle:a.val%d≤ b.val%d
   . have h1:b.val%d+d - a.val%d=(b.val%d - a.val%d)+d:=by omega
     rw [h1,add_mod_right,yu (by omega)] at h;omega
   . rw [yu (by omega)] at h;omega
lemma qU {C:qa} (h0:ja C=true)
 {A:J (K C.N)} (hg:jf C A) (c:K C.N) :
 jf C (A.image (· + c)):=by
 have he:=qc h0;have h6:0< C.N:=he.1;have h3:=he.2.2.2.2.2.1;have h4:=he.2.2.2.2.2.2.1;have h9:3∣C.N:=((by decide:3∣6).trans (yo 6 C.q)).trans ((yo _ C.r).trans (h3▸h4));have hqd:C.q∣C.N:=((yn C.q 6).trans (yo _ C.r)).trans (h3▸h4);have hrd:C.r∣C.N:=(yn C.r _).trans (h3▸h4)
 have h7:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h8:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
 have h2:∀ {d:ℕ},0< d->d∣C.N->(∃ a∈A,∃ b∈A,a.val%d≠b.val%d) ->
  ∃ a∈A.image (· + c),∃ b∈A.image (· + c),a.val%d≠b.val%d:=by
  intro d hd0 hdd ⟨a,ha,b,hb,hne⟩
  refine ⟨a+c,mem_image_of_mem _ ha,b+c,mem_image_of_mem _ hb,?_⟩
  intro heq;have h1:=(qe h6 hd0 hdd (a+c) (b+c)).1 heq
  have h5:(b+c) - (a+c)=b - a:=by ring
  rw [h5] at h1;exact hne ((qe h6 hd0 hdd a b).2 h1)
 refine ⟨by rw [card_image_of_injective _ (fun x y h=>add_right_cancel h),hg.hcard],
  jB hg.hv c,zV hg.hinj2 c,?_,
  h2 (by decide) h9 hg.hnc3,h2 h7 hqd hg.hncq,h2 h8 hrd hg.hncr⟩
 intro x hx y hy hu;rcases yf.1 hx with ⟨a,ha,rfl⟩;rcases yf.1 hy with ⟨b,hb,rfl⟩
 have h5:(b+c) - (a+c)=b - a:=by ring
 rw [h5] at hu;exact hg.hnu a ha b hb hu
lemma zcm {C:qa} (h0:ja C=true)
 {A:J (K C.N)} (hg:jf C A) (u:(K C.N)ˣ) :
 jf C (A.image (fun x=>(u:K C.N)*x)):=by
 have he:=qc h0;have h5:0< C.N:=he.1;let _:NeZero C.N:=⟨by omega⟩;have h3:=he.2.2.2.2.2.1;have h4:=he.2.2.2.2.2.2.1;have h3d:3∣C.N:=((by decide:3∣6).trans (yo 6 C.q)).trans ((yo _ C.r).trans (h3▸h4));have hqd:C.q∣C.N:=((yn C.q 6).trans (yo _ C.r)).trans (h3▸h4);have hrd:C.r∣C.N:=(yn C.r _).trans (h3▸h4)
 have h11:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h12:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
 have h9:Coprime (u:K C.N).val C.N:=by
  have hu:IsUnit (((u:K C.N).val:ℕ):K C.N):=by
   simpa only [yF] using u.isUnit
  exact (ZMod.isUnit_iff_coprime _ _).1 hu
 have h2:∀ {d:ℕ},0< d->d∣C.N->(∃ a∈A,∃ b∈A,a.val%d≠b.val%d) ->
  ∃ a∈A.image (fun x=>(u:K C.N)*x),
  ∃ b∈A.image (fun x=>(u:K C.N)*x),a.val%d≠b.val%d:=by
  intro d hd0 hdd ⟨a,ha,b,hb,hne⟩
  refine ⟨(u:K C.N)*a,mem_image_of_mem _ ha,
   (u:K C.N)*b,mem_image_of_mem _ hb,?_⟩
  intro heq;have h1:=(qe h5 hd0 hdd _ _).1 heq
  have h6:(u:K C.N)*b - (u:K C.N)*a=(u:K C.N)*(b - a):=by ring
  rw [h6,zN h5 hd0 hdd,← mul_mod] at h1;have h7:d∣(u:K C.N).val*(b - a).val:=yl h1;have h10:Coprime d (u:K C.N).val:=(h9.coprime_dvd_right hdd).symm;have h8:d∣(b - a).val:=h10.dvd_of_dvd_mul_left h7;exact hne ((qe h5 hd0 hdd a b).2 (mod_eq_zero_of_dvd h8))
 refine ⟨by rw [card_image_of_injective _ (fun x y h=>u.isUnit.mul_left_cancel h),hg.hcard],
  zem hg.hv u,zgh hg.hinj2 u,?_,
  h2 (by decide) h3d hg.hnc3,h2 h11 hqd hg.hncq,h2 h12 hrd hg.hncr⟩
 intro x hx y hy hu;rcases yf.1 hx with ⟨a,ha,rfl⟩;rcases yf.1 hy with ⟨b,hb,rfl⟩
 have h6:(u:K C.N)*b - (u:K C.N)*a=(u:K C.N)*(b - a):=by ring
 rw [h6] at hu;exact hg.hnu a ha b hb (IsUnit.mul_iff.1 hu).2
lemma jA {C:qa} (h7:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 {d ch cf:ℕ} (h3:0< d) (h6:d%2=1) (h4:d∣C.N)
 (h8:∃ a∈A,∃ b∈A,a.val%d≠b.val%d)
 (h9:jp (C.N / d) ch cf=true)
 {S:J (K C.N)} (h5:S⊆A)
 (h0:∀ x∈S,∀ y∈S,x.val%d=y.val%d) :
 qA ch cf #(S.filter fun x=>x.val%2=0) #(S.filter fun x=>x.val%2=1)=true:=by
 classical
 have h12:0< C.N:=(qc h7).1;have h21:C.N%2=0:=(qc h7).2.2.2.1
 have h15:2*d∣C.N:=by
  have h24:Coprime 2 d:=by rw [coprime_two_left];exact odd_iff.2 h6
  exact h24.mul_dvd_of_dvd_of_dvd (yl h21) h4
 set SE:=S.filter (fun x=>x.val%2=0);set SO:=S.filter (fun x=>x.val%2=1)
 have h25:#SE+#SO=#S:=by
  have h1:=card_filter_add_card_filter_not (s:=S) (p:=fun x:K C.N=>x.val%2=0)
  have h34:S.filter (fun x:K C.N=>¬ x.val%2=0)=SO:=by
   ext x;simp only [SO,ya];constructor <;> rintro ⟨hx,h⟩ <;> exact ⟨hx,by omega⟩
  rw [h34] at h1;exact h1
 have h22:#S≤ 8:=by
  rcases h8 with ⟨a,ha,b,hb,hne⟩;have h35:¬ (a∈S/\b∈S):=fun ⟨has,hbs⟩=>hne (h0 a has b hbs);have h33:S ⊂ A:=Finset.ssubset_iff_subset_ne.2 ⟨h5,fun heq=>h35 ⟨heq▸ha,heq▸hb⟩⟩;have hlt:=card_lt_card h33;have:=hg.hcard;omega
 have h13:0< C.N / d:=div_pos (le_of_dvd h12 h4) h3
 have h28:0< C.N / d / 2:=by
  have h2:2*d≤ C.N:=le_of_dvd h12 h15
  have:C.N / d / 2=C.N / (2*d):=by rw [div_div_eq_div_mul,mul_comm]
  rw [this];exact div_pos h2 (by omega)
 have h10:∀ k< 9,
  (zH (C.N / d / 2) k=true->k≤ ch) /\
  (zH (C.N / d) k=true->k≤ cf):=by
  intro k hk;have hk':=all_eq_true.1 h9 k (List.mem_range.2 hk);simp only [yJ,or_eq_true,beq_iff_eq] at hk'
  refine ⟨fun h1 => ?_,fun h2 => ?_⟩
  . rcases hk'.1 with hf | hle
    . rw [h1] at hf;cases hf
    . exact yX hle
  . rcases hk'.2 with hf | hle
    . rw [h2] at hf;cases hf
    . exact yX hle
 have h14:∀ (T:J (K C.N)),T⊆S ->
  (∀ x∈T,∀ y∈T,x.val%2=y.val%2)->#T≤ ch:=by
  intro T hTS hT2;have hT8:#T≤ 8:=le_trans (yC hTS) h22;rcases T.eq_empty_or_nonempty with rfl | ⟨x0,hx0⟩
  . exact (h10 0 (by omega)).1 (by simp [zH];omega)
  . let h16:=T.image (fun x=>x+(-x0));have hTv:IsValidMod h16:=jB (jo hg.hv (hTS.trans h5)) (-x0)
    have h29:Set.InjOn (fun x=>2*x) (h16:Set (K C.N)) :=
     zV (hg.hinj2.mono (coe_subset.2 (hTS.trans h5))) (-x0)
    have h17:∀ y∈h16,2*d∣y.val:=by
     intro y hy;rcases yf.1 hy with ⟨x,hx,rfl⟩
     have h26:x + -x0=x - x0:=by ring
     rw [h26]
     have h2:2∣(x - x0).val:=yl
      ((qe h12 (by decide) (yl h21) x0 x).1 (hT2 x0 hx0 x hx))
     have hd':d∣(x - x0).val:=yl
      ((qe h12 h3 h4 x0 x).1 (h0 x0 (hTS hx0) x (hTS hx)))
     have h24:Coprime 2 d:=by rw [coprime_two_left];exact odd_iff.2 h6
     exact h24.mul_dvd_of_dvd_of_dvd h2 hd'
    set M2:=C.N / (2*d);have h11:2*d*M2=C.N:=Nat.mul_div_cancel' h15
    have h23:M2=C.N / d / 2:=by rw [div_div_eq_div_mul,mul_comm]
    have h18:0< M2:=by rw [h23];exact h28
    let T':=h16.image (qx (2*d) M2);have hT'v:IsValidMod T':=zbd (by omega) h18 h11 hTv h17
    have hT'inj2:Set.InjOn (fun x=>2*x) (T':Set (K M2)) :=
     zb8 (by omega) h18 h11 h17 h29
    have hT'c:#T'=#T:=by
     rw [yA (zaa (by omega) h18 h11 h17),
      card_image_of_injective _ (fun a b h=>add_right_cancel h)]
    have hok:=zdj #T hT8 h18 hT'v hT'inj2 hT'c;rw [h23] at hok;exact (h10 #T (by omega)).1 hok
 have h30:#SE≤ ch:=h14 SE (yK _ _) fun x hx y hy=>by
  rw [(ya.1 hx).2,(ya.1 hy).2]
 have h31:#SO≤ ch:=h14 SO (yK _ _) fun x hx y hy=>by
  rw [(ya.1 hx).2,(ya.1 hy).2]
 have h27:#SE+#SO≤ cf:=by
  rw [h25];rcases S.eq_empty_or_nonempty with rfl | ⟨x0,hx0⟩
  . exact (h10 0 (by omega)).2 (by simp [zH];omega)
  . let h19:=S.image (fun x=>x+(-x0));have hSv:IsValidMod h19:=jB (jo hg.hv h5) (-x0)
    have h32:Set.InjOn (fun x=>2*x) (h19:Set (K C.N)) :=
     zV (hg.hinj2.mono (coe_subset.2 h5)) (-x0)
    have h20:∀ y∈h19,d∣y.val:=by
     intro y hy;rcases yf.1 hy with ⟨x,hx,rfl⟩
     have h26:x + -x0=x - x0:=by ring
     rw [h26];exact yl ((qe h12 h3 h4 x0 x).1 (h0 x0 hx0 x hx))
    set M1:=C.N / d;have h11:d*M1=C.N:=Nat.mul_div_cancel' h4;let S':=h19.image (qx d M1);have hS'v:IsValidMod S':=zbd h3 h13 h11 hSv h20
    have hS'inj2:Set.InjOn (fun x=>2*x) (S':Set (K M1)) :=
     zb8 h3 h13 h11 h20 h32
    have hS'c:#S'=#S:=by
     rw [yA (zaa h3 h13 h11 h20),
      card_image_of_injective _ (fun a b h=>add_right_cancel h)]
    exact (h10 #S (by omega)).2 (zdj #S h22 h13 hS'v hS'inj2 hS'c)
 unfold qA;simp only [yJ,ble_eq];exact ⟨⟨h30,h31⟩,h27⟩
lemma ze9 {C:qa} (h4:ja C=true)
 {A:J (K C.N)} (hg:jf C A) :
 ∃ A':J (K C.N),jf C A' /\
  let e:=fun m=>#(A'.filter fun x=>x.val%2=0/\x.val%3=m)
  let o:=fun m=>#(A'.filter fun x=>x.val%2=1/\x.val%3=m)
  2≤ e 0+e 1+e 2/\e 0+e 1+e 2≤ 4 /\
  (e 1< e 0\/(e 1=e 0/\o 1≤ o 0)) /\
  (e 2< e 1\/(e 2=e 1/\o 2≤ o 1)):=by
 classical
 have he:=qc h4;have h11:0< C.N:=he.1;have h21:C.N%2=0:=he.2.2.2.1;have h32:qy (C.N / 2) 8=false:=he.2.2.2.2.1;have h13:2∣C.N:=yl h21;have h27:=he.2.2.2.2.2.1;have h28:=he.2.2.2.2.2.2.1;have h17:3∣C.N:=((by decide:3∣6).trans (yo 6 C.q)).trans ((yo _ C.r).trans (h27▸h28))
 have h26:∀ (X:J (K C.N)),jf C X ->
  2≤ #(X.filter fun x=>x.val%2=0)/\2≤ #(X.filter fun x=>x.val%2=1) :=
  fun X hX=>zbp h11 h21 h32 hX.hcard hX.hv
 have h29:∃ A1:J (K C.N),jf C A1 /\
  2≤ #(A1.filter fun x=>x.val%2=0)/\#(A1.filter fun x=>x.val%2=0)≤ 4:=by
  have hb:=h26 A hg
  have hsum:#(A.filter fun x=>x.val%2=0)+#(A.filter fun x=>x.val%2=1)=9:=by
   have h1:=card_filter_add_card_filter_not (s:=A) (p:=fun x:K C.N=>x.val%2=0)
   have h37:A.filter (fun x:K C.N=>¬ x.val%2=0)=A.filter (fun x=>x.val%2=1):=by
    ext x;simp only [ya];constructor <;> rintro ⟨hx,h⟩ <;> exact ⟨hx,by omega⟩
   rw [h37,hg.hcard] at h1;exact h1
  by_cases hle4:#(A.filter fun x=>x.val%2=0)≤ 4
  . exact ⟨A,hg,hb.1,hle4⟩
  . refine ⟨A.image (· + 1),qU h4 hg 1,?_⟩
    have h18:#((A.image (· + 1)).filter fun x=>x.val%2=0) =
     #(A.filter fun x=>x.val%2=1):=by
     rw [filter_image];rw [card_image_of_injective _ (fun a b h=>add_right_cancel h)];congr 1;ext x;simp only [ya]
     have h33:(1:K C.N).val%2=1:=by
      let _:NeZero C.N:=⟨by omega⟩
      have hN1:C.N≠1:=by omega
      rw [ZMod.val_one'' hN1]
     have hm2:(x+1).val%2=(x.val%2+1)%2:=by
      rw [zf h11 (by decide) h13,add_mod,h33];simp
     rw [hm2];constructor <;> rintro ⟨hx,h⟩ <;> exact ⟨hx,by omega⟩
    rw [h18];omega
 rcases h29 with ⟨A1,hA1,hE2,hE4⟩
 have h5:∀ (X:J (K C.N)) (t:ℕ) (ht2:t%2=0) (par m:ℕ),
  #((X.image (· + (t:K C.N))).filter fun x=>x.val%2=par/\x.val%3=(m+t)%3) =
  #(X.filter fun x=>x.val%2=par/\x.val%3=m%3):=by
  intro X t ht2 par m;rw [filter_image,card_image_of_injective _ (fun a b h=>add_right_cancel h)];congr 1;ext x;simp only [ya]
  have h34:(x+(t:K C.N)).val%2=x.val%2:=by
   rw [zf h11 (by decide) h13,ZMod.val_natCast,ys t h13,
    add_mod,ht2];simp
  have h35:(x+(t:K C.N)).val%3=(x.val%3+t%3)%3:=by
   rw [zf h11 (by decide) h17,ZMod.val_natCast,ys t h17,add_mod]
  rw [h34,h35];constructor
  . rintro ⟨hx,hp,h3⟩;refine ⟨hx,hp,?_⟩;omega
  . rintro ⟨hx,hp,h3⟩;refine ⟨hx,hp,?_⟩;rw [h3];omega
 let e1:=fun m=>#(A1.filter fun x=>x.val%2=0/\x.val%3=m);let o1:=fun m=>#(A1.filter fun x=>x.val%2=1/\x.val%3=m);let h19:=fun m=>e1 m*16+o1 m
 have h30:∃ m0∈({0,1,2}:J ℕ),∀ m∈({0,1,2}:J ℕ),h19 m≤ h19 m0 :=
  Finset.exists_max_image ({0,1,2}:J ℕ) h19 (by simp)
 rcases h30 with ⟨m0,hm0,hscore⟩;let t0:ℕ := if m0==0 then 0 else if m0==1 then 2 else 4
 have h10:t0%2=0:=by dsimp only [t0];split_ifs <;> decide
 let A2:=A1.image (· + (t0:K C.N));have hA2:jf C A2:=qU h4 hA1 (t0:K C.N);let e2:=fun m=>#(A2.filter fun x=>x.val%2=0/\x.val%3=m);let o2:=fun m=>#(A2.filter fun x=>x.val%2=1/\x.val%3=m)
 have h16:∀ m,m< 3->e2 m*16+o2 m≤ e2 0*16+o2 0:=by
  have h0':e2 0=e1 m0/\o2 0=o1 m0:=by
   have hm0':m0=0\/m0=1\/m0=2:=by simpa only [yw,yN] using hm0
   rcases hm0' with h | h | h
   . have h9:t0=0:=by simp [t0,h]
     have h22:A2=A1:=by ext x;simp [A2,h9]
     exact ⟨by simp [e2,e1,h22,h],by simp [o2,o1,h22,h]⟩
   . have h9:t0=2:=by simp [t0,h]
     exact ⟨by simpa [e2,e1,A2,h9,h] using h5 A1 t0 h10 0 1,
      by simpa [o2,o1,A2,h9,h] using h5 A1 t0 h10 1 1⟩
   . have h9:t0=4:=by simp [t0,h]
     exact ⟨by simpa [e2,e1,A2,h9,h] using h5 A1 t0 h10 0 2,
      by simpa [o2,o1,A2,h9,h] using h5 A1 t0 h10 1 2⟩
  intro m hm
  have h36:∃ k∈({0,1,2}:J ℕ),(k+t0)%3=m:=by
   refine ⟨(m+3 - t0%3)%3,?_,?_⟩
   . have:(m+3 - t0%3)%3< 3:=mod_lt _ (by decide)
     simp only [yw,yN];omega
   . omega
  rcases h36 with ⟨k,hk,hkt⟩
  have hek:e2 m=e1 k:=by
   have hk3:k%3=k:=yu (by simp only [yw,yN] at hk;omega);simpa [e2,e1,A2,hkt,hk3] using h5 A1 t0 h10 0 k
  have hok:o2 m=o1 k:=by
   have hk3:k%3=k:=yu (by simp only [yw,yN] at hk;omega);simpa [o2,o1,A2,hkt,hk3] using h5 A1 t0 h10 1 k
  rw [hek,hok,h0'.1,h0'.2];exact hscore k hk
 have h14:∀ (X:J (K C.N)),
  #(X.filter fun x=>x.val%2=0/\x.val%3=0) +
  #(X.filter fun x=>x.val%2=0/\x.val%3=1) +
  #(X.filter fun x=>x.val%2=0/\x.val%3=2) =
  #(X.filter fun x=>x.val%2=0):=by
  intro X
  have h01:Disjoint (X.filter fun x=>x.val%2=0/\x.val%3=0)
   (X.filter fun x=>x.val%2=0/\x.val%3=1):=by
   rw [yd];intro x h1 h2;simp only [ya] at h1 h2;omega
  have h38:Disjoint ((X.filter fun x=>x.val%2=0/\x.val%3=0) ∪
   (X.filter fun x=>x.val%2=0/\x.val%3=1))
   (X.filter fun x=>x.val%2=0/\x.val%3=2):=by
   rw [yd];intro x h1 h2;simp only [yx,ya] at h1 h2;omega
  rw [← yz h01,← yz h38];congr 1;ext x;simp only [yx,ya];constructor
  . rintro ((⟨hx,hp,_⟩ | ⟨hx,hp,_⟩) | ⟨hx,hp,_⟩) <;> exact ⟨hx,hp⟩
  . rintro ⟨hx,hp⟩
    have h3:x.val%3=0\/x.val%3=1\/x.val%3=2:=by omega
    rcases h3 with h | h | h
    . exact inl (inl ⟨hx,hp,h⟩)
    . exact inl (inr ⟨hx,hp,h⟩)
    . exact inr ⟨hx,hp,h⟩
 have h25:#(A2.filter fun x=>x.val%2=0)=#(A1.filter fun x=>x.val%2=0):=by
  rw [filter_image,card_image_of_injective _ (fun a b h=>add_right_cancel h)];congr 1;ext x;simp only [ya]
  have hm2:(x+(t0:K C.N)).val%2=x.val%2:=by
   rw [zf h11 (by decide) h13,ZMod.val_natCast,ys t0 h13,
    add_mod,h10];simp
  rw [hm2]
 have h7:∀ (X:J (K C.N)) (par m:ℕ) (hm:m< 3),
  #((X.image (fun x=>((-1:(K C.N)ˣ):K C.N)*x)).filter fun x=>x.val%2=par/\x.val%3=(3 - m)%3) =
  #(X.filter fun x=>x.val%2=par/\x.val%3=m):=by
  intro X par m hm;rw [filter_image,card_image_of_injective _ (fun a b h=>(-1:(K C.N)ˣ).isUnit.mul_left_cancel h)];congr 1;ext x;simp only [ya,Units.val_neg,Units.val_one,neg_one_mul]
  have h15:∀ {d:ℕ},0< d->d∣C.N->(-x).val%d=(d - x.val%d)%d:=by
   intro d hd0 hdd;have h1:=zl h11 hd0 hdd 0 x;simp only [zero_sub,ZMod.val_zero,zero_mod,zero_add] at h1;exact h1
  rw [h15 (by decide) h13,h15 (by decide) h17];have hx2:x.val%2< 2:=mod_lt _ (by decide);have hx3:x.val%3< 3:=mod_lt _ (by decide);constructor
  . rintro ⟨hx,hp,h3⟩;refine ⟨hx,by omega,by omega⟩
  . rintro ⟨hx,hp,h3⟩;refine ⟨hx,by omega,by rw [h3]⟩
 have h6:∀ (a1 b1 a2 b2:ℕ),b1< 16->b2< 16 ->
  a2*16+b2≤ a1*16+b1->a2< a1\/(a2=a1/\b2≤ b1):=by omega
 have h8:∀ m,o2 m< 16:=fun m=>by
  have:o2 m≤ #A2:=yD _ _;have:=hA2.hcard;omega
 by_cases h12:e2 2*16+o2 2≤ e2 1*16+o2 1
 . refine ⟨A2,hA2,?_,?_,
    h6 _ _ _ _ (h8 0) (h8 1) (h16 1 (by decide)),
    h6 _ _ _ _ (h8 1) (h8 2) h12⟩
   . dsimp only;rw [h14,h25];exact hE2
   . dsimp only;rw [h14,h25];exact hE4
 . let A3:=A2.image (fun x=>((-1:(K C.N)ˣ):K C.N)*x);have hA3:jf C A3:=zcm h4 hA2 (-1)
   have h23:#(A3.filter fun x=>x.val%2=0/\x.val%3=0)=e2 0:=by
    simpa [A3,e2] using h7 A2 0 0 (by decide)
   have h39:#(A3.filter fun x=>x.val%2=1/\x.val%3=0)=o2 0:=by
    simpa [A3,o2] using h7 A2 1 0 (by decide)
   have h20:#(A3.filter fun x=>x.val%2=0/\x.val%3=1)=e2 2:=by
    simpa [A3,e2] using h7 A2 0 2 (by decide)
   have h31:#(A3.filter fun x=>x.val%2=1/\x.val%3=1)=o2 2:=by
    simpa [A3,o2] using h7 A2 1 2 (by decide)
   have h24:#(A3.filter fun x=>x.val%2=0/\x.val%3=2)=e2 1:=by
    simpa [A3,e2] using h7 A2 0 1 (by decide)
   have h40:#(A3.filter fun x=>x.val%2=1/\x.val%3=2)=o2 1:=by
    simpa [A3,o2] using h7 A2 1 1 (by decide)
   refine ⟨A3,hA3,?_,?_,?_,?_⟩
   . dsimp only;rw [h23,h20,h24]
     have:=h14 A2;dsimp only [e2] at *;omega
   . dsimp only;rw [h23,h20,h24]
     have:=h14 A2;dsimp only [e2] at *;omega
   . dsimp only;rw [h23,h39,h20,h31];exact h6 _ _ _ _ (h8 0) (h8 2) (h16 2 (by decide))
   . dsimp only;rw [h20,h31,h24,h40];exact h6 _ _ _ _ (h8 2) (h8 1) (by omega)
def jL (x:ℕ):W ℕ -> W ℕ
 | []=>[x]
 | y::ys=>if ble x y then x::y::ys else y::jL x ys
def zF:W ℕ -> W ℕ
 | []=>[]
 | x::xs=>jL x (zF xs)
def qf (q u t:ℕ):W ℕ -> W ℕ
 | []=>[]
 | x::xs=>za (Nat.mod (Nat.mul u (Nat.add x t)) q) fun v=>jL v (qf q u t xs)
def qt:W ℕ -> W ℕ -> Ordering
 | [],[] => .eq
 | x::xs,y::ys =>
  if Nat.beq x y then qt xs ys
  else if blt x y then .lt else .gt
 | _,_ => .eq
def qm:W ℕ -> W ℕ -> W (W ℕ)
 | [],_=>[]
 | k::ks,xs =>
  if Nat.beq k 0 then qm ks xs
  else xs.take k::qm ks (xs.drop k)
def je (q u t:ℕ):W (W ℕ)->Ordering
 | [] => .eq
 | blk::rest =>
  match qt (qf q u t blk) blk with
  | .eq=>je q u t rest
  | .lt => .lt
  | .gt => .gt
def qp (q:ℕ):W ℕ :=
 if Nat.beq q 5 then [1,2,3,4] else [1,2,3,4,5,6]
def zah (q:ℕ) (eBlks:W (W ℕ)) (t:ℕ)
 (acc:W (ℕ×ℕ)):W ℕ -> Option (W (ℕ×ℕ))
 | []=>some acc
 | u::us' =>
  if u==1&&t==0 then zah q eBlks t acc us'
  else
   match je q u t eBlks with
   | .lt=>none
   | .gt=>zah q eBlks t acc us'
   | .eq=>zah q eBlks t ((u,t)::acc) us'
def zdl (q:ℕ) (eBlks:W (W ℕ)) (us:W ℕ)
 (acc:W (ℕ×ℕ)):W ℕ -> Option (W (ℕ×ℕ))
 | []=>some acc
 | a0::as =>
  let t:=if a0==0 then 0 else q - a0
  match zah q eBlks t acc us with
  | none=>none
  | some acc'=>zdl q eBlks us acc' as
def zbh (q:ℕ) (eBlks:W (W ℕ)):Option (W (ℕ×ℕ)) :=
 match eBlks with
 | []=>some []
 | b0::_=>zdl q eBlks (qp q) [] b0
def qY (q:ℕ) (oBlks:W (W ℕ)):W (ℕ×ℕ)->Bool
 | []=>true
 | (u,t)::rest =>
  match je q u t oBlks with
  | .lt=>false
  | _=>qY q oBlks rest
def zK (q:ℕ) (b0:W ℕ):W (ℕ×ℕ)->Bool
 | []=>true
 | (u,t)::rest =>
  match qt (qf q u t b0) b0 with
  | .lt=>false
  | _=>zK q b0 rest
lemma qW (q:ℕ) (b0:W ℕ) :
 ∀ {stab:W (ℕ×ℕ)},zK q b0 stab=false ->
  ∃ p∈stab,qt (qf q p.1 p.2 b0) b0 = .lt
 | [],h=>by cases h
 | (u,t)::rest,h=>by
  unfold zK at h
  cases hc:qt (qf q u t b0) b0 with
  | lt=>exact ⟨(u,t),by simp,hc⟩
  | eq=>rw [hc] at h;rcases qW q b0 h with ⟨p,hp,hlt⟩;exact ⟨p,yh _ hp,hlt⟩
  | gt=>rw [hc] at h;rcases qW q b0 h with ⟨p,hp,hlt⟩;exact ⟨p,yh _ hp,hlt⟩
def jd:W ℕ -> ℕ
 | []=>0
 | x::xs=>x*8 ^ xs.length+jd xs
lemma jS:∀ (L:W ℕ),(∀ x∈L,x< 8)->jd L< 8 ^ L.length
 | [],_=>by simp [jd]
 | x::xs,h=>by
  simp only [jd,length_cons,pow_succ];have hx:x< 8:=h x (by simp);have ih:=jS xs (fun y hy=>h y (yh x hy));have hmul:x*8 ^ xs.length≤ 7*8 ^ xs.length:=mul_le_mul_right _ (by omega);omega
lemma q7:∀ (L1 L2:W ℕ),
 jd (L1++L2)=jd L1*8 ^ L2.length+jd L2
 | [],L2=>by simp [jd]
 | x::xs,L2=>by
  simp only [cons_append,jd,length_append,pow_add];rw [q7 xs L2];ring
lemma zex:∀ (L1 L2:W ℕ),L1.length=L2.length ->
 (∀ x∈L1,x< 8)->(∀ y∈L2,y< 8) ->
 (qt L1 L2 = .lt↔jd L1< jd L2) /\
 (qt L1 L2 = .eq↔jd L1=jd L2)
 | [],[],_,_,_=>by simp [qt,jd]
 | x::xs,y::ys,hlen,h1,h2=>by
  simp only [length_cons] at hlen
  have hxs_len:xs.length=ys.length:=by omega
  have ih:=zex xs ys hxs_len (fun a ha=>h1 a (yh x ha))
   (fun a ha=>h2 a (yh y ha))
  have h1':=jS xs (fun a ha=>h1 a (yh x ha));have h2':=jS ys (fun a ha=>h2 a (yh y ha));rw [hxs_len] at h1';simp only [qt,jd,hxs_len]
  by_cases hxy:x=y
  . subst hxy;simp only [show Nat.beq x x=true from jb.2 rfl,yk,Nat.add_lt_add_iff_left,Nat.add_left_cancel_iff];exact ih
  . have hne:Nat.beq x y=false:=by cases hb:Nat.beq x y with | false=>rfl | true=>exact (hxy (jb.1 hb)).elim
    rw [hne,yq (by decide)]
    by_cases hlt:x< y
    . have hblt:blt x y=true:=by rw [blt_eq];exact hlt
      rw [yp hblt];have hstep:(x+1)*8 ^ ys.length≤ y*8 ^ ys.length:=mul_le_mul_right _ (by omega);rw [Nat.add_mul,one_mul] at hstep;constructor
      . exact ⟨fun _=>by omega,fun _=>rfl⟩
      . exact ⟨(fun h=>by cases h),(fun h=>by omega)⟩
    . have hblt:blt x y=false:=by
       cases hb:blt x y with
       | false=>rfl
       | true=>rw [blt_eq] at hb;exact (hlt hb).elim
      rw [yq (by simp [hblt])];have hstep:(y+1)*8 ^ ys.length≤ x*8 ^ ys.length:=mul_le_mul_right _ (by omega);rw [Nat.add_mul,one_mul] at hstep;constructor
      . constructor <;> intro h <;> first | cases h | omega
      . constructor <;> intro h <;> first | cases h | omega
 | [],_::_,hlen,_,_ | _::_,[],hlen,_,_=>by simp at hlen
lemma zb1 (x:ℕ):∀ (L:W ℕ),(jL x L).Perm (x::L)
 | []=>List.Perm.refl _
 | y::ys=>by
  unfold jL
  split_ifs
  . exact List.Perm.refl _
  . exact ((zb1 x ys).cons y).trans (List.Perm.swap x y ys)
lemma jn:∀ (L:W ℕ),(zF L).Perm L
 | []=>List.Perm.refl _
 | x::xs=>(zb1 x (zF xs)).trans ((jn xs).cons x)
lemma zcf (x:ℕ):∀ {L:W ℕ},L.Pairwise (· ≤ ·)->(jL x L).Pairwise (· ≤ ·)
 | [],_=>List.pairwise_singleton _ _
 | y::ys,h=>by
  rcases List.pairwise_cons.1 h with ⟨hy,hys⟩;unfold jL
  by_cases hxy:ble x y=true
  . rw [yp hxy];have hle:x≤ y:=yX hxy
    exact List.pairwise_cons.2 ⟨fun z hz=>by
     rcases yH.1 hz with rfl | hzs
     . exact hle
     . exact le_trans hle (hy z hzs),h⟩
  . rw [yq hxy]
    have hgt:y< x:=by
     cases hb:ble x y with
     | true=>exact (hxy hb).elim
     | false =>
      have:¬ x≤ y:=fun hle=>by
       have:ble x y=true:=by rw [ble_eq];exact hle
       rw [this] at hb;cases hb
      omega
    refine List.pairwise_cons.2 ⟨fun z hz => ?_,zcf x hys⟩
    have hz':=(zb1 x ys).subset hz;rcases yH.1 hz' with rfl | hzs
    . omega
    . exact hy z hzs
lemma jv:∀ (L:W ℕ),(zF L).Pairwise (· ≤ ·)
 | []=>List.Pairwise.nil
 | x::xs=>zcf x (jv xs)
lemma zcg {L1 L2:W ℕ} (hp:L1.Perm L2):zF L1=zF L2 :=
 ((jn L1).trans (hp.trans (jn L2).symm)).eq_of_pairwise
  (fun _ _ _ _ h1 h2=>Nat.le_antisymm h1 h2) (jv L1) (jv L2)
lemma zfy {L:W ℕ} (h:L.Pairwise (· ≤ ·)):zF L=L :=
 (jn L).eq_of_pairwise (fun _ _ _ _ h1 h2=>Nat.le_antisymm h1 h2) (jv L) h
lemma zi (q u t:ℕ):∀ (L:W ℕ),
 qf q u t L=zF (L.map fun x=>(u*(x+t))%q)
 | []=>rfl
 | x::xs=>by simp only [qf,zg,yG,zF,zi q u t xs];rfl
lemma zbi (q u t:ℕ) (L:W ℕ):(qf q u t L).length=L.length:=by
 rw [zi,(jn _).length_eq,yQ]
lemma zb2 (q u t:ℕ) (hq:q< 8) (h3:0< q) :
 ∀ (h0:W (W ℕ)),(∀ b∈h0,∀ x∈b,x< 8) ->
  (je q u t h0 = .lt↔jd (h0.map (qf q u t)).flatten< jd h0.flatten) /\
  (je q u t h0 = .eq↔jd (h0.map (qf q u t)).flatten=jd h0.flatten)
 | [],_=>by simp [je,jd]
 | blk::rest,hlt=>by
  have hblk_lt:∀ x∈blk,x< 8:=hlt blk (by simp)
  have hm_lt:∀ x∈qf q u t blk,x< 8:=fun x hx=>by
   rw [zi] at hx;have hx':=(jn _).subset hx;rcases yI.1 hx' with ⟨y,_,rfl⟩
   have:=mod_lt (u*(y+t)) h3;omega
  have hfl_len:(rest.map (qf q u t)).flatten.length=rest.flatten.length:=by
   clear hlt hblk_lt hm_lt
   induction rest with
   | nil=>rfl
   | cons b bs ih=>simp [zbi,ih]
  have h6:∀ x∈rest.flatten,x< 8:=fun x hx=>by
   rcases mem_flatten.1 hx with ⟨b,hb,hxb⟩;exact hlt b (yh blk hb) x hxb
  have h5:∀ x∈(rest.map (qf q u t)).flatten,x< 8:=fun x hx=>by
   rcases mem_flatten.1 hx with ⟨b,hb,hxb⟩;rcases yI.1 hb with ⟨b0,_,rfl⟩;rw [zi] at hxb;rcases yI.1 ((jn _).subset hxb) with ⟨y,_,rfl⟩
   have:=mod_lt (u*(y+t)) h3;omega
  have h1:=zex (qf q u t blk) blk (zbi q u t blk) hm_lt hblk_lt;have ih:=zb2 q u t hq h3 rest (fun b hb=>hlt b (yh blk hb));have hbound1:=jS rest.flatten h6;have h7:=jS (rest.map (qf q u t)).flatten h5;rw [hfl_len] at h7;simp only [yG,flatten_cons,q7,hfl_len,je]
  cases hc:qt (qf q u t blk) blk with
  | lt =>
   have hlt_v:jd (qf q u t blk)< jd blk:=h1.1.1 hc
   have h4:(jd (qf q u t blk)+1)*8 ^ rest.flatten.length ≤
    jd blk*8 ^ rest.flatten.length:=mul_le_mul_right _ (by omega)
   rw [Nat.add_mul,one_mul] at h4
   exact ⟨⟨fun _=>by omega,fun _=>rfl⟩,⟨(fun h=>by cases h),(fun h=>by omega)⟩⟩
  | gt =>
   have hgt_v:jd blk< jd (qf q u t blk):=by
    have h1':¬ jd (qf q u t blk)< jd blk:=fun h=>by rw [h1.1.2 h] at hc;cases hc
    have h2':jd (qf q u t blk)≠jd blk:=fun h=>by rw [h1.2.2 h] at hc;cases hc
    omega
   have h4:(jd blk+1)*8 ^ rest.flatten.length ≤
    jd (qf q u t blk)*8 ^ rest.flatten.length:=mul_le_mul_right _ (by omega)
   rw [Nat.add_mul,one_mul] at h4
   exact ⟨⟨(fun h=>by cases h),(fun h=>by omega)⟩,⟨(fun h=>by cases h),(fun h=>by omega)⟩⟩
  | eq =>
   have h8:jd (qf q u t blk)=jd blk:=h1.2.1 hc;rw [h8];simp only [Nat.add_lt_add_iff_left,Nat.add_left_cancel_iff];exact ih
lemma z8 (q:ℕ) (eBlks:W (W ℕ)) (t:ℕ) (ht:t< q) :
 ∀ (us:W ℕ) (acc:W (ℕ×ℕ)),
  (∀ u∈us,u∈qp q) ->
  (∀ p∈acc,p.1∈qp q/\p.2< q/\je q p.1 p.2 eBlks = .eq) ->
  match zah q eBlks t acc us with
  | none=>∃ u∈qp q,je q u t eBlks = .lt
  | some acc'=>∀ p∈acc',p.1∈qp q/\p.2< q/\je q p.1 p.2 eBlks = .eq
 | [],acc,_,hacc=>hacc
 | u::us',acc,hus,hacc=>by
  unfold zah
  split_ifs
  . exact z8 q eBlks t ht us' acc (fun v hv=>hus v (yh u hv)) hacc
  . cases hcmp:je q u t eBlks with
    | lt=>exact ⟨u,hus u (by simp),hcmp⟩
    | gt=>exact z8 q eBlks t ht us' acc (fun v hv=>hus v (yh u hv)) hacc
    | eq =>
     exact z8 q eBlks t ht us' ((u,t)::acc)
      (fun v hv=>hus v (yh u hv)) fun p hp=>by
       rcases yH.1 hp with rfl | hpa
       . exact ⟨hus u (by simp),ht,hcmp⟩
       . exact hacc p hpa
lemma zdm (q:ℕ) (h3:0< q) (h1:W (W ℕ)) :
 ∀ (as:W ℕ) (h2:W (ℕ×ℕ)),
  (∀ p∈h2,p.1∈qp q/\p.2< q/\je q p.1 p.2 h1 = .eq) ->
  match zdl q h1 (qp q) h2 as with
  | none=>∃ t< q,∃ u∈qp q,je q u t h1 = .lt
  | some acc'=>∀ p∈acc',p.1∈qp q/\p.2< q/\je q p.1 p.2 h1 = .eq
 | [],h2,hacc=>hacc
 | a0::as,h2,hacc=>by
  unfold zdl;set t:=if a0==0 then 0 else q - a0
  have ht:t< q:=by
   dsimp only [t]
   by_cases h0:a0=0
   . simp [h0,h3]
   . have h4:(a0==0)=false:=by rw [beq_eq_false_iff_ne];exact h0
     rw [yq (by simp [h4])];omega
  have hU:=z8 q h1 t ht (qp q) h2 (fun _ hu=>hu) hacc;dsimp only
  cases hcall:zah q h1 t h2 (qp q) with
  | none =>
   rw [hcall] at hU;rcases hU with ⟨u,hu,hlt⟩;exact ⟨t,ht,u,hu,hlt⟩
  | some acc' =>
   rw [hcall] at hU;exact zdm q h3 h1 as acc' hU
lemma zey (q:ℕ) (h1:0< q) (h0:W (W ℕ)) :
 match zbh q h0 with
 | none=>∃ t< q,∃ u∈qp q,je q u t h0 = .lt
 | some stab=>∀ p∈stab,p.1∈qp q/\p.2< q/\je q p.1 p.2 h0 = .eq:=by
 unfold zbh
 cases h0 with
 | nil=>simp
 | cons b0 rest=>exact zdm q h1 (b0::rest) b0 [] (by simp)
lemma za0 {q:ℕ} {oBlks:W (W ℕ)} :
 ∀ {stab:W (ℕ×ℕ)},qY q oBlks stab=false ->
  ∃ p∈stab,je q p.1 p.2 oBlks = .lt
 | [],h=>by simp [qY] at h
 | (u,t)::rest,h=>by
  unfold qY at h
  cases hcmp:je q u t oBlks with
  | lt=>exact ⟨(u,t),by simp,hcmp⟩
  | eq =>
   rw [hcmp] at h;rcases za0 h with ⟨p,hp,hlt⟩;exact ⟨p,yh _ hp,hlt⟩
  | gt =>
   rw [hcmp] at h;rcases za0 h with ⟨p,hp,hlt⟩;exact ⟨p,yh _ hp,hlt⟩
def jg (C:qa) (u t:ℕ) (x:K C.N):K C.N :=
 (jE C u:K C.N)*(x+(t*jt C:K C.N))
noncomputable def blkListOf (C:qa) (par m3:ℕ) (X:J (K C.N)):W ℕ :=
 zF ((X.filter fun x=>x.val%2=par/\x.val%3=m3).toList.map fun x=>x.val%C.q)
noncomputable def eBlksOf (C:qa) (X:J (K C.N)):W (W ℕ) :=
 ([blkListOf C 0 0 X,blkListOf C 0 1 X,blkListOf C 0 2 X]).filter (fun L=>!L.isEmpty)
noncomputable def oBlksOf (useO0:Bool) (C:qa) (X:J (K C.N)):W (W ℕ) :=
 (if useO0 then [blkListOf C 1 0 X,blkListOf C 1 1 X,blkListOf C 1 2 X]
  else [blkListOf C 1 2 X,blkListOf C 1 1 X,blkListOf C 1 0 X]).filter (fun L=>!L.isEmpty)
noncomputable def sigQOf (useO0:Bool) (C:qa) (X:J (K C.N)):W ℕ :=
 (eBlksOf C X).flatten++(oBlksOf useO0 C X).flatten
lemma qF {q:ℕ} (hq:q=5\/q=7) (u:ℕ) :
 u∈qp q↔0< u/\u< q:=by
 unfold qp;rcases hq with rfl | rfl
 . simp only [show Nat.beq 5 5=true from rfl,yk,yH,not_mem_nil,or_false];omega
 . simp only [show Nat.beq 7 5=false from rfl,yg,yj,
    yH,not_mem_nil,or_false];omega
lemma zee {C:qa} (h0:ja C=true)
 {u t:ℕ} (h5:0< u) (h4:u< C.q) :
 Function.Injective (jg C u t) /\
 (∀ A,jf C A->jf C (A.image (jg C u t))) /\
 (∀ x:K C.N,(jg C u t x).val%2=x.val%2 /\
  (jg C u t x).val%3=x.val%3 /\
  (jg C u t x).val%C.q=(u*(x.val%C.q+t))%C.q):=by
 have he:=qc h0;have h7:0< C.N:=he.1;let _:NeZero C.N:=⟨by omega⟩;have h11:=he.2.2.2.2.2.1;have h12:=he.2.2.2.2.2.2.1;have h8:6∣C.N:=(yo 6 C.q).trans ((yo _ C.r).trans (h11▸h12));have h2d:2∣C.N:=(by decide:2∣6).trans h8;have h3d:3∣C.N:=(by decide:3∣6).trans h8;have hqd:C.q∣C.N:=((yn C.q 6).trans (yo _ C.r)).trans (h11▸h12)
 have h14:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have hac:=zu h0;rcases hac.1 with ⟨hsh6,hshq⟩;rcases hac.2.1 u h5 h4 with ⟨hcop,hu6,huqm⟩;let uZ:(K C.N)ˣ := ZMod.unitOfCoprime (jE C u) hcop;have h9:(uZ:K C.N)=(jE C u:K C.N):=ZMod.coe_unitOfCoprime _ _
 have h16:Function.Injective (jg C u t):=by
  intro a b h;unfold jg at h;rw [← h9] at h;exact add_right_cancel (uZ.isUnit.mul_left_cancel h)
 have h15:∀ A,jf C A->jf C (A.image (jg C u t)):=by
  intro A hg
  have h17:A.image (jg C u t) =
   (A.image (· + (t*jt C:K C.N))).image (fun x=>(uZ:K C.N)*x):=by
   rw [image_image]
   refine Finset.image_congr fun x _ => ?_
   simp [jg,h9]
  rw [h17];exact zcm h0 (qU h0 hg _) uZ
 have h18:∀ x:K C.N,(jg C u t x).val%2=x.val%2 /\
  (jg C u t x).val%3=x.val%3 /\
  (jg C u t x).val%C.q=(u*(x.val%C.q+t))%C.q:=by
  intro x;unfold jg
  have h6:((jE C u:K C.N)*(x+(t*jt C:K C.N))).val%6=x.val%6:=by
   rw [zN h7 (by decide) h8,zf h7 (by decide) h8]
   have h1:((jE C u:K C.N)).val%6=1:=by
    rw [ZMod.val_natCast,ys _ h8,hu6]
   have h2:((t*jt C:K C.N)).val%6=0:=by
    have h10:((t*jt C:ℕ):K C.N)=(t:K C.N)*(jt C:K C.N):=cast_mul _ _;rw [← h10,ZMod.val_natCast,ys _ h8,mul_mod,hsh6,mul_zero,zero_mod]
   rw [mul_mod,h1,add_mod,h2];simp only [zero_mod,add_zero,mod_mod,one_mul,Nat.one_mod]
  have h2:((jE C u:K C.N)*(x+(t*jt C:K C.N))).val%2=x.val%2:=by
   rw [← ys _ (by decide:2∣6),h6,ys _ (by decide:2∣6)]
  have h3:((jE C u:K C.N)*(x+(t*jt C:K C.N))).val%3=x.val%3:=by
   rw [← ys _ (by decide:3∣6),h6,ys _ (by decide:3∣6)]
  have hqm:((jE C u:K C.N)*(x+(t*jt C:K C.N))).val%C.q =
   (u*(x.val%C.q+t))%C.q:=by
   rw [zN h7 h14 hqd,zf h7 h14 hqd]
   have h1:((jE C u:K C.N)).val%C.q=u:=by
    rw [ZMod.val_natCast,ys _ hqd,huqm]
   have h2:((t*jt C:K C.N)).val%C.q=t%C.q:=by
    have h10:((t*jt C:ℕ):K C.N)=(t:K C.N)*(jt C:K C.N):=cast_mul _ _;rw [← h10,ZMod.val_natCast,ys _ hqd,mul_mod,hshq,mul_one,mod_mod]
   have h13:u%C.q=u:=yu h4
   have h19:(x.val%C.q+t%C.q)%C.q=(x.val%C.q+t)%C.q:=by
    rw [add_mod (x.val%C.q) t,mod_mod]
   rw [h1,h2,h19,← h13,← mul_mod,h13]
  exact ⟨h2,h3,hqm⟩
 exact ⟨h16,h15,h18⟩
lemma zm {C:qa} (h0:ja C=true)
 {u t:ℕ} (h2:0< u) (h3:u< C.q) (par m3:ℕ) (X:J (K C.N)) :
 blkListOf C par m3 (X.image (jg C u t))=qf C.q u t (blkListOf C par m3 X):=by
 classical
 rcases zee (t:=t) h0 h2 h3 with ⟨hinj,_,hmod⟩;unfold blkListOf;rw [zi];set B:=X.filter (fun x=>x.val%2=par/\x.val%3=m3)
 have h7:(X.image (jg C u t)).filter (fun x=>x.val%2=par/\x.val%3=m3) =
  B.image (jg C u t):=by
  rw [filter_image];congr 1;ext x;simp only [B,ya,(hmod x).1,(hmod x).2.1]
 rw [h7]
 have h4:(B.image (jg C u t)).toList.Perm (B.toList.map (jg C u t)):=by
  refine (List.perm_ext_iff_of_nodup (nodup_toList _)
   ((nodup_toList B).map hinj)).2 fun z => ?_
  simp only [mem_toList,yf,yI]
 have h5:((B.image (jg C u t)).toList.map fun x=>x.val%C.q).Perm
  ((B.toList.map fun x=>x.val%C.q).map fun a=>(u*(a+t))%C.q):=by
  have h1:=h4.map (fun x:K C.N=>x.val%C.q);rw [List.map_map] at h1 ⊢
  have hfun:((fun x:K C.N=>x.val%C.q) ∘ jg C u t) =
   ((fun a=>(u*(a+t))%C.q) ∘ fun x:K C.N=>x.val%C.q) :=
   funext fun x=>(hmod x).2.2
  rwa [hfun] at h1
 have h6:=h5.trans ((jn _).symm.map (fun a=>(u*(a+t))%C.q));exact zcg h6
lemma zR (f:W ℕ -> W ℕ) (hlen:∀ L,(f L).isEmpty=L.isEmpty) :
 ∀ (Ls:W (W ℕ)),(Ls.map f).filter (fun L=>!L.isEmpty)=(Ls.filter fun L=>!L.isEmpty).map f
 | []=>rfl
 | L::Ls=>by
  simp only [yG,List.filter_cons,hlen]
  cases h:L.isEmpty <;> simp [zR f hlen Ls]
lemma za1 (q u t:ℕ):∀ (L:W ℕ),(qf q u t L).isEmpty=L.isEmpty
 | []=>rfl
 | x::xs=>by
  unfold qf;simp only [zg]
  cases qf q u t xs with
  | nil=>rfl
  | cons y ys=>unfold jL;split_ifs <;> rfl
lemma zfz {C:qa} (h0:ja C=true)
 {u t:ℕ} (h1:0< u) (h2:u< C.q) (X:J (K C.N)) :
 eBlksOf C (X.image (jg C u t))=(eBlksOf C X).map (qf C.q u t):=by
 unfold eBlksOf;rw [zm h0 h1 h2 0 0,zm h0 h1 h2 0 1,zm h0 h1 h2 0 2];exact zR (qf C.q u t) (za1 C.q u t) [blkListOf C 0 0 X,blkListOf C 0 1 X,blkListOf C 0 2 X]
lemma zf0 (h3:Bool) {C:qa} (h0:ja C=true)
 {u t:ℕ} (h1:0< u) (h2:u< C.q) (X:J (K C.N)) :
 oBlksOf h3 C (X.image (jg C u t))=(oBlksOf h3 C X).map (qf C.q u t):=by
 unfold oBlksOf
 cases h3 with
 | true =>
  simp only [yk];rw [zm h0 h1 h2 1 0,zm h0 h1 h2 1 1,zm h0 h1 h2 1 2];exact zR (qf C.q u t) (za1 C.q u t) [blkListOf C 1 0 X,blkListOf C 1 1 X,blkListOf C 1 2 X]
 | false =>
  simp only [yg,yj];rw [zm h0 h1 h2 1 2,zm h0 h1 h2 1 1,zm h0 h1 h2 1 0];exact zR (qf C.q u t) (za1 C.q u t) [blkListOf C 1 2 X,blkListOf C 1 1 X,blkListOf C 1 0 X]
lemma zcn {p a:ℕ} (hp:p.Prime) (h0:0< a) (hap:a< p) :
 ∃ b,0< b/\b< p/\(b*a)%p=1:=by
 let _:Fact p.Prime:=⟨hp⟩
 have h4:(a:K p)≠0:=by
  intro h;have hd:=(ZMod.natCast_eq_zero_iff a p).1 h
  have:=le_of_dvd h0 hd;omega
 let b:=((a:K p)⁻¹).val;have h5:b< p:=ZMod.val_lt _
 have h3:(b*a)%p=1:=by
  have h1:((b*a:ℕ):K p)=(1:K p):=by
   push_cast;simp only [b,yF,inv_mul_cancel₀ h4]
  have h2:=congrArg ZMod.val h1;rw [ZMod.val_natCast,ZMod.val_one'' hp.ne_one] at h2;exact h2
 have h6:0< b:=by
  by_contra h
  have:b=0:=by omega
  rw [this,zero_mul,zero_mod] at h3;omega
 exact ⟨b,h6,h5,h3⟩
lemma zez (h3:Bool) {C:qa} (h4:ja C=true)
 {A:J (K C.N)} (hg:jf C A) :
 ∃ A':J (K C.N),jf C A' /\
  (∀ par m3,#(A'.filter fun x=>x.val%2=par/\x.val%3=m3) =
   #(A.filter fun x=>x.val%2=par/\x.val%3=m3)) /\
  (∀ u∈qp C.q,∀ t< C.q,
   jd (sigQOf h3 C A')≤ jd (sigQOf h3 C (A'.image (jg C u t)))):=by
 classical
 have he:=qc h4
 have h6:C.q.Prime:=by rcases he.2.1 with h | h <;> rw [h] <;> decide
 have h7:0< C.q:=h6.pos;let S:J (ℕ×ℕ):=(qp C.q).toFinset ×ˢ Finset.range C.q
 have h11:S.Nonempty:=⟨(1,0),mem_product.2
  ⟨yc.2 ((qF he.2.1 1).2 ⟨by omega,by rcases he.2.1 with h | h <;> omega⟩),
   mem_range.2 h7⟩⟩
 obtain ⟨⟨u0,t0⟩,hmem0,hmin⟩:=Finset.exists_min_image S (fun p=>jd (sigQOf h3 C (A.image (jg C p.1 p.2)))) h11;rcases mem_product.1 hmem0 with ⟨hu0_m,ht0_m⟩;have h5:=(qF he.2.1 u0).1 (yc.1 hu0_m);have ht0_b:t0< C.q:=mem_range.1 ht0_m;rcases zee h4 h5.1 h5.2 with ⟨hinj0,hgood0,hmod0⟩;let A':=A.image (jg C u0 t0)
 refine ⟨A',hgood0 A hg,fun par m3 => ?_,fun u hu t ht => ?_⟩
 . rw [filter_image,card_image_of_injective _ hinj0];congr 1;ext x;simp only [ya,(hmod0 x).1,(hmod0 x).2.1]
 . have h8:=(qF he.2.1 u).1 hu;obtain ⟨u0inv,_,_,hu0inv_eq⟩:=zcn h6 h5.1 h5.2;let u':=(u*u0)%C.q;let t':=(t0+u0inv*t)%C.q
   have hu'_pos:0< u':=by
    by_contra h0;have hd:C.q∣u*u0:=yl (by omega);rcases h6.dvd_mul.1 hd with h1 | h2
    . have:=le_of_dvd h8.1 h1;omega
    . have:=le_of_dvd h5.1 h2;omega
   have hu'_lt:u'< C.q:=mod_lt _ h7;have ht'_lt:t'< C.q:=mod_lt _ h7
   have hmem':(u',t')∈S:=mem_product.2
    ⟨yc.2 ((qF he.2.1 u').2 ⟨hu'_pos,hu'_lt⟩),mem_range.2 ht'_lt⟩
   have h9:∀ par m3,blkListOf C par m3 (A'.image (jg C u t)) =
    blkListOf C par m3 (A.image (jg C u' t')):=by
    intro par m3
    rw [zm h4 h8.1 h8.2,zm h4 h5.1 h5.2,
     zm h4 hu'_pos hu'_lt,zi,zi,zi]
    have hp1:((zF ((blkListOf C par m3 A).map fun a=>(u0*(a+t0))%C.q)).map fun b=>(u*(b+t))%C.q).Perm
     ((blkListOf C par m3 A).map fun a=>(u*((u0*(a+t0))%C.q+t))%C.q):=by
     have h1:=(jn ((blkListOf C par m3 A).map fun a=>(u0*(a+t0))%C.q)).map (fun b=>(u*(b+t))%C.q);simpa only [List.map_map,Function.comp_def] using h1
    have hfn:(fun a=>(u*((u0*(a+t0))%C.q+t))%C.q) =
     (fun a=>(u'*(a+t'))%C.q):=by
     funext a
     let _:NeZero C.q:=⟨by omega⟩
     have h12:(((u*((u0*(a+t0))%C.q+t):ℕ)):K C.q) =
      (((u'*(a+t'):ℕ)):K C.q):=by
      have h13:((u0inv:K C.q)*(u0:K C.q))=1:=by
       have:=congrArg (Nat.cast (R:=K C.q)) hu0inv_eq
       simpa [ZMod.natCast_mod] using this
      simp only [u',t',cast_mul,Nat.cast_add,ZMod.natCast_mod];linear_combination (u:K C.q)*(t:K C.q)*(-h13)
     exact (yY _ _ C.q).1 h12
    rw [hfn] at hp1;exact zcg hp1
   have h10:sigQOf h3 C (A'.image (jg C u t))=sigQOf h3 C (A.image (jg C u' t')):=by
    unfold sigQOf eBlksOf oBlksOf
    cases h3 <;> simp only [yk,yg,yj,h9]
   rw [h10];exact hmin (u',t') hmem'
inductive zb3 where | mk (a b:ℕ)
inductive zg8 where | mk (a b c d:ℕ)
inductive zg9 where | mk (a b c d e f g h:ℕ)
inductive qd where | mk (b0 b1 b2 b3:Bool)
def za6 {α : Type} (b:Bool) (k:Bool -> α) : α :=
 match b with | true=>k true | false=>k false
def z4 {α : Type} (m:qd) (k:qd -> α) : α :=
 match m with
 | .mk true  true  true  true  => k (.mk true true true true)
 | .mk true  true  true  false=>k (.mk true true true false)
 | .mk true  true  false true  => k (.mk true true false true)
 | .mk true  true  false false=>k (.mk true true false false)
 | .mk true  false true  true  => k (.mk true false true true)
 | .mk true  false true  false=>k (.mk true false true false)
 | .mk true  false false true  => k (.mk true false false true)
 | .mk true  false false false=>k (.mk true false false false)
 | .mk false true  true  true  => k (.mk false true true true)
 | .mk false true  true  false=>k (.mk false true true false)
 | .mk false true  false true  => k (.mk false true false true)
 | .mk false true  false false=>k (.mk false true false false)
 | .mk false false true  true  => k (.mk false false true true)
 | .mk false false true  false=>k (.mk false false true false)
 | .mk false false false true  => k (.mk false false false true)
 | .mk false false false false=>k (.mk false false false false)
lemma zc7 {α : Type} (b:Bool) (k:Bool -> α):za6 b k=k b:=by
 cases b <;> rfl
lemma zw {α : Type} (m:qd) (k:qd -> α):z4 m k=k m:=by
 rcases m with ⟨b0,b1,b2,b3⟩;cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
def zb4:qd := .mk false false false false
def qo:qd->Bool
 | .mk false false false false=>true
 | _=>false
def zfj:qd->qd->Bool
 | .mk a0 a1 a2 a3,.mk b0 b1 b2 b3=>(a0==b0)&&(a1==b1)&&(a2==b2)&&(a3==b3)
def qg:qd->qd->Bool
 | .mk a0 a1 a2 a3,.mk b0 b1 b2 b3=>(a0&&b0)||(a1&&b1)||(a2&&b2)||(a3&&b3)
def zdr:qd->qd->qd
 | .mk a0 a1 a2 a3,.mk b0 b1 b2 b3 => .mk (a0||b0) (a1||b1) (a2||b2) (a3||b3)
def zfk:qd->qd->qd
 | .mk a0 a1 a2 a3,.mk b0 b1 b2 b3 => .mk (a0&&!b0) (a1&&!b1) (a2&&!b2) (a3&&!b3)
def zb:qd -> ℕ -> Bool
 | .mk b0 _ _ _,0=>b0
 | .mk _ b1 _ _,1=>b1
 | .mk _ _ b2 _,2=>b2
 | .mk _ _ _ b3,_=>b3
def q8:ℕ -> qd
 | 0 => .mk true false false false
 | 1 => .mk false true false false
 | 2 => .mk false false true false
 | _ => .mk false false false true
def jH:ℕ -> qd
 | 2 => .mk true true false false
 | 3 => .mk true true true false
 | 4 => .mk true true true true
 | _=>zb4
def zx (m3 qv:ℕ):W (ℕ×ℕ)->qd
 | [(m0,q0),(m1,q1)] =>
  .mk (!Nat.beq m0 m3&&!Nat.beq q0 qv) (!Nat.beq m1 m3&&!Nat.beq q1 qv) false false
 | [(m0,q0),(m1,q1),(m2,q2)] =>
  .mk (!Nat.beq m0 m3&&!Nat.beq q0 qv) (!Nat.beq m1 m3&&!Nat.beq q1 qv) (!Nat.beq m2 m3&&!Nat.beq q2 qv) false
 | [(m0,q0),(m1,q1),(m2,q2),(m3e,q3e)] =>
  .mk (!Nat.beq m0 m3&&!Nat.beq q0 qv) (!Nat.beq m1 m3&&!Nat.beq q1 qv) (!Nat.beq m2 m3&&!Nat.beq q2 qv) (!Nat.beq m3e m3&&!Nat.beq q3e qv)
 | _=>zb4
def zq (cur:qd):W (ℕ×ℕ×qd)->qd
 | []=>cur
 | (_,_,om)::rest =>
  if qg cur om then z4 (zdr cur om) fun c'=>zq c' rest
  else zq cur rest
def zy (init:qd) (oList:W (ℕ×ℕ×qd)):qd :=
 z4 (zq init oList) fun m1 =>
  if zfj m1 init then m1
  else z4 (zq m1 oList) fun m2 =>
   if zfj m2 m1 then m2
   else z4 (zq m2 oList) fun m3=>m3
lemma zh (a b:qd) :
 qg a b=true↔∃ i< 4,zb a i=true/\zb b i=true:=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩;constructor
 . intro h;simp only [qg,or_eq_true,yJ] at h;rcases h with ((⟨h1,h2⟩ | ⟨h1,h2⟩) | ⟨h1,h2⟩) | ⟨h1,h2⟩
   . exact ⟨0,by decide,h1,h2⟩
   . exact ⟨1,by decide,h1,h2⟩
   . exact ⟨2,by decide,h1,h2⟩
   . exact ⟨3,by decide,h1,h2⟩
 . rintro ⟨i,hi,h1,h2⟩
   interval_cases i <;> simp [qg,zb] at h1 h2 ⊢ <;> simp [h1,h2]
lemma zv (a b:qd) {i:ℕ} (hi:i< 4) :
 zb (zdr a b) i=(zb a i||zb b i):=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩
 interval_cases i <;> rfl
lemma zgq (a b:qd) {i:ℕ} (hi:i< 4) :
 zb (zfk a b) i=(zb a i&&!zb b i):=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩
 interval_cases i <;> rfl
lemma zc8 (a b:qd):zfj a b=true↔a=b:=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩
 cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [zfj]
lemma zef (a:qd):qo a=true↔∀ i< 4,zb a i=false:=by
 rcases a with ⟨a0,a1,a2,a3⟩;constructor
 . intro h i hi
   cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> try (simp [qo] at h)
   interval_cases i <;> rfl
 . intro h;have h0:=h 0 (by decide);have h1:=h 1 (by decide);have h2:=h 2 (by decide);have h3:=h 3 (by decide);simp only [zb] at h0 h1 h2 h3;rw [h0,h1,h2,h3];rfl
lemma zf1 {n:ℕ} (hn2:2≤ n) (hn4:n≤ 4) {i:ℕ} (hi:i< 4) :
 zb (jH n) i=decide (i< n):=by
 interval_cases n <;> interval_cases i <;> rfl
lemma ze0 {j i:ℕ} (hj:j< 4) (hi:i< 4) :
 zb (q8 j) i=decide (i=j):=by
 interval_cases j <;> interval_cases i <;> rfl
lemma zc9 {C:qa} (h0:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 {x y:K C.N} (hx:x∈A) (hy:y∈A)
 (h2:x.val%2≠y.val%2) (h3:x.val%3≠y.val%3) (hq:x.val%C.q≠y.val%C.q) :
 x.val%C.r=y.val%C.r:=by
 have he:=qc h0;have h1:0< C.N:=he.1;let _:NeZero C.N:=⟨by omega⟩;have h4:=he.2.2.2.2.2.1;have h5:=he.2.2.2.2.2.2.1;have h8:2∣C.N:=yl he.2.2.2.1;have h9:3∣C.N:=((by decide:3∣6).trans (yo 6 C.q)).trans ((yo _ C.r).trans (h4▸h5));have hqd:C.q∣C.N:=((yn C.q 6).trans (yo _ C.r)).trans (h4▸h5);have hrd:C.r∣C.N:=(yn C.r _).trans (h4▸h5)
 have h6:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h7:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
 have hnu:=hg.hnu x hx y hy;rw [← yF (y - x),ZMod.isUnit_iff_coprime] at hnu;obtain ⟨p,hp,hpdvd_val,hpdvd_N⟩:=Nat.Prime.not_coprime_iff_dvd.1 hnu;rcases zew h0 hp hpdvd_N with rfl | rfl | rfl | rfl
 . exact (h2 ((qe h1 (by decide) h8 x y).2 (mod_eq_zero_of_dvd hpdvd_val))).elim
 . exact (h3 ((qe h1 (by decide) h9 x y).2 (mod_eq_zero_of_dvd hpdvd_val))).elim
 . exact (hq ((qe h1 h6 hqd x y).2 (mod_eq_zero_of_dvd hpdvd_val))).elim
 . exact (qe h1 h7 hrd x y).2 (mod_eq_zero_of_dvd hpdvd_val)
def jN (C:qa) (eZ:W (K C.N)) (rv:ℕ) (m:qd):Prop :=
 ∀ i,i< 4->zb m i=true->∃ hlt:i< eZ.length,(eZ[i]'hlt).val%C.r=rv
lemma zI {C:qa} (h5:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (eZ:W (K C.N)) (h0:2≤ eZ.length) (h1:eZ.length≤ 4)
 (h6:∀ x∈eZ,x∈A) (h2:∀ x∈eZ,x.val%2=0)
 (y:K C.N) (h7:y∈A) (h4:y.val%2=1) :
 let eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q))
 let om:=zx (y.val%3) (y.val%C.q) eFwd
 jN C eZ (y.val%C.r) om /\
 ∀ i,i< 4->zb om i=true->i< eZ.length:=by
 dsimp only
 have h8:∀ i,i< 4 ->
  zb (zx (y.val%3) (y.val%C.q) (eZ.map fun x=>(x.val%3,x.val%C.q))) i=true ->
  ∃ hlt:i< eZ.length,(eZ[i]'hlt).val%3≠y.val%3/\(eZ[i]'hlt).val%C.q≠y.val%C.q:=by
  intro i hi hm
  match heZ:eZ with
  | [x0,x1] =>
   rw [heZ] at hm;simp only [yG,map_nil,zx] at hm
   interval_cases i <;> simp only [zb,yJ,Bool.not_eq_true',zE,beq_eq_false_iff_ne] at hm
   . exact ⟨by simp,hm⟩
   . exact ⟨by simp,hm⟩
   . cases hm
   . cases hm
  | [x0,x1,x2] =>
   rw [heZ] at hm;simp only [yG,map_nil,zx] at hm
   interval_cases i <;> simp only [zb,yJ,Bool.not_eq_true',zE,beq_eq_false_iff_ne] at hm
   . exact ⟨by simp,hm⟩
   . exact ⟨by simp,hm⟩
   . exact ⟨by simp,hm⟩
   . cases hm
  | [x0,x1,x2,x3] =>
   rw [heZ] at hm;simp only [yG,map_nil,zx] at hm
   interval_cases i <;> simp only [zb,yJ,Bool.not_eq_true',zE,beq_eq_false_iff_ne] at hm
   . exact ⟨by simp,hm⟩
   . exact ⟨by simp,hm⟩
   . exact ⟨by simp,hm⟩
   . exact ⟨by simp,hm⟩
  | []=>rw [heZ] at h0;simp at h0
  | [_]=>rw [heZ] at h0;simp at h0
  | _::_::_::_::_::_=>rw [heZ] at h1;simp at h1;omega
 refine ⟨fun i hi hm => ?_,fun i hi hm=>(h8 i hi hm).1⟩
 rcases h8 i hi hm with ⟨hlt,h3,hq⟩
 refine ⟨hlt,zc9 h5 hg (h6 _ (yS hlt)) h7 ?_ h3 hq⟩
 rw [h2 _ (yS hlt),h4];decide
lemma jK {C:qa} (eZ:W (K C.N)) (rv:ℕ) :
 ∀ (h0:W (ℕ×ℕ×qd)) (cur:qd),
  (∀ t∈h0,∃ r',jN C eZ r' t.2.2) ->
  jN C eZ rv cur ->
  jN C eZ rv (zq cur h0) /\
  (∀ i< 4,zb cur i=true->zb (zq cur h0) i=true)
 | [],cur,_,hcur=>⟨hcur,fun _ _ h=>h⟩
 | (m3,qv,om)::rest,cur,ho,hcur=>by
  unfold zq;have hrest:∀ t∈rest,∃ r',jN C eZ r' t.2.2:=fun t ht=>ho t (yh _ ht)
  by_cases hov:qg cur om=true
  . rw [yp hov,zw];rcases ho (m3,qv,om) (by simp) with ⟨r',hr'⟩;rcases (zh cur om).1 hov with ⟨j,hj4,hjc,hjo⟩;rcases hcur j hj4 hjc with ⟨hlt1,hrv1⟩;rcases hr' j hj4 hjo with ⟨hlt2,hrv2⟩;have hr'_eq:r'=rv:=hrv2.symm.trans hrv1;subst hr'_eq
    have hor:jN C eZ r' (zdr cur om):=by
     intro i hi hget;rw [zv cur om hi,or_eq_true] at hget;rcases hget with h1 | h2
     . exact hcur i hi h1
     . exact hr' i hi h2
    have ih:=jK eZ r' rest (zdr cur om) hrest hor;exact ⟨ih.1,fun i hi hget=>ih.2 i hi (by rw [zv cur om hi,hget];rfl)⟩
  . rw [yq hov];exact jK eZ rv rest cur hrest hcur
def qP:qd -> ℕ
 | .mk b0 b1 b2 b3=>(if b0 then 1 else 0)+(if b1 then 1 else 0)+(if b2 then 1 else 0)+(if b3 then 1 else 0)
lemma zb9 {a b:qd} (h:∀ i< 4,zb a i=true->zb b i=true) :
 qP a≤ qP b/\(a≠b->qP a< qP b):=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩;have h0:=h 0 (by decide);have h1:=h 1 (by decide);have h2:=h 2 (by decide);have h3:=h 3 (by decide);simp only [zb] at h0 h1 h2 h3
 cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  simp_all [qP]
lemma jW {cur:qd} :
 ∀ (h0:W (ℕ×ℕ×qd)),
  (∀ i< 4,zb cur i=true->zb (zq cur h0) i=true) /\
  (∀ t∈h0,qg cur t.2.2=true ->
   ∀ i< 4,zb t.2.2 i=true->zb (zq cur h0) i=true)
 | []=>⟨fun _ _ h=>h,fun _ ht=>by simp at ht⟩
 | (m3,qv,om)::rest=>by
  unfold zq
  by_cases hov:qg cur om=true
  . rw [yp hov,zw];have ih:=jW (cur:=zdr cur om) rest
    refine ⟨fun i hi h=>ih.1 i hi (by rw [zv cur om hi,h];rfl),fun t ht hovt i hi hget => ?_⟩
    rcases yH.1 ht with rfl | htr
    . exact ih.1 i hi (by rw [zv cur om hi,hget];simp)
    . have hov':qg (zdr cur om) t.2.2=true:=by
       rcases (zh cur t.2.2).1 hovt with ⟨j,hj4,h1,h2⟩;exact (zh _ _).2 ⟨j,hj4,by rw [zv cur om hj4,h1];rfl,h2⟩
      exact ih.2 t htr hov' i hi hget
  . rw [yq hov];have ih:=jW (cur:=cur) rest
    refine ⟨ih.1,fun t ht hovt i hi hget => ?_⟩
    rcases yH.1 ht with rfl | htr
    . exact (hov hovt).elim
    . exact ih.2 t htr hovt i hi hget
lemma za2 {C:qa} (eZ:W (K C.N)) (rv:ℕ)
 (h3:qd) (hinit_ne:qo h3=false) (h4:jN C eZ rv h3)
 (h0:W (ℕ×ℕ×qd)) (ho:∀ t∈h0,∃ r',jN C eZ r' t.2.2) :
 let cm:=zy h3 h0
 jN C eZ rv cm /\
 (∀ i< 4,zb h3 i=true->zb cm i=true) /\
 (∀ t∈h0,qg cm t.2.2=true->∀ i< 4,zb t.2.2 i=true->zb cm i=true):=by
 dsimp only;unfold zy;rw [zw];set m1:=zq h3 h0;have h5:=jK eZ rv h0 h3 ho h4;have h8:=jW (cur:=h3) h0
 have hinit_pop:1≤ qP h3:=by
  rcases h3 with ⟨b0,b1,b2,b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all [qo,qP]
 by_cases h1:zfj m1 h3=true
 . rw [yp h1];have h12:m1=h3:=(zc8 m1 h3).1 h1
   refine ⟨h5.1,h5.2,fun t ht hov i hi hget => ?_⟩
   rw [h12] at hov;exact h8.2 t ht hov i hi hget
 . rw [yq h1,zw];have h13:h3≠m1:=fun heq=>h1 ((zc8 m1 h3).2 heq.symm);have hpop1:qP h3< qP m1:=(zb9 h5.2).2 h13;set m2:=zq m1 h0;have h6:=jK eZ rv h0 m1 ho h5.1;have h9:=jW (cur:=m1) h0
   by_cases h2:zfj m2 m1=true
   . rw [yp h2];have h14:m2=m1:=(zc8 m2 m1).1 h2
     refine ⟨h6.1,fun i hi h=>h6.2 i hi (h5.2 i hi h),fun t ht hov i hi hget => ?_⟩
     rw [h14] at hov;exact h9.2 t ht hov i hi hget
   . rw [yq h2,zw];have h15:m1≠m2:=fun heq=>h2 ((zc8 m2 m1).2 heq.symm);have hpop2:qP m1< qP m2:=(zb9 h6.2).2 h15;set m3:=zq m2 h0;have h7:=jK eZ rv h0 m2 ho h6.1;have h10:=jW (cur:=m2) h0;have hpop3_le:qP m2≤ qP m3:=(zb9 h7.2).1
     refine ⟨h7.1,fun i hi h=>h7.2 i hi (h6.2 i hi (h5.2 i hi h)),fun t ht hov i hi hget => ?_⟩
     by_cases h3eq:m2=m3
     . rw [← h3eq] at hov;exact h10.2 t ht hov i hi hget
     . have hpop3:qP m2< qP m3:=(zb9 h7.2).2 h3eq
       have h11:qP m3=4:=by
        have:qP m3≤ 4:=by rcases m3 with ⟨a,b,c,d⟩;cases a <;> cases b <;> cases c <;> cases d <;> decide
        omega
       rcases m3 with ⟨a,b,c,d⟩
       cases a <;> cases b <;> cases c <;> cases d <;> try (simp [qP] at h11)
       interval_cases i <;> rfl
structure zai where
 par:ℕ
 m3:ℕ
 qv:ℕ
deriving DecidableEq
structure z9 where
 par:ℕ
 m3:ℕ
 qv:ℕ
 rv:ℕ
def qb (C:qa) (x:K C.N):zai :=
 ⟨x.val%2,x.val%3,x.val%C.q⟩
def ql (C:qa) (x:K C.N):z9 :=
 ⟨x.val%2,x.val%3,x.val%C.q,x.val%C.r⟩
def zg6:ℕ -> W ℕ
 | 0=>[0,1,2,3,4] | 1=>[1,2,3,4] | 2=>[2,3,4] | 3=>[3,4] | 4=>[4] | _=>[]
def zg7:ℕ -> W ℕ
 | 0=>[0,1,2,3,4,5,6] | 1=>[1,2,3,4,5,6] | 2=>[2,3,4,5,6]
 | 3=>[3,4,5,6] | 4=>[4,5,6] | 5=>[5,6] | 6=>[6] | _=>[]
def zcz (q lo:ℕ):W ℕ :=
 if Nat.beq q 5 then zg6 lo else zg7 lo
def zgk:ℕ -> W ℕ
 | 7=>[0,1,2,3,4,5,6]
 | 11=>[0,1,2,3,4,5,6,7,8,9,10]
 | _=>[0,1,2,3,4,5,6,7,8,9,10,11,12]
lemma zgc {q lo a:ℕ} (hq:q=5\/q=7) (hlo:lo≤ a) (ha:a< q) :
 a∈zcz q lo:=by
 unfold zcz;rcases hq with rfl | rfl
 . simp only [show Nat.beq 5 5=true from rfl,yk]
   have hlo5:lo< 5:=by omega
   interval_cases lo <;> interval_cases a <;> decide
 . simp only [show Nat.beq 7 5=false from rfl,yg,yj]
   have hlo7:lo< 7:=by omega
   interval_cases lo <;> interval_cases a <;> decide
lemma zgz {r a:ℕ} (hr:r=7\/r=11\/r=13) (ha:a< r) :
 a∈zgk r:=by
 rcases hr with rfl | rfl | rfl <;> interval_cases a <;> decide
def zT {α : Type} (c:W α):W (W α)->W (W α)
 | []=>[c]
 | x::xs=>if ble x.length c.length then c::x::xs else x::zT c xs
def zB {α : Type}:W (W α)->W (W α)
 | []=>[]
 | c::cs=>zT c (zB cs)
lemma zdn {α β : Type} (f : α -> β) (c:W α) :
 ∀ (L:W (W α)),(zT c L).map (List.map f)=zT (c.map f) (L.map (List.map f))
 | []=>rfl
 | x::xs=>by
  simp only [yG,zT,yQ]
  split_ifs
  . rfl
  . simp only [yG,zdn f c xs]
lemma zeg {α β : Type} (f : α -> β) :
 ∀ (L:W (W α)),(zB L).map (List.map f)=zB (L.map (List.map f))
 | []=>rfl
 | c::cs=>by
  simp only [yG,zB,zdn,zeg f cs]
lemma zda {α : Type} (c:W α) :
 ∀ (L:W (W α)),(zT c L).Perm (c::L)
 | []=>List.Perm.refl _
 | x::xs=>by
  unfold zT
  split_ifs
  . exact List.Perm.refl _
  . exact ((zda c xs).cons x).trans (List.Perm.swap c x xs)
lemma zdv {α : Type}:∀ (L:W (W α)),(zB L).Perm L
 | []=>List.Perm.refl _
 | c::cs=>(zda c (zB cs)).trans ((zdv cs).cons c)
def zb5 (cm:qd):ℕ -> W (ℕ×ℕ)->W zai
 | _,[]=>[]
 | idx,(m3,qv)::rest =>
  if zb cm idx then ⟨0,m3,qv⟩::zb5 cm (idx+1) rest
  else zb5 cm (idx+1) rest
def zb6 (cm:qd):W (ℕ×ℕ×qd)->W zai
 | []=>[]
 | (m3,qv,om)::rest =>
  if qg cm om then ⟨1,m3,qv⟩::zb6 cm rest
  else zb6 cm rest
def q4:W (ℕ×ℕ×qd)->W (W zai)
 | []=>[]
 | (m3,qv,om)::rest =>
  if qo om then [⟨1,m3,qv⟩]::q4 rest
  else q4 rest
def qh (eFwd:W (ℕ×ℕ)) (oFwd:W (ℕ×ℕ×qd))
 (i:ℕ) (rem:qd) (acc:W (W zai)):qd×W (W zai) :=
 if zb rem i then
  z4 (zy (q8 i) oFwd) fun cm =>
   let comp:=zb5 cm 0 eFwd++zb6 cm oFwd
   z4 (zfk rem cm) fun rem'=>(rem',comp::acc)
 else (rem,acc)
def jF (eFwd:W (ℕ×ℕ)) (oFwd:W (ℕ×ℕ×qd)):W (W zai) :=
 match qh eFwd oFwd 0 (jH eFwd.length) [] with
 | (r0,a0) =>
  match qh eFwd oFwd 1 r0 a0 with
  | (r1,a1) =>
   match qh eFwd oFwd 2 r1 a1 with
   | (r2,a2) =>
    match qh eFwd oFwd 3 r2 a2 with
    | (_,a3)=>zB (a3.reverse++q4 oFwd)
def zk {N:ℕ} (cm:qd):ℕ -> W (K N)->W (K N)
 | _,[]=>[]
 | idx,x::rest =>
  if zb cm idx then x::zk cm (idx+1) rest
  else zk cm (idx+1) rest
def qk {N:ℕ} (cm:qd) (omOf:K N->qd):W (K N)->W (K N)
 | []=>[]
 | y::rest =>
  if qg cm (omOf y) then y::qk cm omOf rest
  else qk cm omOf rest
def jq {N:ℕ} (omOf:K N->qd):W (K N)->W (W (K N))
 | []=>[]
 | y::rest =>
  if qo (omOf y) then [y]::jq omOf rest
  else jq omOf rest
def jr {N:ℕ} (eZ oZ:W (K N)) (omOf:K N->qd)
 (oFwd:W (ℕ×ℕ×qd)) (i:ℕ) (rem:qd) (acc:W (W (K N))) :
 qd×W (W (K N)) :=
 if zb rem i then
  let cm:=zy (q8 i) oFwd
  let comp:=zk cm 0 eZ++qk cm omOf oZ
  (zfk rem cm,comp::acc)
 else (rem,acc)
def jU {C:qa} (eZ oZ:W (K C.N)):W (W (K C.N)) :=
 let eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q))
 let omOf:=fun y:K C.N=>zx (y.val%3) (y.val%C.q) eFwd
 let oFwd:=oZ.map (fun y=>(y.val%3,y.val%C.q,omOf y))
 let (r0,a0):=jr eZ oZ omOf oFwd 0 (jH eZ.length) []
 let (r1,a1):=jr eZ oZ omOf oFwd 1 r0 a0
 let (r2,a2):=jr eZ oZ omOf oFwd 2 r1 a1
 let (_,a3):=jr eZ oZ omOf oFwd 3 r2 a2
 zB (a3.reverse++jq omOf oZ)
lemma zco {C:qa} (cm:qd) :
 ∀ (idx:ℕ) (eZ:W (K C.N)),(∀ x∈eZ,x.val%2=0) ->
  (zk cm idx eZ).map (qb C)=zb5 cm idx (eZ.map fun x=>(x.val%3,x.val%C.q))
 | _,[],_=>rfl
 | idx,x::rest,he=>by
  simp only [yG,zk,zb5]
  split_ifs
  . simp only [yG,qb,he x (by simp),
     zco cm (idx+1) rest (fun z hz=>he z (yh x hz))]
  . exact zco cm (idx+1) rest (fun z hz=>he z (yh x hz))
lemma zcp {C:qa} (cm:qd) (omOf:K C.N->qd) :
 ∀ (oZ:W (K C.N)),(∀ y∈oZ,y.val%2=1) ->
  (qk cm omOf oZ).map (qb C)=zb6 cm (oZ.map fun y=>(y.val%3,y.val%C.q,omOf y))
 | [],_=>rfl
 | y::rest,ho=>by
  simp only [yG,qk,zb6]
  split_ifs
  . simp only [yG,qb,ho y (by simp),
     zcp cm omOf rest (fun z hz=>ho z (yh y hz))]
  . exact zcp cm omOf rest (fun z hz=>ho z (yh y hz))
lemma za3 {C:qa} (omOf:K C.N->qd) :
 ∀ (oZ:W (K C.N)),(∀ y∈oZ,y.val%2=1) ->
  (jq omOf oZ).map (List.map (qb C)) =
   q4 (oZ.map fun y=>(y.val%3,y.val%C.q,omOf y))
 | [],_=>rfl
 | y::rest,ho=>by
  simp only [yG,jq,q4]
  split_ifs
  . simp only [yG,map_nil,qb,ho y (by simp),
     za3 omOf rest (fun z hz=>ho z (yh y hz))]
  . exact za3 omOf rest (fun z hz=>ho z (yh y hz))
lemma qw {N:ℕ} (cm:qd) :
 ∀ (idx:ℕ) (L:W (K N)),L.Nodup ->
  (zk cm idx L).Nodup /\
  ∀ x,x∈zk cm idx L↔∃ (k:ℕ) (hk:k< L.length),L[k]'hk=x/\zb cm (idx+k)=true
 | _,[],_=>⟨List.nodup_nil,fun _=>by simp [zk]⟩
 | idx,a::rest,hnd=>by
  rcases yP.1 hnd with ⟨ha_not,hrest_nd⟩;have ih:=qw cm (idx+1) rest hrest_nd;simp only [zk]
  have hsub:∀ z∈zk cm (idx+1) rest,z∈rest:=fun z hz=>by
   rcases (ih.2 z).1 hz with ⟨k,hk,rfl,_⟩;exact yS hk
  by_cases hget:zb cm idx=true
  . rw [yp hget]
    refine ⟨yP.2 ⟨fun h=>ha_not (hsub a h),ih.1⟩,fun x => ?_⟩
    simp only [yH,ih.2];constructor
    . rintro (rfl | ⟨k,hk,rfl,hm⟩)
      . exact ⟨0,by simp,rfl,by simpa using hget⟩
      . exact ⟨k+1,by simp;omega,rfl,by rwa [show idx+(k+1)=idx+1+k by omega]⟩
    . rintro ⟨k,hk,rfl,hm⟩
      cases k with
      | zero=>exact inl rfl
      | succ k' =>
       exact inr ⟨k',by simp at hk;omega,rfl,by rwa [show idx+1+k'=idx+(k'+1) by omega]⟩
  . rw [yq hget]
    refine ⟨ih.1,fun x => ?_⟩
    rw [ih.2];constructor
    . rintro ⟨k,hk,rfl,hm⟩
      exact ⟨k+1,by simp;omega,rfl,by rwa [show idx+(k+1)=idx+1+k by omega]⟩
    . rintro ⟨k,hk,rfl,hm⟩
      cases k with
      | zero=>simp only [add_zero] at hm;exact (hget hm).elim
      | succ k' =>
       exact ⟨k',by simp at hk;omega,rfl,by rwa [show idx+1+k'=idx+(k'+1) by omega]⟩
lemma zG {N:ℕ} (cm:qd) (omOf:K N->qd) :
 ∀ (L:W (K N)),L.Nodup ->
  (qk cm omOf L).Nodup /\
  ∀ y,y∈qk cm omOf L↔y∈L/\qg cm (omOf y)=true
 | [],_=>⟨List.nodup_nil,fun _=>by simp [qk]⟩
 | y::rest,hnd=>by
  rcases yP.1 hnd with ⟨hy_not,hrest_nd⟩;have ih:=zG cm omOf rest hrest_nd;simp only [qk]
  by_cases hov:qg cm (omOf y)=true
  . rw [yp hov]
    refine ⟨yP.2 ⟨fun h=>hy_not ((ih.2 y).1 h).1,ih.1⟩,fun z => ?_⟩
    simp only [yH,ih.2];constructor
    . rintro (rfl | ⟨hz,ho⟩)
      . exact ⟨inl rfl,hov⟩
      . exact ⟨inr hz,ho⟩
    . rintro ⟨rfl | hz,ho⟩
      . exact inl rfl
      . exact inr ⟨hz,ho⟩
  . rw [yq hov]
    refine ⟨ih.1,fun z => ?_⟩
    rw [ih.2];simp only [yH];constructor
    . rintro ⟨hz,ho⟩;exact ⟨inr hz,ho⟩
    . rintro ⟨rfl | hz,ho⟩
      . exact (hov ho).elim
      . exact ⟨hz,ho⟩
lemma zcu {N:ℕ} (omOf:K N->qd) :
 ∀ (L:W (K N)),L.Nodup ->
  (jq omOf L).flatten.Nodup /\
  (∀ c∈jq omOf L,∃ y∈L,c=[y]/\qo (omOf y)=true) /\
  ∀ y,y∈(jq omOf L).flatten↔y∈L/\qo (omOf y)=true
 | [],_=>⟨List.nodup_nil,fun _ h=>by simp [jq] at h,fun _=>by simp [jq]⟩
 | y::rest,hnd=>by
  rcases yP.1 hnd with ⟨hy_not,hrest_nd⟩;have ih:=zcu omOf rest hrest_nd;simp only [jq]
  by_cases hemp:qo (omOf y)=true
  . rw [yp hemp];simp only [flatten_cons,singleton_append]
    refine ⟨yP.2 ⟨fun h=>hy_not ((ih.2.2 y).1 h).1,ih.1⟩,fun c hc => ?_,fun z => ?_⟩
    . rcases yH.1 hc with rfl | hcr
      . exact ⟨y,by simp,rfl,hemp⟩
      . rcases ih.2.1 c hcr with ⟨w,hw,rfl,he⟩;exact ⟨w,yh y hw,rfl,he⟩
    . simp only [yH,ih.2.2];constructor
      . rintro (rfl | ⟨hz,he⟩);exact ⟨inl rfl,hemp⟩;exact ⟨inr hz,he⟩
      . rintro ⟨rfl | hz,he⟩;exact inl rfl;exact inr ⟨hz,he⟩
  . rw [yq hemp]
    refine ⟨ih.1,fun c hc => ?_,fun z => ?_⟩
    . rcases ih.2.1 c hc with ⟨w,hw,rfl,he⟩;exact ⟨w,yh y hw,rfl,he⟩
    . rw [ih.2.2];simp only [yH];constructor
      . rintro ⟨hz,he⟩;exact ⟨inr hz,he⟩
      . rintro ⟨rfl | hz,he⟩;exact (hemp he).elim;exact ⟨hz,he⟩
lemma qT {C:qa} (h9:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (eZ oZ:W (K C.N)) (h10:eZ.Nodup) (h11:oZ.Nodup)
 (h4:2≤ eZ.length) (h5:eZ.length≤ 4)
 (h6:∀ x∈eZ,x.val%2=0) (h7:∀ y∈oZ,y.val%2=1)
 (h8:(eZ++oZ).toFinset=A) :
 let eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q))
 let oFwd:=oZ.map (fun y=>(y.val%3,y.val%C.q,zx (y.val%3) (y.val%C.q) eFwd))
 let compsZ:=jU (C:=C) eZ oZ
 compsZ.map (List.map (qb C))=jF eFwd oFwd /\
 (∀ c∈compsZ,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv) /\
 compsZ.flatten.Nodup/\compsZ.flatten.toFinset=A:=by
 classical
 dsimp only;set eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q));set h12:=fun y:K C.N=>zx (y.val%3) (y.val%C.q) eFwd;set oFwd:=oZ.map (fun y=>(y.val%3,y.val%C.q,h12 y));have heA:∀ x∈eZ,x∈A:=fun x hx=>h8▸yc.2 (yV oZ hx);have hoA:∀ y∈oZ,y∈A:=fun y hy=>h8▸yc.2 (yU eZ hy)
 have h22:∀ x∈eZ,x∉oZ:=fun x hx hxo=>by
  have h1:=h6 x hx;have h2:=h7 x hxo;omega
 have h50:∀ t∈oFwd,∃ r',jN C eZ r' t.2.2:=by
  intro t ht;rcases yI.1 ht with ⟨y,hy,rfl⟩;exact ⟨y.val%C.r,(zI h9 hg eZ h4 h5 heA h6 y (hoA y hy) (h7 y hy)).1⟩
 have h33:∀ (cm1 init2:qd),
  (∀ t∈oFwd,qg cm1 t.2.2=true->∀ j< 4,zb t.2.2 j=true->zb cm1 j=true) ->
  (∀ j< 4,zb cm1 j=true->zb init2 j=false) ->
  ∀ j< 4,zb cm1 j=true->zb (zy init2 oFwd) j=false:=by
  intro cm1 init2 hclosed hdj
  have h34:∀ (cur:qd) (L:W (ℕ×ℕ×qd)),
   (∀ t∈L,t∈oFwd) ->
   (∀ j< 4,zb cm1 j=true->zb cur j=false) ->
   ∀ j< 4,zb cm1 j=true->zb (zq cur L) j=false:=by
   intro cur L;induction L generalizing cur with
   | nil=>intro _ hc;exact hc
   | cons t rest ih =>
    intro hL hc;rcases t with ⟨m3,qv,om⟩;unfold zq
    by_cases hov:qg cur om=true
    . rw [yp hov,zw]
      have h43:∀ j< 4,zb cm1 j=true->zb om j=false:=by
       intro j hj hc1;by_contra hne
       have h51:zb om j=true:=by cases hm:zb om j <;> simp_all
       have h52:qg cm1 om=true:=(zh cm1 om).2 ⟨j,hj,hc1,h51⟩;rcases (zh cur om).1 hov with ⟨k,hk4,hck,homk⟩;have h46:zb cm1 k=true:=hclosed (m3,qv,om) (hL _ (by simp)) h52 k hk4 homk
       have:=hc k hk4 h46
       rw [hck] at this;cases this
      exact ih (zdr cur om) (fun u hu=>hL u (yh _ hu))
       (fun j hj hc1=>by rw [zv cur om hj,hc j hj hc1,h43 j hj hc1];rfl)
    . rw [yq hov];exact ih cur (fun u hu=>hL u (yh _ hu)) hc
  unfold zy;rw [zw];have h1:=h34 init2 oFwd (fun _ h=>h) hdj
  split_ifs
  . exact h1
  . rw [zw];have h2:=h34 _ oFwd (fun _ h=>h) h1
    split_ifs
    . exact h2
    . rw [zw];exact h34 _ oFwd (fun _ h=>h) h2
 have h16:∀ (i:ℕ) (hi:i< 4) (rem:qd) (accZ:W (W (K C.N)))
  (accN:W (W zai)) (seen:qd),
  accZ.map (List.map (qb C))=accN ->
  (∀ j< 4,zb rem j=(zb (jH eZ.length) j&&!zb seen j)) ->
  (∀ j< 4,zb seen j=true->j< eZ.length) ->
  (∀ t∈oFwd,qg seen t.2.2=true->∀ j< 4,zb t.2.2 j=true->zb seen j=true) ->
  (∀ c∈accZ,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv) ->
  accZ.flatten.Nodup ->
  (∀ x∈eZ,x∈accZ.flatten↔∃ (k:ℕ) (hk:k< eZ.length),eZ[k]'hk=x/\zb seen k=true) ->
  (∀ y∈oZ,y∈accZ.flatten↔qg seen (h12 y)=true) ->
  (∀ z∈accZ.flatten,z∈eZ\/z∈oZ) ->
  let (rem',accZ'):=jr eZ oZ h12 oFwd i rem accZ;let (remN',accN'):=qh eFwd oFwd i rem accN
  rem'=remN'/\accZ'.map (List.map (qb C))=accN' /\
  ∃ seen',
   (∀ j< 4,zb rem' j=(zb (jH eZ.length) j&&!zb seen' j)) /\
   (∀ j< 4,zb seen' j=true->j< eZ.length) /\
   (∀ j< 4,zb seen j=true->zb seen' j=true) /\
   (i< eZ.length->zb seen' i=true) /\
   (∀ t∈oFwd,qg seen' t.2.2=true->∀ j< 4,zb t.2.2 j=true->zb seen' j=true) /\
   (∀ c∈accZ',c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv) /\
   accZ'.flatten.Nodup /\
   (∀ x∈eZ,x∈accZ'.flatten↔∃ (k:ℕ) (hk:k< eZ.length),eZ[k]'hk=x/\zb seen' k=true) /\
   (∀ y∈oZ,y∈accZ'.flatten↔qg seen' (h12 y)=true) /\
   (∀ z∈accZ'.flatten,z∈eZ\/z∈oZ):=by
  intro i hi rem accZ accN seen hmap hrem hseen_lt hseen_cl hacc_ok hacc_nd hacc_e hacc_o hacc_mem;unfold jr qh
  by_cases hri:zb rem i=true
  . rw [yp hri,yp hri,zw,zw];dsimp only;have h17:=(hrem i hi).symm;rw [hri,zf1 h4 h5 hi,yJ] at h17;have h19:i< eZ.length:=of_decide_eq_true h17.1
    have h26:zb seen i=false:=by cases hs:zb seen i <;> simp_all
    have h39:qo (q8 i)=false:=by interval_cases i <;> rfl
    have h40:jN C eZ ((eZ[i]'h19).val%C.r) (q8 i):=by
     intro j hj hm;rw [ze0 hi hj] at hm;have hji:j=i:=of_decide_eq_true hm;subst hji;exact ⟨h19,rfl⟩
    set cm:=zy (q8 i) oFwd;have hcm:=za2 eZ ((eZ[i]'h19).val%C.r) (q8 i) h39 h40 oFwd h50;have h38:zb cm i=true:=hcm.2.1 i hi (by rw [ze0 hi hi];simp)
    have h29:∀ j< 4,zb seen j=true->zb cm j=false :=
     h33 seen (q8 i) hseen_cl fun j hj hsj=>by
      rw [ze0 hi hj]
      have:j≠i:=fun h=>by subst h;rw [hsj] at h26;cases h26
      simp [this]
    set h13:=zk cm 0 eZ++qk cm h12 oZ
    have h30:h13.map (qb C)=zb5 cm 0 eFwd++zb6 cm oFwd:=by
     simp only [h13,yR,zco cm 0 eZ h6,zcp cm h12 oZ h7];rfl
    have hce:=qw cm 0 eZ h10;have hco:=zG cm h12 oZ h11
    have h35:h13≠[]:=by
     intro hemp
     have h44:eZ[i]'h19∈h13 :=
      yV _ ((hce.2 _).2 ⟨i,h19,rfl,by simpa using h38⟩)
     rw [hemp] at h44;simp at h44
    have h24:h13.Nodup :=
     nodup_append.2 ⟨hce.1,hco.1,fun x hxE y hyO heq=>by
      subst heq;rcases (hce.2 x).1 hxE with ⟨k,hk,rfl,_⟩
      exact h22 _ (yS hk) ((hco.2 _).1 hyO).1⟩
    have h36:h13≠[]/\h13.Nodup/\(∀ x∈h13,x∈A) /\
     ∃ rv,∀ x∈h13,x.val%C.r=rv:=by
     refine ⟨h35,h24,fun z hz => ?_,(eZ[i]'h19).val%C.r,fun z hz => ?_⟩
     . rcases yr.1 hz with hzE | hzO
       . rcases (hce.2 z).1 hzE with ⟨k,hk,rfl,_⟩;exact heA _ (yS hk)
       . exact hoA z ((hco.2 z).1 hzO).1
     . rcases yr.1 hz with hzE | hzO
       . rcases (hce.2 z).1 hzE with ⟨k,hk,rfl,hmk⟩;simp only [zero_add] at hmk;rcases hcm.1 k (by omega) hmk with ⟨_,hrv⟩;exact hrv
       . rcases (hco.2 z).1 hzO with ⟨hzO',hov⟩;rcases (zh cm (h12 z)).1 hov with ⟨k,hk4,hcmk,homk⟩;rcases hcm.1 k hk4 hcmk with ⟨hlt1,hrv1⟩;rcases (zI h9 hg eZ h4 h5 heA h6 z (hoA z hzO') (h7 z hzO')).1 k hk4 homk with ⟨hlt2,hrv2⟩;exact hrv2.symm.trans hrv1
    have h23:∀ z∈h13,z∉accZ.flatten:=by
     intro z hzComp hzAcc;rcases yr.1 hzComp with hzE | hzO
     . rcases (hce.2 z).1 hzE with ⟨k,hk,rfl,hmk⟩;simp only [zero_add] at hmk;rcases (hacc_e _ (yS hk)).1 hzAcc with ⟨k',hk',heqk,hsk'⟩;have h53:k'=k:=(List.Nodup.getElem_inj_iff h10).1 heqk;subst h53
       have:=h29 k' (by omega) hsk'
       rw [hmk] at this;cases this
     . rcases (hco.2 z).1 hzO with ⟨hzO',hov⟩;have h47:qg seen (h12 z)=true:=(hacc_o z hzO').1 hzAcc;rcases (zh cm (h12 z)).1 hov with ⟨k,hk4,hcmk,homk⟩
       have hsk:zb seen k=true:=hseen_cl (z.val%3,z.val%C.q,h12 z)
        (List.mem_map_of_mem hzO') h47 k hk4 homk
       have:=h29 k hk4 hsk
       rw [hcmk] at this;cases this
    refine ⟨rfl,by simp [h30,hmap],zdr seen cm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    . intro j hj;rw [zgq rem cm hj,hrem j hj,zv seen cm hj]
      cases zb (jH eZ.length) j <;> cases zb seen j <;> cases zb cm j <;> rfl
    . intro j hj hget;rw [zv seen cm hj,or_eq_true] at hget;rcases hget with h1 | h2
      . exact hseen_lt j hj h1
      . exact (hcm.1 j hj h2).1
    . intro j hj hget;rw [zv seen cm hj,hget];rfl
    . intro _;rw [zv seen cm hi,h38];simp
    . intro t ht hov j hj hget;rcases (zh (zdr seen cm) t.2.2).1 hov with ⟨k,hk4,hork,htk⟩;rw [zv seen cm hk4,or_eq_true] at hork;rw [zv seen cm hj,or_eq_true];rcases hork with hs | hc
      . exact inl (hseen_cl t ht ((zh seen t.2.2).2 ⟨k,hk4,hs,htk⟩) j hj hget)
      . exact inr (hcm.2.2 t ht ((zh cm t.2.2).2 ⟨k,hk4,hc,htk⟩) j hj hget)
    . intro c hc;rcases yH.1 hc with rfl | hca
      . exact h36
      . exact hacc_ok c hca
    . simp only [flatten_cons];exact nodup_append.2 ⟨h24,hacc_nd,fun a ha b hb heq=>h23 a ha (heq▸hb)⟩
    . intro x hx;simp only [flatten_cons,yr];constructor
      . rintro (hxC | hxA)
        . rcases yr.1 hxC with hxE | hxO
          . rcases (hce.2 x).1 hxE with ⟨k,hk,rfl,hmk⟩;rw [zero_add] at hmk;exact ⟨k,hk,rfl,by rw [zv seen cm (by omega)];simp [hmk]⟩
          . exact (h22 x hx ((hco.2 x).1 hxO).1).elim
        . rcases (hacc_e x hx).1 hxA with ⟨k,hk,rfl,hsk⟩;exact ⟨k,hk,rfl,by rw [zv seen cm (by omega),hsk];rfl⟩
      . rintro ⟨k,hk,rfl,hget⟩
        rw [zv seen cm (by omega),or_eq_true] at hget;rcases hget with hs | hc
        . exact inr ((hacc_e _ hx).2 ⟨k,hk,rfl,hs⟩)
        . exact inl (yV _ ((hce.2 _).2 ⟨k,hk,rfl,by simpa using hc⟩))
    . intro y hy;simp only [flatten_cons,yr];constructor
      . rintro (hyC | hyA)
        . rcases yr.1 hyC with hyE | hyO
          . rcases (hce.2 y).1 hyE with ⟨k,hk,rfl,_⟩;exact (h22 _ (yS hk) hy).elim
          . rcases (zh cm (h12 y)).1 ((hco.2 y).1 hyO).2 with ⟨k,hk4,h1,h2⟩;exact (zh _ _).2 ⟨k,hk4,by rw [zv seen cm hk4,h1];simp,h2⟩
        . rcases (zh seen (h12 y)).1 ((hacc_o y hy).1 hyA) with ⟨k,hk4,h1,h2⟩;exact (zh _ _).2 ⟨k,hk4,by rw [zv seen cm hk4,h1];rfl,h2⟩
      . intro hov;rcases (zh (zdr seen cm) (h12 y)).1 hov with ⟨k,hk4,hork,h2⟩;rw [zv seen cm hk4,or_eq_true] at hork;rcases hork with hs | hc
        . exact inr ((hacc_o y hy).2 ((zh seen (h12 y)).2 ⟨k,hk4,hs,h2⟩))
        . exact inl (yU _ ((hco.2 y).2 ⟨hy,(zh cm (h12 y)).2 ⟨k,hk4,hc,h2⟩⟩))
    . intro z hz;simp only [flatten_cons,yr] at hz;rcases hz with hzC | hzA
      . rcases yr.1 hzC with hzE | hzO
        . rcases (hce.2 z).1 hzE with ⟨k,hk,rfl,_⟩;exact inl (yS hk)
        . exact inr ((hco.2 z).1 hzO).1
      . exact hacc_mem z hzA
  . rw [yq hri,yq hri];dsimp only
    refine ⟨rfl,hmap,seen,hrem,hseen_lt,fun _ _ h=>h,fun hilt => ?_,
     hseen_cl,hacc_ok,hacc_nd,hacc_e,hacc_o,hacc_mem⟩
    have h17:=hrem i hi;rw [zf1 h4 h5 hi,decide_eq_true hilt,Bool.true_and] at h17
    cases hs:zb seen i with
    | true=>rfl
    | false=>rw [hs] at h17;exact (hri h17).elim
 have h18:∀ j,j< 4->zb zb4 j=false:=fun j hj=>by interval_cases j <;> rfl
 set p0Z:=jr eZ oZ h12 oFwd 0 (jH eZ.length) [];set p0N:=qh eFwd oFwd 0 (jH eZ.length) []
 have h0:p0Z.1=p0N.1/\p0Z.2.map (List.map (qb C))=p0N.2 /\
  ∃ s0,(∀ j< 4,zb p0Z.1 j=(zb (jH eZ.length) j&&!zb s0 j)) /\
   (∀ j< 4,zb s0 j=true->j< eZ.length) /\
   (∀ j< 4,zb zb4 j=true->zb s0 j=true) /\
   (0< eZ.length->zb s0 0=true) /\
   (∀ t∈oFwd,qg s0 t.2.2=true->∀ j< 4,zb t.2.2 j=true->zb s0 j=true) /\
   (∀ c∈p0Z.2,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv) /\
   p0Z.2.flatten.Nodup /\
   (∀ x∈eZ,x∈p0Z.2.flatten↔∃ (k:ℕ) (hk:k< eZ.length),eZ[k]'hk=x/\zb s0 k=true) /\
   (∀ y∈oZ,y∈p0Z.2.flatten↔qg s0 (h12 y)=true) /\
   (∀ z∈p0Z.2.flatten,z∈eZ\/z∈oZ) :=
  h16 0 (by decide) (jH eZ.length) [] [] zb4 rfl
   (fun j hj=>by rw [h18 j hj];simp)
   (fun j hj h=>by rw [h18 j hj] at h;cases h)
   (fun t _ hov=>by rcases (zh zb4 t.2.2).1 hov with ⟨k,hk,h1,_⟩;rw [h18 k hk] at h1;cases h1)
   (by simp) List.nodup_nil
   (fun x _=>by simp only [List.flatten_nil,not_mem_nil,false_iff];rintro ⟨k,hk,_,hm⟩;rw [h18 k (by omega)] at hm;cases hm)
   (fun y _=>by simp only [List.flatten_nil,not_mem_nil,false_iff];intro hov;rcases (zh zb4 _).1 hov with ⟨k,hk,h1,_⟩;rw [h18 k hk] at h1;cases h1)
   (by simp)
 rcases h0 with ⟨hr0,hm0,s0,hrem0,hs0lt,_,hs0_0,hs0cl,ha0ok,ha0nd,ha0e,ha0o,ha0m⟩;set p1Z:=jr eZ oZ h12 oFwd 1 p0Z.1 p0Z.2;set p1N:=qh eFwd oFwd 1 p0Z.1 p0N.2
 have h1:p1Z.1=p1N.1/\p1Z.2.map (List.map (qb C))=p1N.2 /\
  ∃ s1,(∀ j< 4,zb p1Z.1 j=(zb (jH eZ.length) j&&!zb s1 j)) /\
   (∀ j< 4,zb s1 j=true->j< eZ.length) /\
   (∀ j< 4,zb s0 j=true->zb s1 j=true) /\
   (1< eZ.length->zb s1 1=true) /\
   (∀ t∈oFwd,qg s1 t.2.2=true->∀ j< 4,zb t.2.2 j=true->zb s1 j=true) /\
   (∀ c∈p1Z.2,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv) /\
   p1Z.2.flatten.Nodup /\
   (∀ x∈eZ,x∈p1Z.2.flatten↔∃ (k:ℕ) (hk:k< eZ.length),eZ[k]'hk=x/\zb s1 k=true) /\
   (∀ y∈oZ,y∈p1Z.2.flatten↔qg s1 (h12 y)=true) /\
   (∀ z∈p1Z.2.flatten,z∈eZ\/z∈oZ) :=
  h16 1 (by decide) p0Z.1 p0Z.2 p0N.2 s0 hm0 hrem0 hs0lt hs0cl ha0ok ha0nd ha0e ha0o ha0m
 rcases h1 with ⟨hr1,hm1,s1,hrem1,hs1lt,hs01,hs1_1,hs1cl,ha1ok,ha1nd,ha1e,ha1o,ha1m⟩;set p2Z:=jr eZ oZ h12 oFwd 2 p1Z.1 p1Z.2;set p2N:=qh eFwd oFwd 2 p1Z.1 p1N.2
 have h2:p2Z.1=p2N.1/\p2Z.2.map (List.map (qb C))=p2N.2 /\
  ∃ s2,(∀ j< 4,zb p2Z.1 j=(zb (jH eZ.length) j&&!zb s2 j)) /\
   (∀ j< 4,zb s2 j=true->j< eZ.length) /\
   (∀ j< 4,zb s1 j=true->zb s2 j=true) /\
   (2< eZ.length->zb s2 2=true) /\
   (∀ t∈oFwd,qg s2 t.2.2=true->∀ j< 4,zb t.2.2 j=true->zb s2 j=true) /\
   (∀ c∈p2Z.2,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv) /\
   p2Z.2.flatten.Nodup /\
   (∀ x∈eZ,x∈p2Z.2.flatten↔∃ (k:ℕ) (hk:k< eZ.length),eZ[k]'hk=x/\zb s2 k=true) /\
   (∀ y∈oZ,y∈p2Z.2.flatten↔qg s2 (h12 y)=true) /\
   (∀ z∈p2Z.2.flatten,z∈eZ\/z∈oZ) :=
  h16 2 (by decide) p1Z.1 p1Z.2 p1N.2 s1 hm1 hrem1 hs1lt hs1cl ha1ok ha1nd ha1e ha1o ha1m
 rcases h2 with ⟨hr2,hm2,s2,hrem2,hs2lt,hs12,hs2_2,hs2cl,ha2ok,ha2nd,ha2e,ha2o,ha2m⟩;set p3Z:=jr eZ oZ h12 oFwd 3 p2Z.1 p2Z.2;set p3N:=qh eFwd oFwd 3 p2Z.1 p2N.2
 have h3:p3Z.1=p3N.1/\p3Z.2.map (List.map (qb C))=p3N.2 /\
  ∃ s3,(∀ j< 4,zb p3Z.1 j=(zb (jH eZ.length) j&&!zb s3 j)) /\
   (∀ j< 4,zb s3 j=true->j< eZ.length) /\
   (∀ j< 4,zb s2 j=true->zb s3 j=true) /\
   (3< eZ.length->zb s3 3=true) /\
   (∀ t∈oFwd,qg s3 t.2.2=true->∀ j< 4,zb t.2.2 j=true->zb s3 j=true) /\
   (∀ c∈p3Z.2,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv) /\
   p3Z.2.flatten.Nodup /\
   (∀ x∈eZ,x∈p3Z.2.flatten↔∃ (k:ℕ) (hk:k< eZ.length),eZ[k]'hk=x/\zb s3 k=true) /\
   (∀ y∈oZ,y∈p3Z.2.flatten↔qg s3 (h12 y)=true) /\
   (∀ z∈p3Z.2.flatten,z∈eZ\/z∈oZ) :=
  h16 3 (by decide) p2Z.1 p2Z.2 p2N.2 s2 hm2 hrem2 hs2lt hs2cl ha2ok ha2nd ha2e ha2o ha2m
 rcases h3 with ⟨_,hm3,s3,_,hs3lt,hs23,hs3_3,_,ha3ok,ha3nd,ha3e,ha3o,ha3m⟩
 have h27:∀ k,k< eZ.length->zb s3 k=true:=by
  intro k hk
  have hk4:k< 4:=by omega
  interval_cases k
  . exact hs23 0 (by decide) (hs12 0 (by decide) (hs01 0 (by decide) (hs0_0 hk)))
  . exact hs23 1 (by decide) (hs12 1 (by decide) (hs1_1 hk))
  . exact hs23 2 (by decide) (hs2_2 hk)
  . exact hs3_3 hk
 have h25:=zcu h12 oZ h11;let h15:=p3Z.2.reverse++jq h12 oZ
 have h28:(zB h15).map (List.map (qb C))=jF eFwd oFwd:=by
  unfold jF;have h45:eFwd.length=eZ.length:=yQ _;rw [h45]
  change (zB h15).map (List.map (qb C)) =
   zB ((qh eFwd oFwd 3 (qh eFwd oFwd 2
    (qh eFwd oFwd 1 p0N.1 p0N.2).1 (qh eFwd oFwd 1 p0N.1 p0N.2).2).1
    (qh eFwd oFwd 2 (qh eFwd oFwd 1 p0N.1 p0N.2).1
     (qh eFwd oFwd 1 p0N.1 p0N.2).2).2).2.reverse++q4 oFwd)
  have h54:qh eFwd oFwd 1 p0N.1 p0N.2=p1N:=by rw [← hr0]
  have h55:qh eFwd oFwd 2 p1N.1 p1N.2=p2N:=by rw [← hr1]
  have h56:qh eFwd oFwd 3 p2N.1 p2N.2=p3N:=by rw [← hr2]
  rw [h54,h55,h56,zeg,yR,List.map_reverse,hm3,
   za3 h12 oZ h7]
 have h41:∀ c∈h15,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv:=by
  intro c hc;rcases yr.1 hc with hc1 | hc2
  . exact ha3ok c (mem_reverse.1 hc1)
  . rcases h25.2.1 c hc2 with ⟨y,hy,rfl,_⟩
    exact ⟨by simp,List.nodup_singleton y,fun x hx=>by simp at hx;rw [hx];exact hoA y hy,
     y.val%C.r,fun x hx=>by simp at hx;rw [hx]⟩
 have h14:p3Z.2.reverse.flatten.Perm p3Z.2.flatten :=
  List.Perm.flatten (List.reverse_perm _)
 have h31:∀ z∈p3Z.2.reverse.flatten,z∉(jq h12 oZ).flatten:=by
  intro z hz1 hz2;have hz1':z∈p3Z.2.flatten:=h14.subset hz1;rcases (h25.2.2 z).1 hz2 with ⟨hzO,hemp⟩;have hov:qg s3 (h12 z)=true:=(ha3o z hzO).1 hz1';rcases (zh s3 (h12 z)).1 hov with ⟨k,hk4,_,h2⟩;have h32:=(zef (h12 z)).1 hemp k hk4;rw [h2] at h32;cases h32
 have h42:h15.flatten.Nodup:=by
  simp only [h15,flatten_append]
  exact nodup_append.2 ⟨h14.nodup_iff.2 ha3nd,h25.1,
   fun a ha b hb heq=>h31 a ha (heq▸hb)⟩
 have h37:h15.flatten.toFinset=A:=by
  rw [← h8];ext z;simp only [h15,flatten_append,yc,yr];constructor
  . rintro (hz1 | hz2)
    . exact ha3m z (h14.subset hz1)
    . exact inr ((h25.2.2 z).1 hz2).1
  . rintro (hzE | hzO)
    . rcases List.mem_iff_getElem.1 hzE with ⟨k,hk,rfl⟩;exact inl (h14.symm.subset ((ha3e _ hzE).2 ⟨k,hk,rfl,h27 k hk⟩))
    . by_cases hemp:qo (h12 z)=true
      . exact inr ((h25.2.2 z).2 ⟨hzO,hemp⟩)
      . have hne:∃ k< 4,zb (h12 z) k=true:=by
         by_contra hall;push Not at hall
         have h48:∀ k< 4,zb (h12 z) k=false:=fun k hk=>by
          cases hb:zb (h12 z) k with
          | false=>rfl
          | true=>exact (hall k hk hb).elim
         exact hemp ((zef _).2 h48)
        rcases hne with ⟨k,hk4,hmk⟩
        have h49:k< eZ.length :=
         (zI h9 hg eZ h4 h5 heA h6 z (hoA z hzO) (h7 z hzO)).2 k hk4 hmk
        have hov:qg s3 (h12 z)=true :=
         (zh s3 (h12 z)).2 ⟨k,hk4,h27 k h49,hmk⟩
        exact inl (h14.symm.subset ((ha3o z hzO).2 hov))
 have h20:(zB h15).Perm h15:=zdv h15;have h21:(zB h15).flatten.Perm h15.flatten:=List.Perm.flatten h20
 refine ⟨h28,fun c hc=>h41 c (h20.subset hc),
  h21.nodup_iff.2 h42,?_⟩
 rw [← h37];ext z;simp only [yc];exact h21.mem_iff
def qR (cm:qd) (m3 a:ℕ):ℕ -> W (ℕ×ℕ) -> ℕ -> ℕ -> ℕ -> ℕ -> zg8
 | _,[],ce,ce3,ceq,ce3q => .mk ce ce3 ceq ce3q
 | idx,(em,eq)::rest,ce,ce3,ceq,ce3q =>
  if zb cm idx then
   if Nat.beq em m3 then
    if Nat.beq eq a then qR cm m3 a idx.succ rest ce.succ ce3.succ ceq.succ ce3q.succ
    else qR cm m3 a idx.succ rest ce.succ ce3.succ ceq ce3q
   else
    if Nat.beq eq a then qR cm m3 a idx.succ rest ce.succ ce3 ceq.succ ce3q
    else qR cm m3 a idx.succ rest ce.succ ce3 ceq ce3q
  else
   qR cm m3 a idx.succ rest ce ce3 ceq ce3q
def jR (cm:qd) (m3 a:ℕ):W (ℕ×ℕ×qd) -> ℕ -> ℕ -> ℕ -> ℕ -> zg8
 | [],co,co3,coq,co3q => .mk co co3 coq co3q
 | (om3,oq,om)::rest,co,co3,coq,co3q =>
  if qg cm om then
   if Nat.beq om3 m3 then
    if Nat.beq oq a then jR cm m3 a rest co.succ co3.succ coq.succ co3q.succ
    else jR cm m3 a rest co.succ co3.succ coq co3q
   else
    if Nat.beq oq a then jR cm m3 a rest co.succ co3 coq.succ co3q
    else jR cm m3 a rest co.succ co3 coq co3q
  else
   jR cm m3 a rest co co3 coq co3q
def jY (C:qa) (cm:qd):ℕ -> W (ℕ×ℕ)->W ℕ -> W ℕ
 | _,[],acc=>acc
 | idx,(em,eq)::rest,acc =>
  if zb cm idx then jY C cm idx.succ rest (zU C 0 em eq::acc)
  else jY C cm idx.succ rest acc
def zZ (C:qa) (cm:qd):W (ℕ×ℕ×qd)->W ℕ -> W ℕ
 | [],acc=>acc
 | (om3,oq,om)::rest,acc =>
  if qg cm om then zZ C cm rest (zU C 1 om3 oq::acc)
  else zZ C cm rest acc
def zaj (C:qa) (m3 a:ℕ) (eFwd:W (ℕ×ℕ))
 (oList:W (ℕ×ℕ×qd)) (om:qd):Bool :=
 if qo om then true
 else
  z4 (zy om oList) fun cm =>
   match qR cm m3 a 0 eFwd 0 0 0 0,jR cm m3 a oList 0 0 0 0 with
   | .mk ce ce3 ceq ce3q,.mk co co3 coq co3q =>
    if !qA C.cp.ch4 C.cp.cf4 ce co then false
    else if !qA C.cp.ch5 C.cp.cf5 ce3 co3 then false
    else if !qA C.cp.ch6 C.cp.cf6 ceq coq then false
    else if !(C.aO||ble (Nat.add ce3q co3q) 1) then false
    else if !qA C.cp.ch7 C.cp.cf7 ce3q co3q then false
    else if blt (Nat.add ce co) 3 then true
    else
     zt (jY C cm 0 eFwd (zZ C cm oList [])) fun c6q =>
     !qK (Nat.mul 6 C.q) C.cF c6q
lemma zdw {C:qa} (cm:qd) (m3 a:ℕ) :
 ∀ (idx:ℕ) (L:W (K C.N)) (c0 c1 c2 c3:ℕ),L.Nodup ->
  let S:=(zk cm idx L).toFinset
  qR cm m3 a idx (L.map fun x=>(x.val%3,x.val%C.q)) c0 c1 c2 c3 =
   .mk (c0+#S) (c1+#(S.filter fun x=>x.val%3=m3))
    (c2+#(S.filter fun x=>x.val%C.q=a))
    (c3+#(S.filter fun x=>x.val%3=m3/\x.val%C.q=a))
 | _,[],c0,c1,c2,c3,_=>by simp [qR,zk]
 | idx,x::rest,c0,c1,c2,c3,hnd=>by
  classical
  rcases yP.1 hnd with ⟨hx_not,hrest_nd⟩;have ih:=zdw cm m3 a (idx+1) rest
  have hx_not_c:x∉zk cm (idx+1) rest:=fun h=>by
   rcases ((qw cm (idx+1) rest hrest_nd).2 x).1 h with ⟨k,hk,rfl,_⟩;exact hx_not (yS hk)
  simp only [yG,qR,zk]
  by_cases hg:zb cm idx=true
  . rw [yp hg,yp hg];simp only [yO]
    have hcard:#(insert x (zk cm (idx+1) rest).toFinset) =
     #(zk cm (idx+1) rest).toFinset+1 :=
     ym (by simp [hx_not_c])
    have hcard_f:∀ (p:K C.N->Prop) [DecidablePred p],
     #(insert x ((zk cm (idx+1) rest).toFinset.filter p)) =
      #((zk cm (idx+1) rest).toFinset.filter p)+1:=fun p _ =>
     ym (fun h=>hx_not_c (yc.1 (ya.1 h).1))
    by_cases hm:x.val%3=m3 <;> by_cases hq:x.val%C.q=a
    . simp only [hm,hq,show Nat.beq m3 m3=true from jb.2 rfl,show Nat.beq a a=true from jb.2 rfl,yk];rw [ih _ _ _ _ hrest_nd,hcard];simp only [yv,hm,hq,and_self,yk,hcard_f,Nat.succ_eq_add_one];congr 1 <;> omega
    . have hqn:Nat.beq (x.val%C.q) a=false:=by cases hb:Nat.beq (x.val%C.q) a with | false=>rfl | true=>exact (hq (jb.1 hb)).elim
      simp only [hm,hqn,show Nat.beq m3 m3=true from jb.2 rfl,yk,yg,yj];rw [ih _ _ _ _ hrest_nd,hcard];simp only [yv,hm,hq,and_false,yk,yj,hcard_f,Nat.succ_eq_add_one];congr 1 <;> omega
    . have hmn:Nat.beq (x.val%3) m3=false:=by cases hb:Nat.beq (x.val%3) m3 with | false=>rfl | true=>exact (hm (jb.1 hb)).elim
      simp only [hmn,hq,show Nat.beq a a=true from jb.2 rfl,yk,yg,yj];rw [ih _ _ _ _ hrest_nd,hcard];simp only [yv,hm,hq,false_and,yk,yj,hcard_f,Nat.succ_eq_add_one];congr 1 <;> omega
    . have hmn:Nat.beq (x.val%3) m3=false:=by cases hb:Nat.beq (x.val%3) m3 with | false=>rfl | true=>exact (hm (jb.1 hb)).elim
      have hqn:Nat.beq (x.val%C.q) a=false:=by cases hb:Nat.beq (x.val%C.q) a with | false=>rfl | true=>exact (hq (jb.1 hb)).elim
      simp only [hmn,hqn,yg,yj];rw [ih _ _ _ _ hrest_nd,hcard];simp only [yv,hm,hq,false_and,yj,Nat.succ_eq_add_one];congr 1;omega
  . rw [yq hg,yq hg];exact ih c0 c1 c2 c3 hrest_nd
lemma zdx {C:qa} (cm:qd) (omOf:K C.N->qd) (m3 a:ℕ) :
 ∀ (L:W (K C.N)) (c0 c1 c2 c3:ℕ),L.Nodup ->
  let S:=(qk cm omOf L).toFinset
  jR cm m3 a (L.map fun y=>(y.val%3,y.val%C.q,omOf y)) c0 c1 c2 c3 =
   .mk (c0+#S) (c1+#(S.filter fun y=>y.val%3=m3))
    (c2+#(S.filter fun y=>y.val%C.q=a))
    (c3+#(S.filter fun y=>y.val%3=m3/\y.val%C.q=a))
 | [],c0,c1,c2,c3,_=>by simp [jR,qk]
 | y::rest,c0,c1,c2,c3,hnd=>by
  classical
  rcases yP.1 hnd with ⟨hy_not,hrest_nd⟩;have ih:=zdx cm omOf m3 a rest;have hy_not_c:y∉qk cm omOf rest:=fun h=>hy_not ((zG cm omOf rest hrest_nd).2 y |>.1 h).1;simp only [yG,jR,qk]
  by_cases hov:qg cm (omOf y)=true
  . rw [yp hov,yp hov];simp only [yO]
    have hcard:#(insert y (qk cm omOf rest).toFinset) =
     #(qk cm omOf rest).toFinset+1 :=
     ym (by simp [hy_not_c])
    have hcard_f:∀ (p:K C.N->Prop) [DecidablePred p],
     #(insert y ((qk cm omOf rest).toFinset.filter p)) =
      #((qk cm omOf rest).toFinset.filter p)+1:=fun p _ =>
     ym (fun h=>hy_not_c (yc.1 (ya.1 h).1))
    by_cases hm:y.val%3=m3 <;> by_cases hq:y.val%C.q=a
    . simp only [hm,hq,show Nat.beq m3 m3=true from jb.2 rfl,show Nat.beq a a=true from jb.2 rfl,yk];rw [ih _ _ _ _ hrest_nd,hcard];simp only [yv,hm,hq,and_self,yk,hcard_f,Nat.succ_eq_add_one];congr 1 <;> omega
    . have hqn:Nat.beq (y.val%C.q) a=false:=by cases hb:Nat.beq (y.val%C.q) a with | false=>rfl | true=>exact (hq (jb.1 hb)).elim
      simp only [hm,hqn,show Nat.beq m3 m3=true from jb.2 rfl,yk,yg,yj];rw [ih _ _ _ _ hrest_nd,hcard];simp only [yv,hm,hq,and_false,yk,yj,hcard_f,Nat.succ_eq_add_one];congr 1 <;> omega
    . have hmn:Nat.beq (y.val%3) m3=false:=by cases hb:Nat.beq (y.val%3) m3 with | false=>rfl | true=>exact (hm (jb.1 hb)).elim
      simp only [hmn,hq,show Nat.beq a a=true from jb.2 rfl,yk,yg,yj];rw [ih _ _ _ _ hrest_nd,hcard];simp only [yv,hm,hq,false_and,yk,yj,hcard_f,Nat.succ_eq_add_one];congr 1 <;> omega
    . have hmn:Nat.beq (y.val%3) m3=false:=by cases hb:Nat.beq (y.val%3) m3 with | false=>rfl | true=>exact (hm (jb.1 hb)).elim
      have hqn:Nat.beq (y.val%C.q) a=false:=by cases hb:Nat.beq (y.val%C.q) a with | false=>rfl | true=>exact (hq (jb.1 hb)).elim
      simp only [hmn,hqn,yg,yj];rw [ih _ _ _ _ hrest_nd,hcard];simp only [yv,hm,hq,false_and,yj,Nat.succ_eq_add_one];congr 1;omega
  . rw [yq hov,yq hov];exact ih c0 c1 c2 c3 hrest_nd
lemma zcq {C:qa} (h2:ja C=true) (cm:qd) :
 ∀ (h1:ℕ) (L:W (K C.N)) (h0:W (K C.N)),(∀ x∈L,x.val%2=0) ->
  jY C cm h1 (L.map fun x=>(x.val%3,x.val%C.q)) (h0.map fun x=>x.val%(6*C.q)) =
   ((zk cm h1 L).reverse++h0).map (fun x=>x.val%(6*C.q))
 | _,[],h0,_=>by simp [jY,zk]
 | h1,x::rest,h0,he=>by
  simp only [yG,jY,zk]
  split_ifs
  . have hcrt:zU C 0 (x.val%3) (x.val%C.q)=x.val%(6*C.q):=by
     rw [← he x (by simp),zaz h2]
    have h3:x.val%(6*C.q)::h0.map (fun z=>z.val%(6*C.q)) =
     (x::h0).map (fun z=>z.val%(6*C.q)):=rfl
    rw [hcrt,h3,zcq h2 cm (h1+1) rest (x::h0) (fun z hz=>he z (yh x hz))];simp [reverse_cons,append_assoc]
  . exact zcq h2 cm (h1+1) rest h0 (fun z hz=>he z (yh x hz))
lemma zcr {C:qa} (h2:ja C=true) (cm:qd) (h1:K C.N->qd) :
 ∀ (L:W (K C.N)) (h0:W (K C.N)),(∀ y∈L,y.val%2=1) ->
  zZ C cm (L.map fun y=>(y.val%3,y.val%C.q,h1 y)) (h0.map fun x=>x.val%(6*C.q)) =
   ((qk cm h1 L).reverse++h0).map (fun x=>x.val%(6*C.q))
 | [],h0,_=>by simp [zZ,qk]
 | y::rest,h0,ho=>by
  simp only [yG,zZ,qk]
  split_ifs
  . have hcrt:zU C 1 (y.val%3) (y.val%C.q)=y.val%(6*C.q):=by
     rw [← ho y (by simp),zaz h2]
    have h3:y.val%(6*C.q)::h0.map (fun z=>z.val%(6*C.q)) =
     (y::h0).map (fun z=>z.val%(6*C.q)):=rfl
    rw [hcrt,h3,zcr h2 cm h1 rest (y::h0) (fun z hz=>ho z (yh y hz))];simp [reverse_cons,append_assoc]
  . exact zcr h2 cm h1 rest h0 (fun z hz=>ho z (yh y hz))
lemma zak {C:qa} (h4:ja C=true)
 (h0:C.aO=false) {A:J (K C.N)} (hg:jf C A)
 {S:J (K C.N)} (h5:S⊆A)
 (h3:∀ x∈S,∀ y∈S,x.val%3=y.val%3)
 (hq:∀ x∈S,∀ y∈S,x.val%C.q=y.val%C.q)
 (hr:∀ x∈S,∀ y∈S,x.val%C.r=y.val%C.r) :
 #S≤ 1:=by
 have he:=qc h4;have h6:0< C.N:=he.1;have h9:=he.2.2.2.2.2.1
 have h7:C.N=6*C.q*C.r:=by
  rcases he.2.2.2.2.2.2.2.2.2 with h1 | h2
  . rw [h0] at h1;cases h1
  . rw [h2,h9]
 have hcp:=jh h4;have h10:Coprime 3 C.q:=Coprime.coprime_dvd_left (by decide:3∣6) hcp.1
 have h8:Coprime (3*C.q) C.r:=Coprime.coprime_dvd_left (by
  use 2;ring) hcp.2.1
 have h3d:3∣C.N:=by rw [h7];use 2*C.q*C.r;ring
 have hqd:C.q∣C.N:=by rw [h7];use 6*C.r;ring
 have hrd:C.r∣C.N:=by rw [h7];use 6*C.q;ring
 have h11:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h12:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
 refine card_le_one.2 fun x hx y hy => ?_
 have hd3:3∣(y - x).val:=yl ((qe h6 (by decide) h3d x y).1 (h3 x hx y hy));have hdq:C.q∣(y - x).val:=yl ((qe h6 h11 hqd x y).1 (hq x hx y hy));have hdr:C.r∣(y - x).val:=yl ((qe h6 h12 hrd x y).1 (hr x hx y hy))
 have h13:3*C.q*C.r∣(y - x).val :=
  h8.mul_dvd_of_dvd_of_dvd (h10.mul_dvd_of_dvd_of_dvd hd3 hdq) hdr
 have h14:C.N∣(2*(y - x).val):=by
  rcases h13 with ⟨k,hk⟩;exact ⟨k,by rw [hk,h7];ring⟩
 have h2z:(2:K C.N)*(y - x)=0:=by
  let _:NeZero C.N:=⟨by omega⟩;rw [← yF (y - x),show (2:K C.N)=((2:ℕ):K C.N) by simp,← cast_mul];exact (ZMod.natCast_eq_zero_iff _ _).2 h14
 have h15:2*x=2*y:=by linear_combination -h2z
 exact hg.hinj2 (h5 hx) (h5 hy) h15
lemma qI {C:qa} (h9:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 {d ch cf:ℕ} (hd0:0< d) (h4:d%2=1) (hdd:d∣C.N)
 (h5:∃ a∈A,∃ b∈A,a.val%d≠b.val%d)
 (h6:jp (C.N / d) ch cf=true)
 {SE SO:J (K C.N)} (h7:SE⊆A) (h8:SO⊆A)
 (h0:∀ x∈SE,x.val%2=0) (h1:∀ y∈SO,y.val%2=1)
 (h3:∀ x∈SE∪SO,∀ y∈SE∪SO,x.val%d=y.val%d) :
 qA ch cf #SE #SO=true:=by
 classical
 have hfE:(SE∪SO).filter (fun x=>x.val%2=0)=SE:=by
  ext x;simp only [ya,yx];constructor
  . rintro ⟨hxE | hxO,h2⟩;exact hxE;have:=h1 x hxO;omega
  . intro hxE;exact ⟨inl hxE,h0 x hxE⟩
 have hfO:(SE∪SO).filter (fun x=>x.val%2=1)=SO:=by
  ext x;simp only [ya,yx];constructor
  . rintro ⟨hxE | hxO,h2⟩;have:=h0 x hxE;omega;exact hxO
  . intro hxO;exact ⟨inr hxO,h1 x hxO⟩
 have hok:=jA h9 hg hd0 h4 hdd h5 h6 (union_subset h7 h8) h3;rwa [hfE,hfO] at hok
lemma zS {N p d:ℕ} (hp:p∣d) {A:J (K N)}
 (h:∃ a∈A,∃ b∈A,a.val%p≠b.val%p) :
 ∃ a∈A,∃ b∈A,a.val%d≠b.val%d:=by
 rcases h with ⟨a,ha,b,hb,hne⟩
 refine ⟨a,ha,b,hb,fun heq=>hne ?_⟩
 rw [← ys a.val hp,heq,ys b.val hp]
lemma ze1 {C:qa} (h0:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (eZ oZ:W (K C.N)) (h5:eZ.Nodup) (h6:oZ.Nodup)
 (h7:2≤ eZ.length) (h8:eZ.length≤ 4)
 (h9:∀ x∈eZ,x∈A) (hoA:∀ y∈oZ,y∈A)
 (h3:∀ x∈eZ,x.val%2=0) (h4:∀ y∈oZ,y.val%2=1)
 (y0:K C.N) (h11:y0∈A) (h10:y0.val%2=1) :
 let eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q))
 let omOf:=fun y:K C.N=>zx (y.val%3) (y.val%C.q) eFwd
 let oList:=oZ.map (fun y=>(y.val%3,y.val%C.q,omOf y))
 zaj C (y0.val%3) (y0.val%C.q) eFwd oList (omOf y0)=true:=by
 classical
 dsimp only;set eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q));set omOf:=fun y:K C.N=>zx (y.val%3) (y.val%C.q) eFwd;set oList:=oZ.map (fun y=>(y.val%3,y.val%C.q,omOf y));unfold zaj
 by_cases hemp:qo (omOf y0)=true
 . rw [yp hemp]
 . rw [yq hemp,zw]
   have h24:qo (omOf y0)=false:=by cases hm:qo (omOf y0) <;> simp_all
   have h25:=(zI h0 hg eZ h7 h8 h9 h3 y0 h11 h10).1
   have h36:∀ t∈oList,∃ r',jN C eZ r' t.2.2:=by
    intro t ht;rcases yI.1 ht with ⟨y,hy,rfl⟩;exact ⟨y.val%C.r,(zI h0 hg eZ h7 h8 h9 h3 y (hoA y hy) (h4 y hy)).1⟩
   set cm:=zy (omOf y0) oList;have hcm:=za2 eZ (y0.val%C.r) (omOf y0) h24 h25 oList h36
   rw [zdw cm (y0.val%3) (y0.val%C.q) 0 eZ 0 0 0 0 h5,
    zdx cm omOf (y0.val%3) (y0.val%C.q) oZ 0 0 0 0 h6]
   dsimp only;simp only [zero_add,qQ,zbe];set SE:=(zk cm 0 eZ).toFinset;set SO:=(qk cm omOf oZ).toFinset
   have h15:SE⊆A:=fun x hx=>by
    rcases ((qw cm 0 eZ h5).2 x).1 (yc.1 hx) with ⟨k,hk,rfl,_⟩;exact h9 _ (yS hk)
   have h16:SO⊆A:=fun y hy=>hoA y ((zG cm omOf oZ h6).2 y |>.1 (yc.1 hy)).1
   have h17:∀ x∈SE,x.val%2=0:=fun x hx=>by
    rcases ((qw cm 0 eZ h5).2 x).1 (yc.1 hx) with ⟨k,hk,rfl,_⟩;exact h3 _ (yS hk)
   have h18:∀ y∈SO,y.val%2=1:=fun y hy =>
    h4 y ((zG cm omOf oZ h6).2 y |>.1 (yc.1 hy)).1
   have h12:∀ z∈SE∪SO,z.val%C.r=y0.val%C.r:=by
    intro z hz;rcases yx.1 hz with hzE | hzO
    . rcases ((qw cm 0 eZ h5).2 z).1 (yc.1 hzE) with ⟨k,hk,rfl,hmk⟩;simp only [zero_add] at hmk;exact (hcm.1 k (by omega) hmk).2
    . rcases ((zG cm omOf oZ h6).2 z).1 (yc.1 hzO) with ⟨hzO',hov⟩;rcases (zh cm (omOf z)).1 hov with ⟨k,hk4,hcmk,homk⟩;rcases hcm.1 k hk4 hcmk with ⟨_,hrv1⟩;rcases (zI h0 hg eZ h7 h8 h9 h3 z (hoA z hzO') (h4 z hzO')).1 k hk4 homk with ⟨_,hrv2⟩;exact hrv2.symm.trans hrv1
   have he:=qc h0;have hac:=zu h0;have h13:=he.2.2.2.2.2.1;have h14:=he.2.2.2.2.2.2.1
   have h21:C.q%2=1:=by rcases he.2.1 with h | h <;> rw [h]
   have h19:C.r%2=1:=by rcases he.2.2.1 with h | h | h <;> rw [h]
   have h30:0< C.q:=by rcases he.2.1 with h | h <;> omega
   have h20:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
   have hcp:=jh h0;have hrd:C.r∣C.N:=(yn C.r _).trans (h13▸h14)
   have h37:3*C.r∣C.N:=by
    have:3*C.r∣6*C.q*C.r:=⟨2*C.q,by ring⟩
    exact this.trans (h13▸h14)
   have h38:C.q*C.r∣C.N:=by
    have:C.q*C.r∣6*C.q*C.r:=⟨6,by ring⟩
    exact this.trans (h13▸h14)
   have h31:3*C.q*C.r∣C.N:=by
    have:3*C.q*C.r∣6*C.q*C.r:=⟨2,by ring⟩
    exact this.trans (h13▸h14)
   have h26:Coprime 3 C.r:=Coprime.coprime_dvd_left (by use 2*C.q;ring) hcp.2.1;have h27:Coprime C.q C.r:=Coprime.coprime_dvd_left (by use 6;ring) hcp.2.1;have h28:Coprime 3 C.q:=Coprime.coprime_dvd_left (by decide:3∣6) hcp.1;have h23:Coprime (3*C.q) C.r:=Coprime.coprime_dvd_left (by use 2;ring) hcp.2.1
   have h39:qA C.cp.ch4 C.cp.cf4 #SE #SO=true :=
    qI h0 hg h20 h19 hrd hg.hncr hac.2.2.2.2.2.2.2.1 h15 h16 h17 h18
     (fun x hx y hy=>(h12 x hx).trans (h12 y hy).symm)
   have h40:qA C.cp.ch5 C.cp.cf5
    #(SE.filter fun x=>x.val%3=y0.val%3)
    #(SO.filter fun y=>y.val%3=y0.val%3)=true :=
    qI h0 hg (by omega) (by rw [mul_mod,h19]) h37
     (zS (yn C.r 3) hg.hncr) hac.2.2.2.2.2.2.2.2.1
     ((yK _ _).trans h15) ((yK _ _).trans h16)
     (fun x hx=>h17 x (ya.1 hx).1) (fun y hy=>h18 y (ya.1 hy).1)
     (fun x hx y hy=>by
      have hx':x∈SE∪SO/\x.val%3=y0.val%3:=by
       rcases yx.1 hx with h | h <;> [exact ⟨mem_union_left _ (ya.1 h).1,(ya.1 h).2⟩;exact ⟨mem_union_right _ (ya.1 h).1,(ya.1 h).2⟩]
      have hy':y∈SE∪SO/\y.val%3=y0.val%3:=by
       rcases yx.1 hy with h | h <;> [exact ⟨mem_union_left _ (ya.1 h).1,(ya.1 h).2⟩;exact ⟨mem_union_right _ (ya.1 h).1,(ya.1 h).2⟩]
      exact (yW h26).1
       ⟨hx'.2.trans hy'.2.symm,(h12 x hx'.1).trans (h12 y hy'.1).symm⟩)
   have h41:qA C.cp.ch6 C.cp.cf6
    #(SE.filter fun x=>x.val%C.q=y0.val%C.q)
    #(SO.filter fun y=>y.val%C.q=y0.val%C.q)=true :=
    qI h0 hg (Nat.mul_pos h30 h20) (by rw [mul_mod,h21,h19]) h38
     (zS (yn C.r C.q) hg.hncr) hac.2.2.2.2.2.2.2.2.2.1
     ((yK _ _).trans h15) ((yK _ _).trans h16)
     (fun x hx=>h17 x (ya.1 hx).1) (fun y hy=>h18 y (ya.1 hy).1)
     (fun x hx y hy=>by
      have hx':x∈SE∪SO/\x.val%C.q=y0.val%C.q:=by
       rcases yx.1 hx with h | h <;> [exact ⟨mem_union_left _ (ya.1 h).1,(ya.1 h).2⟩;exact ⟨mem_union_right _ (ya.1 h).1,(ya.1 h).2⟩]
      have hy':y∈SE∪SO/\y.val%C.q=y0.val%C.q:=by
       rcases yx.1 hy with h | h <;> [exact ⟨mem_union_left _ (ya.1 h).1,(ya.1 h).2⟩;exact ⟨mem_union_right _ (ya.1 h).1,(ya.1 h).2⟩]
      exact (yW h27).1
       ⟨hx'.2.trans hy'.2.symm,(h12 x hx'.1).trans (h12 y hy'.1).symm⟩)
   have h32:(C.aO||ble (#(SE.filter fun x=>x.val%3=y0.val%3/\x.val%C.q=y0.val%C.q) +
    #(SO.filter fun y=>y.val%3=y0.val%3/\y.val%C.q=y0.val%C.q)) 1)=true:=by
    cases hov:C.aO with
    | true=>rfl
    | false =>
     simp only [Bool.false_or,ble_eq]
     let S3q:=(SE.filter fun x=>x.val%3=y0.val%3/\x.val%C.q=y0.val%C.q) ∪
      (SO.filter fun y=>y.val%3=y0.val%3/\y.val%C.q=y0.val%C.q)
     have hdj:Disjoint (SE.filter fun x=>x.val%3=y0.val%3/\x.val%C.q=y0.val%C.q)
      (SO.filter fun y=>y.val%3=y0.val%3/\y.val%C.q=y0.val%C.q):=by
      rw [yd];intro z h1 h2
      have:=h17 z (ya.1 h1).1;have:=h18 z (ya.1 h2).1;omega
     rw [← yz hdj]
     exact zak h0 hov hg
      (union_subset ((yK _ _).trans h15) ((yK _ _).trans h16))
      (fun x hx y hy=>by
       rcases yx.1 hx with h | h <;> rcases yx.1 hy with h' | h' <;>
        exact (ya.1 h).2.1.trans (ya.1 h').2.1.symm)
      (fun x hx y hy=>by
       rcases yx.1 hx with h | h <;> rcases yx.1 hy with h' | h' <;>
        exact (ya.1 h).2.2.trans (ya.1 h').2.2.symm)
      (fun x hx y hy=>by
       have hx':x∈SE∪SO:=by rcases yx.1 hx with h | h;exact mem_union_left _ (ya.1 h).1;exact mem_union_right _ (ya.1 h).1
       have hy':y∈SE∪SO:=by rcases yx.1 hy with h | h;exact mem_union_left _ (ya.1 h).1;exact mem_union_right _ (ya.1 h).1
       exact (h12 x hx').trans (h12 y hy').symm)
   have h42:qA C.cp.ch7 C.cp.cf7
    #(SE.filter fun x=>x.val%3=y0.val%3/\x.val%C.q=y0.val%C.q)
    #(SO.filter fun y=>y.val%3=y0.val%3/\y.val%C.q=y0.val%C.q)=true :=
    qI h0 hg (Nat.mul_pos (by omega) h20)
     (by rw [mul_mod,mul_mod 3,h21,h19]) h31
     (zS (yn C.r (3*C.q)) hg.hncr) hac.2.2.2.2.2.2.2.2.2.2
     ((yK _ _).trans h15) ((yK _ _).trans h16)
     (fun x hx=>h17 x (ya.1 hx).1) (fun y hy=>h18 y (ya.1 hy).1)
     (fun x hx y hy=>by
      have hx':x∈SE∪SO/\x.val%3=y0.val%3/\x.val%C.q=y0.val%C.q:=by
       rcases yx.1 hx with h | h <;> [exact ⟨mem_union_left _ (ya.1 h).1,(ya.1 h).2⟩;exact ⟨mem_union_right _ (ya.1 h).1,(ya.1 h).2⟩]
      have hy':y∈SE∪SO/\y.val%3=y0.val%3/\y.val%C.q=y0.val%C.q:=by
       rcases yx.1 hy with h | h <;> [exact ⟨mem_union_left _ (ya.1 h).1,(ya.1 h).2⟩;exact ⟨mem_union_right _ (ya.1 h).1,(ya.1 h).2⟩]
      have h3q:x.val ≡ y.val [MOD 3*C.q] :=
       (yW h28).1 ⟨hx'.2.1.trans hy'.2.1.symm,hx'.2.2.trans hy'.2.2.symm⟩
      exact (yW h23).1
       ⟨h3q,(h12 x hx'.1).trans (h12 y hy'.1).symm⟩)
   rw [h39,h40,h41,h32,h42];simp only [Bool.not_true,yg,yj]
   by_cases hlt3:blt (#SE+#SO) 3=true
   . rw [yp hlt3]
   . rw [yq hlt3,qr]
     cases hs2:qK (6*C.q) C.cF (jY C cm 0 eFwd (zZ C cm oList [])) with
     | false=>rfl
     | true =>
      exfalso;have h22:=zcr h0 cm omOf oZ [] h4;simp only [map_nil,append_nil] at h22;have h33:=zcq h0 cm 0 eZ (qk cm omOf oZ).reverse h3;rw [h22,h33] at hs2;let LZ:=(zk cm 0 eZ).reverse++(qk cm omOf oZ).reverse
      have h29:LZ.Nodup:=nodup_append.2
       ⟨nodup_reverse.2 (qw cm 0 eZ h5).1,
        nodup_reverse.2 (zG cm omOf oZ h6).1,
        fun x hx y hy heq=>by
         subst heq;have h1:=h17 x (yc.2 (mem_reverse.1 hx));have h2:=h18 x (yc.2 (mem_reverse.1 hy))
         omega⟩
      have h34:∀ z∈LZ,z∈A:=fun z hz=>by
       rcases yr.1 hz with h | h
       . exact h15 (yc.2 (mem_reverse.1 h))
       . exact h16 (yc.2 (mem_reverse.1 h))
      have h35:∀ z∈LZ,z.val%C.r=y0.val%C.r:=fun z hz=>by
       rcases yr.1 hz with h | h
       . exact h12 z (mem_union_left _ (yc.2 (mem_reverse.1 h)))
       . exact h12 z (mem_union_right _ (yc.2 (mem_reverse.1 h)))
      let _:NeZero C.N:=⟨by omega⟩
      exact q6 he.1 (by omega) h20 hcp.2.1 (h13▸h14)
       (by rw [← h13,he.2.2.2.2.2.2.2.1]) he.2.2.2.2.2.2.2.2.1 hg.hv hg.hinj2
       LZ h29 h34 h35 hs2
def zdy:W (ℕ×ℕ×qd)->Bool
 | []=>false
 | (_,_,om)::rest=>if qo om then true else zdy rest
def zch (eLen:ℕ) (oFwd:W (ℕ×ℕ×qd)):Bool :=
 if zdy oFwd then false
 else zfj (zy (q8 0) oFwd) (jH eLen)
lemma zci {α : Type*} (f : α -> ℕ×ℕ×qd) :
 ∀ (L:W α),zdy (L.map f)=false->∀ x∈L,qo (f x).2.2=false
 | [],_,_,hx=>by simp at hx
 | a::as,h,x,hx=>by
  simp only [yG,zdy] at h
  cases he:qo (f a).2.2 with
  | true=>rw [he] at h;cases h
  | false =>
   rw [he] at h;simp only [yg,yj] at h;rcases yH.1 hx with rfl | hxs
   . exact he
   . exact zci f as h x hxs
lemma zdh {C:qa} (h8:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (eZ oZ:W (K C.N)) (h0:2≤ eZ.length) (h3:eZ.length≤ 4)
 (h6:∀ x∈eZ,x.val%2=0) (h7:∀ y∈oZ,y.val%2=1)
 (h5:(eZ++oZ).toFinset=A) :
 let eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q))
 let oFwd:=oZ.map (fun y=>(y.val%3,y.val%C.q,zx (y.val%3) (y.val%C.q) eFwd))
 zch eFwd.length oFwd=false:=by
 dsimp only;set eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q));set h10:=fun y:K C.N=>zx (y.val%3) (y.val%C.q) eFwd;set oFwd:=oZ.map (fun y=>(y.val%3,y.val%C.q,h10 y))
 cases h1:zch eFwd.length oFwd with
 | false=>rfl
 | true =>
  exfalso;unfold zch at h1
  cases hiso:zdy oFwd with
  | true=>rw [hiso] at h1;cases h1
  | false =>
   rw [hiso,yq (by decide)] at h1;have h13:=zci (fun y=>(y.val%3,y.val%C.q,h10 y)) oZ hiso
   have h14:zy (q8 0) oFwd=jH eZ.length:=by
    rw [yQ] at h1;exact (zc8 _ _).1 h1
   have heA:∀ x∈eZ,x∈A:=fun x hx=>h5▸yc.2 (yV _ hx);have hoA:∀ y∈oZ,y∈A:=fun y hy=>h5▸yc.2 (yU _ hy)
   have h11:0< eZ.length:=by omega
   set rv:=(eZ[0]'h11).val%C.r
   have h15:jN C eZ rv (q8 0):=by
    intro i hi4 hget
    have hi0:i=0:=by cases i with | zero=>rfl | succ k=>cases k with | zero=>simp [q8,zb] at hget | succ k'=>cases k' <;> simp [q8,zb] at hget
    subst hi0;exact ⟨h11,rfl⟩
   have h16:∀ t∈oFwd,∃ r',jN C eZ r' t.2.2:=by
    intro t ht;rcases yI.1 ht with ⟨y,hy,rfl⟩;exact ⟨y.val%C.r,(zI h8 hg eZ h0 h3 heA h6 y (hoA y hy) (h7 y hy)).1⟩
   have hrc:jN C eZ rv (jH eZ.length):=by
    rw [← h14];exact (za2 eZ rv (q8 0) rfl h15 oFwd h16).1
   have h9:∀ {n i:ℕ},2≤ n->n≤ 4->i< n->zb (jH n) i=true:=by
    intro n i h2 h4 hi;interval_cases n <;> interval_cases i <;> decide
   have h12:∀ z∈A,z.val%C.r=rv:=by
    intro z hz;rw [← h5,yc,yr] at hz;rcases hz with hze | hzo
    . obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hze;exact (hrc i (by omega) (h9 h0 h3 hi)).2
    . have hne:qo (h10 z)=false:=h13 z hzo
      have hex:∃ i< 4,zb (h10 z) i=true:=by
       cases hm:h10 z with
       | mk b0 b1 b2 b3 =>
        rw [hm] at hne
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3
        all_goals first
         | exact ⟨0,by omega,rfl⟩
         | exact ⟨1,by omega,rfl⟩
         | exact ⟨2,by omega,rfl⟩
         | exact ⟨3,by omega,rfl⟩
         | (simp [qo] at hne)
      rcases hex with ⟨i,hi4,hget⟩;rcases (zI h8 hg eZ h0 h3 heA h6 z (hoA z hzo) (h7 z hzo)).1 i hi4 hget with ⟨hilt,hrz⟩;have hir:=(hrc i hi4 (h9 h0 h3 hilt)).2;exact hrz.symm.trans hir
   rcases hg.hncr with ⟨a,ha,b,hb,hne⟩;exact hne ((h12 a ha).trans (h12 b hb).symm)
def zdb (a:ℕ):W z9->W z9
 | []=>[]
 | x::xs=>if x.rv==a then x::zdb a xs else zdb a xs
def za7:W z9 -> ℕ -> ℕ -> zb3
 | [],ce,co => .mk ce co
 | x::xs,ce,co=>if x.par==0 then za7 xs (ce+1) co else za7 xs ce (co+1)
def qZ (m3:ℕ):W z9 -> ℕ -> ℕ -> zb3
 | [],ce,co => .mk ce co
 | x::xs,ce,co =>
  if x.m3==m3 then
   if x.par==0 then qZ m3 xs (ce+1) co else qZ m3 xs ce (co+1)
  else qZ m3 xs ce co
def zO (a:ℕ):W z9 -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> zg9
 | [],ceq,coq,e0,e1,e2,o0,o1,o2 => .mk ceq coq e0 e1 e2 o0 o1 o2
 | x::xs,ceq,coq,e0,e1,e2,o0,o1,o2 =>
  if x.qv==a then
   if x.par==0 then
    match x.m3 with
    | 0=>zO a xs (ceq+1) coq (e0+1) e1 e2 o0 o1 o2
    | 1=>zO a xs (ceq+1) coq e0 (e1+1) e2 o0 o1 o2
    | _=>zO a xs (ceq+1) coq e0 e1 (e2+1) o0 o1 o2
   else
    match x.m3 with
    | 0=>zO a xs ceq (coq+1) e0 e1 e2 (o0+1) o1 o2
    | 1=>zO a xs ceq (coq+1) e0 e1 e2 o0 (o1+1) o2
    | _=>zO a xs ceq (coq+1) e0 e1 e2 o0 o1 (o2+1)
  else zO a xs ceq coq e0 e1 e2 o0 o1 o2
def zcj (C:qa) (rf:W z9):W ℕ -> Bool
 | []=>true
 | qv::rest =>
  match zO qv rf 0 0 0 0 0 0 0 0 with
  | .mk ceq coq e0 e1 e2 o0 o1 o2 =>
   if ceq+coq==0 then zcj C rf rest
   else if !qA C.cp.ch6 C.cp.cf6 ceq coq then false
   else if !(C.aO||(ble (e0+o0) 1&&ble (e1+o1) 1&&ble (e2+o2) 1)) then false
   else if !qA C.cp.ch7 C.cp.cf7 e0 o0 then false
   else if !qA C.cp.ch7 C.cp.cf7 e1 o1 then false
   else if !qA C.cp.ch7 C.cp.cf7 e2 o2 then false
   else zcj C rf rest
def zc0 (C:qa) (a:ℕ) (assigned2:W z9):Bool :=
 let rf:=zdb a assigned2
 match za7 rf 0 0 with
 | .mk ce co =>
  if !qA C.cp.ch4 C.cp.cf4 ce co then false
  else
   match qZ 0 rf 0 0,qZ 1 rf 0 0,qZ 2 rf 0 0 with
   | .mk ce0 co0,.mk ce1 co1,.mk ce2 co2 =>
    if !qA C.cp.ch5 C.cp.cf5 ce0 co0 then false
    else if !qA C.cp.ch5 C.cp.cf5 ce1 co1 then false
    else if !qA C.cp.ch5 C.cp.cf5 ce2 co2 then false
    else if !zcj C rf (zcz C.q 0) then false
    else
     let sz:=assigned2.length
     if blt sz 3 then true
     else
      zt (assigned2.map fun x=>zc1 C x.par x.m3 x.qv x.rv) fun vfull =>
      !qK C.mF C.cF vfull
def zeb (C:qa) (assigned:W z9) (s:jj):Option jj :=
 match zdq s with
 | none=>none
 | some (w,s') =>
  za (Nat.mod w 4) fun tag =>
  za (Nat.div w 4) fun q1 =>
  za (Nat.mod q1 12) fun ai =>
  za (Nat.div q1 12) fun cc =>
  let ok:Bool :=
   match tag with
   | 0=>zz C.r (Nat.div C.N C.r) ai cc (assigned.map fun x=>x.rv)
   | 1=>zz (Nat.mul 6 C.r) (Nat.div C.N (Nat.mul 6 C.r)) ai cc
    (assigned.map fun x=>zd9 C x.par x.m3 x.rv)
   | 2=>qN (Nat.mul 6 C.r) (Nat.div C.N (Nat.mul 6 C.r)) ai cc
    (assigned.map fun x=>zd9 C x.par x.m3 x.rv)
   | _=>false
  if ok then some s' else none
def zca (C:qa) (assigned:W z9) (w:ℕ):Bool :=
 za (Nat.sub w 1) fun v =>
 za (Nat.mul 8 C.r) fun lim1 =>
 if blt v lim1 then
  qn C.r (Nat.div C.N C.r) (Nat.mod v 8) (Nat.div v 8)
   (assigned.map fun x=>x.rv)
 else
  za (Nat.sub v lim1) fun v1 =>
  za (Nat.mul 48 C.r) fun lim2 =>
  if blt v1 lim2 then
   qn (Nat.mul 6 C.r) (Nat.div C.N (Nat.mul 6 C.r)) (Nat.mod v1 8) (Nat.div v1 8)
    (assigned.map fun x=>zd9 C x.par x.m3 x.rv)
  else if C.aO then
   za (Nat.sub v1 lim2) fun v2 =>
   qn C.mF C.cF (Nat.mod v2 8) (Nat.div v2 8)
    (assigned.map fun x=>zc1 C x.par x.m3 x.qv x.rv)
  else false
def zgr (C:qa):W (W zai)->W z9->Bool->Bool->zai -> ℕ -> jj->Option jj
 | [],assigned,rNz,_,_,_,s =>
  if !rNz then some s else zeb C assigned s
 | comp::rest,assigned,rNz,hasPrevSing,prevSing,prevR,s =>
  let vals :=
   if assigned.isEmpty then [0]
   else if !rNz then [0,1]
   else zgk C.r
  let isSing:=match comp with | [_]=>true | _=>false
  let nd0:=match comp with | nd::_=>nd | []=>⟨0,0,0⟩
  let step (s0:jj):Option jj :=
   jy (fun a st =>
    if hasPrevSing&&isSing&&prevSing==nd0&&ble a prevR then some st
    else
     let assigned2:=(comp.map fun nd=>⟨nd.par,nd.m3,nd.qv,a⟩)++assigned
     if !zc0 C a assigned2 then some st
     else za6 (rNz||!Nat.beq a 0) fun rNz' =>
      zgr C rest assigned2 rNz' isSing nd0 a st
   ) vals s0
  let asz:=assigned.length
  if ble 6 asz&&ble asz 8 then
   match zdq s with
   | none=>none
   | some (w,s') =>
    if Nat.beq w 0 then step s'
    else if zca C assigned w then some s' else none
  else step s
lemma zX (a b:zai):(a==b)=true↔a=b:=beq_iff_eq
lemma zdc {C:qa} (a:ℕ) :
 ∀ (L:W (K C.N)),
  zdb a (L.map (ql C))=(L.filter fun x=>x.val%C.r==a).map (ql C)
 | []=>rfl
 | x::xs=>by
  simp only [yG,zdb,List.filter_cons,ql]
  split_ifs
  . simp only [yG,zdc a xs];rfl
  . exact zdc a xs
lemma zdz {C:qa} :
 ∀ (L:W (K C.N)) (ce co:ℕ),L.Nodup ->
  za7 (L.map (ql C)) ce co =
   .mk (ce+#(L.toFinset.filter fun x=>x.val%2=0))
    (co+#(L.toFinset.filter fun x=>x.val%2=1))
 | [],ce,co,_=>by simp [za7]
 | x::xs,ce,co,hnd=>by
  classical
  rcases yP.1 hnd with ⟨hx,hxs⟩;have ih:=zdz xs
  have hcf:∀ (p:K C.N->Prop) [DecidablePred p],
   #(insert x (xs.toFinset.filter p))=#(xs.toFinset.filter p)+1:=fun p _ =>
   ym (fun h=>hx (yc.1 (ya.1 h).1))
  simp only [yG,za7,ql,yO]
  have hx2:x.val%2=0\/x.val%2=1:=by omega
  rcases hx2 with h0 | h1
  . simp only [h0,beq_self_eq_true,yk,yv,Nat.zero_ne_one,yj,hcf];rw [ih _ _ hxs];congr 1;omega
  . simp only [h1,show (1==0)=false from rfl,yg,yj,
     yv,Nat.one_ne_zero,yk,hcf]
    rw [ih _ _ hxs];congr 1;omega
lemma zau {C:qa} (m3:ℕ) :
 ∀ (L:W (K C.N)) (ce co:ℕ),L.Nodup ->
  qZ m3 (L.map (ql C)) ce co =
   .mk (ce+#(L.toFinset.filter fun x=>x.val%3=m3/\x.val%2=0))
    (co+#(L.toFinset.filter fun x=>x.val%3=m3/\x.val%2=1))
 | [],ce,co,_=>by simp [qZ]
 | x::xs,ce,co,hnd=>by
  classical
  rcases yP.1 hnd with ⟨hx,hxs⟩;have ih:=zau m3 xs
  have hcf:∀ (p:K C.N->Prop) [DecidablePred p],
   #(insert x (xs.toFinset.filter p))=#(xs.toFinset.filter p)+1:=fun p _ =>
   ym (fun h=>hx (yc.1 (ya.1 h).1))
  simp only [yG,qZ,ql,yO]
  by_cases hm:x.val%3=m3
  . have hx2:x.val%2=0\/x.val%2=1:=by omega
    rcases hx2 with h0 | h1
    . simp only [hm,h0,beq_self_eq_true,yk,yv,Nat.zero_ne_one,
       and_self,and_false,yj,hcf]
      rw [ih _ _ hxs];congr 1;omega
    . simp only [hm,h1,beq_self_eq_true,show (1==0)=false from rfl,yg,
       yk,yj,yv,Nat.one_ne_zero,and_self,and_false,hcf]
      rw [ih _ _ hxs];congr 1;omega
  . have hmn:(x.val%3==m3)=false:=by rw [beq_eq_false_iff_ne];exact hm
    simp only [hmn,yg,yj,yv,hm,false_and];exact ih ce co hxs
lemma zeh {C:qa} (qv:ℕ) :
 ∀ (L:W (K C.N)) (ceq coq e0 e1 e2 o0 o1 o2:ℕ),L.Nodup ->
  let S:=L.toFinset.filter fun x=>x.val%C.q=qv
  zO qv (L.map (ql C)) ceq coq e0 e1 e2 o0 o1 o2 =
   .mk (ceq+#(S.filter fun x=>x.val%2=0))
    (coq+#(S.filter fun x=>x.val%2=1))
    (e0+#(S.filter fun x=>x.val%2=0/\x.val%3=0))
    (e1+#(S.filter fun x=>x.val%2=0/\x.val%3=1))
    (e2+#(S.filter fun x=>x.val%2=0/\x.val%3=2))
    (o0+#(S.filter fun x=>x.val%2=1/\x.val%3=0))
    (o1+#(S.filter fun x=>x.val%2=1/\x.val%3=1))
    (o2+#(S.filter fun x=>x.val%2=1/\x.val%3=2))
 | [],ceq,coq,e0,e1,e2,o0,o1,o2,_=>by simp [zO]
 | x::xs,ceq,coq,e0,e1,e2,o0,o1,o2,hnd=>by
  classical
  rcases yP.1 hnd with ⟨hx,hxs⟩;have ih:=zeh qv xs
  have hcf:∀ (p:K C.N->Prop) [DecidablePred p],
   #(insert x ((xs.toFinset.filter fun z=>z.val%C.q=qv).filter p)) =
    #((xs.toFinset.filter fun z=>z.val%C.q=qv).filter p)+1:=fun p _ =>
   ym (fun h=>hx (yc.1 (ya.1 (ya.1 h).1).1))
  simp only [yG,zO,ql,yO]
  by_cases hq:x.val%C.q=qv
  . simp only [hq,beq_self_eq_true,yk,yv]
    have hx2:x.val%2=0\/x.val%2=1:=by omega
    have hx3:x.val%3=0\/x.val%3=1\/x.val%3=2:=by omega
    rcases hx2 with h2 | h2 <;> rcases hx3 with h3 | h3 | h3
    . simp only [h2,h3,beq_self_eq_true,yk,yj,Nat.zero_ne_one,
       show (0:ℕ)≠2 by decide,and_self,and_false,false_and,hcf]
      rw [ih _ _ _ _ _ _ _ _ hxs];congr 1 <;> omega
    . simp only [h2,h3,beq_self_eq_true,yk,yj,Nat.zero_ne_one,Nat.one_ne_zero,
       show (1:ℕ)≠2 by decide,and_self,and_false,false_and,hcf]
      rw [ih _ _ _ _ _ _ _ _ hxs];congr 1 <;> omega
    . simp only [h2,h3,beq_self_eq_true,yk,yj,Nat.zero_ne_one,
       show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,and_self,and_false,false_and,hcf]
      rw [ih _ _ _ _ _ _ _ _ hxs];congr 1 <;> omega
    . simp only [h2,h3,show (1==0)=false from rfl,yg,yk,yj,
       Nat.one_ne_zero,Nat.zero_ne_one,show (0:ℕ)≠2 by decide,and_self,and_false,false_and,hcf]
      rw [ih _ _ _ _ _ _ _ _ hxs];congr 1 <;> omega
    . simp only [h2,h3,show (1==0)=false from rfl,yg,yk,yj,
       Nat.one_ne_zero,show (1:ℕ)≠2 by decide,and_self,and_false,false_and,hcf]
      rw [ih _ _ _ _ _ _ _ _ hxs];congr 1 <;> omega
    . simp only [h2,h3,show (1==0)=false from rfl,yg,yk,yj,
       Nat.one_ne_zero,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,and_self,and_false,false_and,hcf]
      rw [ih _ _ _ _ _ _ _ _ hxs];congr 1 <;> omega
  . have hqn:(x.val%C.q==qv)=false:=by rw [beq_eq_false_iff_ne];exact hq
    simp only [hqn,yg,yj,yv,hq];exact ih ceq coq e0 e1 e2 o0 o1 o2 hxs
lemma zbj {C:qa} (h4:ja C=true)
 {A:J (K C.N)} (hg:jf C A) {a:ℕ}
 (h5:W (K C.N)) (h7:h5.Nodup) (h6:∀ x∈h5,x∈A)
 (hr:∀ x∈h5,x.val%C.r=a) :
 ∀ (qs:W ℕ),zcj C (h5.map (ql C)) qs=true
 | []=>rfl
 | qv::rest=>by
  classical
  unfold zcj;rw [zeh qv h5 0 0 0 0 0 0 0 0 h7];dsimp only;simp only [zero_add];set Sq:=h5.toFinset.filter fun x=>x.val%C.q=qv
  by_cases h0:(#(Sq.filter fun x=>x.val%2=0)+#(Sq.filter fun x=>x.val%2=1)==0)=true
  . rw [yp h0];exact zbj h4 hg h5 h7 h6 hr rest
  . rw [yq h0];have he:=qc h4;have hac:=zu h4;have hcp:=jh h4;have hmFull:=he.2.2.2.2.2.1;have hdFull:=he.2.2.2.2.2.2.1
    have hqpos:0< C.q:=by rcases he.2.1 with h | h <;> omega
    have hrpos:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
    have hqodd:C.q%2=1:=by rcases he.2.1 with h | h <;> rw [h]
    have hrodd:C.r%2=1:=by rcases he.2.2.1 with h | h | h <;> rw [h]
    have hqrd:C.q*C.r∣C.N:=dvd_trans ⟨6,by ring⟩ (hmFull▸hdFull);have h3qrd:3*C.q*C.r∣C.N:=dvd_trans ⟨2,by ring⟩ (hmFull▸hdFull);have hcopqr:Coprime C.q C.r:=Coprime.coprime_dvd_left ⟨6,by ring⟩ hcp.2.1;have hcop3q:Coprime 3 C.q:=Coprime.coprime_dvd_left (by decide:3∣6) hcp.1;have hcop3qr:Coprime (3*C.q) C.r:=Coprime.coprime_dvd_left ⟨2,by ring⟩ hcp.2.1;have hSqA:Sq⊆A:=fun x hx=>h6 x (yc.1 (ya.1 hx).1);have hSq_q:∀ x∈Sq,x.val%C.q=qv:=fun x hx=>(ya.1 hx).2;have hSq_r:∀ x∈Sq,x.val%C.r=a:=fun x hx=>hr x (yc.1 (ya.1 hx).1)
    have hok6:qA C.cp.ch6 C.cp.cf6
     #(Sq.filter fun x=>x.val%2=0) #(Sq.filter fun x=>x.val%2=1)=true :=
     jA h4 hg (Nat.mul_pos hqpos hrpos) (by rw [mul_mod,hqodd,hrodd]) hqrd
      (zS (yn C.r C.q) hg.hncr) hac.2.2.2.2.2.2.2.2.2.1 hSqA
      (fun x hx y hy=>(yW hcopqr).1
       ⟨(hSq_q x hx).trans (hSq_q y hy).symm,(hSq_r x hx).trans (hSq_r y hy).symm⟩)
    have hok7_m:∀ m3,
     qA C.cp.ch7 C.cp.cf7
      #(Sq.filter fun x=>x.val%2=0/\x.val%3=m3)
      #(Sq.filter fun x=>x.val%2=1/\x.val%3=m3)=true:=fun m3=>by
     let Sm:=Sq.filter fun x=>x.val%3=m3
     have hE:Sm.filter (fun x=>x.val%2=0)=Sq.filter fun x=>x.val%2=0/\x.val%3=m3:=by
      ext x;simp only [Sm,ya];constructor
      . rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h3,h2⟩
      . rintro ⟨h1,h3,h2⟩;exact ⟨⟨h1,h2⟩,h3⟩
     have hO:Sm.filter (fun x=>x.val%2=1)=Sq.filter fun x=>x.val%2=1/\x.val%3=m3:=by
      ext x;simp only [Sm,ya];constructor
      . rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h3,h2⟩
      . rintro ⟨h1,h3,h2⟩;exact ⟨⟨h1,h2⟩,h3⟩
     rw [← hE,← hO]
     exact jA h4 hg (Nat.mul_pos (by omega) hrpos)
      (by rw [mul_mod,mul_mod 3,hqodd,hrodd]) h3qrd
      (zS (yn C.r (3*C.q)) hg.hncr) hac.2.2.2.2.2.2.2.2.2.2
      ((yK _ _).trans hSqA) fun x hx y hy=>by
       have hx':=ya.1 hx;have hy':=ya.1 hy
       have h3q:x.val ≡ y.val [MOD 3*C.q] :=
        (yW hcop3q).1 ⟨hx'.2.trans hy'.2.symm,(hSq_q x hx'.1).trans (hSq_q y hy'.1).symm⟩
       exact (yW hcop3qr).1 ⟨h3q,(hSq_r x hx'.1).trans (hSq_r y hy'.1).symm⟩
    have h8:∀ m3,C.aO=false ->
     #(Sq.filter fun x=>x.val%2=0/\x.val%3=m3) +
     #(Sq.filter fun x=>x.val%2=1/\x.val%3=m3)≤ 1:=fun m3 hnoOv=>by
     let Sm:=Sq.filter fun x=>x.val%3=m3
     have h9:#(Sq.filter fun x=>x.val%2=0/\x.val%3=m3) +
      #(Sq.filter fun x=>x.val%2=1/\x.val%3=m3)=#Sm:=by
      have hE:Sm.filter (fun x=>x.val%2=0)=Sq.filter fun x=>x.val%2=0/\x.val%3=m3:=by
       ext x;simp only [Sm,ya];constructor
       . rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h3,h2⟩
       . rintro ⟨h1,h3,h2⟩;exact ⟨⟨h1,h2⟩,h3⟩
      have hO:Sm.filter (fun x=>¬ x.val%2=0)=Sq.filter fun x=>x.val%2=1/\x.val%3=m3:=by
       ext x;simp only [Sm,ya];constructor
       . rintro ⟨⟨hx,h3⟩,h2⟩;exact ⟨hx,by omega,h3⟩
       . rintro ⟨hx,h2,h3⟩;exact ⟨⟨hx,h3⟩,by omega⟩
      rw [← hE,← hO,card_filter_add_card_filter_not]
     rw [h9]
     exact zak h4 hnoOv hg ((yK _ _).trans hSqA)
      (fun x hx y hy=>(ya.1 hx).2.trans (ya.1 hy).2.symm)
      (fun x hx y hy=>(hSq_q x (ya.1 hx).1).trans (hSq_q y (ya.1 hy).1).symm)
      (fun x hx y hy=>(hSq_r x (ya.1 hx).1).trans (hSq_r y (ya.1 hy).1).symm)
    have h10:(C.aO||(ble (#(Sq.filter fun x=>x.val%2=0/\x.val%3=0) +
     #(Sq.filter fun x=>x.val%2=1/\x.val%3=0)) 1 &&
     ble (#(Sq.filter fun x=>x.val%2=0/\x.val%3=1) +
      #(Sq.filter fun x=>x.val%2=1/\x.val%3=1)) 1 &&
     ble (#(Sq.filter fun x=>x.val%2=0/\x.val%3=2) +
      #(Sq.filter fun x=>x.val%2=1/\x.val%3=2)) 1))=true:=by
     cases hnoOv:C.aO with
     | true=>rfl
     | false =>
      simp only [Bool.false_or,yJ,ble_eq];exact ⟨⟨h8 0 hnoOv,h8 1 hnoOv⟩,h8 2 hnoOv⟩
    rw [hok6,h10,hok7_m 0,hok7_m 1,hok7_m 2];simp only [Bool.not_true,yg,yj];exact zbj h4 hg h5 h7 h6 hr rest
lemma zfl {C:qa} (h0:ja C=true)
 {A:J (K C.N)} (hg:jf C A) (a:ℕ)
 (L:W (K C.N)) (h4:L.Nodup) (h5:∀ x∈L,x∈A) :
 zc0 C a (L.map (ql C))=true:=by
 classical
 unfold zc0;dsimp only;rw [zdc];set h6:=L.filter (fun x=>x.val%C.r==a);have h7:h6.Nodup:=h4.filter _;have h12:∀ x∈h6,x∈A:=fun x hx=>h5 x (mem_of_mem_filter hx);have h8:∀ x∈h6,x.val%C.r=a:=fun x hx=>beq_iff_eq.1 (List.mem_filter.1 hx).2
 rw [zdz h6 0 0 h7,zau 0 h6 0 0 h7,
  zau 1 h6 0 0 h7,zau 2 h6 0 0 h7]
 dsimp only;simp only [zero_add];have he:=qc h0;have hac:=zu h0;have hcp:=jh h0;have h9:=he.2.2.2.2.2.1;have h10:=he.2.2.2.2.2.2.1
 have h13:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
 have hqpos:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h14:C.r%2=1:=by rcases he.2.2.1 with h | h | h <;> rw [h]
 have hrd:C.r∣C.N:=(yn C.r _).trans (h9▸h10);have h18:3*C.r∣C.N:=dvd_trans ⟨2*C.q,by ring⟩ (h9▸h10);have h15:Coprime 3 C.r:=Coprime.coprime_dvd_left ⟨2*C.q,by ring⟩ hcp.2.1
 have h19:qA C.cp.ch4 C.cp.cf4
  #(h6.toFinset.filter fun x=>x.val%2=0) #(h6.toFinset.filter fun x=>x.val%2=1)=true :=
  jA h0 hg h13 h14 hrd hg.hncr hac.2.2.2.2.2.2.2.1
   (fun x hx=>h12 x (yc.1 hx))
   (fun x hx y hy=>(h8 x (yc.1 hx)).trans (h8 y (yc.1 hy)).symm)
 have h11:∀ m3,
  qA C.cp.ch5 C.cp.cf5
   #(h6.toFinset.filter fun x=>x.val%3=m3/\x.val%2=0)
   #(h6.toFinset.filter fun x=>x.val%3=m3/\x.val%2=1)=true:=fun m3=>by
  let Sm:=h6.toFinset.filter fun x=>x.val%3=m3
  have hE:Sm.filter (fun x=>x.val%2=0)=h6.toFinset.filter fun x=>x.val%3=m3/\x.val%2=0:=by
   ext x;simp only [Sm,ya];constructor
   . rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h2,h3⟩
   . rintro ⟨h1,h2,h3⟩;exact ⟨⟨h1,h2⟩,h3⟩
  have hO:Sm.filter (fun x=>x.val%2=1)=h6.toFinset.filter fun x=>x.val%3=m3/\x.val%2=1:=by
   ext x;simp only [Sm,ya];constructor
   . rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h2,h3⟩
   . rintro ⟨h1,h2,h3⟩;exact ⟨⟨h1,h2⟩,h3⟩
  rw [← hE,← hO]
  exact jA h0 hg (by omega) (by rw [mul_mod,h14]) h18
   (zS (yn C.r 3) hg.hncr) hac.2.2.2.2.2.2.2.2.1
   (fun x hx=>h12 x (yc.1 (ya.1 hx).1)) fun x hx y hy=>by
    have hx':=ya.1 hx;have hy':=ya.1 hy
    exact (yW h15).1
     ⟨hx'.2.trans hy'.2.symm,(h8 x (yc.1 hx'.1)).trans (h8 y (yc.1 hy'.1)).symm⟩
 have hqs:=zbj h0 hg h6 h7 h12 h8 (zcz C.q 0);rw [h19,h11 0,h11 1,h11 2,hqs];simp only [Bool.not_true,yg,yj];rw [yQ]
 by_cases hlt3:blt L.length 3=true
 . rw [yp hlt3]
 . rw [yq hlt3]
   have h16:(L.map (ql C)).map (fun x=>zc1 C x.par x.m3 x.qv x.rv) =
    L.map (fun x=>x.val%C.mF):=by
    rw [List.map_map];refine yT fun x _ => ?_;exact zfx h0 x.val
   rw [qr,h16];let _:NeZero C.N:=⟨by omega⟩
   have h17:0< C.mF:=by rw [h9];exact Nat.mul_pos (by omega) h13
   have h20:qK C.mF C.cF (L.map fun x=>x.val%C.mF)=false:=by
    cases hs:qK C.mF C.cF (L.map fun x=>x.val%C.mF) with
    | false=>rfl
    | true =>
     exact (q6 he.1 h17 (by decide:0< 1) (coprime_one_right _)
      (by rw [mul_one];exact h10) (by rw [mul_one];exact he.2.2.2.2.2.2.2.1.symm)
      he.2.2.2.2.2.2.2.2.1 hg.hv hg.hinj2 L h4 h5 (fun x _=>mod_one x.val) hs).elim
   rw [h20];rfl
lemma zfm {C:qa} (h3:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (L:W (K C.N)) (h1:L.Nodup) (h2:L.toFinset=A)
 {s s':jj} (h0:zeb C (L.map (ql C)) s=some s'):False:=by
 unfold zeb at h0
 cases hpop:zdq s with
 | none=>rw [hpop] at h0;cases h0
 | some p =>
  rcases p with ⟨w,s1⟩;rw [hpop] at h0;simp only [zg] at h0;have he:=qc h3;let _:NeZero C.N:=⟨by omega⟩;have h5:=he.2.2.2.2.2.1;have h6:=he.2.2.2.2.2.2.1
  have h9:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
  have hrd:C.r∣C.N:=(yn C.r _).trans (h5▸h6);have h7:6*C.r∣C.N:=dvd_trans ⟨C.q,by ring⟩ (h5▸h6)
  have h8:(L.map (ql C)).map (fun x=>x.rv)=L.map (fun x=>x.val%C.r):=by
   rw [List.map_map];rfl
  have h4:(L.map (ql C)).map (fun x=>zd9 C x.par x.m3 x.rv) =
   L.map (fun x=>x.val%(6*C.r)):=by
   rw [List.map_map];refine yT fun x _=>zgp h3 x.val
  have h10:Nat.mod w 4=0\/Nat.mod w 4=1\/Nat.mod w 4=2\/Nat.mod w 4=3:=by
   change w%4=0\/w%4=1\/w%4=2\/w%4=3;omega
  rcases h10 with ht | ht | ht | ht <;> rw [ht] at h0
  . simp only at h0
    split_ifs at h0 with hok
    rw [h8] at hok;exact ju he.1 h9 hrd (le_refl _) hg.hv hg.hinj2 hg.hcard L h1 h2 hok
  . simp only at h0
    split_ifs at h0 with hok
    rw [h4] at hok;exact ju he.1 (by omega) h7 (le_refl _) hg.hv hg.hinj2 hg.hcard L h1 h2 hok
  . simp only at h0
    split_ifs at h0 with hok
    rw [h4] at hok;exact zag he.1 (by omega) h7 (le_refl _) hg.hv hg.hinj2 hg.hcard L h1 h2 hok
  . simp at h0
lemma zfa {C:qa} (h3:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (L:W (K C.N)) (h4:L.Nodup) (h5:∀ x∈L,x∈A)
 (w:ℕ) (h0:zca C (L.map (ql C)) w=true):False:=by
 unfold zca at h0;simp only [zg,zfr,zbe,zgw,zcw] at h0;have he:=qc h3;let _:NeZero C.N:=⟨by omega⟩;have h6:=he.2.2.2.2.2.1;have h7:=he.2.2.2.2.2.2.1
 have h12:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
 have hqpos:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h14:0< C.mF:=by rw [h6];exact Nat.mul_pos (by omega) h12
 have hrd:C.r∣C.N:=(yn C.r _).trans (h6▸h7);have h16:6*C.r∣C.N:=dvd_trans ⟨C.q,by ring⟩ (h6▸h7);have h11:L.toFinset⊆A:=fun x hx=>h5 x (yc.1 hx);have h8:#L.toFinset≤ 9:=(yC h11).trans (le_of_eq hg.hcard);have hLv:IsValidMod L.toFinset:=jo hg.hv h11;have h9:Set.InjOn (fun x=>2*x) (L.toFinset:Set (K C.N)):=hg.hinj2.mono (coe_subset.2 h11)
 by_cases h1:blt (w - 1) (8*C.r)=true
 . rw [yp h1] at h0
   have h15:(L.map (ql C)).map (fun x=>x.rv)=L.map (fun x=>x.val%C.r):=by
    rw [List.map_map];rfl
   rw [h15] at h0
   exact zp he.1 h12 (by decide:0< 1) (coprime_one_right _)
    (by simpa using hrd) (by rw [mul_one]) hLv h9 h8 (rv:=0) (fun _ _=>mod_one _) L h4 rfl h0
 . rw [yq h1] at h0
   by_cases h2:blt (w - 1 - 8*C.r) (48*C.r)=true
   . rw [yp h2] at h0
     have h13:(L.map (ql C)).map (fun x=>zd9 C x.par x.m3 x.rv) =
      L.map (fun x=>x.val%(6*C.r)):=by
      rw [List.map_map];refine yT fun x _=>zgp h3 x.val
     rw [h13] at h0
     exact zp he.1 (by omega) (by decide:0< 1) (coprime_one_right _)
      (by simpa using h16) (by rw [mul_one]) hLv h9 h8 (rv:=0) (fun _ _=>mod_one _) L h4 rfl h0
   . rw [yq h2] at h0
     by_cases hov:C.aO=true
     . rw [yp hov] at h0
       have h10:(L.map (ql C)).map (fun x=>zc1 C x.par x.m3 x.qv x.rv) =
        L.map (fun x=>x.val%C.mF):=by
        rw [List.map_map];refine yT fun x _=>zfx h3 x.val
       rw [h10] at h0
       exact zp he.1 h14 (by decide:0< 1) (coprime_one_right _)
        (by simpa using h7) (by rw [mul_one,← he.2.2.2.2.2.2.2.1])
        hLv h9 h8 (rv:=0) (fun _ _=>mod_one _) L h4 rfl h0
     . rw [yq hov] at h0;cases h0
def qi (C:qa) (u t:ℕ) (x:K C.N):K C.N :=
 (jz C u:K C.N)*(x+(t*js C:K C.N))
lemma zei {C:qa} (h0:ja C=true)
 {u t:ℕ} (h4:0< u) (h3:u< C.r) :
 Function.Injective (qi C u t) /\
 (∀ A,jf C A->jf C (A.image (qi C u t))) /\
 (∀ x:K C.N,qb C (qi C u t x)=qb C x /\
  (qi C u t x).val%C.r=(u*(x.val%C.r+t))%C.r):=by
 have he:=qc h0;have h5:0< C.N:=he.1;let _:NeZero C.N:=⟨by omega⟩;have h11:=he.2.2.2.2.2.1;have h12:=he.2.2.2.2.2.2.1
 have hqpos:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h14:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
 have h9:6*C.q∣C.N:=(yo (6*C.q) C.r).trans (h11▸h12);have hrd:C.r∣C.N:=(yn C.r (6*C.q)).trans (h11▸h12);have hac:=zu h0;have h15:js C%(6*C.q)=0:=hac.2.2.1.1;have h19:js C%C.r=1:=hac.2.2.1.2;have h6:=hac.2.2.2.1 u h4 h3;have h16:Coprime (jz C u) C.N:=h6.1;have h20:jz C u%(6*C.q)=1:=h6.2.1;have h21:jz C u%C.r=u:=h6.2.2;have h7:IsUnit ((jz C u:K C.N)):=(ZMod.isUnit_iff_coprime _ _).2 h16;let uZ:(K C.N)ˣ := h7.unit;have h8:(uZ:K C.N)=(jz C u:K C.N):=IsUnit.unit_spec h7
 have h22:Function.Injective (qi C u t):=by
  intro a b h;unfold qi at h;rw [← h8] at h;exact add_right_cancel (uZ.isUnit.mul_left_cancel h)
 have h17:∀ A,jf C A->jf C (A.image (qi C u t)):=by
  intro A hg
  have h23:A.image (qi C u t) =
   (A.image (· + (t*js C:K C.N))).image (fun x=>(uZ:K C.N)*x):=by
   rw [image_image];refine Finset.image_congr fun x _ => ?_;simp [qi,h8]
  rw [h23];exact zcm h0 (qU h0 hg _) uZ
 have h24:∀ x:K C.N,qb C (qi C u t x)=qb C x /\
  (qi C u t x).val%C.r=(u*(x.val%C.r+t))%C.r:=by
  intro x;unfold qi
  have h6q:((jz C u:K C.N)*(x+(t*js C:K C.N))).val%(6*C.q) =
   x.val%(6*C.q):=by
   rw [zN h5 (by omega) h9,zf h5 (by omega) h9]
   have h1:((jz C u:K C.N)).val%(6*C.q)=1:=by
    rw [ZMod.val_natCast,ys _ h9,h20]
   have h2:((t*js C:K C.N)).val%(6*C.q)=0:=by
    have h10:((t*js C:ℕ):K C.N)=(t:K C.N)*(js C:K C.N):=cast_mul _ _;rw [← h10,ZMod.val_natCast,ys _ h9,mul_mod,h15,mul_zero,zero_mod]
   rw [mul_mod,h1,add_mod,h2];simp only [zero_mod,add_zero,mod_mod];rw [yu (by omega:1< 6*C.q),one_mul,mod_mod]
  have h18:qb C ((jz C u:K C.N)*(x+(t*js C:K C.N)))=qb C x:=by
   unfold qb;congr 1
   . rw [← ys _ (⟨3*C.q,by ring⟩:2∣6*C.q),h6q,
      ys _ (⟨3*C.q,by ring⟩:2∣6*C.q)]
   . rw [← ys _ (⟨2*C.q,by ring⟩:3∣6*C.q),h6q,
      ys _ (⟨2*C.q,by ring⟩:3∣6*C.q)]
   . rw [← ys _ (yn C.q 6),h6q,ys _ (yn C.q 6)]
  have hrm:((jz C u:K C.N)*(x+(t*js C:K C.N))).val%C.r =
   (u*(x.val%C.r+t))%C.r:=by
   rw [zN h5 h14 hrd,zf h5 h14 hrd]
   have h1:((jz C u:K C.N)).val%C.r=u:=by
    rw [ZMod.val_natCast,ys _ hrd,h21]
   have h2:((t*js C:K C.N)).val%C.r=t%C.r:=by
    have h10:((t*js C:ℕ):K C.N)=(t:K C.N)*(js C:K C.N):=cast_mul _ _;rw [← h10,ZMod.val_natCast,ys _ hrd,mul_mod,h19,mul_one,mod_mod]
   have h13:u%C.r=u:=yu h3
   have h25:(x.val%C.r+t%C.r)%C.r=(x.val%C.r+t)%C.r:=by
    rw [add_mod (x.val%C.r) t,mod_mod]
   rw [h1,h2,h25,← h13,← mul_mod,h13]
  exact ⟨h18,hrm⟩
 exact ⟨h22,h17,h24⟩
lemma zd0 {C:qa} (h4:ja C=true)
 {A:J (K C.N)} (hg:jf C A) {x y:K C.N}
 (hx:x∈A) (hy:y∈A) (h5:x≠y) (h1:qb C x=qb C y) :
 x.val%C.r≠y.val%C.r:=by
 intro hr;have he:=qc h4;have h8:0< C.N:=he.1;let _:NeZero C.N:=⟨by omega⟩;have h6:=he.2.2.2.2.2.1;have h7:=he.2.2.2.2.2.2.1;have h10:=he.2.2.2.2.2.2.2.1;have h9:=he.2.2.2.2.2.2.2.2.1;have hcp:=jh h4
 have h13:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h14:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
 have h2d:2∣C.N:=yl he.2.2.2.1;have h3d:3∣C.N:=((by decide:3∣6).trans (yo 6 C.q)).trans ((yo _ C.r).trans (h6▸h7));have hqd:C.q∣C.N:=((yn C.q 6).trans (yo _ C.r)).trans (h6▸h7);have hrd:C.r∣C.N:=(yn C.r _).trans (h6▸h7);have h2:x.val%2=y.val%2:=congrArg zai.par h1;have h3:x.val%3=y.val%3:=congrArg zai.m3 h1;have hq:x.val%C.q=y.val%C.q:=congrArg zai.qv h1;have hd2:2∣(y - x).val:=yl ((qe h8 (by decide) h2d x y).1 h2);have hd3:3∣(y - x).val:=yl ((qe h8 (by decide) h3d x y).1 h3);have hdq:C.q∣(y - x).val:=yl ((qe h8 h13 hqd x y).1 hq);have hdr:C.r∣(y - x).val:=yl ((qe h8 h14 hrd x y).1 hr);have hd6:6∣(y - x).val:=(by decide:Coprime 2 3).mul_dvd_of_dvd_of_dvd hd2 hd3;have h15:6*C.q∣(y - x).val:=hcp.1.mul_dvd_of_dvd_of_dvd hd6 hdq
 have h11:C.mF∣(y - x).val:=by rw [h6];exact hcp.2.1.mul_dvd_of_dvd_of_dvd h15 hdr
 have h12:C.N=C.cF*C.mF:=by
  rw [h10,Nat.div_mul_cancel h7]
 rcases h9 with hc1 | hc2
 . have hN1:C.N=C.mF:=by rw [h12,hc1,one_mul]
   have hdN:C.N∣(y - x).val:=by rcases h11 with ⟨k,hk⟩;exact ⟨k,hk.trans (congrArg (· * k) hN1.symm)⟩
   have h0:y - x=0:=by rw [← yF (y - x)];exact (ZMod.natCast_eq_zero_iff _ _).2 hdN
   exact h5 (sub_eq_zero.1 h0).symm
 . have hN2:C.N=2*C.mF:=by rw [h12,hc2]
   have h2N:C.N∣2*(y - x).val:=by
    rcases h11 with ⟨k,hk⟩;exact ⟨k,(congrArg (2 * ·) hk).trans (by rw [hN2];ring)⟩
   have h2z:(2:K C.N)*(y - x)=0:=by
    rw [← yF (y - x),show (2:K C.N)=((2:ℕ):K C.N) by simp,← cast_mul];exact (ZMod.natCast_eq_zero_iff _ _).2 h2N
   exact h5 (hg.hinj2 hx hy (by linear_combination -h2z))
def qq (C:qa) (x:K C.N):W (W (K C.N))->W (W (K C.N))
 | [y]::rest =>
  if qb C x==qb C y then
   if ble (x.val%C.r) (y.val%C.r) then [x]::[y]::rest
   else [y]::qq C x rest
  else [x]::[y]::rest
 | rest=>[x]::rest
def ze (C:qa):W (W (K C.N))->W (W (K C.N))
 | []=>[]
 | [x]::rest=>qq C x (ze C rest)
 | c::rest=>c::ze C rest
def ji (C:qa):W (W (K C.N))->Prop
 | []=>True
 | [_]=>True
 | [x]::[y]::rest =>
  (qb C x=qb C y->x.val%C.r≤ y.val%C.r)/\ji C ([y]::rest)
 | _::c2::rest=>ji C (c2::rest)
lemma zdo (C:qa) (x:K C.N) :
 ∀ cs,(qq C x cs).Perm ([x]::cs)
 | []=>List.Perm.refl _
 | []::rest=>List.Perm.refl _
 | [y]::rest=>by
  unfold qq;split_ifs
  . exact List.Perm.refl _
  . exact ((zdo C x rest).cons [y]).trans (List.Perm.swap [x] [y] rest)
  . exact List.Perm.refl _
 | (_::_::_)::rest=>List.Perm.refl _
lemma zL (C:qa) :
 ∀ cs,(ze C cs).Perm cs
 | []=>List.Perm.refl _
 | []::rest=>(zL C rest).cons []
 | [x]::rest=>(zdo C x (ze C rest)).trans ((zL C rest).cons [x])
 | (a::b::t)::rest=>(zL C rest).cons (a::b::t)
lemma zd1 (C:qa) (x:K C.N) :
 ∀ cs,(qq C x cs).map (List.map (qb C)) =
  [qb C x]::cs.map (List.map (qb C))
 | []=>rfl
 | []::rest=>rfl
 | [y]::rest=>by
  unfold qq
  by_cases hnd:(qb C x==qb C y)=true
  . rw [yp hnd];have hnd_eq:qb C x=qb C y:=(zX _ _).1 hnd
    split_ifs
    . rfl
    . simp only [yG,map_nil,zd1 C x rest,hnd_eq]
  . rw [yq hnd];rfl
 | (_::_::_)::rest=>rfl
lemma qG (C:qa) :
 ∀ cs,(ze C cs).map (List.map (qb C))=cs.map (List.map (qb C))
 | []=>rfl
 | []::rest=>by simp only [ze,yG,qG C rest]
 | [x]::rest=>by simp only [ze,zd1,qG C rest,yG,map_nil]
 | (a::b::t)::rest=>by simp only [ze,yG,qG C rest]
lemma zdd (C:qa) (x:K C.N) :
 ∀ cs,ji C cs->ji C (qq C x cs)
 | [],_=>trivial
 | []::rest,h=>h
 | [y]::rest,h=>by
  unfold qq
  by_cases hnd:(qb C x==qb C y)=true
  . rw [yp hnd];have hnd_eq:qb C x=qb C y:=(zX _ _).1 hnd
    by_cases hle:ble (x.val%C.r) (y.val%C.r)=true
    . rw [yp hle];exact ⟨fun _=>yX hle,h⟩
    . rw [yq hle]
      have hgt:y.val%C.r< x.val%C.r:=by
       cases hb:ble (x.val%C.r) (y.val%C.r) with
       | true=>exact (hle hb).elim
       | false =>
        have:¬ x.val%C.r≤ y.val%C.r:=fun h'=>by
         have:ble (x.val%C.r) (y.val%C.r)=true:=by rw [ble_eq];exact h'
         rw [this] at hb;cases hb
        omega
      cases rest with
      | nil=>exact ⟨fun _=>by omega,trivial⟩
      | cons c2 rest' =>
       cases c2 with
       | nil=>exact ⟨fun _=>by omega,h⟩
       | cons z zs =>
        cases zs with
        | nil =>
         have h0:ji C ([z]::rest'):=h.2;have ih:=zdd C x ([z]::rest') h0;unfold qq at ih ⊢
         by_cases hxz:(qb C x==qb C z)=true
         . rw [yp hxz] at ih ⊢;have hxz_eq:qb C x=qb C z:=(zX _ _).1 hxz
           by_cases hle2:ble (x.val%C.r) (z.val%C.r)=true
           . rw [yp hle2] at ih ⊢
             exact ⟨fun _=>by omega,ih⟩
           . rw [yq hle2] at ih ⊢;exact ⟨fun hyz=>h.1 hyz,ih⟩
         . rw [yq hxz] at ih ⊢
           exact ⟨fun _=>by omega,ih⟩
        | cons z2 zs'=>exact ⟨fun _=>by omega,h⟩
  . rw [yq hnd];have h1:qb C x≠qb C y:=fun heq=>hnd ((zX _ _).2 heq);exact ⟨fun heq=>(h1 heq).elim,h⟩
 | (_::_::_)::rest,h=>h
lemma jI (C:qa) :
 ∀ cs,ji C (ze C cs)
 | []=>trivial
 | []::rest=>by
  unfold ze;have ih:=jI C rest
  cases h:ze C rest with
  | nil=>trivial
  | cons c cs=>rw [h] at ih;simp only [ji];exact ih
 | [x]::rest=>zdd C x (ze C rest) (jI C rest)
 | (a::b::t)::rest=>by
  unfold ze;have ih:=jI C rest
  cases h:ze C rest with
  | nil=>trivial
  | cons c cs=>rw [h] at ih;simp only [ji];exact ih
lemma qO (C:qa) (x:K C.N) :
 ∀ cs,(∀ y rest',cs=[y]::rest'->qb C x=qb C y->x.val%C.r≤ y.val%C.r) ->
  qq C x cs=[x]::cs
 | [],_=>rfl
 | []::rest,_=>rfl
 | [y]::rest,h=>by
  unfold qq
  by_cases hnd:(qb C x==qb C y)=true
  . rw [yp hnd];have hle:x.val%C.r≤ y.val%C.r:=h y rest rfl ((zX _ _).1 hnd);rw [yp (by rw [ble_eq];exact hle)]
  . rw [yq hnd]
 | (_::_::_)::rest,_=>rfl
def zbk (C:qa):W (W (K C.N))->Prop
 | []=>False
 | c::rest=>((∀ x∈c,x.val%C.r=0)/\zbk C rest)\/(∀ x∈c,x.val%C.r=1)
lemma ze2 {C:qa} (h6:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (h3:W (W (K C.N)))
 (h7:∀ c∈h3,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv)
 (h5:h3.flatten.Nodup) (h4:h3.flatten.toFinset=A) :
 ∃ A':J (K C.N),∃ cs':W (W (K C.N)),
  jf C A' /\
  cs'.map (List.map (qb C))=h3.map (List.map (qb C)) /\
  (∀ c∈cs',c≠[]/\c.Nodup/\(∀ x∈c,x∈A')/\∃ rv,∀ x∈c,x.val%C.r=rv) /\
  cs'.flatten.Nodup/\cs'.flatten.toFinset=A' /\
  ji C cs' /\
  (∀ c rest,cs'=c::rest->∀ x∈c,x.val%C.r=0) /\
  zbk C cs':=by
 classical
 have he:=qc h6
 have h17:C.r.Prime:=by rcases he.2.2.1 with h | h | h <;> rw [h] <;> decide
 have h29:0< C.r:=h17.pos
 cases hcs:h3 with
 | nil =>
  rw [hcs] at h4;simp at h4
  have:=hg.hcard;rw [← h4] at this;simp at this
 | cons c0 cs0 =>
  rw [hcs] at h7 h5 h4;rcases (h7 c0 (by simp)).2.2.2 with ⟨rv0,hrv0⟩;let t1:=(C.r - rv0%C.r)%C.r;rcases zei (t:=t1) h6 (by omega) h17.one_lt with ⟨hinj1,hgood1,hmod1⟩;let A1:=A.image (qi C 1 t1);let cs1:=(c0::cs0).map (List.map (qi C 1 t1));have hA1:jf C A1:=hgood1 A hg
  have h36:cs1.map (List.map (qb C))=(c0::cs0).map (List.map (qb C)):=by
   simp only [cs1,List.map_map];refine yT fun c _ => ?_;simp only [Function.comp_def,List.map_map];refine yT fun x _=>(hmod1 x).1
  have h49:∀ c∈cs1,c≠[]/\c.Nodup/\(∀ x∈c,x∈A1)/\∃ rv,∀ x∈c,x.val%C.r=rv:=by
   intro c hc;rcases yI.1 hc with ⟨c',hc',rfl⟩;rcases h7 c' hc' with ⟨hne',hnd',hA',rv,hrv⟩
   refine ⟨by simpa using hne',hnd'.map hinj1,fun z hz => ?_,(1*(rv+t1))%C.r,fun z hz => ?_⟩
   . rcases yI.1 hz with ⟨x,hx,rfl⟩;exact mem_image_of_mem _ (hA' x hx)
   . rcases yI.1 hz with ⟨x,hx,rfl⟩;rw [(hmod1 x).2,hrv x hx]
  have h23:∀ (f:K C.N->K C.N) (L:W (W (K C.N))),
   (L.map (List.map f)).flatten=L.flatten.map f:=by
   intro f L;induction L with
   | nil=>rfl
   | cons c cs ih=>rw [yG,flatten_cons,flatten_cons,yR,ih]
  have h24:cs1.flatten=(c0::cs0).flatten.map (qi C 1 t1):=h23 _ _
  have h50:cs1.flatten.Nodup:=by rw [h24];exact h5.map hinj1
  have h37:cs1.flatten.toFinset=A1:=by
   rw [h24];ext z;simp only [A1,yc,yI,yf,← h4,yc]
  have h20:∀ x∈c0.map (qi C 1 t1),x.val%C.r=0:=by
   intro z hz;rcases yI.1 hz with ⟨x,hx,rfl⟩;rw [(hmod1 x).2,hrv0 x hx,one_mul]
   have h51:rv0< C.r:=by
    have:=hrv0 x hx;have:=mod_lt x.val h29;omega
   have:(rv0+t1)%C.r=0:=by
    dsimp only [t1];rw [yu h51]
    by_cases h0:rv0=0
    . simp [h0]
    . have h52:(C.r - rv0)%C.r=C.r - rv0:=yu (by omega);rw [h52,show rv0+(C.r - rv0)=C.r by omega,mod_self]
   exact this
  let h8:=ze C cs1;have h15:h8.Perm cs1:=zL C cs1
  have h38:h8.map (List.map (qb C))=(c0::cs0).map (List.map (qb C)) :=
   (qG C cs1).trans h36
  have h18:∀ c∈h8,c≠[]/\c.Nodup/\(∀ x∈c,x∈A1)/\∃ rv,∀ x∈c,x.val%C.r=rv :=
   fun c hc=>h49 c (h15.subset hc)
  have h53:h8.flatten.Nodup:=(List.Perm.flatten h15).nodup_iff.2 h50
  have h26:h8.flatten.toFinset=A1:=by
   rw [← h37];ext z;simp only [yc];exact (List.Perm.flatten h15).mem_iff
  have h39:ji C h8:=jI C cs1
  have h30:∀ c rest,h8=c::rest->∀ x∈c,x.val%C.r=0:=by
   have hEq:h8=c0.map (qi C 1 t1)::ze C (cs0.map (List.map (qi C 1 t1))):=by
    dsimp only [h8,cs1];rw [yG]
    cases hc0:c0.map (qi C 1 t1) with
    | nil=>rfl
    | cons x xs =>
     cases xs with
     | nil =>
      change qq C x (ze C (cs0.map (List.map (qi C 1 t1))))=_
      exact qO C x _ fun y _ _ _=>by
       have hx0:=h20 x (by rw [hc0];simp);omega
     | cons _ _=>rfl
   intro c rest hcr;rw [hEq] at hcr;simp only [List.cons.injEq] at hcr;rw [← hcr.1];exact h20
  have h58:∃ c∈h8,∃ x∈c,x.val%C.r≠0:=by
   rcases hA1.hncr with ⟨a,ha,b,hb,hne⟩
   have h59:∀ z∈A1,∃ c∈h8,z∈c:=fun z hz=>by
    rw [← h26,yc,mem_flatten] at hz;exact hz
   by_cases ha0:a.val%C.r=0
   . rcases h59 b hb with ⟨c,hc,hbc⟩;exact ⟨c,hc,b,hbc,fun hb0=>hne (ha0.trans hb0.symm)⟩
   . rcases h59 a ha with ⟨c,hc,hac⟩;exact ⟨c,hc,a,hac,ha0⟩
  have h35:∃ pref c1 tail,h8=pref++c1::tail /\
   (∀ c∈pref,∀ x∈c,x.val%C.r=0) /\
   ∃ r1,0< r1/\r1< C.r/\∀ x∈c1,x.val%C.r=r1:=by
   have aux:∀ (L:W (W (K C.N))),
    (∀ c∈L,c≠[]/\∃ rv,∀ x∈c,x.val%C.r=rv) ->
    (∃ c∈L,∃ x∈c,x.val%C.r≠0) ->
    ∃ pref c1 tail,L=pref++c1::tail /\
     (∀ c∈pref,∀ x∈c,x.val%C.r=0) /\
     ∃ r1,0< r1/\r1< C.r/\∀ x∈c1,x.val%C.r=r1:=by
    intro L;induction L with
    | nil=>intro _ ⟨_,hc,_⟩;cases hc
    | cons c rest ih =>
     intro hrv hex;rcases hrv c (by simp) with ⟨hne,r,hr⟩
     by_cases hr0:r=0
     . have hex':∃ c'∈rest,∃ x∈c',x.val%C.r≠0:=by
        rcases hex with ⟨c',hc',x,hxc,hx0⟩;rcases yH.1 hc' with rfl | hcr
        . exact (hx0 ((hr x hxc).trans hr0)).elim
        . exact ⟨c',hcr,x,hxc,hx0⟩
       rcases ih (fun c' hc'=>hrv c' (yh c hc')) hex' with ⟨pref,c1,tail,heq,hpref,hr1⟩
       refine ⟨c::pref,c1,tail,by simp [heq],fun c' hc' x hxc => ?_,hr1⟩
       rcases yH.1 hc' with rfl | hcp
       . exact (hr x hxc).trans hr0
       . exact hpref c' hcp x hxc
     . rcases List.exists_mem_of_ne_nil c hne with ⟨y,hy⟩;have hyr:=hr y hy;exact ⟨[],c,rest,rfl,by simp,r,by omega,by rw [← hyr];exact mod_lt y.val h29,hr⟩
   exact aux h8 (fun c hc=>⟨(h18 c hc).1,(h18 c hc).2.2.2⟩) h58
  rcases h35 with ⟨pref,c1,tail,hcs2_eq,hpref0,r1,hr1_pos,hr1_lt,hc1_r1⟩;obtain ⟨u,hu0,hur,hur1⟩:=zcn h17 hr1_pos hr1_lt;rcases zei (t:=0) h6 hu0 hur with ⟨hinj2,hgood2,hmod2⟩;let A2:=A1.image (qi C u 0);let cs3:=h8.map (List.map (qi C u 0));have hA2:jf C A2:=hgood2 A1 hA1
  have h40:cs3.map (List.map (qb C))=(c0::cs0).map (List.map (qb C)):=by
   rw [← h38];simp only [cs3,List.map_map]
   refine yT fun c _ => ?_
   simp only [Function.comp_def,List.map_map];refine yT fun x _=>(hmod2 x).1
  have h54:∀ c∈cs3,c≠[]/\c.Nodup/\(∀ x∈c,x∈A2)/\∃ rv,∀ x∈c,x.val%C.r=rv:=by
   intro c hc;rcases yI.1 hc with ⟨c',hc',rfl⟩;rcases h18 c' hc' with ⟨hne',hnd',hA',rv,hrv⟩
   refine ⟨by simpa using hne',hnd'.map hinj2,fun z hz => ?_,(u*(rv+0))%C.r,fun z hz => ?_⟩
   . rcases yI.1 hz with ⟨x,hx,rfl⟩;exact mem_image_of_mem _ (hA' x hx)
   . rcases yI.1 hz with ⟨x,hx,rfl⟩;rw [(hmod2 x).2,hrv x hx]
  have h25:cs3.flatten=h8.flatten.map (qi C u 0):=h23 _ _
  have h55:cs3.flatten.Nodup:=by rw [h25];exact h53.map hinj2
  have h41:cs3.flatten.toFinset=A2:=by
   rw [h25];ext z;simp only [A2,yc,yI,yf,← h26,yc]
  let cs4:=ze C cs3;have h16:cs4.Perm cs3:=zL C cs3
  have h42:cs4.map (List.map (qb C))=(c0::cs0).map (List.map (qb C)) :=
   (qG C cs3).trans h40
  have h56:∀ c∈cs4,c≠[]/\c.Nodup/\(∀ x∈c,x∈A2)/\∃ rv,∀ x∈c,x.val%C.r=rv :=
   fun c hc=>h54 c (h16.subset hc)
  have h57:cs4.flatten.Nodup:=(List.Perm.flatten h16).nodup_iff.2 h55
  have h43:cs4.flatten.toFinset=A2:=by
   rw [← h41];ext z;simp only [yc];exact (List.Perm.flatten h16).mem_iff
  have h44:ji C cs4:=jI C cs3;let h10:=pref.map (List.map (qi C u 0));let h9:=c1.map (qi C u 0);let h14:=tail.map (List.map (qi C u 0))
  have h31:cs3=h10++h9::h14:=by
   simp only [cs3,hcs2_eq,yR,yG,h10,h9,h14]
  have h19:∀ c∈h10,∀ x∈c,x.val%C.r=0:=by
   intro c hc z hz;rcases yI.1 hc with ⟨c',hc',rfl⟩;rcases yI.1 hz with ⟨x,hx,rfl⟩;rw [(hmod2 x).2,hpref0 c' hc' x hx];simp
  have h28:∀ x∈h9,x.val%C.r=1:=by
   intro z hz;rcases yI.1 hz with ⟨x,hx,rfl⟩;rw [(hmod2 x).2,hc1_r1 x hx,add_zero,hur1]
  have h27:pref≠[]:=by
   intro hp;rw [hp,nil_append] at hcs2_eq;rcases List.exists_mem_of_ne_nil c1 (h18 c1 (by rw [hcs2_eq];simp)).1 with ⟨x,hx⟩;have h0:=h30 c1 tail hcs2_eq x hx;have h1:=hc1_r1 x hx;omega
  have h11:∀ (p q:W (W (K C.N))),ji C (p++q)->ji C q:=by
   intro p;induction p with
   | nil=>intro q h;exact h
   | cons a ps ih =>
    intro q h;apply ih
    cases hps:ps++q with
    | nil=>trivial
    | cons b bs =>
     rw [cons_append,hps] at h
     cases a with
     | nil=>simp only [ji] at h;exact h
     | cons x xs =>
      cases xs with
      | nil =>
       cases b with
       | nil=>simp only [ji] at h;exact h
       | cons y ys=>cases ys <;> [exact h.2;(simp only [ji] at h;exact h)]
      | cons _ _=>simp only [ji] at h;exact h
  have h12:ji C (c1::tail):=h11 pref (c1::tail) (hcs2_eq▸h39)
  have h45:ze C (h9::h14)=h9::ze C h14:=by
   cases hc1:c1 with
   | nil=>simp [h9,hc1,ze]
   | cons x xs =>
    cases xs with
    | nil =>
     simp only [h9,hc1,yG,map_nil,ze]
     refine qO C (qi C u 0 x) (ze C h14) fun y rest' hst hnd_eq => ?_
     have h46:∀ (L:W (W (K C.N))),
      (∀ w r2,L=[w]::r2->qb C w=qb C x->0< w.val%C.r) ->
      ji C L ->
      ∀ z r3,ze C (L.map (List.map (qi C u 0)))=[z]::r3 ->
       qb C z=qb C x->1≤ z.val%C.r:=by
      intro L;induction L with
      | nil=>intro _ _ z r3 h;simp [ze] at h
      | cons c L' ihL =>
       intro hLnz hLadj z r3 h hznd
       cases c with
       | nil=>simp [ze] at h
       | cons w ws =>
        cases ws with
        | nil =>
         have h32:=qG C (([w]::L').map (List.map (qi C u 0)));rw [h] at h32;simp only [yG,map_nil,List.cons.injEq,(hmod2 w).1] at h32
         have h33:qb C w=qb C x:=by
          have:qb C z=qb C w:=by simpa using h32.1
          exact this.symm.trans hznd
         have h60:0< w.val%C.r:=hLnz w L' rfl h33
         have h13:1≤ (qi C u 0 w).val%C.r:=by
          rw [(hmod2 w).2,add_zero];by_contra h0;have hd:C.r∣u*(w.val%C.r):=yl (by omega);rcases h17.dvd_mul.1 hd with h1 | h2
          . have:=le_of_dvd hu0 h1;omega
          . have hlt:w.val%C.r< C.r:=mod_lt _ h29
            have:=le_of_dvd h60 h2;omega
         have hL'_nz:∀ w2 r2,L'=[w2]::r2->qb C w2=qb C x->0< w2.val%C.r:=by
          intro w2 r2 hEq hw2nd;subst hEq
          have:=hLadj.1 (h33.trans hw2nd.symm);omega
         have hL'_adj:ji C L':=h11 [[w]] L' (by simpa using hLadj);simp only [yG,map_nil,ze] at h
         cases hst':ze C (L'.map (List.map (qi C u 0))) with
         | nil=>rw [hst'] at h;simp [qq] at h;rcases h with ⟨rfl,_⟩;exact h13
         | cons c2 r2 =>
          rw [hst'] at h
          cases c2 with
          | nil=>simp [qq] at h;rcases h with ⟨rfl,_⟩;exact h13
          | cons v vs =>
           cases vs with
           | nil =>
            unfold qq at h
            split_ifs at h with hwv hle
            . simp at h;rcases h with ⟨rfl,_⟩;exact h13
            . simp at h;rcases h with ⟨rfl,_⟩;exact ihL hL'_nz hL'_adj v r2 hst' hznd
            . simp at h;rcases h with ⟨rfl,_⟩;exact h13
           | cons _ _=>simp [qq] at h;rcases h with ⟨rfl,_⟩;exact h13
        | cons _ _=>simp [ze] at h
     have h61:(qi C u 0 x).val%C.r=1:=h28 _ (by simp [h9,hc1]);rw [h61]
     have h47:∀ w r2,tail=[w]::r2->qb C w=qb C x->0< w.val%C.r:=by
      intro w r2 hEq h33;subst hEq;rw [hc1] at h12;have hle:=h12.1 h33.symm;have hx_r:=hc1_r1 x (by rw [hc1];simp);omega
     exact h46 tail h47 (h11 [c1] tail (by simpa using h12))
      y rest' hst ((hmod2 x).1▸hnd_eq.symm)
    | cons _ _=>simp only [h9,hc1,yG,ze]
  have h34:∀ (p q:W (W (K C.N))),
   (∀ c∈p,∀ x∈c,x.val%C.r=0) ->
   ze C (p++q)=p++ze C q:=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons c ps ih =>
    intro q hp0;rw [cons_append];have hih:=ih q (fun c' hc'=>hp0 c' (yh c hc'))
    cases hc:c with
    | nil=>simp only [ze,hih,cons_append]
    | cons x xs =>
     cases xs with
     | nil =>
      simp only [ze,hih,cons_append]
      exact qO C x _ fun y _ _ _=>by
       have hx0:=hp0 [x] (by rw [← hc];simp) x (by simp);omega
     | cons _ _=>simp only [ze,hih,cons_append]
  have h22:cs4=h10++h9::ze C h14:=by
   dsimp only [cs4];rw [h31,h34 h10 (h9::h14) h19,h45]
  have h21:∀ c rest,cs4=c::rest->∀ x∈c,x.val%C.r=0:=by
   intro c rest hcr
   cases hp:pref with
   | nil=>exact (h27 hp).elim
   | cons p0 ps =>
    have hp3:h10=p0.map (qi C u 0)::ps.map (List.map (qi C u 0)):=by
     simp [h10,hp]
    rw [h22,hp3,cons_append] at hcr;simp only [List.cons.injEq] at hcr;rw [← hcr.1];exact h19 _ (by rw [hp3];simp)
  have h48:zbk C cs4:=by
   rw [h22];clear h22 h21 h27
   revert h19
   induction h10 with
   | nil=>intro _;exact inr h28
   | cons p0 ps ih =>
    intro hp0;exact inl ⟨hp0 p0 (by simp),ih (fun c hc=>hp0 c (yh p0 hc))⟩
  exact ⟨A2,cs4,hA2,h42,h56,h57,h43,h44,h21,h48⟩
lemma zej {C:qa} (h6:ja C=true)
 {A:J (K C.N)} (hg:jf C A) :
 ∀ (h4:W (W (K C.N))) (h2:W (K C.N))
  (rNz hasPrevSing:Bool) (h3:zai) (h5:ℕ) (s s':jj),
  (∀ c∈h4,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv) ->
  (h4.flatten++h2).Nodup ->
  (h4.flatten++h2).toFinset=A ->
  (rNz=false->∀ x∈h2,x.val%C.r=0) ->
  (rNz=false->zbk C h4) ->
  (h2=[]->∀ c rest,h4=c::rest->∀ x∈c,x.val%C.r=0) ->
  ji C h4 ->
  (hasPrevSing=true->∀ y rest,h4=[y]::rest ->
   h3=qb C y->h5< y.val%C.r) ->
  zgr C (h4.map (List.map (qb C))) (h2.map (ql C))
   rNz hasPrevSing h3 h5 s=some s'->False
 | [],h2,rNz,_,_,_,s,s',_,hnd,hfin,hrNz0,_,_,_,_,hbt=>by
  simp only [map_nil,zgr] at hbt
  simp only [List.flatten_nil,nil_append] at hnd hfin
  cases hr:rNz with
  | false =>
   rcases hg.hncr with ⟨a,ha,b,hb,hne⟩;have ha0:=hrNz0 hr a (yc.1 (hfin.symm▸ha));have hb0:=hrNz0 hr b (yc.1 (hfin.symm▸hb));exact hne (ha0.trans hb0.symm)
  | true =>
   rw [hr] at hbt;exact zfm h6 hg h2 hnd hfin hbt
 | c::rest,h2,rNz,hasPrevSing,h3,h5,s,s',hok,hnd,hfin,hrNz0,hfnz,hass0,hadj,hprev,hbt=>by
  simp only [yG,zgr] at hbt
  have hstep_fold:∃ s0,
   jy (fun a st =>
    if hasPrevSing&&(match c.map (qb C) with | [_]=>true | _=>false) &&
     (h3==match c.map (qb C) with | nd::_=>nd | []=>⟨0,0,0⟩)&&ble a h5 then some st
    else
     let assigned2:=(c.map (qb C)).map (fun nd=>z9.mk nd.par nd.m3 nd.qv a)++h2.map (ql C)
     if !zc0 C a assigned2 then some st
     else za6 (rNz||!Nat.beq a 0) fun rNz' =>
      zgr C (rest.map (List.map (qb C))) assigned2 rNz'
       (match c.map (qb C) with | [_]=>true | _=>false)
       (match c.map (qb C) with | nd::_=>nd | []=>⟨0,0,0⟩) a st)
   (if (h2.map (ql C)).isEmpty then [0] else if !rNz then [0,1] else zgk C.r) s0=some s':=by
   by_cases h68:(ble 6 (h2.map (ql C)).length&&ble (h2.map (ql C)).length 8)=true
   . rw [yp h68] at hbt
     cases hpop:zdq s with
     | none=>rw [hpop] at hbt;cases hbt
     | some p =>
      rcases p with ⟨w,s1⟩;rw [hpop] at hbt;dsimp only at hbt
      by_cases hw0:Nat.beq w 0=true
      . rw [yp hw0] at hbt;exact ⟨s1,hbt⟩
      . rw [yq hw0] at hbt
        cases hce:zca C (h2.map (ql C)) w with
        | false=>rw [hce] at hbt;cases hbt
        | true =>
         exfalso;have h14:h2.Nodup:=(nodup_append.1 hnd).2.1;have h17:∀ x∈h2,x∈A:=fun x hx=>hfin▸yc.2 (yU _ hx);exact zfa h6 hg h2 h14 h17 w hce
   . rw [yq h68] at hbt;exact ⟨s,hbt⟩
  rcases hstep_fold with ⟨s0,hbt⟩;rcases hok c (by simp) with ⟨hc_ne,hc_nd,hc_A,rv,hrv⟩;rcases List.exists_mem_of_ne_nil c hc_ne with ⟨x0,hx0⟩;have h7:x0.val%C.r=rv:=hrv x0 hx0;have he:=qc h6
  have h24:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
  have h18:rv< C.r:=by rw [← h7];exact mod_lt x0.val h24
  have h15:rv∈(if (h2.map (ql C)).isEmpty then [0] else if !rNz then [0,1] else zgk C.r):=by
   by_cases hemp:h2=[]
   . simp only [hemp,map_nil,List.isEmpty_nil,yk,List.mem_singleton];exact (h7.symm.trans (hass0 hemp c rest rfl x0 hx0))
   . have h19:(h2.map (ql C)).isEmpty=false:=by cases h2 <;> simp_all
     rw [yq (by simp [h19])]
     cases hr:rNz with
     | false =>
      simp only [Bool.not_false,yk,yH,not_mem_nil,or_false];rcases hfnz hr with ⟨h0,_⟩ | h1
      . exact inl (h7.symm.trans (h0 x0 hx0))
      . exact inr (h7.symm.trans (h1 x0 hx0))
     | true =>
      simp only [Bool.not_true,yg,yj];exact zgz he.2.2.1 h18
  rcases zM _ hbt rv h15 with ⟨st1,st2,hbody⟩
  have h9:(hasPrevSing&&(match c.map (qb C) with | [_]=>true | _=>false) &&
   (h3==match c.map (qb C) with | nd::_=>nd | []=>⟨0,0,0⟩)&&ble rv h5)=false:=by
   cases hs:hasPrevSing with
   | false=>rfl
   | true =>
    cases hc_def:c with
    | nil=>exact (hc_ne hc_def).elim
    | cons y ys =>
     cases ys with
     | nil =>
      simp only [Bool.true_and,yG,map_nil]
      by_cases hp:(h3==qb C y)=true
      . rw [hp,Bool.true_and];have hlt:=hprev hs y rest (by rw [hc_def]) ((zX _ _).1 hp);have hyv:y.val%C.r=rv:=hrv y (by rw [hc_def];simp)
        cases hb:ble rv h5 with
        | false=>rfl
        | true=>have:=yX hb;omega
      . have hpf:(h3==qb C y)=false:=by cases h':(h3==qb C y) <;> simp_all
        rw [hpf];rfl
     | cons _ _=>rfl
  rw [yq (fun h=>by cases h9.symm.trans h)] at hbody
  have h20:(c.map (qb C)).map (fun nd=>z9.mk nd.par nd.m3 nd.qv rv)=c.map (ql C):=by
   rw [List.map_map];refine yT fun x hx => ?_;simp only [Function.comp_def,qb,ql,hrv x hx]
  have h11:(c.map (qb C)).map (fun nd=>z9.mk nd.par nd.m3 nd.qv rv)++h2.map (ql C) =
   (c++h2).map (ql C):=by rw [h20,yR]
  rw [h11] at hbody
  have h8:(rest.flatten++(c++h2)).Perm ((c::rest).flatten++h2):=by
   simp only [flatten_cons,append_assoc];exact (List.perm_append_comm_assoc rest.flatten c h2).trans (List.Perm.refl _)
  have h21:(rest.flatten++(c++h2)).Nodup:=h8.nodup_iff.2 hnd
  have h13:(rest.flatten++(c++h2)).toFinset=A:=by
   rw [← hfin];ext z;simp only [yc];exact h8.mem_iff
  have h12:(c++h2).Nodup:=(nodup_append.1 h21).2.1
  have h16:∀ x∈c++h2,x∈A:=fun x hx =>
   h13▸yc.2 (yU _ hx)
  have h25:=zfl h6 hg rv (c++h2) h12 h16;dsimp only at hbody;rw [h25] at hbody;simp only [Bool.not_true,yg,yj,zc7] at hbody
  have h10:ji C rest:=by
   cases rest with
   | nil=>trivial
   | cons c2 r2 =>
    cases c with
    | nil=>simp only [ji] at hadj;exact hadj
    | cons x xs =>
     cases xs with
     | nil=>cases c2 with | nil=>simp only [ji] at hadj;exact hadj | cons y ys=>cases ys <;> [exact hadj.2;(simp only [ji] at hadj;exact hadj)]
     | cons _ _=>simp only [ji] at hadj;exact hadj
  refine zej h6 hg rest (c++h2) (rNz||!Nat.beq rv 0)
   (match c.map (qb C) with | [_]=>true | _=>false)
   (match c.map (qb C) with | nd::_=>nd | []=>⟨0,0,0⟩)
   rv st1 st2
   (fun c' hc'=>hok c' (yh c hc'))
   h21 h13 ?_ ?_ ?_ h10 ?_ hbody
  . intro hfalse x hx
    have hr0:rNz=false:=by cases rNz with | false=>rfl | true=>simp at hfalse
    have h22:rv=0:=by cases h':Nat.beq rv 0 with | true=>exact jb.1 h' | false=>rw [h'] at hfalse;simp at hfalse
    rcases yr.1 hx with hxc | hxa
    . exact (hrv x hxc).trans h22
    . exact hrNz0 hr0 x hxa
  . intro hfalse
    have hr0:rNz=false:=by cases rNz with | false=>rfl | true=>simp at hfalse
    have h22:rv=0:=by cases h':Nat.beq rv 0 with | true=>exact jb.1 h' | false=>rw [h'] at hfalse;simp at hfalse
    rcases hfnz hr0 with ⟨_,hrest_fnz⟩ | h1
    . exact hrest_fnz
    . have:=(hrv x0 hx0).symm.trans (h1 x0 hx0);omega
  . intro hne_a;have:c=[]:=by cases c <;> simp_all
    exact (hc_ne this).elim
  . intro his y r2 hrest_eq hnd_eq
    cases hc_def:c with
    | nil=>exact (hc_ne hc_def).elim
    | cons w ws =>
     cases ws with
     | nil =>
      simp only [hc_def,yG,map_nil] at hnd_eq;rw [hc_def,hrest_eq] at hadj hnd;have hle:w.val%C.r≤ y.val%C.r:=hadj.1 hnd_eq
      have h23:w≠y:=by
       simp only [flatten_cons,cons_append,nil_append,yP] at hnd;intro heq;exact hnd.1 (by simp [heq])
      have h26:w∈A:=hc_A w (by rw [hc_def];simp);have h27:y∈A:=(hok [y] (by rw [hrest_eq];simp)).2.2.1 y (by simp);have hne_r:=zd0 h6 hg h26 h27 h23 hnd_eq;have hw_rv:w.val%C.r=rv:=hrv w (by rw [hc_def];simp);omega
     | cons _ _=>simp [hc_def] at his
lemma zg0 {C:qa} (h4:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (h0:W (W (K C.N)))
 (h2:∀ c∈h0,c≠[]/\c.Nodup/\(∀ x∈c,x∈A)/\∃ rv,∀ x∈c,x.val%C.r=rv)
 (h3:h0.flatten.Nodup) (h1:h0.flatten.toFinset=A)
 {s s':jj}
 (h5:zgr C (h0.map (List.map (qb C))) [] false false ⟨0,0,0⟩ 0 s=some s'):False:=by
 obtain ⟨A',cs',hA',hmap,hok',hnd',hfin',hadj',hhead0',hfnz'⟩ :=
  ze2 h4 hg h0 h2 h3 h1
 rw [← hmap] at h5
 exact zej h4 hA' cs' [] false false ⟨0,0,0⟩ 0 s s' hok'
  (by simpa using hnd') (by simpa using hfin') (by simp) (fun _=>hfnz') (fun _=>hhead0')
  hadj' (by simp) h5
def zal (m3 a:ℕ):W (ℕ×ℕ) -> ℕ -> ℕ -> zb3
 | [],cq,c3q => .mk cq c3q
 | (em,eq)::rest,cq,c3q =>
  if Nat.beq eq a then
   if Nat.beq em m3 then zal m3 a rest cq.succ c3q.succ
   else zal m3 a rest cq.succ c3q
  else zal m3 a rest cq c3q
def za8 (m3 a:ℕ):W (ℕ×ℕ×qd) -> ℕ -> ℕ -> zb3
 | [],cq,c3q => .mk cq c3q
 | (om3,oq,_)::rest,cq,c3q =>
  if Nat.beq oq a then
   if Nat.beq om3 m3 then za8 m3 a rest cq.succ c3q.succ
   else za8 m3 a rest cq.succ c3q
  else za8 m3 a rest cq c3q
def zde:ℕ -> W (W zai)->W zai
 | _,[]=>[]
 | 0,c::_=>c
 | n+1,_::cs=>zde n cs
def zd2:W (ℕ×ℕ×qd)->W (ℕ×ℕ×qd)->W (ℕ×ℕ×qd)
 | [],acc=>acc
 | x::xs,acc=>zd2 xs (x::acc)
def zck:W (ℕ×ℕ×qd)->W ℕ
 | []=>[]
 | (_,qv,_)::rest=>qv::zck rest
def za9:W ℕ -> W ℕ -> W ℕ
 | [],acc=>acc
 | x::xs,acc=>za9 xs (x::acc)
def zas (C:qa):ℕ -> W (ℕ×ℕ)->W ℕ
 | 0,_=>[]
 | _,[]=>[]
 | n+1,(_,qv)::rest=>zd8 C 0 qv::zas C n rest
def zbl (C:qa):W ℕ -> W ℕ
 | []=>[]
 | qv::rest=>zd8 C 1 qv::zbl C rest
def zbm (C:qa) (e0Len:ℕ) (eFwd:W (ℕ×ℕ)) (b0:W ℕ) (w:ℕ):Bool :=
 za (Nat.sub w 1) fun v =>
 za (Nat.mod v 2) fun isD1 =>
 za (Nat.div v 2) fun q1 =>
 za (Nat.mod q1 8) fun ai =>
 za (Nat.div q1 8) fun cc =>
 let elems:=zas C e0Len eFwd++zbl C b0
 if Nat.beq isD1 0 then
  qn (Nat.mul 2 C.q) (Nat.div C.N (Nat.mul 6 C.q)) ai cc elems
 else
  qN (Nat.mul 2 C.q) (Nat.div C.N (Nat.mul 6 C.q)) ai cc elems
def zec (C:qa) (oBlksLen:W ℕ) (stabE:W (ℕ×ℕ))
 (eFwd:W (ℕ×ℕ)) (oFwd:W (ℕ×ℕ×qd)) (s:jj):Option jj :=
 zat (qm oBlksLen (zck oFwd)) fun oBlksL =>
 if !qY C.q oBlksL stabE then some s
 else if zch eFwd.length oFwd then some s
 else
  match zdq s with
  | none=>none
  | some (w,s') =>
   za (Nat.mod w 8) fun tag =>
   za (Nat.div w 8) fun q1 =>
   za (Nat.mod q1 12) fun ai =>
   za (Nat.div q1 12) fun cc =>
   match tag with
   | 0 =>
    let elems:=(eFwd.map Prod.snd)++zck oFwd
    if zz C.q (Nat.div C.N C.q) ai cc elems then some s' else none
   | 1 =>
    let elems:=(eFwd.map fun (_,qv)=>zd8 C 0 qv)++(oFwd.map fun (_,qv,_)=>zd8 C 1 qv)
    if zz (Nat.mul 2 C.q) (Nat.div C.N (Nat.mul 2 C.q)) ai cc elems then some s' else none
   | 2 =>
    let elems:=(eFwd.map fun (m3,qv)=>zft C m3 qv)++(oFwd.map fun (m3,qv,_)=>zft C m3 qv)
    if zz (Nat.mul 3 C.q) (Nat.div C.N (Nat.mul 3 C.q)) ai cc elems then some s' else none
   | 3 =>
    let elems:=(eFwd.map fun (m3,qv)=>zU C 0 m3 qv)++(oFwd.map fun (m3,qv,_)=>zU C 1 m3 qv)
    if zz (Nat.mul 6 C.q) (Nat.div C.N (Nat.mul 6 C.q)) ai cc elems then some s' else none
   | 4 =>
    let elems:=(eFwd.map fun (m3,qv)=>zU C 0 m3 qv)++(oFwd.map fun (m3,qv,_)=>zU C 1 m3 qv)
    if qN (Nat.mul 6 C.q) (Nat.div C.N (Nat.mul 6 C.q)) ai cc elems then some s' else none
   | 5 =>
    let comps:=jF eFwd oFwd
    let ci:=Nat.div ai 6
    let idx:=Nat.mod ai 6
    let comp:=zde ci comps
    let elems:=comp.map fun nd=>zfi nd.par nd.m3
    if qn 6 (Nat.div (Nat.div C.N C.r) 6) idx cc elems then some s' else none
   | 6 =>
    let comps:=jF eFwd oFwd
    let ci:=Nat.div ai 6
    let idx:=Nat.mod ai 6
    let comp:=zde ci comps
    let elems:=comp.map fun nd=>zU C nd.par nd.m3 nd.qv
    if qn (Nat.mul 6 C.q) (Nat.div (Nat.div C.N C.r) (Nat.mul 6 C.q)) idx cc elems then some s' else none
   | 7 =>
    let comps:=jF eFwd oFwd
    zgr C comps [] false false ⟨0,0,0⟩ 0 s'
   | _=>none
def zgu (C:qa) (oBlksLen:W ℕ) (firstOB e0Len:ℕ) (checkM0:Bool)
 (stabE:W (ℕ×ℕ)) (eFwd:W (ℕ×ℕ)) :
 W ℕ -> W (ℕ×ℕ×qd)->Bool->jj->Option jj
 | [],oList,seenNz,s =>
  if !seenNz then some s
  else match zd2 oList [] with | oFwd=>zec C oBlksLen stabE eFwd oFwd s
 | m3::rest,oList,seenNz,s =>
  let lo:=match oList with | (pm,pq,_)::_=>if Nat.beq pm m3 then pq else 0 | []=>0
  let vals :=
   if !seenNz then (if Nat.beq lo 0 then [0,1] else if Nat.beq lo 1 then [1] else [])
   else zcz C.q lo
  let step (s0:jj):Option jj :=
   jy (fun a st =>
    match zal m3 a eFwd 0 0,za8 m3 a oList 0 0 with
    | .mk ceq ce3q,.mk coq0 co3q0 =>
     if !qA C.cp.ch2 C.cp.cf2 ceq (Nat.add coq0 1) then some st
     else if !qA C.cp.ch3 C.cp.cf3 ce3q (Nat.add co3q0 1) then some st
     else
      z4 (zx m3 a eFwd) fun om =>
       let oList':=(m3,a,om)::oList
       if !zaj C m3 a eFwd oList' om then some st
       else za6 (seenNz||!Nat.beq a 0) fun nz' =>
        zgu C oBlksLen firstOB e0Len checkM0 stabE eFwd rest oList' nz' st
   ) vals s0
  if Nat.beq oList.length firstOB&&blt 0 firstOB then
   zt (za9 (zck oList) []) fun b0 =>
   if !zK C.q b0 stabE then some s
   else if checkM0 then
    match zdq s with
    | none=>none
    | some (w,s') =>
     if Nat.beq w 0 then step s'
     else if zbm C e0Len eFwd b0 w then some s' else none
   else step s
  else step s
def zgv (C:qa) (eBlks oBlksLen oItems:W ℕ) (firstOB e0Len:ℕ) (checkM0:Bool) :
 W ℕ -> W (ℕ×ℕ)->Bool->jj->Option jj
 | [],eList,seenNz,s =>
  let eFwd:=eList.reverse
  let eBlksL:=qm eBlks (eFwd.map Prod.snd)
  match zbh C.q eBlksL with
  | none=>some s
  | some stabE=>zgu C oBlksLen firstOB e0Len checkM0 stabE eFwd oItems [] seenNz s
 | m3::rest,eList,seenNz,s =>
  let lo:=match eList with | (pm,pq)::_=>if Nat.beq pm m3 then pq else 0 | []=>0
  let vals :=
   if eList.isEmpty then [0]
   else if !seenNz then (if Nat.beq lo 0 then [0,1] else if Nat.beq lo 1 then [1] else [])
   else zcz C.q lo
  jy (fun a st =>
   match zal m3 a eList 0 0 with
   | .mk ceq ce3q =>
    if !ble (Nat.add ceq 1) C.cp.ch2 then some st
    else if !ble (Nat.add ce3q 1) C.cp.ch3 then some st
    else za6 (seenNz||!Nat.beq a 0) fun nz' =>
     zgv C eBlks oBlksLen oItems firstOB e0Len checkM0 rest ((m3,a)::eList) nz' st
  ) vals s
def zd (v:ℕ):ℕ -> W ℕ
 | 0=>[]
 | n+1=>v::zd v n
structure zf2 where
 e0:ℕ
 o0:ℕ
 e1:ℕ
 o1:ℕ
 e2:ℕ
 o2:ℕ
def qS (C:qa) (p:zf2) (s:jj):Option jj :=
 match zdq s with
 | none=>none
 | some (w,s') =>
  za (Nat.mod w 4) fun tag =>
  za (Nat.div w 4) fun q1 =>
  za (Nat.mod q1 12) fun ai =>
  za (Nat.div q1 12) fun cc =>
  match tag with
  | 0 =>
   let elems:=zd 0 p.e0++zd 3 p.o0++zd 4 p.e1++zd 1 p.o1++zd 2 p.e2++zd 5 p.o2
   if zz 6 (Nat.div C.N 6) ai cc elems then some s' else none
  | 1 =>
   let elems:=zd 0 p.e0++zd 3 p.o0++zd 4 p.e1++zd 1 p.o1++zd 2 p.e2++zd 5 p.o2
   if qN 6 (Nat.div C.N 6) ai cc elems then some s' else none
  | 2 =>
   let om3:=zd 0 p.o0++zd 1 p.o1++zd 2 p.o2
   if qn 3 (Nat.div (Nat.div C.N 2) 3) ai cc om3 then some s' else none
  | 3 =>
   let eItems:=zd 0 p.e0++zd 1 p.e1++zd 2 p.e2
   let useO0:=Nat.beq C.q 7&&ble 7 (Nat.add p.e0 p.o0)&&ble 4 p.o0
   let oItems :=
    if useO0 then zd 0 p.o0++zd 1 p.o1++zd 2 p.o2
    else zd 2 p.o2++zd 1 p.o1++zd 0 p.o0
   let oBlksLen:=if useO0 then [p.o0,p.o1,p.o2] else [p.o2,p.o1,p.o0]
   let firstOB:=if useO0 then p.o0 else if blt 0 p.o2 then p.o2 else if blt 0 p.o1 then p.o1 else p.o0
   zgv C [p.e0,p.e1,p.e2] oBlksLen oItems firstOB p.e0 useO0 eItems [] false s'
  | _=>none
def zcl:ℕ -> W ℕ
 | 0=>[]
 | n+1=>zcl n++[n]
def jC (C:qa):W zf2 :=
 let cap6:=C.cp.ch1
 ([0,1,2,3,4]).flatMap fun e0 =>
  (zcl (e0+1)).flatMap fun e1 =>
   (zcl (e1+1)).flatMap fun e2 =>
    let se:=e0+e1+e2
    if ble 2 se&&ble se 4 then
     (zcl (cap6+1)).flatMap fun o0 =>
      let o1max:=if e0==e1 then min o0 cap6 else cap6
      (zcl (o1max+1)).flatMap fun o1 =>
       if ble (se+o0+o1) 9 then
        let o2:=9 - se - o0 - o1
        if ble o2 cap6&&!(e1==e2&&blt o1 o2) &&
         qA C.cp.ch1 C.cp.cf1 e0 o0 &&
         qA C.cp.ch1 C.cp.cf1 e1 o1 &&
         qA C.cp.ch1 C.cp.cf1 e2 o2 then
         let nz:=(if e0+o0>0 then 1 else 0)+(if e1+o1>0 then 1 else 0)+(if e2+o2>0 then 1 else 0)
         if ble 2 nz then [⟨e0,o0,e1,o1,e2,o2⟩] else []
        else []
       else []
    else []
def checkModulus (C:qa) (ws:W ℕ):Bool :=
 match jy (qS C) (jC C) (zcy ws) with
 | some s=>Nat.beq s.cur 0&&s.rest.isEmpty
 | none=>false
def zf3 (C:qa) (lo cnt:ℕ) (ws:W ℕ):Bool :=
 match jy (qS C) (((jC C).drop lo).take cnt) (zcy ws) with
 | some s=>Nat.beq s.cur 0&&s.rest.isEmpty
 | none=>false
lemma zdf {C:qa} (m3 a:ℕ) :
 ∀ (L:W (K C.N)) (cq c3q:ℕ),L.Nodup ->
  zal m3 a (L.map fun x=>(x.val%3,x.val%C.q)) cq c3q =
   .mk (cq+#(L.toFinset.filter fun x=>x.val%C.q=a))
    (c3q+#(L.toFinset.filter fun x=>x.val%C.q=a/\x.val%3=m3))
 | [],cq,c3q,_=>by simp [zal]
 | x::rest,cq,c3q,hnd=>by
  classical
  rcases yP.1 hnd with ⟨hx,hr⟩;have ih:=zdf m3 a rest
  have hcf:∀ (p:K C.N->Prop) [DecidablePred p],
   #(insert x (rest.toFinset.filter p))=#(rest.toFinset.filter p)+1:=fun p _ =>
   ym (fun h=>hx (yc.1 (ya.1 h).1))
  simp only [yG,zal,yO]
  by_cases hq:x.val%C.q=a
  . by_cases hm:x.val%3=m3
    . simp only [hq,hm,show Nat.beq a a=true from jb.2 rfl,show Nat.beq m3 m3=true from jb.2 rfl,yk,yv,and_self,hcf];rw [ih _ _ hr];simp only [Nat.succ_eq_add_one];congr 1 <;> omega
    . have hmn:Nat.beq (x.val%3) m3=false:=by cases hb:Nat.beq (x.val%3) m3 with | false=>rfl | true=>exact (hm (jb.1 hb)).elim
      simp only [hq,hmn,show Nat.beq a a=true from jb.2 rfl,yk,yg,yj,
       yv,hm,and_false,hcf]
      rw [ih _ _ hr];simp only [Nat.succ_eq_add_one];congr 1;omega
  . have hqn:Nat.beq (x.val%C.q) a=false:=by cases hb:Nat.beq (x.val%C.q) a with | false=>rfl | true=>exact (hq (jb.1 hb)).elim
    simp only [hqn,yg,yj,yv,hq,false_and];exact ih cq c3q hr
lemma ze3 {C:qa} (omOf:K C.N->qd) (m3 a:ℕ) :
 ∀ (L:W (K C.N)) (cq c3q:ℕ),L.Nodup ->
  za8 m3 a (L.map fun y=>(y.val%3,y.val%C.q,omOf y)) cq c3q =
   .mk (cq+#(L.toFinset.filter fun y=>y.val%C.q=a))
    (c3q+#(L.toFinset.filter fun y=>y.val%C.q=a/\y.val%3=m3))
 | [],cq,c3q,_=>by simp [za8]
 | y::rest,cq,c3q,hnd=>by
  classical
  rcases yP.1 hnd with ⟨hy,hr⟩;have ih:=ze3 omOf m3 a rest
  have hcf:∀ (p:K C.N->Prop) [DecidablePred p],
   #(insert y (rest.toFinset.filter p))=#(rest.toFinset.filter p)+1:=fun p _ =>
   ym (fun h=>hy (yc.1 (ya.1 h).1))
  simp only [yG,za8,yO]
  by_cases hq:y.val%C.q=a
  . by_cases hm:y.val%3=m3
    . simp only [hq,hm,show Nat.beq a a=true from jb.2 rfl,show Nat.beq m3 m3=true from jb.2 rfl,yk,yv,and_self,hcf];rw [ih _ _ hr];simp only [Nat.succ_eq_add_one];congr 1 <;> omega
    . have hmn:Nat.beq (y.val%3) m3=false:=by cases hb:Nat.beq (y.val%3) m3 with | false=>rfl | true=>exact (hm (jb.1 hb)).elim
      simp only [hq,hmn,show Nat.beq a a=true from jb.2 rfl,yk,yg,yj,
       yv,hm,and_false,hcf]
      rw [ih _ _ hr];simp only [Nat.succ_eq_add_one];congr 1;omega
  . have hqn:Nat.beq (y.val%C.q) a=false:=by cases hb:Nat.beq (y.val%C.q) a with | false=>rfl | true=>exact (hq (jb.1 hb)).elim
    simp only [hqn,yg,yj,yv,hq,false_and];exact ih cq c3q hr
lemma zf4:∀ (L acc:W (ℕ×ℕ×qd)),zd2 L acc=L.reverse++acc
 | [],acc=>by simp [zd2]
 | x::xs,acc=>by simp [zd2,zf4 xs (x::acc),reverse_cons,append_assoc]
lemma ze4:∀ (L:W (ℕ×ℕ×qd)),zck L=L.map fun (_,qv,_)=>qv
 | []=>rfl
 | (_,_,_)::rest=>by simp [zck,ze4 rest]
lemma ze5:∀ (L acc:W ℕ),za9 L acc=L.reverse++acc
 | [],acc=>by simp [za9]
 | x::xs,acc=>by simp [za9,ze5 xs (x::acc),reverse_cons,append_assoc]
lemma zd3 {C:qa} (hvc:ja C=true) :
 ∀ (n:ℕ) (L:W (K C.N)),(∀ x∈L,x.val%2=0) ->
  zas C n (L.map fun x=>(x.val%3,x.val%C.q)) =
   (L.take n).map fun x=>x.val%(2*C.q)
 | 0,_,_=>rfl
 | _+1,[],_=>rfl
 | n+1,x::xs,hev=>by
  simp only [yG,List.take_succ_cons,zas];have hx0:x.val%2=0:=hev x (by simp);rw [← hx0,zea hvc x.val,zd3 hvc n xs (fun z hz=>hev z (yh x hz))]
lemma zek {C:qa} (hvc:ja C=true) :
 ∀ (L:W (K C.N)),(∀ y∈L,y.val%2=1) ->
  zbl C (L.map fun y=>y.val%C.q) =
   L.map fun y=>y.val%(2*C.q)
 | [],_=>rfl
 | y::ys,hodd=>by
  simp only [yG,zbl];have hy1:y.val%2=1:=hodd y (by simp);rw [← hy1,zea hvc y.val,zek hvc ys (fun z hz=>hodd z (yh y hz))]
lemma ze6 {C:qa} (h5:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (eZ:W (K C.N)) (h0:ℕ) (h2:W (K C.N))
 (h10:eZ.Nodup) (h9:h2.Nodup)
 (heA:∀ x∈eZ,x∈A) (h11:∀ y∈h2,y∈A)
 (h3:∀ x∈eZ,x.val%2=0) (h4:∀ y∈h2,y.val%2=1)
 (he0_le:h0≤ eZ.length) (h7:7≤ h0+h2.length)
 (h6:∀ x∈eZ.take h0,x.val%3=0) (h8:∀ y∈h2,y.val%3=0)
 (w:ℕ)
 (h1:zbm C h0 (eZ.map fun x=>(x.val%3,x.val%C.q)) (h2.map fun y=>y.val%C.q) w=true) :
 False:=by
 unfold zbm at h1;simp only [zg] at h1;have he:=qc h5;let _:NeZero C.N:=⟨by omega⟩;have h21:=he.2.2.2.2.2.1;have h22:=he.2.2.2.2.2.2.1
 have hqpos:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have hcp:=jh h5
 have h14:Coprime (2*C.q) 3:=by
  have hq3:Coprime C.q 3:=(Coprime.coprime_dvd_left (by decide:3∣6) hcp.1).symm;exact Coprime.mul_left (by decide) hq3
 have h19:2*C.q*3∣C.N:=dvd_trans ⟨C.r,by ring⟩ (h21▸h22)
 have h15:C.N / (2*C.q*3)≤ C.N / (6*C.q):=by
  have:2*C.q*3=6*C.q:=by ring
  rw [this]
 let L:=eZ.take h0++h2
 have h16:L.Nodup:=nodup_append.2 ⟨h10.take,h9,fun x hx y hy heq=>by
  subst heq;have:=h3 x (List.mem_of_mem_take hx);have:=h4 x hy;omega⟩
 have h12:L.toFinset⊆A:=fun z hz=>by
  rcases yr.1 (yc.1 hz) with h | h
  . exact heA z (List.mem_of_mem_take h)
  . exact h11 z h
 have h20:∀ z∈L.toFinset,z.val%3=0:=fun z hz=>by
  rcases yr.1 (yc.1 hz) with h | h
  . exact h6 z h
  . exact h8 z h
 have h18:7≤ #L.toFinset:=by
  rw [List.toFinset_card_of_nodup h16];simp only [L,length_append,List.length_take];omega
 have h13:#L.toFinset≤ 9:=(yC h12).trans (le_of_eq hg.hcard);have hLv:IsValidMod L.toFinset:=jo hg.hv h12;have h17:Set.InjOn (fun x=>2*x) (L.toFinset:Set (K C.N)):=hg.hinj2.mono (coe_subset.2 h12)
 have hel:zas C h0 (eZ.map fun x=>(x.val%3,x.val%C.q)) ++
  zbl C (h2.map fun y=>y.val%C.q)=L.map fun z=>z.val%(2*C.q):=by
  rw [zd3 h5 h0 eZ h3,zek h5 h2 h4,← yR]
 rw [hel] at h1
 by_cases hd1:Nat.beq (Nat.mod (Nat.sub w 1) 2) 0=true
 . rw [yp hd1] at h1
   exact zp he.1 (by omega) (by decide:0< 3) h14 h19 h15
    hLv h17 h13 h20 L h16 rfl h1
 . rw [yq hd1] at h1
   exact zaf he.1 (by omega) (by decide:0< 3) h14 h19 h15
    hLv h17 h18 h13 h20 L h16 rfl h1
lemma zf5 (h0:Bool) {C:qa} (h1:ja C=true) (X:J (K C.N)) :
 (∀ b∈eBlksOf C X,∀ x∈b,x< 8)/\(∀ b∈oBlksOf h0 C X,∀ x∈b,x< 8):=by
 have he:=qc h1
 have hq8:C.q< 8:=by rcases he.2.1 with h | h <;> omega
 have h3:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h2:∀ par m3,∀ x∈blkListOf C par m3 X,x< 8:=fun par m3 x hx=>by
  unfold blkListOf at hx;rcases yI.1 ((jn _).subset hx) with ⟨z,_,rfl⟩
  have:=mod_lt z.val h3;omega
 constructor
 . intro b hb;unfold eBlksOf at hb;have hb':=mem_of_mem_filter hb;simp only [yH,not_mem_nil,or_false] at hb';rcases hb' with rfl | rfl | rfl <;> exact h2 _ _
 . intro b hb;unfold oBlksOf at hb;have hb':=mem_of_mem_filter hb
   cases h0 <;> simp only [yk,yg,yj,yH,not_mem_nil,or_false] at hb' <;>
    rcases hb' with rfl | rfl | rfl <;> exact h2 _ _
lemma jO (h0:Bool) {C:qa} (h1:ja C=true)
 (A:J (K C.N)) {u t:ℕ} (hu:u∈qp C.q)
 (h2:je C.q u t (eBlksOf C A) = .lt \/
  (je C.q u t (eBlksOf C A) = .eq/\je C.q u t (oBlksOf h0 C A) = .lt)) :
 jd (sigQOf h0 C (A.image (jg C u t)))< jd (sigQOf h0 C A):=by
 have he:=qc h1
 have hq8:C.q< 8:=by rcases he.2.1 with h | h <;> omega
 have hq0:0< C.q:=by rcases he.2.1 with h | h <;> omega
 have h4:=(qF he.2.1 u).1 hu;have h3:=zf5 h0 h1 A;have h9:=zf5 h0 h1 (A.image (jg C u t));have h6:=zfz (t:=t) h1 h4.1 h4.2 A;have h7:=zf0 h0 (t:=t) h1 h4.1 h4.2 A;have h8:=zb2 C.q u t hq8 hq0 (eBlksOf C A) h3.1;have h11:=zb2 C.q u t hq8 hq0 (oBlksOf h0 C A) h3.2
 have h5:(oBlksOf h0 C (A.image (jg C u t))).flatten.length=(oBlksOf h0 C A).flatten.length:=by
  rw [h7];generalize oBlksOf h0 C A=L;induction L with
  | nil=>rfl
  | cons b bs ih=>simp [zbi,ih]
 have hbO1:jd (oBlksOf h0 C A).flatten< 8 ^ (oBlksOf h0 C A).flatten.length :=
  jS _ fun x hx=>by rcases mem_flatten.1 hx with ⟨b,hb,hxb⟩;exact h3.2 b hb x hxb
 have hbO2:jd (oBlksOf h0 C (A.image (jg C u t))).flatten< 8 ^ (oBlksOf h0 C A).flatten.length:=by
  rw [← h5]
  exact jS _ fun x hx=>by rcases mem_flatten.1 hx with ⟨b,hb,hxb⟩;exact h9.2 b hb x hxb
 unfold sigQOf;rw [q7,q7,h5];rcases h2 with hltE | ⟨heqE,hltO⟩
 . have hE:jd (eBlksOf C (A.image (jg C u t))).flatten< jd (eBlksOf C A).flatten:=by
    rw [h6];exact h8.1.1 hltE
   have h10:(jd (eBlksOf C (A.image (jg C u t))).flatten+1)*8 ^ (oBlksOf h0 C A).flatten.length ≤
    jd (eBlksOf C A).flatten*8 ^ (oBlksOf h0 C A).flatten.length :=
    mul_le_mul_right _ (by omega)
   rw [Nat.add_mul,one_mul] at h10;omega
 . have hE:jd (eBlksOf C (A.image (jg C u t))).flatten=jd (eBlksOf C A).flatten:=by
    rw [h6];exact h8.2.1 heqE
   have hO:jd (oBlksOf h0 C (A.image (jg C u t))).flatten< jd (oBlksOf h0 C A).flatten:=by
    rw [h7];exact h11.1.1 hltO
   rw [hE];omega
lemma zfn (h5:Bool) {C:qa} (h1:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (h14:∀ u∈qp C.q,∀ t< C.q,
  jd (sigQOf h5 C A)≤ jd (sigQOf h5 C (A.image (jg C u t))))
 (eZ oZ:W (K C.N)) (h10:eZ.Nodup) (h11:oZ.Nodup)
 (h6:2≤ eZ.length) (h7:eZ.length≤ 4)
 (h2:∀ x∈eZ,x.val%2=0) (h4:∀ y∈oZ,y.val%2=1)
 (h3:(eZ++oZ).toFinset=A)
 (h9:W ℕ) (h12:qm h9 (oZ.map fun y=>y.val%C.q)=oBlksOf h5 C A)
 (h8:W (ℕ×ℕ))
 (h13:∀ p∈h8,p.1∈qp C.q/\p.2< C.q/\je C.q p.1 p.2 (eBlksOf C A) = .eq)
 {s s':jj} :
 let eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q))
 let oFwd:=oZ.map (fun y=>(y.val%3,y.val%C.q,zx (y.val%3) (y.val%C.q) eFwd))
 zec C h9 h8 eFwd oFwd s=some s'->False:=by
 dsimp only;intro hchk;set eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q));set h32:=fun y:K C.N=>zx (y.val%3) (y.val%C.q) eFwd;set oFwd:=oZ.map (fun y=>(y.val%3,y.val%C.q,h32 y));unfold zec at hchk;simp only [zc4] at hchk
 have h28:zck oFwd=oZ.map fun y=>y.val%C.q:=by
  rw [ze4];simp only [oFwd,List.map_map];rfl
 rw [h28,h12] at hchk
 have h23:qY C.q (oBlksOf h5 C A) h8=true:=by
  cases hc:qY C.q (oBlksOf h5 C A) h8 with
  | true=>rfl
  | false =>
   rcases za0 hc with ⟨⟨u,t⟩,hp,hltO⟩;rcases h13 (u,t) hp with ⟨hu,ht,heqE⟩;dsimp only at hu ht heqE hltO;have hlt:=jO h5 h1 A hu (inr ⟨heqE,hltO⟩)
   have:=h14 u hu t ht;omega
 have h29:zch eFwd.length oFwd=false :=
  zdh h1 hg eZ oZ h6 h7 h2 h4 h3
 rw [h23,h29] at hchk;simp only [Bool.not_true,yg,yj] at hchk
 cases hpop:zdq s with
 | none=>rw [hpop] at hchk;cases hchk
 | some p =>
  rcases p with ⟨w,s1⟩;rw [hpop] at hchk;simp only [zg] at hchk;have he:=qc h1;let _:NeZero C.N:=⟨by omega⟩;have h17:=he.2.2.2.2.2.1;have h18:=he.2.2.2.2.2.2.1
  have h30:0< C.q:=by rcases he.2.1 with h | h <;> omega
  have h24:0< C.r:=by rcases he.2.2.1 with h | h | h <;> omega
  have hcp:=jh h1;have hqd:C.q∣C.N:=((yn C.q 6).trans (yo _ C.r)).trans (h17▸h18);have h33:2*C.q∣C.N:=dvd_trans ⟨3*C.r,by ring⟩ (h17▸h18);have h34:3*C.q∣C.N:=dvd_trans ⟨2*C.r,by ring⟩ (h17▸h18);have h25:6*C.q∣C.N:=(yo (6*C.q) C.r).trans (h17▸h18)
  have h19:(eZ++oZ).Nodup:=nodup_append.2 ⟨h10,h11,fun x hx y hy heq=>by
   subst heq;have:=h2 x hx;have:=h4 x hy;omega⟩
  have h26:∀ (k:ℕ) (L:W (W (K C.N))),
   zde k (L.map (List.map (qb C)))=[] \/
   ∃ c∈L,zde k (L.map (List.map (qb C)))=c.map (qb C):=by
   intro k;induction k with
   | zero=>intro L;cases L with | nil=>exact inl rfl | cons c cs=>exact inr ⟨c,by simp,rfl⟩
   | succ k ih=>intro L;cases L with
    | nil=>exact inl rfl
    | cons c cs =>
     rcases ih cs with h0 | ⟨c',hc',heq⟩
     . exact inl h0
     . exact inr ⟨c',yh c hc',heq⟩
  have h15:∀ {b:Bool},(if b=true then some s1 else none)=some s'->b=true:=fun {b} h=>by
   cases b with | true=>rfl | false=>simp at h
  have h31:Nat.mod w 8=0\/Nat.mod w 8=1\/Nat.mod w 8=2\/Nat.mod w 8=3 \/
   Nat.mod w 8=4\/Nat.mod w 8=5\/Nat.mod w 8=6\/Nat.mod w 8=7:=by
   change w%8=0\/w%8=1\/w%8=2\/w%8=3\/w%8=4\/w%8=5\/w%8=6\/w%8=7;omega
  rcases h31 with ht | ht | ht | ht | ht | ht | ht | ht
  . rw [ht] at hchk;have hok:=h15 hchk
    have hel:eFwd.map Prod.snd++oZ.map (fun y=>y.val%C.q)=(eZ++oZ).map fun x=>x.val%C.q:=by
     simp only [eFwd,yR,List.map_map];rfl
    rw [hel] at hok;exact ju he.1 h30 hqd (le_refl _) hg.hv hg.hinj2 hg.hcard (eZ++oZ) h19 h3 hok
  . rw [ht] at hchk;have hok:=h15 hchk
    have hel:(eFwd.map fun (_,qv)=>zd8 C 0 qv)++(oFwd.map fun (_,qv,_)=>zd8 C 1 qv) =
     (eZ++oZ).map fun x=>x.val%(2*C.q):=by
     simp only [eFwd,oFwd,yR,List.map_map];congr 1
     . refine yT fun x hx => ?_;dsimp only [Function.comp_def];rw [← h2 x hx];exact zea h1 x.val
     . refine yT fun y hy => ?_;dsimp only [Function.comp_def];rw [← h4 y hy];exact zea h1 y.val
    rw [hel] at hok;exact ju he.1 (by omega) h33 (le_refl _) hg.hv hg.hinj2 hg.hcard (eZ++oZ) h19 h3 hok
  . rw [ht] at hchk;have hok:=h15 hchk
    have hel:(eFwd.map fun (m3,qv)=>zft C m3 qv)++(oFwd.map fun (m3,qv,_)=>zft C m3 qv) =
     (eZ++oZ).map fun x=>x.val%(3*C.q):=by
     simp only [eFwd,oFwd,yR,List.map_map];congr 1
     . refine yT fun x _=>zgo h1 x.val
     . refine yT fun y _=>zgo h1 y.val
    rw [hel] at hok;exact ju he.1 (by omega) h34 (le_refl _) hg.hv hg.hinj2 hg.hcard (eZ++oZ) h19 h3 hok
  . rw [ht] at hchk;have hok:=h15 hchk
    have hel:(eFwd.map fun (m3,qv)=>zU C 0 m3 qv)++(oFwd.map fun (m3,qv,_)=>zU C 1 m3 qv) =
     (eZ++oZ).map fun x=>x.val%(6*C.q):=by
     simp only [eFwd,oFwd,yR,List.map_map];congr 1
     . refine yT fun x hx => ?_;dsimp only [Function.comp_def];rw [← h2 x hx];exact zaz h1 x.val
     . refine yT fun y hy => ?_;dsimp only [Function.comp_def];rw [← h4 y hy];exact zaz h1 y.val
    rw [hel] at hok;exact ju he.1 (by omega) h25 (le_refl _) hg.hv hg.hinj2 hg.hcard (eZ++oZ) h19 h3 hok
  . rw [ht] at hchk;have hok:=h15 hchk
    have hel:(eFwd.map fun (m3,qv)=>zU C 0 m3 qv)++(oFwd.map fun (m3,qv,_)=>zU C 1 m3 qv) =
     (eZ++oZ).map fun x=>x.val%(6*C.q):=by
     simp only [eFwd,oFwd,yR,List.map_map];congr 1
     . refine yT fun x hx => ?_;dsimp only [Function.comp_def];rw [← h2 x hx];exact zaz h1 x.val
     . refine yT fun y hy => ?_;dsimp only [Function.comp_def];rw [← h4 y hy];exact zaz h1 y.val
    rw [hel] at hok;exact zag he.1 (by omega) h25 (le_refl _) hg.hv hg.hinj2 hg.hcard (eZ++oZ) h19 h3 hok
  . rw [ht] at hchk;have hok:=h15 hchk;have h21:=qT h1 hg eZ oZ h10 h11 h6 h7 h2 h4 h3;set h20:=jU (C:=C) eZ oZ;rcases h21 with ⟨hmapC,hokC,_,_⟩;rw [← hmapC] at hok;rcases h26 (Nat.div (Nat.mod (Nat.div w 8) 12) 6) h20 with hnil | ⟨c,hc,hceq⟩
    . rw [hnil] at hok;simp [qn,zg,qr] at hok
    . rw [hceq] at hok;rcases hokC c hc with ⟨_,hc_nd,hc_A,rv,hc_rv⟩
      have hel:(c.map (qb C)).map (fun nd=>zfi nd.par nd.m3)=c.map fun x=>x.val%6:=by
       rw [List.map_map];refine yT fun x _=>ze8 x.val
      rw [hel] at hok;have h16:c.toFinset⊆A:=fun x hx=>hc_A x (yc.1 hx);have h35:6*C.r∣C.N:=dvd_trans ⟨C.q,by ring⟩ (h17▸h18);have h27:Coprime 6 C.r:=Coprime.coprime_dvd_left (yo 6 C.q) hcp.2.1
      have h22:C.N / (6*C.r)≤ C.N / C.r / 6:=by rw [div_div_eq_div_mul,mul_comm]
      exact zp he.1 (by decide) h24 h27 h35 h22
       (jo hg.hv h16) (hg.hinj2.mono (coe_subset.2 h16))
       (le_trans (yC h16) (le_of_eq hg.hcard))
       (fun x hx=>hc_rv x (yc.1 hx)) c hc_nd rfl hok
  . rw [ht] at hchk;have hok:=h15 hchk;have h21:=qT h1 hg eZ oZ h10 h11 h6 h7 h2 h4 h3;set h20:=jU (C:=C) eZ oZ;rcases h21 with ⟨hmapC,hokC,_,_⟩;rw [← hmapC] at hok;rcases h26 (Nat.div (Nat.mod (Nat.div w 8) 12) 6) h20 with hnil | ⟨c,hc,hceq⟩
    . rw [hnil] at hok;simp [qn,zg,qr] at hok
    . rw [hceq] at hok;rcases hokC c hc with ⟨_,hc_nd,hc_A,rv,hc_rv⟩
      have hel:(c.map (qb C)).map (fun nd=>zU C nd.par nd.m3 nd.qv)=c.map fun x=>x.val%(6*C.q):=by
       rw [List.map_map];refine yT fun x _=>zaz h1 x.val
      rw [hel] at hok;have h16:c.toFinset⊆A:=fun x hx=>hc_A x (yc.1 hx)
      have h22:C.N / (6*C.q*C.r)≤ C.N / C.r / (6*C.q):=by
       rw [div_div_eq_div_mul,mul_comm]
      exact zp he.1 (by omega) h24 hcp.2.1 (h17▸h18) h22
       (jo hg.hv h16) (hg.hinj2.mono (coe_subset.2 h16))
       (le_trans (yC h16) (le_of_eq hg.hcard))
       (fun x hx=>hc_rv x (yc.1 hx)) c hc_nd rfl hok
  . rw [ht] at hchk;have h21:=qT h1 hg eZ oZ h10 h11 h6 h7 h2 h4 h3;set h20:=jU (C:=C) eZ oZ;rcases h21 with ⟨hmapC,hokC,hndC,hfinC⟩;rw [← hmapC] at hchk;exact zg0 h1 hg h20 hokC hndC hfinC hchk
def zr (C:qa):W (K C.N)->Prop
 | []=>True
 | [_]=>True
 | x::y::rest=>(x.val%3=y.val%3->x.val%C.q≤ y.val%C.q)/\zr C (y::rest)
def z0 (C:qa):W (K C.N)->Prop
 | []=>False
 | x::rest=>(x.val%C.q=0/\z0 C rest)\/x.val%C.q=1
lemma zgd (h6:Bool) {C:qa} (hvc:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (h15:∀ u∈qp C.q,∀ t< C.q,
  jd (sigQOf h6 C A)≤ jd (sigQOf h6 C (A.image (jg C u t))))
 (eZ:W (K C.N)) (h11:eZ.Nodup) (h12:2≤ eZ.length) (h13:eZ.length≤ 4)
 (h8:∀ x∈eZ,x.val%2=0)
 (h5:W ℕ) (firstOB e0Len:ℕ) (h9:Bool) (h10:W (ℕ×ℕ))
 (h14:∀ p∈h10,p.1∈qp C.q/\p.2< C.q/\je C.q p.1 p.2 (eBlksOf C A) = .eq) :
 ∀ (remO doneO:W (K C.N)) (h4:Bool) (s s':jj),
  let oZ:=doneO.reverse++remO
  oZ.Nodup->(∀ y∈oZ,y.val%2=1)->(eZ++oZ).toFinset=A ->
  qm h5 (oZ.map fun y=>y.val%C.q)=oBlksOf h6 C A ->
  (0< firstOB->∃ restBlks,oBlksOf h6 C A=(oZ.take firstOB).map (fun y=>y.val%C.q)::restBlks) ->
  (h9=true->e0Len≤ eZ.length/\7≤ e0Len+firstOB /\
   (∀ x∈eZ.take e0Len,x.val%3=0)/\(∀ y∈oZ.take firstOB,y.val%3=0)) ->
  zr C oZ ->
  (h4=false->(∀ x∈eZ++doneO,x.val%C.q=0)/\z0 C remO) ->
  zgu C h5 firstOB e0Len h9 h10 (eZ.map fun x=>(x.val%3,x.val%C.q))
   (remO.map fun y=>y.val%3)
   (doneO.map fun y=>(y.val%3,y.val%C.q,zx (y.val%3) (y.val%C.q) (eZ.map fun x=>(x.val%3,x.val%C.q))))
   h4 s=some s'->False
 | [],doneO,h4,s,s',hoNd,hoOdd,hpart,hoBlks,_,_,_,hnz,hbt=>by
  simp only [append_nil] at hoNd hoOdd hpart hoBlks;simp only [map_nil,zgu] at hbt
  cases hsnz:h4 with
  | false=>exact (hnz hsnz).2
  | true =>
   rw [hsnz] at hbt;simp only [Bool.not_true,yg,yj] at hbt;rw [zf4,append_nil,← List.map_reverse] at hbt
   exact zfn h6 hvc hg h15 eZ doneO.reverse h11 hoNd h12 h13 h8 hoOdd
    hpart h5 hoBlks h10 h14 hbt
 | y::rest,doneO,h4,s,s',hoNd,hoOdd,hpart,hoBlks,hfirstOB,hm0,hnd3,hnz,hbt=>by
  classical
  simp only [yG,zgu] at hbt;set eFwd:=eZ.map (fun x=>(x.val%3,x.val%C.q));set omOf:=fun z:K C.N=>zx (z.val%3) (z.val%C.q) eFwd;have heA:∀ x∈eZ,x∈A:=fun x hx=>hpart▸yc.2 (yV _ hx)
  have hstep_fold:∃ s0,
   jy (fun a st =>
    match zal (y.val%3) a eFwd 0 0,za8 (y.val%3) a (doneO.map fun z=>(z.val%3,z.val%C.q,omOf z)) 0 0 with
    | .mk ceq ce3q,.mk coq0 co3q0 =>
     if !qA C.cp.ch2 C.cp.cf2 ceq (Nat.add coq0 1) then some st
     else if !qA C.cp.ch3 C.cp.cf3 ce3q (Nat.add co3q0 1) then some st
     else
      z4 (zx (y.val%3) a eFwd) fun om =>
       let oList':=(y.val%3,a,om)::doneO.map fun z=>(z.val%3,z.val%C.q,omOf z)
       if !zaj C (y.val%3) a eFwd oList' om then some st
       else za6 (h4||!Nat.beq a 0) fun nz' =>
        zgu C h5 firstOB e0Len h9 h10 eFwd (rest.map fun z=>z.val%3) oList' nz' st)
   (let lo:=match doneO.map fun z=>(z.val%3,z.val%C.q,omOf z) with
    | (pm,pq,_)::_=>if Nat.beq pm (y.val%3) then pq else 0
    | []=>0
    if !h4 then (if Nat.beq lo 0 then [0,1] else if Nat.beq lo 1 then [1] else [])
    else zcz C.q lo) s0=some s':=by
   by_cases hcond:(Nat.beq (doneO.map fun z=>(z.val%3,z.val%C.q,omOf z)).length firstOB&&blt 0 firstOB)=true
   . rw [yp hcond,qr] at hbt;rw [yJ] at hcond
     have h21:doneO.length=firstOB:=by
      rw [yQ] at hcond;exact jb.1 hcond.1
     have h30:0< firstOB:=by rw [blt_eq] at hcond;exact hcond.2
     have h22:(doneO.reverse++y::rest).take firstOB=doneO.reverse:=by
      rw [List.take_append_of_le_length (by simp [h21]),List.take_of_length_le (by simp [h21])]
     have h31:za9 (zck (doneO.map fun z=>(z.val%3,z.val%C.q,omOf z))) [] =
      doneO.reverse.map fun z=>z.val%C.q:=by
      rw [ze5,append_nil,ze4,List.map_map,← List.map_reverse];rfl
     rw [h31] at hbt
     have h32:zK C.q (doneO.reverse.map fun z=>z.val%C.q) h10=true:=by
      cases hc:zK C.q (doneO.reverse.map fun z=>z.val%C.q) h10 with
      | true=>rfl
      | false =>
       rcases qW C.q _ hc with ⟨⟨u,t⟩,hp,hltB0⟩;rcases h14 (u,t) hp with ⟨hu,ht,heqE⟩;rcases hfirstOB h30 with ⟨restBlks,hblks⟩;rw [h22] at hblks
       have h40:je C.q u t (oBlksOf h6 C A) = .lt:=by
        rw [hblks];unfold je;rw [hltB0]
       have hlt:=jO h6 hvc A hu (inr ⟨heqE,h40⟩);exact (Nat.not_lt.2 (h15 u hu t ht) hlt).elim
     rw [h32] at hbt;simp only [Bool.not_true,yg,yj] at hbt
     cases hcm0:h9 with
     | false=>rw [hcm0,yq (by decide)] at hbt;exact ⟨s,hbt⟩
     | true =>
      rw [hcm0,yp rfl] at hbt
      cases hpop:zdq s with
      | none=>rw [hpop] at hbt;cases hbt
      | some p =>
       rcases p with ⟨w,s1⟩;rw [hpop] at hbt;dsimp only at hbt
       by_cases hw0:Nat.beq w 0=true
       . rw [yp hw0] at hbt;exact ⟨s1,hbt⟩
       . rw [yq hw0] at hbt
         cases hce:zbm C e0Len eFwd (doneO.reverse.map fun z=>z.val%C.q) w with
         | false=>rw [hce] at hbt;cases hbt
         | true =>
          exfalso;rcases hm0 hcm0 with ⟨he0le,h7,he0m3,ho0m3⟩;rw [h22] at ho0m3;have h38:doneO.reverse.Nodup:=(nodup_append.1 hoNd).1
          have h41:∀ z∈doneO.reverse,z∈A:=fun z hz =>
           hpart▸yc.2 (yU _ (yV _ hz))
          have h33:∀ z∈doneO.reverse,z.val%2=1:=fun z hz =>
           hoOdd z (yV _ hz)
          exact ze6 hvc hg eZ e0Len doneO.reverse h11 h38 heA h41 h8 h33
           he0le (by simp [h21];exact h7) he0m3 ho0m3 w hce
   . rw [yq hcond] at hbt;exact ⟨s,hbt⟩
  rcases hstep_fold with ⟨s0,hbt⟩;have he:=qc hvc;have hac:=zu hvc;have hcp:=jh hvc;have h24:=he.2.2.2.2.2.1;have h25:=he.2.2.2.2.2.2.1
  have h27:0< C.q:=by rcases he.2.1 with h | h <;> omega
  have h28:C.q%2=1:=by rcases he.2.1 with h | h <;> rw [h]
  have hqd:C.q∣C.N:=((yn C.q 6).trans (yo _ C.r)).trans (h24▸h25);have h42:3*C.q∣C.N:=dvd_trans ⟨2*C.r,by ring⟩ (h24▸h25);have h34:Coprime 3 C.q:=Coprime.coprime_dvd_left (by decide:3∣6) hcp.1;have h35:y.val%C.q< C.q:=mod_lt y.val h27
  have h36:(match doneO.map (fun z=>(z.val%3,z.val%C.q,omOf z)) with
   | (pm,pq,_)::_=>if Nat.beq pm (y.val%3) then pq else 0
   | []=>0)≤ y.val%C.q:=by
   cases hdone:doneO with
   | nil=>simp
   | cons p ps =>
    simp only [yG]
    by_cases hm:Nat.beq (p.val%3) (y.val%3)=true
    . rw [yp hm]
      have h29:∀ (u v:W (K C.N)),zr C (u++v)->zr C v:=by
       intro u;induction u with
       | nil=>intro _ h;exact h
       | cons a us ih =>
        intro v h;apply ih
        cases hus:us++v with
        | nil=>trivial
        | cons b bs=>rw [cons_append,hus] at h;exact h.2
      rw [hdone,reverse_cons,append_assoc,singleton_append] at hnd3;exact (h29 ps.reverse (p::y::rest) hnd3).1 (jb.1 hm)
    . rw [yq hm];exact zero_le _
  set lo:=match doneO.map (fun z=>(z.val%3,z.val%C.q,omOf z)) with
   | (pm,pq,_)::_=>if Nat.beq pm (y.val%3) then pq else 0
   | []=>0
  have h37:y.val%C.q∈(if !h4 then (if Nat.beq lo 0 then [0,1] else if Nat.beq lo 1 then [1] else []) else zcz C.q lo):=by
   cases hsnz:h4 with
   | false =>
    simp only [Bool.not_false,yk];rcases (hnz hsnz).2 with ⟨hy0,_⟩ | hy1
    . have h43:lo=0:=by omega
      simp [h43,hy0]
    . have h44:lo=0\/lo=1:=by omega
      rcases h44 with h0 | h1
      . simp [h0,hy1]
      . simp [h1,hy1]
   | true =>
    simp only [Bool.not_true,yg,yj];exact zgc he.2.1 h36 h35
  rcases zM _ hbt (y.val%C.q) h37 with ⟨st1,st2,hbody⟩
  have h19:(y::doneO).Nodup:=by
   have h1:=(nodup_append.1 hoNd);have h2:=nodup_reverse.1 h1.1;have h3:y∉doneO:=fun hy=>h1.2.2 y (mem_reverse.2 hy) y (by simp) rfl;exact yP.2 ⟨h3,h2⟩
  have h26:doneO.Nodup:=(yP.1 h19).2
  rw [zdf (y.val%3) (y.val%C.q) eZ 0 0 h11,
   ze3 omOf (y.val%3) (y.val%C.q) doneO 0 0 h26] at hbody
  dsimp only at hbody;simp only [zero_add] at hbody
  have h20:∀ z∈y::doneO,z∈A:=fun z hz=>by
   rw [← hpart,yc];rcases yH.1 hz with hzy | hzd
   . rw [hzy];exact yU _ (yU _ (by simp))
   . exact yU _ (yV _ (mem_reverse.2 hzd))
  have h16:∀ z∈y::doneO,z.val%2=1:=fun z hz=>by
   rcases yH.1 hz with hzy | hzd
   . rw [hzy];exact hoOdd y (yU _ (by simp))
   . exact hoOdd z (yV _ (mem_reverse.2 hzd))
  have h18:y∉doneO:=(yP.1 h19).1
  have h45:Nat.add #(doneO.toFinset.filter fun z=>z.val%C.q=y.val%C.q) 1 =
   #((y::doneO).toFinset.filter fun z=>z.val%C.q=y.val%C.q):=by
   change #(doneO.toFinset.filter fun z=>z.val%C.q=y.val%C.q)+1=_
   rw [yO,yv,yp rfl,
    ym (fun h=>h18 (yc.1 (ya.1 h).1))]
  have h39:Nat.add #(doneO.toFinset.filter fun z=>z.val%C.q=y.val%C.q/\z.val%3=y.val%3) 1 =
   #((y::doneO).toFinset.filter fun z=>z.val%C.q=y.val%C.q/\z.val%3=y.val%3):=by
   change #(doneO.toFinset.filter fun z=>z.val%C.q=y.val%C.q/\z.val%3=y.val%3)+1=_
   rw [yO,yv,yp ⟨rfl,rfl⟩,
    ym (fun h=>h18 (yc.1 (ya.1 h).1))]
  rw [h45,h39] at hbody
  have h46:qA C.cp.ch2 C.cp.cf2
   #(eZ.toFinset.filter fun x=>x.val%C.q=y.val%C.q)
   #((y::doneO).toFinset.filter fun z=>z.val%C.q=y.val%C.q)=true :=
   qI hvc hg h27 h28 hqd hg.hncq hac.2.2.2.2.2.1
    (fun x hx=>heA x (yc.1 (ya.1 hx).1))
    (fun z hz=>h20 z (yc.1 (ya.1 hz).1))
    (fun x hx=>h8 x (yc.1 (ya.1 hx).1))
    (fun z hz=>h16 z (yc.1 (ya.1 hz).1))
    (fun x hx z hz=>by
     have hx':x.val%C.q=y.val%C.q:=by rcases yx.1 hx with h | h <;> exact (ya.1 h).2
     have hz':z.val%C.q=y.val%C.q:=by rcases yx.1 hz with h | h <;> exact (ya.1 h).2
     exact hx'.trans hz'.symm)
  have h47:qA C.cp.ch3 C.cp.cf3
   #(eZ.toFinset.filter fun x=>x.val%C.q=y.val%C.q/\x.val%3=y.val%3)
   #((y::doneO).toFinset.filter fun z=>z.val%C.q=y.val%C.q/\z.val%3=y.val%3)=true :=
   qI hvc hg (by omega) (by rw [mul_mod,h28]) h42
    (zS (yn C.q 3) hg.hncq) hac.2.2.2.2.2.2.1
    (fun x hx=>heA x (yc.1 (ya.1 hx).1))
    (fun z hz=>h20 z (yc.1 (ya.1 hz).1))
    (fun x hx=>h8 x (yc.1 (ya.1 hx).1))
    (fun z hz=>h16 z (yc.1 (ya.1 hz).1))
    (fun x hx z hz=>by
     have hx':x.val%C.q=y.val%C.q/\x.val%3=y.val%3:=by rcases yx.1 hx with h | h <;> exact (ya.1 h).2
     have hz':z.val%C.q=y.val%C.q/\z.val%3=y.val%3:=by rcases yx.1 hz with h | h <;> exact (ya.1 h).2
     exact (yW h34).1 ⟨hx'.2.trans hz'.2.symm,hx'.1.trans hz'.1.symm⟩)
  rw [h46,h47] at hbody;simp only [Bool.not_true,yg,yj,zw] at hbody
  have h23:=ze1 hvc hg eZ (y::doneO) h11 h19 h12 h13
   heA h20 h8 h16 y (h20 y (by simp)) (h16 y (by simp))
  change zaj C (y.val%3) (y.val%C.q) eFwd
   ((y::doneO).map fun z=>(z.val%3,z.val%C.q,omOf z)) (omOf y)=true at h23
  rw [yG] at h23;rw [h23] at hbody;simp only [Bool.not_true,yg,yj,zc7] at hbody
  have h17:(y::doneO).reverse++rest=doneO.reverse++y::rest:=by
   simp [reverse_cons,append_assoc]
  refine zgd h6 hvc hg h15 eZ h11 h12 h13 h8 h5 firstOB e0Len h9 h10 h14
   rest (y::doneO) (h4||!Nat.beq (y.val%C.q) 0) st1 st2
   (h17.symm▸hoNd) (h17.symm▸hoOdd) (h17.symm▸hpart) (h17.symm▸hoBlks)
   (h17.symm▸hfirstOB) (h17.symm▸hm0) (h17.symm▸hnd3) ?_ (by simpa only [yG] using hbody)
  intro hfalse
  have hsnz:h4=false:=by cases h4 with | false=>rfl | true=>simp at hfalse
  have hy0:y.val%C.q=0:=by cases h':Nat.beq (y.val%C.q) 0 with | true=>exact jb.1 h' | false=>rw [h'] at hfalse;simp at hfalse
  rcases hnz hsnz with ⟨hprev0,hfnz⟩
  refine ⟨fun z hz => ?_,?_⟩
  . rcases yr.1 hz with hze | hzd
    . exact hprev0 z (yV _ hze)
    . rcases yH.1 hzd with rfl | hzd'
      . exact hy0
      . exact hprev0 z (yU _ hzd')
  . rcases hfnz with ⟨_,hrest⟩ | hy1
    . exact hrest
    . omega
lemma zge (h5:Bool) {C:qa} (h7:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (h10:∀ u∈qp C.q,∀ t< C.q,
  jd (sigQOf h5 C A)≤ jd (sigQOf h5 C (A.image (jg C u t))))
 (oZ:W (K C.N)) (h13:oZ.Nodup) (h11:∀ y∈oZ,y.val%2=1)
 (eBlks oBlksLen:W ℕ) (firstOB e0Len:ℕ) (h6:Bool)
 (h9:qm oBlksLen (oZ.map fun y=>y.val%C.q)=oBlksOf h5 C A)
 (h8:0< firstOB->∃ restBlks,oBlksOf h5 C A=(oZ.take firstOB).map (fun y=>y.val%C.q)::restBlks)
 (h12:zr C oZ) :
 ∀ (remE doneE:W (K C.N)) (h4:Bool) (s s':jj),
  let eZ:=doneE.reverse++remE
  eZ.Nodup->2≤ eZ.length->eZ.length≤ 4 ->
  (∀ x∈eZ,x.val%2=0)->(eZ++oZ).toFinset=A ->
  qm eBlks (eZ.map fun x=>x.val%C.q)=eBlksOf C A ->
  (h6=true->e0Len≤ eZ.length/\7≤ e0Len+firstOB /\
   (∀ x∈eZ.take e0Len,x.val%3=0)/\(∀ y∈oZ.take firstOB,y.val%3=0)) ->
  zr C eZ ->
  (doneE=[]->∀ x rest,remE=x::rest->x.val%C.q=0) ->
  (h4=false->(∀ x∈doneE,x.val%C.q=0)/\z0 C (remE++oZ)) ->
  zgv C eBlks oBlksLen (oZ.map fun y=>y.val%3) firstOB e0Len h6
   (remE.map fun x=>x.val%3)
   (doneE.map fun x=>(x.val%3,x.val%C.q))
   h4 s=some s'->False
 | [],doneE,h4,s,s',heNd,heLen2,heLen4,heEven,hpart,heBlks,hm0,_,_,hnz,hbt=>by
  simp only [append_nil] at heNd heLen2 heLen4 heEven hpart heBlks hm0;simp only [map_nil,zgv] at hbt
  have hmapE:((doneE.map fun x=>(x.val%3,x.val%C.q)).reverse).map Prod.snd =
   doneE.reverse.map fun x=>x.val%C.q:=by
   rw [← List.map_reverse,List.map_map];rfl
  rw [hmapE,heBlks] at hbt;have he:=qc h7
  have h17:0< C.q:=by rcases he.2.1 with h | h <;> omega
  have h18:=zey C.q h17 (eBlksOf C A)
  cases hst:zbh C.q (eBlksOf C A) with
  | none =>
   rw [hst] at h18;rcases h18 with ⟨t,ht,u,hu,hltE⟩;have hlt:=jO h5 h7 A hu (inl hltE)
   have:=h10 u hu t ht;omega
  | some stabE =>
   rw [hst] at h18 hbt;rw [← List.map_reverse] at hbt
   refine zgd h5 h7 hg h10 doneE.reverse heNd heLen2 heLen4 heEven oBlksLen firstOB e0Len h6 stabE h18
    oZ [] h4 s s' h13 h11 hpart h9 h8 hm0 h12 ?_ hbt
   intro hfalse;rcases hnz hfalse with ⟨hd0,hfnz⟩;exact ⟨fun x hx=>hd0 x (mem_reverse.1 (by simpa using hx)),by simpa using hfnz⟩
 | x::rest,doneE,h4,s,s',heNd,heLen2,heLen4,heEven,hpart,heBlks,hm0,hnd3,hhead0,hnz,hbt=>by
  classical
  simp only [yG,zgv] at hbt;have he:=qc h7;have hac:=zu h7;have hcp:=jh h7;have h20:=he.2.2.2.2.2.1;have h21:=he.2.2.2.2.2.2.1
  have h17:0< C.q:=by rcases he.2.1 with h | h <;> omega
  have h27:C.q%2=1:=by rcases he.2.1 with h | h <;> rw [h]
  have hqd:C.q∣C.N:=((yn C.q 6).trans (yo _ C.r)).trans (h20▸h21);have h35:3*C.q∣C.N:=dvd_trans ⟨2*C.r,by ring⟩ (h20▸h21);have h29:Coprime 3 C.q:=Coprime.coprime_dvd_left (by decide:3∣6) hcp.1;have h30:x.val%C.q< C.q:=mod_lt x.val h17
  have h31:(match doneE.map (fun z=>(z.val%3,z.val%C.q)) with
   | (pm,pq)::_=>if Nat.beq pm (x.val%3) then pq else 0
   | []=>0)≤ x.val%C.q:=by
   cases hdone:doneE with
   | nil=>simp
   | cons p ps =>
    simp only [yG]
    by_cases hm:Nat.beq (p.val%3) (x.val%3)=true
    . rw [yp hm]
      have h28:∀ (u v:W (K C.N)),zr C (u++v)->zr C v:=by
       intro u;induction u with
       | nil=>intro _ h;exact h
       | cons a us ih =>
        intro v h;apply ih
        cases hus:us++v with
        | nil=>trivial
        | cons b bs=>rw [cons_append,hus] at h;exact h.2
      rw [hdone,reverse_cons,append_assoc,singleton_append] at hnd3;exact (h28 ps.reverse (p::x::rest) hnd3).1 (jb.1 hm)
    . rw [yq hm];exact zero_le _
  set lo:=match doneE.map (fun z=>(z.val%3,z.val%C.q)) with
   | (pm,pq)::_=>if Nat.beq pm (x.val%3) then pq else 0
   | []=>0
  have h32:x.val%C.q∈(if (doneE.map fun z=>(z.val%3,z.val%C.q)).isEmpty then [0]
   else if !h4 then (if Nat.beq lo 0 then [0,1] else if Nat.beq lo 1 then [1] else [])
   else zcz C.q lo):=by
   by_cases hemp:doneE=[]
   . simp only [hemp,map_nil,List.isEmpty_nil,yk,List.mem_singleton];exact hhead0 hemp x rest rfl
   . have h33:(doneE.map fun z=>(z.val%3,z.val%C.q)).isEmpty=false:=by cases doneE <;> simp_all
     rw [yq (by simp [h33])]
     cases h26:h4 with
     | false =>
      simp only [Bool.not_false,yk];rcases (hnz h26).2 with ⟨hx0,_⟩ | hx1
      . have h36:lo=0:=by omega
        simp [h36,hx0]
      . have h37:lo=0\/lo=1:=by omega
        rcases h37 with h0 | h1
        . simp [h0,hx1]
        . simp [h1,hx1]
     | true =>
      simp only [Bool.not_true,yg,yj];exact zgc he.2.1 h31 h30
  rcases zM _ hbt (x.val%C.q) h32 with ⟨st1,st2,hbody⟩
  have h19:(x::doneE).Nodup:=by
   have h1:=(nodup_append.1 heNd);have h2:=nodup_reverse.1 h1.1;have h3:x∉doneE:=fun hx=>h1.2.2 x (mem_reverse.2 hx) x (by simp) rfl;exact yP.2 ⟨h3,h2⟩
  have h22:doneE.Nodup:=(yP.1 h19).2;rw [zdf (x.val%3) (x.val%C.q) doneE 0 0 h22] at hbody;dsimp only at hbody;simp only [zero_add] at hbody
  have h23:∀ z∈x::doneE,z∈A:=fun z hz=>by
   rw [← hpart,yc];rcases yH.1 hz with hzx | hzd
   . rw [hzx];exact yV _ (yU _ (by simp))
   . exact yV _ (yV _ (mem_reverse.2 hzd))
  have h15:∀ z∈x::doneE,z.val%2=0:=fun z hz=>by
   rcases yH.1 hz with hzx | hzd
   . rw [hzx];exact heEven x (yU _ (by simp))
   . exact heEven z (yV _ (mem_reverse.2 hzd))
  have h16:x∉doneE:=(yP.1 h19).1
  have h38:Nat.add #(doneE.toFinset.filter fun z=>z.val%C.q=x.val%C.q) 1 =
   #((x::doneE).toFinset.filter fun z=>z.val%C.q=x.val%C.q):=by
   change #(doneE.toFinset.filter fun z=>z.val%C.q=x.val%C.q)+1=_
   rw [yO,yv,yp rfl,
    ym (fun h=>h16 (yc.1 (ya.1 h).1))]
  have h34:Nat.add #(doneE.toFinset.filter fun z=>z.val%C.q=x.val%C.q/\z.val%3=x.val%3) 1 =
   #((x::doneE).toFinset.filter fun z=>z.val%C.q=x.val%C.q/\z.val%3=x.val%3):=by
   change #(doneE.toFinset.filter fun z=>z.val%C.q=x.val%C.q/\z.val%3=x.val%3)+1=_
   rw [yO,yv,yp ⟨rfl,rfl⟩,
    ym (fun h=>h16 (yc.1 (ya.1 h).1))]
  rw [h38,h34] at hbody
  have h24:=qI h7 hg h17 h27 hqd hg.hncq hac.2.2.2.2.2.1
   (SE:=(x::doneE).toFinset.filter fun z=>z.val%C.q=x.val%C.q) (SO := ∅)
   (fun z hz=>h23 z (yc.1 (ya.1 hz).1)) (by simp)
   (fun z hz=>h15 z (yc.1 (ya.1 hz).1)) (by simp)
   (fun a ha b hb=>by
    simp only [union_empty,ya] at ha hb;exact ha.2.trans hb.2.symm)
  have h25:=qI h7 hg (by omega) (by rw [mul_mod,h27]) h35
   (zS (yn C.q 3) hg.hncq) hac.2.2.2.2.2.2.1
   (SE:=(x::doneE).toFinset.filter fun z=>z.val%C.q=x.val%C.q/\z.val%3=x.val%3) (SO := ∅)
   (fun z hz=>h23 z (yc.1 (ya.1 hz).1)) (by simp)
   (fun z hz=>h15 z (yc.1 (ya.1 hz).1)) (by simp)
   (fun a ha b hb=>by
    simp only [union_empty,ya] at ha hb
    exact (yW h29).1 ⟨ha.2.2.trans hb.2.2.symm,ha.2.1.trans hb.2.1.symm⟩)
  unfold qA at h24 h25;simp only [yJ] at h24 h25;rw [h24.1.1,h25.1.1] at hbody;simp only [Bool.not_true,yg,yj,zc7] at hbody
  have h14:(x::doneE).reverse++rest=doneE.reverse++x::rest:=by
   simp [reverse_cons,append_assoc]
  refine zge h5 h7 hg h10 oZ h13 h11 eBlks oBlksLen firstOB e0Len h6 h9 h8 h12
   rest (x::doneE) (h4||!Nat.beq (x.val%C.q) 0) st1 st2
   (h14.symm▸heNd) (h14.symm▸heLen2) (h14.symm▸heLen4)
   (h14.symm▸heEven) (h14.symm▸hpart) (h14.symm▸heBlks) (h14.symm▸hm0)
   (h14.symm▸hnd3) (fun h=>by cases h) ?_ (by simpa only [yG] using hbody)
  intro hfalse
  have h26:h4=false:=by cases h':h4 <;> simp_all
  have hx0:x.val%C.q=0:=by cases h':Nat.beq (x.val%C.q) 0 <;> simp_all [Nat.beq_eq]
  rcases hnz h26 with ⟨hprev0,hfnz⟩
  refine ⟨fun z hz => ?_,?_⟩
  . rcases yH.1 hz with rfl | hzd
    . exact hx0
    . exact hprev0 z hzd
  . rcases hfnz with ⟨_,hrest⟩ | hx1
    . exact hrest
    . omega
def zba (C:qa) (x:K C.N):W (K C.N)->W (K C.N)
 | []=>[x]
 | y::ys=>if ble (x.val%C.q) (y.val%C.q) then x::y::ys else y::zba C x ys
def zc2 (C:qa):W (K C.N)->W (K C.N)
 | []=>[]
 | x::xs=>zba C x (zc2 C xs)
lemma zd4 (C:qa) (x:K C.N) :
 ∀ L,(zba C x L).Perm (x::L)
 | []=>List.Perm.refl _
 | y::ys=>by
  unfold zba;split_ifs
  . exact List.Perm.refl _
  . exact ((zd4 C x ys).cons y).trans (List.Perm.swap x y ys)
lemma ze7 (C:qa):∀ L,(zc2 C L).Perm L
 | []=>List.Perm.refl _
 | x::xs=>(zd4 C x (zc2 C xs)).trans ((ze7 C xs).cons x)
lemma zel (C:qa) (x:K C.N) :
 ∀ L,(zba C x L).map (fun z=>z.val%C.q) =
  jL (x.val%C.q) (L.map fun z=>z.val%C.q)
 | []=>rfl
 | y::ys=>by
  simp only [zba,yG,jL]
  split_ifs
  . rfl
  . simp only [yG,zel C x ys]
lemma zfe (C:qa) :
 ∀ L,(zc2 C L).map (fun z=>z.val%C.q)=zF (L.map fun z=>z.val%C.q)
 | []=>rfl
 | x::xs=>by simp only [zc2,yG,zF,zel,zfe C xs]
lemma jP {α : Type*} (v:ℕ) (f : α -> ℕ) :
 ∀ (L:W α),(∀ x∈L,f x=v)->L.map f=zd v L.length
 | [],_=>rfl
 | x::xs,h=>by
  simp only [yG,length_cons,zd,h x (by simp),
   jP v f xs (fun z hz=>h z (yh x hz))]
lemma zap (L1 L2 L3:W ℕ) :
 qm [L1.length,L2.length,L3.length] (L1++L2++L3) =
  ([L1,L2,L3]).filter (fun L=>!L.isEmpty):=by
 have h1:∀ k ks xs,qm (k::ks) xs =
  if Nat.beq k 0 then qm ks xs else xs.take k::qm ks (xs.drop k):=fun _ _ _=>rfl
 have h2:∀ (a:W ℕ),Nat.beq a.length 0=a.isEmpty:=fun a=>by cases a <;> rfl
 have h0:∀ (a rest:W ℕ) (ks:W ℕ),
  qm (a.length::ks) (a++rest) =
   if a.isEmpty then qm ks rest else a::qm ks rest:=by
  intro a rest ks;rw [h1,h2]
  cases ha:a.isEmpty with
  | true =>
   cases a with
   | nil=>simp
   | cons _ _=>simp at ha
  | false =>
   simp only [yg,yj,take_left,drop_left]
 have h3:qm [L3.length] L3=if L3.isEmpty then [] else [L3]:=by
  have:=h0 L3 [] [];simp only [append_nil,qm] at this;exact this
 rw [append_assoc,h0 L1 (L2++L3),h0 L2 L3,h3];simp only [List.filter_cons,filter_nil]
 cases L1.isEmpty <;> cases L2.isEmpty <;> cases L3.isEmpty <;> rfl
lemma zgb (h4:Bool) {C:qa} (h5:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (h6:∀ u∈qp C.q,∀ t< C.q,
  jd (sigQOf h4 C A)≤ jd (sigQOf h4 C (A.image (jg C u t)))) :
 (∀ a rest,blkListOf C 0 0 A=a::rest->a=0) /\
 (∀ (L:W (K C.N)),L.map (fun x=>x.val%C.q)=sigQOf h4 C A->z0 C L):=by
 have he:=qc h5
 have h9:C.q.Prime:=by rcases he.2.1 with h | h <;> rw [h] <;> decide
 have h21:0< C.q:=h9.pos
 have hq8:C.q< 8:=by rcases he.2.1 with h | h <;> omega
 have h1u:1∈qp C.q:=(qF he.2.1 1).2 ⟨by omega,h9.one_lt⟩
 have h36:∀ a rest,blkListOf C 0 0 A=a::rest->a=0:=by
  intro a rest hblk;by_contra ha0
  have halt:a< C.q:=by
   have h37:a∈blkListOf C 0 0 A:=by rw [hblk];simp
   unfold blkListOf at h37;rcases yI.1 ((jn _).subset h37) with ⟨z,_,rfl⟩;exact mod_lt z.val h21
  let t:=C.q - a
  have ht:t< C.q:=by omega
  have h13:0∈qf C.q 1 t (a::rest):=by
   rw [zi]
   refine (jn _).mem_iff.2 (yI.2 ⟨a,by simp,?_⟩)
   rw [one_mul,show a+t=C.q by omega,mod_self]
  have hpw:(qf C.q 1 t (a::rest)).Pairwise (· ≤ ·):=by
   rw [zi];exact jv _
  cases hm:qf C.q 1 t (a::rest) with
  | nil=>rw [hm] at h13;cases h13
  | cons b bs =>
   rw [hm] at h13 hpw
   have h8:b=0:=by
    rcases yH.1 h13 with h | h
    . exact h.symm
    . have:=(List.pairwise_cons.1 hpw).1 0 h;omega
   have h44:qt (qf C.q 1 t (a::rest)) (a::rest) = .lt:=by
    rw [hm,h8];unfold qt
    have hne:Nat.beq 0 a=false:=by cases hb:Nat.beq 0 a with | false=>rfl | true=>have:=jb.1 hb;omega
    rw [hne,yq (by decide),yp (by rw [blt_eq];omega)]
   have heB:∃ restB,eBlksOf C A=(a::rest)::restB:=by
    unfold eBlksOf;rw [hblk];dsimp only [List.filter];exact ⟨_,rfl⟩
   rcases heB with ⟨restB,heB⟩
   have h45:je C.q 1 t (eBlksOf C A) = .lt:=by
    rw [heB];unfold je;rw [h44]
   have hlt:=jO h4 h5 A h1u (inl h45)
   have:=h6 1 h1u t ht;omega
 have h26:∀ (blks:W (W ℕ)),
  blks=eBlksOf C A++oBlksOf h4 C A ->
  (∀ u∈qp C.q,je C.q u 0 blks≠.lt) ->
  (∃ x∈blks.flatten,x≠0) ->
  ∀ (L:W (K C.N)),L.map (fun x=>x.val%C.q)=blks.flatten->z0 C L:=by
  intro blks hblks h15 hex
  have h22:∀ (u:ℕ) (b:W ℕ),(∀ x∈b,x=0)->qf C.q u 0 b=b:=by
   intro u b h8;rw [zi]
   have h23:b.map (fun x=>(u*(x+0))%C.q)=b:=by
    induction b with
    | nil=>rfl
    | cons z zs ih =>
     rw [yG,h8 z (by simp),add_zero,mul_zero,zero_mod,
      ih (fun w hw=>h8 w (yh z hw))]
   rw [h23]
   exact zfy (List.pairwise_iff_getElem.2 fun i j _ _ _=>by
    rw [h8 _ (yS _),h8 _ (yS _)])
  have h11:∀ (b:W ℕ),b.Pairwise (· ≤ ·)->(∀ x∈b,x< C.q) ->
   (∃ x∈b,x≠0) ->
   ∃ (k a1:ℕ) (rest:W ℕ),b=zd 0 k++a1::rest/\0< a1/\a1< C.q:=by
   intro b;induction b with
   | nil=>intro _ _ ⟨_,h,_⟩;cases h
   | cons x xs ih =>
    intro hpw hlt hex'
    by_cases hx0:x=0
    . have h38:∃ y∈xs,y≠0:=by
       rcases hex' with ⟨y,hy,hy0⟩;rcases yH.1 hy with rfl | hys
       . exact (hy0 hx0).elim
       . exact ⟨y,hys,hy0⟩
      rcases ih (List.pairwise_cons.1 hpw).2 (fun y hy=>hlt y (yh x hy)) h38 with ⟨k,a1,rest,hxs,ha1p,ha1q⟩;exact ⟨k+1,a1,rest,by simp [hx0,hxs,zd],ha1p,ha1q⟩
    . exact ⟨0,x,xs,rfl,by omega,hlt x (by simp)⟩
  have h18:∀ (bs:W (W ℕ)),(∃ x∈bs.flatten,x≠0) ->
   ∃ p b t,bs=p++b::t/\(∀ x∈p.flatten,x=0)/\(∃ x∈b,x≠0):=by
   intro bs;induction bs with
   | nil=>intro ⟨_,h,_⟩;simp at h
   | cons b rest ih =>
    intro hex'
    by_cases hb:∃ x∈b,x≠0
    . exact ⟨[],b,rest,rfl,by simp,hb⟩
    . have h8:∀ x∈b,x=0:=fun x hx=>by by_contra hne;exact hb ⟨x,hx,hne⟩
      have h46:∃ x∈rest.flatten,x≠0:=by
       rcases hex' with ⟨x,hx,hx0⟩;simp only [flatten_cons,yr] at hx;rcases hx with hxb | hxr
       . exact (hx0 (h8 x hxb)).elim
       . exact ⟨x,hxr,hx0⟩
      rcases ih h46 with ⟨p,b1,t,heq,hp0,hb1⟩
      refine ⟨b::p,b1,t,by simp [heq],fun x hx => ?_,hb1⟩
      simp only [flatten_cons,yr] at hx;rcases hx with hxb | hxp
      . exact h8 x hxb
      . exact hp0 x hxp
  rcases h18 blks hex with ⟨p,b,t,hblks_eq,hp0,hb_nz⟩
  have h33:b.Pairwise (· ≤ ·):=by
   have hbm:b∈eBlksOf C A\/b∈oBlksOf h4 C A:=yr.1 (hblks▸hblks_eq▸by simp);have h19:∀ par m3,(blkListOf C par m3 A).Pairwise (· ≤ ·):=fun par m3=>jv _;rcases hbm with h | h
   . unfold eBlksOf at h;have h':=mem_of_mem_filter h;simp only [yH,not_mem_nil,or_false] at h';rcases h' with rfl | rfl | rfl <;> exact h19 _ _
   . unfold oBlksOf at h;have h':=mem_of_mem_filter h
     cases h4 <;> simp only [yk,yg,yj,yH,not_mem_nil,or_false] at h' <;>
      rcases h' with rfl | rfl | rfl <;> exact h19 _ _
  have h27:∀ x∈b,x< C.q:=by
   have hbm:b∈eBlksOf C A\/b∈oBlksOf h4 C A:=yr.1 (hblks▸hblks_eq▸by simp)
   have h20:∀ par m3,∀ x∈blkListOf C par m3 A,x< C.q:=fun par m3 x hx=>by
    unfold blkListOf at hx;rcases yI.1 ((jn _).subset hx) with ⟨z,_,rfl⟩;exact mod_lt z.val h21
   rcases hbm with h | h
   . unfold eBlksOf at h;have h':=mem_of_mem_filter h;simp only [yH,not_mem_nil,or_false] at h';rcases h' with rfl | rfl | rfl <;> exact h20 _ _
   . unfold oBlksOf at h;have h':=mem_of_mem_filter h
     cases h4 <;> simp only [yk,yg,yj,yH,not_mem_nil,or_false] at h' <;>
      rcases h' with rfl | rfl | rfl <;> exact h20 _ _
  rcases h11 b h33 h27 hb_nz with ⟨k,a1,brest,hb_eq,ha1p,ha1q⟩
  have h34:a1=1:=by
   by_contra hne1;obtain ⟨u,hu0,huq,hua1⟩:=zcn h9 ha1p ha1q;have h39:u∈qp C.q:=(qF he.2.1 u).2 ⟨hu0,huq⟩
   have h12:∃ brest',qf C.q u 0 b=zd 0 k++1::brest':=by
    rw [zi];have h24:=jn (b.map fun x=>(u*(x+0))%C.q);have hpw':=jv (b.map fun x=>(u*(x+0))%C.q)
    have h25:(b.map fun x=>(u*(x+0))%C.q).count 0=k:=by
     have h14:∀ n,(zd 0 n).count 0=n:=fun n=>by induction n with | zero=>rfl | succ n ih=>simp [zd,ih]
     have h29:∀ x∈a1::brest,(u*(x+0))%C.q≠0:=by
      intro x hx h0
      have hxp:0< x:=by
       rcases yH.1 hx with rfl | hxr
       . exact ha1p
       . have:=h33;rw [hb_eq] at this
         have hp2:(a1::brest).Pairwise (· ≤ ·):=by
          clear h24 hpw' h14 h0 hx hxr hb_eq
          induction k with
          | zero=>simpa [zd] using this
          | succ n ih=>exact ih (List.pairwise_cons.1 this).2
         have:=(List.pairwise_cons.1 hp2).1 x hxr;omega
      have hxq:x< C.q:=h27 x (hb_eq▸yU _ hx);rw [add_zero] at h0;rcases h9.dvd_mul.1 (yl h0) with h1 | h2
      . have:=le_of_dvd hu0 h1;omega
      . have:=le_of_dvd hxp h2;omega
     have h30:∀ n,(zd 0 n).map (fun x=>(u*(x+0))%C.q)=zd 0 n:=fun n=>by
      induction n with | zero=>rfl | succ n ih=>rw [zd,yG,add_zero,mul_zero,zero_mod,ih]
     rw [hb_eq,yR,h30,List.count_append,h14]
     have hcnt_r:((a1::brest).map fun x=>(u*(x+0))%C.q).count 0=0 :=
      List.count_eq_zero.2 fun h=>by rcases yI.1 h with ⟨x,hx,h0⟩;exact h29 x hx h0
     omega
    have hcnt0':(zF (b.map fun x=>(u*(x+0))%C.q)).count 0=k:=by
     rw [h24.count_eq,h25]
    have h47:1∈zF (b.map fun x=>(u*(x+0))%C.q) :=
     h24.mem_iff.2 (yI.2 ⟨a1,hb_eq▸yU _ (by simp),by rw [add_zero,hua1]⟩)
    have h48:∀ (S:W ℕ) (n:ℕ),S.Pairwise (· ≤ ·)->S.count 0=n->1∈S ->
     ∃ S',S=zd 0 n++1::S':=by
     intro S;induction S with
     | nil=>intro _ _ _ h;cases h
     | cons y ys ih =>
      intro n hpwS hcnt h1m
      by_cases hy0:y=0
      . subst hy0;simp only [List.count_cons_self] at hcnt
        cases n with
        | zero=>omega
        | succ n' =>
         have h49:1∈ys:=by rcases yH.1 h1m with h | h;omega;exact h
         rcases ih n' (List.pairwise_cons.1 hpwS).2 (by omega) h49 with ⟨S',rfl⟩;exact ⟨S',rfl⟩
      . have hy_gt:0< y:=by omega
        have h35:ys.count 0=0:=List.count_eq_zero.2 fun h0=>by
         have:=(List.pairwise_cons.1 hpwS).1 0 h0;omega
        have hn0:n=0:=by rw [List.count_cons_of_ne hy0,h35] at hcnt;omega
        subst hn0
        have hy1:y=1:=by
         rcases yH.1 h1m with h | h
         . exact h.symm
         . have:=(List.pairwise_cons.1 hpwS).1 1 h;omega
        subst hy1;exact ⟨ys,rfl⟩
    exact h48 _ k hpw' hcnt0' h47
   rcases h12 with ⟨brest',h12⟩
   have h40:qt (qf C.q u 0 b) b = .lt:=by
    rw [h12,hb_eq];clear h12 hb_eq
    induction k with
    | zero =>
     simp only [zd,nil_append];unfold qt
     have hne:Nat.beq 1 a1=false:=by cases hb:Nat.beq 1 a1 with | false=>rfl | true=>have:=jb.1 hb;omega
     rw [hne,yq (by decide),yp (by rw [blt_eq];omega)]
    | succ n ih =>
     simp only [zd,cons_append];unfold qt;simp only [show Nat.beq 0 0=true from rfl,yk];exact ih
   have h31:je C.q u 0 blks = .lt:=by
    rw [hblks_eq];clear hblks_eq hblks h15 hex
    induction p with
    | nil=>simp only [nil_append];unfold je;rw [h40]
    | cons bp ps ih =>
     simp only [cons_append];unfold je;have h41:∀ x∈bp,x=0:=fun x hx=>hp0 x (by simp [hx]);have h23:qf C.q u 0 bp=bp:=h22 u bp h41
     have h42:qt bp bp = .eq:=by
      clear h23 h41 hp0 ih;induction bp with
      | nil=>rfl
      | cons z zs ih2=>unfold qt;simp only [show Nat.beq z z=true from jb.2 rfl,yk];exact ih2
     rw [h23,h42];exact ih (fun x hx=>hp0 x (by simp [hx]))
   exact h15 u h39 h31
  have h32:blks.flatten=(p.flatten++zd 0 k)++1::(brest++t.flatten):=by
   rw [hblks_eq,flatten_append,flatten_cons,hb_eq,h34];simp [append_assoc]
  have h7:∀ x∈p.flatten++zd 0 k,x=0:=by
   intro x hx;rcases yr.1 hx with h1 | h2
   . exact hp0 x h1
   . have h14:∀ n,∀ z∈zd 0 n,z=0:=by
      intro n;induction n with
      | zero=>intro z hz;cases hz
      | succ m ih=>intro z hz;simp [zd] at hz;rcases hz with rfl | h';rfl;exact ih z h'
     exact h14 k x h2
  intro L hLmap;rw [h32] at hLmap
  generalize p.flatten++zd 0 k=zs at h7 hLmap
  generalize brest++t.flatten=rs at hLmap
  induction zs generalizing L with
  | nil =>
   cases L with
   | nil=>simp at hLmap
   | cons x xs=>simp only [nil_append,yG,List.cons.injEq] at hLmap;exact inr hLmap.1
  | cons z zs' ih =>
   cases L with
   | nil=>simp at hLmap
   | cons x xs =>
    simp only [cons_append,yG,List.cons.injEq] at hLmap;have hz0:z=0:=h7 z (by simp);exact inl ⟨hLmap.1.trans hz0,ih xs (fun w hw=>h7 w (yh z hw)) hLmap.2⟩
 refine ⟨h36,?_⟩
 have h15:∀ u∈qp C.q,je C.q u 0 (eBlksOf C A++oBlksOf h4 C A)≠.lt:=by
  intro u hu hlt
  have h28:je C.q u 0 (eBlksOf C A) = .lt \/
   (je C.q u 0 (eBlksOf C A) = .eq/\je C.q u 0 (oBlksOf h4 C A) = .lt):=by
   have aux:∀ (B1 B2:W (W ℕ)),je C.q u 0 (B1++B2) = .lt ->
    je C.q u 0 B1 = .lt\/(je C.q u 0 B1 = .eq/\je C.q u 0 B2 = .lt):=by
    intro B1;induction B1 with
    | nil=>intro B2 h;exact inr ⟨rfl,h⟩
    | cons b bs ih =>
     intro B2 h;change (match qt (qf C.q u 0 b) b with | .eq=>je C.q u 0 (bs++B2) | .lt => .lt | .gt => .gt) = .lt at h
     change (match qt (qf C.q u 0 b) b with | .eq=>je C.q u 0 bs | .lt => .lt | .gt => .gt) = .lt \/
      ((match qt (qf C.q u 0 b) b with | .eq=>je C.q u 0 bs | .lt => .lt | .gt => .gt) = .eq/\je C.q u 0 B2 = .lt)
     cases hc:qt (qf C.q u 0 b) b with
     | lt=>exact inl rfl
     | gt=>rw [hc] at h;cases h
     | eq =>
      rw [hc] at h;exact ih B2 h
   exact aux _ _ hlt
  have hltV:=jO h4 h5 A hu h28
  have:=h6 u hu 0 h21;omega
 have h43:∃ x∈(eBlksOf C A++oBlksOf h4 C A).flatten,x≠0:=by
  rcases hg.hncq with ⟨a,ha,b,hb,hne⟩
  have h16:∀ z∈A,z.val%C.q∈(eBlksOf C A++oBlksOf h4 C A).flatten:=by
   intro z hz
   have hz2:z.val%2=0\/z.val%2=1:=by omega
   have hz3:z.val%3=0\/z.val%3=1\/z.val%3=2:=by omega
   have h17:z.val%C.q∈blkListOf C (z.val%2) (z.val%3) A:=by
    unfold blkListOf;exact (jn _).mem_iff.2 (yI.2 ⟨z,mem_toList.2 (ya.2 ⟨hz,rfl,rfl⟩),rfl⟩)
   have h10 : !(blkListOf C (z.val%2) (z.val%3) A).isEmpty=true:=by
    cases h:blkListOf C (z.val%2) (z.val%3) A with
    | nil=>rw [h] at h17;cases h17
    | cons _ _=>rfl
   rw [mem_flatten]
   refine ⟨blkListOf C (z.val%2) (z.val%3) A,?_,h17⟩
   rw [yr];rcases hz2 with h2 | h2 <;> rcases hz3 with h3 | h3 | h3
   . left;unfold eBlksOf;rw [List.mem_filter];exact ⟨by simp [h2,h3],by simpa [h2,h3] using h10⟩
   . left;unfold eBlksOf;rw [List.mem_filter];exact ⟨by simp [h2,h3],by simpa [h2,h3] using h10⟩
   . left;unfold eBlksOf;rw [List.mem_filter];exact ⟨by simp [h2,h3],by simpa [h2,h3] using h10⟩
   . right;unfold oBlksOf;rw [List.mem_filter];exact ⟨by cases h4 <;> simp [h2,h3],by simpa [h2,h3] using h10⟩
   . right;unfold oBlksOf;rw [List.mem_filter];exact ⟨by cases h4 <;> simp [h2,h3],by simpa [h2,h3] using h10⟩
   . right;unfold oBlksOf;rw [List.mem_filter];exact ⟨by cases h4 <;> simp [h2,h3],by simpa [h2,h3] using h10⟩
  by_cases ha0:a.val%C.q=0
  . exact ⟨b.val%C.q,h16 b hb,fun h8=>hne (ha0.trans h8.symm)⟩
  . exact ⟨a.val%C.q,h16 a ha,ha0⟩
 intro L hLmap;exact h26 (eBlksOf C A++oBlksOf h4 C A) rfl h15 h43 L (by simpa [sigQOf,flatten_append] using hLmap)
lemma zfo {C:qa} (h8:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 {p:zf2}
 (h9:#(A.filter fun x=>x.val%2=0/\x.val%3=0)=p.e0)
 (h4:#(A.filter fun x=>x.val%2=1/\x.val%3=0)=p.o0)
 (h11:#(A.filter fun x=>x.val%2=0/\x.val%3=1)=p.e1)
 (h5:#(A.filter fun x=>x.val%2=1/\x.val%3=1)=p.o1)
 (h14:#(A.filter fun x=>x.val%2=0/\x.val%3=2)=p.e2)
 (h6:#(A.filter fun x=>x.val%2=1/\x.val%3=2)=p.o2)
 (hE2:2≤ p.e0+p.e1+p.e2) (hE4:p.e0+p.e1+p.e2≤ 4) (he0_pos:0< p.e0)
 {s s':jj} (h0:qS C p s=some s'):False:=by
 classical
 unfold qS at h0
 cases hpop:zdq s with
 | none=>rw [hpop] at h0;cases h0
 | some pr =>
  rcases pr with ⟨w,s1⟩;rw [hpop] at h0;simp only [zg] at h0;have he:=qc h8;let _:NeZero C.N:=⟨by omega⟩;have h63:=he.2.2.2.2.2.1;have h64:=he.2.2.2.2.2.2.1;have h6d:6∣C.N:=((yo 6 C.q).trans (yo _ C.r)).trans (h63▸h64);let bkt:=fun par m3 (X:J (K C.N))=>(X.filter fun x=>x.val%2=par/\x.val%3=m3).toList;have h25:∀ par m3 X,(bkt par m3 X).Nodup:=fun _ _ _=>nodup_toList _
  have h27:∀ par m3 X x,x∈bkt par m3 X↔x∈X/\x.val%2=par/\x.val%3=m3:=fun par m3 X x=>by
   simp [bkt]
  have h37:∀ par m3 X,(bkt par m3 X).length=#(X.filter fun x=>x.val%2=par/\x.val%3=m3):=fun _ _ _ =>
   length_toList _
  have h34:∀ {b:Bool},(if b=true then some s1 else none)=some s'->b=true:=fun {b} h=>by
   cases b with | true=>rfl | false=>simp at h
  have h42:∃ L6:W (K C.N),L6.Nodup/\L6.toFinset=A /\
   L6.map (fun x=>x.val%6) =
    zd 0 p.e0++zd 3 p.o0++zd 4 p.e1++zd 1 p.o1++zd 2 p.e2++zd 5 p.o2:=by
   let L6:=bkt 0 0 A++bkt 1 0 A++bkt 0 1 A++bkt 1 1 A++bkt 0 2 A++bkt 1 2 A
   have h19:∀ p1 m1 p2 m2,(p1≠p2\/m1≠m2)->∀ x∈bkt p1 m1 A,x∉bkt p2 m2 A:=fun p1 m1 p2 m2 hne x h1 h2=>by
    rw [h27] at h1 h2;rcases hne with h | h <;> omega
   have h69:(bkt 0 0 A++bkt 1 0 A).Nodup :=
    nodup_append.2 ⟨h25 _ _ _,h25 _ _ _,fun x hx y hy heq=>h19 0 0 1 0 (inl (by decide)) x hx (heq▸hy)⟩
   have h70:(bkt 0 0 A++bkt 1 0 A++bkt 0 1 A).Nodup :=
    nodup_append.2 ⟨h69,h25 _ _ _,fun x hx y hy heq=>by
     subst heq;rcases yr.1 hx with h | h
     . exact h19 0 0 0 1 (inr (by decide)) x h hy
     . exact h19 1 0 0 1 (inl (by decide)) x h hy⟩
   have h71:(bkt 0 0 A++bkt 1 0 A++bkt 0 1 A++bkt 1 1 A).Nodup :=
    nodup_append.2 ⟨h70,h25 _ _ _,fun x hx y hy heq=>by
     subst heq;rcases yr.1 hx with h | h
     . rcases yr.1 h with h | h
       . exact h19 0 0 1 1 (inl (by decide)) x h hy
       . exact h19 1 0 1 1 (inr (by decide)) x h hy
     . exact h19 0 1 1 1 (inl (by decide)) x h hy⟩
   have h72:(bkt 0 0 A++bkt 1 0 A++bkt 0 1 A++bkt 1 1 A++bkt 0 2 A).Nodup :=
    nodup_append.2 ⟨h71,h25 _ _ _,fun x hx y hy heq=>by
     subst heq;rcases yr.1 hx with h | h
     . rcases yr.1 h with h | h
       . rcases yr.1 h with h | h
         . exact h19 0 0 0 2 (inr (by decide)) x h hy
         . exact h19 1 0 0 2 (inl (by decide)) x h hy
       . exact h19 0 1 0 2 (inr (by decide)) x h hy
     . exact h19 1 1 0 2 (inl (by decide)) x h hy⟩
   have h35:L6.Nodup :=
    nodup_append.2 ⟨h72,h25 _ _ _,fun x hx y hy heq=>by
     subst heq;rcases yr.1 hx with h | h
     . rcases yr.1 h with h | h
       . rcases yr.1 h with h | h
         . rcases yr.1 h with h | h
           . exact h19 0 0 1 2 (inl (by decide)) x h hy
           . exact h19 1 0 1 2 (inr (by decide)) x h hy
         . exact h19 0 1 1 2 (inl (by decide)) x h hy
       . exact h19 1 1 1 2 (inr (by decide)) x h hy
     . exact h19 0 2 1 2 (inl (by decide)) x h hy⟩
   have h30:L6.toFinset=A:=by
    ext x;simp only [L6,yc,yr,h27];constructor
    . rintro (((((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h
    . intro hx
      have h2:x.val%2=0\/x.val%2=1:=by omega
      have h3:x.val%3=0\/x.val%3=1\/x.val%3=2:=by omega
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 | h3
      . exact inl (inl (inl (inl (inl ⟨hx,h2,h3⟩))))
      . exact inl (inl (inl (inr ⟨hx,h2,h3⟩)))
      . exact inl (inr ⟨hx,h2,h3⟩)
      . exact inl (inl (inl (inl (inr ⟨hx,h2,h3⟩))))
      . exact inl (inl (inr ⟨hx,h2,h3⟩))
      . exact inr ⟨hx,h2,h3⟩
   have h31:L6.map (fun x=>x.val%6) =
    zd 0 p.e0++zd 3 p.o0++zd 4 p.e1++zd 1 p.o1++zd 2 p.e2++zd 5 p.o2:=by
    simp only [L6,yR]
    have hm:∀ par m3 v,(∀ k,k%2=par->k%3=m3->k%6=v) ->
     (bkt par m3 A).map (fun x=>x.val%6)=zd v #(A.filter fun x=>x.val%2=par/\x.val%3=m3):=fun par m3 v hv=>by
     rw [← h37];exact jP v _ _ fun x hx=>by
      rcases (h27 par m3 A x).1 hx with ⟨_,h2,h3⟩;exact hv x.val h2 h3
    rw [hm 0 0 0 (fun k h2 h3=>by omega),hm 1 0 3 (fun k h2 h3=>by omega),
     hm 0 1 4 (fun k h2 h3=>by omega),hm 1 1 1 (fun k h2 h3=>by omega),
     hm 0 2 2 (fun k h2 h3=>by omega),hm 1 2 5 (fun k h2 h3=>by omega),
     h9,h4,h11,h5,h14,h6]
   exact ⟨L6,h35,h30,h31⟩
  have h68:Nat.mod w 4=0\/Nat.mod w 4=1\/Nat.mod w 4=2\/Nat.mod w 4=3:=by
   change w%4=0\/w%4=1\/w%4=2\/w%4=3;omega
  rcases h68 with ht | ht | ht | ht
  . rw [ht] at h0;have hok:=h34 h0;rcases h42 with ⟨L6,h35,h30,h31⟩;rw [← h31] at hok;exact ju he.1 (by decide) h6d (le_refl _) hg.hv hg.hinj2 hg.hcard L6 h35 h30 hok
  . rw [ht] at h0;have hok:=h34 h0;rcases h42 with ⟨L6,h35,h30,h31⟩;rw [← h31] at hok;exact zag he.1 (by decide) h6d (le_refl _) hg.hv hg.hinj2 hg.hcard L6 h35 h30 hok
  . rw [ht] at h0;have hok:=h34 h0;let LO:=bkt 1 0 A++bkt 1 1 A++bkt 1 2 A
    have h65:LO.Nodup:=by
     have h19:∀ m1 m2,m1≠m2->∀ x∈bkt 1 m1 A,x∉bkt 1 m2 A:=fun m1 m2 hne x h1 h2=>by
      rw [h27] at h1 h2;omega
     refine nodup_append.2 ⟨nodup_append.2 ⟨h25 _ _ _,h25 _ _ _,
      fun x hx y hy heq=>h19 0 1 (by decide) x hx (heq▸hy)⟩,h25 _ _ _,
      fun x hx y hy heq=>by
       subst heq;rcases yr.1 hx with h | h
       . exact h19 0 2 (by decide) x h hy
       . exact h19 1 2 (by decide) x h hy⟩
    have h41:LO.toFinset⊆A:=fun x hx=>by
     simp only [LO,yc,yr,h27] at hx;rcases hx with (⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩ <;> exact h
    have h54:∀ x∈LO.toFinset,x.val%2=1:=fun x hx=>by
     simp only [LO,yc,yr,h27] at hx;rcases hx with (⟨_,h,_⟩ | ⟨_,h,_⟩) | ⟨_,h,_⟩ <;> exact h
    have h55:LO.map (fun x=>x.val%3)=zd 0 p.o0++zd 1 p.o1++zd 2 p.o2:=by
     simp only [LO,yR]
     have hm:∀ m3,(bkt 1 m3 A).map (fun x=>x.val%3)=zd m3 #(A.filter fun x=>x.val%2=1/\x.val%3=m3):=fun m3=>by
      rw [← h37];exact jP m3 _ _ fun x hx=>((h27 1 m3 A x).1 hx).2.2
     rw [hm 0,hm 1,hm 2,h4,h5,h6]
    rw [← h55] at hok
    have h56:C.N / (3*2)≤ C.N / 2 / 3:=by rw [div_div_eq_div_mul,mul_comm]
    exact zp he.1 (by decide) (by decide) (by decide:Coprime 3 2)
     (by simpa [mul_comm] using h6d) h56
     (jo hg.hv h41) (hg.hinj2.mono (coe_subset.2 h41))
     (le_trans (yC h41) (le_of_eq hg.hcard))
     h54 LO h65 rfl hok
  . rw [ht] at h0;set h21:Bool:=Nat.beq C.q 7&&ble 7 (Nat.add p.e0 p.o0)&&ble 4 p.o0;obtain ⟨A',hA',hcard',hmin'⟩:=zez h21 h8 hg;have he0':#(A'.filter fun x=>x.val%2=0/\x.val%3=0)=p.e0:=(hcard' 0 0).trans h9;have ho0':#(A'.filter fun x=>x.val%2=1/\x.val%3=0)=p.o0:=(hcard' 1 0).trans h4;have he1':#(A'.filter fun x=>x.val%2=0/\x.val%3=1)=p.e1:=(hcard' 0 1).trans h11;have ho1':#(A'.filter fun x=>x.val%2=1/\x.val%3=1)=p.o1:=(hcard' 1 1).trans h5;have he2':#(A'.filter fun x=>x.val%2=0/\x.val%3=2)=p.e2:=(hcard' 0 2).trans h14;have ho2':#(A'.filter fun x=>x.val%2=1/\x.val%3=2)=p.o2:=(hcard' 1 2).trans h6;let h16:=fun par m3=>zc2 C (bkt par m3 A');have h32:∀ par m3,(h16 par m3).Perm (bkt par m3 A'):=fun par m3=>ze7 C _;have h22:∀ par m3,(h16 par m3).Nodup:=fun par m3=>(h32 par m3).nodup_iff.2 (h25 _ _ _)
    have h17:∀ par m3 x,x∈h16 par m3↔x∈A'/\x.val%2=par/\x.val%3=m3:=fun par m3 x=>by
     rw [(h32 par m3).mem_iff,h27]
    have h18:∀ par m3,(h16 par m3).length=#(A'.filter fun x=>x.val%2=par/\x.val%3=m3):=fun par m3=>by
     rw [(h32 par m3).length_eq,h37]
    have h15:∀ par m3,(h16 par m3).map (fun x=>x.val%C.q)=blkListOf C par m3 A':=fun par m3 =>
     zfe C _
    have h38:∀ par m3,(h16 par m3).map (fun x=>x.val%3) =
     zd m3 #(A'.filter fun x=>x.val%2=par/\x.val%3=m3):=fun par m3=>by
     rw [← h18];exact jP m3 _ _ fun x hx=>((h17 par m3 x).1 hx).2.2
    let eZ:=h16 0 0++h16 0 1++h16 0 2;let oZ:=if h21 then h16 1 0++h16 1 1++h16 1 2 else h16 1 2++h16 1 1++h16 1 0;let h33:=if h21 then [p.o0,p.o1,p.o2] else [p.o2,p.o1,p.o0];let h26:=if h21 then p.o0 else if blt 0 p.o2 then p.o2 else if blt 0 p.o1 then p.o1 else p.o0
    have h66:eZ.Nodup:=by
     have h19:∀ m1 m2,m1≠m2->∀ x∈h16 0 m1,x∉h16 0 m2:=fun m1 m2 hne x h1 h2=>by
      rw [h17] at h1 h2;omega
     refine nodup_append.2 ⟨nodup_append.2 ⟨h22 0 0,h22 0 1,
      fun x hx y hy heq=>h19 0 1 (by decide) x hx (heq▸hy)⟩,h22 0 2,
      fun x hx y hy heq=>by
       subst heq;rcases yr.1 hx with h | h
       . exact h19 0 2 (by decide) x h hy
       . exact h19 1 2 (by decide) x h hy⟩
    have h67:oZ.Nodup:=by
     have h19:∀ m1 m2,m1≠m2->∀ x∈h16 1 m1,x∉h16 1 m2:=fun m1 m2 hne x h1 h2=>by
      rw [h17] at h1 h2;omega
     dsimp only [oZ]
     cases h21
     . refine nodup_append.2 ⟨nodup_append.2 ⟨h22 1 2,h22 1 1,
        fun x hx y hy heq=>h19 2 1 (by decide) x hx (heq▸hy)⟩,h22 1 0,
        fun x hx y hy heq=>by
         subst heq;rcases yr.1 hx with h | h
         . exact h19 2 0 (by decide) x h hy
         . exact h19 1 0 (by decide) x h hy⟩
     . refine nodup_append.2 ⟨nodup_append.2 ⟨h22 1 0,h22 1 1,
        fun x hx y hy heq=>h19 0 1 (by decide) x hx (heq▸hy)⟩,h22 1 2,
        fun x hx y hy heq=>by
         subst heq;rcases yr.1 hx with h | h
         . exact h19 0 2 (by decide) x h hy
         . exact h19 1 2 (by decide) x h hy⟩
    have h52:∀ x∈eZ,x.val%2=0:=fun x hx=>by
     simp only [eZ,yr,h17] at hx;rcases hx with (⟨_,h,_⟩ | ⟨_,h,_⟩) | ⟨_,h,_⟩ <;> exact h
    have h57:∀ y∈oZ,y.val%2=1:=fun y hy=>by
     dsimp only [oZ] at hy
     cases huse:h21
     . simp only [huse,yg,yj,yr,h17] at hy;rcases hy with (⟨_,h,_⟩ | ⟨_,h,_⟩) | ⟨_,h,_⟩ <;> exact h
     . simp only [huse,yk,yr,h17] at hy;rcases hy with (⟨_,h,_⟩ | ⟨_,h,_⟩) | ⟨_,h,_⟩ <;> exact h
    have h58:(eZ++oZ).toFinset=A':=by
     ext x;simp only [eZ,oZ,yc,yr]
     cases h21
     . simp only [yg,yj,yr,h17];constructor
       . rintro (((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) | ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩)) <;> exact h
       . intro hx
         have h2:x.val%2=0\/x.val%2=1:=by omega
         have h3:x.val%3=0\/x.val%3=1\/x.val%3=2:=by omega
         rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 | h3
         . exact inl (inl (inl ⟨hx,h2,h3⟩))
         . exact inl (inl (inr ⟨hx,h2,h3⟩))
         . exact inl (inr ⟨hx,h2,h3⟩)
         . exact inr (inr ⟨hx,h2,h3⟩)
         . exact inr (inl (inr ⟨hx,h2,h3⟩))
         . exact inr (inl (inl ⟨hx,h2,h3⟩))
     . simp only [yk,yr,h17];constructor
       . rintro (((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) | ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩)) <;> exact h
       . intro hx
         have h2:x.val%2=0\/x.val%2=1:=by omega
         have h3:x.val%3=0\/x.val%3=1\/x.val%3=2:=by omega
         rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 | h3
         . exact inl (inl (inl ⟨hx,h2,h3⟩))
         . exact inl (inl (inr ⟨hx,h2,h3⟩))
         . exact inl (inr ⟨hx,h2,h3⟩)
         . exact inr (inl (inl ⟨hx,h2,h3⟩))
         . exact inr (inl (inr ⟨hx,h2,h3⟩))
         . exact inr (inr ⟨hx,h2,h3⟩)
    have h44:eZ.length=p.e0+p.e1+p.e2:=by
     simp only [eZ,length_append,h18,he0',he1',he2']
    have h46:zd 0 p.e0++zd 1 p.e1++zd 2 p.e2=eZ.map fun x=>x.val%3:=by
     simp only [eZ,yR,h38,he0',he1',he2']
    have h47:(if h21 then zd 0 p.o0++zd 1 p.o1++zd 2 p.o2
     else zd 2 p.o2++zd 1 p.o1++zd 0 p.o0)=oZ.map fun y=>y.val%3:=by
     dsimp only [oZ];cases h21 <;> simp only [yk,yg,yj,yR,h38,ho0',ho1',ho2']
    have h49:qm [p.e0,p.e1,p.e2] (eZ.map fun x=>x.val%C.q)=eBlksOf C A':=by
     have hl0:(blkListOf C 0 0 A').length=p.e0:=by rw [← h15,yQ,h18,he0']
     have hl1:(blkListOf C 0 1 A').length=p.e1:=by rw [← h15,yQ,h18,he1']
     have hl2:(blkListOf C 0 2 A').length=p.e2:=by rw [← h15,yQ,h18,he2']
     simp only [eZ,yR,h15];rw [← hl0,← hl1,← hl2,zap];rfl
    have h50:qm h33 (oZ.map fun y=>y.val%C.q)=oBlksOf h21 C A':=by
     have hl2:(blkListOf C 1 2 A').length=p.o2:=by rw [← h15,yQ,h18,ho2']
     have hl1:(blkListOf C 1 1 A').length=p.o1:=by rw [← h15,yQ,h18,ho1']
     have hl0:(blkListOf C 1 0 A').length=p.o0:=by rw [← h15,yQ,h18,ho0']
     dsimp only [h33,oZ]
     cases h21
     . simp only [yg,yj,yR,h15];rw [← hl2,← hl1,← hl0,zap];rfl
     . simp only [yk,yR,h15];rw [← hl0,← hl1,← hl2,zap];rfl
    have h43:0< h26->∃ restBlks,oBlksOf h21 C A'=(oZ.take h26).map (fun y=>y.val%C.q)::restBlks:=by
     intro hpos
     have hl0:(h16 1 0).length=p.o0:=by rw [h18,ho0']
     have hl1:(h16 1 1).length=p.o1:=by rw [h18,ho1']
     have hl2:(h16 1 2).length=p.o2:=by rw [h18,ho2']
     have h28:∀ {L:W ℕ},0< L.length->(!L.isEmpty)=true:=fun {L} h=>by cases L <;> simp_all
     have h36:∀ {L:W ℕ},L.length=0->(!L.isEmpty)=false:=fun {L} h=>by cases L <;> simp_all
     dsimp only [h26,oZ] at hpos ⊢
     cases huse:h21
     . simp only [huse,yg,yj] at hpos ⊢;unfold oBlksOf;simp only [yg,yj]
       by_cases h2:blt 0 p.o2=true
       . rw [yp h2];have h2':0< p.o2:=by rw [blt_eq] at h2;exact h2
         have htk:(h16 1 2++h16 1 1++h16 1 0).take p.o2=h16 1 2:=by
          rw [append_assoc,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
         rw [htk,h15,List.filter_cons,yp (h28 (by rw [← h15,yQ,hl2];exact h2'))];exact ⟨_,rfl⟩
       . rw [yq h2];have h20:p.o2=0:=by cases hb:blt 0 p.o2 with | true=>exact (h2 hb).elim | false=>by_contra hne;have htr:blt 0 p.o2=true:=(by rw [blt_eq];omega);rw [htr] at hb;cases hb
         have h45:h16 1 2=[]:=List.eq_nil_of_length_eq_zero (by omega);rw [List.filter_cons,yq (by rw [h36 (by rw [← h15,yQ,hl2];exact h20)];decide)]
         by_cases h1:blt 0 p.o1=true
         . rw [yp h1];have h1':0< p.o1:=by rw [blt_eq] at h1;exact h1
           have htk:(h16 1 2++h16 1 1++h16 1 0).take p.o1=h16 1 1:=by
            rw [h45,nil_append,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
           rw [htk,h15,List.filter_cons,yp (h28 (by rw [← h15,yQ,hl1];exact h1'))];exact ⟨_,rfl⟩
         . rw [yq h1] at hpos ⊢;rw [yq h2] at hpos
           have h10:p.o1=0:=by cases hb:blt 0 p.o1 with | true=>exact (h1 hb).elim | false=>by_contra hne;have htr:blt 0 p.o1=true:=(by rw [blt_eq];omega);rw [htr] at hb;cases hb
           have h59:h16 1 1=[]:=List.eq_nil_of_length_eq_zero (by omega);rw [List.filter_cons,yq (by rw [h36 (by rw [← h15,yQ,hl1];exact h10)];decide)]
           have htk:(h16 1 2++h16 1 1++h16 1 0).take p.o0=h16 1 0:=by
            rw [h45,h59,nil_append,nil_append,List.take_of_length_le (by omega)]
           rw [htk,h15,List.filter_cons,yp (h28 (by rw [← h15,yQ,hl0];exact hpos))];exact ⟨_,rfl⟩
     . simp only [huse,yk] at hpos ⊢;unfold oBlksOf;simp only [yk]
       have htk:(h16 1 0++h16 1 1++h16 1 2).take p.o0=h16 1 0:=by
        rw [append_assoc,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
       rw [htk,h15,List.filter_cons,yp (h28 (by rw [← h15,yQ,hl0];exact hpos))];exact ⟨_,rfl⟩
    have h53:h21=true->p.e0≤ eZ.length/\7≤ p.e0+h26 /\
     (∀ x∈eZ.take p.e0,x.val%3=0)/\(∀ y∈oZ.take h26,y.val%3=0):=by
     intro huse;have huse':(Nat.beq C.q 7&&ble 7 (Nat.add p.e0 p.o0)&&ble 4 p.o0)=true:=huse;rw [yJ,yJ] at huse';have h7:7≤ p.e0+p.o0:=yX huse'.1.2
     have h73:eZ.take p.e0=h16 0 0:=by
      have hl:(h16 0 0).length=p.e0:=by rw [h18,he0']
      dsimp only [eZ];rw [append_assoc,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
     have h74:oZ.take h26=h16 1 0:=by
      have hl:(h16 1 0).length=p.o0:=by rw [h18,ho0']
      dsimp only [oZ,h26];rw [yp huse,yp huse,append_assoc,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
     refine ⟨by omega,?_,fun x hx=>by rw [h73] at hx;exact ((h17 0 0 x).1 hx).2.2,
      fun y hy=>by rw [h74] at hy;exact ((h17 1 0 y).1 hy).2.2⟩
     dsimp only [h26];rw [yp huse];exact h7
    have h29:∀ (L1 L2 L3:W (K C.N)) (m1 m2 m3:ℕ),
     m1≠m2->m1≠m3->m2≠m3 ->
     (∀ x∈L1,x.val%3=m1)->(∀ x∈L2,x.val%3=m2)->(∀ x∈L3,x.val%3=m3) ->
     (L1.map fun x=>x.val%C.q).Pairwise (· ≤ ·) ->
     (L2.map fun x=>x.val%C.q).Pairwise (· ≤ ·) ->
     (L3.map fun x=>x.val%C.q).Pairwise (· ≤ ·) ->
     zr C (L1++L2++L3):=by
     have h48:∀ (U V:W (K C.N)) (mU:ℕ),
      (∀ x∈U,x.val%3=mU)->(∀ y∈V,y.val%3≠mU) ->
      (U.map fun x=>x.val%C.q).Pairwise (· ≤ ·)->zr C V ->
      zr C (U++V):=by
      intro U;induction U with
      | nil=>intro _ _ _ _ _ hV;exact hV
      | cons a as ih =>
       intro V mU hU hV hpw hndV;rw [cons_append]
       cases has:as with
       | nil =>
        cases hV':V with
        | nil=>trivial
        | cons b bs =>
         refine ⟨fun heq=>(hV b (by rw [hV'];simp) (heq.symm.trans (hU a (by simp)))).elim,hV'▸hndV⟩
       | cons a2 as2 =>
        rw [cons_append];rw [has,yG,List.pairwise_cons] at hpw
        refine ⟨fun _=>hpw.1 (a2.val%C.q) (by simp),?_⟩
        rw [← cons_append,← has]
        exact ih V mU (fun z hz=>hU z (yh a hz)) hV
         (by rw [has,yG];exact hpw.2) hndV
     intro L1 L2 L3 m1 m2 m3 h12 h13 h23 hL1 hL2 hL3 hp1 hp2 hp3;rw [append_assoc]
     refine h48 L1 (L2++L3) m1 hL1 (fun y hy=>by
      rcases yr.1 hy with h | h
      . rw [hL2 y h];exact h12.symm
      . rw [hL3 y h];exact h13.symm) hp1 ?_
     refine h48 L2 L3 m2 hL2 (fun y hy=>by rw [hL3 y hy];exact h23.symm) hp2 ?_
     have h3:=h48 L3 [] m3 hL3 (by simp) hp3 trivial;simpa using h3
    have h24:∀ par m3,((h16 par m3).map fun x=>x.val%C.q).Pairwise (· ≤ ·):=fun par m3=>by
     rw [h15];exact jv _
    have h60:zr C eZ :=
     h29 _ _ _ 0 1 2 (by decide) (by decide) (by decide)
      (fun x hx=>((h17 0 0 x).1 hx).2.2) (fun x hx=>((h17 0 1 x).1 hx).2.2)
      (fun x hx=>((h17 0 2 x).1 hx).2.2) (h24 0 0) (h24 0 1) (h24 0 2)
    have h61:zr C oZ:=by
     dsimp only [oZ];cases h21
     . exact h29 _ _ _ 2 1 0 (by decide) (by decide) (by decide)
        (fun x hx=>((h17 1 2 x).1 hx).2.2) (fun x hx=>((h17 1 1 x).1 hx).2.2)
        (fun x hx=>((h17 1 0 x).1 hx).2.2) (h24 1 2) (h24 1 1) (h24 1 0)
     . exact h29 _ _ _ 0 1 2 (by decide) (by decide) (by decide)
        (fun x hx=>((h17 1 0 x).1 hx).2.2) (fun x hx=>((h17 1 1 x).1 hx).2.2)
        (fun x hx=>((h17 1 2 x).1 hx).2.2) (h24 1 0) (h24 1 1) (h24 1 2)
    have h39:=zgb h21 h8 hA' hmin'
    have h62:(eZ++oZ).map (fun x=>x.val%C.q)=sigQOf h21 C A':=by
     unfold sigQOf eBlksOf oBlksOf
     have h40:∀ (L1 L2 L3:W ℕ),([L1,L2,L3].filter fun L=>!L.isEmpty).flatten=L1++L2++L3:=by
      intro L1 L2 L3;cases L1 <;> cases L2 <;> cases L3 <;> simp [append_assoc]
     dsimp only [oZ];cases h21 <;> simp only [yk,yg,yj]
     . rw [h40,h40];simp only [eZ,yR,h15]
     . rw [h40,h40];simp only [eZ,yR,h15]
    have h51:∀ x rest,eZ=x::rest->x.val%C.q=0:=by
     intro x rest hx
     cases hb0:h16 0 0 with
     | nil =>
      have:=h18 0 0;rw [hb0,he0'] at this;simp at this;omega
     | cons z zs =>
      have hEq:eZ=z::(zs++h16 0 1++h16 0 2):=by simp [eZ,hb0]
      rw [hEq] at hx;simp only [List.cons.injEq] at hx;rw [← hx.1]
      have hm0:blkListOf C 0 0 A'=z.val%C.q::zs.map (fun w=>w.val%C.q):=by
       rw [← h15,hb0,yG]
      exact h39.1 _ _ hm0
    change zgv C [p.e0,p.e1,p.e2] h33
     (if h21 then zd 0 p.o0++zd 1 p.o1++zd 2 p.o2 else zd 2 p.o2++zd 1 p.o1++zd 0 p.o0)
     h26 p.e0 h21 (zd 0 p.e0++zd 1 p.e1++zd 2 p.e2) [] false s1=some s' at h0
    rw [h46,h47] at h0
    exact zge h21 h8 hA' hmin' oZ h67 h57 [p.e0,p.e1,p.e2] h33 h26 p.e0 h21
     h50 h43 h61 eZ [] false s1 s'
     h66 (by simp [h44];omega) (by simp [h44];omega) h52 h58 h49 h53 h60
     (fun _=>h51) (fun _=>⟨by simp,h39.2 (eZ++oZ) h62⟩) h0
lemma zam (n k:ℕ):k∈zcl n↔k< n:=by
 induction n with
 | zero=>simp [zcl]
 | succ n ih =>
  simp only [zcl,yr,List.mem_singleton,ih];omega
lemma zfb {C:qa} (h4:ja C=true)
 {A:J (K C.N)} (hg:jf C A)
 (hE2:2≤ #(A.filter fun x=>x.val%2=0/\x.val%3=0) +
  #(A.filter fun x=>x.val%2=0/\x.val%3=1) +
  #(A.filter fun x=>x.val%2=0/\x.val%3=2))
 (hE4:#(A.filter fun x=>x.val%2=0/\x.val%3=0) +
  #(A.filter fun x=>x.val%2=0/\x.val%3=1) +
  #(A.filter fun x=>x.val%2=0/\x.val%3=2)≤ 4)
 (hord01:#(A.filter fun x=>x.val%2=0/\x.val%3=1)< #(A.filter fun x=>x.val%2=0/\x.val%3=0) \/
  (#(A.filter fun x=>x.val%2=0/\x.val%3=1)=#(A.filter fun x=>x.val%2=0/\x.val%3=0) /\
   #(A.filter fun x=>x.val%2=1/\x.val%3=1)≤ #(A.filter fun x=>x.val%2=1/\x.val%3=0)))
 (hord12:#(A.filter fun x=>x.val%2=0/\x.val%3=2)< #(A.filter fun x=>x.val%2=0/\x.val%3=1) \/
  (#(A.filter fun x=>x.val%2=0/\x.val%3=2)=#(A.filter fun x=>x.val%2=0/\x.val%3=1) /\
   #(A.filter fun x=>x.val%2=1/\x.val%3=2)≤ #(A.filter fun x=>x.val%2=1/\x.val%3=1))) :
 zf2.mk
  #(A.filter fun x=>x.val%2=0/\x.val%3=0)
  #(A.filter fun x=>x.val%2=1/\x.val%3=0)
  #(A.filter fun x=>x.val%2=0/\x.val%3=1)
  #(A.filter fun x=>x.val%2=1/\x.val%3=1)
  #(A.filter fun x=>x.val%2=0/\x.val%3=2)
  #(A.filter fun x=>x.val%2=1/\x.val%3=2)∈jC C:=by
 classical
 set e0:=#(A.filter fun x=>x.val%2=0/\x.val%3=0);set o0:=#(A.filter fun x=>x.val%2=1/\x.val%3=0);set e1:=#(A.filter fun x=>x.val%2=0/\x.val%3=1);set o1:=#(A.filter fun x=>x.val%2=1/\x.val%3=1);set e2:=#(A.filter fun x=>x.val%2=0/\x.val%3=2);set o2:=#(A.filter fun x=>x.val%2=1/\x.val%3=2);have he:=qc h4;have hac:=zu h4;have h14:=he.2.2.2.2.2.1;have h15:=he.2.2.2.2.2.2.1;have h3d:3∣C.N:=((by decide:3∣6).trans (yo 6 C.q)).trans ((yo _ C.r).trans (h14▸h15))
 have h10:∀ m3,qA C.cp.ch1 C.cp.cf1
  #(A.filter fun x=>x.val%2=0/\x.val%3=m3)
  #(A.filter fun x=>x.val%2=1/\x.val%3=m3)=true:=fun m3=>by
  let Sm:=A.filter fun x=>x.val%3=m3
  have hE:Sm.filter (fun x=>x.val%2=0)=A.filter fun x=>x.val%2=0/\x.val%3=m3:=by
   ext x;simp only [Sm,ya];constructor
   . rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h3,h2⟩
   . rintro ⟨h1,h3,h2⟩;exact ⟨⟨h1,h2⟩,h3⟩
  have hO:Sm.filter (fun x=>x.val%2=1)=A.filter fun x=>x.val%2=1/\x.val%3=m3:=by
   ext x;simp only [Sm,ya];constructor
   . rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h3,h2⟩
   . rintro ⟨h1,h3,h2⟩;exact ⟨⟨h1,h2⟩,h3⟩
  rw [← hE,← hO]
  exact jA h4 hg (by decide) (by decide) h3d hg.hnc3 hac.2.2.2.2.1
   (yK _ _) fun x hx y hy=>(ya.1 hx).2.trans (ya.1 hy).2.symm
 have h7:=h10 0;have h8:=h10 1;have h9:=h10 2
 have h13:o0≤ C.cp.ch1/\o1≤ C.cp.ch1/\o2≤ C.cp.ch1:=by
  have h0:=h7;have h1:=h8;have h2:=h9;unfold qA at h0 h1 h2;simp only [yJ,ble_eq] at h0 h1 h2;exact ⟨h0.1.2,h1.1.2,h2.1.2⟩
 have hsum9:e0+e1+e2+o0+o1+o2=9:=by
  have h11:∀ m3,#(A.filter fun x=>x.val%2=0/\x.val%3=m3) +
   #(A.filter fun x=>x.val%2=1/\x.val%3=m3)=#(A.filter fun x=>x.val%3=m3):=fun m3=>by
   let Sm:=A.filter fun x=>x.val%3=m3
   have hE:Sm.filter (fun x=>x.val%2=0)=A.filter fun x=>x.val%2=0/\x.val%3=m3:=by
    ext x;simp only [Sm,ya];constructor
    . rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h3,h2⟩
    . rintro ⟨h1,h3,h2⟩;exact ⟨⟨h1,h2⟩,h3⟩
   have hO:Sm.filter (fun x=>¬ x.val%2=0)=A.filter fun x=>x.val%2=1/\x.val%3=m3:=by
    ext x;simp only [Sm,ya];constructor
    . rintro ⟨⟨hx,h3⟩,h2⟩;exact ⟨hx,by omega,h3⟩
    . rintro ⟨hx,h2,h3⟩;exact ⟨⟨hx,h3⟩,by omega⟩
   rw [← hE,← hO,card_filter_add_card_filter_not]
  have hm3:#(A.filter fun x=>x.val%3=0)+#(A.filter fun x=>x.val%3=1) +
   #(A.filter fun x=>x.val%3=2)=#A:=by
   have h21:Disjoint (A.filter fun x=>x.val%3=0) (A.filter fun x=>x.val%3=1):=by
    rw [yd];intro x h1 h2;simp only [ya] at h1 h2;omega
   have h19:Disjoint ((A.filter fun x=>x.val%3=0)∪(A.filter fun x=>x.val%3=1))
    (A.filter fun x=>x.val%3=2):=by
    rw [yd];intro x h1 h2;simp only [yx,ya] at h1 h2;omega
   rw [← yz h21,← yz h19];congr 1;ext x;simp only [yx,ya];constructor
   . rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h
   . intro hx;have:x.val%3=0\/x.val%3=1\/x.val%3=2:=by omega
     rcases this with h | h | h
     . exact inl (inl ⟨hx,h⟩)
     . exact inl (inr ⟨hx,h⟩)
     . exact inr ⟨hx,h⟩
  have:=h11 0;have:=h11 1;have:=h11 2;have:=hg.hcard;omega
 have h22:2≤ (if e0+o0>0 then 1 else 0)+(if e1+o1>0 then 1 else 0)+(if e2+o2>0 then 1 else 0):=by
  rcases hg.hnc3 with ⟨a,ha,b,hb,hne⟩
  have h16:∀ x∈A,0< #(A.filter fun z=>z.val%2=0/\z.val%3=x.val%3) +
   #(A.filter fun z=>z.val%2=1/\z.val%3=x.val%3):=fun x hx=>by
   have hx2:x.val%2=0\/x.val%2=1:=by omega
   rcases hx2 with h | h
   . have:0< #(A.filter fun z=>z.val%2=0/\z.val%3=x.val%3) :=
      card_pos.2 ⟨x,ya.2 ⟨hx,h,rfl⟩⟩;omega
   . have:0< #(A.filter fun z=>z.val%2=1/\z.val%3=x.val%3) :=
      card_pos.2 ⟨x,ya.2 ⟨hx,h,rfl⟩⟩;omega
  have h5:a.val%3=0\/a.val%3=1\/a.val%3=2:=by omega
  have h6:b.val%3=0\/b.val%3=1\/b.val%3=2:=by omega
  have hpa:=h16 a ha;have hpb:=h16 b hb;rcases h5 with h5 | h5 | h5 <;> rcases h6 with h6 | h6 | h6
  all_goals try exact (hne (h5.trans h6.symm)).elim
  all_goals (rw [h5] at hpa;rw [h6] at hpb;split_ifs <;> omega)
 unfold jC;rw [mem_flatMap];refine ⟨e0,by simp only [yH,not_mem_nil,or_false];omega,?_⟩;rw [mem_flatMap];refine ⟨e1,(zam _ _).2 (by omega),?_⟩;rw [mem_flatMap];refine ⟨e2,(zam _ _).2 (by omega),?_⟩;dsimp only;rw [yp (by simp only [yJ,ble_eq];omega)];rw [mem_flatMap];refine ⟨o0,(zam _ _).2 (by omega),?_⟩
 have h17:o1< (if e0==e1 then min o0 C.cp.ch1 else C.cp.ch1)+1:=by
  split_ifs with h
  . have:e0=e1:=beq_iff_eq.1 h;omega
  . omega
 rw [mem_flatMap];refine ⟨o1,(zam _ _).2 h17,?_⟩;rw [yp (by rw [ble_eq];omega)]
 have h18:9 - (e0+e1+e2) - o0 - o1=o2:=by omega
 rw [h18]
 have h20:(ble o2 C.cp.ch1&&!(e1==e2&&blt o1 o2) &&
  qA C.cp.ch1 C.cp.cf1 e0 o0 &&
  qA C.cp.ch1 C.cp.cf1 e1 o1 &&
  qA C.cp.ch1 C.cp.cf1 e2 o2)=true:=by
  change qA C.cp.ch1 C.cp.cf1 e0 o0=true at h7;change qA C.cp.ch1 C.cp.cf1 e1 o1=true at h8;change qA C.cp.ch1 C.cp.cf1 e2 o2=true at h9
  simp only [yJ,ble_eq,h7,h8,h9,and_true,Bool.not_eq_true',
   and_eq_false_iff,beq_eq_false_iff_ne]
  refine ⟨h13.2.2,?_⟩
  by_cases h12:e1=e2
  . right;cases hb:blt o1 o2 with
    | false=>rfl
    | true=>rw [blt_eq] at hb;omega
  . left;exact h12
 rw [yp h20,yp (by rw [ble_eq];exact h22)]
 simp
lemma zg1 {C:qa} (lo cnt:ℕ) (ws:W ℕ)
 (h0:zf3 C lo cnt ws=true) {p:zf2}
 (hp:p∈((jC C).drop lo).take cnt) :
 ∃ st1 st2,qS C p st1=some st2:=by
 unfold zf3 at h0
 cases hfold:jy (qS C) (((jC C).drop lo).take cnt) (zcy ws) with
 | none=>rw [hfold] at h0;cases h0
 | some sfin=>exact zM _ hfold p hp
lemma zgy {α : Type*} (L:W α) {i lo cnt:ℕ}
 (hi:i< L.length) (hlo:lo≤ i) (hhi:i< lo+cnt) :
 L[i]'hi∈(L.drop lo).take cnt:=by
 have h1:i - lo< ((L.drop lo).take cnt).length:=by
  rw [List.length_take,List.length_drop];omega
 have h2:((L.drop lo).take cnt)[i - lo]'h1=L[i]'hi:=by
  rw [List.getElem_take,List.getElem_drop];congr 1;omega
 rw [← h2];exact yS h1
lemma zb7 {C:qa} (h1:ja C=true)
 (h2:∀ p∈jC C,∃ st1 st2,qS C p st1=some st2)
 {B:J (K C.N)} (hcard:#B=9) (h0:(0:K C.N)∈B)
 (h3:AddSubgroup.closure (B:Set (K C.N)) = ⊤)
 (hnu:∀ a∈B,∀ b∈B,¬ IsUnit (b - a)):¬ IsValidMod B:=by
 intro hv;have h6:=zga h1 hcard h0 h3 hnu hv;obtain ⟨A,hg,hE2,hE4,hord01,hord12⟩:=ze9 h1 h6;have h5:=zfb h1 hg hE2 hE4 hord01 hord12;rcases h2 _ h5 with ⟨st1,st2,hprof⟩;dsimp only at hE2 hE4 hord01 hord12
 have h4:0< #(A.filter fun x=>x.val%2=0/\x.val%3=0):=by omega
 exact zfo h1 hg rfl rfl rfl rfl rfl rfl hE2 hE4 h4 hprof
lemma no_valid_mod_of_cfg {C:qa} (hvc:ja C=true)
 (ws:W ℕ) (hchk:checkModulus C ws=true)
 {B:J (K C.N)} (hcard:#B=9) (h0:(0:K C.N)∈B)
 (hgen:AddSubgroup.closure (B:Set (K C.N)) = ⊤)
 (hnu:∀ a∈B,∀ b∈B,¬ IsUnit (b - a)):¬ IsValidMod B :=
 zb7 hvc (fun p hp=>by
  unfold checkModulus at hchk
  cases hfold:jy (qS C) (jC C) (zcy ws) with
  | none=>rw [hfold] at hchk;cases hchk
  | some sfin=>exact zM _ hfold p hp) hcard h0 hgen hnu
def w330:W ℕ:=[0x80000280e90280034f21c11280080080080c01011881282791280080c00080081200600401280c00000c01010600401280c00000000c00c00032612a326142b0210001230720ea1281eb3d20c00c30c30c30086131a80e92790602810c00000000600032690280080000280287931280080080c01011280030000000600000000000290000280280000e80000030c01011280612510c00000600400c00000000c00000000000c00000000600000000000610000000000d10000612511400000000000c00000000000000000c00033090600c00081280081280000600080c01280c30c302900801a0cb0080881990880c02690280082533090080081280080080c32690280080000280280031280080080c01011282790c00081200600400c00000600400c00000000c00000000000610000000000d10000612511400000000000c00000000000000000c00030000000000000000c00030400000000000610000000000d10000612511480000000000c00000000000000000c000300306c010,0x180800700d40100600300000c100100106c03d00c1080d400307c0480140300000000c00900600000000000c00600030010600030000100d00030300000000310800680c90080030030d80180140100010390080000c00030030710030030600300030310010010600c10000740d00000000000600030030030d403d0fd0030030140cc0000000000c00600a90010680000000000c00600030080400030030fc0030030300000800c10000210c00c00c00080c00081200031200600600030c10800180640350040140c00600da12825a0000c00600ea2ba1280081280c01881280c35a300b06302906300831300b1a90080881920291910880080c02690280080083d30c30c330900800800812800800800824345a0c3269028008]
set_option maxRecDepth 2000000 in
theorem chk_330:checkModulus cfg330 w330=true:=by decide +kernel
end OMA.MinModulus4PrimeH2
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ _ _ _ _ hc h0 _ hg hnu _ => OMA.MinModulus4PrimeH2.no_valid_mod_of_cfg OMA.MinModulus4PrimeH2.validCfg_330 OMA.MinModulus4PrimeH2.w330 OMA.MinModulus4PrimeH2.chk_330 hc h0 hg hnu
