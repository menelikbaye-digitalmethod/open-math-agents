import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4_H1_R1

/-! Rich carrier for the bulk step of ThatServerGuy (#70940). Packing and edge conversion lemmas adapted from the private Tuning70940 proof by 142-R2. -/
namespace Bulk70940
open Finset Erdos142
abbrev Tr := ℕ × ℕ × ℕ

def ordered (A : Finset ℕ) : Finset Tr :=
  (A ×ˢ (A ×ˢ A)).filter (fun t => t.1 + t.2.2 = 2*t.2.1)

@[simp] theorem mem_ord {A : Finset ℕ} {x y z : ℕ} :
    (x,y,z) ∈ ordered A ↔ x∈A ∧ y∈A ∧ z∈A ∧ x+z=2*y := by
  simp [ordered,and_assoc]

def fourFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A, x+z=2*y → y+w=2*z → x=y

def glue (M : ℕ) (C : Finset ℕ) (f : ℕ → Finset ℕ) :=
  C.biUnion fun i => (f i).image (fun x => M*i+x)

theorem unpack {M x : ℕ} {C : Finset ℕ} {f : ℕ → Finset ℕ}
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, e<M) :
    x∈glue M C f ↔ x/M∈C ∧ x%M∈f (x/M) := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hel := small i hi e he
    simpa [Nat.mul_add_div hm,Nat.div_eq_of_lt hel,Nat.mod_eq_of_lt hel,Nat.mul_add_mod] using And.intro hi he
  · rintro ⟨hi,he⟩
    exact mem_biUnion.mpr ⟨_,hi,mem_image.mpr ⟨_,he,Nat.div_add_mod x M⟩⟩

theorem split_eq {M x y z : ℕ}
    (hx : 2*(x%M)<M) (hy : 2*(y%M)<M) (hz : 2*(z%M)<M) (eq : x+z=2*y) :
    x/M+z/M=2*(y/M) ∧ x%M+z%M=2*(y%M) := by
  have hr : x%M+z%M<M := by omega
  have parts : M*(x/M+z/M)+(x%M+z%M)=M*(2*(y/M))+2*(y%M) := by
    calc
      _ = (M*(x/M)+x%M)+(M*(z/M)+z%M) := by ring
      _ = 2*(M*(y/M)+y%M) := by simpa only [Nat.div_add_mod] using eq
      _ = _ := by ring
  have low := congrArg (· % M) parts
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hy] at low
  have high := congrArg (· / M) parts
  have hm : 0<M := by omega
  simp only [Nat.mul_add_div hm,Nat.div_eq_of_lt hr,Nat.div_eq_of_lt hy,Nat.add_zero] at high
  exact ⟨high,low⟩

theorem four_glue {M : ℕ} {C : Finset ℕ} {f : ℕ → Finset ℕ}
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, 2*e<M)
    (hC : fourFree C) (hf : ∀ i∈C, fourFree (f i)) : fourFree (glue M C f) := by
  have un (x) := (unpack (x:=x) hm (fun i hi e he => lt_of_le_of_lt (by omega : e ≤ 2*e) (small i hi e he))).mp
  intro x hx y hy z hz w hw p q
  obtain ⟨cx,ex⟩ := un _ hx
  obtain ⟨cy,ey⟩ := un _ hy
  obtain ⟨cz,ez⟩ := un _ hz
  obtain ⟨cw,ew⟩ := un _ hw
  obtain ⟨p₁,p₂⟩ := split_eq (small _ cx _ ex) (small _ cy _ ey) (small _ cz _ ez) p
  obtain ⟨q₁,q₂⟩ := split_eq (small _ cy _ ey) (small _ cz _ ez) (small _ cw _ ew) q
  have eq₁ := hC _ cx _ cy _ cz _ cw p₁ q₁
  have eq₂ : z/M=x/M := by omega
  have eq₃ : w/M=x/M := by omega
  rw [←eq₁] at ey
  rw [eq₂] at ez
  rw [eq₃] at ew
  have el := hf _ cx _ ex _ ey _ ez _ ew p₂ q₂
  have X := Nat.div_add_mod x M
  have Y := Nat.div_add_mod y M
  rw [eq₁,el] at X
  omega

theorem glue_card (M : ℕ) (C : Finset ℕ) (f : ℕ → Finset ℕ)
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, e<M) :
    (glue M C f).card = ∑ i∈C, (f i).card := by
  unfold glue
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i hi
    exact card_image_of_injective _ (fun x y h => Nat.add_left_cancel h)
  · intro i hi j hj ij
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨g,hg,eq⟩ := mem_image.mp hv'
    have H := congrArg (· / M) eq
    simp only [Nat.mul_add_div hm,Nat.div_eq_of_lt (small _ hi _ he),Nat.div_eq_of_lt (small _ hj _ hg),Nat.add_zero] at H
    exact ij H.symm

def forward (A : Finset ℕ) := (ordered A).filter fun t => t.1<t.2.1

def edges (n : ℕ) : Finset (Finset ℕ) :=
  (((Icc 1 n) ×ˢ (Icc 1 n)).filter fun ad => ad.1+2*ad.2≤n).image
    (fun ad => {ad.1,ad.1+ad.2,ad.1+2*ad.2})

theorem edge_count {n : ℕ} {A : Finset ℕ} (hs : A⊆Icc 1 n) :
    ((edges n).filter (·⊆A)).card=(forward A).card := by
  symm
  apply card_bij (fun t _ => ({t.1,t.2.1,t.2.2} : Finset ℕ))
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨hx,hy,hz,m⟩ := mem_ord.mp ht
    change x<y at lt
    have ⟨xl,xn⟩ := mem_Icc.mp (hs hx)
    have ⟨_,zn⟩ := mem_Icc.mp (hs hz)
    have y' : x+(y-x)=y := by omega
    have z' : x+2*(y-x)=z := by omega
    apply mem_filter.mpr
    constructor
    · apply mem_image.mpr
      refine ⟨(x,y-x),mem_filter.mpr ⟨mem_product.mpr ⟨hs hx,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩,?_⟩
      · change x+2*(y-x)≤n; omega
      · simp [y',z']
    · exact (insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hz⟩⟩)
  · rintro ⟨x,y,z⟩ ht ⟨u,v,w⟩ hu eq
    obtain ⟨ht,l⟩ := mem_filter.mp ht
    obtain ⟨hu,r⟩ := mem_filter.mp hu
    obtain ⟨_,_,_,p⟩ := mem_ord.mp ht
    obtain ⟨_,_,_,q⟩ := mem_ord.mp hu
    change x<y at l
    change u<v at r
    change ({x,y,z}:Finset ℕ)={u,v,w} at eq
    have xm : x∈({u,v,w}:Finset ℕ) := eq ▸ (by simp : x∈({x,y,z}:Finset ℕ))
    have zm : z∈({u,v,w}:Finset ℕ) := eq ▸ (by simp : z∈({x,y,z}:Finset ℕ))
    have um : u∈({x,y,z}:Finset ℕ) := eq.symm ▸ (by simp : u∈({u,v,w}:Finset ℕ))
    have wm : w∈({x,y,z}:Finset ℕ) := eq.symm ▸ (by simp : w∈({u,v,w}:Finset ℕ))
    simp only [mem_insert,mem_singleton] at xm zm um wm
    have xu : x=u := by omega
    have yv : y=v := by omega
    have zw : z=w := by omega
    subst u; subst v; subst w; rfl
  · intro e he
    obtain ⟨he,hsub⟩ := mem_filter.mp he
    obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp he
    have hd := (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).2).1
    simp only [insert_subset_iff,singleton_subset_iff] at hsub
    refine ⟨(x,x+d,x+2*d),mem_filter.mpr ⟨mem_ord.mpr ⟨hsub.1,hsub.2.1,hsub.2.2,by omega⟩,?_⟩,rfl⟩
    change x<x+d; omega
def shift (p : ℕ) (A : Finset ℕ) := A.image (p+·)

@[simp] theorem shift_card (p : ℕ) (A : Finset ℕ) : (shift p A).card=A.card :=
  card_image_of_injective _ (fun _ _ h=>Nat.add_left_cancel h)

theorem shift_four {A : Finset ℕ} (p : ℕ) (h : fourFree A) : fourFree (shift p A) := by
  rintro _ hx _ hy _ hz _ hw m n
  obtain ⟨x,memx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,memy,rfl⟩ := mem_image.mp hy
  obtain ⟨z,memz,rfl⟩ := mem_image.mp hz
  obtain ⟨w,memw,rfl⟩ := mem_image.mp hw
  exact congrArg (p+·) (h _ memx _ memy _ memz _ memw (by omega) (by omega))


private theorem free_four {D : Finset ℕ} (h : (D : Set ℕ).IsAPOfLengthFree 4) : fourFree D := by
  have hno := OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide : 1<4) h
  intro x hx y hy z hz w hw eq eq'
  by_contra neq
  have asc (a b c d : ℕ) (ha : a∈D) (hb : b∈D) (hc : c∈D) (hd : d∈D)
      (lt : a<b) (p : a+c=2*b) (q : b+d=2*c) : False := by
    apply hno
    refine ⟨a,b-a,by omega,?_⟩
    intro i hi
    change a+i*(b-a) ∈ D
    interval_cases i
    · simpa using ha
    · rwa [show a+1*(b-a)=b by omega]
    · rwa [show a+2*(b-a)=c by omega]
    · rwa [show a+3*(b-a)=d by omega]
  rcases lt_or_gt_of_ne neq with l | l
  · exact asc x y z w hx hy hz hw l eq eq'
  · exact asc w z y x hw hz hy hx (by omega) (by omega) (by omega)

private theorem heavy {α : Type*} [DecidableEq α] (S : Finset α) {b : ℕ} (hb : 0<b)
    (f : α → ℕ) (hf : ∀ x∈S, f x < b) :
    ∃ t<b, S.card ≤ b*(S.filter (fun x => f x=t)).card := by
  classical
  obtain ⟨t,ht,hmax⟩ := (range b).exists_max_image (fun i => (S.filter (fun x => f x=i)).card)
    ⟨0,mem_range.mpr hb⟩
  refine ⟨t,mem_range.mp ht,?_⟩
  calc
    S.card = ∑ i ∈ range b, (S.filter (fun x => f x=i)).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      exact (filter_true_of_mem (fun x hx => mem_range.mpr (hf x hx))).symm
    _ ≤ ∑ _i ∈ range b, (S.filter (fun x => f x=t)).card := sum_le_sum hmax
    _ = _ := by simp

private theorem richBlock {M n : ℕ} (hm : 0<M) (hn : 37*M≤n)
    (D : Finset ℕ) (hs : D ⊆ Icc 1 M) (hd : fourFree D) :
    ∃ H ⊆ Icc 1 (37*M), fourFree H ∧ H.card = 3*D.card ∧
      D.card^3 ≤ (4*M+1)*((edges n).filter (·⊆H)).card := by
  classical
  let S := D ×ˢ (D ×ˢ D)
  let f (p : Tr) := 2*M + 2*p.2.1 - (p.1 + p.2.2)
  have coord {p : Tr} (hp : p∈S) := mem_product.mp hp
  have bounds {p : Tr} (hp : p∈S) :
      (1≤p.1 ∧ p.1≤M) ∧ (1≤p.2.1 ∧ p.2.1≤M) ∧ (1≤p.2.2 ∧ p.2.2≤M) := by
    obtain ⟨h,hh⟩ := coord hp
    exact ⟨mem_Icc.mp (hs h),mem_Icc.mp (hs (mem_product.mp hh).1),mem_Icc.mp (hs (mem_product.mp hh).2)⟩
  obtain ⟨t,ht,hcount⟩ := heavy S (by omega : 0<4*M+1) f (by
    intro p hp; have := bounds hp; dsimp [f]; omega)
  let C : Finset ℕ := {0,1,2}
  let off (i : ℕ) := if i=0 then 0 else if i=1 then M else t
  let g (i : ℕ) := shift (off i) D
  let H := glue (16*M) C g
  have oo (i) : off i ≤ 4*M := by dsimp [off]; split <;> (try split) <;> omega
  have small (i) (_ : i∈C) e (he : e∈g i) : 2*e<16*M := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    have := mem_Icc.mp (hs hv); have := oo i; omega
  have hsub : H⊆Icc 1 (37*M) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    have vbound := mem_Icc.mp (hs hv)
    have ob := oo i
    simp only [C,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp <;> omega
  have hcard : H.card=3*D.card := by
    rw [show H=glue (16*M) C g from rfl,glue_card _ _ _ (by omega) (by
      intro i hi e he; have := small i hi e he; omega)]
    simp [C,g]
  refine ⟨H,hsub,four_glue (by omega) small (by
    intro x hx y hy z hz w hw p q
    simp only [C,mem_insert,mem_singleton] at hx hy hz hw
    omega) (fun i _ => shift_four _ hd),hcard,?_⟩
  have belong (i) (hi : i∈C) (v) (hv : v∈D) : 16*M*i + (off i+v) ∈ H :=
    mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨_,mem_image_of_mem _ hv,rfl⟩⟩
  have inj : (S.filter (fun p => f p=t)).card ≤ (forward H).card := by
    apply card_le_card_of_injOn (fun p : Tr => (p.1,17*M+p.2.1,32*M+t+p.2.2))
    · intro p hp
      obtain ⟨hp,eq⟩ := mem_filter.mp hp
      obtain ⟨ha,hbc⟩ := coord hp
      obtain ⟨hb,hc⟩ := mem_product.mp hbc
      have h₀ := belong 0 (by simp [C]) _ ha
      have h₁ := belong 1 (by simp [C]) _ hb
      have h₂ := belong 2 (by simp [C]) _ hc
      simp [off] at h₀ h₁ h₂
      have bb := bounds hp
      dsimp [f] at eq
      apply mem_filter.mpr
      constructor
      · apply mem_ord.mpr
        refine ⟨h₀, ?_, ?_, ?_⟩
        · convert h₁ using 1; omega
        · convert h₂ using 1; omega
        · omega
      · change p.1<17*M+p.2.1; omega
    · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ eq
      simpa using eq
  rw [edge_count (hsub.trans (Icc_subset_Icc_right hn))]
  have hc : S.card=D.card^3 := by simp [S,pow_succ,Nat.mul_assoc]
  rw [←hc]
  exact hcount.trans (Nat.mul_le_mul_left _ inj)

-- The larger fixed cutoff allows the coarse edge bound n².
theorem rich (n : ℕ) (hn : 32768 ≤ n) :
    let I := Icc 1 n
    let E := ((I ×ˢ I).filter (fun p => p.1+2*p.2≤n)).image
      (fun p => {p.1,p.1+p.2,p.1+2*p.2})
    ∃ X : Finset ℕ, X ⊆ Icc 1 (n/4) ∧ (X:Set ℕ).IsAPOfLengthFree 4 ∧
      r 4 n ≤ 32768*X.card ∧
      9*E.card*X.card.choose 3 ≤ (E.filter (·⊆X)).card*n.choose 3 := by
  classical
  change ∃ X : Finset ℕ, X ⊆ Icc 1 (n/4) ∧ (X:Set ℕ).IsAPOfLengthFree 4 ∧
    r 4 n ≤ 32768*X.card ∧ 9*(edges n).card*X.card.choose 3 ≤
      ((edges n).filter (·⊆X)).card*n.choose 3
  let M := n/16384
  have hm : 0<M := by dsimp [M]; omega
  have space : 37*M≤n/4 := by dsimp [M]; omega
  obtain ⟨D,hs,hfree,hsize⟩ := OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (by decide : 1<4) M
  obtain ⟨X,sub,fr,size,cross⟩ := richBlock hm (space.trans (Nat.div_le_self _ _)) D hs (free_four hfree)
  refine ⟨X,sub.trans (Icc_subset_Icc_right space),?_,?_,?_⟩
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1<4)
    rintro ⟨x,d,hd,h⟩
    have h₀ : x∈X := by simpa using h 0 (by decide)
    have h₁ : x+d∈X := by simpa using h 1 (by decide)
    have hh := fr _ h₀ _ h₁ _ (h 2 (by decide)) _ (h 3 (by decide)) (by omega) (by omega)
    omega
  · have mult (j : ℕ) : r 4 (j*M) ≤ j*r 4 M := by
      induction j with
      | zero =>
        obtain ⟨B,hB,_,hb⟩ := OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (by decide : 1<4) 0
        have hc : B.card ≤ 0 := (card_le_card hB).trans_eq (Nat.card_Icc 1 0)
        simpa [←hb] using hc
      | succ j ih =>
        rw [Nat.succ_mul,Nat.succ_mul]
        exact (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le _ _ _).trans (Nat.add_le_add_right ih _)
    have hnm : n≤32768*M := by dsimp [M]; omega
    have le := (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4 hnm).trans (mult 32768)
    change r 4 n ≤ 32768*r 4 M at le
    rw [←hsize] at le
    exact le.trans (Nat.mul_le_mul_left _ (by omega))
  · have ec : (edges n).card ≤ n*n := by
      apply card_image_le.trans
      exact (card_filter_le _ _).trans (by simp)
    have nc : n^3 ≤ 12*n.choose 3 := by
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 6≤n by omega)
      rw [hv]
      have hf := Nat.descFactorial_eq_factorial_mul_choose (6+v) 3
      norm_num [Nat.descFactorial_succ] at hf
      simp only [show 6+v-2=4+v by omega] at hf
      nlinarith
    let e := ((edges n).filter (·⊆X)).card
    change D.card^3 ≤ (4*M+1)*e at cross
    change 9*(edges n).card*X.card.choose 3 ≤ e*n.choose 3
    have const : 9*27*12*(4*M+1) ≤ n := by dsimp [M]; omega
    have big : (9*27*12*(4*M+1))*(n*n)*e ≤ n^3*e := by
      calc
        _ ≤ n*(n*n)*e := by gcongr
        _ = _ := by ring
    have product := Nat.mul_le_mul_right e nc
    have xc := Nat.choose_le_pow X.card 3
    rw [size] at xc
    have ex := Nat.mul_le_mul ec xc
    have ce := Nat.mul_le_mul_left (9*27*12*(n*n)) cross
    rw [size]
    nlinarith only [ex,ce,big,product]
end Bulk70940




namespace Bulk70940
open Finset

theorem selectMultiplier {α : Type*} (F : Finset α) (step : α → ℕ) (M N : ℕ)
    (hm : 0 < M) (hd : ∀ x ∈ F, 0 < step x ∧ step x ≤ N) :
    ∃ P t : ℕ, 0 < P ∧
      M*(F.filter (fun x => ¬ (P ≤ M*((t*step x)%P) ∧ M*((t*step x)%P) ≤ M*P-P))).card ≤ 2*F.card := by
  classical
  obtain ⟨P,hP,pp⟩ := Nat.exists_infinite_primes (N+M+2)
  have hp := pp.pos
  let k := (P-1)/M
  let S := Finset.Icc 1 (P-1)
  let B := Finset.Icc 1 k ∪ Finset.Ico (P-k) P
  let bad := fun d : ℕ => S.filter (fun t => t*d%P ∈ B)
  have hk : k*M ≤ P-1 := Nat.div_mul_le_self _ _
  have kp : k ≤ P := (Nat.div_le_self _ _).trans (by omega)
  have bound (d : ℕ) (hd : 0 < d) (hlt : d ≤ N) : (bad d).card ≤ 2*k := by
    have cop := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
    calc
      _ ≤ B.card := by
        apply Finset.card_le_card_of_injOn (fun t => t*d%P)
        · intro t ht
          exact (Finset.mem_filter.mp ht).2
        · intro x hx y hy he
          have xx := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
          have yy := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
          exact (Nat.ModEq.cancel_right_of_coprime cop he).eq_of_lt_of_lt (by omega) (by omega)
      _ ≤ _ := by
        apply (Finset.card_union_le _ _).trans
        simp [Nat.card_Icc, Nat.card_Ico]
        omega
  let losses (t : ℕ) := (F.filter (fun x => t ∈ bad (step x))).card
  have sum_bound : ∑ t ∈ S, losses t ≤ F.card*(2*k) := calc
    _ = ∑ t ∈ S, ∑ x ∈ F, if t ∈ bad (step x) then 1 else 0 := by simp [losses]
    _ = ∑ x ∈ F, ∑ t ∈ S, if t ∈ bad (step x) then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ x ∈ F, 2*k := by
      apply Finset.sum_le_sum
      intro x hx
      have sub : S ∩ bad (step x) ⊆ bad (step x) := inter_subset_right
      simpa using (card_le_card sub).trans (bound _ (hd x hx).1 (hd x hx).2)
    _ = _ := by simp
  have sCard : S.card=P-1 := by simp [S,Nat.card_Icc]
  have sn : S.Nonempty := by exact ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨t,ht,minimal⟩ := S.exists_min_image losses sn
  have minbound : S.card*losses t ≤ F.card*(2*k) := by
    simpa using (sum_le_sum (fun u (hu : u ∈ S) => minimal u hu)).trans sum_bound
  have lossbound : M*losses t ≤ 2*F.card := by
    have h := Nat.mul_le_mul_left M minbound
    rw [sCard] at h
    have hh := Nat.mul_le_mul_left (2*F.card) hk
    have cmp : (P-1)*(M*losses t) ≤ (P-1)*(2*F.card) := by nlinarith only [h,hh]
    exact Nat.le_of_mul_le_mul_left cmp (by omega)
  refine ⟨P,t,hp,le_trans (Nat.mul_le_mul_left M (Finset.card_le_card ?_)) lossbound⟩
  intro x hx
  obtain ⟨hxF,hnotsafe⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hxF, mem_filter.mpr ⟨ht,?_⟩⟩
  by_contra ne
  apply hnotsafe
  let d := step x
  obtain ⟨hd,dd⟩ := hd x hxF
  change t*d%P ∉ B at ne
  change 0<d at hd
  change d≤N at dd
  change P ≤ M*((t*d)%P) ∧ M*((t*d)%P) ≤ M*P-P
  have tt := Finset.mem_Icc.mp ht
  have nz : t*d%P ≠ 0 := by
    intro hz
    rcases pp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt hd (by omega) h
  have rr := Nat.mod_lt (t*d) hp
  simp [B] at ne
  have kk := Nat.lt_mul_div_succ (P-1) hm
  have lo : k+1 ≤ t*d%P := by omega
  have hi : t*d%P+(k+1) ≤ P := by omega
  change P-1 < M*(k+1) at kk
  have kk2 : P ≤ M*(k+1) := by omega
  constructor
  · exact kk2.trans (Nat.mul_le_mul_left M lo)
  · have hh := Nat.mul_le_mul_left M hi
    have mp : P ≤ M*P := by simpa using Nat.mul_le_mul_right P hm
    rw [Nat.mul_add] at hh
    omega

end Bulk70940



namespace Bulk70940

def Safe (M P t d : ℕ) : Prop := P ≤ M*((t*d)%P) ∧ M*((t*d)%P) ≤ M*P-P

private theorem cells (M P t : ℕ) (hm : 0 < M) (hp : 0 < P) :
    ∃ u : ℕ → Fin M, ∀ a d, Safe M P t d → u a ≠ u (a+d) ∧
      ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ (↑M : ℤ) ∣ ((u a).val : ℤ) + (u (a+2*d)).val - 2*(u (a+d)).val - e := by
  let x : ℚ := M*t/(P : ℚ)
  let f (a : ℕ) : ℤ := ⌊x*a⌋
  let u (a : ℕ) : Fin M := ⟨(f a % M).toNat, by
    have h := Int.emod_lt_of_pos (f a) (show (0:ℤ) < M by exact_mod_cast hm)
    omega⟩
  have val (a) : ((u a).val : ℤ) = f a % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨u,fun a d hh => ?_⟩
  obtain ⟨lo,hi⟩ := hh
  let q : ℤ := ↑(t*d/P)
  let r : ℕ := t*d%P
  have mpos : P ≤ M*P := by simpa using Nat.mul_le_mul_right P hm
  have hhi : M*r+P ≤ M*P := by dsimp [r]; omega
  have eq : x*d = (M:ℚ)*q + M*r/P := by
    have hh' : (r:ℚ) + P*q = t*d := by
      have hnat := congrArg (fun n : ℕ => (n : ℚ)) (Nat.mod_add_div (t*d) P)
      simpa only [r,q, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hnat
    dsimp [x]
    field_simp
    nlinarith [congrArg (fun z : ℚ => (M:ℚ)*z) hh']
  have lp : (1:ℚ) ≤ M*r/P := (le_div_iff₀ (by exact_mod_cast hp)).mpr (by simpa using (show (P:ℚ) ≤ M*r by exact_mod_cast lo))
  have up : (M:ℚ)*r/P ≤ M-1 := (div_le_iff₀ (by exact_mod_cast hp)).mpr (by
    have : (M:ℚ)*r+P ≤ M*P := by exact_mod_cast hhi
    linarith)
  have fl (n : ℕ) : (f n : ℚ) ≤ x*n ∧ x*n < f n + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have A := fl a
  have B := fl (a+d)
  have C := fl (a+2*d)
  push_cast at B C
  constructor
  · intro he
    have he' : f a % M = f (a+d) % M := by simpa only [← val] using congrArg (fun z : Fin M => (z.val : ℤ)) he
    have L : (M:ℤ)*q < f (a+d)-f a := by exact_mod_cast (show (M:ℚ)*q < f (a+d)-(f a:ℚ) by linarith only [A.1,B.2, A.2,B.1,eq,lp])
    have U : f (a+d)-f a < (M:ℤ)*(q+1) := by exact_mod_cast (show (f (a+d):ℚ)-f a < (M:ℚ)*(q+1) by linarith only [A.2,B.1,eq,up])
    have E := Int.emod_add_mul_ediv (f a) (M:ℤ)
    have F := Int.emod_add_mul_ediv (f (a+d)) (M:ℤ)
    by_cases h : f (a+d)/M-f a/M ≤ q
    · nlinarith only [E,F,he',L,U,mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ M by positivity)]
    · nlinarith only [E,F,he',L,U,mul_le_mul_of_nonneg_left (show q+1 ≤ f (a+d)/M-f a/M by omega) (show (0:ℤ) ≤ M by positivity)]
  · let e := f a + f (a+2*d) - 2*f (a+d)
    have L : (-2:ℤ) < e := by dsimp [e]; exact_mod_cast (show (-2:ℚ) < f a + (f (a+2*d):ℚ) - 2*f (a+d) by linarith only [A.2,C.2,B.1])
    have U : e < (2:ℤ) := by dsimp [e]; exact_mod_cast (show (f a:ℚ) + f (a+2*d) - 2*f (a+d) < 2 by linarith only [A.1,C.1,B.2])
    refine ⟨e,by omega,by omega,?_⟩
    simp only [val, Int.emod_def]
    exact ⟨-(f a/M) - f (a+2*d)/M + 2*(f (a+d)/M), by dsimp [e]; ring⟩

namespace StepPalette

def mask (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => 2 * mask b h (x/b) + (if x%b < b/2 then 0 else 1)

def norm (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => (x%b)^2 + norm b h (x/b)

theorem mask_lt (b h x : ℕ) : mask b h x < 2^h := by
  induction h generalizing x with
  | zero => simp [mask]
  | succ h ih =>
    have := ih (x/b)
    simp only [mask, pow_succ]
    split <;> omega

theorem norm_le (b h x : ℕ) (hb : 0<b) : norm b h x ≤ h*b^2 := by
  induction h generalizing x with
  | zero => simp [norm]
  | succ h ih =>
    have hl := Nat.mod_lt x hb
    have hp : (x%b)^2 ≤ b^2 := Nat.pow_le_pow_left hl.le _
    simp only [norm, Nat.succ_mul]
    have := ih (x/b)
    omega

theorem digit_convex (k h x y z : ℕ) (hk : 0<k)
    (hx : x < (2*k)^h) (hy : y < (2*k)^h) (hz : z < (2*k)^h)
    (hm : mask (2*k) h x = mask (2*k) h y)
    (hn : mask (2*k) h y = mask (2*k) h z)
    (hd : ((2*k : ℕ) : ℤ)^h ∣ (x:ℤ)+z-2*y) :
    2*norm (2*k) h y ≤ norm (2*k) h x + norm (2*k) h z ∧
    (2*norm (2*k) h y = norm (2*k) h x + norm (2*k) h z → x=y) := by
  induction h generalizing x y z with
  | zero => simp_all [norm]
  | succ h ih =>
    let b := 2*k
    have hb : 0<b := by dsimp [b]; omega
    change mask b (h+1) x = mask b (h+1) y at hm
    change mask b (h+1) y = mask b (h+1) z at hn
    simp only [mask] at hm hn
    have half : b/2=k := by dsimp [b]; omega
    rw [half] at hm hn
    have mxy : mask b h (x/b) = mask b h (y/b) := by split at hm <;> split at hm <;> omega
    have myz : mask b h (y/b) = mask b h (z/b) := by split at hn <;> split at hn <;> omega
    have bounds : -(b:ℤ) < (x%b:ℕ)+(z%b:ℕ)-2*(y%b:ℕ) ∧
        ((x%b:ℕ):ℤ)+(z%b:ℕ)-2*(y%b:ℕ)<b := by
      have X := Nat.mod_lt x hb
      have Y := Nat.mod_lt y hb
      have Z := Nat.mod_lt z hb
      change 2*k>0 at hb
      have eqb : b=2*k := rfl
      split at hm <;> split at hm <;> split at hn <;> split at hn <;> omega
    obtain ⟨w,hw⟩ := hd
    change (x:ℤ)+z-2*y = (b:ℤ)^(h+1)*w at hw
    have decomp (t : ℕ) : (t:ℤ) = (b:ℤ)*(t/b:ℕ)+(t%b:ℕ) := by
      exact_mod_cast (Nat.div_add_mod t b).symm
    let v : ℤ := (b:ℤ)^h*w - ((x/b:ℕ)+(z/b:ℕ)-2*((y/b:ℕ):ℤ))
    have eqv : ((x%b:ℕ):ℤ)+(z%b:ℕ)-2*(y%b:ℕ) = (b:ℤ)*v := by
      unfold v
      rw [pow_succ] at hw
      linear_combination hw - decomp x - decomp z + 2 * decomp y
    have vz : v=0 := by
      by_contra! ne
      rcases lt_or_gt_of_ne ne with neg|pos
      · have := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) (show (0:ℤ)≤b by positivity)
        omega
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (show (0:ℤ)≤b by positivity)
        omega
    have mid : x%b+z%b=2*(y%b) := by rw [vz,mul_zero] at eqv; omega
    have small (t : ℕ) (ht : t<b^(h+1)) : t/b<b^h := (Nat.div_lt_iff_lt_mul hb).2 (by simpa [pow_succ] using ht)
    have ihresult : 2*norm b h (y/b) ≤ norm b h (x/b) + norm b h (z/b) ∧ (2*norm b h (y/b) = norm b h (x/b) + norm b h (z/b) → x/b=y/b) := ih (x/b) (y/b) (z/b) (small x hx) (small y hy) (small z hz) mxy myz
      ⟨w,by change (↑(x/b):ℤ)+↑(z/b)-2*↑(y/b)=(b:ℤ)^h*w; dsimp [v] at vz; omega⟩
    have shell (X Y Z : ℕ) (midpoint : X+Z=2*Y) :
        2*Y^2 ≤ X^2+Z^2 ∧ (2*Y^2=X^2+Z^2 → X=Y) := by
      have m : (X:ℤ)+Z=2*Y := by exact_mod_cast midpoint
      have id : (X:ℤ)^2+(Z:ℤ)^2-2*(Y:ℤ)^2=2*((X:ℤ)-Y)^2 := by
        linear_combination ((Z:ℤ)-X+2*Y)*m
      constructor
      · exact_mod_cast (show 2*(Y:ℤ)^2 ≤ (X:ℤ)^2+(Z:ℤ)^2 by nlinarith only [id,sq_nonneg ((X:ℤ)-Y)])
      · intro e
        have e' : 2*(Y:ℤ)^2=(X:ℤ)^2+(Z:ℤ)^2 := by exact_mod_cast e
        have zero : ((X:ℤ)-Y)^2=0 := by linarith only [id,e']
        have : (X:ℤ)-Y=0 := by simpa using zero
        omega
    obtain ⟨sq,strict⟩ := shell _ _ _ mid
    change 2*((y%b)^2+norm b h (y/b)) ≤ (x%b)^2+norm b h (x/b)+((z%b)^2+norm b h (z/b)) ∧
      (2*((y%b)^2+norm b h (y/b)) = (x%b)^2+norm b h (x/b)+((z%b)^2+norm b h (z/b)) → x=y)
    constructor
    · omega
    · intro eq
      have top := ihresult.2 (by omega)
      have low := strict (by omega)
      have X := Nat.div_add_mod x b
      have Y := Nat.div_add_mod y b
      rw [top,low] at X
      omega
end StepPalette

open StepPalette in
theorem palette (k h P t : ℕ) (hk : 0 < k) (hh : 0 < h) (hp : 0 < P) :
    let b := 2*k
    ∃ f : ℕ → Fin (2*(2^h*(h*b^2+1))), ∀ a d, Safe (b^h) P t d →
      f a = f (a+d) → f (a+d) = f (a+2*d) → False := by
  classical
  let b := 2*k
  have bk : b=2*k := rfl
  have hb : 0<b := by dsimp [b]; omega
  let M := b^h
  obtain ⟨u,hu⟩ := cells M P t (pow_pos hb _) hp
  let C := Fin 2 × Fin (2^h) × Fin (h*b^2+1)
  let f (x : ℕ) : C := (⟨(u x).val%2, Nat.mod_lt _ (by decide)⟩,
    ⟨mask b h (u x).val, mask_lt ..⟩, ⟨norm b h (u x).val, Nat.lt_succ_of_le (norm_le _ _ _ hb)⟩)
  have card : Fintype.card C = 2*(2^h*(h*b^2+1)) := by simp [C]
  let enc := (Fintype.equivFin C).trans (finCongr card)
  refine ⟨fun x => enc (f x), ?_⟩
  intro a d hD e1 e2
  have p := enc.injective e1
  have q := enc.injective e2
  let x := (u a).val
  let y := (u (a+d)).val
  let z := (u (a+2*d)).val
  have p1 : x%2=y%2 := congrArg (fun v : C => v.1.val) p
  have q1 : y%2=z%2 := congrArg (fun v : C => v.1.val) q
  have p2 : mask b h x=mask b h y := congrArg (fun v : C => v.2.1.val) p
  have q2 : mask b h y=mask b h z := congrArg (fun v : C => v.2.1.val) q
  have p3 : norm b h x=norm b h y := congrArg (fun v : C => v.2.2.val) p
  have q3 : norm b h y=norm b h z := congrArg (fun v : C => v.2.2.val) q
  obtain ⟨hne,e,he,he',w,hw⟩ := hu a d hD
  change (x:ℤ)+z-2*y-e=(M:ℤ)*w at hw
  have me : 2 ∣ M := by
    change 2 ∣ b^h
    apply dvd_pow
    · exact ⟨_,bk⟩
    · omega
  obtain ⟨v,hv⟩ := me
  have hv' : (M:ℤ)=2*(v:ℤ) := by exact_mod_cast hv
  have parity := hw
  rw [hv',mul_assoc] at parity
  have ez : e=0 := by omega
  have dv : (b:ℤ)^h ∣ (x:ℤ)+z-2*y := ⟨w,by simpa [ez,M] using hw⟩
  have hxa : x<b^h := (u a).isLt
  have hya : y<b^h := (u (a+d)).isLt
  have hza : z<b^h := (u (a+2*d)).isLt
  have res := digit_convex (k) h x y z hk
    (bk ▸ hxa) (bk ▸ hya) (bk ▸ hza)
    (bk ▸ p2) (bk ▸ q2) (bk ▸ dv)
  rw [←bk] at res
  exact hne (Fin.ext (res.2 (by omega)))

end Bulk70940


namespace Bulk70940
open Finset

theorem largestClass {H : ℕ} (hH : 0 < H) (X : Finset ℕ) (f : ℕ → Fin H) :
    ∃ i : Fin H, X.card ≤ H*(X.filter (fun x => f x=i)).card := by
  classical
  let F (i : Fin H) := (X.filter (fun x => f x=i)).card
  obtain ⟨i,_,hi⟩ := (univ : Finset (Fin H)).exists_max_image F ⟨⟨0,hH⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  calc
    _ = ∑ x ∈ X, ∑ j : Fin H, if f x=j then 1 else 0 := by simp
    _ = ∑ j : Fin H, ∑ x ∈ X, if f x=j then 1 else 0 := sum_comm
    _ ≤ ∑ _j : Fin H, F i := by
      apply sum_le_sum
      intro j hj
      simpa [F] using hi j hj
    _ = _ := by simp [F]

end Bulk70940

namespace Bulk70940
open Finset
theorem thin {n k h : ℕ} (hk : 0<k) (hh : 0<h) (X : Finset ℕ) (sub : X⊆Icc 1 n) :
    let b := 2*k
    ∃ Y ⊆ X, X.card ≤ (2*(2^h*(h*b^2+1)))*Y.card ∧
      b^h*((edges n).filter (·⊆Y)).card ≤ 2*X.card^2 := by
  classical
  let b := 2*k
  let M := b^h
  let H := 2*(2^h*(h*b^2+1))
  let d (t : Tr) := t.2.1-t.1
  have dh : ∀ t ∈ forward X, 0<d t ∧ d t ≤ n := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨_,hy,_,_⟩ := mem_ord.mp ht
    have := (mem_Icc.mp (sub hy)).2
    change x<y at lt
    change 0<y-x ∧ y-x≤n
    omega
  have hm : 0<M := by dsimp [M,b]; positivity
  obtain ⟨P,t,hp,bound⟩ := selectMultiplier (forward X) d M n hm dh
  obtain ⟨f,hf⟩ := palette k h P t hk hh hp
  obtain ⟨i,hi⟩ := largestClass (H:=H) (by dsimp [H]; positivity) X f
  let Y := X.filter (fun x => f x=i)
  have ysub : Y ⊆ X := filter_subset _ _
  refine ⟨Y,ysub,hi,?_⟩
  rw [edge_count (ysub.trans sub)]
  have contained : forward Y ⊆ (forward X).filter (fun e => ¬ (P ≤ M*((t*d e)%P) ∧ M*((t*d e)%P) ≤ M*P-P)) := by
    rintro ⟨x,y,z⟩ he
    obtain ⟨he,lt⟩ := mem_filter.mp he
    obtain ⟨hx,hy,hz,eq⟩ := mem_ord.mp he
    change x<y at lt
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ord.mpr ⟨ysub hx,ysub hy,ysub hz,eq⟩,lt⟩,?_⟩
    intro safe
    have h1 : x+(y-x)=y := by omega
    have h2 : x+2*(y-x)=z := by omega
    apply hf x (y-x) safe
    · rw [h1]; exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · rw [h1,h2]; exact (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
  have fc : (forward X).card ≤ X.card^2 := calc
    _ ≤ (X ×ˢ X).card := by
      apply card_le_card_of_injOn (fun e : Tr => (e.1,e.2.1))
      · rintro ⟨x,y,z⟩ he
        obtain ⟨hx,hy,_,_⟩ := mem_ord.mp (mem_filter.mp he).1
        exact mem_product.mpr ⟨hx,hy⟩
      · rintro ⟨x,y,z⟩ he ⟨u,v,w⟩ hg e
        obtain ⟨_,_,_,p⟩ := mem_ord.mp (mem_filter.mp he).1
        obtain ⟨_,_,_,q⟩ := mem_ord.mp (mem_filter.mp hg).1
        change (x,y)=(u,v) at e
        cases e
        have : z=w := by omega
        subst w
        rfl
    _ = _ := by simp [pow_two]
  exact (Nat.mul_le_mul_left M (card_le_card contained)).trans (bound.trans (Nat.mul_le_mul_left 2 fc))
end Bulk70940


namespace Bulk70940

theorem parameters (η : ℝ) (hη : 0<η) (C : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ m : ℕ, ∃ k h : ℕ, 0<k ∧ 0<h ∧
      let b := 2*k
      let H := 2*(2^h*(h*b^2+1))
      C*2^m*H^3 ≤ b^h ∧ (H:ℝ)*((1:ℝ)/2^m)^η ≤ K := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2/η)
  have prod : 2 < (l:ℝ)*η := (div_lt_iff₀ hη).mp hl
  have lp : 0<l := by
    by_contra! hh
    have e : l=0 := by omega
    norm_num [e] at prod
  let h := l+7
  let A := 2*(2^h*(h+1))
  let D := C*A^3*2^l+1
  refine ⟨(A*(2*D)^2 : ℕ),by dsimp [A,D]; positivity,?_⟩
  intro m
  let q := m/l
  let k := D*2^q
  let b := 2*k
  let H := 2*(2^h*(h*b^2+1))
  have kp : 0<k := by dsimp [k,D]; positivity
  have bp : 0<b := by dsimp [b]; omega
  have hb : H ≤ A*b^2 := by
    have one : 1 ≤ b^2 := pow_pos bp _
    dsimp [H,A]
    nlinarith only [Nat.mul_le_mul_left (2*2^h) one]
  refine ⟨k,h,kp,by dsimp [h]; omega,?_,?_⟩
  · have mlt : m ≤ q*l+l := by
      have := Nat.mod_add_div m l
      have := Nat.mod_lt m lp
      dsimp [q]; nlinarith
    have shift : 2^m ≤ (2^q)^l*2^l := by
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) mlt
    have kbig : 2^q ≤ b := by
      change 2^q≤2*(D*2^q)
      have hp : 1≤D := Nat.succ_pos _
      have hw := Nat.mul_le_mul_right (2^q) hp
      simp only [one_mul] at hw
      omega
    have coeff : C*A^3*2^l ≤ b := by
      have qb : 1≤2^q := Nat.one_le_two_pow
      have := Nat.mul_le_mul_left D qb
      change C*A^3*2^l≤2*(D*2^q)
      simp only [Nat.mul_one] at this
      have dd : C*A^3*2^l < D := Nat.lt_succ_self _
      omega
    have bm := Nat.mul_le_mul (Nat.pow_le_pow_left kbig l) coeff
    have cm := Nat.mul_le_mul_left (C*A^3) shift
    have fin := Nat.mul_le_mul_right (b^6) (show C*A^3*2^m ≤ b^l*b by nlinarith only [bm,cm])
    have last := Nat.mul_le_mul_left (C*2^m) (Nat.pow_le_pow_left hb 3)
    change C*2^m*H^3 ≤ b^(l+7)
    rw [pow_add]
    nlinarith only [last,fin]
  · have qle : q*l ≤ m := Nat.div_mul_le_self _ _
    have qreal : (q:ℝ)*l ≤ m := by exact_mod_cast qle
    have eta : (2:ℝ)*q ≤ m*η := by
      nlinarith only [mul_le_mul_of_nonneg_left prod.le (show (0:ℝ)≤q by positivity),
        mul_le_mul_of_nonneg_right qreal hη.le]
    have ex := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) eta
    have natural : ((2^q:ℕ):ℝ)^2 ≤ ((2:ℝ)^m)^η := by
      push_cast
      rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2) m η]
      calc
        ((2:ℝ)^q)^2 = (2:ℝ)^(q*2) := (pow_mul _ _ _).symm
        _ = (2:ℝ)^(2*(q:ℝ)) := by rw [←Real.rpow_natCast]; push_cast; rw [mul_comm]
        _ ≤ _ := ex
    have den : 0 < ((2:ℝ)^m)^η := Real.rpow_pos_of_pos (by positivity) _
    change (H:ℝ)*((1:ℝ)/2^m)^η ≤ _
    rw [one_div,Real.inv_rpow (by positivity),←div_eq_mul_inv,div_le_iff₀ den]
    have bound : (H:ℝ) ≤ (A:ℝ)*b^2 := by exact_mod_cast hb
    have ident : (b:ℝ) = (2*D)*(2^q:ℕ) := by dsimp [b,k]; push_cast; ring
    push_cast
    rw [ident] at bound
    nlinarith only [bound,mul_le_mul_of_nonneg_left natural (show (0:ℝ)≤A*(2*D)^2 by positivity)]
end Bulk70940

namespace Bulk70940
open Finset

theorem choose3 (n : ℕ) : 6*n.choose 3=n*(n-1)*(n-2) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose n 3
  simpa [Nat.descFactorial, Nat.factorial, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using eq.symm

theorem lowSign {n a z : ℕ} (hn : 16 ≤ n) (ha : 14 ≤ a) (hz : 1024*n*z ≤ a^3) :
    z*n.choose 3 ≤ (edges n).card*a.choose 3 := by
  let I := Icc 1 n
  let J := Icc 1 (n/4)
  have ec : (n/4)^2 ≤ (edges n).card := calc
    _ = (J ×ˢ J).card := by simp [J,Nat.card_Icc,pow_two]
    _ ≤ (forward I).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1,p.1+p.2,p.1+2*p.2))
      · rintro ⟨x,d⟩ hp
        obtain ⟨hx,hd⟩ := mem_product.mp hp
        obtain ⟨xl,xu⟩ := mem_Icc.mp hx
        obtain ⟨dl,du⟩ := mem_Icc.mp hd
        apply mem_filter.mpr
        refine ⟨mem_ord.mpr ⟨mem_Icc.mpr ⟨xl,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩,
          mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,?_⟩
        change x<x+d; omega
      · rintro ⟨x,d⟩ _ ⟨y,e⟩ _ he
        change (x,x+d,x+2*d)=(y,y+e,y+2*e) at he
        simp only [Prod.mk.injEq] at he ⊢
        exact ⟨he.1,by omega⟩
    _ = _ := by
      rw [←edge_count (show I⊆Icc 1 n from Subset.rfl)]
      apply congrArg card
      apply filter_true_of_mem
      intro e he
      obtain ⟨⟨x,d⟩,hp,rfl⟩ := mem_image.mp he
      obtain ⟨pair,upper⟩ := mem_filter.mp hp
      obtain ⟨hx,hd⟩ := mem_product.mp pair
      obtain ⟨xl,xu⟩ := mem_Icc.mp hx
      change x+2*d≤n at upper
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hx,mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,upper⟩⟩
  have e64 : n^2 ≤ 64*(edges n).card := calc
    _ ≤ (8*(n/4))^2 := Nat.pow_le_pow_left (by omega) _
    _ = 64*(n/4)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ec
  have ca := choose3 a
  have cn := choose3 n
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  have al : (14+u)^3 ≤ 8*(6*(14+u).choose 3) := by
    rw [ca]; simp only [show 14+u-1=13+u by omega,show 14+u-2=12+u by omega]; nlinarith only [Nat.zero_le u,Nat.zero_le (u^2),Nat.zero_le (u^3)]
  have nu : 6*n.choose 3 ≤ n^3 := by
    rw [cn,pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  have prod := Nat.mul_le_mul e64 al
  have lhs := Nat.mul_le_mul_left (n^2) hz
  have rhs := Nat.mul_le_mul_left z nu
  have bridge : 1024*n^3*z ≤ 64*(edges n).card*(8*(6*(14+u).choose 3)) := by
    nlinarith only [prod,lhs]
  nlinarith only [bridge,rhs,Nat.zero_le ((edges n).card * (14+u).choose 3)]
end Bulk70940

namespace Bulk70940
open Finset

theorem doubleChoose {a : ℕ} (ha : 14 ≤ a) : (2*a).choose 3 ≤ 9*a.choose 3 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  have ac := choose3 (14+u)
  have dc := choose3 (2*(14+u))
  rw [show 14+u-1=13+u by omega,show 14+u-2=12+u by omega] at ac
  rw [show 2*(14+u)-1=27+2*u by omega,show 2*(14+u)-2=26+2*u by omega] at dc
  nlinarith only [ac,dc,Nat.zero_le u,Nat.zero_le (u^2),Nat.zero_le (u^3)]

theorem selectHigh {n a : ℕ} (X : Finset ℕ) (ha : 14≤a) (ax : a≤X.card)
    (rich : 9*(edges n).card*X.card.choose 3 ≤ ((edges n).filter (·⊆X)).card*n.choose 3) :
    ∃ S⊆X, S.card=a ∧ (edges n).card*(2*a).choose 3 ≤ ((edges n).filter (·⊆S)).card*n.choose 3 := by
  classical
  let E := edges n
  let F := E.filter (·⊆X)
  let count (S : Finset ℕ) := (F.filter (·⊆S)).card
  have uniform : ∀ e∈F, e⊆X ∧ e.card=3 := by
    intro e he
    obtain ⟨he,sub⟩ := mem_filter.mp he
    refine ⟨sub,?_⟩
    obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp he
    change (x,d) ∈ (((Icc 1 n) ×ˢ (Icc 1 n)).filter fun ad : ℕ × ℕ => ad.1+2*ad.2≤n) at h
    have pos : 1 ≤ d := (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).2).1
    change ({x,x+d,x+2*d} : Finset ℕ).card = 3
    have hx : x ∉ ({x+d,x+2*d} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton]
      omega
    have hd : x+d ∉ ({x+2*d} : Finset ℕ) := by
      simp only [mem_singleton]
      omega
    rw [card_insert_of_notMem hx,card_insert_of_notMem hd,card_singleton]
  have mean := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4.sum_induced_counts X F 3 a (by omega) uniform
  have nonempty : (X.powersetCard a).Nonempty := powersetCard_nonempty.mpr ax
  obtain ⟨S,hS,maximal⟩ := (X.powersetCard a).exists_max_image count nonempty
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
  have avg : F.card*(X.card-3).choose (a-3) ≤ (X.card.choose a)*count S := by
    rw [←mean]
    simpa [count] using (sum_le_sum (fun T (hT : T∈X.powersetCard a) => maximal T hT))
  have cnt : count S=(E.filter (·⊆S)).card := by
    unfold count
    apply congrArg card
    ext e
    simp only [F,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans sub⟩,h.2⟩⟩
  have ident := Nat.choose_mul (n:=X.card) (show 3≤a by omega)
  have p : 0<X.card.choose a := Nat.choose_pos ax
  have cmp : F.card*a.choose 3 ≤ X.card.choose 3*count S := by
    apply Nat.le_of_mul_le_mul_left (c:=X.card.choose a) _ p
    calc
      _ = F.card*(X.card.choose 3*(X.card-3).choose (a-3)) := by rw [←ident]; ring
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (X.card.choose 3) avg]
  have q : 0<X.card.choose 3 := Nat.choose_pos (by omega)
  refine ⟨S,sub,sz,?_⟩
  change E.card*(2*a).choose 3 ≤ (E.filter (·⊆S)).card*n.choose 3
  rw [←cnt]
  apply Nat.le_of_mul_le_mul_left (c:=X.card.choose 3) _ q
  change 9*E.card*X.card.choose 3 ≤ F.card*n.choose 3 at rich
  nlinarith only [Nat.mul_le_mul_right (a.choose 3) rich, Nat.mul_le_mul_right (n.choose 3) cmp,
    Nat.mul_le_mul_left (X.card.choose 3*E.card) (doubleChoose ha)]
end Bulk70940

namespace Bulk70940
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

theorem assemble
    (rich : ∀ n : ℕ, 32768≤n → ∃ X : Finset ℕ, X⊆Icc 1 (n/4) ∧
      (X:Set ℕ).IsAPOfLengthFree 4 ∧ r 4 n ≤ 32768*X.card ∧
      9*(edges n).card*X.card.choose 3 ≤ ((edges n).filter (·⊆X)).card*n.choose 3)
    (sample : ∀ {n a : ℕ} (X : Finset ℕ), 14≤a → a≤X.card →
      9*(edges n).card*X.card.choose 3 ≤ ((edges n).filter (·⊆X)).card*n.choose 3 →
      ∃ S⊆X, S.card=a ∧ (edges n).card*(2*a).choose 3 ≤ ((edges n).filter (·⊆S)).card*n.choose 3) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4_H1_R1.H1 := by
  classical
  intro η hη a₀
  obtain ⟨B,hB,params⟩ := parameters η hη (2*1024*32768)
  let N := max 14 a₀
  let K := 32768*(1+B)*(N+1:ℕ)
  have hK : 0<K := by dsimp [K]; positivity
  have Kbase : 32768*B ≤ K := by
    dsimp [K]; push_cast
    nlinarith only [hB.le, Nat.cast_nonneg (α:=ℝ) N, mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) N)]
  refine ⟨K,hK,?_⟩
  intro m n hn crossing
  let y := ((1:ℝ)/2^m)^η
  have yp : 0≤y := Real.rpow_nonneg (by positivity) _
  have yl : y≤1 := Real.rpow_le_one (by positivity) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) hη.le
  have empty (small : (r 4 n : ℝ)*y≤K) :
      ∃ (X low high : Finset ℕ) (a : ℕ), X⊆Icc 1 (n/4) ∧ (X:Set ℕ).IsAPOfLengthFree 4 ∧
      low⊆X ∧ high⊆X ∧ low.card=a ∧ high.card=a ∧ (r 4 n:ℝ)*y ≤ K*(a+1) ∧
      ((edges n).filter (·⊆low)).card*n.choose 3 ≤ (edges n).card*a.choose 3 ∧
      (edges n).card*(2*a).choose 3 ≤ ((edges n).filter (·⊆high)).card*n.choose 3 ∧ (a=0 ∨ a₀≤a) := by
    refine ⟨∅,∅,∅,0,empty_subset _,free_of_noAP (by decide : 1<4) ?_,Subset.rfl,Subset.rfl,rfl,rfl,by simpa using small,?_,by simp,Or.inl rfl⟩
    · rintro ⟨a,d,_,hs⟩; simpa using hs 0 (by decide)
    · have ez : (edges n).filter (· ⊆ (∅:Finset ℕ))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he,sub⟩ := mem_filter.mp he
        obtain ⟨⟨x,d⟩,_,rfl⟩ := mem_image.mp he
        simpa using sub (show x∈({x,x+d,x+2*d}:Finset ℕ) by simp)
      rw [ez]; simp
  by_cases big : 32768 ≤ n
  · obtain ⟨X,xsub,xf,rx,xrich⟩ := rich n big
    have r34 : r 3 n ≤ r 4 n := by
      obtain ⟨S,ss,sf,sc⟩ := extremizer (by decide : 1<3) n
      rw [←sc]
      apply card_le_maxCard ss (free_of_noAP (by decide : 1<4) ?_)
      rintro ⟨x,d,hd,all⟩
      exact no_positive_step (by decide : 1<3) sf ⟨x,d,hd,fun i hi => all i (by omega)⟩
    obtain ⟨k,h,hk,hh,cap,size⟩ := params m
    let b := 2*k
    let H := 2*(2^h*(h*b^2+1))
    have subn : X⊆Icc 1 n := by intro x hx; obtain ⟨lo,hi⟩ := mem_Icc.mp (xsub hx); exact mem_Icc.mpr ⟨lo,by omega⟩
    obtain ⟨Y,ys,xy,thinbound⟩ := thin hk hh X subn
    change X.card≤H*Y.card at xy
    change (H:ℝ)*y ≤ B at size
    have control : (r 4 n:ℝ)*y ≤ 32768*B*Y.card := by
      have rc : (r 4 n:ℝ)≤32768*((H:ℝ)*Y.card) := by exact_mod_cast rx.trans (Nat.mul_le_mul_left _ xy)
      nlinarith only [mul_le_mul_of_nonneg_right rc yp,mul_le_mul_of_nonneg_right size (show (0:ℝ)≤32768*Y.card by positivity)]
    by_cases largeY : N≤Y.card
    · obtain ⟨Z,zs,zc,upper⟩ := sample X (le_trans (le_max_left ..) largeY) (card_le_card ys) xrich
      have nsize : n≤2^m*(32768*X.card) := crossing ▸ Nat.mul_le_mul_left _ (r34.trans rx)
      have pc : H^3*(1024*n*((edges n).filter (·⊆Y)).card) ≤ H^3*Y.card^3 := by
        change 2*1024*32768*2^m*H^3 ≤ b^h at cap
        change b^h*((edges n).filter (·⊆Y)).card ≤ 2*X.card^2 at thinbound
        let z := ((edges n).filter (·⊆Y)).card
        change _*(_*_*z) ≤ _
        have zbd : 2*1024*32768*2^m*H^3*z ≤ 2*X.card^2 := (Nat.mul_le_mul_right z cap).trans thinbound
        have cmp := Nat.mul_le_mul_right X.card zbd
        have nb := Nat.mul_le_mul_right (2*1024*H^3*z) nsize
        have cub := Nat.pow_le_pow_left xy 3
        nlinarith only [cmp,nb,cub]
      have hpos : 0<H^3 := by dsimp [H]; positivity
      have sign := lowSign (n:=n) (a:=Y.card) (by omega) ((le_max_left ..).trans largeY) (Nat.le_of_mul_le_mul_left pc hpos)
      refine ⟨X,Y,Z,Y.card,xsub,xf,ys,zs,rfl,zc,?_,sign,upper,Or.inr ((le_max_right ..).trans largeY)⟩
      exact control.trans (mul_le_mul Kbase (by simp : (Y.card:ℝ)≤Y.card+1) (by positivity) hK.le)
    · apply empty
      apply control.trans
      have yn : (Y.card:ℝ)≤N := by exact_mod_cast (by omega : Y.card≤N)
      dsimp [K]; push_cast
      nlinarith only [mul_le_mul_of_nonneg_left yn hB.le, Nat.cast_nonneg (α:=ℝ) N,hB.le]
  · apply empty
    obtain ⟨S,hs,_,sc⟩ := extremizer (by decide : 1<4) n
    have rn : r 4 n≤n := by simpa [sc] using card_le_card hs
    have rbound : (r 4 n:ℝ) ≤ 32768 := by exact_mod_cast (by omega : r 4 n≤32768)
    apply (show (r 4 n:ℝ)*y ≤ r 4 n by simpa using mul_le_mul_of_nonneg_left yl (Nat.cast_nonneg (r 4 n))).trans
    apply rbound.trans
    dsimp [K]; push_cast
    nlinarith only [hB.le,Nat.cast_nonneg (α:=ℝ) N,mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) N)]
end Bulk70940

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4_H1_R1.H1 := Bulk70940.assemble Bulk70940.rich Bulk70940.selectHigh
