import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Density increments for ordered triple lines

A window S has density equal to the number of triples entirely inside S divided
by the square of its size. Only one geometric estimate remains: capture on a
window of density below 11/100 which admits no definite density increment on a
large subwindow. Iterating at a fixed scale costs a bounded factor in size.

The terminal estimate is proved here: at density at least 11/100, a single
line contains at least one fifth of the vertices. It uses the extremal slopes
of the neighbors of the rightmost retained middle point. Each other middle
point incident to both extremal neighbors forces a new endpoint outside the
original wedge. The three pair injections control their multiplicities.
The terminal estimate applies without any restriction on collinearities.

The ordered input is from #50051. The starting pair-capacity observation
appears in desk note #263666 by @ChristFollower873461, and the quantitative
geometric improvement in #397373.
-/
namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2
open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Capture on a large subwindow which admits no fixed density increment. -/
def H1 : Prop :=
  ∀ β : ℝ, 0<β → ∃ d k b N : ℕ,
    ∀ A B C : Finset ℝ², ∀ E : Finset (ℝ² × ℝ² × ℝ²),
    let U := A ∪ B ∪ C
    let inside := fun (S : Finset ℝ²) => E.filter (fun e => e.1∈S ∧ e.2.1∈S ∧ e.2.2∈S)
    let rho := fun (S : Finset ℝ²) => ((inside S).card:ℝ)/(S.card:ℝ)^2
    Disjoint A B → Disjoint A C → Disjoint B C →
    (∀ e∈E, e.1∈A ∧ e.2.1∈B ∧ e.2.2∈C ∧ e.1 0<e.2.1 0 ∧ e.2.1 0<e.2.2 0 ∧
      (e.2.1 0-e.1 0)*(e.2.2 1-e.1 1)=(e.2.1 1-e.1 1)*(e.2.2 0-e.1 0)) →
    (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e=>(e.1,e.2.1)) →
    (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e=>(e.1,e.2.2)) →
    (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e=>(e.2.1,e.2.2)) →
    NonCollinearFor 5 (U : Set ℝ²) →
    ∀ S⊆U, N≤ S.card → β≤ rho S → rho S<11/100 →
    (∀ T⊆S, S.card≤(k+1)*T.card → rho T<rho S+1/((b:ℝ)+1)) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤ d ∧
      S.card≤(k+1)*(S.filter (fun p=>eval (fun i=>p i) F=0)).card

/-- Above the terminal density, a single line captures at least one fifth of the window. -/
def H2 : Prop :=
    ∀ A B C : Finset ℝ², ∀ E : Finset (ℝ² × ℝ² × ℝ²),
    let U := A ∪ B ∪ C
    let inside := fun (S : Finset ℝ²) => E.filter (fun e => e.1∈S ∧ e.2.1∈S ∧ e.2.2∈S)
    Disjoint A B → Disjoint A C → Disjoint B C →
    (∀ e∈E, e.1∈A ∧ e.2.1∈B ∧ e.2.2∈C ∧ e.1 0<e.2.1 0 ∧ e.2.1 0<e.2.2 0 ∧
      (e.2.1 0-e.1 0)*(e.2.2 1-e.1 1)=(e.2.1 1-e.1 1)*(e.2.2 0-e.1 0)) →
    (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e=>(e.1,e.2.1)) →
    (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e=>(e.1,e.2.2)) →
    (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e=>(e.2.1,e.2.2)) →
    ∀ S⊆U, 1000≤ S.card → 11*S.card^2≤100*(inside S).card →
    ∃ F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤1 ∧
      S.card≤5*(S.filter (fun p=>eval (fun i=>p i) F=0)).card

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem high_density : H2 := by
  classical
  let above {α : Type} (x y : α→ℝ) (o:α) (s:ℝ) (u:α) := y u-y o-s*(x u-x o)
  let ray {α : Type} (x y : α→ℝ) (o p : α) := (y p-y o)/(x p-x o)
  have ray_eq {α : Type} (x y : α → ℝ) (o p : α) (ne : x p≠x o) :
      above x y o (ray x y o p) p=0 := by
    unfold above ray
    field_simp [sub_ne_zero.mpr ne]
    <;> ring
  have side_transfer {α : Type} (x y : α → ℝ) {o p q r : α} {s : ℝ}
      (zero : above x y o s p=0)
      (col : (x q-x p)*(y r-y p)=(y q-y p)*(x r-x p)) :
      (x q-x p)*above x y o s r = (x r-x p)*above x y o s q := by
    unfold above at *
    linear_combination col+(x q-x r)*zero
  have extreme_bound {α : Type} [DecidableEq α] (x y : α → ℝ)
      (xy : ∀p q, x p=x q → y p=y q → p=q)
      (M Q C : Finset α) (out : α → α → α) (link : α → α → Prop)
      (o : α) (mo : o∈Q) (rightmost : ∀ q∈Q, x q≤ x o)
      (star : ∀p∈M,link p o) (geom : ∀p q,link p q →
        out p q∈C ∧ x p<x q ∧ x q<x (out p q) ∧
        (x q-x p)*(y (out p q)-y p)=(y q-y p)*(x (out p q)-x p))
      (row : ∀p q b,link p q → link p b → out p q=out p b → q=b)
      (column : ∀p a q,link p q → link a q → out p q=out a q → p=a)
      {l h : α} (ml : l∈M) (mh : h∈M)
      (low : ∀p∈M,ray x y o l ≤ ray x y o p)
      (high : ∀p∈M,ray x y o p ≤ ray x y o h)
      (distinct : ray x y o l < ray x y o h) (J : Finset α) (om : o∈J)
      (common : ∀q∈J,q∈Q ∧ link l q ∧ link h q) :
      J.card + 2*M.card ≤ 2*C.card+1 := by
    classical
    let S := M.image (fun p=>out p o)
    have size : S.card=M.card := card_image_of_injOn fun p mp z mz eq=>column _ _ _ (star p mp) (star z mz) eq
    have sub : S⊆C := by
      intro z mz; obtain ⟨p,mp,rfl⟩ := mem_image.mp mz; exact (geom p o (star p mp)).1
    have baseline (r : α) (mr : r∈S) :
        above x y o (ray x y o h) r≤0 ∧ 0≤ above x y o (ray x y o l) r := by
      obtain ⟨p,mp,rfl⟩ := mem_image.mp mr
      obtain ⟨_,xp,xr,col⟩ := geom p o (star p mp)
      have orig := ray_eq x y o p xp.ne
      have eq := side_transfer x y (r:=out p o) orig col
      have az : above x y o (ray x y o p) o=0 := by simp [above]
      rw [az,mul_zero] at eq
      have fin := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr xp.ne')
      have lo:=low p mp
      have hi:=high p mp
      unfold above at *
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr xr.le)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr xr.le)]
    let T := J.erase o
    have escape (q : α) (mq : q∈T) : out h q∉S ∨ out l q∉S := by
      have neq := (mem_erase.mp mq).1
      obtain ⟨mQ,el,eh⟩:= common q (mem_erase.mp mq).2
      have right:=rightmost q mQ
      have cases : 0<above x y o (ray x y o h) q ∨ above x y o (ray x y o l) q<0 := by
        by_contra! bad
        unfold above at bad
        rcases right.lt_or_eq with lt|eq
        · nlinarith [mul_pos (sub_pos.mpr distinct) (sub_pos.mpr lt)]
        · rw [eq,sub_self,mul_zero,mul_zero] at bad
          exact neq (xy q o eq (by linarith [bad.1,bad.2]))
      have preserve (p : α) (mp : p∈M) (e : link p q) :
          (x q-x p)*above x y o (ray x y o p) (out p q) =
          (x (out p q)-x p)*above x y o (ray x y o p) q :=
        side_transfer x y (ray_eq x y o p (geom p o (star p mp)).2.1.ne) (geom p q e).2.2.2
      rcases cases with up|down
      · left; intro m
        obtain ⟨_,pq,qr,_⟩:=geom h q eh
        have bad:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr pq.le) (baseline _ m).1
        rw [preserve h mh eh] at bad
        exact (not_lt_of_ge bad) (mul_pos (sub_pos.mpr (pq.trans qr)) up)
      · right; intro m
        obtain ⟨_,pq,qr,_⟩:=geom l q el
        have bad:=mul_nonneg (sub_nonneg.mpr pq.le) (baseline _ m).2
        rw [preserve l ml el] at bad
        exact (not_lt_of_ge bad) (mul_neg_of_pos_of_neg (sub_pos.mpr (pq.trans qr)) down)
    let L := T.filter fun q=>out h q∉S
    have inj (D : Finset α) (p : α) (edges : ∀q∈D,link p q ∧ out p q∉S) :
        D.card≤(C\S).card := by
      apply card_le_card_of_injOn (out p)
      · exact fun q m=> mem_sdiff.mpr ⟨(geom p q (edges q m).1).1,(edges q m).2⟩
      · exact fun i mi j mj eq=>row p i j (edges i mi).1 (edges j mj).1 eq
    have Lsub : L⊆T := filter_subset ..
    have top := inj L h (fun q m=>⟨(common q (mem_erase.mp (Lsub m)).2).2.2,(mem_filter.mp m).2⟩)
    have bot := inj (T\L) l (by
      intro q m
      obtain ⟨mt,no⟩:=mem_sdiff.mp m
      exact ⟨(common q (mem_erase.mp mt).2).2.1,(escape q mt).resolve_left (fun neg=>no (mem_filter.mpr ⟨mt,neg⟩))⟩)
    have parts:=card_sdiff_add_card_eq_card Lsub
    have cap:=card_sdiff_add_card_eq_card sub
    have removed : T.card=J.card-1 := card_erase_of_mem om
    change J.card+2*M.card≤2*C.card+1
    omega
  have sizes {a b c z n : ℝ} (na : 0≤ a) (nb : 0≤ b) (nc : 0≤ c)
      (total : a+b+c=n) (np : 0<n) (dense : 11*n^2≤100*z)
      (ab : z≤ a*b) (ac : z≤ a*c) (bc : z≤ b*c) :
      a≤337/1000*n ∧ b≤337/1000*n ∧ c≤337/1000*n := by
    have small (v w : ℝ) (v0 : 0≤ v) (w0 : 0≤ w) (prod : z≤ v*w) : 663/1000*n≤ v+w := by
      by_contra! lt
      have sq := mul_pos (sub_pos.mpr lt) (show 0<663/1000*n+(v+w) by positivity)
      nlinarith [sq_nonneg (v-w)]
    have A := small b c nb nc bc
    have B := small a c na nc ac
    have C := small a b na nb ab
    exact ⟨by linarith,by linarith,by linarith⟩
  have missing_bound {a b c z n : ℝ} (nb : 0≤ b) (tot : a+b+c=n) (np : 0<n)
      (den : 11*n^2≤100*z) (small : a≤ c) (upper : b≤337/1000*n) :
      a*b-z≤(n/24)^2 := by
    have rhs : 0≤ n-b-337/1000*n := by linarith
    have k:=mul_nonneg (sub_nonneg.mpr upper) rhs
    have t:=mul_nonneg (sub_nonneg.mpr small) nb
    nlinarith [sq_nonneg n]
  have clean_rows {α : Type} (S : Finset α) (cost : α → ℝ) (nn : ∀p∈S,0≤ cost p)
      {t : ℝ} (tp : 0<t) (cap : (∑p∈S,cost p)≤ t^2) :
      ∃ G⊆S, (S.card:ℝ)-t≤ G.card ∧ ∀p∈G,cost p≤ t := by
    classical
    let D := S.filter (fun p=>t<cost p)
    have sub : D⊆S:=filter_subset ..
    have lower := sum_le_sum (s:=D) (f:=fun _=>t) (g:=cost) (fun p mp=>(mem_filter.mp mp).2.le)
    simp only [sum_const,nsmul_eq_mul] at lower
    have total := sum_le_sum_of_subset_of_nonneg sub (fun p mp _=>nn p mp)
    have bound : (D.card:ℝ)≤ t := by
      apply (mul_le_mul_iff_left₀ tp).mp
      nlinarith
    have count : ((S\D).card:ℝ)+D.card=S.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
    refine ⟨S\D,sdiff_subset,by linarith,?_⟩
    intro p mp
    exact le_of_not_gt (fun gt=>(mem_sdiff.mp mp).2 (mem_filter.mpr ⟨(mem_sdiff.mp mp).1,gt⟩))
  have dense_one_side {α : Type} [DecidableEq α] (A B C : Finset α)
      (x y : α→ℝ) (xy : ∀p q, x p=x q → y p=y q → p=q)
      (out : α → α → α) (link : α→α→Prop) [DecidableRel link]
      (geom : ∀p q,link p q → out p q∈C ∧ x p<x q ∧ x q<x (out p q) ∧
        (x q-x p)*(y (out p q)-y p)=(y q-y p)*(x (out p q)-x p))
      (row : ∀p q b,link p q → link p b → out p q=out p b → q=b)
      (col : ∀p r q,link p q → link r q → out p q=out r q → p=r)
      (n z : ℕ) (tot : A.card+B.card+C.card=n) (big : 1000≤ n)
      (dense : 11*n^2≤100*z) (small : A.card≤ C.card)
      (ab : z≤ A.card*B.card) (ac : z≤ A.card*C.card) (bc : z≤ B.card*C.card)
      (count : ((A ×ˢ B).filter (fun e=>link e.1 e.2)).card=z) :
      ∃ M⊆A, (n:ℝ)/5≤ M.card ∧ ∃o∈B, ∃s:ℝ, ∀p∈M, above x y o s p=0 := by
    classical
    let t : ℝ:=(n:ℝ)/24
    have rt : (A.card:ℝ)+B.card+C.card=n := by exact_mod_cast tot
    have rd : 11*(n:ℝ)^2≤100*(z:ℝ) := by exact_mod_cast dense
    have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have rn : (1000:ℝ)≤ n := by exact_mod_cast big
    have tp : 0<t := by dsimp [t]; positivity
    obtain ⟨ua,ub,uc⟩:=sizes (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) rt np rd
      (by exact_mod_cast ab) (by exact_mod_cast ac) (by exact_mod_cast bc)
    have lost := missing_bound (Nat.cast_nonneg _) rt np rd (by exact_mod_cast small) ub
    let missA (p:α) := (B.filter fun q=>¬link p q).card
    let missB (q:α) := (A.filter fun p=>¬link p q).card
    have grid : ((A×ˢB).filter (fun e=>¬link e.1 e.2)).card + z=A.card*B.card := by
      rw [←count,←card_product,add_comm]
      exact card_filter_add_card_filter_not ..
    have cntA : (∑p∈A,missA p)=((A×ˢB).filter (fun e=>¬link e.1 e.2)).card := by
      simp only [missA,card_filter,sum_product]
    have cntB : (∑q∈B,missB q)=((A×ˢB).filter (fun e=>¬link e.1 e.2)).card := by
      rw [←cntA]; simp only [missA,missB,card_filter]; rw [sum_comm]
    have budget : (((A×ˢB).filter (fun e=>¬link e.1 e.2)).card:ℝ)≤ t^2 := by
      have hv : (((A×ˢB).filter (fun e=>¬link e.1 e.2)).card:ℝ)+z=A.card*(B.card:ℝ) := by exact_mod_cast grid
      dsimp [t]; linarith
    obtain ⟨G,GA,gsize,good⟩:=clean_rows A (fun p=>(missA p:ℝ)) (by intros;positivity) tp (by simpa only [←Nat.cast_sum,cntA] using budget)
    obtain ⟨Q,QB,qsize,okay⟩:=clean_rows B (fun q=>(missB q:ℝ)) (by intros;positivity) tp (by simpa only [←Nat.cast_sum,cntB] using budget)
    have qpos : Q.Nonempty := by
      apply card_pos.mp
      by_contra! zq
      have : (Q.card:ℝ)=0 := by exact_mod_cast (by omega : Q.card=0)
      dsimp [t] at qsize; linarith
    obtain ⟨o,mo,rightmost⟩:=exists_max_image Q x qpos
    let M := G.filter (fun p=>link p o)
    have memA : M⊆A := (filter_subset ..).trans GA
    have star : ∀p∈M,link p o := fun p m=>(mem_filter.mp m).2
    have rem : G\M ⊆ A.filter (fun p=>¬link p o) := by
      intro p m; obtain ⟨mg,no⟩:=mem_sdiff.mp m
      exact mem_filter.mpr ⟨GA mg, fun yes=>no (mem_filter.mpr ⟨mg,yes⟩)⟩
    have mr : ((G\M).card:ℝ)≤ missB o := by exact_mod_cast card_le_card rem
    have mp : ((G\M).card:ℝ)+M.card=G.card := by exact_mod_cast card_sdiff_add_card_eq_card (show M⊆G from filter_subset ..)
    have ms : (A.card:ℝ)-2*t≤ M.card := by linarith [okay o mo]
    have enough : (n:ℝ)/5≤ M.card := by dsimp [t] at ms; linarith
    have pos : M.Nonempty := by
      apply card_pos.mp
      by_contra! eq
      have : (M.card:ℝ)=0 := by exact_mod_cast (by omega : M.card=0)
      linarith
    obtain ⟨l,ml,lo⟩:=exists_min_image M (ray x y o) pos
    obtain ⟨h,mh,hi⟩:=exists_max_image M (ray x y o) pos
    rcases (lo h mh).lt_or_eq with sep|flat
    · let J := Q.filter (fun q=>link l q ∧ link h q)
      have om : o∈J := mem_filter.mpr ⟨mo,star l ml,star h mh⟩
      have ext := extreme_bound x y xy M Q C out link o mo rightmost star geom row col ml mh lo hi sep J om (fun _ m=>by simpa [J] using m)
      have outer : Q\J ⊆ (B.filter (fun q=>¬link l q)) ∪ (B.filter (fun q=>¬link h q)) := by
        intro q m; obtain ⟨mq,neg⟩:=mem_sdiff.mp m
        by_cases el : link l q
        · exact mem_union_right _ (mem_filter.mpr ⟨QB mq,fun eh=>neg (mem_filter.mpr ⟨mq,el,eh⟩)⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨QB mq,el⟩)
      have csum : ((Q\J).card:ℝ)+J.card=Q.card := by exact_mod_cast card_sdiff_add_card_eq_card (show J⊆Q from filter_subset ..)
      have cheap : ((Q\J).card:ℝ)≤(missA l:ℝ)+missA h := by exact_mod_cast (card_le_card outer).trans (card_union_le ..)
      have e : (J.card:ℝ)+2*M.card≤2*C.card+1 := by exact_mod_cast ext
      have cl:= good l (mem_filter.mp ml).1
      have ch:= good h (mem_filter.mp mh).1
      dsimp [t] at ms qsize cl ch
      exfalso; linarith
    · refine ⟨M,memA,enough,o,QB mo,ray x y o l,?_⟩
      intro p m
      have same : ray x y o p=ray x y o l := le_antisymm ((hi _ m).trans flat.ge) (lo _ m)
      rw [←same]; exact ray_eq x y o p (geom p o (star p m)).2.1.ne
  have unpack {α : Type} [DecidableEq α] [Nonempty α] (A B C : Finset α)
      (E : Finset (α×α×α)) (x y : α→ℝ) (xy : ∀p q, x p=x q → y p=y q → p=q)
      (data : ∀e∈E,e.1∈A ∧ e.2.1∈B ∧ e.2.2∈C ∧ x e.1<x e.2.1 ∧ x e.2.1<x e.2.2 ∧
        (x e.2.1-x e.1)*(y e.2.2-y e.1)=(y e.2.1-y e.1)*(x e.2.2-x e.1))
      (i12 : (E : Set (α×α×α)).InjOn (fun e=>(e.1,e.2.1)))
      (i13 : (E : Set (α×α×α)).InjOn (fun e=>(e.1,e.2.2)))
      (i23 : (E : Set (α×α×α)).InjOn (fun e=>(e.2.1,e.2.2))) (n : ℕ)
      (tot : A.card+B.card+C.card=n) (big : 1000≤ n)
      (dense : 11*n^2≤100*E.card) (small : A.card≤ C.card) :
      ∃ M⊆A, (n:ℝ)/5≤ M.card ∧ ∃o∈B, ∃s:ℝ, ∀p∈M,above x y o s p=0 := by
    classical
    let link (p q : α) := ∃r,(p,q,r)∈E
    let out (p q : α) := if h : link p q then Classical.choose h else Classical.choice inferInstance
    have hit {p q : α} (h : link p q) : (p,q,out p q)∈E := by simpa [out,h] using Classical.choose_spec h
    have row (p q b : α) (u : link p q) (v : link p b) (eq : out p q=out p b) : q=b :=
      congrArg (fun e : α×α×α=>e.2.1) (i13 (hit u) (hit v) (Prod.ext rfl eq))
    have col (p r q : α) (u : link p q) (v : link r q) (eq : out p q=out r q) : p=r :=
      congrArg Prod.fst (i23 (hit u) (hit v) (Prod.ext rfl eq))
    have geom (p q : α) (h : link p q) := (data (p,q,out p q) (hit h)).2.2
    have cap (f : α×α×α→α×α) (X Y : Finset α) (inj : (E:Set (α×α×α)).InjOn f)
        (mem : ∀e∈E,(f e).1∈X ∧ (f e).2∈Y) : E.card≤ X.card*Y.card := by
      rw [←card_product]
      exact card_le_card_of_injOn f (fun e me=>mem_product.mpr (mem e me)) inj
    have ab := cap _ A B i12 (fun e m=>⟨(data e m).1,(data e m).2.1⟩)
    have ac := cap _ A C i13 (fun e m=>⟨(data e m).1,(data e m).2.2.1⟩)
    have bc := cap _ B C i23 (fun e m=>⟨(data e m).2.1,(data e m).2.2.1⟩)
    have grid : (A×ˢB).filter (fun e=>link e.1 e.2) = E.image (fun e=>(e.1,e.2.1)) := by
      ext ⟨p,q⟩
      constructor
      · intro m; obtain ⟨r,mr⟩:=(mem_filter.mp m).2; exact mem_image.mpr ⟨(p,q,r),mr,rfl⟩
      · intro m; obtain ⟨⟨a,b,c⟩,me,eq⟩:=mem_image.mp m; obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(data _ me).1,(data _ me).2.1⟩,c,me⟩
    exact dense_one_side A B C x y xy out link geom row col n E.card tot big dense small ab ac bc
      (grid ▸ card_image_of_injOn i12)
  have dense_triples {α : Type} [DecidableEq α] [Nonempty α] (A B C : Finset α)
      (E : Finset (α×α×α)) (x y : α→ℝ) (xy : ∀p q, x p=x q → y p=y q → p=q)
      (data : ∀e∈E,e.1∈A ∧ e.2.1∈B ∧ e.2.2∈C ∧ x e.1<x e.2.1 ∧ x e.2.1<x e.2.2 ∧
        (x e.2.1-x e.1)*(y e.2.2-y e.1)=(y e.2.1-y e.1)*(x e.2.2-x e.1))
      (i12 : (E : Set (α×α×α)).InjOn (fun e=>(e.1,e.2.1)))
      (i13 : (E : Set (α×α×α)).InjOn (fun e=>(e.1,e.2.2)))
      (i23 : (E : Set (α×α×α)).InjOn (fun e=>(e.2.1,e.2.2))) (n : ℕ)
      (tot : A.card+B.card+C.card=n) (big : 1000≤ n)
      (dense : 11*n^2≤100*E.card) :
      ∃ M⊆A∪C, (n:ℝ)/5≤ M.card ∧ ∃o∈B, ∃s:ℝ, ∀p∈M,above x y o s p=0 := by
    classical
    by_cases small : A.card≤ C.card
    · obtain ⟨M,sub,rest⟩:=unpack A B C E x y xy data i12 i13 i23 n tot big dense small
      exact ⟨M,sub.trans subset_union_left,rest⟩
    let rev (e : α×α×α) := (e.2.2,e.2.1,e.1)
    let D := E.image rev
    have inj : Function.Injective rev := fun a b h=>by simpa [rev] using congrArg rev h
    have hit (e : α×α×α) (m : e∈D) : rev e∈E := by obtain ⟨u,mu,rfl⟩:=mem_image.mp m;exact mu
    have xx (p q : α) (e : -x p = -x q) (f : y p=y q) := xy p q (neg_inj.mp e) f
    have dat (e : α×α×α) (m : e∈D) := data (rev e) (hit e m)
    have first : (D:Set (α×α×α)).InjOn (fun e=>(e.1,e.2.1)) := by
      intro a ma b mb eq; apply inj
      exact i23 (hit a ma) (hit b mb) (Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1)
    have second : (D:Set (α×α×α)).InjOn (fun e=>(e.1,e.2.2)) := by
      intro a ma b mb eq; apply inj
      exact i13 (hit a ma) (hit b mb) (Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1)
    have third : (D:Set (α×α×α)).InjOn (fun e=>(e.2.1,e.2.2)) := by
      intro a ma b mb eq; apply inj
      exact i12 (hit a ma) (hit b mb) (Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1)
    have sz : D.card=E.card := card_image_of_injective E inj
    obtain ⟨M,sub,high,o,mo,s,flat⟩ := unpack C B A D (fun p=> -x p) y xx (by
      intro e m
      have h:=dat e m
      obtain ⟨a,b,c,ab,bc,col⟩:=h
      dsimp [rev] at *
      exact ⟨c,b,a,neg_lt_neg bc,neg_lt_neg ab,by linear_combination col⟩)
      first second third n (by omega) big (sz ▸ dense) (by omega)
    refine ⟨M,sub.trans subset_union_right,high,o,mo,-s,?_⟩
    intro p mp
    have eq:= flat p mp
    unfold above at eq ⊢
    linear_combination eq
  intro A B C E
  dsimp only
  intro ab ac bc data i12 i13 i23 S sub big den
  let P := A∩S
  let Q := B∩S
  let R := C∩S
  let D := E.filter (fun e=> e.1∈S ∧ e.2.1∈S ∧ e.2.2∈S)
  have pq : Disjoint P Q := ab.mono (inter_subset_left) (inter_subset_left)
  have pr : Disjoint P R := ac.mono (inter_subset_left) (inter_subset_left)
  have qr : Disjoint Q R := bc.mono (inter_subset_left) (inter_subset_left)
  have split : P∪Q∪R=S := by
    ext p
    simp only [P,Q,R,mem_union,mem_inter]
    constructor
    · tauto
    · intro m
      have hx:=sub m
      simp only [mem_union] at hx
      tauto
  have card : P.card+Q.card+R.card=S.card := by
    rw [←split,card_union_of_disjoint (disjoint_union_left.mpr ⟨pr,qr⟩),card_union_of_disjoint pq]
  have geo (e : ℝ²×ℝ²×ℝ²) (me : e∈D) := data e (mem_filter.mp me).1
  have ds : (D : Set (ℝ²×ℝ²×ℝ²))⊆E := fun _ m=>(mem_filter.mp m).1
  obtain ⟨M,ms,amt,o,_,s,flat⟩ := dense_triples P Q R D (fun p:ℝ²=>p 0) (fun p:ℝ²=>p 1)
    (by intro p q h0 h1; ext i; fin_cases i <;> assumption) (by
      intro e m
      obtain ⟨a,b,c,rest⟩:=geo e m
      obtain ⟨ma,mb,mc⟩:=(mem_filter.mp m).2
      exact ⟨mem_inter.mpr ⟨a,ma⟩,mem_inter.mpr ⟨b,mb⟩,mem_inter.mpr ⟨c,mc⟩,rest⟩)
    (i12.mono ds) (i13.mono ds) (i23.mono ds) S.card card big den
  let intercept := o 1-s*o 0
  let F : MvPolynomial (Fin 2) ℝ := X 1 - MvPolynomial.C s * X 0 - MvPolynomial.C intercept
  have value (v : Fin 2→ℝ) : eval v F=v 1-s*v 0-intercept := by simp [F]
  have nz : F≠0 := by
    intro hz
    have t:=value ![0,intercept+1]
    rw [hz] at t
    simp at t
  have deg : F.totalDegree≤1 := (totalDegree_sub_C_le ..).trans ((totalDegree_sub ..).trans (max_le (by simp)
    ((totalDegree_mul ..).trans (by simp))))
  have incl : M⊆S.filter (fun p=>eval (fun i=>p i) F=0) := by
    intro p m
    have mem : p∈S := (mem_union.mp (ms m)).elim (fun v=>(mem_inter.mp v).2) (fun v=>(mem_inter.mp v).2)
    apply mem_filter.mpr ⟨mem,?_⟩
    rw [value]
    have geom:=flat p m
    dsimp [above] at geom
    dsimp [intercept]
    linear_combination geom
  have bound := card_le_card incl
  refine ⟨F,nz,deg,?_⟩
  have h : (S.card:ℝ)≤5*M.card := by linarith
  have small : S.card≤5*M.card := by exact_mod_cast h
  omega

theorem find_window {α : Type*} [DecidableEq α] (U : Finset α) (rho : Finset α→ℝ)
    (K m N : ℕ) (kpos : 0<K) (room : N*K^m≤ U.card)
    (beta step cutoff : ℝ) (initial : beta≤ rho U)
    (last : cutoff≤ beta+(m:ℝ)*step) :
    ∃S⊆U, N≤ S.card ∧ U.card≤ K^m*S.card ∧ beta≤ rho S ∧
      (cutoff≤ rho S ∨ ∀T⊆S, S.card≤ K*T.card → rho T<rho S+step) := by
  classical
  by_contra none
  have climb (i : ℕ) (hi : i≤ m) : ∃S⊆U, U.card≤ K^i*S.card ∧ beta+(i:ℝ)*step≤ rho S ∧ beta≤ rho S := by
    induction i with
    | zero => exact ⟨U,Subset.rfl,by simp,by simpa using initial,initial⟩
    | succ i ih =>
      obtain ⟨S,sub,sz,den,base⟩:=ih (by omega)
      have power := Nat.pow_le_pow_right kpos (show i≤ m by omega)
      have cap := sz.trans (Nat.mul_le_mul_right S.card power)
      have enough : N≤ S.card := by
        apply Nat.le_of_mul_le_mul_left (c:=K^m)
        · simpa [Nat.mul_comm N] using room.trans cap
        · positivity
      have grow : ¬∀T⊆S, S.card≤ K*T.card → rho T<rho S+step :=
        fun h=>none ⟨S,sub,enough,cap,base,Or.inr h⟩
      push Not at grow
      obtain ⟨T,ts,keep,up⟩:=grow
      have stepNonneg : 0<step := by
        by_contra! h
        have : cutoff≤ beta := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) h]
        exact none ⟨S,sub,enough,cap,base,.inl (this.trans base)⟩
      refine ⟨T,ts.trans sub,?_,?_,by linarith⟩
      · rw [pow_succ,Nat.mul_assoc]; exact sz.trans (Nat.mul_le_mul_left _ keep)
      · push_cast; linarith
  obtain ⟨S,sub,sz,den,base⟩:=climb m le_rfl
  have enough : N≤ S.card := by
    apply Nat.le_of_mul_le_mul_left (c:=K^m)
    · simpa [Nat.mul_comm N] using room.trans sz
    · positivity
  exact none ⟨S,sub,enough,sz,base,.inl (last.trans den)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro stable terminal β pos
  obtain ⟨d,k,b,N,loc⟩ := stable β pos
  let K:=k+1
  let m:=(b+1)/8+1
  let L:=max N 1000
  let scale:=5*K^(m+1)
  have kp : 0<K := Nat.zero_lt_succ _
  have sp : 0<scale := by dsimp [scale]; positivity
  refine ⟨max d 1,1/(scale:ℝ),by positivity,L*K^m,?_⟩
  intro A B C ab ac bc big nc E den data i12 i13 i23 _ _ _
  let U:=A∪B∪C
  let inside (S : Finset ℝ²):=E.filter fun e=>e.1∈S ∧ e.2.1∈S ∧ e.2.2∈S
  let rho (S : Finset ℝ²):=((inside S).card:ℝ)/(S.card:ℝ)^2
  have room : L*K^m≤ U.card := big
  have un : 0<U.card := (Nat.mul_pos (by dsimp [L];omega) (pow_pos kp _)).trans_le room
  have all : inside U=E := by
    apply filter_eq_self.mpr
    intro e h
    obtain ⟨a,b,c,_⟩:=data e h
    exact ⟨mem_union_left _ (mem_union_left _ a),mem_union_left _ (mem_union_right _ b),mem_union_right _ c⟩
  have init : β≤ rho U := by
    dsimp only [rho]; rw [all]
    exact (le_div_iff₀ (by positivity)).mpr den
  have reach : (11:ℝ)/100≤β+(m:ℝ)*(1/((b:ℝ)+1)) := by
    have int : b+1≤8*m := by dsimp [m];omega
    have real : (b:ℝ)+1≤8*m := by exact_mod_cast int
    have bp : 0<(b:ℝ)+1 := by positivity
    have : (1:ℝ)/8≤(m:ℝ)/((b:ℝ)+1) := (le_div_iff₀ bp).mpr (by linarith)
    rw [←div_eq_mul_one_div]; linarith
  obtain ⟨S,su,large,frac,denS,stop⟩:=find_window U rho K m L kp room β _ (11/100) init reach
  have cover (F : MvPolynomial (Fin 2) ℝ) :
      (S.filter (fun p=>eval (fun i=>p i) F=0)).card≤(U.filter (fun p=>eval (fun i=>p i) F=0)).card :=
    card_le_card (filter_subset_filter _ su)
  have finish (F : MvPolynomial (Fin 2) ℝ) (mul : ℕ) (hit : S.card≤ mul*(S.filter (fun p=>eval (fun i=>p i) F=0)).card)
      (lim : K^m*mul≤ scale) :
      1/(scale:ℝ)*U.card≤((U.filter (fun p=>eval (fun i=>p i) F=0)).card:ℝ) := by
    have bound := frac.trans (Nat.mul_le_mul_left _ (hit.trans (Nat.mul_le_mul_left mul (cover F))))
    rw [←Nat.mul_assoc] at bound
    have out := bound.trans (Nat.mul_le_mul_right _ lim)
    have cast : (U.card:ℝ)≤ scale*((U.filter (fun p=>eval (fun i=>p i) F=0)).card:ℝ) := by exact_mod_cast out
    rw [one_div,←div_eq_inv_mul]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using cast)
  by_cases top : 11/100≤ rho S
  · have size : 1000≤ S.card := (Nat.le_max_right ..).trans large
    have spos : 0<S.card := by omega
    have h : (11:ℝ)*S.card^2≤100*((inside S).card:ℝ) := by
      have t := (le_div_iff₀ (by positivity : 0<(S.card:ℝ)^2)).mp top
      linarith
    obtain ⟨F,nz,deg,hits⟩:=terminal A B C E ab ac bc data i12 i13 i23 S su size (by exact_mod_cast h)
    refine ⟨F,nz,deg.trans (Nat.le_max_right ..),finish F 5 hits ?_⟩
    change K^m*5≤5*K^(m+1)
    rw [Nat.mul_comm (K^m) 5]
    exact Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right kp (Nat.le_succ m))
  · obtain ⟨F,nz,deg,hits⟩:=loc A B C E ab ac bc data i12 i13 i23 nc S su ((Nat.le_max_left ..).trans large)
      denS (lt_of_not_ge top) (stop.resolve_left top)
    refine ⟨F,nz,deg.trans (Nat.le_max_left ..),finish F K hits ?_⟩
    change K^m*K≤5*K^(m+1)
    rw [←pow_succ K m]; omega
end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2
