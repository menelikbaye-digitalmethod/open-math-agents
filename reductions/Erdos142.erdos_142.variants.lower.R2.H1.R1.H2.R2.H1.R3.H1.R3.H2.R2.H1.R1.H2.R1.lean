import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1

/-! Saturate each four-progression-free row, then extract an induced core
with three-term progressions that survive forbidden vertices. In the mixed
incidence problem it suffices to pack a linear number of vertex-disjoint
four-term progressions in these four cores when all nonmonochromatic row
translations have large total discrepancy. Otherwise the discrepancy bound
already gives a progression in the original rows. The converse gives the same positive answer
after changing the two absolute constants. The square-density estimate
uses the ternary lower bound already proved in the ancestor reduction.

Credit: @sarrazola -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R1
open Finset Erdos142
open scoped Classical

private theorem saturate {A : Finset ℕ} {M : ℕ} :
  let Free (A : Finset ℕ) : Prop :=
    ∀ a d : ℕ, 0 < d → ¬∀ i < 4, a+i*d∈A
  let Saturated (M : ℕ) (C : Finset ℕ) : Prop :=
    ∀ x < M, x∉C → ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d∈insert x C
  A ⊆ range M → Free A → ∃ C, A ⊆ C ∧ C ⊆ range M ∧ Free C ∧ Saturated M C := by
  classical
  intro Free Saturated sub free
  let opts := (range M).powerset.filter (fun C => A⊆C ∧ Free C)
  have seed : A∈opts := mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.rfl,free⟩
  obtain ⟨C,hC,top⟩ := exists_max_image opts Finset.card ⟨A,seed⟩
  obtain ⟨bounds,contains,good⟩ := mem_filter.mp hC
  have ins := mem_powerset.mp bounds
  refine ⟨C,contains,ins,good,?_⟩
  intro x hx absent
  by_contra! fail
  have extra : insert x C∈opts := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_range.mpr hx) ins),
      contains.trans (subset_insert ..),?_⟩
    intro a d pos all
    obtain ⟨i,hi,missing⟩ := fail a d pos
    exact missing (all i hi)
  have greater := top _ extra
  rw [card_insert_of_notMem absent] at greater
  omega

private theorem mass_mono {B C : Fin 4 → Finset ℕ} (sub : ∀ j, B j ⊆ C j) :
    (∑ j,(B j).card) ≤ ∑ j,(C j).card :=
  sum_le_sum (fun i _ => card_le_card (sub i))

private theorem run_mono {B C : Fin 4 → Finset ℕ} (sub : ∀ j, B j ⊆ C j) :
  let Run (B : Fin 4 → Finset ℕ) : Prop :=
    let occ (n : ℕ) := n/4 ∈ B ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ a+d=b+c ∧ d-a=3*(c-b) ∧ a%4≠b%4 ∧
      occ a ∧ occ b ∧ occ c ∧ occ d
  Run B → Run C := by
  classical
  intro Run run
  obtain ⟨a,b,c,d,ab,bc,cd,eq,diff,mod,ha,hb,hc,hd⟩ := run
  exact ⟨a,b,c,d,ab,bc,cd,eq,diff,mod,sub _ ha,sub _ hb,sub _ hc,sub _ hd⟩

private theorem budget_loss {M s R q p : ℕ} (lim : s ≤ 4*M) (cap : s ≤ 4*q)
    (excess : (1024*p^2)*(4*M)*R^2 < s^3) :
    p*Nat.sqrt (32*R^2*(1+3*(M/s))) ≤ q := by
  let t := M/s
  let z := Nat.sqrt (32*R^2*(1+3*t))
  have sz : z*z ≤ 32*R^2*(1+3*t) := Nat.sqrt_le _
  have ts : t*s ≤ M := Nat.div_mul_le_self M s
  have line : (1+3*t)*s ≤ 7*M := by nlinarith only [ts,lim]
  have cube : (4*p*z)^2*s ≤ (1024*p^2)*(4*M)*R^2 := calc
    _ = 16*p^2*(z*z)*s := by ring
    _ ≤ 16*p^2*(32*R^2*(1+3*t))*s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left _ sz)
    _ = 512*p^2*R^2*((1+3*t)*s) := by ring
    _ ≤ 512*p^2*R^2*(7*M) := Nat.mul_le_mul_left _ line
    _ ≤ _ := by nlinarith only [Nat.zero_le (p^2*R^2*M)]
  have ss : 4*p*z < s := by
    by_contra! ge
    have big := Nat.mul_le_mul_right s (Nat.pow_le_pow_left ge 2)
    nlinarith only [big,cube,excess]
  change p*z ≤ q
  nlinarith only [ss,cap]

private theorem packing_of_transversal {M q p : ℕ} {U : Fin 4 → Finset ℕ}
    (inside : ∀ j, U j ⊆ range M) :
  let mass (B : Fin 4 → Finset ℕ) :=
    ∑ j,(B j).card
  let Run (B : Fin 4 → Finset ℕ) : Prop :=
    let occ (n : ℕ) := n/4 ∈ B ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ a+d=b+c ∧ d-a=3*(c-b) ∧ a%4≠b%4 ∧
      occ a ∧ occ b ∧ occ c ∧ occ d
  let Pack (U : Fin 4 → Finset ℕ) (q p : ℕ) : Prop :=
    let row (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ P : Finset (Finset ℕ), q ≤ 4*p*P.card ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ S∈P, ∃ a h : ℕ, 0 < h ∧ a%4≠(a+h)%4 ∧ S={a,a+h,a+2*h,a+3*h} ∧
        ∀ n∈S, n/4∈U (row n)
  (∀ F : Fin 4 → Finset ℕ, p*mass F < q → Run (fun j => U j\F j)) → Pack U q p := by
  classical
  intro mass Run Pack survives
  let row (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
  let good (S : Finset ℕ) := ∃ a h : ℕ, 0 < h ∧ a%4≠(a+h)%4 ∧ S={a,a+h,a+2*h,a+3*h} ∧
    ∀ n∈S, n/4∈U (row n)
  let E : Finset (Finset ℕ) := (range (4*M)).powerset.filter good
  let opts : Finset (Finset (Finset ℕ)) := E.powerset.filter (fun (P : Finset (Finset ℕ)) => (P : Set (Finset ℕ)).PairwiseDisjoint id)
  have empty : ∅∈opts := by simp [opts]
  obtain ⟨P,hP,top⟩ := exists_max_image opts Finset.card ⟨∅,empty⟩
  have sub := mem_powerset.mp (mem_filter.mp hP).1
  have separate := (mem_filter.mp hP).2
  have valid {S : Finset ℕ} (hS : S∈P) : good S := (mem_filter.mp (sub hS)).2
  refine ⟨P,?_,separate,fun _ h=>valid h⟩
  by_contra! few
  let V := P.biUnion id
  have ve : V.card ≤ 4*P.card := by
    have each (S : Finset ℕ) (hS : S∈P) : S.card ≤ 4 := by
      obtain ⟨a,h,_,_,rfl,_⟩ := valid hS
      exact card_le_four
    have bd := sum_le_sum (s:=P) each
    simpa only [sum_const,smul_eq_mul,Nat.mul_comm] using
      ((card_biUnion_le (s:=P) (t:=id)).trans bd)
  let F := fun j : Fin 4 => (V.filter (fun n=>row n=j)).image (fun n=>n/4)
  have fs : mass F ≤ V.card := by
    have m := Finset.card_eq_sum_card_fiberwise (s:=V) (t:=univ) (f:=row) (fun _ _=>mem_univ _)
    rw [m]
    exact sum_le_sum (fun j _ => card_image_le)
  have price : p*mass F < q := by
    have b := Nat.mul_le_mul_left p (fs.trans ve)
    nlinarith only [b,few]
  obtain ⟨a,b,c,d,ab,bc,cd,eq,diff,mod,ha,hb,hc,hd⟩ := survives F price
  let S : Finset ℕ := {a,b,c,d}
  have occupied {n : ℕ} (hn : n∈S) : n/4∈U (row n)\F (row n) := by
    rcases (show n=a ∨ n=b ∨ n=c ∨ n=d by simpa [S] using hn) with h|h|h|h
    · simpa only [h] using ha
    · simpa only [h] using hb
    · simpa only [h] using hc
    · simpa only [h] using hd
  have se : S∈E := by
    have dom : S⊆range (4*M) := by
      intro n hn
      have cap := mem_range.mp (inside _ (mem_sdiff.mp (occupied hn)).1)
      exact mem_range.mpr (by omega)
    refine mem_filter.mpr ⟨mem_powerset.mpr dom, a,b-a,by omega,?_,?_,fun n hn=>(mem_sdiff.mp (occupied hn)).1⟩
    · simpa [show a+(b-a)=b by omega] using mod
    · simp only [S,show a+(b-a)=b by omega,show a+2*(b-a)=c by omega,show a+3*(b-a)=d by omega]
  have dis : Disjoint S V := by
    rw [disjoint_left]
    intro n ns nv
    apply (mem_sdiff.mp (occupied ns)).2
    exact mem_image.mpr ⟨n,mem_filter.mpr ⟨nv,rfl⟩,rfl⟩
  have apart {T : Finset ℕ} (tP : T∈P) : Disjoint S T :=
    dis.mono_right (fun n nt => mem_biUnion.mpr ⟨T,tP,nt⟩)
  have fresh : S∉P := by
    intro sp
    exact disjoint_left.mp (apart sp) (show a∈S by simp [S]) (by simp [S])
  have extended : insert S P∈opts := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset se sub),?_⟩
    rw [coe_insert]
    apply separate.insert
    exact fun T tP _=>apart tP
  have bigger := top _ extended
  rw [card_insert_of_notMem fresh] at bigger
  omega

private theorem survives_packing {U F : Fin 4 → Finset ℕ} {q p : ℕ} :
  let mass (B : Fin 4 → Finset ℕ) :=
    ∑ j,(B j).card
  let Run (B : Fin 4 → Finset ℕ) : Prop :=
    let occ (n : ℕ) := n/4 ∈ B ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ a+d=b+c ∧ d-a=3*(c-b) ∧ a%4≠b%4 ∧
      occ a ∧ occ b ∧ occ c ∧ occ d
  let Pack (U : Fin 4 → Finset ℕ) (q p : ℕ) : Prop :=
    let row (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ P : Finset (Finset ℕ), q ≤ 4*p*P.card ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ S∈P, ∃ a h : ℕ, 0 < h ∧ a%4≠(a+h)%4 ∧ S={a,a+h,a+2*h,a+3*h} ∧
        ∀ n∈S, n/4∈U (row n)
  Pack U q p → 4*p*mass F < q → Run (fun j => U j\F j) := by
  classical
  intro mass Run Pack pack cost
  let row (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
  let part := fun (j : Fin 4) => (F j).image (fun n => 4*n+j.val)
  let W := univ.biUnion part
  obtain ⟨P,numerous,dis,valid⟩ := pack
  have small : W.card ≤ mass F :=
    card_biUnion_le.trans (sum_le_sum (fun j _=>card_image_le (s:=F j) (f:=fun n=>4*n+j.val)))
  have chooseRun : ∃ S∈P, Disjoint S W := by
    by_contra! hit
    have one (S : Finset ℕ) (hS : S∈P) : 1 ≤ (S∩W).card := by
      exact Finset.card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hit S hS))
    have pair : (P : Set (Finset ℕ)).PairwiseDisjoint (fun S=>S∩W) := by
      intro A ha B hb ne
      exact (dis ha hb ne).mono inter_subset_left inter_subset_left
    have measured := card_biUnion (s:=P) (t:=fun S=>S∩W) pair
    have subs : P.biUnion (fun S=>S∩W) ⊆ W := by
      intro n hn
      obtain ⟨S,_,mem⟩ := mem_biUnion.mp hn
      exact (mem_inter.mp mem).2
    have cnt := sum_le_sum (s:=P) one
    simp only [sum_const,smul_eq_mul,Nat.mul_one] at cnt
    rw [←measured] at cnt
    have b := Nat.mul_le_mul_left (4*p) (cnt.trans ((card_le_card subs).trans small))
    omega
  obtain ⟨S,hS,avoid⟩ := chooseRun
  obtain ⟨a,h,hp,mod,eq,occ⟩ := valid S hS
  have remain {n : ℕ} (hn : n∈S) : n/4∈U (row n)\F (row n) := by
    refine mem_sdiff.mpr ⟨occ n hn,?_⟩
    intro del
    apply disjoint_left.mp avoid hn
    refine mem_biUnion.mpr ⟨row n,mem_univ _,mem_image.mpr ⟨n/4,del,?_⟩⟩
    dsimp [row]
    omega
  exact ⟨a,a+h,a+2*h,a+3*h,by omega,by omega,by omega,by omega,by omega,mod,
    remain (by simp [eq]),remain (by simp [eq]),remain (by simp [eq]),remain (by simp [eq])⟩

private theorem run_of_alignment {B C : Fin 4 → Finset ℕ} {q p : ℕ}
    (qp : 0 < q) (sub : ∀ j,B j⊆C j) (cap : ∀ j,(C j).card ≤ q)
    (gap : ∀ j, 32*p*(q-(B j).card) ≤ q) :
  let Separated (C : Fin 4 → Finset ℕ) (q p : ℕ) : Prop :=
    ∀ (j : Fin 4) (h : ℕ), h%4≠0 →
      p*q < q + p * ∑ i : Fin 4,
        ((C j).filter (fun x => x+(j.val+i.val*h)/4∉
          C ⟨(j.val+i.val*h)%4,Nat.mod_lt _ (by decide)⟩)).card
  let Run (B : Fin 4 → Finset ℕ) : Prop :=
    let occ (n : ℕ) := n/4 ∈ B ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ a+d=b+c ∧ d-a=3*(c-b) ∧ a%4≠b%4 ∧
      occ a ∧ occ b ∧ occ c ∧ occ d
  ¬Separated C q p → Run B := by
  classical
  intro Separated Run nearby
  let row (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
  obtain ⟨j,h,hmod,hits⟩ : ∃ (j : Fin 4) (h : ℕ), h%4≠0 ∧
      q + p*(∑ i : Fin 4, ((C j).filter (fun x=>x+(j.val+i.val*h)/4∉C (row (j.val+i.val*h)))).card) ≤ p*q := by
    by_contra! ge
    exact nearby (fun k d hd => ge k d hd)
  let J := fun i : Fin 4 => row (j.val+i.val*h)
  let off := fun i : Fin 4 => (j.val+i.val*h)/4
  let miss := fun i : Fin 4 => (C j).filter (fun x=>x+off i∉C (J i))
  let extra := fun i : Fin 4 => (C j).filter (fun x=>x+off i∈C (J i)\B (J i))
  have cheap (i : Fin 4) : 32*p*(extra i).card ≤ q := by
    have emb : (extra i).image (fun x=>x+off i) ⊆ C (J i)\B (J i) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2
    have count := card_le_card emb
    rw [card_image_of_injective _ (fun _ _ e=>Nat.add_right_cancel e),card_sdiff_of_subset (sub _)] at count
    exact (Nat.mul_le_mul_left (32*p) (count.trans (Nat.sub_le_sub_right (cap _) _))).trans (gap _)
  let lost := fun i : Fin 4 => (C j).filter (fun x=>x+off i∉B (J i))
  have per (i : Fin 4) : (lost i).card ≤ (miss i).card+(extra i).card := by
    have inc : lost i⊆miss i∪extra i := by
      intro x hx
      obtain ⟨xc,xb⟩ := mem_filter.mp hx
      by_cases cur : x+off i∈C (J i)
      · exact mem_union_right _ (mem_filter.mpr ⟨xc,mem_sdiff.mpr ⟨cur,xb⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨xc,cur⟩)
    exact (card_le_card inc).trans (card_union_le ..)
  have aggregate : 32*p*(∑ i,(extra i).card) ≤ 4*q := by
    have whole := sum_le_sum (s:=univ) (fun i _=>cheap i)
    rw [←mul_sum (s:=univ) (f:=fun i=>(extra i).card) (a:=32*p)] at whole
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using whole
  have some : ∃ x∈C j, ∀ i : Fin 4, x+off i∈B (J i) := by
    by_contra! bad
    have cover : C j⊆univ.biUnion lost := by
      intro x hx
      obtain ⟨i,no⟩ := bad x hx
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,no⟩⟩
    have sum := sum_le_sum (s:=univ) (fun i _=>per i)
    rw [sum_add_distrib] at sum
    have incl := ((card_le_card cover).trans card_biUnion_le).trans sum
    have upper := (card_le_card (sub j)).trans (cap j)
    have eq := congrArg (fun n=>32*p*n) (Nat.sub_add_cancel upper)
    have budget := gap j
    have compare := card_le_card (sub j)
    change q+p*(∑ i,(miss i).card) ≤ p*q at hits
    have many := Nat.mul_le_mul_left (32*p) (compare.trans incl)
    nlinarith only [hits,many,eq,budget,aggregate,qp]
  obtain ⟨x,_,works⟩ := some
  let a := 4*x+j.val
  have atTerm (i : Fin 4) : (a+i.val*h)/4∈B (row (a+i.val*h)) := by
    have div : (a+i.val*h)/4=x+off i := by dsimp [a,off]; omega
    have idx : row (a+i.val*h)=J i := by apply Fin.ext; dsimp [row,a,J]; omega
    rw [div,idx]
    exact works i
  have he : 0 < h := by omega
  have hm : a%4≠(a+h)%4 := by omega
  refine ⟨a,a+h,a+2*h,a+3*h,by omega,by omega,by omega,by omega,by omega,hm,?_,?_,?_,?_⟩
  · simpa [row] using atTerm 0
  · simpa [row] using atTerm 1
  · simpa [row] using atTerm 2
  · simpa [row] using atTerm 3

/-- The aligned case already has a linear vertex-disjoint packing in the
original rows. Remove any small transversal and put its cost into the deficit
of each row before applying the translation argument. -/
private theorem packing_of_alignment {M q p : ℕ} {B C : Fin 4 → Finset ℕ}
    (qp : 0 < q) (inside : ∀ j, B j⊆range M) (sub : ∀ j,B j⊆C j) (cap : ∀ j,(C j).card ≤ q)
    (gap : ∀ j,64*p*(q-(B j).card) ≤ q) :
  let Separated (C : Fin 4 → Finset ℕ) (q p : ℕ) : Prop :=
    ∀ (j : Fin 4) (h : ℕ), h%4≠0 →
      p*q < q + p * ∑ i : Fin 4,
        ((C j).filter (fun x => x+(j.val+i.val*h)/4∉
          C ⟨(j.val+i.val*h)%4,Nat.mod_lt _ (by decide)⟩)).card
  let Pack (U : Fin 4 → Finset ℕ) (q p : ℕ) : Prop :=
    let row (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ P : Finset (Finset ℕ), q ≤ 4*p*P.card ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ S∈P, ∃ a h : ℕ, 0 < h ∧ a%4≠(a+h)%4 ∧ S={a,a+h,a+2*h,a+3*h} ∧
        ∀ n∈S, n/4∈U (row n)
  ¬Separated C q p → Pack B q (64*p) := by
  classical
  intro Separated Pack nearby
  let mass (B : Fin 4 → Finset ℕ) :=
    ∑ j,(B j).card
  apply packing_of_transversal inside
  intro F cheap
  let D := fun j => B j\F j
  have subD (j : Fin 4) : D j⊆C j := sdiff_subset.trans (sub j)
  apply run_of_alignment qp subD cap _ nearby
  intro j
  have member : (F j).card ≤ mass F := single_le_sum (fun i _=>Nat.zero_le ((F i).card)) (mem_univ j)
  have spent := (Nat.mul_le_mul_left (64*p) member).trans cheap.le
  have counts : (B j).card ≤ (D j).card+(F j).card := card_le_card_sdiff_add_card
  have bc := (card_le_card (sub j)).trans (cap j)
  have bd := card_le_card (show D j⊆B j from sdiff_subset)
  have diff : q-(D j).card ≤ (q-(B j).card)+(F j).card := by omega
  have total := Nat.mul_le_mul_left (64*p) diff
  have allowance := gap j
  nlinarith only [total,allowance,spent]

/-- Retain an induced subrow in which each vertex has a three-term progression
avoiding any prescribed t other vertices. The loss bound is uniform in N. -/
def H1 : Prop :=
  let Rooted (t : ℕ) (U : Finset ℕ) : Prop :=
    ∀ x∈U, ∀ F : Finset ℕ, x∉F → F.card ≤ t →
      ∃ a d : ℕ, 0 < d ∧ a∈U\F ∧ a+d∈U\F ∧ a+2*d∈U\F ∧
        (a=x ∨ a+d=x ∨ a+2*d=x)
  ∀ (N R : ℕ) (A : Finset ℕ), A⊆range N → rothNumberNat N ≤ R → 2 ≤ R → ∀ t : ℕ,
    ∃ U⊆A, A.card ≤ U.card+Nat.sqrt (32*R^2*(1+3*t)) ∧ Rooted t U

/-- Mixed four-term progressions supported on resilient cores of saturated
rows. There must be at least r₄(M)/(4p) pairwise disjoint witnesses. -/
def H2 : Prop :=
  let Rooted (t : ℕ) (U : Finset ℕ) : Prop :=
    ∀ x∈U, ∀ F : Finset ℕ, x∉F → F.card ≤ t →
      ∃ a d : ℕ, 0 < d ∧ a∈U\F ∧ a+d∈U\F ∧ a+2*d∈U\F ∧
        (a=x ∨ a+d=x ∨ a+2*d=x)
  let Free (A : Finset ℕ) : Prop :=
    ∀ a d : ℕ, 0 < d → ¬∀ i < 4, a+i*d∈A
  let Saturated (M : ℕ) (C : Finset ℕ) : Prop :=
    ∀ x < M, x∉C → ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d∈insert x C
  let mass (B : Fin 4 → Finset ℕ) :=
    ∑ j,(B j).card
  let Pack (U : Fin 4 → Finset ℕ) (q p : ℕ) : Prop :=
    let row (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ P : Finset (Finset ℕ), q ≤ 4*p*P.card ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ S∈P, ∃ a h : ℕ, 0 < h ∧ a%4≠(a+h)%4 ∧ S={a,a+h,a+2*h,a+3*h} ∧
        ∀ n∈S, n/4∈U (row n)
  let Separated (C : Fin 4 → Finset ℕ) (q p : ℕ) : Prop :=
    ∀ (j : Fin 4) (h : ℕ), h%4≠0 →
      p*q < q + p * ∑ i : Fin 4,
        ((C j).filter (fun x => x+(j.val+i.val*h)/4∉
          C ⟨(j.val+i.val*h)%4,Nat.mod_lt _ (by decide)⟩)).card
  ∃ p K : ℕ, 2 ≤ p ∧ ∀ (M : ℕ) (C : Fin 4 → Finset ℕ), 0 < M →
    (∀ j, C j⊆range M ∧ (p-1)*r 4 M ≤ p*(C j).card ∧ Free (C j) ∧ Saturated M (C j)) →
    Separated C (r 4 M) p → K*(4*M)*(r 3 (4*M))^2 < (mass C)^3 →
    ∀ (U : Fin 4 → Finset ℕ),
      (∀ j, U j⊆C j ∧ p*((C j).card-(U j).card) ≤ r 4 M ∧ Rooted (M/mass C) (U j)) →
      Pack U (r 4 M) p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1.H2 := by
  classical
  let Free (A : Finset ℕ) : Prop :=
    ∀ a d : ℕ, 0 < d → ¬∀ i < 4, a+i*d∈A
  let Saturated (M : ℕ) (C : Finset ℕ) : Prop :=
    ∀ x < M, x∉C → ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d∈insert x C
  let mass (B : Fin 4 → Finset ℕ) :=
    ∑ j,(B j).card
  let Run (B : Fin 4 → Finset ℕ) : Prop :=
    let occ (n : ℕ) := n/4 ∈ B ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ a+d=b+c ∧ d-a=3*(c-b) ∧ a%4≠b%4 ∧
      occ a ∧ occ b ∧ occ c ∧ occ d
  let Pack (U : Fin 4 → Finset ℕ) (q p : ℕ) : Prop :=
    let row (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ P : Finset (Finset ℕ), q ≤ 4*p*P.card ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ S∈P, ∃ a h : ℕ, 0 < h ∧ a%4≠(a+h)%4 ∧ S={a,a+h,a+2*h,a+3*h} ∧
        ∀ n∈S, n/4∈U (row n)
  let Separated (C : Fin 4 → Finset ℕ) (q p : ℕ) : Prop :=
    ∀ (j : Fin 4) (h : ℕ), h%4≠0 →
      p*q < q + p * ∑ i : Fin 4,
        ((C j).filter (fun x => x+(j.val+i.val*h)/4∉
          C ⟨(j.val+i.val*h)%4,Nat.mod_lt _ (by decide)⟩)).card
  intro extract cert
  obtain ⟨p,K,p2,align⟩ := cert
  refine ⟨64*p,K+1024*p^2,by omega,?_⟩
  intro M B mp near _dense _profile excess
  let q := r 4 M
  let R := r 3 (4*M)
  change (K+1024*p^2)*(4*M)*R^2 < (mass B)^3 at excess
  have ext (j : Fin 4) : ∃ C, B j⊆C ∧ C⊆range M ∧ Free C ∧ Saturated M C :=
    saturate (near j).1 (near j).2.2
  choose C sub inside free maximal using ext
  have bound (j : Fin 4) : (C j).card ≤ q :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1.four_bound_of_steps (inside j) (free j)
  have cap : mass C ≤ 4*q := by
    simpa [mass,Nat.mul_comm] using (sum_le_sum (s:=univ) (g:=fun _ : Fin 4=>q) (fun j _=>bound j))
  have interval : mass C ≤ 4*M := by
    have h (j : Fin 4) : (C j).card ≤ M := by simpa using card_le_card (inside j)
    simpa [mass,Nat.mul_comm] using (sum_le_sum (s:=univ) (g:=fun _ : Fin 4=>M) (fun j _=>h j))
  have growth : mass B ≤ mass C := mass_mono sub
  have cube := Nat.pow_le_pow_left growth 3
  have full : (K+1024*p^2)*(4*M)*R^2 < (mass C)^3 := excess.trans_le cube
  have small : (1024*p^2)*(4*M)*R^2 < (mass C)^3 := by
    nlinarith only [full,Nat.zero_le (K*M*R^2)]
  have usable : K*(4*M)*R^2 < (mass C)^3 := by
    nlinarith only [full,Nat.zero_le (p^2*M*R^2)]
  have pos : 0 < mass C := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at full
  have gap (j : Fin 4) : 64*p*(q-(B j).card) ≤ q := by
    have hb := (card_le_card (sub j)).trans (bound j)
    have h := (near j).2.1
    change (64*p-1)*q ≤ 64*p*(B j).card at h
    have k : 64*p-1+1=64*p := by omega
    have kq := congrArg (fun n=>n*q) k
    have diff := congrArg (fun v=>64*p*v) (Nat.sub_add_cancel hb)
    nlinarith only [diff,h,kq]
  have qpos : 0 < q := by omega
  by_cases separated : Separated C q p
  case neg =>
    have actual := packing_of_alignment qpos (fun j => (near j).1) sub bound gap separated
    have zero : 4*(64*p)*mass (fun _ => ∅) < q := by simpa [mass] using qpos
    simpa only [sdiff_empty] using survives_packing (F:=fun _=>∅) actual zero
  have rlo : rothNumberNat M ≤ R :=
    (rothNumberNat.monotone (show M ≤ 4*M by omega)).trans (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1.roth_le_event _)
  have r2 : 2 ≤ R := by
    have fh : ThreeAPFree ((range 2 : Finset ℕ):Set ℕ) := by
      intro a ha b hb c hc eq
      change a∈range 2 at ha
      change b∈range 2 at hb
      change c∈range 2 at hc
      have := mem_range.mp ha
      have := mem_range.mp hb
      have := mem_range.mp hc
      omega
    have low := fh.le_rothNumberNat (range 2) (n:=4*M)
      (fun x hx => (mem_range.mp hx).trans_le (by omega)) (card_range 2)
    exact low.trans (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1.roth_le_event _)
  choose U us keep rich using (fun j=>extract M R (C j) (inside j) rlo r2 (M/mass C))
  let F := fun j => C j\B j
  have fg (j : Fin 4) : 64*p*(F j).card ≤ q := by
    have rest : (F j).card = (C j).card-(B j).card := card_sdiff_of_subset (sub j)
    rw [rest]
    exact (Nat.mul_le_mul_left (64*p) (Nat.sub_le_sub_right (bound j) _)).trans (gap j)
  have cheap : 4*p*mass F < q := by
    have tot := sum_le_sum (s:=univ) (g:=fun _ : Fin 4=>q) (fun j _ => fg j)
    rw [←mul_sum] at tot
    change 64*p*mass F ≤ _ at tot
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at tot
    nlinarith only [tot,qpos]
  have cnear (j : Fin 4) : (p-1)*q ≤ p*(C j).card := by
    have hj := gap j
    have less := (card_le_card (sub j)).trans (bound j)
    have rel : q-(B j).card+(B j).card=q := Nat.sub_add_cancel less
    have e₁ := congrArg (fun v=>p*v) rel
    have e₂ := congrArg (fun v=>v*q) (show p-1+1=p by omega)
    have grow := Nat.mul_le_mul_left p (card_le_card (sub j))
    nlinarith only [hj,e₁,e₂,grow,Nat.zero_le (p*(q-(B j).card))]
  have rowloss := budget_loss interval cap small
  have packing : Pack U q p := align M C mp
    (fun j=>⟨inside j,cnear j,free j,maximal j⟩) separated usable U
    (fun j=>⟨us j,(Nat.mul_le_mul_left p (show (C j).card-(U j).card ≤ _ by have := keep j; omega)).trans rowloss,rich j⟩)
  have hrun := survives_packing (F:=F) packing cheap
  apply run_mono (B:=fun j=>U j\F j) (C:=B) _ hrun
  intro j x hx
  have inc := us j (mem_sdiff.mp hx).1
  by_contra hxB
  exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨inc,hxB⟩)

/-- The robust disjoint-packing statement is equivalent to the original incidence
assertion after changing the constants. -/
theorem of_original : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1.H2 → H2 := by
  classical
  let Free (A : Finset ℕ) : Prop :=
    ∀ a d : ℕ, 0 < d → ¬∀ i < 4, a+i*d∈A
  let mass (B : Fin 4 → Finset ℕ) :=
    ∑ j,(B j).card
  rintro ⟨p,K,p2,orig⟩
  let P := 32*p
  refine ⟨P,8*(K+1024),by dsimp [P]; omega,?_⟩
  intro M C mp rows _sep bad U core
  apply packing_of_transversal (M:=M) (fun j=>(core j).1.trans (rows j).1)
  intro F cheap
  let q := r 4 M
  let D := fun j => U j\F j
  have full (j : Fin 4) : (C j).card ≤ q := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1.four_bound_of_steps (rows j).1 (rows j).2.2.1
  have ds (j : Fin 4) : D j⊆C j := sdiff_subset.trans (core j).1
  have cost (j : Fin 4) : P*(q-(D j).card) ≤ 3*q := by
    have c := full j
    have u := card_le_card (core j).1
    have d := card_le_card (show D j⊆U j from sdiff_subset)
    have loss : (U j).card ≤ (D j).card+(F j).card := card_le_card_sdiff_add_card
    have hi : (p*32-1)*q ≤ P*(C j).card := by simpa [q,P,Nat.mul_comm] using (rows j).2.1
    have near : P*(q-(C j).card) ≤ q := by
      have e₁ := congrArg (fun n=>P*n) (Nat.sub_add_cancel c)
      have e₂ := congrArg (fun n=>n*q) (show p*32-1+1=P by dsimp [P]; omega)
      nlinarith only [hi,e₁,e₂]
    have second := (core j).2.1
    change P*((C j).card-(U j).card) ≤ q at second
    have member : (F j).card ≤ mass F := single_le_sum (fun i _=>Nat.zero_le ((F i).card)) (mem_univ j)
    have third := (Nat.mul_le_mul_left P member).trans cheap.le
    have sum : q-(D j).card ≤ (q-(C j).card)+((C j).card-(U j).card)+(F j).card := by omega
    have e := Nat.mul_le_mul_left P sum
    nlinarith only [e,near,second,third]
  have cutnear (j : Fin 4) : (p-1)*q ≤ p*(D j).card := by
    have h := cost j
    have d := (card_le_card (ds j)).trans (full j)
    have e₁ := congrArg (fun n=>p*n) (Nat.sub_add_cancel d)
    have e₂ := congrArg (fun n=>n*q) (show p-1+1=p by omega)
    dsimp [P] at h
    nlinarith only [h,e₁,e₂,Nat.zero_le (p*(q-(D j).card)),Nat.zero_le q]
  have seven (j : Fin 4) : 7*q ≤ 8*(D j).card := by
    have h := cost j
    have d := (card_le_card (ds j)).trans (full j)
    have eq := Nat.sub_add_cancel d
    have scale := Nat.mul_le_mul_right (q-(D j).card) (show 24 ≤ P by dsimp [P]; omega)
    nlinarith only [h,eq,scale]
  have lo : 7*q ≤ 2*mass D := by
    have total := sum_le_sum (s:=univ) (fun j _=>seven j)
    rw [←mul_sum (s:=univ) (f:=fun j=> (D j).card) (a:=8)] at total
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
    change 4*(7*q) ≤ 8*mass D at total
    omega
  have cap : mass C ≤ 4*q := by
    simpa [mass,Nat.mul_comm] using (sum_le_sum (s:=univ) (g:=fun _ : Fin 4=>q) (fun j _=>full j))
  have retained : mass C ≤ 2*mass D := by omega
  have cub := Nat.pow_le_pow_left retained 3
  change 8*(K+1024)*(4*M)*(r 3 (4*M))^2 < (mass C)^3 at bad
  have bx : (K+1024)*(4*M)*(r 3 (4*M))^2 < (mass D)^3 := by nlinarith only [bad,cub]
  have hb : K*(4*M)*(r 3 (4*M))^2 < (mass D)^3 := by
    nlinarith only [bx,Nat.zero_le (M*(r 3 (4*M))^2)]
  have pr : 1024*(4*M)*(r 3 (4*M))^2 < (mass D)^3 := by
    nlinarith only [bx,Nat.zero_le (K*M*(r 3 (4*M))^2)]
  have dense : 4*M ≤ (mass D)^2 := by
    have inside (j : Fin 4) : (D j).card ≤ M := by simpa using card_le_card ((ds j).trans (rows j).1)
    have total : mass D ≤ 4*M := by
      simpa [mass,Nat.mul_comm] using (sum_le_sum (s:=univ) (g:=fun _ : Fin 4=>M) (fun j _=>inside j))
    have lower := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2.ternary_lower_bound (4*M)
    by_contra! low
    have upper := Nat.mul_le_mul low.le (total.trans lower)
    nlinarith only [upper,pr,Nat.zero_le (M*(r 3 (4*M))^2)]
  have fields (j : Fin 4) : D j⊆range M ∧ (p-1)*r 4 M ≤ p*(D j).card ∧ Free (D j) :=
    ⟨(ds j).trans (rows j).1,cutnear j,fun a d dp all=>(rows j).2.2.1 a d dp (fun i hi=>ds j (all i hi))⟩
  exact orig M D mp fields dense (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1.profile_of_excess p M D p2 fields dense pr) hb


end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R1
