import OMAStatements.S_oeis_a253202

/-!
Three pairs of residue classes modulo six cover the tail of the circle.
The proof splices through them at three specified edges of one fixed
connector cycle. The two hypotheses concern only the orders where these
paths fail to exist, or the initial orders too short for a connector.
The accompanying written proof shows that both sets of orders are finite.
-/
namespace OMA.R_oeis_a253202_R1
open ArithmeticFunction

/-- Exceptional orders with even half-length. -/
def H1 : Prop := ∀ n : ℕ, 3<n → n%2=0 → (
  let r:=2*n%6
  let B:=18+r
  let group (x : ℕ) : Fin 3 := if x%6=1 ∨ x%6=2 then 0 else if x%6=0 ∨ x%6=3 then 1 else 2
  let path (g : Fin 3) (a b : ℕ) := ∃ s : List ℕ,
    s.Perm ((List.range' (1+B) (2*n-B)).filter (fun x=>group x=g)) ∧
    (a::(s++[b])).IsChain (fun x y=>3∣x+y ∧ ((x+y)/3).Prime)
  ¬(B≤2*n ∧ path 0 (if r=0 then 8 else 20) 1 ∧
    path 1 (if r=0 then 9 else if r=2 then 15 else 12) (if r=4 then 21 else 6) ∧
    path 2 (if r=0 then 16 else 17) (if r=0 then 17 else if r=2 then 16 else 4))) →
  ∃ f : Equiv.Perm (Fin (2*n)), ∀ i : Fin (2*n),
    cardFactors (((f i).val+1)+((f (finRotate (2*n) i)).val+1))=2

/-- Exceptional orders with odd half-length. -/
def H2 : Prop := ∀ n : ℕ, 3<n → n%2=1 → (
  let r:=2*n%6
  let B:=18+r
  let group (x : ℕ) : Fin 3 := if x%6=1 ∨ x%6=2 then 0 else if x%6=0 ∨ x%6=3 then 1 else 2
  let path (g : Fin 3) (a b : ℕ) := ∃ s : List ℕ,
    s.Perm ((List.range' (1+B) (2*n-B)).filter (fun x=>group x=g)) ∧
    (a::(s++[b])).IsChain (fun x y=>3∣x+y ∧ ((x+y)/3).Prime)
  ¬(B≤2*n ∧ path 0 (if r=0 then 8 else 20) 1 ∧
    path 1 (if r=0 then 9 else if r=2 then 15 else 12) (if r=4 then 21 else 6) ∧
    path 2 (if r=0 then 16 else 17) (if r=0 then 17 else if r=2 then 16 else 4))) →
  ∃ f : Equiv.Perm (Fin (2*n)), ∀ i : Fin (2*n),
    cardFactors (((f i).val+1)+((f (finRotate (2*n) i)).val+1))=2

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253202.main := by
  intro hEven hOdd n hn
  let Edge (x y : ℕ) := cardFactors (x+y)=2
  have triple_prime {x y a b : ℕ} (eq : x+y=3*(a+b)) (prime : (a+b).Prime) : Edge x y := by
    change cardFactors (x+y)=2
    rw [eq,cardFactors_mul (by decide) prime.ne_zero,cardFactors_apply_prime prime,
      cardFactors_apply_prime (by decide : Nat.Prime 3)]
  have of_list {N : ℕ} (pos : 0<N) (xs : List ℕ)
      (perm : xs.Perm (List.range' 1 N))
      (chain : (xs++[xs[0]?.getD 0]).IsChain Edge) :
      ∃ f : Equiv.Perm (Fin N), ∀ i : Fin N, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    classical
    have len : xs.length=N := by simpa using perm.length_eq
    have bound (i : ℕ) (hi : i<xs.length) : 1≤xs[i] ∧ xs[i]≤N := by
      have mem:=perm.mem_iff.mp (List.getElem_mem hi)
      rw [List.mem_range'_1] at mem
      omega
    let f (i : Fin N) : Fin N := ⟨xs[i.val]'(by simpa [len] using i.isLt)-1,by
      have := bound i.val (by simpa [len] using i.isLt)
      omega⟩
    have val (i : Fin N) : (f i).val+1=xs[i.val]'(by simpa [len] using i.isLt) := by
      have := bound i.val (by simpa [len] using i.isLt)
      dsimp [f]; omega
    have nd : xs.Nodup := perm.nodup_iff.mpr (List.nodup_range' 1)
    have inj : Function.Injective f := by
      intro i j eq
      apply Fin.ext
      exact nd.getElem_inj_iff.mp (by rw [←val i,←val j,eq])
    let F := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
    refine ⟨F,fun i=>?_⟩
    change Edge ((f i).val+1) ((f (finRotate N i)).val+1)
    rw [val,val]
    have hi : i.val<xs.length := by simpa [len] using i.isLt
    have h:=List.isChain_iff_getElem.mp chain i.val (by simp; omega)
    rw [List.getElem_append_left hi] at h
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
    rcases i with ⟨k,hk⟩
    by_cases low : k < m
    · rw [finRotate_of_lt low]
      simpa only [List.getElem_append_left (show k+1<xs.length by omega)] using h
    · have same : k=m := by omega
      subst k
      rw [finRotate_last']
      simpa [List.getElem_append_right (show xs.length ≤ m+1 by omega),len,
        List.getElem?_eq_getElem (show 0<xs.length by omega)] using h
  let fill {α : Type} (ins : α→α→List α) (last x : α) (xs : List α) :=
    (xs.foldr (fun y (next : α→List α) x=>x :: (ins x y ++ next y)) (fun x=>x :: ins x last)) x
  have fill_nil {α : Type} (ins : α→α→List α) (last x : α) : fill ins last x [] = x :: ins x last := rfl
  have fill_cons {α : Type} (ins : α→α→List α) (last x y : α) (ys : List α) : fill ins last x (y::ys) = x :: (ins x y ++ fill ins last y ys) := rfl
  let extras {α : Type} (ins : α→α→List α) (last x : α) (xs : List α) :=
    (xs.foldr (fun y (next : α→List α) x=>(ins x y ++ next y)) (fun x=>ins x last)) x
  have extras_nil {α : Type} (ins : α→α→List α) (last x : α) : extras ins last x [] = ins x last := rfl
  have extras_cons {α : Type} (ins : α→α→List α) (last x y : α) (ys : List α) : extras ins last x (y::ys) = (ins x y ++ extras ins last y ys) := rfl
  have fill_perm {α : Type} (ins : α→α→List α) (last x : α) (l : List α) :
      (fill ins last x l).Perm ((x::l)++extras ins last x l) := by
    induction l generalizing x with
    | nil => simp [fill_nil,fill_cons,extras_nil,extras_cons]
    | cons y ys ih =>
      simp only [fill_nil,fill_cons,extras_nil,extras_cons,List.cons_append]
      apply List.Perm.cons
      apply ((ih y).append_left (ins x y)).trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_append_comm (l₁:=ins x y) (l₂:=y::ys)).append_right (extras ins last y ys)
  have fill_chain {α : Type} {r : α→α→Prop} (ins : α→α→List α) (last x : α) (l : List α)
      (chain : ((x::l)++[last]).IsChain (fun a b=>(a::(ins a b++[b])).IsChain r)) :
      ((fill ins last x l)++[last]).IsChain r := by
    induction l generalizing x with
    | nil => simpa only [List.cons_append,List.nil_append,List.isChain_pair,fill_nil,fill_cons] using chain
    | cons y ys ih =>
      obtain ⟨edge,tail⟩:=List.isChain_cons_cons.mp chain
      have next:=ih y tail
      obtain ⟨rest,eq⟩ : ∃ rest,fill ins last y ys = y::rest := by
        cases ys <;> exact ⟨_,rfl⟩
      rw [eq] at next
      simpa only [fill_nil,fill_cons,List.cons_append,List.append_assoc,eq] using
        (List.isChain_cons_split.mpr ⟨edge,next⟩ :
          (x::(ins x y++y::(rest++[last]))).IsChain r)
  have assembled {B N : ℕ} (pos : 0<N) (size : B≤N) (x : ℕ) (seed : List ℕ)
      (ins : ℕ→ℕ→List ℕ) (base : (x::seed).Perm (List.range' 1 B))
      (partition : (extras ins x x seed).Perm (List.range' (1+B) (N-B)))
      (paths : ((x::seed)++[x]).IsChain (fun a b=>(a::(ins a b++[b])).IsChain Edge)) :
      ∃ f : Equiv.Perm (Fin N), ∀ i : Fin N, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    refine of_list pos (fill ins x x seed) ?_ ?_
    · apply (fill_perm ins x x seed).trans
      simpa only [List.range'_append_1,Nat.add_sub_of_le size] using base.append partition
    · have head : (fill ins x x seed)[0]?.getD 0=x := by cases seed <;> rfl
      rw [head]
      exact fill_chain _ _ _ _ paths
  let group (x : ℕ) : Fin 3 :=
    if x%6=1 ∨ x%6=2 then 0 else if x%6=0 ∨ x%6=3 then 1 else 2
  let block (xs : List ℕ) (g : Fin 3) := xs.filter (fun x=>group x=g)
  have count_block (xs : List ℕ) (z : ℕ) (g : Fin 3) :
      (block xs g).count z = if group z=g then xs.count z else 0 := by
    by_cases eq : group z=g
    · simp [block,eq,List.count_filter]
    · rw [if_neg eq,List.count_eq_zero]
      simp [block,eq]
  have classes (xs : List ℕ) : (block xs 0 ++ block xs 1 ++ block xs 2).Perm xs := by
    apply List.perm_iff_count.mpr
    intro z
    have alternatives : group z=0 ∨ group z=1 ∨ group z=2 := by
      generalize group z=c
      fin_cases c <;> decide
    rcases alternatives with h|h|h <;> simp [List.count_append,count_block,h]
  let Third (x y : ℕ) : Prop := 3∣x+y ∧ ((x+y)/3).Prime
  have of_third {x y : ℕ} (hit : Third x y) : Edge x y := by
    obtain ⟨dvd,pr⟩:=hit
    exact triple_prime (a:=(x+y)/3) (b:=0) (by simpa [Nat.mul_comm] using (Nat.div_mul_cancel dvd).symm) (by simpa using pr)
  let Strand (B N : ℕ) (g : Fin 3) (a b : ℕ) : Prop :=
    ∃ mid : List ℕ, mid.Perm (block (List.range' (1+B) (N-B)) g) ∧ (a::(mid++[b])).IsChain Third
  have fixed_edges {x y : ℕ} (allowed : x+y ∈ ({9,10,14,15,21,22,25,26,33,34,35,39} : Finset ℕ)) : Edge x y := by
    have pair {p q : ℕ} (eq : x+y=p*q) (hp : p.Prime) (hq : q.Prime) : Edge x y := by
      change cardFactors (x+y)=2
      rw [eq,ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hp,ArithmeticFunction.cardFactors_apply_prime hq]
    simp only [Finset.mem_insert,Finset.mem_singleton] at allowed
    rcases allowed with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
    · exact pair (p:=3) (q:=3) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=5) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=7) (by omega) (by decide) (by decide)
    · exact pair (p:=3) (q:=5) (by omega) (by decide) (by decide)
    · exact pair (p:=3) (q:=7) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=11) (by omega) (by decide) (by decide)
    · exact pair (p:=5) (q:=5) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=13) (by omega) (by decide) (by decide)
    · exact pair (p:=3) (q:=11) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=17) (by omega) (by decide) (by decide)
    · exact pair (p:=5) (q:=7) (by omega) (by decide) (by decide)
    · exact pair (p:=3) (q:=13) (by omega) (by decide) (by decide)
  have lift18 {N : ℕ} (size : 18≤N)
      (p0 : Strand 18 N 0 8 1)
      (p1 : Strand 18 N 1 9 6)
      (p2 : Strand 18 N 2 16 17)
      : ∃ f : Equiv.Perm (Fin N), ∀ i, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    obtain ⟨s0,m0,h0⟩:=p0
    have e0:=h0.imp (fun _ _ h=>of_third h)
    obtain ⟨s1,m1,h1⟩:=p1
    have e1:=h1.imp (fun _ _ h=>of_third h)
    obtain ⟨s2,m2,h2⟩:=p2
    have e2:=h2.imp (fun _ _ h=>of_third h)
    let ins (a b : ℕ) :=
      if a=8 ∧ b=1 then s0 else if a=9 ∧ b=6 then s1 else if a=16 ∧ b=17 then s2 else []
    refine assembled (B:=18) (by omega) size 1 [13,2,12,14,7,3,11,15,10,4,5,9,6,16,17,18,8] ins ?_ ?_ ?_
    · decide
    · apply List.perm_iff_count.mpr
      intro z
      have all := (classes (List.range' (1+18) (N-18))).count_eq z
      simpa [extras_nil,extras_cons,ins,List.count_append,m0.count_eq z,m1.count_eq z,m2.count_eq z,add_comm,add_left_comm,add_assoc] using all
    · simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true]
      norm_num [ins]
      repeat' apply And.intro
      all_goals first | assumption | (apply fixed_edges; decide)
  have lift20 {N : ℕ} (size : 20≤N)
      (p0 : Strand 20 N 0 20 1)
      (p1 : Strand 20 N 1 15 6)
      (p2 : Strand 20 N 2 17 16)
      : ∃ f : Equiv.Perm (Fin N), ∀ i, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    obtain ⟨s0,m0,h0⟩:=p0
    have e0:=h0.imp (fun _ _ h=>of_third h)
    obtain ⟨s1,m1,h1⟩:=p1
    have e1:=h1.imp (fun _ _ h=>of_third h)
    obtain ⟨s2,m2,h2⟩:=p2
    have e2:=h2.imp (fun _ _ h=>of_third h)
    let ins (a b : ℕ) :=
      if a=20 ∧ b=1 then s0 else if a=15 ∧ b=6 then s1 else if a=17 ∧ b=16 then s2 else []
    refine assembled (B:=20) (by omega) size 1 [13,9,12,2,8,14,7,3,11,10,4,5,17,16,18,15,6,19,20] ins ?_ ?_ ?_
    · decide
    · apply List.perm_iff_count.mpr
      intro z
      have all := (classes (List.range' (1+20) (N-20))).count_eq z
      simpa [extras_nil,extras_cons,ins,List.count_append,m0.count_eq z,m1.count_eq z,m2.count_eq z,add_comm,add_left_comm,add_assoc] using all
    · simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true]
      norm_num [ins]
      repeat' apply And.intro
      all_goals first | assumption | (apply fixed_edges; decide)
  have lift22 {N : ℕ} (size : 22≤N)
      (p0 : Strand 22 N 0 20 1)
      (p1 : Strand 22 N 1 12 21)
      (p2 : Strand 22 N 2 17 4)
      : ∃ f : Equiv.Perm (Fin N), ∀ i, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    obtain ⟨s0,m0,h0⟩:=p0
    have e0:=h0.imp (fun _ _ h=>of_third h)
    obtain ⟨s1,m1,h1⟩:=p1
    have e1:=h1.imp (fun _ _ h=>of_third h)
    obtain ⟨s2,m2,h2⟩:=p2
    have e2:=h2.imp (fun _ _ h=>of_third h)
    let ins (a b : ℕ) :=
      if a=20 ∧ b=1 then s0 else if a=12 ∧ b=21 then s1 else if a=17 ∧ b=4 then s2 else []
    refine assembled (B:=22) (by omega) size 1 [9,5,10,11,15,6,16,17,4,22,3,12,21,13,2,8,18,7,14,19,20] ins ?_ ?_ ?_
    · decide
    · apply List.perm_iff_count.mpr
      intro z
      have all := (classes (List.range' (1+22) (N-22))).count_eq z
      simpa [extras_nil,extras_cons,ins,List.count_append,m0.count_eq z,m1.count_eq z,m2.count_eq z,add_comm,add_left_comm,add_assoc] using all
    · simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true]
      norm_num [ins]
      repeat' apply And.intro
      all_goals first | assumption | (apply fixed_edges; decide)
  let r:=2*n%6
  let B:=18+r
  let fits := B≤2*n ∧ Strand B (2*n) 0 (if r=0 then 8 else 20) 1 ∧
    Strand B (2*n) 1 (if r=0 then 9 else if r=2 then 15 else 12) (if r=4 then 21 else 6) ∧
    Strand B (2*n) 2 (if r=0 then 16 else 17) (if r=0 then 17 else if r=2 then 16 else 4)
  by_cases yes : fits
  · obtain ⟨size,p0,p1,p2⟩:=yes
    have residues : r=0 ∨ r=2 ∨ r=4 := by dsimp [r]; omega
    rcases residues with h|h|h
    · norm_num [B,h] at size p0 p1 p2
      exact lift18 size p0 p1 p2
    · norm_num [B,h] at size p0 p1 p2
      exact lift20 size p0 p1 p2
    · norm_num [B,h] at size p0 p1 p2
      exact lift22 size p0 p1 p2
  · by_cases par : n%2=0
    · exact hEven n hn par yes
    · exact hOdd n hn (by omega) yes

end OMA.R_oeis_a253202_R1
