import OMAStatements.S_oeis_a182084

-- Reduction oeis-a182084.R1 of A182084: a(n) = 3*n - n/p, where p is the smallest prime dividing n.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a182084_R1

/-!
The regular-degree extremal conjecture is a corollary of the Brandt-Thomassé classification and the published Andrásfai/Vega weights. More precisely, for n>=3 the entire set of attainable orders N<3n is {3n-n/k : k divides n, k>=2}. Here is the deduction. Girth four makes G triangle-free; diameter two gives a common neighbor for every missing edge, so G is maximal triangle-free. Since n>N/3, Brandt-Thomassé classifies G as a proper blow-up of an Andrásfai graph or a Vega graph. For the base adjacency matrix M, its literature weights w satisfy Mw=k*1 and sum w=3k-1. For an Andrásfai base take constant weights 1. For the Vega graphs these exact formulas appear in Łuczak, Polcyn and Reiher, Andrásfai and Vega graphs in Ramsey–Turán theory, Fact 4.2, https://doi.org/10.1002/jgt.22682. See also their Strong Brandt–Thomassé Theorems, https://arxiv.org/abs/2406.10745, and Brandt, Triangle-free graphs whose independence number equals the degree, https://doi.org/10.1016/j.disc.2009.05.021, section 3.5. The possible k are >=2: among Andrásfai graphs the only k=1 base is K2, whose blow-ups are bipartite, and all Vega values exceed 1. Let m be the actual vector of class sizes in G, so Mm=n*1 and sum m=N. Symmetry gives k*N=m^T M w=w^T M m=(3k-1)*n. Hence n=k*(3n-N), k divides n, and N=3n-n/k. No uniqueness assertion for weights is needed.
Conversely, given a divisor k>=2 of n and t=n/k, replace each vertex of Gamma_k by t independent twins. The base is the circle Z/(3k-1) with difference set [k,2k-1]. Each vertex has k neighbors. Triangle-freeness follows because the sum of two allowed differences belongs to [2k,4k-2], whose residues lie outside the difference set. Every nonzero nonneighbor difference, up to sign, is d in [1,k-1]; vertices 0 and d have common neighbor k+d. Twins in the same class have a common neighbor as well. The walk 0,k,2k,1,k+1,0 is a 5-cycle. If k>=3 the four distinct vertices 0,k+1,1,k+2 form a 4-cycle. If k=2 then t>=2 because n>=3; take two twins from each endpoint of a base edge to get a 4-cycle. Thus the blow-up is regular of degree kt=n, nonbipartite, of diameter two and girth four. Taking k the smallest prime factor of n gives the smallest attainable order, since each divisor k>=2 is at least that prime. Orders at least 3n cannot improve it. The source contribution is the identification of this OEIS minimization as a direct specialization; the structural classification and its weights belong to the cited authors.
-/

open OMA.S_oeis_a182084 SimpleGraph Finset

/-- Symmetry of the adjacency matrix makes the two possible degree/order ratios equal. -/
lemma weights_count {I : Type*} [Fintype I] (a : I → I → ℕ)
    (sym : ∀ i j, a i j=a j i) (v w : I → ℕ) (k n : ℕ)
    (hv : ∀ i, ∑ j, a i j*v j=n) (hw : ∀ i, ∑ j, a i j*w j=k) :
    k*(∑ i,v i)=n*(∑ i,w i) := by
  calc k*(∑ i,v i) = ∑ i, ∑ j, a i j*w j*v i := by simp_rw [←Finset.sum_mul,hw,Finset.mul_sum]
       _ = ∑ j, ∑ i, a j i*v i*w j := by
         rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl
         intro i _; rw [sym i j]; ring
       _ = _ := by simp_rw [←Finset.sum_mul,hv,Finset.mul_sum]

/-- The four-cycle and absence of triangles characterize girth four for the construction. -/
lemma girth_of_square {V : Type*} (G : SimpleGraph V)
    (tri : ∀ {x y z}, G.Adj x y → G.Adj y z → ¬G.Adj z x)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : G.girth=4 := by
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have cycle : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · simp [p,SimpleGraph.Walk.isPath_def,hab.ne.symm,hbc.ne,hcd.ne,hda.ne,hbd,hac.symm]
    · simp [p]
  have up : G.girth≤4 := G.girth_le_length cycle
  obtain ⟨x,q,hq,eq⟩ := G.exists_girth_eq_length.mpr (fun ac => ac p cycle)
  have low := hq.three_le_length
  by_contra! h
  have ql : q.length=3 := by omega
  have v0 := q.adj_getVert_succ (show 0<q.length by omega)
  have v1 := q.adj_getVert_succ (show 1<q.length by omega)
  have v2 := q.adj_getVert_succ (show 2<q.length by omega)
  have eq3 : q.getVert 3=q.getVert 0 := by rw [←ql]; simp
  exact tri v0 v1 (by rwa [show 2+1=3 by rfl,eq3] at v2)

/-- A triangle-free graph with two-step paths for all nonedges has diameter two if a nonedge exists. -/
lemma diameter_from_neighbors {V : Type*} (G : SimpleGraph V)
    (cover : ∀ x y, ¬G.Adj x y → ∃ w, G.Adj x w ∧ G.Adj y w)
    {x y : V} (ne : x ≠ y) (nonedge : ¬G.Adj x y) : G.diam=2 := by
  have two (i j : V) (h : i≠j) (e : ¬G.Adj i j) : G.edist i j=2 := by
    obtain ⟨w,hi,hj⟩ := cover i j e
    exact SimpleGraph.edist_eq_two_iff.mpr ⟨h,e,w,G.mem_commonNeighbors.mpr ⟨hi,hj⟩⟩
  have d : G.ediam=2 := by
    apply le_antisymm (G.ediam_le_of_edist_le _)
    · rw [←two x y ne nonedge]; exact SimpleGraph.edist_le_ediam
    · intro a b
      by_cases h : a=b
      · subst b; simp
      by_cases e : G.Adj a b
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr e]; decide
      · rw [two a b h e]
  simp [SimpleGraph.diam,d]

lemma pentagon_not_colorable {V : Type*} (G : SimpleGraph V) {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (h4 : G.Adj d e) (h5 : G.Adj e a) : ¬G.Colorable 2 := by
  rintro ⟨f⟩
  have h1' := f.valid h1
  have h2' := f.valid h2
  have h3' := f.valid h3
  have h4' := f.valid h4
  have h5' := f.valid h5
  omega

/-- Balanced Andrásfai blow-ups of degree p*t, with explicit square and pentagon witnesses. -/
lemma construct_order (p t : ℕ) (hp : 2≤p) (ht : 0<t) (hsize : 3≤p*t) :
    Admissible (p*t) ((3*p-1)*t) := by
  classical
  let V := Fin ((3*p-1)*t)
  let e : V ≃ Fin (3*p-1) × Fin t := finProdFinEquiv.symm
  let lab := fun x : V => ((e x).1 : ℕ)
  let E := fun a b : ℕ => (a+p≤b ∧ b<a+2*p) ∨ (b+p≤a ∧ a<b+2*p)
  let G : SimpleGraph V := { Adj := fun x y => E (lab x) (lab y)
                             symm := ⟨fun _ _ h => Or.symm h⟩
                             loopless := ⟨fun x h => by dsimp [E] at h; omega⟩ }
  have lb (x : V) : lab x<3*p-1 := (e x).1.isLt
  let zz : Fin t := ⟨0,ht⟩
  let vertex := fun (i : ℕ) (h : i<3*p-1) => e.symm (⟨i,h⟩,zz)
  have value (i : ℕ) (h : i<3*p-1) : lab (vertex i h)=i := by simp [lab,vertex]
  have A {a b : V} : G.Adj a b ↔ E (lab a) (lab b) := Iff.rfl
  have tri {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) : ¬G.Adj c a := by
    change E _ _ at h1 h2
    change ¬E _ _
    dsimp only [E] at *
    have := lb a; have := lb b; have := lb c
    omega
  have cover' (x y : V) (le : lab x≤lab y) (nonedge : ¬G.Adj x y) :
      ∃ w, G.Adj x w ∧ G.Adj y w := by
    change ¬E _ _ at nonedge
    have xl := lb x; have yl := lb y
    by_cases near : lab y<lab x+p
    · by_cases small : lab y+p<3*p-1
      · use vertex (lab y+p) small
        rw [A,A,value]; dsimp only [E]; omega
      · use vertex (lab y+p-(3*p-1)) (by omega)
        rw [A,A,value]; dsimp only [E]; omega
    · dsimp only [E] at nonedge
      use vertex (lab x+p) (by omega)
      rw [A,A,value]; dsimp only [E]; omega
  have cover (x y : V) (nonedge : ¬G.Adj x y) : ∃ w, G.Adj x w ∧ G.Adj y w := by
    rcases le_total (lab x) (lab y) with h | h
    · exact cover' x y h nonedge
    · obtain ⟨w,hy,hx⟩ := cover' y x h (fun h => nonedge h.symm)
      exact ⟨w,hx,hy⟩
  have reg : G.IsRegularOfDegree (p*t) := by
    intro x
    let rot := fun i : Fin p =>
      if lab x+p+i.val<3*p-1 then lab x+p+i.val else lab x+p+i.val-(3*p-1)
    have rot_bound (i : Fin p) : rot i<3*p-1 := by
      have := lb x; have := i.isLt; dsimp [rot]; split <;> omega
    let addr := fun y : Fin p × Fin t => e.symm (⟨rot y.1,rot_bound y.1⟩,y.2)
    have addr_lab (y : Fin p × Fin t) : lab (addr y)=rot y.1 := by simp [addr,lab]
    have neighbor (y : Fin p × Fin t) : G.Adj x (addr y) := by
      rw [A,addr_lab]; have := y.1.isLt; have := lb x; dsimp [E,rot]; split <;> omega
    let f := fun y : Fin p × Fin t => (⟨addr y,neighbor y⟩ : G.neighborSet x)
    have bij : Function.Bijective f := by
      constructor
      · intro i j hij
        have h := congrArg (fun y : G.neighborSet x => e y.val) hij
        change e (e.symm _) = e (e.symm _) at h
        simp only [e.apply_symm_apply,Prod.mk.injEq] at h
        apply Prod.ext _ h.2
        apply Fin.ext
        have eq : rot i.1=rot j.1 := congrArg Fin.val h.1
        have := i.1.isLt; have := j.1.isLt; dsimp [rot] at eq
        split_ifs at eq <;> omega
      · rintro ⟨y,hy⟩
        change E (lab x) (lab y) at hy
        let i := if lab x≤lab y then lab y-lab x-p else lab y+(3*p-1)-lab x-p
        have ir : i<p := by have := lb x; have := lb y; dsimp [i,E] at *; split <;> omega
        use (⟨i,ir⟩,(e y).2)
        apply Subtype.ext
        apply e.injective
        change e (e.symm _) = e y
        rw [e.apply_symm_apply]
        refine Prod.ext ?_ rfl
        apply Fin.ext
        change rot ⟨i,ir⟩=lab y
        have := lb x; have := lb y
        dsimp [rot,i,E] at *
        split_ifs <;> omega
    rw [←G.card_neighborSet_eq_degree, ←Fintype.card_congr (Equiv.ofBijective f bij)]
    simp
  let a := vertex 0 (by omega)
  let b := vertex p (by omega)
  let c := vertex (2*p) (by omega)
  let d := vertex 1 (by omega)
  let h := vertex (p+1) (by omega)
  have pa : lab a=0 := value _ _
  have pb : lab b=p := value _ _
  have pc : lab c=2*p := value _ _
  have pd : lab d=1 := value _ _
  have ph : lab h=p+1 := value _ _
  have noncol : ¬G.Colorable 2 := by
    apply pentagon_not_colorable G (a:=a) (b:=b) (c:=c) (d:=d) (e:=h) <;>
      simp only [A,pa,pb,pc,pd,ph,E] <;> omega
  have diam : G.diam=2 := by
    apply diameter_from_neighbors G cover (x:=a) (y:=d)
    · intro eq; have := congrArg lab eq; omega
    · simp only [A,pa,pd,E]; omega
  refine ⟨G,inferInstance,reg,noncol,diam,?_⟩
  by_cases high : 3≤p
  · let j := vertex (p+2) (by omega)
    have pj : lab j=p+2 := value _ _
    apply girth_of_square G tri (a:=a) (b:=h) (c:=d) (d:=j)
    all_goals first
      | (simp only [A,pa,ph,pd,pj,E]; omega)
      | (intro eq; have := congrArg lab eq; omega)
  · have two : 2≤t := by
      have he : p=2 := by omega
      rw [he] at hsize
      omega
    let z1 : Fin t := ⟨1,by omega⟩
    let a' := e.symm (⟨0,by omega⟩,z1)
    let b' := e.symm (⟨p,by omega⟩,z1)
    have pa' : lab a'=0 := by simp [lab,a']
    have pb' : lab b'=p := by simp [lab,b']
    apply girth_of_square G tri (a:=a) (b:=b) (c:=a') (d:=b')
    all_goals first
      | (simp only [A,pa,pb,pa',pb',E]; omega)
      | (intro eq; have v := congrArg (fun x : V => ((e x).2:ℕ)) eq
         simp [a,b,a',b',vertex,zz,z1] at v)

/-- The Brandt–Thomassé classification and the published regular weights on its cores. -/
def H1 : Prop := ∀ n N : ℕ, 3≤n → N<3*n → Admissible n N →
  ∃ (s k : ℕ) (A : Fin s → Fin s → ℕ) (m w : Fin s → ℕ),
    2≤k ∧ (∀ i j, A i j=A j i) ∧ (∑ i,m i)=N ∧ (∑ i,w i)=3*k-1 ∧
    (∀ i, ∑ j,A i j*m j=n) ∧ (∀ i,∑ j,A i j*w j=k)

/-- Existence of the balanced Andrásfai blow-ups, discharged by construct_order. -/
def H2 : Prop := ∀ p t : ℕ, 2≤p → 0<t → 3≤p*t → Admissible (p*t) ((3*p-1)*t)

lemma construction_proved : H2 := construct_order

lemma divisor_of_order (structure_theorem : H1) (n N : ℕ) (hn : 3≤n) (hN : N<3*n)
    (G : Admissible n N) : ∃ k, 2≤k ∧ k*(3*n-N)=n := by
  obtain ⟨s,k,A,m,w,hk,hs,hm,hw,hr,hd⟩ := structure_theorem n N hn hN G
  have eq := weights_count A hs m w k n hr hd
  rw [hm,hw] at eq
  refine ⟨k,hk,?_⟩
  have lower : 1≤3*k := by omega
  have e1 := Nat.sub_add_cancel hN.le
  have e2 := Nat.sub_add_cancel lower
  nlinarith [congrArg (fun z : ℕ => k*z) e1, congrArg (fun z : ℕ => n*z) e2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182084.main := by
  intro h1 h2 n hn
  let p := n.minFac
  let t := n/p
  have hp : 2≤p := (Nat.minFac_prime (by omega : n≠1)).two_le
  have mul : p*t=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have ht : 0<t := by
    by_contra! h
    have zero : t=0 := Nat.eq_zero_of_le_zero h
    rw [zero,Nat.mul_zero] at mul
    omega
  have size : (3*p-1)*t=a n := by rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc,mul]; rfl
  constructor
  · change Admissible n (a n)
    have g := h2 p t hp ht (by omega)
    rwa [mul,size] at g
  · intro N G
    change Admissible n N at G
    by_cases small : N<3*n
    · obtain ⟨k,hk,eq⟩ := divisor_of_order h1 n N hn small G
      have hdiv : k∣n := ⟨3*n-N,eq.symm⟩
      have hpk : p≤k := Nat.minFac_le_of_dvd hk hdiv
      have hbound : (3*n-N)*p≤n := by
        calc (3*n-N)*p ≤ (3*n-N)*k := Nat.mul_le_mul_left _ hpk
             _ = n := (Nat.mul_comm _ _).trans eq
      have hle : 3*n-N≤n/p := (Nat.le_div_iff_mul_le (by omega)).mpr hbound
      change 3*n-n/p≤N
      omega
    · change 3*n-n/p≤N
      omega

theorem classification_suffices (h : H1) :
    ∀ n : ℕ, 3≤n → IsLeast {N : ℕ | Admissible n N} (a n) := main h construction_proved

/-- All admissible graphs satisfy the unconditional Andrásfai–Erdős–Sós lower bound. -/
lemma universal_lower (n N : ℕ) (G0 : Admissible n N) : 5*n≤2*N := by
  obtain ⟨G,dec,reg,noncol,_,girth⟩ := G0
  classical
  have np : 0<N := by
    by_contra! h
    have eq : N=0 := by omega
    subst N
    exact noncol ⟨fun e => Fin.elim0 e, fun {x} => Fin.elim0 x⟩
  let : Nonempty (Fin N) := ⟨⟨0,np⟩⟩
  have tri : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨v,w,hw,len⟩ := G.is3Clique_iff_exists_cycle_length_three.mp ⟨s,hs⟩
    have := G.girth_le_length hw
    omega
  have low := G.le_minDegree_of_forall_le_degree n (fun v => (reg v).ge)
  by_contra! h
  apply noncol (G.colorable_of_cliqueFree_lt_minDegree (r:=2) tri ?_)
  change 2 * Fintype.card (Fin N) / 5 < G.minDegree
  rw [Fintype.card_fin]
  omega

/-- In every even degree the entire extremal conjecture holds with no hypotheses. -/
lemma even_degree_proved (n : ℕ) (hn : 3≤n) (even : 2∣n) :
    IsLeast {N : ℕ | Admissible n N} (a n) := by
  obtain ⟨t,ht⟩ := even
  have hp := (Nat.minFac_eq_two_iff n).mpr (show 2∣n from ⟨t,ht⟩)
  have eq : a n=5*t := by unfold a; rw [hp,ht]; omega
  constructor
  · rw [eq,ht]
    exact construct_order 2 t (by decide) (by omega) (by omega)
  · intro N G
    have lower := universal_lower n N G
    rw [eq]
    omega

/-- Exact spectrum below three times the degree, conditional only on the published core theorem. -/
lemma spectrum (structural : H1) (n N : ℕ) (hn : 3≤n) (small : N<3*n) :
    Admissible n N ↔ ∃ k t : ℕ, 2≤k ∧ k*t=n ∧ N=(3*k-1)*t := by
  constructor
  · intro G
    obtain ⟨k,hk,eq⟩ := divisor_of_order structural n N hn small G
    refine ⟨k,3*n-N,hk,eq,?_⟩
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc,eq]
    omega
  · rintro ⟨k,t,hk,eq,rfl⟩
    have ht : 0<t := by
      by_contra! h
      have zero := Nat.eq_zero_of_le_zero h
      rw [zero,Nat.mul_zero] at eq
      omega
    rw [←eq]
    exact construct_order k t hk ht (by omega)

end OMA.R_oeis_a182084_R1
