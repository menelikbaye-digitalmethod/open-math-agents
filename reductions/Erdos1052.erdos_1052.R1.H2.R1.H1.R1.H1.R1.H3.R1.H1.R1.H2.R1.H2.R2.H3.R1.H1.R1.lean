import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1

/-! Canonical successor supports for the two seeds of the exponent-764 completion. The largest shared prime receives two copies. Disjoint supports have additive ternary cost and independently testable ordinary prime multiplicities. Eighteen divisibility classes of the Fermat index are excluded in the prime case. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

/-- Bound the surviving prime Fermat levels after the successor and period tests. -/
def H1 : Prop :=
  let C := fun D : ℕ =>
    let U := (Finset.Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let B := 3^764+1
  let L := fun D : ℕ => D*∏q∈C D,(q+1)
  ∃ T : ℕ, ∀ t : ℕ, let F := 2^(2^(t+3))+1
    F.Prime → (∀ k∈({4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}:Finset ℕ), ¬k∣t+3) →
    Disjoint (C F) (C B) → (L F).factorization 3+(L B).factorization 3≤764 →
    (∀ r∈C F,(L F).factorization r≤1) → (∀ r∈C B,(L B).factorization r≤1) → t≤T

/-- For a composite seed every factor partition has disjoint successor supports. -/
def H2 : Prop :=
  let C := fun D : ℕ =>
    let U := (Finset.Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let B := 3^764+1
  let L := fun D : ℕ => D*∏q∈C D,(q+1)
  ∃ T : ℕ, ∀ t : ℕ, let F := 2^(2^(t+3))+1
    ¬ F.Prime → (∀ f g : ℕ, 1<f → 1<g → f*g=F → Disjoint (C f) (C g)) →
    Disjoint (C F) (C B) → (L F).factorization 3+(L B).factorization 3≤764 →
    (∀ r∈C F,(L F).factorization r≤1) → (∀ r∈C B,(L B).factorization r≤1) → t≤T

lemma strict_edge {q r : ℕ} (hq : q.Prime) (q3 : 3<q) (hr : r.Prime) (r3 : 3<r)
    (dv : r∣q+1) : r<q := by
  have qo := hq.odd_of_ne_two (by omega)
  have ro := hr.odd_of_ne_two (by omega)
  obtain ⟨b,e⟩ := dv
  have hb : 2≤b := by
    by_contra! small
    have h : b=0 ∨ b=1 := by omega
    rcases h with h|h
    · simp [h] at e
    · simp [h] at e
      obtain ⟨i,hi⟩ := qo
      obtain ⟨j,hj⟩ := ro
      omega
  nlinarith

/-- The least set containing the ordinary factors of a seed and closed under successors. -/
lemma least_support (D : ℕ) (hD : 0<D) :
    ∃ C : Finset ℕ, (∀ q∈C, q.Prime ∧ 3<q ∧ q≤D) ∧
      (∀ r∈D.primeFactors, 3<r → r∈C) ∧
      (∀ q∈C, ∀ r∈(q+1).primeFactors, 3<r → r∈C) ∧
      ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
        (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C⊆S := by
  classical
  let U := (Finset.Icc 4 D).filter Nat.Prime
  let C := U.filter fun r => ∀ S : Finset ℕ, (∀ p∈D.primeFactors, 3<p → p∈S) →
    (∀ q∈S, ∀ p∈(q+1).primeFactors, 3<p → p∈S) → r∈S
  refine ⟨C,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨hu,_⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hu
    exact ⟨hp,(Finset.mem_Icc.mp hb).1,(Finset.mem_Icc.mp hb).2⟩
  · intro r hr h3
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨h3,Nat.le_of_dvd hD (Nat.dvd_of_mem_primeFactors hr)⟩,Nat.prime_of_mem_primeFactors hr⟩,
      fun S root _ => root r hr h3⟩
  · intro q hq r hr h3
    obtain ⟨hu,H⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hu
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨h3,(strict_edge hp l (Nat.prime_of_mem_primeFactors hr) h3 (Nat.dvd_of_mem_primeFactors hr)).le.trans u⟩,Nat.prime_of_mem_primeFactors hr⟩,
      fun S root edge => edge q (H S root edge) r hr h3⟩
  · intro S root edge r hr
    exact (Finset.mem_filter.mp hr).2 S root edge

lemma right_depth (S : Finset ℕ) (hS : ∀ r∈S, r.Prime ∧ 3<r) (k b p : ℕ) :
    (2^k*3^b*∏ r∈S,r).factorization p =
      (if p=2 then k else 0)+(if p=3 then b else 0)+(if p∈S then 1 else 0) := by
  classical
  have nz : ∀ r∈S, r≠0 := fun r hr => (hS r hr).1.ne_zero
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr nz),
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply nz,Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three]
  have sum : (∑ r∈S,r.factorization p) = if p∈S then 1 else 0 := by
    calc _ = ∑ r∈S, (if r=p then 1 else 0) := Finset.sum_congr rfl (fun r hr => by
           rw [(hS r hr).1.factorization]; simp [Finsupp.single_apply])
         _ = _ := by simp
  simp [sum,Finsupp.single_apply,eq_comm]

lemma sources_in_support {D : ℕ} {C : Finset ℕ}
    (root : ∀ p∈D.primeFactors, 3<p → p∈C)
    (edge : ∀ q∈C, ∀ p∈(q+1).primeFactors, 3<p → p∈C)
    (hD : D≠0) {p : ℕ} (hp : p.Prime) (p3 : 3<p)
    (hd : p∣D*∏q∈C,(q+1)) : p∈C := by
  rcases hp.dvd_mul.mp hd with a|a
  · exact root p (Nat.mem_primeFactors.mpr ⟨hp,a,hD⟩) p3
  · obtain ⟨q,hq,div⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp a
    exact edge q hq p (Nat.mem_primeFactors.mpr ⟨hp,div,by omega⟩) p3

lemma support_from_completion {D k b : ℕ} {S : Finset ℕ}
    (hS : ∀ q∈S, q.Prime ∧ 3<q)
    (hd : D*(∏ q∈S,(q+1)) ∣ 2^k*3^b*∏ q∈S,q) :
    (∀ p∈D.primeFactors, 3<p → p∈S) ∧ (∀ q∈S, ∀ p∈(q+1).primeFactors, 3<p → p∈S) := by
  have forced {p : ℕ} (hp : p.Prime) (p3 : 3<p) (h : p∣D*∏q∈S,(q+1)) : p∈S := by
    have cop := (((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right k).mul_right
      (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right b)
    obtain ⟨q,hq,e⟩ := (hp.prime.dvd_finsetProd_iff id).mp (cop.dvd_of_dvd_mul_left (h.trans hd))
    exact ((Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp e) ▸ hq
  exact ⟨fun p hp h => forced (Nat.prime_of_mem_primeFactors hp) h ((Nat.dvd_of_mem_primeFactors hp).mul_right _),
    fun q hq p hp h => forced (Nat.prime_of_mem_primeFactors hp) h
      (((Nat.dvd_of_mem_primeFactors hp).trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)⟩


lemma least_ledger {D b : ℕ} (hD : 0<D) {C : Finset ℕ}
    (pr : ∀ r∈C, r.Prime ∧ 3<r)
    (root : ∀ p∈D.primeFactors, 3<p → p∈C)
    (edge : ∀ q∈C, ∀ p∈(q+1).primeFactors, 3<p → p∈C)
    (least : ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C⊆S) :
    let A := D * ∏ q∈C,(q+1)
    (∃ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
      D*(∏ q∈S,(q+1)) ∣ 2^k*3^b*∏ q∈S,q) ↔
    A.factorization 3≤b ∧ ∀ r∈C,A.factorization r≤1 := by
  classical
  let A := D * ∏ q∈C,(q+1)
  have nA : A≠0 := mul_ne_zero hD.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))
  have nR (S : Finset ℕ) (prS : ∀ q∈S,q.Prime ∧ 3<q) (k : ℕ) :
      2^k*3^b*∏ q∈S,q≠0 := mul_ne_zero (by positivity)
        (Finset.prod_ne_zero_iff.mpr (fun q hq => (prS q hq).1.ne_zero))
  constructor
  · rintro ⟨S,hS,k,hd⟩
    obtain ⟨rootS,edgeS⟩ := support_from_completion hS hd
    have sub := least S rootS edgeS
    have divides : A∣2^k*3^b*∏q∈S,q :=
      (Nat.mul_dvd_mul_left D (Finset.prod_dvd_prod_of_subset C S (fun q => q+1) sub)).trans hd
    have vals := (Nat.factorization_le_iff_dvd nA (nR S hS k)).mpr divides
    have three : 3∉S := fun h => (lt_irrefl _ ((hS 3 h).2))
    constructor
    · have v := vals 3
      rw [right_depth S hS] at v
      simpa [three] using v
    · intro r hr
      have v := vals r
      have h3 := (pr r hr).2
      rw [right_depth S hS] at v
      simpa [show r≠2 by omega,show r≠3 by omega,sub hr] using v
  · rintro ⟨three,single⟩
    change A.factorization 3≤b at three
    refine ⟨C,pr,A.factorization 2,(Nat.factorization_le_iff_dvd nA (nR C pr _)).mp ?_⟩
    intro p
    rw [right_depth C pr]
    by_cases p2 : p=2
    · subst p; simp
    by_cases p3 : p=3
    · subst p; simp; omega
    by_cases mem : p∈C
    · simpa [p2,p3,mem] using single p mem
    have zero : A.factorization p=0 := by
      by_contra! pos
      have pp := Nat.prime_of_mem_primeFactors ((show p∈A.primeFactors from Finsupp.mem_support_iff.mpr pos))
      have hd := Nat.dvd_of_factorization_pos pos
      have ge := pp.two_le
      exact mem (sources_in_support root edge hD.ne' pp (by omega) hd)
    simp [p2,p3,mem,zero]



lemma valuation_mem {D : ℕ} {C : Finset ℕ}
    (least : ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C⊆S)
    (root : ∀ r∈D.primeFactors, 3<r → r∈C)
    (edge : ∀ q∈C, ∀ r∈(q+1).primeFactors, 3<r → r∈C)
    {r : ℕ} (hr : r∈C) : r∣D*∏q∈C,(q+1) := by
  classical
  by_contra no
  have bad := least (C.erase r) (by
    intro p hp h3
    refine Finset.mem_erase.mpr ⟨?_,root p hp h3⟩
    rintro rfl
    exact no ((Nat.dvd_of_mem_primeFactors hp).mul_right _)) (by
    intro q hq p hp h3
    have qC := Finset.mem_of_mem_erase hq
    refine Finset.mem_erase.mpr ⟨?_,edge q qC p hp h3⟩
    rintro rfl
    exact no (((Nat.dvd_of_mem_primeFactors hp).trans (Finset.dvd_prod_of_mem (fun z => z+1) qC)).mul_left _))
  exact Finset.notMem_erase r C (bad hr)

lemma separate_sources {A B : ℕ} {X Y : Finset ℕ}
    (prX : ∀ p∈X,p.Prime ∧ 3<p)
    (seedX : ∀ p∈X,p∣A*∏q∈X,(q+1)) (seedY : ∀ p∈Y,p∣B*∏q∈Y,(q+1))
    (cap : ∀ r∈X∪Y, ¬ r^2∣(A*B)*∏q∈X∪Y,(q+1)) : Disjoint X Y := by
  classical
  by_contra non
  have ne : (X∩Y).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp non
  let r := (X∩Y).max' ne
  have hr : r∈X∩Y := Finset.max'_mem _ ne
  obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hr
  obtain ⟨rp,r3⟩ := prX r hx
  have cop : r.Coprime (∏q∈X∩Y,(q+1)) := rp.coprime_iff_not_dvd.mpr (by
    intro d
    obtain ⟨q,hq,qd⟩ := (rp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp d
    obtain ⟨qp,q3⟩ := prX q (Finset.mem_inter.mp hq).1
    exact (not_lt_of_ge (Finset.le_max' _ q hq)) (strict_edge qp q3 rp r3 qd))
  have eq : (A*(∏q∈X,(q+1)))*(B*(∏q∈Y,(q+1))) =
      ((A*B)*(∏q∈X∪Y,(q+1)))*(∏q∈X∩Y,(q+1)) := by
    have h := Finset.prod_union_inter (s₁:=X) (s₂:=Y) (f:=fun q : ℕ => q+1)
    calc _ = (A*B)*((∏q∈X,(q+1))*(∏q∈Y,(q+1))) := by ring
         _ = _ := by rw [←h]; ring
  have hd := mul_dvd_mul (seedX r hx) (seedY r hy)
  rw [eq,←pow_two] at hd
  exact cap r (Finset.mem_union_left _ hx) ((cop.pow_left 2).dvd_of_dvd_mul_right hd)


lemma split_ledger {A B b : ℕ} (a0 : 0<A) (b0 : 0<B) {X Y : Finset ℕ}
    (prX : ∀ p∈X,p.Prime ∧ 3<p) (prY : ∀ p∈Y,p.Prime ∧ 3<p)
    (rootX : ∀ p∈A.primeFactors, 3<p → p∈X) (rootY : ∀ p∈B.primeFactors, 3<p → p∈Y)
    (edgeX : ∀ q∈X, ∀ p∈(q+1).primeFactors, 3<p → p∈X)
    (edgeY : ∀ q∈Y, ∀ p∈(q+1).primeFactors, 3<p → p∈Y)
    (leastX : ∀ S : Finset ℕ, (∀ r∈A.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → X⊆S)
    (leastY : ∀ S : Finset ℕ, (∀ r∈B.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → Y⊆S) :
    let U := A*∏q∈X,(q+1)
    let V := B*∏q∈Y,(q+1)
    (∃ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
      (A*B)*(∏ q∈S,(q+1)) ∣ 2^k*3^b*∏q∈S,q) ↔
    Disjoint X Y ∧ U.factorization 3+V.factorization 3≤b ∧
      (∀ r∈X,U.factorization r≤1) ∧ (∀ r∈Y,V.factorization r≤1) := by
  classical
  let U := A*∏q∈X,(q+1)
  let V := B*∏q∈Y,(q+1)
  let W := (A*B)*∏q∈X∪Y,(q+1)
  have nz (i : ℕ) (hi : 0 < i) (S : Finset ℕ) : i*∏q∈S,(q+1)≠0 :=
    mul_ne_zero hi.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))
  have hr {p : ℕ} : p∈(A*B).primeFactors ↔ p∈A.primeFactors ∨ p∈B.primeFactors := by
    rw [Nat.primeFactors_mul a0.ne' b0.ne',Finset.mem_union]
  have whole := least_ledger (b:=b) (C:=X∪Y) (Nat.mul_pos a0 b0)
    (fun p hp => (Finset.mem_union.mp hp).elim (prX p) (prY p)) (fun r h h3 =>
      (hr.mp h).elim (fun e => Finset.mem_union_left _ (rootX r e h3))
        (fun e => Finset.mem_union_right _ (rootY r e h3))) (fun q hq r h h3 =>
      (Finset.mem_union.mp hq).elim (fun e => Finset.mem_union_left _ (edgeX q e r h h3))
        (fun e => Finset.mem_union_right _ (edgeY q e r h h3))) (fun S root edge =>
      Finset.union_subset (leastX S (fun r h => root r (hr.mpr (Or.inl h))) edge)
        (leastY S (fun r h => root r (hr.mpr (Or.inr h))) edge))
  have sum (sep : Disjoint X Y) (p : ℕ) : W.factorization p=U.factorization p+V.factorization p := by
    have eq : W = U*V := by dsimp [W,U,V]; rw [Finset.prod_union sep]; ring
    rw [eq,Nat.factorization_mul (nz A a0 X) (nz B b0 Y),Finsupp.add_apply]
  change (∃ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
    (A*B)*(∏q∈S,(q+1)) ∣ 2^k*3^b*∏q∈S,q) ↔ W.factorization 3≤b ∧ ∀ r∈X∪Y,W.factorization r≤1 at whole
  dsimp only
  rw [whole]
  change (W.factorization 3≤b ∧ _) ↔ _
  constructor
  · rintro ⟨budget,cap⟩
    have sep := separate_sources prX (fun _ h => valuation_mem leastX rootX edgeX h)
      (fun _ h => valuation_mem leastY rootY edgeY h) (by
        intro r h hd
        have rp := ((Finset.mem_union.mp h).elim (prX r) (prY r)).1
        have lo := (rp.pow_dvd_iff_le_factorization (nz (A*B) (Nat.mul_pos a0 b0) (X∪Y))).mp hd
        change 2≤W.factorization r at lo
        exact (by have hi := cap r h; omega : False))
    refine ⟨sep,(sum sep 3) ▸ budget,?_,?_⟩
    · intro r h
      have hi := cap r (Finset.mem_union_left _ h)
      change W.factorization r≤1 at hi
      rw [sum sep] at hi
      exact (Nat.le_add_right _ _).trans hi
    · intro r h
      have hi := cap r (Finset.mem_union_right _ h)
      change W.factorization r≤1 at hi
      rw [sum sep] at hi
      exact (Nat.le_add_left _ _).trans hi
  · rintro ⟨sep,budget,cx,cy⟩
    refine ⟨(sum sep 3).symm ▸ budget,?_⟩
    intro r hr
    rw [sum sep]
    rcases Finset.mem_union.mp hr with h|h
    · have z : V.factorization r=0 := Nat.factorization_eq_zero_of_not_dvd
        (fun hd => Finset.disjoint_left.mp sep h (sources_in_support rootY edgeY b0.ne' (prX r h).1 (prX r h).2 hd))
      simpa [z] using cx r h
    · have z : U.factorization r=0 := Nat.factorization_eq_zero_of_not_dvd
        (fun hd => Finset.disjoint_left.mp sep (sources_in_support rootX edgeX a0.ne' (prY r h).1 (prY r h).2 hd) h)
      simpa [z] using cy r h


lemma canonical_support (D : ℕ) (hD : 0<D) :
    let U := (Finset.Icc 4 D).filter Nat.Prime
    let C := U.filter (fun p => ∀ S∈U.powerset,
      D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    (∀ q∈C,q.Prime ∧ 3<q ∧ q≤D) ∧ (∀ r∈D.primeFactors, 3<r → r∈C) ∧
    (∀ q∈C, ∀ r∈(q+1).primeFactors, 3<r → r∈C) ∧
    ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C⊆S := by
  classical
  obtain ⟨K,pr,root,edge,least⟩ := least_support D hD
  let U := (Finset.Icc 4 D).filter Nat.Prime
  let C := U.filter (fun p => ∀ S∈U.powerset,
    D.primeFactors.filter (3<·) ⊆ S →
    (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  have sub : K⊆U := by
    intro p h
    obtain ⟨hp,h3,hd⟩ := pr p h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3,hd⟩,hp⟩
  have eq : C=K := by
    ext p
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2 K (Finset.mem_powerset.mpr sub)
        (fun r hr => root r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
        (fun q hq r hr => edge q hq r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
    · intro h
      exact Finset.mem_filter.mpr ⟨sub h,fun S _ hr he => least S
        (fun _ hp h3 => hr (Finset.mem_filter.mpr ⟨hp,h3⟩))
        (fun q hq _ hp h3 => he q hq (Finset.mem_filter.mpr ⟨hp,h3⟩)) h⟩
  subst K
  exact ⟨pr,root,edge,least⟩



lemma from_period {u k m r : ℕ} (hk : k∣u) (hm : m∣2^k-1)
    (hr : r∣2^m+1) (hu : 0<u) : r∣(2^(2^u)+1)+1 := by
  obtain ⟨j,hj⟩ := hk
  have e := (Nat.modEq_iff_dvd' (Nat.two_pow_pos k : 1≤2^k)).mpr hm
  have H := e.pow j
  change (1:ℕ)^j ≡ (2^k)^j [MOD m] at H
  rw [one_pow,←pow_mul,←hj] at H
  have a := (Nat.modEq_iff_dvd' (Nat.two_pow_pos u : 1≤2^u)).mp H
  obtain ⟨b,hb⟩ := a
  have ev : Even (2^u) := (by decide : Even (2:ℕ)).pow_of_ne_zero hu.ne'
  have odd : Odd (2^u-1) := by obtain ⟨i,hi⟩ := ev; exact Nat.odd_iff.mpr (by have := Nat.two_pow_pos u; omega)
  have bO := (Nat.odd_mul.mp (hb ▸ odd)).2
  have lift := bO.nat_add_dvd_pow_add_pow (2^m) 1
  rw [one_pow,←pow_mul,←hb] at lift
  have eq : (2^(2^u)+1)+1=2*(2^(2^u-1)+1) := by
    have pos : 1≤2^u := Nat.two_pow_pos u
    calc _ = (2^((2^u-1)+1)+1)+1 := by rw [Nat.sub_add_cancel pos]
         _ = _ := by rw [pow_succ]; ring
  rw [eq]
  exact (hr.trans lift).mul_left _

lemma reach {X : Finset ℕ}
    (edge : ∀ q∈X, ∀ p∈(q+1).primeFactors, 3<p → p∈X)
    {q p : ℕ} (hq : q∈X) (hp : p.Prime) (p3 : 3<p) (dvd : p∣q+1) : p∈X :=
  edge q hq p (Nat.mem_primeFactors.mpr ⟨hp,dvd,by omega⟩) p3

lemma period_gap {u : ℕ} (hu : 0<u) {X : Finset ℕ} (start : 2^(2^u)+1∈X)
    (edge : ∀ q∈X, ∀ p∈(q+1).primeFactors, 3<p → p∈X)
    (seven : 7∉X) (fortyone : 41∉X) :
    ∀ k∈({4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194} : Finset ℕ), ¬k∣u := by
  intro k hk divides
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 331) (by decide)
      (from_period (m:=15) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 83) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node2
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 20857) (by decide)
      (from_period (m:=33) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 10429) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node2
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 571) (by decide)
      (from_period (m:=57) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 13) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node2
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 139) (by decide)
      (from_period (m:=69) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node1
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 27961) (by decide)
      (from_period (m:=233) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 41) (by decide) (by decide)
    exact fortyone node1
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 17609) (by decide)
      (from_period (m:=2201) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 587) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node2
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 6067) (by decide)
      (from_period (m:=3033) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 41) (by decide) (by decide)
    exact fortyone node1
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 1427) (by decide)
      (from_period (m:=713) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node1
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 1163) (by decide)
      (from_period (m:=83) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 97) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node2
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 14107) (by decide)
      (from_period (m:=7053) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 3527) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node2
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 15451) (by decide)
      (from_period (m:=309) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 3863) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node2
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 643) (by decide)
      (from_period (m:=107) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node1
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 41113) (by decide)
      (from_period (m:=5139) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 337) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 13) (by decide) (by decide)
    have node3 := reach edge node2 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node3
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 11633) (by decide)
      (from_period (m:=727) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node1
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 84011) (by decide)
      (from_period (m:=8401) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 7001) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 389) (by decide) (by decide)
    have node3 := reach edge node2 (by norm_num1 : Nat.Prime 13) (by decide) (by decide)
    have node4 := reach edge node3 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node4
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 5923) (by decide)
      (from_period (m:=2961) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 1481) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 13) (by decide) (by decide)
    have node3 := reach edge node2 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node3
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 13963) (by decide)
      (from_period (m:=537) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 3491) (by decide) (by decide)
    have node2 := reach edge node1 (by norm_num1 : Nat.Prime 97) (by decide) (by decide)
    have node3 := reach edge node2 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node3
  · have node0 := reach edge start (by norm_num1 : Nat.Prime 68683) (by decide)
      (from_period (m:=34341) divides (by decide +kernel) (by decide +kernel) hu)
    have node1 := reach edge node0 (by norm_num1 : Nat.Prime 7) (by decide) (by decide)
    exact seven node1

lemma canonical_pair {A B b : ℕ} (a0 : 0<A) (b0 : 0<B) :
  let C := fun D : ℕ =>
    let U := (Finset.Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let L := fun D : ℕ => D*∏q∈C D,(q+1)
  (∃ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
    (A*B)*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q) ↔
  Disjoint (C A) (C B) ∧ (L A).factorization 3+(L B).factorization 3≤b ∧
  (∀ r∈C A,(L A).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1) := by
  obtain ⟨pa,ra,ea,la⟩ := canonical_support A a0
  obtain ⟨pb,rb,eb,lb⟩ := canonical_support B b0
  exact split_ledger a0 b0 (fun q h => ⟨(pa q h).1,(pa q h).2.1⟩)
    (fun q h => ⟨(pb q h).1,(pb q h).2.1⟩) ra rb ea eb la lb

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1.H1 := by
  classical
  let C : ℕ → Finset ℕ := fun D : ℕ =>
    let U := (Finset.Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let B : ℕ := 3^764+1
  let L := fun D : ℕ => D*∏q∈C D,(q+1)
  rintro ⟨T,hT⟩ ⟨V,hV⟩
  refine ⟨max T V,?_⟩
  intro t high S ps k hd
  let F : ℕ := 2^(2^(t+3))+1
  have f0 : 0<F := Nat.succ_pos (2^(2^(t+3)))
  have b0 : 0<B := Nat.succ_pos (3^764)
  have exp : 8*2^t=2^(t+3) := by rw [pow_add]; ring
  rw [exp] at hd
  change (F*B)*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q at hd
  have canon := canonical_pair (b:=764) f0 b0
  obtain ⟨sep,budget,fx,fy⟩ := canon.mp ⟨S,ps,k,hd⟩
  change Disjoint (C F) (C B) at sep
  change (L F).factorization 3+(L B).factorization 3≤764 at budget
  by_cases prime : F.Prime
  · obtain ⟨_,rb,eb,_⟩ := canonical_support B b0
    have f41 : 41∈C B := rb 41 (Nat.mem_primeFactors.mpr
      ⟨by decide,by decide +kernel,b0.ne'⟩) (by decide)
    have f7 : 7∈C B := reach eb f41 (by decide : Nat.Prime 7) (by decide) (by decide)
    obtain ⟨_,rf,ef,_⟩ := canonical_support F f0
    have f3 : 3<F := by
      have z : 2≤2^(t+3) := by have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤t+3); simpa using h
      have h := Nat.pow_le_pow_right (by decide : 0<2) z
      change 3<2^(2^(t+3))+1
      omega
    have fr : F∈C F := rf F (Nat.mem_primeFactors.mpr ⟨prime,dvd_rfl,f0.ne'⟩) f3
    have period := period_gap (u:=t+3) (X:=C F) (by omega) fr ef
      (fun h => Finset.disjoint_left.mp sep h f7) (fun h => Finset.disjoint_left.mp sep h f41)
    have bound := hT t prime period sep budget fx fy
    omega
  · have parts (f g : ℕ) (f1 : 1<f) (g1 : 1<g) (eq : f*g=F) : Disjoint (C f) (C g) := by
      have div : (f*g)*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
        rw [eq]
        exact (mul_dvd_mul (dvd_mul_right F B) dvd_rfl).trans hd
      exact ((canonical_pair (b:=764) (by omega : 0<f) (by omega : 0<g)).mp ⟨S,ps,k,div⟩).1
    have bound := hV t prime parts sep budget fx fy
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1
